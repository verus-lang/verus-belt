# Byte prophecies for `&uniq`

Status (2026-11-14): **P0, P1′ and P2′ are implemented and merged into `memory-model`**
(§10.1, §10.3, §10.6; the user chose B11 (b), §10.2, on 2026-11-13). Byte prophecies hold for
`&uniq` outside unions: the final bytes of a borrow are related to its final value
(`uniq_own_future_fbytes`, `uniq_bor_future_fbytes`, the example
`typing/examples/uniq_fbytes.v`). §10.5 is the session-by-session status of P2′, with the
decisions taken on the way; §10.4 lists what was found when starting it. **P3/P4 (the unions,
U-1 (b)) are not done** (§10.7).
The user approved all the recommendations of §9 on 2026-11-13. User request: "Implement fancy abstract
byte prophecies for &uniq." Written against `memory-model` at `030522b` (read only; another agent
is editing the repository). Line numbers are for that commit. Claims marked *(expected)* were not
checked in Coq. The only Coq check is the scratch file
`~/verus-belt-notes/byte-prophecies-scratch/pbrel.v`: the relation of §4
typechecks as a structural fixpoint, and its generic lemma is proved for the integer case.

Paths are relative to `src/lambda_verus/`.

## 0. Summary

- **What must hold.** When the variable `ξ` of a unique borrow is resolved, its byte component
  must be the exact fancy bytes of the referent when the borrow ends. A constraint on its own
  cannot give this (§2). So every body of every `&uniq` must keep its controller's bytes equal to
  its contents. The obligation must be uniform: a reborrowed union field can be passed to any
  function that takes `&mut T` (§2.3).
- **Representation (B1).** Put the bytes in the *prophecy variable* of the borrow:
  `uniq_cellₛ 𝔄 := 𝔄 * (fbytesₛ * (positiveₛ * (positiveₛ * positiveₛ)))`. Keep
  `proph_interp (uniq_borₛ 𝔄) = 𝔄 * 𝔄` unchanged and add the accessor `uniq_bor_fbytes`.
  `uniq_bor_future`, `PlaceGhost` and `vπ` keep their definitions. No `&uniq` rule statement
  changes, and none of the 111 `uniq_bor_future` uses do (§3, §6).
- **Constraint (B2).** `pc_cstr` gains the type-indexed relation `pbrel 𝔄 v bs` (§4). It is
  defined by structural recursion and checked in scratch. There is one generic lemma, from
  `syn_fval x = Some fv` and `frepr R m bs fv` to `∀ π, pbrel (vπ x π) bs`. No syn type makes it
  fail. Pointers are canonical (`encode_ptr`). Only `&uniq`'s address is existential: `&shr` and
  `Box` keep their location in the prophetic value, which corrects the earlier sketch.
- **Tracking (B3).** A byte state `bπ : proph (list fbyte)` is existential in the body:
  `(wπ π).2.1 = bπ π`. It is tied to the contents by a byte-indexed Owned-mode interpretation
  `ltype_bown` with `ltype_own_gcp (Owned m) ⊣⊢ ∃ bπ, ltype_bown … bπ`. The existing predicate and
  its 272 uses stay. Closers pick `bπ'` from the new contents themselves, so their 70–100 call
  sites should not change *(expected)* (§5).
- **Leaves.** An unblocked leaf owns exact bytes (`gcont_c`, gcont.v:150). A blocked leaf's
  inheritance also gives back the byte equalizer `PlaceGhostB x₀ ζi :== λ _, fbs`. This changes
  `blocked_owned`/`rblocked_owned` (uniq_util.v:643, 706) and the reborrow sites that build them.
- **Fold-back.** `owned_bytes_unblock` (ltype.v:3679) also returns the exact bytes and
  `▷ (bπ :== λ _, fbs)`. `uniq_lender_unblock`/`_settle` (uniq_util.v:1578, 1602) give the byte
  equalizer of the variable.
- **Unions, U-1 (b) on top (B4).** The prophetic value of `unionₛ` gets its chunks. The union
  node's denotation reads them from the byte state (`prfn_den_b r bπ`). That function equals
  `prfn_den r` for refinements without union nodes, so nothing else changes. The lender fold
  closes by the byte equalizer.
- **Restrictions.** With a flat byte state (only the referent region) there are three:
  - a union below `&uniq` is unfolded only in the referent region of the innermost borrow (not
    under a box or a nested `&uniq` inside the body);
  - `lty_uok` forbids unfolded unions in nested referents;
  - partial resolution with an unfolded union uses a generalised form.
  A region tree removes the restrictions (B5).
- **Rest preservation (B6).** Tie `union_rest` to the chunks of the spec value (they do not
  change while unfolded). Then R3, R4 and U-6 can state that the bytes outside the field are
  kept. This is where U-1 (b) pays off for clients (`set_a(&mut u, x)`, `get_a_mut`).
- **Cheap alternative (B1 (d)).** A per-union-node chunk prophecy variable β, resolved at fold
  time, gives U-1 (b) without any `&uniq` change. It costs about a quarter as much. It loses one
  link during the lifetime: final chunks against the field reborrow's final bytes.
- **Size.** Full design: about +4,900/−850 lines in five stages, 10–14.5 working days. The risk
  is high in stage P2 (the place layer). Alternative (d): about +1,100 lines, 2.5–3.5 days.

## 1. What exists (grounding)

**Prophecies of `&uniq`.**
- `proph_interp (uniq_borₛ 𝔄) = 𝔄 * 𝔄` (current, final) (prophecy/syn_type.v:136).
- `vπ` takes the final value as `(π (uniq_prvar x₀ ξi)).1` (syn_type.v:457–463).
- The variable ranges over `uniq_cellₛ 𝔄 = 𝔄 * (positiveₛ * (positiveₛ * positiveₛ))`
  (syn_type.v:576): the value, two depth indices and the ghost name of the pinned state.
- `uniq_bor_future m π := (vπ m π).2` (typing/uniq_util.v:229).
- `cell_d/cell_g/cell_γ` are `c.2.1`, `c.2.2.1`, `c.2.2.2` (uniq_util.v:35–37).

**Bodies.**
- `uniq_gbody` (uniq_util.v:968) and `cpd_body` (uniq_util.v:992) say
  `⌜∀ π, (wπ π).1 = prfn_den r π⌝`: the controller is the denotation of the pinned refinement
  (`ghost_var γ (1/2) (lstate p r)`).
- The leaf's bytes are existential: `leaf_root_b` (uniq_util.v:711) → `rfbytes` (541) →
  `rbytes = vbytes_own` (typing/own.v:867) → `gcont` (typing/gcont.v:144,
  `∃ R fbs, gfbytes l fbs ∗ ⌜frepr R m fbs fv ∧ reg_wf R⌝ ∗ gcells l m fv`).
- A blocked leaf gives back `∃ fv, fbytes …` only when `α` dies (`blocked_owned`,
  uniq_util.v:643; `rblocked_owned`, 706).
- Node bytes are existential too: `enum_rest` (typing/ltype.v:613), `union_rest_at`/`union_rest`
  (635, 641: any `b1 b2`, not tied to the chunks), and struct padding (`struct_node`, 830 →
  `struct_vpad`, own.v:510).

**Constraints (item 16).**
- `pc_cstr x v := cell_smeta v = cell_pmeta x` (typing/uniq_cmra.v:86). It is a constraint on
  the first component of the cell.
- The controller carries `pc_cstr_ok` (uniq_cmra.v:105–117).
- Every change of the controller needs `pc_upd` (uniq_cmra.v:236).
- The place layer threads `⟨π, sem_pmeta (prfn_den r' π) = sem_pmeta (prfn_den r π)⟩`
  (`cpd_rebody`, ltype.v:3251; `cpd_rebody_gen`, typing/pctx_acc.v:761; `pctx_gcloser`, 829).

**Refinements.**
- `place_rfn` is `PlaceIn x | PlaceProph x₀ f` (typing/lstate.v:117).
- `PlaceGhost x₀ ζi := PlaceProph x₀ (λ π, (π (uniq_prvar x₀ ζi)).1)` (lstate.v:124).
- `prfn_den` (lstate.v:209). The union case `psum_ponly (prfn_den …)` (lstate.v:225) is
  compositional only because of U-1 (a).
- Refinements are computed from the *spec value* and the blocking map:
  `lty_rfn lt x ζm q` (typing/lpath.v:127). The owner of a borrow knows `r`, and spec values have
  no bytes. **So the bytes cannot live in the pinned refinement.**

**Fold-back.** `owned_bytes_unblock` (ltype.v:3679) gives only `▷ (prfn_den r :== vπ x)`. The
union case is in `ltype_owned_bytes_unblock_gen` (ltype.v:4258).

**Union rules.**
- R3 `type_fold_vplace_union_instr` (typing/place_union.v:275) gives the new chunks as `∀ cs`
  with only `is_Some (syn_val …)`: it has no rest preservation.
- U-6 is `type_write_union_field_instr` (place_union.v:410).
- `union_put` keeps the stale `x.1` (typing/union.v:521).

**Partial resolution.** `tctx_drop_vplace_uniq` (typing/place_resolve.v:129) has the spec
`uniq_bor_future x.1 π = prfn_den (lty_rfn lt (uniq_bor_current x.1) x.2 []) π`.

**Bytes.**
- `fbyte := positive + AbstractByte` (syn_type.v:58). `AbstractByte` has provenance
  (lang/minirust.v:215–217).
- `decode_int` ignores provenance (`byte_of`, minirust.v:1226, 1233). So the bytes of an integer
  are *not* a function of the integer, and padding is never one either.
- `encode_ptr`/`decode_ptr` are canonical: the address bytes carry uniform provenance
  (minirust.v:1255–1270).
- Byte-cell names are not owned (`gfb l (inl _) = True`, gcont.v:113). The registry `R` is local
  and existential in `gcont` (gcont.v:144). The exact form is `gcont_c m l fv fbs`
  (gcont.v:150).
- `frepr` is in lang/fvalue.v:125.

## 2. What must hold, and why a constraint is not enough

### 2.1 The invariant
For the variable `ξ` of every unique borrow: `(π ξ).2.1` is the exact fancy bytes of the referent
when the borrow ends (`syn_vbsize` bytes at its address). The lender of a union whose field was
reborrowed folds the union back with the chunks of memory. It must therefore know that the chunks
it computed from the reborrow's byte prophecy are the chunks in memory.

### 2.2 Why a constraint alone does not work
A constraint `P (v, bs)` holds at every resolution, but it only relates the two components:
padding and integer provenance are left free (§4). The lender needs an *equality* with memory.
Only the body can give that, by keeping its controller's bytes equal to its contents at every
close.

### 2.3 Why it must be uniform
Restricting byte tracking to "borrows with byte-sensitive referents" (by type) is not enough. The
reborrow of `u.a : u32` has a referent without a union, but its bytes are what the union's lender
needs.

A variant borrow type that only union-field reborrows produce (`&uniqB T`, with a forgetful
coercion to `&uniq T`) is not sound. The coercion would drop the closers' obligation while the
lender still relies on it. Without the coercion, `&mut u.a` could not be passed to any function
that takes `&mut u32`. So every `&uniq` body tracks bytes.

## 3. Representation (decision B1)

| | where the bytes live | public statements | internal cost |
|---|---|---|---|
| (a) | `proph_interp (uniq_borₛ 𝔄) = 𝔄 * (𝔄 * list fbyte)`; `uniq_bor_future` returns the pair, or a new `uniq_bor_final` is the pair with `uniq_bor_future := (·).1` | the 15 `uniq_bor_future` uses in interface.md keep their text if the accessor is redefined; `uniq_resolve` (typing/uniq_bor.v:307: `snd (vπ x π) = fst (vπ x π)`) and every `(vπ x π).2` site change type (56 library lines) | `vπ`, `ξl`, `blockedπ`, `prfn_den` of `uniq_borₛ`, `syn_abstract`, the `uniq_borₛ` lemmas of syn_type.v; nested borrows' final values carry bytes everywhere |
| **(b)** | the variable: `uniq_cellₛ 𝔄 := 𝔄 * (fbytesₛ * (positiveₛ * (positiveₛ * positiveₛ)))`; `uniq_bor_fbytes m π := (π (uniq_prvar (uniq_bor_current m) (uniq_bor_ξi m))).2.1` | **none**: `vπ`, `uniq_bor_future`, `PlaceGhost` unchanged (`.1` is still the value) | `cell_d/g/γ` shift by one (21 lines, 2 files), `uniq_cell`, `uniq_cell_tyi` (the inhabitant gets `[]`), `cell_pmeta`/`cell_smeta` unchanged (they read `.1`, uniq_cmra.v:82–85) |
| (c) | a second variable per borrow (`βi` in the value `(l, x₀, ξi, βi, d, g, idx)`) | every pattern on the 6-tuple (`uniq_bor_*`, `cbytes_uniq_bor_gen`, …) | two tokens, two controllers, two loans per borrow; reservations double |
| (d) | no `&uniq` change; a chunk variable `β` per **unfolded union node** (its id in `ζm` at the node's path, as `PlaceGhost` ids), `prfn_den` of the node `= (π β, entries)` | R2, R3 and partial resolution mention `β` only through the denotation | +~1,100 lines (§8); no tracking at all |

Notes.
- (b) is strictly cheaper than (a) and (c). The byte prophecy is not part of `vπ` of a borrow
  nested in a value. Nothing needs it there: the consumers (the lender's union denotation, specs
  of `&mut U`) read the variable directly, as `PlaceGhost` does.
- If a spec ever wants the final bytes of a `&mut T`, it writes `uniq_bor_fbytes b π`.
  Notation: `b.fbs π`, next to `b.fut π := uniq_bor_future b π`, both optional.
- **(d)** gives U-1 (b) as follows.
  - β's constraint can fix the rest: the bytes outside field `i` are constant while the union is
    unfolded.
  - The owner resolves β at R3 below `&uniq`, and the lender resolves it in the union case of the
    fold-back. Pre-resolution reserves β as it reserves blocked leaves.
  - The nested and boxed cases cost nothing, since the denotation stays pure in `r`.
  - What is lost: until the union is folded, the final chunks of `u` in the field's region are
    not related to anything. `get_a_mut(u: &mut U) -> &mut u32` can then state
    `future(u).entries = ponly 0 (Some future(r))`, but not "`future(u).chunks` at field 0
    represent `future(r)`". The field's bytes are known only after the lifetime ends.
  - It also gives no byte prophecy for later uses: transmute through `&mut`, `&mut MaybeUninit`
    byte writes, cells in unions (U-2).
- New syn type (B7): `fbytesₛ` with `~~ = proph = abstracted = list fbyte`, `vπ = id`, `ξl = []`,
  `syn_meta = plain_meta zst_mty`, inhabited. It is a leaf constructor, with a case in every
  fixpoint of syn_type.v, much cheaper than `unionₛ` (U2: +300). The alternative encodes
  `list fbyte` with existing types (`listₛ (sumₛ positiveₛ (optionₛ (Zₛ * optionₛ positiveₛ)))`,
  since `block = positive`, minirust.v:62), at the cost of an isomorphism at every use.

**Recommendation B1: (b).** It is what the user asked for (a byte prophecy for every `&uniq`) at
no cost in public statements.

## 4. The constraint relation and its generic lemma (decision B2)

### 4.1 The relation
`pbrel 𝔄 : 𝔄 → list fbyte → Prop`, by structural recursion on `𝔄`. The field lists are an
inner `fix` on `𝔄l` (`{struct 𝔄l}`). This was checked in the scratch file (see the header); the
definition there covers the listed cases and stubs the rest.

| syn type | `pbrel v bs` |
|---|---|
| `intₛ it` | `∃ bs', bs = inr <$> bs' ∧ decode_int it bs' = Some v` (provenance free) |
| `boolₛ` | same with `decode_bool` |
| `thin_ptrₛ`, `rptrₛ k` | `bs = inr <$> encode_value (ptr_mty k) (ptr_value l pm)` for the value's `l, pm` (exact) |
| `at_thin_ptrₛ 𝔅` (`Box`, and `&shr`: `shr_ty : type (at_thin_ptrₛ 𝔄)`, typing/shr_bor.v:72) | exact pointer bytes of `ptr_value v.1 (sem_pmeta v.2)` (the location **is** in the prophetic value, syn_type.v:134) |
| `uniq_borₛ 𝔅` | `∃ l, bs = inr <$> encode_value (ptr_mty (syn_kind 𝔅)) (ptr_value l (sem_pmeta v.1))`: the address is existential (no location in the prophecy), the metadata is fixed (a fat pointer for `&uniq [T]`) |
| `gstructₛ L u 𝔄l` | each field at its offset in `lm_mty (syn_meta _)` (for `u = true`, at `syn_vmty`, the tail at its offset); padding free |
| `enumₛ EL 𝔄l` | `decode_discr d (fb_erase <$> bs) = Some i` (as `frepr_enum`) and the payload at `enum_offset`; the rest free |
| `sliceₛ 𝔅` | `length bs = length v * syn_bsize 𝔅` and each element at `j * syn_bsize 𝔅` |
| `pcellₛ lm` | `∃ cs, bs = inl <$> cs` (length from `lm`/`pcell_pmeta`; the names are local, see B8) |
| `unionₛ UL 𝔄l`, U-1 (a) | each `Some` entry: `pbrel` of the field on `list_slice (union_offset i) _ (union_fbytes UL chs bs)` (Uninit outside the chunks, as `ufield_okb`, syn_type.v:871) |
| `unionₛ UL 𝔄l`, U-1 (b) | in addition: the chunk ranges of `bs` are `v.1` |
| ZSTs (`unitₛ`, `ghostₛ`, `Propₛ`, `blockedₛ`, `funₛ`, …: `plain_meta zst_mty`, syn_type.v:851) | `bs = []` |
| `exec_funₛ` (MPtr, no value) | `length bs = PTR_SIZE` |

The constraint of the variable becomes
`pc_cstr x c := cell_smeta c = cell_pmeta x ∧ cell_brel c`. `cell_brel` matches the shape
`prodₛ 𝔄 (prodₛ fbytesₛ _)`, and is `pbrel 𝔄 c.1 c.2.1` there and `True` otherwise, as
`cell_smeta` already matches `prodₛ` (uniq_cmra.v:84). `pbrel` implies
`length bs = syn_vbsize` of the value, so no separate length conjunct is needed.

### 4.2 The generic lemma
`pbrel_repr : syn_fval x = Some fv → frepr R (syn_vmty x) bs fv → ∀ π, pbrel 𝔄 (vπ x π) bs`.

It is proved by induction on `𝔄` (as `syn_fval_pmeta`, syn_type.v:928), inverting `frepr`
(fvalue.v:125):
- `frepr_plain`: `fv = fv_lift v` and `decode_value m bs' = Some v`. The base cases follow by
  `fv_lift_inj` (fvalue.v:87) and the decoder. **The integer case is proved in the scratch
  file.**
- Pointers need `decode_ptr bs = Some l → bs = encode_ptr l` *(expected: an easy lemma, not
  found)*.
- `frepr_tuple`/`frepr_enum`: the induction hypotheses at `list_slice` (`frepr_field`,
  `frepr_payload`, fvalue.v:337, 351).
- `frepr_cell` for `pcellₛ`.
- Slices: `syn_fval` is `FVTuple` of the elements (syn_type.v:917).
- Unions: `ufield_okb` plus a lemma `pbrel_used`: the relation only reads the positions that
  `mty_used` reads, the analogue of `decode_used` (unions.md §9 U1). With coverage, this moves
  from memory bytes to union bytes.

**Where it could fail: nowhere.** The only information that `vπ` loses is the location of
`&uniq`, and the relation quantifies it. Cells do not mention `R`. Unsized types go through
`syn_vmty`. Values without a MiniRust value make the hypothesis false. Three more lemmas are
needed:
- `pbrel_inhabited`: the constraint is inhabited at creation, with the witness
  `(vπ x π₀, actual bytes)`;
- `pbrel_iso`: for byte-preserving maps (`syn_bytes_pres`, syn_type.v:2251), used by the
  transforms (§5.5);
- `pbrel_erase` (B8).

### 4.3 Who proves it
The obligation is the observation `⟨π, pc_cstr x (wπ' π)⟩` that `pc_upd` already requires at
every controller change (uniq_cmra.v:236–247). It is produced from the contents rather than
threaded:
- a lemma `ltype_bown_obs : ltype_bown lt m p r bπ … ⊢ ⟨π, pbrel 𝔄 (prfn_den_b r bπ π) (bπ π)⟩`,
  by induction on `lt`;
- an unblocked leaf: `pbrel_repr`;
- a blocked leaf: the constraint of its `ζ`, which the leaf stores as the persistent observation
  `⟨π, pbrel ((π ζ).1) ((π ζ).2.1)⟩`, taken from `proph_constr_obs` at the reborrow
  (uniq_util.v:2213 already does this for the metadata);
- a transformed `PlaceProph` leaf: `pbrel_iso`;
- nodes: the conjunction (`proph_obs_and`).

The D-CP1 (A) premise `⟨π, sem_pmeta …⟩` of the closers can then be derived inside
(`pbrel` implies the metadata). The call sites keep their `[//]`, or get simpler *(expected)*.

**Recommendation B2: (a), the full `pbrel`.** It is what makes the final chunks of an unfolded
union decode to its field's final value during the lifetime (`get_a_mut`).
- (b) Length only: the earlier metadata constraint plus `length`.
- (c) No constraint: the bytes are tracked only.

(b) and (c) save the 400-line generic lemma and `ltype_bown_obs`, about 1–1.5 days, but leave the
union link to after the lifetime.

## 5. Tracking: bytes in the bodies and the place layer (decision B3)

### 5.1 The body
```
uniq_gbody κp ty pm tid l c wπ :=
  ∃ p r bπ, pat_ok κp p ∗ ⌜∀ π, (wπ π).1 = prfn_den_b r bπ π ∧ (wπ π).2.1 = bπ π⌝ ∗
    ghost_var (cell_γ c) (1/2) (lstate p r) ∗ leaf_contents_b κp ty pm p r bπ (cell_d c) (cell_g c) tid l
```
`cpd_body` is the same, with `cpd_contents_b` (the node at `bπ` ∧ the leaf view at `bπ`).
- The byte state is **not** pinned: the owner does not know it, and `lty_rfn` cannot compute it.
- The byte state is *flat*: the bytes of the referent region (B5).
- `prfn_den_b r bπ` is `prfn_den r` except at union nodes (§7). Before U-1 (b) it **is**
  `prfn_den r`.

### 5.2 Leaves (uniq_util.v)
- **Exact bytes.**
  - `fbytes_at ty l fv fbs := ∃ x, ⌜ty_fval x = Some fv⌝ ∗ ⌜aligned⌝ ∗ gcont_c (ty_mty ty) l fv fbs`.
  - `rfbytes_at`: the same at `ty_vmty` and `pm`.
  - `fbytes ⊣⊢ ∃ fbs, fbytes_at … fbs`, by `gcont_c_ex` (gcont.v:154).
  - Split and join of `gcont_c` at tuple fields, enum payloads and union fields, analogues of the
    existing tuple split of `gcont`/`gcells` (`gcells_seq_tuple_cons`, gcont.v:471) with the exact bytes. About 200 lines.
- **Unblocked leaf**:
  `leaf_root_b_b … bπ := ∃ fbs, ⌜∀ π, bπ π = fbs⌝ ∗ rfbytes_at … fbs ∗ ⌜lr_fval …⌝`.
- **Blocked leaf**:
  - `rblocked_owned_b … bπ := [†α] ={lazyB}=∗ ∃ fv fbs, rfbytes_at … fv fbs ∗ guarded_upd lazyE (… ∗ ▷ (bπ :== λ _, fbs))`,
    plus the persistent `⟨π, pbrel (lr_den π) (bπ π)⟩` (B2).
  - For `PlaceGhost x₀ ζi`, `bπ = PlaceGhostB x₀ ζi := λ π, (π (uniq_prvar x₀ ζi)).2.1`.
  - The byte equalizer comes from the inner lender's settle (§5.4).
- **Owned leaves** (`blocked_owned`, uniq_util.v:643, and `leaf_owned_b`, 688): the same, at
  `fbytes_at`.
- `ltype_own_gcp` keeps its definition. Its blocked leaves become `∃ bπ, blocked_owned_b … bπ`,
  which is **stronger** than now: the inheritance also returns the byte equalizer. Every producer
  of a blocked leaf must supply it (§5.4).

### 5.3 The byte-indexed interpretation (ltype.v)
`ltype_bown c v lt m p r bπ d g tid l` is a new fixpoint that mirrors the `Owned m` cases of
`ltype_own_gcp` (ltype.v:1333–1450). Each case says what the bytes of the place's region are,
in terms of `bπ`:
- `OfTy`, `ShrBlocked` (frozen bytes: `vbytes_frz` has them, own.v:870), `OfRes`, `Moved`
  (junk bytes): exact bytes `= bπ` (constant);
- `Blocked`: as in §5.2;
- `GStructLty`: `bπ π = fill (pad) (bπ_j π at struct_goffsets)`, with the padding exact and the
  fields at `bπ_j`;
- `SumLty`: `enum_rest_at b1 b2` exact, the payload at `bπ_p`;
- `UnionFieldLty`: `union_rest_at b1 b2` exact, the field at `bπ_f` (B6 ties `b1 b2` to `x.1`);
- `UniqLty` and `OwnPtrLty` in Owned mode: the **pointer bytes** (`ptr_vcell`: canonical from
  `l'` and `prfn_pmeta r'`). The pointee is another region: its child is `ltype_own_gcp`, with
  the bytes existential;
- slice nodes: the elements at `j * size`; `ConcatLty`/`AsSliceLty` concatenate.

Lemmas:
- **`ltype_own_bown`**: `ltype_own_gcp c v lt (Owned m) p r d g tid l ⊣⊢ ∃ bπ, ltype_bown c v lt m p r bπ d g tid l`.
  Proved by induction on `lt`, with the exact split and join of §5.2. About 400 lines. This is
  what lets the existing 272 uses of `ltype_own_cp`/`ltype_own_gcp` stay.
- **`ltype_bown_obs`** (§4.3).
- **Contexts.** `pctx_bown K βK` for the steps between the hole and the innermost `PUniq`
  (`pctx_uend`, pctx_acc.v:183):
  - a struct step holds its padding and the other fields' bytes;
  - enum and union steps hold their rest;
  - `POwn` and `PUniq` steps cut the region.
  - The plug law is `pctx_bown K βK ∗ ltype_bown hole bh ⊣⊢ ltype_bown (pctx_plug K hole) (pctx_bplug K βK bh)`,
    the byte analogue of `lty_rfn_plug` (lpath.v:1417). About 300 lines.
- **Closers.** `cpd_rebody` (ltype.v:3251), `cpd_rebody_gen` (pctx_acc.v:761), `pctx_gcloser`
  (829), `pctx_vcloser` (1377) and `pctx_vfcloser` (1403):
  - at opening, they fix `βK` (the context's bytes do not change during an access);
  - at closing, they get the new hole as `ltype_own_gcp` and destructure `∃ bh` with
    `ltype_own_bown`;
  - they set `wπ' := λ π, (prfn_den_b r' bπ' π, (bπ' π, cell))` with `bπ' := pctx_bplug K βK bh`;
  - `pc_upd` comes from `ltype_bown_obs`.
  - **Their statements stay** *(expected)*. The statements of the `uniq_util.v` closers that
    take the controller as a parameter (`uniq_gbody_triv_close`, uniq_util.v:1389:
    `(∀ π, (wπ π).1 = vπ x π) → …`) change from "given `wπ`" to "there is a `wπ` with this `.1`,
    whose bytes are those of the payload". That affects 39 uses in 4 files (uniq_util.v 27,
    ltype.v 5, place_puniq.v 5, gmb_uniq.v 2). The bytes are timeless, so they can be taken
    from under the `▷` *(expected)*.

### 5.4 Producers and consumers of the byte equalizer
- **Lender.**
  - `uniq_lender_unblock` (uniq_util.v:1578) also gives `∃ fbs, rfbytes_at … fbs` and, in the
    ghost layer, `▷ ((λ π, (π (uniq_prvar x₀ ξi)).2.1) :== λ _, fbs)`. It is composed through
    the controller as `uniq_ctrl_eqz_fst` (uniq_util.v:1169); a `uniq_ctrl_eqz_snd` is new.
  - `uniq_lender_settle` (1602) follows.
- **Reborrows.**
  - `uniq_body_reborrow` (uniq_util.v:2200) and `uniq_restored`: the restored outer body copies
    the reborrow's state *and* takes `bπ := PlaceGhostB x ζi`.
  - The place-level reborrows that create `Blocked` leaves (place_puniq.v, 6 uses of the
    settle lemmas) put the byte equalizer of the settle into the inheritance.
  - `uniq_body_reborrow` gains the conjunct `⟨π, pbrel …⟩` (B2), next to its metadata conjunct.
- **Transforms.** `uniq_body_transform_dep/_gen/_lazy` (uniq_util.v:1996–2146) relate an old
  borrow at `l` to a new one at `l'` (interface.md: `∀ w', rfbytes ty' … l' w' ={lazyB}=∗ ∃ w,
  rfbytes ty … l w ∗ RB w' w`).
  - They get a byte map `fb : list fbyte → list fbyte` in the exact form
    (`rfbytes_at … w' fbs' ={lazyB}=∗ rfbytes_at … w (fb fbs')`).
  - The old variable is resolved to `(fp v, fb bs)`.
  - Every current caller (unsizing an array to a slice, the struct tail) is byte-preserving,
    `fb = id` *(expected)*.
- **Shares.** `proph_idx_bor_gen_resolve_share(_rsv)` (util/proph_bor.v:787; typing/place_res_rslv.v:45)
  resolve to the frozen bytes (`vbytes_frz`), which are exact.
- **Cells.** `pcell_borrow.v`, `gmb_uniq.v` and `lifetime/guarded_bor_proph.v` build bodies over
  cell contents. `gcont_c` (gcont.v:150) gives the exact bytes.
- **The loan layer** (util/proph_bor.v) is generic in `P` and should not change *(expected)*.

### 5.5 What does not change
- `prfn`, `place_rfn`, `lty_rfn`, `pctx_rfn`, the plug laws on refinements and `PlaceGhost`.
- Every rule statement of the place layer.
- `uniq_bor_future`, `uniq_resolve`, `tctx_drop_vplace_uniq`, all before U-1 (b).

## 6. Effect on public statements and examples (before unions)

- **`uniq_bor_future`**: 111 uses (72 in examples, 39 in the library), 15 in interface.md.
  **None change** under B1 (b). Under B1 (a), every use either changes type or needs the
  redefinition trick, and the 56 library `(vπ x π).2`/`.2 =` lines change.
- **Changed statements** (all in the uniq or place infrastructure, none of them a typing rule):
  - `uniq_cellₛ`, `uniq_cell`, `cell_d/g/γ`;
  - `pc_cstr` (interface.md, Prophecies);
  - `uniq_body_reborrow` (one more conjunct);
  - `uniq_gbody`, `cpd_body`, `leaf_contents`, `leaf_root_b`, `blocked_owned`, `rblocked_owned`
    (the byte state);
  - `uniq_lender_unblock`/`_settle`, `owned_bytes_unblock` (the byte equalizer);
  - `uniq_gbody_triv_close(')`;
  - `uniq_body_transform*` (the byte map);
  - `cpd_unfold_uniq_gen`/`cpd_fold_uniq_gen` (ltype.v:4672, 4721);
  - `proph_idx_bor_gen_resolve_share_rsv`.
  - `cpd_rebody(_gen)` and the closers lose the D-CP1 metadata premise if B2 (a) is taken, or
    keep it *(expected)*.
- **New**: `fbytesₛ`, `uniq_bor_fbytes`, `PlaceGhostB`, `pbrel`, `pbrel_repr`, `ltype_bown`,
  `ltype_own_bown`, `ltype_bown_obs`, `pctx_bown`, the exact-bytes predicates.
- **Examples**: unchanged.

## 7. Unions: U-1 (b) on top (decision B4)

### 7.1 The change
- `proph_interp (unionₛ UL 𝔄l) := list (list fbyte) * plist (λ 𝔄, option 𝔄) 𝔄l`, and
  `vπ (cs, os) π := (cs, pmap … os)` (syn_type.v:156, 480).
- `prfn_den_b`: an unfolded union node at offset `o` in the region (`inr s`) denotes
  `(union_chunks chs (list_slice o size (bπ π)), psum_ponly (prfn_den_b …) s)`. The offset is
  computed along the refinement, by `struct_goffsets`, `enum_offset`, `union_offset` and `j * size`.
  Other nodes are as in `prfn_den`.
- Lemma `prfn_den_b_nounion`: `prfn_nounion r → prfn_den_b r bπ = prfn_den r`. Most generic
  lemmas then keep `prfn_den`. Only those that can meet an unfolded union below `&uniq` use
  `_b`: the closers, `cpd_unfold/fold_uniq_gen` and the union fold-back.
- **Lender fold** (union case of `ltype_owned_bytes_unblock_gen`, ltype.v:4258). The folded value
  is `(cs_actual, ponly i (Some y'))`. Its chunks are equated to the denotation by the byte
  equalizer `bπ :== λ _, fbs` of §5.4. This replaces the U-1 (a) argument "any chunks work"
  (unions.md §5.5).
- **R2/R3 below `&uniq`** (`cpd_unfold_uniq_gen`/`cpd_fold_uniq_gen`).
  - At R2, the denotation of the new structured refinement reads the chunks of the bytes. They
    are the chunks of the leaf's `x` (`ufield_ok` by coverage), so the controller value does
    not jump *(expected)*.
  - At R3, the chunks of the folded value are `cs_actual`, and `pc_upd` holds by the byte
    state.
- `pbrel` for a union adds the chunk ranges (§4.1).

### 7.2 Restrictions with a flat byte state (B5 (a))
The union node's chunks must be in the region of the body whose equation mentions them.
- **R2/R3 below `&uniq`** need the union in the referent region of the innermost borrow. A new
  side condition `PctxRegion K` says there is no `POwn` or `PUniq` step between the innermost
  `PUniq` and the hole. A union inside a box inside a borrow is read and written with leaf rules
  instead: U-6 (place_union.v:410) and a new leaf read rule for a field of an `OfTy (union_ty …)`
  leaf, which is about +150 lines.
- **Nested current values.** The denotation of an outer body contains the current refinement of
  a nested borrow (`prfn_den (inr (l', r', ξi)) = (prfn_den r' π, …)`, lstate.v:212). If `r'`
  has an unfolded union, the outer equation would need the inner byte state.
  - Forbid it: `lty_uok` (ltype.v:3424) gets `UniqLty lt' _ ⇒ lty_nounion lt'` at nested
    positions (a new ukind `UNested`, or a flag).
  - In practice `(**b).a` with `b: &mut &mut U` goes through a reborrow `&mut **b` first.
- **Partial resolution** with an unfolded union.
  - `tctx_drop_vplace_uniq` keeps its statement under `lty_nounion lt`, which is solved by
    computation. Every current example satisfies it: set_a_mut resolves after R3.
  - A general form `tctx_drop_vplace_uniq_b` takes `∀ bπ, lty_bok lt (uniq_bor_current x.1) x.2 [] bπ → uniq_bor_future x.1 π = prfn_den_b (lty_rfn …) bπ π → post`.
    `lty_bok` is the knowledge the owner has of the byte state:
    - at blocked leaves, the region is `PlaceGhostB`;
    - at union rests, `x.1` outside the field (B6);
    - at unblocked leaves, any bytes with `pbrel_repr` of the current value.
  - `get_a_mut` needs the general form.

With B5 (b) (a region tree) none of these restrictions is needed. The byte state becomes a
`btree`: the referent bytes, plus a `btree` per `OwnPtrLty` pointee and per nested-borrow
referent (its *current* bytes, set by the same closers that update the inner body). This costs
about +600 lines more, and adds the risk of keeping the outer copy of the inner bytes consistent
with the inner body: the closers update both, as they already update both refinements.

### 7.3 Rest preservation (decision B6)
- Tie `union_rest_at b1 b2` (ltype.v:635) to the spec value: `b1 ++ … ++ b2` agree with the
  chunks of `x.1` outside field `i`. They do not change while the union is unfolded: `union_put`
  keeps `x.1` (union.v:521) and field writes do not touch the rest.
- R2 is unchanged: at unfold, the chunks of the leaf are the bytes.
- R3 becomes
  `∀ z fb, entry i = Some z → pbrel_syn z fb → post (pctx_set K x (union_merge x.1 i fb, ponly i (Some z)))`.
  R4 and U-6 (place_union.v:410) change likewise.
- This is independent of the prophecies. It is needed for the U-1 (b) specs to say anything
  beyond "valid".

### 7.4 Examples (typing/examples/union.v)
- `set_a_mut_type` (union.v:339) changes from `uniq_bor_future m π = ponly 0 (Some x)` to
  `= (union_merge cs₀ 0 fb, ponly 0 (Some x))` for the `fb` of R3. `set_b_mut_type` (union.v:393)
  changes likewise.
- `reborrow_a_type` (union.v:278) gets the chunks.
- New: `get_a_mut_type`, `fn get_a(u: &mut U) -> &mut u32 { &mut u.a }`, with spec
  `uniq_bor_future u π = (union_merge cs₀ 0 (uniq_bor_fbytes r π), ponly 0 (Some (uniq_bor_future r π)))`.
  This is the flagship example of byte prophecies.
- New: a caller that writes through `r` after `get_a_mut` and reads `u.b`. That needs the
  transmute read (unions.md §6 item 2), so it only states the chunks.
- Other examples: unchanged (`lty_nounion` by computation).

### 7.5 The bytes-only alternative (B4 (a))
Keep U-1 (a). A client reads the chunks of a borrowed union from
`union_chunks (uniq_bor_fbytes u π)`.
- Advantages: no `prfn_den_b`, no restrictions of §7.2, and the flat byte state suffices.
- Costs:
  - `pbrel` has no chunks (§4.1), so the resolution rules must give the byte fact themselves.
    `uniq_resolve` (uniq_bor.v:307) gets `∧ brel_cur (fst …) (uniq_bor_fbytes x π)` ("the final
    bytes represent the current value") and `tctx_drop_vplace_uniq` gets a byte conjunct.
    Specs get noisier.
  - The final *value* of `&mut U` keeps no chunks.

## 8. Staged implementation plan

Each stage ends with a clean full build (about 1150–1750 s), a commit and an interface-report
update. Stages P0–P2 give byte prophecies without changing unions, and can be merged alone.

| stage | contents | size | days | risk |
|---|---|---|---|---|
| **P0** syn layer | `fbytesₛ` in every fixpoint of syn_type.v; `uniq_cellₛ` with bytes, `uniq_cell`, `cell_*`, `uniq_cell_tyi`, `uniq_bor_fbytes`, `PlaceGhostB`; `pbrel`, `pbrel_repr` (all cases), `pbrel_used`, `pbrel_iso`, `pbrel_inhabited` | +550 | 1–1.5 | low–medium: the `frepr` inversions at tuples, enums and unions (int case done in scratch) |
| **P1** uniq/loan layer | `pc_cstr` with `cell_brel`; exact bytes (`fbytes_at`, `rfbytes_at`, `gcont_c` splits); byte state in `uniq_gbody`/`cpd_body`/`leaf_contents`/`(r)blocked_owned`; `triv_open/close` (39 uses); lender unblock/settle with the byte equalizer; reborrow/restored; transforms with `fb`; shares; pcell/gmb bodies | +950/−250 | 2–3 | medium: many small proofs (uniq_util.v alone has ~120 body sites) |
| **P2** place layer | `ltype_bown`, `ltype_own_bown`, `ltype_bown_obs`; `pctx_bown` and its plug law; closers (`cpd_rebody(_gen)`, `pctx_gcloser/vcloser/vfcloser`); `owned_bytes_unblock` with the byte equalizer (incl. `fields_bytes_unblock`, `slice_bytes_unblock`); blocked-leaf producers in place_puniq.v; shares in place_share.v/place_res_rslv.v | +2,300/−400 | 4–6 | **high**: the equivalence lemma over 15 constructors (`hmap_lastb`, tails, slices), the closers |
| **P3** U-1 (b) | `proph_interp`/`vπ` of `unionₛ`; `prfn_den_b`, `prfn_nounion`, `prfn_den_b_nounion`; union fold-back by the byte equalizer; `cpd_unfold/fold_uniq_gen` at `_b`; `PctxRegion`, `lty_uok` nested restriction; `tctx_drop_vplace_uniq_b`, `lty_bok`; union leaf read rule | +700/−200 | 1.5–2.5 | medium–high: the controller jump at R2 (§7.1), `lty_bok` |
| **P4** rest preservation, examples | `union_rest_at` tied to `x.1`; R3/R4/U-6 statements; union.v examples incl. `get_a_mut_type`; interface manifest | +450 | 1–1.5 | low–medium |

Total: about +4,950/−850 lines, 10–14.5 working days.
- With B5 (b) (the tree): +600 lines and +1–1.5 days in P2/P3.
- With B2 (b)/(c): −1 to −1.5 days.
- Alternative B1 (d) instead of everything: about +1,100 lines, 2.5–3.5 days. The parts are the
  β variable at R2, its resolution at R3, at pre-resolution and in the fold-back, U-1 (b) in
  syn_type.v, and P4.

## 9. Decisions for the user

The default is marked **(rec)**: it is what "use your recommendations" selects.

**B1. Representation of the byte prophecy.**
- (a) A pair in `proph_interp (uniq_borₛ 𝔄)`.
- **(b) (rec)** A bytes component in the prophecy variable (`uniq_cellₛ`). `proph_interp`, `vπ`
  and `uniq_bor_future` are unchanged, and `uniq_bor_fbytes` is added.
- (c) A second variable per borrow.
- (d) No `&uniq` change: a chunk variable per unfolded union node. This is about a quarter of the
  cost, and loses the link between chunks and the field reborrow's final bytes during the
  lifetime.

(b): no public statement changes; (a) and (c) cost more for nothing more.

**B2. The constraint.**
- **(a) (rec)** The full `pbrel` (§4).
- (b) Length and metadata only.
- (c) None.

(a) is what makes the final chunks represent the final field value during the lifetime.

**B3. Where the actual bytes are tracked.**
- **(a) (rec)** A byte state, existential in the body, tied by `ltype_bown` with
  `ltype_own_gcp ≡ ∃ bπ, ltype_bown`. The rule statements are unchanged.
- (b) Bytes in the refinements (`PlaceIn x bs`): impossible on the owner side (`lty_rfn` has no
  bytes), unless the type contexts carry byte maps that every write updates.

**B4. Unions on top.**
- **(b) (rec, the user's direction)** U-1 (b): chunks in the prophetic interpretation, read from
  the byte state.
- (a) Keep U-1 (a); chunks only through `uniq_bor_fbytes`, with byte conjuncts in
  `uniq_resolve`/`tctx_drop_vplace_uniq`.

**B5. Shape of the byte state.**
- **(a) (rec)** Flat (the referent region), with the restrictions of §7.2: `PctxRegion` for
  R2/R3 below `&uniq`, no unfolded unions in nested referents, and a leaf read rule.
- (b) A region tree: no restrictions, +600 lines and a consistency risk.

Take (b) later if a use appears.

**B6. Rest preservation in R3/R4/U-6** (`union_rest` tied to the spec chunks).
- **(a) (rec)** Yes: without it U-1 (b) specs say only "valid".
- (b) No.

**B7. The syntactic type of the bytes.**
- **(a) (rec)** A new leaf constructor `fbytesₛ`.
- (b) Encode with existing constructors (`listₛ (sumₛ positiveₛ (optionₛ (Zₛ * optionₛ positiveₛ)))`),
  with an isomorphism at every use.

**B8. Byte-cell names in the prophecy.**
- **(a) (rec)** Fancy bytes as pinned by `gcont_c`. The names are arbitrary but fixed, since
  `gfb (inl _) = True` and the registry is local. This keeps the cell positions for cells in
  unions (U-2).
- (b) Erased bytes (`fb_erase`, or `list (option abyte)`): simpler `pbrel` for cells, but cell
  positions are lost. The user asked for fancy bytes.

**B9. Partial resolution with an unfolded union below the resolved borrow.**
- **(a) (rec)** Keep `tctx_drop_vplace_uniq` under `lty_nounion`, and add the general form
  `_b` with `∀ bπ, lty_bok …`.
- (b) Disallow it (fold first). This loses `get_a_mut`.

**B10. Staging.**
- **(a) (rec)** P0–P2 on one branch, merged on its own (byte prophecies, no union change); then
  P3–P4 on a second branch.
- (b) Everything on one branch.

If the user says "use your recommendations": B1 (b), B2 (a), B3 (a), B4 (b), B5 (a), B6 (a),
B7 (a), B8 (a), B9 (a), B10 (a). The cost is as in §8 (about 10–14.5 days). If the cost is too
high for the benefit (the gain for clients today is only in specs of `&mut` to unions), B1 (d)
gets U-1 (b) and rest preservation in about 3 days. It can later be replaced by the full design.

## 10. Implementation

### 10.1 Outcome of P0 (syn layer)

Branch `byteproph-p0`, merged into `memory-model` (see the merge commit).

New definitions and lemmas:
- `fbytesₛ` (prophecy/syn_type.v): the last constructor of `syn_type`. `~~fbytesₛ`,
  `proph_interp` and `abstracted_syn_type` are `list fbyte`, `vπ`/`syn_abstract` are the
  identity, `ξl = []`, `syn_meta` is the default `plain_meta zst_mty` (the type is zero-sized).
- `uniq_cellₛ 𝔄 := 𝔄 * (fbytesₛ * (positiveₛ * (positiveₛ * positiveₛ)))`, now defined before
  `vπ`, and `uniq_cell_dflt v := (v, ([], (1, (1, 1))))`, the witness of inhabitedness. The
  inline copies of the cell type in `vπ`, `ξl` and `blockedπ` are written with them.
- `uniq_bor_fbytes m π := (π (uniq_prvar (uniq_bor_current m) (uniq_bor_ξi m))).2.1`
  (typing/uniq_util.v), next to `uniq_bor_future`.
- `PlaceGhostB x₀ ζi := λ π, (π (uniq_prvar x₀ ζi)).2.1` (typing/lstate.v).
- `uniq_prvar_app_irrel_fbs` (the bytes analogue of `uniq_prvar_app_irrel`).
- New file prophecy/pbrel.v: `fbs_decode`, `pfields`, `pvariant`, `pbrel`, the unfolding lemmas
  `pbrel_gstruct`/`pbrel_enum`, the generic lemma
  `pbrel_repr : reg_wf R → syn_fval x = Some fv → frepr R (syn_vmty x) fbs fv → pbrel (vπ x π) fbs`
  (all syn types, by `fix` on the syn type, inverting `frepr` with `frepr_lift`,
  `frepr_field`, `frepr_payload`, `frepr_tuple_inv`, `frepr_enum_inv`), and its corollary
  `pbrel_fbytes : reg_wf R → syn_fbytes R x fbs → pbrel (vπ x π) fbs`. Helpers: `gstruct_vmty`
  (the value-dependent MiniRust type of a struct is a tuple whose field types are those of
  the fields, or `never_mty`), `ptr_val_Some`, `syn_fval_enum_Some`, `syn_fval_enum_inr`.

Changed statements:
- `uniq_cellₛ` (one more component), `uniq_cell x d g γ := (x, ([], (enc d, (enc g, γ))))`: the
  current value of the variable has no bytes (only its prophecy has them), so the signature of
  `uniq_cell` is unchanged; `cell_d`, `cell_g`, `cell_γ` read `c.2.2.1`, `c.2.2.2.1`, `c.2.2.2.2`;
  `vπ_uniq_cell` and `uniq_cell_dep(_rev)` have the extra `[]`.
- `uniq_cell_tyi x₀ := uniq_cellₛ 𝔄 ↾ to_inh_syn_type (uniq_cell_dflt (vπ x₀ inhabitant))`.
- Deleted: `uniq_cell_surj` (false with the bytes component; its three uses unfold
  `uniq_gbody` instead). The proofs of the `*_retarget` lemmas and of `uniq_prvar_app_irrel`
  use `uniq_prvar_irrel`.
- No rule statement changed. `uniq_bor_future`, `vπ`, `PlaceGhost`, `pc_cstr` are unchanged.

Deviations from §4.1:
- The pointer cases of `pbrel` (`thin_ptrₛ`, `at_thin_ptrₛ`, `uniq_borₛ`, `rptrₛ`) are stated by decoding
  (`fbs_decode m fbs (ptr_value …)`: plain bytes that decode to the pointer), not as the
  exact bytes `inr <$> encode_value …`. This avoids the canonicity lemma
  `decode_ptr bs = Some l → bs = encode_ptr l` (still not proved; it is *expected* to hold:
  `decode_ptr` requires the provenance of the first byte on every byte, minirust.v:1268).
  P2 needs it if the pointer bytes of `UniqLty`/`OwnPtrLty` nodes (`ptr_vcell`) are compared
  with `pbrel`.
- The union case of `pbrel` is only "plain bytes of the size of the union". The entries
  (U-1 (a)) are left to P3, which changes the prophetic value of unions anyway (U-1 (b)) and
  must strengthen this case (entries on the union bytes, chunks).
- The enum case does not require the bytes outside the payload to be plain, and the struct
  case leaves the padding free (as §4.1 says); `frepr` has more.
- `pbrel_used` (unions) is left to P3; `pbrel_iso` to the stage that changes the transforms
  (`uniq_body_transform*`), since its hypothesis depends on how they state the byte map;
  `pbrel_inhabited` is `pbrel_repr`/`pbrel_fbytes` with the actual bytes as witness.

### 10.2 Staging: P1 cannot be merged on its own (decision B11)

Found when starting P1. B10 was answered "merge P0, P1, P2 separately, each after a clean full
build". The split of §8 does not allow that for P1:
- The body of a borrow is either `uniq_gbody` or, while its referent is unfolded,
  `cpd_body` (`cpd_gbody`, typing/ltype.v:940). Every reborrow, rebody and fold closes with a
  back-map from the new body to the original predicate (`uniq_gbody`): `cpd_body_leaf`
  (uniq_util.v:1011), used by `cpd_rebody` (ltype.v:3157, 3286) and
  `cpd_fold_uniq_gen`/`cpd_unfold_uniq_gen` (ltype.v:4712).
- So if P1 puts the byte state into `uniq_gbody` (§5.1), `cpd_body` must carry it too (else the
  back-map fails), and `cpd_rebody(_gen)` must receive, with the new `cpd_contents`, a byte
  state tied to the new contents. At a structured refinement the leaf view of `cpd_contents`
  is the leaf blocked at `κp` (`norm_pat`), whose inheritance is built from the node; its
  bytes are those of the node, i.e. `ltype_bown`/`pctx_bown` and the byte equalizer of
  `owned_bytes_unblock`, which are P2.
- Likewise `pc_cstr` with `cell_brel` (P1) makes every controller update (`pc_upd`,
  including those of the place-layer closers) prove `pbrel` of the new bytes, which comes
  from `ltype_bown_obs` (P2).

So the P1 changes to the bodies and to `pc_cstr` and the P2 changes to the place layer can
only be built together. Options:
- **(a)** One stage P1+P2 on one branch (`byteproph-p12`), merged once after a clean full build;
  intermediate commits on the branch do not build. About +3,250/−650 lines, 6–9 days, high
  risk, in one merge.
- **(b) (rec)** Re-split along what builds:
  - P1′ (mergeable alone): the exact-byte infrastructure that changes no body: `fbytes_at`,
    `rfbytes_at`, `fbytes ⊣⊢ ∃ fbs, fbytes_at …` (`gcont_c_ex`), the split/join of `gcont_c` at
    tuple fields, enum payloads and union fields (§5.2, ~200 lines), `pbrel_iso`, the pointer
    canonicity lemma, and the byte-indexed interpretation `ltype_bown` with
    `ltype_own_bown` and `ltype_bown_obs` (§5.3) **stated and proved, but not yet used**,
    plus `pctx_bown` and its plug law. These are new definitions and lemmas only, so they
    build alone.
  - P2′ (one merge): everything that changes a definition: `pc_cstr` with `cell_brel`, the
    byte state in `uniq_gbody`/`cpd_body`/`leaf_contents`/`(r)blocked_owned`, the lender byte
    equalizer, reborrows/restored, transforms, shares, the closers and the blocked-leaf
    producers.
  This keeps the high-risk equivalence lemma (`ltype_own_bown`) in a stage that can be
  merged and checked alone, and makes P2′ mostly the rewiring of existing proofs.
- (c) P1 with a weaker body invariant (bytes only in `uniq_gbody`, `cpd_body` without them):
  not sound for the lender of an unfolded borrow, rejected.

The user chose **(b)** on 2026-11-13 (§10.3).

### 10.3 Outcome of P1′ (partial)

Branch `byteproph-p1`, merged into `memory-model` (see the merge commit). New definitions and
lemmas only; no existing statement changed.

- `decode_ptr_canon` (lang/minirust.v, with `le_digits_value`): the bytes that decode to a thin
  pointer are its encoding. **Fat pointers are not canonical**: the bytes of their metadata are
  an integer, whose provenance is free. Nothing needs canonicity, since P0 states the pointer
  cases of `pbrel` by decoding (§10.1).
- typing/uniq_util.v: `fbytes_at ty l fv fbs := ∃ x, ⌜ty_fval x = Some fv⌝ ∗ bytes_frz ty l x fbs`
  and `rfbytes_at` (at `vbytes_frz` and the metadata `pm`), with `fbytes_ex`/`rfbytes_ex`
  (`fbytes ⊣⊢ ∃ fbs, fbytes_at …`), `bytes_frz_pbrel`, `vbytes_frz_pbrel`, `fbytes_at_pbrel`
  (exact bytes are related to the prophetic value). The exact bytes are `bytes_frz`/`vbytes_frz`
  (own.v), which already existed, rather than `gcont_c`.
- New file typing/ltype_bytes.v (after ltype.v):
  - exact leaves `ofty_owned_at`, `rofty_owned_at`, `ofty_rel_b`, `rofty_rel_b`, `res_bleaf`,
    `moved_bleaf`; blocked leaves with a byte state `blocked_owned_b`, `rblk_owned_b` (the
    observation `⟨π, pbrel (place_rfn_den lr π) (bπ π)⟩` and an inheritance that returns exact
    bytes and `▷ (bπ :== λ _, fbs)` in the lazy update), shared-blocked leaves
    `shr_blocked_owned_b`, `rshr_blocked_owned_b` (the frozen bytes, guarded by
    `bytes_grd_at`/`vbytes_grd_at`, and an inheritance that returns the same bytes);
  - the nodes with a byte state: `ptr_bcell` (pointer bytes) in `uniq_bnode`, `own_bnode`,
    `res_bnode`; `struct_bnode`/`fields_bnode` (`struct_bytes offsets bπs pbs`: the fields'
    bytes written over the padding, `fill_fields`), with `pad_own_at`/`struct_vpad_at`;
    `sum_bnode`/`union_bnode` (`b1 ++ payload ++ b2`); `slice_bnode`, `array_bnode`
    (`elems_bytes`: the concatenation), `concat_bnode`, `asslice_bnode` (an array has no
    padding bytes);
  - the fixpoint `ltype_bown c v lt m p r bπ d g tid l`, which mirrors the `Owned m` cases of
    `ltype_own_gcp` (the pointee of a pointer keeps `ltype_own_gcp`: it is another region);
  - **`ltype_own_bown`**: `ltype_own_gcp c v lt (Owned m) p r d g tid l ⊣⊢ ∃ bπ, ltype_bown c v lt m p r bπ d g tid l`,
    for all place types, under the hypothesis `bown_leaf_hyp` (§10.4, item 1); `ltype_bown_own`;
  - the node laws `X_node_bown` (`X_node … ⊣⊢ ∃ bπ, X_bnode … bπ` given the children's laws),
    the forgetful leaf laws `*_b_forget`, and the leaf observations `ofty_rel_b_obs`,
    `rofty_rel_b_obs`, `blocked_owned_b_obs`, `rblk_owned_b_obs`, `shr_blocked_owned_b_obs`,
    `rshr_blocked_owned_b_obs`.

Not done in P1′ (left to P2′, see §10.4 for what they need): `ltype_bown_obs` for nodes,
`pctx_bown` and its plug law, the exact splits of `gcont_c`/`bytes_frz` at fields and payloads,
`pbrel_iso`.

### 10.4 Findings for P2′

1. **`ltype_own_bown` cannot hold with today's blocked leaves** (it was planned as provable in
   P1′, §10.2 (b)). A blocked leaf of `ltype_own_gcp` (`blocked_owned`, `rblk_owned`) gives
   back bytes without a byte equalizer and has no `pbrel` observation, so the direction
   `ltype_own_gcp → ∃ bπ, ltype_bown` fails there. P1′ proves the equivalence under
   `bown_leaf_hyp` (each of `blocked_owned`, `rblk_owned`, `shr_blocked_owned`,
   `rshr_blocked_owned` implies `∃ bπ, …_b … bπ`). P2′ redefines the four leaves as
   `∃ bπ, …_b … bπ`, so the hypothesis holds by definition and is dropped.
2. **Shared-blocked leaves are not "exact bytes" today** (§5.3 says "`ShrBlocked`: frozen bytes,
   exact"). The guard freezes some `fbs`, but the inheritance gives back `ofty_owned`, whose
   bytes are any bytes that represent `x` (the provenance of the bytes of an integer is free).
   So P2′ must also change `shr_blocked_owned`/`rshr_blocked_owned` (the inheritance returns the
   frozen bytes, `shr_blocked_owned_b`) and their producers, the shares of place_shr.v and
   place_share.v (§5.4 lists only "Shares" of `proph_idx_bor_gen_resolve_share`). The same
   holds for the `PatShrBlocked` case of `view_leaf` if a resolved place is ever folded back
   below a unique borrow (today `lty_uok` forbids it). This is extra work, not a decision.
3. **Unblocked leaves at a prophetic refinement have no `pbrel` observation.**
   `place_rfn_rel (PlaceProph x₀ f) x = ▷ (f :== vπ x)` is an equalizer, which needs the tokens
   of `x`'s variables, so `⟨π, pbrel (f π) fbs⟩` does not follow from the exact bytes of `x`.
   §4.3 ("an unblocked leaf: `pbrel_repr`") holds only for `PlaceIn` leaves. The refinements
   computed by `lty_rfn` have `PlaceIn` at every unblocked and shared-blocked leaf and
   `PlaceGhost` at blocked ones, and the closers re-establish bodies at such refinements, so
   `ltype_bown_obs` can be stated for `r = lty_rfn lt x ζm q`, `p = lty_pat lt`, `c = false`
   *(expected to suffice)*. If a closer needs a general refinement, the fix is to add the
   observation to unblocked prophetic leaves (`leaf_owned`'s unblocked case), obtained at
   unblocking from the blocked leaf's observation and the (constant, token-free) byte
   equalizer.
4. **`ltype_bown_obs` at nodes needs more than §4.3 says.**
   - Pure lemmas: `pbrel_length` (the length of related bytes), the fields of
     `lm_vmty (syn_meta (gstructₛ L u 𝔄l)) pm` against `struct_goffsets` (for `struct_bytes`,
     with `list_slice_fill_fields` and `struct_fields_disjoint`), the discriminant of an enum
     from `enum_rest_ok` and a related payload (`enum_rest_discr` needs `enum_reads_def`), the
     plainness of related union fields, and arrays (`AsSliceLty`: the tuple of an array
     against `j * size`).
   - Pointer nodes: `pbrel` of `uniq_borₛ`/`at_thin_ptrₛ` needs
     `sem_pmeta (prfn_den r' π) = prfn_pmeta r'` for the pointee's refinement. For a sized
     pointee it is trivial; for an unsized one (a nested `&mut [T]` or a box of a slice) it is
     the metadata obligation of D-CP1, which the place layer threads as a premise
     (`solve_prfn_sem`). *Recommendation*: `ltype_bown_obs` takes the same premise for each
     pointer node of the region (a `Forall` over the pointer nodes, solved by computation as
     today), rather than storing the observation in the node.
   - Moved-out leaves have junk bytes: `ltype_bown_obs` needs `lty_uok` (no `Moved`, `OfRes`,
     `ResUniqLty` below a unique borrow).
   About +450 lines.
5. **Transforms are not all byte-preserving** (§5.4: "every current caller … `fb = id`
   *(expected)*" is false). typing/pptr.v and typing/rptr.v transform a borrow of the
   zero-sized `points_to_ty` into one of its pointee (old bytes `[]`, so `fb := λ _, []`);
   only typing/unsize_uniq.v (array to slice) is byte-preserving. Also the old controller of
   `uniq_body_transform_dep` is `uniq_cell_dflt (fp c.1)`, whose bytes are `[]`; it must become
   `(fp c.1, (fb c.2.1, …))`. So the transform lemmas take `fb` with the hypothesis
   `∀ v bs, pbrel v bs → pbrel (fp v) (fb bs)`, proved per caller (trivial for the ZST case;
   `pbrel_iso` for array to slice). Not a decision.
6. `pctx_bown` and its plug law mirror `pctx_gown` and `ltype_own_gplug` (lpath.v:1977, 2110):
   about +300 lines, as estimated. The exact `gcont_c` splits are the exact analogues of
   `gcont_tuple`/`gconts_union` (own.v:114, 139), about +150 lines; their form is best fixed
   by their use in `cpd_unfold_uniq_gen`/`cpd_fold_uniq_gen`.

No item above changes a rule statement. Item 3 is a decision only if its *(expected)* fails.

### 10.5 Status of P2′, session by session (branch `byteproph-p2`)

P2′ is one merge (B11 (b)); the branch is **not** merged. Status after the second session
(2026-11-13): it builds up to and including `util/proph_bor.v`,
`lifetime/guarded_bor_proph(_tests).v`, `typing/uniq_util.v`, `typing/uniq_bor.v`,
`typing/gmb_uniq(_tests).v` and `typing/pcell.v`. `typing/ltype.v` has the new definitions
(item 7 below) and elaborates (`make …/ltype.vos`) up to line ~3779; its proofs from
`cpd_rebody` (~3524) on, and every file after it, are not adapted. No `Admitted`, **no axiom
beyond `functional_extensionality_dep` and `eq_rect_eq`** (`classic` is gone, item 5).

**Done.**
1. `typing/uniq_cmra.v`: `pc_cstr x v := cell_smeta v = cell_pmeta x ∧ cell_brel (cell_pmeta x) v`.
   `cell_brel pm v` is `pbrel v.1 v.2.1 ∨ ¬ cbrel_inh pm` at the shape `prodₛ 𝔄 (prodₛ fbytesₛ _)`
   of `uniq_cellₛ 𝔄`, `True` otherwise; `cbrel_inh pm := ∃ (a: 𝔄) fbs, sem_pmeta a = pm ∧ pbrel a fbs`.
   **Deviation from §4.1** (not a decision: forced): without the guard `¬ cbrel_inh pm` the
   constraint of a variable can be uninhabited, and then it does not determine the metadata;
   `pc_cstr_inj` (seven uses: the lenders, the reborrow, the transforms) needs it, and the
   alternative, `proph_obs_sat`, needs `prophN` in masks (`NllftUsr`) that do not have it.
   (The first session's `pc_cstr_inh`, which used `Classical_Prop.classic`, is replaced, item 5.) Clients get the
   relation with `pc_cstr_brel` from any witness of `cbrel_inh` (e.g. the bytes of the referent
   at the creation of the borrow; for `u32`, the bytes of `0`). New: `pc_cstr_uniq_intro`,
   `pc_cstr_brel`, `pc_cstr_uniq_meta`; `pc_cstr_vπ`/`pc_upd_vπ` take a `cell_brel` hypothesis.
2. `util/proph_bor.v` (all generic in `P`, as expected, but four statements change):
   - `proph_loan ξ x := ∃ wπ, .VO[ξ] x ∗ .PC[ξ] x wπ` (`proph_loan_intro` takes a witness of the constraint, item 5); the
     loan's controller is no longer `vπ x` (whose bytes are `[]`). `proph_loan_unfold` changes.
   - `proph_idx_bor_gen_map`: the map hypothesis `∀ v, pc_cstr y v → pc_cstr x (fπ v)` is given by
     the transformation callback, after opening (it needs the inhabitedness from the new bytes).
   - `proph_idx_bor_gen_resolve_share`: `Pin` chooses the prophecy `wπ0` the variable is resolved
     to (with a property `Ψ`, its dependencies and the constraint), `P0` is indexed by `wπ0`, the
     result is `∃ wπ0, ⌜Ψ wπ0⌝ ∗ ⟨π, π ξ = wπ0 π⟩` (the frozen bytes are in `wπ0`).
   - `proph_idx_bor_gen_reborrow`: **non-atomic** (a guard `G` for `@[κ']`, returned), the
     reborrow starts at the controller prophecy of the original borrow (so its bytes are those of
     the contents), the initial `R` is at a given `wζ` satisfying the constraint, and the way back
     gets `∃ κ'', κ' ⊑ κ'' ∗ [†κ'']` (`llftl_bor_acc_guarded_dead`). With the atomic access the
     controller of `ζ` cannot be set after opening, and before opening its bytes are unknown.
   - `proph_bor_tok_share_gen` also returns `∃ wπ, @[κ' ⊓ κ] &&{↑NllftG; 1}&&> Φ wπ` (the
     controller part is frozen), so that frozen bytes can stay with the controller.
3. `typing/uniq_util.v` (the byte state of §5.1, with `bπ := λ π, (wπ π).2.1`, not an
   existential):
   - New: `place_rfn_brel lr bπ x fbs` (the **joint** equalizer `(den lr, bπ) :== (vπ x, fbs)`;
     for `PlaceIn x'`: `x = x'` and `bπ :== λ _, fbs`), `place_rfn_brel_rel/_eqz`,
     `place_rfn_rel_brel`, `ofty_gho_b` (the ghost part with `place_rfn_brel`), `blocked_owned_b`
     (moved here from `typing/ltype_bytes.v`, with `ofty_gho_b`), `blocked_owned := ∃ bπ,
     blocked_owned_b …` (the first of the four leaves of §10.4 item 1), `blocked_owned_b_intro`,
     `fbytes_at_rfbytes_at`, `rfbytes_at_fbytes_at`, `vbytes_frz_fval`, `rfbytes_at_vbytes_frz`,
     `rfbytes_at_pure`, `rfbytes_at_same/_thin_ptr`, `fbytes_at_same`, `ofty_gho_b_ne/_iff`,
     `uniq_payload_at` (exact payload) with `_ex`, `_ex_later`, `_at_payload`, `_at_intro_later`,
     `_at_run`, `_at_force`; `uniq_cellπ x fbs d g γ` (the controller prophecy of a trivial
     state) with `uniq_cellπ_dep`, `pc_cstr_cellπ`, `uniq_pc_upd_cellπ`; `uniq_ctrl_eqz` (joint
     composition through the controller), `uniq_eqz_fst`, `uniq_ctrl_eqz_fst` (value only, given
     bytes related to the value); `uniq_constr_brel`, `cbrel_inh_pbrel`;
     `uniq_gbody_triv_open_at`, `uniq_gbody_triv_close_ex` (the new form of the trivial close:
     the controller is `uniq_cellπ x fbs …` for the bytes of the payload, under `◇`).
   - Changed definitions: `rblocked_owned ty pm α lr bπ` (pbrel observation, exact bytes and
     `ofty_gho_b` in the inheritance), `leaf_root_b … fv bπ` (unblocked: `∃ fbs, ⌜∀ π, bπ π = fbs⌝ ∗
     rfbytes_at …`), `leaf_contents … p r bπ d g`, `uniq_gbody`, `cpd_contents … node p r bπ`
     (`node` takes the byte state), `cpd_body`.
   - Changed statements: `rblocked_owned_intro`, `blocked_owned_rblocked`,
     `rblocked_owned_blocked`, `leaf_owned_root_b` (`∃ bπ`), `leaf_root_b_owned`,
     `leaf_contents_*` (byte state; `_unblock(_at)` give exact bytes and `ofty_gho_b`),
     `leaf_contents_intro` (`∃ bπ`), `cpd_contents_payload` (exact payload, byte state `λ _, fbs`),
     `leaf_contents_triv`, `uniq_gbody_triv_open'/close'/close/iff` (exact bytes),
     `uniq_body_acc_keep` (exact bytes out and back), `uniq_gbody_thin_ptr`/`uniq_body_thin_ptr`
     (hypothesis on `vbytes_frz`), `uniq_pc_upd` (an observation of the metadata and `pbrel` of
     the new controller), `uniq_pc_upd_rfn` (with the new byte state), `uniq_lender_unblock`
     (exact bytes, `place_rfn_brel (PlaceGhost x₀ ξi) (PlaceGhostB x₀ ξi) x fbs`),
     `uniq_lender_settle` (the same, with `vbytes_frz`), `uniq_gbody_map(_dep)`,
     `uniq_body_transform(_dep/_gen/_lazy)` (the byte map `fb` with `Hfb: ∀ v bs, pbrel v bs →
     pbrel (fp v) (fb bs)`, the way back for exact bytes `rfbytes_at … fbs' ={lazyB}=∗ ∃ w,
     rfbytes_at … (fb fbs') ∗ RB w' w`; the old controller is `(fp c.1, (fb c.2.1, …))`),
     `uniq_body_reborrow` (a guard for `κ'`, and `⟨π, pbrel (π ζ).1 (π ζ).2.1⟩`; it first reads the
     bytes of the contents with `proph_idx_bor_gen_acc_idx_keep`), `uniq_restored_settle` (value
     equalizer as before; the restored body copies the reborrow's contents with their bytes, so
     no byte equalizer of `ζ` is needed there).
   - Deleted: `uniq_pc_upd_vπ` (false: the bytes of `vπ (uniq_cell …)` are `[]`), the old
     `uniq_ctrl_eqz_fst` (its section had bytes `[]`).
4. `typing/uniq_bor.v`: the structural share of `&uniq` keeps the frozen bytes with the
   controller (`Φ`) and builds the shared bytes from the guard; new
   **`uniq_own_future_fbytes`**: `cbrel_inh (syn_pmeta (uniq_bor_current b)) → … ⟨π, pbrel
   (uniq_bor_future b π) (uniq_bor_fbytes b π)⟩` (the lemma for the example).

5. **`classic` eliminated** (second session). The guard `¬ cbrel_inh pm` stays, but nothing
   needs every constraint to be inhabited any more:
   - `pc_cstr_inh` is replaced by `pc_cstr_inh_nn : ¬ ¬ ∃ v, pc_cstr x v` (constructive), and
     `pc_cstr_inj` is proved from it with the decidability of `ptr_meta` equality.
   - `proph_loan_intro` takes a witness `(∃ v, pc_cstr x v)`; `pc_cstr_uniq_inh :
     cbrel_inh (syn_pmeta x.1) → ∃ v, pc_cstr x v` gives it for a borrow (from the bytes of the
     referent, `cbrel_inh_pbrel`), `pc_cstr_inh_vπ` for types without a byte constraint (the
     tests).
   - The transformations cannot give a witness before they open the old borrow (the bytes of
     the new referent come out of the transformation), so **the generic maps allocate the new
     variable after the transformation**, at the witness `proph_obs_sat` gives from the
     observation `⟨π, pc_cstr y (wζ π)⟩` the transformation returns:
     `proph_idx_bor_gen_map`, `proph_idx_bor_gen_map_special(_dead)` (proph_bor.v) and
     `gmb_lend_proph_map(_lazy)` (guarded_bor_proph.v) no longer take a loan; they take the
     type `𝔅i` and the value `y` of the new variable, the way back takes its index `ζi` and
     `⌜cell_pmeta y' = cell_pmeta y⌝`, and the result is `∃ ζi, … ∗ proph_constr ζ (pc_cstr y) ∗ …`.
     (Their payload `Q` cannot depend on `ζi`; the tests' `cont_pl` lost its index.)
6. `typing/gmb_uniq.v` (second session): the old controller is `(fp v.1, ([], …))`; two new
   hypotheses of `gmb_lend_uniq` on the permission type: `Hpb : ∀ v, pbrel (fp v) []` and
   `Hpz : ∀ v, ⊢ vbytes_frz pty lp v []` (it replaces `rbytes pty v lp ⊣⊢ True`); the new body
   closes with `uniq_cellπ` at the bytes of the contents; the residue of the lazy lend carries
   the bytes `fbs'` of the final contents with `∀ x1, ty_fval x1 = Some fv' → pbrel (vπ x1) fbs'`
   (for `uniq_ctrl_eqz_fst`). New in uniq_util.v: `vbytes_frz_pbrel_all`, `vbytes_frz_length`,
   `vbytes_own_zst`. pcell.v gives `Hpz` with `vbytes_own_zst`, `Hpb` by computation
   (`trackedₛ` has no bytes).
7. `typing/ltype.v`, **definitions only** (second session):
   - the byte-indexed leaves and nodes of P1′ moved from ltype_bytes.v into ltype.v
     (`ofty_owned_at`, `rofty_owned_at`, `ofty_rel_b`, `rofty_rel_b`, `bytes_grd_at`,
     `vbytes_grd_at`, `shr_blocked_owned_b`, `rshr_blocked_owned_b`, `rblk_owned_b` (now with
     the joint equalizer `ofty_gho_b`, as `blocked_owned_b` of uniq_util.v), `leaf_bown`,
     `rleaf_bown`, `res_bleaf`, `moved_bleaf`, `ptr_bcell`, the `*_bnode`s, `struct_bytes`,
     `elems_bytes`); the duplicate `blocked_owned_b` of ltype_bytes.v and `bown_leaf_hyp`
     (with `bown_*` and the `*_forget` lemmas) are deleted;
   - `shr_blocked_owned`, `rblk_owned`, `rshr_blocked_owned` are `∃ bπ, …_b … bπ` (the
     shared-blocked leaves at the exact frozen bytes, §10.4 item 2);
   - `ltype_bown` is defined **mutually** with `ltype_own_gcp` (`Fixpoint … with …`): the
     node of `cpd_own`/`cpd_gbody` has type `lpat → prfn 𝔄 → proph (list fbyte) → nat → nat →
     thread_id → thin_ptr → iProp Σ`, and in `Uniq` mode the node of a compound place is
     `ltype_bown false true lt 0` **by conversion** (`ltype_own_uniq_cpd`, re-proved): the
     `Uniq` cases of `ltype_own_gcp` use the `*_bnode`s with `ltype_bown` children (a struct's
     children through `hmap_lastb`, also for a sized struct). The `Owned` cases are unchanged;
     ltype_bytes.v keeps the lemmas (`ltype_own_bown`, now without hypothesis).
   - `cpd_rebody`'s statement (not its proof): the old node is at the byte state `bπ` of the
     controller (`∃ κp x₀ bπ`), and the new contents are at the same `bπ`.

**Findings.**
- **The byte equalizer of a blocked leaf must be joint with the value** (§5.2, §5.4 and P1′'s
  `blocked_owned_b` have a separate `▷ (bπ :== λ _, fbs)`). The byte state of a reborrowed leaf is
  `PlaceGhostB x₀ ζi`, the bytes component of the variable `ζ`, which is resolved together with
  the value; an equalizer with a constant needs no tokens, so `PlaceGhostB … :== λ _, fbs` alone
  is not obtainable (it would let one observe the bytes before the value is resolved). The
  lender gives `place_rfn_brel (PlaceGhost x₀ ξi) (PlaceGhostB x₀ ξi) x fbs`, i.e.
  `(λ π, ((π ξ).1, (π ξ).2.1)) :== (λ π, (vπ x π, fbs))`. Not a decision.
- The reborrow needs a guard (above), so `uniq_body_reborrow` changes (one caller,
  place_puniq.v:1036, which has the guard `Hα`). Not a decision.
- The trivial closers change as §5.3 says (39 uses): the pattern is
  `iMod (uniq_gbody_triv_close_ex … d1 g1 γ with "Gh' P") as (fbs Hb) "Body"` and then the
  closer with `(uniq_cellπ x1 fbs d1 g1 γ)` and `uniq_pc_upd_cellπ`.

**Third session (2026-11-13), WIP commit `23d1aff` (on top of `8cc5e2c`).** `typing/ltype.v`
**builds** (full `coqc`, no `Admitted`, ~2 min). Done:
8. `typing/ltype_bytes.v` is merged into `typing/ltype.v` (section `ltype_bytes`, before
   `ltype_lemmas`) and deleted; `ltype_own_gcp_core` is proved mutually with the new
   `ltype_bown_core` (`ltype_own_gcp_bown_core`); new `ltype_bown_nonleaf`, `ltype_bown_leafb`,
   `ltype_bown_snode_inl`, `sum/union_bnode_sum/union/inv`, `fields_bnode_app_gen`,
   `fields_ofty_bown(_const)`, the `_b` depth-monotonicity lemmas, `rblk_owned_fire`,
   `blocked_owned_b_rblk`, `rofty_owned_at_sized`, `vbytes_grd_at_sized`, `rfbytes_at_sized`.
9. New `typing/bytes_exact.v` (before ltype.v; it also holds `enum_rest_at`, `union_rest_at`,
   `pad_own_at`, `struct_vpad_at`, moved from ltype.v): exact splits of frozen bytes —
   `gcont_c_tuple`, `fields_bytes_frz`, `bytes_frz_struct`, `vbytes_frz_tstruct_slice`,
   `bytes_frz_sum_exact`, `bytes_frz_union_split_exact(')`, `bytes_frz_union_fold_exact`,
   `vbytes_frz_slice_elems`, `bytes_frz_array_elems/_fields`, `bytes_frz_uniq_bor_gen`,
   `bytes_frz_at_thin_ptr_gen`, `bytes_frz_fval`, `bytes_frz_length` (§10.4 item 6).
10. New `typing/pbrel_nodes.v` (pure): `pbrel` of composed bytes — `pbrel_length`,
   `pbrel_struct_fill`, `pbrel_gstruct_fill`, `pbrel_tstruct_slice_fill`, `pbrel_slice_concat`,
   `pbrel_array_concat`, `pbrel_enum_fill(_pb)`, `pbrel_union_plain/_fill`, `pbrel_at_thin_ptr_ptr`,
   `pbrel_uniq_bor_ptr` (the ingredients of `ltype_bown_obs`, §10.4 item 4).
11. ltype.v, the exact machinery (§10.4 items 3–4 minus `ltype_bown_obs`):
   - `prfn_beqz r bπ x fbs := (λ π, (prfn_den r π, bπ π)) :== (λ π, (vπ x π, fbs))` (the joint
     equalizer of a node) with `proph_eqz_bfun/bconst/bpair/bfst`, `place_rfn_brel_beqz`;
   - `elem_bytes_unblock m ty r bπ`, and `owned_bytes_unblock`, `slice_bytes_unblock`,
     `fat_bytes_unblock` now take the node at a byte state (`ltype_bown`) and give **exact
     bytes** (`fbytes_at`/`rfbytes_at`) with the joint equalizer; the slice version gives the
     element byte states with `bπ = elems_bytes bπs`; all cases of
     `ltype_owned_bytes_unblock_gen` re-proved (leaves `leaf_bown_bytes_unblock`/
     `rleaf_bown_bytes_unblock`, pointers, structs, tstruct with slice tail, sums, unions,
     slices, arrays, concat, as-slice);
   - `cpd_rebody`: the closer takes a new byte state `bπ'` and `⟨π, pbrel (prfn_den r' π) (bπ' π)⟩`;
   - `cpd_contents_eager(_fat)`, `ltype_owned_leaf_node(_uniq)`: node at `bπ` + the same
     observation as a premise; `cpd_contents_obs` extracts it from contents at a structured
     refinement; `llftl_bor_cpd_contents(_step)` at a byte state;
   - `struct_ofty_unfold/fold_uniq`, `cpd_unfold/fold_uniq(_gen)`: exact payload bytes (the
     conversion hypotheses are now on `vbytes_frz … fbs` and `ltype_bown … (λ _, fbs)` /
     `ltype_bown … bπ`); closing at the trivial state with `uniq_cellπ` + `uniq_pc_upd_cellπ`;
   - `cpd_own_unblock_fold` (node `ltype_bown false true lt 0`), `ltype_own_cp_uniq_cpd` (node
     `ltype_bown false false lt 0`); `owned0_unblock_fold`, `owned_bytes_unblock_fold`,
     `fat_bytes_unblock_fold(_m)` keep their (value-only) conclusions.

**Decision needed before `ltype_bown_obs` (third session stop).** `ltype_bown_obs` (node at
`bπ`, refinement `lty_rfn lt x ζm q`, pattern `lty_pat lt`, `lty_uok k lt` ⊢
`⟨π, pbrel (prfn_den r π) (bπ π)⟩`) is what every caller of the closers above must now supply
(cpd_rebody(_gen), cpd_contents_eager, ltype_owned_leaf_node). Proving it with
`pbrel_nodes.v` shows three gaps, all at nodes whose children may be **blocked** (their byte
state is a prophecy, of which only `pbrel` is known):
- (G1) **Union nodes**: `pbrel` of a union needs *plain* bytes (`∃ bs, fbs = inr <$> bs`), but
  `pbrel` of a field of a `syn_nocell` type does not imply plainness: struct padding, enum bytes
  outside the payload and `exec_funₛ` bytes are free in `pbrel` (`pbrel_nocell_plain` is
  false).
- (G2) **Enum nodes**: the discriminant read on `b1 ++ bπ' ++ b2` needs the erased payload
  bytes to be possible bytes of the payload type (`pb_sem (syn_pbytes …)`); `pbrel` gives it
  except for `exec_funₛ` (only the length) — `pbrel_enum_fill` needs `syn_nofn` of the payload.
- (G3) **Pointer nodes with an unsized pointee whose root is blocked** (`Box<[T]>`,
  `&mut [T]` reborrowed whole inside a borrowed region): `pbrel` of the pointer needs
  `sem_pmeta (prfn_den r' π) = prfn_pmeta r'`, which is pure for every `lty_rfn` refinement
  except a `PlaceGhost` (Blocked) unsized root (§10.4 item 4).
Options:
- (A, *recommended*) **strengthen `pbrel`** (prophecy/pbrel.v, P0) so that it pins every byte
  that `frepr` pins: struct padding and enum bytes outside the payload are plain
  (`inr`), `exec_funₛ` bytes are `fbs_decode MPtr fbs w` for some `w`. `pbrel_repr` still holds
  (frepr's padding/rest are `inr`, see `frepr_tuple_iff`, `syn_fbytes_enum`, `frepr_lift`), and
  then (G1) and (G2) are provable for all `syn_nocell` fields/payloads (`pbrel_nocell_plain`
  becomes true by induction). Cost: P0's `pbrel` cases and `pbrel_repr`/`pbrel_gstruct`/
  `pbrel_enum` (~100 lines), pbrel_nodes.v adapts. For (G3): a pure hypothesis on
  `ltype_bown_obs` (`lty_pmok lt`: the pointees of the pointer nodes of the region have
  `∀ y ζm q π, sem_pmeta (prfn_den (lty_rfn lt' y ζm q) π) = prfn_pmeta (lty_rfn lt' y ζm q)`),
  proved by a lemma for every pointee that is not an unsized `Blocked` root (sized pointees,
  or unblocked/structured roots), threaded as a side condition of the place rules that reborrow
  a whole unsized referent below a unique borrow (to be checked: possibly no `&uniq` rule
  statement changes, since the existing D-CP1 premises already have the same shape).
- (B) keep `pbrel`, and exclude blocked leaves below union fields and enum payloads with
  function pointers (side conditions on the reborrow rules): changes `&uniq` rule statements.
- (C) store the observation in the union/enum/pointer byte nodes (`⟨π, pbrel …⟩` in
  `sum_bnode`/`union_bnode`, established at reborrow time from the inner borrow's
  constraint): breaks `ltype_own_bown` (no longer an equivalence), and every node producer must
  supply it; most invasive.

**Fourth session (2026-11-13): option (A) taken by the user; `pbrel` strengthened; stop at
(G3).**

Done (builds: prophecy/pbrel.v, typing/pbrel_nodes.v; downstream rebuilt up to ltype.v):
12. `pbrel` (prophecy/pbrel.v) pins every byte `frepr` pins:
   - struct: `length fbs = sz ∧ pad_plain fs fbs ∧ pfields …`, with
     `pad_plain fs fbs := ∀ i fb, fbs !! i = Some fb → ¬ in_field fs i → is_plain fb`
     (the padding is plain);
   - enum, at the variant: `… ∧ ∃ vm o tg, vars !! k = Some (vm, o, tg) ∧ rest_plain o (mty_size vm) fbs ∧ pbrel a (list_slice o …)`,
     with `rest_plain o n fbs := ∀ i fb, fbs !! i = Some fb → ¬ (o ≤ i < o + n) → is_plain fb`
     (the bytes outside the payload are plain; `pvariant` likewise);
   - `exec_funₛ`: `∃ w, fbs_decode MPtr fbs w` (plain bytes that decode to a pointer; was the
     length only). `frepr` pins nothing here (`syn_val` of a closure is `None`, so `pbrel_repr` is
     vacuous for it), so this is free.
   - `pbrel_repr` re-proved (padding from `frepr_tuple_inv`, rest from `frepr_enum_inv`);
     `pbrel_gstruct` has the extra conjunct.
   - New: `fbs_plain`, `fbs_plain_fmap`, `fbs_plain_inr`, `fbs_plain_slice`,
     **`pbrel_nocell_plain : syn_nocell 𝔄 → pbrel v fbs → fbs_plain fbs`** (G1).
   - pbrel_nodes.v: `syn_nofn` deleted; `pbrel_pb_sem` and `pbrel_enum_fill` lose the
     `syn_nofn` hypothesis (G2 closed); `pbrel_union_fill` takes `syn_nocell` of the field
     instead of plain field bytes (G1 closed); new `pad_plain_fill`, `rest_plain_app`; the struct,
     array and tstruct fill lemmas prove the padding conjunct; `pvariant_pinj` takes `rest_plain`.
   No `&uniq` rule statement changed; no axiom added.

**Decision needed (G3, fourth session stop): a pure `lty_pmok` changes `&uniq` rule statements.**
The plan of option (A) for (G3) was a pure side condition `lty_pmok lt` on `ltype_bown_obs`
(every pointer node of the region has a pointee whose refinements satisfy
`∀ y ζm q π, sem_pmeta (prfn_den (lty_rfn lt' y ζm q) π) = prfn_pmeta (lty_rfn lt' y ζm q)`). It
is false exactly when a pointee of the region is an unsized `Blocked` root, and the generic
borrow rule makes such regions:
- `type_borrow_place_instr` (place_puniq.v:1650) accepts (`pctx_bok`) the whole-referent
  reborrow of an unsized pointee below a pointer step inside a unique borrow:
  `K = PUniq κ (POwn n PHole)` (`&mut **x` for `x: &mut Box<[T]>`, `pctx_ltail` holds, through
  `type_borrow_vplace_fat_instr`) and `K = PUniq κ1 (PUniq κ2 PHole)` (`&mut **x` for
  `x: &mut &mut [T]`, `pctx_uend K = Some κ2`, through `type_borrow_vplace_uniq_fat`). After it,
  the region of `κ` (`κ1`) is `OwnPtrLty n (Blocked [T] α)` (`UniqLty (Blocked [T] α) κ2`), whose
  pointer bytes decode to `ptr_value l' (syn_pmeta y)` while `pbrel` needs
  `ptr_value _ (sem_pmeta ((π ζ).1))`: equal only as an observation (the constraint of the
  reborrow's variable `ζ`). Every later closer of that region (`cpd_rebody(_gen)`) needs
  `ltype_bown_obs` there.
- The same holds, without a pointer, at the root of a region that is a struct with a `Blocked`
  slice tail (G5, `&mut s.data` for `s: &mut S`, example tstruct_uniq_fat.v): its value-dependent
  MiniRust type is at `sem_pmeta` of the tail's prophecy, its padding at `prfn_pmeta`. (This case
  does not need a rule change: see (A2) (i).)
- The existing D-CP1 premises do **not** have the needed shape: they are observations, for the
  hole of the current access only (`⟨π, sem_pmeta (prfn_den r' π) = sem_pmeta (prfn_den r π)⟩`), and
  a node blocked by an earlier access is off the path of later ones.

Options:
- (A1) The pure `lty_pmok` as planned: `type_borrow_place_instr` gets a side condition excluding
  the two reborrows above (no whole-unsized reborrow through a pointer step strictly below a
  unique borrow), and every `&uniq` rule whose closer rebodies a region (the place-layer
  accesses below unique borrows) gets the premise `lty_pmok lt` of its region, solved by
  computation in the examples (no example uses the excluded reborrows: box_slice_whole.v and
  uniq_slice_whole.v reborrow at the root, box_fat_nodes.v borrows elements). Many statements
  change (a premise each), and a feature is lost.
- (A2, *recommended*) **Observations instead of a pure condition; no rule statement changes.**
  `ltype_bown_obs` takes the observation `⟨π, sem_pmeta (prfn_den r π) = prfn_pmeta r⟩` for the
  root of the region only, and gets those of the pointer nodes from their pointees:
  (i) the root's comes, in `cpd_rebody(_gen)`, from the constraint of the controller
  (`pc_cstr`: `sem_pmeta (wπ π).1 = syn_pmeta x₀`), the D-CP1 premise and `prfn_pmeta r' = prfn_pmeta r`
  (so the tstruct-tail case is covered);
  (ii) a blocked leaf at a fat position stores the observation
  `⟨π, sem_pmeta (place_rfn_den lr π) = syn_pmeta (place_rfn_wit lr)⟩` (`rblk_owned_b`, and
  `blocked_uniq` in `Uniq` mode); its producers (`type_borrow_vplace_fat_instr`,
  `type_borrow_vplace_uniq(_fat)`, `uniq_body_reborrow`) have it from the constraint of `ζ`
  (they already prove the D-CP1 premise from it);
  (iii) a lemma `ltype_own_gcp c true lt' k p r' … ⊢ ⟨π, sem_pmeta (prfn_den r' π) = prfn_pmeta r'⟩`
  for the pointee of a pointer node (Owned at a fat position for a box, `Uniq` for a borrow: the
  leaves by (ii) or purely, a structured `Uniq` pointee from the constraint of its own
  controller in `cpd_own` — to be checked —, structured slices/tails by induction;
  `proph_obs` is timeless, so the `▷^m` of `uniq_bnode` is no obstacle). Cost: about +300–500
  lines in ltype.v/uniq_util.v and the producers above; internal only.
- (A3) Restrict (A1)'s exclusion to the pointer case and do (A2) (i) for tails: still one rule
  statement change (`type_borrow_place_instr`) plus the `lty_pmok` premises.

**Fifth session (2026-11-13): option (A2) taken by the user; stop at (G4) before any code
change.** Nothing was changed in the sources (HEAD `6b5cc50`); this session checked the point
of (A2) (iii) marked "to be checked" and found that it fails.

**(G4) A structured `Uniq` pointee cannot give the metadata observation of its current
refinement.** (A2) (iii) needs, for a pointer node `UniqLty lt' κ'` of a region whose pointee
`lt'` is structured (so its interpretation is `cpd_own κ' ξi …`, ltype.v:1193),
`cpd_own κ' ξi ty p node r' … ⊢ ⟨π, sem_pmeta (prfn_den r' π) = prfn_pmeta r'⟩`. This is pure
except when `r'` has an unsized `PlaceGhost` leaf, i.e. a struct whose slice tail is blocked:
`x: &mut &mut S` (`S` with a `[T]` tail), `&mut (**x).data` (`K = PUniq κ1 (PUniq κ2 (PField …))`,
accepted by `type_borrow_place_instr` through `pctx_ltail`). After it, the region of `κ1` is
`UniqLty (GStructLty … [… ; Blocked [T] α]) κ2`, and every later closer of that region (also
after accesses through other parts of it, with the inner place left as it is) needs the
observation for the inner refinement, whose metadata is `sem_pmeta` of the tail's variable `ζ`.
The constraint of the inner controller does **not** give it from outside the inner borrow:
- the persistent `proph_constr ξ (pc_cstr (uniq_cell x₀ …))` only gives
  `⟨π, sem_pmeta (π ξ).1 = syn_pmeta x₀⟩`, about the **final** value `π ξ` of the inner borrow,
  not about the current contents `prfn_den r'`;
- the observation about the current contents is `⟨π, pc_cstr x₀ (wπ π)⟩` of the controller
  prophecy `wπ` (`pc_cstr_ok`), with `(wπ π).1 = prfn_den r π` (`cpd_body`); both are **inside**
  the inner borrow (`pbor_body_gen ξ P = ∃ x' wπ', .PC[ξ] x' wπ' ∗ P x' wπ'`), and the tail's
  `rblk_owned_b` (with the observation of (A2) (ii)) is inside it too (in the node). Outside the
  borrow, `cpd_own` has only `⌜cpd_meta ty r x₀ l⌝` (pure, `prfn_pmeta r = syn_pmeta x₀`), the
  reservation, the half of the state and the borrow token.

(For a leaf pointee this is not an issue: `ofty_uniq`/`shr_blocked_uniq` are at `PlaceIn` for
`lty_rfn` refinements, which is pure, and `blocked_uniq` stores the observation by (A2) (ii);
an `Owned` (box) pointee reaches its leaves without crossing a borrow.)

Options:
- **(O1, *recommended*) Store the observation in `cpd_own`**, outside the borrow:
  `cpd_own κ ξi ty p node r d g tid l := ∃ x₀ κp γ γf idx ζl, … ∗ ⟨π, sem_pmeta (prfn_den r π) = prfn_pmeta r⟩ ∗ …`
  (persistent; it is the same in `ltype_own_gcp` and `ltype_bown`, so `ltype_own_bown` stays
  an equivalence). Producers: `cpd_unfold_uniq(_gen)` (the unfolded refinement is at `PlaceIn`
  leaves: pure), `cpd_rebody(_gen)` (from the D-CP1 premise
  `⟨π, sem_pmeta (prfn_den r' π) = sem_pmeta (prfn_den r π)⟩`, the stored one for `r`, and
  `prfn_pmeta r' = prfn_pmeta r`, all of which it has already), and the conversions of ltype.v.
  Consumers: the destructs of `cpd_own` get one more component (about 20 in ltype.v, a few in
  lpath.v, pctx_acc.v, lstate.v, place_puniq.v, place_res_rslv.v, place_res_view.v). It also
  gives (A2) (i) directly (the root of a rebodied region is a `cpd_own`). Cost: about +100–200
  lines; internal only; no rule statement changes.
- (O2) Weaken `pbrel` at `uniq_borₛ` (P0) to "plain bytes that decode to *some* pointer of the
  kind" (`∃ l pm, fbs_decode (ptr_mty (syn_kind 𝔅)) fbs (ptr_value l pm)`), so that the bytes of
  a nested unique borrow are not tied to the metadata of its current value. Removes (G4) and the
  observation of `blocked_uniq` ((A2) (ii) is then only needed for `rblk_owned_b`, i.e. boxes).
  Cheap, but a weaker guarantee: the length in the bytes of a nested `&mut [T]` is no longer
  related to the prophesied value.
- (O3) Make `ltype_bown_obs` a fancy update that opens each nested borrow of the region to read
  its controller's observation (and closes it unchanged). Needs, in the closers, a guard for
  each nested lifetime while the outer borrow is open, the borrow tokens (in `cpd_own`) and the
  lifetime inclusions (outer ⊑ inner), recursively; much heavier, not recommended.
- (O4) A pure side condition excluding such regions (as (A1)): changes `type_borrow_place_instr`
  and the `&uniq` rules whose closers rebody a region; rejected for the same reasons as (A1).

**Sixth session (2026-11-13): (A2) and (O1) done; `pctx_acc.v` builds; stop at (G5) (preresolution
of a compound place with blocked leaves needs the dependencies of its byte state).**

Done (WIP commits on `byteproph-p2`, pushed to `share`):
13. ltype.v: `place_rfn_mobs lr := ⟨π, sem_pmeta (place_rfn_den lr π) = syn_pmeta (place_rfn_wit lr)⟩`
   and `prfn_mobs r := ⟨π, sem_pmeta (prfn_den r π) = prfn_pmeta r⟩` (persistent, timeless), with
   `prfn_mobs_inl`, `place_rfn_mobs_in/_sized(_sep)`, `prfn_mobs_sized/_in/_vπ/_den`,
   `prfn_mobs_change` (from the D-CP1 premise and equal `prfn_pmeta`). Stored in `rblk_owned_b`
   and `blocked_uniq` ((A2) (ii)) and in `cpd_own` after `⌜cpd_meta …⌝` ((O1)); `cpd_rebody`
   also returns `prfn_mobs r`. Producers in ltype.v: `struct_ofty_unfold_uniq` (sized),
   `cpd_unfold_uniq_gen` (`prfn_mobs_vπ`), `cpd_rebody` (`prfn_mobs_change`).
   **Statement change (internal):** `leaf_owned_s_rleaf`, `ltype_own_gcp_intro`,
   `ltype_vown_intro_nshr` now also exclude `PatBlocked` (or need a sized type): a blocked leaf
   at a position that is not fat has no metadata observation; the one use (place_res.v, an
   `OfTy` leaf) is unaffected. `blocked_owned_b_rblk` takes `place_rfn_mobs lr`.
14. New typing/bown_obs.v (after lpath.v): `leaf_rok`, **`lty_rok lt p r`** (the unblocked leaves
   — by the pattern — of `r` are `PlaceIn`; this replaces "`r = lty_rfn …`" of §10.4 item 3,
   because the closers re-plug a hole at a general refinement and pattern), `lty_rok_in`,
   `lty_rok_rfn`, `lty_rok_plug`; `ltype_own_uniq_mobs`, `ltype_own_fat_mobs` (the pointees'
   metadata observations) and **`ltype_bown_obs`**
   (`k ≠ UNone → lty_uok k lt → lty_rok lt p r → prfn_mobs r -∗ ltype_bown false v lt m p r bπ … -∗ ◇ ⟨π, pbrel (prfn_den r π) (bπ π)⟩`).
   All proved (no axiom). Deviations of the statements found while proving them: `lty_rok_plug`
   takes `pctx_swf K` (the concat parts need the lengths of `pctx_rfn_slen`); `ltype_bown_obs`
   is at node mode `m = 0` (`uniq_bnode m` puts the pointee under `▷^m`, and `▷^m ◇ P ⊬ ◇ P`;
   `ltype_bown_obs_gen` gives `▷^m ◇ …` for any `m`) and takes **`lty_bsz v lt`** (every leaf at a
   position that is not fat has a sized type, the element type of an `AsSliceLty` is sized:
   a blocked or shared-blocked unsized leaf at such a position knows only `pbrel` of its bytes,
   not their static size, so the parent's layout fails — see (G6)).
15. pctx_acc.v builds: `proph_idx_bor_gen_rsv_acc_rebody_ext'` (the new controller is chosen by
   the view shift that produces the new body — the byte state of the new contents is only known
   then; it replaces the old `_ext` of proph_bor.v, which has no other use: move it there and
   delete the old one); `cpd_rebody_gen` (the view shift returns `∃ bπ', ⟨π, pbrel …⟩ ∗ …`, and
   `prfn_mobs r` is returned); `ltype_bown_obs_keep`; `pctx_gcloser`, `pctx_vcloser`,
   `pctx_vfcloser` take **`⌜lty_rok lt' p' r'⌝`** (after `⌜prfn_pmeta r' = prfn_pmeta r⌝`; every
   caller gives `lty_rok_rfn`/`lty_rok_in`); `pctx_acc_uniq_cpd`, `vroot_acc_uniq_cpd`: the node
   is `ltype_bown`, converted with `ltype_bown_own`/`ltype_own_bown`, the observation of the new
   node from `ltype_bown_obs` (root observation by `prfn_mobs_change`, `lty_rok_plug`). No
   `pctx_bown`/plug law was needed (§10.4 item 6 is obsolete): `ltype_own_bown` is an
   equivalence, so the closer converts the plugged node.
16. lpath.v, vplace.v, place_own.v, lty_wf.v, place_shr.v build (place_shr: the share of a leaf
   freezes the exact bytes, `llftl_bor_guard` on `bytes_frz`, and gives `shr_blocked_owned_b`;
   `uniq_body_share` keeps the frozen bytes with the controller as uniq_bor.v does).

**(G5) Decision needed: preresolving a compound place with blocked leaves.** place_resolve.v:173
and place_puniq.v:2034 (`lty_rslv_uniq_blk`) pre-resolve the variable `ξ` of a compound place in
`Uniq` mode whose leaves are blocked or prophecy-independent (`lty_blk_plain`), through its
reservation `ζl` (`proph_idx_bor_gen_preresolve_rsv`, which needs `uπ ./ ζl`). After the
resolution the body must still hold at `uπ` (`P x uπ`), and the contents of `cpd_body` are at the
byte state `λ π, (uπ π).2.1`, so `uπ` must be the controller `wπ` itself (the bytes of the
lender's final value must be the bytes of the node: the lender reads them, §5). So we need
`(λ π, (wπ π).2.1) ./ ζl`: the byte state of the node depends only on the reserved variables.
The unblocked leaves have constant (exact) bytes, but a blocked leaf's byte state
(`PlaceGhostB y ζi`, the bytes of the reborrow's variable `ζ`) is not recorded relative to `ζl`:
the reservation fact `prfn_rsv r ζl` only says `(λ π, (π ζ).1) ./ ζl`, which does **not** imply
`(λ π, (π ζ).2.1) ./ ζl` when the value type has a single inhabitant (the value is then constant,
the bytes need not be). Operationally `ζ ∈ ζl` (the reborrow extends the reservation by `[ζ]`),
but nothing records it. (The leaf case, place_resolve.v:154, only needs the generic lemma to let
the callback choose `uπ` — its bytes are the constant bytes of the trivial body; not a decision.)
Options:
- (R1, *recommended*) **The byte prophecy of a prophetic leaf is part of its refinement**:
  `PlaceProph x₀ f fb` (lstate.v; `PlaceGhost x₀ ζi := PlaceProph x₀ (λ π, (π ζ).1) (λ π, (π ζ).2.1)`,
  so `PlaceGhostB` becomes `place_rfn_bden (PlaceGhost …)`), `place_rfn_rsv (PlaceProph _ f fb) ζl := f ./ ζl ∧ fb ./ ζl`;
  the blocked leaves `blocked_owned_b`/`rblk_owned_b` store `⌜∀ ζl, place_rfn_rsv lr ζl → bπ ./ ζl⌝`
  (at a reborrow `bπ = fb`); `cpd_body` stores `⌜∀ ζl, prfn_rsv r ζl → (λ π, (wπ π).2.1) ./ ζl⌝`
  (outside the guarded update, so the preresolution callback can use it); a node lemma
  `ltype_bown_dep` (node at `bπ` ⊢ `⌜∀ ζl, prfn_rsv r ζl → bπ ./ ζl⌝`, unblocked parts constant)
  gives it to the closers of `cpd_rebody(_gen)` (one more premise, next to the `pbrel`
  observation) and the unfolds (constant bytes). `PlaceProph` occurs 17 times (gmb_uniq.v,
  uniq_util.v, lpath.v `prfn_dummy`); `PlaceGhost`'s signature is unchanged, so (to be checked)
  no `&uniq` rule statement changes. The generic preresolution lemma lets the callback choose
  `uπ` with `⌜uπ ./ ζl⌝` (as `proph_idx_bor_gen_resolve_share` already does). Cost: ~+200–300
  lines.
- (R2) Record the variables instead of the dependency: a ghost set of the reserved variables in
  `cpd_own` (authoritative, outside) with fragments `ζ` held by the blocked leaves (inside the
  node); the preresolution then cannot read the leaves (they are behind the guarded update of
  the contents), so the fragments would also have to be mirrored in `cpd_body`. Heavier.
- (R3) Restrict `lty_rslv_uniq_blk` and the resolution of place_resolve.v:173 to regions without
  blocked leaves of single-valued types (a pure side condition `lty_blk_nosingle`, and a proof
  that `(π ζ).1 ./ ζl → (π ζ).2.1 ./ ζl` otherwise, classically): changes two rule statements
  (`lty_rslv_uniq_blk` and the resolve rule) and still needs `cpd_body` to record the byte
  dependency.

**(G6) Smaller, linked to (G5): who provides `lty_bsz`.** `ltype_bown_obs` needs `lty_bsz v lt`
for the plugged region (pctx_acc.v `pctx_acc_uniq_cpd`, `vroot_acc_uniq_cpd`: left as a marked
`admit` + `Admitted`, the only ones on the branch). `lty_uok` does not give it (`lty_uknode UIn`
accepts an unsized `OfTy`/`Blocked`/`ShrBlocked` leaf). Options: (a, *recommended*) add the
sizedness of the leaves to `lty_uknode UIn` (and the sized element of `AsSliceLty`), so that
`lty_uok k lt → k ≠ UNone → lty_bsz …` — the `&uniq` rules' `lty_uok` side conditions are solved
by computation and keep their statements; or (b) a premise `lty_bsz` in `pctx_gcloser` & co.
(like `lty_rok`), given by every closer's caller.

**Status at the stop (sixth session).** Builds: everything up to and including pctx_acc.v
(with the two (G6) `Admitted`), vplace.v, place_own.v, lty_wf.v, place_shr.v. Not adapted:
place_resolve.v (blocked by (G5); its leaf case needs the generic preresolution lemma to let the
callback choose `uπ`), place_puniq.v and everything after it, pptr.v/rptr.v/unsize_uniq.v,
examples. Continuation after the decision: (G5) and (G6) as decided; move
`proph_idx_bor_gen_rsv_acc_rebody_ext'` into proph_bor.v (delete the old `_ext`); generalize
`proph_idx_bor_gen_preresolve_rsv` (callback chooses `uπ` with `⌜uπ ./ ζl⌝`); then items 3–4 below
(the closers' callers give `lty_rok_rfn`/`lty_rok_in` for the new `⌜lty_rok …⌝` premise and an
extra `[//]`; destructs of `cpd_own` get one more component, e.g. place_res_view.v:1327 and
place_res_rslv.v:374 freeze/split one more conjunct; place_puniq.v:413 must give `prfn_mobs`).

(The continuation list of the sixth session is done: the seventh and eighth sessions below.)

**Notes for P3/P4.** P3's union denotation reads the byte state of the region; with the byte
state as `λ π, (wπ π).2.1` it is the bytes component of the controller, as planned. The joint
equalizer is what the union fold-back needs (the chunks are resolved with the field's value).

**Seventh session (2026-11-14): (G5) = (R1) and (G6) done; the place layer partly adapted; not
merged.** WIP commits on `byteproph-p2` (pushed to `share`). No `Admitted`; no new axiom.

Done:
17. (G5) = (R1). lstate.v: `PlaceProph x₀ f fb` (the byte prophecy of a prophetic leaf),
   `PlaceGhost x₀ ζi := PlaceProph x₀ (λ π, (π ζ).1) (PlaceGhostB x₀ ζi)`,
   `place_rfn_rsv (PlaceProph _ f fb) ζl := f ./ ζl ∧ fb ./ ζl`, `prfn_place` of a structured
   refinement has `fb := λ _, []`, `prfn_dummy` too; new `place_rfn_bdep lr bπ` / `prfn_bdep r bπ`
   (`∀ ζl, rsv → bπ ./ ζl`) with `_const`, `_inl`, `_ext`, `place_ghostb_dep`,
   `place_ghost_bdep`, `proph_dep_const_fun`. The blocked leaves of a place record the byte
   dependency: `blocked_owned_b` (`⌜place_rfn_bdep lr bπ ∧ syn_sized 𝔄⌝`, see 18) and
   `rblk_owned_b` (`⌜place_rfn_bdep lr bπ⌝`); `rblocked_owned` (the root leaf of a `&uniq` body)
   does not (at a structured refinement it is the view of a compound body, which records it).
   `cpd_body` stores `⌜prfn_bdep r (λ π, (wπ π).2.1)⌝` after the denotation. bown_obs.v:
   **`ltype_bown_dep`** (`ltype_bown c v lt m p r bπ … ⊢ ⌜prfn_bdep r bπ⌝`, any `lt`; the bytes of
   unblocked/shared-blocked leaves, pointers, paddings are constant). `cpd_rebody`'s closer and
   `cpd_rebody_gen`'s view shift take/return `⌜prfn_bdep r' bπ'⌝` (from `ltype_bown_dep`, in
   `ltype_bown_obs_keep`). No `&uniq` rule statement changed.
18. (G6), **deviation from (a)**: adding the sizedness of the *leaves* to `lty_uknode UIn` would
   change `&uniq` rule statements (`type_case_vplace_deep` and the other unfolds below unique
   borrows prove `lty_wf` of the unfolded place generically, `lty_wfg_unfold_sum/struct/union`, and
   an enum/struct/union may have a payload/field of an unsized syn type). Instead the sizedness of a
   non-fat leaf comes from the node: **`ltype_bown_uin_sized`** (`lty_uknode UIn lt → ltype_bown
   false false lt … ⊢ ⌜syn_sized 𝔄⌝`: exact bytes of the static size, shared bytes at a valid range,
   or the sizedness recorded in `blocked_owned_b`, whose producers have the bytes or `Sized`), and
   `fields_bown_sized`. Only the element type of `AsSliceLty` became part of `lty_uknode UIn/URoot`
   (`lty_fold lt' = slice_ty ty ∧ syn_sized 𝔅`, as already in `lty_wf`). `lty_bsz` is deleted;
   `ltype_bown_obs` has no sizedness premise; the two `Admitted` of pctx_acc.v are gone.
19. proph_bor.v: `proph_idx_bor_gen_preresolve_rsv` lets the callback choose `uπ` (with
   `⌜uπ ./ ζl⌝`, a property `Ψ`), returns `∃ uπ, ⌜Ψ uπ⌝ ∗ ⟨π, π ξ = uπ π⟩`; the new
   `proph_idx_bor_gen_rsv_acc_rebody_ext` (controller chosen by the view shift) replaces the old one
   (moved from pctx_acc.v). place_resolve.v and `lty_rslv_uniq_blk` resolve at
   `(prfn_den r π, ((wπ π).2.1, …))` (dependency from `cpd_body`'s `prfn_bdep`), the leaf case at
   `uniq_cellπ x₀ fbs …`; new `pc_cstr_uniq_ext`.
20. Deleted (unused): `leaf_node`, `leaf_node_inl`, `leaf_node_unblock`, `leaf_contents_guarded`,
   `leaf_contents_intro`, `leaf_rcpt`, `leaf_owned_root_b`, `leaf_root_b_owned`,
   `rblocked_owned_blocked`, `ltype_owned_leaf_node(_uniq)`, `blocked_owned_b_rblk`.
21. Adapted and building: lpath.v, vplace.v, place_resolve.v, place_puniq.v (byte witnesses of the
   new loans from the referent's bytes, `uniq_cellπ` controllers, the `&uniq` unfold/fold at exact
   bytes, `uniq_body_reborrow` with the guard `Hα`), gmb_uniq.v, place_deep.v (byte-level sum
   conversions), place_pshr.v, place_res.v, place_slice.v, slice_uniq.v, pptr.v/rptr.v (`fb := λ _,
   []`, `vbytes_frz_zst_thin_ptr`), unsize_uniq.v, place_slice_uniq.v (`ofty_array_asslice_bown`,
   `asslice_bown_ofty_array`). The closers' callers give the new `⌜lty_rok …⌝` premise
   (`lty_rok_in`/`lty_rok_rfn`; script-inserted in place_fat, place_read, place_share too, not yet
   compiled there).
22. unsize_uniq.v: **new field of `UnsizeUniq`**: `unsize_pbrel (x: ~~𝔄) d y bs : sem_pmeta y =
   PMLen n → pbrel y bs → pbrel (gπ d y) bs` (proved for both instances; the tail instance by the new
   `pbrel_tstruct_tail` of pbrel_nodes.v; `concat_chunks`/`pbrel_array_of_slice` moved there from
   bown_obs.v). `uniq_body_transform_dep` and `uniq_gbody_map(_dep)` take the byte hypothesis only
   at the metadata of the new value (`∀ v bs, sem_pmeta v = syn_pmeta x' → pbrel v bs → …`; a map
   that sets an array back from a slice is only byte-preserving at the right length).
   `type_unsize_uniq_gen_instr`'s statement is unchanged (the class has one more field).

**Stop: place_res_view.v / place_res_rslv.v (not a decision, but a restructuring).**
`cpd_gbody_pin` + `proph_bor_tok_rsv_unnest` unnest the body of a compound place with a payload
`P0` independent of the controller prophecy; the contents are now at the byte state
`λ π, (wπ π).2.1`. Plan: generalize `proph_bor_tok_rsv_unnest` to `P0: pv_proph ξ → iProp Σ` with
the iff `(Ex ∗ P x wπ) ↔ (Φ wπ ∗ P0 wπ)` and the result `∃ wπ, &{κ' ⊓ κ} P0 wπ` (rewrite the
borrow to `Vo ∗ ∃ wπ, (Pc ∗ Φ wπ) ∗ P0 wπ`, split off `Vo`, `llftl_bor_freeze` the controller, split
off `Pc ∗ Φ`); `cpd_gbody_pin` with `Φ wπ := ⌜den⌝ ∗ ⌜prfn_bdep …⌝ ∗ gh ∗ tok`, `P0 wπ := pat_ok ∗ gh ∗
cpd_contents … (λ π, (wπ π).2.1)`; then the node is `ltype_bown false true lt 0` (place_res_view.v
~1334 `set node`), and the `Leaf` callback of `llftl_bor_cpd_contents_step` needs the `pbrel`
observation (from `ltype_bown_obs` with the `prfn_mobs` of `cpd_own`, kept when splitting the
frozen `cpd_own`, and `lty_rok_rfn`). place_res_view.v:403 is fixed already. Same for
place_res_rslv.v:390 (and its `cpd_own` destruct, one more conjunct).

(Done in the eighth session, below.)

**Eighth session (2026-11-14): P2′ finished.** WIP commits on `byteproph-p2`, pushed to
`share`. No `Admitted`; no new axiom; no `&uniq` rule statement changed.

Done:
23. place_res_view.v: `share_view_stmt`/`share_view_fstmt` are **at the byte-indexed
   interpretation** (`ltype_bown false v lt m (lty_pat lt) (lty_rfn lt x ζm q) bπ …`: the referent
   of a unique borrow is shared out of its compound body, whose node is at the byte state of the
   controller, so the bytes of a leaf are exact and are frozen before it is shared);
   `share_view_fstmt_own` converts from `ltype_own` for the pointee of a box (`ltype_own_bown`:
   another region, whose byte state is existential). The views at exact bytes: `view_leaf`'s
   blocked case is `∃ bπ, &{κ} (rblk_owned_b … bπ …)` and its shared-blocked case keeps the
   inheritance at the frozen bytes (`∃ d' g' fbs, … rofty_owned_at m ty x fbs …`),
   `view_struct`'s padding guard is at exact bytes (`∃ bs, … struct_vpad_at …`) — the borrows of
   a view come from the byte-indexed node, which owns exact bytes.
   **`proph_bor_tok_rsv_unnest` generalized** to a payload `P0: pv_proph ξ → iProp Σ` (the
   contents of a compound body are at the byte state `λ π, (wπ π).2.1` of the controller
   prophecy), with the result `∃ wπ, &{κ' ⊓ κ} (P0 wπ)`: the rewritten borrow is frozen at the
   controller (`llftl_bor_freeze`) after `Vo` and `Pc ∗ Φ` are split off. `cpd_gbody_pin` gives
   the contents at that byte state (and the `prfn_bdep` fact). `llftl_bor_cpd_contents(_step)`
   moved from ltype.v to place_res_view.v and extended with a persistent fact `R` of the node,
   obtained after running the lazy contents (here the `pbrel` observation, from
   `ltype_bown_obs_keep`), which the `Leaf` callback needs. New: `ptr_bcell_view`,
   `vbytes_frz_shr_bor`, `leaf_share_vview_at`, `leaf_share_view_at`, `vbytes_grd_at_grd`,
   `rleaf_bown_sized`, `share_view_leaf_sized`, `slice_bnode_rfn`, `array_bnode_rfn`,
   `concat_bnode_rfn`, `big_sepL2_imap_l'`, `llftl_bor_equiv`, `bor_big_sepL2_share`,
   `uniq_bnode_sep_pure`. Deleted: `ptr_vcell_view`, `ptr_cell_view`, `leaf_share_vview`,
   `uniq_node_sep_pure`, `bor_big_sepL_share`, `ltype.v`'s `llftl_bor_cpd_contents(_step)`.
24. place_res_rslv.v: `proph_idx_bor_gen_resolve_share_rsv` lets the **pinning view shift choose
   the controller** `uπ` (with a property `Ψ`) and indexes the payload by it (the bytes of the
   contents are only known when the body is open); `uniq_res_cpd` resolves at
   `λ π, (prfn_den r' π, ((wπ π).2.1, …))` — the bytes of the contents, which depend on the
   reservation by `cpd_body`'s `prfn_bdep` — and shares the contents at that byte state.
25. The place layer at exact bytes: place_res_ops.v (unblocking a blocked leaf of a view gives
   back the frozen bytes and the **joint** equalizer; new `proph_eqz_obs_by_share_b`, the value
   observation is the first component of the joint one; the shared-blocked leaf is restored at
   its frozen bytes), place_read.v, place_share.v, place_fat.v (the shared-blocked leaves of
   places and views are destructed with their byte state), place_root.v (`rofty_owned_share`
   freezes the bytes before sharing). The unfold/fold conversions below a unique borrow are at
   the byte-indexed interpretation, with new byte-level conversions:
   `ownptr_ofty_unfold_bown`/`_fold_bown` (place_proj_cases.v),
   `union_ofty_unfold_bown`/`_fold_bown` (place_union.v),
   `ltype_bown_slice`, `slice_ofty_bown_l`/`_r` (slice_uniq_place.v, replacing
   `slice_ofty_own_l`/`_r`), `tstruct_fat_bown_l`/`_r` (place_fat.v, replacing
   `tstruct_fat_own_gen` at the conversions); their `cpd_rebody` callers give `⌜prfn_bdep r' bπ'⌝`
   (`ltype_bown_dep`) and the `pbrel` observation (`ltype_bown_obs_keep`).
26. **The example.** New `pbrel_int` (prophecy/pbrel.v: an integer is related to the plain bytes
   of its encoding), `cbrel_inh_int` (typing/uniq_util.v: the byte constraint of an integer type
   is inhabited), **`uniq_bor_future_fbytes`** (typing/slice_uniq.v: the typing form of
   `uniq_own_future_fbytes`, next to `uniq_bor_future_pmeta`) and
   **typing/examples/uniq_fbytes.v**: `fn keep_fbytes(x: &mut u32) -> &mut u32 { x }`, whose spec
   promises `pbrel (uniq_bor_future x π) (uniq_bor_fbytes x π)` although the borrow is returned
   unresolved (the fact a union's lender needs of a reborrow of one of its fields, §2).

### 10.6 Outcome of P2′

Branch `byteproph-p2`, merged into `memory-model` (see the merge commit). With P0 and P1′, byte
prophecies are complete for `&uniq` outside unions (P3/P4 change the unions): every `&uniq` body,
every compound body and every region of a place in `Owned` mode tracks the fancy bytes of its
referent, the bytes of a reborrow are resolved together with its value, and the final bytes of a
borrow are related to its final value (`uniq_own_future_fbytes`, `uniq_bor_future_fbytes`).

- **No `&uniq` rule statement changed**, and no example changed. The changed statements are all
  in the uniq, loan and place infrastructure; they are listed per session in §10.5 (the main
  ones: `pc_cstr`, `proph_loan`, `proph_idx_bor_gen_map`/`_resolve_share(_rsv)`/`_reborrow`/
  `_preresolve_rsv`, `uniq_gbody`, `cpd_body`, `cpd_own`, `leaf_contents`, the four blocked and
  shared-blocked leaves, `uniq_lender_unblock`/`_settle`, `uniq_body_transform*`,
  `uniq_body_reborrow`, `cpd_rebody(_gen)`, `cpd_unfold`/`fold_uniq(_gen)`,
  `struct_ofty_unfold`/`fold_uniq`, `owned_bytes_unblock` & co., `pctx_gcloser`/`vcloser`/
  `vfcloser`, `view_leaf`, `view_struct`, `share_view_stmt`, `proph_bor_tok_rsv_unnest`,
  `UnsizeUniq` (one more field), `PlaceProph` (one more argument)).
- **Deviations** from §4–§7, each forced and written up where it was found: the guard
  `¬ cbrel_inh` in `pc_cstr` (§10.5 item 1), the **joint** value/bytes equalizer of a prophetic
  leaf (§10.5 "Findings"), the non-atomic reborrow, the byte maps `fb` of the transforms at the
  metadata of the new value (item 22), the strengthened `pbrel` (option (A), item 12), the
  metadata observations in `rblk_owned_b`/`blocked_uniq`/`cpd_own` ((A2)+(O1), item 13), the byte
  prophecy in the refinement of a prophetic leaf ((R1), item 17), and the sizedness of a non-fat
  leaf from the node rather than from `lty_uknode` ((G6), item 18).
- **Axioms**: unchanged, `functional_extensionality_dep` and `Eqdep.Eq_rect_eq.eq_rect_eq`;
  `classic` is **not** used (item 5). `type_soundness` is closed, and so is the new example
  (`keep_fbytes_type`: "none (closed)" in the axiom table of interface.md).
- **Build**: clean `make -j8` in 1875 s (31 min 15 s) on the 8-core machine, against 1402 s
  before P2′ (design_docs/build-performance.md): the byte state roughly doubles the size of the
  interpretation of place types, and `typing/ltype.v`, `typing/bown_obs.v` and
  `typing/place_res_view.v` are the files that grew most. `make interface` takes 15 min.
- **interface.md**: +255/−207 lines, mostly line numbers. The statements that changed in the
  report: `pc_cstr` (the byte relation), `uniq_body_reborrow`, `cpd_rebody`, `leaf_contents`,
  `uniq_body_transform_dep`, `view_leaf`-related entries; the "Byte prophecies" section loses
  `bown_leaf_hyp` (deleted) and gains `pbrel_nocell_plain`, `place_rfn_brel`, `ltype_bown_obs`,
  `ltype_bown_dep`, `uniq_own_future_fbytes`, `uniq_bor_future_fbytes`; `ltype_own_bown` is now
  an equivalence without a hypothesis. The new example is in the axiom table.
- **Size**: +6,946/−2,706 lines over 48 files (against `memory-model` at `8e50722`).

### 10.7 Notes for P3/P4
- `pbrel`'s union case must become the full U-1 (b) case (entries on
  `union_fbytes`/chunks, §4.1) and `pbrel_repr`'s union case then needs `syn_fval_val`
  (typing/bytes_layout.v:625; move it to syn_type.v or pbrel.v) and `pbrel_used`.
- `fbytesₛ` is the type of the chunk bytes too (`list fbyte`), so U-1 (b)'s
  `proph_interp (unionₛ …)` can reuse it.
- `union_bnode` (typing/ltype_bytes.v) already writes the bytes of an unfolded union as
  `b1 ++ field ++ b2`, the region that U-1 (b)'s `prfn_den_b` reads the chunks from; B6 ties
  `b1`, `b2` to `x.1`.
