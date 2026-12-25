# Droppable borrows, `uninit` over a layout metadata, and box drop functions

Design pass, no proofs. Against `memory-model` at ddf6d8a. The open decisions are collected in
§8, and the soundness and provability flags in §9.

## 0. The request, and the earlier drop plan

The user's request (2026-11-23):

> Define a type `&uniq_droppable{κ} t` which only returns ownership of the raw bytes, but not
> ownership of t. Extend uninit so that (like pcell) it is parameterized by an arbitrary
> layout_meta, thus allowing it to apply to unsized types. Also the ghost coercion that turns any
> place into `OfTy (uninit _)` should work for unsized places as well. Next, define a type
> `drop_box_fn_ty lm` which is the type of a function that takes
> `&uniq_droppable{κ} (box_ty (uninit lm))` as input. Define a function that deallocates the box
> and prove that it has this type. In the interface doc, create a new section for 'drops'. Leave
> existing drop-related lemmas alone. Finally add a rule `type_borrow_droppable_place_instr` which
> is like `type_borrow_place_instr` except it leaves `(Blocked (uninit lm) α)` behind.

**Where the earlier plan lives.** `design_docs/`, the git log of all branches and the untracked
user files (`prophecy_plan.md`, `verus-belt-improvements.md`,
`proposed-abstraction-guarded-mutable-borrows.md`, `gmb_model_proposal.md`) contain no drop plan.
Every match for "drop" in them is about the existing `drop_boxes` / `type_drop_oplace_*` rules or
about freeing nested unsized boxes (nested-box-slice-places.md §G-a, N3, F4). The plan exists
only in the session transcript and the auto-memory (`verus-belt-known-gaps.md`):

- **2026-11-22.** The user queued four parts: (1) `uninit` over a `layout_meta`, like `pcellₛ (lm:
  wf_lm)`; (2) the place-to-`OfTy (uninit _)` coercion for unsized places; (3) `drop_box_fn_ty lm`,
  the type of a function taking `&uniq{κ} (box_ty (uninit lm))`, with a deallocating function
  proved to have it; (4) a "Drops" section in the interface report, with the existing drop
  lemmas left alone. The agent noted one open point: what does the lender get back once the box
  has been freed? A freed box is not a valid `box_ty (uninit lm)`. Later the same day the user
  scrapped the whole item.
- **2026-11-23.** The plan came back with `&uniq_droppable{κ} t` added (the lender gets back only
  the raw bytes) and with `type_borrow_droppable_place_instr`. This is the fix for the scrapped
  variant: `&uniq{κ}` must give back a `box_ty (uninit lm)`, so the callee cannot free the box.

The sized forget rules this plan builds on are done: `type_forget_place_instr` and
`type_forget_oplace_uninit_instr` in `typing/place_forget.v`.

## 1. `&uniq_droppable{κ} ty`

### 1.1 What the lender needs: a prophecy variable

The lender is the place left as `Blocked (uninit lm) α`. In `Owned` mode a blocked leaf is
refined *prophetically*. `lty_rfn` gives it `PlaceGhost x₀ ξi` (lstate.v:170): the value and the
fancy bytes are those of the prophecy variable `uniq_prvar x₀ ξi : uniq_cellₛ 𝔅`. The variable is
found in the blocking map (`(pctx_vpath K, ξi) :: ζm`, as in the post of
`type_borrow_place_instr`). The interpretation `blocked_owned` / `rblk_owned_b` (uniq_util.v:635,
ltype.v:764) relates the byte state `PlaceGhostB x₀ ξi` to the denotation (`pbrel`). Its
inheritance gives back exact bytes, together with the joint equalizer `place_rfn_brel` of that
variable. So `Blocked (uninit lm) α` *requires* a prophecy variable `ξ := uniq_prvar m ξi` of
type `uniq_cellₛ (uninitₛ lm)`, where `m` is the uninit value (§2.2: `()` when sized, the length
when unsized), together with its controller, from which the lender takes the equalizer.

Bytes inside boxes need this prophecy (box-bytes.md, byte-prophecies.md): an enclosing box value
`((l, bs), v)` refers to the final bytes of the leaf. The *value* part of the variable is fixed
in advance (an `uninit` value is determined by its metadata), but the *bytes* part is not: the
callee may leave any bytes behind.

**Answer to "does it have a final value / prophecy?"** The spec-visible value of
`&uniq_droppable{κ} ty` has **no** future component. Internally it holds a prophecy variable over
`uniq_cellₛ (uninitₛ lm)`, whose value component is fixed and whose byte component is the final
raw bytes. The borrower keeps the controller in step with the bytes it leaves. The lender gets
the controller at `[†κ]` and resolves the variable itself (`proph_ctrl_eqz`, as for `&uniq`), so
the borrower never has to resolve anything. Leaking the droppable borrow is sound.

### 1.2 Model type: reuse `at_thin_ptrₛ 𝔄`

```coq
Program Definition uniq_drop_ty {𝔄} (κ: lft) (ty: type 𝔄) : type (at_thin_ptrₛ 𝔄) := {| … |}.
Notation "&uniq_droppable{ κ } ty" := (uniq_drop_ty κ ty) : lrust_type_scope.
```

The value is `(l, x)`: the address of the referent and its *current* value. Reusing `at_thin_ptrₛ`
(as `shr_ty` and `fn_ptr_ty` do) adds no constructor to `syn_type`. The MiniRust value
(`ptr_val l (syn_pmeta x)`, thin or fat), `pbrel`, `syn_meta` and `vπ (l, x) π = (l, vπ x π)` all
come for free. The internal names (`ξi`, `idx`, depths, ghost names) are existentially
quantified in the ownership. The rule that creates the borrow chooses `ξi` and gives it to the
lender through the post (`∀ ξi, …`, §5).

### 1.3 Borrow structure: a new body for an `uninit` prophetic borrow

The obvious encoding is `&uniq{κ} (uninit lm)` plus `ty_gho_own ty x` kept on the side. It
**does not work as is**. `uniq_gbody` (uniq_util.v:882) quantifies the byte tree of the pinned
state `∃ tπ, ghost_var (cell_γ c) ½ (lstate_t p r tπ)` separately from the controller bytes
`(wπ π).2.1` that the contents use. Only `cpd_body` links the two. So a borrower holding an
`uninit` body cannot learn the current bytes at the referent, and it needs them in order to
read `x` back (e.g. to load the box pointer). The droppable borrow therefore uses its own body,
which implies `uniq_gbody`, so that the *lender* side stays the lender of an ordinary
`&uniq{κ} (uninit lm)`.

```coq
(* lm := syn_ulm 𝔄 (§2.1), m := uninit_of x : ~~(uninitₛ lm) (§2.2), pm := syn_pmeta x *)
Definition udrop_body {𝔄} (lm: wf_ulm) (γb: gname) (pm: ptr_meta) (tid: thread_id) (l: thin_ptr)
    (c: ~~ (uniq_cellₛ (uninitₛ lm))) (wπ: proph (uniq_cellₛ (uninitₛ lm))) : iProp Σ :=
  ∃ fbs fv, ⌜∀ π, (wπ π).1 = c.1 ∧ (wπ π).2.1 = fbs⌝ ∗     (* controller pinned to the bytes *)
    ghost_var γb (1/2) fbs ∗                               (* the link, other half: borrower *)
    rfbytes_at (uninit lm) pm l fv fbs ∗                   (* exact plain bytes at l *)
    ghost_var (cell_γ c) (1/2) (lstate_triv c.1) ∗         (* the trivial pinned state *)
    ⧖(S (cell_d c) `max` cell_g c).

Lemma udrop_body_gbody lm γb pm tid l c wπ :
  udrop_body lm γb pm tid l c wπ ⊢ uniq_gbody κp (uninit lm) pm tid l c wπ.
  (* p := PatLeaf, r := inl (PlaceIn c.1); leaf_contents: the root bytes, and a trivial
     guarded payload (ty_gho_own of uninit is True, ty_lft is static) *)
```

The ownership predicate, written in the style of `uniq_ty` and `own_ty`:

```coq
ty_gho_own (l, x) d g tid :=
  κ ⊑ ty_lft ty ∗ ⌜ty_vvalid ty l x⌝ ∗ [S(d') := d]
  ∃ ξi d1 g1 idx γ γb fbs,
    ⌜S d1 ≤ d ∧ g1 ≤ g⌝ ∗
    uniq_tokγ (uninit_of x) ξi d1 g1 idx γ ∗                  (* .VO, idx token, state half *)
    proph_idx_bor_gen κ (uniq_prvar (uninit_of x) ξi) idx
      (udrop_body (syn_ulm 𝔄) γb (syn_pmeta x) tid l) ∗
    ghost_var γb (1/2) fbs ∗ ⌜syn_vfbytes_ok x fbs ∧ Forall is_plain fbs⌝ ∗   (* the link *)
    ▷ ty.(ty_gho_own) x d' g tid                              (* ownership of x: never given back *)
```

The ghost ownership of `x` sits *outside* the borrow, as in a box. The borrow contains only raw
bytes. This is the sense in which the type "only returns ownership of the raw bytes". (D3 in §8
gives the alternative: `x`'s ownership inside the borrow behind a ghost-variable disjunction.)

The remaining fields:
- `ty_gho_res` is the same as `ty_gho_own`. Resolving is `resolve_just`: dropping a droppable
  borrow unused leaks `x`, and the lender still gets its bytes.
- `ty_gho_pers` is `⌜ty_vvalid ty l x⌝ ∗ ▷ ty_gho_pers x`, as for a box.
- `ty_lfts` is `κ :: ty_lfts ty`; `ty_E` is `ty_E ty ++ ty_outlives_E ty κ`.
- `ty_meta`, `ty_val` and `ty_fval` are the syntactic ones.
- **Sharing:** `ty_shr := default_shr ty_gho_own` (a guard of the ownership, as `uninit` and
  `fn_ptr_ty` do; recommendation of D4). A plain `True` is **not** provable: `ty_shr_guard_proph`
  needs guards of the tokens of `ξl x` whenever `ty` carries prophecies. The structural form
  (read access through `&&uniq_droppable`) is left for later.

### 1.4 Interaction with box bytes

`&uniq_droppable{κ} (box_ty (uninit lm))` has value `(l, ((l', fbs'), m'))`:
- `l` is the referent, i.e. where the box pointer is stored;
- `l'` is the pointee of the box;
- `fbs'` are the exact plain bytes of the pointee (`vbytes_frz (uninit lm) l' m' fbs'`, from
  `own_ty`);
- `m'` is the pointee's uninit value (its length when unsized).

The link fact `syn_vfbytes_ok x fbs` with `x = ((l', fbs'), m')` says that the bytes at `l` decode
to `ptr_value l' (syn_pmeta m')` (`pbrel` of `boxₛ`). This is what the move-out rule (§4.2) needs
in order to load the box. The pointee bytes `fbs'` belong to `x`'s ownership (outside the
borrow), so freeing the pointee never touches the borrow.

### 1.5 Laws

None of these are needed for this request. Recommended as follow-ups:
- `uniq_drop_resolve : resolve E L (&uniq_droppable{κ} ty) (const (const True))`. **Needed**,
  so that the argument can be consumed (or `resolve_just` for `type_fn`'s
  `tctx_incl_resolve_head`).
- `Send ty → Send (&uniq_droppable{κ} ty)`: the body does not mention `tid` except through
  `rfbytes_at` of `uninit`, which is thread-independent. Under `default_shr`,
  `Sync (&uniq_droppable{κ} ty)` follows from `Send` (`sync_default`).
- Subtyping: covariant in `ty`, since `x`'s ownership is never given back to the lender. This
  needs `syn_ulm 𝔄 = syn_ulm 𝔅` and `syn_bincl` for the link. Lifetime shortening `κ' ⊑ κ` uses
  `proph_idx_bor_gen_shorten`. Calling `drop_box_fn_ty` instantiates `κ := α` directly, so neither
  law is needed for the deliverable.

## 2. `uninit` over a layout metadata

### 2.1 Index: `wf_ulm`, normalized as `pcellₛ (lm: wf_lm)`

These go in `lang/minirust.v`, next to `cell_meta` and `wf_lm`:

```coq
Definition pad_mty (m: mty) : mty := MTuple [] (mty_size m) (mty_align m).
Definition pad_sm (m: mty) : sized_meta := SM (pad_mty m) [] (PBAny (mty_size m)).

(** The metadata of uninitialized memory of the layout of [lm]: the same sizes, alignments,
    kind and layout strategy; no cells, any bytes, padding-only MiniRust types. *)
Fixpoint uninit_meta (lm: layout_meta) : layout_meta :=
  match lm with
  | LMSized sm => LMSized (pad_sm sm.(sm_mty))
  | LMSlice em => LMSlice (pad_sm em.(sm_mty))
  | LMTail H hms tm => LMTail H (pad_mty <$> hms) (uninit_meta tm)
  | LMInvalid k => LMInvalid k
  end.

Definition ulm_wfb (lm: layout_meta) : bool := lm_wfb' lm && bool_decide (uninit_meta lm = lm).
Definition wf_ulm : Type := { lm : layout_meta | ulm_wfb lm = true }.
Definition mk_wf_ulm lm (H: ulm_wfb lm = true) : wf_ulm := lm ↾ wfb_canon H.
Definition ulm_sz (n a: nat) : wf_ulm :=          (* the existing ↯{a} n *)
  mk_wf_ulm (LMSized (SM (MTuple [] n (uninit_align n a)) [] (PBAny n))) (ulm_sz_wfb n a).
```

Here `lm_wfb'` is the well-formedness part of `lm_wfb` without the cell condition. In
`prophecy/syn_type.v`, next to `syn_wlm`:

```coq
Definition syn_ulm 𝔄 : wf_ulm := mk_wf_ulm (uninit_meta (syn_meta 𝔄)) (ulm_wf_uninit_meta _ (syn_meta_wf 𝔄)).
Lemma syn_ulm_sized 𝔄 : syn_sized 𝔄 → syn_ulm 𝔄 = ulm_sz (syn_bsize 𝔄) (syn_align 𝔄).
  (* via syn_layout_uninit's argument: the alignment is a power of two dividing the size *)
```

Facts to prove about `uninit_meta`, for every `pm`: it preserves `lm_kind`, `lm_align`,
`lm_strategy`, `lm_valid` and `mty_size (lm_vmty _ pm)`; it is idempotent; and it preserves
`lm_wf`. For the `LMTail` case, check that `sl_hwf H` only uses the sizes and alignments of the
head fields, so that it holds at `pad_mty <$> hms`.

### 2.2 The syntactic type

The constructor becomes `uninit_lmₛ (_: wf_ulm)`. The current name stays as an abbreviation, so
that no existing statement or program text changes:

```coq
| uninit_lmₛ (_: wf_ulm)                         (* in Inductive syn_type *)
Notation uninitₛ n a := (uninit_lmₛ (ulm_sz n a)).

(* the carrier: nothing for a sized layout, the length for a slice / slice-tailed struct *)
Definition ulm_car (k: meta_kind) : Type := if k is MKLen then nat else unit.
| uninit_lmₛ lm => ulm_car (lm_kind (`lm))        (* indep_interp, proph interp *)
| uninit_lmₛ lm => λ x π, x                      (* vπ; ξl = []; syn_abstract = id *)
| uninit_lmₛ lm => `lm                            (* syn_meta *)
| uninit_lmₛ lm => lm_kind (`lm)                  (* syn_kind *)
| uninit_lmₛ lm => ulm_pmeta (lm_kind (`lm))      (* syn_pmeta, sem_pmeta: PMLen n / PMThin *)
| uninit_lmₛ lm => λ _, if lm_sized (`lm) then Some (VTuple []) else None     (* syn_val *)
| uninit_lmₛ lm => λ x, Some (ulm_fval (`lm) (ulm_pmeta _ x))                 (* syn_fval *)
| uninit_lmₛ lm => true                           (* syn_nocell *)
(* pbrel *)
| uninit_lmₛ lm => λ x fbs, ∃ bs, fbs = inr <$> bs ∧
                     length bs = mty_size (lm_vmty (`lm) (ulm_pmeta _ x))

Definition uninit_of {𝔅} (y: ~~𝔅) : ~~(uninitₛ' (syn_ulm 𝔅))   (* the length of y, or () *)
Lemma syn_pmeta_uninit_of y : syn_pmeta (uninit_of y) = syn_pmeta y.
```

`ulm_fval lm pm` is the fancy value of the decoding of any plain bytes at
`lm_vmty (uninit_meta lm) pm`:
- `FVTuple []` for a sized layout;
- the array of `FVTuple []` for a slice;
- the tuple of the padded head fields and the tail for `LMTail`.

Key lemma `uninit_vmty_decode`: any `bs` of the right length decodes to `ulm_fval`. This is the
reason for the padding-only MiniRust types.

With the kind-dependent carrier, `~~(uninitₛ n a)` reduces to `()` also for abstract `n` and `a`
(`lm_kind (LMSized _) = MKThin` by computation). So the `(() : ~~ (uninitₛ …))` in
`place_forget.v` and the `post -[((x.1.1, ()), [])]` of `type_uninit_oplace_instr` still type
check unchanged. Also `syn_meta (uninitₛ n a)` is convertible to the current
`LMSized (SM (MTuple [] n (uninit_align n a)) [] (PBAny n))`.

### 2.3 The semantic type

```coq
Program Definition uninit (lm: wf_ulm) : type (uninit_lmₛ lm) := {| (* as now: True, default_shr *) |}.
Notation uninit_sz n a := (uninit (ulm_sz n a)).
Notation "↯{ a } n" := (uninit_sz n a).   Notation "↯ n" := (uninit_sz n 1).
```

The instances `uninit_send`, `uninit_sync`, `uninit_resolve` and `uninit_res_own` are restated
for any `lm`. `uninit_copy` stays sized (`Copy` only needs `NoCell`, so it could also be general;
it is not needed). `uninit_plus_struct` is unchanged.

Fact to prove for unsized layouts, next to `subtype.v`'s `uninit_bytes`:

```coq
Lemma vbytes_own_uninit lm l m :
  vbytes_own (uninit lm) l m ⊣⊢
  ∃ bs, l ↦b bs ∗ ⌜length bs = mty_size (lm_vmty (`lm) (syn_pmeta m))⌝ ∗ ⌜thin_ptr_aligned l (lm_align (`lm))⌝.
```

### 2.4 Every current use of `uninit`, and what changes

The statements stay unchanged. A text change marked "rename" only touches internal names or
patterns, never a statement.

| File | Use | Change |
|---|---|---|
| `prophecy/syn_type.v` (22 sites) | constructor; `indep_interp` (l.119), proph interp (152, 194), `syn_type_beq` (218), `vπ` (501), `ξl` (595), `syn_abstract` (672), `uninit_align` and its lemmas (1019, 1651–1667), `syn_meta` (1191), `syn_mty_wf` (1742), the fixpoint proofs over `syn_type` | patterns `uninitₛ _ _` become `uninit_lmₛ _`; new cases in `syn_kind`, `syn_pmeta`, `sem_pmeta` and `syn_val`; **`syn_unsized` gets a 4th disjunct `∃ lm, 𝔄 = uninit_lmₛ lm`**, and `syn_fval_unsized`, `syn_vbsize_vmty` and the 16 users of these lemmas (syn_type.v, bytes_layout.v, lpath.v, ltype.v) get a new case |
| `lang/minirust.v` | none | add `pad_mty`, `uninit_meta`, `wf_ulm`, `ulm_sz` |
| `prophecy/pbrel.v` (l.133, 442) | `pbrel` case, the inversion lemma | generalized; equal for `ulm_sz n a` |
| `typing/bytes_layout.v` (l.530) | `syn_fbytes_uninit n a` | statement unchanged (through the abbreviation); add the unsized `vbytes` lemma (§2.3) |
| `typing/uninit.v` | `uninit n a`, instances, `uninit_plus_struct` | `uninit lm` with `uninit_sz` notation; instances generalized; pair split unchanged |
| `typing/subtype.v` | `uninit_bytes`, `uninit_aligned`, `type_new_bytes_instr`, `type_new_bytes` | statements unchanged (`↯{a} n`); the proofs unfold `uninit_align` through `ulm_sz` |
| `typing/place_forget.v` | `syn_layout_uninit`, `tctx_oplace_moved_uninit`, `type_forget_oplace_uninit_instr` | statements unchanged (they mention `uninitₛ (syn_bsize 𝔅) (syn_align 𝔅)`, now the abbreviation); the general rule is new (§3) |
| `typing/place_resolve.v` (l.1497, 1538) | `type_uninit_oplace_instr` (`↯{lty_align lt} n`) | unchanged; proof line 1538 unfolds `uninit_align` via `ulm_sz` |
| `typing/freeable_util.v`, `pcell.v`, `place_deep.v`, `place_memcpy.v`, `place_own.v`, `place_sum.v`, `place_write.v` | imports of `uninit`, comments | none |
| examples: `pcell_move.v` (`struct_offset UL [uninitₛ 4 4; …]`), `place_deep.v` (`boxₛ (uninitₛ 8 4)`), and 13 files using `↯` | the abbreviation and the notation | none, if the abbreviation keeps the name `uninitₛ` (D2) |

Expected cost: mechanical but wide (300–700 changed lines). The 4th unsized case is the main
cost. `Qed` times could change wherever `cbn` now has to unfold `ulm_sz` and its well-formedness
proof (see `wfb_canon` for `wf_lm`).

## 3. Forgetting an unsized place into `OfTy (uninit _)`

Today `type_forget_oplace_uninit_instr` needs `Sized 𝔅`. It goes through `Moved`, which exists
only for sized types (`pctx_movable_wf_to_moved`). `lty_fg` excludes slice place types and
`u = true` structs. The unsized version is a new rule. It goes straight to the uninit leaf at the
metadata of the current value:

```coq
Lemma type_forget_oplace_uninit_gen_instr {𝔅 𝔄} E L I p n (K: pctx 𝔅 𝔄) `{!PctxOwnedPath K}
    (lt: lty 𝔅) :
  pctx_nosum K → lty_fgv lt →
  typed_instr E L I +[p ◁ₗown{n} pctx_plug K lt] (Seq Skip Skip)
    (const +[p ◁ₗown{n} pctx_plug (pctx_retype K (uninit_lmₛ (syn_ulm 𝔅)))
               (OfTy (uninit (syn_ulm 𝔅)))])
    (λ post '-[x], post -[((x.1.1, pctx_reset K x.1.2 (uninit_of (pctx_get K x.1.2))), x.2)]).
```

- `lty_fgv` is `lty_fg` extended at fat positions: `SliceLty`, `ArrayLty n lt'` and
  `ConcatLty l r px` with fg parts, and `GStructLty L true None lts` whose head fields are sized
  and fg and whose tail is `lty_fgv`. The flag in the existing `ltype_own_ogcp o v …` says
  whether the place is at a fat position. `lty_fgv` only allows the unsized cases where
  `lty_wf` puts them, i.e. at fat positions.
- New conversion `ltype_own_fgv_open` (the fat analogue of `ltype_own_fg_open`), with output
  `fg_vout 𝔅 pm l := mem_bytes l (syn_msize 𝔅 pm) ∗ ⌜thin_ptr_aligned l (syn_align 𝔅)⌝`. Leaves at fat
  positions hold `rbytes` (`vbytes_own`). Their cells are dropped by `bytes_own_forget`, as the
  slice delete rule does.
- Retyping at an unsized hole: `pctx_retype` through `POwn` and through the tail `GPField … u=true`
  of a struct. This needs metadata versions of `lty_size_plug_retype` and `syn_layout_uninit`:
  `uninit_meta` preserves the kind, the alignment, the layout strategy and every value-dependent
  size, and `syn_pmeta (uninit_of y) = syn_pmeta y`. So the root box keeps its metadata, block
  size and validity (`oroot_ok`, `oroot_fr`).
- The existing `type_forget_oplace_uninit_instr` stays as it is. It could be re-derived from the
  general rule with `syn_ulm_sized`, but D5 recommends against that.
- Not extended: `type_forget_place_instr` (to `Moved`) at unsized holes. A movable unsized hole
  below an opened `&uniq` cannot be retyped. D6 records that this is out of scope.

## 4. `drop_box_fn_ty lm` and the deallocating function

### 4.1 Definitions

```coq
Notation box_ty ty := (own_ty (ty_bsize ty) ty).     (* new; own_blk ignores n when unsized *)

Definition drop_box_spec : fn_spec [at_thin_ptrₛ (boxₛ (uninit_lmₛ lm))] unitₛ unitₛ :=
  λ _ post _ '-[_], λ mask π, post () mask π.
Definition drop_box_fn_ty (lm: wf_ulm) : type (exec_funₛ unitₛ) :=
  (fn<κ>(∅; &uniq_droppable{κ} (box_ty (uninit lm))) → ())%T drop_box_spec.

(* the address and the size of the pointee of a box value e of uninit lm *)
Definition box_addr_expr (lm: wf_ulm) (e: expr) : expr :=
  if lm_kind (`lm) is MKLen then Proj 0 e else e.
Definition box_size_expr (lm: wf_ulm) (e: expr) : expr :=
  if lm_kind (`lm) is MKLen then UnOp (SizeOfOp (lm_strategy (`lm))) (Proj 1 e)
  else #(mty_size (lm_mty (`lm))).

Definition drop_box_fn (lm: wf_ulm) : val :=
  fn: ["b"] :=
    let: "bx" := Load Na1Ord (ptr_mty (lm_kind (`lm))) "b" in   (* move the box out *)
    delete [box_size_expr lm "bx"; #(lm_align (`lm)); box_addr_expr lm "bx"];;
    return: [#☠].
```

This is one program per `lm`: the case split on the kind is at the Coq level. The size comes
from MiniRust's `ComputeSize` (`ls_size_align_lm`, minirust_ops.v:345), as in `root_size_expr`
and `type_delete_own_tstruct_instr`.

### 4.2 New rules used by the proof

```coq
(* move the whole referent out of a droppable borrow; the borrow is consumed, the lender
   will get the (unchanged) raw bytes *)
Lemma type_udrop_move_instr {𝔄} `{!Sized 𝔄} E L I κ (ty: type 𝔄) p :
  syn_nocell 𝔄 → lctx_lft_alive E L κ →
  typed_instr E L I +[p ◁ᵥ &uniq_droppable{κ} ty] (Load Na1Ord (ty_mty ty) p)
    (λ w, +[w ◁ᵥ ty]) (λ post '-[a], post -[a.2]).

(* free a box of uninitialized memory of any layout *)
Lemma type_delete_own_uninit_instr E L I (lm: wf_ulm) p :
  typed_instr E L I +[p ◁ᵥ box_ty (uninit lm)]
    (delete [box_size_expr lm p; #(lm_align (`lm)); box_addr_expr lm p])
    (λ _, +[]) (λ post '-[_], post -[]).
```

- `type_udrop_move_instr`: use `κ`'s token. Open `proph_idx_bor_gen`
  (`proph_idx_bor_gen_tok_acc`) to get `udrop_body`, then combine the link halves: the bytes at
  `l` are `fbs` with `syn_vfbytes_ok x fbs`, plain, so they decode to `ty_val x` (`frepr` of a
  `NoCell` value). Do the `Load`, close the body unchanged, and drop the tokens. The value's
  ownership is `▷ ty_gho_own x` from the droppable (one later: the `[S(d') := d]` depth, as for
  a box).
- `type_delete_own_uninit_instr` follows `type_delete_own_slice_instr`, with a trivial
  resolution:
  - `own_ty`'s ownership gives `vbytes_frz (uninit lm) l' m fbs`, which is plain bytes
    (§2.3), and `freeable_sz (own_blk …) (ty_vsize …)`, which is full: `own_blk = ty_vsize`
    when unsized, and `n = ty_bsize` by `box_ty`;
  - `lm_valid` holds by `lm_vmty_invalid_size` (the box has a valid range);
  - `ls_size_align_lm` gives the value of `SizeOfOp`; then `wp_delete`.

### 4.3 The typing proof

```coq
Lemma drop_box_fn_type lm : typed_val (drop_box_fn lm) (drop_box_fn_ty lm) (drop_box_fn lm, ()).
```

1. `type_fn` gives `κ`, `ϝ` and `b ◁ᵥ &uniq_droppable{κ} (box_ty (uninit lm))`. `fp_E` contains
   `tyl_outlives_E`, so `ϝ ⊑ κ` and `κ` is alive (`solve_typing`).
2. `type_let` with `type_udrop_move_instr` (`syn_nocell (boxₛ _)` by computation). This gives
   `bx ◁ᵥ box_ty (uninit lm)`.
3. `type_seq` with `type_delete_own_uninit_instr`. This leaves `+[]`.
4. `type_jump` to `return` with `#☠ ◁ᵥ ()`. The spec is `post ()`.

No function heap is needed for the proof. A drop table would store `fn_ptr_ty (drop_box_fn_ty lm)`
values, made by `type_fn_alloc_instr` (`&ᶠ`) and called by `type_letcall_ptr`. An example
(§7, S6) can check this round trip.

## 5. `type_borrow_droppable_place_instr`

```coq
(* next to type_borrow_place_instr (place_puniq.v:1681); the place is owned (p ◁ₗown{n} lt is
   p ◁ₗ OwnPtrLty n lt, i.e. pctx_plug (POwn n K) lt) *)
Lemma type_borrow_droppable_place_instr {𝔅 𝔄} E L I p n (K: pctx 𝔅 𝔄) `{!PctxOwnedPath K}
    α (ty: type 𝔅) :
  syn_nocell 𝔅 → pctx_nosum K → pctx_bok (POwn n K) →
  elctx_sat E L (ty_outlives_E ty α) → lctx_lft_incl E L α (pctx_blft (POwn n K)) →
  lctx_lft_alive E L (pctx_alv (POwn n K) (OfTy ty) ⊓ pctx_balv (POwn n K) α) →
  typed_instr E L I +[p ◁ₗown{n} pctx_plug K (OfTy ty)] (&ᵘ (pctx_vptr (POwn n K) p))
    (λ w, +[w ◁ᵥ &uniq_droppable{α} ty;
            p ◁ₗown{n} pctx_plug (pctx_retype K (uninit_lmₛ (syn_ulm 𝔅)))
                                 (Blocked (uninit (syn_ulm 𝔅)) α)])
    (λ post '-[x], λ mask π, ∀ (m1: ~~ (at_thin_ptrₛ 𝔅)) ξi, m1.2 = pctx_get K x.1.2 →
       post -[m1; ((x.1.1, pctx_reset K x.1.2 (uninit_of m1.2)), (pctx_path K [], ξi) :: x.2)]
         mask π).
```

**Differences from `type_borrow_place_instr`:**
- **The context is retyped.** `Blocked (uninit lm) α : lty (uninitₛ lm)` has a different type
  from the hole. As in `type_forget_oplace_uninit_instr`, the rule therefore only holds on an
  owned path without sums or slice steps (`PctxOwnedPath`, `pctx_nosum`). It would be *unsound*
  below a `&uniq`, whose lender expects a `𝔅` back, and the `PctxOwnedPath` premise excludes
  that.
- The current value at the hole becomes `uninit_of m1.2`: `()`, or the length.
- `syn_nocell 𝔅` makes the borrowed bytes plain (D7).

**Proof outline.** Write `borrow_drop_wp_owned` and `borrow_drop_wp_fat` as copies of
`borrow_wp_owned` / `borrow_wp_fat` (place_puniq.v:818, 1453), with these changes:
- the leaf `OfTy ty` at `l` gives `cbytes ty x l` (plain, by `NoCell`) and `ty_gho_own x`;
- allocate the link `γb` for those bytes, and a loan for `uniq_prvar (uninit_of x) ξi` with
  the constant controller `(uninit_of x, fbs, …)`;
- create the borrow with `proph_loan_borrow_gen_pc` at body `udrop_body` instead of
  `uniq_gbody`;
- through `udrop_body_gbody`, the inheritance is exactly `uniq_lender α (uninit lm) (uninit_of x)
  ξi tid l`, so the existing code that builds the blocked leaf from a lender (`blocked_owned` /
  `rblk_owned_b` via `uniq_lender_unblock`) is reused at `ty := uninit lm`;
- close the retyped place as `tctx_oplace_moved_uninit` does (`pctx_reset`, `pctx_own_reset`,
  `lty_size_plug_retype` and their metadata versions from §3);
- the borrower side is the ownership of §1.3.

**Unblocking: no new rule.** `unblock_tctx_oplace` (place_own.v:259) at `ty := uninit lm` already
turns `Blocked (uninit lm) α` back into `OfTy (uninit lm)`. Its premise
`lctx_lft_alive E L (ty_lft (uninit lm))` holds trivially (static), and it supports fat
positions. Its spec says `vπ (pctx_get K x'.1.2) π = oplace_blk_fin K x π`, which is irrelevant
for an uninit value. D8 records the optional corollary with `x' = x`. Afterwards the stack slot
is freed by the existing `type_drop_oplace_instr` / `type_drop_oplace_fat_instr`, unchanged.

**Caller pattern** (the example of S6), for `b: Box<T>` in a local slot `p`:
1. The pointee is forgotten into `uninit (syn_ulm T)` with
   `type_forget_oplace_uninit_(gen_)instr` at `K := POwn _ PHole`, after its contents have been
   resolved or moved out.
2. The slot is borrowed with `type_borrow_droppable_place_instr` at `K := PHole`, giving
   `&uniq_droppable{α} (box_ty (uninit lm))`.
3. `drop_box_fn lm` is called.
4. `α` is ended and the slot unblocked; it is `OfTy (uninit (syn_ulm (boxₛ T)))`.
5. The slot is freed.

## 6. Interface report: a new "Drops" section

Add `== Drops` to the types part of `tools/interface/manifest.txt`, after "Function pointers",
containing:
- `check uniq_drop_ty` (`&uniq_droppable{κ} ty`: the lender gets back only raw bytes);
- `check type_udrop_move_instr`;
- `check type_delete_own_uninit_instr`;
- `print box_size_expr`;
- `check drop_box_fn_ty`;
- `check drop_box_fn_type` (plus an `!assumptions` line if the example is added);
- `check type_borrow_droppable_place_instr`.

Other entries elsewhere:
- "Uninitialized memory": `check uninit` now shows `uninit lm`; add `print uninit_meta`,
  `check uninit_sz`.
- "Read, move, write, memcpy": `check type_forget_oplace_uninit_gen_instr`, next to the existing
  forget rules.

The existing section "Resolve, drop, uninit" and its entries stay as they are (§12: typing rules
and types only; `udrop_body` and `ulm_fval` are internal and stay out).

## 7. Staged plan

| Stage | Content | Difficulty | Size (lines) |
|---|---|---|---|
| S1 | `uninit_meta`, `wf_ulm`, `ulm_sz`, `syn_ulm`; constructor `uninit_lmₛ`, all `syn_*` cases, `pbrel`, `uninit_vmty_decode`, the 4th unsized case everywhere; `uninit lm` with notations; every existing statement and example unchanged. `make vos` first, then the full build | medium, wide | 400–800 |
| S2 | `vbytes_own_uninit` and the facts of `uninit lm` at fat positions; `type_delete_own_uninit_instr` (testable alone: free a `Box<[T]>` forgotten into uninit) | low–medium | 200–350 |
| S3 | `type_forget_oplace_uninit_gen_instr`: `lty_fgv`, `ltype_own_fgv_open`, metadata retype lemmas; example: forget a `Box<[T]>` pointee and a `Box<S>` struct tail | medium–high | 500–1000 |
| S4 | `uniq_drop_ty`: `udrop_body`, `udrop_body_gbody`, obligations (`default_shr`), resolve, `Send`; `type_udrop_move_instr` | medium–high | 400–700 |
| S5 | `type_borrow_droppable_place_instr` (`borrow_drop_wp_owned` / `_fat`) | high | 500–1000 |
| S6 | `box_ty`, `drop_box_fn`, `drop_box_fn_ty`, `drop_box_fn_type`; caller example (§5, sized `Box<i32>` and unsized `Box<[i32]>`), optionally through `fn_ptr_ty` | low–medium | 200–400 |
| S7 | manifest "Drops" section, `make interface` (and `make interface-axioms` for the new examples) | low | — |

Order: S1 → S2 → S4 → S5 → S6 → S3 → S7. S3 only serves the unsized caller example, so it can
come last or be split off. S4 depends on S1 (`uninit_lmₛ` and `uniq_prvar` at it) but not on S3.

## 8. Open decisions

**D1. The carrier of `uninit_lmₛ lm`.**
- (a) Kind-dependent: `unit` when sized, `nat` (the length) when the kind is `MKLen`.
- (b) `nat` always.
- (c) `ptr_meta` with a kind side condition.

Recommendation: **(a)**. It is the only option that keeps `(() : ~~ (uninitₛ n a))` and the
other existing statements as they are. Under (b) and (c) the statements of
`type_uninit_oplace_instr` and of the forget rules change.

**D2. Names.**
- (a) Constructor `uninit_lmₛ lm`, abbreviation `uninitₛ n a`; semantic `uninit lm`, abbreviation
  `uninit_sz n a`, notations `↯{a} n` / `↯ n` re-pointed.
- (b) Constructor `uninitₛ lm`, abbreviation `uninit_szₛ n a`; the textual uses in statements,
  programs and two examples are renamed.

Recommendation: **(a)**. No existing statement or program text changes. The semantic type has
the name the user asked for (`uninit lm`).

**D3. Where the ownership of `ty` lives in `&uniq_droppable`.**
- (a) Outside the borrow, as a box does, with a ghost variable on the bytes as the link (§1.3).
- (b) Inside the borrow: `∃ o, ghost_var γ ½ o ∗ match o with Some y => bytes repr y ∗ ▷ ty_gho_own y
  | None => True end`, with the borrower holding `γ ½ (Some x)` (λRust style).

Recommendation: **(a)**. It is simpler (no lazy update for `ty_lft ty` inside the body), `Send`
is direct, and the body stays a raw-bytes body that implies `uniq_gbody`. (b) would be needed
only if a later rule shared the referent structurally.

**D4. The sharing predicate of `&uniq_droppable`.**
- (a) `default_shr ty_gho_own`.
- (b) Structural: `ty_shr ty (κ0 ⊓ κ) x` plus a guard of the referent bytes, as `uniq_ty`.
- (c) `True`.

Recommendation: **(a)**. (c) is not provable: `ty_shr_guard_proph` needs the tokens of `ξl x`.
(b) is a later step, only needed for `&&uniq_droppable T → &T`.

**D5. The existing sized forget rule.**
- (a) Keep `type_forget_oplace_uninit_instr` and its proof as they are; the general rule is new.
- (b) Re-derive the sized rule from the general one with `syn_ulm_sized`.

Recommendation: **(a)**, following "leave existing lemmas alone". (b) would remove about 80
lines but changes a working proof.

**D6. Scope of the unsized forget.**
- (a) Owned paths without sums (`PctxOwnedPath`, `pctx_nosum`), to `OfTy (uninit _)`.
- (b) Also to an unsized `Moved`.

Recommendation: **(a)**. `Moved` needs `Sized` throughout (`pctx_movable_wf_to_moved`,
`moved_leaf`).

**D7. Cells in the borrowed value.**
- (a) `syn_nocell 𝔅` on `type_borrow_droppable_place_instr` and `type_udrop_move_instr`.
- (b) Allow cells: the body holds fancy bytes, and the lender forgets the cells when unblocking.

Recommendation: **(a)**. Under (b), the inheritance of a blocked `uninit` leaf must give *plain*
bytes (`fbytes_at (uninit lm)`) at mask `lazyB`. `mem_cell_forget` needs the cell registry
(`gcells_ctx`, mask `↑gcellsN`, a later credit); whether `↑gcellsN ⊆ lazyB` and whether a credit
is available in the inheritance must be checked. `Box<uninit lm>` has no cells, so (a) is enough
for the drop use case.

**D8. Unblocking.**
- (a) The existing `unblock_tctx_oplace` at `ty := uninit lm`.
- (b) A corollary `unblock_tctx_oplace_uninit` whose spec says the value is unchanged (`x' = x`).

Recommendation: **(a)**. (b) cannot be derived from the statement of `unblock_tctx_oplace`: its
link between `x'` and `x` is under an observation, not a pure fact. It would need a modified copy
of the proof, which uses that the final value's metadata is the initial one, which determines an
uninit value. Add it only if an example needs the value.

**D9. `box_ty`.**
- (a) Notation `box_ty ty := own_ty (ty_bsize ty) ty`.
- (b) Parameterize `drop_box_fn_ty lm n`.

Recommendation: **(a)**. It fixes the block size to that of the pointee, which the free needs.
For an unsized pointee `own_blk` ignores `n`.

**D10. Laws for `&uniq_droppable` now.**
- (a) Only `uniq_drop_resolve`.
- (b) Also `Send`, `Sync`, subtyping and shortening.

Recommendation: **(a)** now. (b) as a follow-up when a client needs it (e.g. vtables).

**D11. Place rules through `&uniq_droppable`** (deref places, reads and writes of fields,
reborrows).
- (a) None now: the only access is moving the whole referent out (`type_udrop_move_instr`).
- (b) A new `bor_kind` for droppable referents.

Recommendation: **(a)**. (b) is a new mode of the whole place machinery: a large project.

## 9. Soundness and provability flags

1. **`&uniq{κ} (uninit lm)` plus side ownership cannot implement the droppable borrow.**
   `uniq_gbody` does not tie its pinned byte tree to the controller bytes, so a borrower cannot
   know what the referent holds. The droppable borrow needs its own body with a byte link
   (`udrop_body`, §1.3). The lender side can still be the one of `&uniq{κ} (uninit lm)`, through
   `udrop_body_gbody`.
2. **A prophecy variable is unavoidable.** `Blocked` leaves in `Owned` mode are refined by
   `PlaceGhost x₀ ξi`, which needs a variable of type `uniq_cellₛ (uninitₛ lm)` whose bytes are
   the final bytes. The droppable borrow has no *spec-visible* future, but it does carry this
   variable.
3. **The rule is unsound below a `&uniq`, a sum or a slice element.** The context is retyped
   from `𝔅` to `uninitₛ lm`, and an enclosing `&uniq` expects a `𝔅` back. The rule is therefore
   stated only for `PctxOwnedPath` with `pctx_nosum`.
4. **A trivial sharing predicate is not provable** for referents with prophecies
   (`ty_shr_guard_proph`), D4.
5. **Cells:** without `NoCell`, the lender would get fancy bytes, but `uninit` requires plain
   bytes. Not provable unless the inheritance can forget the cells (D7(b), mask unchecked).
6. **The unsized forget cannot go through `Moved`.** It must be a direct proof (§3). There is no
   unsized `Moved`.
7. **The 4th unsized type** (`uninit_lmₛ lm` with an unsized `lm`) invalidates every proof that
   case-splits with `syn_unsized` (16 users) and every `destruct 𝔄` fixpoint proof in
   syn_type.v. It does not invalidate `syn_fbytes_unsized` (no static bytes for unsized types):
   the unsized uninit bytes are value-dependent (`vbytes`), like those of slices.
8. **`uninit_meta` at `LMTail`** keeps the head layout `H` with padded head types. That
   `sl_hwf H (pad_mty <$> hms)` follows from `sl_hwf H hms` is unchecked: it holds if `sl_hwf`
   only uses sizes and alignments. Otherwise `uninit_meta` must keep `hms` and `ulm_fval` must
   decode them, which fails for non-padding head fields (e.g. `MInt` on uninit bytes). Then the
   unsized `uninit` of a struct with a tail would need `LMTail` with a different head
   representation.
9. **Leaking is sound.** If the callee never moves out, `x`'s ownership leaks, its `&uniq`
   prophecies stay unresolved (as with the forget rules), and the lender still gets the bytes
   and resolves its own variable.

## 10. Implementation notes

Decisions D1–D11 were approved with all recommendations. What the implementation does
differently from the design above, by stage:

**S1 (uninit over a layout metadata).**
- `pad_mty`, `pad_sm`, `uninit_meta`, `lm_wfb_nc`, `ulm_wfb`, `wf_ulm`, `mk_wf_ulm`,
  `uninit_align` (moved from `syn_type.v`) and `ulm_sz` are in `lang/minirust.v`. Flag 8 of §9
  is resolved: `sl_hwf H (pad_mty <$> hms)` follows from `sl_hwf H hms` (`sl_hwf_pad`: the
  well-formedness of a tuple only uses the sizes, alignments and well-formedness of its fields).
- The fancy value of an `uninit_lmₛ lm` value is `fv_lift (ulm_val lm pm)` (`ulm_val`,
  `lang/minirust.v`): a tuple of empty tuples, one per slice element / head field, and the
  value of the tail. For `LMInvalid` it also encodes the length, so that the fancy value
  determines the metadata (`syn_fval_pmeta`, `ulm_val_len_inj`).
- `syn_nocell (uninit_lmₛ lm)` is `lm_sized lm`, not `true`: every unsized type counts as
  having cells (`syn_nocell_unsized`, `syn_fval_nocell`: an unsized value has no MiniRust value
  but a fancy value).
- `syn_val (uninit_lmₛ lm)` is `Some (VTuple [])` when `lm` is sized, else `None`.
- `syn_vbsize` and `syn_msize` (`typing/lstate.v`, `typing/ltype.v`) get an `uninit_lmₛ` case
  (the size of the value-dependent MiniRust type), as for `pcellₛ`.
- `syn_ulm` and `uninit_of` are not in `syn_type.v` but in the new file `typing/uninit_lm.v`
  (with the S2 facts), so that adding them does not rebuild the whole development.

**S2 (unsized uninit facts, delete).**
- New file `typing/uninit_lm.v`: `syn_ulm`, `syn_ulm_sized`, `uninit_of`,
  `syn_pmeta_uninit_of`; `uninit_meta_vmty_decode` / `ulm_vmty_decode` (any bytes of the right
  length decode to `ulm_val`, for a valid metadata); the bytes of `uninit lm` in two directions,
  `vbytes_own_uninit_bytes` (any `lm`) and `vbytes_own_uninit_intro` (needs `lm_valid`: no bytes
  decode at an invalid metadata), instead of one `⊣⊢`; `vbytes_frz_nocell_uninit_of` (the exact
  bytes of a value without cells are exact bytes of `uninit (syn_ulm 𝔅)` at its metadata).
- New file `typing/drop_box.v`: `box_ty`, and `box_size_expr lm e :=
  UnOp (SizeOfOp (lm_strategy lm)) (UnOp MetaOp e)` and `box_addr_expr e := UnOp ThinPtrOp e`.
  MiniRust's `MetaOp` and `ThinPtrOp` work for thin and fat pointers alike, so there is no
  case split on the kind at the Coq level (and `box_addr_expr` has no `lm` argument).
  `type_delete_own_uninit_instr` is stated as designed with these expressions.

**S4 (`&uniq_droppable{κ} ty`, `type_udrop_move_instr`).** New file `typing/uniq_drop.v`.
- The body is indexed by the bytes: `udrop_body lm fbs l c wπ` holds `vbytes_frz (uninit lm) l
  c.1 fbs` with the controller pinned to `(c.1, fbs)`, half of the ghost variable of `c` at the
  trivial state and `⧖(S (cell_d c) max cell_g c)`. The borrower's ownership has the same
  `fbs` with `syn_vfbytes_ok x fbs`, so the link ghost variable `γb` of §1.3 is not needed: the
  only access (D11) is the move-out, which leaves the bytes unchanged. `udrop_body_gbody` holds
  for every `κp` and `tid`, at the metadata of `c.1`.
- The borrower's cell is `uniq_cell (uninit_of x) 0 0 γ` (the depths of the body are 0); the
  other half of the ghost variable is not kept.
- The ownership has no `κ ⊑ ty_lft ty` (nothing of `ty` is in the borrow); `ty_E` still has
  `ty_outlives_E ty κ`.
- **D4 changed:** the sharing predicate is the box-like structural one,
  `⌜ty_vvalid ty l x⌝ ∗ ▷ [S(d') := d] ty_shr κ0 x d' g tid`, not `default_shr`.
  `default_shr` is not provable: its `ty_shr_guard_proph` needs a guard of the tokens of
  `ξl x` from a guard of `ty_gho_own x`, which a generic `ty` does not give (only its sharing
  predicate does). The structural predicate is proved as for `own_ty`.
- `type_udrop_move_instr` is as designed (premises `syn_nocell 𝔄`, `lctx_lft_alive E L κ`).

**S5 (`type_borrow_droppable_place_instr`).** In `typing/uniq_drop.v`.
- **Weaker premises than §5:** only `syn_nocell 𝔅` and `pctx_nosum K` (with
  `PctxOwnedPath K`). `syn_nocell 𝔅` implies that `𝔅` is sized (`syn_nocell_unsized`), so
  `pctx_bok` holds and is dropped. The lifetime premises of `type_borrow_place_instr` are not
  needed: on an owned path no borrow is opened (no `pctx_alv`/`pctx_balv` guard), no blocked
  lifetime has to be included in an enclosing borrow (`pctx_blft`), and the droppable borrow
  does not carry `α ⊑ ty_lft ty` (`ty_outlives_E`).
- The proof is not a copy of `borrow_wp_owned` through `vroot_acc` and its closer (which keeps
  the type of the hole): it follows the strong write `wp_vplace_wacc_own` (the hole and the
  rest of an owned path, `ltype_own_gplug`, `pctx_own_reset`), with the creation of the borrow
  and of the blocked leaf from `borrow_wp_owned`. The blocking map entry is at
  `pctx_vpath (POwn n (pctx_retype K _))`, which is `pctx_path K []` (`pctx_path_retype`).
- The spec is as designed.

**S6 (`drop_box_fn_ty lm`, `drop_box_fn lm`, `drop_box_fn_type`).** In `typing/drop_box.v`.
- `box_size_expr` and `box_addr_expr` are notations (not definitions), so that the closedness
  of `drop_box_fn lm` is computed by `solve_closed`.
- `drop_box_fn lm` loads the box with `Load Na1Ord (ptr_mty (lm_kind lm)) "b"`, frees it, and
  returns `MkTuple []`; `drop_box_spec lm` is `post ()`. The proof is the four steps of §4.3.
- Example `typing/examples/drop_box.v`, `drop_box_i32_type`: the caller pattern of §5 for a
  slot of a `Box<i32>` (forget the pointee, droppable borrow of the slot, call, end the
  lifetime, unblock, free the slot). The unsized caller example is with S3.

**S3 (`type_forget_oplace_uninit_gen_instr`).** New file `typing/place_forget_gen.v`.
- **Premises differ from §3:** `pctx_nosum K`, `lty_mfreeb lt = true` (instead of a new
  `lty_fgv`), and `syn_sized 𝔅 ∨ pctx_ltail (POwn n K) = true`. `lty_mfreeb` (of
  `typing/place_resolve.v`: the memory of the place is owned) already covers the slice places,
  the unsized leaves at fat positions and the structs with an unsized tail, so no `lty_fgv`
  and no `ltype_own_fgv_open` are needed: the hole is converted by the existing
  `ltype_own_gcp_omem` and `lty_omem_forget_gc`, and the new `lty_omemb_bytes` (the plain memory
  of an `lty_mfreeb` place is the bytes of its size at its metadata). Unlike `lty_fg`,
  `lty_mfreeb` excludes unfolded unions and opened nodes (the sized rule stays for those).
  The last premise is needed: `lty_wf` does not exclude an unsized place at a static position
  (a field of a struct without a tail), where no uninitialized leaf can hold its bytes;
  `pctx_ltail (POwn n K)` says that the hole is the whole pointee of the root or of a box (on
  an owned path without sums).
- The rule holds for sized holes too (giving `OfTy (uninit (syn_ulm 𝔅))`); the sized rule is
  kept (D5).
- The facts of an unsized hole come from the root (`oroot_ok`) or from the node of the
  innermost owned pointer (`pctx_own_hfat_okm`, `pctx_own_hfat_okm_root`); they hold for
  uninitialized memory of the layout (`oroot_okm_ulm`, `oroot_frm_ulm`), and the context is
  retyped at a hole of any size by `pctx_own_reset_ulm` (an entailment; the existing
  `pctx_own_reset` is for sized holes).
- Examples: `forget_slice_uninit`, `forget_slice_place_uninit` (`typing/examples/place_forget.v`)
  and the unsized caller `drop_box_slice_type` (`typing/examples/drop_box.v`: a slot of a
  `Box<[i32]>`, its pointee forgotten at its length, dropped by `drop_box_fn` of the layout of
  a slice of `i32`). In that example the box is `box_ty (slice_ty i32t)`: after the forget its
  block size `ty_bsize (slice_ty i32t)` is convertible to `ty_bsize (uninit (syn_ulm _))`.

**S7 (interface).** New subsection "Drops" after "Function pointers" (`uniq_drop_ty`,
`uniq_drop_resolve`, `type_borrow_droppable_place_instr`, `type_udrop_move_instr`, `box_ty`,
`box_size_expr`, `type_delete_own_uninit_instr`, `drop_box_spec`, `drop_box_fn_ty`,
`drop_box_fn`, `drop_box_fn_type`); "Uninitialized memory" shows `uninit lm`, `uninit_meta`,
`ulm_car`, `uninit_sz`, `syn_ulm`, `uninit_of`; "Read, move, write, memcpy" gets
`type_forget_oplace_uninit_gen_instr`. Axiom checks for `drop_box_fn_type` and the new
examples. The section "Resolve, drop, uninit" is unchanged.

**Remaining gaps.**
- `&uniq_droppable`: no `Send`/`Sync`, subtyping or lifetime shortening (D10), no place rules
  through it (D11), no `Copy`; the only access is the move-out of the whole referent, of a
  type without cells.
- `type_borrow_droppable_place_instr` is only for leaves without cells (D7), so sized, on owned
  paths without sums.
- `type_forget_oplace_uninit_gen_instr` excludes unfolded unions and opened nodes
  (`lty_mfreeb`); the sized `type_forget_oplace_uninit_instr` still covers them.
- `uninit_copy` stays sized (`↯{a} n`).
