# Layout metadata, possible bytes, and slices

> **Note (2026-11-06).** The types `own_bytes`, `shr_bytes` and `uniq_bytes` were renamed to `own_ty`, `shr_ty` and `uniq_ty`, and every name derived from them likewise (e.g. `shr_bytes_own` → `shr_ty_own`, `type_load_own_bytes_copy_instr` → `type_load_own_ty_copy_instr`). The old names below are historical.

Status: designed 2026-11-05 (branch `memory-model` at `4e3dcb3`); stages M1–M3, S1–S3, S5
and S6 are implemented (see the Outcome sections at the end). §8 (variable-length indexing
places, which replaces the S8 sketch, and S4 on top of it) and §9 (bounded array lengths)
were added on 2026-11-06, and §11 (structs with a dynamically sized last field) on
2026-11-08. The current
state is described in `design_docs/interface.md` and `design_docs/minirust-layout.md`
(§L4 niches, cells, arrays, L5 alignment).

The user's request, in order:

1. Add to `type` all the information needed to compute niches. There is a new field
   `possible_bytes` that describes every byte list a value can have. Each discriminator
   layout is checked against it. Then put all the layout information (size, cell region,
   possible bytes, `mty`) into one type, `layout_meta`.
2. Add slices, our first unsized type. `layout_meta` gets a second variant, `slice`. It
   has no size, no niche information (a slice cannot be inside an enum), and no `mty` (a
   slice cannot be encoded or decoded as a value). Add a `Sized` marker trait. Box, `&shr`,
   `&uniq`, raw pointers and `pcell` first require a `Sized` pointee. Then each of them is
   extended, one at a time, to point to a slice through a fat pointer: a pair of a thin
   pointer and the pointee metadata. The metadata is unit for `Sized` types and the
   length for slices. Finally, slices get `borrow` and `borrow_mut`, two standalone typing
   rules that each take an index.

The sections below follow that order. §1 covers possible bytes, §2 `layout_meta`, §3
slices and `Sized`, §4 fat pointers and the pointer types, and §5 the index rules. §6 is
the staged plan and §7 lists the decisions for the user. Each section separates the
proposal from its alternatives and says which one is recommended.

---

## 0. Where we are (the relevant facts)

- **Every layout fact is syntactic.** `syn_mty 𝔄`, `syn_cells 𝔄` and `syn_val`/`syn_fval`
  are fixpoints on `syn_type` (`prophecy/syn_type.v`). The `type` record copies them:
  `ty_mty`, `ty_cells`, `ty_val` and `ty_fval` each come with an `_eq` field set to
  `eq_refl` in all 42 type definitions. `syn_bsize`, `syn_align` and `syn_layout` are
  derived from `syn_mty`, and so are `ty_bsize` and `ty_align` from `ty_mty`.
- **Niches today.** The valid reads come from the `mty`: `mty_vread m offset it : option (Z *
  Z)` in `lang/minirust.v`. They give an integer range for `MInt`, for `MBool`, for `MPtr`
  at `usize`, and for the tuple field that contains the read. They give `None` for
  `MEnum`. The language's own well-formedness `mty_wf (MEnum …)` requires
  `discr_uniform` and `discr_ok`, both stated through `mty_vread`. The effective layout
  `enum_lay EL ms` falls back to `tagged_layout ms` when `el_wf EL ms` fails. That check
  is decidable and is computed inside `syn_mty`.
- **Cells and niches.** The `mty` does not see cells (`syn_mty (pcellₛ m) = m`). Cells are
  therefore excluded by a second, separate constraint: `DiscrNoCells EL tyl`, a class on
  `enum_ty`, `SumLty` and `PSum` (78 uses in 15 files), checked against `syn_cells`.
  Today's documentation calls this "without making `syn_mty` mutual": the cell check
  cannot go inside the layout decision of `syn_mty` because `syn_cells` is a separate
  fixpoint. `frepr_enum` needs `reads_plain d fbs`, which the typing layer gets from
  `DiscrNoCells` through `discr_no_cells_payload`.
- **`syn_bincl` has five conjuncts.** They are the size, the fancy bytes, the cells, the
  alignment and `mty_vread_eq`. `enum_lay_layouts` and `el_wf_layouts` take
  `Forall2 mty_vread_eq`.
- **Sizes are static throughout the typing layer.** Examples: `own_bytes n ty` owns
  `freeable_sz n (ty_bsize ty)`, and every pointer type records
  `ptr_valid_range l (ty_bsize ty)`. In the place layer, `lty_size lt := syn_bsize 𝔄`,
  `pctx_vloc K (lty_size lt)`, and `pctx_wty_strong` needs equal `ty_bsize`/`ty_align`.
  `bytes_own ty l x` is `gcont l ty.(ty_mty) fv`. `val_own` is `val_cells ty.(ty_mty) fv
  w`.
- **Pointer models.** `at_thin_ptrₛ 𝔄` (box, `&shr`) has model `thin_ptr * ~~𝔄`. `uniq_borₛ 𝔄` has
  model `thin_ptr * ~~𝔄 * positive * nat * nat * Idx`. Both have `syn_mty = MPtr`, and
  `syn_val` is `VPtr l` for a valid `l`. `ptr_ty : type thin_ptrₛ` is an untyped thin pointer.
  `points_to_ty ty := tracked_ty (own_bytes (ty_bsize ty) ty)`. `pcellₛ (m: wf_mty)` has
  model `positive` (the cell id).

---

## 1. `possible_bytes`

### 1.1 What it means

`possible_bytes 𝔄` is a set of byte lists. For a value of type `𝔄`, it contains every byte
list that can sit in memory **as seen by a discriminator**. That is, it covers the fancy
bytes of any representation, after the cells are erased (`fb_erase`: a cell position reads
as `Uninit`). This is exactly what `GetDiscr` sees, both for owned values and below a
shared reference (§L4.5, `frepr_enum` is stated on `fb_erase <$> fbs`). The soundness law
is:

```coq
Lemma syn_pbytes_sound {𝔄} R (x: ~~𝔄) fbs :
  syn_fbytes R x fbs → pb_sem (syn_pbytes 𝔄) (fb_erase <$> fbs).
```

It is an over-approximation: it need not be exact, only sound. Two cases matter:

- **Cells** hold arbitrary bytes, since their contents change while the value is shared
  and erase to `Uninit`. So niche reads can never land in a cell. This replaces
  `DiscrNoCells` (§1.4).
- **Padding** is arbitrary (`frepr_tuple` accepts any plain byte outside the fields), as
  are `uninitₛ`, the bytes of a zero-sized type, and an enum's bytes outside the payload
  of its current variant.

### 1.2 Representation (decision D1)

The niche check has to compute with `possible_bytes`: the effective layout of an enum is
decided inside `syn_meta`/`syn_mty`, and the `DiscrValid` instances are solved by
computation. A bare `list AbstractByte → Prop` cannot be computed with. Options:

- **(a) A computable description with a Prop meaning (recommended).**

  ```coq
  (* lang/pbytes.v (new; lang/ because the lang-level reader is defined from it, §1.3) *)
  Inductive pbytes : Set :=
  | PBAny (n : nat)                              (* any n bytes: cells, padding, uninit *)
  | PBInt (it : IntType) (lo hi : Z)             (* an integer of [it] in [lo, hi) *)
  | PBBool                                       (* a Boolean byte *)
  | PBPtr                                        (* a valid pointer (non-null address) *)
  | PBTuple (fs : list (nat * pbytes)) (sz : nat)   (* fields at offsets; elsewhere any *)
  | PBEnum (d : discr) (vs : list (nat * pbytes)) (sz : nat).
      (* d gives some variant i; payload i (at its offset) is possible for it; rest any *)

  Fixpoint pb_size (p : pbytes) : nat.            (* n, int_size it, 1, PTR_SIZE, sz, sz *)

  (* The meaning: the set of byte lists. *)
  Fixpoint pb_sem (p : pbytes) (bs : list abyte) : Prop :=
    match p with
    | PBAny n => length bs = n
    | PBInt it lo hi => ∃ z, decode_int it bs = Some z ∧ lo ≤ z < hi
    | PBBool => is_Some (decode_bool bs)
    | PBPtr => ∃ l, decode_ptr bs = Some l ∧ ptr_valid l
    | PBTuple fs sz => length bs = sz ∧
        Forall (λ f, pb_sem f.2 (list_slice f.1 (pb_size f.2) bs)) fs
    | PBEnum d vs sz => length bs = sz ∧ ∃ i o p, vs !! i = Some (o, p) ∧
        decode_discr d bs = Some (Z.of_nat i) ∧ pb_sem p (list_slice o (pb_size p) bs)
    end.

  (* The valid reads: the generalisation of [mty_vread]. *)
  Fixpoint pb_read (p : pbytes) (offset : nat) (it : IntType) : option (Z * Z).
    (* PBInt it' lo hi at 0 with it' = it: Some (lo, hi); PBBool at 0, one byte: (0, 2);
       PBPtr at 0 at usize: (1, int_modulus usize); PBTuple: the field containing the
       read; PBAny: None; PBEnum: None (§1.6) *)

  Lemma pb_read_sound p bs offset it lo hi :
    pb_sem p bs → pb_read p offset it = Some (lo, hi) →
    ∃ z, decode_int it (list_slice offset (int_size it) bs) = Some z ∧ lo ≤ z < hi.
  ```

  `pb_sem` is the user's "describes all possible byte-lists". `pb_read` is computable, so
  the niche checks stay decidable. The description is a data type, so the check runs
  under `vm_compute`/`done`, as `el_wf` does today.

- **(b) A bare Prop, `possible_bytes : list abyte → Prop`.** Each niche check becomes a
  Prop side condition proved by hand (for example `∀ bs, possible_bytes bs → read ∈
  range`). It is simple to state, but every enum instance then needs a proof, and the
  fallback `if decide … then EL else tagged` is gone. That fallback is what lets
  `syn_mty` be total without classes, so this option means `DiscrNoCells`-style classes
  forever. Not recommended.

- **(c) Keep `mty` as the description and add a mask of "opaque" positions.** The mask is
  essentially `syn_cells`. This is today's design under another name, and it cannot
  express refinements beyond the `mty`, such as a future `NonZero`, `char`, or enum hulls
  (§1.6).

### 1.3 Where it lives (decision D2): syntactic, with an `_eq` field

`syn_pbytes 𝔄 : pbytes` is defined on `syn_type` (in practice as a field of `syn_meta`,
§2), and `type` gets `ty_pbytes` / `ty_pbytes_eq` (also via `ty_meta`, §2). It must be
syntactic for two reasons:

- The effective layout of `enumₛ EL 𝔄l` is computed from syntactic types, and §1.4 makes
  it depend on the payloads' possible bytes.
- The parents of a value (boxes, borrows, enums) own its bytes knowing only its syntactic
  type.

A semantic-only field (one type of `𝔄` refining the bytes of another) would break this.
A refined type that wants its own niche (for example `NonZero`) gets its own syntactic
type.

The clauses of `syn_pbytes`:

| `𝔄` | `syn_pbytes 𝔄` |
|---|---|
| `intₛ it` | `PBInt it (int_lo it) (int_hi it)` |
| `boolₛ` | `PBBool` |
| `thin_ptrₛ`, `exec_funₛ _`, thin `at_thin_ptrₛ 𝔄`, thin `uniq_borₛ 𝔄` | `PBPtr` |
| fat `at_thin_ptrₛ`/`uniq_borₛ` (§4) | `PBTuple [(0, PBPtr); (PTR_SIZE, PBInt usize 0 (int_modulus usize))] (2*PTR_SIZE)` |
| `uninitₛ n a` | `PBAny n` |
| `pcellₛ m` | `PBAny (mty_size m)`: **cells hide niches** |
| `structₛ L 𝔄l` | `PBTuple (zip (struct_offsets L 𝔄l) (syn_pbytes <$> 𝔄l)) (struct_size L 𝔄l)` |
| `enumₛ EL 𝔄l` | `PBEnum (enum_discr EL 𝔄l) (zip (payload offsets) (syn_pbytes <$> 𝔄l)) (enum_size EL 𝔄l)` |
| zero-sized ghost types, `unitₛ`, … | `PBTuple [] 0` |

The language keeps one reader. Add `mty_pbytes : mty → pbytes`: `MInt it ↦ PBInt it
(int_lo it) (int_hi it)`, `MBool ↦ PBBool`, `MPtr ↦ PBPtr`, `MTuple fs sz _ ↦ PBTuple
(fs with mty_pbytes) sz`, and `MEnum vars d sz _ ↦ PBEnum d (payloads) sz`. Then
**redefine** `mty_vread m := pb_read (mty_pbytes m)`. The existing lemmas
(`mty_vread_tuple`, `decode_vread`, `frepr_vread`) become corollaries, and `mty_wf` is
unchanged. Two lemmas relate the syntactic level to the `mty` level:

```coq
(* The syntactic description refines the mty one, except where it is coarser (cells). *)
Lemma syn_pbytes_read 𝔄 offset it r :
  pb_read (syn_pbytes 𝔄) offset it = Some r → mty_vread (syn_mty 𝔄) offset it = Some r.
(* A valid read meets no cell (this replaces discr_no_cells_payload). *)
Lemma syn_pbytes_read_nocell 𝔄 offset it r j :
  pb_read (syn_pbytes 𝔄) offset it = Some r → offset ≤ j < offset + int_size it →
  ¬ in_cells (syn_cells 𝔄) j.
```

The two levels agree everywhere except in cells (and in `uninitₛ`, whose `mty` has no
fields anyway). So a niche check against `syn_pbytes` **implies** the `mty`-level check.

### 1.4 Checking discriminators against possible bytes (decision D3)

The discriminator checks are restated over a list of payload descriptions. They are the
same recursions as `discr_uniformb`, `discr_ok` and `variant_reader`, with `pb_read` in
place of `mty_vread`:

```coq
Definition read_uniform_pb offset it fb ch (v : nat * pbytes * tagger) : Prop := …
Fixpoint discr_uniform_pbb (vs : list (nat * pbytes * tagger)) (sz : nat) (d : discr) : bool.
Definition discr_ok_pb (vs : list (nat * pbytes * tagger)) (d : discr) : Prop := …
Definition discr_valid (EL : enum_layout) (pbs : list pbytes) : Prop :=   (* decidable *)
  discr_uniform_pb (el_vars_pb EL pbs) EL.(el_size) EL.(el_discr) ∧
  discr_ok_pb (el_vars_pb EL pbs) EL.(el_discr).

(* The law that the typing layer uses. It replaces decode_discr_payload,
   enum_reads_valid / enum_rest_ok's witness, and discr_no_cells_payload. *)
Lemma decode_discr_pb EL pbs i b1 pb b2 :
  discr_valid EL pbs → pb_sem (pbs !!! i) pb → enum_rest_ok_pb EL pbs i b1 b2 →
  decode_discr EL.(el_discr) (b1 ++ pb ++ b2) = Some (Z.of_nat i).
```

There are three ways to enforce it, in increasing order of change:

- **(i) A class in place of `DiscrNoCells` (first stage).**
  `Class DiscrValid {𝔄l} EL (tyl: typel 𝔄l) := discr_valid (enum_lay EL ms) (syn_pbytes
  <$> 𝔄l)`. It goes on `enum_ty`, `SumLty` and `PSum` in exactly the slots of
  `DiscrNoCells`. It is solved by computation. `DiscrValid → discr_no_cells` is a lemma
  (by `syn_pbytes_read_nocell`), so the `DiscrNoCells` proofs keep working, and the class
  can be renamed by `sed`. The layout decision (`enum_lay`, through `el_wf`) is unchanged.
  This is the smallest step, and it already "checks the validity of a discriminator layout
  against possible bytes".
- **(ii) Into the layout decision (recommended, after `layout_meta`).** The effective
  layout becomes
  `syn_enum_lay EL 𝔄l := if decide (el_wf EL ms ∧ discr_valid EL pbs) then EL else
  tagged_layout ms`. `pbs` (the payloads' possible bytes) and `ms` (the payloads' `mty`s)
  are computed by the same fixpoint, `syn_meta` (§2). That is why this has to come after
  the packaging: in separate fixpoints, `syn_mty (enumₛ …)` and `syn_pbytes` would be
  mutual. With the fallback there is **no class at all**. `DiscrValid` and `DiscrNoCells`
  are deleted, and `enum_ty`, `SumLty` and `PSum` lose their instance argument (the 78
  uses go away). The cost: an enum layout that puts a niche into a cell silently becomes
  the tagged layout (as an `el_wf` failure does today), where today it is rejected by a
  missing instance. The examples prove their sizes by
  `enum_lay_wf_eq`-style lemmas, as `niche.v` already does; the validity is then proved by
  computation instead of found by instance search. By `syn_pbytes_read`, `discr_valid`
  implies the language's `discr_uniform`/`discr_ok`, so the `el_wf` conjunct becomes
  redundant at the syntactic level (it is kept for the language).
- **(iii) Out of the language (not now).** Drop `discr_uniform`/`discr_ok` from `mty_wf
  (MEnum …)` (keeping the structural conditions: bounds, disjointness, taggers,
  alignment), and give `decode_encode_value` for enums the hypothesis that the payload's
  encoding is possible. This is needed only when a syntactic type has *finer* possible
  bytes than its `mty`, such as `NonZero<u32>` or `char`, because the language check
  would otherwise reject those niches and fall back. No type needs it today, and it is
  the riskiest change (9 files use `decode_encode_value`; `frepr_enum`). Keep it for
  later.

### 1.5 Effect on `syn_bincl`, subtyping and the examples

- `syn_bincl`'s fifth conjunct `mty_vread_eq (syn_mty 𝔄) (syn_mty 𝔅)` becomes
  `pb_read_eq (syn_pbytes 𝔄) (syn_pbytes 𝔅)` (pointwise equality of the readers; equality
  of the descriptions would be too strong, as in `uninit (m+n)` against
  `struct [uninit m; uninit n]`). `el_wf_layouts`/`enum_lay_layouts` take
  `Forall2 pb_read_eq`. The existing proofs (identity, `syn_bincl_same`, struct and enum
  maps, the uninit split) carry over with `pb_read` for `mty_vread`. Cells now enter the
  layout decision through `pb_read`, which is coarser at a cell, so `pb_read_eq` also
  covers the cell part of the decision.
- `array_subtype` keeps its `syn_layout 𝔄 = syn_layout 𝔅` hypothesis. It becomes
  `lm_layout (syn_meta 𝔄) = lm_layout (syn_meta 𝔅)` (§2) or stays as a derived notation.
- Examples: `niche.v` replaces the `DiscrNoCells` instances by `DiscrValid` (option i) or
  nothing (option ii). `optb_layout`, the null niche and `Option<[bool; 2]>` check by
  computation. The `minirust_tests.v` checks of `mty_vread` are unchanged after the
  redefinition in §1.3.

### 1.6 Later refinements that the description enables

- **Niche in a niche** (`Option<Option<bool>>`): `pb_read (PBEnum d vs sz)` can return
  the union of the child ranges that lead to valid variants at a read that coincides with
  a branch of `d`. Today `mty_vread (MEnum …) = None`.
- **Refinement niches** (`NonZero`, `char`, aligned references) need option (iii) of D3.

---

## 2. `layout_meta`

### 2.1 The type (decision D4)

```coq
(* prophecy/syn_type.v (or a new prophecy/layout_meta.v) *)
Record sized_meta := SM {
  sm_mty    : mty;           (* encoding/decoding; gives the size and the alignment *)
  sm_cells  : cell_region;
  sm_pbytes : pbytes;
}.
Definition sm_size (sm : sized_meta) : nat := mty_size sm.(sm_mty).
Definition sm_align (sm : sized_meta) : nat := mty_align sm.(sm_mty).

Inductive layout_meta :=
| LMSized (sm : sized_meta)
| LMSlice (em : sized_meta).   (* [T]: the element's meta, not its own *)
```

- **Size and alignment are derived, not stored.** The user lists the size as a component.
  Storing it next to the `mty` would need a well-formedness law `sm_size = mty_size
  sm_mty` and would invite mismatches. `sm_size` and `sm_align` are definitions instead.
  (If a stored size is preferred, add the field and an `_eq` law; the rest is unchanged.)
- **The `slice` variant carries the element's sized meta.** It has no size, no niche
  information and no `mty` of its own (as requested). It still needs the element's
  stride, alignment, `mty` and cells for three things: to compute the value-dependent
  size `n * sm_size em`; for the alignment of a slice place (`sm_align em`, the L5
  checks); and for the index rules (§5). MiniRust's `LayoutStrategy::Slice(elem size,
  align)` is the same idea. The alternative, an argument-free `LMSlice`, would force every
  generic consumer (for example `bytes_own` for an arbitrary `ty : type 𝔅`) to go back to
  the syntactic type to find the element, which needs a dependent match on `𝔅 =
  sliceₛ 𝔄`. Not recommended.
- **Aggregates with an unsized component** (decision D6, §3.4) may need a third variant
  `LMInvalid` ("not a valid pointee"). If D6(a) is chosen, `layout_meta` has exactly the
  two variants asked for.

The derived projections are total. An unsized meta gets the uninhabited `never_mty :=
MEnum [] DInvalid 0 1`. It is well formed, nothing decodes at it, and no value is valid at
it, so a slice "cannot be encoded/decoded as a value", and a stray `Load`/`Store` at it is
UB in the semantics:

```coq
Definition lm_sized (lm : layout_meta) : option sized_meta.
Definition lm_mty (lm : layout_meta) : mty :=
  match lm with LMSized sm => sm.(sm_mty) | _ => never_mty end.
Definition lm_cells (lm : layout_meta) : cell_region.    (* [] for a slice *)
Definition lm_pbytes (lm : layout_meta) : pbytes.        (* PBAny 0 for a slice: unused *)
Definition lm_layout (lm : layout_meta) : nat * nat.     (* (size, align) of the sized part *)
```

### 2.2 `syn_type` and `type`

There is a single fixpoint, which removes the mutual dependency of §1.4(ii):

```coq
Fixpoint syn_meta (𝔄: syn_type) : layout_meta :=
  match 𝔄 with
  | intₛ it => LMSized (SM (MInt it) [] (PBInt it (int_lo it) (int_hi it)))
  | boolₛ => LMSized (SM MBool [] PBBool)
  | thin_ptrₛ | exec_funₛ _ => LMSized ptr_sm
  | at_thin_ptrₛ 𝔄 | uniq_borₛ 𝔄 => LMSized (pointer_sm (syn_meta 𝔄))   (* thin or fat, §4 *)
  | structₛ L 𝔄l => struct_meta L (syn_meta <$> 𝔄l)
  | enumₛ EL 𝔄l => enum_meta EL (syn_meta <$> 𝔄l)    (* the decision of §1.4 (ii) *)
  | uninitₛ n a => LMSized (SM (MTuple [] n (uninit_align n a)) [] (PBAny n))
  | pcellₛ m => LMSized (SM (`m) [(0, mty_size (`m))] (PBAny (mty_size (`m))))
  | sliceₛ 𝔄 => slice_meta (syn_meta 𝔄)              (* §3 *)
  | _ => LMSized zst_sm
  end.

Definition syn_mty 𝔄 := lm_mty (syn_meta 𝔄).          (* kept, now derived *)
Definition syn_cells 𝔄 := lm_cells (syn_meta 𝔄).
Definition syn_pbytes 𝔄 := lm_pbytes (syn_meta 𝔄).
(* syn_bsize, syn_align, syn_layout: unchanged definitions over syn_mty *)
```

`struct_meta`/`enum_meta` take the components' metas, which is all that `struct_mty`,
`tuple_cells`, `variant_cells` and the descriptions need. The nested `<$>` over the
component list is accepted by the guard checker, as in today's `syn_mty`.

In the `type` record, `ty_mty`, `ty_cells`, `ty_mty_eq` and `ty_cells_eq` are replaced by

```coq
  ty_meta : layout_meta;
  ty_meta_eq : syn_meta 𝔄 = ty_meta;
```

`ty_val`/`ty_fval` and their `_eq` stay: they are value-level. The old names become
definitions and lemmas, so that most proofs do not change:

```coq
Definition ty_mty ty := lm_mty ty.(ty_meta).
Definition ty_cells ty := lm_cells ty.(ty_meta).
Definition ty_pbytes ty := lm_pbytes ty.(ty_meta).
Lemma ty_mty_eq ty : syn_mty 𝔄 = ty_mty ty.            (* same statement as the old field *)
Lemma ty_cells_eq ty : syn_cells 𝔄 = ty_cells ty.
Lemma ty_pbytes_eq ty : syn_pbytes 𝔄 = ty_pbytes ty.
(* plus the value-dependent views of §4.2: ty_vmty, ty_vsize *)
```

Two caveats. First, `ty.(ty_mty)` projection syntax: Coq accepts `x.(f)` for a constant
`f` as well as for a projection, but if any use does not parse, a `sed` pass rewrites it to
`ty_mty ty`. Second, `Arguments … / : simpl nomatch` must be set on the new definitions so
that `simpl` does not unfold `ty_mty ty` to a `match` on an opaque `ty_meta`.

### 2.3 What it replaces, and the migration

| Today | After |
|---|---|
| `Fixpoint syn_mty`, `Fixpoint syn_cells` | fields of `Fixpoint syn_meta`; `syn_mty`/`syn_cells` derived |
| `mty_vread` on syntactic types | `pb_read (syn_pbytes 𝔄)`; `mty_vread` kept in `lang` as `pb_read ∘ mty_pbytes` |
| `syn_bsize`, `syn_align`, `syn_layout`, `syn_wmty` | unchanged definitions (over the derived `syn_mty`) |
| `ty_mty`, `ty_cells`, `_eq` fields | `ty_meta`, `ty_meta_eq`; old names derived |
| `DiscrNoCells` | `DiscrValid` (D3 i), then nothing (D3 ii) |
| `syn_bincl` conjunct 5 `mty_vread_eq` | `pb_read_eq` of the descriptions |

Migration steps:

1. Every type definition replaces `ty_mty := syn_mty _; ty_mty_eq := eq_refl; …;
   ty_cells := syn_cells _; ty_cells_eq := eq_refl` by `ty_meta := syn_meta _; ty_meta_eq
   := eq_refl` (42 sites, mechanical).
2. Proofs that `rewrite -ty_mty_eq` keep working through the lemma.
3. The fixpoint lemmas (`syn_mty_wf`, `syn_cells_nocell`, `syn_fval_cells_plain`, …) are
   restated over `syn_meta`, with simplification lemmas `syn_mty_struct` etc.

Performance risk: concrete types now reduce a record through `lm_mty`. The `Qed` times of
the examples have to be watched (phase-3 design, "performance"). `syn_mty` must stay
convertible for literal layouts, as `cstruct_ty` relies on.

---

## 3. Slices and `Sized`

### 3.1 The syntactic type and the type

```coq
| sliceₛ (_: syn_type)                     (* new constructor of syn_type *)
(* ~~(sliceₛ 𝔄) = list ~~𝔄; proph interp list 𝔄; abstracted list; vπ, ξl, syn_abstract,
   syn_type_beq, inh_syn_type: copied from listₛ *)

Definition slice_meta (lm : layout_meta) : layout_meta :=
  match lm with LMSized em => LMSlice em | _ => LMInvalid (* or: LMSlice zst_sm, D6 *) end.
```

`listₛ 𝔄` already has the right carrier, but it is a ghost model type (with a zero-sized
meta; used e.g. in `blk_mapₛ`), so a new constructor is safer than giving `listₛ` a slice
meta.

```coq
(* typing/slice.v *)
Program Definition slice_ty {𝔄} `{!Sized 𝔄} (ty: type 𝔄) : type (sliceₛ 𝔄) := {|
  ty_lfts := ty.(ty_lfts); ty_E := ty.(ty_E);
  ty_gho_own xs d g tid := [∗ list] x ∈ xs, ty.(ty_gho_own) x d g tid;
  ty_gho_pers xs d g tid := [∗ list] x ∈ xs, ty.(ty_gho_pers) x d g tid;
  ty_gho_res xs d g tid := [∗ list] x ∈ xs, ty.(ty_gho_res) x d g tid;
  ty_shr κ xs d g tid := [∗ list] x ∈ xs, ty.(ty_shr) κ x d g tid;
  ty_meta := syn_meta _; ty_val := syn_val; ty_fval := syn_fval; … (eq_refl)
|}.
```

- **Values.** `syn_val (xs : ~~(sliceₛ 𝔄)) := None`: a slice has no MiniRust value (it is
  never a `◁ᵥ` value; `val_own` needs `val_cells (never_mty) …`, which no fancy value
  satisfies). `syn_fval xs := FVTuple <$> mapM syn_fval xs`: the fancy value of its
  elements, so that its bytes have a representation (§3.2).
- **The element must be `Sized`.** That holds by computation for concrete element types,
  and `slice_meta` does not otherwise produce a valid meta.
- **Instances:** `Send`/`Sync`/`SendUpd` from the element, `ResOwn` from the element, and
  `slice_resolve` (every element satisfies `Φ`). There is no `Copy` instance: a slice is
  unsized. The other pieces are `slice_subtype` (elementwise, with the element layouts
  equal, as for arrays) and `slice_mapₛ f` (list map).

### 3.2 The memory representation

A slice of length `n` at `l` is `n` elements at stride `sm_size em`, with no padding
between them: an element's size is a multiple of its alignment. It is laid out as the
array `[T; n]`, so its value-dependent `mty` is `array_mty em.(sm_mty) n` (§4.2). The
bytes are those of the array (`array_layout_wf`), and the split lemma is the array/struct
one:

```coq
Lemma bytes_own_slice {𝔄} `{!Sized 𝔄} (ty: type 𝔄) l xs :
  bytes_own (slice_ty ty) l xs ⊣⊢
    [∗ list] i ↦ x ∈ xs, bytes_own ty (l +ₗ (i * ty_bsize ty)) x.
(* and its relation to arrays, for the unsizing coercions of §4 *)
Lemma bytes_own_slice_array {𝔄} `{!Sized 𝔄} n (ty: type 𝔄) l (xs: ~~(arrayₛ n 𝔄)) :
  bytes_own (slice_ty ty) l (plist_to_list xs) ⊣⊢ bytes_own (array_ty n ty) l xs.
```

### 3.3 `Sized`

```coq
Definition syn_sized 𝔄 : bool := if syn_meta 𝔄 is LMSized _ then true else false.
Class Sized (𝔄: syn_type) : Prop := sized : syn_sized 𝔄.
Global Hint Extern 1 (Sized _) => exact I : typeclass_instances.   (* as NoCell *)
Class ListSized (𝔄l: syn_typel) : Prop := list_sized : forallb syn_sized 𝔄l.
Lemma ty_vmty_sized `{!Sized 𝔄} (ty: type 𝔄) x : ty_vmty ty x = ty_mty ty.
```

`Sized` is a class on **syntactic** types. Like `NoCell`, it is a computable fact about
`𝔄`, solved by computation for every concrete type; generic lemmas take it as a
hypothesis. A class on `type` is not needed, because the meta is syntactic. It is
required by the following:

- **Value rules:** every rule that encodes or decodes at `ty_mty`, and every rule that
  produces `◁ᵥ ty` for a generic `ty`. These are the place read, move, write and
  `memcpy` rules, `type_load_*`, `pcell_load/store/mcas`, function arguments and results
  (`fn_params`), and `ghost`/`tracked` of an unsized type (zero-sized anyway). In most of
  them it follows from an existing hypothesis: `Copy ty` can include `Sized` (`Copy`
  already includes `NoCell`-like facts), and `val_own` of a non-`Sized` type is false.
- **Strong writes:** `pctx_wty_strong` (equal static sizes are meaningless for an unsized
  type).
- **Stage S1:** the pointer types (§4.4).

### 3.4 Aggregates with unsized components (decision D6)

`[T]` may not be a field of a struct, an enum payload, an array element or the contents
of a `PCell`. (Rust's DST tail field is out of scope.) The syntax does not prevent it, so
the definitions have to make it harmless:

- **(a) Instance arguments.** `struct_ty`, `enum_ty` and `array_ty` take `` `{!ListSized
  𝔄l} ``, and so do `StructLty`/`PField`/`SumLty`/`PSum` (implicit, as `DiscrNoCells`
  today; `lty_fold`, `pctx_plug` and the others pass it on). For enums this reuses the
  slot freed by deleting `DiscrNoCells` (D3 ii), so the enum churn is zero. For structs
  and arrays it is new: `StructLty`/`PField` have about 230 uses. With this option
  `layout_meta` has just the two variants. The aggregate's meta uses the components'
  sized parts (an invalid component counts as a zero-length array), and it is never
  observed because of the instance.
- **(b) An `LMInvalid` variant, and vacuity (recommended).** `struct_meta`/`enum_meta`
  return `LMInvalid` when a component is not `Sized`, and so does `slice_meta` of an
  unsized element. `lm_mty LMInvalid = never_mty`, `syn_fval` is `None`, and so
  `bytes_own` and `val_own` of such a type are false, and no pointer to it is inhabited.
  The only place that must know validity is the *fold* direction of the aggregate split
  lemmas (fields to struct). It gets validity from a pure fact that the ownership of an
  unfolded node keeps: `ltype_own (StructLty L lts)` (and `SumLty`) includes
  `⌜syn_sized (structₛ L 𝔄l)⌝`. The unfold lemmas put it there; they start from
  `bytes_own` of the struct, which is false otherwise. No constructor gets an argument;
  the cost is one more variant and one pure conjunct in two `ltype_own` cases. It is a
  deviation from the request ("another variant, slice"): the third variant is internal
  and never written by users.

Either way, a `type (structₛ L [sliceₛ 𝔄; …])` exists but is useless. The recommendation
is (b), because of the place-constructor churn of (a). If the user prefers no third
variant, (a) is sound and mechanical.

### 3.5 Places of slice type

In the first stages **there are no slice places**: `lty_size lt := syn_bsize 𝔄` and the
other static sizes of the place layer stay. They are only meaningful for `Sized 𝔄`, and
the rules that turn pointer values into place nodes (`tctx_own_to_oplace`,
`type_uniq_to_vplace_instr`, `tctx_vplace_unfold_shr`, the deep unfold rules) take
`Sized 𝔄`. Slices are reached only through pointer *values* (`p ◁ᵥ &shr{κ} (slice_ty
ty)`), by the standalone rules of §5 and the coercions of §4.

The S8 sketch that stood here (a slice leaf below a pointer root, a dynamic index step
`PIndexDyn`) is replaced by §8, "Variable-length indexing places".

---

## 4. Fat pointers

### 4.1 The pointee metadata and its runtime value (decision D7)

```coq
Inductive ptr_meta := PMThin | PMLen (n : nat).    (* MiniRust: Option<PointerMeta::ElementCount> *)
Inductive meta_kind := MKThin | MKLen.             (* MiniRust: PointerMetaKind *)
Definition lm_kind (lm : layout_meta) : meta_kind := if lm is LMSlice _ then MKLen else MKThin.

(* The metadata of a value of 𝔄, from its model. *)
Definition syn_pmeta {𝔄} : ~~𝔄 → ptr_meta :=
  match 𝔄 with sliceₛ _ => λ xs, PMLen (length xs) | _ => λ _, PMThin end.
```

The metadata is a **function of the pointee's model**: `syn_pmeta x.2`. So the models of
`at_thin_ptrₛ 𝔄` (`thin_ptr * ~~𝔄`) and `uniq_borₛ 𝔄` are unchanged. The pointer value is
"`(thin pointer, metadata)`" without storing the metadata twice, and `x.1`/`x.2` keep
working everywhere. The one type whose model does not determine its length is a cell
(`pcellₛ`, whose model is an id). Its model is extended in §4.7.

The alternative, the user's "unit or nat", is a dependent `pmeta_ty (syn_meta 𝔄) : Type`
stored in the pointer models (`thin_ptr * pmeta_ty … * ~~𝔄`). It changes the model of every box
and reference, and it needs casts along `syn_meta 𝔄`. Not recommended. The non-dependent
`ptr_meta` plus `syn_pmeta` gives the same information.

The runtime value and the `mty` (decision D8):

```coq
Definition ptr_value (l : thin_ptr) (pm : ptr_meta) : Value :=
  match pm with PMThin => VPtr l | PMLen n => VTuple [VPtr l; VInt (Z.of_nat n)] end.
Definition fat_mty : mty := MTuple [(0, MPtr); (PTR_SIZE, MInt usize)] (2 * PTR_SIZE) PTR_ALIGN.
Definition ptr_mty (k : meta_kind) : mty := if k is MKLen then fat_mty else MPtr.
```

- **(a) A tuple (recommended).** This needs **no language change**. `Load`/`Store`/`MemCopy`
  of fat pointers, their encoding (thin pointer first, then the length, as rustc and
  MiniRust lay out wide pointers), `fat_mty` well-formedness (by `PTR_ALIGN_usize`,
  `PTR_ALIGN_divide`), the cells and `mty_vread` all come from tuples. A program takes
  the thin pointer with `Proj 0 p` and the length with `Proj 1 p`. The null niche works
  for fat pointers: `pb_read` of field 0 is `PBPtr`, so `Option<&[T]>` has a null-niche
  layout of size `2 * PTR_SIZE`. The literal `null_niche_layout` is for thin pointers;
  `null_niche_bsize 𝔄` takes `Sized 𝔄`.
- **(b) MiniRust's `Value::Ptr { thin, metadata }` and `PtrType`.** Change `VPtr l` to
  `VPtr l (m: option Z)` and `MPtr` to `MPtr (k: meta_kind)`. This is more faithful, but
  it touches `encode_value`/`decode_value`, the three laws, `mty_wf(b)`, `frepr`,
  `fv_sub`/`fv_upd`, `mcells`/`gcells`, `mty_vread`, `val_eq`, and every `VPtr` pattern in
  the typing layer, for behaviour the tuple already has. Not now.

Validity: `syn_val (at_thin_ptrₛ 𝔄) x := if decide (ptr_valid x.1 ∧ pm_in_range (syn_pmeta
x.2)) then Some (ptr_value x.1 (syn_pmeta x.2)) else None`, where `pm_in_range (PMLen n) :=
n < int_modulus usize`. `uniq_borₛ` is the same with the current value. The meta of a
pointer is `pointer_sm (syn_meta 𝔄) := SM (ptr_mty (lm_kind lm)) [] (ptr_pbytes (lm_kind
lm))`.

### 4.2 Value-dependent sizes

```coq
Definition lm_vmty (lm : layout_meta) (pm : ptr_meta) : mty :=
  match lm, pm with
  | LMSized sm, _ => sm.(sm_mty)
  | LMSlice em, PMLen n => array_mty em.(sm_mty) n
  | _, _ => never_mty
  end.
Definition syn_vmty {𝔄} (x: ~~𝔄) : mty := lm_vmty (syn_meta 𝔄) (syn_pmeta x).
Definition ty_vmty {𝔄} (ty: type 𝔄) x := lm_vmty ty.(ty_meta) (syn_pmeta x).
Definition ty_vsize {𝔄} (ty: type 𝔄) x := mty_size (ty_vmty ty x).
(* alignment is not value-dependent: lm_align (LMSlice em) = sm_align em *)
```

`bytes_own`, `bytes_frz` and `bytes_grd`, `syn_fbytes`/`ty_fbytes` and `cbytes` switch
from `ty_mty` to `ty_vmty ty x`, and from `ty_bsize` to `ty_vsize ty x`:

```coq
Definition bytes_own_def {𝔄} (ty: type 𝔄) (l: thin_ptr) (x: ~~𝔄) : iProp Σ :=
  ∃ fv, ⌜ty.(ty_fval) x = Some fv⌝ ∗ ⌜thin_ptr_aligned l (ty_align ty)⌝ ∗ gcont l (ty_vmty ty x) fv.
```

For `Sized 𝔄` (or any concrete type) `ty_vmty ty x = ty_mty ty` (`ty_vmty_sized`), so the
existing lemmas get a `Sized` hypothesis, or a rewrite, wherever they use the static
size. An unsized pointee thus owns `n * stride` bytes, determined by its value, and its
**ownership needs no metadata beyond the model**.

### 4.3 How the pointer types change

| Type | Change for slices |
|---|---|
| `own_bytes n ty` (box) | `freeable_sz (own_blk n ty x.2) (ty_vsize ty x.2)` and `ptr_valid_range x.1 (ty_vsize ty x.2)`, where `own_blk n ty x := if Sized then n else ty_vsize ty x`: a box of a slice owns its whole block, whose size is the value's (D9). Notation `own_slice ty := own_bytes 0 (slice_ty ty)`. |
| `&shr{κ} ty` | `ptr_valid_range x.1 (ty_vsize ty x.2)`; `bytes_shr`/`bytes_grd` over `ty_vmty`. The model `(l, xs)`; the value `ptr_value l (PMLen (length xs))`. |
| `&uniq{κ} ty` | the same validity; the borrow body tracks the **fixed metadata** (§4.5). |
| raw pointers | a fat raw pointer type (§4.6). |
| `pcell` | a slice-capable `pcellₛ` (§4.7). |

`points_to_ty ty := tracked_ty (own_bytes (ty_bsize ty) ty)` becomes `tracked_ty
(own_bytes 0 ty)` for slices (via `own_blk`), or keeps its definition for `Sized` types.

Place steps through fat pointers are not part of the first stages (§3.5). When they come
(S8), the address of a `POwn`/`PShr`/`PUniq` hole whose pointee is a slice is `Proj 0`
of the loaded pointer value. The `pctx_expr` steps that today load at `MPtr` load at
`ptr_mty (lm_kind …)` and project.

### 4.4 Staging: first `Sized`, then one pointer type at a time

**Stage S1 (`Sized` everywhere).** The pointer types are restricted to `Sized` pointees.
There are two ways (decision D10):

- **(a) A hypothesis on the type definitions**: `own_bytes n ty` with `` `{!Sized 𝔄} ``,
  and so on. Then `OwnPtrLty`/`POwn`, `UniqLty`/`PUniq`/`ResUniqLty`/`PResUniq` and
  `ShrLty`/`PShr` carry the instance (about 750 uses, mostly patterns, which an implicit
  argument leaves unchanged). Each later stage then relaxes the class to "`Sized` or a
  slice", which means another pass.
- **(b) Uninhabited for unsized pointees (recommended).** In S1, `bytes_own` of an
  unsized `ty` is `False` (`ty_vmty = never_mty` for every non-`Sized` meta), so the
  pointer types are total but uninhabited at slices. The lemmas that need static sizes
  take `Sized 𝔄`; the place-node conversions in §3.5 take it too. Slices are then enabled
  at the bytes level once (`lm_vmty (LMSlice em) (PMLen n) = array_mty …`), and per
  pointer type by its validity facts and rules.

Box and `&shr` share the syntactic type `at_thin_ptrₛ`, so the value change (`ptr_value`) comes
for both at once. "One by one" is about their rules and proofs. **Recommended order:**

1. **`&shr [T]`**: the simplest. It needs the unsizing coercion `&shr{κ} [T; n] → &shr{κ}
   [T]` (runtime: `MkTuple [p; #n]`), `len` and `borrow i`.
2. **`&uniq [T]`**: the unsizing coercion from `&uniq [T; n]`, `borrow_mut i`, and resolve.
3. **Box `[T]`**: allocation, `delete`, the coercion `Box<[T; n]> → Box<[T]>`, and the
   conversion to `&shr`/`&uniq` through the coercions on the array before unsizing. Its
   own borrow rules need slice leaves (S8).
4. **Raw pointers and `PointsTo`.**
5. **`PCell<[T]>`.**

This differs from the user's list (box, `&shr`, `&uniq`, raw, pcell): `&shr` and `&uniq`
come first because the coercions from arrays give their values without any place support
and without allocation. That is decision D11.

### 4.5 `&uniq` and the fixed length

A borrower of `&uniq{κ} [T]` changes elements but cannot change the length: the lender's
extent (a box's freeable or a parent's bytes) depends on it. In `uniq_body`, the
contents (`leaf_contents … l`, through `uniq_gbody`) get the pure conjunct `⌜syn_pmeta x
= pm⌝`. Here `pm` is fixed when the borrow is created, from the current value, and is
stored in the place pattern/lender. It is trivial (`PMThin = PMThin`) for `Sized`
pointees. The spec of the borrow does not have to expose it: the rules state their
prophecy equations with total functions (`<[i := …]>`, `plist_of_list_n n`), which are
exact because the body enforces the length. For example, the coercion is:

```coq
Lemma type_unsize_uniq_instr {𝔄} `{!Sized 𝔄} κ n (ty: type 𝔄) p E L I :
  typed_instr E L I +[p ◁ᵥ &uniq{κ} (array_ty n ty)] (MkTuple [p; #n])
    (λ v, +[v ◁ᵥ &uniq{κ} (slice_ty ty)])
    (λ post '-[bor], λ mask π, ∀ bor',
       uniq_bor_current bor' = plist_to_list (uniq_bor_current bor) →
       uniq_bor_future bor π = plist_of_list_n n (uniq_bor_future bor' π) →
       uniq_bor_thin_ptr bor' = uniq_bor_thin_ptr bor → post -[bor'] mask π).
```

**Alternative (RustHornBelt).** Model `&uniq [T]` as a list of element borrows
(`listₛ (uniq_borₛ 𝔄)`, as RustHornBelt's `uniq_slice`). The length is then preserved by
construction and `borrow_mut i` is a lookup, but `&uniq [T]` is then not `uniq_bytes κ
(slice_ty ty)`, which contradicts "add support to each of the pointer types". Not
recommended as the primary design; it is a useful second type for `iter_mut` later.

### 4.6 Raw pointers

`ptr_ty : type thin_ptrₛ` stays as the thin raw pointer. Add a syntactic type `rptrₛ (k :
meta_kind)` with model `thin_ptr * ptr_meta`, `syn_mty = ptr_mty k`, and `syn_val` valid only
when the metadata has kind `k`. Add `rptr_ty k : type (rptrₛ k)` (Copy, Send, Sync, no
ownership). `rptrₛ MKThin` is isomorphic to `thin_ptrₛ`. A later unification is possible but
not needed. The `PPtr` rules for slices:

```coq
Lemma typed_pptr_to_own_slice {𝔄} `{!Sized 𝔄} (perm ptr : path) (ty : type 𝔄) E L I :
  typed_instr E L I +[ptr ◁ᵥ rptr_ty MKLen; perm ◁ᵥ points_to_ty (slice_ty ty)]
    (PPtr2Own [ptr; perm]) (λ v, +[v ◁ᵥ own_slice ty])
    (λ post '-[(l, pm); (l', xs)], λ mask π,
       l = l' ∧ pm = PMLen (length xs) ∧ post -[(l, xs)] mask π).
```

The same pattern applies to `from_own`, `borrow` and `borrow_mut`.

### 4.7 `PCell<[T]>`

Change `pcellₛ (m: wf_mty)` to `pcellₛ (c: pcell_arg)`, where `pcell_arg := PCSized (m:
wf_mty) | PCSlice (m: wf_mty)` (the element `mty`). Its model is `positive` or `positive *
nat`: the id and the length, so that `syn_pmeta` can give the length. Its meta is
`LMSlice (SM m [(0, mty_size m)] (PBAny …))`: every byte is a cell. A slice cell is
registered with the `mty` `array_mty m n`, fixed at creation (`gcell_reg g γ m` already
fixes one `mty` per cell, so this fits). `cell_points_to_ty (slice_ty ty)` has model
`(g, xs)` with `length xs = n`. This is the last stage, and it is optional.

*Implemented (S7) with deviations*: a separate constructor `pcell_sliceₛ m` whose model is the
id `g` alone, the length being encoded in the id (`pcell_slice_len g`); see "Outcome: S7".

---

## 5. `borrow` and `borrow_mut` with an index

### 5.1 Static or dynamic index (decision D12)

The recommendation is a **runtime index**: a `usize` value `q ◁ᵥ int_ty usize`, with the
bounds condition **in the transformer** as a precondition the caller proves (Verus's
`requires i < s.len()`; Rust would panic, and VerusBelt has no panics). The expression
does no check:

```coq
Definition slice_elem (p q : expr) (sz : nat) : expr :=
  BinOp OffsetOp (Proj 0 p) (BinOp MultOp q (MLit (VInt (Z.of_nat sz)))).
Definition slice_len (p : expr) : expr := Proj 1 p.
```

The value of `&shr [T]` and `&uniq [T]` is `VTuple [VPtr l; VInt n]`, so `Proj 0` is the
thin pointer. A static index (a literal `i`) is the special case `q = #i`. A checked
variant (`if q < Proj 1 p then … else diverge`) can be added if wanted.

### 5.2 The rules

```coq
(* typing/slice.v *)
Lemma type_slice_borrow_instr {𝔄} `{!Sized 𝔄} κ (ty: type 𝔄) p q E L I :
  lctx_lft_alive E L κ →
  typed_instr E L I +[p ◁ᵥ &shr{κ} (slice_ty ty); q ◁ᵥ int_ty usize]
    (slice_elem p q (syn_bsize 𝔄))
    (λ v, +[p ◁ᵥ &shr{κ} (slice_ty ty); v ◁ᵥ &shr{κ} ty])
    (λ post '-[(l, xs); i], λ mask π,
       ∃ x, xs !! Z.to_nat i = Some x ∧
         post -[(l, xs); (l +ₗ i * syn_bsize 𝔄, x)] mask π).

Lemma type_slice_borrow_mut_instr {𝔄} `{!Sized 𝔄} κ (ty: type 𝔄) p q E L I :
  lctx_lft_alive E L κ →
  typed_instr E L I +[p ◁ᵥ &uniq{κ} (slice_ty ty); q ◁ᵥ int_ty usize]
    (slice_elem p q (syn_bsize 𝔄))
    (λ v, +[v ◁ᵥ &uniq{κ} ty])
    (λ post '-[bor; i], λ mask π,
       ∃ x, uniq_bor_current bor !! Z.to_nat i = Some x ∧
       ∀ bor', uniq_bor_current bor' = x →
         uniq_bor_future bor π = <[Z.to_nat i := uniq_bor_future bor' π]>
                                   (vπ (uniq_bor_current bor) π) →
         uniq_bor_thin_ptr bor' = uniq_bor_thin_ptr bor +ₗ i * syn_bsize 𝔄 →
         post -[bor'] mask π).

Lemma type_slice_len_instr {𝔄} `{!Sized 𝔄} κ (ty: type 𝔄) p E L I :
  typed_instr E L I +[p ◁ᵥ &shr{κ} (slice_ty ty)] (slice_len p)
    (λ v, +[p ◁ᵥ &shr{κ} (slice_ty ty); v ◁ᵥ int_ty usize])
    (λ post '-[(l, xs)], post -[(l, xs); Z.of_nat (length xs)]).
```

- `&shr` is `Copy`, so the slice reference stays in the context.
- **`borrow_mut` consumes the slice borrow.** To use the slice after the element borrow
  ends, reborrow it first (for now through an array place, then unsized; with S8 through
  the place rules on `*s`). Its prophecy is resolved in place: the slice's final value is
  its current value with element `i` replaced by the element's final value. This is the
  partial resolution that `type_borrow_place_instr` plus `tctx_drop_vplace_uniq` perform
  for a struct field below a `&uniq` (the siblings are frozen at their current values).
- **The proof** opens the slice borrow's body, splits `bytes_own (slice_ty ty)` with
  `bytes_own_slice` into element `i` and the rest, and creates the element borrow, whose
  lender closes the outer body. The outer prophecy is resolved to
  `λ π, <[i := π ξ']> (vπ cur π)`. The pieces are the ones of `uniq_util.v` that
  `type_borrow_place_instr` uses at `PUniq κ (PField …)`; the element offset `i * stride`
  is `array_offset`. Risk: this is the first `&uniq` rule whose split point is dynamic, so it
  cannot simply instantiate the generic zipper rule; it does a meta-level case analysis on
  `i`, with the list split `take i ++ x :: drop (S i)`.
- `uniq_resolve` (final = current) holds for slices unchanged.

---

## 6. Staged plan

Each stage is one merge into `memory-model` with a clean `make -j8` (no `Admitted`), and
`tools/interface/manifest.txt` updated and `design_docs/interface.md` regenerated
(`make interface`). The sizes are rough line counts of changed or new Coq.

| Stage | Content | Size | Risk |
|---|---|---|---|
| **M1** possible bytes | `lang/pbytes.v`: `pbytes`, `pb_sem`, `pb_size`, `pb_read`, `pb_read_sound`; `mty_pbytes` and `mty_vread := pb_read ∘ mty_pbytes` (old lemmas as corollaries); `syn_pbytes` (its own fixpoint, over `syn_mty` for the enum discriminator: no mutual recursion yet), `syn_pbytes_sound`, `syn_pbytes_read(_nocell)`; `discr_valid`, `decode_discr_pb`; **`DiscrValid` replaces `DiscrNoCells`** (D3 i) with `DiscrValid → discr_no_cells`; `syn_bincl` conjunct 5 → `pb_read_eq`; tests in `minirust_tests.v` and `niche.v`. | ~1500 | medium (the soundness of `syn_pbytes` over `frepr`; the `syn_bincl` re-proofs) |
| **M2** `layout_meta` | `sized_meta`, `layout_meta` (two variants, plus `LMInvalid` if D6 b), `Fixpoint syn_meta`; `syn_mty`, `syn_cells`, `syn_pbytes` derived; `type`: `ty_meta`/`ty_meta_eq` replace the `mty`/cells fields (42 definitions, `sed`); `ty_mty`, `ty_cells`, `ty_pbytes` derived with the old `_eq` lemmas; fixpoint lemmas restated. Behaviour unchanged. | ~800, mostly mechanical | medium (simplification behaviour, `Qed` times of the examples) |
| **M3** decision against possible bytes | `enum_meta` decides `el_wf ∧ discr_valid` with the tagged fallback (D3 ii); **delete `DiscrValid`/`DiscrNoCells`** from `enum_ty`, `SumLty`, `PSum` and the lemmas (78 uses); `discr_no_cells_payload` users switch to `syn_pbytes_read_nocell`; niche examples prove `discr_valid` by computation. | ~600 (mostly deletions) | low–medium |
| **S1** `Sized`, `sliceₛ`, `slice_ty` | `sliceₛ` with its interpretations; `LMSlice`; `syn_sized`, `Sized`, `ListSized`, hints; `never_mty`; `slice_ty` and its instances; `ty_vmty`/`ty_vsize` (equal to the static ones for `Sized`); pointer types uninhabited at slices (D10 b) or with a `Sized` argument (D10 a); `Sized` hypotheses on the lemmas that need static sizes; aggregates (D6). | ~1200 | medium (finding every static-size use; `lty_size`) |
| **S2** fat pointer infrastructure | `ptr_meta`, `meta_kind`, `syn_pmeta`, `ptr_value`, `fat_mty`, `ptr_mty`; `syn_val`/`syn_meta` of `at_thin_ptrₛ`/`uniq_borₛ` thin or fat; `bytes_own`/`bytes_frz`/`bytes_grd`/`syn_fbytes`/`cbytes` over `ty_vmty`; `bytes_own_slice`, `bytes_own_slice_array`; `syn_val_at_thin_ptr(_valid)` for fat pointers. | ~1000 | medium–high (the `bytes_*` lemmas of `own.v` and `uniq_util.v` all touch the size) |
| **S3** `&shr [T]` | `shr_bytes` over `ty_vsize`; `type_unsize_shr_instr`; `type_slice_borrow_instr`, `type_slice_len_instr`; `slice_subtype`/`resolve`; example `typing/examples/slice.v` (sum a `&[i32]` by index). | ~600 | low–medium |
| **S4** `&uniq [T]` | the fixed-metadata conjunct in `uniq_body`; `uniq_bytes` over `ty_vsize`; `type_unsize_uniq_instr`; `type_slice_borrow_mut_instr`; example (`s[i] = v` through `borrow_mut`). | ~1000 | **high** (the prophecy and the `uniq_util` body with a dynamic split) |
| **S5** `Box<[T]>` | `own_blk`, `own_bytes` over `ty_vsize`; `type_unsize_own_instr`; `delete` of a slice box (with the elements resolved); example. | ~600 | medium |
| **S6** raw slice pointers | `rptrₛ k`, `rptr_ty k`; the `PPtr` rules for `points_to_ty (slice_ty ty)`. | ~400 | low |
| **S7** `PCell<[T]>` (optional) | `pcell_arg`; slice cells registered at `array_mty m n`; `cell_points_to_ty (slice_ty ty)`; the `pcell` rules restated. | ~800 | medium–high |
| **S8** slice places | replaced by §8 ("Variable-length indexing places", stages V1–V5) | large | high |

M1–M3 complete request (1), and S1–S7 complete request (2), with S8 as a follow-up. Each
stage leaves every existing example unchanged in meaning; S3 to S7 each add one example.

---

## 7. Decisions for the user

| # | Decision | Options | Recommendation |
|---|---|---|---|
| D1 | Representation of `possible_bytes` | (a) computable description `pbytes` + meaning `pb_sem` + reader `pb_read`; (b) bare `list abyte → Prop`; (c) `mty` + opaque mask | **(a)**: decidable checks, keeps the fallback, extensible |
| D2 | Where it lives | syntactic (`syn_pbytes`, `ty_pbytes_eq`) vs semantic | **syntactic**: enum layouts are computed from syntactic types |
| D3 | How validity is enforced | (i) class `DiscrValid` replacing `DiscrNoCells`; (ii) inside the layout decision, with fallback, no class; (iii) also remove the semantic check from `mty_wf` | **(i) in M1, then (ii) in M3**; (iii) only when refinement niches are wanted |
| D4 | Contents of `layout_meta` | size/alignment stored vs derived from `mty`; slice variant with the element's meta vs empty | **derived**; **`LMSlice (element meta)`** |
| D5 | Old names (`ty_mty`, `ty_bsize`, `syn_mty`, …) | keep as derived definitions/lemmas vs replace all uses | **keep** (mechanical migration, most proofs unchanged) |
| D6 | Unsized components of aggregates | (a) `ListSized` instance arguments (struct/enum/array types and place constructors); (b) `LMInvalid` + vacuity (pure fact in unfolded nodes) | **(b)**; (a) if no third variant is wanted |
| D7 | Pointee metadata | non-dependent `ptr_meta` computed from the model (`syn_pmeta`); dependent `unit`/`nat` stored in pointer models | **non-dependent, from the model** (models of boxes/references unchanged) |
| D8 | Runtime fat pointer | (a) `VTuple [VPtr l; VInt n]` at `fat_mty`; (b) MiniRust's `Value::Ptr` with metadata and `MPtr k` | **(a)**: no language change |
| D9 | Block size of `Box<[T]>` | `own_blk` (the value's size for slices); a size function of the metadata; a separate `own_slice` type | **`own_blk`** with notation `own_slice` |
| D10 | "Require `Sized` first" | (a) `Sized` argument on the pointer types (and their place constructors); (b) pointer types uninhabited at unsized pointees, `Sized` on lemmas | **(b)** |
| D11 | Order of pointer types | user's order (box, `&shr`, `&uniq`, raw, pcell) vs `&shr`, `&uniq`, box, raw, pcell | **`&shr`, `&uniq`, box, raw, pcell** (the coercions from arrays need no allocation or places) |
| D12 | Index of `borrow`/`borrow_mut` | runtime `usize` with a bounds precondition in the spec; static literal; runtime check | **runtime, precondition in the spec** (as Verus) |
| D13 | Model of `&uniq [T]` | `uniq_bytes κ (slice_ty ty)` with a fixed-length body; RustHornBelt list of element borrows | **`uniq_bytes`** (as requested); the list form later, for iterators |
| D14 | Slice places | none at first (standalone rules + coercions); slice leaves under pointer roots; `PIndexDyn` | **none at first**, S8 later |
| D15 | `PCell<[T]>` | include (S7) or skip | **optional**: Verus code rarely needs it |

---

## 8. Variable-length indexing places

Status: design (2026-11-06, `memory-model` at `6934879`). Part A of the user's request of
2026-11-06; Part B (S4, `&uniq [T]`) is §8.9. §8.10 lists the decisions that are open.

The user's design, in their words: "We need to be able to handle variable sized indexing, as
well as indexing into slices. To do this, we need place types that can 'unfold' an array or
slice into smaller arrays/slices, including single elements. These places need to be
dependent on some path `p` where `p ◁ᵥ usize`. [...] add new [place] types: First, a proper
`ArrayLty (n: nat)`. Second, a `SliceLty` of variable length. The length of the `SliceLty`
is not given in the place type, but there should always be some contextual constraint on the
slice (e.g., if there's a reference pointing to the slice, it should have the length on it).
[Third] the ability to 'split' a slice via `ConcatLty left_lt right_lt px`. Here, `px`
determines the index of the split (i.e., the length of `left_lt`). The `px` can either be a
constant or some path `p: nat`. [...] If it references `p`, then the `l ◁ₗ lt` should
effectively own the `p ◁ᵥ usize`. Finally, there should be conversions between slices and
arrays. With these, we can take any slice or array and split it into `(ConcatLty SliceLty
(ConcatLty (ArrayLty 1) SliceLty (ConstLength 1)) (VariableLength idx))`. Then we can unfold
the singleton array and get our element. [...] The typing rules let you use `idx` to project
into the right half of the LtyConcat. The unfolding rule will take `idx ◁ᵥ usize` as input
(with a precondition in the specification part of the type-spec rule) and consume it into
the place-typing judgment, and then the folding rule will give it back."

### 8.1 Syntax

All new place types of slices have the syntactic type `sliceₛ 𝔄` (model `list ~~𝔄`), and one
new place type converts an array place into a slice place:

```coq
(* typing/ltype.v *)
Inductive plen := ConstLength (n: nat) | VariableLength (p: path).

Inductive lty : syn_type → Type :=
| …                                                     (* the eleven constructors of today *)
| SliceLty {𝔄} (ty: type 𝔄) : lty (sliceₛ 𝔄)            (* folded elements, any length *)
| ArrayLty {𝔄} (n: nat) (lt: lty 𝔄) : lty (sliceₛ 𝔄)    (* exactly n elements, each lt *)
| ConcatLty {𝔄} (l r: lty (sliceₛ 𝔄)) (px: plen) : lty (sliceₛ 𝔄)
                                                        (* l has length px; r the rest *)
| AsSliceLty {𝔄} (n: nat) `{!ArrayLen n} (ty: type 𝔄) (lt: lty (sliceₛ 𝔄))
    : lty (arrayₛ n 𝔄).                                 (* the array [ty; n], as the slice lt *)

Inductive pctx : syn_type → syn_type → Type :=
| …
| PConcatL {𝔅 𝔄} (K: pctx 𝔅 (sliceₛ 𝔄)) (r: lty (sliceₛ 𝔄)) (px: plen) : pctx 𝔅 (sliceₛ 𝔄)
| PConcatR {𝔅 𝔄} (l: lty (sliceₛ 𝔄)) (K: pctx 𝔅 (sliceₛ 𝔄)) (px: plen) : pctx 𝔅 (sliceₛ 𝔄)
| PElem {𝔅 𝔄} (K: pctx 𝔅 𝔄) : pctx 𝔅 (sliceₛ 𝔄)        (* the element of ArrayLty 1 *)
| PAsSlice {𝔅 𝔄} (n: nat) `{!ArrayLen n} (ty: type 𝔄) (K: pctx 𝔅 (sliceₛ 𝔄))
    : pctx 𝔅 (arrayₛ n 𝔄).
```

`pctx_plug (PConcatL K r px) lt = ConcatLty (pctx_plug K lt) r px`, `pctx_plug (PConcatR l
K px) lt = ConcatLty l (pctx_plug K lt) px`, `pctx_plug (PElem K) lt = ArrayLty 1
(pctx_plug K lt)`, `pctx_plug (PAsSlice n ty K) lt = AsSliceLty n ty (pctx_plug K lt)`.

- **`ArrayLty n lt`, the "proper" array** (decision VD2): `n` elements that all have the
  place type `lt`. `ArrayLty n (OfTy ty)` is a folded array of known length; `ArrayLty 1 lt`
  is one element of place type `lt`, which the step `PElem` reaches: "unfolding the
  singleton array" is entering it. A uniform element place type is what makes the folded
  type of a slice place total (§8.3): the element type is `lty_fold lt`.
- **`SliceLty ty`** is a run of folded elements of type `ty` whose length is not in the
  place type. `SliceLty ty` and `ArrayLty n (OfTy ty)` are the same place when the length is
  `n` (§8.5).
- **`ConcatLty l r px`**: `l` has the length `px`, `r` the rest. The user's example is
  `ConcatLty (SliceLty ty) (ConcatLty (ArrayLty 1 (OfTy ty)) (SliceLty ty) (ConstLength 1))
  (VariableLength idx)`, and its element is the hole of
  `PConcatR (SliceLty ty) (PConcatL (PElem PHole) (SliceLty ty) (ConstLength 1))
  (VariableLength idx)`.
- **`AsSliceLty n ty lt`** is the conversion from arrays to slices at the place level: the
  place of an array `[ty; n]` (a struct, `arrayₛ n 𝔄`, as today), viewed as the slice place
  `lt` of length `n`. It carries the element type `ty`, because its folded type is
  `array_ty n ty` and an element type cannot be recovered from `lty_fold lt : type (sliceₛ
  𝔄)`. It is the root of every indexing into an array: `Box<[T; n]>`, `&uniq [T; n]`, a
  field of type `[T; n]`. The reverse conversion (slices to arrays) is `SliceLty ty` ⇄
  `ArrayLty n (OfTy ty)` (§8.5).
- **Struct-based array places coexist** (decision VD3). The type `array_ty n ty` stays a
  struct (`minirust-layout.md`, A2), and so do its constant-index places (the struct zipper
  `PField` at the array layout). Replacing arrays by a new syntactic type with a list model
  is not clean: it needs a second copy of the struct machinery (every `syn_type` fixpoint,
  `array.v`, `examples/array.v`, the resolved array places), for no gain once `AsSliceLty`
  converts. The old *notations* `ArrayLty n 𝔄 lts` and `PIndex n 𝔄 lb K la` clash with the
  new constructor name: they are renamed `ArrayFieldsLty`/`PFieldIndex` (or deleted, VD3).
- **`plen`**: `px_len (ConstLength n) = n`; `px_len (VariableLength p) = Z.to_nat z` if
  `eval_path p = Some #(VInt z)`, else `0`. It is a pure function of the place type, because
  a path is a closed expression whose value never changes (`eval_path`, as in
  `tctx_elt_interp`). So `pctx_get`, `pctx_thin_ptr` and the other model-level functions of §8.4
  compute with it. `px_ok px` (a `Prop`) is `True` for a constant and `∃ z, eval_path p =
  Some #(VInt z) ∧ int_in_range usize z` for a path: the meaning of `p ◁ᵥ int_ty usize`.

### 8.2 Refinements and patterns: the length lives in the refinement

The structured refinement of a slice place is the **list of its element refinements**:

```coq
(* typing/lstate.v, a new case of prfn_struct *)
| sliceₛ 𝔅 => list (place_rfn 𝔅 + prfn_struct 𝔅)
(* prfn_wit, prfn_den, prfn_rsv: map over the list *)
```

The refinement of every slice place is structured (`inr es`); the slice constructors are
`False` at an unstructured refinement `inl _` (as `struct_node`). `lty_rfn (SliceLty ty) xs
= inr (map (inl ∘ PlaceIn) xs)`; `lty_rfn (ArrayLty n lt) xs` maps `lty_rfn lt` over the
elements (element `j` at path `fcode j ++ q`); `lty_rfn (ConcatLty l r px) xs` is the
concatenation of the lists of `l` at `take (px_len px) xs` (path `fcode 0 ++ q`) and of `r` at
`drop (px_len px) xs` (path `fcode 1 ++ q`); `lty_rfn (AsSliceLty n ty lt) xs` is the plist of
the list of `lt` at `array_to_list xs` (`list_to_plist`: a list of length `n` as a `plist`
over `replicate n 𝔄`, the struct refinement of an array).

**This is the contextual length.** A slice place has the length of its refinement, which
its parent fixes: `AsSliceLty n` passes a list of length `n` (the `n` fields of the
array's refinement), `ConcatLty` passes `take k es` to `l` and `drop k es` to `r` (and requires
`k ≤ length es`), `ArrayLty n` requires `length es = n`. At a pointer root (Part B), the
fat pointer's length is the length of its referent's refinement. The place types themselves
carry no length, as requested, and no interpretation needs a length argument: lengths flow
down with the refinements that the interpretations already take.

Patterns: no new `lpat` constructor. `ConcatLty` uses `PatStruct [pl; pr]`, `ArrayLty n lt`
`PatStruct` of its elements' patterns (missing ones `PatLeaf`), `AsSliceLty` `PatStruct [p]`.
`pat_blk_lfts`, `pat_ok`, `norm_pat` are unchanged.

### 8.3 Folded types, lifetimes, values

```coq
lty_fold (SliceLty ty)          = slice_ty ty
lty_fold (ArrayLty n lt)        = slice_ty (lty_fold lt)
lty_fold (ConcatLty l r px)     = lty_fold l
lty_fold (AsSliceLty n ty lt)   = array_ty n ty
lty_lfts (SliceLty ty) = ty_lfts ty;  lty_lfts (ArrayLty _ lt) = lty_lfts lt;
lty_lfts (ConcatLty l _ _) = lty_lfts l;  lty_lfts (AsSliceLty n ty _) = ty_lfts (array_ty n ty)
  (so that lty_lfts lt = ty_lfts (lty_fold lt) stays unconditional; r has the folded type of l)
lty_core, lty_pat: structural.  lty_simple: of the children (SliceLty: True).
lty_vin (SliceLty _) _ = True
lty_vin (ArrayLty n lt) xs = length xs = n ∧ Forall (lty_vin lt) xs
lty_vin (ConcatLty l r px) xs = px_ok px ∧ px_len px ≤ length xs ∧ lty_fold l = lty_fold r ∧
                                lty_vin l (take (px_len px) xs) ∧ lty_vin r (drop (px_len px) xs)
lty_vin (AsSliceLty n ty lt) xs = lty_fold lt = slice_ty ty ∧ lty_vin lt (array_to_list xs)
```

**Uniform elements.** A slice is homogeneous, so its folded type needs one element type.
`ConcatLty` folds to its left part and its interpretation requires `⌜lty_fold l = lty_fold
r⌝`; `AsSliceLty n ty lt` requires `⌜lty_fold lt = slice_ty ty⌝`. These are equalities of
`type` terms, true by `eq_refl` for every concrete place (`lty_fold (ArrayLty 1 (Blocked ty
κ)) = slice_ty ty = lty_fold (SliceLty ty)`). The generic lemmas that plug a new place at
the hole keep them because the folded type of the hole does not change (`lty_fold_plug_eq`).
The one rule that changes it, the strong (type-changing) write of an owned place, gets a
side condition when `K` has a slice step (`pctx_wty_strong`: the new hole type folds to the
old one below a slice step). The fold lemma of a slice place (node to leaf, used by the
`Uniq` mode and the unblocking lemmas) is stated as `ltype_own lt (inr es) ⊢ ∃ ty,
⌜lty_fold lt = slice_ty ty⌝ ∗ …elements of ty…`, which avoids any injectivity of `slice_ty`.

### 8.4 Interpretation

`Owned m`, at the location `ℓ`, with element stride `sz := syn_bsize 𝔄` (an element is
`Sized` whenever the interpretation is not `False`: its leaves own `cbytes` at the static
type):

```coq
SliceLty ty, inr es        : [∗ list] j ↦ e ∈ es, leaf_owned_s c m ty PatLeaf e … (ℓ +ₗ j * sz)
ArrayLty n lt, inr es      : ⌜length es = n⌝ ∗
                             [∗ list] j ↦ e ∈ es, ltype_own_cp c lt (Owned m) (pat_j p) e … (ℓ +ₗ j * sz)
ConcatLty l r px, inr es   : ⌜px_ok px ∧ px_len px ≤ length es ∧ lty_fold l = lty_fold r⌝ ∗
                             ltype_own_cp c l (Owned m) (pat_0 p) (inr (take k es)) … ℓ ∗
                             ltype_own_cp c r (Owned m) (pat_1 p) (inr (drop k es)) … (ℓ +ₗ k * sz)
                               (k := px_len px)
AsSliceLty n ty lt, inr rs : ⌜lty_fold lt = slice_ty ty⌝ ∗
                             ltype_own_cp c lt (Owned m) (pat_0 p) (inr (plist_to_list rs)) … ℓ
inl _                      : False
```

The struct of an array has no padding (stride = element size, `array_layout`), so
`AsSliceLty` owns no `struct_pad`. **Owning `p ◁ᵥ usize`.** The conjunct `px_ok
(VariableLength p)` is exactly the ownership of `p ◁ᵥ int_ty usize` (a pure fact about the
value of `p`; `int_ty` owns nothing else). The split rule (§8.5) consumes the element `p ◁ᵥ
int_ty usize` and stores this fact in the place; the join rule gives the element back. The
place knows that the left part has the length `⌜p⌝`, so `p` computes the address of the right
part.

`Uniq κ ξi` (a slice place directly below a unique borrow): as for the struct, `cpd_own κ ξi
(lty_fold lt) p node` with the node above in `Owned 0`. For `AsSliceLty` this is the
`&uniq [T; n]` case (the folded type `array_ty n ty` is sized). For the slice constructors
(a borrow of a slice, Part B) the leaf contents at `slice_ty ty` are uninhabited until §8.9
makes them value-dependent.

Views (`lty_view`, below a resolved unique borrow) and `lty_vown` (a place at a value):
`False` for the four constructors in the first stages: slices are not indexed below a
resolved borrow, and no slice place is a value (VD4).

**Shared mode.** Below `&shr` nothing is owned: the view `ShrLty lt κ` keeps `⌜lty_vin lt
x.2⌝` (§8.3), and the shared view of the hole (`shr_pctx_view`, `place_pshr.v`) descends
through the slice steps by splitting the guarded bytes and the sharing predicate of
`slice_ty ty` (`[∗ list]` of the elements, `vbytes_shr_slice_array` and a split lemma per step).

### 8.5 Context functions and rules

Model level (`k := px_len px`, `sz := syn_bsize 𝔄`; `list_to_plist`/`array_to_list` for the
array conversions):

| | `PConcatL K r px` | `PConcatR l K px` | `PElem K` | `PAsSlice n ty K` |
|---|---|---|---|---|
| `pctx_get` | `get K (take k xs)` | `get K (drop k xs)` | `get K (xs !!! 0)` | `get K (array_to_list xs)` |
| `pctx_set` | `set` on `take k xs`, `++ drop k xs` | `take k xs ++` `set` on `drop k xs` | `[set K (xs !!! 0) y]` | `list_to_plist (set …)` |
| `pctx_in` | `px_ok px ∧ k ≤ length xs ∧ in K (take k xs)` | `px_ok px ∧ k ≤ length xs ∧ in K (drop k xs)` | `length xs = 1 ∧ …` | `in K (array_to_list xs)` |
| `pctx_thin_ptr`/`pctx_offset` | `+0` | `+ k * sz` | `+0` | `+0` |
| `pctx_expr K e` | `e` | `e +ₗ (p * #sz)` (`#(n*sz)` for a constant) | `e` | `e` |
| `pctx_path` | `fcode 0 ++ q` | `fcode 1 ++ q` | `fcode 0 ++ q` | `fcode 0 ++ q` |
| `pctx_own` | `r` at `drop k`, at `ℓ + k*sz`, and the pure conjuncts | `l` at `take k`, at `ℓ` | `⌜length = 1⌝` | the fold equation |

`pctx_mode`, `pctx_depth`, `pctx_nrc`, `pctx_ne`, `pctx_nmm`, `pctx_noderef`, `pctx_owned`,
`pctx_noshr`, `pctx_simple`, `pctx_sized` are structural (no pointer step). `pctx_size` of a
slice step is never read for a sized hole (it is `syn_bsize (sliceₛ 𝔄)`, the unrepresentable
size); `pctx_size (PAsSlice n ty K) = syn_bsize (arrayₛ n 𝔄)`. The address `pctx_expr` uses the
path `p` itself: the program writes `x +ₗ i * #sz` (MiniRust `MultOp` is exact on integers,
and `k * sz` is below the array's size, so no overflow matters). **This is how the typing
rules use `idx` to project into the right half.** `ltype_own_plug`, `pctx_acc` and the shared
views split each step with `big_sepL_app`/`take_drop` and the stride arithmetic (`(k + j) *
sz = k * sz + j * sz`).

Every unified place rule (read, move, write, memcpy, share, borrow, resolve, drop,
unblock) is generic in `K` and reaches an element through `PConcatL`/`PConcatR`/`PElem`/
`PAsSlice` unchanged, once the generic lemmas have their slice cases.

**New rules** (`typing/place_slice.v`; each in an owned form (`tctx_incl`, `PctxOwnedPath K`),
a form below a unique borrow (`typed_instr … (Seq Skip Skip)`, `PctxNoShr K`, as
`type_unfold_vplace_struct_instr`) and, where it applies, a form below a shared reference
(`ShrLty`, a pure change of `lty_vin`)):

1. *Array to slice*: `OfTy (array_ty n ty)` ⇄ `AsSliceLty n ty (SliceLty ty)` (no spec
   change; below `&uniq` the body switch of `struct_ofty_unfold_uniq`).
2. *Split at a path* (the user's unfolding rule): input `+[x ◁ₗ … pctx_plug K (SliceLty ty);
   p ◁ᵥ int_ty usize]`, output `+[x ◁ₗ … pctx_plug K (ConcatLty (SliceLty ty) (SliceLty ty)
   (VariableLength p))]`, transformer
   `λ post '-[a; i], λ mask π, Z.to_nat i ≤ length (pctx_get K a) ∧
      (px_len (VariableLength p) = Z.to_nat i → post -[a] mask π)` (decision VD1).
3. *Split at a constant*: as 2 with `ConstLength n` and the precondition `n ≤ length
   (pctx_get K a)`, no path.
4. *Join* (the folding rule): `ConcatLty (SliceLty ty) (SliceLty ty) (VariableLength p)` ⇒
   `SliceLty ty`, giving back `+[…; p ◁ᵥ int_ty usize]` with the model `Z.of_nat (px_len
   (VariableLength p))`; and the constant form.
5. *Slice to array*: `SliceLty ty` ⇒ `ArrayLty n (OfTy ty)` with the precondition `length
   (pctx_get K a) = n`; `ArrayLty n (OfTy ty)` ⇒ `SliceLty ty` unconditionally.

With 1–5 an element is reached in five steps (array to slice, split at `i`, split the right
part at 1, its left part to `ArrayLty 1`, then the generic rule at the hole of `PElem`), and
folded back in the reverse order; the convenience of a single "index" rule is left for later,
as the user said.

**The specification of the index.** The output type context cannot depend on the model `i`
of `p ◁ᵥ usize`, so the place's split point is `px_len (VariableLength p)`, a term in the
program value of `p`. Rule 2 gives the specification the equation `px_len (VariableLength p)
= Z.to_nat i` (the proof knows it from the consumed element). After it, the element's value
`pctx_get K a` is `take 1 (drop (px_len …) xs) !!! 0`, which the user rewrites to `xs !!!
Z.to_nat i`; the write gives `<[Z.to_nat i := v]> xs`; rule 4 returns `p` with model `Z.of_nat
(px_len …) = i`.

### 8.6 Examples (`typing/examples/slice_index.v`)

1. `Box<[i32; 3]>` with a runtime index `i` (precondition `i < 3`): rules 1–5 on `x ◁ₗown{12}
   …`, read `!{i32} ((!x) +ₗ i * #4)`, write `(!x) +ₗ i * #4 <- v`, fold back; result
   `<[Z.to_nat i := v]> xs`.
2. `&shr [i32]` (from `type_unsize_shr_instr`): `s ◁ᵥ &shr{κ} (slice_ty int)` to the view
   `s ◁ₗ ShrLty (SliceLty int) κ`, split, read the element at `Proj 0 s +ₗ i * #4`. The root of
   a fat `&shr` is a value: `pctx_vexpr (PShr κ K) e = pctx_expr K (Proj 0 e)` when the
   referent is a slice (`syn_kind`), and `PctxSized` admits a slice referent for `PShr`
   (`shr_bor_gho_view` gets its slice form).
3. `&uniq [i32; 3]`: `b ◁ₗ{κ} AsSliceLty 3 int (…)` below the borrow, read and write the
   element at `b +ₗ i * #4`, fold back; the borrow's final value is `<[Z.to_nat i := v]> xs`.

### 8.7 What changes where

| File | Change |
|---|---|
| `lstate.v` | `prfn_struct (sliceₛ 𝔅)`; `prfn_wit`/`prfn_den`/`prfn_rsv` cases; `list_to_plist`. |
| `ltype.v` | `plen`, `px_len`, `px_ok`; four constructors in `lty` and `lty_ind'`; their cases in `lty_core`, `lty_pat`, `lty_fold`, `lty_lfts`, `lty_vin`, `lty_simple`, `ltype_own_cp` (both modes), `lty_view`, `lty_vown`; the slice node `slice_node`; every lemma by induction on `lt` (≈ 25) and the `cpd`/unfold section. |
| `lpath.v` | four constructors in `pctx` and their cases in the ≈ 30 fixpoints and ≈ 100 lemmas (most by the induction hypothesis); `ltype_own_plug`, `pctx_own_valid`, `pctx_own_set`. |
| `pctx_acc.v`, `place_*.v`, `vplace.v` | the slice cases of the induction proofs (≈ 120); `pctx_wty_strong`'s side condition; the shared view of slice steps. |
| `place_slice.v` (new) | rules 1–5 in their three forms. |
| `array.v` | the notations renamed (VD3); `array_ty` takes `ArrayLen n` (§9). |
| `examples/slice_index.v` (new) | §8.6. |

Size: ≈ 3000–4500 lines, most of them induction cases; the risk is in `ltype_own_plug`,
`pctx_acc` and the `Uniq`-mode unfolding below `&uniq [T; n]`.

### 8.8 Stages

| Stage | Content |
|---|---|
| **V1** syntax and interpretation | `plen`, `prfn_struct (sliceₛ _)`, the four `lty` and four `pctx` constructors with all fixpoint and lemma cases; no new rule. Behaviour unchanged. |
| **V2** owned indexing | rules 1–5 (owned form); example 1. |
| **V3** shared indexing | the shared views of the slice steps, `PShr` over a fat referent; rules 2–5 below `ShrLty`; example 2. |
| **V4** indexing below `&uniq [T; n]` | the `Uniq`-mode unfold of rule 1 and rules 2–5 below a unique borrow; example 3. |
| **V5** Part B | §8.9. |

### 8.9 Part B: `&uniq [T]` (S4) on top of the slice places

- The body of `&uniq{κ} (slice_ty ty)` becomes inhabited: `cbytes` becomes the
  value-dependent `vbytes_own` (equal to `bytes_own` for `Sized`, `vbytes_own_sized`), so the
  leaf contents of `slice_ty ty` are the bytes of the current list; the compound body of a
  borrowed slice is the `SliceLty` node, whose refinement is the list of the elements.
  `uniq_ty`'s validity uses `ty_vvalid` (§9.2); `PUniq` of a slice referent is allowed in
  `PctxSized`, with `pctx_vexpr (PUniq κ K) e = pctx_expr K (Proj 0 e)`.
- **The fixed length (§4.5)** is the length of the state's refinement: the pinned state of a
  slice borrow has a list refinement whose length the body ties to the length of the
  prophecy variable's witness (`length es = length x₀`, `uniq_prvar x₀ ξi`), fixed at the
  creation of the borrow. So the final value has the length of the current one, and the
  fat pointer's length (`syn_pmeta`) never changes.
- `type_unsize_uniq_instr` (`&uniq [T; n]` to `&uniq [T]`, by `MkTuple [p; #n]`, without the
  side condition `n = 0 ∨ 0 < ty_bsize ty`, §9), `type_slice_len_uniq_instr`, and
  `type_slice_borrow_mut_instr` as a derived rule: value to place `s ◁ₗ{κ} SliceLty ty`, rules
  2–5 at `i` (the precondition `i < len`), the generic borrow at the element (`Blocked ty κ'`
  in `ArrayLty 1`), and the drop of the slice place resolving its prophecy to
  `<[Z.to_nat i := final elem]> current` (the partial resolution of `tctx_drop_vplace_uniq`).
  Example in `typing/examples/slice.v`.

### 8.10 Decisions

Taken by the user on 2026-11-06: **VD1 (a), VD2 (a), VD3 rename and keep, VD4 accept** (the
recommendations below).

| # | Decision | Options | Recommendation |
|---|---|---|---|
| VD1 | How the specification learns the split point of `VariableLength p` | (a) the split rule's transformer gets `px_len (VariableLength p) = Z.to_nat i`, the join returns `Z.of_nat (px_len …)`; (b) the place element's model records the split points (as it records the blocking map), and `pctx_get` takes them; (c) only constant splits in specifications | **(a)**: no change of the place element; (b) changes every `pctx_get` |
| VD2 | The argument of `ArrayLty n` | (a) one element place type `lt : lty 𝔄` for the `n` elements, `PElem` into `ArrayLty 1`; (b) a struct-based array place `lt : lty (arrayₛ n 𝔄)`, elements by `PIndex` (then `ArrayLty` must also carry the element type); (c) a list of element places | **(a)**: total folded type, one new step |
| VD3 | Struct-based array places (`ArrayLty`/`PIndex` notations of `array.v`) | rename and keep (constant indices, any sibling states, resolved arrays, `examples/array.v`); delete and port `examples/array.v` to the slice places (resolved arrays would then need the slice views of VD4) | **rename and keep** for now; delete once slice places have views |
| VD4 | First-stage restrictions | no slice place below a resolved borrow (`lty_view` `False`), no slice place at a value, no whole-subslice borrow/move/share (only elements), strong writes below slice steps keep the folded type | **accept** (all needed for the requested examples is kept) |

---

## 9. Bounded array lengths (user decision 2026-11-06)

"Bound array lengths globally, as rustc does: `array_ty n ty` [...] should require `n <
2^64`. [...] Then remove the side condition `n = 0 ∨ 0 < ty_bsize ty` from
`type_unsize_shr_instr`, `type_unsize_own_instr` and [the] `&uniq` unsizing rule. That
condition existed only to derive `n < 2^64`: the fat pointer's `ty_vrange` must cover the
slice length, and for zero-sized elements the array's byte range doesn't bound `n`."

### 9.1 The bound

```coq
(* typing/array.v *)
Class ArrayLen (n: nat) : Prop := array_len : (Z.of_nat n < int_modulus usize)%Z.
Definition array_ty {𝔄} (n: nat) `{!ArrayLen n} (ty: type 𝔄) : type (arrayₛ n 𝔄) := …
```

`2^64` is `int_modulus usize` (`PTR_SIZE` is sealed, so the bound is stated through it). The
class is solved for a literal `n < 256` by `array_len_small` (from `PTR_SIZE_pos`); generic
lemmas take `` `{!ArrayLen n} ``. The syntactic type `arrayₛ n 𝔄` stays unbounded (it is a
struct); every *value* of `array_ty n ty` and every array place folded to it (and
`AsSliceLty`, §8.1) carries the bound through its type. The alternatives were weaker: a
syntactic bound inside the array layout cannot make a too-long array uninhabited (an
ill-formed struct layout falls back to the C layout), and a bound in the ownership would
break `array_ty n ty = struct_ty …` on which the struct rules for arrays rely.

### 9.2 Fat pointer validity without the address-range trick

Today a fat pointer records `ptr_valid_range l (ty_vrange ty x)` with `ty_vrange ty x =
ty_vsize ty x `max` length`, i.e. its length is bounded by the address space
(`ptr_val_vrange`). This is replaced by recording what the MiniRust value needs (`ptr_val`):

```coq
Definition pm_valid (pm: ptr_meta) : Prop :=   (* moved from bytes_layout.v *)
  match pm with PMThin => True | PMLen n => int_in_range usize (Z.of_nat n) end.
Definition ty_vvalid {𝔄} (ty: type 𝔄) (l: thin_ptr) (x: ~~𝔄) : Prop :=
  if syn_sized 𝔄 then ptr_valid_range l (ty_vsize ty x)
  else ptr_valid_range l (ty_vsize ty x) ∧ pm_valid (syn_pmeta x).
Lemma ty_vvalid_sized `{!Sized 𝔄} ty l x : ty_vvalid ty l x = ptr_valid_range l (ty_bsize ty).
Lemma ptr_val_vvalid ty l x : ty_vvalid ty l x → ptr_val l (syn_pmeta x) = Some (ptr_value l (syn_pmeta x)).
```

(The `if` makes `ty_vvalid_sized` an equality, so the sized proofs rewrite as they did with
`ty_vrange_sized`.) `own_ty`, `&shr`, `vbytes_grd` record `ty_vvalid ty x.1 x.2` instead of
`ptr_valid_range x.1 (ty_vrange ty x.2)`; `ty_vrange` and `pm_ext` are deleted. The unsizing
rules get `ptr_valid_range l (n * sz)` from the array's bytes and `int_in_range usize n`
from `ArrayLen n`, for any element size, so `type_unsize_shr_instr` and
`type_unsize_own_instr` lose the side condition, and Part B's `type_unsize_uniq_instr` never
has it.

---

## 10. Step 3: `borrow_mut(i)` from slice places (design, 2026-11-08)

Status: design (branch `slice-borrow-places` from `memory-model` at `4aa68dd`), approved as
"slice step 3": the V5b deviation 1, the step-2 notes. Goal: `type_slice_borrow_mut_instr`
becomes a composition of place rules, without `proph_indep 𝔄`, and the slice borrow stays a
place (reborrowable, usable after the element borrow ends) or is given up.

### 10.1 A `Uniq`-mode `SliceLty` root (part (a))

**The fat root value.** A place `p ◁ₗ UniqLty lt κ` is rooted at the value of `p`, today a thin
pointer (`lty_vown`: `v = VPtr l'`, `uniq_nval`: `ptr_valid_range l' (syn_bsize 𝔅)`). For a
slice referent the value is the fat pointer `ptr_value l' (PMLen n)` and the static validity is
`False`. The root becomes metadata-dependent, as V3 did for `&shr`:
- `prfn_pmeta r : ptr_meta`, the metadata of a refinement: for `sliceₛ`, `PMLen (length es)` at
  `inr es` and `syn_pmeta` of the value at a leaf `inl lr`; `PMThin` otherwise.
  `lty_rfn_pmeta`: `prfn_pmeta (lty_rfn lt x ζm q) = syn_pmeta x` (for the slice place types
  whose refinement has the length of the value, `lty_pmok`: leaves and `lty_sshape`, and every
  non-slice place type).
- `lty_vown (UniqLty lt' κ')` at `inr (l', r', ξi)`: `v = ptr_value l' (prfn_pmeta r')`, and
  `uniq_rnval` = `uniq_nval` with the validity `pmeta_valid 𝔅 l' (prfn_pmeta r')` (the
  `ty_vvalid` of a value of that metadata: the range of its bytes and, for a slice, the length
  in range). `uniq_nval` (the node of a borrow in memory) keeps the static validity: a slice
  borrow is a place only at the root.
- `pctx_vexpr (PUniq κ K) e = pctx_expr K (shr_root_expr 𝔄' e)` (`Proj 0 e` for a slice), and
  the access result `pctx_vacc_res` gives `v = ptr_value (pctx_vrloc K x) (pctx_vrmeta K x)`
  (`PMThin` but for `PUniq` at a slice). `pctx_vptrs (PUniq K)` has the validity at the size of
  the current value (`syn_vbsize`, as `pctx_ptrs_valid_gen`). `PctxVSized` admits `PUniq` of a
  slice (as `PShr`).
- The closer of the root access (`pctx_vcloser`) takes `prfn_pmeta r' = prfn_pmeta r` (the
  new place has the length of the old; by computation for leaves, `Sized` for the others), and
  `vroot_acc` takes `prfn_pmeta r = syn_pmeta (pctx_get K x)` (`lty_rfn_pmeta`). Below a
  nonempty slice path the metadata does not depend on the hole (`pctx_rfn_pmeta`, by
  `pctx_swf`: a slice hole is never directly below a slice step).

**The fixed length in the compound body.** The body of a borrow is at the metadata
`syn_pmeta x₀` of its witness (V5b). Folding a slice node back into root bytes
(`cpd_contents_eager`) needs the node to have `length x₀` elements, and the bytes of an array
need its alignment (`struct_pad`, also for `n = 0`). Both are recorded in `cpd_own` as the pure
facts `prfn_pmeta r = syn_pmeta x₀` and `thin_ptr_aligned l (ty_align ty)` (true of every sized
compound place: `PMThin`, and the alignment of its bytes). The rebody lemmas (`cpd_rebody`,
`cpd_rebody_ext`, `cpd_rebody_gen`) give them to the opener and keep them, given
`prfn_pmeta r' = prfn_pmeta r` (by `pctx_rfn_pmeta` in `pctx_acc_uniq_cpd`/`vroot_acc_uniq_cpd`).
`cpd_unfold_uniq` gets them from the payload.

**Simple slice roots.** `cpd_contents_eager` (and the `_leaf` form, `ltype_owned_leaf_node`) is
generalized from `lty_simple lt` to `lty_csimple lt := lty_simple lt ∨ lty_esimple lt` (a simple
place, or a slice place of simple elements of one type): for a slice, the elements are unblocked
(`slice_bytes_unblock`), their bytes and the alignment are the root bytes of the slice at
`PMLen (length es) = syn_pmeta x₀` (`rbytes_slice_elems`). The fold equations of the slice
places (`lty_feq`) are recorded by their `Uniq` interpretations as for `AsSliceLty` (V4):
`lty_ufeq` is `lty_feq` for `SliceLty`/`ArrayLty`/`ConcatLty` too. `pctx_usimple K` admits a
slice path (`pctx_esimple K`) directly below the borrow, so the generic accesses
(`pctx_acc_uniq_cpd`, `vroot_acc_uniq_cpd`) and every generic place rule reach an element of a
slice root. `cpd_unfold_uniq`/`cpd_fold_uniq` take conversions of the root bytes (`rbytes`,
equal to `cbytes` for a sized type) instead of `cbytes`.

**Value and place.** (`typing/slice_uniq_place.v`, new)
- `type_uniq_slice_to_vplace_instr`: `+[p ◁ᵥ &uniq{κ} (slice_ty ty)]`, `Skip`,
  `+[p ◁ₗ{κ} SliceLty ty]`, model `(a, [])` (`Sized 𝔄`, `κ` alive: the body is switched to the
  slice node, `cpd_unfold_uniq`).
- `type_vplace_slice_to_uniq_instr`: the converse (`cpd_fold_uniq`, one step for its credit).

### 10.2 Root rules at a `SliceLty` root (part (b))

At `p ◁ₗ{κ} pctx_plug Ks X` (`Ks` concatenation steps) the rules 2–5 of §8.5 as at the
`AsSliceLty` root of V4 (`type_uniq_slice_split_path_instr`, `…_split_const_…`,
`…_join_path_…`, `…_join_const_…`, `…_subslice_to_array_…`, `…_array_to_subslice_…`), by a
`vplace_conv_gen_uniq_slice` (the node switched at the same refinement, `cpd_rebody`). The
V4 rules stay (the arrays below `&uniq [T; n]`).

### 10.3 Shared views of slice places (part (c))

`lty_view` of `SliceLty`/`ArrayLty`/`ConcatLty`/`AsSliceLty`: the views of the elements, as
for structs (each element at its offset); `lty_vok` holds of them when it holds of their
elements; `lty_share_view` shares them element by element (`share_par`). The validity premise
of `share_view_stmt` becomes value-dependent (`syn_vbsize x`, equal to `lty_size` for a sized
place). Then `vroot_res_uniq_cpd`/`type_giveup_vplace_uniq_instr` reach a slice root (a fat
root of `ResUniqLty` is not needed: the giveup rule forgets the resolved place, so a slice
form of the giveup is proved from the resolution of the body directly if the fat
`ResUniqLty` root is not provided).

### 10.4 `index_mut` from places (part (d))

`&mut s[i]` is: value to place (10.1), split at `i`, split at 1, sub-slice to `ArrayLty 1`
(10.2), `type_borrow_place_instr` at the element (`PUniq κ (PConcatR _ (PConcatL (PElem _
PHole) _ _) _)`); the slice place keeps a `Blocked` element. Afterwards: end the element
borrow and use the slice again (unblock, fold, back to the value), or give the slice up with
the element still borrowed (`tctx_drop_vplace_uniq` for plain elements, the giveup rule of
10.3 in general). No `proph_indep`. `type_slice_borrow_mut_instr` is kept as a derived
convenience rule only if it is a plain composition of these (decided in the outcome).

Tests (`typing/examples/slice_borrow.v`, new): an element borrow of `&mut [&mut i32]`; borrow
element `i`, end it, use the slice again; give up the slice with an element still borrowed.

---

## 11. Structs whose last field is dynamically sized (design, 2026-11-08)

Status: designed 2026-11-08 (branch `dst-struct` from `memory-model` at `50e9666`); decisions
taken the same day (§11.8). The user's request:
"Struct where the last field is a dynamically sized type. Note that pointer metadata is inherited
from the last field. Follow MiniRust for the definition of mty." Example to support: `struct S {
len: usize, data: [i32] }` behind `&S`, `&mut S` and `Box<S>`: read `len`, read and write an
element of `data`, and unsize from `S<[i32; 3]>`. This replaces the S1 deviation, in which an
unsized struct field counts as a `never_mty` field and makes the struct uninhabited. §11.8 lists
the decisions that are open.

### 11.1 What MiniRust does (what we rely on)

There is no local copy of the spec. The following was read on 2026-11-08 from
`github.com/minirust/minirust` (`master`, `spec/lang/types.md`, `spec/lang/well-formed.md`,
`spec/lang/step/expressions.md`). The points marked *(uncertain)* were not checked against the
text.

- **The type.** There is one tuple type, and structs are tuples:
  `Type::Tuple { sized_fields: Fields, sized_head_layout: TupleHeadLayout, unsized_field:
  Option<Type> }`. The comment on `unsized_field` says that the last field (by offset), the
  tail, may have an unsized type, "then its offset is given by rounding the `end` of
  `sized_head_layout` up to the alignment of this type". `TupleHeadLayout { end, align,
  packed_align: Option<Align> }`. For a sized tuple, `end` is the size.
- **Well-formedness.** The head fields must be sized and must not overlap. The unsized field, if
  present, must really be unsized ("sized unsized field type" is an error). The head layout's
  `end` must be at least the end of the last head field, and must be a valid size. A
  `packed_align` is allowed only if there is an unsized field, and the alignment must not exceed
  it. Array elements, slice elements, enum variants and union fields must all be sized.
- **The layout strategy.** `Type::layout` of a tuple with an unsized tail is `LayoutStrategy::Tuple
  { head: sized_head_layout, tail: tail_ty.layout() }`. This is recursive, so a tail can itself
  be a tuple with an unsized tail.
- **Size and alignment from the metadata.** `compute_size_and_align(meta)` on `Tuple { head, tail
  }` computes `(tail_size, tail_align)` from the tail's strategy at the *same* metadata, then calls
  `head.full_size_and_align(tail_size, tail_align)`, which computes:
  - `tail_offset = end.align_to(capped_tail_align)`;
  - `align = capped_tail_align.max(head.align)`;
  - `size = (tail_offset + tail_size).align_to(align)`.

  Here `capped_tail_align` is the tail's alignment capped by `packed_align`.
- **The metadata kind is inherited.** `meta_kind` of a tuple is `None` without an unsized field,
  and `unsized_field.meta_kind()` with one.
- **Field projection.** `PlaceExpr::Field` uses the stored offset and type of a head field (`i <
  sized_fields.len()`), and drops the metadata. For the tail (`i = sized_fields.len()`), it
  computes `tail_align` from the root pointer's metadata, and the offset is
  `sized_head_layout.tail_offset(tail_align)`. The tail pointer keeps the root's metadata ("Unsized
  fields should retain the metadata", `ptr.widen(root.ptr.metadata)`).
- *(uncertain)* A value of an unsized type cannot be loaded or stored as a whole: typed loads and
  stores are only defined at sized types.
- *(uncertain)* Unsizing (`&S<[T; n]>` to `&S<[T]>`) is a rustc coercion. It builds a wide pointer
  from the thin pointer and the length. Rust guarantees that `S<[T; n]>` and `S<[T]>` have the
  same head layout and the same tail offset. I did not check which MiniRust operation builds the
  wide pointer (a cast or a pointer-construction operator). We use `MkTuple [p; #n]`, as for slices
  (D8).

**Not modelled:** `packed_align` (we have no `repr(packed)`), and trait-object tails
(`VTablePointer`). With slice tails only, the tail alignment does not depend on the metadata, so
the tail offset is static.

### 11.2 The syntactic type (decision T1)

- **(a) A new constructor `tstructₛ` (recommended).** It mirrors `unsized_field: Some 𝔗`, and
  `structₛ L 𝔄l` stays as `unsized_field: None`:

  ```coq
  (* lang/minirust.v *)
  Record head_layout := HL { hl_offsets : list nat; hl_end : nat; hl_align : nat }.
  (* prophecy/syn_type.v *)
  | tstructₛ (H: head_layout) (𝔄l: list syn_type) (𝔗: syn_type)
  (* ~~(tstructₛ H 𝔄l 𝔗) = plist ~~𝔄l * ~~𝔗; the proph/indep/abstracted interpretations, vπ, ξl,
     syn_abstract, syn_type_beq and inh_syn_type as for a pair of a struct and its tail *)
  ```

  The model is a pair `(head fields, tail)`. That is what the tail rules use (`x.2` is the slice),
  and `syn_pmeta` inherits the metadata through it (§11.4). Nothing about `structₛ` changes. In
  particular, `syn_mty (structₛ L 𝔄l)` stays convertible to `struct_mty L (syn_mty <$> 𝔄l)` (the
  M2/S1 deviation), and the 130 uses of `structₛ` and the struct place machinery (`StructLty`,
  `PField`, 260 uses) are not touched.
- **(b) Reuse `structₛ L (𝔄l ++ [𝔗])`, with an unsized last component.** For this, `layout_meta`
  would have to become a record whose static projections (`mty`, cells, possible bytes) are always
  computed, plus an optional unsized part. Otherwise deciding the last component breaks the
  convertibility above. It would reuse `struct_ty` and `StructLty`/`PField`, but every struct lemma
  about sizes and padding (`struct_size`, `struct_pad`, `bytes_own_struct`, `pctx_size`) would
  become value-dependent at the last field. The fallback `struct_lay` cannot judge `L` against a
  `never_mty` field, which has the unrepresentable size. **Not recommended.**

**What replaces the never_mty treatment.** With (a), an unsized component of a plain `structₛ`
(or of an enum, or of the head of a `tstructₛ`) keeps the S1 behaviour: it counts as a `never_mty`
field, so the type is uninhabited (vacuous). MiniRust instead rejects such a type as ill-formed. A
dynamically sized struct is always written `tstructₛ`.

### 11.3 Layout: head layouts and `layout_meta`

```coq
(* lang/minirust.v: MiniRust's TupleHeadLayout without packed_align *)
Definition hl_tail_offset (H : head_layout) (ta : nat) : nat := align_up H.(hl_end) ta.
Definition hl_full_align (H : head_layout) (ta : nat) : nat := Nat.max H.(hl_align) ta.
Definition hl_full_size (H : head_layout) (ta tsz : nat) : nat :=
  align_up (hl_tail_offset H ta + tsz) (hl_full_align H ta).
(* The value-dependent tuple: the head fields, and the tail at its offset. *)
Definition hl_mty (H : head_layout) (ms : list mty) (mt : mty) : mty :=
  MTuple (zip H.(hl_offsets) ms ++ [(hl_tail_offset H (mty_align mt), mt)])
    (hl_full_size H (mty_align mt) (mty_size mt)) (hl_full_align H (mty_align mt)).
(* Well formed: one offset per field; the fields are disjoint, well formed, aligned, and end
   before [hl_end]; the alignment is a power of two. hl_end need not be a multiple of hl_align
   (struct { a: u32, b: u8, data: [u8] }: end 5, alignment 4, tail at 5). *)
Definition hl_wf (H : head_layout) (ms : list mty) : Prop.     (* decidable *)
(* The repr(C) head (c_offsets, c_end, c_align) is the fallback, as for structs. *)
Definition c_head_layout (ms : list mty) : head_layout := HL (c_offsets 0 ms) (c_end 0 ms) (c_align ms).
Definition head_lay (H : head_layout) (ms : list mty) : head_layout :=
  if decide (hl_wf H ms) then H else c_head_layout ms.
Lemma hl_mty_wf H ms mt : hl_wf H ms → mty_wf mt → mty_wf (hl_mty H ms mt).
```

`hl_full_size` and `hl_full_align` are exactly MiniRust's `full_size_and_align`. `Nat.max` of
powers of two is their `Nat.lcm`, which the existing alignment lemmas use. A fourth variant of
`layout_meta`:

```coq
Inductive layout_meta :=
| LMSized (sm : sized_meta)
| LMSlice (em : sized_meta)
| LMTail (H : head_layout) (hms : list mty) (tm : layout_meta)
    (* a struct with an unsized tail: its effective head layout, head field types, tail meta *)
| LMInvalid.

Fixpoint lm_align (lm : layout_meta) : nat :=        (* static for every unsized meta *)
  match lm with
  | LMSized sm => sm_align sm | LMSlice em => sm_align em
  | LMTail H _ tm => hl_full_align H (lm_align tm) | LMInvalid => 1 end.
Fixpoint lm_vmty (lm : layout_meta) (pm : ptr_meta) : mty :=
  match lm, pm with
  | LMSized sm, _ => sm.(sm_mty)
  | LMSlice em, PMLen n => array_mty em.(sm_mty) n
  | LMTail H hms tm, _ => hl_mty H hms (lm_vmty tm pm)    (* recursive: nested tails *)
  | _, _ => lm_mty lm
  end.
(* lm_mty (LMTail …) = never_mty (lm_align …): there is no static mty, and the static size is
   unrepresentable, so ptr_valid_range_sized keeps holding. Its cells and possible bytes are
   [] / PBAny, as for LMSlice: they are only read for sized types (enum niches, NoCell). *)

Definition tail_meta (H : head_layout) (hms : list mty) (tm : layout_meta) : layout_meta :=
  match tm with
  | LMSlice _ | LMTail _ _ _ => LMTail (head_lay H hms) hms tm
  | _ => LMInvalid           (* MiniRust: "sized unsized field type", ill-formed *)
  end.
(* in syn_meta: *)
| tstructₛ H 𝔄l 𝔗 => tail_meta H ((λ 𝔄, lm_mty (syn_meta 𝔄)) <$> 𝔄l) (syn_meta 𝔗)
```

- `syn_sized (tstructₛ …) = false`. `syn_unsized` (8 uses) becomes "a slice or a `tstructₛ`".
  `syn_sized_slice` gets a `tstructₛ` companion.
- `syn_vmty (x : ~~(tstructₛ H 𝔄l 𝔗)) = hl_mty (head_lay H ms) ms (syn_vmty x.2)` (by §11.4).
  This is MiniRust's `compute_size_and_align` with the tail at its offset. `ty_vsize` and
  `ty_vvalid` are generic and unchanged.
- An element of the tail that has an unsized type gives `LMInvalid` through `slice_meta`, as
  today.

### 11.4 Pointer metadata: inherited from the last field

```coq
Fixpoint syn_kind (𝔄 : syn_type) : meta_kind :=
  match 𝔄 with sliceₛ _ => MKLen | tstructₛ _ _ 𝔗 => syn_kind 𝔗 | _ => MKThin end.
Fixpoint syn_pmeta {𝔄} : ~~𝔄 → ptr_meta :=
  match 𝔄 with
  | sliceₛ _ => λ xs, PMLen (length xs)
  | tstructₛ _ _ 𝔗 => λ x, syn_pmeta x.2      (* MiniRust: Tuple's meta_kind is its tail's *)
  | _ => λ _, PMThin end.
```

Both become fixpoints (38 and 132 uses; the existing statements stay true). A pointer to `S` is
fat, at `fat_mty`, with the length of `data`. `syn_abstract_pmeta`, `syn_kind_sized` and
`syn_pmeta_sized` get a `tstructₛ` case by induction.

### 11.5 Values, bytes, the type

- `syn_val (_ : ~~(tstructₛ …)) = None`, because an unsized type has no MiniRust value (§11.1).
  `syn_fval x = FVTuple <$> (head fvals ++ [syn_fval x.2])`: the representation at the tuple
  `hl_mty`. `syn_nocell (tstructₛ …) = false`, as for a slice.
- **The split lemma.** It is the basis of every rule (and of its `vbytes_frz`/`vbytes_grd`
  forms):

  ```coq
  Lemma vbytes_own_tstruct {𝔄l 𝔗} H (tyl: typel 𝔄l) (tyt: type 𝔗) l x :
    let H' := head_lay H (syn_mty <$> 𝔄l) in
    vbytes_own (tstruct_ty H tyl tyt) l x ⊣⊢
      fields_bytes_own l H'.(hl_offsets) tyl x.1 ∗
      vbytes_own tyt (l +ₗ hl_tail_offset H' (syn_align 𝔗)) x.2 ∗
      tstruct_pad H' 𝔄l (ty_vsize tyt x.2) l.
      (* the padding of the head, between the head and the tail, and after the tail, and the
         alignment; the trailing padding depends on the length *)
  ```

- **The type.**

  ```coq
  Program Definition tstruct_ty {𝔄l 𝔗} (H: head_layout) (tyl: typel 𝔄l) (tyt: type 𝔗)
      : type (tstructₛ H 𝔄l 𝔗)
  ```

  Its predicates are those of the fields (`fields_ty tyl`) at `x.1`, separated from those of
  `tyt` at `x.2`. Its instances (`Send`, `Sync`, `SendUpd`, `ResOwn`, `resolve`) are the product
  ones. It is not `Copy`.
- **The sized instance and the unsizing layout.** `S<[T; n]>` is the sized struct whose last field
  is at the tail offset. Its layout is derived from the head layout:

  ```coq
  Definition tail_sized_layout (H : head_layout) (mt : mty) : struct_layout :=
    SL (H.(hl_offsets) ++ [hl_tail_offset H (mty_align mt)])
       (hl_full_size H (mty_align mt) (mty_size mt)) (hl_full_align H (mty_align mt)).
  Notation tstruct_inst H 𝔄l 𝔗' :=   (* S<T'> for a sized T' *)
    (structₛ (tail_sized_layout (head_lay H (syn_mty <$> 𝔄l)) (syn_mty 𝔗')) (𝔄l ++ [𝔗'])).
  Lemma tail_sized_layout_wf H ms mt : hl_wf H ms → mty_wf mt →
    sl_wf (tail_sized_layout H mt) (ms ++ [mt]).    (* so struct_lay keeps it *)
  Lemma sl_mty_tail H ms mt : sl_mty (tail_sized_layout H mt) (ms ++ [mt]) = hl_mty H ms mt.
  Lemma vbytes_own_tstruct_array … :
    vbytes_own (tstruct_ty H tyl (slice_ty ty)) l (psepl xs, array_to_list (psepr_last xs)) ⊣⊢
    bytes_own (struct_ty _ (tyl h++ array_ty n ty +:: hnil)) l xs.
  ```

  The array and the slice have the same alignment (the element's), so the tail offset is the same.
  `sl_mty_tail` makes the two `mty`s *equal*, so this lemma is a rewrite plus the
  model conversion.

### 11.6 Places and access (decision T2)

Today a slice is reached by value rules (`&shr`: `type_slice_borrow_instr`; `Box`:
`type_slice_load_own_copy_instr`; `&uniq`: the place route of §10) and by slice places
(`SliceLty` …) below fat `&shr` roots (V3) and fat `&uniq` roots (§10). There is no fat `Box`
root: `POwn` requires `PctxSized`.

- **(a) Value-level rules (recommended for this request).** File `typing/tstruct.v`:
  - **Projections through `&shr`** (the borrow is kept: `&shr` is `Copy`):
    - `type_tstruct_field_shr_instr i`: `Proj 0 p +ₗ #offset_i` gives `&shr{κ} ty_i` at the
      address of field `i`.
    - `type_tstruct_tail_shr_instr`: `MkTuple [Proj 0 p +ₗ #toffset; Proj 1 p]` gives `&shr{κ}
      tyt` at `(l +ₗ toffset, x.2)`. The tail pointer *keeps the metadata* (`Proj 1 p`), as in
      MiniRust's `widen`.

    Then the existing rules apply: the `&shr` copy load for `len`, and `type_slice_borrow_instr`
    and `type_slice_len_instr` for `data`.
  - **`Box<S>`** (an owned box cannot be split into field boxes; S5 has the same restriction):
    - `type_tstruct_load_own_copy_field_instr i`: a `Copy` read of a head field.
    - `type_tstruct_load_own_copy_elem_instr`: a `Copy` read of `data[q]` at `Proj 0 p +ₗ #toffset
      +ₗ q * #sz`, with the precondition `∃ x, xs !! i = Some x`.
    - `type_tstruct_store_own_elem_instr`: write `data[q]`. The old element is resolved (`resolve
      E L ty Φ`, as in `type_delete_own_slice_instr`), and the model becomes `(x.1, <[i := v]>
      x.2)`.
    - The length is `Proj 1 p` (`type_slice_len_own_instr`, generalized to any `MKLen`
      pointee).
  - **`&uniq S`:**
    - `type_tstruct_field_uniq_copy_instr i`: a `Copy` read of a head field. The borrow is kept
      (`uniq_body_acc`, closed at the same value).
    - `type_tstruct_tail_uniq_instr`: `MkTuple [Proj 0 p +ₗ #toffset; Proj 1 p]` gives `&uniq{κ}
      tyt`. It consumes the borrow of `S`, whose prophecy resolves to `(current head, final
      tail)`: `uniq_body_transform_gen` with `fp b := (vπ (cur a).1 π, b)`, which is injective.

    Then the existing rules apply: the place route of §10 (`type_uniq_slice_to_vplace_instr`, the splits, `type_borrow_place_instr`) and the write through `&uniq
    i32`.
  - **Unsizing** from `tstruct_inst H 𝔄l (arrayₛ n 𝔅)`: `type_unsize_tstruct_{shr,own,uniq}_instr`
    use `MkTuple [p; #n]`, as the three slice unsizing rules do, with `vbytes_own_tstruct_array`.
    The `&uniq` rule uses `uniq_body_transform_dep` with `parray_set` at the last field.

  Limitations: after `type_tstruct_tail_uniq_instr` the head is no longer reachable through that
  borrow (as `index_mut` consumes the slice borrow in V5b). There is no write to a head field
  through `&uniq`. These rules are about 1500 lines.
- **(b) Places.** New place types: `TStructLty H lts lt` (the head field places and a tail place,
  e.g. `SliceLty`), the steps `PTField` (into a head field) and `PTTail` (into the tail), and
  `prfn_struct (tstructₛ …)`. The refinement's metadata is that of its tail (`prfn_pmeta`). Fat
  roots are needed:
  - `&shr`: generalize the V3 slice root to every `MKLen` referent;
  - `&uniq`: generalize the §10.1 `SliceLty` root to a `TStructLty` root whose tail is a slice
    place;
  - `Box`: a fat `POwn` root, which is new for `Box<[T]>` too.

  Then every generic place rule (read, write, borrow, share, resolve) reaches `len` and `data[i]`,
  with reborrows and sibling access. By the V1–§10 experience this is 3000–5000 lines. It fits
  "follow MiniRust" better (MiniRust's `Field` projection is a place operation), but it is a much
  larger project.

**Recommendation:** (a) now (stages T1–T4), and (b) as a follow-up if the place form is wanted.
The value rules stay valid as derived conveniences.

### 11.7 Staged plan (with T2 (a))

| Stage | Content |
|---|---|
| **T1** layout and type | `head_layout`, `hl_*`, `c_head_layout`, `head_lay`, `hl_mty_wf`, `tail_sized_layout(_wf)`, `sl_mty_tail` (`minirust.v`); `tstructₛ` with all interpretations, `LMTail`, `lm_align`, recursive `lm_vmty`, `tail_meta`, `syn_kind`/`syn_pmeta` as fixpoints, `syn_unsized` and its 8 users, `syn_vmty_tstruct`, `syn_mty_wf`/`syn_val_wf`/`syn_fval` cases (`syn_type.v`, `bytes_layout.v`); `tstruct_ty` and instances, `vbytes_own_tstruct` (and `_frz`/`_grd`), `vbytes_own_tstruct_array` (`typing/tstruct.v`, new). Behaviour unchanged. |
| **T2** `&S` | unsizing, `field_shr`, `tail_shr`; example `typing/examples/tstruct.v`: `fn f(s: &S) -> (usize, i32) { (s.len, s.data[1]) }`, and its call on `&S<[i32; 3]>` after unsizing. |
| **T3** `Box<S>` | unsizing, length, the two copy loads, the element store; example: unsize `Box<S<[i32; 3]>>`, read `len`, `data[i] = v`, read `data[i]`. |
| **T4** `&mut S` | unsizing (`uniq_body_transform_dep`), the field copy read, the tail reborrow; example: `s.data[i] = s.len as i32` (read `len`, take `data`, `borrow_mut(i)`, write), with the prophecy of `s`. |

### 11.8 Decisions for the user

**Taken by the user on 2026-11-08:** T1 (a) (`tstructₛ H 𝔄l 𝔗`); T2 (a) (value-level rules now,
places later); T3 (a) (nesting free in the layout, unsizing one level deep); T4: no `delete` of a
`Box<S>` for now (no `DivOp` either); T5 accepted (no packed heads, no `dyn` tails). Correction:
`type_slice_borrow_mut_instr` was deleted by §10 (step 3); element access below `&mut S` goes
through the tail reborrow, which gives a `&uniq [T]` *value*, and then the place route of
`examples/slice_borrow.v` (`type_uniq_slice_to_vplace_instr`, split/unfold,
`type_borrow_place_instr`).

| # | Decision | Options | Recommendation |
|---|---|---|---|
| T1 | Syntactic representation | (a) new `tstructₛ H 𝔄l 𝔗` (MiniRust's `unsized_field: Some`), model `plist 𝔄l * ~~𝔗`; (b) `structₛ L (𝔄l ++ [𝔗])` with `layout_meta` as a record of static projections plus an unsized part | **(a)**: no churn in `structₛ`/`StructLty`/`PField`, convertibility kept |
| T2 | How fields are reached | (a) value rules (projections through `&shr`, copy reads and element stores in a `Box`, copy reads and a consuming tail reborrow through `&uniq`); (b) places (`TStructLty`, `PTField`/`PTTail`, fat roots for `&shr`, `&uniq` and a new fat `Box` root) | **(a)** now (~1500 lines), (b) later if wanted (~3000–5000) |
| T3 | Nested DST tails (`struct T { a: u8, s: S }`) | (a) in the layout (`LMTail` is recursive, `syn_pmeta` inherits through any depth), and the projection rules work at any depth (the tail of a tail is again `MkTuple [Proj 0 p +ₗ #o; Proj 1 p]`), but unsizing only at depth 1; (b) also a recursive unsizing relation (`unsize_tail 𝔗' 𝔗`: array to slice, or `tstruct_inst` to `tstructₛ`, at the tail); (c) forbid nesting (`tail_meta` accepts only `LMSlice`) | **(a)**: nesting costs nothing in the layout; nested unsizing when a use appears |
| T4 | Freeing a `Box<S>` | (a) not now (no `delete` rule: the size `align_up (toffset + n * sz) al` needs a division, which the language lacks); (b) add `DivOp`/`RemOp` (MiniRust's `IntBinOp::Div/Rem`) and a `delete` rule that computes the size; (c) a `delete` rule only when `al` divides `toffset` and `sz` (the size is then `toffset + n * sz`) | **(a)**; (b) with the integer-division follow-up. `S` itself (`usize` head, `i32` elements) is not covered by (c) |
| T5 | Packed heads and trait-object tails | not modelled (no `repr(packed)`, no `dyn`) | accept |

---

## 12. `Box<[T]>` as a place (design, 2026-11-09)

Status: queue item 2 of 2026-11-08 (branch `box-slice-place` from `memory-model` at `db62882`).
Until now a slice box had no place: `type_slice_own_as_array` views `Box<[T]>` as
`Box<[T; n]>` for a universally quantified `n` (slice follow-ups, item 3). The step-1 note
said that an owned root at a fat pointer needs "the fat-root treatment of V3 for `POwn`, and an
owned slice leaf with value-dependent bytes, as V5a did for `&uniq` roots only". The first
half is what slice step 3, part 1 did for `UniqLty`; the second half is only needed for the
*whole* slice (§12.3).

### 12.1 A fat root owned pointer

The root of `p ◁ₗown{n} lt` (`oplace_own`, and `vroot_own (OwnPtrLty n lt)`, the form in
which the generic accesses open it) records, for a pointee at `l` of value `x`
(`oroot_ok`, `oroot_fr`, `pctx_acc.v`):

```coq
⌜v = MLitV (ptr_value l (syn_pmeta x))⌝ ∗          (* thin for a sized pointee, fat for a slice *)
⌜oroot_ok l x⌝ ∗                                   (* ptr_valid_range l (syn_vbsize x) ∧
                                                      (syn_sized 𝔄 ∨ pm_valid (syn_pmeta x) ∧
                                                       thin_ptr_aligned l (syn_align 𝔄)) *)
oroot_fr n x l                                     (* freeable_sz (oroot_blk n x) (syn_vbsize x) l,
                                                      oroot_blk n x := if syn_sized 𝔄 then n
                                                                       else syn_vbsize x *)
```

These are the facts of `own_ty n ty` at the same value (`oroot_ok_slice`, `oroot_fr_slice`):
the block of a slice box is the size of the slice (D9). For a sized pointee they are the old
facts (`oroot_ok_sized`, `oroot_fr_sized`, `oroot_val_sized`: a thin pointer,
`ptr_valid_range l (syn_bsize 𝔄)`, `freeable_sz n (syn_bsize 𝔄) l`). The alignment is
recorded for a slice because its bytes are those of its elements: an empty slice has none.
`oplace_own` states the facts at the value `x₀` of the place, `vroot_own` at the witness of
the refinement; they agree because the refinement of an owned place has the metadata of its
value (`ltype_own_rfn_pmeta`: a split slice whose part is a leaf is `False` at a structured
refinement). So a change of the hole that keeps the value keeps the root facts unchanged, and a
write keeps them because a nonempty context keeps the metadata (`pctx_set_pmeta`).

As for `PUniq` (§10.1): `pctx_vexpr (POwn n K) e = pctx_expr K (shr_root_expr 𝔄 e)`
(`Proj 0 e` for a slice), `pctx_vrmeta (POwn n K) x = syn_pmeta x.2`, `pctx_vptrs (POwn n K)`
has the validity at `syn_vbsize x.2`, and `PctxVSized (POwn n K)` needs only `PctxSized K`. Nested
owned pointers (`own_node`, a pointer cell in memory) stay thin: a box of a slice inside a
place (a field) is not a place (it would need a fat pointer node, `ptr_cell` of two words).
*Superseded by item 4 (`rule-simplification.md`, "Outcome: fat box nodes"): every box node is
fat; its conversions below unique borrows are G-b of `nested-box-slice-places.md`.*

### 12.2 Rules (`typing/slice_own_place.v`)

- `tctx_own_slice_to_oplace` / `tctx_oplace_slice_to_own` (`Sized 𝔄`): `p ◁ᵥ own_ty n (slice_ty
  ty)` ⇄ `p ◁ₗown{n} SliceLty ty`, models `(a, [])` and `x.1`.
- At the root, at the hole of a context `Ks` of parts of split slices (`pctx_concats Ks`): the
  rules 2–5 of §8.5 as in V2 (`tctx_oslice_split_path`, `…_split_const`, `…_join_path`,
  `…_join_const`, `…_subslice_to_array`, `…_array_to_subslice`), as `tctx_incl` (no step), by
  `tctx_oplace_change_hole_gen` at `K = PHole`. (Later merged into the general
  `tctx_oplace_*` rules, see "Outcome: owned indexing at any hole".)
- An element at a runtime index is the hole of `oslice_elem_ctx n ty w vi` (`POwn n (PConcatR
  _ (PConcatL (PElem w PHole) _ _) (VariableLength vi))`), at `slice_elem p vi sz`
  (`oslice_elem_ctx_vexpr`); the generic read, write, move, borrow and share rules and the
  unblocking rules apply there (the share rule and the copying `memcpy` take weaker classes,
  see the outcome).
- Freeing: fold back (`tctx_oplace_slice_to_own`) and `type_delete_own_slice_instr`.

### 12.3 Decision B1: the whole slice (`&b[..]`, `&mut b[..]`)

The generic share and borrow rules act on a *leaf* `OfTy ty` at the hole, with the bytes of
the leaf at its static type (`cbytes`). The whole slice at the root of the box is a slice
place (`SliceLty ty`), not a leaf, and a leaf `OfTy (slice_ty ty)` in `Owned` mode is
uninhabited (no static bytes for an unsized type, `bytes_own_unsized`). A struct place is
shared whole by folding it into a leaf first; a slice place cannot be folded into a leaf.
So `&b[..]` and `&mut b[..]` (and `&mut *b`) are not reached by the generic rules from the
slice place. (They are reached today through the array view: `type_slice_own_as_array`, the
array place, `type_share_place_instr`/`type_borrow_place_instr` and the unsizing of the
reference with the runtime length, as in `box_len_ref_type`.)

| Option | What | Cost |
|---|---|---|
| (a) | Keep the array view for whole-slice reborrows; the slice place is for elements. | none |
| (b) | Value-dependent leaves at the root of an owned place (as V5a for the root of a unique borrow): at the root only, a leaf `OfTy ty`/`Blocked ty α`/`ShrBlocked ty α` holds the root bytes `rbytes` (`vbytes_own`), equal to `cbytes` for a sized type; `OfTy (slice_ty ty)` ⇄ `SliceLty ty` at the root (`rbytes_slice_elems`); the share and borrow rules (and their unblock rules) extended to an unsized leaf directly below a root owned pointer, giving `&shr{α} [T]` (`vbytes_shr`) and `&uniq{α} [T]` (the V5b body). | large: a root-leaf case in every generic lemma that opens the root at `K = PHole` (`vroot_acc_own`, the place rules of `place_own.v`/`place_res*.v`/`place_resolve.v`), and the value-dependent share/borrow proofs |
| (c) | Dedicated rules at the slice root: `p ◁ₗown{n} SliceLty ty` shared (borrowed) whole at `α`, leaving a root state "lent at `α`" whose inheritance gives back the elements, with its unblocking rule. | medium: the blocked root states of (b) only, two rules and two unblock rules |

**Recommendation: (b)**, staged after this item: it is the generic route (the slice place is
folded into a leaf at the root as a struct place is folded), it gives `&b[..]`, `&mut b[..]` and
`&mut *b` through the generic rules, and it is the owned counterpart of V5a. (c) is a
special case of it; (a) costs nothing and is the current state. Not implemented: the user
decides.

---

## 13. Unifying structs and DST-tail structs (design, 2026-11-09)

Status: design only (queue item 5 of 2026-11-08, on `memory-model` at `cc75be0`). The user's
request: "Update tstruct to have all the same features as a struct. There should be place types
for accessing head fields and the tail. Consolidate struct_ty and tstruct_ty into a single type."
This revisits T1 (a) (a separate `tstructₛ`) and takes up the deferred T2 (b) (places). §13.9
lists the decisions (U1–U9). Facts from the user that this design respects: slices always have
`Sized` elements; the number of `Skip`/program steps does not matter; type-changing writes below
slice steps are not needed; standard axioms are fine; superseded code is deleted eagerly; existing
rules keep their statements where possible.

### 13.1 What T1 (a) bought, and why it can be kept without a separate constructor

T1 (a) was chosen for three reasons: (1) `syn_mty (structₛ L 𝔄l)` stays *convertible* to
`struct_mty L (syn_mty <$> 𝔄l)`; (2) the struct lemmas about sizes and padding (`struct_size`,
`struct_pad`, `bytes_own_struct`, `pctx_size`) stay static; (3) the 130 uses of `structₛ` and the
260 uses of `StructLty`/`PField` stay unchanged. T1 (b) (`structₛ L (𝔄l ++ [𝔗])` with an unsized
last component, decided from the *types*) lost all three. The losses came from deciding
"is the last field the unsized tail?" by looking at the component types. If that choice is made
by a **syntactic flag**, a literal `false` reduces by `iota`. Then all three are kept for every
sized struct, i.e. every existing use. Only code that is generic in the flag sees the tail. This
is what MiniRust does too: `unsized_field: Option<Type>` is a syntactic part of `Type::Tuple`, not
a property of the field types.

Today's counts (`src/lambda_verus`, whole words): `structₛ` 124 uses in 34 files, `struct_ty`
115/38, `StructLty` 105/24, `PField` 147/24, `struct_offset` 100/26, `struct_size` 40/10,
`struct_pad` 41/10, `SL [` literals 5; `tstructₛ` 58/7, `tstruct_ty` 62/4, `tstruct_instₛ` 24/4,
`head_layout`/`HL`/`c_head_layout` 46. The pattern-match arms on the constructors number 18
(`structₛ`), 24 (`StructLty`) and 56 (`PField`). The `tstruct` files are `tstruct_ty.v` (605
lines), `tstruct.v` (376), `tstruct_uniq.v` (329), `examples/tstruct.v` (189) and
`examples/tstruct_uniq.v` (139).

### 13.2 The unified syntactic type (U1, U2, U3)

**Constructor (U1 (a)).** One constructor with a flag. When the flag is set, the *last* field is
MiniRust's `unsized_field`:

```coq
(* prophecy/syn_type.v *)
| gstructₛ (L: struct_layout) (u: bool) (𝔄l: list syn_type)
(* MiniRust: Tuple { sized_fields := (offsets of L) zipped with (if u then removelast 𝔄l else 𝔄l),
                     sized_head_layout := L,  unsized_field := if u then last 𝔄l else None } *)
Notation structₛ L 𝔄l := (gstructₛ L false 𝔄l).    (* every existing use, unchanged *)
Notation tstructₛ L 𝔄l := (gstructₛ L true 𝔄l).    (* replaces the old tstructₛ H 𝔄l 𝔗 *)
```

**The model does not depend on the flag.** `~~(gstructₛ L u 𝔄l) = plist ~~𝔄l`, and the tail is
the last component. So `indep/proph_interp`, `abstracted_syn_type`, `vπ`, `ξl`, `syn_abstract`
and `inh_syn_type` are the struct cases of today, with one more binder (`syn_type_beq` also
compares `u`). Three more value functions are uniform too, because an unsized last component
makes them come out right without a case split:
- `syn_val`: `VTuple <$> mapM …`. An unsized tail has `syn_val = None`, so the struct has none
  either (MiniRust: unsized types have no values).
- `syn_fval`: the `FVTuple` of the fields. This is the old `tstructₛ` formula, `head ++ [tail]`.
- `syn_nocell`: `forallb`. A slice is not `nocell`, so a struct with a slice tail is not either.

Only the layout functions look at `u`:

```coq
syn_kind (gstructₛ L u 𝔄l)  := if u then default MKThin (last (syn_kind <$> 𝔄l)) else MKThin
syn_pmeta (x: ~~(gstructₛ L u 𝔄l))
  := if u then default PMThin (last (plist_to_list (pmap (λ _ x0, syn_pmeta x0) x))) else PMThin
syn_meta (gstructₛ L u 𝔄l)
  := if u then gtail_meta L (lm_mty <$> removelast ms) (default LMInvalid (last ms))
     else struct_meta L … (as today)          where ms := syn_meta <$> 𝔄l
syn_vbsize (x: ~~(gstructₛ L u 𝔄l)) := if u then mty_size (syn_vmty x) else struct_size L 𝔄l
```

For the literal `false` each of these reduces to today's term. `syn_mty_struct`, `struct_meta`,
`syn_bsize_struct` and the M2/S1 convertibility are kept (`Proof. done.` stays). `gtail_meta`
is the old `tail_meta` plus one case for U3:

```coq
Definition gtail_meta (L: struct_layout) (hms: list mty) (tm: layout_meta) : layout_meta :=
  let H := struct_hlay L hms in                 (* the old head_lay: L if hl-well-formed, else repr(C) *)
  match tm with
  | LMSized sm => struct_meta (tail_sized_layout H sm.(sm_mty)) (hms ++ [sm.(sm_mty)]) …   (* U3 (a) *)
  | _          => LMTail H hms tm               (* a slice tail, a nested DST tail, or LMInvalid *)
  end.
```

**Layout record (U2 (a)).** `head_layout` is merged into `struct_layout`. For `u = true`, `SL
offsets end align` *is* MiniRust's `TupleHeadLayout { end, align }`: `sl_offsets` holds the head
offsets only, and `sl_size` is the head's `end`. For `u = false` it is read as today, and
MiniRust's `head_size_and_align` (`end.align_to(align)`) is `sl_size` for a well-formed layout.
`HL`, `hl_offsets/hl_end/hl_align`, `head_lay` and `c_head_layout` become `SL`, `sl_*`,
`struct_hlay` and `c_hlayout`; `hl_wf` becomes `sl_hwf` (46 uses, all in the `tstruct` files,
`minirust.v` and `syn_type.v`). `hl_tail_offset`, `hl_full_align` and `tail_sized_layout` keep their
definitions. `LMTail` keeps its fields, with the head stored as a `struct_layout`.

**A sized last field with `u = true` (U3 (a)).** This is Rust's layout of a `?Sized` generic
struct at a sized instance: `S<[T; n]>` is `tstructₛ L (𝔄l ++ [arrayₛ n 𝔅])`, which has the
same `L` as `S<[T]>`. Its metadata is the sized `struct_meta` at `tail_sized_layout`, so it is
the *same MiniRust type* as the old `tstruct_instₛ H 𝔄l (arrayₛ n 𝔅)`. This is not a semantic
deviation: MiniRust has no generics, and the program's `Tuple` is the sized tuple with these
offsets. MiniRust rejects `unsized_field: Some(sized)` only syntactically. What we gain:
`tstruct_instₛ`, `tstruct_inst_lay`, `tstruct_of_inst`/`tstruct_to_inst`, `tstruct_set_inst(π)`
and their 14 lemmas go away. Unsizing then changes only the type of the last field, and the
value is the same `plist` up to `array_to_list` at the last component (§13.6).

**Derived facts.** All of these are proved by `destruct u`, and the `false` case is the existing
lemma:
- `syn_sized (tstructₛ L 𝔄l)` is `syn_sized` of the last field. `syn_unsized` keeps its three
  shapes (with `∃ L 𝔄l, 𝔄 = tstructₛ L 𝔄l`).
- `syn_vmty_tstruct` becomes `syn_vmty x = sl_mty (tail_sized_layout (struct_hlay L hms)
  (syn_vmty (plast x))) (hms ++ [syn_vmty (plast x)])`, where `plast` is the last component of
  a `plist`.
- `syn_kind_pmeta`, `syn_abstract_pmeta`, `syn_fval_pmeta`, `syn_kind_sized` and
  `syn_pmeta_sized` get a `u = true` case through the last component.
- An unsized component that is not the tail (in a `u = false` struct, in a head, or in an enum
  payload) keeps the S1 `never_mty` treatment.

**Offsets and padding.** These are the only struct lemmas that change:

```coq
Definition struct_offsets (L: struct_layout) (u: bool) (𝔄l: syn_typel) : list nat :=
  if u then let H := struct_hlay L (syn_mty <$> removelast 𝔄l) in
            H.(sl_offsets) ++ [hl_tail_offset H (syn_align (default unitₛ (last 𝔄l)))]
  else (struct_lay L (syn_mty <$> 𝔄l)).(sl_offsets).
(* static: the alignment of a tail is static (lm_align); MiniRust computes it from the metadata
   (compute_align), which only matters for dyn tails (T5). *)
Definition struct_vpad (L: struct_layout) (u: bool) (𝔄l: syn_typel) (pm: ptr_meta) (l: thin_ptr) :=
  if u then pad_own l (zip (struct_offsets L true 𝔄l) (vmtys pm)) (vsize pm) ∗ ⌜thin_ptr_aligned l (…)⌝
  else struct_pad L 𝔄l l.
```

Here `vmtys pm` is the list of field `mty`s with the tail's `mty` taken at `pm`. The trailing
padding depends on the tail's length, so it depends on `pm`; the head padding and the padding
before the tail are static. `struct_offset L j` keeps its notation for `u = false`. The general
form is `struct_goffset L u 𝔄l j`.

### 13.3 The unified semantic type

```coq
Program Definition struct_of {𝔄l} (L: struct_layout) (u: bool) (ty: type (Π! 𝔄l))
  : type (gstructₛ L u 𝔄l)          (* today's body: ty_meta := syn_meta _ does the layout *)
Definition gstruct_ty {𝔄l} L u (tyl: typel 𝔄l) := struct_of L u (fields_ty tyl).
Notation struct_ty L tyl := (gstruct_ty L false tyl).
Notation tstruct_ty L tyl := (gstruct_ty L true tyl).   (* old tstruct_ty H tyl tyt = tstruct_ty L (tyl h++ +[tyt]) *)
```

Today `tstruct_of` and `struct_of` have the same obligations and the same proofs (the ghost
parts are those of the fields). So `tstruct_of` is deleted, and `struct_of` takes `u` without
any change to its proofs. `Send`, `Sync`, `SendUpd`, `ResOwn`, `resolve`, `Copy` and subtyping
(`struct_subtype`, `struct_relayₛ`) are stated at a general `u` where their proofs do not look at
the bytes, and the sized ones stay as they are. `Copy` needs `NoCell`, which an unsized tail
fails, so it holds for `tstruct_ty` exactly when the tail is sized (U3 (a)).

The split lemma generalizes `bytes_own_struct_pad` and replaces `vbytes_own_tstruct_split`:

```coq
Lemma vbytes_own_gstruct {𝔄l} L u (tyl: typel 𝔄l) l x :
  vbytes_own (gstruct_ty L u tyl) l x ⊣⊢
    fields_vbytes_own l (struct_offsets L u 𝔄l) tyl x ∗ struct_vpad L u 𝔄l (syn_pmeta x) l.
(* fields_vbytes_own: vbytes_own of each field at its offset; for a sized field it is bytes_own
   (vbytes_own_sized). u = false: bytes_own_struct_pad. And the vbytes_frz / vbytes_grd forms. *)
```

### 13.4 Place types (`GStructLty`, `GPField`)

**Syntax.** The flag is threaded through. The tail field is an ordinary field: the last one.

```coq
| GStructLty {𝔄l} (L: struct_layout) (u: bool) (lts: hlist lty 𝔄l) : lty (gstructₛ L u 𝔄l)
| GPField {𝔅 𝔄lb 𝔄 𝔄la} (L: struct_layout) (u: bool) (lb: hlist lty 𝔄lb) (K: pctx 𝔅 𝔄)
    (la: hlist lty 𝔄la) : pctx 𝔅 (gstructₛ L u (𝔄lb ++ 𝔄 :: 𝔄la))
Notation StructLty L lts := (GStructLty L false lts).
Notation PField L lb K la := (GPField L false lb K la).
```

So `PField` is used for all fields, the tail included: the tail step is `GPField L true lb K
+[]`. There is no `TStructLty` and no `PTField`/`PTTail`, unlike §11.6 (b). The 98 match arms
move to the general constructors; most of them only gain the binder `u`. All statements that
mention `StructLty L …`/`PField L …` are unchanged and keep meaning `u = false`. The generic
lemmas that must reach a tail are restated at `u` (see the stages for estimates).

**Interpretation.**
- `lty_rfn`, `lty_core`, `lty_pat`, `lty_lfts`, `lty_nblk`, `lty_nrc`, `lty_blk_all` and
  `lty_blk_plain` do not depend on `u`.
- `lty_fold (GStructLty L u lts) = gstruct_ty L u (hmap lty_fold lts)`.
- `struct_node L u` puts the fields at `struct_offsets L u` and the padding at `struct_vpad L u 𝔄l
  (prfn_pmeta (plast rs))`. The metadata comes from the refinement of the tail, which `lty_pmok`
  ties to the value: `lty_pmok (GStructLty L true lts)` is `lty_pmok` of the last place.
- In `Uniq` mode the node is `cpd_own κ ξi (tstruct_ty L (hmap lty_fold lts))`. `cpd_gbody`
  already takes the `pm` of the body, and `cpd_meta` already records `prfn_pmeta r = syn_pmeta
  x₀` and the alignment. This is exactly what a `tstruct` node needs, as for `SliceLty` in §10.1.

**Fat positions.** A *fat position* is the root pointee or the tail of a fat position. The
positions whose type may be unsized are exactly these. Everything that §10.1 and §12.1 do for a
slice root (`pctx_vexpr … (shr_root_expr 𝔄 e)`, `pctx_vrmeta`, `pctx_vptrs` at `syn_vbsize`,
`oroot_ok`/`oroot_fr`, `uniq_rnval`) is already stated through `syn_kind`/`syn_pmeta`/
`syn_vbsize`, so it covers a `tstructₛ` root without change. What changes:
- `pctx_sized (GPField L u lb K la)` accepts an unsized hole field when it is the tail (`u ∧ la =
  +[]`). So `PctxVSized (POwn n K)` (and `PUniq`/`PShr`), `PctxOSized` and `pctx_osub` admit a
  tail path below the root, and a slice path below it. The in-memory pointer nodes stay thin
  (§12 deviation 2): a `Box<S>` *inside* a place is not a place (U8).
- `pctx_rfn_pmeta` ("below a nonempty context the metadata does not depend on the hole")
  becomes: below a context that is not a *tail path* (a `pctx_tpath K`, i.e. `PHole` or
  `GPField _ true _ K +[]` with `pctx_tpath K`). On a tail path the root's metadata is the
  hole's, as at `PHole` today. So `pctx_set_pmeta`, the closer premise `prfn_pmeta r' =
  prfn_pmeta r` and `solve_pmeta` extend unchanged.
- **Head fields** are sized, at static offsets: `pctx_expr (GPField …) e = e +ₗ #(struct_goffset
  …)`, below `Proj 0 p` for a fat root. This is MiniRust's `Field` with `widen(None)`.
- **The tail** is at its static offset. When a *pointer to the whole tail* is produced (a share
  or a borrow of the tail, §13.5), the program is `MkTuple [pctx_vexpr K p; Proj 1 p]`: it keeps
  the root's metadata, as MiniRust's `widen(root.ptr.metadata)` does and as `tstruct_tail` does
  today. Elements of a slice tail are reached by the slice steps of V1–§12 below the tail step:
  `GPField L true lb (PConcatR … (PElem …)) +[]`.
- **Simplicity classes.** For `Uniq` folding and views, the shapes of a `tstruct` fat root
  are recorded. `lty_eroot` (§10, an `lty_esimple` slice place of sized elements) gets a struct
  case, `lty_troot (GStructLty L true lts)`: the head places are `lty_simple`, and the tail is
  `lty_simple ∨ lty_eroot ∨ lty_troot`. `pctx_usimple` admits a tail path, and below it a
  `pctx_esimple` slice path. The sibling condition `ltys_simple la` of a head-field step allows
  the last sibling to be `lty_troot`/`lty_eroot`, and so does `lty_vok`: this lifts the
  `lty_nslice`-in-struct-fields restriction of §10.3 deviation 2, for the tail only.
  `cpd_contents_eager` gets the struct-with-tail case, from `vbytes_own_gstruct` and the
  existing slice case.
- **Shared views** (`place_pshr.v`). `node_view` of a `tstruct` node is either the `shr_view` of
  the whole struct, or the views of the fields with a `node_view` of the tail.
  `vbytes_grd_tstruct_field`/`_tail` (existing) split the guard. `shr_pctx_view` gets the tail
  case of `GPField`.

**What carries over, rule by rule** (all are the existing generic rules, at a hole whose context
has a tail path; none of their statements changes, but some of the class premises they take
become weaker):

| Feature | At a head field | At the tail / below it |
|---|---|---|
| read (copy), `memcpy` | `type_read_place_instr`, `type_memcpy_copy_place_instr` | elements: the same rules below the slice steps |
| write | `type_write_place_instr`; type-changing (`pctx_retype`): only with the same size and alignment, as for `u = false` (the head layout's well-formedness depends only on those, `sl_wf_layouts`) | elements: the plain write; no type-changing write below slice steps (user) and no write of a whole unsized tail (no unsized stores) |
| move / `Moved` | yes (sized) | elements; the whole tail cannot be moved (unsized, `moved_leaf` needs sized) |
| share, borrow | `type_share_place_instr`, `type_borrow_place_instr` | elements: yes. The whole tail (`&s.data`, `&mut s.data`): below `&shr` at once (a view); below `Box`/`&uniq` with U5 (b) (= B1 (b)) |
| partial blocking, siblings | the other fields stay accessible while one is blocked, the tail included | the head stays accessible while the tail or an element is borrowed |
| resolve / giveup / unblock | `type_resolve_place_instr`, `type_giveup_vplace_uniq_instr` (via `uniq_res_cpd` with `lty_troot`), `unblock_tctx_*` | the same; the unblock rules' `Sized 𝔅` premise holds for an element or a head field |
| free (`delete`) | a `Box<S>` place is folded back to the value; there is no `delete` for an unsized struct (T4 (a): no `DivOp`, U9) | — |
| sums | enum payloads are sized: a sized `tstructₛ` (U3 (a)) can be a payload; an unsized one keeps `never_mty` | — |

**Root conversions** (value ⇄ place).
- `&shr`: no new lemma, as in V3 (`tctx_ty_to_vplace`, `tctx_vplace_unfold_shr`,
  `tctx_change_vplace_shr`, with the tail unfolded through `node_view`).
- `Box`: `tctx_own_tstruct_to_oplace`/`tctx_oplace_tstruct_to_own` (as
  `tctx_own_slice_to_oplace`). `own_ty n (tstruct_ty L (tyl h++ +[slice_ty ty]))` ⇄
  `GStructLty L true (hmap OfTy tyl h++ +[SliceLty ty])`.
- `&uniq`: `type_uniq_tstruct_to_vplace_instr`/`type_vplace_tstruct_to_uniq_instr` (as
  `type_uniq_slice_to_vplace_instr`, `cpd_unfold_uniq`/`cpd_fold_uniq` at `rbytes`).

Without U5 (b) these conversions are one rule per *shape*: a slice tail, and a nested tail only
if it is needed (T3 (a)). The reason is that an unsized leaf in `Owned` mode is uninhabited. With
U5 (b) they are stepwise. `struct_ofty_unfold` is generalized to `u` at fat positions, and `OfTy
(slice_ty ty) ⇄ SliceLty ty` at any fat position. Then every shape and nesting comes for free.

### 13.5 Whole-tail reborrows and B1 (U5)

The generic share and borrow rules act on a *leaf* at the hole, with the leaf's static bytes
(`cbytes`). At a fat position an unsized leaf is uninhabited (`bytes_own_unsized`). So `&mut
s.data` from a `Box<S>`/`&mut S` place is blocked by exactly the problem of B1 (§12.3), and so
are `&*b`/`&mut *b` for `b: Box<S>`. B1 (b) proposes value-dependent leaves (`rbytes`, i.e.
`vbytes_own`) *at the root of an owned place*. For this request it is generalized to *every fat
position*, i.e. the root and the tail path. In `ltype_own_cp`, the last child of a `struct_node L
true` and the root are interpreted with a flag `v = true`, so that their leaves (`OfTy`,
`Blocked`, `ShrBlocked`) hold `rbytes`. For sized types `rbytes = cbytes` (`cbytes_sized`), so
nothing else changes. The share and borrow rules (and their unblock rules) get the fat-hole case.
That case produces `&shr{α} T`/`&uniq{α} T` for an unsized `T` at `MkTuple [pctx_vexpr K p; Proj
1 p]` (the V5b body for `&uniq`).

Interaction: choosing B1 (b) and U5 (b) is one piece of work. A tail position is one more case of
a fat position, at almost no extra cost once the root case exists. Conversely, U5 (b) without B1
(b) would do the root case anyway. If B1 is (a) (keep the array view), then whole-tail reborrows
from owned or unique places are absent (U5 (a)), and element access, head fields and `&shr`
whole-tail reborrows are still covered. If B1 is (c) (dedicated rules), the tail needs its own
dedicated pair as well.

A universal change, with `rbytes` for every leaf, would avoid the flag. It is not recommended:
`cbytes` is used by conversion in the generic sized lemmas (`syn_vmty x = syn_mty 𝔄` is a lemma,
not a conversion, for a generic `𝔄`).

### 13.6 Unsizing (U6)

With U3 (a), unsizing changes only the type of the last field, recursively:

```coq
Class Unsize {𝔄 𝔄'} (ty: type 𝔄) (ty': type 𝔄') (n: nat) (f: ~~𝔄 → ~~𝔄') (g: ~~𝔄' → ~~𝔄) := {
  unsize_sized: syn_sized 𝔄;  unsize_pmeta x: syn_pmeta (f x) = PMLen n;
  unsize_bytes l x: vbytes_own ty' l (f x) ⊣⊢ bytes_own ty l x;  (* and _frz, _grd, ghost parts *)
  unsize_back x: g (f x) = x;  (* g: back, a default at other lengths (for &uniq's final value) *) }.
Instance unsize_array n ty : Unsize (array_ty n ty) (slice_ty ty) n array_to_list (list_to_array n).
Instance unsize_tail L tyl ty ty' n f g : Unsize ty ty' n f g →
  Unsize (tstruct_ty L (tyl h++ +[ty])) (tstruct_ty L (tyl h++ +[ty'])) n (plast_map f) (plast_map g).
```

There are three value-level rules: `type_unsize_shr_instr`, `type_unsize_own_instr` and
`type_unsize_uniq_instr`, generalized to `Unsize ty ty' n f g`. Each uses `MkTuple [p; #n]`; the
`&uniq` one uses `uniq_body_transform_dep` with `g`. The existing slice statements are their
`unsize_array` instances, and they keep their names and statements as corollaries (or the
general form takes their names, if the instance is found by search at every use). The `_path`
forms (`type_unsize_shr_path_instr`, `type_unsize_own_path_instr`) are generalized the same way.
`type_unsize_tstruct_{shr,own,uniq}_instr` are deleted. Nested unsizing (T3 (b)) is then free.
The bytes lemma of `unsize_tail` is `vbytes_own_gstruct` at both types plus `sl_mty` equality:
the two layouts have the same offsets, and the tail's `vmty` at `n` is the array's `mty`. This
replaces `vbytes_own_tstruct_inst`.

Place-level unsizing is not proposed (U6 (b)). It would retype the root (`AsSliceLty n ty lt` at
the tail becomes the slice place `lt`), but it must also change the root pointer (`MkTuple`), so
it is a root-moving instruction for a case that has no use.

### 13.7 The tstruct value rules and the §11/T4 deviations

The value-level rules are superseded and deleted (U7 (a)). Their programs are those of the place
route (`tstruct_field p o = Proj 0 p +ₗ #o` is `pctx_vexpr` at a head field of a fat root;
`tstruct_tail` is the fat-hole share/borrow result; `tstruct_elem` is the slice element
address):
- `tstruct.v`: `type_tstruct_field_shr_instr`, `type_tstruct_tail_shr_instr`,
  `type_tstruct_load_own_copy_field_instr`, `type_tstruct_load_own_copy_elem_instr`,
  `type_tstruct_store_own_elem_instr`, `type_unsize_tstruct_{shr,own}_instr`;
- `tstruct_uniq.v`: `type_tstruct_field_uniq_copy_instr`, `type_tstruct_tail_uniq_instr`,
  `type_unsize_tstruct_uniq_instr`, `tstruct_set_inst(π)`, `tstruct_of_instπ`;
- `tstruct_ty.v`: everything but the layout facts and `vbytes_grd_tstruct_field/_tail`, which
  move to `struct.v`/`own.v` as `u`-general lemmas. That is: `tstruct_of`, `tstruct_instₛ`, the
  `_inst` conversions and the `_fv_sub` helpers (unless the share path reuses them).

The examples are ported to the place route, with the same specifications or stronger ones
(`get_type`, `bx_type`, `len_elem_type`), as `second_box_type` was in §12.

The deviations that disappear:
- **T4: head unreachable after the tail reborrow.** The tail is a `Blocked` leaf (U5 (b)) or a
  split slice with a blocked element, and the head fields stay in the place.
- **T4: `proph_indep (Π! 𝔄l)` of the head.** The final value of the borrow of `S` is the
  refinement of the place: the head fields' current values or prophecies, and the tail's
  `PlaceGhost`s. This is the same reason `type_slice_borrow_mut_instr` lost its `proph_indep` in
  §10.
- **T1–T3: `Copy` fields and elements, and the store's time step.** The generic read, move and
  write rules apply. A write resolves or drops the old value as usual.
- **T1–T3: "no length rule for `Box<S>`/`&S`".** The length of the tail is `Proj 1 p` at the
  root (`type_slice_len_*` generalized to any `MKLen` pointee, when it is needed).
- **§11.2: "a dynamically sized struct is always written `tstructₛ`"** stays true, as the
  notation for `u = true`.

What remains:
- no `delete` of a `Box<S>` (T4 (a)), since that needs `DivOp`;
- nested owned pointers to unsized types are not places (§12 deviation 2);
- below a unique borrow, the tail path and slice steps are reached only directly below the
  borrow (`pctx_usimple`, as for slices: owned-indexing deviation 1).

### 13.8 Staged plan

| Stage | Content | Size (lines changed, estimate) |
|---|---|---|
| **G1** syntax and type | `gstructₛ` and the notations; `head_layout` merged into `struct_layout` (U2); `syn_meta`/`syn_kind`/`syn_pmeta`/`syn_vbsize` with `if u`; `gtail_meta` with the U3 case; the derived facts by `destruct u`; `struct_of L u`, `gstruct_ty`, the notations; `vbytes_own_gstruct` and the `frz`/`grd` forms; `struct_offsets L u`, `struct_vpad`. The `tstruct` files and examples are ported to the `plist` model (`x.1`/`x.2` become `psepl`/`plast`) so that everything builds, and `tstruct_instₛ` is deleted in favour of U3 (a). Behaviour unchanged. | 900–1300 changed; net about −300 |
| **G2** unsizing | the `Unsize` class and its two instances; the three general rules and the `_path` forms; the slice rules as instances; the `type_unsize_tstruct_*` rules deleted (U6) | 400–700; net about −300 |
| **G3** owned and shared places | `GStructLty`/`GPField` in every `lty`/`pctx` fixpoint (98 arms); `struct_node` with `struct_vpad`; `lty_pmok`, `pctx_tpath`, `pctx_rfn_pmeta`; the tail case of `pctx_sized` (hence `PctxVSized`/`PctxOSized`/`pctx_osub`); `node_view` and `shr_pctx_view` tail cases; the `Box` root conversions; examples: `&S` and `Box<S>` (read `len`, read and write `data[i]`, move out of an element, share an element); the value rules of `tstruct.v` deleted (U7) | 1500–2200 |
| **G4** unique places | `lty_troot`, `pctx_usimple` tail path, `ltys_simple`/`lty_vok` with a tail sibling, `cpd_contents_eager` struct case, `uniq_res_cpd`; `type_uniq_tstruct_to_vplace_instr` and back; examples: `&mut S` with `len` read, `data[i]` borrowed, and the head read again *after* the element borrow, without `proph_indep`; giveup with the element borrowed; `tstruct_uniq.v` deleted | 1000–1500 |
| **G5** fat-position leaves (B1 (b) + U5 (b)) | the leaf flag `v` at fat positions; `rbytes` leaves; the fat-hole share/borrow rules and their unblock rules; stepwise unfold at fat positions; examples: `&b[..]`/`&mut b[..]`/`&mut *b` (`Box<[T]>`), `&s.data`/`&mut s.data` (`Box<S>`, `&mut S`); `type_slice_own_as_array` deleted if no other use is left | 1500–2500 |

Order: G1 → G2 → G3 → G4, then G5 once B1 is decided. G1 and G2 change no rule statement except
the deleted `tstruct` ones. G3–G4 restate some generic lemmas at `u` (an estimated 60–120
lemmas in `lpath.v`, `ltype.v`, `pctx_acc.v`, `place_pshr.v`, `place_puniq.v`, `place_res_*.v`),
but no rule statement. The rule classes `PctxVSized`/`PctxOSized`/`PctxSized` become weaker
(they now admit tails), as in §12. The total is 5300–8200 lines changed, against 3000–5000 for
§11.6 (b) without the unification and the whole-tail reborrows. G5 alone is B1 (b) plus about
300 lines.

### 13.9 Decisions for the user

| # | Decision | Options | Recommendation |
|---|---|---|---|
| U1 | Representation of the struct type | (a) `gstructₛ L u 𝔄l`: a flag, the tail is the last field, the model is `plist 𝔄l` for both; (b) MiniRust's literal shape, `structₛ L 𝔄l (ot: option syn_type)`, with the model by a `match` (`plist 𝔄l` or `plist 𝔄l * ~~𝔗`): the tail needs its own place constructor and context step (`TStructLty`, `PTail`), and every `lty` fixpoint gets two cases; (c) the flag inside `struct_layout`: for a variable `L` nothing reduces, so this loses the convertibility (the old T1 (b) problem) | **(a)**: one field step for all fields incl. the tail; `u = false` reduces, so every sized use computes as today; equivalent to MiniRust's `Tuple` (`sized_fields = removelast`, `unsized_field = last`) |
| U2 | Head layout record | (a) merge `head_layout` into `struct_layout` (`sl_size` is MiniRust's `end` when `u = true`); (b) keep both records (`gstructₛ` would carry a sum, or two layouts) | **(a)**: MiniRust has one record (`TupleHeadLayout`); 46 uses, all in code that G1 rewrites anyway |
| U3 | `u = true` with a sized last field | (a) allowed: the layout is `tail_sized_layout` (Rust's layout of `S<T>` at a sized `T`); `S<[T; n]>` is `tstructₛ L (𝔄l ++ [arrayₛ n 𝔅])`; (b) `LMInvalid`, as MiniRust's "sized unsized field type", and keep `tstruct_instₛ` with its conversions | **(a)**: the same MiniRust `mty` as (b)'s instance, so not a semantic deviation; unsizing becomes "retype the last field", and 14 conversion lemmas go away |
| U4 | Names | (a) notations `structₛ`/`StructLty`/`PField`/`struct_ty` for `u = false` and `tstructₛ`/`tstruct_ty` for `u = true`, with general names `gstructₛ`/`GStructLty`/`GPField`/`gstruct_ty`; (b) add the argument to every use (about 500 edits) | **(a)**: existing statements are kept verbatim |
| U5 | Whole-tail reborrows from owned/unique places (`&mut s.data`, `&*b`, `&mut *b`) | (a) not provided (elements, head fields and `&shr` whole-tail reborrows are covered); value ⇄ place conversions per tail shape; (b) value-dependent leaves at every fat position (B1 (b) generalized: the root and the tail path); (c) dedicated whole-tail rules (as B1 (c)) | **(b)**, as stage G5, decided together with B1 (b): one piece of work. (a) is the state after G4 |
| U6 | Unsizing | (a) value-level rules over an `Unsize` class (array to slice, and the tail of a `tstructₛ`, recursively), with the slice rules as instances; (b) also place-level unsizing; (c) keep the separate slice and tstruct rules | **(a)**: three rules instead of six; nested unsizing (T3 (b)) for free; (b) has no use |
| U7 | The tstruct value rules | (a) delete them and port the examples to places; (b) keep them as derived conveniences | **(a)** (delete superseded code eagerly; their programs are those of the place route) |
| U8 | `Box<S>`/`Box<[T]>` inside a place (a field, an element) | (a) stays a value (thin pointer nodes, §12 deviation 2); (b) fat pointer nodes (`ptr_cell` of two words) | **(a)**. *Superseded: reversed by item 4 (`rule-simplification.md`, "Outcome: fat box nodes"); see `nested-box-slice-places.md`* |
| U9 | Freeing a `Box<S>` | (a) no `delete` (T4 (a)); (b) `DivOp`/`RemOp` and a `delete` that computes `align_up (toffset + n * sz) al` | **(a)** unless the integer-division follow-up is wanted |

---

### 13.10 Re-check against the code (2026-11-10, before G1)

§13 predates the merges of queue items 3, 4, 7, 8 and B1 (b). Re-checked against `memory-model`
at `6196b05`:
- **Item 8 (`layout_meta` in `lang/minirust.v`, `LMInvalid k`, `lm_kind`, `pcellₛ (lm: wf_lm)`,
  `cell_meta`, `lm_wfb`).** `LMTail H hms tm` keeps its fields; only the type of `H` changes to
  `struct_layout` (U2), so `cell_meta`, `lm_wf`/`lm_wfb` and `lm_vmty` are unchanged. The
  "sized tail" case of the old `tail_meta` (`LMInvalid MKThin`) becomes the sized struct (U3).
  `gtail_meta` takes the metadata of all the fields (not only their `mty`s), because the sized
  case needs their cells and possible bytes (`struct_meta`).
- **Item 3 (fat pointer nodes, `ptr_load_expr`, nested slice places, `pctx_uonly`).** No
  conflict: they are stated through `syn_kind`/`syn_pmeta`, which cover a `tstructₛ` pointee.
  U8 (thin owned pointer nodes) is what item 3 kept (`POwn`/`PResUniq` still need a sized
  pointee).
- **Item 7 (`proj_ctx`/`proj_unf`, `place_proj*.v`).** The field case (`pj_field`) is stated at
  `PField L lb K la`; with `GPField` it stays the `u = false` case, and a `u = true` case is
  needed for projections through a tail (G3).
- **Item 4 (`pctx_osub`), B1 (b) (`ltype_own_gcp c v`, `pctx_fat`, `pctx_vfat`).** The leaf flag
  of B1 (b) is the one G5 uses for the tail of a fat position (`pctx_fat (GPField L true lb K
  +[]) v = pctx_fat K v` instead of `false`).
- **U9 (the user's choice, `delete` of a `Box<S>`).** No division is needed: `lang/minirust_ops.v`
  has MiniRust's `ComputeSize` (`SizeOfOp (LSTail H (LSSlice sz al))`, computing `align_up (toffset
  + n * sz) al` from the metadata), so the rule is `delete [UnOp (SizeOfOp ls) (Proj 1 p);
  #(ty_align S); Proj 0 p]`, as `type_delete_own_slice_instr` with `BinOp MultOp`.
- **The refinement types (`typing/lstate.v`).** `prfn_struct`/`prfn_den`/`prfn_wit` already
  match on the struct constructor; they now match `gstructₛ _ _ 𝔅l`, so a struct with a tail
  has the struct refinement (a `plist` of field refinements), which G3 needs.

## 14. Slice borrows stored in places (design, 2026-11-09)

Status: implemented with F1 (a), F2 (a), F3 (b) (see "Outcome: slice borrows stored in places"
at the end); design: queue item 3 of 2026-11-08, approved on 2026-11-09 as part (B) of the
fat-leaves task; on `memory-model` after the merge of `fat-leaves`. Goal: a `&uniq [T]` or
`&shr [T]` stored in memory (a field, an element, a box's pointee: case M1 of
`deep-projection-rules.md`) is a place: `p ◁ₗown{n} … UniqLty (OfTy (slice_ty t)) κ …` is
producible, its referent unfolds to a slice place, `(*p.f)[i]` is indexed, the element is read,
written, borrowed or shared, and everything folds back. `Box<[T]>` inside a place stays a value
(U8 (a), M2). Facts from the user: slices have sized elements; program steps do not matter; no
type-changing writes below slice steps; existing statements change only if unavoidable.

### 14.1 What blocks it today

A pointer stored in memory is a node of its place type, interpreted in `Owned m` mode:
- `uniq_node` (`UniqLty lt κ`), `res_node` (`ResUniqLty`), `view_uniq` (its view), and the
  context steps `PUniq`/`PResUniq` in `pctx_ptrs`/`pctx_own`/`pctx_acc_uniq_*` hold the cell
  `ptr_cell l l'` (the bytes of the *thin* pointer `VPtr l'`, at `MPtr`) and the static validity
  `ptr_valid_range l' (syn_bsize 𝔅)` of the referent;
- the address of a hole below such a step is computed by `pctx_expr (PUniq _ K) e = pctx_expr K
  (Load Na1Ord MPtr e)` (likewise `PShr`, `PResUniq`, and `POwn`): a thin load;
- `type_unfold_(v|o)place_uniq_instr`, `vplace_conv_uniq_unfold_*` take `Sized 𝔅`;
  `PctxSized` (hence `PctxVSized`, `PctxOSized`) requires every pointee below the root to be
  sized; `lty_vok (UniqLty lt' _)` admits only `OfTy`/struct/owned/unique/sum referents;
- `&shr [T]` in memory: the leaf `ShrLty lt κ` is the leaf of its folded type `&shr{κ} …`, whose
  bytes are those of the fat pointer already, but the context step `PShr` below it loads a thin
  pointer and needs a sized pointee (`PctxSized`), and runtime splits below a shared reference
  exist only at the root view (M8).
Only the *root* of a place may be fat (§10.1 for `&uniq`, V3 for `&shr`, §12.1 for `Box`): there
the pointer is a value, not a cell, and its `nval` (`uniq_rnval`) records `v = ptr_value l'
(prfn_pmeta r')` and `ty_vvalid ty l' (prfn_wit r')`.

What `s.f[i] = v` (`s` a local or a `Box<S>`, `f: &mut [i32]`) needs:
1. a fat pointer node for `UniqLty`/`PUniq` (the cell of a pointer of the metadata of the
   referent, its value-dependent validity) and the fat load in `pctx_expr`;
2. the unfolding of the leaf `OfTy (&uniq{κ} (slice_ty t))` in memory into `UniqLty (OfTy
   (slice_ty t)) κ`, and of the referent `OfTy (slice_ty t)` in `Uniq κ` mode into `SliceLty t`
   (the V5b body switched to the slice node, `cpd_unfold_uniq`), at a nested borrow;
3. the split rules of the slice place at a nested borrow: the `type_uniq_slice_*_instr` rules act
   only at a value root `p ◁ₗ{κ} …` (case M4);
4. the element access: the generic rules already reach a slice path directly below the innermost
   borrow (`pctx_usimple`), so read/write/borrow/share at `POwn n (PField … (PUniq κ (PConcatR …
   (PConcatL (PElem …) …) …)) …)` need nothing new once 1–3 exist.

### 14.2 The representation of fat pointer nodes (decision F1)

| Option | What | Cost |
|---|---|---|
| (a) | **Metadata-dependent nodes**: the cell of every in-memory `&uniq`/`&shr`/resolved pointer becomes `pcell l (ptr_value l' (prfn_pmeta r'))` (the bytes of the pointer value at `ptr_mty (syn_kind 𝔅)`), its validity `ty_vvalid ty l' (prfn_wit r')` (as `uniq_rnval`), and `pctx_expr (@PUniq _ 𝔅 _ K) e = pctx_expr K (shr_root_expr 𝔅 (Load Na1Ord (ptr_mty (syn_kind 𝔅)) e))` (MiniRust's load of a wide pointer, then its address). For a concrete sized pointee every one of these reduces to today's term (`syn_pmeta`, `syn_kind`, `ptr_mty`, `shr_root_expr` compute), so the examples are unchanged; generic lemmas at `Sized 𝔅` rewrite with `prfn_pmeta_sized`/`shr_root_expr_sized` (as §10.1 did at the root). `PctxSized` admits a slice pointee below `PUniq`/`PShr` (weaker classes). The root `nval` of §10.1 becomes the `nval` of the node, so root and node agree. | 1200–2000 lines changed (`ltype.v` nodes and the uniq unfold/fold lemmas, `lpath.v`/`pctx_acc.v` steps and `wp_pctx_ptrs`, `place_puniq.v`, `place_res*.v`, `place_resolve.v` memory of a node (`lty_omem` at the fat size), `place_pshr.v` views); no rule statement changes |
| (b) | Kind-split nodes: `UniqLty` interpreted by a separate `fat_uniq_node` when `syn_kind 𝔅 = MKLen`. For a generic `𝔅` the match on the kind does not reduce, so every generic lemma still splits; two node definitions instead of one. | as (a), plus duplication |
| (c) | New constructors `FatUniqLty`/`FatShrLty` and steps `PFatUniq`/`PFatShr` for slice referents; the existing ones stay thin (with `Sized`). No existing proof changes, but ~100 new match arms in the `lty`/`pctx` fixpoints and duplicated access lemmas; the generic rules reach the new steps only through new class instances; a struct tail below `&uniq` (G4/G5) would need a third variant. | 2000–3000 lines, much duplication |
| (d) | No fat nodes: a `&mut [T]` stored in memory is moved out into a value (`let t = s.f`, leaving `Moved`), used as a value-rooted place (V5b), and written back. | small; changes the program (a move and a store instead of Rust's `(*s.f)[i]`), impossible below a shared or unique reference (no moves there) |

**Recommendation: (a).** It is the uniform form of what §10.1 and §12.1 did at the root (the
root is the only place where the node is a value), keeps every rule statement, and makes the
classes weaker only. Its soundness argument is the root one: the cell holds the encoded wide
pointer (MiniRust's `PtrType` with `Some(Usize)` metadata), and the validity is that of
`&uniq`/`&shr` of a slice. The risk is the size of the change in the access lemmas, not a
semantic issue. `Box` nodes (`own_node`, `POwn`) stay thin (U8 (a)). *Superseded by item 4
(`rule-simplification.md`, "Outcome: fat box nodes"): `own_node` is fat too.*

### 14.3 Splits at a nested borrow (decision F2)

| Option | What | Cost |
|---|---|---|
| (a) | Generalize the root rules of V4/§10.2 (`type_uniq_asslice_*_instr`, `type_uniq_slice_*_instr`, through `vplace_conv_gen_uniq_asslice`/`uniq_root_conv_slice`) from `K = PUniq κ PHole` to any `K` whose innermost unique borrow is the one of the slice (`pctx_uend K = Some κ`, the slice path directly below it): their conversion is about the hole in `Uniq κ` mode, which is the same at any such `K` (this is M4 of `deep-projection-rules.md`). The old rules are the instances at `PUniq κ PHole`. | 300–600 lines (`place_slice_uniq.v`, `slice_uniq_place.v`) |
| (b) | Only at value roots: the example must first move the borrow out of the place (as F1 (d)). | none |

**Recommendation: (a)** (needed for `s.f[i] = v`; it also closes M4 for `&mut [T; n]` locals).

### 14.4 `&shr [T]` in memory (decision F3)

| Option | What | Cost |
|---|---|---|
| (a) | With F1 (a): `PShr` steps load the wide pointer; constant indices work at once (`type_change_(v|o)place_shr_instr`); runtime indices need the `_gen` form of the nested shared change (M8). | F1 (a) plus 200–400 lines for M8 |
| (b) | With F1 (a), constant indices only (M8 later). | part of F1 (a) |
| (c) | Not provided (only `&uniq [T]` in memory). | none |

**Recommendation: (b)** in this item (the `&uniq` case is the user's example; M8 is a separate
queue item of `deep-projection-rules.md`), (a) as a follow-up.

### 14.5 Staged plan (with F1 (a), F2 (a), F3 (b))

| Stage | Content |
|---|---|
| B-1 | Fat cells and validity in `uniq_node`/`res_node`/`view_uniq`, `pctx_ptrs`/`pctx_own` at `PUniq`/`PShr`/`PResUniq`; the fat load in `pctx_expr`; `wp_pctx_ptrs`, `pctx_acc_uniq_*`, the node memory; `PctxSized` admits slice pointees there. Behaviour unchanged for sized pointees (every example builds unchanged). |
| B-2 | `type_unfold_oplace_uniq_instr`/`type_fold_…` and the `vplace_conv_uniq_*` instances without `Sized 𝔅` (for a slice referent: the leaf body is value-dependent already); `OfTy (slice_ty t)` ⇄ `SliceLty t` in `Uniq κ` mode at a nested borrow (`cpd_unfold_uniq`/`cpd_fold_uniq`, as `type_uniq_slice_to_vplace_instr`), as `vplace_conv` instances; `lty_vok` admits a slice referent. |
| B-3 | F2 (a): the split rules at a nested borrow. |
| B-4 | Example: `struct S { f: &mut [i32] }`, `s.f[i] = v` (and `&mut s.f[i]`), with `s` a local and a `Box<S>`. |
| B-5 | F3 (b): `&shr [T]` fields, `(*s.g)[k]` at a constant index; an example. |

### 14.6 Decisions for the user

| # | Decision | Options | Recommendation |
|---|---|---|---|
| F1 | Representation of in-memory fat `&uniq`/`&shr` pointer nodes | (a) metadata-dependent nodes and loads; (b) kind-split nodes; (c) new constructors; (d) no fat nodes (move out to a value) | **(a)** |
| F2 | Splits of a slice place at a nested unique borrow (M4) | (a) generalize the root split rules to any innermost borrow; (b) value roots only | **(a)** |
| F3 | `&shr [T]` in memory | (a) with runtime indices (M8); (b) constant indices only, M8 later; (c) none | **(b)** |

---

## 15. One `PCell<T>` for sized and unsized `T` (design, 2026-11-09)

Status: decided on 2026-11-09 (C1–C3 in §15.6, which supersede the recommendations of
§15.2–§15.5 where they differ) and implemented on branch `pcell-unify` (from `memory-model` at
`8db00dc`; "Outcome: one `PCell<T>`" below). Queue item 8 of 2026-11-09. Request: one rule for `PCell::new` and
one for `PCell::into_inner` that work for every `PCell<T>`, with no `Sized` bound, in place of
`type_pcell_new_instr`/`type_pcell_into_inner_instr` (`typing/pcell.v`, `Sized 𝔄`) and
`type_pcell_slice_new_instr`/`type_pcell_slice_into_inner_instr` (`typing/pcell_slice.v`,
"Outcome: S7"). The slice-specific rules (unsizing, `borrow`/`borrow_mut`) are then restated on
the unified type, and the superseded definitions are deleted. Facts from the user: slices have
sized elements; program steps do not matter; standard axioms are fine; existing statements
change only as needed.

### 15.1 Why one type is needed, and what it must do

The two rules differ in the type of the cell: `pcell_ty (ty_wmty ty) : type (pcellₛ m)` (the
MiniRust type of the contents) and `pcell_slice_ty (ty_wmty ty) : type (pcell_sliceₛ m)` (the
MiniRust type of the *elements*). A rule for any `ty : type 𝔄` needs a cell type that is a
function of `𝔄` (or of `ty`) and that behaves like the contents (MiniRust's `UnsafeCell<T>` is
`#[repr(transparent)]`): its pointers have the kind of `𝔄` (`syn_kind`), its value-dependent
MiniRust type is that of the contents (`ty_vmty`), and its metadata is that of the contents. A
type-level function choosing between `pcellₛ` and `pcell_sliceₛ` (`if syn_sized 𝔄 then …`)
is stuck for a generic `𝔄`, so it would need casts in every rule; it is not an option.

There is a third kind of unsized type besides slices: the structs with an unsized tail
(`tstructₛ H 𝔄l 𝔗`, T1–T4). A rule "for any `T`" must also hold for `T = S` with `S: ?Sized`
a tail struct, since `own_ty n ty` is inhabited for those (`Box<S>`, T3). This is the point
that needs a decision (P2): the length of a cell of a slice is encoded in its id because the
metadata of the cell must be a function of its fancy value `FVCell g` (`syn_fval_pmeta`, on
which `rfbytes_pmeta`/`rbytes_rfbytes` rely; "Outcome: S7"), and today the registry fixes the
encoded length to the number of fields of the cell's MiniRust type (`gcell_reg`: `pcell_slice_len
g = mty_nfields m`). For a tail struct `S` the MiniRust type of the contents is the struct type
(`syn_vmty_tstruct`), with `length 𝔄l + 1` fields, while the metadata of `S` is the length of
its tail. So the current registry invariant contradicts a cell of a tail struct.

### 15.2 Options for the cell type (P1)

- **(a) Index by the syntactic type of the contents: `pcellₛ (𝔄: syn_type)`** (recommended).
  `~~(pcellₛ 𝔄) = positive` (the id); `syn_meta (pcellₛ 𝔄) = cell_meta (syn_meta 𝔄)`, where
  `cell_meta` makes every byte a cell and keeps the MiniRust types:
  `LMSized sm ↦ LMSized (SM sm.mty [(0, size)] (PBAny size))` (today's `pcellₛ m`),
  `LMSlice em ↦ LMSlice (SM em.mty [(0, size em)] (PBAny (size em)))` (today's
  `pcell_sliceₛ m`), `LMTail H hms tm ↦ LMTail H hms (cell_meta tm)`, `LMInvalid ↦ LMInvalid`;
  so `lm_vmty (cell_meta lm) pm = lm_vmty lm pm`. `syn_kind (pcellₛ 𝔄) = syn_kind 𝔄`;
  `syn_pmeta (g: ~~(pcellₛ 𝔄)) = if syn_kind 𝔄 is MKLen then PMLen (pcell_slice_len g) else
  PMThin` (a function of `g`: `syn_fval_pmeta` keeps its proof); `syn_val = None`,
  `syn_fval g = Some (FVCell g)`, `syn_nocell = false`. One semantic type
  `pcell_ty 𝔄 : type (pcellₛ 𝔄)` whose ownership is
  `∃ γ, gcell_pers g γ (lm_vmty (syn_meta 𝔄) (syn_pmeta g))` (plus the fact of P2) and
  `cell_points_to_ty ty : type (trackedₛ (pcellₛ 𝔄 * 𝔄))` (the meaningless `pcellₛ (syn_wmty
  (sliceₛ 𝔄))` index of `PointsTo<[T]>` goes away). `pcell_sliceₛ`, `pcell_slice_ty`,
  `syn_sized_pcell_slice` are deleted; `syn_unsized` gets the case `pcellₛ 𝔄` with `𝔄`
  unsized. The cell no longer needs a `wf_mty` (`syn_mty_wf` covers it), so `ty_wmty` and the
  `wf_mty` packaging disappear from the cell rules.
  Cost: the index changes for every user: `pcell_ty (ty_wmty ty)` becomes `pcell_ty 𝔄`
  (19 uses outside `pcell.v`, the `pcellₛ (wfm (MInt i32))` of the examples become
  `pcellₛ (intₛ i32)`); two cells whose contents have the same MiniRust type but different
  syntactic types are no longer the same type (nothing relies on it today, as far as a grep
  shows). `lpath.v`'s `syn_vbsize` has a `pcell_sliceₛ` case (one line, the
  `mty_size (syn_vmty x)` form, which also holds for sized cells); this is the only change in
  the place-type files.
- **(b) Index by the shape of the cell, §4.7's `pcell_arg`**: `pcellₛ (c: pcell_arg)` with
  `pcell_arg := PCSized (m: wf_mty) | PCSlice (m: wf_mty)` (or `pcellₛ (k: meta_kind) (m:
  wf_mty)`), and a function `ty_cell_arg ty` (with a lemma `ty_cell_arg ty = syn_cell_arg 𝔄`).
  Keeps the MiniRust indexing (cells of contents with equal MiniRust types share a type), and
  is closest to today's code. But it does not cover tail structs: for those the argument would
  have to be a well-formed `layout_meta` (a new `wf_lm` packaging, with decidable equality, as
  `wf_mty`), which is (a) with a more complicated index. Choosing (b) with only sized and slice
  arguments means the unified rules need a side condition excluding tail structs (a class
  `CellShape 𝔄`), i.e. not "any `T`".
- (c) Keep two constructors and two semantic types, and state the "unified" rules through a
  type-level choice: rejected (§15.1).

### 15.3 How the id encodes the metadata (P2)

With (a), a cell of contents `x` must have an id `g` with `syn_pmeta g = syn_pmeta x`. The
registry fact `pcell_slice_len g = mty_nfields m` gives this for slices (`m = array_mty em n`),
and it is what makes `Box<PCell<[T; n]>>` / `&PCell<[T; n]>` unsizable with the same id.
Options:
- **(a) Move the length fact from the registry to the cell type** (recommended).
  `gcell_create` takes the length `k` to encode and picks a fresh id of that length
  (`pcell_slice_len_fresh`, as today); `gcell_reg` records only `∀ a, m ≠ never_mty a`
  (`gcell_reg_len` is deleted). The ownership of `pcell_ty 𝔄` is
  `∃ γ, gcell_pers g γ (lm_vmty (syn_meta 𝔄) (syn_pmeta g)) ∗ ⌜syn_sized 𝔄 → pcell_slice_len
  g = mty_nfields (syn_mty 𝔄)⌝`: an unsized cell's id encodes its metadata (by `syn_pmeta`), a
  sized cell's id encodes the number of fields of its MiniRust type (so an array cell keeps
  being unsizable). `PCell::new` picks `k := match syn_pmeta x with PMLen n => n | PMThin =>
  mty_nfields (ty_mty ty) end`. Tail structs are then covered by the unified new/into_inner and
  borrow/borrow_mut rules. Unsizing a cell of a sized struct whose last field is an array
  (`PCell<S<[T; n]>>` to `PCell<S<[T]>>`) is not provided (its id encodes the number of fields
  of the struct); it would need a syntactic "length of the last field" in place of
  `mty_nfields` (a follow-up, if wanted; there is no such unsizing for cells today).
- (b) Keep the registry fact and exclude tail structs from the rules (side condition, see P1
  (b)): smaller, but not "any `T`".
- (c) Encode the whole `ptr_meta` and a "shape" in the id and make the registry record the
  value-dependent `layout_meta` of each cell: more general than needed; no use for it today.

### 15.4 The rules under P1 (a) + P2 (a)

```coq
Lemma type_pcell_new_instr {𝔄} n (ty: type 𝔄) p E L I :
  typed_instr E L I +[p ◁ᵥ own_ty n ty] (PCellNew [p])
    (λ v, +[p ◁ᵥ own_ty n (pcell_ty 𝔄); v ◁ᵥ cell_points_to_ty ty])
    (λ post '-[(l, x)], λ mask π,
      ∀ g: ~~(pcellₛ 𝔄), syn_pmeta g = syn_pmeta x → post -[(l, g); (g, x)] mask π).

Lemma type_pcell_into_inner_instr {𝔄} n (ty: type 𝔄) p q E L I :
  typed_instr E L I +[p ◁ᵥ own_ty n (pcell_ty 𝔄); q ◁ᵥ cell_points_to_ty ty]
    (PCellIntoInner [p; q]) (λ v, +[v ◁ᵥ own_ty n ty])
    (λ post '-[(l, g); (g', x)], λ mask π, g = g' ∧ post -[(l, x)] mask π).
```

For a concrete sized `𝔄` the new hypothesis `syn_pmeta g = syn_pmeta x` computes to
`PMThin = PMThin`; for a slice it is today's `pcell_slice_len g = length xs` up to `PMLen`
injectivity. (Variant: keep `∀ g, post …` for sized contents by stating the hypothesis as
`syn_kind 𝔄 = MKLen → …`; the uniform form is simpler.) Likewise, `type_pcell_borrow_instr`
and `type_pcell_borrow_mut_instr` (`typing/pcell_borrow.v`, `pcell.v`) lose `Sized 𝔄` and
replace `type_pcell_slice_borrow_instr`/`type_pcell_slice_borrow_mut_instr` (their transformers
already agree). `pcell_lend_uniq` loses `Sized` (`gmb_lend_uniq` already has the `syn_pmeta`
hypothesis of S7). The unsizing rules become `type_unsize_pcell_own_instr` /
`type_unsize_pcell_shr_instr`: `pcell_ty (arrayₛ n 𝔄)` to `pcell_ty (sliceₛ 𝔄)` (with
`Sized 𝔄` for the element), and `tctx_cell_points_to_unsize` changes only in its index. The
atomic rules (`type_pcell_load_sc_instr`, `store_sc`, `mcas`) keep their `NoCell 𝔄` (or
`Sized`) and only change `pcell_ty (ty_wmty ty)` into `pcell_ty 𝔄`; `pcell_pair_ty` (a struct
of the cell and the permission) keeps `Sized`. `typing/pcell_slice.v` keeps only the unsizing
rules (or is merged into `pcell.v`), and `examples/pcell_slice.v` is ported to the unified rules;
an example with a tail struct (`PCell<S>`, `S = (i32, [i32])`: new, borrow, into_inner) would
check P2 (a).

Size: `syn_type.v` (the constructor, ~25 match arms, the unsized lemmas), `gcont.v`/
`gmb_cells.v` (registry fact, `gcell_create`), `pcell.v`, `pcell_borrow.v`, `pcell_slice.v`,
`gmb_uniq.v` (no change expected), `bytes_layout.v`, `fvalue.v` (comments), one line of
`lpath.v`, and the examples `pcell_*.v`, `discr_frozen.v`, `ref_send_sync_tests.v`,
`gmb_cells_tests.v`; about 400–700 changed lines.

### 15.5 Decisions for the user

| # | Decision | Options | Recommendation |
|---|---|---|---|
| P1 | Index of the unified cell type | (a) `pcellₛ (𝔄: syn_type)`, `pcell_ty 𝔄`; (b) `pcellₛ (c: pcell_arg)` (sized/slice shapes), tail structs excluded or a `wf_lm` index | **(a)** |
| P2 | How the id of a cell encodes its metadata | (a) the length chosen at creation, the fact in `pcell_ty` (registry: only "not `never_mty`"); tail structs covered; (b) keep the registry fact `pcell_slice_len g = mty_nfields m`, exclude tail structs; (c) record the whole metadata | **(a)** |
| P3 | Form of the new `PCell::new` hypothesis | (a) uniform `∀ g, syn_pmeta g = syn_pmeta x → post`; (b) `syn_kind 𝔄 = MKLen → …` (no hypothesis visible for sized contents after simplification) | **(a)** |

### 15.6 The user's decisions (2026-11-09)

- **C1: the cell type is indexed by a well-formed layout metadata**, not by the syntactic type
  of the contents (P1 (a)), so that cells whose contents have the same MiniRust layout share a
  type (as today's `wf_mty` index). `layout_meta` and `sized_meta` (with `ptr_meta`,
  `meta_kind`, `cell_region`, the projections `lm_mty`, `lm_align`, `lm_cells`, `lm_pbytes`,
  `lm_sized`, and `lm_vmty`) move from `prophecy/syn_type.v` to the end of `lang/minirust.v`,
  before the syntactic types, with `EqDecision pbytes`/`sized_meta`/`layout_meta`. New there:
  - `cell_meta lm`: every byte a cell, keeping only the MiniRust types:
    `LMSized sm ↦ LMSized (cell_sm sm.mty)`, `LMSlice em ↦ LMSlice (cell_sm em.mty)`,
    `LMTail H hms tm ↦ LMTail H hms (cell_meta tm)`, `LMInvalid k ↦ LMInvalid k`, with
    `cell_sm m := SM m [(0, size m)] (PBAny (size m))`; so `lm_vmty (cell_meta lm) = lm_vmty lm`.
  - `lm_wf lm` (the MiniRust types are well formed; a tail has a well-formed head layout and an
    unsized tail) and its decision `lm_wfb lm`, which also checks `cell_meta lm = lm`;
    `wf_lm := { lm : layout_meta | lm_wfb lm = true }`, built with `wfb_canon` as `wf_mty`
    (`mk_wf_lm`), so that a concrete instance converts.
  - `lm_kind lm`: `LMSized → MKThin`, `LMSlice → MKLen`, `LMTail _ _ tm → lm_kind tm`,
    `LMInvalid k → k`. `LMInvalid` gets the kind of the pointers to it as argument (`MKLen`
    for a slice of unsized elements, `MKThin` for a struct with a sized "tail"), so that the
    metadata determines the kind of every type (`syn_kind_meta : syn_kind 𝔄 = lm_kind (syn_meta
    𝔄)`); otherwise the kind of a cell of such a (degenerate, value-less) type could differ
    from that of its contents, and `PCell::new` could not pick an id of the right metadata.

  `pcellₛ (lm: wf_lm)` replaces `pcellₛ (m: wf_mty)` and `pcell_sliceₛ`: `syn_meta (pcellₛ lm)
  = `lm`, `syn_kind (pcellₛ lm) = lm_kind (`lm)`, `syn_pmeta (g: ~~(pcellₛ lm)) = pcell_pmeta
  (lm_kind (`lm)) g` (`PMLen (pcell_slice_len g)` if fat, `PMThin` otherwise). The index of
  the cell of contents of type `𝔄` is `syn_wlm 𝔄 := mk_wf_lm (cell_meta (syn_meta 𝔄)) _`
  (one function of `𝔄` for the cell and for the permission `cell_points_to_ty ty : type
  (trackedₛ (pcellₛ (syn_wlm 𝔄) * 𝔄))`; there is no `ty_wlm ty`, since `syn_meta 𝔄` and
  `ty_meta ty` agree only propositionally).
- **C2 (a), adapted to the lm index**: `gcell_create` takes the length `k` to encode; the
  registry records only `∀ a, m ≠ never_mty a` (`gcell_reg_len` is deleted). The ownership of
  `pcell_ty lm` at `g` is `∃ γ, gcell_pers g γ (syn_vmty g) ∗ ⌜lm_sized (`lm) →
  pcell_slice_len g = mty_nfields (lm_mty (`lm))⌝` (so a cell of an array is unsizable).
  `PCell::new` encodes `lm_cell_len (syn_meta 𝔄) (syn_pmeta x)` (the length of an unsized
  value, the number of fields of the MiniRust type of a sized one).
- **C3 (a)**: `PCell::new` has the hypothesis `∀ g, syn_pmeta g = syn_pmeta x → post -[(l, g);
  (g, x)] mask π`.

---

## Outcome: M1 (possible bytes)

Implemented on branch `m1-pbytes`, merged into `memory-model`.

- `lang/minirust.v` (not a new `lang/pbytes.v`: `mty_vread`, which `mty_wf` uses, is now
  defined from the reader, so the description and `pb_read` must come before `mty_wf`, and
  `pb_sem` needs the decoders of the `repr` section): `Inductive pbytes` (`PBAny | PBInt |
  PBBool | PBPtr | PBTuple | PBEnum`, as designed), `pb_size`, `pb_read`, `pb_read_eq`,
  `pb_read_le` (refinement of the valid reads), `mty_pbytes`, and
  `Definition mty_vread m := pb_read (mty_pbytes m)`; `pb_sem` (with `pb_sem_tuple`,
  `pb_sem_enum`, `pb_sem_length`), `pb_read_sound`, `mty_pbytes_sound`; `decode_vread` is a
  corollary.
- The discriminator checks are stated once, over `list (pbytes * nat * tagger)`:
  `read_uniform_pb`, `discr_uniform_pb(b)`, `variant_reader_pb`, `discr_ok_pb`. The
  language's `discr_uniform`/`discr_ok` are these checks on `vars_pb vars` (the
  descriptions of the payload `mty`s), so `mty_wf` is unchanged in meaning. The old
  `read_uniform`, `discr_uniformb`, `variant_reader`, `discr_uniform_transfer` and
  `discr_eval_r_ext` are deleted; `decode_discr_payload_pb` generalises
  `decode_discr_payload`, `discr_uniform_pb_le`/`discr_ok_pb_le` (over `vars_le`)
  generalise the transfer, `seq_discr_checks` gives the tagged checks.
- `discr_valid EL pbs` (decidable) with `el_wf_discr_valid`, `discr_valid_le`,
  `discr_valid_tagged`.
- `prophecy/syn_type.v`: `Fixpoint syn_pbytes` (over `syn_mty` for the enum layout, as
  planned), `syn_pbytes_size`, `syn_pbytes_le_mty` (design's `syn_pbytes_read`) and
  `syn_pbytes_nocell` (the converse for types without cells).
- `typing/bytes_layout.v`: `syn_pbytes_sound`; `syn_discr_valid EL 𝔄l := discr_valid
  (enum_ly EL 𝔄l) (syn_pbytes <$> 𝔄l)` replaces `discr_no_cells` (also as an existing class),
  `discr_valid_payload` replaces `discr_no_cells_payload` (proved semantically: a read in a
  payload is at a valid read of its possible bytes, which `pb_read_sound` shows defined, so
  the fancy bytes there are plain; `syn_pbytes_read_nocell` and a cell-bound lemma were not
  needed). `Class DiscrValid` replaces `DiscrNoCells` in all its slots (renamed by `sed`),
  with the instances for payloads without cells and for tagged layouts.
- `ty_pbytes`/`ty_pbytes_eq` are a definition and a lemma in M1 (fields only through
  `ty_meta` in M2, to avoid touching the 42 definitions twice).
- Tests: `minirust_tests.v` (`optb_pbytes`, `optb_discr_valid`, `optb_cell_not_valid`: the
  niche of `Option<bool>` is rejected in a cell, `optb_pb_sem`).

Deviation: the `syn_bincl` conjunct `mty_vread_eq` is *not* replaced in M1, because the M1
layout decision is still `el_wf` on the `mty`s, which reads `mty_vread`; the replacement by
`pb_read_eq` comes with the decision change in M3. `decode_discr_pb` was not added (no user:
the typing layer keeps the `mty`-level `enum_rest_ok`).

## Outcome: M2 (`layout_meta`)

Implemented on branch `m2-layout-meta`, merged into `memory-model`. Behaviour unchanged.

- `prophecy/syn_type.v`: `Record sized_meta := SM { sm_mty; sm_cells; sm_pbytes }`,
  `Inductive layout_meta := LMSized sm | LMSlice em` (no syntactic type has `LMSlice` yet;
  `LMInvalid` (D6) waits for S1), `never_mty`, `lm_mty`/`lm_cells`/`lm_pbytes`,
  `plain_meta`, `struct_meta`, `enum_meta`, `Fixpoint syn_meta`, and
  `syn_mty`/`syn_cells`/`syn_pbytes` as its projections (with `Arguments … !_ /`, so that
  `simpl` unfolds them on constructors only, as for the old fixpoints). The M1 fixpoint
  `syn_pbytes` and the fixpoint `syn_cells` are deleted. The cell-region definitions
  (`cell_region`, `cells_shift`, `tuple_cells`, `variant_cells`) moved before `syn_meta`.
- `typing/type.v`: the fields `ty_mty`, `ty_cells`, `ty_mty_eq`, `ty_cells_eq` are replaced
  by `ty_meta : layout_meta` and `ty_meta_eq : syn_meta 𝔄 = ty_meta` (all type definitions:
  `ty_meta := syn_meta _; ty_meta_eq := eq_refl`). `ty_mty`, `ty_cells`, `ty_pbytes` are
  definitions, `ty_mty_eq`, `ty_cells_eq`, `ty_pbytes_eq` lemmas with the old statements.
- Coq does not accept `ty.(ty_mty)` for a non-projection, so the 69 uses were rewritten to
  `ty_mty ty` (and `ty_cells ty`).

Deviation (convertibility): `struct_meta`/`enum_meta` take the three *projections* of the
component metas, and `syn_meta` passes them as `(λ 𝔄, lm_mty (syn_meta 𝔄)) <$> 𝔄l` (and so
for cells and possible bytes), instead of `syn_meta <$> 𝔄l`. Then `syn_mty (structₛ L 𝔄l)` is
convertible to the old `struct_mty L (syn_mty <$> 𝔄l)` (and so `syn_cells`, `syn_pbytes`),
which `cstruct_ty`, the `done` proofs of `syn_mty_struct`/`syn_mty_enum` and the examples rely
on; with `syn_meta <$> 𝔄l` it would be `lm_mty <$> (syn_meta <$> 𝔄l)`, which is not. The
cost: after `simpl`, a component appears as `lm_mty (syn_meta 𝔄)`; the tactic
`fold_syn_meta` folds these back (needed in 3 places; 2 other proofs adjusted a `change`/`cbn`), and a strict evaluation computes
the meta of a component once per projection.

## Outcome: M3 (layout decision against possible bytes)

Implemented on branch `m3-enum-pbytes`, merged into `memory-model`.

- `lang/minirust.v`: `enum_lay EL ms pbs := if decide (el_wf EL ms ∧ discr_valid EL pbs)
  then EL else tagged_layout ms` and `enum_mty EL ms pbs` (D3 ii); `enum_lay_valid`
  (the effective layout is always valid for `pbs`), `enum_lay_wf_eq` and
  `enum_lay_tagged` with the validity side condition, `null_niche_valid`.
  `el_wf_layouts` takes `discr_valid EL (mty_pbytes <$> ms')` instead of
  `Forall2 mty_vread_eq`, and `enum_lay_layouts` takes the sizes of the descriptions,
  their refinement of the `mty`s (`syn_pbytes_le_mty`) and `Forall2 pb_read_eq`. The
  `discr_valid` section moved before `enum_lay`. Deleted: `mty_vread_eq`, `vars_le_zip`, and the now unused `pb_sem_length` and `syn_pbytes_nocell` (of M1).
- `prophecy/syn_type.v`: `enum_meta` decides with the payloads' possible bytes, so the
  decision lives in the single fixpoint `syn_meta`. `syn_bincl`'s fifth conjunct is now
  `pb_read_eq (syn_pbytes 𝔄) (syn_pbytes 𝔅)` (`syn_bincl_pbytes` replaces
  `syn_bincl_vread`); `syn_bincl_same` takes `pb_read_eq` of the possible bytes besides the equal `mty`s (not `syn_meta` equality: `uninitₛ 0 1` has `PBAny 0`, `()` has `PBTuple [] 0`).
- `typing/bytes_layout.v`: `enum_ly EL 𝔄l := enum_lay EL (syn_mty <$> 𝔄l) (syn_pbytes <$>
  𝔄l)`; `enum_ly_valid` (a lemma, no hypothesis) replaces `syn_discr_valid`;
  `enum_reads_valid`/`enum_reads_def` (in `enum_rest_ok`) read the possible bytes of the
  payload, and `enum_rest_discr` uses `decode_discr_payload_pb` with `enum_ly_valid`
  (the design's `enum_rest_ok_pb`); `discr_valid_payload` and `syn_fbytes_enum` lose
  their hypothesis. `pbytes_plist2_bincl`/`pb_read_eq_tuple` replace
  `vread_plist2_bincl`/`mty_vread_eq_tuple`.
- Deleted: `Class DiscrValid`, `syn_discr_valid` (and its `Existing Class`, instances,
  `_nocell`/`_tagged` lemmas). `enum_ty`, `SumLty`, `PSum` and all lemmas lose the
  instance argument (the 78 uses; the explicit `@SumLty`/`@PSum`/`@enum_ty` patterns lose
  one argument).
- Examples: `niche.v` proves its layouts with `enum_lay_wf_eq` and
  `null_niche_valid`/`optb_layout_valid` (by computation for `Option<bool>`).

As noted in §1.4 (ii), an enum layout that would put a niche into a cell now silently
falls back to the tagged layout instead of being rejected by a missing instance.

## Outcome: S1 (`Sized`, `sliceₛ`, `slice_ty`)

Implemented on branch `s1-slice-sized`, merged into `memory-model`. Behaviour of the
existing types unchanged.

- `prophecy/syn_type.v`: the constructor `sliceₛ 𝔄` (carrier `list`, interpretations,
  `vπ`, `ξl`, `syn_abstract` and `syn_type_beq` as for `listₛ`); `syn_val` is `None`,
  `syn_fval xs = FVTuple <$> mapM syn_fval xs`, and `syn_nocell (sliceₛ _) = false` (its
  fancy value is not that of a MiniRust value, so `syn_fval_nocell` would fail otherwise).
  `layout_meta` has the third variant `LMInvalid`; `lm_sized`, `slice_meta` (`LMSlice em` for
  a sized element, `LMInvalid` otherwise); `never_mty` with `never_mty_wf`, `decode_never`,
  `frepr_never` (only a cell is represented at it); `syn_sized`, `syn_mty_unsized`,
  `syn_unsized` (the only unsized types are the slices), `syn_sized_slice`,
  `syn_mty_slice`, `syn_fbytes_unsized`.
- `typing/type.v`: `Class Sized 𝔄 := syn_sized 𝔄`, solved by computation (`exact I`, as
  `NoCell`).
- `typing/slice.v` (new): `slice_ty ty : type (sliceₛ 𝔄)` (big separating conjunctions of
  the element's predicates; sharing in parallel, `big_sepL_share`), `slice_send`,
  `slice_sync`, `slice_send_upd`, `slice_res_own`, `slice_resolve` (every element
  satisfies `Φ`), `slice_resolve_just`, `slice_ty_mty`.
- D10 (b): `bytes_own_unsized` (`typing/own.v`): no bytes represent a value of an unsized
  type, so a box of a slice is uninhabited.

Deviations:
- **D6 for struct and enum components.** `struct_meta`/`enum_meta` do not return
  `LMInvalid` for an unsized component: they take the projections of the components'
  metas (the M2 deviation), and deciding the sizedness of the components would make
  `syn_mty (structₛ L 𝔄l)` stuck for a generic `𝔄l`, i.e. no longer convertible to
  `struct_mty L (syn_mty <$> 𝔄l)` (which `syn_mty_struct`, `cstruct_ty` and the generic struct
  lemmas use). Instead an unsized component counts as a field of type `never_mty` (size 0,
  alignment 1): the struct (or that variant of the enum) is sized but has no value, since no
  bytes represent a `never_mty` field. This is the vacuity of D6 (b) without the decision;
  `LMInvalid` is used only for a slice of unsized elements.
- `slice_ty` has no `Sized 𝔄` argument (a slice of an unsized element has the meta
  `LMInvalid` and is harmless); the slice rules take `Sized 𝔄`.
- `slice_subtype`/`slice_mapₛ` come with the value-dependent bytes (S3), since the byte
  inclusion `syn_bincl` of slices changes in S2.

## Outcome: S2 (fat pointers, value-dependent bytes)

Implemented on branch `s2-fat-ptr`, merged into `memory-model`. Behaviour of the existing
types and examples unchanged (for sized pointees).

- `prophecy/syn_type.v`: `ptr_meta` (`PMThin | PMLen n`), `meta_kind`, `syn_kind 𝔄` (`MKLen`
  for a slice, syntactically), `syn_pmeta x` (the length of a slice value, D7), `fat_mty`
  (`MTuple [(0, MPtr); (PTR_SIZE, MInt usize)] (2 * PTR_SIZE) PTR_ALIGN`, `fat_mty_wf`),
  `ptr_mty k`, `ptr_value l pm` (`VTuple [VPtr l; VInt n]` for a fat pointer, D8) and
  `ptr_val l pm` (the value if the address and the length are valid). `syn_meta (at_thin_ptrₛ
  𝔄)` and `syn_meta (uniq_borₛ 𝔄)` are `plain_meta (ptr_mty (syn_kind 𝔄))`, and their
  `syn_val` is `ptr_val`. `lm_vmty`, `syn_vmty x` (the array of the elements for a slice;
  `syn_vmty_sized`, `syn_vmty_slice`, `syn_vmty_wf`, `syn_vmty_align`), `syn_kind_sized`,
  `syn_pmeta_sized`, `syn_abstract_pmeta`.
- **`never_mty a` has an unrepresentable size** `a * never_size` (`never_size` is sealed,
  `2^64`; `never_size_invalid`), and the alignment of the elements for a slice. So
  `ptr_valid_range l (syn_bsize 𝔄)` implies `syn_sized 𝔄` (`ptr_valid_range_sized`): every
  pointer whose validity is recorded at the *static* size of its pointee (the place
  nodes, `&shr`, `&uniq` of S1) points to a sized type, which the generic place lemmas use
  to get `Sized` without a new hypothesis.
- `typing/type.v`: `ty_vmty`, `ty_vsize`, `ty_vrange` (the extent of the valid range of a
  pointer: the size of the bytes, and at least the length for a slice, so that the length
  of a fat pointer is in the range of `usize`, `ptr_val_vrange`), with `ty_vmty_sized`,
  `ty_vsize_sized`, `ty_vrange_sized`, `ty_vmty_align`, `ty_vmty_abstract`;
  `nocell_sized` (instance), `syn_val_sized`, `ptr_valid_range_Sized`.
- `typing/own.v`: **`vbytes_own`, `vbytes_frz`, `vbytes_grd`** (`vbytes_shr`), `ty_vfbytes`:
  the pointee bytes at `ty_vmty`, equal to `bytes_own` etc. for a sized type
  (`vbytes_own_sized`, …), with `vbytes_own_frz`, `vbytes_shr_bor`, the guard lemmas.
  `own_ty n ty` owns `vbytes_own ty x.1 x.2`, `freeable_sz n (ty_vsize ty x.2)` and
  `ptr_valid_range x.1 (ty_vrange ty x.2)` (so the box rules are unchanged for `Sized`).
- `typing/slice.v`: `array_to_list`, `vbytes_own_slice_array`, `vbytes_frz_slice_array`,
  `vbytes_grd_slice_array` (the bytes of a slice are those of the array of its elements).
- `typing/bytes_layout.v`: `syn_val_at_thin_ptr_gen`/`syn_val_uniq_bor_gen` (any pointee);
  `syn_val_at_thin_ptr`, `syn_val_at_thin_ptr_valid`, `syn_bytes_at_thin_ptr` (and for `uniq_borₛ`) take
  `Sized 𝔄`; `syn_mty_at_thin_ptr(_sized)`, `syn_bsize_at_thin_ptr_sized`, `syn_align_at_thin_ptr`;
  `syn_pmeta_pres f` (maps that keep the kind and the metadata, `syn_pmeta_pres_sized`),
  hypothesis of `syn_bincl_at_thin_ptr_map`.
- `typing/lpath.v`: `pctx_size` of a pointer step is `syn_bsize` of the pointer;
  **`PctxSized K`** (the pointees of the pointer steps of `K` are sized; instances by
  structure, solved by computation for concrete contexts; `pctx_sized_app`,
  `pctx_sized_split`); the retyping lemmas (`pctx_root_layout`, …) and the strong writes
  (`pctx_wty_strong`, `pctx_wty_moved_strong`, `wp_vplace_wacc_own`) take the equality of
  the kinds `syn_kind 𝔅' = syn_kind 𝔅` (by computation for concrete types).
- `Sized` (or `PctxSized`) hypotheses on the lemmas that convert between pointer values and
  thin place nodes (§3.5): `cbytes_at_thin_ptr`, `cbytes_uniq_bor`, `bytes_grd_at_thin_ptr`, the
  value/place conversions (`tctx_own_to_oplace`, `tctx_vplace_unfold_own`,
  `type_uniq_to_vplace_instr`, …), the deep unfold rules, `type_borrow_place_instr`,
  `type_read_place_instr` and `type_share_place_instr` (`PctxSized K`), the box and
  `&shr` subtyping rules, the `pcell` and `PPtr` rules of a generic `ty`,
  `null_niche_bsize`.

Deviations:
- `bytes_own` (the bytes of a *place* and of a sized value) keeps the static MiniRust type;
  the value-dependent bytes are the separate `vbytes_*`, used by the pointer types (only
  `own_ty` in S2; `&shr` in S3, `&uniq` in S4). A slice is never a place in S1–S7 (§3.5),
  so this keeps the place layer unchanged.
- `own_ty` is switched to the value-dependent bytes already in S2 (design: S5), since its
  sharing predicate is used by the shared views (`shr_pctx_view`); this is what needs
  `PctxSized` in the read and share rules.
- The validity extent `ty_vrange` (not in the design) records the length of a fat pointer.

## Outcome: S3 (`&shr [T]`)

Implemented on branch `s3-shr-slice`, merged into `memory-model`.

- `typing/shr_bor.v`: `&shr{κ} ty` is at `ptr_valid_range x.1 (ty_vrange ty x.2)` and its
  bytes are `shr_ty_own κ n ty l x := vbytes_shr κ n ty l x` (`shr_ty_own_sized`,
  `shr_ty_gho_vvalid`; `shr_ty_gho_valid` takes `Sized`). The rules of a sized referent
  are unchanged; `shr_bor_gho_view` (the shared view of a place, `place_pshr.v`) takes
  `Sized`.
- `typing/slice.v`: `list_to_array`, `array_ty_shr_slice`, `array_ty_pers_slice`, and the
  rules
  - `type_unsize_shr_instr`: `p ◁ᵥ &shr{κ} (array_ty n ty)` gives, by
    `MkTuple [p; MLit (VInt n)]`, `&shr{κ} (slice_ty ty)` at `(l, array_to_list xs)`;
  - `type_slice_len_instr`: `Proj 1 p` is the length, a `usize`;
  - `type_slice_borrow_instr`: `slice_elem p q (syn_bsize 𝔄)` (`Proj 0 p` offset by `q`
    elements, no check) gives `&shr{κ} ty` at `(l +ₗ i * syn_bsize 𝔄, x)`, with the
    precondition `∃ x, xs !! Z.to_nat i = Some x` in the transformer (D12).
- `typing/examples/slice.v`: `second_type` (`let s: &[i32] = a; (s.len(), s[1])` for
  `a: &[i32; 3]`).

Deviations:
- `type_unsize_shr_instr` has the side condition `n = 0 ∨ 0 < ty_bsize ty`: the length of
  a fat pointer must be in the range of the addresses (`ty_vrange`), which follows from the
  validity of the bytes of the array unless its elements are zero-sized.
- No `slice_subtype`/`slice_mapₛ`: the subtyping of `&shr` takes `Sized` pointees (S2), so
  a subtyping of slices would not be usable through a reference yet.

## Outcome: S5 (`Box<[T]>`)

Implemented on branch `s5-box-slice`, merged into `memory-model`.

- `typing/own.v`: **`own_blk n ty x := if syn_sized 𝔄 then n else ty_vsize ty x`** (D9), with
  `own_blk_sized`, `own_blk_unsized`, `own_blk_same`. `own_ty n ty` owns
  `freeable_sz (own_blk n ty x.2) (ty_vsize ty x.2) x.1`: the whole block for a slice, whatever
  `n`. The box lemmas of a sized pointee rewrite with `own_blk_sized` (no new hypothesis: they
  already had `Sized`).
- `typing/slice.v`: notation `own_slice ty := own_ty 0 (slice_ty ty)`;
  `array_ty_own_slice`, `slice_ty_vsize`, `slice_ty_vsize_array`, `own_blk_slice`; the rules
  - `type_unsize_own_instr`: `p ◁ᵥ own_ty m (array_ty n ty)` with `m = ty_bsize (array_ty n
    ty)` (the box owns its whole block) and `n = 0 ∨ 0 < ty_bsize ty` (as for `&shr`) gives,
    by `MkTuple [p; MLit (VInt n)]`, `own_slice ty` at `(l, array_to_list xs)`;
  - `type_slice_len_own_instr`: `Proj 1 p` is the length (the box stays);
  - `type_slice_load_own_copy_instr`: for `Copy ty`, `Load (ty_mty ty) (slice_elem p q
    (ty_bsize ty))` reads the element at a runtime index in bounds (precondition `∃ x, xs !!
    Z.to_nat i = Some x`), the box unchanged (through `gcont_sub_view` on the array's bytes);
  - `type_delete_own_slice_instr`: `new_delete.delete [Proj 1 p * #(ty_bsize ty);
    #(ty_align ty); Proj 0 p]` frees the block, with the elements resolved (`resolve E L ty Φ`;
    the transformer gets `Forall (λ x, Φ x π) xs`).
- `typing/examples/slice.v`: `second_box_type` (`let s: Box<[i32]> = b; (s.len(), s[1])`,
  then `drop(s)`, for `b: Box<[i32; 3]>`).

Deviations:
- Element access is a direct `Copy` read from the box, not through a shared reborrow: a value-
  level `&shr` reborrow of a box needs a blocked box (a place), and slices have no places
  before S8. A reborrow is possible today only before unsizing (share the array place, then
  `type_unsize_shr_instr`).
- No allocation rule of a slice box: a `Box<[T]>` is made by allocating and initialising an
  array box (the existing rules) and unsizing it.

## Outcome: S6 (raw slice pointers)

Implemented on branch `s6-raw-slice-ptr`, merged into `memory-model`.

- `prophecy/syn_type.v`: `ptr_meta` and `meta_kind` moved before `syn_type`;
  `pm_kind pm` (the kind of a metadata); the constructor **`rptrₛ (k: meta_kind)`** with
  model `thin_ptr * ptr_meta` (all three interpretations, `vπ`/`syn_abstract` the identity, no
  prophecy variables), `syn_meta (rptrₛ k) = plain_meta (ptr_mty k)`, and `syn_val x := if
  pm_kind x.2 = k then ptr_val x.1 x.2 else None` (a valid address, and a length in the range
  of `usize`); `syn_mty_wf`, `syn_val_wf` extended.
- `typing/rptr.v` (new): `rptr_ty k : type (rptrₛ k)` (a plain type owning nothing;
  `rptr_copy`, `rptr_send`, `rptr_sync`, `rptr_resolve`); `pm_len`, `syn_val_rptr`,
  `own_ty_unsized_gho` (for an unsized pointee the block parameter of `own_ty` is irrelevant);
  the rules
  - `type_unsize_rptr_instr`: `p ◁ᵥ ptr_ty` gives, by `MkTuple [p; MLit (VInt n)]`, `rptr_ty
    MKLen` at `(l, PMLen n)` (for `n` in the range of `usize`);
  - `type_rptr_len_instr`: `Proj 1 p` is `pm_len x.2`;
  - `typed_pptr_from_own_slice`: `p ◁ᵥ own_ty n (slice_ty ty)` gives, by `GhostOp`, `p ◁ᵥ
    rptr_ty MKLen` at `(l, PMLen (length xs))` and `points_to_ty (slice_ty ty)` at `(l, xs)`;
  - `typed_pptr_to_own_slice`: `PPtr2Own [ptr; perm]` with the precondition `l = l' ∧ pm =
    PMLen (length xs)` gives `own_slice ty` at `(l, xs)` (the design's rule).
- `typing/examples/slice.v`: `raw_len_type` (unsize a `Box<[i32; 3]>`, split it into the raw
  pointer and the permission, read the length from the raw pointer, rebuild the box, free it).

Deviations:
- `points_to_ty` is unchanged (`tracked_ty (own_ty (ty_bsize ty) ty)`): with `own_blk` (S5) the
  block parameter is irrelevant for a slice, so `points_to_ty (slice_ty ty)` already owns the
  whole block; no `own_ty 0` variant was needed.
- `ptr_ty : type thin_ptrₛ` stays the thin raw pointer; `rptr_ty MKThin` is isomorphic to it, but
  no conversion rule was added (no use yet).
- Only `from_own`/`to_own`: the `PPtr` borrow rules for slices (`borrow` to `&shr [T]`,
  `borrow_mut` to `&uniq [T]`) are not added; `borrow_mut` needs S4, and `borrow` follows
  `typed_pptr_borrow` (the sharing predicate of the permission is that of `&shr [T]`) and
  can be added with S4. Nor is an unsizing of permissions (`points_to_ty (array_ty n ty)` to
  `points_to_ty (slice_ty ty)`): the unsizing is done on the box, before `from_own`.

Check of the `Sized` hypotheses of S1–S3: each of the 98 `Sized`/`PctxSized` instance binders
of the lemmas of `typing/` (outside `type.v`, `own.v`, `bytes_layout.v` and `slice.v`) was
deleted on its own and the lemma re-checked: every proof uses its hypothesis (e.g. the
`Sized ℭ` of `type_share_vplace_pshr_root` is needed by a lemma it applies), so none was
removed.

## Status: S4 and S7 not implemented (superseded)

*Both are now implemented: S4 as V5b ("Outcome: V5b"), S7 in "Outcome: S7".*

S1–S3, S5 and S6 are merged; S4 (`&uniq [T]`) and S7 (`PCell<[T]>`) are not started. What they need, as found while doing S2–S3:

- **S4.** The body of `&uniq{κ} ty` is the place machinery of `uniq_util.v`: its contents
  are the leaf contents of a place (`leaf_contents`, `leaf_owned_b`), whose bytes are
  `cbytes ty x l := bytes_own ty l x`, at the *static* MiniRust type. A slice is never a
  place (§3.5), so `&uniq{κ} (slice_ty ty)` is uninhabited as it stands. S4 needs a
  value-dependent leaf content for the root leaf of a borrow (`vbytes_own`, with the fixed
  length of §4.5), and `uniq_ty`'s validity at `ty_vrange` (which, as for `own_ty` in S2 and
  `&shr` in S3, adds `Sized`/`PctxSized` hypotheses to the place lemmas through `PUniq`).
  The split of the body at a runtime index (`type_slice_borrow_mut_instr`) then follows
  `type_borrow_place_instr` with the list split `take i ++ x :: drop (S i)`.
- **S7** (optional, D15) as designed in §4.7.

S4 is now planned on top of the variable-length indexing places: §8.9.

## Outcome: §9 (bounded array lengths)

Implemented on branch `array-len-bound`, merged into `memory-model`. As designed in §9.

- `typing/array.v`: `Class ArrayLen n := Z.of_nat n < int_modulus usize`, `int_modulus_usize_ge`
  (`256 ≤ int_modulus usize`), `array_len_small` with a hint (literal lengths below 256 are
  solved by `lia`), `array_len_range`, `array_len_of_range`; `array_ty n ty` and every array
  lemma and rule take `` `{!ArrayLen n} ``.
- `typing/type.v`: `pm_valid` (moved from `bytes_layout.v`), `ty_vvalid ty l x` with
  `ty_vvalid_sized` (an equality), `ty_vvalid_unsized`, `ty_vvalid_range`, `ty_vvalid_same`,
  `ty_vvalid_abstract`, `ptr_val_vvalid`. Deleted: `pm_ext`, `ty_vrange`, `ty_vrange_same`,
  `ty_vsize_vrange`, `ty_vrange_sized`, `ty_vrange_abstract`, `ptr_val_vrange`. `own_ty`,
  `&shr` and `vbytes_grd` record `ty_vvalid`.
- `typing/slice.v`: `slice_ty_vvalid`, `slice_ty_vvalid_len` (every slice behind a pointer
  has an `ArrayLen` length), `slice_ty_vvalid_array` (replaces `slice_ty_vrange_array`);
  `vbytes_grd_slice_array` is now an equivalence without the pure conjunct;
  `type_unsize_shr_instr` and `type_unsize_own_instr` take `` `{!ArrayLen n} `` and no longer
  have the side condition `n = 0 ∨ 0 < ty_bsize ty`. The examples (`typing/examples/slice.v`)
  lost its proofs.


## Outcome: V1 (slice places: syntax and interpretation)

Implemented on branch `v1-slice-places`. No new typing rule; every existing rule and
example builds. As designed in §8, with the deviations below.

- `typing/slice_ty.v` (new, below `ltype.v`): `array_ty`, `ArrayLen`, `slice_ty` and the
  slice bytes lemmas (moved from `array.v`/`slice.v`); `parray_to_list`, `parray_set` (a
  list as a `plist` over `replicate n`) and their laws.
- `typing/array.v`, `typing/examples/array.v`: the notations renamed `ArrayFieldsLty`,
  `PFieldIndex` (VD3).
- `typing/lstate.v`: `prfn_struct (sliceₛ 𝔅) := list (…)`.
- `typing/ltype.v`: `plen`, `px_len`, `px_ok`; `SliceLty`, `ArrayLty`, `ConcatLty`,
  `AsSliceLty` in `lty`, `lty_ind'` and every fixpoint; the nodes `elems_node`,
  `slice_node`, `array_node`, `concat_node`, `asslice_node` (§8.4; `Uniq` mode: `cpd_own`
  of the node at `Owned 0`; `lty_view`, `lty_vown`: `False`); `pat_nth`; `lty_feq`;
  `elem_bytes_unblock`, `slice_bytes_unblock`, `ltype_owned_bytes_unblock_gen` (the bytes of
  a simple array viewed as a slice, element by element, as the struct of its elements).
- `typing/lpath.v`: `PConcatL`, `PConcatR`, `PElem`, `PAsSlice` in `pctx` and every fixpoint;
  `prfn_list`, `lty_sshape`, `pctx_sstep`, `pctx_swf`, `pctx_noslice` (class
  `PctxNoSlice`), `pctx_lft_hole`, `px_expr`, `syn_vbsize`; `ltype_own_plug` and
  `pctx_own_valid` through the slice steps; `ltype_own_concat_l`/`_r`, `ltype_own_elem`,
  `ltype_own_asslice`; the tactics `pctx_set_slice`, `pctx_set_slice_len`.
- `typing/pctx_acc.v`: `pctx_acc_concat_l`/`_r`, `pctx_acc_elem`, `pctx_acc_asslice`;
  `pctx_ptrs` through the slice steps.

Deviations from §8:

1. **The folded-type equations are not in the interpretation.** `concat_node` does not
   require `lty_fold l = lty_fold r` and `asslice_node` does not require
   `lty_fold lt = slice_ty ty` (nor does `lty_vin`): with a hole in a part, the equation
   mentions the type of the hole, which `pctx_own` (independent of the hole) cannot state, so
   `ltype_own_plug` would fail. The equations are conditions of simplicity instead (they are
   only needed to fold): `lty_simple (AsSliceLty n ty lt) = lty_esimple lt ∧ lty_fold lt =
   slice_ty ty`, `lty_esimple (ConcatLty l r _)` includes `lty_fold l = lty_fold r`; and
   `lty_feq` for `imp_unblockable_blocked_dead`.
2. **`lty_simple` of `SliceLty`, `ArrayLty`, `ConcatLty` is `False`** (a slice place is not
   folded on its own: its folded type is unsized); `lty_esimple` (mutual with `lty_simple`)
   is "a slice place of simple elements". So `ltype_owned_unblock_fold` keeps its statement;
   its slice part is `slice_bytes_unblock` (for every `ty` with `lty_fold lt = slice_ty ty`,
   per element, which avoids the injectivity of `slice_ty` up to a conversion lemma,
   `elem_bytes_unblock_slice_eq`, and the case `n = 0`, whose `array_ty 0 ty` has no lifetime
   of `ty`).
3. `PElem w K` carries a default element `w` (as `PSum`); `lty_rfn (ArrayLty n lt)` and
   `pctx_rfn (PElem w K)` keep the elements beyond the `n`-th as `PlaceIn` (so that refinements
   have the lengths of the values, and `lty_rfn_plug` stays an equation).
4. **Well-formed slice steps** (`pctx_swf`): the part of a split slice or the slice of an
   array that contains the hole is itself a slice step (`pctx_sstep`; the hole is never a
   whole sub-slice, VD4), and the other part of a split is a slice constructor
   (`lty_sshape`, not a leaf at a slice type). They are part of `pctx_owned`, `pctx_noshr`,
   `pctx_noderef`, `pctx_read` and `pctx_in`; without them the refinement of a part cannot be
   recovered from the list of the whole.
5. `pctx_simple` of a slice step is `False`: no slice place below a unique borrow yet (V4
   needs a condition on the type of the hole, deviation 1).
6. **No slice step below a shared reference or a resolved unique borrow** (`pctx_read
   (PShr κ K) = pctx_noslice K`): the shared views of slice steps (V3) need the equations of
   deviation 1. `shr_pctx_view` takes `pctx_noslice K`.
7. `pctx_nosum` is `False` on slice steps: no strong (type-changing) write below a slice step
   (`pctx_retype` drops the layer).
8. `pctx_ulft (PUniq κ K) lt := ty_lft (lty_fold (UniqLty (pctx_plug K lt) κ)) ⊓ pctx_ulft K
   lt` (the same lifetime without slice steps): the folded type of a split slice is that of
   its left part, so it need not have the lifetimes of a hole in the right part.
9. `pctx_expr` of `PConcatR l K (VariableLength p)` adds `of_val v * #sz` for the value `v` of
   `p` (equal to `p` for a path that is a value), so that it is closed.
10. `asslice_node` owns the `struct_pad` of the array (its alignment).
11. Dropping a place with a slice place leaks its memory (`lty_freeb` is `false`).

New side conditions on existing lemmas and rules:

- `pctx_get_set`: `pctx_in K x`.
- `pctx_rfn_rsv`, `pctx_rfn_rsv_mono`, `pctx_vrfn_rsv_mono`, `pctx_rfn_den`, `pctx_vin_in`:
  `pctx_swf K`.
- `pctx_own_valid`, `pctx_ptrs_valid`, `pctx_vptrs_valid`: the hole is sized
  (`syn_sized 𝔅`); `wp_vplace_racc`, `wp_vplace_racc_noshr`, `wp_vplace_racc_ores`,
  `type_read_place_instr`: `` `{!Sized 𝔅} `` (the read leaf).
- `pctx_nblk_retype`, `pctx_nrc_retype`, `lty_nrc_plug_retype`, `lty_nblk_plug_retype`:
  `pctx_nosum K`; `pctx_simple_retype` is one direction.
- `lty_lft_plug`, `pctx_ulft_incl`: `pctx_lft_hole K`; `pctx_ulft_fold`: `pctx_noshr K`.
- `shr_pctx_view`: `pctx_noslice K`; `wp_pshr_hole`, `wp_pshr_open`, `wp_pshr_open_root`,
  `type_case_vplace_pshr_root`, `type_case_vplace_pshr`, `type_case_oplace_pshr`,
  `wp_vplace_racc_pshr`, `wp_vplace_racc_pshr_root`, `wp_vplace_racc_res`,
  `wp_vplace_racc_res_root`, `type_share_vplace_pshr`, `type_share_vplace_pshr_root`,
  `type_share_vplace_res`, `type_share_vplace_res_root`: `` `{!PctxNoSlice K2} ``; the
  instances `PctxRead (PShr κ K)`, `PctxRead (PResUniq κ K)`: `PctxNoSlice K`.
- `pctx_acc_uniq_cpd`: `pctx_noshr K`; `imp_unblockable_blocked_dead`: `lty_feq lt`.

## Outcome: V2 (owned indexing)

Implemented on branch `v2-owned-index`: `typing/place_slice.v` (new, after the place files)
and the example `typing/examples/slice_index.v`.

Rules (all `tctx_incl`, for an owned place `p ◁ₗown{m} pctx_plug K …` with
`K: pctx (arrayₛ n 𝔄) 𝔅`, `` `{!PctxOwnedPath K} ``, `` `{!ArrayLen n} ``; the place value is
unchanged, so every transformer keeps it):

- `tctx_oplace_array_to_slice` / `tctx_oplace_slice_to_array`: `OfTy (array_ty n ty)` ⇄
  `AsSliceLty n ty (SliceLty ty)` (identity).
- `tctx_oplace_split_path`: `AsSliceLty n ty (pctx_plug Ks (SliceLty ty))`, `pi ◁ᵥ int_ty usize`
  ⇒ `AsSliceLty n ty (pctx_plug Ks (ConcatLty (SliceLty ty) (SliceLty ty) (VariableLength pi)))`,
  with `λ post '-[a; i], λ mask π, Z.to_nat i ≤ length (pctx_get Ks (array_to_list (pctx_get K a.1.2)))
  ∧ (px_len (VariableLength pi) = Z.to_nat i → post -[a] mask π)` (VD1 (a)).
- `tctx_oplace_split_const`: the same at `ConstLength k`, precondition `k ≤ length …`.
- `tctx_oplace_join_path`: the converse of `split_path`; gives back `pi ◁ᵥ int_ty usize` with
  model `Z.of_nat (px_len (VariableLength pi))`.
- `tctx_oplace_join_const`: the converse of `split_const` (identity).
- `tctx_oplace_subslice_to_array`: `SliceLty ty` ⇒ `ArrayLty k (OfTy ty)` (at the hole of
  `Ks`), precondition `length (pctx_get Ks …) = k`; `tctx_oplace_array_to_subslice`: back,
  unconditional.
- `tctx_oplace_change_hole_gen` (helper, general): change the hole `lt` of an owned context
  into `lt'` (same `lty_size`, `lty_nrc`), given a conversion of the ownership that may use a
  precondition `P` on the model of the hole and of the rest of the context, and yields a pure
  fact `R` from which the new rest of the context is built.

The example: `Box<[i32; 3]>`, index `i` (`i < 3`): array → slice, split at `i`, split the
right part at 1, its left part → `ArrayLty 1`; the element is the hole of
`POwn 12 (PAsSlice 3 i32t (PConcatR (SliceLty i32t) (PConcatL (PElem 0 PHole) (SliceLty i32t)
(ConstLength 1)) (VariableLength vi)))` at `vx +ₗ vi * #4` (`Kel_vexpr`), read with
`type_read_place_instr` (value `array_to_list a !!! Z.to_nat i`) and written with
`type_write_place_instr`; folded back in reverse; final model
`parray_set 3 a (<[Z.to_nat i := v]> (array_to_list a))`. The file compiles in about 30 s.

Deviations:

1. **The rules act at the array node, not at an arbitrary hole.** `pctx_swf` (V1 deviation 4)
   forbids a hole that is a whole sub-slice directly under a slice step, so a rule
   "rewrite the sub-slice at the hole of `K`" cannot be stated with `K` ending in slice
   steps. The rules rewrite instead `AsSliceLty n ty (pctx_plug Ks lt)` at the hole of an
   ordinary owned context `K`, with `Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)` a path of `PConcatL`/
   `PConcatR` steps only (`pctx_concats Ks`). Slices nested otherwise (under `PElem`, or
   below a box inside a slice) are not covered. (Superseded: the rules now act at any hole of
   an owned context, see "Outcome: owned indexing at any hole".)
2. The rules are `tctx_incl` (no instruction): the path of a `VariableLength` is evaluated
   purely (`eval_path`, `px_len`); `split_path` consumes `pi ◁ᵥ int_ty usize` (its ownership
   gives `px_ok`), and `join_path` gives it back.
3. Preconditions are stated in the transformer and recovered with `proph_obs_sat`
   (`tctx_oplace_change_hole_gen`).
4. In the example, `PctxRead`, `PctxOwnedPath`, `PctxSized` of the element context are local
   instances proved by `done`: the V1 instances of the slice steps have non-class premises
   (`pctx_sstep`, `lty_sshape`), so type-class search does not find them.

New side conditions: `pctx_concats Ks` (decidable by `done` for concrete paths) and
`PctxOwnedPath K` (owned only; shared/unique are V3/V4). No existing statement changed.

## Outcome: V3 (shared indexing)

Implemented on branch `v3-shared-index`. Example 2 is `get_at_type` in
`typing/examples/slice_index.v`; example 1 no longer needs local instances.

**Shared views of the slice steps** (`place_pshr.v`):

- `shr_view` holds the bytes at the value-dependent MiniRust type (`vbytes_shr`). For a
  sized type this is `bytes_shr` (`shr_view_sized`). So `shr_bor_gho_view` and
  `shr_bor_gho_of_view` hold for every type, slices included (no `Sized` premise).
- The guard of the bytes of a slice cannot be split into guards of sub-slices (`fv_sub`
  has no sub-arrays). So the shared view of a node of the place is `node_view`:
  - the `shr_view` of its folded type, or, for a slice node,
  - the views of its elements (`slice_view`, at the stride of the element), for every
    element type of which the folded type is the slice.

  `node_view_intro` builds it from the `shr_view` of a slice (the element guards come from
  the array guard, `bytes_grd_array_elems`), and `slice_view_take_drop` splits it.
- `shr_pctx_view` covers all four slice steps:
  - `PConcatL`/`PConcatR`: take/drop of the element views;
  - `PElem`: the element;
  - `PAsSlice`: the array's view as the slice of its elements (`shr_view_array_slice`).

  It now takes `pctx_in K y` and `pctx_feq K lt`, and gives a `node_view` of the hole;
  `node_view_sized` turns it back into a `shr_view` for a sized hole.
- **Fold equations: in `lty_vin`.** `lty_vin (ConcatLty l r _)` includes
  `lty_fold l = lty_fold r`, and `lty_vin (AsSliceLty n ty lt)` includes
  `lty_fold lt = slice_ty ty`. As a result:
  - `lty_vin_plug` has a third part, `pctx_feq K lt` (the equations along `K`, with the hole);
  - `pctx_feq_fold` and `lty_vin_plug_change` keep it when the hole is changed for one with
    the same folded type.

  The view `ShrLty` carries them, so no rule statement needs them.
- `pctx_read (PShr κ K) = pctx_swf K`: `PctxNoSlice` below a shared reference is replaced by
  the new class `PctxSwf`. It is kept below a resolved unique borrow (VD4).
  - `pctx_read_app_shr` now gives `pctx_swf`.
  - `pctx_read_app_res` takes `pctx_noshr K1`.
- **Fat root.**
  - `pctx_vexpr (PShr κ K) e = pctx_expr K (shr_root_expr 𝔄 e)`, where `shr_root_expr` is
    `Proj 0 e` for a slice referent (`syn_kind`) and `e` otherwise (`shr_root_expr_sized`).
  - `wp_pshr_open_root` has no `Sized` premise (a fat value, via `wp_shr_root_expr`);
    `wp_pshr_open_root_thin` is the thin form.
  - The read rule takes the class `PctxVSized K`: `PctxSized`, but a slice referent of a root
    `PShr` is allowed. It holds for every `PctxSized K` by an instance.
  - Nested `&shr` steps stay thin: the guarded pointer loads of `pctx_sguards` are thin.
  - The root conversion `s ◁ᵥ &shr{κ} (slice_ty ty)` ⇄ `s ◁ₗ ShrLty (SliceLty ty) κ` needed
    no new lemma: `tctx_ty_to_vplace`, `tctx_vplace_unfold_shr`, then
    `tctx_change_vplace_shr` with `K = PHole`.

**Rules** (`place_slice.v`, section `shr_rules`). They are pure changes of the view of the
root `p ◁ₗ ShrLty (pctx_plug K lt) κ`, at **any** hole of `K`: unlike V2, there is no
`Ks`/`AsSlice` restriction and no `PctxOwnedPath` condition. Each is a `tctx_incl`.

- `tctx_vplace_shr_array_to_slice` / `_slice_to_array`: `OfTy (array_ty n ty)` ⇄
  `AsSliceLty n ty (SliceLty ty)`.
- `tctx_vplace_shr_split_path`: `SliceLty ty`, `pi ◁ᵥ int_ty usize` ⇒
  `ConcatLty (SliceLty ty) (SliceLty ty) (VariableLength pi)`, with the VD1 transformer
  `Z.to_nat i ≤ length (pctx_get K a.1.2) ∧ (px_len … = Z.to_nat i → post -[a])`.
- `tctx_vplace_shr_split_const` (precondition `k ≤ length …`).
- `tctx_vplace_shr_join_path`: gives back `pi ◁ᵥ int_ty usize`, with model
  `Z.of_nat (px_len …)`. `tctx_vplace_shr_join_const`.
- `tctx_vplace_shr_subslice_to_array`: precondition `length … = k`.
  `tctx_vplace_shr_array_to_subslice`: unconditional.
- `tctx_vplace_shr_change_gen`: the general form, with a precondition.

**Type classes.** `Hint Extern` solves `pctx_sstep _` and `lty_sshape _` by computation, and
there are new `PctxRead` instances for the slice steps.

**Deviations and changed statements:**

1. `pctx_sized` requires the field of `PField`, the payload of `PSum` and the element of
   `PElem` to be sized: their shared views go through `shr_view`. Their instances have a
   `Sized` premise, solved by computation for concrete types.
2. `shr_view` uses `vbytes_shr` (see above). `wp_view_sacc` takes `Sized ℭ`.
   `shr_view_copy` gets `Sized` from `Copy` (`nocell_sized`: the slices have cells).
3. `wp_pctx_vptrs` takes `PctxNoShr K`; all its users had it.
4. The `PctxNoSlice K2` premises of the `&shr` lemmas (`wp_pshr_hole`, `wp_pshr_open(_root)`,
   the case rules, the share rules, the read accesses) are now `PctxSwf K2`.
   - The phase lemmas give a `node_view` of the hole.
   - Their pure premise has `pctx_feq K2 lt` as an extra conjunct.
5. `type_read_place_instr` and `wp_vplace_racc`: `PctxVSized K` instead of `PctxSized K`.
6. `array_ty_shr_slice`, `array_ty_pers_slice` and `array_mty_fv_sub` moved from `slice.v`
   to `slice_ty.v`. The shared views need them, and `slice.v` is above `place_pshr.v`.
7. The shared rules exist for the root form only. Below a box or a unique borrow
   (`K1[ShrLty …]`), only `type_change_vplace_shr_instr` changes views, without a
   precondition. The example only needs the root form.

## Outcome: V4 (indexing below `&uniq [T; n]`)

Implemented on branch `v4-uniq-index`: `typing/place_slice_uniq.v` (new, after
`place_slice.v`) and example 3, `replace_at_mut_type` in `typing/examples/slice_index.v`.

**Where the fold equations live: in the `Uniq` interpretation of `AsSliceLty`.** Folding a
compound place back for the lender of a unique borrow (`cpd_contents_eager`) needs it to be
simple (`lty_simple`). Through slice steps, simplicity contains fold equations that involve
the hole: through `PElem`, for example, `slice_ty (lty_fold (K''[lt])) = slice_ty ty`. A
condition on the context alone (`pctx_simple`) cannot state them. The generic accesses only
change the hole for one of the same folded type, so the equations are kept once they hold.
They are therefore recorded where the slice place meets the borrow:
`ltype_own_cp _ (AsSliceLty n ty lt) (Uniq κ ξi) = ⌜lty_feq (AsSliceLty n ty lt)⌝ ∗ cpd_own …`.
This matches §8.4's intent of equations in the interpretation (in `Owned` mode they still
cannot be there, V1 deviation 1).
- `ltype_own_cp_uniq_cpd` is now `⊣⊢ ⌜lty_ufeq lt⌝ ∗ cpd_own …`. `lty_ufeq` is `lty_feq` for
  `AsSliceLty` and `True` otherwise; `ltype_own_cp_uniq_cpd0` is the equation for the other
  compound places.
- `pctx_acc_uniq_cpd` and `vroot_acc_uniq_cpd` keep the facts, using
  `lty_ufeq_plug_change` and `lty_usimple_plug`.

Two alternatives were rejected. (B) A new premise (the fold equations below each `PUniq`) on
`pctx_acc` and every generic rule would have changed many rule statements. (C) A dedicated
element rule would bypass the generic rules.

**Simplicity of the slice steps below a unique borrow.**
- `pctx_noshr (PUniq κ K) = pctx_usimple K ∧ pctx_noshr K`. `pctx_usimple K` is
  `pctx_simple K`, or `pctx_esimple K'` for `K = PAsSlice n ty K'`.
- `pctx_esimple` holds for concatenation steps whose other parts satisfy `lty_esimple`, ending
  at `PElem` followed by a simple context.
- `pctx_read (PUniq κ K)` uses `pctx_usimple` as well. New instances:
  `pctx_no_shr_uniq_asslice`, `pctx_read_uniq_asslice`, and a `Hint Extern` for
  `pctx_esimple`.
- `pctx_simple` itself is unchanged (`False` on slice steps). Slice steps are therefore
  allowed only for an array directly below a unique borrow: an array field of a struct below
  `&uniq` is not indexed this way.

**Lifetimes.** The folded type of a split slice is that of its left part, and that of
`AsSliceLty` is the array, which may have no element. So `pctx_ulft` and `pctx_alv` of
`PConcatR _ K _` and `PAsSlice _ _ K` add `ty_lft (lty_fold (pctx_plug K lt))`. This keeps the
composition lemmas (`pctx_alv_app`). The new `pctx_ulft_hole` (below no shared reference,
`ty_lft (lty_fold (K[lt])) ⊓ pctx_ulft K lt ⊑ ty_lft (lty_fold lt)`) replaces
`pctx_lft_hole` in `pctx_ulft_fold`. The unused lemmas `pctx_alv_owned` and
`pctx_ulft_owned` were removed (they no longer hold).

**Rules** (`place_slice_uniq.v`):
- `type_unfold_vplace_asslice_instr` / `type_fold_vplace_asslice_instr`:
  `OfTy (array_ty n ty)` ⇄ `AsSliceLty n ty (SliceLty ty)` at the hole of any
  `PctxNoShr`/`PctxVRoot` context, in any mode. Below a borrow they use
  `cpd_unfold_uniq` / `cpd_fold_uniq`; in owned mode, `array_slice_conv`. The own-rooted
  forms are `type_(un)fold_oplace_asslice_instr`.
- Below the root unique borrow `p ◁ₗ{κ} AsSliceLty n ty (pctx_plug Ks lt)` (`Ks` concats),
  each rule is `typed_instr … (Seq Skip Skip)`:
  - `type_uniq_asslice_split_path_instr`: VD1 transformer, consumes `pi ◁ᵥ int_ty usize`;
  - `type_uniq_asslice_split_const_instr`;
  - `type_uniq_asslice_join_path_instr`: gives `pi ◁ᵥ int_ty usize` back, with model
    `Z.of_nat (px_len …)`;
  - `type_uniq_asslice_join_const_instr`;
  - `type_uniq_asslice_subslice_to_array_instr` / `type_uniq_asslice_array_to_subslice_instr`.

  They are instances of `type_change_vplace_gen_instr` (`type_change_vplace_instr` with a
  consumed and a produced context and a precondition) and `vplace_conv_gen_uniq_asslice`.
  The latter switches the node of the compound body (`cpd_rebody`) at the same refinement:
  these slice places have the refinement of `SliceLty` (`lty_rfn_concat_slice`,
  `lty_rfn_array_ofty`). It converts the contents in `Owned 0` mode with the V2 lemmas.
  - Side conditions: `pctx_concats Ks`, `lty_simple` of the new place, and
    `pat_blk_lfts (lty_pat …) = []` of the new place (no blocked leaf; by computation).

**Example 3** (`replace_at_mut_type`):
- `&mut [i32; 3]` as `b ◁ₗ{κ} …`, unfolded, split at `i`, then at 1, then `ArrayLty 1`.
- The element is read and written at `b +ₗ i * #4` (`Kuniq_vexpr`) with
  `type_read_place_instr` / `type_write_place_instr`, folded back in reverse, and the borrow
  is returned.
- Spec: for `i < 3`, the returned borrow's current value is `<[Z.to_nat i := v]> xs` (as
  `array_to_list`), its future is that of the argument, and the read value is
  `xs !!! Z.to_nat i`.
- The file compiles in about 100 s.

**Other changed statements.**
- `cpd_unfold_uniq` takes `lty_ufeq lt`.
- `share_view_uniq_cpd` takes `lty_is_cpd0`.
- `pctx_sized`: unchanged since V3.

## Outcome: V5a (value-dependent root bytes of unique borrows)

Implemented on branch `v5-uniq-slice`. Infrastructure only: `&uniq{κ} (slice_ty ty)` is not
yet used by any rule (V5b), and nothing changes for sized types (every example builds
unchanged).

**Decision 1: only the root of the body of a unique borrow is value-dependent.**
(`typing/uniq_util.v`)
- `rbytes ty x l := vbytes_own ty l x`: the bytes of the root of a borrow, at `ty_vmty`.
  - `rbytes_sized`: it is `cbytes` for `Sized 𝔄`.
  - `cbytes_rbytes`: the bytes of a place are always root bytes, without a premise. An
    unsized type has no bytes at its static MiniRust type (`bytes_own_unsized`; in
    `own.v`, `bytes_own_vbytes`).
  - Also `rbytes_same`, `rbytes_aligned`, `rbytes_fval`, `rbytes_fval_some`.
- `rfbytes` (as `fbytes`): `rbytes_rfbytes`, `rfbytes_rbytes`, `rfbytes_same`,
  `rfbytes_thin_ptr`, `fbytes_rfbytes` (free), `rfbytes_sized`.
- `rblocked_owned` (as `blocked_owned` at `m = 0`, giving back `rfbytes`) and
  `leaf_root_b` (as `leaf_owned_b 0`): `rblocked_owned_intro`, `blocked_owned_rblocked`,
  `rblocked_owned_sized`, `rblocked_owned_iff`, `leaf_owned_root_b` (free),
  `leaf_root_b_sized`.
- `leaf_contents` (and so `uniq_gbody`, `cpd_contents`, `uniq_lender`) uses `leaf_root_b`;
  `uniq_payload` holds `rbytes`. `own.v`: `ty_vmty_fval`, `vbytes_own_fval`,
  `vbytes_own_fval_some` (from the WIP of the abandoned attempt).
- The place leaves keep the static `cbytes`: `OfTy` in `Owned` mode, struct/enum fields,
  `ofty_owned`, `leaf_owned`, `leaf_node`, `blocked_owned`.
- **Why the first choice failed.** The first attempt made `cbytes` value-dependent
  everywhere. That fails at the struct and enum field lemmas (`fields_ofty_own`,
  `bytes_own_struct`, `struct_ofty_unfold_own`, …). They relate the field leaves to the
  static bytes of the parent (`struct_mty` of the static field types). A field could then
  be a slice with value-dependent bytes, which the parent's static layout cannot describe.

Two conversions cover all the uses:
- place → root is free (`cbytes_rbytes`, `fbytes_rfbytes`, `leaf_owned_root_b`);
- root → place needs `Sized 𝔄` (`rbytes_sized` etc.).

**Changed statements (`cbytes`/`fbytes` → `rbytes`/`rfbytes`, root lemmas of
`uniq_util.v`).** `uniq_payload_cell`, `uniq_payload_intro(_later)`, `uniq_payload_run`,
`uniq_payload_force`, `uniq_payload_map`, `leaf_contents_unblock(_at)`, `uniq_gbody_thin_ptr`,
`uniq_body_thin_ptr`, `uniq_body_acc`, `uniq_body_acc_keep`, `uniq_lender_unblock`,
`uniq_lender_settle`, `alloc_uniq_body`, `uniq_gbody_map`, `uniq_body_transform_gen`,
`uniq_body_transform`, `uniq_body_transform_lazy` (the `BackB` maps of the transforms are
on `rfbytes`). `gmb_lend_uniq` (`gmb_uniq.v`): its interface `Hc`, `Hb`, `Hpz` is on
`rbytes`/`rfbytes`; the toy instance of `gmb_uniq_tests.v` is `rfbytes`.

**New `Sized` premises.** Where possible they are derived from facts already present.
- `resolve_uniq_body`, and `ty_share` of `uniq_ty`: derived from `ptr_valid_range l
  (ty_bsize ty)` (`ptr_valid_range_Sized`).
- `cpd_unfold_uniq`: derived from `lty_is_cpd lt ∧ lty_simple lt` (the new
  `lty_cpd_simple_sized`).
- `type_write_place_instr`: derived from the written value (`val_cells_wf` and the new
  `val_wf_sized` of `type.v`).
- `type_memcpy_copy_place_instr`: derived from `Copy` (`nocell_sized`).
- `ltype_owned_leaf_node` needs no premise: it is now proved from
  `ltype_owned_bytes_unblock`.

Statements that get a new `` `{!Sized _} `` premise:
- `leaf_contents_guarded`, `cpd_contents_payload` (`uniq_util.v`);
- `vplace_leaf_acc` (`place_deep.v`);
- `wp_vplace_wacc_same` (`Sized 𝔅`), `wp_vplace_wacc` (`Sized 𝔅'`, the new type)
  (`place_write.v`);
- `type_memcpy_move_place_instr` (`Sized 𝔅`) (`place_memcpy.v`);
- `pcell_lend_uniq`, `uniq_body_open`, `pcell_lend_open` (`pcell.v`).

**Decision 2: replacing a borrow over `𝔄` by one over `𝔅` without injectivity.**
- `uniq_gbody_map_dep` and `uniq_body_transform_dep` are `uniq_gbody_map` and
  `uniq_body_transform_gen` without `Inj eq eq fp`.
- Instead, the ghost part of the way back (`BackG`) also gives, for the final value `y1`
  of the new borrow, the dependency fact `∀ ξl, fp ∘ vπ y1 ./ ξl → vπ y1 ./ ξl`. With it,
  the relation of the old refinement is obtained from that of the new one by
  `proph_eqz_constr_refl`.
- `uniq_gbody_map` and `uniq_body_transform_gen` keep their statements. They are the
  corollaries for an injective `fp` (`proph_dep_destr`).
- For V5b, with `fp = plist_of_list_n n`:
  - the fact holds as soon as `length y1 = n`, since `vπ y1 π` has the length of `y1`
    for every `π`, and `plist_of_list_n n` is injective on lists of length `n`;
  - the length is known in `BackG` from `ty_fval y1 = Some w'` and the residue `RB w' w`
    of `BackB`;
  - `BackB` needs the fixed length anyway, to turn the slice bytes back into array bytes
    (§4.5).
- **Why the first choice failed.** Generalising `uniq_gbody_map` to "`fp` injective on the
  reached values" does not work: the injectivity is used through `proph_dep_destr`, on the
  prophecies `vπ y` over all prophecy assignments, not on values. Without some dependency
  fact no such lemma can hold:
  - the old body must give its lender an equalizer `fp ∘ ζ :== vπ (fv y)`, from the new
    body's `ζ :== vπ y`;
  - for `fp` that forgets dependencies, the tokens of `fp ∘ vπ y` do not cover those of
    `vπ y`.

  The place representation cannot avoid this either: under `AsSliceLty` a slice has no
  whole-slice leaf whose refinement could be the new borrow's variable.

## Outcome: V5b (`&uniq [T]`)

Implemented on branch `v5b-uniq-slice-rules`: `typing/slice_uniq.v` (new, after
`place_slice_uniq.v`) and the example `elem_mut_type` in `typing/examples/slice.v`.

**The hang of the abandoned attempt.** The WIP that made the fixed length a parameter of the
body (`uniq_gbody κp ty pm`, `cpd_contents κp ty pm`, `rfbytes ty pm`, with `pm := syn_pmeta x₀`
the metadata of the value at the creation of the borrow) left two folds of `ltype.v`
(`cpd_own_unblock_fold`, `cpd_fold_uniq`) closing the body at the old metadata
`syn_pmeta x₀` with `uniq_gbody_triv_close` at the new value `x`. `iApply` then had to unify
`syn_pmeta x` with `syn_pmeta x₀` for an abstract `𝔄` (and the cells around it), which did not
terminate: the build ran for 9 h. The metadata is now derived first, from the place bytes of
the new value (`cbytes_pmeta`: a sized type has only `PMThin`, an unsized one no place bytes),
and rewritten. The same pattern was fixed in `uniq_restored_settle'` (`rfbytes_rbytes_pmeta`).

**The fixed length (§4.5, §8.9).** As in the WIP: the body of a unique borrow is at the
metadata of the value at its creation (`uniq_persγ`, `uniq_lender`, `cpd_own`: `syn_pmeta x₀`).
Its root bytes `rfbytes ty pm l fv` hold a value of that metadata, so every value given back to
the lender of a slice borrow has the length of the original. For sized types the metadata is
`PMThin` and nothing changes.
- `uniq_body_acc`, `uniq_body_acc_lazy`, `uniq_body_acc_drop`, `uniq_body_acc_static_tid`:
  the new value has the metadata of the old (`⌜syn_pmeta x1 = syn_pmeta x⌝`;
  `syn_pmeta_eq_sized` for a sized type).
- `uniq_persγ_retarget`, `uniq_pers_component_retarget`: `syn_pmeta x = syn_pmeta x'`.
- `rfbytes_sized`, `fbytes_rfbytes`, `blocked_owned_rblocked`, `leaf_owned_root_b`,
  `leaf_contents_intro`, `cpd_contents_eager(_leaf)`: at `syn_pmeta x₀` for any `x₀`;
  `leaf_root_b_owned`, `rblocked_owned_blocked`, `rfbytes_fbytes` (one direction, `Sized`).
- `leaf_contents_triv`: `⌜syn_pmeta x = pm⌝ ∗ uniq_payload …`.
- `cpd_rebody_gen` and the `cpd` rebody lemmas also return the witness `x₀`;
  `cpd_gbody_pin` takes the metadata.
- `vplace_conv_uniq_unfold_own` takes `` `{!Sized 𝔅} `` (its only user had it).
- `uniq_ty`: `⌜ty_vvalid ty l x0⌝` instead of `⌜ptr_valid_range l (ty_bsize ty)⌝`, and
  `vbytes_shr` instead of `bytes_shr`; `resolve_uniq_body` takes `ty_vvalid` and gives
  `vbytes_shr`. So `&uniq{κ} (slice_ty ty)` is inhabited.
- `uniq_gbody_map_dep`, `uniq_body_transform_dep`: the commutation of `fv` and `fp` with the
  prophecies is no longer a premise for all values; `BackG` gives it for the final value
  (`⌜∀ π, vπ (fv y1) π = fp (vπ y1 π)⌝`), as the dependency fact. A map from lists to arrays
  needs a default for the lists of other lengths, and only commutes at the lists of length `n`
  (which the final value has). The injective forms keep their statements.

**Rules** (`slice_uniq.v`):
- `type_unsize_uniq_instr`: `+[p ◁ᵥ &uniq{κ} (array_ty n ty)]`, `MkTuple [p; #n]`,
  `+[v ◁ᵥ &uniq{κ} (slice_ty ty)]`, with `` `{!ArrayLen n} `` and no size side condition;
  transformer `λ post '-[a], λ mask π, ∀ b, uniq_bor_current b = array_to_list
  (uniq_bor_current a) → uniq_bor_future a π = parray_set n (vπ (uniq_bor_current a)
  inhabitant) (uniq_bor_future b π) → post -[b] mask π`. The borrow is replaced
  (`uniq_body_transform_dep`, `fp := parray_set n _`, not injective; the dependency fact holds
  at the final value, of length `n`). Side conditions: `lctx_lft_alive E L κ` and
  `lctx_lft_incl E L (ty_lft (array_ty n ty)) (ty_lft ty)` (an array of no element has none of
  the lifetimes of its element; for a type without lifetimes this is `lctx_lft_incl_static`).
- `type_slice_len_uniq_instr`: `Proj 1 p` gives `Z.of_nat (length (uniq_bor_current a))`; the
  borrow is kept.
- `type_slice_borrow_mut_instr`: `+[p ◁ᵥ &uniq{κ} (slice_ty ty); q ◁ᵥ int_ty usize]`,
  `slice_elem p q (syn_bsize 𝔄)` (the address `Proj 0 p +ₗ q * #sz`), `+[v ◁ᵥ &uniq{κ} ty]`;
  transformer `λ post '-[a; i], λ mask π, is_Some (cur a !! Z.to_nat i) ∧ ∀ b, cur a !!
  Z.to_nat i = Some (cur b) → uniq_bor_future a π = <[Z.to_nat i := uniq_bor_future b π]>
  (vπ (cur a) π) → post -[b] mask π` (`cur := uniq_bor_current`). The slice borrow is consumed
  (as `IndexMut::index_mut`), its prophecy resolved to the current list with the final
  element at `i` (`uniq_body_transform_gen`, `fp b := <[i := b]> (vπ (cur a) _)`, injective
  for `i` in bounds). Side conditions: `Sized 𝔄`, `lctx_lft_alive E L κ`, and
  `∀ (x: ~~𝔄) π π', vπ x π = vπ x π'` (the plain types; by `done` for the integers).
- Helpers: `rbytes_slice_elems(_array)` (the root bytes of a slice, element by element, and
  the `struct_pad` of the array), `fields_array_bytes`, `syn_fval_slice_insert`,
  `big_sepL_insert_rest`, `parray_set_vπ`.

**Example** (`elem_mut_type`): `fn elem_mut(a: &mut [i32; 3], i: usize) -> (usize, &mut i32)
{ let s: &mut [i32] = a; (s.len(), &mut s[i]) }`. For `i < 3` it returns `3` and a borrow `e`
whose current value is `a[i]`, and the final value of `a` (as a list) is that of `a` with the
final value of `e` at `i`.

**Deviations from §8.9.**
1. **The rules are proved on the body of the borrow, not derived from slice places.** The
   design derives `type_slice_borrow_mut_instr` from a value-to-place conversion
   `s ◁ᵥ &uniq{κ} (slice_ty ty)` ⇄ `s ◁ₗ{κ} SliceLty ty`, rules 2–5 below the borrow, the
   generic borrow at the element, and a partial resolution of the slice place. That needs:
   (a) a `Uniq`-mode root `SliceLty` (today `lty_simple (SliceLty _)` is `False` and
   `cpd_unfold_uniq`/`cpd_contents_eager` need a sized simple compound, V1 deviation 2, V4):
   the leaf view of the contents of a slice node must give root bytes at the fixed length,
   so the slice node must record `length es = length x₀`, and every rebody lemma
   (`cpd_rebody_gen` and its users) must keep it; (b) the root forms of rules 2–5 at a
   `SliceLty` root (V4 has them at an `AsSliceLty` root only), with `pctx_usimple` for a
   slice step directly below `PUniq`; and (c) a partial resolution of a unique-borrow place
   whose unblocked leaves are resolved to their current values: `tctx_drop_vplace_uniq`
   requires all leaves blocked (`lty_blk_all`), because the prophecies of an unblocked leaf
   are not reserved. (c) has the same restriction as the direct rule (the current values of
   the other elements are part of the final value, so they must not depend on prophecies);
   (a) and (b) are the bulk of V4 again. The value-to-place conversion of `&uniq [T]` is
   therefore not provided.
2. **Plain elements** for `type_slice_borrow_mut_instr` (see the side condition).
3. The final value of the array in `type_unsize_uniq_instr` is stated with `parray_set n`
   and a fixed default (the components beyond the length of the final slice), since the
   length of a prophecy is only known once it is resolved.
4. `type_unsize_uniq_instr` takes `lctx_lft_incl E L (ty_lft (array_ty n ty)) (ty_lft ty)`.

## Outcome: slice follow-ups (step 1)

The "cheap" items of the approved order. Items 4 and 5 are on branch `slice-ptr-subtype`, item 3 on
branch `box-slice-as-array`; items 1 and 2 are not implemented, because each needs a design decision
(below).

**Item 1: `&uniq` unsizing without the default. Not done (design decision).**
*Decision (2026-11-07/08): item 1 stays (c), the `parray_set` default is kept.* Option (a) was
designed; its sound version (a1) needs observation-justified resolutions through the uniq and
place layers, and is deferred. The model, the obstacle and a staged plan are in
`design_docs/constrained-prophecies.md`.
The requested observation `⟨π, length (uniq_bor_future b π) = n⟩` cannot be derived for a fresh
borrow `b`. Its final value is the prophecy `(π (uniq_prvar x₀ ζi)).1` of an unresolved variable of
type `sliceₛ 𝔄` (any list). In `prophecy.v`, an observation is only produced by resolving a
variable (`proph_resolve`, `proph_resolve_reserved`): `proph_sat` leaves the unresolved variables
free, and nothing restricts the value a variable will later be resolved to. The fixed length of the
body (V5b) ensures that every value given back to the lender has the length `n`, so the length is
known once `b` is resolved, by dropping it (`fut = cur`), or by `type_slice_borrow_mut_instr`
(`fut = <[i := _]> cur`). But a borrow can be leaked, and then it is never resolved. For the same
reason there is no general lemma "a `&uniq [T]`'s final value has the length of its current value"
as an observation; the lender-side fact (V5b, `BackG`) is the available form. Options:
- (a) Constrained prophecy variables. `proph_intro` takes a predicate `φ` (inhabited) and gives
  `⟨π, φ (π ξ)⟩` at once, and every resolution of `ξ` must satisfy `φ` for all `π`. This changes the
  model of `prophecy.v` (log items carry `φ`, `proph_sat` picks values in `φ`) and the loan layer of
  `proph_bor.v` (`uniq_intro`, `proph_loan_intro`, the resolutions in `uniq_util.v`, which must prove
  `φ`; for slices, `length (vπ y π) = n` holds for every `π`).
- (b) Normalise the future in the model. `vπ (uniq_borₛ 𝔄)` would take the future to the metadata of
  the current value, e.g. by truncating or padding a list to `length x₀`. Then
  `length (uniq_bor_future b π) = length (uniq_bor_current b)` holds for every `π`, without any
  observation. This changes `syn_type.v` (`vπ`, `ξl`, `syn_indep`) and every user of
  `vπ_uniq_bor` / `uniq_prvar` observations (`resolve_uniq_body`, `uniq_body_transform*`, the
  place resolutions).
- (c) Keep `parray_set n (vπ x₀ inhabitant)`. The default is harmless as soon as the slice borrow is
  resolved, which every consumer of `b` does, and the example `elem_mut_type` states its spec
  without it.

**Item 2: array lifetimes. Not done (design decision).**
`array_ty n ty` is *definitionally* `struct_ty (array_lay n 𝔄) (hreplicate n ty)`, and that identity
is what the array places use:
- the unfold and fold rules of `array.v` are the struct rules at the array layout;
- `ArrayFieldsLty` is a `StructLty`, whose folded type is a `struct_ty`;
- `lty_lfts_fold` relates its lifetimes to those of the fields;
- `pctx_ulft` (`PUniq`) records the lifetimes of the folded type under a borrow.

`ty_lfts (array_ty n ty) = ty_lfts ty` breaks that identity: the struct view of an array would have
other lifetimes (none for `n = 0`) than the array. Folding `StructLty` back to `OfTy (array_ty 0 ty)`
below a unique borrow would then have to prove `κ ⊑ ty_lft ty` from nothing, which is the premise
being removed. Options:
- (a) A new array type with its own place constructor (or a lifetime-carrying wrapper, as
  `AsSliceLty` carries `ty`), with the array fold/unfold rules reproved.
- (b) A zero-sized phantom field carrying the lifetimes of `ty` (as `PhantomData<T>`). This changes
  `arrayₛ n 𝔄` and its model.
- (c) Keep the premise. For `n ≠ 0` it follows from `array_ty_lft_incl` (`ltype.v`); for a type
  without lifetimes it follows from `lctx_lft_incl_static`.

**Item 3: `Box<[T]>`. Done, through the arrays.** (`typing/slice.v`)
- `type_slice_own_as_array`: a box of a slice *is* a box of the array of its elements, at the
  (non-static) length of the slice. It is a `typed_body` rule for `let: x := Proj 0 p in e`:
  - the body `e` is typed for **every** `n` with `ArrayLen n`, at
    `x ◁ᵥ own_ty (ty_bsize (array_ty n ty)) (array_ty n ty)`;
  - the transformer instantiates `n` with `length xs` and the value with `list_to_array xs`.
  All the array rules (owned places, share and borrow, V2 indexing) then apply to a `Box<[T]>`, and
  `type_unsize_own_path_instr` gives the slice box back.
- `type_unsize_shr_path_instr`, `type_unsize_own_path_instr`: the unsizings with the length given by
  a runtime value `q ◁ᵥ int_ty usize` (`MkTuple [p; q]`, precondition `i = Z.of_nat n`). An array of
  a non-static length has no literal length.
- Example `box_len_ref_type` (`fn box_len_ref(b: Box<[i32]>) -> Box<[i32]> { &*b … ; b }`):
  `b.len()`, `b` as `Box<[i32; n]>`, share the array place at a new lifetime, unsize the reference
  with the runtime length, read `s.len()`, end the lifetime, unsize the box back.
- Deviations:
  - The reborrows are those of the array place (`type_share_place_instr`,
    `type_borrow_place_instr`), not new slice rules; the example shows the shared one (the unique
    one is the same with `type_borrow_place_instr` and `type_unsize_uniq_instr`, whose literal
    length would need a path variant as for `&shr` and boxes). A slice box still has no place of its own (an
    owned root at a fat pointer would need the fat-root treatment of V3 for `POwn`, and an owned
    slice leaf with value-dependent bytes, as V5a did for `&uniq` roots only).
  - No allocation rule for slice boxes. A static length is allocated as an array box and unsized
    (`type_unsize_own_instr`). A runtime length (`Box::new_uninit_slice(n)`) would need an
    allocation at a runtime size and a box of a slice of uninitialised elements that can be
    initialised element by element. The latter goes through the array view
    (`type_slice_own_as_array`) of a box of `↯` elements, so it is a separate rule for `Alloc`
    with a non-literal size, not needed by the current examples.

**Item 4: `&shr [T]` subtyping. Done.** (`typing/slice_subtype.v`, new)
- `slice_mapₛ f` (the map of the elements), `syn_bincl_slice_map` (a slice has no bytes at its
  static MiniRust type, `syn_fbytes_unsized`, so the inclusion only needs the alignments),
  `syn_pmeta_pres_slice_map`.
- `slice_type_incl`, `slice_subtype`, `slice_eqtype`: element-wise, for sized elements.
- `array_to_list_map`, `syn_bincl_array_map`. `vbytes_grd_slice_map` gives the value-dependent bytes
  of a slice, through those of the array of its elements (`vbytes_grd_slice_array`,
  `bytes_grd_bincl` at `array_mapₛ n f`, for `n` the length, from the validity). Also
  `slice_ty_vvalid_map`.
- `shr_ty_slice_type_incl`, `shr_ty_slice_subtype`: `&shr{κ} [T] <: &shr{κ'} [T']` for `κ' ⊑ κ` and
  `T <: T'` (along `at_thin_ptr_mapₛ (slice_mapₛ f)`). `tctx_subtype_shr_slice` retypes a value.
- Example `shorten_slice_incl`: a shared slice at a shorter lifetime.
- Deviation: the elements must be sized (`Sized 𝔄`, `Sized 𝔅`). A slice of slices has the meta
  `LMInvalid` and is uninhabited behind pointers anyway.

**Item 5: raw pointers. Done.** (`typing/rptr.v`)
- `typed_pptr_borrow_slice`: `+[ptr ◁ᵥ rptr_ty MKLen; r ◁ᵥ &shr{κ} (points_to_ty (slice_ty ty))]`,
  `PPtrBorrow [ptr; r]`, gives `&shr{κ} (slice_ty ty)` at `(l, xs)`, with the precondition
  `l = l' ∧ pm = PMLen (length xs)`.
- `typed_pptr_borrow_mut_slice`: the same with `&uniq`; precondition `l = l'`, `pm = PMLen (length
  xs)` and `ty_vvalid (slice_ty ty) l xs`, as the `ptr_valid_range` of `typed_pptr_borrow_mut`.
  It follows from the V5b body without new infrastructure. The new borrow's final value
  has the metadata of its current one (`rfbytes_rbytes_pmeta`), so it gives back a permission of
  the same block: `own_blk_pmeta`, `ty_vsize_pmeta`, `ty_vvalid_pmeta` (the value-dependent size,
  validity and block depend only on the metadata).
- `tctx_ptr_to_rptr`, `tctx_rptr_to_ptr`: `ptr_ty` ⇄ `rptr_ty MKThin` (the same `VPtr l`).
- Examples `raw_borrow_len_type`, `raw_borrow_mut_type`, `thin_to_fat_type`.

## Outcome: partial resolution of `&uniq` places (step 2)

Done on branch `uniq-partial-resolve`; design and rules in `verus-belt-place-types-summary.md`,
section "Partial resolution of `&uniq` places". In short:
- `tctx_drop_vplace_uniq` (no step) now takes `lty_blk_plain lt` instead of `lty_blk_all lt`:
  every leaf blocked, or unblocked/shared-blocked of a prophecy-independent type (`proph_indep`),
  including the slice places (`SliceLty`, `ArrayLty`, `ConcatLty`, `AsSliceLty`). This is item (c)
  of the V5 deviation 1, for plain elements; it applies to an `AsSliceLty` root below `&uniq`
  today and to a `Uniq`-mode `SliceLty` root once step 3 provides it.
- `type_giveup_vplace_uniq_instr` (one step): any unblocked leaves (`lty_vok`), by the
  resolution through sharing of `vroot_res_uniq_cpd`. Its extension to slice places needs the
  views of slice places (`lty_vok`/`lty_share_view`), which is what step 3 needs to drop the
  element restriction of the derived `borrow_mut(i)`.
- The final value is unconditional (`uniq_bor_future = prfn_den (lty_rfn lt cur ζm [])`); the
  unblocked leaves are not resolved by their types (they go back to the lender).
- Examples: `typing/examples/uniq_partial.v`.

## Outcome: slice step 3, part 1 (slice borrows as places)

Done on branch `slice-borrow-places` (design §10): parts (a), (b) and (d); part (c) is the next
stage. New file `typing/slice_uniq_place.v`, example file `typing/examples/slice_borrow.v`.

**The fat root (§10.1).** As designed. `prfn_pmeta r := syn_pmeta (prfn_wit r)` (`lstate.v`).
`lty_vown (UniqLty lt' κ')` is `uniq_rnval`: `v = ptr_value l' (prfn_pmeta r')` and
`ty_vvalid (lty_fold lt') l' (prfn_wit r')`; `uniq_nval` (in-memory nodes) is unchanged.
`pctx_vexpr (PUniq κ K) e = pctx_expr K (shr_root_expr 𝔄' e)`, `pctx_vacc_res` gives
`v = ptr_value (pctx_vrloc K _ x) (pctx_vrmeta K x)`, `pctx_vptrs (PUniq K)` has the validity at
`syn_vbsize` of the current value, `PctxVSized (PUniq κ K)` needs only `PctxSized K`.
- `vroot_acc` takes `prfn_pmeta r = syn_pmeta (pctx_get K x)` (`lty_rfn_pmeta`, for `lty_pmok`
  place types: leaves, slice place types, every non-slice type); `pctx_vcloser` takes
  `prfn_pmeta r' = prfn_pmeta r`. The tactic `solve_pmeta` discharges both at the call sites.
- `pctx_rfn_pmeta`: below a nonempty `pctx_swf` context the metadata is that of the value,
  whatever the hole.

**The fixed length (§10.1).** `cpd_own` records `cpd_meta ty r x₀ l`: `prfn_pmeta r = syn_pmeta x₀`,
`pm_valid (syn_pmeta x₀)` (the length is in range, so that the array of the elements exists) and
`thin_ptr_aligned l (ty_align ty)`. `cpd_rebody`/`cpd_rebody_gen` give it to the opener and take
`prfn_pmeta r' = prfn_pmeta r` in the closer; `cpd_unfold_uniq` takes the metadata and the
`pm_valid` of the value (the alignment comes from the payload, `uniq_payload_aligned_later`).
`cpd_contents_eager(_leaf)` take `lty_simple lt ∨ (lty_eroot lt ∧ cpd_meta …)`, where
`lty_eroot` is `lty_esimple` with sized elements; the slice case is `cpd_contents_eager_slice`
(`slice_bytes_unblock`, `elems_bytes_list`, `rbytes_slice_elems`, `struct_pad_array`).
`ArrayLty`/`ConcatLty` record `lty_feq` in `Uniq` mode (`lty_ufeq`), as `AsSliceLty`.
`pctx_usimple` admits a slice path below `PUniq` (`syn_sized` of the element ∧ `pctx_esimple`);
`lty_usimple_plug` concludes `lty_simple ∨ lty_eroot`.

**Rules** (`slice_uniq_place.v`):
- `type_uniq_slice_to_vplace_instr` (`Skip`; `κ` alive) and `type_vplace_slice_to_uniq_instr`
  (`Skip`; `κ` and `ty_lft ty` alive; the result is `uniq_bor_set_meta x.1 d g idx` for any `d g idx`).
- `type_change_vplace_uniq_root_instr`: a conversion `uniq_root_conv κ lt lt' Q P R` of the
  referent at the root of a unique borrow (same folded type, receipts and refinement metadata),
  in one `Skip`; instance `uniq_root_conv_slice` (rebody at the same refinement, `concats_conv`).
- At `p ◁ₗ{κ} pctx_plug Ks X`: `type_uniq_slice_split_path_instr`, `…_split_const_…`,
  `…_join_path_…`, `…_join_const_…`, `…_subslice_to_array_…`, `…_array_to_subslice_…`; the
  transformers are those of V4 with `uniq_bor_current a.1` for `array_to_list …`; side conditions
  `pctx_concats Ks`, `lty_feq lt'`, `lty_esimple lt'` (by computation), `κ ⊓ ty_lft` alive.
- Instances `pctx_no_shr_uniq_concat_l/_r/_elem`, `pctx_read_uniq_concat_l/_r/_elem`.

**`index_mut` (§10.4).** `&mut s[i]` is four root steps and `type_borrow_place_instr` at
`Kel κ ty w vi = PUniq κ (PConcatR (SliceLty ty) (PConcatL (PElem w PHole) (SliceLty ty)
(ConstLength 1)) (VariableLength vi))`, whose address is `slice_elem s vi sz` (`Kel_vexpr`).
Examples (`examples/slice_borrow.v`):
- `elem_mut_type` (`&'a mut [i32] → &'a mut i32`): the slice place is given up with the element
  borrowed (`tctx_drop_vplace_uniq`, plain elements): `fut s = <[i := fut e]> (cur s)`;
- `set_elem_type`: the element borrowed at a local `β`, written, `β` ends
  (`unblock_tctx_vplace_deep`), the slice place is folded back and the borrow returned:
  `cur s' = <[i := v]> (cur s)`, `fut s = fut s'`;
- `touch_elem_type` (`&mut [&mut i32]`): the same with an element of a prophetic type (the
  element borrow dropped): `vπ (cur s') = vπ (cur s)`, `fut s = fut s'`. No `proph_indep`.
`examples/slice.v`'s `elem_mut_type` is ported to the place route (unsize, len, four root steps,
borrow, give up), with the same specification.

**Deviations.**
1. `type_slice_borrow_mut_instr` is deleted: the place route takes four root steps (`Skip`)
   before the borrow, so the rule is not a composition at the same program; its users are ported.
2. Giving up a slice borrow with unblocked elements of a prophetic type needs part (c)
   (`type_giveup_vplace_uniq_instr` at a slice root); `touch_elem` folds the slice back instead.
3. New premises: `type_change_vplace_instr`/`type_change_oplace_instr` take `lty_pmok lt`,
   `lty_pmok lt'` and that `f` keeps the metadata; `type_change_vplace_gen_instr` takes
   `lty_pmok lt`, `lty_pmok lt'`; the unblocking rules `unblock_tctx_vplace_deep`,
   `unblock_tctx_oplace_deep`, `unblock_tctx_vplace_uniq`, `unblock_tctx_oplace_uniq` take
   `Sized 𝔅` (an unblocked value must have the metadata of the root); `vroot_res_uniq_leaf` takes
   `Sized 𝔄`. All by computation or instance search at the existing uses.
4. Deleted as unused: `cpd_acc`, `cpd_rebody_ext`, `pctx_vptrs_set`; moved: `rbytes_slice_elems`
   (and helpers) to `ltype.v`, `ty_vsize_pmeta`/`ty_vvalid_pmeta` to `type.v`.
5. `UniqLty (OfTy (slice_ty ty)) κ` (a leaf referent of slice type) is not produced by any rule:
   the value converts directly to the slice place.

## Outcome: slice step 3, part (c) (shared views of slice places)

Done on branch `slice-views` (design §10.3), by the general machinery (not a dedicated
slice-leaf give-up rule).

**Views** (`ltype.v`). `lty_view` of the slice places are the views of their elements at the
nodes of the slice places: `SliceLty ty` is `slice_node (λ _, view_leaf κ m ty PatLeaf)`,
`ArrayLty n lt` is `array_node n (λ j, lty_view lt κ m (pat_nth p j))`, `ConcatLty` is
`concat_node px` of the views of its parts, and `AsSliceLty n ty lt` is `view_asslice κ n …`
(the view of the slice place and a guard of the padding of the array, as `view_struct`).
`lty_view_core` has the new cases.

**Laws** (`place_res_view.v`). The nodes at the refinements of the slice place types:
`slice_node_rfn`, `array_node_rfn`, `concat_node_rfn` (for `lty_sshape` parts),
`view_asslice_rfn`. `lty_view_depth_mono` (by the node monotonicities), `lty_sbl`
(`ArrayLty`/`AsSliceLty`: of the element place; `ConcatLty`: the intersection of the parts),
`lty_view_guard_proph` (element by element, `elems_view_guard_proph`; it now takes `lty_vok lt`,
for the shapes and fold equations of the slice places).
- `lty_vok`: `SliceLty` always; `ArrayLty n lt` if `lty_nslice lt ∧ lty_vok lt`; `ConcatLty lt1
  lt2 px` if both parts are `lty_sshape`, of one folded type and `lty_vok`; `AsSliceLty n ty lt`
  if `n ≠ 0`, `lty_sshape lt`, `lty_fold lt = slice_ty ty`, `lty_vok lt`. Owned pointers, sums
  and struct fields take `lty_nslice` (no slice place) besides `lty_vok`. Then
  `lty_vok_simple : lty_vok lt → lty_nslice lt → lty_simple lt` and `lty_vok_cpd`: a compound
  `lty_vok` place is simple or `lty_esimple` (the root of a slice borrow).
- `share_view_stmt`: the validity premise is `ptr_valid_range l (lty_vsize lt x)`, where
  `lty_vsize` is `syn_vbsize x` for `SliceLty`/`ArrayLty`/`ConcatLty` and `lty_size lt`
  otherwise (equal for a sized place, `lty_vsize_sized`; an unsized leaf keeps its static
  premise). `share_view_slice`, `share_view_array`, `share_view_concat`, `share_view_asslice`
  share the elements in parallel (`bor_big_sepL_share`, from `share_par`); `lty_share_view`
  covers them.

**Access** (`place_res_ops.v`). `view_pctx_acc` has the cases `PConcatL`, `PConcatR`, `PElem`,
`PAsSlice` (as `ltype_own_plug`: `concat_node_pctx_l`, `concat_node_pctx_r`). The read and share
paths below a resolved unique borrow no longer exclude slice steps: `pctx_read (PResUniq κ K)` is
`pctx_read K` (`pctx_noslice` dropped; `PctxNoSlice K2` removed from `wp_vplace_racc_res(_root)`,
`type_share_vplace_res(_root)`).

**Resolution and give-up** (`place_res_rslv.v`).
- `uniq_res_cpd`: the core of `uniq_nval_res_cpd`, for any validity `ty_vvalid (lty_fold lt) l' x0`
  of the referent (a fat root: the elements are sized, `ty_vvalid_slice_sized`, so the root is an
  `lty_eroot`, `lty_eroot_of_valid`); the Uniq node is read with `ltype_own_cp_uniq_cpd` (the
  fold equations of `ArrayLty`/`ConcatLty`/`AsSliceLty`). `uniq_nval_res_cpd` is a wrapper.
- `type_giveup_vplace_uniq_instr` (same statement) is proved from the root `uniq_rnval` directly
  (`uniq_res_cpd` with `m = 0`, `wp_skipn_ctask`), not through `type_resolve_place_instr`: the
  resolved place is forgotten, so no fat `ResUniqLty` root is needed. It now applies at a slice
  root, e.g. `&mut [&mut i32]` with an element borrowed and the others unblocked.
- `vroot_res_uniq_cpd` takes `Sized 𝔄` (a `ResUniqLty` root is a thin pointer); a `&uniq [T; n]`
  root seen as `AsSliceLty` is now `lty_vok`, so it can be resolved too.

**Example** (`examples/slice_borrow.v`). `elem_mut_m_type` (`&'a mut [&'a mut i32] → &'a mut &'a
mut i32`): the element is borrowed as in `elem_mut`, and the slice borrow is given up with
`type_giveup_vplace_uniq_instr` (a `Skip`): `fut s = <[i := fut e]> (vπ (cur s))`.

**Deviations.**
1. `lty_vok` requires `n ≠ 0` for `AsSliceLty n` (an array of no element has no lifetimes, so
   `κ ⊑ ty_lft (array_ty 0 ty)` does not give the lifetime of the elements, cf. step-1 item 2).
2. `lty_vok` requires `lty_nslice` below owned pointers, in sums and in struct fields (a slice
   place there is not simple); `lty_view_guard_proph` takes `lty_vok`.
3. The validity premise of `share_view_stmt` is `lty_vsize` rather than `syn_vbsize` everywhere (an
   unsized leaf `OfTy (slice_ty ty)` needs the validity of its static size for its bytes guard).
4. Nested `&uniq [T]` referents in memory are still not viewed (`lty_vok (UniqLty lt' _)`
   restricts `lt'` as before): a slice borrow is a place only at the root.

## Constrained prophecy variables (item 1, option (a)): deferred

Designed 2026-11-07, deferred 2026-11-08 (item 1 stays (c)); see
`design_docs/constrained-prophecies.md`.

## Outcome: T1–T3 (structs with a slice tail: layout, `&S`, `Box<S>`)

Implemented on branch `tstruct-t1` (from `memory-model` at `9e419d2`), as designed in §11 with
the decisions of §11.8.

- `lang/minirust.v`: `head_layout` (`HL offsets end align`), `hl_tail_offset`, `hl_full_align` (the
  `Nat.lcm`, MiniRust's maximum for powers of two), `tail_sized_layout H mt` (the head fields
  and the tail at `hl_tail_offset`, the size rounded up to the alignment: MiniRust's
  `full_size_and_align`), `hl_wf` (decidable), `c_head_layout`, `head_lay` (the `repr(C)`
  fallback), `tail_sized_layout_wf`, `struct_lay_tail`.
- `prophecy/syn_type.v`: the constructor `tstructₛ H 𝔄l 𝔗` (model `plist 𝔄l * ~~𝔗`; all
  interpretations); `LMTail H hms tm`, `lm_align` (a fixpoint), `tail_meta` (`LMInvalid` for a
  sized tail), the recursive `lm_vmty` (`LMTail`: `sl_mty (tail_sized_layout H mt) (hms ++
  [mt])` at the value-dependent `mt` of the tail); `syn_kind`/`syn_pmeta` are fixpoints that
  inherit from the tail (`syn_kind_pmeta`); `syn_val = None`, `syn_fval` the tuple of the head
  and the tail, `syn_nocell = false`; `syn_unsized` (a slice or a `tstructₛ`) and its users
  (`syn_val_unsized`, `syn_fval_unsized`, `syn_nocell_unsized`), `syn_vmty_tstruct`,
  `syn_fval_pmeta`; the fixpoint lemmas (`syn_mty_wf`, `syn_vmty_wf`, `syn_abstract_pmeta`,
  `syn_pbytes_le_mty`, `syn_fval_cells_plain`, `syn_indep`, …).
- Generic code that matched on `sliceₛ` for the metadata now goes through `syn_kind_pmeta`
  (`wp_pctx_vptrs`, `wp_shr_root_expr`, `ptr_val_wf`, `ty_vmty_fval`, `ty_pmeta_fval`);
  `syn_vbsize` has a `tstructₛ` case.
- `typing/tstruct_ty.v` (new): `tstruct_ty H tyl tyt`; `tstruct_lay`, `tstruct_offset`,
  `tstruct_toffset`; the sized instance `tstruct_instₛ H 𝔄l 𝔗'` (layout `tstruct_inst_lay`), the
  conversions `tstruct_of_inst`/`tstruct_to_inst`, and `vbytes_own_tstruct_inst`,
  `vbytes_frz_tstruct_inst`, `vbytes_grd_tstruct_inst` (the bytes of `S<[T]>` are those of
  `S<[T; n]>`); `vbytes_frz_sub`/`vbytes_grd_sub` (sub-values at the value-dependent types);
  `vbytes_grd_tstruct_field`, `vbytes_grd_tstruct_tail`; `tstruct_field_fv_sub`,
  `tstruct_elem_fv_sub`, `tstruct_elem_fv_repl`; `vbytes_own_tstruct_split` (the head and its
  padding, `tstruct_head_own`, and the tail).
- `typing/tstruct.v` (new): `tstruct_field p o`, `tstruct_tail p o` (`MkTuple [Proj 0 p +ₗ #o;
  Proj 1 p]`: the metadata is kept), `tstruct_elem p o q sz`; the rules
  `type_unsize_tstruct_shr_instr`, `type_tstruct_field_shr_instr`,
  `type_tstruct_tail_shr_instr`, `type_unsize_tstruct_own_instr`,
  `type_tstruct_load_own_copy_field_instr`, `type_tstruct_load_own_copy_elem_instr`,
  `type_tstruct_store_own_elem_instr`.
- `typing/examples/tstruct.v` (new): `struct S { len: usize, data: [i32] }` (`S_ty`, head
  `c_head_layout [MInt usize]`) and `S<[i32; 3]>` (`S3_ty`); `get_type` (`&S<[i32; 3]>` unsized
  to `&S`, read `s.len` and `s.data[1]`), `bx_type` (`Box<S<[i32; 3]>>` unsized, read `s.len`,
  `s.data[i] = 7`, read `s.data[i]`, for `i < 3`; the box is returned).

Deviations:
- `tail_meta` gives `LMTail` also for an `LMInvalid` tail (a slice of unsized elements), not
  `LMInvalid`: the struct then has no value (its tail has none), and `syn_vmty_tstruct` holds
  for every unsized tail.
- The field rules take `Sized` of the field (`type_tstruct_field_shr_instr`) or `Copy`
  (`NoCell`, hence sized); the element rules take `Copy` elements (the old element is
  overwritten; a `Copy` value has nothing to drop).
- The store rule `type_tstruct_store_own_elem_instr` takes a time step (the new element and
  the box may be at different depths).
- No length rule for `Box<S>`/`&S` (the request needs the field `len`, not the slice length);
  `type_slice_len_instr` applies to the tail.

## Outcome: T4 (`&mut S`)

Implemented on branch `tstruct-t4` (from `memory-model` at `13c1456`).

- `typing/tstruct_uniq.v` (new): `tstruct_set_inst`/`tstruct_set_instπ` (the sized instance of
  a value whose tail has the length `n`, with a default for other lengths),
  `tstruct_of_instπ`, `pmap_papp`; the rules
  - `type_unsize_tstruct_uniq_instr`: `&uniq S<[T; n]>` to `&uniq S<[T]>` by `MkTuple [p; #n]`;
    the borrow is replaced (`uniq_body_transform_dep`, as `type_unsize_uniq_instr`); the old
    borrow's final value is `tstruct_set_instπ n _ (fut b)`. Side conditions: `κ` alive, and
    the lifetimes of the sized instance include those of `S` (`lctx_lft_incl_static` for
    types without lifetimes);
  - `type_tstruct_field_uniq_copy_instr`: a `Copy` head field read by a typed `Load`; the
    borrow is opened (`uniq_body_acc`, `uniq_payload_force`) and closed at the same value;
  - `type_tstruct_tail_uniq_instr`: `tstruct_tail p o` gives `&uniq{κ} [T]` at the tail, with
    the metadata of the struct's pointer; the borrow of `S` is consumed
    (`uniq_body_transform_gen`, `fp b := (vπ head inhabitant, b)`); its final value is the
    current head and the final tail. The head bytes and the head ghost state are kept in the
    closures of the transformation (`vbytes_own_tstruct_split`); the depths of the new body are
    the maxima of the old and the new.
- `typing/examples/tstruct_uniq.v` (new): `len_elem_type` (`fn len_elem(a: &mut S<[i32; 3]>,
  i: usize) -> (usize, &mut i32)`: unsize `a`, read `s.len`, reborrow `&mut s.data`, and
  borrow `&mut d[i]` by the slice place route of `examples/slice_borrow.v`; for `i < 3` the
  final value of `a` is its `len` with the final element at `i`).

Deviations:
- `type_tstruct_tail_uniq_instr` requires plain head fields (`proph_indep (Π! 𝔄l)`; by
  computation for integers), as the element rule of V5b did: the final value of the consumed
  borrow keeps the current head fields, which must not depend on prophecies.
- After the tail reborrow the head is no longer reachable through that borrow (§11.6 (a)).

## Outcome: S7 (`PCell<[T]>`)

Implemented on branch `slice-pcell` (from `memory-model` at `69d21ff`), following §4.7 with
the deviations below.

- `prophecy/syn_type.v`: the constructor `pcell_sliceₛ (m: wf_mty)` (`PCell<[T]>` for elements
  of MiniRust type `m`). Its model is `positive`, the id `g` of the cell (as for `pcellₛ`); its
  metadata is `LMSlice (SM m [(0, mty_size m)] (PBAny (mty_size m)))` (that of `[PCell<T>]`:
  every byte is in a cell), its pointers are fat (`syn_kind = MKLen`), its pointer metadata is
  `PMLen (pcell_slice_len g)`, `syn_val = None`, `syn_fval g = Some (FVCell g)`,
  `syn_nocell = false`. `pcell_slice_len g` decodes the length from the id
  (`decode g = Some (_, n)`); `pcell_slice_len_fresh`: every finite set of ids misses an id of
  every length. `syn_unsized` has a third case; `syn_fval_unsized` now says that a cell-valued
  unsized type is a `pcell_sliceₛ`; `syn_fbytes_unsized`, `syn_fval_cells_plain` and
  `syn_fbytes_plain` take `reg_wf R` (or exclude `pcell_sliceₛ`).
- `lang/minirust.v`: `never_size`, `never_mty`, `never_mty_wf`, `never_size_invalid`,
  `decode_never` moved here from `syn_type.v`; `mty_nfields`, `mty_nfields_array`.
- `lang/fvalue.v`: `reg_wf R` also requires that no cell has an uninhabited type
  `never_mty a`; `frepr_never` (moved), `frepr_never_false`.
- `typing/gcont.v`, `typing/gmb_cells.v`: `gcell_reg g γ m` records two pure facts: `m` is not
  `never_mty a`, and `pcell_slice_len g = mty_nfields m` (`gcell_reg_never`, `gcell_reg_len`,
  `gcell_reg_elem`); `gcont_never`; `gcell_create` picks a fresh id that encodes
  `mty_nfields m`. So the id of every cell of an array `[T; n]` encodes `n`.
- `typing/own.v`: `bytes_own_unsized` is proved from `frepr_never_false` (it holds for
  `pcell_sliceₛ` too); `vbytes_frz_gcont_c`, `vbytes_grd_aligned`.
- `typing/pcell.v`: `cell_own`/`cell_pers`/`cell_shr` register the cell at the
  value-dependent MiniRust type of the contents, `ty_vmty ty x` (was `ty_mty ty`);
  `cell_own_sized`, `cell_shr_sized` give back the old form. So `cell_points_to_ty (slice_ty ty)`
  is `PointsTo<[T]>` (model `(g, xs)`), with no new type.
- `typing/gmb_uniq.v`: the hypothesis `HGb` of `gmb_lend_uniq` (the way back from the contents
  to the permission) also gets `syn_pmeta y' = syn_pmeta y` (the final value of the new borrow
  has the metadata of the current one: the settle law records it from the root bytes); the
  sized callers ignore it.
- `typing/pcell_slice.v` (new): `pcell_slice_ty m : type (pcell_sliceₛ m)` (a simple type:
  `∃ γ, gcell_pers g γ (array_mty m (pcell_slice_len g))`; `ResOwn`, `Send`, `Sync`), its bytes
  (`vbytes_own_pcell_slice`: the contents `gcont l (array_mty m n) (FVCell g)`, i.e. the move
  right of the instance; `guard_pcell_slice_gca`), and the rules:

```coq
Lemma type_pcell_slice_new_instr {𝔄} `{!Sized 𝔄} n (ty: type 𝔄) p E L I :
  typed_instr E L I +[p ◁ᵥ own_ty n (slice_ty ty)] (PCellNew [p])
    (λ v, +[p ◁ᵥ own_ty n (pcell_slice_ty (ty_wmty ty)); v ◁ᵥ cell_points_to_ty (slice_ty ty)])
    (λ post '-[(l, xs)], λ mask π,
      ∀ g, pcell_slice_len g = length xs → post -[(l, g); (g, xs)] mask π).

Lemma type_pcell_slice_into_inner_instr {𝔄} `{!Sized 𝔄} n (ty: type 𝔄) p q E L I :
  typed_instr E L I
    +[p ◁ᵥ own_ty n (pcell_slice_ty (ty_wmty ty)); q ◁ᵥ cell_points_to_ty (slice_ty ty)]
    (PCellIntoInner [p; q]) (λ v, +[v ◁ᵥ own_ty n (slice_ty ty)])
    (λ post '-[(l, g); (g', xs)], λ mask π, g = g' ∧ post -[(l, xs)] mask π).

Lemma type_unsize_pcell_own_instr {𝔄} `{!Sized 𝔄} k n `{!ArrayLen n} (ty: type 𝔄) p E L I :
  k = ty_bsize (array_ty n ty) →
  typed_instr E L I +[p ◁ᵥ own_ty k (pcell_ty (ty_wmty (array_ty n ty)))]
    (MkTuple [p; MLit (VInt (Z.of_nat n))])
    (λ v, +[v ◁ᵥ own_ty 0 (pcell_slice_ty (ty_wmty ty))]) (λ post '-[a], post -[a]).

Lemma type_unsize_pcell_shr_instr {𝔄} `{!Sized 𝔄} κ n `{!ArrayLen n} (ty: type 𝔄) p E L I :
  typed_instr E L I +[p ◁ᵥ &shr{κ} (pcell_ty (ty_wmty (array_ty n ty)))]
    (MkTuple [p; MLit (VInt (Z.of_nat n))])
    (λ v, +[v ◁ᵥ &shr{κ} (pcell_slice_ty (ty_wmty ty))]) (λ post '-[a], post -[a]).

Lemma tctx_cell_points_to_unsize {𝔄 𝔄l} `{!Sized 𝔄} n `{!ArrayLen n} (ty: type 𝔄) p
    (T: tctx 𝔄l) E L :
  tctx_incl E L (p ◁ᵥ cell_points_to_ty (array_ty n ty) +:: T)
    (p ◁ᵥ cell_points_to_ty (slice_ty ty) +:: T)
    (λ post '((g, xs) -:: al), post ((g, array_to_list xs) -:: al)).

Lemma type_pcell_slice_borrow_instr {𝔄} `{!Sized 𝔄} κ (ty: type 𝔄) p q E L I :
  lctx_lft_alive E L κ →
  typed_instr E L I
    +[p ◁ᵥ &shr{κ} (pcell_slice_ty (ty_wmty ty)); q ◁ᵥ &shr{κ} (cell_points_to_ty (slice_ty ty))]
    (PCellBorrow [p; q]) (λ v, +[v ◁ᵥ &shr{κ} (slice_ty ty)])
    (λ post '-[(l, g); (_, (g', xs))], λ mask π, g = g' ∧ post -[(l, xs)] mask π).

Lemma type_pcell_slice_borrow_mut_instr {𝔄} `{!Sized 𝔄} κ (ty: type 𝔄) p q E L I :
  lctx_lft_alive E L κ →
  typed_instr E L I
    +[p ◁ᵥ &shr{κ} (pcell_slice_ty (ty_wmty ty)); q ◁ᵥ &uniq{κ} (cell_points_to_ty (slice_ty ty))]
    (PCellBorrowMut [p; q]) (λ v, +[v ◁ᵥ &uniq{κ} (slice_ty ty)])
    (λ post '-[(l, g); bor], λ mask π,
      let '(_, (g', xs), _, _, _, _) := bor in g = g' ∧
      ∀ bor' : ~~(uniq_borₛ (sliceₛ 𝔄)), uniq_bor_current bor' = xs →
        uniq_bor_future bor' π = (uniq_bor_future bor π).2 →
        (uniq_bor_future bor π).1 = g → uniq_bor_thin_ptr bor' = l → post -[bor'] mask π).
```

  The lend is `pcell_slice_lend_uniq` (as `pcell_lend_uniq`, with the registry entry at the
  length of the contents; `frepr_slice_len`: contents at `array_mty m n` are lists of length
  `n`).
- `typing/examples/pcell_slice.v` (new): `roundtrip_type` (`Box<[i32; 3]>` unsized, made into
  `Box<PCell<[i32]>>` and back, length read, freed), `unsize_type` (`PCell::new` on
  `Box<[i32; 3]>`, the box of the cell and the permission unsized, `into_inner`), `len_type`
  (`c.borrow(perm).len()` with `c: &PCell<[i32; 3]>` unsized and `perm: &PointsTo<[i32]>`),
  `len_mut_type` (`c.borrow_mut(perm).len()`; the borrow is resolved, so the final
  permission is `(g, xs)`).

Deviations from §4.7:
- **A separate constructor, and the length in the id.** §4.7 proposed `pcellₛ (c:
  pcell_arg)` with the model `positive * nat` (id and length). With a pair, the fancy value
  `FVCell g` does not determine the length, which breaks `syn_fval_pmeta` (values with the same
  fancy value have the same metadata), on which the root bytes of places rely
  (`rfbytes_pmeta`, `rbytes_rfbytes`). So the model is the id alone, and the id encodes the
  length: `gcell_create` picks a fresh id of the right length (the registry records
  `pcell_slice_len g = mty_nfields m`). A side benefit: the id of a cell of an array `[T; n]`
  already encodes `n`, so unsizing `Box<PCell<[T; n]>>` / `&PCell<[T; n]>` keeps the cell and
  its id. A separate constructor `pcell_sliceₛ` (instead of `pcell_arg`) leaves the sized cell
  code unchanged.
- **No cell at `never_mty`.** The static bytes of an unsized type were empty because its
  MiniRust type `never_mty a` represents only cells and unsized types had no cell-valued
  fancy value (`syn_fval_unsized`). `pcell_sliceₛ` has one, so `reg_wf` and `gcell_reg` now
  exclude cells of type `never_mty a` (a cell is created from contents of its type, and nothing
  is represented at `never_mty a`, so this costs nothing at creation).
- `cell_points_to_ty` is reused for `PointsTo<[T]>` (its registry entry is at `ty_vmty`); its
  index keeps the (meaningless for slices) `pcellₛ (syn_wmty (sliceₛ 𝔄))` id component.
- The pair form `PCellFromOwn`/`pcell_pair_ty` has no slice version (the pair of an unsized
  cell and the permission would be a struct with an unsized tail before a field).
- Unsizing a *shared* permission `&PointsTo<[T; n]>` to `&PointsTo<[T]>` was added later
  (branch `pts-unsize`): `tctx_shr_cell_points_to_unsize` (`typing/pcell_slice.v`), see
  "Addendum: unsizing `&PointsTo<[T; n]>`" below.
- Not done: atomic accesses (not meaningful for slices);
  element-wise access through the cell other than by `borrow`/`borrow_mut` (the slice rules then
  apply to the borrowed slice).

### Addendum: unsizing `&PointsTo<[T; n]>` (branch `pts-unsize`)

```coq
Lemma tctx_shr_cell_points_to_unsize {𝔄 𝔄l} `{!Sized 𝔄} κ n `{!ArrayLen n} (ty: type 𝔄) p
    (T: tctx 𝔄l) E L :
  tctx_incl E L (p ◁ᵥ &shr{κ} (cell_points_to_ty (array_ty n ty)) +:: T)
    (p ◁ᵥ &shr{κ} (cell_points_to_ty (slice_ty ty)) +:: T)
    (λ post '((l, (g, xs)) -:: al), post ((l, (g, array_to_list xs)) -:: al)).
```

- **A context inclusion, not an instruction.** The permission `cell_points_to_ty ty` is a
  `trackedₛ` ghost value, so it is sized and zero-sized for any `ty`, sized or not: a
  reference to `PointsTo<[T]>` is a thin pointer (as in Rust, where `PointsTo<V>` is sized for
  `V: ?Sized`), and the unsizing keeps the value of the reference. So there is no `MkTuple [p;
  #n]` and no `Unsize` instance (the `Unsize` class is for a fat target, `syn_pmeta (f x) =
  PMLen n`). The rule follows the owned one (`tctx_cell_points_to_unsize`): the permission's id
  `g` and the cell are unchanged; the guard of the permission (`cell_shr`) and the persistent
  part (`cell_pers`) are carried over by `cell_facts_unsize` (same fancy value, the id encodes
  the same length, `ty_vmty (slice_ty ty) (array_to_list xs) = ty_vmty (array_ty n ty) xs`),
  and the sharing of the contents by `array_ty_shr_slice` / `array_ty_pers_slice`. The bytes
  guard of the zero-sized pointee is `shr_ty_own_zst`. `cell_own_unsize`, `cell_pers_unsize`
  and `cell_shr_unsize` are shared with the owned rule.
- **Example**: `len_arr_type` (`typing/examples/pcell_slice.v`): `c.borrow(perm).len()` with
  `c: &PCell<[i32; 3]>` and `perm: &PointsTo<[i32; 3]>`, both unsized.
- **The other pointer kinds.** The owned permission has `tctx_cell_points_to_unsize`. There is
  no rule for a unique borrow `&mut PointsTo<[T; n]>` to `&mut PointsTo<[T]>`: it would be an
  `UnsizeUniq`-style rule (the way back for the final value, `list_to_array` of the final
  contents, as `type_unsize_uniq_instr`), but again with a thin pointer, so a new
  `uniq`-subtyping-like rule rather than an `UnsizeUniq` instance. A `Box<PointsTo<…>>` does not
  occur (the permission is a ghost value held directly).

### Addendum: `&mut PointsTo<[T; n]>` to `&mut PointsTo<[T]>` (branch `pts-unsize-mut`, 2026-11-17): stopped, a design decision

**Request.** A rule `&mut PointsTo<[T; n]> → &mut PointsTo<[T]>` (a thin reference, as for the
shared rule `tctx_shr_cell_points_to_unsize`), following `type_unsize_uniq_instr` for the final
value (`parray_to_list (fut a) = fut b`).

**Why it cannot be done like `type_unsize_uniq_instr`.** The slice rule is sound because the
final value of the new borrow `b: &mut [T]` keeps the length `n`: the prophecy variable of a
unique borrow is constrained to the metadata of its current value (`pc_cstr`, uniq_cmra.v:95:
`cell_smeta v = cell_pmeta x ∧ cell_brel …`; `uniq_body_transform_dep` gives
`⟨π, sem_pmeta (π ζ).1 = syn_pmeta x'⟩`), and every write through a `&mut [T]` keeps the
metadata (a slice behind a reference cannot be replaced by one of another length). The way
back to the lender of `a` (`parray_set n` of the final list) relies on that length.

`PointsTo<[T]>` is `cell_points_to_ty (slice_ty ty)` of type `trackedₛ (pcellₛ _ * sliceₛ 𝔄)`:
a sized, zero-sized ghost value, so its metadata is `PMThin` and the constraint of the prophecy
variable says nothing about the length. Its ownership `cell_own (slice_ty ty) g ys`
(pcell.v:237) holds `gcell_pers g γ (ty_vmty (slice_ty ty) ys)`: the length is fixed by the
cell `g` (its id encodes it, `pcell_slice_len`), not by the type. The semantic unique borrow `&uniq{κ} (cell_points_to_ty (slice_ty ty))` lets
its final value be *any* value of the type that meets the constraint of the prophecy variable
(the generic write through a unique borrow relies on this), also a permission of another cell of
another length. Then the final value of `b` is `(g', ys)` with
`length ys ≠ n`, and the lender of `a: &mut PointsTo<[T; n]>` cannot be given a
`PointsTo<[T; n]>` back: the step "∀ final value of the new borrow, a final value of the old
one" of `uniq_body_transform_dep` (its `BackG`/`BackB` premises) has no proof. So the rule as
requested is unsound, not only unproved. (In Rust the coercion does not exist either:
`PointsTo<V>` is `Sized` for `V: ?Sized`, so `CoerceUnsized` does not apply to
`&mut PointsTo<[T; n]>`.)

**Options.**
- **(A) (recommended)** No such rule. Keep the shared rule (`tctx_shr_cell_points_to_unsize`)
  and the owned one (`tctx_cell_points_to_unsize`). Code that needs a mutable slice view of the
  contents gets it from the cell: `PCell::borrow_mut` with `&mut PointsTo<[T; n]>`
  (`type_pcell_borrow_mut_instr`) gives `&mut [T; n]`, which `type_unsize_uniq_instr` unsizes to
  `&mut [T]`. Cost 0.
- (B) A constraint on the final value beyond the metadata: let a type give an invariant
  `ty_fin_ok x_cur x_fin` that the prophecy constraint `pc_cstr` of a unique borrow of it
  carries (for `PointsTo`, "the same cell id", which with `gcell_pers` gives the same
  length), and make every rule that writes through a unique borrow (writes, swaps, moves in,
  the generic place writes, `uniq_body_transform*`, the closers that rebuild a body) prove it
  for the written value. The rule then holds with the spec
  `(fut b).1 = g ∧ parray_to_list (fut a).2 = (fut b).2`. This changes the generic write
  rules for every type (an extra premise, trivial for the existing types) and the constrained
  prophecy machinery; estimate 1500+ lines, and it makes `&mut PointsTo<[T]>` borrows of this
  origin unable to receive a permission of another cell (which Verus allows for
  `&mut PointsTo<V>` in general).
- (C) A separate reference type for the result, e.g. `&mut{g} PointsTo<[T]>`, a unique borrow
  whose final value is constrained to the same cell `g` (its own type constructor, with its
  own read/write rules: writes only of permissions of `g`, which have the length of the cell).
  No change to the existing rules; a new type with its rules and its interaction with the
  place machinery (or no place rules: only read, write of `g`-permissions, reborrow to
  `&PointsTo<[T]>`); estimate 600–1000 lines.

**Recommendation: (A).** The coercion is not a Rust/Verus coercion, and the useful operations
(reading through `&PointsTo<[T]>`, mutating the elements through the cell) are available. If a
mutable view is needed later, (C) is the contained option; (B) changes the meaning of every
`&mut` write.

## Outcome: `Box<[T]>` as a place (§12)

Implemented on branch `box-slice-place` (from `memory-model` at `db62882`), as designed in
§12.1–§12.2; decision B1 (§12.3, the whole slice) is open.

**The fat root owned pointer** (`pctx_acc.v`, `vplace.v`; §12.1). `oroot_ok l x`, `oroot_blk n
x`, `oroot_fr n x l` and their laws (`oroot_ok_pmeta`, `oroot_fr_pmeta`, `oroot_ok_sized`,
`oroot_fr_sized`, `oroot_val_sized`, `oroot_ok_vvalid`, `oroot_fr_own_blk`); `vroot_own
(OwnPtrLty n lt)` and `oplace_own` record them (`vroot_own_own_eq`, `vroot_own_own_intro`: the
two forms, at the witness of the refinement and at the value). `pctx_vexpr (POwn n K) e =
pctx_expr K (shr_root_expr 𝔄 e)`, `pctx_vrmeta (POwn n K) x = syn_pmeta x.2`, `pctx_vptrs (POwn n
K)` at `syn_vbsize x.2`, `PctxVSized (POwn n K)` from `PctxSized K` (`pctx_vsized_own`).
`wp_root_expr` (the address of a root pointer of any metadata) is shared by `wp_pctx_vptrs` and
the own-rooted accesses; `vroot_acc_own` takes the metadata premise that `vroot_acc` already
had.

Supporting lemmas: `syn_vbsize_pmeta`, `ltype_own_rfn_pmeta` (the refinement of an owned place
has the metadata of its value), `ltype_own_inl_sized` (an owned place at an unstructured
refinement without blocked leaves is sized), `pctx_set_pmeta`, `pctx_root_sized`,
`pctx_nosum_sstep`, `pctx_retype_nsstep`, `pctx_swf_retype` (`lpath.v`); `pctx_rfn_pmeta_get`,
`pctx_rfn_pmeta_change`, `pctx_rfn_pmeta_sized` (`pctx_acc.v`); `cbytes_sized` (`uniq_util.v`);
`ltype_own_freeb_sized` (`place_resolve.v`); `own_blk_pmeta` moved from `rptr.v` to `own.v`;
`pctx_own_valid_gen` is no longer local.

**Rules** (`typing/slice_own_place.v`, new; §12.2): `tctx_own_slice_to_oplace`,
`tctx_oplace_slice_to_own` (with `slice_own_elems`, `oroot_ok_slice`, `oroot_fr_slice`); at the
slice root, `tctx_oslice_split_path`, `tctx_oslice_split_const`, `tctx_oslice_join_path`,
`tctx_oslice_join_const`, `tctx_oslice_subslice_to_array`, `tctx_oslice_array_to_subslice` (by
`tctx_oplace_change_hole_gen` at `K = PHole`, `oslice_concats_conv`); the context
`oslice_elem_ctx n ty w vi` of an element and its address (`oslice_elem_ctx_vexpr`).

**Example** (`typing/examples/box_slice.v`, new; ~8 s; read, write, borrow and share at an
element are exercised, move and `memcpy` are the same generic rules but not exercised): for
`b: Box<[i32]>` and `i < b.len()`,
- `replace_at_type`: `let r = b[i]; b[i] = v; (b, r)` (`type_read_place_instr`,
  `type_write_place_instr` at the element): the box `(l, <[i := v]> xs)` and `xs !!! i`;
- `set_mut_type`: `'β: { let e = &mut b[i]; *e = v; } b` (`type_borrow_place_instr` at the
  element, the write through `e`, `type_endlft` with `unblock_tctx_oplace`): `(l, <[i := v]> xs)`;
- `get_free_type`: `let r = { let s = &b[i]; *s }; drop(b); r` (`type_share_place_instr` at the
  element, `type_load_shr_ty_copy_instr`, `unblock_tctx_oplace_shr`, then the box folded back and
  freed by `type_delete_own_slice_instr`): `xs !!! i`.

**Deleted** as superseded: `type_slice_load_own_copy_instr` (a `Copy` element read from a box of
a slice by a dedicated rule): the read of `examples/slice.v`'s `second_box_type` now goes through
the slice place (`tctx_own_slice_to_oplace`, split at the constant `1`, `type_read_place_instr`,
fold back); its program reads `Proj 0 s +ₗ #(1 * 4)` (the address of a split at a constant)
instead of `slice_elem s i 4` with `let i = 1`: the index is static, so the split is at a
constant (a split at a path needs the path in the scope of the specification, e.g. a parameter of
the body as in `box_slice.v`).

**Changed statements.**
- `type_case_oplace` (`place_sum.v`), `type_case_oplace_res` (`place_res.v`),
  `type_case_oplace_deep` (`place_deep.v`), `type_case_oplace_pshr` (`place_pshr.v`): a new
  `` `{!Sized 𝔄} `` for the pointee of the root (their program reads the address `pctx_expr K p`
  of a thin root; the general forms `type_case_vplace_deep`/`type_case_vplace_pshr` at
  `pctx_vexpr` cover a fat root). All uses are at concrete types (instance search).
- `type_share_place_instr`: `` `{!PctxOSized K} `` instead of `` `{!PctxSized K} `` (weaker: the
  pointee of a root owned pointer may be a slice; every `PctxSized K` gives it,
  `pctx_osized_sized`). `PctxOSized` is new (`place_share.v`). (`PctxVSized` would also admit a
  slice below a root shared reference, which `type_share_vplace_pshr_root` does not support.)
- `type_memcpy_copy_place_instr`: `` `{!PctxVSized Ks} `` instead of `` `{!PctxSized Ks} `` for the
  source (weaker; its access is `wp_vplace_racc`, which already took `PctxVSized`).
- `moved_leaf` records that the moved-out type is sized (`⌜syn_sized 𝔄⌝`, from the place bytes of
  the moved value). This is what lets the generic drop rules (`type_drop_oplace_instr`,
  `type_uninit_oplace_instr`, `type_drop_oplace_deep_instr`, hence `type_drop_oplace_res_instr`)
  keep their statements: a place that can be freed (`lty_freeb`) is sized
  (`ltype_own_freeb_sized`), so its root is thin and its block is `n`.
- No other rule statement changed.

**Deviations from §12.**
1. Decision B1 (the whole slice: `&b[..]`, `&mut b[..]`) is open (§12.3); the whole-slice
   reborrows still go through `type_slice_own_as_array`, which is kept.
2. Only the root is fat: a `Box<[T]>` inside a place (a field, an element) is not a place (its
   in-memory node `own_node` is a thin pointer cell); it is reached as a value (moved out of the
   place).
3. No `delete` rule on the place form: the place is folded back (`tctx_oplace_slice_to_own`, no
   step) and freed by `type_delete_own_slice_instr` (as in `get_free_type`).
4. The facts of the root are stated at the value of the pointee in `oplace_own` and at the
   witness of the refinement in `vroot_own` (as for the unique root of §10.1); they agree by
   `ltype_own_rfn_pmeta`, so `vplace_own_eq` has no premise.

## Outcome: owned indexing at any hole (queue item 4, 2026-11-08)

Implemented on branch `index-split-anywhere` (from `memory-model` at `9aef281`). V2's rules 2–5
(split, join, subslice/array) acted only on `AsSliceLty n ty (pctx_plug Ks lt)` at the hole of an
ordinary owned context `K` (V2 deviation 1), and the box-of-slice forms of §12.2 only at the root
(`K = PHole`). They now act on a sub-slice at the hole of **any** owned context.

**Why it is possible.** `pctx_swf` forbids a hole that is a whole sub-slice directly below a slice
step because the refinement of a part of a split slice must be a list of the length of its value,
which a slice step below it gives (`pctx_rfn_sstep`). A slice place type at the hole
(`lty_sshape`: `SliceLty`, `ArrayLty`, `ConcatLty` of such) gives the same
(`lty_rfn_sshape`, `length_lty_rfn_sshape`). So the rules need only the weaker well-formedness
`pctx_osub K` (`typing/place_slice.v`): `pctx_owned K` with `pctx_sstep` replaced by
`pctx_hstep` ("a slice step or the hole"):

```coq
Definition pctx_hstep {𝔅 𝔄} (K: pctx 𝔅 𝔄) : Prop :=
  match K with PHole | PConcatL _ _ _ | PConcatR _ _ _ | PElem _ _ => True | _ => False end.
Fixpoint pctx_osub {𝔅 𝔄} (K: pctx 𝔅 𝔄) : Prop :=
  match K with
  | PHole => True
  | PField _ _ K _ | POwn _ K | PSum _ _ _ _ K | PElem _ K => pctx_osub K
  | PUniq _ _ | PShr _ _ | PResUniq _ _ => False
  | PConcatL K r _ => pctx_hstep K ∧ lty_sshape r ∧ pctx_osub K
  | PConcatR l K _ => lty_sshape l ∧ pctx_hstep K ∧ pctx_osub K
  | PAsSlice _ _ K => pctx_hstep K ∧ pctx_osub K
  end.
```

It holds by `done` for concrete contexts. `osub_conv` lifts a conversion of the sub-slice at the
hole (for slice-shaped `lt`, `lt'`, in every `Owned` mode) to the whole place `pctx_plug K lt`, by
induction on `K`: a field, owned-pointer, sum or element step through `ltype_own_plug` of the
one-step context (`step_conv`), a concatenation or array-as-slice step through
`ltype_own_concat_sshape`/`ltype_own_asslice_sshape` (the plugged part is slice-shaped,
`lty_sshape_plug_osub`). The rules are then `tctx_oplace_change_hole_gen` at the root
(`K = PHole`) with `osub_conv` (`tctx_oplace_osub_gen`, local).

**Rules** (`place_slice.v`; all `tctx_incl`, the place value unchanged; `K: pctx (sliceₛ 𝔄) 𝔅`,
side condition `pctx_osub K`), with the statements of the shared forms `tctx_vplace_shr_*` of V3:

- `tctx_oplace_split_path E L p m K ty pi`: `+[p ◁ₗown{m} K[SliceLty ty]; pi ◁ᵥ int_ty usize]` ⇒
  `+[p ◁ₗown{m} K[ConcatLty (SliceLty ty) (SliceLty ty) (VariableLength pi)]]`, transformer
  `λ post '-[a; i], λ mask π, Z.to_nat i ≤ length (pctx_get K a.1.2) ∧
  (px_len (VariableLength pi) = Z.to_nat i → post -[a] mask π)`;
- `tctx_oplace_split_const … k`: precondition `k ≤ length (pctx_get K a.1.2)`;
- `tctx_oplace_join_path`: the converse of `split_path`, giving back `pi ◁ᵥ int_ty usize` with
  model `Z.of_nat (px_len (VariableLength pi))`; `tctx_oplace_join_const` (identity);
- `tctx_oplace_subslice_to_array … k`: `SliceLty ty` ⇒ `ArrayLty k (OfTy ty)`, precondition
  `length (pctx_get K a.1.2) = k`; `tctx_oplace_array_to_subslice`: back, unconditional.

The old V2 statements are the instances `K := K0 ∘ PAsSlice n ty Ks` (the contexts and the
preconditions are convertible for concrete `K0`, `Ks`: `pctx_get (PAsSlice n ty Ks) a =
pctx_get Ks (array_to_list a)`), the §12.2 ones the instances `K := Ks`. The names of V2 are kept
for the general rules (they now have one argument `K` instead of `n K Ks`).
Rule 1 (`tctx_oplace_array_to_slice`, `tctx_oplace_slice_to_array`) is unchanged: it was already
stated at any hole of type `arrayₛ n 𝔄` of a `PctxOwnedPath` context, slice steps included.

**Deleted** (superseded): the V2 forms of the six rules above (replaced in place);
`tctx_oslice_split_path`, `tctx_oslice_split_const`, `tctx_oslice_join_path`,
`tctx_oslice_join_const`, `tctx_oslice_subslice_to_array`, `tctx_oslice_array_to_subslice`,
`oslice_concats_conv`, `lty_nrc_oslice_concats` (`slice_own_place.v`); the unused notation
`slice_place`. Ported: `examples/slice_index.v` (`3 PHole Ks` ⇒ `(PAsSlice 3 i32t Ks)`),
`examples/box_slice.v`, `examples/slice.v` (`tctx_oslice_*` ⇒ `tctx_oplace_*`, same arguments).
`pctx_concats`, `concats_conv`, `asslice_concats_conv` and `lty_nrc_asslice_concats` stay: the
rules below a unique borrow use them.

**Example** (`typing/examples/slice_nested.v`, new; ~25 s), runtime indices throughout:
- `replace_at2_type`: `let r = x[i][j]; x[i][j] = v; (x, r)` on `x: Box<[[i32; 3]; 4]>`; the inner
  array is the hole of the outer element context, viewed as a slice and split there; the element
  is at `x +ₗ i * #12 +ₗ j * #4`; spec (for `i < 4`, `j < 3`), with `a2l` the list of lists:
  the new box `a'` has `a2l a' = <[i := <[j := v]> (a2l a !!! i)]> (a2l a)`, `r = a2l a !!! i !!! j`;
- `set_at_type`: `let a = s.a; s.b[i] = a; s` on `s: Box<S>`, `S { a: i32, b: [i32; 3] }`
  (`repr(C)`): the slice place of the field `b` (`PField SL +[OfTy i32t] (PAsSlice 3 i32t …) +[]`);
- `get_at2_type`: `x[i][j]` on `x: Box<[Box<[i32; 3]>; 2]>`: the element `x[i]` is a box,
  unfolded in place (`tctx_unfold_oplace_own` at the outer element context), its pointee viewed as
  a slice and split below the `POwn` step; the element is at `*(x +ₗ i * #8) +ₗ j * #4`.

**Deviations.**
1. **Unique borrows (V4, §10) not generalized.** The rules below a unique borrow
   (`type_uniq_asslice_*_instr`, `type_uniq_slice_*_instr`) keep `Ks` (`pctx_concats`) at the root
   of the borrow. Their conversion would generalize the same way (`osub_conv` in `Owned 0` mode in
   place of `concats_conv`), but the result would not be usable: the generic accesses below a
   unique borrow reach slice steps only for one array or slice directly below the borrow
   (`pctx_usimple`: `pctx_esimple (PElem _ K) = pctx_simple K`, and `pctx_simple` is `False` on
   slice steps), so `(*b)[i][j]` or an array field below `&mut` is still not indexed. Extending
   that is not at the same cost: it needs `pctx_esimple` to recurse through nested `PAsSlice`
   steps and the `Uniq` folding of `pctx_acc_uniq_cpd`/`vroot_acc_uniq_cpd` to keep the nested
   fold equations (they are recorded at the root already: `lty_ufeq` of `AsSliceLty` is the
   recursive `lty_feq`), i.e. new slice cases in `pctx_acc.v` and `place_slice_uniq.v`. Left as
   a follow-up.
2. **Shared references (V3): no change needed.** `tctx_vplace_shr_*` were already stated at any
   hole `K: pctx (sliceₛ 𝔄) 𝔅` of the root view.
3. The root owned pointer of a place is the only fat one (§12 deviation 2): the slice at the root
   of a `Box<[T]>` is covered (`K` a path from the root), a `Box<[T]>` inside a place is not a place.

## Outcome: fat leaves at the root of owned places (B1 (b), the root case of U5 (b), 2026-11-09)

Implemented on branch `fat-leaves` (from `memory-model` at `0b7acd0`), as decided by the user on
2026-11-09 (B1 = option (b) of §12.3, implemented in the general form of §13.5 but for the root
only).

**The flag** (`typing/ltype.v`). The interpretation is `ltype_own_gcp (c v: bool) lt`: `v` says
that the position is _fat_. Only the leaves `OfTy`, `Blocked`, `ShrBlocked` look at it; every
compound place passes `false` to its children (the tail of a DST struct will pass `v`, stage G5).
`ltype_own_cp c` is a notation for `ltype_own_gcp c false`, so every existing statement and proof
is unchanged; `ltype_vown v k lt r …` is `ltype_own` at the flag `v`. The leaves at a fat
position (`rleaf_owned_s`):
- `OfTy ty`: `rofty_owned m ty x := rbytes ty x l ∗ ▷^m ty_gho_own …` (the root bytes, at the
  value-dependent MiniRust type: the elements, for a slice);
- `Blocked ty α`: `rblk_owned` gives back root bytes `rfbytes ty (syn_pmeta (place_rfn_wit lr))`
  of the metadata of its refinement (the length of the reborrowed slice, so the root facts of the
  place stay true after the unblocking);
- `ShrBlocked ty α`: `rshr_blocked_owned`, with the value-dependent guard `vbytes_shr`.
In `Uniq` mode the flag is ignored (a leaf is the body of a unique borrow, value-dependent
already). Laws: `ltype_own_gcp_nonleaf` (the flag only matters for leaves),
`ltype_own_gcp_sized`/`ltype_vown_sized` (for a sized type the two interpretations coincide),
`ltype_own_gcp_intro`/`ltype_vown_intro_nshr` (a static leaf that is not shared-blocked is a fat
one), `gofty_owned`, `gleaf_ofty_eq`, `gblocked_fire` (firing a blocked leaf at either flag; the
new value has the metadata of the old), `unblock_blocked_vown`, `unblock_shr_blocked_vown`,
`ltype_own_gcp_owned_depth_mono`.

**The root** (`vplace.v`, `pctx_acc.v`). `oplace_own` and `vroot_own (OwnPtrLty n lt)` hold
`ltype_vown true (Owned 1) lt`. The hole of a context `K` of an owned place is at the fat position
`pctx_fat K true` (`true` iff `K = PHole`); for a place rooted at a value, `pctx_vfat K` (`true`
iff `K = POwn _ PHole`). `ltype_own_gplug` is `ltype_own_plug` at a root of either flag (the hole
at `pctx_fat K v`). `pctx_gacc` is `pctx_acc` at a root of either flag; `vroot_acc_gen` gives the
hole at `pctx_vfat K` (`pctx_vacc_fres`, `pctx_vfcloser`); `vroot_acc` (the former statement, used
by the rules at a sized hole) now takes `Sized 𝔅` and is derived from it (`pctx_vacc_fres_sized`).
`oroot_ok` records, for an unsized pointee, that it has a length (`syn_kind 𝔄 = MKLen`): a fat
position holds a sized value or a value with a length (this gives the sizedness of the old leaf in
a type-changing write, `wp_vplace_wacc_own`, from the kind of the new value). Helpers:
`vbytes_own_vsize` (root bytes are at the size `syn_vbsize` of their value), `oroot_own_ty`,
`oroot_own_ty_inv`, `ltype_own_grfn_pmeta`, `ltype_own_ginl_sized`, `pctx_fat_true`,
`lty_sshape_plug_nonleaf`, `ltype_vown_freeb_sized`.

**The hole-level judgements** are stated at the flag of the hole, so that the generic rules stay
sound now that an unsized leaf at the root is inhabited (before, it was not: `bytes_own_unsized`):
- `vplace_conv K` and `vplace_conv_gen K` at `pctx_vfat K`; the static form is `vplace_sconv`, and
  `vplace_conv_sized` turns it into `vplace_conv` at a sized hole (every instance starts with it);
- `lty_resolve` = `lty_sresolve` (the former definition) ∧ `lty_fresolve` (at a fat position,
  without the memory, which is not freed there); `lty_rslv` = `lty_srslv` ∧ `lty_frslv`;
  `lty_resolve_intro`/`lty_rslv_intro` give both parts for a place that is not a leaf or is sized;
  `lty_resolve_ofty` proves the fat part from the root bytes;
- `lty_res`: its update field `lty_res_upd` is at any flag `v`;
- the premises of `tctx_oplace_change_hole` and `tctx_oplace_change_hole_gen` are at
  `ltype_vown (pctx_fat K true)`.

**New rules** (`typing/place_root.v`, new):
- `tctx_own_to_oplace_gen`: `p ◁ᵥ own_ty n ty` ⇒ `p ◁ₗown{n} OfTy ty`, for `syn_sized 𝔄 ∨ syn_kind
  𝔄 = MKLen` (the converse, `tctx_oplace_to_own`, keeps its statement and now holds for any
  pointee: its proof uses the root bytes; so does `tctx_vplace_fold_own`);
- `tctx_oplace_ofty_to_slice`, `tctx_oplace_slice_to_ofty` (`Sized 𝔄`): the whole slice at the
  root, `p ◁ₗown{n} OfTy (slice_ty ty)` ⇄ `p ◁ₗown{n} SliceLty ty`, model `(x.1, [])` (through the
  box value);
- `type_share_oplace_root_instr E L I p n α ty`: `elctx_sat E L (ty_outlives_E ty α) →
  lctx_lft_alive E L α → typed_instr E L I +[p ◁ₗown{n} OfTy ty] (&ˢ p) (λ w, +[w ◁ᵥ &shr{α} ty;
  p ◁ₗown{n} ShrBlocked ty α]) (λ post '-[x], post -[x.1; x])`, for any `ty`: `&*b`, `&b[..]`;
- `type_borrow_oplace_root_instr E L I p n α ty`: `elctx_sat E L (ty_outlives_E ty α) →
  lctx_lft_alive E L (ty_lft ty) → typed_instr E L I +[p ◁ₗown{n} OfTy ty] (&ᵘ p) (λ w, +[w ◁ᵥ
  &uniq{α} ty; p ◁ₗown{n} Blocked ty α]) (λ post '-[x], λ mask π, ∀ m1, uniq_bor_current m1 =
  x.1.2 → post -[m1; (x.1, ([], uniq_bor_ξi m1) :: x.2)] mask π)`, for any `ty`: `&mut *b`,
  `&mut b[..]`; `α` need not be alive;
- (helpers) `rofty_owned_share`, `shr_bor_own_vintro`.
The program of both is the root pointer itself (a fat pointer for a slice): the generic
`type_share_place_instr`/`type_borrow_place_instr` take `pctx_vexpr K p`, which projects the address
out of a fat root (`Proj 0 p`), so the root rules are separate (their statements are those of the
generic rules at `K = POwn n PHole`, with `p` as the program). The existing unblocking rules
`unblock_tctx_oplace` and `unblock_tctx_oplace_shr` (and `unblock_tctx_vplace_shr_deep`) needed no
new statement: they are stated at any hole of an owned place, and their proofs now cover the fat
root (`gblocked_fire`, `unblock_shr_blocked_vown`).

**Changed statements** (side conditions that are unavoidable now that an unsized leaf at the root
is inhabited):
1. `type_move_place_instr` and `wp_vplace_macc`: `` `{!Sized 𝔅} `` (no value of an unsized type
   can be moved out). All uses are at concrete sized types (instance search).
2. `lty_res_ofty`: `` `{!Sized 𝔄} `` (`OfRes` is not interpreted at fat positions, so an unsized
   root cannot be resolved to it).
3. The premises of `tctx_oplace_change_hole` and `tctx_oplace_change_hole_gen` (above); every
   instance at a sized hole rewrites with `ltype_vown_sized`.
4. Definitions that rules mention: `vplace_conv`, `vplace_conv_gen`, `lty_resolve`, `lty_rslv`,
   `lty_res` (above); `lty_freeb (OfTy ty)` is now `syn_sized 𝔄` (an unsized leaf at the root is not
   freed by the generic drop; a box of a slice is folded back and freed by
   `type_delete_own_slice_instr`), which is `true` by computation at every concrete use;
   `oroot_ok` (the length disjunct), `oroot_ok_vvalid`.
5. Internal: `vroot_acc` takes `Sized 𝔅`; `wp_vplace_wacc_own` takes `Sized 𝔅'`.

**Deleted** as superseded: `type_slice_own_as_array` (`slice.v`, a box of a slice seen as a box of
an array of a non-static length): its only use, `box_len_ref` of `examples/slice.v`, is ported to
the place route (`tctx_own_to_oplace_gen`, `type_share_oplace_root_instr`,
`unblock_tctx_oplace_shr` at `PHole`, `tctx_oplace_to_own`); the program is shorter (no
`Proj 0 b`, no unsizing back and forth).

**Examples** (`typing/examples/box_slice_whole.v`, new): for `b: Box<[i32]>`,
- `len_mut_type`: `let k = { let s = &mut *b; s.len() }; (b, k)`: the box `(l, xs)` and
  `length xs`;
- `set_whole_type`: `{ let s = &mut *b; s[i] = v; } b` (the slice borrow `s` made a place and
  split at `i` by the root rules of `slice_uniq_place.v`, the element written, folded back, `s`
  resolved, the box unblocked): the box `(l, <[i := v]> xs)`, for `i < length xs`;
- `box_len_ref_type` (`examples/slice.v`, ported): `{ let s = &*b; s.len(); } b`.

**Deviations.**
1. **Root only.** The flag is set at the root; the tail of a struct with an unsized tail (stage
   G5) will set it on the last field.
2. **No whole-slice reborrow at a unique root** (`&mut *s`, `&*s` for `s ◁ₗ{κ} OfTy (slice_ty
   ty)`, case M3 of `deep-projection-rules.md` for `&uniq [T]`): it does not fall out. The leaf of
   a unique root is the body of the borrow (already value-dependent), but the reborrow rule
   `type_borrow_vplace_uniq` produces its borrow at the thin address `pctx_vexpr K p` and takes
   `Sized 𝔅`; a root form with program `&ᵘ p` (as `type_borrow_oplace_root_instr`) would be a copy
   of its proof at `K = PUniq κ PHole` (about 120 lines). The whole slice of a `&mut [T]` place is
   still available as the value (`type_vplace_slice_to_uniq_instr`). Left as a follow-up.
3. `OfRes` and `Moved` leaves keep their static interpretation (a moved-out leaf is sized by
   definition; resolution to `OfRes` at an unsized root is excluded by `lty_res_ofty`).

## Outcome: one `PCell<T>` (§15, queue item 8, 2026-11-09)

Implemented on branch `pcell-unify` with the decisions C1–C3 of §15.6. Every `PCell<T>` is
`pcell_ty (syn_wlm 𝔄) : type (pcellₛ (syn_wlm 𝔄))`, and `PCell::new`, `PCell::into_inner`,
`PCell::borrow` and `PCell::borrow_mut` have one rule each, for any `ty: type 𝔄` (no `Sized`).

Definitions (`lang/minirust.v`, end): `ptr_meta`, `meta_kind`, `cell_region`, `sized_meta`,
`layout_meta` (with `LMInvalid (k: meta_kind)`), `pbytes_beq`, the `EqDecision`s,
`lm_align`, `lm_mty`, `lm_cells`, `lm_pbytes`, `lm_sized`, `lm_kind`, `lm_vmty`, `cell_sm`,
`cell_meta`, `lm_wf`, `lm_wfb` (`lm_wfb_correct : lm_wfb lm ↔ lm_wf lm ∧ cell_meta lm = lm`),
`wf_lm`, `mk_wf_lm`, `wf_lm_wf`, `wf_lm_cell`. In `prophecy/syn_type.v`: `pcellₛ (_: wf_lm)`
(`pcell_sliceₛ` deleted), `syn_meta (pcellₛ lm) = `lm`, `syn_kind (pcellₛ lm) = lm_kind (`lm)`,
`pcell_pmeta`, `syn_pmeta (pcellₛ lm) g = pcell_pmeta (lm_kind (`lm)) g`, `lm_cell_len`,
`syn_meta_wf`, `syn_kind_meta`, `syn_wlm` (replaces `syn_wmty`; `ty_wmty` is deleted from
`typing/type.v`), `syn_wlm_meta`; `syn_unsized` and `syn_fval_unsized` now name `pcellₛ lm`;
`syn_sized_pcell_slice` (on the old constructor) is replaced by `syn_sized_pcell`.

Registry (`typing/gcont.v`, `typing/gmb_cells.v`): `gcell_reg g γ m := g ↪□ (γ, m) ∗ ⌜∀ a, m ≠
never_mty a⌝` (`gcell_reg_len` deleted); `gcell_create E l m fv k` returns `⌜gmb_bmask γ =
lazyB ∧ pcell_slice_len g = k⌝`.

Rules (`typing/pcell.v`, `typing/pcell_borrow.v`, `typing/pcell_slice.v`):
- `type_pcell_new_instr` (C3 (a) hypothesis), `type_pcell_into_inner_instr`,
  `type_pcell_borrow_instr`, `type_pcell_borrow_mut_instr`: no `Sized`; they replace the four
  `pcell_slice` forms (deleted with `pcell_slice_ty`).
- `pcell_lend_uniq` loses `Sized` (it takes `cell_id g x`, the registry entry at `ty_vmty ty
  x` and `vbytes_shr`).
- `type_unsize_pcell_own_instr`, `type_unsize_pcell_shr_instr`: `pcell_ty (syn_wlm (arrayₛ n
  𝔄))` to `pcell_ty (syn_wlm (sliceₛ 𝔄))`; `tctx_cell_points_to_unsize` unchanged in form.
- the atomics keep `NoCell`/`Copy`, `type_pcell_from_own_instr` and `pcell_pair_ty` keep
  `Sized`; `pcell_pair_layout` now takes the MiniRust type of the contents (`syn_mty 𝔄`).

Deviations and additions:
1. **`LMInvalid` has a kind** (§15.6 C1): needed so that `lm_kind (cell_meta (syn_meta 𝔄)) =
   syn_kind 𝔄` for every `𝔄` (the user's "LMSlice/LMTail → MKLen" is `lm_kind`, which for a
   tail is the kind of the tail).
2. **The permission records `cell_id g x`** (`pcell_slice_len g = lm_cell_len (syn_meta 𝔄)
   (syn_pmeta x)`) in `cell_own`, `cell_pers` and `cell_shr`, in addition to the C2 fact in
   `pcell_ty`. `into_inner`, `borrow` and `borrow_mut` need `syn_pmeta g = syn_pmeta x`
   (`cell_id_pmeta`); with only the C2 fact this would follow from the registry agreement
   `lm_vmty lm (syn_pmeta g) = lm_vmty lm (syn_pmeta x)` only if `lm_vmty` were injective in
   the metadata, which fails for value-less tails (`LMTail _ _ (LMInvalid _)`). It is the
   fact that the old registry recorded, now at the level of the permission, where the
   metadata of the contents is known; it is invisible in the rule statements.
3. **`gmb_lend_uniq`'s hypothesis `Hc` is weakened** to the lent value `y` only (`∀ fv0,
   ty_fval y = Some fv0 → c l fv0 ⊢ rbytes ty y l`): it is only used at `y`, and the general
   form fails for contents whose fancy value is an unsized cell (`PCell<PCell<[T]>>`), whose
   bytes do not determine the metadata.
4. The index of the cell is `syn_wlm 𝔄` (a function of the syntactic type), not a `ty_wlm ty`.
5. The tail-struct example is `typing/examples/pcell_tail.v` (`roundtrip_type`: unsize a box of
   `S<[i32; 3]>`, `PCell::new`, `PCell::into_inner`; `head_type`: `c.borrow(perm).head`); new
   and borrow are in two functions (a borrow of a fresh box would need the box sharing rules).

## Outcome: slice borrows stored in places (§14, queue item 3, 2026-11-09)

Implemented on branch `fat-ptr-nodes` (from `memory-model` at `8db00dc`), with the user's
decisions F1 (a), F2 (a), F3 (b) of 2026-11-09.

**Fat pointer nodes (B-1, F1 (a)).**
- Cells (`bytes_layout.v`, `uniq_util.v`): `ptr_vbytes l pm bs` (the bytes decode at
  `ptr_mty (pm_kind pm)` to `ptr_value l pm`: MiniRust's wide pointer for `PMLen`),
  `ptr_vcell l l' pm`, `ptr_vcell_at`, `ptr_vgrd G n l l' pm`; at `PMThin` they are
  *convertible* to `ptr_bytes`, `ptr_cell`, `ptr_cell_at`, `ptr_grd` (`ptr_vcell_thin`), so owned
  pointers (thin, U8 (a)) keep their definitions. `cbytes_uniq_bor_gen`, `cbytes_at_thin_ptr_gen` (the
  bytes of `&uniq`/`&shr`/`Box` values of any pointee are a `ptr_vcell`, no premise),
  `bytes_grd_at_thin_ptr_gen`, `bytes_grd_uniq_bor_gen`, `ty_vvalid_pm_valid`, `pm_ok_sized`.
- Nodes (`ltype.v`): `uniq_node` and `res_node` hold `ptr_vcell l l' (prfn_pmeta r')` and
  `⌜ty_vvalid ty l' (prfn_wit r')⌝` (as `uniq_rnval` at the root), `uniq_nval`/`res_nval` the
  validity; `view_uniq` a guard `∃ pm, ⌜pm_kind pm = syn_kind 𝔅⌝ ∗ ptr_vgrd … pm`. For a sized
  referent these are the former terms (`ptr_vcell_sized`, `ty_vvalid_sized_syn`).
- Loads (`lpath.v`): `ptr_load_expr 𝔄 e := shr_root_expr 𝔄 (Load Na1Ord (ptr_mty (syn_kind 𝔄)) e)`
  (`shr_root_expr` moved before `pctx_expr`); `pctx_expr` uses it at `PUniq`, `PShr`,
  `PResUniq` (owned pointers: `Load Na1Ord MPtr`). It computes to `Load Na1Ord MPtr e` at a
  concrete sized pointee (`ptr_load_expr_sized`): no example program changed.
- Accesses (`pctx_acc.v`): `pctx_ptrs` at `PUniq`/`PShr`/`PResUniq` is the fat cell at the metadata
  of the current value and the validity at its size (`syn_vbsize`); `wp_ptr_load_expr`
  (`wp_root_expr` moved before `wp_pctx_ptrs`). `pctx_acc_stmt`, `pctx_gacc` and
  `vroot_acc_uniq_cpd` take `prfn_pmeta r = syn_pmeta (pctx_get K x)` (the callers had it: the
  root accesses `vroot_acc*` already took it); the closers `pctx_closer`, `pctx_gcloser` take
  `⌜prfn_pmeta r' = prfn_pmeta r⌝` (as the root closers did). `PctxSized`: `PUniq` and `PShr`
  steps no longer require a sized pointee (`POwn` and `PResUniq` still do).
- Shared views (`place_pshr.v`): `pctx_sguards` at `PUniq`/`PShr`/`PResUniq` is a guard of a
  pointer of some metadata of the kind of the pointee; `wp_ptr_load_vguarded`,
  `wp_ptr_load_expr_bind`; `shr_pctx_view` for fat `PUniq`/`PShr` steps; `wp_pshr_open` without
  `Sized 𝔄'` (its program is `pctx_expr K2 (ptr_load_expr 𝔄' (pctx_vexpr K1 e))`).

**Unfolding (B-2).** `type_unfold_(v|o)place_uniq_instr`, `type_fold_(v|o)place_uniq_instr` and
`vplace_conv_uniq_(un)fold(_own|_uniq)` lost their `Sized 𝔅`: `UniqLty (OfTy (slice_ty t)) κ` is
produced from `OfTy (&uniq{κ} (slice_ty t))` in memory (`slice_field.v`: `b ◁ₗown{16} UniqLty
(OfTy (slice_ty i32t)) α` for a `Box<&mut [i32]>`). New (`slice_uniq_place.v`):
`vplace_conv_uniq_slice_unfold`/`_fold`, `type_unfold_vplace_uniq_slice_instr K κ ty`,
`type_fold_vplace_uniq_slice_instr K κ ty`: `OfTy (slice_ty ty)` ⇄ `SliceLty ty` in `Uniq κ` mode
at the hole of any `K` with `pctx_uend K = Some κ` (and, for the unfolding, `pctx_uonly K`).

**Splits at a nested borrow (B-3, F2 (a)).** `uniq_hole_conv` (the conversion of
`uniq_root_conv` at any path); `uniq_hole_conv_slice` (the former proof of
`uniq_root_conv_slice`, which is now derived from it, `uniq_root_conv_hole`);
`vplace_conv_gen_uniq_hole`; `type_change_vplace_uniq_hole_instr K κ lt lt' …`; the rules
`type_uniq_hole_slice_split_path_instr`, `_split_const_`, `_join_path_`, `_join_const_`,
`_subslice_to_array_`, `_array_to_subslice_` (as the root rules, at `p ◁ₗ pctx_plug K …`, under
`pctx_uend K = Some κ`, `pctx_uonly K`, `pat_blk_lfts (lty_pat lt') = []`, program
`Seq Skip Skip`). The element is then read, written, borrowed or shared by the generic rules.

**`&shr [T]` in memory (B-5, F3 (b)).** `vplace_conv_gen_shr`, `type_change_vplace_shr_gen_instr
K κ K2 lt lt' P`: the view of the referent changed for one whose variants hold under a
precondition `P` on the referent (`P (pctx_get K2 (pctx_get K x.1).2) ∧ post …`); the element is
read by `type_read_place_instr` (`wp_vplace_racc_pshr` without `Sized 𝔅`) and shared by
`type_share_place_instr` (`type_share_vplace_pshr`, `type_share_vplace_pshr_root` without
`Sized 𝔅`).

**Examples** (`typing/examples/slice_field.v`, new), for `struct S { f: &mut [i32], g: &[i32] }`
in a `Box<S>` (`c_layout [fat_mty; fat_mty]`):
- `set_f_type`: `s.f[i] = v` at a runtime `i`: the field's node, its slice place, splits at `i`
  and `1` below the nested borrow, the write at `Proj 0 (!{fat} (s +ₗ 0)) +ₗ i * 4`, folded back;
- `get_g_type`: `s.g[1]` below the shared reference in the place (for `2 ≤ len`);
- `local_rw_type`: `x = b[i]; b[i] = v` for `b: Box<&mut [i32]>` (the place
  `b ◁ₗown{16} UniqLty (OfTy (slice_ty i32t)) α`);
- `borrow_elem_type`: `&mut b[i]` at a local lifetime, the element unblocked
  (`unblock_tctx_oplace_deep`), folded back.

**Changed statements.**
1. Weakened (side conditions removed): `type_unfold_vplace_uniq_instr`,
   `type_unfold_oplace_uniq_instr`, `type_fold_vplace_uniq_instr`, `type_fold_oplace_uniq_instr`,
   `vplace_conv_uniq_*` (`Sized 𝔅`); `type_share_vplace_pshr`, `type_share_vplace_pshr_root`
   (`Sized 𝔅`); `type_change_vplace_instr`, `type_change_oplace_instr`,
   `type_change_vplace_gen_instr`: `lty_simple lt'` became `¬ pctx_uonly K → lty_simple lt'`
   (`pctx_uonly K`: the hole is below no unique borrow, or is the whole referent of the only one).
2. Side conditions added (unavoidable): `lty_vok (UniqLty (OfTy ty) κ)` now requires `syn_sized`
   of the referent (by computation at every use), and `lty_res_uniq_leaf` (with
   `uniq_nval_res_leaf`, `share_view_uniq_leaf`) takes `Sized 𝔄`: a resolved unique borrow's view
   of its leaf has static shared bytes (`view_leaf`), so an unsized leaf referent of a nested
   borrow cannot be resolved into a view (before, such a node was uninhabited). Internal:
   `wp_vplace_racc_res` takes `Sized 𝔅` (given by `PctxVSized` at `PResUniq`).
3. Definitions mentioned by rules: `uniq_node`, `res_node`, `uniq_nval`, `res_nval`, `view_uniq`,
   `ofty_uniq` (below), `pctx_expr`, `pctx_sized`, `pctx_ptrs`, `pctx_sguards`, the closers.
   `ltype_uniq_unblock_fold`, `cpd_own_unblock_fold` also give `⌜syn_pmeta x = prfn_pmeta r⌝`.

**Deleted** as superseded: `pctx_ptrs_set` (unused), `ty_fval_uniq_bor` (by
`ty_fval_uniq_bor_gen`), `bytes_grd_uniq_bor` (by `bytes_grd_uniq_bor_gen`),
`ptr_cell_mem_cell_uniq`, `ptr_cell_mem_cell_at_thin_ptr` (by `ptr_vcell_mem_cell_uniq`).

**Deviations.**
1. **`ofty_uniq` records the metadata of its value**: `∃ x idx, place_rfn_rel lr x ∗
   ⌜syn_pmeta x = syn_pmeta (place_rfn_wit lr) ∧ pm_valid (syn_pmeta x)⌝ ∗ uniq_body …` (as
   `cpd_meta` for a compound referent). It is needed twice: folding a nested node back into its
   `&uniq` value needs the value of the leaf to have the metadata of the node's cell
   (`owned_bytes_unblock`), and unfolding a nested slice leaf into its slice place needs a valid
   length (`cpd_unfold_uniq`), which the body alone does not give (zero-sized elements). For a
   sized type the new conjunct is trivial (`pm_ok_sized`).
2. **F3 (b) is not "at once"**: `type_change_(v|o)place_shr_instr` needs `∀ y, lty_vin lt y →
   lty_vin lt' y`, which fails for a split view (`k ≤ length y`); hence
   `type_change_vplace_shr_gen_instr` with a precondition on the referent. Runtime indices below a
   nested `&shr [T]` remain M8.
3. **The nested split rules need `pctx_uonly K`** (no outer unique borrow above the slice borrow:
   a slice place is not simple, so it cannot be inside the compound referent of an outer borrow)
   and **no blocked leaf in the new slice place** (`pat_blk_lfts (lty_pat lt') = []`, from
   `type_change_vplace_gen_instr`; the root rules do not need it). The root rules keep their
   statements (program `Skip`), the nested ones are separate (program `Seq Skip Skip`), rather
   than the root rules being instances of the nested ones (§14.3).
4. **`lty_vok` does not admit a slice referent** (B-2 proposed the opposite): resolving a place with
   an unfolded fat node into a view would need value-dependent views of resolved borrows.
5. Owned pointers in memory stay thin (U8 (a)); `POwn` and `PResUniq` steps of `PctxSized` still
   need sized pointees; whole-slice reborrows at a nested position (M3) are not provided.

## Outcome: G1 (one struct constructor, 2026-11-10)

Implemented on branch `gstruct-g1` (from `memory-model` at `6196b05`) with the user's decisions
U1 (a), U2, U3 (a), U4 (a) of 2026-11-09.

**Syntax and layout.**
- `prophecy/syn_type.v`: `gstructₛ (L: struct_layout) (u: bool) (𝔄l: list syn_type)`, with the
  notations `structₛ L 𝔄l := gstructₛ L false 𝔄l` and `tstructₛ L 𝔄l := gstructₛ L true 𝔄l`;
  the old `tstructₛ H 𝔄l 𝔗` is now `tstructₛ L (𝔄l ++ [𝔗])`. The model is `plist 𝔄l` at any `u`
  (the tail is `plast x`, the head `psepl x`; `plast`, `psnoc`, `psepr_last`, `psnoc_sep`,
  `pmap_psnoc`, `psepl_pmap`, `plast_pmap` in `util/fancy_lists.v`). `syn_val`, `syn_fval`,
  `syn_nocell`, `vπ`, `ξl`, `syn_abstract`, the interpretations and `inh_syn_type` are the
  struct cases with one more binder; `syn_kind`, `syn_pmeta` and `syn_meta` are `if u then …
  else` (today's term), so every `u = false` use computes as before (the M2/S1 convertibility
  `syn_mty (structₛ L 𝔄l) ≡ struct_mty L …` is kept).
- `gtail_meta L lms`: `LMTail (struct_hlay L hms) hms tm` for an unsized last field `tm`, the
  sized `struct_meta (tail_sized_layout …)` for a sized one (U3 (a)), the empty sized struct for
  no field. Lemmas: `gtail_meta_sized`, `gtail_meta_kind`, `gtail_meta_mty_wf`, `gtail_meta_wf`,
  `gtail_meta_pbytes_size`, `gtail_meta_sized_mty`, `syn_meta_tstruct` (the metadata of
  `tstructₛ L (𝔄l ++ [𝔗])` by `syn_sized 𝔗`), `syn_meta_tstruct_sized`,
  `syn_fbytes_meta_eq`, `fields_pmeta`, `fields_pmeta_last`.
- `lang/minirust.v` (U2): `head_layout`/`HL` deleted; a head layout is a `struct_layout`
  (`sl_size` is MiniRust's `end`). Renamed: `hl_offsets/hl_end/hl_align` → `sl_offsets/sl_size/
  sl_align`, `hl_wf` → `sl_hwf`, `c_head_layout` → `c_hlayout`, `head_lay` → `struct_hlay`
  (and `_wf`, `_wf_eq`, `sl_hwf_align_pow2`); `hl_tail_offset`, `hl_full_align`,
  `tail_sized_layout` keep their names. `LSTail` (`minirust_ops.v`) takes a `struct_layout`.

**The type** (`typing/struct.v`). `gstruct_of L u ty` (the former `struct_of`, whose proofs did
not change) and `gstruct_ty L u tyl`, with the notations `struct_of L ty`, `struct_ty L tyl`
(`u = false`) and `tstruct_ty L tyl` (`u = true`). `tstruct_of` is deleted. The instances
`struct_copy`, `struct_send`, `struct_sync`, `struct_send_upd`, `struct_res_own`,
`struct_of_*`, `struct_resolve(_just)`, `struct_type_ne/contractive`, `struct_ty_lfts`,
`struct_ty_E`, `struct_outlives_E_elctx_sat` are stated at any `u` (an implicit `{u}`, so the
existing uses are unchanged); `struct_subtype`/`struct_eqtype` stay at `u = false`.

**The tstruct files** (`tstruct_ty.v`, `tstruct.v`, `tstruct_uniq.v`, the examples
`tstruct.v`, `tstruct_uniq.v`, `pcell_tail.v`) are ported to the `plist` model: `S =
tstruct_ty H (tyl h++ +[slice_ty ty])`, the sized instance `S<[T; n]> = tstruct_ty H (tyl h++
+[array_ty n ty])` (U3: `tstruct_instₛ`, `tstruct_inst_lay` and the lemmas about them are
deleted; `tstruct_of_inst xs = psnoc (psepl xs) (array_to_list (plast xs))`), values `x.1`/`x.2`
→ `psepl x`/`plast x`, `(h, t)` → `psnoc h t`. New helpers: `tstruct_lay` (a notation),
`syn_unsized_tstruct(_slice)`, the instance `tstruct_sized` (`Sized 𝔗 → Sized (tstructₛ L (𝔄l
++ [𝔗]))`), `syn_mty_tstruct_sized`, `syn_align_tstruct`, `syn_fval_tstruct_eq`,
`bytes_own_meta_eq`, `bytes_own_tstruct_sized`, `struct_offsets_tail_sized`, `psnoc_inj_r`,
`tyl_lfts_app`. The example programs and their specifications are the same up to this change of
the model.

**Changed statements** (all in the restated tstruct API; no other rule changed):
1. `syn_unsized`: the third disjunct is `∃ L 𝔄l, 𝔄 = tstructₛ L 𝔄l`.
2. `syn_sized_tstruct L 𝔄l 𝔗 : syn_sized (tstructₛ L (𝔄l ++ [𝔗])) = syn_sized 𝔗` (was `¬
   syn_sized (tstructₛ H 𝔄l 𝔗)`); `syn_pmeta_tstruct` and `syn_vmty_tstruct` are at `plast x`,
   and the latter has no `¬ syn_sized 𝔗` premise any more.
3. The tstruct value rules (`type_unsize_tstruct_*`, `type_tstruct_*`) are restated at the new
   types and values (above), with the same programs and the same meaning; `own_blk_tstruct`
   is stated for a slice tail.

**Deviations.**
1. A `tstructₛ L []` (no field) is the empty sized struct (MiniRust has no unsized field then).
2. `struct_of` is a notation (U4 names only `structₛ`, `tstructₛ`, `struct_ty`, `tstruct_ty`;
   `struct_of` is one more, so that `struct_of L ty` keeps its meaning).
3. `syn_mty_wf`/`syn_meta_wf`/`syn_vmty_wf` are now proved through `syn_meta_wf` and
   `lm_wf_vmty` (the `tstruct` case needs the metadata of the last field, an element of the
   field list).

## Outcome: G2 (unsizing through one class, 2026-11-10)

Implemented on branch `gstruct-g2` (from `memory-model` after G1) with U6 (a).

- `typing/unsize.v` (new): `Class Unsize ty ty' n f` with the laws `unsize_sized`,
  `unsize_len` (`ArrayLen n`), `unsize_pmeta` (`syn_pmeta (f x) = PMLen n`), `unsize_vmty`
  (`syn_vmty (f x) = syn_mty 𝔄`), `unsize_fval`, `unsize_align`, `unsize_gho_own`,
  `unsize_shr`, `unsize_pers` (all at the syntactic level, except the ghost parts); the derived
  `unsize_vmty_ty`, `unsize_vsize`, `unsize_align_ty`, `unsize_vvalid`, `unsize_vbytes_frz`,
  `unsize_vbytes_own`, `unsize_vbytes_grd`, `unsize_ptr_val`. Instances: `unsize_array n ty :
  Unsize (array_ty n ty) (slice_ty ty) n array_to_list` and `unsize_tail L tyl ty ty' n f :
  Unsize ty ty' n f → Unsize (tstruct_ty L (tyl h++ +[ty])) (tstruct_ty L (tyl h++ +[ty'])) n
  (plast_map f)` (`plast_map`, in `tstruct_ty.v`, changes the last component; it is
  recursive, so nested tails unsize too, T3 (b) for free). Rules: `type_unsize_shr_gen_instr`,
  `type_unsize_shr_path_gen_instr`, `type_unsize_own_gen_instr`,
  `type_unsize_own_path_gen_instr` (the programs `MkTuple [p; #n]`/`MkTuple [p; q]`, the
  values `(a.1, f a.2)`).
- `typing/unsize_uniq.v` (new): `Class UnsizeUniq ty ty' n f g fπ gπ P` (an `Unsize` with the way
  back of the final value: `g d y`, `gπ d y` the value of `ty` of a `y` of length `n` with the
  default `d`, `fπ` its inverse, `P` "of length `n`" on prophetic values), instances
  `unsize_array_uniq` (`parray_set n`, `parray_to_list`, `length ys = n`) and
  `unsize_tail_uniq`; rule `type_unsize_uniq_gen_instr` (as the former slice rule:
  `uniq_bor_future a π = gπ (vπ (uniq_bor_current a) inhabitant) (uniq_bor_future b π)`).
- The slice rules `type_unsize_shr_instr`, `type_unsize_shr_path_instr`,
  `type_unsize_own_instr`, `type_unsize_own_path_instr` (moved from `slice.v`) and
  `type_unsize_uniq_instr` (moved from `slice_uniq.v`) keep their names and statements and are
  proved as the `unsize_array` instances.
- **Deleted**: `type_unsize_tstruct_shr_instr`, `type_unsize_tstruct_own_instr`
  (`tstruct.v`, with `tstruct_ty_vsize_inst`), `type_unsize_tstruct_uniq_instr` and its helpers
  `tstruct_set_inst(π)`, `tstruct_of_instπ`, `tstruct_of_set_inst(π)`,
  `tstruct_set_inst_vπ`, `tstruct_set_instπ_full` (`tstruct_uniq.v`). `tstruct_of_inst` is now
  `plast_map array_to_list`. The examples (`tstruct.v`, `pcell_tail.v`, `tstruct_uniq.v`) use the
  general rules; in `tstruct_uniq.v` the instance is given explicitly (`UnsizeUniq0 :=
  unsize_tail_uniq … (unsize_array_uniq 3 i32t)`: instance search does not unfold
  `tstruct_of_inst` to `plast_map array_to_list`), and the final value of the old borrow is
  written `psnoc (…) (parray_set 3 … …)` (the `gπ` of `unsize_tail_uniq`) instead of
  `tstruct_set_instπ`.

**Changed statements.** None of the kept rules. The deleted tstruct unsizing rules are the
instances of the general ones at `unsize_tail … unsize_array` (same programs; the uniq one's
final value is stated with the instance's `gπ`).

**Deviation.** The class is `Prop`-valued and its functions `f`, `g`, `fπ`, `gπ`, `P` are
parameters (not fields), so that the rules can mention them; for an instance whose `f` is a
definition (as `tstruct_of_inst`) the rule may need the instance given explicitly.

## Status after G2 (2026-11-10): G3–G5 not started

G1 and G2 are merged. What remains of queue item 5, by the plan of §13.8 (with the re-check of
§13.10):
- **G3** (owned and shared places): `StructLty`/`PField` → `GStructLty L u`/`GPField L u` with
  notations (the 98 match arms of `lpath.v`, `ltype.v`, `pctx_acc.v`, `place_*.v`,
  `place_proj*.v`); `struct_node` with `struct_vpad`; `lty_pmok`, `pctx_tpath`,
  `pctx_rfn_pmeta`; the tail case of `pctx_sized`; `node_view`/`shr_pctx_view`; the `Box` root
  conversions; the `pj_field` case of `proj_ctx`/`proj_unf` at `u = true`; the place examples;
  deletion of the value rules of `tstruct.v` (U7); **U9: `type_delete_own_tstruct_instr`**, as
  `type_delete_own_slice_instr` with the size `UnOp (SizeOfOp (LSTail H (LSSlice sz al))) (Proj 1
  p)` (MiniRust's `ComputeSize`, already in `lang/minirust_ops.v`; no division operator needed).
- **G4** (unique places): `lty_troot`, the `pctx_usimple` tail path, `cpd_contents_eager`,
  the `&uniq` root conversions, examples; deletion of `tstruct_uniq.v`.
- **G5** (fat-position leaves at the tail, U5 (b)): the flag of `ltype_own_gcp` passed to the
  last child of a `struct_node L true`, the fat-hole share/borrow rules.
No new design decision has come up so far.

## Outcome: G3 (owned and shared places of structs with an unsized tail, 2026-11-10)

Implemented on branch `gstruct-g3` (from `memory-model` at `6983f95`), with the user's decisions
U7 (a) (the tstruct value rules deleted), U8 (a) (a `Box<S>` inside a place stays a value) and
U9 (b) (a `delete` rule for `Box<S>`, by MiniRust's `ComputeSize`).

**Syntax** (`ltype.v`, `lpath.v`; U4 (a)). `GStructLty L u lts : lty (gstructₛ L u 𝔄l)` and
`GPField L u lb K la : pctx 𝔅 (gstructₛ L u (𝔄lb ++ 𝔄 :: 𝔄la))`, with the notations
`StructLty L lts := GStructLty L false lts` and `PField L lb K la := GPField L false lb K la`
(global notations after the sections). The tail is the last field: `GPField L true lb K +[]`.
All the `lty`/`pctx` fixpoints match on the general constructors.

**Offsets and padding.** `tstruct_goffsets L 𝔄l` (the head offsets of `struct_hlay` and the tail
offset `hl_tail_offset` at the static alignment of the last field), `struct_goffsets L u`,
`struct_goffset L u` (`struct_offsets`/`struct_offset` for `u = false`), `tstruct_goffsets_snoc`,
`length_struct_goffsets`, `struct_goffset_lookup` (`bytes_layout.v`); `struct_vpad L u 𝔄l pm l`
(`own.v`): `struct_pad` for `u = false`, else the bytes outside the fields of the
value-dependent MiniRust type `lm_vmty (syn_meta …) pm` and the alignment.
`struct_vpad_tstruct_slice` (`tstruct_ty.v`): for a slice tail it is the padding of the sized
instance `S<[T; n]>`.

**Interpretation.** `struct_node L u` puts the fields at `struct_goffsets L u` and the padding at
`struct_vpad L u 𝔅l (prfn_pmeta r)` (the metadata of the refinement, i.e. of its last field);
`lty_fold (GStructLty L u lts) = gstruct_ty L u …`; in `Uniq` mode `cpd_own … (gstruct_ty L u
…)`. The rest of a place, `pctx_own K n pm m …`, takes the metadata `pm` of the refinement of the
hole (new argument): along the tails of structs with an unsized tail the padding depends on it
(`pctx_rpmeta K x pm`, `pctx_rfn_rpmeta`: the metadata of a plugged refinement from that of the
hole). `ltype_own_plug`/`ltype_own_gplug` are stated at `pctx_own K (lty_size lt) (prfn_pmeta
r)`; a rule that changes the hole keeps `pctx_own` when the new refinement has the same metadata
(`ltype_own_grfn_pmeta` of the old and the new hole, or `prfn_pmeta_sized`).

**Metadata of refinements.** `lty_pmok` is now a fixpoint on the place: slice place types, and
for `GStructLty L true` its last field (`ltys_lpmok`); `lty_rfn_pmeta` and
`ltype_own_rfn_pmeta` cover it. The last sibling after the hole of a field step of a struct with
an unsized tail must be `lty_pmok` (`ltys_tpmok u la`; for `u = false` it is `True`): it is part
of `pctx_noshr`, `pctx_owned`, `pctx_noderef` and `pctx_osub` (the instances of `PctxNoShr`,
`PctxOwnedPath` for `GPField` take it as a premise, solved by computation), and gives `pctx_tpmok K`
(`pctx_noshr_tpmok`, …; tactic `solve_tpmok`). `pctx_rfn_pmeta_get`, `pctx_rfn_pmeta_sized`,
`pctx_rfn_pmeta_change` (`pctx_acc.v`) take `pctx_tpmok K`; `pctx_rfn_pmeta` takes `pctx_ntail
K` (the first step is not a field step with `u = true`).

**Sizes.** `pctx_sized (GPField L u lb K la)` admits an unsized hole field when it is the tail (`u
= true ∧ 𝔄la = []`); new instance `pctx_sized_tail` (hence `PctxVSized (POwn n K)`,
`PctxOSized` and `pctx_osub` admit a tail path below the root, and a slice path below it).
`pctx_size (GPField L u …) = syn_bsize (gstructₛ L u …)`. `vmty_valid_vbsize`,
`tstruct_tail_vbound`, `tstruct_head_vbound`, `struct_field_vbound` (`lpath.v`: a field of a
value at a valid range lies at a valid range) for `pctx_own_valid_gen`/`pctx_ptrs_valid_gen`.

**Shared views** (`place_pshr.v`). `shr_pctx_view`, `pctx_sguards`, `wp_pctx_sexpr` have the
field case at any `u`: a head field of a struct with an unsized tail is guarded by
`vbytes_grd_tstruct_hfield`, the tail by `vbytes_grd_tstruct_tfield` (new file
`typing/tstruct_fields.v`, without the slice types so that the place files can import it; it
also holds `vbytes_frz_sub`/`vbytes_grd_sub`, moved from `tstruct_ty.v`), and the tail's
`node_view` comes from its shared view (`node_view_intro`).

**Projections** (`place_proj_base.v`). `pj_field L u` at any `u` (the tail is the last field);
`solve_proj_ctx` matches `gstruct_ty Lay u tyl`. `pu_field` (`proj_unf`, the unfolding of an
owned or unique leaf along a projection) stays at `u = false`.

**Box root conversions** (`typing/tstruct_place.v`, new): `tstruct_place L tyl ty :=
GStructLty L true (hmap OfTy tyl h++ +[SliceLty ty])`; `tctx_own_tstruct_to_oplace`,
`tctx_oplace_tstruct_to_own` (`p ◁ᵥ own_ty n (tstruct_ty H (tyl h++ +[slice_ty ty]))` ⇄ `p
◁ₗown{n} tstruct_place H tyl ty`), with `tstruct_own_place`, `oroot_ok_tstruct`,
`oroot_fr_tstruct`, `tstruct_place_pmok`, `lty_nrc_tstruct_place`, `tstruct_tail_aligned`.

**`delete` (U9)** (`tstruct.v`): `type_delete_own_tstruct_instr`, program `delete [UnOp
(SizeOfOp (LSTail (tstruct_lay H 𝔄l) (LSSlice (ty_bsize ty) (ty_align ty)))) (Proj 1 p);
#(ty_align S); Proj 0 p]` (MiniRust's `ComputeSize`), with `tstruct_inst_bsize`,
`tstruct_ty_vsize_inst`, `tstruct_size_of_eval`.

**Staged (left for G4), by making the `u = true` case `False`:** `lty_simple`, `pctx_simple`
(hence `pctx_usimple`: no tail path directly below a unique borrow), `lty_vok`, `lty_view` (the
view of the referent of a resolved unique borrow), `pctx_nosum` (no type-changing write inside a
struct with an unsized tail: its root is unsized), `lty_freeb` and `lty_omem_gen` (a struct with
an unsized tail is not freed by the generic drop; it is folded back and freed by the `delete`
rule). `lty_vsize (GStructLty _ true _) = syn_vbsize`.

**Examples.**
- `typing/examples/tstruct.v` (ported, U7 (a); the definitions `S_head`, `S_ty`, `S3_ty`,
  `S_len_offset`, `S_data_offset` are kept for `tstruct_uniq.v`): `get_type` (`&S<[i32; 3]>` unsized
  to `&S`, the referent viewed as `GStructLty S_head true +[OfTy usize; SliceLty i32]`
  (`tctx_change_vplace_shr`), `s.len` read below `PShr` (`type_read_place_instr`), the tail split
  at constants (`tctx_vplace_shr_split_const`) and `s.data[1]` read) and `bx_type` (`Box<S>` made
  a place by `tctx_own_tstruct_to_oplace`, `len` read, the tail split at the runtime index `i`
  and at `1`, `data[i]` written and read, joined and folded back): the same specifications; the
  programs read and write at the addresses of the place contexts (`get` no longer takes the
  intermediate references `&s.len`, `&s.data`, `&s.data[1]`, nor drops them).
- `typing/examples/pcell_tail.v` (ported): `&s.head` by `type_share_place_instr` below `PShr`.
- `typing/examples/tstruct_place.v` (new; for `b: Box<S>`): `replace_at_type` (read and write
  `b.len`, read and write `b.data[i]` at a runtime index: `(l, -[m; <[i := v]> xs])`, `n`,
  `xs !!! i`), `set_mut_type` (`'β: { let e = &mut b.len; b.data[i] = v; *e = m; } b`: a head
  field borrowed, the sibling element written while it is blocked, unblocked after `β`),
  `take_get_free_type` (move `b.len` out (`Moved`) and write it back, share `&b.data[i]` and read
  it, unblock, fold back and free by `type_delete_own_tstruct_instr`).

**Deleted** (U7 (a)): `type_tstruct_field_shr_instr`, `type_tstruct_tail_shr_instr`,
`type_tstruct_load_own_copy_field_instr`, `type_tstruct_load_own_copy_elem_instr`,
`type_tstruct_store_own_elem_instr` (`tstruct.v`; the address definitions `tstruct_field`,
`tstruct_tail`, `tstruct_elem` and `tstruct_ty_vvalid_len` stay for `tstruct_uniq.v`).

**Changed statements** (no rule statement changed; weakened or generalized classes and internal
lemmas):
1. The classes `PctxSized`/`PctxVSized`/`PctxOSized` admit a tail path (new instance
   `pctx_sized_tail`); the arm of `pctx_sized` is `if u then syn_sized 𝔄' ∨ 𝔄la = [] else
   syn_sized 𝔄'` (for `u = false` the former term).
2. `PctxNoShr`, `PctxOwnedPath`, `PctxRead` of a field step take `ltys_tpmok u la` (`True` for `u =
   false`; solved by a `Hint Extern` by computation); the instances are at any `u`
   (`pctx_no_shr_field L u …`, …). The other `PField` instances (`PctxSwf`, `PctxNoSlice`,
   `PctxSized`) are at any `u` too; `PctxSimple` stays at `u = false`.
3. Internal: `pctx_own` takes the metadata of the hole (`ltype_own_plug`, `ltype_own_gplug`,
   `wp_pctx_expr(_mask)`, `pctx_own_*`); `pctx_rfn_pmeta` takes `pctx_ntail K`;
   `pctx_rfn_pmeta_get`/`_sized`/`_change` take `pctx_tpmok K`; `pctx_root_sized` takes
   `pctx_ntail K`; `pctx_acc_field` is at any `u` and takes `pctx_swf K`, `pctx_tpmok K`;
   `lty_pmok` is a fixpoint (same meaning on slice places; `lty_pmok_sshape`); `lty_rfn_struct`,
   `lty_feq_struct_app`, `lty_vin_struct`, `prfn_rsv_struct`, `ltype_own_struct_field`,
   `struct_node_hmap_mono`, `struct_ltype_imp_unblockable`, `pj_field` are at any `u`;
   `vbytes_frz_sub`/`vbytes_grd_sub` moved to `tstruct_fields.v`.

**Deviations.**
1. The `u = true` cases of `lty_simple`, `pctx_simple`, `lty_vok` and `lty_view` are `False`
   (no unique places or resolved views of a struct with an unsized tail: stage G4).
2. No type-changing write inside a struct with an unsized tail (`pctx_nosum` is `False` at `u =
   true`: its root is unsized, and the retyping rules use a sized root). (§13.4's table allowed
   same-layout retyping of head fields.)
3. A struct with an unsized tail is not freed by the generic drop (`lty_freeb`); it is folded
   back and freed by `type_delete_own_tstruct_instr`.
4. `pu_field` (`proj_unf`: unfolding a leaf along a projection) stays at `u = false`: a leaf
   `OfTy (tstruct_ty …)` is unfolded at the root by `tctx_own_tstruct_to_oplace` (owned) or by
   the view change below `&shr`.
5. Usability: `done` on `pctx_osub (GPField … true …)` does not terminate (the examples use
   `simpl; tauto`); `tctx_oplace_tstruct_to_own` needs `tyl` given explicitly.

## Status after G3 (2026-11-10): notes for G4 and G5

- **G4** (unique places). Relax the `u = true` cases staged as `False`: `lty_simple`
  (`lty_troot`), `pctx_simple`/`pctx_usimple` (a tail path directly below a unique borrow),
  `lty_vok`, `lty_view` (`view_struct L true` is already general; its pad needs the metadata of
  the refinement of the closed hole, as `pctx_acc_field` does with `pctx_rfn_rpmeta`). The `Uniq`
  interpretation of `GStructLty L u` is already `cpd_own κ ξi (gstruct_ty L u …)`. The lemmas that
  fold a simple place back (`owned_bytes_unblock`, `struct_ofty_fold_uniq`) need the struct case
  at `u = true` through `vbytes_own_tstruct_split` and `tstruct_own_place`.
- **G5** (fat leaves at the tail): `pctx_fat (GPField L true lb K +[]) v = pctx_fat K v`, and the
  last child of `struct_node L true` at the flag `v`. With an unsized hole at a tail path, the
  pad of the struct depends on the hole's metadata: this is already threaded (`pctx_own K n pm`,
  `pctx_rpmeta`), so the closers only need `prfn_pmeta r' = prfn_pmeta r` as at the root today.

## Outcome: G4 (unique places of structs with an unsized tail, 2026-11-10)

Implemented on branch `gstruct-g4` (from `memory-model` at `a19b71b`). `&mut S` (`S =
tstruct_ty H (tyl h++ +[slice_ty ty])`) is a place, its head fields and the elements of its tail
are siblings directly below the borrow, and the place is folded back for the lender as the root
bytes of the struct. The T4 deviations are gone: the head stays reachable after an element of the
tail is borrowed, no `proph_indep` of the head is needed (the head is read, written or borrowed),
and the reads are the generic ones (no `Copy`-only head reads).

**Folding a struct with a slice tail back for the lender** (`ltype.v`).
- `ltys_troot`/`lty_troot`: the fields of a `GStructLty L true` directly below a unique borrow:
  simple head fields and, as the last field, a slice place of simple, sized elements
  (`lty_eroot`). `lty_froot lt := lty_eroot lt ∨ lty_troot lt` (the unsized referents that are
  folded back). Lemmas `ltys_troot_cons`, `ltys_troot_app`, `ltys_troot_inv` (the shape `lb h++
  +[lt]`, as an equality of dependent pairs; `inj_pair2_eq_dec` with the decidable equality of
  `syn_type`, no axiom).
- `cpd_contents_eager_tstruct`: the contents of the body of `&uniq S` from an eager node: the
  head fields by `fields_bytes_unblock`, the elements by `ltype_slice_bytes_unblock` and
  `elems_bytes_list`, the trailing padding at the length of the tail (`struct_vpad_tstruct_slice`),
  put together by `vbytes_own_tstruct_split`; the ghost parts and the prophecy equalizers of the
  fields, combined with `psnoc`. Helpers: `fields_node_app_gen` (any patterns),
  `pat_ok_struct_take_drop`, `ltype_own_esimple_inl`.
- `cpd_contents_eager`/`cpd_contents_eager_leaf` take `lty_simple lt ∨ (lty_froot lt ∧
  cpd_meta …)` (the troot case by `ltys_troot_inv`).
- The `Uniq` interpretation of `GStructLty L true lts` records `⌜lty_feq (GStructLty L true
  lts)⌝` (the fold equations of the slice place of the tail, as `ConcatLty`/`ArrayLty`/
  `AsSliceLty` do): `lty_ufeq (GStructLty _ u _) = if u then lty_feq … else True`; `lty_is_cpd0
  (GStructLty _ u _)` is `u = false`. For `u = false` nothing changes (`if false` reduces).
- `tstruct_ty.v` is now below `ltype.v` (it exports `slice_ty`, not `slice`; `array_ty_own_slice`
  moved to `slice_ty.v`, `tstruct_tail_aligned` and `tyl_lfts_app` to `tstruct_ty.v`).

**Paths directly below a unique borrow** (`lpath.v`, `pctx_acc.v`). `pctx_usimple (GPField L
true lb K la)`: `ltys_simple lb` and either a head field (`la` nonempty: `pctx_simple K ∧
ltys_troot la`) or the tail (`la = +[]`: `K` is slice steps of sized elements with
`pctx_esimple K`, as below a slice borrow). `lty_usimple_plug` concludes `lty_simple ∨ lty_froot`
(the tail's fold equations from `lty_ufeq`). `pctx_usimple_ntail` is deleted: the metadata of the
plugged refinement in `pctx_acc_uniq_cpd`/`vroot_acc_uniq_cpd` comes from that of the hole
(`pctx_rfn_pmeta_get`, moved before them). `pctx_usimple_core`, `pctx_usimple_app_l`,
`pctx_usimple_app_not`, `lty_ufeq_plug_change`, `ltype_own_cp_core`, `ltype_uniq_unblock_fold`,
`lty_share_view` have the new case. Instances (`tstruct_uniq.v`) `pctx_no_shr_uniq_tfield`,
`pctx_read_uniq_tfield` (hint externs, premise by the tactic `solve_usimple`).

**Root conversions and the tail at the root** (`typing/tstruct_uniq.v`, rewritten; U7 (a)).
- `type_uniq_tstruct_to_vplace_instr`: `+[p ◁ᵥ &uniq{κ} (tstruct_ty H (tyl h++ +[slice_ty
  ty]))] Skip (λ _, +[p ◁ₗ{κ} tstruct_place H tyl ty]) (λ post '-[m], post -[(m, [])])`;
  `type_vplace_tstruct_to_uniq_instr` back (as the slice ones, by `cpd_unfold_uniq` and
  `cpd_fold_uniq` with `tstruct_ofty_own`, which is `tstruct_own_place_gen 0`).
- `uniq_hole_conv_tstruct`/`uniq_root_conv_tstruct`: a change of the slice place at the hole of
  `Ks` (concatenation steps) in the tail, at the root (`cpd_rebody`, `osub_conv` at
  `GPField H true lb Ks +[]`, `cpd_contents_eager` with `lty_troot`). The six rules
  `type_uniq_tstruct_{split_path,split_const,join_path,join_const,subslice_to_array,
  array_to_subslice}_instr` are their instances (as the `type_uniq_slice_*` rules, with
  `ltys_simple lb`).
- Facts of `tstruct_place`: `lty_fold_tstruct_place`, `tstruct_place_rsv/_wit/_den/_pmeta/_pat/
  _feq`, `ltys_simple_feq`. `slice_own_elems_gen m` and `tstruct_own_place_gen m` (`Owned m`,
  `▷^m`; the old lemmas are their `m = 1` instances).

**Example** (`typing/examples/tstruct_uniq.v`, ported). `len_elem_type`: `a: &mut S<[i32; 3]>`
unsized to `s: &mut S`, made a place, its tail split at `i` and `1`; `n = s.len` read,
`e = &mut s.data[i]` borrowed at `α`, then `s.len = v` written and `m = s.len` read while the
element is borrowed, and `h = &mut s.len` borrowed as its sibling; `s` is given up with both holes
blocked (`tctx_drop_vplace_uniq`). Specification: `i < 3`, and for the borrows `h` (current `v`)
and `e` (current `data[i]`), the final value of `a` is `(final h, data[i := final e])`.

**Deleted.** `type_tstruct_field_uniq_copy_instr`, `type_tstruct_tail_uniq_instr` and their
helpers (`tstruct_ty_vvalid_tail`, `tstruct_ty_lft_tail`, `psnoc_inj_r`), `tstruct_tail`
(`tstruct.v`), the duplicate `tstruct_ty_vvalid_len` of `tstruct.v` (the one of
`tstruct_place.v` takes its name), and the value-level helpers of `tstruct_ty.v` that no rule
uses any more (`tstruct_field_fv_sub`, `tstruct_tail_fv_sub(_gen)`, `tstruct_elem_fv_sub/_repl`,
`tstruct_field/tail_bound`, `tstruct_field/tail_lookup`, `vbytes_grd_tstruct_field/_tail/_inst`,
`tstruct_ty_gho_own_inst`, `tstruct_ty_shr/pers_inst`, `tstruct_ty_shr/pers_field`,
`tstruct_ty_gho_own_field_copy`, `tstruct_ty_vvalid_inst`, `syn_vmty_tstruct'`,
`syn_fval_tstruct`, `mapM_insert`, `zip_snoc`).

**Changed statements** (no kept rule statement changed; weaker class premises and internal
lemmas):
1. `PctxNoShr (PUniq κ K)` and `PctxRead (PUniq κ K)` admit a head-field or tail path of a
   struct with a slice tail (`pctx_usimple`).
2. `cpd_contents_eager`, `cpd_contents_eager_leaf`, `cpd_eager_plug`, `lty_usimple_plug`:
   `lty_eroot` → `lty_froot`.
3. `pctx_usimple_retype` and `pctx_no_shr_retype` take `pctx_nosum K` (a retyped tail path is
   not below a unique borrow); `pctx_no_shr_retype` is a lemma, not an instance (no use relied on
   it).
4. `lty_is_cpd0`, `lty_ufeq` and the `Uniq` interpretation at `GStructLty L true` (above).

**Deviations.**
1. Resolution is not extended: `lty_vok` and `lty_view` are still `False` at `u = true`, so
   `type_resolve_place_instr`/`type_giveup_vplace_uniq_instr` do not apply to a place rooted at
   `&uniq S` (nor to a nested `&uniq S`). Such a place is given up by `tctx_drop_vplace_uniq`
   (blocked or prophecy-independent leaves, as in the example) or folded back to the borrow
   (`type_vplace_tstruct_to_uniq_instr`, after rejoining the tail). Extending them needs
   `view_struct L true` with the trailing padding at the metadata of the refinement, the share
   of the tail's slice place into its view (`share_view_struct` at `u = true`), and the troot
   case of `lty_vok_cpd`/`uniq_res_cpd` (about the size of `cpd_contents_eager_tstruct`).
2. `lty_simple` and `pctx_simple` stay `False` at `u = true`: the fields of `&mut S` are reached
   only directly below the borrow (§13.7 "what remains"); a sized `tstructₛ` (U3) is not a
   simple place either.
3. The tail is a slice place only (`lty_eroot`); a struct with a nested unsized tail as the tail
   (`lty_troot` recursively) is not provided (no use; `vbytes_own_tstruct_split` is for a slice
   tail).
4. Not done (optional parts of the task): `pu_field` at `u = true` (G3 deviation 4) and the
   non-terminating `done` on `pctx_osub (GPField … true …)` (G3 deviation 5; the examples still
   use `simpl; tauto`). For `pctx_usimple` the new tactic `solve_usimple` is used by the hints.

## Status after G4 (2026-11-10): notes for G5

- **G5** (fat leaves at the tail, U5 (b)). The tail case of `pctx_usimple` needs slice steps
  (`K ≠ PHole`): with a fat leaf at the tail, `pctx_usimple (GPField L true lb PHole +[])` and the
  last field of `ltys_troot` may also be a fat leaf (`OfTy`/`Blocked` of `slice_ty ty` at
  `rbytes`); `cpd_contents_eager_tstruct` then takes the tail's root bytes from the leaf instead
  of `elems_bytes_list`, and `lty_usimple_plug`'s tail case gives `lty_troot` of a leaf. The root
  conversions could then be stepwise (`OfTy (tstruct_ty …) ⇄ GStructLty L true …` in `Uniq`
  mode, generalizing `struct_ofty_unfold_uniq`), replacing the shape-specific
  `type_uniq_tstruct_to_vplace_instr`.
- The resolution of `&uniq S` places (deviation 1) is independent of G5 and can be done first.

## Outcome: G4b (resolution of `&uniq S` places, `pctx_osub` by `done`, 2026-11-10)

Implemented on branch `gstruct-g4b` (from `memory-model` at `7f2f428`): the leftovers of G3/G4.

**Resolution at `u = true`** (G4 deviation 1). A place rooted at `&uniq S` (`S` a struct with a
slice tail) is given up with unblocked prophetic leaves by `type_giveup_vplace_uniq_instr` (no
statement change): its prophecy is resolved to the denotation of the place, the unblocked leaves
shared into their views.
- `lty_view (GStructLty L u lts)` is `view_struct κ L u …` at every `u` (was `False` at `u =
  true`): the fields at `struct_goffsets L u`, and a guard of `struct_vpad L u 𝔅l (prfn_pmeta r)`,
  the trailing padding at the metadata of the refinement.
- `lty_vok (GStructLty _ true lts)` (`place_res_view.v`) is `ltys_tvok lts` (`lty_vok_tstruct`):
  the head fields as the fields of a struct (`lty_nslice ∧ lty_vok`), the tail a slice place type
  of sized elements (`lty_sshape ∧ lty_esized ∧ lty_vok`, as the root of a slice borrow).
  `ltys_tvok_inv` (the shape `lb h++ +[lt]`), `ltys_tvok_troot` (it is `lty_troot`, so the place is
  folded back for the lender), `ltys_tvok_lpmok`, `lty_vok_fields`.
- `lty_nslice` is `False` for `GStructLty _ true _` too (a struct with an unsized tail is a fat
  place: not a field, a pointee of an owned pointer, a payload or an element of a place whose
  view is produced); the referent of a nested unique borrow (`lty_vok (UniqLty lt' _)`) is not a
  struct with an unsized tail (`if u then False else True`: a nested `&uniq S` would be a fat
  pointer node, §14). Both keep the former meaning (before, `lty_vok` was `False` there).
- Sharing into the view (`lty_share_view`): `share_view_gstruct` (any `u`, given the validity of
  the fields at their value-dependent sizes, `fields_vvalid`), with `share_view_struct` (`u =
  false`) and `share_view_tstruct` (the head fields at their static sizes by
  `tstruct_fields_vbound`, now public, the tail at its length by `tstruct_tail_vbound`) as its
  instances. `fields_share_view` takes `fields_vvalid` (`fields_valid_vvalid`,
  `fields_vvalid_app`).
- `lty_vok_cpd` concludes `lty_simple ∨ lty_esimple ∨ lty_troot`; `uniq_res_cpd` takes the troot
  case to `cpd_contents_eager` (G4's `cpd_contents_eager_tstruct`). `lty_vok_pmok` has the
  `u = true` case. `lty_view_depth_mono`, `lty_view_guard_proph` (with `fields_view_guard_proph`
  taking only `lty_vok` of the fields) are at any `u`.
- `view_pctx_acc` (`place_res_ops.v`; the view of a sub-place of a view) has the field case at
  any `u`. Its closer takes the new premise `⌜prfn_pmeta r' = prfn_pmeta r⌝` (the trailing padding
  of a struct with an unsized tail depends on the metadata of the hole along its tail,
  `pctx_rfn_pmeta_change`); the five callers (`place_read.v`, `place_share.v`,
  `place_res_ops.v`) give it by reflexivity or, for an unblocked leaf, by sizedness
  (`prfn_pmeta_eq_sized`).

**`pctx_osub` by `done`** (G3 deviation 5). The hang could not be reproduced on the current code:
`done` on `pctx_osub (GPField … true …)` (and on the `pctx_wty_moved` premises with tail paths)
terminates at once at every use, and on the generic forms (a variable head `lb`, a variable or
concrete hole). It was observed during G3's development, before `ltys_tpmok`/`ltys_lpmok` took
their final form as plain fixpoints. The `simpl; tauto` workarounds in `examples/tstruct.v` and
`examples/tstruct_place.v` are replaced by `done` (each first checked as `timeout 60 done`; both
files build in about 20 s, as before).

**Example** (`typing/examples/tstruct_uniq.v`). `set_give_type`: `a: &mut S<[i32; 3]>` unsized to
`s: &mut S`, made a place, its tail split at `i` and `1`; `s.data[i] = v` and `s.len = m`
written; `s` given up by `type_giveup_vplace_uniq_instr` (all leaves unblocked). Specification:
`i < 3`, and the final value of `a` is `(m, data[i := v])`.

**Deleted.** `lty_vok_sshape` (unused).

**Changed statements** (no rule statement changed):
1. Definitions that rules mention: `lty_vok` (the `u = true` case, and the nested-borrow referent
   case spelled `if u then False else True`), `lty_nslice` (`False` at `u = true`), `lty_view`
   (`u = true`).
2. Internal: `lty_vok_cpd` (one more disjunct), `view_pctx_acc` (closer premise on the metadata),
   `fields_share_view` (`fields_vvalid`), `fields_view_guard_proph` (weaker premise),
   `tstruct_fields_vbound` (no longer `Local`).

**Deviations.**
1. `type_resolve_place_instr` is not extended to the *root* of a `&uniq S` place (resolving the
   root to a `ResUniqLty`): `vroot_own (ResUniqLty …)` and `vroot_res_uniq_cpd` are for a thin
   pointer (`Sized`), as for `&uniq [T]`. A place rooted at `&uniq S` is given up by
   `type_giveup_vplace_uniq_instr` (above); a place rooted at an owned location resolves its
   sub-places by `type_resolve_place_instr` as before (also inside a `Box<S>`, since G3).
   A nested `&uniq S` (in a field or a box) is not a place (fat pointer nodes, U8).
2. `pu_field` at `u = true` (G3 deviation 4) is not done: unfolding a leaf `OfTy (tstruct_ty …)`
   along a projection needs an unsized leaf below the root, i.e. G5's fat leaves at tail paths
   (and `struct_ofty_unfold` at `u = true`). It is left to G5's stepwise conversions.

## Status after G5 stage 1 (2026-11-10): fat positions along tail paths; the rest of G5 not done

Branch `gstruct-g5` (from `memory-model` at `3374d88`). Stage 1 is the infrastructure of U5 (b)
for owned places: the B1 (b) fat-position flag now reaches the tail of a struct with an unsized
tail. No rule statement changed; no new rule yet.

**The flag at the struct node** (`ltype.v`). In `Owned` mode at a fat position (`v = true`),
`GStructLty L u lts` interprets its fields through `hmap_lastb (λ _ b lt, ltype_own_gcp c (u && b)
lt (Owned m)) true lts`: the last field is at a fat position iff `u = true`, the others are not.
At `v = false` the node is the former `hmap` term (`if v then … else …`), so every proof at a
non-fat position computes as before. Helpers: `hmap_lastb` (with `_const`, `_app_last`,
`_app_cons`, `_true`), `hlast_prop` (`_last`, `_impl2`), `fields_node_hmap_lastb(_mono)`,
`tstruct_last_sized`.
- `lty_fatb` (leaves, and structs with an unsized tail whose last field is `lty_fatb`;
  `ltys_lfatb`, `lty_fatb_struct`): the place types whose interpretation depends on the flag.
  `ltype_own_gcp_nonleaf` and `ltype_vown_nonleaf` take `lty_fatb lt = false` (was `lty_leafb`).
- Generalized to the tail: `ltype_own_gcp_sized`, `ltype_own_gcp_owned_depth_mono`,
  `ltype_own_grfn_pmeta` (now by induction; `ltype_own_rfn_pmeta` is its instance),
  `ltype_own_ginl_sized`, `ltype_vown_freeb_sized`; `ltype_own_gcp_intro` and
  `ltype_vown_intro_nshr` take `lty_leafb lt = true ∨ lty_fatb lt = false`.

**Contexts** (`lpath.v`, `pctx_acc.v`).
- `pctx_fat` is a fixpoint: `pctx_fat (GPField _ u _ K la) v = u && hnilb la && pctx_fat K v`, so
  `pctx_fat (GPField L true lb K +[]) v = pctx_fat K v` (as decided); `pctx_fat_false`,
  `pctx_fat_true` (a hole at a fat position has the kind and sizedness of the root, through
  `syn_sized_tstruct`), `pctx_fat_andb`.
- `pctx_gown v K` (with `pctx_own := pctx_gown false`): the rest of a place whose root is at a fat
  position. Needed because the *last sibling* after a head-field step of a struct with an unsized
  tail at a fat position is itself at one (e.g. the tail leaf `OfTy (slice_ty ty)` of a `Box<S>`
  while `b.len` is accessed): `fields_gown (v && u)` for the siblings after the hole, and the hole
  at `v && u && hnilb la`. At `v = false` it computes to the former `pctx_own`.
  `pctx_gown_ntail` (the flag only matters along tail steps). The lemmas `pctx_own_in`, `_set`,
  `_blk_cons`, `_blk_cons_below`, `_depth_mono`, `_valid_gen`, `_valid`, `_mode_le`, `_reset` and
  `wp_pctx_expr(_mask)` are stated at `pctx_gown v` (implicit `v`; the former statements are
  their `v = false` instances).
- `ltype_own_gplug` (statement: `pctx_gown v K` instead of `pctx_own K`): the hole at `pctx_fat K
  v` along tail steps, by induction on `K`; `ltype_own_gstruct_field` (one field step at either
  flag).
- `pctx_gacc` (same statement) is proved by `pctx_gacc_gen`, with the field case
  `pctx_gacc_field` at either flag (the closers rebuild the node with `fields_gown`);
  `pctx_acc_gres` takes `∀ lt', lty_fatb (pctx_plug K lt') = false`.
- `place_slice.v`: `osub_gconv`/`step_gconv` (the sub-slice conversions at either flag, so that
  `tctx_oplace_osub_gen` and the split/join rules still hold when a sibling of the tail path is
  a fat leaf); `osub_conv` is their `v = false` instance; `lty_sshape_plug_nonleaf` deleted
  (superseded by `lty_sshape_fatb`).

**Not done (the rest of G5)**, in the order they build on each other:
1. *The tail as a leaf of an owned place.* `SliceLty ty ⇄ OfTy (slice_ty ty)` at the tail hole
   `GPField L true lb PHole +[]` of a `Box<S>` place. `OfTy → SliceLty` is an instance of
   `tctx_oplace_change_hole` (the hole is at `pctx_fat K true`; the root bytes of a slice are
   the elements and the array padding). `SliceLty → OfTy` needs the alignment of the tail
   (`struct_pad (array_lay n 𝔄) …` of `rbytes (slice_ty ty)`), which is in the padding of the
   struct (`struct_vpad`, i.e. in `pctx_gown`), not in the hole: a dedicated rule through
   `ltype_own_gstruct_field` and `tstruct_tail_aligned`.
2. *Whole-tail share and borrow at a fat hole* (`&b.data`, `&mut b.data`):
   `type_share_oplace_fat_instr`/`type_borrow_oplace_fat_instr` for `K` with `pctx_fat K true`,
   program `MkTuple [pctx_vexpr (POwn n K) p; Proj 1 p]` (§13.4), from `pctx_gacc` (which now
   gives the hole at the fat flag) as `type_share_oplace_root_instr` does at the root; the
   metadata of the result is the root's (`pctx_rpmeta`, `pctx_fat_true`). The unblocking rules
   `unblock_tctx_oplace(_shr)` are stated at any hole and go through `ltype_own_gplug`; they
   should need no new statement.
3. *Unique places* (`&mut s.data` for `s: &mut S`): the `Uniq`-mode body of `GStructLty L true`
   (`cpd_own … (λ p', struct_node L u (hmap … false …))`) is a root pointee, so it should take
   `hmap_lastb … true` as the owned node at a fat position; then `pctx_usimple` with `K = PHole`
   at the tail, `ltys_troot` with a fat leaf last, `cpd_contents_eager_tstruct` from the leaf's
   `rbytes`, `pctx_acc_uniq_cpd` through `ltype_own_gplug` at `v = true`, and a reborrow rule at a
   fat hole below `PUniq` (program as in 2., with the metadata of the unique root).
4. *Shared places* (`&s.data` for `s: &S`): a share of the whole tail from the shared view of the
   tail (`node_view`), producing `&shr{κ} [T]` at the same program.
5. *Stepwise conversions* (`struct_ofty_unfold` at `u = true` at fat positions, replacing
   `tctx_own_tstruct_to_oplace` and `type_uniq_tstruct_to_vplace_instr`) and `pu_field` at
   `u = true` (G3 deviation 4).
6. Examples (`Box<S>`: `&b.data`, `&mut b.data` with `b.len` read meanwhile; `&mut S`; `&S`).

**Notes for D1 (c)** (whole-referent reborrow of a `&uniq [T]` referent). D1 (c) needs a reborrow
at the fat root of a unique place (`K = PUniq κ PHole`, program `&ᵘ p` or the fat pointer itself,
as `type_borrow_oplace_root_instr` at an owned root). Item 3 needs the same thing at a tail path
below `PUniq`. Stage 1 does not make D1 (c) harder: in `Uniq` mode leaves already hold
value-dependent bytes (the flag is ignored there, `ltype_own_gcp_uniq`), and the new
`pctx_gacc`/`ltype_own_gplug` are generic in the root flag. If item 3 interprets the body of a
unique borrow at a fat position (as above), one rule for "a fat hole below `PUniq`" (root or tail
path, `pctx_fat K true` for the context below the borrow) serves both D1 (c) and item 3.

## Outcome: G5 stage 2 (whole-tail reborrows of boxes, 2026-11-10)

Branch `fat-uniq-holes` (from `memory-model` at `1c5d6e2`), together with D1 (c) of
`deep-projection-rules.md` ("Outcome: D1 (c)"). Items 2 and (for boxes) 1 and 6 of the to-do
list of "Status after G5 stage 1" are done; items 3–5 are not (below).

**Rules** (`typing/place_fat.v`, new).
- `type_borrow_oplace_fat_instr E L I p n K α ty`: `PctxNoShr K → pctx_fat K true = true →
  syn_kind 𝔅 = MKLen → lctx_lft_alive E L (pctx_alv (POwn n K) (OfTy ty)) → lctx_lft_incl E L α
  (pctx_blft (POwn n K)) → elctx_sat E L (ty_outlives_E ty α) → typed_instr E L I +[p ◁ₗ
  pctx_plug (POwn n K) (OfTy ty)] (&ᵘ (MkTuple [pctx_vexpr (POwn n K) p; Proj 1 p])) (λ w, +[w ◁ᵥ
  &uniq{α} ty; p ◁ₗ pctx_plug (POwn n K) (Blocked ty α)]) (λ post '-[x], λ mask π, ∀ m1,
  uniq_bor_current m1 = pctx_get (POwn n K) x.1 → post -[m1; (x.1, (pctx_vpath (POwn n K),
  uniq_bor_ξi m1) :: x.2)] mask π)`: `&mut b.data`. The leaf at the fat hole (root bytes,
  `rofty_owned`) becomes the body of the new borrow at its metadata; the blocked leaf gives back
  root bytes of that metadata (`rblk_owned`). The program is MiniRust's `widen(root.metadata)`:
  the address of the hole and the metadata of the root (`pctx_fat_pmeta`: along a tail path the
  metadata of the hole is the root's).
- `type_share_oplace_fat_instr` (same premises, with `α` alive): `&ˢ (MkTuple […])`, result `w
  ◁ᵥ &shr{α} ty` and `ShrBlocked ty α` at the hole (`rofty_owned_share`): `&b.data`.
- The unblocking needed no new rule: `unblock_tctx_oplace` and `unblock_tctx_oplace_shr` apply
  at the fat hole as they are (as predicted).
- Helpers: `pctx_fat_pmeta`, `pctx_fat_uend`, `pctx_fat_valid` (the hole of a tail path of a
  value at a valid range is at a valid range, by `struct_field_vbound`), `fat_vvalid`,
  `oroot_ok_pm_valid` (the metadata of a fat root is valid; read from the root before the
  access, as the accessor does not return it).

**Boxes with the tail as a leaf** (`place_fat.v`; item 1 for the root).
`tstruct_fplace L tyl ty := GStructLty L true (hmap OfTy tyl h++ +[OfTy (slice_ty ty)])`,
`tstruct_fat_own_gen` (the root bytes and ghost of the struct ⊣⊢ the place at a fat position, in
`Owned m` mode: the head fields by `fields_ofty_own`, the tail leaf `rofty_owned` from the tail
bytes of `vbytes_own_tstruct_split`, the trailing padding by `struct_vpad_tstruct_slice`),
`tctx_own_tstruct_to_ofat`/`tctx_ofat_tstruct_to_own` (`p ◁ᵥ own_ty n (tstruct_ty H (tyl h++
+[slice_ty ty]))` ⇄ `p ◁ₗown{n} tstruct_fplace H tyl ty`), `tstruct_fplace_pmok`,
`lty_nrc_tstruct_fplace`. Together with `tctx_own_tstruct_to_oplace` (the tail as the slice
place) this gives `SliceLty ty ⇄ OfTy (slice_ty ty)` at the tail of a box place through the box
value, when the rest of the place is unblocked. The dedicated in-place rule (any owned place,
with blocked siblings; the tail alignment from the struct's padding) is not done.

**Examples** (`typing/examples/tstruct_fat.v`, new; `b: Box<S>`, `S = { len: usize, data: [i32] }`):
- `set_tail_type`: `let n = { let r = &mut b.data; let n = b.len; r[i] = v; n }; (b, n)`: the
  tail borrowed whole at `β`, the head field read while it is blocked, `r[i]` written through
  the slice place of `r`, `r` dropped, `b.data` unblocked, the box folded back. Specification: `i
  < length data`, result `(l, -[len; data[i := v]])` and `len`.
- `len_tail_type`: `let (n, k) = { let s = &b.data; (b.len, s.len()) }; (b, n, k)`: result the
  box unchanged, `len` and `length data`.

**Not done (the rest of G5)**, in order:
1. The dedicated in-place tail conversion `SliceLty ⇄ OfTy (slice_ty)` at any owned hole (above).
2. Item 3, unique places (`&mut s.data` for `s: &mut S`): the `Uniq`-mode body of `GStructLty L
   true` is still interpreted with `hmap … false` (the tail is not at a fat position); then
   `pctx_usimple` with `K = PHole` at the tail, `ltys_troot` with a fat last leaf,
   `cpd_contents_eager_tstruct` from the leaf's root bytes, and a reborrow at the fat hole below
   `PUniq` (the proof of `type_borrow_oplace_fat_instr`, below a unique borrow, i.e. through
   `vroot_acc_uniq_cpd`). The whole referent of a unique borrow is done (D1 (c),
   `type_borrow_vplace_uniq_fat`), so the "one rule for a fat hole below `PUniq`" is still to be
   completed for tail paths.
3. Item 4, `&s.data` for `s: &S` (a share from the shared view of the tail).
4. Item 5, the stepwise conversions (`struct_ofty_unfold` at `u = true` at fat positions) and
   `pu_field` at `u = true`; with them `tctx_own_tstruct_to_ofat` would be derived.

## Outcome: G5 stage 3 (whole-tail reborrows of unique borrows, 2026-11-10)

Branch `gstruct-g5b` (from `memory-model` at `959c23f`). Item 2 of the list of "Outcome: G5
stage 2" (unique places, `&mut s.data` for `s: &mut S`) is done, with one rule for the whole
referent, nested nodes and tails ([type_borrow_place_fat_instr]); of item 4, the stepwise
conversions at the whole referent of a unique borrow are done. Items 1 (the in-place
`SliceLty ⇄ OfTy` conversion), 3 (`&s.data` for `s: &S`) and `pu_field` at `u = true` are not
done (below, with what they need).

**The body of a unique borrow is at a fat position** (`ltype.v`). The `Uniq`-mode body of
`GStructLty L true lts` is `struct_node L true (hmap_lastb (λ _ b lt, ltype_own_gcp false b lt
(Owned 0)) true lts)`, i.e. the `Owned 0` interpretation at a fat position: its tail holds the
root bytes of its value. For every other compound place the flag does not matter
(`ltype_own_gcp_nonleaf`), so:
- `ltype_own_uniq_cpd` (new): the `Uniq` interpretation of a compound place is `cpd_own … (ltype_own_gcp
  false true lt (Owned 0))`; `ltype_own_cp_uniq_cpd` (the former statement) takes `lty_fatb lt =
  false`; `ltype_own_cp_uniq_plug` (internal) states the fat body.
- `cpd_contents_eager_fat` (new; the body at a fat position); `cpd_contents_eager` and
  `cpd_contents_eager_leaf` (former statements) take `lty_fatb lt = false` in the `lty_froot`
  case. `cpd_unfold_uniq`, `cpd_fold_uniq`, `cpd_own_unblock_fold` and `owned0_unblock_fold` are
  stated at the fat body (for every concrete place they used, the two are convertible).
- A fat leaf records the metadata of its refinement: `rofty_rel m ty lr := ∃ x, place_rfn_rel lr x ∗
  ⌜syn_pmeta x = syn_pmeta (place_rfn_wit lr)⌝ ∗ rofty_owned m ty x` is the unblocked leaf of
  `rleaf_owned_s`, and `rshr_blocked_owned` records the same equation (as `ofty_uniq` does; for a
  sized type it is trivial, `rofty_rel_sized`). Needed for the eager contents of a body whose tail
  is a leaf with a prophetic refinement. `gleaf_ofty_eq` gains the conjunct.
- `ltys_troot`: the tail may be a leaf of a slice of sized elements (`lty_sleaf lt := lty_leafb lt
  = true ∧ lty_esized lt`), besides a slice place. `cpd_contents_eager_tstruct` covers both, through
  `tstruct_tail_bytes_unblock` (the root bytes of the tail: the elements and their padding, or the
  root bytes of the leaf at the metadata of its refinement, `rleaf_owned_s_bytes_unblock`) and
  `vbytes_own_tstruct_split_gen` (`tstruct_ty.v`; any tail type, through `vbytes_own_same` and
  `base`).
- `ltype_own_gcp_core` (the former `ltype_own_cp_core` at any flag) and `ltype_vown_uniq`.

**The accessor gives the hole at its flag** (`lpath.v`, `pctx_acc.v`). `pctx_hfat K v` is the flag
of the hole of `K` from a root at the flag `v`: the root's along tail steps, `true` below a
`PUniq` (its body), `false` below the other pointer, sum and slice steps. `pctx_acc_stmt K lt` is
now `pctx_gacc_stmt K false lt` (the hole at `pctx_hfat K false`; for a hole that is not on a tail
path directly below a unique borrow this is the former statement); `pctx_gacc_gen` is one
induction for all steps (the field step `pctx_gacc_field`, the non-fat steps through
`pctx_gacc_nonfat`, the unique borrow with the body at the fat flag, `pctx_acc_uniq_cpd`);
`pctx_acc_field` and `pctx_acc_gres` are deleted. `pctx_vfat (PUniq κ K)` is `pctx_hfat K true`
for a nonempty `K` (`false` at the whole referent, in `Uniq` mode), and `vroot_acc_uniq` returns
the hole at that flag (`pctx_vacc_fres`; `pctx_vacc_res_fres` is replaced by
`pctx_vacc_res_fres_uend`).
- `pctx_usimple (GPField L true lb PHole +[])`: the whole tail, a slice of sized elements
  (`syn_esized`), with simple head fields; `lty_usimple_plug` gives a fat leaf at the tail
  (`lty_simple_esized_leafb`). So `PctxNoShr`/`PctxRead` admit the tail hole of `&mut S` and,
  with the fat leaf as the last sibling, the head fields while the tail is borrowed.

**One mutable borrow rule** (`place_puniq.v`).
- `type_borrow_vplace_fat_instr E L I p K α ty`: `pctx_vtail K = true → syn_kind 𝔅 = MKLen →
  lctx_lft_alive E L (pctx_alv K (OfTy ty)) → lctx_lft_incl E L α (pctx_blft K) →
  elctx_sat E L (ty_outlives_E ty α) → typed_instr E L I +[p ◁ₗ pctx_plug K (OfTy ty)]
  (&ᵘ (MkTuple [pctx_vexpr K p; Proj 1 p])) (…as type_borrow_place_instr…)`, for a leaf on a tail
  path below the root pointer (`pctx_vtail`: an owned pointer, or a unique borrow with a nonempty
  tail path). The proof of `type_borrow_oplace_fat_instr` generalized (the pointer metadata is
  read from the root, `vroot_own_vrmeta_valid`); `type_borrow_oplace_fat_instr` (same statement)
  is its `POwn` instance.
- `pctx_bok K := syn_sized 𝔅 ∨ syn_vsized 𝔅 ∧ is_Some (pctx_uend K) ∨ syn_kind 𝔅 = MKLen ∧
  pctx_vftail K = true` (one more disjunct; `pctx_vftail`: a nonempty tail path below the root
  pointer), and `pctx_vfexpr` gives `MkTuple [pctx_vexpr K e; Proj 1 e]` on such a path
  (`pctx_vfexpr_vftail`), so `type_borrow_place_fat_instr` (same statement) covers the sized
  leaves, the whole referent of a unique borrow (at the root or a nested node) and the tails.
- `unblock_tctx_vplace_deep` and `unblock_tctx_oplace_deep` lose their `Sized 𝔅` (the leaf at
  a fat position, `gblocked_fire`).

**Stepwise conversions** (`place_fat.v`; item 4, at the whole referent of a unique borrow).
`vplace_conv_tstruct_unfold`/`_fold` and `type_unfold_vplace_tstruct_instr`/
`type_fold_vplace_tstruct_instr`: `p ◁ₗ pctx_plug K (OfTy (tstruct_ty H (tyl h++ +[slice_ty ty])))
⇄ p ◁ₗ pctx_plug K (tstruct_fplace H tyl ty)` (program `ReBor`) for `is_Some (pctx_uend K)`, by
`cpd_unfold_uniq`/`cpd_fold_uniq` and `tstruct_fat_own_gen` at `Owned 0`. Facts of
`tstruct_fplace`: `tstruct_fplace_eq`, `lty_fold_tstruct_fplace`, `lty_rfn_tstruct_fplace`,
`_rsv`, `_den`, `_pat`, `_feq`.

**Example** (`typing/examples/tstruct_uniq_fat.v`, new). `set_tail_uniq_type`: `fn
set_tail_uniq(s: &mut S, i, v) -> (&mut S, usize) { let n = { let r = &mut s.data; let n = s.len;
r[i] = v; n }; (s, n) }`: `s` made a place (`type_uniq_to_vplace_instr`) and its referent unfolded
(`type_unfold_vplace_tstruct_instr`), `&mut s.data` by `type_borrow_place_fat_instr` (program
`MkTuple [Proj 0 s +ₗ #S_data_offset; Proj 1 s]`), `s.len` read while the tail is borrowed, `r[i]`
written, `r` dropped, the tail unblocked (`unblock_tctx_vplace_deep`), the referent folded and the
place made a borrow again (`tctx_vplace_to_uniq`). Specification: `i < length data`, the returned
borrow has the current value `(len, data[i := v])` and the future of `s`, and `n = len`.

**Statement changes.** Weakenings: `unblock_tctx_vplace_deep`, `unblock_tctx_oplace_deep` (no
`Sized`), `pctx_bok` (one more disjunct), `PctxNoShr`/`PctxRead` below `PUniq` (`pctx_usimple`
admits the tail hole), `ltys_troot` (a fat leaf at the tail). Definitions: the `Uniq` body of
`GStructLty L true`, `rleaf_owned_s`/`rshr_blocked_owned` (the metadata equation), `pctx_vfat`
(below `PUniq`), `pctx_vfexpr` (tail paths). Internal: `pctx_acc_stmt`/`pctx_closer`/
`pctx_acc_res` (now notations for the flagged forms), `ltype_own_cp_uniq_cpd`,
`cpd_contents_eager(_leaf)` (premise `lty_fatb lt = false`), `cpd_unfold_uniq`, `cpd_fold_uniq`,
`owned0_unblock_fold`, `cpd_own_unblock_fold` (fat body), `gleaf_ofty_eq`, `vroot_acc_uniq(_cpd)`
(the hole at its flag), `pctx_vfat_uend` replaced by `ltype_vown_uend`.

**Deleted.** `pctx_acc_field`, `pctx_acc_gres`, `pctx_vacc_res_fres`, `pctx_vfat_uend`.

**Interaction with M7 (b)** (a `PatShrBlocked` case of `leaf_uniq`; chosen by the user, to be implemented after this stage). Not affected in its
substance: M7 is about the whole referent, which stays in `Uniq` mode (`pctx_vfat (PUniq κ PHole)
= false`, `ltype_vown_uend`). A shared tail of `&mut S` (`&s.data` keeping `s`) is not M7: the
tail is in the `Owned 0` body, where a `ShrBlocked` fat leaf already has an interpretation
(`rshr_blocked_owned`) and is accepted by `ltys_troot` and by the eager contents
(`rleaf_owned_s_bytes_unblock`); it needs the fat-hole share rule below `PUniq` (as
`type_share_oplace_fat_instr`, generalized like the borrow rule). If M7 (b) is chosen, its
`Uniq`-mode leaf would sit beside these `Owned 0` fat leaves without interfering: `leaf_uniq` is
only reached at the whole referent. Points to adapt then: `ltype_own_gcp_uniq`/`ltype_vown_uniq`
(still hold: the flag is ignored in `Uniq` mode), `pctx_acc_uniq_hole` and
`pctx_vacc_res_fres_uend` (they go through these), `lty_usimple_plug`/`cpd_eager_plug` (not
involved: the whole referent is `pctx_uonly`), and `type_borrow_vplace_uniq_fat` (a reborrow of a
shared-blocked whole referent stays excluded by its `OfTy` hole).

**Not done (the rest of G5)**, in order, with what each needs (no new design decision so far; items 1–4 done in "Outcome: G5 stage 4"):
1. *`&s.data` for `s: &S`* (item 3 of stage 2). The generic shared-root rule
   (`type_share_vplace_pshr_root`) reads the view of the hole (`node_view`); at a slice hole the
   view is the views of the elements (`slice_view`), from which no guard of the whole slice can be
   rebuilt (guards of disjoint parts do not combine). The rule should instead take the view of the
   whole struct at the root (`shr_bor_gho_view`: the guard of its root bytes, the sharing of its
   fields), narrow the guard to the bytes of the tail (`vbytes_own_tstruct_split_gen` and a sub-guard
   lemma, as `bytes_grd_sub`), and give `&shr{α} [T]` at `MkTuple [pctx_vexpr (PShr κ K) p;
   Proj 1 p]` (an estimated 150–250 lines; `pctx_vtail` extended to `PShr`).
2. *The in-place tail conversion* `SliceLty ⇄ OfTy (slice_ty)` at the tail of an owned hole with
   blocked siblings (item 1 of stage 2), and its counterpart below a unique borrow (the tail of the
   body, through `cpd_rebody` as `uniq_hole_conv_tstruct`). Owned: `OfTy → SliceLty` from the root
   bytes (`rbytes_slice_elems`, the alignment from `struct_vpad`, `tstruct_tail_aligned`) through
   `ltype_own_gstruct_field` at a fat position; back as the reverse. With it,
   `type_uniq_tstruct_to_vplace_instr`/`type_vplace_tstruct_to_uniq_instr` and
   `tctx_own_tstruct_to_oplace`/`tctx_ofat_tstruct_to_own` become derived (the stepwise
   conversions of this stage composed with it), and can be deleted.
3. *Stepwise conversions at an owned fat position* (`type_unfold_vplace_tstruct_instr` without
   `is_Some (pctx_uend K)`): the leaf `OfTy S` in `Owned` mode at a fat position holds root bytes,
   and `tstruct_fat_own_gen` needs `ArrayLen (length (plast x))`, which the root bytes do not give
   (it comes from the validity of the root pointer, `oroot_ok`, which `vplace_conv` does not see).
   Either `vplace_conv` gets the validity of the root, or the fat leaf records `pm_valid` of its
   metadata (as `ofty_uniq` does).
4. *`pu_field` at `u = true`* (projections through tail-struct fields, `place_proj.v`): needs 3
   (an unsized leaf unfolded along a projection below an owned root) and, below a unique borrow,
   the conversions of this stage at a nonempty context (they are at the whole referent only).
5. *A shared tail of `&mut S`* (`&s.data` keeping `s`): done with M7 (b)
   (`type_share_vplace_fat_instr`, the generalization of `type_share_oplace_fat_instr` to both
   root pointers, and `type_share_place_fat_instr`; "Outcome: M7" of
   `deep-projection-rules.md`).

## Outcome: G5 stage 4 (the last open G5 items, 2026-11-10)

Branch `gstruct-g5c` (from `memory-model` at `e4b806c`). The four "Not done" items of "Outcome: G5
stage 3" are done in the forms below; no existing rule statement changed, the shape-specific
conversions of boxes and unique borrows of `S` are derived and deleted.

**Item 3, the owned stepwise conversions** (`place_fat.v`). The choice between "the root's
validity in `vplace_conv`" and "`pm_valid` in the fat leaf" was not a genuine trade-off: an
unsized hole of an owned place is on a tail path of the root (`pctx_fat K true`), where the
metadata of the hole is the root's (`pctx_fat_pmeta`), valid by `oroot_ok`; at the whole referent
of a unique borrow the referent records it already (`cpd_meta`). So neither `vplace_conv` nor the
fat leaves changed; the root's validity is given to the conversion of the hole by a tctx-level
rule:
- `tctx_oplace_change_fhole E L p n K lt lt'` (`PctxOwnedPath K`): `tctx_oplace_change_hole` whose
  hole conversion also gets `pctx_fat K true = true → pm_valid (syn_pmeta y)`.
- `tctx_unfold_oplace_tstruct E L p n H K tyl ty : pctx_fat K true = true → tctx_incl E L +[p ◁ₗown{n}
  pctx_plug K (OfTy (tstruct_ty H (tyl h++ +[slice_ty ty])))] +[p ◁ₗown{n} pctx_plug K (tstruct_fplace
  H tyl ty)] (λ post '-[x], post -[x])` and `tctx_fold_oplace_tstruct` (back), by
  `tstruct_ofty_fat_own` (the leaf at a fat position is `tstruct_fat_own_gen`'s place).
- Not covered: an `OfTy S` at a fat position in the body of a nested unique borrow (a tail path
  below a `UniqLty` node that is not the root): no owned root there, and the body is not
  `pctx_uonly`.

**Item 2, the in-place tail conversion** (`place_fat.v`).
- `tstruct_tail_slice_own`: at a fat position, `GStructLty H true (lb h++ +[OfTy (slice_ty ty)])` ⊣⊢
  `GStructLty H true (lb h++ +[SliceLty ty])` in `Owned m` mode for any head fields `lb` (the
  alignment of the tail from the padding of the struct, `tstruct_tail_aligned`; the length from
  `ArrayLen`).
- `tctx_oplace_tstruct_tail_to_slice E L p n H K lb ty : pctx_fat K true = true → tctx_incl … +[p ◁ₗown{n}
  pctx_plug K (GStructLty H true (lb h++ +[OfTy (slice_ty ty)]))] +[p ◁ₗown{n} pctx_plug K
  (GStructLty H true (lb h++ +[SliceLty ty]))] (λ post '-[x], post -[x])` and
  `tctx_oplace_tstruct_slice_to_tail` (back): any owned fat hole, blocked siblings allowed.
- Below a unique borrow: `vplace_conv_tstruct_tail_to_slice`/`_slice_to_tail` (the node of the
  compound body switched, `cpd_rebody`; the body at a fat position converted by
  `tstruct_tail_slice_own`; folded back by `cpd_contents_eager_fat`, `lty_troot`) and the rules
  `type_uniq_tstruct_tail_to_slice_instr`/`type_uniq_tstruct_slice_to_tail_instr E L I p H K lb ty :
  is_Some (pctx_uend K) → pctx_uonly K → ltys_simple lb → pat_blk_lfts (lty_pat …) = [] → lctx_lft_alive
  … → typed_instr … (Seq Skip Skip) …` (via `type_change_vplace_instr`: the head fields simple and
  unblocked).
- Derived and **deleted**: `tctx_own_tstruct_to_ofat` (= `tctx_own_to_oplace_gen`;
  `tctx_unfold_oplace_tstruct` at `PHole`), `tctx_ofat_tstruct_to_own`, `tctx_own_tstruct_to_oplace`
  (+ `tctx_oplace_tstruct_tail_to_slice`), `tctx_oplace_tstruct_to_own`,
  `type_uniq_tstruct_to_vplace_instr` (= `type_uniq_to_vplace_instr`;
  `type_unfold_vplace_tstruct_instr`; `type_uniq_tstruct_tail_to_slice_instr` at `PUniq κ PHole`),
  `type_vplace_tstruct_to_uniq_instr`, and the helpers only they used (`tstruct_place.v`:
  `tstruct_ty_vsize_vbsize`, `tstruct_ty_vvalid_len`, `oroot_ok_tstruct`, `oroot_fr_tstruct`,
  `tstruct_place_pmok`, `tstruct_own_place(_gen)`, `lty_nrc_tstruct_place`,
  `ltype_vown_tstruct_place`; `tstruct_uniq.v`: `lty_fold_tstruct_place`, `tstruct_fields_rfn`,
  `tstruct_place_rsv`/`_wit`/`_den`/`_pmeta`/`_pat`/`_nfatb`/`_feq`, `tstruct_ofty_own`).
  `tstruct_place.v` keeps the notation `tstruct_place`. Users ported: `examples/tstruct.v`,
  `tstruct_place.v`, `tstruct_fat.v` (compositions of the three tctx rules), `tstruct_uniq.v` (three
  instructions; its programs gained two `Seq Skip Skip`).

**Item 1, `&s.data` for `s: &S`** (`place_fat.v`).
- `type_share_vplace_pshr_tail E L I p κ H K2 lb lt α : pctx_fat K2 true = true → syn_kind 𝔅 = MKLen →
  lctx_lft_incl E L α (pctx_slft K2 κ) → lctx_lft_alive E L (pctx_alv (PShr κ K2) (GStructLty H true
  (lb h++ +[lt]))) → typed_instr E L I +[p ◁ₗ pctx_plug (PShr κ K2) (GStructLty H true (lb h++ +[lt]))]
  (&ˢ (MkTuple [pctx_vexpr (PShr κ K2) p +ₗ #(struct_goffset H true (𝔄lb ++ [𝔅]) (length 𝔄lb)); Proj 1
  p])) (λ v, +[v ◁ᵥ &shr{α} (lty_fold lt); p ◁ₗ …]) (λ post '-[x], post -[(… +ₗ offset, plast (pctx_get
  (PShr κ K2) x.1)); x])` (class premises `PctxSized K2`, `PctxSwf K2`): the struct with an unsized
  tail at a tail path `K2` of the view of a root shared reference; its view (`node_view` of a
  struct is its `shr_view`) is narrowed to the tail: the guard of its root bytes by
  `vbytes_grd_tstruct_tfield`, its sharing and persistent ghost to the tail's
  (`fields_ty_shr_app`); the program is the fat pointer to the tail (the address and the metadata
  of the root). Helper `vroot_own_shr_val` (the value of a root shared reference). ~110 lines.
- Deviation: it is a rule of its own at the struct node (the tail is any `lt` of the view), not a
  case of `type_share_place_fat_instr`/`pctx_sok` (which stays below no shared reference), and only
  below the root shared reference (not below a shared reference stored in a place, `K1`
  nonempty; that needs the loaded fat pointer's metadata, as `wp_pshr_open`).
- Example `tail_shr_type` (`examples/tstruct_fat.v`): `fn tail_shr(s: &S) -> (usize, usize) { let t
  = &s.data; (s.len, t.len()) }` (the view `GStructLty S_head true +[OfTy usize; OfTy (slice_ty
  i32)]`, the share, `s.len` read below `PShr`, `t.len()`), specification `(len, length data)`.

**Item 4, projections through the tail** (`place_proj.v`, `place_proj_rules.v`).
- `proj_unf` gains `pu_tindex_own` (the tail of `OfTy (tstruct_ty SL (tyl h++ +[slice_ty ty]))` at
  `POwn m K0` with `PctxOwnedPath K0`, `pctx_fat K0 true = true`, at `PjField (length 𝔄l) :: PjIndex pi ::
  pjs`, context `GPField SL true (hmap OfTy tyl) (Kidx ty (VariableLength pi) inhabitant K') +[]`)
  and `pu_tindex_uroot` (the same at `PUniq κ PHole`, with `κ` and `ty_lft S` alive); their steps
  are `proj_tindex_own_unfold`/`_fold` (`tctx_unfold_oplace_tstruct`,
  `tctx_oplace_tstruct_tail_to_slice`, the owned split rules at the tail) and
  `proj_tindex_uroot_unfold`/`_fold` (`type_unfold_vplace_tstruct_instr`,
  `type_uniq_tstruct_tail_to_slice_instr`, `type_uniq_tstruct_split_path_instr` and its siblings at
  the root). `solve_proj_unf` tries them. The generic rules (`type_read_proj_instr`,
  `type_write_proj_instr`, `type_borrow_proj_instr`, …) apply unchanged.
- Examples (`examples/tstruct_proj.v`, new; one projection rule each): `read_box_tail_index`,
  `write_box_tail_index` (`b.data[i]`, `b: Box<S>`), `read_uniq_tail_index`,
  `write_uniq_tail_index` (`s.data[i]`, root `s: &mut S`), `borrow_uniq_tail_index`
  (`&mut ( *p).data[i]` for a local `p: &mut S`: the whole referent reborrowed, the element of the
  reborrow's tail reborrowed).
- Deviation (scope): `pu_field` itself stays at `u = false`; the `u = true` cases are the tail at a
  runtime index only. Not done: head fields of a struct with an unsized tail (the field split
  `tyb h++ ty +:: tya` of `tyl h++ +[slice_ty]` is only propositionally `tyb h++ ty +:: (tya h++
  +[…])`, so a constructor needs a cast), constant tail indices, the tail below a nested unique
  borrow (`pctx_uend K = Some κ` with `K ≠ PUniq κ PHole`: the hole forms of the
  `type_uniq_tstruct_*` split rules, through `uniq_hole_conv_tstruct` and
  `type_change_vplace_uniq_hole_instr`), and a projection-rule borrow `&mut b.data[i]` for a box
  root (`type_borrow_proj_instr` reborrows the whole leaf, `pctx_bok`, which excludes the unsized
  pointee of a root box; `type_borrow_oplace_root_instr` would be its case).

**Statement changes.** None of the existing rules. New definitions: none (the notation `Ktail`
in `place_proj.v`). Interface manifest: the new rules added, the deleted ones removed.

**What remains of G5.** The deviations above (head-field and constant-index projections through
`u = true`, nested unique borrows, the box-root borrow at a projection, `&s.data` below a nested
shared reference, the stepwise conversion in nested unique bodies), and the limitations recorded in
"Outcome: M7" of `deep-projection-rules.md`.

*Update 2026-11-15:* constant tail indices are done (`pu_tcindex_own`, `pu_tcindex_uniq`; "Outcome:
constant tail indices" of `deep-projection-rules.md`).
