# Unions

> **Superseded** (2026-12-05) by the union places redesign (`design_docs/union-places.md`, implementation decisions in `design_docs/union-places-handover.md`): the union place `UnionFieldLty`/`PUnion` and the rules (R1)–(R4) are replaced by `UnionLty`/`PUnionF` and the rules (U), (F), (I), (IL), (W0) and the pool mode.

Status: **stages U1–U4 done; union subtyping done** (see §9, Outcome; user decisions 2026-11-12: U-1 (a), and the
recommendations for U-2 … U-12). Originally: user request 2026-11-11. Written against `memory-model` at `d1b4c18`; the file names, line numbers and lemma
names below are those of that commit. The decisions for the user are in §8 (U-1 … U-12). This
document supersedes decision D12 of `minirust-layout.md` ("unions out of scope").

The user's specification (2026-11-11), which this design follows:

- The types and values follow MiniRust: a union value is a list of chunks of abstract bytes.
- The model of a union with fields `f1 … fn` is `(list (list fancy_abstract_byte)) * option f1 *
  … * option fn`.
- Writing a field `fi` (unfold, write, fold) sets entry `fi` to `Some` and every other entry to
  `None`. States with several `Some` entries are valid in principle, but no rule creates them yet.
- (1) A union place can be unfolded at field `fi` into a `Moved` place at that field. (2) A union
  place can be unfolded at field `fi` into an `OfTy` place at that field, if field `fi` is valid
  (a spec precondition). A union place can be folded from either: `UnionFieldLTy fi (OfTy u)` to
  `OfTy (union_ty …)` sets `fi` to `Some`; `UnionFieldLTy fi (Moved u)` to `OfTy (union_ty …)` sets
  every entry to `None`.
- Clarification: "field `fi` is valid" means "entry `fi` is `Some`". This implies that the bytes
  decode at the type of `fi`. It is stronger: a valid entry also owns the ghost ownership that
  the type of `fi` gives to its value.
- Unions are unrelated to `OpenedLty`, which is not used here.
- Standing facts: the number of `Skip` steps is irrelevant; slices need `Sized` elements (and
  there are no unsized union fields); standard axioms are fine; superseded code is deleted
  eagerly.

## 0. Summary

- **MiniRust layer.** A new MiniRust type `MUnion fs chunks size align`, value `VUnion cs`
  (`cs : list (list AbstractByte)`, one list per chunk) and fancy value `FVUnion`. They are
  encoded and decoded as in `representation.md`: decoding always succeeds, encoding writes the
  chunks over `Uninit`. A union has no validity and no niche. An expression `MkUnion` gives
  MiniRust's `ValueExpr::Union`. `decode_value_mono` is restated with MiniRust's "less defined"
  order on values.
- **Syntactic type.** `unionₛ UL 𝔄l` with an explicit union layout `UL`. Its value is
  `~~(unionₛ UL 𝔄l) = list (list fbyte) * plist (λ 𝔄, option (~~𝔄)) 𝔄l`, where `fbyte := positive
  + abyte` (the user's model). Its prophetic interpretation leaves out the chunks (U-1):
  `plist (λ 𝔄, option 𝔄) 𝔄l`. `syn_val` checks the relation between the chunks and the `Some`
  entries: each `Some` entry is the value that the chunks decode to at its field.
- **Semantic type.** `union_ty UL tyl`. Its ownership is the ghost ownership of each `Some`
  entry at its type (the bytes belong to the parent, as for every type). Its sharing predicate
  is the sharing of the `Some` entries. It is `Copy`, `Send` or `Sync` when all its fields are.
  It does not drop its fields: resolving it resolves its `Some` entries, or leaks them.
- **Place types.** A new place type `UnionFieldLty UL tyl i lt` (the user's `UnionFieldLTy`)
  and a new context step `PUnion UL tyl i w K`. Both mirror `SumLty`/`PSum`: the node owns the
  bytes outside field `i` (with no validity) and the field place at its offset, and the folded
  type is `union_ty UL (hlist_set tyl i (lty_fold lt))`. The four fold and unfold rules are
  instances of the existing value-changing hole conversion `type_change_vplace_instr`. Field
  writes, reads, moves, reborrows and shares then use the generic rules at the hole of
  `K ∘ PUnion`.
- **Below `&uniq`.** `Moved` is not foldable for a lender, so rule (1) is not available there.
  Below `&uniq` a valid field can be unfolded (rule 2), written, reborrowed and folded back. A
  different field is made active by a dedicated leaf rule (U-6).
- **Size.** About +4,600 lines in four stages, 8–11 working days (§7).

## 1. MiniRust semantics

All citations are to `~/minirust/spec/lang`.

### 1.1 The type

`types.md:54–66`:

```rust
Union {
    /// Fields *may* overlap. Fields only exist for field access place projections,
    /// they are irrelevant for the representation relation.
    fields: Fields,                    // List<(Offset, Type)>
    /// A union can be split into multiple "chunks", where only the data inside those chunks is
    /// preserved, and data between chunks is lost (like padding in a struct).
    chunks: List<(Offset, Size)>,
    size: Size,
    align: Align,
}
```

- `types.md:13`: "Union types know the types of their fields solely to support union field
  place projections".
- A union is sized: `types.md:158`, `Union { size, align, .. } | Enum { .. } => Sized(size,
  align)`.
- Well-formedness, `well-formed.md:186–213`:
  - every field is well formed and **sized** ("Type::Union: unsized field type");
  - `offset + field size ≤ size`;
  - the chunks are sorted by offset and disjoint, and end before `size`.
  - Fields may overlap with the gaps between chunks ("perfectly normal when there is padding
    inside the field"). A FIXME asks whether every non-padding byte of a field should be
    required to lie in a chunk. §2.3 adopts that condition in VerusBelt's layouts.
  - Nothing relates the alignment of the fields to `align` ("Due to `repr(packed)` and
    `repr(align)`, this is independent of the fields' alignment").

### 1.2 The value, encoding and decoding

- `values.md:22–23`: `Union(List<List<AbstractByte>>)`. "Unions are represented as 'lists of
  chunks', where each chunk is just a raw list of bytes."
- `representation.md:313–340`: "A union simply stores the bytes directly, no high-level
  interpretation of data happens".
  - `decode` checks only the length, and returns the slice of the bytes at each chunk. It
    **always succeeds**.
  - `encode` starts from `Uninit` bytes and writes each chunk at its offset. So the bytes
    outside the chunks are lost by a typed copy.
  - Two TODOs: padding in real unions (the reason for chunks), and whether unions should have
    *some* validity (UCG #73). MiniRust currently has none.
- `check_value` (`representation.md:561–566`) checks only the number of chunks and their lengths.
- `representation.md:729`: the "less defined" order is pointwise on the chunks,
  `(Union(c1), Union(c2)) => c1.le_defined(c2)`. So decoding is monotone only up to this order:
  more defined bytes decode to a more defined union value, not to the same one.
- Retagging does not look into unions (`step/statements.md:100`, `Value::Union(..) => val`). So
  a reference stored in a union is not retagged.
- ABI compatibility of unions (`step/terminators.md:105–113`): the same field offsets, ABI-compatible
  field types, the same chunks, size and alignment.

### 1.3 Construction and field access

- `syntax.md:22–30`: `ValueExpr::Union { field, expr, union_ty }`. Its evaluation
  (`step/expressions.md:76–87`) creates `size` `Uninit` bytes and writes the encoding of the
  field's value at the field's offset. It then decodes these bytes at the union type, which keeps
  only the chunks. It is well formed if `expr` has the type of the field (`well-formed.md:363–376`).
- There are no union constants (`syntax.md:81`).
- Field access is only a place projection (`step/expressions.md:286`, `Type::Union { fields, .. }
  => fields[field]`; well-formedness at `well-formed.md:591–596`). The place moves to `offset`
  and has the field's type. A **read** of a union field is then a typed load at the field's
  type from those bytes: decoding the bytes at the field type, which is UB if they are invalid.
  So reading a field other than the last one written is a transmute. A **write** of a field is a
  typed store at the field's type: it overwrites the field's bytes and leaves every other byte of
  the union unchanged. Nothing in MiniRust records which field is "active".

### 1.4 Validity

A union value is valid whenever it has the right shape (`check_value`). So a union can hold
uninitialized bytes, and a typed copy of a union never has UB. MiniRust gives unions no niche:
`Option<U>` needs a separate tag.

## 2. The MiniRust layer of VerusBelt (`lang/`)

### 2.1 Types, values, fancy values

`lang/minirust.v`:

```coq
Inductive mty := … | MUnion (fields : list (nat * mty)) (chunks : list (nat * nat)) (size align : nat).
Inductive Value := … | VUnion (cs : list (list AbstractByte)).
```

- `mty_size`/`mty_align`: `size`/`align`. `mty_ind'`, `mty_beq`, `Value_ind'` and `Value_beq` get
  their new cases.
- `mty_pbytes (MUnion _ _ sz _) = PBAny sz`. There is no new `pbytes` constructor. A union has no
  valid reads, so no niche (`mty_vread` is `None`, as for padding).
- `mty_wf (MUnion fs chs sz al)` requires:
  - every field well formed;
  - `f.1 + mty_size f.2 ≤ sz`;
  - the chunks sorted, disjoint and inside `sz` (MiniRust);
  - `is_pow2 al`, `al | sz`, and for every field, `mty_align f.2 | f.1` and `mty_align f.2 | al`.

  The alignment conditions are not in MiniRust. They are VerusBelt's condition for field loads
  (`thin_ptr_aligned` in `lang.v`). Packed unions stay out of scope, as packed structs are.
- `val_wf (MUnion _ chs _ _) (VUnion cs)`: `Forall2 (λ c ch, length c = ch.2) cs chs`
  (MiniRust's `check_value`).
- `encode_value (MUnion _ chs sz _) (VUnion cs) = fill_fields (zip chs.*1 cs) (replicate sz
  Uninit)`.
- `decode_value (MUnion _ chs sz _) bs = if decide (length bs = sz) then Some (VUnion ((λ ch,
  list_slice ch.1 ch.2 bs) <$> chs)) else None`.
- The laws:
  - `decode_encode_value` (round trip) holds, because the chunks are disjoint;
  - `length_encode_value` and `decode_value_wf` hold.
  - **`decode_value_mono` fails.** It is restated with MiniRust's order:
    `value_le : Value → Value → Prop`, structural, with `bytes_le` on chunks. The new statement
    is `bytes_le bs1 bs2 → decode m bs1 = Some v1 → ∃ v2, decode m bs2 = Some v2 ∧ value_le v1 v2`.
  - Its only users are `decode_encode_value_le` (minirust.v:1970) and `ty_bytes_mono`
    (type.v:785). Neither is used anywhere else, so both are deleted (eager deletion), and the
    restated law stays as the MiniRust-faithful statement.

`lang/fvalue.v`:

- `FValue := … | FVUnion (cs : list (list (positive + AbstractByte)))`. The chunks are fancy
  bytes, so that cells can be added later (U-2).
- `fv_lift (VUnion cs) = FVUnion (map (map inr) cs)`; `fv_cells (FVUnion _) = []`.
- `frepr` gets **no** new constructor. A union is represented only through `frepr_plain`,
  because its decoding is `decode_value`. So, in stage 1, a fancy union value whose chunks
  contain a byte-cell (`inl _`) is represented by no bytes.
- `fv_sub` and `fv_upd` get no union case. A union value is atomic: no cell sits inside it.
- `mcells` and `gcells` (`gcont.v`) are `[]`/`True` on `FVUnion`.
- `val_cells` (`value_ctx.v`) and the tests in `minirust_tests.v` get their cases.

### 2.2 `MkUnion` (MiniRust's `ValueExpr::Union`)

`lang/lang.v`: `MkUnion (m : mty) (i : nat) (e : expr)`, with the evaluation context
`MkUnionCtx`, and the usual cases of `subst`, `is_closed` and the `proofmode`.

```coq
| MkUnionS m fs chs sz al i o fm v σ :
    m = MUnion fs chs sz al → fs !! i = Some (o, fm) → val_wf fm v →
    head_step (MkUnion m i (MLit v)) σ []
      (MLit (VUnion ((λ ch, list_slice ch.1 ch.2
          (list_inserts o (encode_value fm v) (replicate sz Uninit))) <$> chs))) σ []
```

This is MiniRust's evaluation: encode the field's value at its offset over `Uninit`, then decode
at the union type. A lifting lemma `wp_mk_union` goes with it. The step is pure and needs no
memory. (Recommended in U-8; MIR builds `U { f: v }` with an aggregate rvalue, which minimize
translates to `ValueExpr::Union`.)

Loads, stores and `MemCopy` need no change. A `Load` at a `MUnion` always decodes (for bytes of
the right length), so reading a whole union is never UB. A `Store` writes `Uninit` outside the
chunks.

### 2.3 Union layouts

As for structs and enums (minirust.v:2012, 2148, 2414): an explicit layout, which is replaced by a
fallback when it is ill formed.

```coq
Record union_layout := UnionL {
  ul_offsets : list nat; ul_chunks : list (nat * nat); ul_size : nat; ul_align : nat }.
Definition ul_mty (UL : union_layout) (ms : list mty) : mty :=
  MUnion (zip UL.(ul_offsets) ms) UL.(ul_chunks) UL.(ul_size) UL.(ul_align).
Definition ul_wf (UL : union_layout) (ms : list mty) : Prop :=
  length UL.(ul_offsets) = length ms ∧ mty_wf (ul_mty UL ms) ∧ ul_covered UL ms.
Definition union_lay (UL : union_layout) (ms : list mty) : union_layout :=
  if decide (ul_wf UL ms) then UL else c_union_layout ms.
Definition union_mty UL ms := ul_mty (union_lay UL ms) ms.
```

- `c_union_layout ms` is the `repr(C)` layout:
  - every field at offset 0;
  - alignment `c_align ms`;
  - size `align_up (list_max (mty_size <$> ms)) (c_align ms)`;
  - **one chunk covering the whole union**, or none if the size is 0.
- **Coverage**, `ul_covered UL ms`: for every field `i`, the bytes that its decoding depends on
  lie in the chunks. This is MiniRust's FIXME (§1.1), adopted. It is decidable through
  `mty_used m : list (nat * nat)`, an over-approximation of the bytes that `decode_value m` reads:
  - the whole value for an integer, a Boolean or a pointer;
  - the union of the fields' used bytes, at their offsets, for a tuple;
  - the discriminator reads, the taggers and every payload's used bytes, at their offsets, for
    an enum;
  - the chunks for a union.

  The condition is `ranges_sub (shift o_i (mty_used m_i)) chunks`. The law is
  `decode_used : length bs = length bs' → (∀ j, in_ranges (mty_used m) j → bs !! j = bs' !! j) →
  decode_value m bs = decode_value m bs'`, by induction on `m`.
- Real layouts satisfy coverage: rustc (and minimize) computes the chunks as the bytes that are
  not padding in some field. The fallback satisfies it trivially.
- With coverage, "the chunks determine field `i`" holds for every effective layout. The bytes
  outside the chunks are lost by a copy and never matter for a field. This is what makes the
  fold of §5.3 sound without further side conditions.

## 3. The syntactic type `unionₛ UL 𝔄l` (`prophecy/syn_type.v`, `typing/lstate.v`)

A new constructor: `unionₛ (_: union_layout) (_: list syn_type)`. Notation: `fbyte := (positive +
abyte)%type`, `os -!! i` for the `i`-th entry of a `plist`, `ponly i o` for the `plist` with `o`
at `i` and `None` elsewhere, and `pnone` for all `None`.

### 3.1 The interpretations

| | value |
|---|---|
| `~~(unionₛ UL 𝔄l)` (the spec model) | `list (list fbyte) * plist (λ 𝔄, option (~~𝔄)) 𝔄l` |
| `proph_interp (unionₛ UL 𝔄l)` (prophecies) | `plist (λ 𝔄, option 𝔄) 𝔄l` (**no chunks**, U-1) |
| `abstracted_syn_type` | `list (list fbyte) * plist (λ 𝔄, option (abstracted 𝔄)) 𝔄l` |
| `vπ (cs, os) π` | `pmap (λ _ o, option_map (λ y, vπ y π) o) os` |
| `ξl (cs, os)` | the concatenation of `ξl y` over the `Some y` entries |
| `syn_abstract` | the chunks, and `syn_abstract` on the entries |
| `inh_syn_type` | `true` (all `None`) |

- The first component is the user's `list (list fancy_abstract_byte)`. Predicates and type
  contexts hold `~~` values (`predl` in `type_context.v:23`), so the chunks are visible in
  specifications.
- **Why the prophetic interpretation leaves out the chunks (U-1).** The bytes of a value are not
  a function of the value. `decode` is not injective: padding can hold any bytes, and integer
  bytes may carry provenance. So the chunks of a union whose field `i` was just written are a
  function of *memory*, not of the field's value.
  - In an unfolded union below a unique borrow, the field can be reborrowed (a `Blocked` leaf,
    refined by the final value of the reborrow, `PlaceGhost`). That final value is in the
    prophetic interpretation of the field's type, and for a pointer that interpretation even has
    no location (`uniq_borₛ`). So the denotation of the unfolded union (`prfn_den`) cannot compute
    the final chunks.
  - When the lender folds the referent back (`owned_bytes_unblock`, rule-simplification.md
    stage 2), it needs a folded value whose `vπ` is that denotation. With the chunks in the
    prophecy, no such value exists. Without them, any value works: the real chunks, and the
    field's final value.
  - The cost: the final value of a `&mut U` says nothing about the final chunks. After the
    borrow ends, the lender's chunks are unconstrained (as after a fold, §5.3).
- **Sizedness.** A union is always sized. `syn_meta (unionₛ UL 𝔄l) = union_meta UL ((λ 𝔄, lm_mty
  (syn_meta 𝔄)) <$> 𝔄l)` with
  `union_meta UL ms := LMSized (SM (union_mty UL ms) [] (PBAny (ul_size (union_lay UL ms))))`.
  - It has no cells (cell region `[]`) and any possible bytes.
  - An unsized field contributes its `lm_mty`, `never_mty a` (size 0). Nothing decodes there, so
    that field can never be `Some` (§3.2). So no `Sized` side condition is needed anywhere, and
    MiniRust's "unsized field" condition holds of every field that can be used.
  - `syn_kind = MKThin`, `syn_pmeta = PMThin`, `syn_sized = true`.

### 3.2 `syn_val`, `syn_fval`: the relation between the chunks and the entries

The user's "each `Some` field is valid" has a byte part, which belongs to the value, and a ghost
part, which belongs to the ownership (§4). The byte part is decidable, so it goes into `syn_val`
(U-3):

```coq
Definition union_bytes UL 𝔄l (cs : list (list abyte)) : list abyte :=
  encode_value (syn_mty (unionₛ UL 𝔄l)) (VUnion cs).        (* Uninit outside the chunks *)
Definition ufield_ok UL 𝔄l i (cs : list (list abyte)) (y : ~~(𝔄l !!ₗ i)) : Prop :=
  ∃ v, syn_val y = Some v ∧
    decode_value (syn_mty (𝔄l !!ₗ i))
      (list_slice (union_offset UL 𝔄l i) (syn_bsize (𝔄l !!ₗ i)) (union_bytes UL 𝔄l cs)) = Some v.

syn_val (x : ~~(unionₛ UL 𝔄l)) :=
  match mapM (mapM fb_plain) x.1 with            (* fb_plain (inr b) = Some b, (inl _) = None *)
  | Some cs => if decide (union_shape UL 𝔄l cs ∧ ∀ i y, x.2 -!! i = Some y → ufield_ok UL 𝔄l i cs y)
               then Some (VUnion cs) else None
  | None => None
  end.
syn_fval x := fv_lift <$> syn_val x.        (* the default case, so syn_nocell (unionₛ _ _) = true *)
```

- `union_shape`: one chunk per `ul_chunks` entry, of the right length (`val_wf`).
- `ufield_ok` uses the bytes with `Uninit` outside the chunks: the bytes of the value, as a copy
  would see them. By `decode_used` and coverage (§2.3), the same holds for **any** memory bytes
  that agree with the chunks. That is the step from "the leaf's bytes decode to `VUnion cs`" to
  "field `i`'s bytes decode to `syn_val y`" (unfold, §5.3), and back (fold).
- `ufield_ok` implies `is_Some (syn_val y)`. So a field of a type without a MiniRust value (a cell,
  a slice, `exec_fun`, an unsized type) is never `Some`.
- A value whose chunks hold a byte-cell has no MiniRust value. So in stage 1 a union never holds
  a cell (U-2), and `syn_nocell (unionₛ _ _) = true`, which `Copy` needs.
- `syn_val_wf`, `syn_fval_nocell`, `syn_abstract_val_eq`/`syn_abstract_fval_eq` (the chunks are
  part of `syn_abstract`), `syn_mty_wf` (`union_lay` is well formed) and `syn_meta_wf` get their
  cases.
- Values with several `Some` entries are valid when each entry is `ufield_ok` (the user's
  "semantically valid unions with multiple fields set to Some"). No rule creates them (§6).

### 3.3 Refinements of union places (`typing/lstate.v`)

As for `enumₛ`: `prfn_struct (unionₛ _ 𝔅l) = psum (λ 𝔅, place_rfn 𝔅 + prfn_struct 𝔅) 𝔅l`. The
field place is selected by the index.

- `prfn_union i r := inr (pinj i r)`.
- `prfn_wit (inr s) = ([], ponly' s)`. The chunks are a dummy: the witness is only used for
  inhabitation and the metadata, which is thin.
- `prfn_den (inr s) = λ π, ponly i (Some (prfn_den r' π))`, for the `i` and `r'` of `s`. This is
  compositional thanks to U-1.
- `prfn_rsv`: as for `enumₛ`.

## 4. The semantic type `union_ty UL tyl` (new file `typing/union.v`)

`union_ty UL tyl : type (unionₛ UL 𝔄l)`, for `tyl : typel 𝔄l`.

| field | definition |
|---|---|
| `ty_lfts`, `ty_E` | `tyl_lfts tyl`, `tyl_E tyl` (all fields, whatever the entries) |
| `ty_meta`, `ty_val`, `ty_fval` | `syn_meta`, `syn_val`, `syn_fval` |
| `ty_gho_own (cs, os) d g tid` | `[∗ i] if os -!! i is Some y then (tyl +!! i).(ty_gho_own) y d g tid else True` |
| `ty_gho_pers`, `ty_gho_res` | likewise with `ty_gho_pers`, `ty_gho_res` |
| `ty_shr κ (cs, os) d g tid` | `[∗ i] if os -!! i is Some y then (tyl +!! i).(ty_shr) κ y d g tid else True` |

- **This is the ghost ownership of the clarification.** A valid entry owns what its type owns
  for its value: for example the pointee of a `Box`, the borrow of a `&mut`, or the token of a
  `Tracked`. The bytes belong to the parent, as for every type (`ty_bytes`, `cbytes`). The
  relation between the bytes and the entries is in `syn_val` (§3.2).
- Entries that are `Some` at the same time own *separately* (`∗`). Two `Box` entries that alias
  the same pointee can never be owned together. That is sound (the state is unsatisfiable, not
  inconsistent), and it is what Rust allows: a union of two `ManuallyDrop<Box<T>>` cannot have
  both fields usable as owners.
- **Laws.** They are the laws of a product of options, at the same depths as the fields (as
  `fields_cons_ty`, struct.v:54).
  - Depth monotonicity: as for the fields.
  - `ty_share`: split the borrow into one borrow per `Some` entry (`llftl_bor_sep`) and share
    them in parallel, with the guard split as for structs. It takes `d` steps.
  - `ty_shr_guard_proph`: a `ξ ∈ ξl x` is in some `Some y`; use that field's law.
  - `ty_gho_res_of_own`: pointwise.
- **Instances.**
  - `Copy`: `ListCopy tyl → Copy (union_ty UL tyl)`. `copy_nocell` holds because unions are
    `NoCell` (§3.2). Ownership is persistent pointwise. `copy_shr` combines the fields' guards
    (`guards_sep_pers`). In Rust a union is `Copy` exactly when its fields are, and its fields
    must be `Copy` or `ManuallyDrop` (U-7).
  - `Send`, `Sync`, `SendUpd`, `ResOwn`: from the `List…` instance of the fields, as for structs
    (Rust's auto traits are structural on unions).
  - `TypeNonExpansive` and `TypeContractive` in the field types, as for structs.
- **Resolution and drop.** Rust never drops union fields: a union field must be `Copy` or
  `ManuallyDrop<T>`, and dropping a union runs no drop glue for its fields.
  - `resolvel E L tyl Φl → resolve E L (union_ty UL tyl) (λ x π, ∀ i y, x.2 -!! i = Some y →
    (Φl -!! i) y π)`, and the same for `resolve_keep`.
  - Dropping a union with `Some` entries resolves or leaks them, which is sound (`resolve_just`).
    VerusBelt has no drop glue, so `ManuallyDrop<T>` needs no type of its own: it is `T`.
- **Subtyping** (`union_ty UL tyl <: union_ty UL tyl'`, branch `union-subtype`, §9): along
  `union_mapₛ UL fl`, which keeps the chunks and maps each `Some` entry by its field's map
  (`popt_map fl`; on prophecies `popt_map_proph fl`). `union_subtype` takes `subtypel E L tyl
  tyl' fl` and one side condition, `syn_mty <$> 𝔄l = syn_mty <$> 𝔅l`: the fields have the
  same MiniRust types. The effective layout `union_lay UL ms` depends on the fields' `mty_used`
  (coverage, `ul_covered`), which `syn_bincl` does not preserve; with equal types the layout
  and the union's `mty` are the same. It holds by computation for the usual cases (lifetimes,
  pointers). The fields may have cells (branch `union-subtype-cells`,
  `union-followups.md` §1.8). `syn_bincl_union_map` is proved on fancy values
  (`union_fval_frepr_map`): each `Some` entry of a represented union is represented at its
  field (`union_frepr_field`); the field's `syn_bincl` represents its image at the same bytes,
  with the same `mcells`, so the image has the same cell entries at the same indices
  (`frepr_mcells_ids`, `ucell_go_shape`), its cell-free entries decode from the same erased
  chunks (`union_fchunks_decode`), and its `union_fok` and `frepr_union` hold with the same
  chunks and fields. The cells of the union are those of its cell entries (`mcells_union`),
  equal entry by entry. The cell regions of the fields (`syn_cells`) may differ; `syn_bincl`
  does not mention them. No `syn_bytes_pres` hypothesis is needed.
  The ownership, persistence and sharing parts are pointwise over the entries (as
  `fields_gho_incl` for structs). `union_eqtype` is the symmetric form. Both are hints of
  `lrust_typing`, with a `Hint Extern` closing the `list mty` equation by `reflexivity`.
- **Bytes** (`typing/bytes_layout.v`): `syn_pbytes_sound` (`PBAny`), `ty_fbytes_plain`,
  `syn_cells = []`, and the offset and size lemmas
  (`union_offset UL 𝔄l i := nth i (union_lay UL (syn_mty <$> 𝔄l)).(ul_offsets) 0`, bounds, alignment),
  as for `enum_offset`.

## 5. Values, expressions and places

### 5.1 Union values (`typing/value_ctx.v`, `typing/union.v`)

- **`type_mk_union_instr`** (with `MkUnion`, U-8). From `pv ◁ᵥ (tyl +!! i)` at `y`, it gives
  `MkUnion (syn_mty (unionₛ UL 𝔄l)) i pv ◁ᵥ union_ty UL tyl` at
  `(ucanon UL 𝔄l i v, ponly i (Some y))`, where `syn_val y = Some v` and `ucanon` is the chunks of
  the encoding of `v` at its offset over `Uninit`.
  - The spec value is a *function* of `y`, because the encoding is canonical.
  - `ufield_ok` holds by `decode_used`, coverage and `decode_encode_value`.
  - The field's ownership moves into the union.
- **Whole-union loads and stores** need no new rule:
  - read by copy: `type_read_place_instr` with `Copy (union_ty UL tyl)`;
  - read by move: the generic move rules;
  - write: `type_write_place_instr` with a value `◁ᵥ union_ty`;
  - byte copy: `place_memcpy.v`.

  The value is `VUnion cs`. A copy keeps only the chunks, and the spec value is `x` unchanged.
- An optional **byte copy of any union** (U-7 (b)): from a union leaf of any field types, a copy
  whose entries are all `None`. It is sound, because a union with no valid entry owns nothing.

### 5.2 The place type and the context step

`typing/ltype.v`:

```coq
| UnionFieldLty {𝔄l} (UL: union_layout) (tyl: typel 𝔄l) (i: fin (length 𝔄l))
    (lt: lty (𝔄l !!ₗ i)) : lty (unionₛ UL 𝔄l)
```

`typing/lpath.v`:

```coq
| PUnion {𝔅 𝔄l} (UL: union_layout) (tyl: typel 𝔄l) (i: fin (length 𝔄l))
    (w: ~~(𝔄l !!ₗ i)) (K: pctx 𝔅 (𝔄l !!ₗ i)) : pctx 𝔅 (unionₛ UL 𝔄l)
```

The name follows the code base's `…Lty` convention (`SumLty`, `GStructLty`); the user wrote
`UnionFieldLTy` (U-12). `tyl` holds the types of all fields, so that the folded type is defined;
`w` is a default for `pctx_get`, as in `PSum`.

**The convention for an unfolded union** (U-5). While the union is unfolded at `i`:
- entry `i` of its `~~` value is `Some` of the *current value of the field place*: a junk
  value `w` for a `Moved` field;
- the other entries and the chunks are stale; the fold resets them.

This is the `SumLty` convention (the value is "of variant `i`"), and it makes the refinement
total. The refinement of the unfolded union depends only on entry `i`.

The definitions follow `SumLty`/`PSum` case by case. Each line below is a new case of an existing
definition:

- `lty_core`, `lty_ind'`: pointwise.
- `lty_pat`: `PatSum (lty_pat lt)` (reused: one child).
- `lty_fold`: `union_ty UL (hlist_set tyl i (lty_fold lt))`. So the folds need no type equality,
  as for sums.
- `lty_lfts`: `tyl_lfts (hlist_set tyl i (lty_fold lt))`.
- `lty_rfn`: `match x.2 -!! i with Some y => prfn_union i (lty_rfn lt y ζm (false :: q)) |
  None => prfn_dummy x end`.
- **`union_node UL tyl i child r d g tid l`**:
  `match r with inr s => match psum_proj i s with Some r' => union_rest UL 𝔄l i l ∗ child r' d g
  tid (l +ₗ union_offset UL 𝔄l i) | None => False end | inl _ => False end`.
  - `union_rest UL 𝔄l i l := ∃ b1 b2, l ↦b b1 ∗ (l +ₗ (o_i + s_i)) ↦b b2 ∗ ⌜length b1 = o_i ∧
    length b2 = size − o_i − s_i⌝ ∗ ⌜thin_ptr_aligned l (syn_align (unionₛ UL 𝔄l))⌝`.
  - These are any bytes: a union has no validity, so the rest has no ghost part and does not
    depend on the mode (unlike `enum_rest`, which must keep the tag).
- `ltype_own_gcp`:
  - `Owned m`: `union_node UL tyl i (ltype_own_gcp c false lt (Owned m) (pat_sum p))`;
  - `Uniq κ ξi`: `cpd_own κ ξi (union_ty UL (hlist_set tyl i (lty_fold lt))) p (λ p',
    union_node … (ltype_own_gcp false false lt (Owned 0) (pat_sum p')))`.

  These are exactly the two cases of `SumLty` (ltype.v:1305–1310).
- `lty_view`: `view_union`, a guard of the rest bytes (as `enum_rest_grd`) and the view of the
  child.
- `lty_vin (UnionFieldLty _ _ i lt) x := ∃ y, x.2 -!! i = Some y ∧ lty_vin lt y`. Below a shared
  reference the union does not change, so entry `i` is valid there.
- The context-step functions:
  - `pctx_plug`: `UnionFieldLty UL tyl i (pctx_plug K lt)`;
  - `pctx_get`: `pctx_get K (default w (x.2 -!! i))`;
  - `pctx_set`: `(x.1, ponly i (Some (pctx_set K (default w (x.2 -!! i)) y)))`. **A write sets
    the other entries to `None`.**
  - `pctx_in`: `∃ y, x.2 -!! i = Some y ∧ pctx_in K y`;
  - `pctx_path`: `false :: q`;
  - `pctx_offset`: `union_offset UL 𝔄l i + pctx_offset K`;
  - `pctx_expr`, `pctx_fexpr`: `e +ₗ #(union_offset UL 𝔄l i)`.
  - `pctx_mode`, `pctx_depth`, `pctx_pat`, `pctx_rfn`, `pctx_core`, `pctx_reset`, and the
    structural predicates (`pctx_noshrw`, `pctx_ownedw`, `pctx_nblk`, `pctx_sized`,
    `pctx_hfat`, `pctx_gukpos` at `uk_in k`, …): as `PSum`.
  - `pctx_nosum` (used by the strong writes of `place_write.v`) excludes `PUnion` too. The
    syntactic type of a union field is fixed, as that of a payload is.
- `lty_wfg`: `UnionFieldLty _ _ _ lt' => lty_wfg (wpos_child s (uk_in (wp_uk s))) lt'`.
- `lty_uknode` at `UIn` and `URoot`: `UnionFieldLty UL tyl i _ => syn_nocell (𝔄l !!ₗ i)`. A union
  is foldable for a lender if its field has no cells (§5.5). It is `False` at `UTail` and `UESl`.
- `lty_uok`: `UnionFieldLty _ _ _ lt' => lty_uok (uk_in k) lt'`. `Moved` is still not foldable
  at `UIn` (§5.5).

There are about 150 `SumLty`/`PSum` cases in 17 files (lpath.v 47, ltype.v 23, pctx_acc.v 15,
place_pshr.v 13, place_deep.v 10, place_res.v 9, lty_wf.v 8, place_sum.v 8, and others); each gets
a `UnionFieldLty`/`PUnion` sibling. Most are copies with `enum_offset` replaced by `union_offset`. The
semantic lemmas that differ are §5.3 and §5.5.

### 5.3 The four rules

Each rule is an instance of `type_change_vplace_instr` (place_puniq.v:135; with the
precondition, of `type_change_vplace_gen_instr`, place_slice_uniq.v:75). That rule is the generic
conversion at the hole of any `K` with a value change `f y y'` and `lty_fold lt' = lty_fold lt`.
It already carries a value-changing fold, `type_fold_vplace_uniq_instr` (place_puniq.v:522). Each
rule is stated at `p ◁ₗ pctx_plug K …` (value-rooted places, `PctxVRoot K`, below no shared
reference). The owned-root form `p ◁ₗown{n}` is the instance at `POwn n K`, as for the other
rules. Below, `x` is the value of the root, `y := pctx_get K x.1 = (cs, os)` is the union, and
`tyi := tyl +!! i`.

**(R1) Unfold to `Moved`** (`type_unfold_union_moved_instr`):
`K[OfTy (union_ty UL tyl)] ⇝ K[UnionFieldLty UL tyl i (Moved tyi)]`.
- New value: `(cs, ponly i (Some w))` for a given `w : ~~𝔄i`, the junk value of §5.2. A natural
  choice is the old entry when it is `Some`, or an inhabitant.
- No precondition. The ghost ownership of every `Some` entry is dropped (leaked, U-4).
- The `Moved` leaf owns the field's bytes as plain bytes. They are aligned (`mty_wf`) and of a
  sized type.
- Folded types: `union_ty UL (hlist_set tyl i tyi) = union_ty UL tyl` by `hlist_set_hlookup`.
- Only where `Moved` is well formed (`lty_wf_to`): below no unique borrow (§5.5).

**(R2) Unfold to `OfTy`** (`type_unfold_union_ofty_instr`):
`K[OfTy (union_ty UL tyl)] ⇝ K[UnionFieldLty UL tyl i (OfTy tyi)]`.
- Precondition (spec): `is_Some (os -!! i)` ("entry `fi` is `Some`").
- Value unchanged. Entry `i` stays the field's value; the others become stale, and their
  ownership is dropped (U-4).
- Proof: the leaf's bytes decode to `VUnion cs`. `syn_val y = Some _` gives `ufield_ok i cs y_i`.
  By `decode_used` and coverage, the field's memory bytes decode to `syn_val y_i`; these are the
  field leaf's bytes (`cbytes`). The ghost part is the `i`-th conjunct.

**(R3) Fold from `OfTy`** (`type_fold_union_ofty_instr`):
`K[UnionFieldLty UL tyl i (OfTy u)] ⇝ K[OfTy (union_ty UL (hlist_set tyl i u))]`, for any `u :
type (𝔄l !!ₗ i)`.
- Side condition: `NoCell (𝔄l !!ₗ i)`, so that the field's bytes are plain.
- New value: `(cs', ponly i (os -!! i))`, **for every** `cs'` with `syn_val (cs', ponly i (os -!!
  i)) = Some _`. The spec is `∀ cs', ufield_ok … → post …`, so the post learns that the chunks
  represent the field.
- Proof: the bytes `b1 ++ bs_i ++ b2` are the rest and the field's bytes; let `cs'` be their
  chunks. By coverage, `ufield_ok i cs' y_i` holds, and the ghost part is the field's.

**(R4) Fold from `Moved`** (`type_fold_union_moved_instr`):
`K[UnionFieldLty UL tyl i (Moved u)] ⇝ K[OfTy (union_ty UL (hlist_set tyl i u))]`.
- New value: `(cs', pnone)` for every `cs'` of the right shape.
- Proof: any bytes decode at `MUnion`, and an all-`None` union owns nothing.

The values match the user's specification:
- R3 "sets field `fi` to `Some`" (and the others to `None`), and R4 "sets all fields to `None`".
- The chunks after a fold are unknown (`∀ cs'`): they are whatever memory holds, which the spec
  does not track through field writes.
- R1 and R2 do not change the observable result. While the union is unfolded, the other entries
  and the chunks are stale, and every way back is a fold.

### 5.4 What the generic rules give at the hole of `K ∘ PUnion`

- **Writing a field** (`type_write_place_instr`, place_write.v):
  - into the `Moved` leaf of R1: re-initialization with a value of `tyi` (`pctx_wty_moved`, along
    an owned path, as in the payload of a sum);
  - into the `OfTy tyi` leaf of R2: the same type (`pctx_wty_same`). The old value is resolved by
    the rule's `lty_wres` (`resolve`, or nothing with `Φ = True`): a spec action, not a drop.

  The value becomes `pctx_set …`, whose entries other than `i` are `None`. Then R3 folds. So
  "`u.f = v`" is R1 + write + R3 (any field) or R2 + write + R3 (the valid field), as the user
  specified.
- **Reading a field**:
  - by copy: R2 and `type_read_place_instr` with `Copy tyi`, then R3. The value is unchanged,
    except that the other entries become `None`.
  - by move (`ptr::read`/`ManuallyDrop::take`-like): R2, then the generic move, which leaves a
    `Moved` field, then R4.
- **Reborrowing a field** (`&mut u.f`, Rust allows it in `unsafe`): R2, then the generic borrow
  rule at the leaf. The leaf becomes `Blocked tyi κ`, and the borrow owns the field's bytes and
  ghost part.
  - It is sound: the borrower can only touch the field's bytes, and the union node keeps the
    rest.
  - After `κ` ends, the generic unblock rule turns the leaf into `OfTy tyi` at the final value,
    and R3 folds. The chunks are then any that represent the final value.
  - Restriction: only a valid field can be reborrowed. `&uniq tyi` needs a valid `tyi`, whereas
    MiniRust allows a reference to the bytes of another field (§6).
- **Sharing a field** (`&u.f`): R2, then the generic share rule. The leaf becomes `ShrBlocked`,
  and R3 folds after it unblocks.
- **Reading through `&U`** (a shared view): a view-unfold rule `type_unfold_vplace_pshr_union`
  turns the view `ShrLty (OfTy (union_ty UL tyl)) κ` into a view of `UnionFieldLty UL tyl i
  (OfTy tyi)`, with the spec precondition `is_Some (os -!! i)` and no value change. Views do not
  change. The sharing predicate of `union_ty` gives the field's sharing (§4). Then the generic
  read of a `Copy` field, or a reborrow `&(*r).f`, applies (U-9).
- **Deeper places** inside a field (a struct field of a union field, a box inside it): the
  generic unfold rules at the hole of `K ∘ PUnion ∘ K'`. R3 needs the field folded back to `OfTy`
  first.
- **Type-changing writes.** The syntactic type of field `i` is fixed by `unionₛ UL 𝔄l`, so strong
  updates (another syntactic type) are excluded (`pctx_nosum`). A different *type* of the same
  syntactic type (a refinement type, another lifetime) is possible:
  - R3 folds `OfTy u` for any `u` (`hlist_set`);
  - the write rule can re-initialize a `Moved` field only with `tyi`, unless
    `pctx_wty_moved` is extended to any type of the same syntactic type at a `PSum`/`PUnion` step
    (U-10).

  Rust never changes the field types of a union, so this is not needed for faithfulness.

### 5.5 Below `&uniq`, and the prophecy of a borrowed union

- **Folding back for a lender.** When a unique borrow ends while its referent is an unfolded
  union, the lender folds it (`ltype_owned_bytes_unblock_gen`, ltype.v; `lty_uok`). The union case
  of `owned_bytes_unblock` is R3 in the lender's form:
  - the child folds to the bytes of a value `y'` and, lazily, its ghost part (recursively);
  - the rest bytes and the child bytes give the bytes of `(cs_real, ponly i (Some y'))`.
    `ufield_ok` holds by coverage and `NoCell` (in `lty_uknode`).
  - Its `vπ` is `ponly i (Some (vπ y'))`, the denotation of the union's refinement (§3.3). This
    works only because the prophetic interpretation has no chunks (U-1).
- **R2/R3 below `&uniq`.** The conversions run at the hole of `K`. At the whole referent of a
  borrow (`pctx_uend K = Some κ`), they switch the body of the borrow between the leaf body of
  `union_ty` and the compound body of `union_node`, as `struct_ofty_unfold_uniq`/
  `vplace_conv_uniq_fold_uniq` do.
  - Unlike the struct conversions, they change the state of the borrow, and its denotation can
    change too: R2 forgets the other `Some` entries; R3 chooses new chunks, which do not appear in
    the denotation.
  - This is a ghost update of the pinned state (`ghost_var γ`), as a write does. It is the main
    proof risk of stage U3 (§7).
  - Inside a referent (`pctx_uend K = None`), the conversion is in `Owned 0` mode
    (`pctx_kind_owned`), and R2/R3 are the Owned lemmas.
- **R1/R4 below `&uniq`: not available.** `Moved` has no `Uniq` interpretation and is not
  foldable for a lender at `UIn` (`lty_uok`).
  - A `Moved` field under a union *would* be foldable (R4 gives the all-`None` union). But the
    denotation of the unfolded union would then be `Some (junk w)` at `i`, not the `None` of the
    fold: the lender cannot produce a value with that denotation.
  - So below `&uniq` only the valid field can be unfolded and written (R2 + write + R3).
  - Making another field active through `&mut U` (`(*p).b = v` when `a` is valid) needs the leaf
    rule **`type_write_union_field_instr`** (U-6). It writes field `i` of an `OfTy (union_ty UL
    tyl)` leaf at any hole, including below `&uniq`:
    - program `pctx_vexpr K p +ₗ #(union_offset UL 𝔄l i) <-{syn_mty 𝔄i} pb`;
    - spec `∀ cs', ufield_ok … → post (pctx_set K x (cs', ponly i (Some b)))`;
    - the leaf stays `OfTy (union_ty UL tyl)`, which is the borrow's type.

    Its proof is the leaf write access `wp_vplace_wacc` (place_write.v), with R1/write/R3 applied
    to the accessed leaf in isolation (in `Owned` form inside the access).
- **The prophecy of `&mut U`.** Its final value is `plist (option 𝔄)` (U-1). After the borrow
  ends, the lender's union is `(cs, os)` with `vπ (cs, os) = final`: the entries are known, the
  chunks are not.

## 6. Remaining gaps with respect to Rust and MiniRust

1. **Several `Some` entries.** They are valid (`syn_val` checks each `Some` entry), but no rule
   creates them. A future rule could make entry `j` `Some y` for a field type with no ghost
   ownership (integers, Booleans, arrays of them; "plain" types with `gho_own = True`) whenever
   `ufield_ok j cs y` holds. That rule is the transmute of item 2, as a spec step.
2. **Reading a field other than the one written** (a transmute, e.g. `u32` written and `[u8; 4]`
   read). R2 needs entry `j` `Some`. MiniRust allows the read when the bytes decode at `j`'s type.
   It needs the rule of item 1, or a "reinterpret" read rule whose spec is `∀ y, ufield_ok j cs y
   → post y`.
3. **Byte-level access.** Reading or writing the bytes of a union through `*mut u8` (raw
   pointers into the union) is not covered. That is the general raw-pointer gap, not specific to
   unions.
4. **References to invalid fields.** `&mut u.f`/`&u.f` need the field valid (§5.4). In MiniRust a
   reference need not point to valid data until it is used at its type.
5. **Below `&uniq`**, R1/R4 are not available (§5.5). A field write goes through R2 or the leaf
   rule (U-6). A field cannot be moved out (left `Moved`) below `&uniq`. Rust allows `ptr::read`
   of a union field behind `&mut`, but leaving it "moved" is a logical, not a physical, state.
6. **Cells in unions** (`union { a: ManuallyDrop<UnsafeCell<T>> }`): done in S3/S4 of
   `union-cells-and-byte-prophecies.md` (§15, §16): fancy union values with cell entries, typed
   moves, and the place rules R1–R4, U-6, U-9 with cell fields; `MkUnion` (item 11) and union
   subtyping (item 9) with cell fields. Remaining: the preconditions
   `uall_nocell`/`uothers_nocell` (no valid entry with cells is dropped).
7. **Packed and over-aligned unions.** `mty_wf` requires the fields aligned in the union (§2.1).
   `repr(packed)` unions are out, like packed structs. `repr(align(n))` is fine.
8. **Final chunks of a borrowed union** are not in the prophecy (U-1).
9. **Union subtyping** (§4) is done (`union_subtype`, `union_eqtype`), for fields of the same
   MiniRust types, with or without cells. Subtyping that changes a field's MiniRust type (e.g. along
   an isomorphism such as `() * 𝔄 ≅ 𝔄`) is not covered: the layout of the union may change.
   **ABI compatibility** (`terminators.md:105`) is not needed by any rule yet.
10. **Niches.** None, as in MiniRust: `Option<U>` gets a tag (`PBAny`).
11. **`MkUnion` with cells** is done (`type_mk_union_cell_instr`, typing/union_val.v;
    `design_docs/union-followups.md`, §1). The cells of the operand are in transit with it
    (`val_cells_union`), and the chunks of the result are exact: the canonical fancy bytes of the
    field (`syn_cfbytes`, `fv_fbytes`) over `Uninit` (`ucanon_f`). This relies on canonical
    labels: `reg_wf` requires each cell's byte-cells to be its own id. `type_mk_union_instr`
    (for `NoCell` fields, chunks `ucanon`) stays; the two agree for a value with a MiniRust value
    (`ucanon_f_val`).

## 7. Staged plan

Each stage ends with a clean full build and a commit, and an interface-report update
(`tools/interface/manifest.txt`: the union types, the four rules, `type_mk_union_instr`,
`type_write_union_field_instr`).

**U1: the MiniRust layer** (§2). About +750/−40 lines in about 9 files (`minirust.v`,
`fvalue.v`, `lang.v`, `lifting.v`, `proofmode.v`, `minirust_tests.v`, `gcont.v`, `value_ctx.v`,
`bytes_layout.v`); 1–1.5 days. Risk: low. Contents:
- `MUnion`/`VUnion`/`FVUnion`, encoding and decoding with their laws;
- `value_le` and the restated `decode_value_mono` (delete `decode_encode_value_le` and
  `ty_bytes_mono`);
- `mty_used` and `decode_used`; `union_layout`, `union_lay`, `c_union_layout`, coverage;
- `MkUnion` and `wp_mk_union`;
- tests: the round trip, and a value at a two-chunk layout.

**U2: the syntactic and semantic types** (§3, §4, §5.1). About +1,100 lines: `syn_type.v` +300,
`lstate.v` +80, new `typing/union.v` +700; 2 days. Risk: low to medium (the `syn_val` check, and
the decidability of `ufield_ok` over a `plist`). Contents:
- `unionₛ` in every fixpoint of `syn_type.v` and its lemmas;
- `union_ty` and its laws and instances; `type_mk_union_instr`;
- an example: a `MaybeUninit<i32>`-like union built by `MkUnion` and read back.

**U3: the place layer** (§5.2, §5.5). About +2,000 lines in about 17 files; 3.5–5 days. Risk:
medium to high: the many generic inductions over `lty`, and the `Uniq`-mode state change of R2/R3
at `pctx_uend`. Contents:
- `UnionFieldLty`/`PUnion` in every definition and lemma that has a `SumLty`/`PSum` case;
- `union_node`, `view_union`, the lender fold case;
- the R1–R4 conversion lemmas (`vplace_conv` instances in `Owned` and `Uniq` mode).

**U4: rules and examples** (§5.3, §5.4). About +750 lines; 1.5–2 days. Risk: low to medium.
Contents:
- R1–R4 (value-rooted and owned-root forms), `type_unfold_vplace_pshr_union`,
  `type_write_union_field_instr`;
- examples (new `typing/examples/union.v`):
  - initialize a `MaybeUninit`-like union in place (R1, write, R3) and `assume_init` it (R2,
    read);
  - switch the active field of an owned union;
  - `&mut u.f` with a reborrow, unblock and fold;
  - `fn set(u: &mut U) { u.b = 5 }` through `type_write_union_field_instr`;
  - a `Copy` field read through `&U`.

Total: about +4,600 lines, 8–11 working days. U1 and U2 are useful on their own: union values can
be built by `MkUnion` and copied as a whole. U3 is the bulk of the work.

Deleted eagerly: `decode_encode_value_le`, `ty_bytes_mono` (U1); the D12 paragraph of
`minirust-layout.md` is replaced by a pointer to this document (U1).

## 8. Decisions for the user

**U-1. The prophetic interpretation of a union.**
- (a) Without the chunks: `plist (option 𝔄i)`. The spec model (`~~`) keeps the chunks.
- (b) With the chunks, as the spec model.

(b) makes the denotation of an unfolded union non-compositional (§3.1). Unions could then not be
unfolded below `&uniq` (the lender fold fails), and a `Blocked` field would have stale chunks.
**Recommendation: (a).** Only the final value of a `&mut U` loses the chunks, which are
unconstrained anyway after any fold.

**U-2. The representation of the chunks, and cells in unions.**
- (a) `list (list (positive + abyte))`, as the user asked. In stage 1, a chunk with a byte-cell
  has no MiniRust value, so no union holds a cell. Cells come later, with `FVUnion` fancy bytes
  that `frepr` represents and `gcells` tracking the groups of the byte-cells in the chunks.
- (b) `list (list abyte)` now, and fancy bytes when cells are added.

**Recommendation: (a)**: the user's model, at no extra cost. Cells in unions are deferred. They
need the registry to know which cell groups sit in a chunk, which is a design of its own.

**U-3. Where the relation between the chunks and the `Some` entries lives.**
- (a) In `syn_val`: a decidable check with `Uninit` outside the chunks, made sound for memory by
  the coverage of the layout.
- (b) As a pure conjunct of `ty_gho_own` ("every memory byte list that agrees with the chunks
  decodes to the entry"), without a coverage condition.

**Recommendation: (a).** Values whose entries the chunks do not represent have no MiniRust value,
as an out-of-range integer has none. This keeps `ty_gho_own` a product of the fields' ownership,
which makes `Copy`, sharing and resolution structural.

**U-4. Leaking.** R1 and R2 drop the ghost ownership of the entries they do not keep.
- (a) Leak silently: no spec information.
- (b) Resolve them: the spec gets `⟨π, Φ_j y_j π⟩`, as a write resolves the old value.

Rust never drops union fields. **Recommendation: (a)** now. (b) can be added later as a variant,
or by the user resolving the union before unfolding it.

**U-5. The value while unfolded.**
- (a) Entry `i` holds the current value of the field place (the junk `w` of R1 for a `Moved`
  field). The other entries and the chunks are stale, and every write sets the other entries to
  `None`.
- (b) A refinement that marks a moved field (`psum (option prfn)`) and no junk value. This makes
  `lty_rfn` depend on whether the child is `Moved`, which breaks the plug laws
  (`lty_rfn_plug`, `pctx_rfn`).

**Recommendation: (a)**, the `SumLty` convention.

**U-6. Making another field active below `&uniq`.**
- (a) The leaf rule `type_write_union_field_instr` (§5.5).
- (b) Not supported: below `&uniq`, only the valid field can be written.
- (c) A `Moved` field allowed under a union below `&uniq`. It is unsound with the denotation of
  §3.3 (§5.5), unless the refinement marks moved fields (U-5 (b)).

**Recommendation: (a)**: it is needed for `&mut MaybeUninit<T>` initialization (`write`),
about +250 lines in U4.

**U-7. `Copy`.**
- (a) `ListCopy tyl → Copy (union_ty UL tyl)` (Rust's rule).
- (b) Also a "byte copy" of any union, whose entries are all `None` (§5.1).

**Recommendation: (a)** now, (b) on demand (for example for copying a `MaybeUninit<T>` with `T`
not `Copy`, which Rust does not allow either).

**U-8. `MkUnion`** (MiniRust's `ValueExpr::Union`).
- (a) Add the expression and `type_mk_union_instr`.
- (b) Build unions only in place (R1, write, R3).

**Recommendation: (a)**: MIR builds union literals with it, and its spec value is a function of
the field's value. About +150 lines.

**U-9. Shared field reads.**
- (a) `type_unfold_vplace_pshr_union` in U4 (precondition: entry `i` is `Some`).
- (b) Later.

**Recommendation: (a)**: it is small (a view analogous to `view_sum`), and `&U` reads are common.

**U-10. Writes that change a field's type** (to another type of the same syntactic type).
- (a) Not supported now (Rust never needs it). R3 already folds any `u`.
- (b) Extend `pctx_wty_moved` to any type of the same syntactic type at `PSum`/`PUnion` steps.

**Recommendation: (a).**

**U-11. Coverage of the layouts.**
- (a) In `ul_wf`, with the computable `mty_used` check, and the `repr(C)` fallback (one chunk)
  for layouts that fail it.
- (b) As a side condition `UnionCovered UL 𝔄l i` of R2, R3, `lty_uknode`, `type_mk_union_instr`
  and the leaf rule.

**Recommendation: (a).** Real layouts pass. A user-given layout that fails is replaced, as an
ill-formed struct or enum layout is.

**U-12. Naming.** `UnionFieldLty` (the code base's `…Lty` convention) or the user's
`UnionFieldLTy`; `PUnion`; `union_ty`; `unionₛ`; `union_layout`/`UnionL`. **Recommendation:
`UnionFieldLty`**, unless the user prefers the spelling of the request.

## 9. Outcome

### U1: the MiniRust layer (branch `union-u1`)

Implemented as in §2, with these deviations:

- **`FVUnion` holds plain bytes** (`FVUnion (cs : list (list AbstractByte))`), not fancy bytes.
  §2.1 asked for fancy chunks with `fv_cells (FVUnion _) = []`, but that contradicts the
  existing law `fv_nocells_lift` ("a fancy value without cells is a plain value",
  `fvalue.v`, used by `gcont_open` in `gmb_cells.v`): a fancy union with a byte-cell would
  have no cells and not be a lift. U-2 (a) itself says that fancy `FVUnion` chunks come
  later, with cells in unions; in stage 1 `syn_fval` of a union is `fv_lift <$> syn_val`,
  which only produces plain chunks. The spec model `~~` keeps the user's fancy chunks (U2).
- **Chunks need not be sorted** in `mty_wf`: MiniRust also asks for sorted chunks, which no
  proof needs; `union_layout_ok` asks for disjoint chunks within the size.
- **`c_union_layout` always has one chunk** `(0, size)`, also for size 0 (an empty chunk is
  harmless).
- **`mty_used` of an enum leaves out the taggers**: decoding does not read them (only the
  discriminator reads and the payload).
- `MkUnion` has a `PureExec` instance `pure_mk_union` (as `MkVariant`), not a separate
  `wp_mk_union` lemma.

New definitions (`lang/minirust.v` unless stated): `MUnion`, `VUnion`, `union_layout_ok`,
`MUnion_wf`, `VUnion_wf`, `value_le`, `union_chunks`, the encoding/decoding cases;
`in_range`/`in_ranges`/`shift_ranges`/`ranges_sub`, `mty_used`, `decode_used`,
`mty_used_bound`; `union_layout` (`UnionL`), `ul_mty`, `ul_covered`, `ul_wf`, `c_union_size`,
`c_union_layout`, `c_union_layout_wf`, `union_lay`, `union_mty`, `union_lay_wf`,
`union_mty_wf`, `union_lay_wf_eq`, `ul_covered_decode`; `FVUnion` (`fvalue.v`); `MkUnion`,
`MkUnionCtx`, `MkUnionS` (`lang.v`); `pure_mk_union` (`lifting.v`); tests in
`minirust_tests.v` (a two-chunk layout checked by computation, round trip, decoding drops
the padding byte, a field decoded from the union bytes, `MkUnion`).

Public statement changes:
- `decode_value_mono` is now `bytes_le bs1 bs2 → decode_value m bs1 = Some v1 → ∃ v2,
  decode_value m bs2 = Some v2 ∧ value_le v1 v2` (was: `… = Some v1`).
- `Value_ind'`, `mty_ind'` and `FValue_ind'` have one more case each (`VUnion`, `MUnion`,
  `FVUnion`).
- Deleted: `decode_encode_value_le` (`minirust.v`) and `ty_bytes_mono` (`type.v`), unused.
- `AbstractByte`, `byte_le` and `bytes_le` moved before `Value` in `minirust.v` (unchanged).

Build: clean full `make -j8` (incremental over the unchanged files), 1181 s for the last run.

### U2: the syntactic and semantic types (branch `union-u2`)

Implemented as in §3.1, §3.2, §4 and §5.1 (`MkUnion`), with these deviations:

- **`union_ty` is built field by field**, as structs are from `fields_cons_ty`: `unil_ty UL`
  (no field) and `ucons_ty UL ty U` (a first field `ty` added to the union type `U` at the
  same layout; the layout only determines the bytes, which are those of the syntactic type).
  The ownership of an entry is `oprop P o` (`P y` for `Some y`, `True` for `None`). So the laws
  of §4 are those of `fields_cons_ty` with an option at the head.
- **Instances done:** `Copy` (U-7 (a)), `Send`, `Sync`, `ResOwn`; resolution `union_resolve`
  (a `Some` entry is resolved with its field's predicate). **Not done** (no rule needs them
  yet): `SendUpd`, `TypeNonExpansive`/`TypeContractive` in the field types (`union_ty_ne` is
  there), `resolve_keep`, the "byte copy" of U-7 (b) (not requested).
- `syn_val` uses an auxiliary boolean check `union_val`/`ufield_okb` over the list
  `plist_to_list (pmap … os)` of the entries' values, instead of a `decide` on a `Prop`
  `ufield_ok`; it is the check of §3.2 (shape of the chunks, and each `Some` entry decodes from
  the union's bytes with `Uninit` outside the chunks).
- `prfn_struct`/`prfn_den` of `unionₛ` (§3.3, `lstate.v`) are left for U3: no place of union
  type is unfolded before `UnionFieldLty` exists (they are `Empty_set` for `unionₛ`, as for every
  other type without compound places).
- `type_mk_union_instr` has the side condition `NoCell (𝔄l !!ₗ i)` (the field's value is
  plain; a field with cells has no MiniRust value, so it could never be `Some` anyway). Its spec
  value is `(ucanon UL 𝔄l i a, ponly i (Some a))`.
- `unionₛ` is the last constructor of `syn_type` (so that the proofs by case analysis get
  their new case last).

New definitions: `unionₛ`, `fbyte`, `pnone`, `ponly`, `union_meta`, `fb_plain`,
`ufield_okb`, `union_val` and the `unionₛ` cases of every fixpoint (`syn_type.v`);
`encode_union_chunks` (`minirust.v`); `typing/union.v`: `oprop`, `unil_ty`, `ucons_ty`,
`union_ty`, `union_ty_lfts`, `union_ty_E`, the instances, `union_offset`, `ucanon`,
`syn_mty_union`, `syn_val_ucanon`, `union_ty_own_pnone`/`_ponly`, `type_mk_union_instr`,
`ucons_resolve`, `union_resolve`; example `typing/examples/union.v` (`mk_type`:
`fn mk(x: u32) -> U { U { a: x } }` for `U { a: u32, b: [u8; 4] }` at the `repr(C)` layout).

Public statement changes: none (new cases only; `syn_indep` and the `syn_type` lemmas got
their `unionₛ` cases).

Build: clean full `make -j8`, 1209 s (+19 s for the last fix of `union.v` and the example).

### U3: the place layer (branch `union-u3`)

Implemented as in §3.3, §5.2 and §5.5, with the deviations below.

- **Refinements** (`lstate.v`): `prfn_struct (unionₛ _ 𝔅l)` is the `psum` of the field
  refinements, as for `enumₛ`; `prfn_wit`, `prfn_den` give `([], ponly i (Some _))` and
  `ponly i (Some _)` through the new `psum_ponly`; `prfn_rsv` as for `enumₛ`. New:
  `psum_ponly`, `psum_ponly_pinj`, `prfn_union`, `prfn_den_union`, `prfn_wit_union`,
  `prfn_rsv_union`.
- **`typing/union.v` split**: `type_mk_union_instr` moved to the new `typing/union_val.v`
  (which imports `programs`/`value_ctx`); `union.v` imports only `lft_contexts` and
  `bytes_layout`, and `ltype.v` exports it.
- **Bytes** (`union.v`): `union_size`, `ubytes` (the chunks of memory bytes, as fancy
  bytes), `union_offset_bound`, `union_offset_aligned`, `thin_ptr_aligned_union_field`,
  `decode_value_union`, `union_bytes_field` (a valid union with entry `i` = `Some y`: the
  bytes of field `i` represent `y`, by coverage), `union_bytes_ponly`, `union_bytes_pnone`
  (the converse: bytes whose field `i` represents `y` / any bytes give a valid union with
  only entry `i` / no entry), `syn_val_ponly_eq`, `pset` (+ `pset_lookup`, `pset_lookup_id`,
  `pset_pset`), `ponly_inj`, `ponly_lookup`, `pmap_ponly`, `pmap_pnone`, `union_get`,
  `union_put` and their laws, `prfn_rsv_union'`, the instance `union_nocell`.
- **Place type and step**: `UnionFieldLty UL tyl i lt` (last constructor of `lty`) and
  `PUnion UL tyl i w K` (last constructor of `pctx`), with a case in every definition and
  lemma that has a `SumLty`/`PSum` case. `union_rest_at`, `union_rest`, `union_rest_grd`
  (and `_later_mono`, `_trans`, `_trans_r`, `_bor`), `union_node`, `view_union`; the
  `Owned`/`Uniq` interpretations are those of §5.2. `cbytes_union_unfold`,
  `cbytes_union_fold` (`NoCell` field), `cbytes_union_moved_unfold`,
  `cbytes_union_moved_fold`, `union_bytes_split`, `union_bytes_join`,
  `ty_fval_union_ponly_eq`, `union_ty_own_ponly_set`, `proph_eqz_union`,
  `union_node_mono`, `union_node_union`, `union_node_inv`, `ltype_own_cp_union_owned`,
  `lty_rfn_union`, `pctx_acc_union`, `share_view_union`, `lty_wfg_unfold_union`.
- **Lender fold-back**: the union case of `ltype_owned_bytes_unblock_gen` (the union of
  the folded field, at any chunks of the bytes, U-1 (a)), with `lty_uknode` at `UIn` and
  `URoot` = `syn_nocell` of the field (§5.5).

Deviations (no new design decision; the observable values are those of §5.3):

- **`pctx_set` at `PUnion` keeps the other entries** (`union_put i x y = (x.1, pset x.2 i
  (Some y))`), instead of setting them to `None` (§5.2). With `None`, the generic law
  `pctx_set_get` (`pctx_set K x (pctx_get K x) = x`, used by the generic rules, e.g. reads)
  is false for a union with several `Some` entries, and `pctx_in` cannot require the other
  entries to be `None` (it is derived from the ownership, which only knows entry `i`). The
  other entries are stale while the union is unfolded (U-5 (a)), and both folds reset them
  (R3: `ponly i _`, R4: `pnone`), so `u.f = v` (unfold, write, fold) still sets the other
  entries to `None`.
- **No union step below a shared reference yet**: `lty_vin (UnionFieldLty _ _ _ _) =
  False` and `pctx_vin (PUnion _ _ _ _ _) = False` (`place_pshr.v`). The shared views of an
  unfolded union (`view_union`, `share_view_union`) are defined and proved, but the
  shared-reference place lemmas (`shr_pctx_view` …) need the guarded bytes of a union
  (an analog of `bytes_grd_sum`), which is left for U-9.
- **An unfolded union is not freed** (`lty_freeb (UnionFieldLty _ _ _ _) = false`,
  `lty_omem_gen` is `True` there): fold it first (R3/R4).

Public statement changes: `lty_ind'` has one more hypothesis (the `UnionFieldLty` case);
`lty`, `pctx` and every fixpoint over them have a new case; `union.v` no longer contains
`type_mk_union_instr` (now in `union_val.v`, same statement).

### U4: rules and examples (branch `union-u4`)

Implemented as in §5.3–§5.5 and U-6, U-9, in the new file `typing/place_union.v` (all rules
also in the owned-root form `p ◁ₗown{n} …`, the instances at `POwn n K`):

- **(R1)** `type_unfold_vplace_union_moved_instr` (`vplace_conv_union_unfold_moved`):
  `K[OfTy (union_ty UL tyl)] ⇝ K[UnionFieldLty UL tyl i (Moved (tyl +!! i))]`, spec
  `post (pctx_set K x (union_put i (pctx_get K x) w))` for a given junk value `w`; side
  conditions `PctxOwnedPath K` (below no unique borrow, §5.5) and `Sized (𝔄l !!ₗ i)`. The
  ownership of the entries is leaked (U-4 (a)).
- **(R2)** `type_unfold_vplace_union_instr` (`vplace_conv_union_unfold`, an instance of
  `vplace_conv_gen`/`type_change_vplace_gen_instr`): `K[OfTy (union_ty UL tyl)] ⇝
  K[UnionFieldLty UL tyl i (OfTy (tyl +!! i))]`, spec `is_Some ((pctx_get K x).2 -!! i) ∧
  post x` (value unchanged); side condition `NoCell (𝔄l !!ₗ i)`; any `K` (also at the whole
  referent of a unique borrow).
- **(R3)** `type_fold_vplace_union_instr` (`vplace_conv_union_fold`):
  `K[UnionFieldLty UL tyl i (OfTy u)] ⇝ K[OfTy (union_ty UL (hlist_set tyl i u))]`, spec
  `∀ z cs, (pctx_get K x).2 -!! i = Some z → is_Some (syn_val (cs, ponly i (Some z))) →
  post (pctx_set K x (cs, ponly i (Some z)))`; side condition `NoCell (𝔄l !!ₗ i)`; any `K`.
- **(R4)** `type_fold_vplace_union_moved_instr` (`vplace_conv_union_fold_moved`):
  `K[UnionFieldLty UL tyl i (Moved u)] ⇝ K[OfTy (union_ty UL (hlist_set tyl i u))]`, spec
  `∀ cs, is_Some (syn_val (cs, pnone 𝔄l)) → post (pctx_set K x (cs, pnone 𝔄l))`; side
  condition `PctxOwnedPath K`.
- **Below `&uniq` (R2/R3 at the whole referent)**: the general forms `cpd_unfold_uniq_gen`
  and `cpd_fold_uniq_gen` (`ltype.v`) of `cpd_unfold_uniq`/`cpd_fold_uniq` (which are now
  their instances). The unfold sees the payload of the leaf as the payload of a value `x'` of
  the denotation of the new refinement (for a union: `(cs', ponly i (Some y))`, at the chunks
  `cs'` of the bytes), and sets the prophetic value of the borrow to that denotation (the
  closing view shift of the borrow allows any new value); the fold converts the node into the
  payload of some value in a predicate (the chunks are only known once the contents are
  forced). The pinned state changes as a write does (§5.5).
- **(U-6)** `type_write_union_field_instr`: `(pctx_vexpr K p +ₗ #(union_offset UL 𝔄l i))
  <-{ty_mty (tyl +!! i)} pb` for `p ◁ₗ pctx_plug K (OfTy (union_ty UL tyl))` and
  `pb ◁ᵥ tyl +!! i`, at any `K` (also below `&uniq`), leaf unchanged, spec `∀ cs, is_Some
  (syn_val (cs, ponly i (Some b))) → post (pctx_set K x (cs, ponly i (Some b)))`; side
  conditions `NoCell (𝔄l !!ₗ i)` and `pctx_alv`. Its proof is the leaf access
  `wp_vplace_wacc_same` with the split/join of the union bytes around the field
  (`cbytes_union_moved_unfold`, `cbytes_union_fold`), not R1/write/R3.
- **(U-9)** `lty_vin (UnionFieldLty _ _ i lt) x = (match x.2 -!! i with Some y => lty_vin lt y
  | None => False end)` (`ltype.v`), `pctx_vin (PUnion _ _ i _ K)` likewise (`place_pshr.v`);
  the guarded bytes of a union `bytes_frz_union`, `bytes_grd_union` (`ltype.v`, as
  `bytes_frz_sum`/`bytes_grd_sum`); the `PUnion` case of `shr_pctx_view`. The view-unfold
  rules are `tctx_unfold_vplace_shr_union` (root form, an instance of
  `tctx_vplace_shr_change_gen`) and `type_unfold_vplace_shr_union_instr` (below a root
  pointer, an instance of `type_change_vplace_shr_gen_instr`), with the precondition
  `is_Some (… .2 -!! i)` and side condition `NoCell (𝔄l !!ₗ i)`; the field is then read with
  the generic `type_read_place_instr`.
- The U3 deviation is kept: `union_put` keeps the other entries while unfolded; the folds
  reset them (R3: `ponly i _`, R4: `pnone`).

New lemmas: `union_ty_own_lookup`, `union_ty_pers_lookup`, `union_ty_shr_lookup`,
`union_ty_own_chunks` (`union.v`); `list_slice_fmap`, `union_bytes_split_at`,
`bytes_frz_union`, `bytes_grd_union`, `cpd_unfold_uniq_gen`, `cpd_fold_uniq_gen` (`ltype.v`);
`pctx_vin_union_inv` (`place_pshr.v`); in `place_union.v`: `lty_fold_union_ofty`,
`lty_fold_union_moved`, `union_ofty_unfold_own`, `union_ofty_fold_own`,
`union_ofty_unfold_moved_own`, `union_moved_fold_own`, `pctx_uend_owned`,
`lty_wfg_unfold_union_moved`, the four `vplace_conv_union_*`, the eight R1–R4 instructions,
`type_write_union_field_instr`, `type_write_union_field_oplace_instr`,
`tctx_unfold_vplace_shr_union`, `type_unfold_vplace_shr_union_instr`.

Examples (`typing/examples/union.v`, `U { a: u32, b: [u8; 4] }`): `mk_type` (as before);
`write_read_type` (`u.a = x; u.a` in a box: R1, write, read, R3; the result is `x`);
`set_b_type` (`u.b = y` in a box: R1 at `b`, write, R3); `take_a_type` (a move out of the
valid `a`: R2, move, R4); `reborrow_a_type` (`&mut u.a` at a local lifetime, end, unblock,
R3); `set_a_mut_type` (`u.a = x` for `u: &mut U` with `a` valid: R2 and R3 below the borrow;
the final value of the borrow is `ponly 0 (Some x)`); `set_b_mut_type` (`u.b = y` for
`u: &mut U` via U-6); `get_a_type` (`u.a` for `u: &U` with `a` valid, U-9).

Deviations (no new design decision):
- R2 requires `NoCell (𝔄l !!ₗ i)` in every mode (the note above): the well-formedness of the
  union place below a unique borrow (`lty_uknode`) and the leaf view of the compound body in
  `Uniq` mode (the chunks of the bytes) need it, and a field with cells can never be valid.
- U-6 does not go through R1/write/R3 on the accessed leaf: it splits the bytes directly
  (same result).
- The rules take the field index and the union layout explicitly; in the examples
  `(UL:=UL)` is given, as unification cannot infer it from a `Local Definition`.

Public statement changes: `lty_vin` and `pctx_vin` of a union step are no longer `False`
(above); `cpd_unfold_uniq`, `cpd_fold_uniq` unchanged (now derived).

Build: clean full `make -j8` (rebuilding everything from `type.v` on, after the change of
`ltype.v`), 1150 s.

### Union subtyping (branch `union-subtype`)

Implemented as in §4 (Subtyping), from `memory-model` at `91b461b`:

- `prophecy/syn_type.v`: `popt_map`, `popt_map_proph` (`plist_map_with` of `option_map` of the
  field maps), `union_mapₛ UL fl`.
- `typing/union.v`: `syn_bincl_union_map` (then for fields without cells, through
  `syn_bincl_decode`, `ufield_okb_map`, `union_okb_popt_map`, `syn_val_union_map`; replaced by
  the fancy-value proof of branch `union-subtype-cells`, `union-followups.md` §1.8),
  `union_gho_incl` (local),
  `union_subtype`, `union_eqtype`; hints `union_subtype`, `union_eqtype` and
  `Hint Extern 100 (@eq (list mty) _ _) => reflexivity` in `lrust_typing`.
- Example (`typing/examples/union.v`): `union_shr_subtype` (`union R<'a> { r: &'a u32, n: u32 }`,
  `R<'α> <: R<'β>` when `α` outlives `β`) and `union_box_shorten` (a box of `R<'α>` retyped as a
  box of `R<'β>` in a type context, by `tctx_subtype_own_ty`).

No design decision was needed: the side conditions (same field MiniRust types, fields without
cells) are those of the rule, and the public statements of existing rules are unchanged.

