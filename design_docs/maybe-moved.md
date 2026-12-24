# Maybe-moved places (`MaybeMoved`) and drop flags

Design pass, no implementation. Branch `maybe-moved-design` (from `memory-model` at 359e4b04).
Paths are relative to `src/lambda_verus/typing/` unless stated otherwise.

## 0. The request

> Add a MaybeMoved place. This should be parameterized by a boolean stack variable that
> contains the "drop flag". There should be a branching rule to split into cases. There should
> of course be rules for setting the flag. Also have `v ◁ᵇ true` and `v ◁ᵇ false` judgments for
> "v is a boolean and is known to have the given value". Then we have a ghost step that combines
> [a known flag] with a place type [to get] `MaybeMoved v t`. The branching judgment, of course,
> goes the other way. Finally, add a `Conditional` node to the drop elaboration.

The user clarified that **true means initialized**, as for rustc's drop flags:
- `v ◁ᵇ true` with `OfTy t` gives `MaybeMoved v t`;
- `v ◁ᵇ false` with `Moved t` gives `MaybeMoved v t`;
- the branching rule goes the other way: it cases on the runtime value of the flag.

## 1. Current state (what the design builds on)

- **Context elements are semantic.** `tctx_elt 𝔄 := TCtx_sem (p: path) (Φ: ~~𝔄 → thread_id →
  val → iProp Σ)` (type_context.v:15-16). Its interpretation is `∃ v, ⌜eval_path p = Some v⌝ ∗
  Φ x tid v` (type_context.v:90-93). Each element is interpreted separately; nothing relates
  the refinements of two elements except the predicate transformer.
- **Stack variables** are owned places rooted at a location: `p ◁ₗown{n} lt` is
  `TCtx_sem p (vplace_own (OwnPtrLty n lt))` (vplace.v:130). Its refinement is
  `oplaceₛ 𝔄 = ((thin_ptr * bytes) * 𝔄) * blk_map` (vplace.v:37-40). Its interpretation is
  `oplace_own` (vplace.v:51-58). In the examples a local is a value `vx ◁ₗown{n} OfTy ty`
  (examples/niche_moved.v:73-78).
- **Booleans.** `bool_ty : type boolₛ` is `Copy` (bool.v:9-20), and its refinement is the
  boolean itself. `type_if_val` (value_ctx.v:678-694) does `destruct b; wp_if`: the
  refinement of `p ◁ᵥ bool_ty` is the runtime value. The `if` transformer is
  `if b then tr1 else tr2`, so the verifier keeps the branch.
- **Reads and writes of a local.** `type_read_place_instr` (place_read.v:1707) reads a
  `Copy` leaf with `!ᶜ{ty_mty ty} (pctx_vexpr K p)`. `type_write_place_instr`
  (place_write.v:699) writes with `pctx_vexpr K p <-{ty_mty ty'} pb`. The semantic lemmas
  behind them are `wp_read_place` and `wp_write_place`.
- **Moved-out leaves.** `Moved ty` (ltype.v:338) has the refinement `inl (PlaceIn x)`, which
  is the value it had when moved out (lpath.v:173). Its byte state is `bt_leaf fbs` with
  `moved_wit lr fbs := ∀ π, pbrel (place_rfn_den lr π) fbs` (ltype.v:1344). Its memory is
  plain bytes of its size, valid at the reads of its type when the validity flag `iv` is set
  (`moved_rd`, `moved_bleaf`, ltype.v:1349-1358; `moved_leaf`, ltype.v:2483). It is `False` in
  `Uniq` mode (ltype.v:2741-2745, 2869).
- **`OfTy` leaves.** The refinement is `inl (PlaceIn x)` (lpath.v:132). The byte state is
  `bt_leaf fbs` with the fancy bytes in memory (`ofty_rel_b`, ltype.v:1018-1020; `bleaf`,
  ltype.v:1321). So `OfTy ty` and `Moved ty` have the same refinement shape and the same
  byte-tree shape. Only the memory differs: the value's bytes, or bytes left by a move.
- **Validity flag (C)** (design_docs/moved-flag.md §5): `ltype_own_ogcp (o c v iv)` and
  `ltype_obown (o c v iv)`. Only `Moved` reads `iv`.
- **Hole conversions.** `hole_bconv` (place_own.v:205) is a pure conversion at a hole:
  `ltype_obown lt ={⊤}=∗ ∃ y' tπ', … ltype_obown lt'`. `tctx_oplace_change_bhole(_rel)`
  (place_own.v:250, :293) and `tctx_oplace_change_fhole` (place_fat.v:1446) apply such a
  conversion at the hole of an owned path. None of them takes resources from another
  context element.
- **Ghost resources.** typeG already has `inG Σ (dfrac_agreeR (leibnizO nat))` (type.v:26).
  The droppable-borrow tokens use it (uniq_drop.v:39). The heap has no fractional points-to:
  `heap_mapsto_st` is always `DfracOwn 1` (lang/heap.v:102-105). Shared reads go through
  guards.
- **Binders for ghost names.** `type_newlft` (programs.v:244-246) types the continuation for
  all new lifetimes `κ`, and place types then mention `κ` (`UniqBlocked ty κ`). This is the
  precedent for a syntactic ghost identifier in `lty`.
- **Drop elaboration.** `edt` (elaborated_drop.v:34-40), `edrop` (:132-162), `edt_ok`
  (:419-447), `edrop_stmt` (:462-473: the context is `p ◁ₗown{n} pctx_plug K lt +:: T` for any
  `T`), `edrop_type_gen` (:971), `type_elaborated_drop` (:1014). Drop statements ignore the
  value dropped (`∀ y, trn post (y -:: xl)`).
- **rustc.** `DropStyle::Conditional` ("whether the value needs to be dropped depends on its
  drop flag", ~/rust/compiler/rustc_mir_transform/src/elaborate_drop.rs:30-31) is chosen when a
  path is maybe-initialized and maybe-uninitialized (elaborate_drops.rs:182-187). It is
  elaborated as `complete_drop` = `drop_flag_test_block(drop_block, succ)`
  (elaborate_drop.rs:1526-1530). That is an `if flag { Drop } else succ`
  (elaborate_drop.rs:1601-1617), with no reset in the `Conditional` case. Flags are reset by the
  flag updates at moves and drops, or before an open drop (`drop_flag_reset_block`, :1534).
  There is one flag per move path (`drop_flags[path]`, elaborate_drops.rs:190-207).
- **SumAnyLty D12** (design_docs/multi-variant-sum.md:530-531): "Joins of the same variant in
  different states … need rustc's drop flags, which a place type cannot express. Out of
  scope." This design solves it (§5.2).

## 2. Representation of the flag and of the link

`MaybeMoved … t` at a position says "initialized iff the flag says so". The flag's value lives
in another context element, so the interpretation must relate two elements.

### Options

**(R1) Absorbed flag.** `MaybeMoved f t` owns the flag's memory:
`∃ b, f ↦ b ∗ if b then OfTy else Moved`. The flag element is consumed at the intro and comes
back at the branch.
- Pros: no ghost state, no binder.
- Cons:
  - The flag's value is no longer the refinement of any element. A place's refinement is
    `~~𝔄`, the folded type's, and cannot carry `b`. The branch transformer must then be
    demonic, `tr1 ∧ tr2`, and loses the correlation between the flag and the condition that
    set it. For example, with `&mut` resolution after a conditional move, the VC must hold
    on the path where `^r` is unconstrained.
  - The branch rule must read memory that is owned inside another place.
  - The flag local cannot be freed while it is absorbed.

**(R2) A ghost link named by a binder (recommended).** A fresh ghost name `φ` per flag, bound
by a ghost rule like `type_newlft`.
- The flag element `f ◁ᵇ{φ,lk} o` is the owned bool local `f` together with a
  `dfrac_agree` token of `φ` holding its value. The token is whole when unlinked and half
  when linked.
- `MaybeMoved φ t` owns the other half.
- Agreement of the halves gives "the place is initialized iff the flag's memory is `true`".
- The flag keeps its value as its refinement, so the branch is precise (`if b then … else
  …`), as `type_if_val`.
- "Parameterized by a boolean stack variable" is realised by the pair of the path `f` and the
  name `φ`. Only `φ` is needed in the place type. `f` appears in the flag element and in the
  `ECond f` node.

**(R3) Location-keyed global ghost map.** `MaybeMoved f t` with the path `f` (a location
`#l`) and a global `ghost_map thin_ptr bool`.
- Inserting a key needs `m !! l = None`. Nothing ties the key to the exclusive points-to of
  `l`: a stale key can outlive a leaked or abandoned flag.
- Making this sound needs either lang-level `meta` tokens created at `Alloc` (the heap has
  none, lang/heap.v), or a global invariant that owns the flag memory (so reads become guarded
  reads).
- Rejected: heap or lang change, and guarded reads of every flag.

**(R4) Shared fractions of the flag memory.** The heap has no fractional points-to
(lang/heap.v:102-105). Rejected.

**(R5) Refinement-only flag.** The flag's value only in the transformer. Unsound: the branch
rule must know at the interpretation level which ownership the place holds.

**Recommendation: (R2).** It is the standard Iris pattern, and `type_newlft`/`UniqBlocked` are
the precedent for ghost identifiers in `lty`. It needs no change to typeG, since
`dfrac_agreeR (leibnizO nat)` is already there, and no change to the language. It is precise
at the refinement level. The flag element is a semantic element, so it adds no `lty`
constructor.

## 3. Definitions (Rocq sketches)

### 3.1 The flag token and the flag element (new file `typing/drop_flag.v`)

```coq
(* The flag name: a ghost name (gname), bound by typed_body_dflag_new. *)
Notation dflag_id := gname.

Definition dflag_tok (φ: dflag_id) (q: Qp) (b: bool) : iProp Σ :=
  own φ (to_dfrac_agree (DfracOwn q) (Nat.b2n b : leibnizO nat)).

(* The refinement of a flag element is the refinement of the bool local: oplaceₛ boolₛ. *)
Notation dflagₛ := (oplaceₛ boolₛ).
Definition dflag_val (x: ~~ dflagₛ) : bool := x.1.2.

(* The flag local [f]: an owned bool local (as [f ◁ₗown{1} OfTy bool_ty]) and the token of
   [φ] at its value: all of it ([lk = false]), or half of it, the other half being held by a
   [MaybeMoved φ ty] place ([lk = true], linked). [o = Some b]: the value is known to be [b]. *)
Definition dflag_own (φ: dflag_id) (lk: bool) (o: option bool) (x: ~~ dflagₛ)
    (tid: thread_id) (v: val) : iProp Σ :=
  vplace_own (OwnPtrLty 1 (OfTy bool_ty)) x tid v ∗
  dflag_tok φ (if lk then 1/2 else 1) (dflag_val x) ∗
  ⌜if o is Some b then dflag_val x = b else True⌝.

Notation "f ◁ᵇ{ φ , lk } o" := (TCtx_sem dflagₛ f (dflag_own φ lk o)).
(* The user's judgment "f is a boolean known to have the value b" (unlinked). *)
Notation "f ◁ᵇ{ φ } b" := (f ◁ᵇ{φ, false} Some b).
```

The flag element is the plain bool local together with a token. So it converts back and forth
with `f ◁ₗown{1} OfTy bool_ty` at the identity transformer (§4.1). This lets the existing
alloc and free rules and `wp_read_place`/`wp_write_place` be reused.

### 3.2 The constructor

```coq
Inductive lty : syn_type → Type := …
  (* A maybe-moved leaf ([design_docs/maybe-moved.md]): [OfTy ty] if the drop flag named [φ]
     is [true], [Moved ty] otherwise; it holds half of the token of [φ] (the flag element
     [f ◁ᵇ{φ, true} _] holds the other half). Only at owned positions. *)
  | MaybeMoved {𝔄} (φ: dflag_id) (ty: type 𝔄) : lty 𝔄.
```

Static data (as `Moved`, unless stated otherwise):

| fixpoint | `MaybeMoved φ ty` |
|---|---|
| `lty_core` (ltype.v:379) | `MaybeMoved φ ty` (nothing is blocked) |
| `lty_pat` (:404) | `PatLeaf` |
| `lty_fold` (:536) | `ty` |
| `lty_rshape` (:564) | `RSIn` |
| `lty_ruleaf` (:603), `lty_leafb` (:583), `lty_ofty` (:587) | `None`, `false`, `false` |
| `lty_vin` (:829) | `True` |
| `lty_rfn` (lpath.v:130) | `λ x _ _, inl (PlaceIn x)`. This is the value if initialized, and the value it had when moved out otherwise, as for `Moved`. The refinement is uniform. |
| `lty_rok` (bown_obs.v:178) | `∃ x, r = inl (PlaceIn x)` |
| `lty_nrc` (lpath.v:530) | `0` |
| `lty_view` (:2367) | `False` (not in views) |
| `lty_uknode` (:5032) | `UNone` only (falls into `_ => False` elsewhere) |
| `lty_bknode` (:5078) | `UNone` only (not in opened contents; a lender cannot fold a token) |
| `lty_uok`/`lty_bok` | `True` (after the node condition) |
| `lty_wfg` (lty_wf.v:261) | `Sized 𝔄 ∧ wp_view s = false` |
| `lty_wknode` (lty_wf.v:71) | default case (`lty_uknode`) |
| `lty_forget` (lty_forget.v:30) | `True` (D7) |
| `lty_mfreeb`, `lty_omem_gen` (place_resolve.v:270, :343) | as `OfTy` (memory of its size; the moved branch gives plain bytes, which are cell-free memory) |
| `lty_simple`/fold rules | not simple, never folded (as `Moved`) |

### 3.3 Interpretation

```coq
  | MaybeMoved φ ty => λ k p r d g tid l,
      match k with
      | Owned m => ∃ b, dflag_tok φ (1/2) b ∗
          if b then (if v then gleaf_own c true (Owned m) ty else leaf_own c (Owned m) ty)
                      PatLeaf r d g tid l
          else moved_leaf iv ty r l
      | Uniq _ _ => False
      end
  (* in ltype_obown *)
  | MaybeMoved φ ty => λ m p r tπ d g tid l, ∃ b, dflag_tok φ (1/2) b ∗
      if b then bleaf ((if v then rleaf_bown c m ty else leaf_bown c m ty) PatLeaf) r tπ d g tid l
      else moved_bleaf iv ty r tπ l
```

Key law: the case `b` of a maybe-moved leaf *is* the `OfTy` or `Moved` case. Both are at
pattern `PatLeaf`, which is the pattern of both leaves.

```coq
Lemma ltype_obown_maybe_moved o c v iv {𝔄} φ (ty: type 𝔄) m r tπ d g tid l :
  ltype_obown o c v iv (MaybeMoved φ ty) m PatLeaf r tπ d g tid l ⊣⊢
  ∃ b, dflag_tok φ (1/2) b ∗
    ltype_obown o c v iv (if b then OfTy ty else Moved ty) m PatLeaf r tπ d g tid l.
(* and the same for ltype_own_ogcp in Owned mode *)
```

Consequences:
- Most induction cases for `MaybeMoved` are this law, a frame of the token, and the existing
  `OfTy` and `Moved` cases.
- **Refinement:** `PlaceIn x` in both branches. Intro and elim do not change the place's
  refinement.
- **Byte state, pins (E-2):** `bt_leaf fbs` in both branches.
  - Initialized: `fbs` are the bytes in memory.
  - Moved out: `fbs` is the witness of the value it had when moved out (`moved_wit`), and the
    memory is any bytes of its size.
  - So the recorded bytes are the value's bytes when initialized and the moved value's bytes
    otherwise. A conversion `OfTy`/`Moved` ⇄ `MaybeMoved` keeps `tπ`, so `hole_cond None` is
    trivial (`hole_cond_same_bytes`). `bown_obs` (byte observation: `pbrel` of the refinement's
    denotation) holds in both branches.
- **Validity flag (C):** the moved branch is `moved_leaf iv` and carries `moved_rd iv`. An
  intro from `Moved` at a position with `iv = true` has the fact, and an elim gives it back.
  `ltype_own_iv_false` holds by cases. `ltype_obown_peek` (place_sum_any.v:524) gets a case:
  either the `OfTy` peek or the `Moved` peek. So `sumany_discr`'s `lty_forget` disjunct covers
  maybe-moved payloads (niche layouts, §5.2).
- **Modes and positions:** `False` in `Uniq` mode and in views. Well-formedness keeps it out
  of unique borrows, views, opened contents and shared-blocked contents (`lty_uknode`,
  `lty_bknode`, `wp_view s = false`, `lty_shrinb`). This is the exclusion pattern of
  `SumAnyLty` (multi-variant-sum.md F7).
- **Fat positions:** sized only. At a fat position the init branch is the fat leaf
  (`gleaf_own c true`), so the conversion from `OfTy ty` at the root of a box is the identity
  on the leaf, and no `rleaf_owned_s_sized` rewriting is needed.

## 4. Rules

All rules are new. `K` is an owned path (`PctxOwnedPath K`) and `𝔅` is sized.

### 4.1 Creating and abandoning a flag

```coq
(* A bool local becomes a flag with a new name, at the same refinement. *)
Lemma typed_body_dflag_new {𝔄l ℭ} E L I (C: cctx ℭ) f (T: tctx 𝔄l) e tr :
  (∀ φ, ⊢ typed_body E L I C (f ◁ᵇ{φ, false} None +:: T) e tr) →
  ⊢ typed_body E L I C (f ◁ₗown{1} OfTy bool_ty +:: T) e tr.

(* A flag is a bool local again (its token is dropped); e.g. to free it. *)
Lemma tctx_dflag_abandon E L f φ lk o :
  tctx_incl E L +[f ◁ᵇ{φ, lk} o] +[f ◁ₗown{1} OfTy bool_ty] (λ post '-[x], post -[x]).

(* Weakening: forget the known value; give up the whole token for half of it. *)
Lemma tctx_dflag_weaken E L f φ lk lk' o o' :
  (lk = false ∨ lk' = true) → (o' = None ∨ o' = o) →
  tctx_incl E L +[f ◁ᵇ{φ, lk} o] +[f ◁ᵇ{φ, lk'} o'] (λ post '-[x], post -[x]).

(* A known value, at the refinement level. *)
Lemma tctx_dflag_known E L f φ lk b :
  tctx_incl E L +[f ◁ᵇ{φ, lk} Some b] +[f ◁ᵇ{φ, lk} Some b]
    (λ post '-[x], dflag_val x = b → post -[x]).
```

### 4.2 Reading and setting the flag

```coq
Lemma type_dflag_read_instr E L I f φ lk o :
  typed_instr E L I +[f ◁ᵇ{φ, lk} o] (!ᶜ{ty_mty bool_ty} (pctx_vexpr (POwn 1 PHole) f))
    (λ v, +[v ◁ᵥ bool_ty; f ◁ᵇ{φ, lk} o]) (λ post '-[x], post -[dflag_val x; x]).

(* Setting the flag: only an unlinked flag (the whole token), to a constant. *)
Lemma type_dflag_write_instr E L I f φ o (b: bool) :
  typed_instr E L I +[f ◁ᵇ{φ, false} o]
    (pctx_vexpr (POwn 1 PHole) f <-{ty_mty bool_ty} (bool_val b))
    (λ _, +[f ◁ᵇ{φ} b]) (λ post '-[x], post -[dflag_set x b]).
```

- `dflag_set x b` is the refinement after the write of `type_write_place_nocell_instr` at
  `K = PHole`: the box bytes updated by `pctx_bset`, and the pointee `b`.
- A linked flag cannot be set: it holds half of the token. To set it, first eliminate its
  `MaybeMoved` (§4.4).

### 4.3 Branching on the flag

```coq
Lemma type_if_dflag {𝔄l ℭ} E L I (C: cctx ℭ) f φ lk o (T: tctx 𝔄l) e1 e2 tr1 tr2 :
  ⊢ typed_body E L I C (f ◁ᵇ{φ, lk} Some true +:: T) e1 tr1 -∗
    typed_body E L I C (f ◁ᵇ{φ, lk} Some false +:: T) e2 tr2 -∗
    typed_body E L I C (f ◁ᵇ{φ, lk} o +:: T)
      (if: !ᶜ{ty_mty bool_ty} (pctx_vexpr (POwn 1 PHole) f) then e1 else e2)
      (λ post '(x -:: xl), if dflag_val x then tr1 post (x -:: xl) else tr2 post (x -:: xl)).
```

The proof reads the flag's memory (`wp_read_place` at the leaf `OfTy bool_ty`, whose decoded
value is `dflag_val x`), then does `destruct (dflag_val x); wp_if`, as `type_if_val`. The
branch only refines the flag element. The places follow by the elimination step (§4.4).
This keeps the branching rule independent of where the `MaybeMoved` leaf is.

### 4.4 Introduction and elimination (ghost steps, at any owned path)

```coq
(* Introduction: a known flag and the matching place give a maybe-moved leaf; the flag is
   linked (half of its token goes into the leaf). *)
Lemma tctx_maybe_moved_intro {𝔅 𝔄} `{!Sized 𝔅} E L f φ (b: bool) p n
    (K: pctx 𝔅 𝔄) `{!PctxOwnedPath K} (ty: type 𝔅) :
  lty_wf_to (pctx_pos (POwn n K)) (if b then OfTy ty else Moved ty) (MaybeMoved φ ty) →
  tctx_incl E L
    +[f ◁ᵇ{φ} b; p ◁ₗown{n} pctx_plug K (if b then OfTy ty else Moved ty)]
    +[f ◁ᵇ{φ, true} Some b; p ◁ₗown{n} pctx_plug K (MaybeMoved φ ty)]
    (λ post '-[a; x], post -[a; x]).

(* Elimination: a linked flag of known value turns the maybe-moved leaf back into the
   place of that value; the flag gets its whole token back. *)
Lemma tctx_maybe_moved_elim {𝔅 𝔄} `{!Sized 𝔅} E L f φ (b: bool) p n
    (K: pctx 𝔅 𝔄) `{!PctxOwnedPath K} (ty: type 𝔅) :
  lty_wf_to (pctx_pos (POwn n K)) (MaybeMoved φ ty) (if b then OfTy ty else Moved ty) →
  tctx_incl E L
    +[f ◁ᵇ{φ, true} Some b; p ◁ₗown{n} pctx_plug K (MaybeMoved φ ty)]
    +[f ◁ᵇ{φ} b; p ◁ₗown{n} pctx_plug K (if b then OfTy ty else Moved ty)]
    (λ post '-[a; x], post -[a; x]).
```

These are corollaries of one new hole-change lemma that takes and gives a resource:

```coq
Definition hole_bconv_res (v: bool) (m: nat) {𝔅} (R R': iProp Σ) (lt lt': lty 𝔅) : Prop :=
  ∀ iv y ζm q tπ d g tid l,
    R -∗ ltype_obown false false v iv lt m (lty_pat lt) (lty_rfn lt y ζm q) tπ d g tid l ={⊤}=∗
    R' ∗ ltype_obown false false v iv lt' m (lty_pat lt') (lty_rfn lt' y ζm q) tπ d g tid l.
(* tctx_oplace_change_bhole_res: as tctx_oplace_change_bhole (place_own.v:293), same tπ, with
   R taken from and R' given to the semantic element of the flag (stated directly with the
   two elements, as above). *)
```

- Intro: `R = dflag_tok φ ½ b`. The flag splits its whole token, and the conversion is
  `ltype_obown_maybe_moved` from right to left.
- Elim: `R' = dflag_tok φ ½ b'`. Agreement with the flag's half gives `b' = b`.
- `lty_size`, `lty_nrc`, `lty_fold` and the refinement are equal. The proof follows
  `tctx_oplace_change_bhole_rel` with the resource framed.

For the user's "combine `v ◁ᵇ true`/`false` with a place", the intro is the requested ghost
step. Its two instances `b = true` (`OfTy`) and `b = false` (`Moved`) are separate lemmas
`tctx_maybe_moved_intro_init`/`_moved`, for `tyapply`.

### 4.5 The combined branching rule (corollary)

```coq
Lemma type_if_maybe_moved {𝔅 𝔄 𝔄l ℭ} `{!Sized 𝔅} E L I (C: cctx ℭ) f φ p n
    (K: pctx 𝔅 𝔄) `{!PctxOwnedPath K} (ty: type 𝔅) (T: tctx 𝔄l) e1 e2 tr1 tr2 :
  (wf_to premises of §4.4 at b = true and b = false) →
  ⊢ typed_body E L I C (f ◁ᵇ{φ} true +:: p ◁ₗown{n} pctx_plug K (OfTy ty) +:: T) e1 tr1 -∗
    typed_body E L I C (f ◁ᵇ{φ} false +:: p ◁ₗown{n} pctx_plug K (Moved ty) +:: T) e2 tr2 -∗
    typed_body E L I C (f ◁ᵇ{φ, true} None +:: p ◁ₗown{n} pctx_plug K (MaybeMoved φ ty) +:: T)
      (if: !ᶜ{ty_mty bool_ty} (pctx_vexpr (POwn 1 PHole) f) then e1 else e2)
      (λ post '(a -:: x -:: xl), if dflag_val a then tr1 post (a -:: x -:: xl)
                                  else tr2 post (a -:: x -:: xl)).
```

It is `type_if_dflag` followed by `tctx_maybe_moved_elim` in each branch. This is "the
branching judgment goes the other way".

### 4.6 Other operations on a maybe-moved leaf

- **Resolution** (`lty_resolve`, `lty_sresolve`, place_resolve.v:640): the criterion is `True`.
  The flag is not in the place's refinement. A precise resolution branches first. The memory
  is that of the leaf in either branch. The half token is dropped.
- **Forget** (`type_forget_place_instr`, place_forget.v:69): `lty_forget (MaybeMoved _ _) =
  True`.
  - The post is `Moved ty`. The value, if initialized, is leaked, as for a forgotten `OfTy`.
  - The flag's other half is lost, so the flag stays linked. It can still be branched on,
    abandoned and freed. It cannot be set again (abandon it and create a new one).
  - A two-element variant `tctx_maybe_moved_forget` (`f ◁ᵇ{φ, true} o` and `MaybeMoved φ ty`
    give `f ◁ᵇ{φ, false} o` and `Moved ty`) returns the token. It is not essential.
- **Write over it** (`pctx_wty_keep`, place_write.v:66, premise `lty_forget`): allowed. The
  old contents are leaked (`lty_wres` criterion `True`), and the flag stays linked. rustc's
  drop-and-replace is a conditional drop (§4.8) and a write.
- **Move, read, borrow, case:** no rules. They need a branch first. `pctx_rleaf` and
  `PctxMovable` are about `OfTy` leaves only.
- **Enum discriminant:** `sumany_discr` (place_sum_any.v:686) holds through the `lty_forget`
  disjunct, by the peek case (§3.3).
- **Unblocking, two-phase and droppable borrows:** none apply. A maybe-moved leaf is never
  blocked, and `DropBlocked` is a different leaf.

### 4.7 Joins

Two paths join when their contexts are equal. The flag must have the same name on both paths,
so the flag is created before the branch, as rustc creates its flags at function entry.

- Path "moved": `f ◁ᵇ{φ} false`, `p ◁ₗown{n} pctx_plug K (Moved ty)`.
- Path "kept": `f ◁ᵇ{φ} true`, `p ◁ₗown{n} pctx_plug K (OfTy ty)`.

Both apply `tctx_maybe_moved_intro` and then `tctx_dflag_weaken` (`Some b` to `None`). The
joined context is `f ◁ᵇ{φ, true} None`, `p ◁ₗown{n} pctx_plug K (MaybeMoved φ ty)`. The
continuation receives the flag's refinement, which is `false` or `true` depending on the path,
so the VC keeps the correlation.

A path on which the place does not exist, such as another variant of an enum joined by
`tctx_oplace_sum_sumany`, weakens its flag to `f ◁ᵇ{φ, true} None` by dropping a half.

### 4.8 The `Conditional` node of the drop elaboration

```coq
Inductive edt : syn_type → Type := …
| ECond {𝔄} (f: path) (t: edt 𝔄) : edt 𝔄.   (* rustc DropStyle::Conditional *)

edt_unwinds (ECond _ t) = edt_unwinds t.

(* edrop: test the flag; if set, drop the (initialized) leaf along t; otherwise continue. *)
| ECond f t' =>
    if: !ᶜ{ty_mty bool_ty} (pctx_vexpr (POwn 1 PHole) f) then edrop t' r kn ku else ejump kn
```

The flags are a uniform parameter of `edt_ok`, so the old statements keep their text:

```coq
Inductive edt_okf (E: elctx) (L: llctx) (Fs: list (path * dflag_id))
    : ∀ {𝔄}, edt 𝔄 → lty 𝔄 → Prop :=
| (every existing constructor, with Fs threaded)
| edt_ok_cond {𝔄} `{!Sized 𝔄} f φ (t: edt 𝔄) (ty: type 𝔄) :
    (f, φ) ∈ Fs → edt_okf E L Fs t (OfTy ty) → edt_okf E L Fs (ECond f t) (MaybeMoved φ ty)
with edt_oksf … .
Notation edt_ok E L := (edt_okf E L []).

(* The linked flags of Fs, unknown. *)
Fixpoint dflags (Fs: list (path * dflag_id)) : tctx (replicate (length Fs) dflagₛ) :=
  match Fs with [] => +[] | (f, φ) :: Fs' => f ◁ᵇ{φ, true} None +:: dflags Fs' end.
```

`edrop_stmt E L Fs t lt` is as today, with the context
`p ◁ₗown{n} pctx_plug K lt +:: dflags Fs h++ T`. Both continuations get
`p ◁ₗown{n} pctx_plug K (Moved (lty_fold lt)) +:: dflags Fs h++ T`: the flags are unchanged.

```coq
Lemma edrop_cond_stmt E L Fs {𝔄} `{!Sized 𝔄} f φ (t: edt 𝔄) (ty: type 𝔄) :
  (f, φ) ∈ Fs → edt_okf E L Fs t (OfTy ty) → edrop_stmt E L Fs t (OfTy ty) →
  edrop_stmt E L Fs (ECond f t) (MaybeMoved φ ty).
```

The proof:
1. Extract the flag `f` from `dflags Fs` (a permutation `tctx_incl`).
2. Apply `type_if_maybe_moved`, which gives two branches.
   - Flag set: `f ◁ᵇ{φ} true` and `OfTy ty`. Weaken the flag back to `f ◁ᵇ{φ, true} None`
     (drop half), put it back in place, and apply the IH for `t`. The post is `Moved ty` on
     both continuations.
   - Flag not set: `f ◁ᵇ{φ} false` and `Moved ty`. Weaken the flag the same way and put it back,
     then jump `kn`.

So the post context is uniform. This is also why the flags are left linked and unknown in the
post: after an `EOpenEnum`, the flags of the variants not taken are still linked, so a post with
known flags would differ by variant (D8). The closedness of `f` comes from
`typed_body_path_closed` (elaborated_drop.v:989) on the flag element, or from a premise
`Closed [] f` of `edt_ok_cond`.

```coq
Lemma type_elaborated_drop_flags {𝔄 𝔄l ℭ} `{!Sized 𝔄} E L Il ϝ' (C: cctx ℭ) p n Fs
    (lt: lty 𝔄) (t: edt 𝔄) (T: tctx 𝔄l) (kn ku: val) trn tru :
  let I := InvCtx Il ϝ' AtomicClosed in
  let T' := λ _: vec val 0, p ◁ₗown{n} Moved (lty_fold lt) +:: dflags Fs h++ T in
  Forall (lctx_lft_alive E L) L.*1.*1 → lctx_ictx_alive E L I → edt_okf E L Fs t lt →
  kn ◁cont{L, I, T'} trn ∈ C → (edt_unwinds t → ku ◁cont{L, I, T'} tru ∈ C) →
  ⊢ typed_body E L I C (p ◁ₗown{n} lt +:: dflags Fs h++ T) (elaborated_drop t p kn ku)
      (λ post '(_ -:: xl), λ mask π, ∀ y,
         trn post (y -:: xl) mask π ∧ (edt_unwinds t → tru post (y -:: xl) mask π))%type.
```

`type_elaborated_drop` is the instance `Fs = []`. `dflags [] h++ T` reduces to `T`, so its
statement text is unchanged.

A `Conditional` subtree `t` is for the initialized leaf `OfTy ty`: `EStatic` (a drop glue, as
rustc's `complete_drop`), `EOpenEnum` of a leaf enum, or `EDead`. rustc's `Open` style with
flags of sub-paths is `EOpenStruct`/`EOpenEnum` with `ECond` children.

## 5. Examples (new `examples/maybe_moved.v`)

### 5.1 A conditional move, flag-based drop at scope end

```rust
fn ex1(c: bool) { let x = Box::new(1); if c { drop(x) } }   // scope end: if flag { drop(x) }
```

Locals: `vc ◁ᵥ bool_ty`, `vx ◁ₗown{n} OfTy boxt` (just initialized), and
`vf ◁ₗown{1} OfTy bool_ty`.

```coq
Definition cond_drop (vc vx vf kn ku: val) : expr := (
  letcont: "k" [] := elaborated_drop (ECond vf (EStatic true (drop_box_forget_fn i32t))) vx kn ku in
  vf <-{ty_mty bool_ty} (bool_val true);;                          (* x initialized *)
  if: vc then
    vf <-{ty_mty bool_ty} (bool_val false);;                       (* the move clears the flag *)
    let: "y" := !ᵐ{ty_mty boxt} (pctx_vexpr (POwn n PHole) vx) in  (* move x *)
    (drop "y");; jump: "k" []
  else jump: "k" [])%E.
```

Typing:
1. `typed_body_dflag_new` gives `φ`. Then `"k"` is typed with
   `+[vx ◁ₗown{n} MaybeMoved φ boxt; vf ◁ᵇ{φ, true} None]`.
2. The write gives `vf ◁ᵇ{φ} true`, then `type_if_val` on `vc`.
3. Then-arm: the write gives `vf ◁ᵇ{φ} false`, and `type_move_place_instr` gives
   `vx ◁ₗown{n} Moved boxt`. Then `tctx_maybe_moved_intro` (moved) and `tctx_dflag_weaken`.
4. Else-arm: `tctx_maybe_moved_intro` (init) and `tctx_dflag_weaken`.
5. `"k"`: `type_elaborated_drop_flags` with `Fs = [(vf, φ)]`. The post is
   `vx ◁ₗown{n} Moved boxt` and `vf ◁ᵇ{φ, true} None`. Then `tctx_dflag_abandon` and the
   frees (in `kn`).

The VC: `"k"` receives `(x, xf)` with `dflag_val xf = negb c` from the jumps.

### 5.2 The same variant in different states (SumAnyLty D12)

```rust
// e: Either<(Box<i32>, i32), i32>, tagged layout
match e { Left(p) => { if c { drop(p.0) } }, Right(_) => {} }   // scope end: drop(e)
```

The flag `vf` (named `φ`) is set before the match: `vf ◁ᵇ{φ} true`. The case on `e` is
`type_case_oplace` at `OfTy`, unfolding to `SumLty`.

- **Left, moved:** `SumLty EL tyl 0 (StructLty TL +[Moved boxt; OfTy i32t])` and `vf ◁ᵇ{φ} false`.
- **Left, kept:** `SumLty EL tyl 0 (StructLty TL +[OfTy boxt; OfTy i32t])` and `vf ◁ᵇ{φ} true`.
- Intro at `K = PSum … (GPField … PHole …)`, at `iv = true` (the payload of an enum; the
  moved bytes are valid at the reads, moved-flag.md §5). Both inner paths become
  `SumLty EL tyl 0 (StructLty TL +[MaybeMoved φ boxt; OfTy i32t])` with `vf ◁ᵇ{φ, true} None`.
  This is the inner join.
- **Right:** `SumLty EL tyl 1 (OfTy i32t)`, and the flag is weakened to `vf ◁ᵇ{φ, true} None`
  (half dropped).
- **Outer join** (`tctx_oplace_sum_sumany`):
  `SumAnyLty EL +[StructLty TL +[MaybeMoved φ boxt; OfTy i32t]; OfTy i32t]`. The `Right` path
  supplies the other component as a static place type, as in examples/sum_any.v.
- **Drop:**
  `EOpenEnum +[EOpenStruct +[ECond vf (EStatic true (drop_box_forget_fn i32t)); EDead]; EDead]`.
  - `edt_ok_enum_any` holds: `sumany_discr` by `discr_rest_tagged`. A niche layout
    (`Option<(Box<i32>, i32)>` at `null_niche_layout`) works too, through `lty_forget` and the
    peek case for `MaybeMoved`.
  - The `Left` component is `edt_ok_struct` with `edt_ok_cond` and `edt_ok_dead`.

Soundness of the half token across the join: on the `Right` path, the `Left` component owns
nothing (`sum_any_node`), and its half was dropped. A case on `e` that reaches `Left` at run
time means that the path taken was a `Left` path, whose payload holds the half.

## 6. Staged plan (one branch `maybe-moved`, one merge into memory-model at the end)

| stage | content | files | estimate |
|---|---|---|---|
| S1 | flag token, `dflag_own`, notations; §4.1-4.3 (new, abandon, weaken, known, read, write, `type_if_dflag`) | new drop_flag.v (on place_read.v, place_write.v, value_ctx.v) | +400-700 lines, 1.5-2.5 days |
| S2 | the `MaybeMoved` constructor: interpretations, `ltype_obown_maybe_moved`, every fixpoint (~25) and `lty_ind'` case (~75), wf exclusions (`lty_uknode`/`lty_bknode`/`lty_wfg`), `bown_obs`, `iv` laws, `lty_forget` and the peek case, resolution and `lty_omem`, `lty_wres` | ltype.v, lpath.v, lty_wf.v, bown_obs.v, lty_forget.v, place_resolve.v, place_res_ops.v, place_sum_any.v, pctx_tree.v, place_fat.v, place_share.v, place_res_view.v, place_proj_rules.v, place_two_phase.v (following `DropBlocked`) | +1,000-1,700 lines, 4-6 days |
| S3 | `hole_bconv_res`, `tctx_oplace_change_bhole_res` (and the fat variant if needed), intro/elim (§4.4), `type_if_maybe_moved` (§4.5), optional `tctx_maybe_moved_forget` | place_own.v, new maybe_moved.v | +400-700 lines, 1.5-2.5 days |
| S4 | `ECond`, `edt_okf` with `Fs` (constructors threaded), `edrop`, `edrop_closed`, `edrop_stmt` with `dflags Fs`, every stmt lemma re-threaded, `edrop_cond_stmt`, `type_elaborated_drop_flags`, `type_elaborated_drop` as its instance | elaborated_drop.v, examples/elaborated_drop.v, examples/sum_any.v, examples/niche_moved.v (only if `edt_ok` unfolding needs it) | +400-700 lines, 2-3 days |
| S5 | examples §5.1-5.2 (new examples/maybe_moved.v); manifest entries and `!assumptions` lines; `make interface`, `make interface-axioms`; full `make clean && make -j16` | examples/, tools/interface/manifest.txt | +400-700 lines, 1.5-2.5 days |

**Total: about +2,600-4,500 lines, 10.5-16.5 days.**

The main risk is in S2. Generic lemmas that relate two different interpretations of the same
place need a case `∃ b, tok ∗ …` that frames the token through a conversion between `OfTy`
and `Moved`. Most cases follow from the unfolding law. The exceptions are lemmas that move a
place from `Owned` to `Uniq` (whole reborrows), which must be made vacuous through
`lty_uok`, as for `SumAnyLty`.

## 7. Public statements

- **New constructors:**
  - `MaybeMoved` in `lty`: every fixpoint gets a case, and existing cases are unchanged.
    `lty_forget` gains a `True` case.
  - `ECond` in `edt`: `edrop` and `edt_unwinds` gain a case.
- **`edt_ok` changes shape** (D9, needs approval). It becomes `edt_okf E L Fs` with a uniform
  parameter `Fs`, and `edt_ok E L := edt_okf E L []`. The constructors gain `Fs`, and there is
  a new constructor `edt_ok_cond`.
  - The text of `type_elaborated_drop` and the `edt_ok` premises in the examples are
    unchanged.
  - `edrop_stmt` (not printed) gains `Fs` and `dflags Fs`.
- **No existing typing rule gets a stronger premise.** `pctx_wty`, `sumany_discr`,
  `edt_ok_enum_any`, `tctx_oplace_sum_sumany`, the forget rule and the hole-change lemmas keep
  their statements. `hole_bconv` is unchanged, and a new `hole_bconv_res` is added next to it.
- **Interpretations** gain a case. There is no new argument.
- **Manifest:**
  - New `print`/`check` entries: `MaybeMoved`, `dflag_own` and the notations,
    `typed_body_dflag_new`, `type_dflag_read_instr`/`_write_instr`, `type_if_dflag`,
    `tctx_maybe_moved_intro`/`_elim`, `type_if_maybe_moved`, `ECond`, `edt_okf`,
    `type_elaborated_drop_flags`.
  - The fold/unfold-like intro and elim go in the places section (§12).
  - The prose on `lty` and on `edt` gains `MaybeMoved` and `ECond`.
  - multi-variant-sum.md D12 is no longer out of scope.

## 8. Open decisions

**D1 Identity of the flag.**
- (a) A ghost name `φ` in `MaybeMoved φ ty`, bound by `typed_body_dflag_new`, with the path in
  the flag element and in `ECond f`.
- (b) The absorbed flag (R1): imprecise branches.
- (c) Location-keyed global map (R3): heap meta tokens needed.

**Recommend (a).**

**D2 Flag element.**
- (a) A semantic element over the bool local, with the local's refinement `oplaceₛ boolₛ`:
  identity conversions to and from `f ◁ₗown{1} OfTy bool_ty`.
- (b) Refinement `boolₛ`: simpler transformers, lossy conversions.
- (c) A second `lty` leaf for the flag local: a second constructor's cost.

**Recommend (a).**

**D3 Links per flag.**
- (a) One `MaybeMoved` per flag (half/half), as rustc's one flag per move path.
- (b) Fractions, so that several places share a flag. This needs counting the links to
  recover the whole token, as a fraction or count in the flag element.

**Recommend (a).**

**D4 Branching.**
- (a) A flag-only `type_if_dflag` plus the ghost elimination, and the combined
  `type_if_maybe_moved` as a corollary.
- (b) Only a combined rule.

**Recommend (a).**

**D5 Creating a flag.**
- (a) A ghost binder from a bool local (`typed_body_dflag_new`, unknown value), then writes.
- (b) A binder rule at the first write.

**Recommend (a).**

**D6 Resolution criterion of a `MaybeMoved`.**
- (a) `True`, with branching first for precision.
- (b) A two-element resolution with the flag: criterion `if dflag_val a then Φ x else True`.

**Recommend (a) now, (b) later if wanted.**

**D7 `lty_forget (MaybeMoved _ _)`.**
- (a) `True`: forget, overwrite and the niche `sumany_discr` disjunct work; the linked half is
  lost.
- (b) `False`: no leaked links, but no overwrite, no forget, and no niche discriminant through
  maybe-moved payloads.

**Recommend (a).**

**D8 `ECond` program and post.**
- (a) Test only, no reset; the flags stay linked and unknown in the post (uniform across the
  branches of `EOpenEnum`).
- (b) Reset `f <- false` in the drop branch, as rustc's dataflow does after a drop. This needs
  whole flags in the post, which differ by variant below `EOpenEnum`.

**Recommend (a).**

**D9 `edt_ok` with flags.**
- (a) A uniform parameter `Fs` with `edt_ok := edt_okf []`: the printed inductive changes
  shape, and `type_elaborated_drop`'s text stays.
- (b) A separate inductive duplicating the constructors.

**Recommend (a). Needs approval.**

**D10 Positions.**
- (a) Owned positions only: not in `Uniq` mode, views, opened or shared-blocked contents (as
  `SumAnyLty`).
- (b) Also opened contents below unique borrows.

**Recommend (a).** (b) needs the lenders' fold to carry tokens.

**D11 Ghost RA.**
- (a) Reuse `dfrac_agreeR (leibnizO nat)` (type.v:26, `Nat.b2n`).
- (b) A new `ghost_varG Σ bool` in typeG and soundness.v.

**Recommend (a).**

**D12 Notation.**
- `f ◁ᵇ{φ} b` for the user's `v ◁ᵇ b`: unlinked and known.
- `f ◁ᵇ{φ, lk} o` in general.
- Alternatives: a separate symbol for linked flags (e.g. `f ◁ᵇ½{φ} o`).

**Recommend as stated.**

## 9. Soundness and provability flags

- **F1 Agreement.**
  - The intro needs the whole token, and the elim needs both halves. So at most one live
    `MaybeMoved φ _` exists per name.
  - Its branch agrees with the flag's memory, because `dflag_val x` is the decoded byte of the
    bool leaf.
  - Weakening (dropping a half) can only make a leaf impossible to eliminate. It cannot create
    a disagreement.
- **F2 Half tokens in components that are not live.** A `SumAnyLty` component of a variant
  that is not live owns nothing, and the joining path dropped its half (§5.2). This is sound
  for the same reason as the static components of the join rule.
- **F3 A token in a leaf.** Leaf interpretations now own a ghost resource.
  - Lemmas that duplicate interpretations, make them persistent, or rebuild an interpretation
    from bytes alone must not reach `MaybeMoved`. Views, sharing and `Uniq` mode are excluded
    by well-formedness.
  - `ltype_obown_peek` gives the place back, token included.
  - Check every lemma that builds a place "from memory", such as unblocking and the
    `lty_omem` inverse directions.
- **F4 Owned-to-`Uniq` lemmas** (as multi-variant-sum.md F7): whole reborrows of a place
  containing `MaybeMoved` must be vacuous by `lty_uok`.
- **F5 Resolution and forget leak.** The value of an initialized maybe-moved leaf is leaked by
  forget, overwrite and resolution (criterion `True`), as for `OfTy` today.
- **F6 Precision.** Joins and branches are precise (the flag's refinement). Resolution and
  `edrop_stmt` (which already ignores dropped values) are not.
- **F7 Validity flag.** The moved branch carries `moved_rd iv`. Intros at `iv = true` come
  only from `Moved` at the same position, which has the fact. There is no relocation of a
  leaf between positions (as moved-flag.md §4.4).
- **F8 Unwinding.** `ECond` touches no flag, so the cleanup paths see the same flags.
- **F9 Ghost names in `lty`.** `lty` is already Σ-dependent (types), and there are no
  `EqDecision (lty _)` instances. Patterns (`lty_pat`) stay Σ-independent (`PatLeaf`).
- **F10 Flag closedness and continuations.** A flag must be created before the branches it
  joins, because continuation contexts mention `φ`. Function boundaries never carry flags:
  they are locals.

## 10. Implementation notes and deviations (branch `maybe-moved`)

Implemented as approved (D1-D12), with these deviations:

1. **The token** `dflag_tok` is defined in `ltype.v` (the interpretation of `MaybeMoved` uses it);
   `drop_flag.v` has the flag element and its rules. Its fraction argument is in `Qp` scope.
2. **The interpretation** of `MaybeMoved φ ty` is at the pattern of the position (as `OfTy ty`),
   not only `PatLeaf`, so that the laws `ltype_own_maybe_moved`/`ltype_obown_maybe_moved` hold at
   every pattern. `lty_fatb (MaybeMoved _ _) = true` (the initialized case depends on the flag of a
   fat position). `lty_mfreeb` and `lty_omem_gen` are those of `OfTy` (§3.2 said "as `OfTy`").
3. **Induction** (`lty_ind'`): the case of `MaybeMoved φ ty` has the hypotheses of `OfTy ty` and
   `Moved ty` (not structural subterms, but direct applications of the other cases), so most cases
   are the unfolding law and the two other cases (tactics `mm_case`, `mm_ihcase`).
4. **The read of the flag** is written `!ᶜ{syn_mty boolₛ} (pctx_vexpr (POwn 1 PHole) f)` (the
   design had `ty_mty bool_ty`), so that `edrop` (Σ-independent) can contain it; in `edrop` it is
   the same expression unfolded, `pe_addr (PEDeref (syn_kind boolₛ) (PELocal f))`. The constant
   written is `MLitV (VBool b)`.
5. **The branch** is also available at the level of weakest preconditions (`wp_if_dflag`), used
   by `type_if_dflag` and by the conditional drop.
6. **`hole_bconv_res`** keeps the value relation `f` of `hole_bconv`; the hole change with
   resources is the iProp-level `oplace_change_bhole_res` (`tctx_oplace_change_bhole_rel` is now
   its instance with `True`), and the intro/elim are stated as in §4.4.
7. **Weaker premises**: `tctx_maybe_moved_elim` and `type_if_maybe_moved` have no
   well-formedness premise (`lty_wf_to_maybe_moved_elim`: a maybe-moved leaf is only at positions
   where both leaves are well-formed); none of the intro/elim rules needs `Sized` (the
   well-formedness of `MaybeMoved` gives it). The iProp-level `oplace_maybe_moved_elim` is the
   elimination of one element pair (used by the conditional drop).
8. **`ECond (f: val) t`**: the flag is a value (a local), so the drop program is closed without a
   premise. `dflags Fs` has `Fs: list (val * dflag_id)`.
9. **`edrop_stmt`** keeps a generic frame `T` with a semantic premise `dflags_in Fs T` (each flag
   of `Fs` can be taken out of the frame and put back at the same value) instead of the frame
   `dflags Fs h++ T`: the existing statement proofs only pass the premise on, and the conditional
   drop takes the flag out at the level of the weakest precondition.
   `type_elaborated_drop_flags` has the context `p ◁ₗown{n} lt +:: dflags Fs h++ T` as designed;
   `type_elaborated_drop` is its instance at `Fs = []` (statement unchanged).
10. **`tctx_maybe_moved_forget`** (optional in §4.6) is not implemented.
11. **Examples** (`examples/maybe_moved.v`): the continuations after the drop abandon the flag
    (`tctx_dflag_abandon`), so that the contexts of the function's continuations do not mention
    `φ`; the moved-out box of example 1 is forgotten at the jump instead of dropped. The niche
    variant of example 2 is not done: `null_niche_layout` is the layout of `Option<Box<_>>` only
    (a payload struct needs a new niche layout); the niche read through a maybe-moved payload is
    covered by the peek case (`ltype_obown_peek`).

