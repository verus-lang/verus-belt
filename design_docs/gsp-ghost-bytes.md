# Value-dependent lends of `gsp` from unique borrows: ghost values on the bytes layer (option (ii))

Status: design only (branch `gsp-ii-design`, off `memory-model` at `4bf998c`). No `.v` file is
changed and nothing was built. Line numbers refer to that commit. Paths are relative to
`src/lambda_verus/`. Claims marked *(expected)* were not checked against a proof.

This document follows `sp-guarded-mutable-borrows.md` §17 ("value-dependent `upd` (open)")
and §18. It designs option (ii) of §17 concretely, resolves its open points, and compares it
once more with option (iv).

Contents:
0. Summary and verdict
1. The problem, restated against the code
2. What (ii) has to deliver: three requirements
3. The open points, one by one
4. The design of (ii-r): definitions
5. Uniq bodies, controllers, byte trees, equalizers: what changes
6. The lend lemma and the typing rules
7. The arena example with the written value
8. Option (iv), concretely
9. Comparison and decisions
10. Effort, risk and staged plan
11. Claims checked against the code

---

## 0. Summary and verdict

- **The lender does not need a bytes-layer equalizer.** The original sketch of (ii) (§17)
  asks the bytes relation to pin the value (`pbrel` injective) and the blocked leaves to give
  their equalizer at `lazyB`. Neither is needed. GMB already shows the pattern
  (`gmb_uniq.v:117–122`, `:151–169`). The settle law, at the bytes mask, learns only the
  *value* and the stored component. The ghost update of the borrower's final body, which holds
  the joint equalizer, goes to the lender in the residue `R`. The lender runs it in its own
  lazy update at `lazyE`, after it has taken the claim. So open point (4) (reborrows) goes
  away. The joint equalizer stays in the ghost layer, as `place_rfn_brel` requires
  (`uniq_util.v:564–578`).
- **The value is visible at `lazyB` through the fancy value.** Every unblocking already returns
  the fancy value `fv` of the final leaf at `lazyB`, at every nesting:
  - `leaf_contents_unblock` (`uniq_util.v:776`);
  - `rblocked_owned` (`:680`);
  - `blocked_owned_b` (`:635`);
  - `uniq_lender_unblock` (`:1579`).

  In each case the ghost part is at the same `fv` (`ofty_gho_b`, `:617`). So a component type
  whose fancy value is an **injective encoding of its value** makes `v'` known to the settle law
  without changing any of these predicates. The home of the encoding is a new fancy-value
  constructor `FVGhost`, not the byte list. This resolves open point (1): lengths stay 0.
- **New finding: the stored component cannot be lazy.** §17 proposed to store
  `g' k v := guarded_upd lazyE @[static] (tyC.(gt_gho) v tid)`. That breaks the guards of
  components:
  - `typed_gsp_guard` (`gsp_typing.v:473–500`) builds `&shr{κ} (tracked_ty tyC)` from
    `gsp_reg … &&> ▷ g k v` (`gsp_guard_reg`, `gsp_protocol.v:1126`) with `ghost_shr_intro`
    (`protocol.v:140`). That needs a guard of the *ownership* `gt_gho`, not of an update.
  - Persistent guards, made before a lend, are opened again after it settles. They cannot run
    an update, and nothing refutes them (§2.2).

  Since the settle law must run at a mask that excludes the lock namespace, and the ghost part
  of the final body is under `guarded_upd lazyE`, **the component's ghost ownership can be
  produced at `lazyB` only if it is trivial**.
- **Verdict on (ii).** As stated in §17 (lazy store, bytes-layer equalizer, any `tyC`), (ii) is
  **not feasible**. A restricted form, **(ii-r)**, is feasible. Its limits:
  - **pure ghost components**: values with no ownership, of an encodable carrier (ints,
    booleans, tuples, sums, lists, … but not `Prop`, functions or masks), as a new type
    `vghost_ty ℭ`;
  - instances with settle mask `lazyB` and lock namespace `gmbN .@ "gsp"`.

  It gives value-dependent lends from `&uniq` lenders (`&'a mut Perm → &'a mut V`). `gsp_vty`
  has no claim case and is its own settled type (no second type, no `typed_gsp_settle`).
  - Cost: about +1,900 lines, 5–7 days.
  - Risk: medium. It is concentrated in a new `FValue` constructor and a new syntactic-type
    constructor, whose cases spread through `lang/fvalue.v`, `prophecy/syn_type.v`,
    `prophecy/pbrel.v`, `typing/gcont.v` and `typing/gmb_cells.v`.
  - It does **not** cover stores of resources (tokens, `points_to_ty`, …). Those keep the
    constant-`upd` lends of §17 (i).
- **Option (iv)** (lends from owned elements only, with a claim object that is unblocked at
  `Endlft`) covers **every** component type and every `upd`.
  - Cost: about +900 lines, 2–3 days, low risk, no change to core infrastructure.
  - It loses only `fn(&'a Arena, &'a mut Perm) -> &'a mut V`. A function can still lend for a
    local lifetime out of `&mut Perm`, by swapping the element out with `vsp_unit` (§8.4).
- **Recommendation:** do **(iv)** now. Do (ii-r) later, and only if returning `&'a mut V` out of
  `&'a mut Perm` over pure-ghost stores is needed. The two are independent and can coexist
  (§9, D0).

## 1. The problem, restated against the code

- **Today's lend.** `gsp_lend_uniq_gen` (`gsp_uniq.v:283–357`) works as follows.
  - Forward: it forces the lender's payload and settles the lender's ownership to `gsp_own`
    (`gsp_gho_settle_own`).
  - Way back, in the back-map at `↑NllftUsr ∪ ↑NllftUsr2`: it stores the final body of the new
    borrow (`QS = pat_ok ∗ leaf_contents …`) with a settle law.
  - The settle law (`:335–345`) unblocks the final leaf (`leaf_contents_unblock`, mask `lazyB`)
    and then **runs the ghost update** (`guarded_upd_run … @[static]`) to get `gt_gho c`. So
    `EB = lazyE` (`gsp_gho`, `:182–186`). The controller of the new variable `ζ` is dropped
    (`:324`, `"_"`).
  - The old body is rebuilt **unblocked at the constant value `(γ, pm')`**. Its ownership is the
    claim case of `gsp_ty` (`:346–352`).
- **Why `upd` must be constant.** The restored old body is unblocked in lazy updates at `lazyE`
  (`rblocked_owned`, `leaf_owned_lz`, …). For a value-dependent `upd`, its value is
  `(γ, upd v')`. To build it, the lender's update must take the claim. `gsp_claim_take`
  (`gsp_protocol.v:2183`) needs `↑NllftUsr ∪ ↑NllftUsr2 ∪ ↑NL ∪ EB`. With `EB = lazyE` and
  `NL ## EB` (`gsp_NL_facts`, `:2169`), this is more than `lazyE`.
- **GMB's arrangement** (`gmb_uniq.v:51–177`).
  - `EB = lazyB` (`gmb_bmask γ = lazyB`) and the lock is `gmbLN ⊆ gmbN ⊆ lazyE`, with
    `lazyB ## gmbN` (`gcont.v:71, 87`; `guarded_bor.v:58–60`).
  - The settle law forces bytes only (`:125–138`).
  - The residue `R` is the ghost update of the final leaf, `guarded_upd lazyE @[ty_lft ty]
    (∃ d' g', ⧖ ∗ ofty_gho 0 ty lrn fv' d' g' tid)` (`:119–122`).
  - The old body is **blocked at `κ`** with `lr_old = PlaceProph (fv y'.1) (λ π, fp ((π ζ).1)) _`
    (`:113`, `:142–145`). Its lazy update takes the claim (`:152–153`) and runs `R` (`:154`). It
    then composes the equalizer of `R` with the controller `Pc` of `ζ` (`uniq_ctrl_eqz_fst`,
    `:162`).
- **The masks** (`gcont.v`): `lazyE = ↑Nllft ∪ ↑prophN ∪ ↑uniqN ∪ ↑gmbN` (`:71`) and
  `lazyB = ↑Nllft ∪ ↑prophN ∪ ↑uniqN` (`:87`). The gsp library is already generic in
  `(EB, NL)`. `gsp_sto γ g EB NL` needs only `EB ## ↑NL` and `↑NL ## ↑Nllft`
  (`gsp_NL_facts`; §16 of the earlier document).

## 2. What (ii) has to deliver: three requirements

For the gsp lend to follow GMB (`EB = lazyB`, `NL ⊆ gmbN`), the settle law
`QS -∗ gsp_bdead κ ={EB}=∗ ∃ v', g k v' ∗ R v'` (`gsp_payload_n`, `gsp_protocol.v:742`) and
the lender must provide three things.

### 2.1 (V) The final value `v'` at `lazyB`

LND-write is applied at settlement (`gsp_settle_finish`, `:2095`). It needs `v'`, and the owner
may settle without the lender (L4), so `v'` must be known at `EB = lazyB`.
- An unblocked final leaf at `PlaceIn x`: the value is in the pinned state (the ghost variable
  of `uniq_gbody`, outside the lazy part, `uniq_util.v:882–887`).
- A blocked final leaf (the borrower was reborrowed and never unblocked), or a transformed
  `PlaceProph` leaf: the value exists only in the ghost layer (`ofty_gho_b`).

So a channel is needed (§3.1).

### 2.2 (C) The stored component `g k v'` at `lazyB`

The store must hold the component eagerly:
- `typed_gsp_guard` and every guard of a component need `g k v` itself (§0);
- a guard taken before a lend can be opened after the lend settled. Its holder's element
  `p'` with `vsp_guards p' {[k := v']}` is then legitimate (LND-excl only refutes it while the
  record exists, `gsp_laws.v`, `vsp_lends_excl`), and it can neither force an update nor be
  refuted.

A two-phase settlement, where the bytes settle at `lazyB` and the ghost part is deposited later
by whoever takes it at `lazyE`, does not help either. It needs an unlocked forcing at `lazyE`,
which re-enters the same claim. The lender's unblock, captured in the forced update (for
instance through an invariant set up before), finds the claim "being forced" and cannot build
its value. This is exactly the re-entrancy the lock excludes by mask (§9 of the earlier
document, "Re-entrancy").

**Hence the component must have trivial ownership.** Then `g k v' := True`, or
`gt_gho v' tid` with `⊢ gt_gho v' tid`.

### 2.3 (Q) The lender's equalizer at `lazyE`

The restored old body must give, in its lazy update at `lazyE`,
`ofty_gho_b 0 gty lr_old bπ fv [] d g tid`. This contains
`▷ ((λ π, ((γ, upd (π ζ).1), bπ π)) :== λ π, ((γ, upd v'), []))`.
- As in GMB, `R v'` carries the ghost update of the final leaf. The lender runs it after taking
  the claim, at `lazyE`, and gets `x'` with `ty_fval x' = Some fv'` and the joint equalizer of
  the final leaf (`place_rfn_brel`).
- Composed with `Pc` (`uniq_ctrl_eqz_fst`), it gives `(λ π, (π ζ).1) :== (λ _, x')`.
- With an injective fancy value, `x' = v'`.
- `upd` need not be injective: the right-hand side is constant, so `proph_eqz_combine1`
  (`prophecy.v:1724`) applies with a trivial dependency premise.

**No bytes-layer equalizer is needed.**

## 3. The open points, one by one

### 3.1 (1) Zero-size invariants and the home of the value

Options:
- (a) **Bytes in the flat byte list** (non-empty bytes for a ZST). Rejected. It breaks:
  - `length (ty_vfbytes) = size`;
  - the length conjunct of `blocked_owned_b` (`uniq_util.v:638`);
  - `PlaceGhostB`/`bfit` (`place_ghost_brel_eqz`, `:589–596`);
  - field slicing by `mty_size` (`pbrel` of structs, `pbrel.v:139–147`).

  The encoding would be cut off by every enclosing struct.
- (b) **A ghost component in `uniq_cellₛ`.** Rejected. The settle law reads the leaf
  *contents*, not the prophecy. A new component would have to be threaded through every
  producer of blocked leaves, exactly like the byte state of `byte-prophecies.md` §5 (+2,300
  lines in P2).
- (c) **The byte tree (`btree`).** Rejected, for the same reason as (b), and it exists only for
  compound bodies (`cpd_body`, `uniq_util.v:916`).
- (d) **The fancy value.** **Rec.**
  - `rfbytes_at ty pm l fv fbs := ∃ x, ⌜ty_fval x = Some fv⌝ ∗ ⌜syn_pmeta x = pm⌝ ∗
    vbytes_frz ty l x fbs` (`uniq_util.v:491`) is timeless and returned at `lazyB` by all the
    unblocking lemmas (§0).
  - The ghost part is at the same `fv` (`ofty_gho_b`, `:617`; `leaf_contents`, `:741–744`: one
    `∃ fv` for both layers).
  - The FValue tree survives struct nesting (`FVTuple`), with no byte cost.

### 3.2 (2) Encodability

Options:
- (a) A `Countable` instance on `~~ℭ`. Rejected. `ℭ` is a syntactic type: an instance would be
  needed per use, and `Prop`, `funₛ` and `maskₛ` have none.
- (b) **A structural ghost payload in FValue.** **Rec.**
  - Add `FVGhost (data : FValue)` to `FValue` (`lang/fvalue.v:22`). The layering is fine:
    `lang/` only gets an inert tag.
  - Add a structural encoder `syn_genc : ~~ℭ → option FValue` in `prophecy/syn_type.v`:
    - integers → `FVInt`, `positiveₛ` → `FVInt (Zpos _)`, `boolₛ` → `FVBool`;
    - `unitₛ` and products, `xprodₛ`, `gstructₛ`, `listₛ`, `vecₛ` → `FVTuple`;
    - `sumₛ`, `optionₛ`, `xsumₛ`, `enumₛ` → `FVVariant`;
    - `thin_ptrₛ` → `FVPtr`;
    - `ghostₛ`, `trackedₛ`, `vghostₛ` → the encoding of their argument;
    - all others (`Propₛ`, `funₛ`, `maskₛ`, `uniq_borₛ`, …) → `None`.

    Injectivity holds by structural induction, as `syn_fval_pmeta` (`syn_type.v:1330`). A
    boolean `syn_genc_ok ℭ` gives `is_Some (syn_genc x)` for all `x`.
- (c) A registry name (as `FVCell g`). Rejected. The fancy value is a function of the syntactic
  value (`ty_fval_eq`), so the name would have to be part of `~~ℭ`, with an allocation at every
  ghost write.

### 3.3 (3) Prophetic tracked values

`trackedₛ ℭ` has `proph_interp = proph_interp ℭ` and `vπ = vπ ℭ` (`syn_type.v:150, 499`).
Options:
- (a) **A new non-prophetic constructor `vghostₛ ℭ`.** **Rec.** Like `ghostₛ`: `~~`, `proph`
  and `abstracted` are those of `~~ℭ`, `vπ x _ := x`, `ξl := []`. The components of gsp are
  ghost values anyway (`ghost_type ℭ`, constant `vπ`). The lender's prophecy then needs no
  semantic `updπ`: `(π ζ).1 : ~~ℭ` directly.
- (b) Change `trackedₛ`. Rejected. `cell_points_to_ty` is a `trackedₛ` type
  (`pcell.v:315–316`), and `gmb_lend_uniq` requires the permission's fancy value to be constant
  (`Hpf`, `gmb_uniq.v:57`). `points_to_ty` (`pptr.v:52`) and the invariant rules
  (`atomic_inv.v`, `local_inv.v`) would change too.
- (c) Change `ghostₛ`. Rejected. `gsp_ty` itself is a `ghostₛ` type, and the lender's blocked
  root must choose its fancy value at `lazyB`, before it knows `v'` (as GMB's `fvp`). So the
  lender's type needs a constant fancy value.

### 3.4 (4) Reborrows

Not an issue (§2.3):
- The value goes through `fv`, which every nesting already carries at `lazyB`.
- The equalizer stays joint, in the ghost layer, and reaches the lender in `R`.
- `rblocked_owned`, `blocked_owned_b`, `place_rfn_brel` and the reborrow lemmas are unchanged.

### 3.5 (5) Scope

- **In:**
  - pure ghost components of encodable carriers (`vghost_ty ℭ`, with no ownership), in
    instances with `EB = lazyB`, `NL = gmbN .@ "gsp"`;
  - lends from `&uniq` lenders with any `upd : ~~ℭ → ~~𝔄`;
  - a single protocol-resource type without a claim case.
- **Out:**
  - components with ownership (resources). This is the consequence of (C), §2.2; they keep
    §17 (i), or use (iv);
  - stores of `Prop`/function values;
  - lends of located (non-ZST) contents (stage G of the earlier document).

## 4. The design of (ii-r): definitions

### 4.1 `lang/fvalue.v`

```coq
Inductive FValue : Set := … | FVGhost (data : FValue).
(* frepr: a ghost fancy value is represented by no bytes, at any zero-sized type *)
| frepr_ghost m w : mty_size m = 0 → frepr R m [] (FVGhost w)
Fixpoint fv_cells … | FVGhost _ => []
Fixpoint fv_unlift … | FVGhost _ => None
```

- `fv_lift` never produces `FVGhost`, so `frepr_plain`, `frepr_tuple`, … are unaffected. The
  inversion lemmas (`frepr_field`, `frepr_payload`, the union lemmas) need one more case each.
- Also `FValue_ind'` (`:34`).

### 4.2 `prophecy/syn_type.v`, `prophecy/pbrel.v`

- **Constructor.** `| vghostₛ (_ : syn_type)`, with the cases of `ghostₛ` in
  `indep_/proph_interp`, `abstracted`, `syn_type_beq`, `inh_syn_type(')`, `vπ` (`λ x π, x`),
  `ξl` (`[]`), `syn_abstract`, `syn_bx_erase`, `bx_erase` and `syn_nobox`.
- **Layout.** `syn_meta`: the catch-all `plain_meta zst_mty` (`:1197`).
- **Value.** `syn_val (vghostₛ _) := λ _, None`. This is forced: `syn_fval_val` (`:3092`) says
  `syn_val x = Some w → syn_fval x = Some (fv_lift w)`.
- **Fancy value.** `syn_fval (vghostₛ ℭ) := λ x, FVGhost <$> syn_genc x`.
- **Cells.** `syn_nocell (vghostₛ _) := false`. This is forced: `syn_fval_nocell` (`:2179`).
  So `vghost` values are not `Copy`; reads with `NoCell` (`place_read.v:811…`) do not apply.
  Moves and writes go through the fancy values in transit, as for cells (§4.4).
- **Encoder.**
  ```coq
  Fixpoint syn_genc {ℭ} : ~~ℭ → option FValue := (* §3.2 (b) *).
  Fixpoint syn_genc_ok (ℭ : syn_type) : bool := (* true on the encodable constructors *).
  Lemma syn_genc_inj {ℭ} (x x' : ~~ℭ) w : syn_genc x = Some w → syn_genc x' = Some w → x = x'.
  Lemma syn_genc_total {ℭ} (x : ~~ℭ) : syn_genc_ok ℭ → is_Some (syn_genc x).
  ```
- **Cell lists.** `mcells m (FVGhost _) := []` (`:2559`).
- **`pbrel`.** It falls into its zero-size catch-all (`fbs = []`, `pbrel.v`). `pbrel_repr`
  gets the `frepr_ghost` case, which gives `fbs = []`.

### 4.3 `typing/gcont.v`, `typing/gmb_cells.v`

- `gcells l m (FVGhost _)` falls into the catch-all `True` (`gcont.v:141`, last arm `| _ => True`).
- `gcont l zst_mty (FVGhost w)` holds with no bytes (`frepr_ghost`, `gfbytes l []`).
- New lemma `gtransit_ghost : ⊢ gtransit zst_mty (FVGhost w) (VTuple [])` (`gmb_cells.v:644`).
  Its pure part is vacuous for `fv_lift`, and bytes `[]` give back `gcont`.
- `gcont_open` on `FVGhost` gives `[]` and `gtransit_ghost`.

### 4.4 `typing/vghost.v` (new)

```coq
Program Definition vghost_ty (ℭ : syn_type) : type (vghostₛ ℭ) := {|
  ty_lfts := []; ty_E := [];
  ty_gho_own _ _ _ _ := True; ty_gho_res _ _ _ _ := True; ty_gho_pers _ _ _ _ := True;
  ty_meta := syn_meta _; ty_val := syn_val; ty_fval := syn_fval; …;
  ty_shr _ _ _ _ _ := True |}.
```

- Rules:
  - `vghost_new` (GhostOp: `post -[c]`);
  - `vghost_of_ghost` / `ghost_of_vghost` (the value is unchanged);
  - Send/Sync;
  - `vghost_shr_intro`, the analog of `ghost_shr_intro` (`protocol.v:140`), which assumes
    `is_Some (ty_val x)`.
- Value contexts: `val_own` already carries the fancy value and `val_cells = gtransit`
  (`value_ctx.v:35–39`). So a `vghost` value is `∃ d, ⌜v = MLitV (VTuple [])⌝ ∗ ⧖d` plus
  `gtransit_ghost`.
- Writes: `type_write_place_instr` (`place_write.v:531`) is generic over `val_own_at` with
  `val_cells` (`:449–509`) *(expected to apply as is)*.
- Moves: they use `gcont_open` and `gtransit` *(expected; as the moves of cells,
  `examples/pcell_move.v`)*.
- Bytes: `vbytes_frz (vghost_ty ℭ) l x []` for any `x` with `is_Some (syn_genc x)`, as
  `vbytes_frz_tracked` (`gsp_uniq.v:269`) but with `frepr_ghost`.

### 4.5 The instance parameters

```coq
Definition gspNLB : namespace := gmbN .@ "gsp".   (* ⊆ lazyE, ## lazyB, ## gmbLN, gmbCN *)
Lemma gspNLB_disj : lazyB ## ↑gspNLB ∧ (↑gspNLB : coPset) ## ↑Nllft ∧ ↑gspNLB ⊆ lazyE.
```

- `gmbLN = gmbN .@ "lock"` and `gmbCN = gmbN .@ "claim"` (`guarded_bor.v:59–60`), so
  `gmbN .@ "gsp"` is disjoint from both.
- The stored resources are `g := λ _ _, True`. The instance is `gsp_sto γ (λ _ _, True) lazyB
  gspNLB`.
- **Re-entrancy.** It is as in GMB. The lock `gspNLB .@ "lock"` is open while the settle law
  forces at `lazyB`, and `lazyB ## gmbN`. So the forcing can run no ghost-layer update and can
  take no claim. The gsp main invariant (`γ ∈ NllftUsr2 ⊆ lazyB`) is closed during the forcing
  (`gsp_claim_take`, `gsp_protocol.v:2193–2199`; the main invariant is opened only afterwards,
  in `gsp_settle_finish`), so the forcing may use it.

### 4.6 The protocol resource: one type `gsp_vty`

```coq
Definition gsp_vgho γ (p : ~~𝔄) : iProp Σ :=
  gsp_sto γ (λ _ _, True) lazyB gspNLB ∗
  (gsp_own γ p ∨ ∃ i α, gsp_reg γ i p α ∗ @[α] ∗ ⌜α ≠ llft_empty⌝).
Definition gsp_vshr κ γ p g : iProp Σ :=   (* = gsp_sshr, gsp_typing.v:45, at these params *)
  gsp_sto γ (λ _ _, True) lazyB gspNLB ∗
  ∃ i α p0, ⌜vsp_incl p p0⌝ ∗ (@[κ] &&{↑NllftG; g + 1}&&> gsp_reg γ i p0 α) ∗
    (@[κ] &&{↑NllftG; g + 1}&&> @[α]).
Program Definition gsp_vty : type (ghostₛ (positiveₛ * 𝔄)) := (* gsp_sty with the above *).
```

- `ty_share` registers at a fresh `α` exactly as `gsp_sty` (`gsp_typing.v:53`), with mask
  `E ⊇ lazyE`.
- There is **no claim case**, so `gsp_vty` is at the same time the type of owned elements,
  `&uniq` lenders and shares.
- `gsp_vgho_own` ends `α` and unregisters. `gsp_unregister_step` (`gsp_protocol.v:2442`)
  needs `↑Nllft ∪ ↑gspNLB ∪ lazyB ⊆ lazyE`, so it runs already at `lazyE` (today:
  `lazyE ∪ ↑gspNL`).

## 5. Uniq bodies, controllers, byte trees, equalizers: what changes

Nothing in the uniq infrastructure:
- `uniq_gbody`, `leaf_contents`, `leaf_root_b`, `rblocked_owned`, `blocked_owned_b`,
  `ofty_gho(_b)`, `place_rfn_brel`, `pc_cstr`/`cell_brel`, `uniq_cellₛ`, `cpd_body` and the
  `btree` keep their definitions;
- the controller of `ζ` is used as in GMB (`uniq_ctrl_eqz_fst`, `uniq_util.v:2218`);
- the byte state of a `vghost` leaf is the constant `[]`; `pbrel` (catch-all) and
  `PlaceGhostB`/`bfit` (length `0`) hold as for any ZST.

The only new facts are pure:
- `ty_fval` of `vghost_ty` is injective (`syn_genc_inj`);
- `rfbytes_at (vghost_ty ℭ) pm l fv fbs` gives the value at `lazyB`: destruct its `∃ x`
  (timeless, `rfbytes_at_timeless`).

## 6. The lend lemma and the typing rules

### 6.1 `gsp_lend_uniq_v` (new file `typing/gsp_vuniq.v`, a copy of `gmb_uniq.v`)

```coq
Lemma gsp_lend_uniq_v γ i ps α (pm : ~~𝔄) (upd : ~~ℭ → ~~𝔄) (k : K) (s : ~~ (vghostₛ ℭ))
    ξi d g idx κ tid l E G n m :
  Timeless G → lazyE ⊆ E → syn_genc_ok ℭ →
  llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ ⟨π, vsp_lends ps pm k s upd π⟩ -∗
  (@[κ] &&{↑NllftG; n}&&> gsp_reg γ i ps α) -∗ (@[κ] &&{↑NllftG; m}&&> @[α]) -∗
  (G &&{↑NllftG}&&> @[κ]) -∗ G -∗ £ 7 -∗ £ n -∗ £ m -∗
  uniq_body gsp_vty (γ, pm) ξi d g idx κ tid l ={E}=∗ ∃ ζi ζidx,
    ⟨π, (π (uniq_prvar ((γ, pm) : ~~ (ghostₛ (positiveₛ * 𝔄))) ξi)).1 =
        (γ, upd ((π (uniq_prvar s ζi)).1))⟩ ∗
    uniq_body (vghost_ty ℭ) s ζi d g ζidx κ tid l ∗ G.
(* gsp_lend_uniq_v_unit: the same without the share (ps := vsp_unit). *)
```

Proof plan, over `gsp_lend_proph_map_lazy_gen` (`gsp_uniq.v:66`, unchanged) with
`fπ cc := ((γ, upd cc.1), ([], (1,1,1)))`:
- **Forward.** As in `gsp_lend_uniq_gen` (`:312–322`).
  - Force the lender's payload and settle it to `gsp_own` (`gsp_vgho_own`, at `lazyE`).
  - Start the lend (`gsp_lend_start_gen true`, which gives `▷ True`).
  - Close the new body at the trivial state with `vbytes_frz (vghost_ty ℭ) l s []`.
- **Way back.** Destruct the final body `(p, r)`. Keep `Pc` (the controller of `ζ`; `gsp_uniq.v`
  drops it at `:324`). Then:
  - `QS := pat_ok κ p ∗ leaf_contents κ (vghost_ty ℭ) _ p r _ _ _ _ tid l`.
  - **Settle law** (`EB = lazyB`):
    - `llftl_incl_dead_implies_dead`, then `leaf_contents_unblock` give `fv' fbs'`, the bytes
      `B`, and the update `Upd`.
    - From `B`, get `x0` with `ty_fval x0 = Some fv'`. Set `v' := x0`.
    - `g k v' := True`.
    - `R v' := ⌜ty_fval v' = Some fv'⌝ ∗ guarded_upd lazyE @[static] (∃ d' g', ⧖(S d' `max` g')
      ∗ ofty_gho 0 (vghost_ty ℭ) lrn fv' d' g' tid)`, by `guarded_upd_mono … ofty_gho_b_gho`
      (as `gmb_uniq.v:135–138`).
  - **Old body**, blocked at `κ`, as in `gmb_uniq.v:139–172`:
    - `lr_old := PlaceProph (γ, pm) (λ π, (γ, upd ((π ζ).1))) (λ _, [])` with
      `ghost_var_update_halves`;
    - `pat_ok_blocked`;
    - `rblocked_owned`, with `⟨π, pbrel _ []⟩` (catch-all), the constant root bytes
      `rfbytes_at gsp_vty … (FVTuple []) []` (gsp_vty's fancy value is constant: the
      `ghostₛ` catch-all), and the lazy update:
      1. `gsp_claim_take` at `lazyE`: `↑NllftUsr ∪ ↑NllftUsr2 ∪ ↑gspNLB ∪ lazyB ⊆ lazyE`.
         It gives `gsp_own γ (upd v') ∗ R v'`.
      2. Run `R`'s update with `@[static]` (`llftl_tok_unit`). This gives `x'` with
         `ty_fval x' = Some fv'`, so `x' = v'` by `syn_genc_inj`, and `Rel`.
      3. `place_rfn_rel_eqz`, then `uniq_ctrl_eqz_fst` with `Pc`, give
         `(λ π, (π ζ).1) :== λ _, v'`.
      4. `proph_eqz_combine1` (constant right-hand side, no injectivity of `upd`) gives the
         `PlaceProph` equalizer of `lr_old`.
      5. `place_rfn_rel_brel` at `[]`.
      6. The ownership `gsp_vgho γ (upd v')` is its own-case.
- **Prophecy.** `⟨π, π ξ = fπ (π ζ)⟩`. `pc_cstr` for `fπ`: the metadata is thin, `pbrel _ []`.

Size: about 200 lines (`gmb_uniq.v` is 178).

### 6.2 Typing rules (new file `typing/gsp_vtyping.v`)

The rules are ported from `gsp_typing.v` over `gsp_vty`, with components `vghost_ty ℭ`.

**Owned rules.** Each one first turns the ownership into `gsp_own` (`gsp_vgho_own`, with the
credit of the time receipt), as today: `typed_gspv_alloc`, `join`, `split`, `exchange`,
`deposit`, `withdraw`, `update`, `exchange_nondeterministic`, `withdraw_nondeterministic`.

**Port `typed_gspv_validate`.** It is the owned validation, left out in §18. The arena example
does not need it if it uses a deterministic withdrawal (§7).

**Shared rules** take `&shr{κ} gsp_vty`:
- `typed_gspv_guard`, which gives `&shr{κ} (vghost_ty ℭ)` with `vghost_shr_intro`; the guard of
  `True` is trivial;
- `typed_gspv_weaken`.

**The new lend rule.** `upd` is a parameter of the rule, like `fsel`:

```coq
Lemma typed_gspv_borrow_mut_with_shr (k : K) (upd : ~~ℭ → ~~𝔄) κ (p0 p1 p2 : path) E L I :
  syn_genc_ok ℭ → lctx_lft_alive E L κ →
  typed_instr E L I
    +[p0 ◁ᵥ &shr{κ} gsp_vty; p1 ◁ᵥ &uniq{κ} gsp_vty; p2 ◁ᵥ ghost_ty (ghost-of ℭ)]
    (GSP_BorrowMutWithShr: p0 p1 p2) (λ v, +[v ◁ᵥ &uniq{κ} (vghost_ty ℭ)])
    (λ post '-[(_, (γ', ps)); bor; s], λ mask π,
      let '(_, (γ, pm), _, _, _, _) := bor in γ = γ' ∧ vsp_lends ps pm k s upd π ∧
      ∀ bor' : ~~ (uniq_borₛ (vghostₛ ℭ)), uniq_bor_current bor' = s →
        uniq_bor_future bor π = (γ, upd (uniq_bor_future bor' π)) →
        uniq_bor_thin_ptr bor' = uniq_bor_thin_ptr bor → post -[bor'] mask π).
(* typed_gspv_borrow_mut: without p0, ps := vsp_unit. *)
```

The proof is that of `typed_gsp_borrow_mut_with_shr` (`gsp_typing.v:530–580`), with
`gsp_lend_uniq_v`. Its mask is `⊤ ∖ ↑advN ⊇ lazyE`.

**What happens to `gsp_ty`, `gsp_sty` and `typed_gsp_settle`:**
- for (ii-r) instances: one type `gsp_vty`, no claim case, no settle rule, no unsettle rule;
- for resource stores: `gsp_ty`/`gsp_sty` and the constant-`upd` rules of §18 stay unchanged.
  Merging them into `gsp_vty` is impossible, since their settle mask must stay `lazyE` (§2.2).

## 7. The arena example with the written value

Changes to `typing/examples/gsp_arena.v`:
- **Protocol.** It is unchanged, except that the lender map is `upd := Slot` (value-recording).
  New law `arena_lends_v v : vsp_lends OwnHere (Slot v) () v Slot π`:
  - LND-guard and LND-excl as in `arena_lends`;
  - LND-write: `OwnHere ⋅ Slot v'` stores `{[() := v']}`, which holds by `ar_rel`.
- **Deterministic move.** New law `arena_take v : vsp_withdraws (vsp_op OwnHere (Slot v))
  (vsp_op (OwnMoved v) (Slot v)) {[() := v]}` *(expected; the relation is
  `w = v ∧ t = ∅` after the move)*.
- **Types.**
  - `vgz := vghost_ty (intₛ i32)` for the components;
  - `gst := gsp_vty` for every element (no `gty`/`gst` distinction);
  - the tracked integers become `vghost` integers.

```
fn gsp_arena(o: Box<Owner>, b: Box<Perm>) -> VGhost<i32> {   // boxes of size 0
    let r = Arena::new(0);            // OwnHere ⋅ Slot 0
    let h = r.split();                // r: OwnHere, h: Slot 0
    *o = r; *b = h;
    'κ: {
        let so = &*o;
        let q = &mut *b;              // q: &'κ mut Perm  (value (γ, Slot 0))
        let m = &mut so[q];           // typed_gspv_borrow_mut_with_shr, upd := Slot
        *m = 7;                       // write a vghost 7
    }                                 // resolve m; end κ
    let r = *o;                       // owner: the share's α is ended and unregistered
                                      //   (gsp_vgho_own): the pending lend is settled at
                                      //   lazyB, v' = 7 read from FVGhost
    let h = *b;                       // h: (γ, Slot 7)  (the lender's prophecy, §6.2)
    let a = r.join(h);                // OwnHere ⋅ Slot 7
    let w = a.take();                 // typed_gspv_withdraw, arena_take 7: w = 7
    w
}
```

- **Specification:** `λ post '-[_; _], post 7` (today: `∀ w, post w`, §18).
- **How the 7 arrives.**
  - The resolution of `m` gives `uniq_bor_future m π = 7`.
  - The lend gives `uniq_bor_future q π = (γ, Slot (uniq_bor_future m π))`.
  - `Endlft` unblocks `*b` to `(γ, Slot 7)`. The lazy update of the restored body takes the
    claim: settled already by the owner, or settled now.
  - The withdrawal's precondition `vsp_withdraws (OwnHere ⋅ Slot 7) … {[() := 7]}` is
    `arena_take 7`.
- **No `typed_gsp_settle`**, and no `typed_gsp_unsettle` before boxing.

## 8. Option (iv), concretely

### 8.1 Idea

The lender's element is **owned**, and it is consumed by the lend. No old body is restored, so
the problem of §1 does not arise.
- The lend gives the new `&uniq{κ} (tracked_ty tyC)` and a **claim object** `c`.
- The claim object is a `tctx` entry that is **unblocked at `κ`** by `unblock_tctx`. Its law
  runs at mask `⊤` with `[†κ]` (`type_context.v:363–368`), so it can take the claim at any
  `(EB, NL)`, with `EB = lazyE` as today.
- The settle law is today's, at `EB = lazyE`. It also keeps `Pc`, composes the joint equalizer
  of the final leaf with it (`uniq_ctrl_eqz`), and turns the constant equalizer into an
  observation. So `R v' := ⟨π, (π ζ).1 = vπ v'⟩`, which is persistent.
- New small lemma `proph_eqz_const_obs`: `uπ :== (λ _, c) ={E}=∗ ⟨π, uπ π = c⟩` for
  `↑prophN ⊆ E`. Its proof is `proph_eqz_res` with `ξl = []`, the resolution procedures by
  `proph_resolve` (`prophecy.v:1623–1632`) *(expected, about 30 lines)*.

### 8.2 Iris lemma (`typing/gsp_uniq.v`, about 200 lines)

`gsp_lend_owned` uses `gsp_lend_proph_map_lazy_gen` (unchanged) on a **fresh** prophetic
borrow `ξ` at `κ`, allocated with `proph_loan_borrow_gen_pc` (`util/proph_bor.v:343`):
- Its body is `Pb _ _ := gsp_own γ pm ∨ gsp_claim γ g lazyE gspNL k upd R`.
- Its constraint is trivial.
- The fresh `ξ` is needed only to get the special token: `proph_idx_bor_gen_map_special_dead`
  opens an existing borrow (`util/proph_bor.v:616`).
- The way back writes the claim into `ξ`'s body. `fπ` is constant.
- The lender side of `ξ`, `[†κ] ={↑Nllft}=∗ ▷ ∃ c wπ, .PC[ξ] c wπ ∗ Pb c wπ`, is the
  ownership of the claim object.

### 8.3 Types and rules (about 450 lines)

```coq
(* value (γ, ζi): the instance and the variable of the borrow *)
gsp_lent_ty κ (upd : ~~ℭ → ~~𝔄) : type (ghostₛ (positiveₛ * positiveₛ))
Lemma typed_gsp_lend_owned_with_shr (k : K) (upd : ~~ℭ → ~~𝔄) κ (p0 p1 p2 : path) E L I :
  lctx_lft_alive E L κ →
  typed_instr E L I +[p0 ◁ᵥ &shr{κ} gsty; p1 ◁ᵥ gsty; p2 ◁ᵥ ghost_ty tyC]
    (GSP_LendOwned: p0 p1 p2)
    (λ v, +[v ◁ᵥ &uniq{κ} (tracked_ty tyC); v ◁ᵥ gsp_lent_ty κ upd])
    (λ post '-[(_, (γ', ps)); (γ, pm); s], λ mask π, γ = γ' ∧ vsp_lends ps pm k s upd π ∧
       ∀ bor' ζi, uniq_bor_current bor' = s → uniq_bor_ξi bor' = ζi → post -[bor'; (γ, ζi)] mask π).
Lemma unblock_tctx_gsp_lent κ upd p E L T T' f :
  unblock_tctx E L κ T T' f →
  unblock_tctx E L κ (p ◁ᵥ gsp_lent_ty κ upd +:: T) (p ◁ᵥ gsty +:: T')
    (λ π '-[(γ, ζi); xl] '-[(γ', p'); xl'],
       γ' = γ ∧ (∃ v', p' = upd v' ∧ vπ v' π = (π (uniq_prvar v' ζi)).1) ∧ f π xl xl').
```

`uniq_prvar` does not depend on its first argument (`uniq_prvar_irrel`, `syn_type.v:636`), so
`(π (uniq_prvar _ ζi)).1` is the borrow's future.

### 8.4 What (iv) cannot do, and the workaround

- It cannot do `fn(&'a Arena, &'a mut Perm) -> &'a mut V`.
- Within a function, from `q: &'a mut Perm`:
  1. Swap the element out: a ghost replace of `*q` by `vsp_unit`. `sp_own γ vsp_unit` can
     always be allocated *(expected: a new `typed_gsp_unit` rule)*.
  2. Lend from the owned element at a local `κ ⊏ 'a`.
  3. End `κ`.
  4. Join the unblocked element back into `*q`.

### 8.5 The arena example under (iv)

```
let h = *b;                 // move the permission out (owned, (γ, Slot 0))
'κ: { let m, c = so.lend(h); *m = 7; }   // c: gsp_lent_ty κ Slot
                            // Endlft: c unblocks to (γ, Slot 7), with 7 = future of m
let r = *o; let a = r.join(c); let w = a.take(); w      // post 7
```

## 9. Comparison and decisions

| | (ii-r) | (iv) |
|---|---|---|
| components | pure ghost values of encodable carriers (`vghost_ty`) | any `tyC` (resources too) |
| lender | `&uniq{κ} gsp_vty` (and owned through a borrow) | owned element only |
| `&'a mut Perm → &'a mut V` | yes | no (local lends only, §8.4) |
| `upd` | any | any |
| protocol resource types | one (`gsp_vty`, no claim) | `gsp_ty`/`gsp_sty` unchanged, plus `gsp_lent_ty` |
| core changes | `FValue`, new syntactic type, `frepr`, `pbrel_repr`, `gcont`/`gtransit` | none (one prophecy lemma) |
| size | about +1,900 | about +900 |
| risk | medium (the syn/FValue ripple) | low |

Decisions (each with options and the recommendation, **Rec.**):

**D0. Which option.**
- (a) (iv) only.
- (b) (ii-r) only.
- (c) Both: (iv) now, (ii-r) later.

**Rec. (c).** (iv) covers the general case cheaply. (ii-r) is the only way to return
`&'a mut V` from `&'a mut Perm`, and only for pure-ghost stores. Do it on demand.

**D1. Home of the value (§3.1).** Options: (a) bytes, (b) `uniq_cellₛ`, (c) btree,
(d) fancy value. **Rec. (d).**

**D2. Encoding (§3.2).** Options: (a) `Countable`, (b) structural `FVGhost` with `syn_genc`,
(c) registry names. **Rec. (b).**

**D3. Which syntactic type (§3.3).** Options: (a) a new `vghostₛ`, (b) change `trackedₛ`,
(c) change `ghostₛ`. **Rec. (a).**

**D4. The stored component (§2.2).**
- (a) A lazy component. Unsound for guards, so rejected.
- (b) Pure components (`vghost_ty`, `g := True`).
- (c) A type-indexed ghost-layer mask: bodies of chosen types keep their ghost part at `lazyB`.
  The settle law could then run the whole ghost update at `lazyB`, so resources would be
  covered. This needs a new field in `type` (`type.v:397`) and a generalization of the 34
  `guarded_upd lazyE` positions of the uniq/place layer (15 in `uniq_util.v`, 14 in
  `ltype.v`).

**Rec. (b).** Revisit (c) only if stores of resources need `&mut Perm` lenders.

**D5. `syn_val` of `vghostₛ`.**
- (a) `None`, forced by `syn_fval_val`; values move through `gtransit`, as cells do.
- (b) `Some (VTuple [])`, with `syn_fval_val` and `val_own_val` (`value_ctx.v:62`) weakened.

**Rec. (a).**

**D6. Masks of (ii-r) instances.**
- (a) `EB = lazyB`, `NL = gmbN .@ "gsp"`.
- (b) A new top-level namespace added to `lazyE`. That would change `lazyE` and every
  `solve_lazyE`.

**Rec. (a).**

**D7. (iv) claim object.**
- (a) A `tctx` entry unblocked by `unblock_tctx` at `Endlft`.
- (b) An explicit typed settle rule that needs `[†κ]` from the context.

**Rec. (a).** It matches how blocked places come back.

## 10. Effort, risk and staged plan

Each stage is one merge with a clean full build. Line counts are estimates.

| Stage | Content | Files | Lines | Risk |
|---|---|---|---|---|
| **I1** | `proph_eqz_const_obs`; `gsp_lend_owned` (fresh `ξ`, `R` with the observation); tests | `prophecy/prophecy.v`, `typing/gsp_uniq.v`, `gsp_uniq_tests.v` | ~300 | low |
| **I2** | `gsp_lent_ty`, `typed_gsp_lend_owned(_with_shr)`, `unblock_tctx_gsp_lent`, `typed_gsp_unit` (§8.4); arena example under (iv) with `post 7`; manifest | `typing/gsp_typing.v`, `typing/examples/gsp_arena_owned.v` | ~600 | low |
| V1 (opt.) | `FVGhost`, `frepr_ghost`, the `FValue` fixpoints and inversions; `gcells`, `gtransit_ghost` | `lang/fvalue.v`, `typing/gcont.v`, `typing/gmb_cells.v` | ~300 | medium |
| V2 (opt.) | `vghostₛ` in every syn fixpoint; `syn_genc`, `syn_genc_inj`/`_total`; `pbrel_repr` case | `prophecy/syn_type.v`, `prophecy/pbrel.v`, `typing/bytes_comb.v` | ~450 | medium–high (the catch-alls, `destruct 𝔄` proofs) |
| V3 (opt.) | `vghost_ty`, its rules, the bytes lemmas; check that moves and writes are generic (§4.4) | `typing/vghost.v` | ~250 | medium |
| V4 (opt.) | `gspNLB`, `gsp_vty`, `gsp_lend_uniq_v(_unit)`; tests | `typing/gsp_vuniq.v` | ~450 | low (a copy of `gmb_uniq.v`) |
| V5 (opt.) | `gsp_vtyping.v` (port of the rules, validate, `borrow_mut` with `upd`); arena example with `upd := Slot` and `post 7`; manifest | `typing/gsp_vtyping.v`, `typing/examples/gsp_arena.v` | ~600 | low–medium |

- (iv): about 900 lines, 2–3 days.
- (ii-r): about 1,900–2,050 lines, 5–7 days. V1–V2 cannot be merged without a full rebuild of
  everything after `syn_type.v` (`build-performance.md`).
- Risks of (ii-r):
  - proofs by `destruct 𝔄; simpl; try done` with a catch-all can change behavior for the new
    constructor;
  - `FValue` inversions in the union-cell lemmas (`union-cells-and-byte-prophecies.md`);
  - whether the generic moves of non-`NoCell` ZST leaves need a new rule (V3).

## 11. Claims checked against the code

- The masks: `gcont.v:71`, `:87`; `gmbN`, `gmbLN`, `gmbCN`: `guarded_bor.v:58–60`;
  `gsp_NL_facts`: `gsp_protocol.v:2169`; `gsp_claim_take` mask: `:2183–2185`; forcing with only
  the lock and the claim invariant open: `:2193–2199`.
- Today's lend: `gsp_uniq.v:283–357` (settle law `:335–345`, `Pc` dropped `:324`, old body
  with the claim case `:346–352`); `gsp_gho`: `:182–186`.
- GMB: `gmb_uniq.v:57` (`Hpf`), `:113` (`lr_old`), `:117–122` (`R`), `:125–138` (settle law at
  `lazyB`), `:151–169` (the claim and the equalizer in the lender's update).
- Leaves: `place_rfn_brel` and the joint-equalizer comment: `uniq_util.v:564–578`;
  `ofty_gho_b`: `:617`; `blocked_owned_b`: `:635`; `rblocked_owned`: `:680`; `leaf_contents`:
  `:741`; `leaf_contents_unblock`: `:776`; `uniq_lender_unblock`: `:1579`; `alloc_uniq_body`:
  `:1619`; `uniq_ctrl_eqz_fst`: `:2218`; `proph_ctrl_eqz_compose`: `uniq_cmra.v:686`;
  `pc_cstr`/`cell_brel`: `uniq_cmra.v:84–96`.
- Guards: `gsp_guard_reg`: `gsp_protocol.v:1126`; `typed_gsp_guard`: `gsp_typing.v:473–500`;
  `ghost_shr_intro`: `protocol.v:140`.
- Syntactic types: `syn_fval`: `syn_type.v:1313`; `syn_meta`: `:1179`; `syn_val`: `:1282`;
  `syn_fval_val`: `:3092`; `syn_fval_nocell`: `:2179`; `trackedₛ` interpretation:
  `:114, 150, 499`; `mcells`: `:2559`; `uniq_prvar_irrel`: `:636`; `pbrel` zero-size
  catch-all: `pbrel.v` (header); `FValue`: `lang/fvalue.v:22`; `frepr`: `:182`.
- Consumers of the fancy value: `val_own`/`val_cells`: `value_ctx.v:35–39`; `gtransit`:
  `gmb_cells.v:644`; `gcells`: `gcont.v:141`; writes: `place_write.v:449–531`; `NoCell` reads:
  `place_read.v:811`.
- Other: `cell_points_to_ty : type (trackedₛ …)`: `pcell.v:315`; `unblock_tctx`:
  `type_context.v:363`; `proph_eqz_res`: `prophecy.v:1623`; `proph_eqz_combine1`: `:1724`;
  the 34 `guarded_upd lazyE` positions (grep).

## 12. Outcome: option (iv) implemented (branch `gsp-owned-lend`)

Decision (user): D0 (iv) now, (ii-r) later; D7 (a). Stages I1 and I2 are done.

**I1 (`prophecy/prophecy.v`, `util/proph_bor.v`, `typing/gsp_uniq.v`, `gsp_uniq_tests.v`).**
- `proph_eqz_const_obs`: `uπ :== (λ _, c) ={E}=∗ ⟨π, uπ π = c⟩` (from `proph_eqz_use_toks`
  with no tokens).
- Deviation from §8.1/§8.2: the back-map of `proph_idx_bor_gen_map_special_dead` (and of
  `gsp_lend_proph_map_lazy(_gen,_unit)`) now also receives the observation
  `⟨π, π ξ = fπ (π ζ)⟩`. The body `Pb` of the fresh borrow is fixed before the lend, so its
  residue cannot name the new variable `ζ`; it names `ξ` instead, and the settle law needs the
  link between the two. `gmb_lend_proph_map_lazy` and `proph_idx_bor_gen_map_special` ignore it.
- The fresh variable `ξ` has type `boolₛ * trackedₛ ℭ` (constraint trivial). Its body
  `gsp_lent_body` is the owned element at a value `(false, _)` (with a constant prophecy whose
  flag is `false`), the claim at `(true, _)`; `fπ cc := (true, cc.1)`.
- Residue `gsp_lent_res`: `▷ ((λ π, (π ξ).2) :== vπ v')` (an equalizer under a later; the
  later comes from `place_rfn_rel`). The settle law keeps the controller of `ζ`
  (`uniq_ctrl_eqz_fst`) and moves the equalizer to `ξ` with the link (`proph_eqz_modify`).
- The claim object `gsp_lent_own γ k upd κ ζi tid`: the instance, `£ 2`, the link, and the
  lender side of `ξ`. `gsp_lent_unblock` (mask `⊇ lazyE ∪ ↑gspNL`, with `[†κ]`) takes the
  claim and gives `gsp_own γ (upd v')` with `⟨π, vπ v' π = (π (uniq_prvar v' ζi)).1⟩`; the
  owned case is refuted by the flag.
- `gsp_lend_owned` / `gsp_lend_owned_unit` (`£ 7`, `⧖(S d max g)`, `⧗1`, any location `l`).

**I2 (`typing/programs.v`, `typing/gsp_typing.v`, `typing/examples/gsp_arena.v`).**
- `type_endlft_gen` (`type_endlft` is its instance): the unblocked context `T''` may have other types than `T'`
  (needed since the claim object is unblocked into `gsp_sty`).
- `gsp_lent_ty k upd κ : type (ghostₛ (positiveₛ * positiveₛ))` at `(γ, ζi)`.
- `typed_gsp_lend_owned_with_shr k upd κ p0 p1 p2` (`GhostRet [p0]`): the new borrow is at
  the location of the shared reference; `p1` (the owned element) becomes the claim object.
  `typed_gsp_lend_owned` (no share): the borrow is at the dangling location `gsp_dangling`.
- `unblock_tctx_gsp_lent`, with the relation `gsp_lent_rel upd π (γ, ζi) (γ', p')`.
- `typed_gsp_unit`: `(γ, vsp_unit)` from `&shr{κ} gsp_sty`.
- The arena example uses `upd := Slot` and states `post 7`; the constant-`upd` rules from
  unique borrows (`typed_gsp_borrow_mut(_with_shr)`, `typed_gsp_settle`, `typed_gsp_unsettle`)
  are kept (no example uses them now).
