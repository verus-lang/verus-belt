# Locals as MiniRust's `Local` place: typing programs rooted at `PELocal`

Status: **design only, not implemented.** Written against `main` at `47da6efc`; no `.v` file
was changed and nothing was built. The decisions of §8 are open.

The user's observation (2026-12-26): "I expect PELocal to be used; real programs should be
using PELocal for locals. However, this seems to be impossible right now, since rules like
type_read_place_instr use pctx_place which cannot produce a PELocal. So
type_read_place_instr cannot be used to type a real program that uses PELocal."

Short answer:

- The observation is correct (§1). Every printed place rule takes its program from
  `pctx_vexpr K p` / `pctx_vptr K p` (or `pctx_expr`, `proj_place`), which root the place at
  `PEVal p`. The local step `PLocal` turns that root into `PEDeref k None (PEVal p)` (`PEAt p`
  for a sized local). The program of that root is `let: "d" := p in MkTuple ["d"; #true]`.
  A program rooted at `PELocal e` evaluates `e` directly, so it is a different expression.
  `typed_instr` takes its program syntactically, so no printed rule types it.
- Recommended design (§4), two small parts:
  - **E (program equality).** The unchecked dereference (`ols = None`) drops its `let`. It
    becomes `MkTuple [ptr_addr k e; #true]` / `MkTuple [e; #true]`. Then the root `PEAt p`
    and the root `PELocal (MkTuple [p; #true])` have the same program, and so does every
    place built on either (`pctx_place_cong`).
  - **B (value-rooted places start with MiniRust's `Local`).** A new printed
    `pctx_vplace K p` roots a context whose first step is `PLocal` at
    `PELocal (MkTuple [p; #true])` (notation `PELocalAt p`). Contexts that start with any
    other step keep the root `PEVal p`. `pctx_vexpr`, `pctx_vptr`, `pctx_expr`, `pctx_ptr`
    and `proj_place` are defined through it.

  No printed rule statement changes. The printed programs of `type_arg_local`,
  `elaborated_drop` and `edrop` change, written with `PELocalAt`. So do the 110 `PEAt`
  occurrences in 30 examples, by a mechanical rewrite. Because of E, the proofs see the same
  programs as before, through one equation (`pctx_vexpr_eq`: the new program is
  syntactically the old one).
- Effort: about 3 working days in three stages (§7). E touches the evaluation contexts of
  the `dyn-tails` branch (`deref_ctx`), so it goes after that branch merges.

---

## 1. The problem, verified

Definitions on `main` (`typing/place_expr.v`, `typing/lpath.v`):

- `PELocal e`: "an evaluated place (MiniRust's `Local`, whose place is known)". `e` evaluates
  to the pair `[ptr; aligned]`. `pe_place_a (PELocal e) = pe_place_p (PELocal e) = e`, and
  `pe_wp m E (PELocal e) Φ = WP e {{ v, ∃ l pm, ⌜v = pe_tupv (if m then ptr_value l pm else
  VPtr l)⌝ ∗ Φ l pm }}`.
- `PEVal e`: a value root, a pointer value dereferenced without a load (`pe_load k pa
  (PEVal e) = e`). `PEAt e := PEDeref MKThin None (PEVal e)`.
- `pe_deref_a k ols e := let: "d" := e in MkTuple [ptr_addr k "d"; pe_aligned k ols "d"]`,
  with `pe_aligned k None _ = #true`. So `pe_place_a (PEAt p) = let: "d" := p in MkTuple
  ["d"; #true]`.
- `pctx_place (GPOwn b n K) r = pctx_place K (PEDeref (syn_kind 𝔄') (if b then None else
  Some …) r)`: the local step `PLocal n K := GPOwn true n K` is the unchecked dereference
  of its root, and the box step `POwn` is the checked one (`PEPtr`).
- `pctx_vexpr K e := pe_addr (pctx_place K (PEVal e))`,
  `pctx_vptr K e := pe_ptr (pctx_place K (PEVal e))` (`lpath.v` ≈4530);
  `pctx_expr K e := pe_addr (pctx_place K (PEAt e))`, `pctx_ptr` likewise (≈3409);
  `proj_place K K' p := pctx_place (pctx_app K K') (PEVal p)` (≈4735).

`pctx_place` never produces `PELocal`: its only root is the `r` it is given, and every
printed caller passes `PEVal p` or `PEAt p`. In the printed interface, `PEVal` occurs only in
`pctx_vexpr`, `pctx_vptr`, `proj_place`, `pe_load`, `elaborated_drop` (`PEDeref (syn_kind 𝔄)
None (PEVal p)`) and `drop_box_glue_fn` (a box, `(PEVal "bx") .*{𝔄}`). `PEAt` occurs in
`pctx_expr`, `type_arg_local` (`pe_addr (PEAt xb) <-{…} va`) and `edrop` (`pe_addr (PEAt
f)`). `PELocal` occurs only in the definitions of `place_expr`, `pe_kind`, `pe_place_a` and
`pe_place_p`. No printed rule uses it. Internally it roots the second part of the two-part
projection rules at the evaluated pair of the first part: `PELocal (pe_tres true m l pm)` in
`place_read.v`, `place_share.v`, `place_fat.v`, `place_proj_rules.v`, `place_pshr.v`
(`pe_wp_local_tup`), and in `pe_addr_local`, `pe_ptr_local` (`lpath.v`).

So for a local `x` (the variable holds the pointer `p` from `storage_live`), the rule
`type_read_place_instr` at `K = PLocal n PHole` types the program
`!ᶜ{mty} (pe_check (let: "d" := p in MkTuple ["d"; #true]))`. The program
`!ᶜ{mty} (pe_addr (PELocal (MkTuple [p; #true])))`, which is
`!ᶜ{mty} (pe_check (MkTuple [p; #true]))`, is a different expression. The two behave the
same (one extra pure step), but `typed_instr E L I T e …` fixes `e`.

## 2. MiniRust's `Local` and what a translated program writes

MiniRust (`spec/lang/step/expressions.md`, commit `063d7841`):

```rust
fn eval_place(&mut self, PlaceExpr::Local(name): PlaceExpr) -> Result<(Place<M>, Type)> {
    let ty = self.cur_frame().func.locals[name];
    let Some(ptr) = self.cur_frame().locals.get(name) else {
        throw_ub!("access to a dead local");
    };
    ret((Place { ptr: ptr.widen(None), aligned: true }, ty))
}
```

A MiniRust local is always sized and thin (`widen(None)`), and its place is aligned without a
check. In VerusBelt a local whose address is taken, or that is borrowed or written through a
place, is an allocation made by `storage_live n a`. The variable holds the pointer ("leave
locals as they are", the MiniRust-fixes decision). The pair MiniRust builds is therefore
`MkTuple ["x"; #true]`, and the MiniRust place `Local(x)` is
`PELocal (MkTuple ["x"; #true])`. That is exactly the "evaluated place" `PELocal` is
documented as, with the evaluation spelled out. Locals whose address is never taken are
VerusBelt value variables (`let: x := e in …`); their reads are operands, not places.

A short notation (name: decision 3):

```coq
(** MiniRust's [Local]: the place of the local whose allocation is at the thin pointer [e],
    aligned. *)
Notation PELocalAt e := (PELocal (MkTuple [e; #true])).
```

The operations on a local `x : T` (stored, `p ◁ₗown{n} …`, i.e. `p ◁ₗ OwnPtrLty n lt`, rule
context `PLocal n K`), today and with the design (offsets written `off`):

| Rust / MiniRust | today (`PEAt`) | with the design | rule (`K`) |
|---|---|---|---|
| read `x` (`Load(Local x)`) | `!ᶜ{m} (pe_addr (PEAt "x"))` | `!ᶜ{m} (pe_addr (PELocalAt "x"))` | `type_read_place_instr` (`PLocal n PHole`) |
| move `x` | `!ᵐ{m} (pe_addr (PEAt "x"))` | `!ᵐ{m} (pe_addr (PELocalAt "x"))` | `type_move_place_instr` |
| `x.f` (`Field(Local x, f)`) | `pe_addr ((PEAt "x") .[off])` | `pe_addr ((PELocalAt "x") .[off])` | `PLocal n (PField L lb PHole la)` |
| `(*x).f`, `x: &mut S` stored (`Field(Deref(Load(Local x)), f)`) | `pe_addr ((PEAt "x") .*{Sₛ} .[off])` | `pe_addr ((PELocalAt "x") .*{Sₛ} .[off])` | `PLocal n (PUniq κ (PField …))` |
| `(*x).f`, `x` a value variable | `pe_addr ((PEVal "x") .*{Sₛ} .[off])` | unchanged | `PUniq κ (PField …)` (vplace) |
| `&x`, `&mut x` (`AddrOf(Local x)`) | `&ˢ/&ᵘ (pe_ptr (PEAt "x"))` | `&ˢ/&ᵘ (pe_ptr (PELocalAt "x"))` | `type_share_place_instr`, `type_borrow_place_instr` |
| `x = v` (`place_store`) | `pe_addr (PEAt "x") <-{m} v` | `pe_addr (PELocalAt "x") <-{m} v` | `type_write_place_instr` |
| `f(x)`, caller (`eval_argument`, `Return` store into `d`) | `let: "_a" := !ᶜ{m} (pe_addr (PEAt "x")) in letcall: "_v" := f ["_a"] in pe_addr (PEAt "d") <-{m'} "_v";; e` | the same with `PELocalAt` | `type_letcall_place` (`K`, `Kd` = `PLocal _ PHole`) |
| callee argument local | `let: xb := storage_live n a in pe_addr (PEAt xb) <-{m} va;; e` | `… pe_addr (PELocalAt xb) <-{m} va;; e` | `type_arg_local` |
| drop flag `f` | `!ᶜ{bool} (pe_addr (PEAt f))` | `!ᶜ{bool} (pe_addr (PELocalAt f))` | `type_dflag_read_instr` (`PLocal 1 PHole`) |
| `StorageLive(x)` / `StorageDead(x)` | `let: "x" := storage_live n a in …` / `drop_boxes lt "x";; storage_dead n a "x"` | unchanged: no place | `type_storage_dead_instr` |

`(*x)` loads the stored pointer from the checked address of the local:
`pe_load k pa (PELocal …) = Load Na1Ord (ptr_mty k) (pe_check (MkTuple ["x"; #true]))`. This
is MiniRust's `Load {source: Local x}` followed by its `Deref` with the `aligned`
computation (`PEPtr`). Today the same holds with the root `PEAt "x"`.

## 3. Options

### A. `pctx_place` emits `PELocal` at a `PLocal` step over a value root

```coq
| @GPOwn _ 𝔄' b _ K =>
    pctx_place K (if b then pe_lroot (syn_kind 𝔄') r else PEPtr 𝔄' r)
(* pe_lroot MKThin (PEVal e) = PELocalAt e; otherwise PEDeref k None r *)
```

- Printed: `pctx_place`, a new `pe_lroot` (matching on the root), `pctx_expr`/`pctx_ptr` (root
  `PELocalAt e`), the programs of §4.4. Rule statements unchanged.
- Proofs: the place expressions themselves change wherever a `GPOwn b` step meets a `PEVal`
  root. That includes internal lemmas generic in the flag, such as `place_fat.v`'s
  `PEDeref (syn_kind ℭ) (if ob then None else …) (PEVal (Load …))`, which would become
  `PELocal (MkTuple [Load …; #true])` at `ob = true`. Every `pe_wp`-level lemma that inducts
  over `K` (`pctx_obgown_pe_wp(_gen)`, `pctx_bptrs_pe_wp`, `pctx_sguards_pe_wp`,
  `wp_vroot_bframe_gptr`, …) gets a new sub-case at `GPOwn true`. With E (below) the
  programs stay equal, but `pe_wp` is a function of the place expression, not of the
  program, so the case analysis remains. 4–6 days.
- Not recommended: it changes a structural function to inspect its root, for a single use
  (the first step of a value-rooted context).

### B. Value-rooted places start with MiniRust's `Local` (`pctx_vplace`)

The root is chosen where it is known: a value-rooted context (`PctxVRoot K`) has a first
step, and only a first `PLocal` step is a MiniRust local. `pctx_place` is unchanged. §4
gives the details.

- Printed: new `pe_lroot`, `pctx_vplace`, `PELocalAt`. Changed definitions:
  `pctx_vexpr`, `pctx_vptr`, `pctx_expr`, `pctx_ptr`, `proj_place`. Changed programs:
  `type_arg_local`, `elaborated_drop`, `edrop` (`ECond`). `PEAt` is deleted (decision 5).
  Rule statements unchanged.
- Proofs: without E, every root lemma at the `PLocal` case (the vroot accessors
  `wp_vroot_bframe_*`, `wp_pctx_vbptrs*`, `vroot_bacc*`, the share and borrow roots) needs a
  bridge from the root `PEAt p` to `PELocalAt p` (a `pe_wp` congruence over `pctx_place` and
  a root lemma: `WP p {{…}}` gives `WP MkTuple [p; #true] {{…}}`). About 2–3 days. With E the
  bridge is one syntactic equation (§4.3): about 1 day.

### C. Rules parametrized by the root place expression

Every printed place rule gets a root place `r` and a premise relating it to `K` and `p`,
e.g. `pctx_root K p K' r` ("`K = PLocal n K'` and `r = PELocalAt p`, or `K' = K` and
`r = PEVal p`"). The program is `pe_addr (pctx_place K' r)`.

- Printed: about 40 rule statements (every rule with `pctx_vexpr`/`pctx_vptr`/`proj_place`:
  reads, moves, writes, memcpys, shares, borrows, reservations, union writes, cases,
  drop-flag rules, the calling convention, the borrow-droppable rules) gain the parameter
  and the premise. Every example supplies the root.
- It also covers other roots, as the internal two-part projection rules do today with
  `PELocal (pe_tres …)`. But no printed rule needs another root.
- Not recommended: large printed churn for a choice that the context already determines.

### D. A conversion rule between `PEDeref k None (PEVal p)` and `PELocal …`

A typing rule `typed_instr … e … → e ≈ e' → typed_instr … e' …` for programs that differ
in the root of a place. `typed_instr` is a WP of the given expression, so proving such a rule
means turning a WP of one expression into a WP of another. Iris has no general lemma for
this. The step counts differ: `let:` + `MkTuple` against `MkTuple`. A simulation through
`wp_unfold` with the state interpretation is possible but heavy, and the rule's premise
(an equivalence relation on programs with places inside) would be printed.

- Not recommended. With E the two programs are *equal*, so no conversion is needed.

### E. Make the two roots evaluate to the same program

The unchecked dereference (`ols = None`) uses its pointer once in each component (the flag
is the constant `#true`), so the `let: "d"` is not needed:

```coq
pe_deref_a k None e = MkTuple [ptr_addr k e; #true]
pe_deref_p k None e = MkTuple [e; #true]
```

Then `pe_place_a (PEAt e) = MkTuple [e; #true] = pe_place_a (PELocalAt e)`, the same for
`pe_place_p`, and by `pctx_place_cong` (both roots are not value roots):
`pe_addr (pctx_place K (PEAt e)) = pe_addr (pctx_place K (PELocalAt e))` for every `K`.
This is a syntactic equality of programs.

- Printed: the notations `pe_deref_a`/`pe_deref_p` (§4.1). `pe_wp` is unchanged: its
  `PEDeref` case does not mention the program.
- Proofs: `wp_pe_deref`, `pe_deref_body_subst`, `pe_deref_body_closed` (`place_expr.v`), and on
  `dyn-tails` the item list `deref_ctx k None b` of `pctx_ctx` and `pctx_ctx_eq`. ½ day.
- E alone already lets a real program be typed: rewrite with `pctx_vexpr_local`
  (`pctx_vexpr (PLocal n K) p = pe_addr (pctx_place K (PELocalAt p))`, by `pctx_place_cong`),
  then apply the rule. But the rules still print the root `PEDeref _ None (PEVal p)`, and the
  example convention (decision of 2026-12-19, second round: the rule's program and the
  example's are syntactically the same after the structural reduction of `pctx_place`)
  fails for examples written with `PELocalAt`. That is the fallback of decision 1.

### Other forms considered for the root expression

- A new constructor `PELocal e` whose argument is the pointer (`pe_place_a := MkTuple [e;
  #true]`), with the current evaluated root renamed (e.g. `PEPlace`). Programs would read
  `PELocal "x"`, closest to MiniRust's `Local(x)`. Cost: one more case in every function and
  induction over `place_expr` (`pe_wp`, `pe_wp_mono`, `pe_wp_fupd`, `pe_wp_thin`,
  `wp_pe_place`, `pe_closed`, `pe_pclosed`, `pe_subst`, `pe_kind`, the closedness lemmas), and
  the rename of the 36 internal `PELocal` sites. The notation `PELocalAt` gives the same
  reading with no new case (decision 2).
- Locals that hold the pair `[ptr; true]` (then `PELocal "x"`): contradicts "leave locals as
  they are". `storage_dead`, `drop_boxes` and the value roots would need `Proj 0`. Rejected.
- A separate root kind in the place contexts (a datatype of value-rooted contexts, with a
  local root that is not an `OwnPtrLty`): it changes the place types (`p ◁ₗown{n} lt` is
  `p ◁ₗ OwnPtrLty n lt`) and every function over `pctx`. Rejected.

## 4. The recommended design (B with E)

### 4.1 `place_expr.v`

```coq
(** MiniRust's [Deref]: the pointer [e] (of kind [k]: the pointer loaded from its place, or the
    value of a value root) and the flag [aligned] of its referent; the address of the referent
    ([pe_deref_a]) or the pointer ([pe_deref_p]). Unchecked ([None]): aligned, the pointer is
    used once. *)
Notation pe_deref_a k ols e :=
  (match ols with
   | None => MkTuple [ptr_addr k e; #true]
   | Some ls => let: "d" := e in MkTuple [ptr_addr k "d"; pe_aligned k (Some ls) "d"]
   end)%E.
Notation pe_deref_p k ols e :=
  (match ols with
   | None => MkTuple [e; #true]
   | Some ls => let: "d" := e in MkTuple ["d"; pe_aligned k (Some ls) "d"]
   end)%E.

(** MiniRust's [Local]: the place of the local whose allocation is at the thin pointer [e]
    ([Place { ptr, aligned: true }]). *)
Notation PELocalAt e := (PELocal (MkTuple [e; #true])).
```

Making these two `Definition`s (with the `match`) instead of notations is an implementation
detail (decision 7). The doc comment of `PELocal` gains "MiniRust's `Local` of a local at
`e` is `PELocalAt e`". `PEAt` is deleted (decision 5).

Internal: `pe_local_at e : pe_place_a (PEDeref MKThin None (PEVal e)) = pe_place_a
(PELocalAt e) ∧ pe_place_p (…) = pe_place_p (PELocalAt e)` (by `reflexivity`).

### 4.2 `lpath.v`

```coq
(** The root of the place of a local's allocation at the pointer [e] of kind [k]: MiniRust's
    [Local] for a thin pointer (a sized local); the unchecked dereference otherwise. *)
Definition pe_lroot (k: meta_kind) (e: expr) : place_expr :=
  if k is MKThin then PELocalAt e else PEDeref k None (PEVal e).

(** The place of the hole of a context rooted at the value [e]: a context whose first step is
    the allocation of a local ([PLocal]) is rooted at the local ([pe_lroot]), the others at
    the value itself ([PEVal]). *)
Definition pctx_vplace {𝔅 𝔄} (K: pctx 𝔅 𝔄) (e: expr) : place_expr :=
  match K with
  | @GPOwn _ 𝔄' true _ K' => pctx_place K' (pe_lroot (syn_kind 𝔄') e)
  | _ => pctx_place K (PEVal e)
  end.

Definition pctx_vexpr {𝔅 𝔄} (K: pctx 𝔅 𝔄) (e: expr) : expr := pe_addr (pctx_vplace K e).
Definition pctx_vptr {𝔅 𝔄} (K: pctx 𝔅 𝔄) (e: expr) : expr := pe_ptr (pctx_vplace K e).
Definition pctx_expr {𝔅 𝔄} (K: pctx 𝔅 𝔄) (e: expr) : expr := pe_addr (pctx_place K (PELocalAt e)).
Definition pctx_ptr {𝔅 𝔄} (K: pctx 𝔅 𝔄) (e: expr) : expr := pe_ptr (pctx_place K (PELocalAt e)).
Definition proj_place {ℭ 𝔅 𝔄} (K: pctx 𝔅 𝔄) (K': pctx ℭ 𝔅) (p: expr) : place_expr :=
  pctx_vplace (pctx_app K K') p.
```

- `pctx_place` is unchanged. Its `GPOwn true` arm (`PEDeref k None r`) still serves a local
  step that is not the first step (internal lemmas generic in the flag), and the unsized
  fallback of `pe_lroot` (decision 4).
- Boxes stay checked: `pctx_vplace (POwn n K) e = pctx_place (POwn n K) (PEVal e)`, a
  `PEPtr` of the value, as today. So do references (`PUniq`, `PShr`, `PResUniq`) and
  `drop_box_glue_fn` (`(PEVal "bx") .*{𝔄}`).
- `pctx_vexpr (PLocal n K) e = pctx_expr K e` holds by `reflexivity` for a sized local
  (`syn_kind 𝔄' = MKThin` computes). This is the equation of the oplace programs
  (`type_case_oplace_pshr`, `type_case_oplace_res`).
- With a concrete `K`, `cbn` reduces `pctx_vexpr (PLocal 8 (PField PL lb PHole la)) vx` to
  `pe_addr (PEField off MKThin (PELocalAt vx))`. `syn_kind` of a concrete sized type
  computes by its `match` (`gstructₛ _ false _` is `MKThin`), so the example convention of
  2026-12-19 holds with `PELocalAt`.

### 4.3 The equations the proofs use (internal)

```coq
Lemma pctx_vplace_prog {𝔅 𝔄} (K: pctx 𝔅 𝔄) e :
  pe_place_a (pctx_vplace K e) = pe_place_a (pctx_place K (PEVal e)) ∧
  pe_place_p (pctx_vplace K e) = pe_place_p (pctx_place K (PEVal e)).
(* destruct K; at GPOwn true: destruct (syn_kind 𝔄') eqn:Hk; MKThin: pctx_place_cong with
   pe_local_at; the others: reflexivity *)

Lemma pctx_vexpr_eq K e : pctx_vexpr K e = pe_addr (pctx_place K (PEVal e)).
Lemma pctx_vptr_eq K e : pctx_vptr K e = pe_ptr (pctx_place K (PEVal e)).
Lemma pctx_expr_eq K e : pctx_expr K e = pe_addr (pctx_place K (PEDeref MKThin None (PEVal e))).
Lemma pe_addr_proj_place_eq K K' p :
  pe_addr (proj_place K K' p) = pe_addr (pctx_place (pctx_app K K') (PEVal p)).   (* and pe_ptr *)
```

These hold for every `K`, with no `PctxVRoot` or sizedness premise: the fallback of
`pe_lroot` is the old root. So every existing proof keeps its argument. Where a proof unfolds
`pctx_vexpr`/`pctx_vptr`/`pctx_expr`/`proj_place` (20 sites: `place_proj_rules.v` 6,
`place_read.v` 4, `place_pshr.v` 3, `place_res_case.v` 3, `lpath.v` 2, `place_share.v` 1,
`place_write.v` 1), or applies a lemma whose conclusion is written with the unfolded old body
to a goal at an abstract `K` (by delta conversion today), it rewrites with these equations
first. Statements of internal lemmas written with `pctx_vexpr` keep their form.
`proj_place_eq` (`proj_place K K' p = pctx_place K' (pctx_place K (PEVal p))`) becomes an
equation of programs (`pe_addr`/`pe_ptr` of both sides), through `pctx_vplace_prog`.
`pctx_vroot_nonval`, `proj_place_actx`, `proj_place_pctx` follow. The `pe_wp`-level lemmas
are unchanged: they stay stated at `pctx_place K (PEVal e)`, and their WP conclusions are
about programs, which are equal.

The tactics of `tyapply.v` (`pe_simpl_subst`, `solve_closed_pe`) handle `pctx_vexpr` and the
places. They need `pctx_vplace` and `pe_lroot` in their unfolding lists. `pe_subst` already
substitutes inside `PELocal`. A substituted `PELocalAt "x"` is `PELocalAt vx`, the form of
the rule after `cbn`.

### 4.4 Printed programs

- `type_arg_local`: `(let: xb := storage_live n a in pe_addr (PELocalAt xb) <-{ty_mty ty} va;; e)`.
  Its proof (`call_conv.v`: `pctx_vexpr (PLocal n PHole) vx = pe_addr (PEAt vx) := eq_refl`)
  becomes `… = pe_addr (PELocalAt vx) := eq_refl`.
- `elaborated_drop`: `edrop t (pe_lroot (syn_kind 𝔄) p) kn (Some (of_val ku))`. The typing
  lemmas relate it to `pctx_vexpr (PLocal n K) p`, which is
  `pe_addr (pctx_place K (pe_lroot …))` by definition. The `edrop` steps (`PEField`,
  `PEDowncast`, `PEPtr` of a box) and `edrop_call` (`pe_ptr r`) are unchanged.
- `edrop`, case `ECond`: `!ᶜ{syn_mty boolₛ} (pe_addr (PELocalAt f))`
  (`= pctx_vexpr (PLocal 1 PHole) f` by `reflexivity`).
- The drop-flag rules (`type_dflag_read_instr`, `type_dflag_write_instr`, `type_if_dflag(_known)`,
  `type_if_maybe_moved`) and `type_case_oplace_res_view(_sumany)` use `pctx_vexpr (PLocal …)`.
  Their statements are unchanged and their programs reduce to `PELocalAt` roots.
- The "Translation to MiniRust" paragraph, **Locals** and **Places and accesses**: "the
  places of the typing rules are rooted at MiniRust's `Local` of the local (`PELocalAt p`:
  `PELocal (MkTuple [p; #true])`, `Place { ptr, aligned: true }`; `pctx_vplace` at the local
  step `PLocal`)". The entries `place_expr` (doc of `PELocal`), `PEAt` (deleted), `PELocalAt`,
  `pe_lroot`, `pctx_vplace`, `pctx_vexpr`, `pctx_vptr`, `pctx_expr`, `pctx_place` (comment:
  "`PEAt` for a sized local" goes), `proj_place`, `PLocal` ("MiniRust's `Local`: the root
  `PELocalAt` of a value-rooted place, `pctx_vplace`").

### 4.5 What does not change

- Rule statements: every rule stated through `pctx_vexpr`/`pctx_vptr`/`pctx_expr`/`proj_place`
  keeps its text, about 40 printed rules. The place types keep the pointer value `p` as
  their root (`p ◁ₗ pctx_plug K lt`, `K = PLocal n K'`). `pctx_get`, `pctx_plug`, the paths
  and `PctxVRoot` are unchanged.
- `pe_wp`, `pe_addr`, `pe_ptr`, `pe_check`, `pe_load`, `pctx_place`, `pctx_mflag`.
- The internal two-part projection rules. They root the second part at the evaluated pair
  `PELocal (pe_tres true m l pm)` (a value), at any flag `m`. That is a different root from a
  local's `PELocalAt p` (an expression). Both are the same constructor in its documented
  meaning, "a place given by its evaluation".

## 5. Interactions

- **storage_live / storage_dead.** `storage_live n a` returns the pointer, as now.
  `storage_dead n a p` and `drop_boxes lt p` take the pointer, not a place: MiniRust's
  `StorageDead(x)` names the local, and VerusBelt passes the pointer the variable holds.
  Unchanged. A dead local: MiniRust's `Local` raises UB on a dead local. In VerusBelt the
  access through `PELocalAt p` after `storage_dead` is stuck at the `Load`/`Store` of a
  freed location. The paragraph keeps saying this.
- **Calling convention.** `type_letcall_place` is stated with `pctx_vexpr K p` and
  `pctx_vexpr Kd d`, so it takes `PELocalAt` roots at `K = PLocal _ _` with no change.
  `type_arg_local`'s program changes (§4.4).
- **PLocal against POwn.** Only a first `PLocal` step becomes `PELocalAt`. Box roots stay
  `PEVal` with the checked `PEPtr`, and so do boxes below other steps. The borrow-droppable
  rules, stated at `GPOwn b n K` (`pctx_vptr (GPOwn b n K) p`), get the local root for
  `b = true` and the checked box for `b = false`. `drop_box_glue_fn` is a box.
- **Alignment flags.** `PELocalAt p` carries the literal `#true` (MiniRust's `aligned: true`);
  the access check `pe_check` is unchanged. A dereference below the local (`PEPtr`) is
  checked as now.
- **dyn-tails (branch `dyn-tails`).** `PETail` and the metadata argument (`struct_goff … pm`,
  `drop_boxes lt e em`) do not meet the root: a local is sized, so `pctx_mflag K' false =
  false` below it (`pctx_mflag_sized`). Its root is needed at its address, or at
  `pctx_mflag PHole true = true` for `&x`, where a thin `PELocalAt` serves both flags. E
  changes `deref_ctx k None b` in `pctx_ctx` (the `GPOwn` arm with `bl = true`). The items
  `[pe_check_ctx; LoadCtx …; LetCtx "d" …]` become `[pe_check_ctx; LoadCtx …;
  MkTupleCtx [] [#true]]`, plus `UnOpCtx ThinPtrOp` for a wide address. `pctx_ctx_eq` is
  re-proved for that case. So E is implemented after `dyn-tails` merges (decision 8).
- **shr-fold (`design_docs/shr-fold-design.md`).** Its generalized rules are stated at
  `PctxVRoot K` with `pctx_vexpr`/`pctx_vptr` or without programs. They get the local root
  with no change. The owned-root `tctx_*_oplace_*` forms have no programs. Independent;
  either order.
- **slice-unfold (`design_docs/slice-unfold-design.md`).** Index places on a local array are
  `PLocal n (PAsSlice … (PConcatL/R … (PElem …)))`. Only the root changes, and the index
  paths (`px_cnt`, `px_expr`) are unchanged. Independent.
- **Two-phase borrows.** The reservation's pointer is `pctx_vptr K p`: unchanged statement.
- **Elaborated drop / MaybeMoved / drop flags.** §4.4. The flag locals are `PELocalAt f`.
- **B1 (validity of safe pointers), queued byte liveness.** No interaction: the root
  evaluates the same value.

## 6. Examples

- 110 occurrences of `PEAt` in 30 example files (`joins_lft.v` 17, `array_move_reassign.v` 9,
  `maybe_moved_p3.v` 8, `call_conv.v` 8, `maybe_moved.v` 7, `sum_any_uniq_p3.v` 6,
  `sum_any_p3.v` 5, `place_res.v` 5, …). All of them are locals (`PEAt "x"`, `PEAt vx`, inside
  local notations such as `pl_L x`, `x_snd x`, `e_l0 vx`). Mechanical rewrite
  `PEAt` → `PELocalAt`, a `sed` over the example directory. The example proofs apply the
  rules at `PLocal n K` and need nothing else after `cbn` (§4.2).
- Example proofs that state programs by `eq_refl` against `PEAt` (as `call_conv.v`'s `Hv`)
  follow the same rewrite.
- Without the rewrite, an example written with `PEAt` would still be typable by conversion:
  the programs are equal by E. But unification would have to unfold `pe_addr` to see it, and
  the convention of 2026-12-19 asks for the rule's form. So all 110 are rewritten.
- `box_slice.v` and the other box examples use `POwn` and `PEVal`: unchanged.

## 7. Stages and effort

| stage | content | files | effort |
|---|---|---|---|
| 1 (E) | `pe_deref_a`/`pe_deref_p` unchecked case without `let`; `wp_pe_deref`, `pe_deref_body_subst`, `pe_deref_body_closed`; `pe_local_at`; `PELocalAt`; on top of `dyn-tails`: `deref_ctx` None, `pctx_ctx_eq` | `place_expr.v`, `lpath.v` | ½ day + build |
| 2 (B) | `pe_lroot`, `pctx_vplace`, the new `pctx_vexpr`/`pctx_vptr`/`pctx_expr`/`pctx_ptr`/`proj_place`; equations of §4.3; the failing proofs rewrite with them (the 20 unfold sites plus the delta-conversion sites the build reports, expected in `pctx_acc.v`, `place_read.v`, `place_pshr.v`, `place_fat.v`, `place_proj_rules.v`, `place_share(_comp).v`, `place_write.v`, `place_memcpy.v`, `place_res_case.v`, `elaborated_drop.v`); `tyapply.v` tactics | about 15 library files | 1–1½ days + builds |
| 3 | printed programs (`type_arg_local`, `elaborated_drop`, `edrop`); delete `PEAt`; examples (110 sites, `sed`); `interface.md` regeneration, manifest entries (`PELocalAt`, `pe_lroot`, `pctx_vplace`), "Translation to MiniRust", `place-expressions.md` §4.3–4.4 | `call_conv.v`, `elaborated_drop.v`, 30 examples, docs | 1 day + full build |

Total about 3 days, dominated by builds (`make -j16`, the memory guard). One branch, one merge
at the end. Risks:

- Runaway unifications where a lemma about `PEVal` roots is `apply`'d inside a `GPOwn` case:
  the `vroot_bacc_own` pattern of the ninth B5 session. Locate them with the temporary
  `Set Default Timeout` and fix them with the §4.3 rewrite.
- `cbn` of `pctx_vplace` in examples at types whose `syn_kind` does not reduce without
  unfolding a `Local Definition`. `cbn` unfolds them, but if one does not, a `rewrite`
  with a per-example kind lemma does.

## 8. Open decisions

1. **Approach.**
   (a) B with E (§4): rule statements unchanged; `pctx_vexpr` produces `PELocalAt` at a local;
   proofs through one equation; about 3 days.
   (b) E only: the smallest change (½ day plus examples); a real program is typed after
   `rewrite pctx_vexpr_local`; the rules keep printing `PEDeref _ None (PEVal p)`.
   (c) A with E: `pctx_place` inspects its root; 4–6 days.
   (d) C: about 40 printed rule statements gain a root parameter.
   (e) D: a program-conversion rule; not viable without heavy WP simulation.
   **Recommendation: (a).**
2. **The root expression of a local.**
   (a) `PELocal (MkTuple [p; #true])`, the existing constructor with MiniRust's
   `Place { ptr, aligned: true }` spelled out, behind a notation.
   (b) A new constructor `PELocal e` (pointer) and a rename of the evaluated root (`PEPlace`);
   one more case everywhere.
   (c) Locals hold the pair; rejected.
   **Recommendation: (a).**
3. **Name of the notation.** (a) `PELocalAt e`. (b) `PEVar e`. (c) No notation:
   `PELocal (MkTuple [e; #true])` written out, longer in every example. **Recommendation:
   (a)**: it says "the local at `e`" and keeps `PELocal` visible.
4. **A `PLocal` step whose referent is unsized** (`syn_kind 𝔄' ≠ MKThin`, which no MiniRust
   local is). (a) `pe_lroot` falls back to `PEDeref k None (PEVal e)`, as today, so that
   `pctx_vexpr_eq` holds for every `K`. (b) Forbid it: the instance `PctxVRoot (GPOwn b n K)`
   requires `b = true → syn_kind 𝔄' = MKThin`, a printed premise. That form is used by no
   example today (`box_slice.v` uses `POwn`), but generic rules would carry the premise.
   (c) `PELocalAt` for every kind: wrong at the address flag of a wide pointer. **Recommendation:
   (a).**
5. **`PEAt`.** (a) Delete it: every use is a local and becomes `PELocalAt`. The internal
   statements that need the old root write `PEDeref MKThin None (PEVal e)`. (b) Keep it as a
   printed notation equal in program to `PELocalAt`. **Recommendation: (a)**: two names for
   one MiniRust place would remain otherwise.
6. **`proj_place` and `elaborated_drop`.** (a) Both through the local root (`pctx_vplace`,
   `pe_lroot`), so projections from a local and the drop of a local are written with
   `PELocalAt`. (b) Keep `PEVal`/`PEDeref … None`; their programs are equal by E, but
   examples would have to use the old root there. **Recommendation: (a).**
7. **Form of `pe_deref_a`/`pe_deref_p`.** (a) Notations with the `match` on `ols` (§4.1). (b)
   `Definition`s. (c) Keep the `let` and define `PELocalAt e := PELocal (let: "d" := e in
   MkTuple ["d"; #true])`. That needs no change to the dereference and no `dyn-tails`
   coordination, but the local's MiniRust place gets a spurious `let`. **Recommendation: (a)**
   (the closest to MiniRust's `Local`; (c) is the fallback if `dyn-tails` stays unmerged
   for long).
8. **Order.** (a) After `dyn-tails` merges, before or after shr-fold (independent). (b) Now,
   with (7c), so as not to wait. **Recommendation: (a).**
9. **Printing the equations.** (a) `pctx_vexpr_eq` and its siblings stay internal (proof
   plumbing). (b) Print `pctx_vexpr_eq` as the statement that the local root and the old
   unchecked root give the same program. **Recommendation: (a)**: the printed definitions
   already say what the programs are.
10. **Value variables.** (a) A MiniRust local whose address is never taken stays a value
    variable (`PEVal "x"` when it is a pointer that is dereferenced); only allocation-backed
    locals are `PELocalAt` (the existing translation). (b) Every MiniRust local is an
    allocation and a `PELocalAt` place (then every operand read is a place read and the
    examples grow). **Recommendation: (a).**
