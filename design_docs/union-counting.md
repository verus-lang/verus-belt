# Union places with counting permissions (`union-counting`)

Status: **design only**. Branch `union-counting-design`, from `union-places` at `e738875b`. No
`.v` file was changed and nothing was built. Paths are relative to `src/lambda_verus/typing/`
unless stated otherwise; line numbers are those of `e738875b`. Claims marked *(expected)* were
not checked against a proof. Background: `design_docs/union-places.md` (the redesign, "UP"),
`design_docs/union-places-handover.md` (decisions 1–51, "UP-dN").

The user's proposal (2026-12-05), summarized:

> Replace fractional permissions with counting permissions. The unfolded union place keeps a
> counter matching the number of valid fields. Each valid field stores a read-only points-to
> associated with the counter, per byte. When the count is 1, the read-only points-tos can be
> exchanged for the full points-tos. The counter also tracks which bytes have been made
> exclusive (whatever is currently `UniqBlocked` / being written); when that list is empty the
> counter can be increased. Writes (`PctxUExcl`) and `&mut` exchange; reads and shares always
> have the read-only points-to, which guards the points-to; adding or invalidating a valid field
> needs nothing exclusive, and may move the counter away from 1.

The target program (allowed by Rust, not typable on `union-places`):

```rust
union U { a: (u32, u32), b: u32 }      // repr(C): a = [0,8), a.0 = [0,4), a.1 = [4,8), b = [0,4)
let x = &u.a.0; let y = &u.b; /* end y */ let z = &mut u.a.1; /* end x */ /* end z */
```

Revision 3 (2026-12-05): nested unions (§5.9, D16, D17).

Revision 2 (2026-12-05, user feedback): one branch on top of `union-places`, one merge at the
end (§8.2, D11); (I) at cell fields by forgetting the cells (§5.7, D8); nested cells (§5.8).

Contents: 0 Summary · 1 Why union-places fails · 2 The resource · 3 The place interpretation ·
4 Rules · 5 Walkthroughs (5.7 invalidating a cell field, 5.8 nested cells, 5.9 nested unions) · 6 Soundness risks · 7 Public statement changes · 8 Migration, stages,
estimate · 9 Decisions.

---

## 0. Summary

- **What really matters is not "counting vs fractions".** The example needs two things that
  `union-places` lacks: (i) the read-only resource must live **inside arbitrary field subtrees**
  (`a` is a struct whose `a.0` is shared while `a.1` is later mutably borrowed), not only at
  leaf children of the node (pool mode); (ii) the exchange to the full points-to must be **per
  byte**, so that `a.1` can become exclusive while `a.0` is still lent. Counting (as proposed)
  is the better fit than fractions for both: the count of each byte is computed from the place
  type (no existential fractions), and the node's counter is the reserve from which new
  read-only tokens are issued without touching the other fields.
- **Resource.** Per unfolded union node one Leaf storage instance `γ` (a variant of
  `guarding/lib/counting.v` keyed by location, with the byte value in agreement). For each plain
  byte of the union that is not exclusive, the node holds the *counter* `vc_counter γ ℓ b n`
  where `n` is the number of valid fields covering `ℓ`; each valid field holds one *token*
  `vc_ref γ ℓ b` per byte of its range. Tokens guard `ℓ ↦b [b]`; counter `1` + its token gives
  the points-to back (exchange); counter `n` + `n` tokens gives it back (fold). Exclusive bytes
  are those with no counter, and they are exactly the bytes of the exclusive leaves
  (`UniqBlocked`/`RsvBlocked`/`DropBlocked`) of the children, which hold the real points-to.
  No new kind of RA is needed beyond a keyed counting protocol with value agreement (§2.1).
- **Byte backend.** Every child of an unfolded union is interpreted at a *byte backend*
  `bk = γ :: bk₀`: wherever the ordinary interpretation owns a plain byte of the region
  (`gfb`), it owns the token of `γ` for it instead. Exclusive leaves ignore the backend (real
  bytes). Nested unions push their own `γ'`; a pointer step starts a new region at `[]`. The
  ordinary interpretation is the backend `[]`, so existing statements keep their form (§2.2,
  §3.1).
- **One mode.** `UnionLty UL tyl lts` loses its `ushr` flag; pool mode, focus/passive roles,
  `NoCellL` sibling conditions, the classical case split of UP-d14 and `hole_keep`/`hole_ucond`
  all go. `PUnionF` carries its siblings as **place types** (`hlist (option lty)`), as
  `GPField` does. Field shares at independent lifetimes, reads and moves next to shared or
  mutably borrowed fields, and the example are the **generic** rules at the hole of
  `K ∘ PUnionF i`.
- **Two kinds of access.** A *shared* access (read, move, share, reshare, unblock of a shared
  leaf, byte-preserving conversions) sees the hole at its token backend. An *exclusive* access
  (write, memcpy-into, `&mut`, two-phase, droppable borrow, unblock of an exclusive leaf) converts
  the hole to the backend `[]` by exchanging its tokens with the counters of every enclosing
  `PUnionF` frame of the region (count 1 there, by `PctxUExcl K`, or by the exclusivity of the
  leaf for unblocks), so the existing rule proofs see a real hole; the closer converts back.
  `PctxUExcl` stays the write/`&mut` condition (field level); a byte-level refinement is an
  option (D6).
- **Public statements.** Versus `union-places`: the flag disappears from every union statement;
  the 6 pool rules are deleted (subsumed by generic rules); the `b = false` conjuncts of
  `lty_uknode`/`lty_shrinb`/`lty_forget` go; the wf disjunct `(ults_nsome … <=? 1) = true ∨ NoCellL`
  of (U) and the view unfold goes; `NoCell (𝔄l !!ₗ i)` of U-6/(W0) and `NoCell (𝔄l !!ₗ j)` of (I)/(IL) go; UP-d26's restriction of
  `lty_no_opened` goes; `hole_keep` in `tctx_oplace_change_fhole` reverts to memory-model's
  `hole_cond None`; `PUnionF`'s siblings change type. All are weaker premises or deletions, except
  the `PUnionF`/`UnionLty` constructor shapes (§7).
- **Cost.** 28–41 working days (stages P1–P3, C0–C5, §8.3); the threading of the byte backend through the
  interpretation (≈2100 occurrences of byte-owning predicates) and the exclusive accessor are the
  high-risk parts (§8). Plan (revision 2, user decision): everything stays on one branch built on
  `union-places`, with one merge into memory-model at the end; the pool rules are deleted before
  the merge, so they never reach memory-model. The 2–3 day ad-hoc alternative of §8.4 types the
  example only (not `&u.b` outliving `x`).
- **Cells (revision 2).** (I) at a field holding cells needs no `NoCell`: the cells are forgotten
  (`gcont_forget`, as `type_forget_place_instr` already does) and their label bytes become plain
  bytes (§5.7, D8). Nested cells are checked in §5.8: cells anywhere inside a field work; the one
  restriction is value-level (a field holding a cell is apart from every other valid field over its
  whole range, `union_fok`).

## 1. Why union-places cannot type the example

1. `x = &u.a.0`: `u` is unfolded (U) at `a` and `b`, `a` is unfolded into a struct, `a.0` is
   shared by the generic share rule. `a` is now a byte owner (not `OfTy`), so it is the *focus*.
2. `y = &u.b`: entering `b` needs a `PUnionF … 1 …` step whose siblings are **types**
   (`os : hlist (option type)`): the sibling `a` is a struct place, so there is no context.
   Pool mode (`type_share_union_field_instr`) needs all children to be leaves (`ults_ofty`), and
   `a`'s deep share forbids that. The bytes of `a.0` are lent to `α` inside a standard
   shared-blocked leaf (real bytes in the borrow), so they cannot be put into a pool afterwards.
3. Even with `y` typed, `z = &mut u.a.1` needs focus mode (`PctxUExcl`), but leaving pool mode
   needs every lent fraction back, and `x` keeps one.

The root cause is that a lent resource cannot be changed while lent: whatever `a.0` lends at
step 1 must already be the read-only resource that step 2 needs. Hence *always* read-only
resources inside union fields, from the unfold on.

## 2. The resource

### 2.1 A keyed counting protocol with value agreement (`guarding/lib/vcounting.v`, new)

`counting.v` (Leaf thesis §4.5.4, lifted to keys) almost fits: `cnt_counter γ k n` (`n`
references out), `cnt_ref γ k`, deposit/withdraw at `0`, `cnt_issue`, and both guard `▷ R k`.
Two things are missing: agreement of the byte value between a counter and a token at the same
location, and batched guards (Leaf guards do not combine over `∗`: guard.v:770, the
counterexample of the extended Leaf paper). Keying by `(ℓ, b)` would give "agreement by key" but
no lemma `counter ℓ b ∗ ref ℓ b' ⊢ ⌜b = b'⌝`; closers would then need a "same bytes" premise
again (`hole_keep`, UP-d23). So a small variant, same protocol pattern as counting.v:

```coq
(* Protocol monoid: per key k, a value in agreement and a counting state; one counter per key. *)
Inductive vco V := VRefs (n: nat) (v: option (agree V)) | VCounter (z: Z) (v: agree V) | VBot.
  (* VCounter ⋅ VCounter = VBot; VRefs n v ⋅ VCounter z w = VCounter (z - n) (v ⋅ w) …
     sp_inv: no VBot, agreement valid, VRefs n _ only with n = 0, VCounter z _ only with z = 0.
     interp: one copy of R k v per counter. *)

vc_sto     γ (R: K → V → iProp Σ)                         (* persistent *)
vc_counter γ k v (n: nat)                                  (* n tokens out *)
vc_ref     γ k v
vc_refs    γ (m: gmap K V) := [∗ map] k ↦ v ∈ m, vc_ref γ k v

vc_alloc    : ⊢ |={E}=> ∃ γ, ⌜γ ∈ ↑N⌝ ∗ vc_sto γ R
vc_deposit  : vc_sto γ R ⊢ R k v ={{[γ]}}=∗ vc_counter γ k v 0
vc_withdraw : vc_sto γ R ⊢ vc_counter γ k v 0 ={{[γ]}}=∗ ▷ R k v
vc_issue    : vc_counter γ k v n ⊣⊢ vc_counter γ k v (S n) ∗ vc_ref γ k v
vc_agree    : vc_counter γ k v n ∗ vc_ref γ k v' ⊢ ⌜v = v'⌝      (sp_own_op + sp_own_valid)
vc_ref_agree: vc_ref γ k v ∗ vc_ref γ k v' ⊢ ⌜v = v'⌝
vc_ref_pos  : vc_counter γ k v n ∗ vc_ref γ k v ⊢ ⌜1 ≤ n⌝
vc_counter_excl : vc_counter γ k v n ∗ vc_counter γ k v' n' ⊢ False
vc_refs_guard     : vc_sto γ R ⊢ vc_refs γ m &&{{[γ]}}&&> ▷ [∗ map] k ↦ v ∈ m, R k v
vc_counters_guard : (the same for a map of counters at any counts)
```

Derived laws used by the union node (per plain byte `ℓ`, value `b`):
- **exchange**: `vc_counter γ ℓ b 1 ∗ vc_ref γ ℓ b ={{[γ]}}=∗ ▷ R ℓ b` (issue backwards, withdraw);
- **return**: `R ℓ b' ={{[γ]}}=∗ vc_counter γ ℓ b' 1 ∗ vc_ref γ ℓ b'` (deposit, issue): the new
  value is free, which is how a write or the end of a `&mut` updates the byte;
- **fold**: `vc_counter γ ℓ b n ∗ n × vc_ref γ ℓ b ={{[γ]}}=∗ ▷ R ℓ b`;
- **add/remove a field**: `vc_issue` in either direction; the counter never has to be `1`.

**As implemented (stage C0, `guarding/lib/vcounting.v`; see the handover, decision 8).** The
deposit above is unprovable with one counter per key and value agreement: a storage-protocol
deposit must be valid next to every frame, and the frame may already hold a counter of the key
(two counters) or a reference at another value (agreement). So the counter of a key is
exclusive from allocation on, and may be *empty*:

```coq
Inductive vco V := VUnit | VRefs (n: nat) (v: V) | VCnt (z: Z) (o: option V) | VBot.
  (* VRefs n v: S n references; VCnt z o: the counter storing o, z = its count minus the
     references combined; VCnt ⋅ VCnt = VBot; refs agree with each other and with Some v;
     refs ⋅ VCnt _ None = VBot. inv: VUnit or VCnt 0 _. interp: one R k v per VCnt _ (Some v). *)
vc_empty   γ k                                          (* the counter, storing nothing *)
vc_counter γ k v n     vc_ref γ k v     vc_refn γ k v n := [∗] replicate n (vc_ref γ k v)

vc_alloc    : NoDup ks → ⊢ |={E}=> ∃ γ, ⌜γ ∈ ↑N⌝ ∗ vc_sto γ R ∗ [∗ list] k ∈ ks, vc_empty γ k
vc_deposit  : vc_sto γ R ⊢ vc_empty γ k ∗ R k v ={{[γ]}}=∗ vc_counter γ k v 0
vc_withdraw : vc_sto γ R ⊢ vc_counter γ k v 0 ={{[γ]}}=∗ vc_empty γ k ∗ ▷ R k v
vc_exchange : vc_sto γ R ⊢ vc_counter γ k v 1 ∗ vc_ref γ k v ={{[γ]}}=∗ vc_empty γ k ∗ ▷ R k v
vc_return   : vc_sto γ R ⊢ vc_empty γ k ∗ R k v ={{[γ]}}=∗ vc_counter γ k v 1 ∗ vc_ref γ k v
vc_fold     : vc_sto γ R ⊢ vc_counter γ k v n ∗ vc_refn γ k v n ={{[γ]}}=∗ vc_empty γ k ∗ ▷ R k v
vc_empty_ref, vc_empty_counter, vc_empty_excl : … ⊢ False
vc_refs_guard     : NoDup kvs.*1 → vc_sto γ R ⊢ ([∗ list] kv ∈ kvs, vc_ref γ kv.1 kv.2)
                      &&{{[γ]}}&&> ▷ [∗ list] kv ∈ kvs, R kv.1 kv.2
vc_counters_guard : (the same for counters, kvns : list (K * V * nat))
```

Batches are lists of distinct keys (not maps). Consequence for the node (§3.2): an exclusive
byte (`k ∈ X`) and a label position hold the node's `vc_empty γ (l +ₗ k)` instead of `True`
(`bkcnt γ ℓ (inl _) n := vc_empty γ ℓ`, `typing/bytes_backend.v`); the instance is allocated
with an empty counter per byte of the union (`bk_alloc`). The empty counter also gives "no
token is out" at an exclusive byte (`vc_empty_ref`) for free.

Cost: about 250 lines, a copy of counting.v's proofs with the agreement component. `vc_refs_guard`
is `sp_guard` at the batched element (the interpretation contains one copy per key), as in
`cnt_guard_gen`. Alternatives: (a) counting.v keyed by `(ℓ, b)` plus a pure "children agree
with the node" invariant (no new file, but `hole_keep`-style premises stay in non-exclusive
closers); (b) per-byte `frac_*` storages: no reserve at the node, so a new field cannot get a
share of bytes whose fraction is lent (D2).

**No extra "exclusive-set authority".** An exclusive byte is one for which the node holds no
counter; which bytes those are is computed from the place type (`lty_excl`, §3.2). An RA
authority `● X` with fragments held by exclusive leaves was considered: it does not avoid the
node's involvement when an exclusive leaf ends (its counter has to come back to the node either
way), and it makes `X` non-syntactic, so the rules that issue tokens would need to read it from
a resource (D7).

### 2.2 Byte backends

```coq
Definition bkend := list gname.          (* [] : real bytes; γ :: bk : tokens of γ, stored at bk *)

Fixpoint bkb (bk: bkend) (ℓ: thin_ptr) (b: abyte) : iProp Σ :=
  match bk with [] => ℓ ↦b [b] | γ :: _ => vc_ref γ ℓ b end.
Fixpoint bk_wf (bk: bkend) : iProp Σ :=           (* persistent: the storages of the stack *)
  match bk with [] => True | γ :: bk' => vc_sto γ (bkb bk') ∗ bk_wf bk' end.

bkfb bk ℓ (fb: fbyte) := match fb with inl _ => True | inr b => bkb bk ℓ b end     (* = gfb at [] *)
bkfbytes bk ℓ fbs := [∗ list] k ↦ fb ∈ fbs, bkfb bk (ℓ +ₗ k) fb                    (* = gfbytes at [] *)
bytes_frz_b bk ty ℓ x fbs := bytes_frz ty ℓ x fbs with gfbytes replaced by bkfbytes bk  (* gcells kept *)
```

- **Guard to the real bytes** *(expected)*: `bk_wf bk ⊢ bkfbytes bk ℓ fbs &&{↑NllftG}&&> gfbytes ℓ fbs`,
  by induction on `bk`: `vc_refs_guard` at `γ`, mask weakening (`γ ∈ ↑NllftG` at allocation),
  `guards_remove_later_rhs` (`bkb` is timeless: `↦b` and `sp_own` are), `guards_transitive`.
  The later count stays 0, so a token-backed shared leaf has the same `bytes_xgrd … 1 …` as today.
- **As implemented (C0, `typing/bytes_backend.v`).** `bk_wf (γ :: bk) := ⌜γ ∈ ↑bkN⌝ ∗
  vc_sto γ (bkb bk) ∗ bk_wf bk` with `bkN := NllftG .@ "bkend"`; the guard is
  `bkfbytes_guard : ↑bkN ⊆ E → bk_wf bk ⊢ bkfbytes bk l fbs &&{E}&&> gfbytes l fbs` (one level:
  `bkfbytes_guard_step`, mask `{[γ]}`). There is no guard `bytes_frz_b bk … &&> bytes_frz …`
  (it would frame `gcells`); leaves combine the byte guard with their `gcells` as described below.
- **Batched guards only.** The tokens of a range are one storage element (`vc_refs γ m`), so one
  guard covers a field. Guards of *different* parts of an owner are combined only when the
  target is a point proposition (`guards_and_point`, guard.v:1312: byte points-tos and `gcells`
  are `own`s), and pure parts by `guards_include_pers`; no framing lemma is assumed.
- **Cells.** `gcells` (move rights of cells) are never deposited: a leaf holds them directly at
  any backend (nested cells too, §5.8). Label bytes (`inl g`) have no token (`bkfb bk ℓ (inl _) = True`, as `gfb`). A cell
  entry (any valid entry whose value embeds a cell) is apart from every other valid entry over its
  whole field range (`union_fok`/`uentry_okb`/`fields_apart`, prophecy/syn_type.v:1006–1031), so
  all plain bytes of a cell-carrying field have count ≤ 1 (§5.8 N7), and a shared
  cell field's guard is that of its own `gcells` (weakened from the lender) plus its token-backed
  plain bytes (none for a `PCell`, whose bytes are labels).
- **Exact bytes, pins, `prfn_bmask`.** The backend changes **only who owns the bytes**, not byte
  trees, refinements, masks or pins: a token-backed `OfTy` or shared-blocked leaf has the
  constant tree of today. So `bown_obs.v`, `bmask_plug.v`, `pctx_tree.v` observations are
  backend-generic except at the union node itself (§3.2).
- **Later credits.** Deposit and withdraw are updates at `{[γ]}`; withdraw yields `▷ R`, and
  `R = bkb bk` is timeless, so no credit is spent. A nested chain of depth `d` costs nothing
  either (each level is a 0-later guard after `guards_remove_later_rhs`).
- **`inv` flag.** Unchanged: `false` at the fields of unions (`pctx_hinv`). It could be
  inherited now (moved-out fields keep their tokens, the bytes do not change), but nothing gains
  from it (UP D10).

### 2.3 Per byte or per field?

**Per byte is needed.** In the example `a.1` must become exclusive while `a.0` (same field `a`)
is lent: a per-field counter would have to exchange all of `a`. Per byte also gives the
user's "the counter can be increased when nothing is exclusive" at the right granularity: a
token for `ℓ` can be issued whenever `ℓ` has a counter, whatever other bytes are exclusive.

**Writing bytes covered by no other valid field.** Yes, semantically: the count is per byte, so
an exclusive access only needs count 1 *at the hole's bytes*. With `U { a: (u8, u32), b: u8 }`
(repr(C), `a.1` at `[4,8)`, `b` at `[0,1)`) a write to `u.a.1` while `b` is valid is sound. The
typing condition would be a layout-computed `PctxUExclB K` (every valid sibling of every
`PUnionF` step of the region is disjoint from the hole's byte range; offsets and sizes are
computable: `union_offset`, `pctx_hole_offset`, `syn_bsize`). This is **more permissive than Rust**
(rustc treats all fields of a union as overlapping), which is fine for soundness. Recommendation:
keep the field-level `PctxUExcl` now (no new premise, existing instances), add `PctxUExclB` as a
disjunct later if an example needs it (D6). In the example's layout, `b = [0,4)` does not overlap
`a.1 = [4,8)`, so with `PctxUExclB` no invalidation step is needed (§5.1).

## 3. The place interpretation

### 3.1 The backend parameter

`ltype_own_ogcp (o c v iv: bool)` and `ltype_obown` get one more parameter `bk: bkend`, passed
unchanged to children, except:
- a union node passes `γ :: bk` (its own storage) to its children;
- a pointer step (`OwnPtrLty`, `UniqLty`, `ShrLty`'s referent view, `ResUniqLty`) passes `[]` to
  the pointee: below a pointer is another byte region (`pctx_hasptr`, the region of
  `pctx_in_region`/`pctx_bset`); the pointer's own cell bytes are owned at `bk`;
- `Uniq κ ξi` mode: the body of `cpd_own` is a new region, at `[]`;
- exclusive leaves (`UniqBlocked`, `RsvBlocked`, `DropBlocked`) ignore `bk`: they own real bytes
  (their inheritance gives real bytes back).

Leaves and nodes that own region bytes use the backend: `ofty_owned_at`/`leaf_bown`
(`bytes_frz_b`), `shr_blocked_owned_b` (lends `bytes_frz_b bk …`; its guard is the lifetime guard
composed with §2.2's guard, so the **shared view is unchanged**), `moved_leaf`/`moved_bleaf`,
`res_bleaf`, `pad_cell`/`mem_bytes` (struct padding), `enum_rest`/`sum_*node` (an enum inside a
union field), `ptr_bcell`/`own_node`/`uniq_node` cells, `shrblk_bown` (compound shares lend the
contents' interpretation at `bk`), slice/array element leaves. Fat positions (`v = true`,
`rbytes`, `vbytes_frz`) are never at `bk ≠ []` (union fields are sized; fat positions are
pointees). `bk` is irrelevant in views (`lty_view`: no ownership).

To keep statements stable: `ltype_own_ogcp o c v iv := ltype_own_ogcpb o c v iv []` (and the
same for `ltype_obown`, `leaf_bown`, …) as notations or definitions, so every existing lemma
keeps its statement at `[]`; only the lemmas used at holes below `PUnionF` are generalized to
any `bk` (§3.4). Every generalized lemma also takes `bk_wf bk` (persistent).

### 3.2 The union node (one mode)

```coq
| UnionLty {𝔄l} (UL: union_layout) (tyl: typel 𝔄l) (lts: hlist (λ 𝔄, option (lty 𝔄)) 𝔄l)
    : lty (unionₛ UL 𝔄l)                                                (* no ushr flag *)

(* the relative offsets of the exclusive bytes of a place type (computed) *)
Fixpoint lty_excl {𝔄} (lt: lty 𝔄) : list nat :=
  UniqBlocked/RsvBlocked/DropBlocked: seq 0 (syn_bsize 𝔄); struct: fields at their offsets;
  sum: payload at its offset; array: elements; union: children at union_offset; opened: contents;
  pointers, OfTy, ShrBlocked, Moved, …: [].
ucover lts k := #{ j | lts +!! j = Some lt_j ∧ union_offset j ≤ k < union_offset j + size j }

union_cnode UL U bk (cs: hlist (λ 𝔅, option (child 𝔅)) 𝔅l) p r tπ d g tid l :=
  match r with inl _ => False | inr (rc, rs) =>
  ⌜upat rs = upat cs⌝ ∗ ⌜uapart UL 𝔅l (upat cs)⌝ ∗          (* cell entries apart: from the value *)
  ∃ γ fbs (tπs: fin n → proph btree),
    ⌜length fbs = ul_size UL ∧ X = union_excl cs ∧ tπ = union_ctree fbs X tπs⌝ ∗
    ⌜union_cpins UL rc fbs X rs tπs⌝ ∗                     (* chunks = fbs overlaid by the masks *)
    vc_sto γ (bkb bk) ∗
    ([∗ list] k ↦ fb ∈ fbs, if k ∈ X then vc_empty γ (l +ₗ k) else ucnt γ (l +ₗ k) fb (ucover cs k)) ∗
    [∗ j | cs +!! j = Some c] c (γ :: bk) (pat_nth p j) (rs -!! j) (tπs j) d g tid (l +ₗ union_offset j)
  end
(* ucnt γ ℓ (inr b) n := vc_counter γ ℓ b n; ucnt γ ℓ (inl _) n := vc_empty γ ℓ (labels)
   (as implemented: bkcnt, typing/bytes_backend.v; §2.1 "As implemented") *)
```

- **Ownership of the union bytes.** Every plain byte of the union is either deposited (`ℓ ∉ X`:
  the node's counter at `ucover cs k`, possibly 0 for bytes no valid field covers) or exclusive
  (`ℓ ∈ X`: owned by the unique exclusive leaf over it). The tokens issued are exactly those held
  by the children (each child holds one per plain non-exclusive byte of its field), so the count
  is exact.
- **Single coverage of exclusive bytes.** If `k ∈ X` (inside child `i`), no other valid child
  covers `k` (*invariant*): exclusive leaves are created by exclusive accesses at count 1, and
  issuing a token for `k` needs its counter, which is absent. This replaces UP's F2/F3/F5: at an
  exclusive byte exactly one child has a prophetic mask, so the "`Some` wins" merge
  (`bmask_merge`) is unambiguous; at every other byte all trees are the constant `fbs`.
- **Agreement.** Children's tokens agree with the node's counters (`vc_agree`), so the node needs
  no pure "children's bytes = fbs" pin at non-exclusive bytes; `union_cpins` only relates `rc`,
  `fbs` and the exclusive children's trees (the analogue of today's `ufield_pin`/`umark_ok`,
  restricted to `X`).
- **Validity of the children.** Each child carries its own value facts (its leaves' `bytes_frz_b`
  give `ty_fbytes` for their slices). The node keeps only the pattern and the apartness of cell
  entries (`uapart`, a pure fact derived from the value at unfold, preserved since valid fields
  are only added by (W0) with no other valid field, or by the optional (V) for cell-free types).
  So there is **no `uent_ok`, no passive role, no `NoCellL` condition** (UP-d6/d7/d13/d21).
- **Interpretations.** `Owned m`: `∃ tπ, union_cnode …` with children `ltype_obownb o c false
  false lt m`; byte-tree mode: `union_cnode` directly; `Uniq κ ξi`: `cpd_own κ ξi (lty_fold …) p
  (λ p', union_cnode UL _ [] (children at Owned 0) p')` (the body region starts at `[]`). The leaf
  of the folded union (`OfTy (union_ty …)`) is unchanged: real bytes at `[]`, tokens at `bk ≠ []`.
- **Folded type.** `lty_fold (UnionLty UL tyl lts) = union_ty UL (uftys tyl (option_map lty_fold
  <$> lts))` (UP-d2, unchanged).
- **wf.** `lty_wfg (UnionLty …)`: the conjunction over the `Some` children; the disjunct
  `(ults_nsome lts <=? 1) = true ∨ NoCellL 𝔅l` is deleted (UP-d21). `lty_uknode UIn/URoot = True`
  (UP-d42's `b = false` deleted). `lty_shrinb u (UnionLty …)`: `u = true ∧` (children), as before
  UP-d42.

### 3.3 The context step and its frame

```coq
| PUnionF {𝔅 𝔄l} (UL: union_layout) (tyl: typel 𝔄l)
    (sibs: hlist (λ 𝔄, option (lty 𝔄)) 𝔄l)          (* entry i ignored *)
    (i: fin (length 𝔄l)) (w: ~~(𝔄l !!ₗ i)) (K: pctx 𝔅 (𝔄l !!ₗ i)) : pctx 𝔅 (unionₛ UL 𝔄l)
pctx_plug (PUnionF UL tyl sibs i w K) lt := UnionLty UL tyl (hlist_set sibs i (Some (pctx_plug K lt)))
```

- Siblings are place types (as `GPField`'s `lb`/`la`): any child can be next to the hole, e.g.
  `b` next to the struct `a` with a shared `a.0`. `pctx_rfn`, `pctx_in`, `pctx_path`
  (`fcode i ++ q`), `pctx_get`/`pctx_set` (`union_get`/`union_put`): as UP-d15, with the siblings'
  refinements from `lty_rfn`.
- **Frame.** `pctx_obgown … (PUnionF UL tyl sibs i w K) bk … bkh` is `union_cnode` without child
  `i`, with the hole's tree and refinement as parameters, **and the hole's backend as an output**:
  `∃ γ, ⌜bkh = …⌝ ∗ (node part at γ) ∗ pctx_obgown … K (γ :: bk) … bkh`. The split law becomes
  *(expected)* `ltype_obownb bk (pctx_plug K lt) … ⊣⊢ ∃ bkh, pctx_obgown K bk … bkh ∗
  ltype_obownb bkh lt …`. `uf_swf`, `ufpassive`, `union_fstep_open/close` (UP-d15/d19) are
  replaced by this one law.
- `pctx_uexcl` (lpath.v:4292): unchanged in form (`PUnionF … sibs i … K ↦ (pctx_hasptr K ||
  all-other-sibs-None) && …`), now over `option lty`.

### 3.4 Accesses: shared and exclusive

- **Shared accessor** (`pctx_acc`, `vroot_bacc`, …): opens the frames down to the hole and gives
  `∃ bkh, bk_wf bkh ∗ hole at bkh ∗ closer`. The closer takes a hole at the same `bkh`; at a
  `PUnionF` step it needs nothing (tokens agree with the counters). So `hole_ucond` (UP-d20/d22)
  and `hole_keep` (UP-d23/d34/d36) are deleted, `hole_ok` returns to memory-model's form, and
  `hole_cond None` is enough again for mask-changing conversions (masks only at exclusive bytes,
  covered once).
- **Exclusive accessor** (new, `pctx_xacc`): for a hole that is `lty_tokconv := lty_forget` (no
  blocked, shared-blocked or reserved leaf inside: all its tokens are in hand; an unfolded inner
  union inside is emptied into the outer tokens and rebuilt, D16), with `PctxUExcl K`.
  At each `PUnionF` step of the region (from the hole upwards to the first pointer step) the
  frame's counters for the hole's range are at count 1 (all siblings `None`); the accessor
  exchanges them with the hole's tokens, level by level, and gives the rule the hole **at `[]`**.
  The closer takes any hole at `[]` and converts back: non-exclusive bytes are deposited and one
  token issued per level (return law), the counters go back to the frames; the bytes of exclusive
  leaves of the new hole stay real (they are `X` now). So **the rule proofs of writes, memcpy,
  `&mut`, two-phase and droppable borrows are unchanged**; only `pctx_wty`'s accessor and
  `borrow_wp_owned`/`_fat` switch to `pctx_xacc`.
- **Unblocking an exclusive leaf** uses `pctx_xacc` in its "already exclusive" variant: the hole
  is the exclusive leaf, whose bytes have no counters; no `PctxUExcl` is needed (UP-d23's premise
  on `unblock_tctx_oplace`, `unblock_tctx_vplace_deep`, `unblock_tctx_oplace_deep` is deleted).
- **Conversion lemma** *(expected)*, by induction on `lt` (`lty_tokconv lt`; at an unfolded union:
  retire all its tokens, withdraw its storage, convert the stored tokens, re-allocate):
  `bk_wf (γ::bk) ⊢ ltype_obownb (γ::bk) lt … ∗ [∗ k ∈ range lt] ucnt γ (l+k) _ 1 ={{[γ]}}=∗
  ltype_obownb bk lt …` and back (with fresh bytes and the counters at count 1 as output).

## 4. Rules

`K[·]` is `pctx_plug K ·` for a value-rooted place; the own-rooted forms are instances at
`POwn n K`. "Generic" means the existing rule, now valid at holes below `PUnionF` by §3.4.

| rule | UP state | new state |
|---|---|---|
| `type_read_place_instr` (read by copy) | generic; siblings must be `OfTy` | **generic, any siblings**; the load at a token hole is a guarded load (`wp_load_na_guarded_gen`, lifting.v:1096) with `G := ` the hole's tokens and the §2.2 guard; statement unchanged |
| `type_move_place_instr` (`ptr::read`, `ManuallyDrop::take`) | generic | generic; the `Moved` leaf keeps its tokens; statement unchanged |
| `type_share_vplace_noshr`, `type_share_place_instr`, `…_shrblk`, `…_rsvblk`, `…_ucomp` | generic (leaf share in focus mode) | generic at any hole: the shared-blocked leaf lends its tokens; reshares at `α' ⊑ α` generic; statements unchanged |
| `unblock_tctx_vplace_shr_owned` & co. | generic | generic: the inheritance gives the tokens back, in any order |
| `type_write_place_instr`, `pctx_wty_keep`/`_same`/`_moved`/`_res` | `PctxUExcl K` | **kept** (`PctxUExcl K`); proof via `pctx_xacc` |
| `type_borrow_place_instr` (`pctx_uniq_bor_ok … && pctx_uexcl K`), two-phase, droppable | kept | kept; via `pctx_xacc` |
| memcpy-into (place_memcpy.v) | `PctxUExcl` through `pctx_wty` | kept |
| `unblock_tctx_oplace`, `unblock_tctx_vplace_deep`, `unblock_tctx_oplace_deep` (internal) | take `PctxUExcl K` | **premise deleted** (exclusive leaf) |
| `type_write_proj_instr` (manifest) | `PctxUExcl K` (UP-d41) | kept |
| (U) `type_unfold_{v,o}place_union_instr` | wf disjunct premise; result `UnionLty … false (uleaves tyl vm)` | **wf disjunct deleted**; result `UnionLty UL tyl (uleaves tyl vm)`; spec `upat_p … = vm ∧ post -[x]` unchanged. Proof: `vc_alloc`, deposit all plain bytes, issue `ucover` tokens per byte, split the folded leaf's ghost part and `gcells` per field (cell-aware split, §6 R6). Below `&uniq`: a body **update** of `cpd_own` (allocation), not an equivalence (R3) |
| (F) `type_fold_{v,o}place_union_instr` | source `UnionLty … false (uofty os)` | source `UnionLty UL tyl (uofty os)`; spec unchanged. Proof: retire all tokens (fold law), withdraw, rebuild the leaf (cell-aware join) |
| (I) `type_union_invalidate_{v,o}place_instr` | on `uleaves`, `NoCell (𝔄l !!ₗ j)` | **node form generalized**: on any `UnionLty UL tyl lts` with `lts +!! j = Some lt_j`, `lty_fold lt_j = tyl +!! j`, `lty_forget lt_j` (token-complete: no shared-blocked, no exclusive leaf), `lty_sized lt_j`; **`NoCell (𝔄l !!ₗ j)` deleted**: the cells of the field are forgotten and its label bytes become plain bytes (§5.7, option (A)); retires `j`'s tokens; spec `∀ fb, ufield_forget … fb → post (chunks merged with fb, entry j None)` (for a cell-free field `fb` is forced to the old bytes, so it is today's spec). Nothing about the other fields is needed (exclusive bytes are not in `j`'s range) |
| (IL) `type_union_invalidate_leaf_{v,o}place_instr` | `NoCell (𝔄l !!ₗ j)` | the same change as (I) (cells forgotten; spec over `fb`) |
| U-6 `type_write_union_field_instr` | `PctxUExcl K`, `NoCell (𝔄l !!ₗ i)` | **`NoCell (𝔄l !!ₗ i)` deleted** (needs the cell-aware fold `bytes_frz_union_fold_cell`: the new entry's `gcells` become the union's at the field offset, `gcells_union_field`, gcont.v:392); `uothers_nocell i` spec precondition kept (the bytes overwritten must be plain) |
| (W0) `type_write_union_empty_instr` | same premises as U-6 | same change as U-6; result `UnionLty UL tyl (uleaves …)` |
| view unfold/fold `tctx_{un,}fold_vplace_shr_union`, `type_{un,}fold_vplace_shr_union_instr` | exact pattern `vm`, wf disjunct | wf disjunct deleted; **optional: subset pattern** `∀ j, vm j → is_Some (os j)` (D9, independent of counting; restores `get_a`/`shr_cell`) |
| pool: `type_share_union_field_instr`, `type_reshare_union_field_instr`, `unblock_tctx_vplace_union_pool`, `type_union_pool_close_instr` (+ `_oplace_`), `type_read_union_field_pool_instr` | manifest | **deleted** (generic share / reshare / unblock / read at `K ∘ PUnionF i`) |
| lender fold (`lty_uok`, `owned_bytes_unblock` union case) | focus + passive, classical split (UP-d14) | children unblock (inheritances give tokens or real bytes), real bytes of ended exclusive leaves are kept for the withdraw, all tokens retired, union bytes withdrawn, leaf rebuilt; no case split |
| forget (`lty_forget`), give-up/resolve (`lty_no_opened`, `tctx_drop_vplace_uniq`, `uniq_res_cpd`) | `b = false`; UP-d26 restriction | `lty_forget`: every `Some` child sized and forgettable (as before UP-d42); `lty_no_opened`: the conjunction over the children (UP-d26's "≤1 valid field or only `OfTy`" deleted: the view of each child is guarded from the lent node through its tokens, §6 R2) |
| struct/array/sum/opened conversions at a hole below `PUnionF` | generic | generic at any `bk` (byte-preserving: the conversion lemmas are generic in the backend) |
| new, optional: (V) `type_union_validate_instr` | not done | `GhoFree ty_j`, `NoCell (𝔄l !!ₗ j)`, `j`'s range disjoint from `X` (computed), apart from valid cell fields (computed); issues tokens; spec `∃ z, uent_ok …` as UP §3.4 |
| new, optional: `PctxUExclB` disjunct in `pctx_uexcl` | | §2.3, D6 |

Every rule keeps `PctxNoShr`/`PctxVRoot`/alive premises as today.

## 5. Walkthroughs

Notation: `U = union_ty UL +[a_ty; u32t]`, `a_ty = (u32, u32)`, `u ◁ₗown{n} K[…]`, `K = POwn n
PHole`. `N(lts)` abbreviates `UnionLty UL tyl lts`. Byte ranges `[i,j)` of the union; `cnt[r]=k`:
the node holds `vc_counter` at count `k` for every byte of `r`; `tok_j[r]`: child `j` holds the
tokens of `r`.

### 5.1 The example

```rust
fn ex(u: Box<U>) -> Box<U> {   // requires a and b valid (upat = [true; true])
  { let x = &u.a.0;            // α
    { let y = &u.b; }          // β ends
    { let z = &mut u.a.1; ... } … }   // α ends, then γz ends (order of the user's text)
  u }
```

| step | place type of `u` | resources (node / children) |
|---|---|---|
| 0 | `OfTy U` | real bytes `[0,8)` |
| 1 (U) `[true;true]` | `N(+[Some (OfTy a_ty); Some (OfTy u32t)])` | `γ` allocated; `cnt[0,4)=2`, `cnt[4,8)=1`; `tok_a[0,8)`, `tok_b[0,4)` |
| 2 struct unfold at `PUnionF 0` (generic, at `bk=[γ]`) | `N(+[Some (GStructLty [OfTy u32t; OfTy u32t]); Some (OfTy u32t)])` | unchanged; `tok_a.0[0,4)`, `tok_a.1[4,8)` |
| 3 `x = &u.a.0` (generic share at `PUnionF 0 ∘ GPField 0`) | `a.0 := ShrBlocked (OfTy u32t) α` | `tok_a.0` lent to `α`; `x`'s guard `@[α] &&> tok &&> ↦` |
| 4 `y = &u.b` (generic share at `PUnionF 1`, sibling `a` is the struct place) | `b := ShrBlocked (OfTy u32t) β` | `tok_b[0,4)` lent to `β`; `β` independent of `α` |
| 5 end `β` (generic unblock) | `b := OfTy u32t` | `tok_b` back |
| 6a (I) at `b` (field-level `PctxUExcl`) | `N(+[Some (GStructLty …); None])` | `tok_b` retired: `cnt[0,4)=1`. Skipped with `PctxUExclB` (D6): `b = [0,4)` is disjoint from `a.1 = [4,8)` |
| 6b `z = &mut u.a.1` (generic borrow, `pctx_xacc` at `PUnionF 0 ∘ GPField 1`) | `a.1 := UniqBlocked u32t γz` | exchange `cnt[4,8)=1` + `tok_a.1` → real `[4,8)` in the borrow; `X = [4,8)` |
| 7 end `α` (generic unblock) | `a.0 := OfTy u32t` | `tok_a.0` back |
| 8 end `γz` (`unblock_tctx_oplace`, already-exclusive `pctx_xacc`) | `a.1 := OfTy u32t` | final bytes `[4,8)` deposited, `cnt[4,8)=1`, `tok_a.1` at the new bytes; `X = ∅` |
| 9 struct fold, (F) | `OfTy (union_ty UL (uftys …))` = `OfTy U` (with `b` `None`: (F) with `os = +[Some a_ty; None]`) | fold law, withdraw `[0,8)` |

Spec: `post` of the box at `(rc', ponly 0 (Some (a0, a1')))` (or with `b` still valid under
`PctxUExclB`). Rust's order of the user's text (`x` ends before `z`) and the reverse both work:
steps 7 and 8 are independent.

### 5.2 `&u.x` and `&u.y` at independent lifetimes (`U { x: u32, y: u32 }`, both valid)

(U) at `[true; true]`: `cnt[0,4)=2`, `tok_x`, `tok_y`. `&u.x` at `α` and `&u.y` at `β` are two
generic shares at `PUnionF 0` and `PUnionF 1` (the other child is the sibling). Ending `β` then
`α` (`share_xy`) or `α` then `β` (`share_yx`): two generic unblocks in either order; then (F).
No pool, no close step: the programs of union_pool.v lose the `(Skip;; Skip)` of the pool close.
`read_y_shared_x` (`let a = &u.x; let v = u.y;`) is the generic read at `PUnionF 1` with the
shared sibling `x`.

### 5.3 A cell field next to a valid field

`U { c: PCell<i32>, b: u32 }` at a layout with disjoint fields (e.g. `UnionL [0; 4] …`; with
repr(C) offsets the two entries can never both be valid, `fields_apart`, UP-d51). (U) at both:
`c`'s child holds the cell's `gcells` (and no tokens: its bytes are labels), `b`'s child
`tok_b[4,8)`, `cnt[4,8)=1`. Share `&u.c` at `α` (generic share; the guard of `bytes_frz cellt` is
the lifetime guard of the lent `gcells`, `guards_and_point` with the empty token part) and
`&u.b` at `β`; `PCell::borrow(&u.c, perm)` through the shared reference; end in any order; (F) with
the cell-aware join. No wf relaxation, no new pool entry/exit rules (UP-d51's options are moot).

### 5.4 Writing into an all-invalid union

`reset_x`: (IL) twice, (U) at `[false; false]` (node with no child: `cnt[0,4)=0`), (W0) at `x`:
exclusive access to the union node itself (no tokens out), withdraw `[0,4)`, typed store
(`wp_val_cells_store_frz`), deposit, issue one token, child `x := OfTy u32t`; (F). Unchanged
from UP except the proof route.

### 5.5 `get_a` and `shr_cell` (a field of `&U` whose other field's validity is unknown)

Below a shared reference there is no ownership, so counting plays no role: the view of an
unfolded union is the union's guard plus the children's views. Their UP specs need the other
field `None` because (a) `lty_rfn (UnionLty …)` is a dummy unless the value's pattern equals the
children's, and (b) `lty_vin (UnionLty …)` demands the same pattern (ltype.v:976–986). Restoring
the memory-model specs (`u.2 -!! 0 = Some _` only) needs, independently of this design:
- `lty_rfn (UnionLty …) x` keeps an entry `inl (PlaceIn y)` for a `None` child with a `Some y`
  value entry (instead of the dummy); the **owned** node keeps its exact-pattern check
  (`⌜upat rs = upat cs⌝`, so no unowned entry is ever folded), the **view** node does not;
- `lty_vin`: `None, _ => True`;
- the view unfold takes the subset premise `∀ j, vm j → is_Some (os j)`.
Cost about 1–2 days; D9 recommends it (weaker premises; the specs of `get_a`, `shr_cell` revert to
memory-model's).

### 5.6 `cell_union` and `maybe_uninit` (writing a `PCell` into a field)

**Why U-6/(W0) need `NoCell (𝔄l !!ₗ i)` today.** Their proof splits the union's frozen bytes into
plain bytes (`bytes_frz_union_nocell_split`, place_union.v:217, needs `uall_nocell`) and rebuilds
the union after the store with `bytes_frz_union_fold_exact` + `union_val_of_fval` +
`uall_nocell_ponly` (place_union.v:880–884): both lemmas are stated for cell-free entries only.
The new entry `i` would be a cell entry whose `gcells` must become part of the union's `gcells`
at the field offset. This is a proof gap in the byte layer, not a design constraint: the
overwritten bytes are plain anyway (`uothers_nocell i` in the spec, and an all-invalid union has
no labels by `ulabels_okb`).

**In the counting design** the field child is a leaf of the field type (`bytes_frz_b` of `cellt`
at the field location, with its own `gcells`), so the store is the generic cell store, and the
union-level fancy value is only needed at (F). With one cell-aware lemma
(`bytes_frz_union_fold_cell`: a valid union value from children whose cell entries are apart,
using `gcells_union_field` and `union_fok`'s cell clauses), `NoCell (𝔄l !!ₗ i)` is deleted from
U-6 and (W0), and the two examples get their memory-model programs back (`u.a = c` as a field
write; `m.write(take(c))` as a write of field `value`), specs unchanged. The same lemma would also
remove the premise on `union-places` (D10).

### 5.7 Invalidating a field that holds cells (D8)

**Who owns what.** A cell at `l` (`pcell.v` header) is a GMB instance `γ`. Its two halves:
- the **move right** `gmb_a γ l` (the placement), which *is* the bytes of the cell:
  `vbytes_own (pcell_ty lm) l g ⊣⊢ gcont l m (FVCell g)`, and `gcont` of a value embeds the move
  rights of its cells as `gcells` (gcont.v:140–177). The union's leaf, and in this design the
  field's child, holds it;
- the **permission** `gmb_b γ fv` (`cell_own`, the Verus `PointsTo`), held by whoever has the
  `cell_points_to_ty` value: it owns the contents' fancy value. The contents' memory lives in the
  instance invariant at the placement.

**Turning the cell's bytes into plain bytes without the permission is already a library law:**
`gcont_forget_open_dec` (gmb_cells.v:715) / `gcont_forget` (:735): with the registry
(`gcells_ctx`, one later credit, mask `lazyE ∪ ↑gcellsN`), `gcont l m fv` gives `∃ bs v, l ↦b bs ∗
⌜decode_value m bs = Some v⌝` — "the cells are moved out, and their contents leaked". The
permission stays valid (it talks about the instance, whose contents are leaked with it). This is
how places with cells are forgotten and freed today: `type_forget_place_instr` with `lty_forget`
(lty_forget.v:163, `gcont_forget_open_dec`), `mem_cell_forget` before freeing
(ltype.v:1451, place_resolve.v:1043–1059), `mem_cellv_forget` at the end of a droppable borrow
(place_own.v:653). So the user is right: (I) can forget the cell and keep raw bytes.

**At (I).** The child `j` is `lty_forget` (all its leaves in hand, no shared-blocked leaf, so every
cell's move right is held). For each cell of its value (at the label positions of the field's
fancy bytes): `gcont_cell` (gmb_cells.v:752, registry entry + move right ⇒ `gcont … (FVCell g)`)
then `gcont_forget_open_dec`, all under one `gcells_open_with` (one credit). The field now holds
plain bytes `fb` (plain positions unchanged, label positions some plain bytes). In this design
they are deposited (counters at count `ucover`, here 0 or 1) or retired with `j`'s tokens; in
union-places (stage P2) the union leaf gets them directly. The value becomes
`(union_merge rc j fb, pset os j None)`: no label is left in `j`'s range, so `ulabels_okb` holds;
the other valid entries are apart from `j` (`union_fok`), so their validity is unchanged. The
`inv` flag is `false` at union fields, so the bytes need not decode at any type.

Options, with the exact (I):
- **(A) Forget the cells (recommended).**
  ```coq
  Lemma type_union_invalidate_vplace_instr … K tyl lts (j: fin (length 𝔄l)) lt_j :
    lts +!! j = Some lt_j → lty_fold lt_j = tyl +!! j → lty_sized lt_j → lty_forget lt_j →
    lctx_lft_alive E L (pctx_alv K (UnionLty UL tyl lts) ⊓ ty_lft (union_ty UL tyl)) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (UnionLty UL tyl lts)] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (UnionLty UL tyl (hlist_set lts j None))])
      (λ post '-[x], λ mask π, ∀ fb, ufield_forget UL 𝔄l j (pctx_get K x.1).1 fb →
         post -[(pctx_set K x.1 (union_merge UL 𝔄l (pctx_get K x.1).1 j fb,
                                 pset (pctx_get K x.1).2 j None), x.2)] mask π).
  (* ufield_forget UL 𝔄l j rc fb: length fb = size of field j, fb is plain, and fb agrees with
     the field's slice of rc at its plain positions (the label positions are arbitrary). *)
  ```
  For a cell-free field `fb` is the old slice, so the spec is today's. The union-places form of
  (I) on `uleaves` and (IL) get the same spec and lose `NoCell (𝔄l !!ₗ j)`. The new bytes are
  unknown (they are the cell's current contents, owned by the permission), hence the `∀ fb`.
- **(B) Destroy the cell with its permission** (`PCell::into_inner`'s `gcell_destroy`,
  pcell.v:604): an extra `q ◁ᵥ cell_points_to_ty ty` per cell, spec `g = g'` and the new bytes are
  the contents' bytes (`syn_vfbytes_ok x fb`, exact). More precise, but one premise per nested
  cell and a consumed permission; an optional companion rule for a single cell field.
- **(C) Keep `NoCell (𝔄l !!ₗ j)`** (revision 1). Not needed.
- *Poison/uninit without a value claim*: not an option of its own: without ownership of the bytes
  the union could never be folded or written again; (A) gives the ownership, and the chunks must
  record the actual bytes (exact bytes, P3).

### 5.8 Nested cells

What decides everything is the value-level validity of unions (prophecy/syn_type.v:1006–1031):
`ucell_entries` are the valid entries whose fancy value **embeds** a cell anywhere
(`fv_cells fv ≠ []`, so nested cells count); `fields_apart` and `fields_disjoint` compare **whole
field ranges** `[offset, offset + mty_size)`; labels must lie in the fields of cell entries
(`ulabels_okb`). Below, a *cell-carrying field* is a field whose current value embeds a cell.

- **N1 — a cell nested in a field** (`a: struct { x: PCell<i32>, y: u32 }`). (U) splits the union's
  `gcells` (an `FVUnion` with the cell entry `a`, gcont.v:165) into the field's `gcells`, which
  `gcells` (an `FVTuple` recursion) splits further into `a.x`'s move right; `a.y`'s plain bytes get
  tokens. Works. The struct unfold and leaf rules inside `a` are generic at the backend.
- **N2 — an array of cells, a sum with a cell payload** (`[PCell<i32>; 2]`, `Option<PCell<i32>>`
  in a field). The same: element leaves / the payload hold their move rights; the discriminant and
  padding bytes are plain (tokens). `gcells` follows `FVVariant`/`FVTuple`. Works (C1 must give
  `enum_rest`/`sum_*node` and array element leaves their backend cases; already planned).
- **N3 — a cell in a union nested in a union field.** The inner union's cell entry is apart from
  the inner valid fields; the outer field holding the inner union embeds a cell, so it is a cell
  entry of the outer union, apart from the outer valid fields. The inner node stores outer tokens
  (`R = bkb bk`) for plain bytes only; its cell child holds the move right. Works.
- **N4 — a cell behind a box in a field** (`f: ManuallyDrop<Box<PCell<i32>>>`). The field's value is
  a pointer; the cell is in the pointee (another region, backend `[]`, owned by the box node), so
  `f` is not a cell entry of the union (the box's fancy value has no cells; *check* that
  `fv_cells` of a box value is `[]`, i.e. that a box is not a cell carrier for `ucell_entries`).
  Works, and `f` may overlap other valid fields.
- **N5 — shares of the cell part and of the plain part at independent lifetimes** (`&u.a.x` at
  `α`, `&u.a.y` at `β`): two generic shares inside `a`; the cell's leaf lends its move right (its
  guard is the guard of the move right, `guard_pcell_gca`, pcell.v:113), the plain leaf lends its
  tokens. Independent. Works.
  **`&mut u.a.y` while `&u.a.x` is shared**: an exclusive access at `PUnionF a ∘ GPField y`; the
  counters of `a.y`'s bytes are at count 1 (`a` is a cell entry, so no other valid field covers
  any byte of `a`). With field-level `PctxUExcl` the other fields must be `None` syntactically,
  although they are disjoint from `a` by validity: invalidate them first (one (I) step each), or
  use `PctxUExclB` (D15), which always holds next to a cell-carrying field. Works.
- **N6 — invalidating a field that contains a nested cell.** §5.7 (A): every cell of the field's
  value is forgotten (each cell leaf holds its move right; `lty_forget` excludes a shared cell leaf,
  whose move right is lent). Works with D8 (A); with (C) it would be impossible.
- **N7 — count ≤ 1 over the whole field, a restriction.** Since apartness is over whole ranges, the
  plain part `a.y` of a cell-carrying field has count ≤ 1: no other field overlapping `a.y` can be
  valid while `a` holds a cell, although only the label bytes of `a.x` would need it (a read of an
  overlapping field over the labels would read memory owned through the permission). This is a
  restriction of the value layer (U-3 of union-cells-and-byte-prophecies.md), shared with
  union-places and memory-model, not of the counting design (the node handles any count). Fix
  (D14): `uentry_okb` checks cell-free entries for apartness from the **label positions** of the
  cell entries (`fv_cells` offsets, or the `inl` positions of the chunks) instead of their whole
  fields; it touches `union_fok`, its lemmas (syn_type.v:1813–1914), `gcells_union_field`, the
  union cases of `bytes_exact.v`; 2–4 days; not recommended until an example needs it.
- **N8 — the byte lemmas of (U)/(F).** (U)'s split and (F)'s join (P1) work entry by entry: the
  union's fancy bytes restricted to a valid field are that field's fancy bytes (cell entries: by
  `gcells_union_field`; cell-free entries: plain, decoded from the erased chunks, `uentry_okb`);
  the join re-checks `union_fok`: lengths, each cell-free entry decoding and apart from the cell
  entries (the node's `uapart`, from the value at (U), preserved by every rule since valid fields
  are only added by (W0) with no other valid field, or by (V) at a cell-free type away from the
  cell entries), labels only in cell entries (children's plain bytes have no labels; a cell
  child's labels are in its own range), cell entries pairwise disjoint (apart). No restriction
  beyond N7.

### 5.9 Nested unions

Notation: `V = union_ty VL +[x_ty; u32t]` with `x_ty = (u16, u16)`, `U = union_ty UL +[V; u32t]`,
both repr(C): `a = [0,4)`, `b = [0,4)`; inside `a`: `x = [0,4)`, `x.0 = [0,2)`, `x.1 = [2,4)`,
`y = [0,4)`. `γ1` is the outer node's storage (stores `↦`), `γ2` the inner node's (stores `γ1`
tokens, `R = bkb [γ1]`). `c1[r]=k`, `c2[r]=k`: counters of `γ1`, `γ2` at count `k` on `r`;
`t1_j[r]`, `t2_j[r]`: tokens of `γ1`, `γ2` held by child `j`. `NU(…)`, `NV(…)`: the unfolded outer
and inner nodes. The place is `u ◁ₗown{n} K[…]`, `K = POwn n PHole`; the inner steps are at
`K ∘ PUnionF a`.

**N9.1 — the user's pattern one level deeper.** `x0 = &u.a.x.0; y = &u.b; w = &u.a.y; end y;
end w; z = &mut u.a.x.1; end x0; end z;`, with `a`, `b`, `x`, `y` valid
(`upat_p u = [true;true]`, `upat_p u.a = [true;true]`).

| step | place type of `u` (changed part) | resources |
|---|---|---|
| 1 (U) outer `[t;t]` | `NU(+[Some (OfTy V); Some (OfTy u32t)])` | `γ1`; `c1[0,4)=2`; `t1_a[0,4)`, `t1_b[0,4)` |
| 2 (U) inner `[t;t]` at `PUnionF a` (hole backend `[γ1]`) | `a := NV(+[Some (OfTy x_ty); Some (OfTy u32t)])` | `γ2` allocated; `t1_a[0,4)` deposited into `γ2`, `c2[0,4)=2`; `t2_x[0,4)`, `t2_y[0,4)` |
| 3 struct unfold at `PUnionF a ∘ PUnionF x` (backend `[γ2;γ1]`) | `x := GStructLty [OfTy u16; OfTy u16]` | `t2_x.0[0,2)`, `t2_x.1[2,4)` |
| 4 `x0 = &u.a.x.0` at `α` (generic share) | `x.0 := ShrBlocked (OfTy u16) α` | `t2_x.0` lent; guard `@[α] &&> t2 &&> t1 &&> ↦` (§2.2 chain: two storage guards, later count unchanged) |
| 5 `y = &u.b` at `β` (generic share at `PUnionF b`; the sibling `a` is the inner node) | `b := ShrBlocked (OfTy u32t) β` | `t1_b` lent |
| 6 `w = &u.a.y` at `δ` (generic share at `PUnionF a ∘ PUnionF y`; the sibling `x` is the struct) | `y := ShrBlocked (OfTy u32t) δ` | `t2_y` lent; `α`, `β`, `δ` independent |
| 7 end `β` | `b := OfTy u32t` | `t1_b` back |
| 8 end `δ` | `y := OfTy u32t` | `t2_y` back |
| 9a (I) outer `b` | `NU(+[Some (NV …); None])` | `t1_b` retired, `c1[0,4)=1` |
| 9b (I) inner `y` at `PUnionF a` | `a := NV(+[Some (GStructLty …); None])` | `t2_y` retired, `c2[0,4)=1` |
| 9c `z = &mut u.a.x.1` at `γz` (generic borrow; `PctxUExcl` holds at both steps now) | `x.1 := UniqBlocked u16 γz` | `pctx_xacc`: inner `c2[2,4)=1` + `t2_x.1` → withdraw → `▷ t1[2,4)` (timeless, stripped); outer `c1[2,4)=1` + those tokens → withdraw → `↦[2,4)`, real bytes in the borrow; `X_inner = X_outer = [2,4)` (`lty_excl` of `a` contains the inner exclusive leaf) |
| 10 end `α` | `x.0 := OfTy u16` | `t2_x.0` back |
| 11 end `γz` (already-exclusive `pctx_xacc`) | `x.1 := OfTy u16` | the final bytes deposited into `γ1` (`c1[2,4)=1` and a `γ1` token), that token deposited into `γ2` (`c2[2,4)=1`, `t2_x.1`) |
| 12 struct fold; (F) inner at backend `[γ1]`; (F) outer | `OfTy U` | inner fold: the `γ2` tokens retired, the withdraw gives `t1_a[0,4)` back to the (now leaf) child `a`; outer fold: `t1_a` retired, withdraw `↦[0,4)` |

Ending `α` and `γz` in the other order, or `δ` before `β`, changes nothing (tokens are
independent). **The variant where the inner other field must be invalidated first** is step 9b:
with `w` still alive (`y` shared), `z` is rejected (the inner `PctxUExcl` fails; rustc rejects it
too). With `PctxUExclB` (D6) 9b and 9a are still needed in this layout (`y` and `b` cover `x.1`);
with `b: u16` and `y: u16` (both `[0,2)`) both could be skipped.

**N9.2 — inner shares at independent lifetimes, outer union with two valid fields.** Steps 1–3,
then `&u.a.x.0` at `α`, `&u.a.x.1` at `α'`, `&u.a.y` at `δ`, `&u.b` at `β`: four generic shares.
Every order of ending is a sequence of generic unblocks (each returns its own tokens; no counter
changes). Folding: inner first ((F) needs leaf children, so the struct `x` is folded first; `b`
may stay valid: the inner fold does not touch `γ1`'s counters), then outer. The outer union
cannot be folded before the inner one (its child is not a leaf), as for structs.

**N9.3 — exclusive accesses whose hole contains an inner union.** Revision 1's R11 said that
`lty_tokconv` excludes such holes. That is unnecessary, and it would be a real restriction:
`pctx_wty_keep` (place_write.v:68) writes over any `lty_forget` hole, which includes an unfolded
union with forgettable children (`u.a = v` while `u.a` is unfolded). **Revised:** `lty_tokconv :=
lty_forget` (no blocked, shared-blocked or reserved leaf anywhere inside). The conversion lemma
handles an inner node inside the hole by *emptying* it: its children are token-complete, so every
`γ2` token is retired, the counters reach 0, the stored `γ1` tokens are withdrawn and exchanged at
the outer level, and the inner node is rebuilt at the new backend with a fresh storage (storing
`↦`) (D16). The closers only convert leaves back (`OfTy (lty_fold lt)` after a write,
`UniqBlocked` after a borrow), so nothing is rebuilt there. Per pattern:
- `&mut u.a` with nothing lent and `a` folded: hole `OfTy V` at `[γ1]`, `PctxUExcl` (`b` `None`),
  exchange, borrow. With `a` unfolded and nothing lent inside: fold `a` first (the borrow rules
  take an `OfTy` hole, as for structs; (F) is a ghost step). Not a restriction.
- `&mut u.a`, `u.a = v`, `ManuallyDrop::take(&mut u.a)` while `x0 = &u.a.x.0` lives: rejected
  (`lty_forget` fails at the shared leaf); rustc rejects all three. Sound and faithful.
- `u.a = v` with `a` unfolded, its children forgettable, `b` `None`: `pctx_wty_keep`, by D16.
- memcpy into `u.a`: as the write. A move out of the whole `u.a` (`ptr::read(&u.a)`, a shared
  access): the generic move takes a leaf hole; fold first.
- **Excluded today, independent of counting:** a copy read of the whole `u.a` (`let v2 = u.a`,
  `V: Copy`), or of `u`, while `&u.a.x.0` lives (rustc allows it). A read of a compound hole needs
  `lty_vcl`/`lty_vcleaf`, which exclude unfolded unions (UP §3.7 planned admitting them once
  unions are exact; not done, UP-d35). Fix D17: admit `UnionLty` in `lty_vcleaf`/`lty_vcl` and in
  `lty_shrinb false` (the shared value of a union is its value, L5 of UP §4). The compound share
  `&u.a` while `&u.a.x.0` lives already works (`lty_shrinb true`).

**N9.4 — writes into the inner union; invalidating and adding fields at either level.**
- U-6 at the inner level (`u.a.x = …` on the leaf `OfTy V` at `PUnionF a`): `PctxUExcl` needs `b`
  `None`; `pctx_xacc` converts the leaf to `[]`; U-6's proof as is. (W0) at the inner level (hole
  `NV(…)` with all inner fields `None`): as today, (F) inner at the hole's backend, U-6, (U) inner.
  The generic write `u.a.x.1 = 5`: `PctxUExcl` at both steps (`b` and `y` `None`).
- (I) of an inner field while inner shares are alive: `y` while `x0` lives retires `t2_y`; allowed
  (only `y` must be token-complete). (I) of the outer `b` while inner shares are alive: allowed.
  (I) of the outer `a` while `x0` lives: rejected (`lty_forget a` fails); sound (lent tokens).
  Rust has no validity, so nothing Rust-allowed is lost.
- Adding a valid field: (W0) at either level needs the other fields of that level `None` and
  `PctxUExcl` above. (V) at the inner level issues `γ2` tokens (range outside `X_inner`); at the
  outer level `γ1` tokens (range outside `X_outer`, which includes the inner exclusive leaves).
  Inner shares prevent neither (lent tokens are not counters).

**N9.5 — below `&uniq` and in shared views.**
- `p: &mut U`: the whole referent is the body of `cpd_own` at `[]`. The outer (U)/(F)/(I) at the
  whole referent are body updates (R3). The inner (U)/(F)/(I) are at a hole *inside* the body
  (`PUniq ∘ PUnionF a`), in `Owned 0` mode at backend `[γ1]`: ordinary owned conversions (with
  updates), not body changes. So the second level adds no new kind of step.
- Resolution / lender fold of a `&mut U` with both nodes unfolded: `owned_bytes_unblock` recurses:
  the inner node's children unblock (shares return tokens, exclusive leaves real bytes), the inner
  node empties into `γ1` tokens (real bytes at its exclusive range), then the outer node withdraws.
  The refinement's denotation composes (`prfn_uchunks` per level; at each exclusive byte exactly
  one child per level has a mask). Give-up at a nested node: R2 at each level.
- `r: &U` (views): no ownership, no backends, no storages. `lty_view` of the outer node gives the
  guard of the union's frozen bytes and the children's views; the inner view unfold takes the guard
  of `a`'s frozen bytes (`bytes_frz_union_field`, bytes_exact.v:395, once per level). Subset view
  unfold (D9) at both levels: each level keeps the unowned entries of its `None` children. Reads
  through two levels are guarded loads with the shared reference's guard, at the budget of one
  level.

**N9.6 — a union inside a struct/sum/array inside a field, and behind a box.**
- `a: struct { v: V, k: u8 }`, `a: Option<V>` (an enum whose payload is a union: `iv = true` at the
  payload, `false` at the union's fields, `pctx_hinv`), `a: [V; 2]` (two inner nodes, two
  storages): the inner nodes are children of a struct/sum/array node at backend `[γ1]`; nothing
  changes. `lty_excl` reaches them through the struct/sum/array cases.
- `f: ManuallyDrop<Box<V>>`: the pointee is another region; the inner node is at `[]`, with its own
  storage storing `↦`; the outer union only has tokens for the pointer bytes (read through them,
  R13). An exclusive access below the pointer needs no outer exchange (`pctx_hasptr`).

**N9.7 — cells inside the inner union.** `union V { c: PCell<i32>, y: u32 }` (disjoint layout).
`union_fok` at the inner level: `c` apart from the inner valid fields. At the outer level `a`'s
value embeds a cell (`fv_cells` of the inner `FVUnion` is non-empty), so `a` is an outer cell entry,
apart from every outer valid field over its whole range (N7): `b` must be invalid whenever `a`
holds a valid cell. Inner (I) of `c` forgets the cell (§5.7) and changes the inner chunks, hence the
outer entry `a`'s value; afterwards `a` may no longer embed a cell. Outer (I) of `a` forgets all its
nested cells (§5.7). (U)/(F) at each level use P1's split/join; the outer join checks the outer
`union_fok` with `a` as a cell entry. Works.

**N9.8 — counters at two levels.**
- The inner storage contains, per plain non-exclusive byte of `a`'s range, the one `γ1` token that
  child `a` holds for it, deposited at (U) inner, withdrawn at (F) inner and by inner exchanges.
  Bytes of `a` that no inner valid field covers keep their `γ1` token deposited at inner count 0.
- Counts are per level: the outer count of `ℓ` is the number of outer valid fields covering `ℓ` (the
  inner node counts once, whatever its own count); the inner count is the number of inner valid
  fields covering `ℓ`. Exclusivity needs count 1 at **every** level of the region (`PctxUExcl` at
  every `PUnionF` step).
- Agreement holds per level (`vc_agree` at `γ2` and at `γ1`); across levels the value is the same by
  construction: what `γ2` stores for `(ℓ, b)` is `vc_ref γ1 ℓ b`, and a withdraw gives back that
  token, whose value agrees with `γ1`'s counter.
- Frames: `PUnionF a`'s frame quantifies `γ1`, the inner `PUnionF x`'s frame `γ2`; the hole's
  backend `[γ2; γ1]` is the output of the composed frame (§3.3), so the split law composes by the
  recursion of `pctx_obgown`.
- Later credits and time receipts: each storage guard has 0 laters after `guards_remove_later_rhs`
  (`↦` and `vc_ref` are timeless), so a guarded read through `[γ2; γ1]` has the budget of a read
  through one level (R13); masks: `γ1, γ2 ∈ ↑NllftG`, guards weakened to `↑NllftG` before
  `guards_transitive`. Deposits and withdraws at two levels are two updates in one step (no credit).

**What does not work, and fixes.** Nothing specific to nesting, except: (1) revision 1's exclusion
of holes containing unfolded unions, replaced by D16; (2) copy reads of a whole union with an
outstanding inner share, a pre-existing restriction (D17); (3) N7's whole-range apartness at every
level (D14).

## 6. Soundness risks and open questions

- **R1 — counter changes while shares are alive.** A lent token keeps guarding `↦` as long as the
  storage holds the byte; the storage gives it up only at count 0 (withdraw) or through an
  exchange that consumes the token itself, which the lender does not have. Issuing or retiring
  *other* tokens (another field validated or invalidated) leaves the stored resource in place.
  Sound by the protocol; no option needed.
- **R2 — whole-union shares and views of a lent node.** A compound share lends the node
  (counters, children). The view of child `j` needs `@[κ] &&> bytes(j)`: weaken the lent node to
  `j`'s tokens (`guards_weaken_rhs_sep_*`), then §2.2. The union's own guard needs all bytes: the
  counters guard their stored bytes too (`vc_counters_guard`), as one storage element; exclusive
  bytes do not occur under a share (`lty_shrinb` excludes uniq-blocked leaves). Guards of disjoint
  parts are combined with `guards_and_point` only (byte points-tos, `gcells`). *Check* that
  `share_view_union`/`shrin_share` (place_res_view.v, place_share_comp.v) can be restated this
  way; fallback: keep UP-d26's restriction on `lty_no_opened`.
- **R3 — body changes below `&uniq`.** (U), (F), (I) at the whole referent of a unique borrow
  allocate or withdraw ghost state, so they are body **updates** of `cpd_own`, not the
  equivalences `cpd_unfold_uniq`/`cpd_fold_uniq` use today. *Check* that
  `cpd_unfold_uniq_gen`/`cpd_fold_uniq_gen` accept `={E}=∗` body conversions (they run inside the
  borrow's accessor, where updates are available). Fallback: in `Uniq` mode the body keeps the
  folded leaf's bytes real and the node deposits on first entry (the frame of `PUniq`).
- **R4 — reborrows.** A reborrow acts on the reference's own place (`z: &mut u32`), a separate
  root; a reborrow through a union field of pointer type (`*u.f` for `f: ManuallyDrop<&mut T>`)
  is below a pointer step (backend `[]`); the pointer cell is read through its tokens. No new
  condition.
- **R5 — unblocking order.** Shares end in any order (tokens are independent). An exclusive leaf
  ends through `pctx_xacc`; its range has no counter and no other valid field (invariant of
  §3.2), so the re-deposit is local to its `PUnionF` frames. *Adversarial case*: a field becomes
  valid over the exclusive range while the leaf lives — impossible: (W0) needs all siblings `None`
  (`PctxUExcl`), (V) needs the range outside `X`, (U) does not apply to an unfolded node.
- **R6 — cells.** Labels have no tokens; `gcells` stay with the leaf. The split at (U) and the join
  at (F) need cell-aware lemmas (`bytes_frz_union_field` and `gcells_union_field` already handle
  cell entries for one field; the join over several apart entries is new). Invalidating a valid
  cell field forgets its cells (§5.7). Medium
  risk, local to the byte layer.
- **R7 — resolution and prophecies below `&uniq`.** The union refinement's denotation overlays the
  chunks with the children's masks; masks exist only at exclusive bytes, each covered by one
  child, so `prfn_uchunks` is the same as today's one-focus case. Resolution of a `&mut U` whose
  body is an unfolded node is the lender fold (§4); give-up of a node with deep children needs R2.
- **R8 — `UniqBlocked` inside a field while another field is shared.** `z = &mut u.a.1` while
  `y = &u.b` lives: field-level `PctxUExcl` rejects (sibling `b` is `Some`), as rustc does. With
  `PctxUExclB` it is allowed when `b`'s range is disjoint from `a.1` (sound, more permissive than
  Rust). In the other order (`z` first, then `&u.b`), the share needs no exclusivity and is
  allowed even at field level; it is sound because `b`'s tokens cannot cover `X`. Reads of `u.b`
  while `z` lives: same. These are accepted by design (verification, not borrow checking).
- **R9 — moves out of a field.** The `Moved` leaf keeps its tokens; (I) of a field containing
  `Moved` leaves retires them (`lty_forget` admits `Moved`). Below `&mut`, a moved-out field can be
  invalidated and the lender folds a `None` field (F9 of UP; UP-d48's missing example becomes the
  generic move + (I) node form + (F)). Re-initialization needs `PctxUExcl` (a write).
- **R10 — drops and elaboration.** Rust never drops union fields; `edt` has no union node; an
  unfolded union ends by (F) or by forget (`lty_forget`, every `Some` child forgettable). No
  change.
- **R11 — nested unions.** An inner node at backend `bk` stores outer tokens (`R = bkb bk`), its
  children are at `γ' :: bk`; an exclusive access converts through both levels (both need count 1:
  `PctxUExcl` checks every `PUnionF` step of the region). `lty_tokconv` is `lty_forget`: an
  unfolded inner union inside an exclusive hole is emptied and rebuilt (D16); it never has tokens
  out, since `lty_forget` excludes shared-blocked leaves. Walkthroughs: §5.9.
- **R12 — leaks.** A token lent to a lifetime that never ends blocks the fold forever, as a
  shared-blocked leaf blocks its parent today. Not a soundness issue.
- **R13 — the read rules.** Owned holes are read with the owned load today; at a token hole the
  read is a guarded load through the read bank. *Check* the credit and time-receipt budget of
  `wp_load_na_guarded_gen` against `type_read_place_instr`'s (it is the route of reads through
  shared references, which have the same budget); fallback: an exclusive read access when the
  hole's bytes have count 1.
- **R14 — masks.** `γ ∈ ↑NllftG` at allocation (as `frac_alloc2 NllftG` in pool mode), so storage
  guards and lifetime guards share the mask of `bytes_xgrd`; deposits/withdraws are at `{[γ]}`
  inside rules whose masks contain `↑NllftG`.
- **R15 — frames with an existential `γ`.** The frame outputs the hole's backend (§3.3). All
  statements of the split laws, accessors and `hole_*` conditions in pctx_tree.v/pctx_acc.v
  change (internal). This is the main volume risk after the backend threading.

## 7. Public statement changes

### 7.1 Versus `union-places` (e738875b)

| item | change | kind |
|---|---|---|
| `lty` constructor `UnionLty` | flag `ushr` removed | shape (approval) |
| `pctx` constructor `PUnionF` | siblings `hlist (option lty)` instead of `hlist (option type)`; `pctx_plug` without `uofty` | shape (approval) |
| `type_unfold_{v,o}place_union_instr` (U), `tctx_unfold_vplace_shr_union`, `type_unfold_vplace_shr_union_instr` | premise `(ults_nsome … <=? 1) = true ∨ NoCellL 𝔄l` deleted; flag removed; (view, optional D9) subset pattern | weaker |
| `type_fold_{v,o}place_union_instr`, view folds | flag removed | cosmetic |
| `type_union_invalidate_{v,o}place_instr` (I), `type_union_invalidate_leaf_{v,o}place_instr` (IL) | (I) stated on any `lts` with a token-complete child `j` (generalizes `uleaves`); both: `NoCell (𝔄l !!ₗ j)` deleted, the spec quantifies over the new bytes of the field (`ufield_forget`; equal to the old spec for a cell-free field) | weaker premise, spec shape (approval) |
| `type_write_union_field_instr` (U-6), `type_write_union_empty_instr` (W0) | `NoCell (𝔄l !!ₗ i)` deleted | weaker |
| the 6 pool rules (`type_share_union_field_instr`, `type_reshare_union_field_instr`, `unblock_tctx_vplace_union_pool`, `type_union_pool_close_instr`, `type_union_pool_close_oplace_instr`, `type_read_union_field_pool_instr`) | deleted | deletion |
| `lty_uknode`, `lty_shrinb`, `lty_forget` (printed definitions) | `b = false` conjuncts deleted | weaker |
| `lty_no_opened` (printed) | UP-d26 disjunct deleted (if R2 holds) | weaker |
| `tctx_oplace_change_fhole` (manifest), `fhole_conv`, `hole_bconv` | `hole_keep` → `hole_cond None` (memory-model's form) | weaker |
| `ults_ofty`, `upool_*` (printed helpers) | deleted | deletion |
| new | optional (V), optional `PctxUExclB`; `vc_*` laws are library, not manifest | new |
| kept | `PctxUExcl` on `pctx_wty_keep`/`_same`/`_moved`/`_res`, `pctx_uniq_bor_ok && pctx_uexcl`, U-6, `type_write_proj_instr`; inlined `pctx_shr_bor_ok` (UP-d36) | — |
| examples | union_pool.v rewritten with generic rules (programs lose the pool-close step); `cell_union`, `maybe_uninit` programs restored; `get_a`, `shr_cell` specs restored (D9); new `ex` (§5.1), cell-next-to-valid (§5.3), move out below `&mut` (R9) | proofs/specs |

Internal: the backend parameter of the interpretation (with `[]` defaults), frames with backend
output, `pctx_xacc`, `hole_ok` back to memory-model's form, `unblock_tctx_oplace`/`_deep`
without `PctxUExcl`, deletion of `union_pbnode`, `upooled`, `upool_field`, `union_focus`,
`upassive`, `ufpassive`, `uent_ok`, `urole`, `lty_pgho`, `union_fstep_open/close`,
`hole_ucond`, `hole_keep`, the UP-d14 lemmas.

### 7.2 Versus memory-model (f3733d84)

The UP list of UP-d50 (`UnionFieldLty`/`PUnion` → `UnionLty`/`PUnionF`; R1/R4 deleted; U/F/I/IL/
W0/view fold new or restated; `PctxUExcl` on `pctx_wty_keep`, `pctx_uniq_bor_ok`, U-6,
`type_write_proj_instr`; `pctx_shr_bor_ok` inlined; `prfn_sval` over all entries), **minus**:
the pool rules and `ushr` (never reach memory-model), the `b = false` conjuncts, the
`hole_keep` premise of `tctx_oplace_change_fhole` (back to memory-model's), and UP-d26's
`lty_no_opened` restriction; and with U-6's premise `NoCell (𝔄l !!ₗ i)` (present on memory-model)
deleted. `PUnionF`'s sibling type differs from both.

## 8. Migration, stages, estimate

### 8.1 What of union-places is reused

Reused as is: `UnionLty`'s optional children, `upat`, `uftys`, the refinement `rc * plist (option
prfn)`, `lty_rfn_union`, `prfn_bmask`/`bmask_merge`/`prfn_uchunks`, `pctx_get`/`set`/`bset`/`path`
at `PUnionF`, `pctx_uexcl`/`PctxUExcl` and its instances, (U)/(F)/(I)/(IL)/(W0)/U-6 statements
(minus premises), the view rules, `PctxUExcl` in the write and borrow rules, all example
programs and most proofs. Rewritten: the union node, its frame and split law, the `owned_bytes_unblock`
union case, the union cases of `bown_obs.v`/`pctx_tree.v`/`pctx_acc.v`, the proofs of
(U)/(F)/(I)/(W0)/U-6. Deleted: pool mode (place_union_pool.v, `union_pbnode` and helpers), the
focus/passive machinery, `hole_ucond`/`hole_keep`.

### 8.2 Branch plan (revision 2: user decision)

Everything stays on one branch until the counting design is done, with **one merge into
memory-model at the end**. The branch is `union-places` itself (or `union-counting` cut from its
tip `e738875b`; the same history). Consequences:
- UP-d51 (a cell field shared next to a valid field in pool mode) is **superseded**: nothing is
  implemented for it; §5.3 is the counting version.
- Pool mode (place_union_pool.v, `union_pbnode`, `upooled`, `upool_*`, the `ushr` flag and the
  `b = false` conjuncts) is deleted in stage C1, so the pool rules never reach memory-model's
  interface. Its examples (union_pool.v) are rewritten with the generic rules in C5.
- The statement diff at the merge is the one of §7.2 (memory-model to the final state); the
  intermediate union-places statements (pool rules, `hole_keep`, UP-d26) never reach memory-model.
- Stages that are independent of counting come first (P1–P3 below): they are small, each is green
  on the union-places design, and they produce byte-layer lemmas (cell-aware split/join, cell
  forget) that the counting stages reuse.

### 8.3 Stages (on the union-places branch; gate `make -j16 vos && make -j16 vok` per stage; one merge at the end)

| stage | content | days | risk |
|---|---|---|---|
| P1 (D10) | cell-aware union join `bytes_frz_union_fold_cell` (and the matching split for (U)): several valid entries, cell entries apart (`union_fok`'s cell clauses, `gcells_union_field`); U-6/(W0) lose `NoCell (𝔄l !!ₗ i)`; `cell_union`, `maybe_uninit` back to their memory-model programs | 1–2 | medium (byte layer) |
| P2 (D8) | (I)/(IL) at fields with cells: forget the cells (`gcont_cell` + `gcont_forget_open_dec` per cell under one `gcells_open_with`), the field's bytes merged into the chunks, spec over `ufield_forget`; `NoCell (𝔄l !!ₗ j)` deleted; example: invalidate a valid `PCell` field and write the other field | 1–2 | low–medium |
| P3 (D9) | subset view unfold (§5.5): `lty_rfn (UnionLty …)` keeps unowned entries, `lty_vin` `None, _ => True`, the owned node checks the exact pattern; `get_a`, `shr_cell` specs restored | 1–2 | medium (refinement law L1 in owned mode) |
| C0 | `guarding/lib/vcounting.v` (§2.1), batched laws, `bkb`/`bk_wf`/`bkfbytes`, the §2.2 guard chain, `bytes_frz_b` and its structural lemmas (length, slices, app, alignment, timeless) | 2–3 | low |
| C1 | interpretation: backend parameter with `[]` defaults; backend cases of every byte-owning leaf/node; `union_cnode`, `lty_excl`, `ucover`; **delete pool mode** and focus/passive; ltype.v lemmas (`ltype_own_bown`, `ltype_obown_split`, depth monotonicity, otoks) | 5–7 | high (volume) |
| C2 | lpath.v (`PUnionF` with lty siblings, frames with backend output, `pctx_*` cases); split law; `bown_obs.v`, `bmask_plug.v`, `pctx_tree.v` union cases; shared accessor; `pctx_xacc` with `lty_tokconv` and the conversion lemma, including the emptying and rebuilding of inner unions (D16); `owned_bytes_unblock` union case; `Uniq`-mode body updates (R3) | 8–11 | **highest** |
| C3 | place files: generic rules at token holes (guarded reads R13, moves, shares and reshares, unblocks, byte-preserving conversions, forget, give-up/resolve R2); write/borrow/memcpy/two-phase/droppable via `pctx_xacc`; delete `hole_ucond`/`hole_keep` | 4–6 | medium–high |
| C4 | union rules re-proved on the counting node: (U)/(F)/(I) node form/(IL)/(W0)/U-6 (reusing P1/P2's lemmas), view rules (P3's form); optional (V), `PctxUExclB` | 2–3 | medium |
| C5 | examples: port the union example files and compound_box_union.v/opened.v; union_pool.v rewritten with generic rules; new `ex`, cell next to valid, nested cells (§5.8), nested unions (§5.9: N9.1 and N9.2 in all orders, N9.4 inner write), move out below `&mut`; manifest, `make interface`, `make interface-axioms`; mark UP §2.6 and UP-d42–d51 superseded; full `make clean && make -j16` before the merge | 4–5 | low–medium |

Total **28–41 working days** (P1–P3 3–6, C0–C5 25–35; C2 dominates; revision 3 added 2 days for D16 and the nested examples). C1+C2 cannot pass `vok`
separately (as UP S1+S2); P1–P3 and C0 each can. Fallback inside the plan: restrict the backend
to the constructors that can occur in union fields in the examples (leaves, structs, arrays, sums,
pointers, nested unions) and make the others `False` at `bk ≠ []` (saves 2–3 days of C1/C3;
regresses unions containing opened, resolved, maybe-moved or slice places in a field, none in the
examples).

### 8.4 Cheap alternative (not recommended)

Keep union-places and add one rule: share a passive sibling `j` whose byte range lies inside a
shared-blocked leaf of the focus, at `β ⊑ α` (its guard is `@[β] &&> @[α] &&> bytes`), lending
only `j`'s ghost part. This types the example exactly (`b = [0,4)` ⊆ `a.0 = [0,4)`, and `y` ends
before `x`), then (I) of `b` and the usual `&mut u.a.1`. It fails as soon as `b` covers `a.1`
(e.g. `b: u64`) or `y` outlives `x`. 2–3 days.

## 9. Decisions (with recommendations)

- **D1 — scope.** (a) This design. (b) The cheap rule of §8.4. (c) Keep union-places.
  **Recommend (a)**: it is the user's proposal, it removes the two-mode design and its
  restrictions (UP-d7, d14, d26, d42, d51, the pool rules, `NoCell (i)`), and every Rust pattern
  of shares and reads over overlapping fields becomes the generic rules.
- **D2 — the RA.** (a) `vcounting.v` (keyed by location, value agreement, one counter per key).
  (b) counting.v keyed by `(ℓ, b)` plus a node pin. (c) Per-byte fractions. **Recommend (a)**:
  agreement removes every "same bytes" premise from non-exclusive closers; (c) has no reserve to
  issue a share of a byte whose holder has lent its part.
- **D3 — granularity.** Per byte (needed, §2.3).
- **D4 — where the storage lives.** (a) One instance per unfolded node, the backend a stack of
  names passed to children. (b) Global instances per nesting depth (typeG), the backend a depth.
  **Recommend (a)**: (b) needs lazily allocated instances whose stored resource refers to the
  previous one; (a) costs the existential `γ` in frames (R15).
- **D5 — backend coverage.** Generic over all constructors (with `[]` defaults), or the fallback
  of §8.3. **Recommend generic**, falling back if C1 overruns.
- **D6 — the exclusivity premise.** (a) Field-level `PctxUExcl` (kept). (b) Add the byte-level
  `PctxUExclB` as a disjunct (layout-computed; more permissive than Rust). **Recommend (a) now, (b)
  later on demand**; with (a) the example has one (I) step.
- **D7 — the exclusive set.** (a) Computed from the place type (`lty_excl`). (b) An RA authority
  `● X`. **Recommend (a)**.
- **D8 — (I) at fields with cells (revision 2).** (A) forget the cells (`gcont_forget`), label
  bytes become plain bytes, spec over the new bytes; (B) require the permission and destroy the cell
  (exact contents bytes); (C) keep `NoCell`. **Recommend (A)** (§5.7), stage P2; (B) only as an
  optional companion rule.
- **D9 — subset view unfold** (restores `get_a`, `shr_cell`; independent of counting). **Recommend
  yes**, stage P3.
- **D10 — `NoCell (𝔄l !!ₗ i)` of U-6/(W0).** **Recommend deleting** it with the cell-aware join
  (restores `cell_union`, `maybe_uninit`), stage P1.
- **D11 — migration (user decision).** One branch on top of union-places, one merge at the end;
  UP-d51 superseded; pool mode deleted in C1 (§8.2).
- **D14 — nested cells: relax `union_fok`'s apartness to the label bytes** (§5.8 N7)? **Recommend
  no** for now (value-layer change, 2–4 days, no example needs it).
- **D15 — `PctxUExclB` for fields with cells** (§5.8 N5): a sibling of a field holding cells is
  always disjoint from it, so the byte-level premise always holds there. **Recommend** adding it
  together with D6 (b) if an example writes the plain part of a cell-carrying field while the other
  field is valid; otherwise invalidate the other field first.
- **D16 — exclusive holes containing an unfolded union** (§5.9 N9.3). (a) `lty_tokconv :=
  lty_forget`, the conversion empties and rebuilds inner nodes; (b) exclude them (a new premise on
  `pctx_wty_keep`, which writes over any `lty_forget` hole today). **Recommend (a)** (+1 day in C2,
  no statement change).
- **D17 — copy reads and exact shares of a whole union with outstanding inner shares** (§5.9
  N9.3): admit `UnionLty` in `lty_vcleaf`/`lty_vcl`/`lty_shrinb false` (UP §3.7; unions are exact).
  Pre-existing on union-places, independent of counting. **Recommend** it as an optional stage
  after C4 (1–2 days), not required for the merge.
- **D12 — (V) validate by transmute.** Optional, after C4.
- **D13 — `inv` at union fields.** Keep `false`.
