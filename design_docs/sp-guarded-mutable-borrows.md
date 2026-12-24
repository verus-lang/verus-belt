# Storage protocols with guarded mutable borrows (design)

Status: implemented through stage F (2026-11-19); the outcomes and deviations are in §15–§18.
The design sections (§1–§14) are the original design (branch `sp-gmb-design`, off
`memory-model` at 699f50c; line numbers refer to that commit).

**Goal.** Generalize GMB (`guarded-mutable-borrows-plan.md`) to Verus-style storage protocols
(`VerusSP`). A protocol should be able to hand out a **mutable** borrow `&uniq{κ}` of a stored
component, given a mutable borrow `&uniq{κ}` of one protocol element and a shared borrow
`&shr{κ}` of another. Today it can only hand out guards of stored components (`&shr{κ}`). In
VerusSP the protocol state is a monoid. This design adds the extra state that tracks the
ongoing borrows, and states the laws a user must prove.

Contents:
1. VerusSP today
2. GMB today
3. What has to be generalized, and the main difficulty
4. The proposal: a cheap rule without new state (stage B)
5. The proposal: the extended protocol state (the GMB generalization)
6. Laws
7. Operations
8. Typing rules
9. Soundness sketch
10. Prophecies
11. Example protocols
12. Decisions
13. Staged plan
14. Risks

---

## 1. VerusSP today

### 1.1 The protocol (pure part, `typing/proph_protocol.v`)

- **`VerusSP K V P`** (`proph_protocol.v:36`) has:
  - a commutative monoid `(P, vsp_op, vsp_unit)`;
  - a *prophetic* relation `vsp_rel : P → gmap K V → proph_asn → Prop` between the composite
    of all protocol elements and the stored map.

  There is no validity predicate: `vsp_vra` (`:115`) gives `vra_valid _ _ := True`, and an
  invalid composite is one that satisfies the relation for no store.
- **Derived notions:**
  - `vsp_incl` (`:58`);
  - `vsp_guards p b π := ∀ q t, vsp_rel (p ⋅ q) t π → b ⊆ t` (`:61`);
  - `vsp_exchanges p1 b1 p2 b2 π` (`:63`): for every frame `q` and store `t1`, there is a `t2`
    with `t1 ∪ b1 = t2 ∪ b2`, both unions disjoint;
  - `vsp_exchanges_nondeterministic` (`:72`), with a choice function `fsel q t1`;
  - `vsp_deposits` (`:80`), `vsp_withdraws` (`:84`), `vsp_updates` (`:88`). All three are
    special cases of exchanges (`:91–113`).

  The user proves these laws for **all frames** `q`. The library never knows which part of
  the composite another party owns.

### 1.2 The model (`proph_protocol.v`, section `StorageLogic`)

- **One ghost name `γ`** of `authUR (vra_carUR (vsp_vra K V P))`. It holds:
  - `sp_own γ p := own γ (◯ p)` (`:154`);
  - the authority `● total`.
- **The invariant is `ownI γ`**: the ghost name doubles as the invariant name.
  - `sp_inv_body γ g` (`:145`) := `∃ (total, t), own γ (● total) ∗ ⌜∃ π, vsp_rel total t π⌝ ∗
    ⟨π, vsp_rel total t π⟩ ∗ [∗ map] k ↦ v ∈ t, g k v`.
  - `sp_sto γ g` (`:151`) is the persistent knowledge of that invariant.
  - The typing layer requires `{[γ]} ⊆ ↑NllftG ∖ ↑prophN` (`protocol.v:68`).
- **Guards** (`sp_guard`, `:257`): from `⟨π, vsp_guards p b π⟩` we get
  `sp_own γ p &&{E}&&> ▷ [∗ map] b, g`. This is a pure ∧-argument. The guarded fragment gives
  `p ≼ total` (`auth_frag_conjunct_to_incl`, `:186`). Then:
  - if `b ⊆ t`, the stored resources are split;
  - otherwise the two observations give `⟨π, False⟩`.

  Nothing is opened ∗-wise.
- **Exchanges** (`sp_exchange_with_extra_guard_general_with_later`, `:335`):
  - The guard of the *shared* extra element `q` is opened together with the invariant
    (`lguards_open_two_simultaneously`, `:364`).
  - `andsep_to_sepand_ucmra` (`:409`) separates the guarded `◯ q` from the authority, so
    `p1 ⋅ q ≼ total` holds ∗-wise. This costs `▷^n`.
  - The new store `t2` is taken from a satisfying `π0` (`proph_inv_obs_sat`, `:442`). It does
    not depend on `π`, because it is determined by `(t1 ∪ b1) ∖ b2` (`:465`).
  - The plain `sp_exchange`, `sp_deposit`, `sp_withdraw` and `sp_update` (`:503–584`) are
    instances of this lemma.

### 1.3 The typing interface (`typing/protocol.v`)

- **Stored values are ghost.** They are `tyC : ghost_type ℭ`: non-prophetic, with constant
  `vπ` (`type.v:981`). They are typed as `tracked_ty tyC`, which is zero-sized
  (`tracked.v:11`).
  - Real values can be stored only as `storable_ty ty` (`protocol.v:24`). It **shares the
    value up front** at a fresh lifetime `α` (`storable_new`, `:168`).
  - So a stored real value is read-only: `storable_borrow` (`:237`) gives `&shr`, and
    `storable_into_inner` (`:203`) ends `α`.
- **The protocol resource** is `storage_resource_ty` (`:64`). It is a ghost type over
  `(γ, p)`, with ownership `⌜{[γ]} ⊆ …⌝ ∗ sp_sto γ g ∗ sp_own γ p`.
  - Its sharing predicate is the default one, a guard of the ownership:
    `ty_of_gt`/`default_shr` (`type.v:989`).
  - `sr_shr_elim` (`protocol.v:491`) turns `&shr{κ} srty` into
    `@[κ] &&{↑NllftG; S d + 1}&&> sp_sto ∗ sp_own γ p`.
- **Rules:**
  - `typed_sp_alloc` (`:315`), `join` (`:335`), `split` (`:354`), `exchange` (`:374`),
    `deposit` (`:399`), `withdraw` (`:420`), `update` (`:441`), `exchange_nondeterministic`
    (`:460`);
  - `typed_sp_guard` (`:528`), `join_shared_to_target` (`:563`), `weaken` (`:607`),
    `validate` (`:650`), `exchange_with_shr` (`:690`, `_nondeterministic` `:734`),
    `validate_with_shr` (`:786`).

  `&uniq{κ} srty` appears only in `validate_with_shr`, where the borrow is given up.
- **How a guard of a component is produced** (`typed_sp_guard`, `:528–561`):
  1. `sr_shr_elim` gives `@[κ] &&{S d+1}&&> sp_own γ p`.
  2. `sp_guard` gives `sp_own γ p &&> ▷ g k s`.
  3. `guards_transitive_additive` composes them.
  4. `ghost_shr_intro` packages the result as `&shr{κ} (tracked_ty tyC)`.
- **Clients.** No file outside `proph_protocol.v` and `protocol.v` uses `typed_sp_*`,
  `storage_resource_ty` or `sp_exchange`.

**Limits today.** Mutable access to a stored component needs `withdraw`, which moves the
component out of the protocol. There is no `&uniq` of a stored component. In particular, there
is no way to tie the component to a Rust lifetime so that it comes back without the
borrower's cooperation.

## 2. GMB today

### 2.1 The abstraction (plan §1, `lifetime/guarded_bor.v:10–55`)

An instance `γ` splits the contents `c s t` into:
- the **move right** `gmb_a γ s` (owned by the cell, `pcell_ty`);
- the **permission** `gmb_b γ t` (owned by `cell_points_to_ty`).

The laws:
- (L0) `gmb_create`, `gmb_destroy`;
- (L1) `gmb_move` (`:770`): the owner of `a` takes the contents out without learning `t`;
- (L2) `gmb_share` (`:856`): guards of `a` and of `b` give a guard of `c`; (L2f)
  `gmb_freeze` (`:902`);
- (L3) `gmb_lend*` (`:1146–1230`): **a shared `a` (`@[κ] &&> gmb_a γ s`) and a mutable
  `b` (`&{κ} (∃ t, gmb_b γ t)`) give a mutable `&{κ} (∃ t, c s t)`**;
- (L3p) the prophetic lend for `&uniq` bodies: `gmb_lend_proph_map_lazy`
  (`guarded_bor_proph.v:115`) and `gmb_lend_uniq` (`gmb_uniq.v:51`);
- (L4) after `κ`, each side gets its part back without the other's cooperation.

### 2.2 Lifetime-logic extension (`lifetime/lifetime_full.v`)

- `special_open κ` (`:111`) is timeless (`:117`) and not persistent.
- `llftl_special_open_guard` (`:2254`): `special_open κ &&{↑NllftG ∪ ↑NllftO}&&> @[κ]`, at
  step-index 0.
- The special accessors hand the token out and require the back-map to return it. The
  back-map runs at `↑NllftUsr ∪ ↑NllftUsr2`:
  - `llftl_bor_acc_special` (`:2347`), `_guarded` (`:2366`), `_guarded_dead` (`:2387`);
  - the indexed versions (`:2410`, `:2421`, `:2434`);
  - the prophetic versions: `proph_idx_bor_gen_map_special(_dead)` (`util/proph_bor.v:616`,
    `:681`).
- The plain guarded accessor with a dead token in the back-map is
  `llftl_bor_acc_guarded_dead` (`:2133`).
- `proph_idx_bor_gen_map` (`proph_bor.v:495`) is the non-special prophetic map.

### 2.3 The model (`guarded_bor.v`)

- **States.**
  - The `b` side: `GmbIn t | GmbOut s κ lz | GmbPend s κ γc γp | GmbGone` (`:65`).
  - The `a` side: `GmbHere s | GmbMoving t | GmbDestroyed` (`:77`).
  - Each is kept as two half-authorities, one in each invariant.
- **`gmb_inv`** (`:363`) is made of:
  - the state invariant: a guard `True &&{↑NllftUsr2}&&> …` (`:319`) that holds `c` when
    idle (`:309`);
  - `other_inv` in `NllftUsr` (`:329`, `:358`). In state `Out s κ` it holds the token
    `special_open κ`, the guard `special_open κ &&{↑NllftG ∪ ↑NllftO; n}&&> gmb_a γ s`, and
    prepaid credits `£ (1 + n)`;
  - the settle lock `inv gmbLN`;
  - `⌜gmb_bmask γ ## ↑gmbN⌝`.
- **(L1)** refutes the lent-out state. The owned `gmb_a γ s`, together with the stored guard
  and the token, gives a second `gmb_a`, which is a contradiction. This is a one-time use of
  the prepaid credits.
- **Lazy lends** (needed for `&uniq` bodies, whose contents are behind `guarded_upd`;
  `type.v:168`):
  - The back-map stores the final payload with a settle law at the bytes mask (`:279`) in a
    claim invariant (`:288`).
  - The first of the owner (`gmb_move`) and the lender (`gmb_claim_take`, `:1101`) settles.
  - `gmb_claim_take` keeps the lock invariant `gmbLN` **open while it forces the payload**.
    This is why the bytes mask must be disjoint from `gmbN` (`gmb_create_mask`, `:598`). The
    typing layer uses `lazyB` (`gcont.v:76`); `lazyE` (`gcont.v:60`) contains `gmbN`.

### 2.4 The PCell client

- `pcell_ty` (`pcell.v:59`) owns only persistent facts. Its move right is in its bytes:
  `guard_pcell_gca` (`:112`) turns a guard of the bytes of a cell into a guard of
  `gmb_a γ l`.
- `cell_own` (`:237`) is `gmb_b γ fv` plus registry facts.
- `type_pcell_borrow_mut_instr` (`pcell_borrow.v:93`) takes `&shr{κ} (pcell_ty _)` and
  `&uniq{κ} (cell_points_to_ty ty)`. It works in three steps:
  1. It opens the permission's body (`uniq_body_open`) to learn `γ`.
  2. It closes the body again.
  3. It calls `pcell_lend_uniq` (`pcell.v:613`, which is `gmb_lend_uniq`).

  The permission's prophecy `(g, x)` is pre-resolved to `(g, x')`, where `x'` is the prophecy
  of the new borrow.

**What GMB contributes to this design:**
- a lent-out state recorded in an *authority*, so that any later claim on the component is
  refuted by agreement, not by separation;
- the special token, which proves "the lend's lifetime is alive" until its back-map has run;
- lazy lends: pending states, claims, the settle lock and the settle mask;
- the prophecy value map `fπ` of the lender's old borrow.

## 3. What has to be generalized, and the main difficulty

We want a rule of this shape:
```
&shr{κ} srty(γ, p_s)  ∗  &uniq{κ} srty(γ, p_m)   ⟹   &uniq{κ} (tracked_ty tyC)   (component k)
```

During the borrow, component `k` is **physically absent** from the store (the new borrow holds
it), but nobody may observe that. Three parties have to be considered:

1. **Guard holders of `k`** (`sp_guard` users), who would read the component while it is
   being mutated. They must be refuted.
2. **A second lender of `k`.** It must be refuted.
3. **Exchangers.** Any owner of an element `p1` may run a user-proved exchange law, which
   holds for all frames. If the frame contains `p_s ⋅ p_m`, a "pin" law can guarantee that the
   exchange leaves `k` alone. But the frame contains `p_s` only if `p1` is **disjoint from the
   shared `p_s`**.

   Physically this is always true, since `p_s` is owned by somebody else's borrow. Logically
   it is hard to show:
   - With `p_s` only *guarded*, the ∧-reasoning of §1.2 gives `p1 ≼ total` and `p_s ≼ total`,
     but not `p1 ⋅ p_s ≼ total`.
   - Opening the guard of `p_s`, as `sp_exchange_with_extra_guard` does, costs `▷^n` for an
     `n` that the exchanger does not know. It would have to be paid on *every* exchange
     during the lend, so GMB's prepaid one-time refutation does not apply.
   - Several lends that depend on the *same* share cannot be told apart by the pure
     check `p1 ⋅ p_s ≼ total` (details in D2).

   This is where the protocol state needs extra structure. In the PCell case it is the
   *owner* who must be stopped from moving (L1) while the cell is shared.

The design therefore has two layers:
- **Stage B (§4).** If `p_s` is not needed (the lender's element alone keeps the component in
  place), lending is a withdrawal into a borrow plus a deposit at the end. This works over the
  **existing** VerusSP model, with no new state.
- **Stages C–E (§5–8).** For the general case, which is the real GMB generalization (an owner
  who regains full rights after its share ends, without the lender), the protocol state gets
  **registered shares** and **lend records**.

## 4. The cheap rule without new state (stage B)

**Idea.** The user encodes the ongoing borrow in `P`, with an element `lent` (e.g. `HeldOut`
for a Mutex guard). A mutable borrow of a component is then:
- `vsp_withdraws p_m lent {[k := v]}` *into the new borrow*;
- `vsp_deposits lent {[k := v']} (upd v')` for every final value `v'`.

Guards of `k` during the borrow are refuted automatically: `k` is genuinely not in `t`, so
`sp_guard`'s case split yields `⟨π, False⟩`. A second lend is refuted in the same way.

**Statement sketch** (new file `typing/protocol_borrow.v`; `upd`/`updπ` are rule parameters,
like `fsel` in `typed_sp_exchange_nondeterministic`):
```coq
Lemma typed_sp_borrow_mut (k : K) (upd : ~~ℭ → ~~𝔄) (updπ : ℭ → 𝔄) κ (p1 p2 p3 : path)
    (tyA : type 𝔄) E L I :
  (∀ v π, vπ (upd v) π = updπ (vπ v π)) → lctx_lft_alive E L κ →
  typed_instr E L I +[p1 ◁ᵥ &uniq{κ} srty; p2 ◁ᵥ ghost_ty tyA; p3 ◁ᵥ ghost_ty tyC]
    (SP_BorrowMut: p1 p2 p3) (λ v, +[v ◁ᵥ &uniq{κ} (tracked_ty tyC)])
    (λ post '-[bor; lent; s], λ mask π, let '(l, (γ, p), _, _, _, _) := bor in
       vsp_withdraws p lent {[k := s]} π ∧ (∀ s', vsp_deposits lent {[k := s']} (upd s') π) ∧
       ∀ bor', uniq_bor_current bor' = s →
         uniq_bor_future bor π = (γ, upd (uniq_bor_future bor' π)) →
         uniq_bor_thin_ptr bor' = l → post -[bor'] mask π).
```

**Proof plan.** It is one call to `uniq_body_transform_dep` (`uniq_util.v:2409`).
- **Forward** (mask `E ⊇ Nllft ∪ prophN ∪ uniqN ∪ gmbN`): inside the payload's lazy ghost
  update, `sp_withdraw` (`γ ∈ NllftG ⊆ Nllft`) gives `▷ g k s` and `sp_own γ lent`.
- **Ghost way back** (at `lazyE`): it captures `sp_own γ lent` and the deposit observation,
  and runs `sp_deposit` (`{[γ]} ∪ ↑prophN ⊆ lazyE`). It returns
  `sp_own γ (upd v')`, i.e. the lender's ownership at `(γ, upd v')`.
- **Value map.** `fp` need not be injective (`_dep`): constant `upd`, as for a token that does
  not record the value, is allowed. The dependency premise holds because `tyC` values are
  constant.
- **Prophecy.** `⟨π, π ξ = (γ, updπ (π ζ))⟩`, as in `type_pcell_borrow_mut_instr`.

**Variant `typed_sp_borrow_mut_with_shr`.** It also takes `&shr{κ} srty(p_s)`, used as an
**extra guard for the withdrawal only** (`sp_exchange_with_extra_guard_with_later`, with law
`vsp_exchanges (p_m ⋅ p_s) ∅ (lent ⋅ p_s) {[k:=v]}`). The deposit law must hold without
`p_s`, because at the return the share may be gone.
- This lets `p_s` *check* something at the start.
- It does **not** give GMB's (L1)/(L4). An owner of `p_s` who may withdraw `k` (e.g. a move)
  would need its withdrawal law to hold also in frames that contain `lent`, where `k` is
  absent. The law is then unprovable, because the relation cannot tell a shared `p_s` from an
  owned one. This is why §5 exists.

**What stage B covers:**
- Mutex guards (`deref_mut`);
- RefCell's `RefMut`;
- a slot map that lends slot `i` through its slot permission while other slots are guarded.

See §11. The stored component comes back only when the lender's lazy update runs, i.e. when
the lender's old borrow is used again. If the lender abandons it, `k` stays withdrawn, which
is harmless when nobody else can withdraw `k`.

## 5. The extended protocol state (the GMB generalization)

A new library `gsp` ("guarded storage protocol") over the same `VerusSP` class. The stored
values and the user's relation are unchanged. The **library** state is:

| Component | Type | Fragments (owner) | Role |
|---|---|---|---|
| `free` | `P` (auth of `vsp_vra`) | `sp_own γ p` (owners) | elements owned ∗-wise |
| `Sh` | `gmap shid (P * lft)` (ghost map) | `gsp_reg γ i p α`, exclusive (in the sharer's borrow) | **registered shares**: `p` is shared until `α` ends |
| `L` | `gmap K lrec` (ghost map) | `gsp_lent γ k r`, exclusive (held by the lend: its back-map, or the claim) | **lend records**: ongoing mutable borrows |
| `t` | `gmap K V` | — | the components physically present |

A lend record `r : lrec` contains:
- `lr_pm : P`: the lender's element, taken out of `free`;
- `lr_v : V`: the value of `k` **at the start of the lend** (a stale value);
- `lr_upd : V → P`: the lender's element after a write;
- `lr_sh : option shid`: the registered share it depends on (`None` if `p_s = ε`);
- `lr_κ : lft`;
- `lr_ph : Out | Pend γc`.

Derived from the state:
- **`total σ := free ⋅ Π_{i} (Sh !! i).1 ⋅ Π_{k} (L !! k).lr_pm`** is the composite seen by
  the relation.
- **`virt σ := t ∪ (lr_v <$> L)`** is the store seen by the relation. Lent keys appear at
  their stale values, and `dom t ## dom L`.

**Why each piece is needed:**
- **`L` is a separate authority.** `p_m` leaves `free`, so a guarded fragment `p'` satisfies
  `p' ≼ free` by ∧-reasoning (per component of the auth). Hence `p' ⋅ p_m ≼ total`, which is
  what refutes guards of `k` and second lenders (law LND-excl, §6). If `p_m` were kept as an
  ordinary fragment inside the invariant, a guard could be guarding *that very* fragment, and
  ∧-reasoning would not separate it. GMB has the same reason for its `b_out` state.
- **`Sh` is a separate authority.** This is the answer to §3. An exchanger's `p1 ≼ free` is
  *by construction* disjoint from every registered share. So every frame of every exchange is
  `(free / p1) ⋅ Π Sh ⋅ Π L`, which contains `p_s ⋅ p_m` for each ongoing lend, and the pin law
  keeps lent keys untouched. No guard is opened and no credits are spent. Two lends from one
  share name the same `shid`, so the share is counted once.
- **Stale values in `virt`.** With them, the user's laws (exchanges, the PCell move, …) are
  stated about the "idle-looking" state. The library refutes every physically impossible case
  (§9). The write law is applied once, at settlement.
- **`Out` holds `special_open κ`.** Once `α` (with `κ ⊑ α`) is dead, an `Out` record of a share
  is refuted: `llftl_special_open_guard` at step-index 0 gives `@[κ]`, against `[†κ]`. This is
  needed to unregister a share. GMB's stored share guard and prepaid `£ (1 + n)` are not needed,
  because registration already does that job.
- **`Pend`.** The back-map cannot force a lazy `&uniq` body (plan, "Why (L3p) fails"), so the
  final contents wait in a claim invariant (GMB phase 2b).

**Invariant** (`ownI γ`, as today, but with `γ ∈ ↑NllftUsr2`):
```
gsp_inv_body γ g := ∃ free Sh L t,
  own γP (● free) ∗ ghost_map_auth γS 1 Sh ∗ ghost_map_auth γL 1 L ∗ ⌜dom t ## dom L⌝ ∗
  ⌜∀ k r i, L !! k = Some r → r.(lr_sh) = Some i → is_Some (Sh !! i)⌝ ∗
  ⟨π, vsp_rel (total σ) (virt σ) π⟩ ∗ ([∗ map] k ↦ v ∈ t, g k v) ∗
  [∗ map] k ↦ r ∈ L, ⟨π, vsp_lends (sh_elem Sh r) r.(lr_pm) k r.(lr_v) r.(lr_upd) π⟩ ∗
     (* Out: *) special_open r.(lr_κ) ∗ ⌜r.(lr_κ) ⊑ α_of r⌝  (* or Pend: the claim inv name *)
```
- **Namespace.** `NllftUsr2` is reachable from back-maps (`↑NllftUsr ∪ ↑NllftUsr2`) and lies in
  `NllftG`, so the guards it produces fit the default sharing predicate. `NllftUsr2` is
  `NllftG.@"user"` and `prophN` is `NllftG.@"proph"` (`prophecy.v:546`), so they are
  disjoint.
- **Satisfiability.** The stored `⌜∃ π, vsp_rel …⌝` of `sp_inv_body` is dropped. Exchanges get
  satisfiability from `proph_obs_sat` (they have `prophN`). Back-maps, which do not have
  `prophN`, then never need it: they only combine observations, and `proph_obs_and`/`_impl`
  (`prophecy.v:1427–1433`) need no mask.

**Lazy machinery.** There is one claim invariant per pending lend, in namespace `NL.@"claim"`,
and a settle lock in `NL.@"lock"`. Its states are those of GMB's `gmb_claim_inv`: pending
(payload), being settled (lock token), settled (`sp_own γ (upd v')` deposited for the lender),
claimed.
- Each instance fixes a **settle mask** `EB`, with `EB ## ↑NL`.
- Ghost-valued stores need `EB = lazyE`; see D6.

## 6. Laws

### 6.1 New pure definitions (new file `typing/gsp_laws.v`, no Iris)

```coq
(* [p] keeps [k] in the store, in every state it is part of. *)
Definition vsp_pins p k π := ∀ q t, vsp_rel (vsp_op p q) t π → k ∈ dom t.

(* LND: component [k] (current value [v]) may be lent mutably out of the shared [p_s] and
   the mutably held [p_m]; after a write of [v'], [p_m] becomes [upd v']. *)
Definition vsp_lends (p_s p_m : P) (k : K) (v : V) (upd : V → P) π :=
  (* LND-guard: p_s ⋅ p_m determine the component (this is vsp_guards) *)
  vsp_guards (vsp_op p_s p_m) {[k := v]} π ∧
  (* LND-excl: no element compatible with p_m guards k *)
  (∀ p' q t w, vsp_rel (vsp_op (vsp_op p' p_m) q) t π → ¬ vsp_guards p' {[k := w]} π) ∧
  (* LND-write: writing v' through the borrow is a protocol step *)
  (∀ q t v', vsp_rel (vsp_op (vsp_op p_s p_m) q) t π →
     vsp_rel (vsp_op (vsp_op p_s (upd v')) q) (<[k := v']> t) π).
```

**How `vsp_lends` generalizes `vsp_guards`:**
- **LND-guard** is `vsp_guards` of the pair. So a lend is possible exactly where (L2)-style
  sharing is.
- **LND-excl** is the new exclusivity condition. It also refutes a *second* lend: a second
  lender's `p_s2 ⋅ p_m2` guards `k` by its own LND-guard, and is compatible with `p_m`.
  - An earlier formulation, "no compatible element *pins* `k`", is too strong. In a PCell
    protocol the move right `Cell` pins the component, and in a Mutex whose value is always
    present the unit pins it. See D4.
- **LND-write** is the protocol step at the end of the borrow. Applying it with the stale
  `virt` at settlement is sound, because nobody can have changed `k` (§9).

**Helper lemmas** (pure):
- `vsp_guards_pins`;
- monotonicity in `p_s`: from `vsp_lends p_s …` and `p_s ≼ p`, get `vsp_lends p …`. This lets
  a lend use the whole registered element.
- **frame stability**: if a frame contains `p_s ⋅ p_m` and LND-guard holds, every
  `vsp_exchanges` step keeps `k ↦ v` and has `k ∉ dom b1 ∪ dom b2`. This uses
  `t1 ∪ b1 = t2 ∪ b2` with `k ∈ t1, t2`.
- a sufficient condition for LND-excl (`vsp_excl_of_witness`): `p_m` records the value, and
  for each compatible `p'` and each `w` there is a frame of `p'` in which `k ↦ w' ≠ w` or `k` is
  absent.

### 6.2 Stage-B laws

These are only `vsp_withdraws` / `vsp_deposits` (§4); nothing new is needed.

## 7. Operations (Iris level, `typing/gsp_protocol.v`)

Here `gsp_sto γ g` is the persistent knowledge of the invariant.

- **Ported from `proph_protocol.v`, with the same statements but with `gsp_sto`:** alloc,
  guard, exchange (all variants), deposit, withdraw, update, validate, and with an extra guard.
  - The proofs change in one place: the frame is `(free / p1) ⋅ Π Sh ⋅ Π L`.
  - `t1`, `t2` are restricted to the non-lent keys, using frame stability (§6.1).
- **Registration** (a ghost update, mask `{[γ]}`, no credits, timeless parts only):
  - `gsp_register : sp_own γ p ==∗ ∃ i, gsp_reg γ i p α` (moves `p` from `free` to `Sh`);
  - `gsp_rekey : gsp_reg γ i p α ∗ [†α] ={↑NllftG ∪ ↑NllftO ∪ {[γ]}}=∗ gsp_reg γ i p α'`.
    It refutes the `Out` records on `i` with their special tokens. `Pend` records stay attached
    to `i`.
  - `gsp_unregister : gsp_reg γ i p α ∗ [†α] ={⊤-ish ⊇ EB ∪ ↑NL ∪ …}=∗ sp_own γ p`. It
    refutes `Out` records and **settles** the `Pend` records on `i`, by forcing their payloads.
  - A guarded `gsp_reg` gives a guard of `sp_own`-like knowledge `p ≼ total`, for the guard and
    exchange-with-shared lemmas.
- **Lend at the level of full borrows** (L3 analog, eager, for Iris clients; masks as in
  `gmb_lend`):
  ```
  Lemma gsp_lend E γ κ i p_s α p_m k v upd n G :
    ↑Nllft ⊆ E → Timeless G →
    llft_ctx -∗ gsp_sto γ g -∗ ⟨π, vsp_lends p_s p_m k v upd π⟩ -∗
    (@[κ] &&{↑NllftG; n}&&> gsp_reg γ i p_s α) -∗ κ ⊑ α -∗ £ n -∗
    &{κ} (∃ v0, sp_own γ (upd v0)) ∗ … (* the lender's element, as a family *) -∗
    (G &&{↑NllftG}&&> @[κ]) -∗ G ={E}=∗ &{κ} (∃ v', g k v') ∗ G.
  ```
  - It uses `llftl_bor_acc_special_guarded`: add an `Out` record, take `g k v`, and close with a
    back-map that deposits `v'`, applies LND-write and returns `sp_own γ (upd v')`.
  - The lender's input must be the family `∃ v0, sp_own γ (upd v0)` (with `upd v = p_m` at
    the start), as GMB's `&{κ} (∃ t, gmb_b γ t)`.
  - The `p_s = ε` version needs no share guard and no special token.
- **The lazy pieces** (for &uniq bodies):
  - `gsp_lend_start_lazy`;
  - `gsp_lend_stop_lazy` (back-map: `Out → Pend`, allocate the claim, return the token);
  - `gsp_claim_take` (needs `EB ∪ ↑NL`, so it runs at the typed level for ghost stores, D6);
  - `gsp_settle_finish` (deposit `v'`, LND-write, record removed).

  These are copies of `gmb_lend_start_lazy`/`stop_lazy`/`claim_take`/`settle_finish`
  (`guarded_bor.v:1037–1129`, `:573`).
- **(L3p) for `&uniq` bodies** (`typing/gsp_uniq.v`):
  - `gsp_lend_proph_map_lazy` is the analog of `guarded_bor_proph.v:115`, over
    `proph_idx_bor_gen_map_special_dead`.
  - `gsp_lend_uniq` is the analog of `gmb_lend_uniq` (`gmb_uniq.v:51`). Its permission type is
    the protocol resource and its contents type is `tracked_ty tyC`. Bytes are trivial on both
    sides. The value map `fv y := (γ, upd y)` need not be injective (use the `_dep` lemmas,
    `uniq_util.v:2300`, `:2409`).

## 8. Typing rules (`typing/gsp_typing.v`)

- **`gsp_ty`**: the protocol resource of a lend-capable instance, at value `(γ, p)` (same
  syn_type as `storage_resource_ty`).
  - **Ownership:** `gsp_sto γ g ∗ (sp_own γ p ∨ (∃ i α, gsp_reg γ i p α ∗ [†α]) ∨
    gsp_claim γ p)`. The three cases are: owned; a share whose lifetime has ended (the
    inheritance of a share); a pending return.
  - **Sharing predicate:** `∃ i α, κ ⊑ α ∗ (@[κ] &&{↑NllftG; n}&&> gsp_reg γ i p α)`.
    `ty_share` registers (`sp_own`), or re-keys (dead share), and closes the borrow with the
    registered fragment. The back-map is not needed: the closed contents
    `gsp_reg γ i p κ ∗ [†κ]` are themselves the second case. The mask of `ty_share`
    (`type.v:459`) contains `Nllft ⊇ NllftUsr2 ∪ NllftG ∪ NllftO`.
  - A claim cannot be registered inside `ty_share` for ghost stores (D6). Its share is the
    unusable `@[κ] &&> gsp_claim …`, and `typed_gsp_settle` (below) must be used before sharing.
- **`typed_gsp_unshare` / `typed_gsp_settle`:** normalize an owned or `&uniq` `gsp_ty` to
  `sp_own`, at mask `⊤ ∖ ↑advN`. Every owned rule calls them first (internally).
- **Ported rules:** all of §1.3, with the same statements, over `gsp_ty`.
  - `join_shared_to_target` needs a set of shares (R8); it can be left out at first.
- **The new rules:**
  ```coq
  Lemma typed_gsp_borrow_mut_with_shr (k : K) (upd : ~~ℭ → ~~𝔄) (updπ : ℭ → 𝔄) κ
      (p0 p1 p2 : path) E L I :
    (∀ v π, vπ (upd v) π = updπ (vπ v π)) → lctx_lft_alive E L κ →
    typed_instr E L I
      +[p0 ◁ᵥ &shr{κ} gsrty; p1 ◁ᵥ &uniq{κ} gsrty; p2 ◁ᵥ ghost_ty tyC]
      (SP_BorrowMutShr: p0 p1 p2) (λ v, +[v ◁ᵥ &uniq{κ} (tracked_ty tyC)])
      (λ post '-[(_, (γ', ps)); bor; s], λ mask π, let '(l, (γ, pm), _, _, _, _) := bor in
         γ = γ' ∧ vsp_lends ps pm k s upd π ∧
         ∀ bor', uniq_bor_current bor' = s →
           uniq_bor_future bor π = (γ, upd (uniq_bor_future bor' π)) →
           uniq_bor_thin_ptr bor' = l → post -[bor'] mask π).
  (* typed_gsp_borrow_mut: the same without p0 (p_s := vsp_unit). *)
  ```
  The proof follows `type_pcell_borrow_mut_instr`:
  1. Split `L` into a guard (`llctx_interp_make_guarded`).
  2. Open the lender's body once, to normalize to `sp_own`, and close it.
  3. Get `@[κ] &&{S d+1}&&> gsp_reg γ i ps α` from the share.
  4. Call `gsp_lend_uniq` with `£ (S d + 1)`.

## 9. Soundness sketch

The invariant states `⟨π, vsp_rel (total σ) (virt σ) π⟩`. For each lend record it also stores
`⟨π, vsp_lends …⟩`, and its share is registered.

- **Exchanges by others** (`p1 ∗`-owned, `p1 ≼ free`):
  - The frame `r` contains every `Sh` share and every `lr_pm`. So `p_s ⋅ p_m ≼ r` for each
    record.
  - Frame stability then gives: `k ↦ lr_v` is in `virt` before and after, and `k ∉ b1, b2`.
  - So the physical maps satisfy `t ∪ b1 = (t2 ∖ dom L) ∪ b2`, and the stored resources move as
    today.
  - This also covers the owner trying to move during a lend. Its `Cell` is registered, so it
    cannot own `Cell` in `free` unless the composite holds `Cell ⋅ Cell`. The relation is then
    false, and the observations give `⟨π, False⟩`.
- **Guards of `k` during a lend:**
  - The guard holder's `p' ≼ free` (or `≼` a share). So `p' ⋅ p_m` is part of `total`.
  - LND-excl of the record gives `¬ vsp_guards p' {[k:=w]}`, which contradicts the guard's
    observation, pointwise in `π`.
  - Guards of other keys: `b ⊆ virt` and `b ∌ k`, so `b ⊆ t`.
- **A second lend of `k`.** Its `p_s2 ⋅ p_m2` guards `k` (its LND-guard) and is compatible with
  the record's `p_m` (separate components). This contradicts the record's LND-excl.
- **Settlement / return.**
  - LND-write turns `rel(p_s ⋅ p_m ⋅ q, virt)` into `rel(p_s ⋅ upd v' ⋅ q, <[k:=v']> virt)`,
    for the current frame `q`, whatever happened in between.
  - The record leaves `L`, `upd v'` enters `free` (via the lender's claim), and `g k v'` enters
    `t`.
  - Nothing needs `p_s` to be in the frame at that moment beyond what the record guarantees.
    The record's share stays registered until the record is gone, because unregistration
    settles first.
- **(L4).**
  - The lender gets `sp_own γ (upd v')` through its claim (in the restored old body, blocked at
    `κ`).
  - The owner unregisters after `[†α]` (`κ ⊑ α`). `Out` records are refuted by their special
    tokens. `Pend` records are settled by the owner, by forcing the payload with the dead token
    and `EB`. Neither side needs the other.
- **Re-entrancy.** A payload whose forcing would settle the same lend is excluded by mask, as in
  GMB: the lock invariant stays open while forcing, and `EB ## ↑NL`.

## 10. Prophecies

- **The lender.** The lender's `&uniq{κ} gsrty` has prophecy `ξ` over `(γ, p)`. The lend
  pre-resolves it: `⟨π, π ξ = (γ, updπ (π ζ))⟩`, where `ζ` is the fresh prophecy of the new
  `&uniq{κ} (tracked_ty tyC)`. This is `fπ` of `proph_idx_bor_gen_map(_special_dead)`.
- **The final value.** The settled value `v'` is the final value of the new borrow, i.e. the
  value the controller of `ζ` holds. So the protocol state after the return is
  `upd v'` / `k ↦ v'`, which is consistent with the lender's prophecy.
- **The protocol state stays non-prophetic.** Elements are constant (`𝔄_const`), and `virt`
  holds concrete values. Only the observations are prophetic, as today.
- **Alternative (D3).** Apply LND-write at the *start* with the value `π ζ`, so that `virt`
  becomes a π-dependent map. This is not recommended.

## 11. Example protocols

### 11.1 Mutex guard (stage B)

- **Protocol.** `K = unit`. The elements are `Unlocked v`, `Held v`, `HeldOut`, and a flag
  token; the composite is invalid on two lock holders. The relation is
  `{() := v}` for `Unlocked v` / `Held v`, and `∅` for `HeldOut`.
- **Lock.** Exchange `Unlocked v` → `Held v`, together with the flag.
- **`MutexGuard::deref_mut(&'a mut self)`** is `typed_sp_borrow_mut` with:
  - `vsp_withdraws (Held v) HeldOut {[():=v]}`;
  - `vsp_deposits HeldOut {[():=v']} (Held v')`;
  - `upd := Held`.
- **Unlock** puts `Held v'` back to `Unlocked v'`.
- **Example to write:** lock, borrow mutably, write, end `κ`, unlock, lock again, and observe
  the new value.

### 11.2 RefCell (stage B)

- `RefMut` owns `MutTok v`; `Ref` owns `RdTok v`. `RdTok v` guards `{[():=v]}`, and a reader
  token is incompatible with `MutTok`.
- `Ref::deref` is `typed_sp_guard`. `RefMut::deref_mut` is as for the Mutex.

### 11.3 Slot map (stage B, or C with `p_s = ε`)

- `P` holds partial maps of slot permissions `SlotPerm i v`; the composite is invalid on a
  duplicate slot. `rel m t := t = m`.
- Lending slot `i` from `&uniq{κ} SlotPerm i v`, with `upd v' := SlotPerm i v'`, satisfies:
  - LND-guard;
  - LND-excl: a compatible `p'` lacks `i`;
  - LND-write.
- Other slots are guarded meanwhile through `&shr SlotPerm j w` (`typed_sp_guard`), or lent by
  other threads.

### 11.4 Arena / owner with slot permissions (stages C–E; needs `p_s`)

- **Protocol.** `Arena` (the owner) may `free_all` (withdraw all slots, given all
  `SlotPerm`s). It may also **move** a slot's contents (withdraw without the permission, like
  the PCell move), when it is not shared.
- **`&mut arena[i]`** takes `&shr{κ} Arena` and `&uniq{κ} SlotPerm i v`.
- **Laws.** LND-guard needs `Arena ⋅ SlotPerm i v`, because the owner's move can empty a slot,
  so `SlotPerm` alone does not pin it. LND-excl holds as for the slot map.
- **(L4).** After `κ` (and the share's `α`) end, the owner unregisters and may move slot `i`,
  even if the lender abandoned its borrow.

### 11.5 PCell as an instance (protocol level)

- **Protocol.** `K = unit`, `V = thin_ptr * FValue`. The owner side is `Here | Moving fv`; the
  permission is `Perm fv`. The relation requires exactly one owner item and one `Perm fv`, and
  then:
  - `Here` gives `t = {[() := (l, fv)]}` for some `l`;
  - `Moving fv` gives `t = ∅`.
- **The GMB laws as protocol laws:**
  - (L2): `vsp_guards (Here ⋅ Perm fv) {[():=(l, fv)]}`. It needs `l` in the element, or the
    guard form of `typed_sp_validate`.
  - (L1): a nondeterministic withdraw `Here → Moving fv` (`fsel` reads `fv` from the store,
    since the mover does not learn `fv` from `Perm`), and the deposit `Moving fv → Here` at any
    `(l', fv)`.
  - (L3): `vsp_lends Here (Perm fv) () (l, fv) (λ '(_, fv'), Perm fv')`. LND-excl needs
    `|FValue| ≥ 2`, otherwise `Here` alone guards the component.
- **Typing.** This is a *protocol* reading of GMB. Typing it with located contents (the store's
  `g () (l, fv) := gcont l m fv`, and `&uniq{κ} ty` at `l` instead of `tracked_ty`) needs the
  bytes path of `gmb_lend_uniq`. That is the optional stage G. **We do not propose porting
  `pcell.v`**, which stays on GMB.

## 12. Decisions

Each decision lists its options and the recommendation (**Rec.**).

**D1. Where the ongoing-borrow state lives.**
- (a) In the user's `P` (a `lent` element), with lend = withdraw + deposit. No library change,
  but it cannot express owner moves that depend on a share (§4).
- (b) Library-managed `Sh` and `L` with stale `virt` (§5).

**Rec.** Both: (a) as stage B (cheap; covers Mutex, RefCell, slot maps), (b) for the GMB
generalization.

**D2. How a shared `p_s` stays in every frame.**
- (i) Registered shares, a separate authority `Sh`. No credits; several lends share one share
  cleanly.
- (ii) GMB-style: store `special_open κ &&{n}&&> sp_own γ p_s` and `£ (1 + n)` per lend, and
  have every exchanger case-split on `p1 ⋅ p_s ≼ total`. This fails for several lends from
  one share: separate checks do not give one frame, and two guards of the same fragment cannot
  be opened together.
- (iii) Nothing, which is unsound.

**Rec.** (i).

**D3. The lent key in the relation.**
- (i) Stale value plus LND-write at settlement.
- (ii) Prophetic value `π ζ`, with LND-write at the start.
- (iii) Remove the key, and give the relation a lent-key-set argument. This needs a new class,
  and every exchange law would quantify over lent sets; owner moves stay inexpressible.

**Rec.** (i).

**D4. Formulation of exclusivity.**
- (i) LND-excl over guards (§6.1).
- (ii) Over pins: too strong, since PCell's `Here` and a Mutex's unit pin.
- (iii) A user-supplied capability predicate `vsp_cap : P → K → Prop`, with exclusivity
  laws. It breaks for readers (two compatible readers both hold the capability).

**Rec.** (i), plus the sufficient-condition lemma.

**D5. The lender's value map `upd`.**
- (i) Arbitrary, through the `_dep` uniq-body lemmas.
- (ii) Injective only, reusing `gmb_lend_uniq` as is.

**Rec.** (i). Constant maps (tokens) are common.

**D6. Settle mask and lock namespace.**
- (i) Per instance `(EB, NL)` with `EB ## ↑NL`. Ghost stores need `EB = lazyE` (their contents
  are under `guarded_upd lazyE`, `type.v:168`), so `NL` lies outside `lazyE`, and lender-side
  claims are settled only at the typed level (`typed_gsp_settle`; `gsp_ty`'s ownership has a
  claim case).
- (ii) Use GMB's arrangement, `EB = lazyB` and `NL ⊆ gmbN`, which only fits byte contents.
- (iii) Let the lender settle inside its lazy update without a lock. This is unsound under
  re-entrancy.

**Rec.** (i). Use (ii)'s instantiation for stage G.

**D7. Parallel library or in-place extension.** There are no clients of `typed_sp_*`.

**Rec.** New files `gsp_*`. Keep `protocol.v`/`proph_protocol.v` (stage B builds on them).
Revisit after stage E whether `srty` should become `gsp_ty` with `p_s = ε` defaults.

**D8. Special openings.**

**Rec.** None in stage B (single settler). Stage C uses the special accessors, so that `Out`
records can be refuted at unregistration and re-keying.

**D9. Invariant namespace.**
- (i) `ownI γ` with `γ ∈ ↑NllftUsr2`, dropping the stored satisfiability fact.
- (ii) Keep `NllftG ∖ prophN`. Back-maps could not reach the invariant.

**Rec.** (i).

**D10. The stored component types.**

**Rec.** Ghost values (`tracked_ty tyC`) first. Real located contents are stage G (bytes
through `gmb_lend_uniq`-style plumbing). `storable_ty` stays read-only.

## 13. Staged plan

Each stage is one merge with a clean full build. Line counts are estimates.

| Stage | Content | Files | Lines |
|---|---|---|---|
| A | Pure laws (§6), helper lemmas (frame stability, monotonicity, sufficient conditions); instances 11.1–11.5 with their laws proved | `typing/gsp_laws.v` | ~400 |
| B | `typed_sp_borrow_mut(_with_shr)` over the existing SP (§4, `uniq_body_transform_dep`); Mutex example: lock → deref_mut → write → end → unlock → relock | `typing/protocol_borrow.v`, `typing/examples/sp_mutex.v` | ~250 + ~250 |
| C | `gsp` Iris library: state, invariant, alloc; the ported guard/exchange family; register/rekey/unregister; eager `gsp_lend`; lazy start/stop/claim/settle. Tests (toy arena): lend; exchange other slots while lent; abandon the lender, end, owner unregisters and moves; two lends from one share; refuted double lend | `typing/gsp_protocol.v`, `typing/gsp_protocol_tests.v` | ~1200 + ~350 |
| D | (L3p) for `&uniq` bodies: `gsp_lend_proph_map_lazy`, `gsp_lend_uniq` | `typing/gsp_uniq.v` | ~300 |
| E | Typing: `gsp_ty` (ownership with three cases, registering `ty_share`, Send/Sync); `typed_gsp_settle/unshare`; port of the `typed_sp_*` rules; `typed_gsp_borrow_mut(_with_shr)`. Arena example (11.4) | `typing/gsp_typing.v`, `typing/examples/gsp_arena.v` | ~1100 + ~300 |
| F | Interface manifest entries; outcome notes in this file | `tools/interface/manifest.txt`, this file | ~50 |
| G (optional) | Located contents (PCell-style) for gsp | `typing/gsp_cells.v` | ~600 |

Stage B is independent of C–E and gives value immediately. A → C → D → E is the critical path.
Total, without G: about 4 100 lines.

## 14. Risks

- **R1. `ty_share` registration with no credits** (`d = 0`).
  - Only timeless parts of the invariant may be touched.
  - Re-keying refutes `Out` records with the index-0 special guard; `special_open` is timeless.
  - Check the mask `↑NllftG ∪ ↑NllftO`, which lies inside `↑Nllft ⊆ E`.
- **R2. `uniq_body_transform_dep` (stage B).**
  - Its ghost way back must be able to own resources (`sp_own γ lent` and the observation).
    It is a linear wand in the statement, which looks fine.
  - The dependency premise `fp ∘ vπ y1 ./ ξl → vπ y1 ./ ξl` holds for constant ghost values.
  - If the forward step needs the withdrawal outside the lazy update (for the value),
    `uniq_body_open` first, as `pcell_borrow_mut` does.
- **R3. LND-excl is subtle for users.**
  - It fails for singleton value types, and for protocols whose relation forgets values: every
    element then guards, or nothing records who may write.
  - Mitigation: the sufficient-condition lemma, and the worked instances of stage A.
- **R4. Ghost-store claims (D6).**
  - A lender's element that still holds a claim cannot be shared through generic `ty_share`
    (unusable share).
  - Users must call `typed_gsp_settle` first. If this proves painful, revisit by moving the
    ghost contents out of `guarded_upd` for ZSTs.
- **R5. Stale `virt` bookkeeping.** Every ported lemma needs the restriction of `t1`, `t2`
  to non-lent keys. This is pure, but it touches about 20 proofs.
- **R6. Non-cancellative monoids.** All frame reasoning must use the explicit decomposition
  `free ⋅ Π Sh ⋅ Π L`, never cancellation. ∧-reasoning gives `p' ⋅ f = free` per component.
- **R7. Size and proof time.** Comparable to `guarded_bor.v` (1 234 lines). Keep the
  examples in their own files.
- **R8. Joined shares** (`typed_sp_join_shared_to_target` over registered shares).
  - The result `y` is covered by several shares, so the sharing predicate would need a set of
    share ids.
  - Defer, or restrict to `y ≼` a single share.
- **R9. Back-map masks.** `Out → Pend` and the eager return open `γ ∈ NllftUsr2`, which is
  inside `↑NllftUsr ∪ ↑NllftUsr2`. They must not need `prophN`, hence D9 (i).
- **R10. Re-entrancy and nesting** (stored values that are elements of the same protocol). This
  is handled by the lock (`EB ## ↑NL`), as in GMB. Add a test with a nested instance in
  stage C.

## 15. Implementation status and open issue (2026-11-19)

### 15.1 Stage A (done, `typing/gsp_laws.v`)

- `vsp_pins`, `vsp_lends` as in §6.1. Helper lemmas: `vsp_guards_pins`, `vsp_guards_mono`,
  `vsp_guards_lookup`, `vsp_lends_mono` (monotonicity in `p_s`), `vsp_lends_excl` (a guard of
  `k` by any element next to `p_m` is refuted; this covers guards during the lend and a
  second lend), `vsp_lends_write`, `vsp_lends_unit_intro` (`p_s = ε`), two sufficient
  conditions for LND-excl (`vsp_excl_of_frames`, `vsp_excl_of_rewrite`), frame stability
  (`vsp_guards_exchange_frame`, `map_exchange_difference`,
  `vsp_guards_exchange_difference`: the stores without the lent entries are exchanged in the
  same way).
- Instances with their laws: slot map (`slot_map_lends`, `p_s = ε`), arena with owner moves
  (`arena_lends`, `arena_move`, `arena_put_back`), PCell-like (`pcell_guards`, `pcell_move`,
  `pcell_put_back`, `pcell_lends`), RefCell-like (`refcell_read_guards`,
  `refcell_borrow_mut`, `refcell_return`). The Mutex (11.1) is the stage-B example
  (`typing/examples/sp_mutex.v`).
- Deviations from §11:
  - Arena: the owner element is `ArenaOwn N M` with `M : gmap nat V` the **moved slots at
    the values of their permissions** (a set of moved slots does not work: putting a slot
    back must deposit the value of its permission, which the owner learns only at the move).
    The lend needs `i ∉ dom M`.
  - PCell: the stored values are the values `f` only, not `(l, f)`: with the location in the
    stored value, LND-write (for all `v'`) cannot hold, since a write cannot change the
    location; the location is a parameter of the typing layer.

### 15.2 Open issue for stage E: shares of claims of ghost stores

§8 says that a claim (the lender's element after a lazy lend, before settlement) "cannot be
registered inside `ty_share` for ghost stores (D6). Its share is the unusable
`@[κ] &&> gsp_claim …`, and `typed_gsp_settle` must be used before sharing." The last part
does not hold for a single type `gsp_ty`: sharing is done by the generic rules (e.g. a shared
reborrow of `&uniq{κ} gsp_ty`, or `&shr` of an owned value), so a value in the claim case can
reach any rule over `&shr{κ} gsp_ty`. These rules (`typed_gsp_guard`, `…_validate`,
`…_exchange_with_shr`, `typed_gsp_borrow_mut_with_shr`) must hold for every share, and with
the unusable share they cannot be proved: `ty_share` runs at any mask `E ⊇ lazyE`
(`type.v:459`), the claim invariants and the settle lock are outside `lazyE` (D6, ghost
stores need `EB = lazyE`), and a guarded claim cannot be consumed.

Options:
- **(a) Two types.** `gsp_ty` keeps the three ownership cases (owned, dead share, claim); no
  rule takes `&shr{κ} gsp_ty`. A second type `gsp_sty` ("settled") has only the first two
  cases, and its `ty_share` registers (or re-keys) as in §8. Rules over shares take
  `&shr{κ} gsp_sty`; owned and `&uniq` rules take `gsp_ty`. Conversions:
  `typed_gsp_settle : gsp_ty → gsp_sty` (owned, at `⊤ ∖ ↑advN`), `gsp_sty → gsp_ty`
  (trivial), and for unique borrows `&uniq{κ} gsp_ty → &uniq{κ} gsp_sty` (a reborrow through
  `uniq_body_transform_dep` whose forward step settles at the typed mask). Stages C and D
  are unchanged.
- **(b) One type, settle through the guard.** The sharing predicate has a claim case (a guard
  of the claim token, with the claim's invariant name). Each rule over shares first settles
  the claim by name (settling needs no claim token; anyone can do it at `⊤ ∖ ↑advN`), and
  then guards the settled element in the claim invariant by ∧-reasoning (the token is
  guarded, so the claim cannot have been taken). This suffices for the guard, validate and
  exchange rules. `typed_gsp_borrow_mut_with_shr` needs a *registered* share, so the library
  also needs registered claims (a share whose element is deposited into `Sh` at settlement,
  and an ownership case "claim registered at `(i, α)`, with `[†α]` added by the inheritance
  of `ty_share`"). This changes stage C (state of `Sh`, settlement, unregistration).
- **(c) Non-lazy ghost contents.** Take the ghost part of payloads of zero-sized ghost types
  out of `guarded_upd` (R4), so that a ghost store can use a lock inside `lazyE`
  (`EB = lazyB`, as GMB). This changes the `&uniq` infrastructure (`uniq_payload`).

**Recommendation: (a).** It is local to stage E, keeps C/D as designed, and the typing
interface states the restriction explicitly (shares of protocol elements must be settled).
(b) is more convenient for users but makes the core library more complex; (c) touches the
core of the unique borrows.

**Decision (2026-11-19): (a)**, implemented in stage E (§18).

## 16. Stage C outcome (`typing/gsp_protocol.v`, `typing/gsp_protocol_tests.v`)

Deviations from §5–§7, with their reasons:
- **Second invariant.** `llftl_special_open_guard` has the mask `↑NllftG ∪ ↑NllftO`, which
  contains `γ ∈ ↑NllftUsr2`, so an `Out` record cannot be refuted while the main invariant
  is open. The special tokens (and, for pending records, the claim invariants) are kept in a
  second invariant `gsp_oinv` in `gspON = NllftUsr.@"gsp"`, which holds half of the authority
  of `L` (GMB's `other_inv` arrangement). Refutation opens it, closes the main invariant, and
  then uses the guard. Each `Out` record stores `£ 1` for the later of its `κ ⊑ α` (moved to
  the pending record by the lazy stop).
- **Rekey without refutation** (mask `↑NllftUsr2` only, no credits, R1): each record stores
  its own `lr_α`, and the main invariant keeps, per record on share `i`,
  `⌜α_i = lr_α⌝ ∨ [†lr_α]`; rekey just records `[†α]`.
- **Unregistration is a loop**: the share first becomes *closing* (`sh_cl = Some Li`, the
  keys and ids of the records on it; no lend can be added); each step on a key `k` refutes an
  `Out` record or settles a `Pend` record (lock, force with `EB`, deposit in the claim); a
  record id (`lr_id`, an exclusive token held by the second invariant while the record
  exists) shows that the settled record is gone.
- One observation for the whole state: `⟨π, vsp_rel total virt π ∧ ∀ records, vsp_lends …⟩`.
- `gsp_alloc` needs no `proph_ctx` (no stored satisfiability fact).
- Instance parameters are arguments of `gsp_sto γ g EB NL`, with `EB ## ↑NL` and
  `↑NL ## ↑Nllft`.
- Not done: the nested-instance test (R10).

## 17. Stage D outcome (`typing/gsp_uniq.v`, `typing/gsp_uniq_tests.v`)

Done:
- `gsp_lend_proph_map_lazy` (out of a registered share) and `gsp_lend_proph_map_lazy_unit`
  (no share element): the analogs of `gmb_lend_proph_map_lazy`, over
  `proph_idx_bor_gen_map_special_dead`. The transformation of the payload returns the
  lender's element `pm` and the observation `⟨π, vsp_lends ps pm k v upd π⟩`. The way back
  returns `(QS, R, settle law at EB, claim ⇒ old payload)`.
- `gsp_ty 𝔄_const tyC` over `ghostₛ (positiveₛ * 𝔄)`, built with `ty_of_gt` (default
  sharing predicate). Its ownership at `(γ, p)` is `gsp_gho tyC γ p tid`:
  `gsp_sto γ (gsp_tyg tid) lazyE gspNL ∗ (gsp_own γ p ∨ (∃ i α, gsp_reg γ i p α ∗ [†α]) ∨
  ∃ k upd, gsp_claim γ (gsp_tyg tid) lazyE gspNL k upd (λ v', ⌜upd v' = p⌝))`. Here
  `gsp_tyg tid k c := tyC.(gt_gho) c tid` and `gspNL := nroot.@"gsp_lend"`. The namespace
  is disjoint from `lazyE` and `Nllft`, and lies inside `⊤ ∖ ↑advN` (`gspNL_disj`,
  `gspNL_advN`).
- `gsp_gho_settle` and `gsp_gho_settle_own`: at a mask that contains `lazyE ∪ ↑gspNL`, the
  ownership settles to `gsp_own γ p`. A claim is taken, and a dead share is unregistered.
- Tests: an allocated instance, a claim with a constant map, and a dead share, each turned
  into `gsp_ty` ownership and settled at `⊤ ∖ ↑advN`.

**`gsp_lend_uniq` for constant `upd` (decision: option (i) below).** `gsp_lend_uniq`
(out of a registered share) and `gsp_lend_uniq_unit` (no share element) take the body of a
unique borrow of `gsp_ty` at `(γ, pm)` and the observation
`⟨π, vsp_lends ps pm k s (λ _, pm') π⟩`, and give the body of a fresh unique borrow of
`tracked_ty tyC` at `s` (same location), with `⟨π, (π ξ).1 = (γ, pm')⟩`. They need a mask
`E ⊇ lazyE ∪ ↑gspNL` (the forward step settles the lender's ownership) and `£ 6` (plus
`£ n` for the share guard). Differences from `gmb_lend_uniq`:
- the forward step settles the lender's `gsp_gho` to `gsp_own` (`gsp_gho_settle_own`);
- the settle law unblocks the final leaf (`leaf_contents_unblock`) and runs its ghost
  update with `@[static]` (the lifetime of `tracked_ty tyC` is `static`), at `EB = lazyE`;
- the old body is rebuilt **unblocked**, at the trivial state of the constant value
  `(γ, pm')`, whose ownership is the claim case of `gsp_ty`; no equalizer is needed, since
  the old borrow's value is constant.

**Value-dependent `upd` (open, follow-up).** The design (D6 (i), §8, §15.2) does not work
for a lender map `upd` that depends on the value of the component. Whether to support it
through option (ii) (ghost values on the bytes layer) or (iv) (lends from owned elements
only) is to be decided later. The analysis follows.

The value of the restored lender. After `κ` ends, the old body (`&uniq{κ} gsp_ty` at
`(γ, pm)`) is given back blocked at `κ`, with the refinement
`lr_old = PlaceProph _ (λ π, (γ, updπ (π ζ))) _`. Every consumer unblocks it in a lazy
update at mask `lazyE`: `rblocked_owned`, `blocked_owned`, `leaf_owned_unblock`, and the
nested unblocks inside payloads. That update must produce
`ofty_gho 0 gsp_ty lr_old fv d g tid = ∃ x0, … ∗ ▷ ((λ π, (γ, updπ (π ζ))) :== vπ x0) ∗
gho_own x0`, for one constant value `x0 = (γ, p0)`. So `p0` must be `upd v'`, where `v'`
is the final value of the new borrow. Neither choosing `p0` freely nor postponing the
equalizer works: `proph_eqz_res` is quantified over every mask `E`, and `vπ x0` is
constant.

Where `v'` can be learned. For a ghost store, `v'` is known only from the ghost part of
the borrower's final body, by running its `guarded_upd lazyE` (`leaf_contents_unblock`).
Its bytes are zero-sized, and their fancy value says nothing about `v'`. For an unblocked
final leaf (`PlaceIn x`), `v'` is already known in the back-map. A final leaf that is
blocked (for example by a reborrow) gives `v'` only after the update has run.

Why the lender's update cannot run it. That update is the settle law. It stores the
component `g k v'` back into the instance, which (L4) needs, so the owner can unregister
without the lender. The settle law therefore runs at `EB ⊇ lazyE`, while holding the lock,
and `NL ## EB`. Taking the claim, or settling, needs `↑NL ∪ EB`, which is more than
`lazyE`. So the lender's lazy update at `lazyE` cannot learn `v'`. There is also no
namespace trick that avoids this. The settler keeps an invariant open while it forces at
`lazyE`, so that invariant is outside `lazyE`, and then a lazy update at `lazyE` can never
open it. GMB does not have this problem for two reasons. Its contents are bytes, so the
settle law forces only bytes (mask `lazyB`) and learns the value there. The ghost part of
the contents goes to the lender (in `R`), not to the store. So the lender's lazy update can
take the claim (`gmbN ⊆ lazyE`).

The claim case of `gsp_ty`, as in §8, works only when the value of the restored lender
does not depend on `v'`, i.e. for a **constant** `upd`. Then `x0 = (γ, p)` and
`R v' := ⌜upd v' = p⌝` holds trivially. The arena, slot-map and PCell-like lenders record
the value (`ArenaSlot i v`), so for them the lend cannot be built with the current `&uniq`
infrastructure.

Options:
- **(i) Constant `upd` only.** `gsp_lend_uniq` and `typed_gsp_borrow_mut(_with_shr)` would
  require `upd = λ _, pm'` (for example a Mutex-like guard or a lend token). This is sound
  with the present infrastructure and local (about 250 lines, mostly a copy of
  `gmb_lend_uniq` with `uniq_gbody_map_dep`-style `_dep` reasoning). It does not cover
  owner moves with value-recording permissions (§11.4), which are the reason for the gsp
  library. Protocols could be redesigned so that the lender's element forgets the value
  (`ArenaSlotAny i`), but then LND-excl and the owner's put-back law have to be redone (R3).
- **(ii) Ghost values on the bytes layer.** Make the value of a zero-sized ghost leaf
  visible without running ghost code: the fancy value or byte state of `tracked_ty` would
  record (an encoding of) the ghost value. Instances would store a lazy component
  `g' k v := guarded_upd lazyE @[static] (tyC.(gt_gho) v tid)`. The settle law would force
  only bytes (`EB = lazyB`), with `NL ⊆ gmbN ⊆ lazyE`, as in GMB, so the lender's update can
  take the claim and `gsp_ty` needs no claim case. One open point remains: the equalizer
  of the lender's value comes from the same ghost update as the component, so it would need
  a bytes-layer equalizer, i.e. the byte relation of the encoding must pin the value
  (`pbrel` injective). This changes `tracked`/`ghost` and the byte-prophecy layer.
- **(iii) A third lazy layer.** Run the unblocking of blocked roots and leaves at a mask
  larger than the payload mask (`lazyE ∪ ↑NL`). This does not work as such: blocked lenders
  are also unblocked inside payload updates (for example `&uniq &uniq gsp_ty`), so the
  payload mask would have to grow too, and then `EB ⊇` payload mask `∋ NL`.
- **(iv) Lends from owned elements only.** The rule would take an owned `gsp_ty (γ, pm)` and
  return the new `&uniq{κ}` together with an owned claim object. A typed settle rule then
  gives `gsp_ty (γ, upd v')`, with `v'` tied to the borrow's future value by an
  observation built from the controller of `ζ` and the residue `R`. There is no restored
  lender, so the problem does not arise. This does not support
  `&'a mut Perm → &'a mut V`. It is a new rule shape for stage E, plus a fresh-borrow lemma
  instead of `proph_idx_bor_gen_map_special_dead`.

**Decision (2026-11-19): (i)**, done as above; (ii) vs (iv) for value-recording lenders is
a follow-up. Original recommendation: do (i) now: `gsp_lend_uniq` for constant `upd`. It completes stage D
for token-like lenders, and its proof is the part that (ii) also needs. Decide between
(ii) and (iv) for value-recording lenders. (ii) keeps the intended interface
(`&mut Perm → &mut V`) and is the principled fix, but touches core infrastructure. (iv) is
local but changes the user interface.

## 18. Stage E outcome (`typing/gsp_typing.v`, `typing/examples/gsp_arena.v`) and stage F

**Types** (decision §15.2 (a)).
- `gsp_ty` (`typing/gsp_uniq.v`): ownership `gsp_sto ∗ (gsp_own γ p ∨ share ∨ claim)`,
  default sharing predicate; no rule takes `&shr gsp_ty`.
- `gsp_sty` (`typing/gsp_typing.v`): ownership `gsp_sgho` = `gsp_sto ∗ (gsp_own γ p ∨
  share)`; persistent predicate `gsp_sto`; sharing predicate `gsp_sshr κ γ p tid g` =
  `gsp_sto ∗ ∃ i α p0, ⌜p ≼ p0⌝ ∗ (@[κ] &&{g+1}&&> gsp_reg γ i p0 α) ∗
  (@[κ] &&{g+1}&&> @[α])`.

**Deviation 1: the share case is a share at an owned lifetime, not a dead share.** §8 has
the case `∃ i α, gsp_reg γ i p α ∗ [†α]`, with `ty_share` registering at `α := κ`. This does
not work: the back-map of `llftl_bor_acc_guarded_dead` runs at
`↑NllftUsr ∪ ↑NllftUsr2` and gets `κ ⊑ κ'' ∗ [†κ'']`, from which `[†κ]` needs `↑NllftG`;
keeping `κ ⊑ κ''` in the ownership makes it non-timeless, and `ty_share` (no credits, maybe
`d = 0`) cannot then strip the later to rekey. Instead the case is
`∃ i α, gsp_reg γ i p α ∗ @[α] ∗ ⌜α ≠ llft_empty⌝`, all timeless. `ty_share` registers an
owned element at a fresh lifetime `α` (`llftl_begin'`), or keeps an existing registration,
and closes the borrow with `gsp_reg γ i p α ∗ @[α]`; the inheritance is the share case. The
owner ends `α` (`llftl_end'`, one credit) and unregisters when it needs `gsp_own`
(`gsp_gho_settle_own`, `gsp_sgho_own`). The registration at `α` with `κ ⊑ α` (through the
guard of `@[α]`) is what refutes `Out` records once `α` is dead.

**Deviation 2: inclusions with laters in lend records (stage C change).** The sharing
predicate must satisfy `ty_shr_lft_mono`, whose inclusion has laters, so a lend gets
`@[κ] &&{↑NllftG; m}&&> @[α]` rather than `κ ⊑ α`. `gsp_orec` keeps
`∃ m, (@[lr_κ] &&{m}&&> @[lr_α]) ∗ £ m` for a lent-out record; refutation composes
`llftl_special_open_guard` with it and opens it with `£ m` (no new lifetime-logic lemma).
`gsp_lend_start_gen`, `gsp_lend_proph_map_lazy` and `gsp_lend_uniq` take the guard and
`£ m`; `gsp_lend_start(_lazy)`, `gsp_lend(_lazy)` keep `κ ⊑ α` (`m = 0`).

**Deviation 3: `gsp_lend_proph_map_lazy(_gen)` and `gsp_lend_uniq(_unit)` take no `gsp_sto`.**
The forward transformation returns it (it is in the lender's payload), so the unique-borrow
rule without a share does not need to open the lender's body first.

**Rules.** Owned rules take and give `gsp_sty` (they first turn the ownership into
`gsp_own`, with a credit from the time receipt): `typed_gsp_alloc`, `join`, `split`,
`exchange`, `deposit`, `withdraw`, `update`, `exchange_nondeterministic`, and the new
`typed_gsp_withdraw_nondeterministic` (a withdrawal whose value is chosen by the store, e.g.
an owner's move). Conversions: `typed_gsp_settle` (`gsp_ty → gsp_sty`, takes a claim) and
`typed_gsp_unsettle`. Shared: `typed_gsp_guard`, `typed_gsp_weaken` (the sharing predicate is
up to inclusion, so no lifetime context is needed). Lends: `typed_gsp_borrow_mut_with_shr`
(`&shr{κ} gsp_sty (γ', ps)`, `&uniq{κ} gsp_ty (γ, pm)`, ghost `pm'`, ghost `s` ⟹
`&uniq{κ} (tracked_ty tyC)`, precondition `γ = γ' ∧ vsp_lends ps pm k s (λ _, pm')`, the old
borrow's future is `(γ, pm')`) and `typed_gsp_borrow_mut` (no share, `ps = vsp_unit`).
Not ported: `validate`, `exchange_with_shr(_nondeterministic)`, `validate_with_shr`,
`join_shared_to_target` (R8), Send/Sync of the two types.

**Example (`typing/examples/gsp_arena.v`).** Protocol elements must be syntactic ghost
values (`~~𝔄`), so the arena of §11.4 (gmaps) is replaced by a **one-slot arena** encoded like
`sp_mutex`: owner part `OwnHere | OwnMoved w`, permission part `Slot v | SlotAny`. Laws:
`arena_lends` (`vsp_lends OwnHere (Slot v) () v (λ _, SlotAny)`, constant lender map, so the
permission forgets the value after the lend), `arena_move` (nondeterministic withdrawal by the
owner). The program allocates `OwnHere ⋅ Slot 0`, splits, stores the owner and the permission
in two boxes, shares the owner and borrows the permission at `κ`, lends the slot, writes `7`,
ends `κ`, then the owner moves the contents out (its share is unregistered first, which settles
the pending lend without the lender), and the permission is settled to `SlotAny`. The moved
value is not known to be `7` (the specification is `∀ w, post w`): with a constant lender map
no element records the written value.

**Follow-up.** Value-dependent lender maps (decision between §17 (ii) and (iv)); the rules
not ported above; a multi-slot arena (needs elements over finite maps as ghost values).

**Stage F.** Manifest entries for `gsp_ty`, `gsp_sty` and the `typed_gsp_*` rules; the interface
report is regenerated.
