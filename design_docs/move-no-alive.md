# Moves out of opened nodes without a liveness premise: decision needed

Status: 2026-11-21, branch `move-no-alive`. Item 1 of the move/memcpy queue
(`design_docs/redundancy-survey.md` on branch `redundancy-survey`, the move/memcpy item and C1).
References: `typing/…` is `src/lambda_verus/typing/…`.

## 1. What was done

The access lemma (`pctx_gacc_stmt`, `typing/pctx_acc.v`) took a guard of
`@[pctx_ulft K lt]`. It now takes a guard of `@[pctx_blft K]`, the intersection of the
enclosing unique borrow lifetimes (below no shared reference). It needs:
- at each `PUniq κ`: `@[κ]`, to open the borrow (`cpd_rebody_gen`), and `@[ty_lft]` of the
  referent's folded type, to run the guarded update of its contents. The second one now comes from
  `κ ⊑ ty_lft ty`, which the uniq node keeps outside its borrow (`uniq_node`, `typing/ltype.v`).
- nothing at `PConcatR`, `PAsSlice` or `POpened`: those steps only dropped the `ty_lft (lty_fold …)`
  conjunct.

So the `ty_lft` parts of `pctx_alv` / `pctx_ulft` (the types' lifetimes at `PUniq`, `POpened`,
`PConcatR`, `PAsSlice`) are not needed by any access.

The new lemmas are `vroot_acc_gen_blft` and `vroot_acc_blft`. `vroot_acc_gen` and `vroot_acc`
keep their statements and are now corollaries of them, through `pctx_ulft_blft`
(`pctx_ulft K lt ⊑ pctx_blft K`).

The opened move rules now take a weaker premise:

    type_move_vplace_opened_instr:        lctx_lft_alive E L (pctx_blft K)
    type_memcpy_move_vplace_opened_instr: lctx_lft_alive E L (pctx_blft Ks)   (source)

The old premise was `lctx_lft_alive E L (pctx_alv K (OfTy ty))`. On an owned path,
`pctx_blft K` computes to `static`. The destination premise of the memcpy rule,
`pctx_alv Kd ltd`, is unchanged, since a write access needs it.

## 2. Why the remaining premise cannot be removed without a model change

To move out of a leaf below `PUniq κ … POpened κo κl …`, the access has to open the borrow at
`κ`, and that needs a guard of `@[κ]`. The resources that could keep `κ` alive are the open
tokens `lft_open κo κl` (with `κo ⊑ κ`). But these tokens are in the opened node, and the opened
node is in the contents of the borrow at `κ`. They cannot be reached before the borrow is opened,
so the argument is circular. Outside the borrow there is no such resource:
- The uniq node keeps outside its body only the pointer, the receipts and the persistent
  `κ ⊑ ty_lft ty`.
- `cpd_own` keeps outside only persistent facts and the tokens of the body protocol.
- `vplace_own` keeps outside only the well-formedness fact and the receipts.

The lifetime context cannot give the guard either. The counters of `κl` are in `L`, but the rule
does not know that `κl`'s keys are in `L`, and `κo` need not be built from them.

The tokens have to stay inside the body. When `[†κp]` holds, the lender's fold-back of a body
state with an opened node must be vacuous (`opened_bnode_dead`). That needs the tokens in the
body that the lender receives.

## 3. Options

- **(a) Two sets of open tokens.** Opening issues the tokens twice (the counts go up by 2). One
  set stays in the opened node, as now, for the lender argument. The other is kept outside every
  enclosing borrow, together with a persistent `κo ⊑ pctx_blft K`. The move rules then take the
  guard `@[pctx_blft K]` from the outer set. Every `PUniq` on a movable path is followed by a
  deeper `POpened` (`PctxMovable`), whose `κo` is included in it. Closing returns both sets.
  There are two places to keep the outer set:
  - **(a1)** In `vplace_own`, indexed by the opened nodes of the place type (a computed
    `lty_opens lt`). Every rule that changes a place type must then preserve `lty_opens`, or
    consume or produce the tokens. That includes `vplace_own_close` and its callers, the generic
    closers, writes and unblocks. Large: most place files.
  - **(a2)** In the uniq node, outside its borrow, indexed by the opened nodes of its body
    pattern. The generic closer (`pctx_gcloser`) must then re-establish the outer tokens for the
    new pattern. Only open and close add or remove opened patterns, so the other closers keep
    them unchanged. Medium-large: `ltype.v`, `pctx_acc.v`, the open/close rules, and every
    lemma that unfolds `uniq_node`.
- **(b) Keep the weakened premise** `lctx_lft_alive E L (pctx_blft K)` (done here). Item 2
  (one move rule, one memcpy-move rule) then has the premise `lctx_lft_alive E L static` on
  owned paths, which `solve_typing` discharges (`pctx_blft` computes to `static`). That is an
  extra premise on owned paths, so by the user's earlier choice the two forms stay separate unless
  the user accepts it. A variant moves the premise into a side condition that `solve_typing`
  always closes on owned paths.
- **(c)** Status quo before this branch: the premise `pctx_alv K (OfTy ty)`. Superseded by (b).

**Recommendation:** (b). The premise is now only the borrow lifetimes, which are the lifetimes the
access must open. While a node below them is opened they are alive, but in the current model
the proof of that is inside the borrow. For item 2,
accept the `lctx_lft_alive E L static` side goal on owned paths and merge the rules. Choose (a2)
only if a premise-free rule matters more than the model change.

## 4. Option (a2): a further decision on nesting (2026-11-21, branch `move-open-toks`)

The user chose (a2). The plan was to issue the open tokens twice per key: one set in the opened
node, one in the enclosing `&uniq` node outside its body. With nested borrows,
`PUniq κ1 (… PUniq κ2 (… POpened κo κl …))` (e.g. `(**q).1` in `examples/opened.v`), two
sets are not enough unless the interpretation changes further.

- **Where the outer set must be.** The access opens `κ1` first. So `@[κ1]` must come from
  outside `κ1`'s body, that is, from `κ1`'s node or above. After that, the same tokens can stay in
  the access guard and give `@[κ2]` too, because `κo ⊑ pctx_blft K` includes `κ2`. By
  `lty_wf` there is at most one opened node on a path, and it is below every `PUniq` on it. So one
  outer set at the *outermost* enclosing uniq node would be enough semantically.
- **Why "outermost" is not expressible now.** The interpretation of `UniqLty lt' κ'` does not
  know whether its node is the outermost one:
  - `uniq_node` (in `ltype_own_gcp`) and `uniq_bnode` (in `ltype_bown`) must agree:
    `ltype_own_bown : ltype_own_gcp … (Owned m) … ⊣⊢ ∃ bπ, ltype_bown …`, and
    `uniq_node_bown`.
  - The access itself converts a body's contents from `ltype_bown` to `ltype_own_gcp`
    (`pctx_acc_uniq_cpd`: `ltype_bown_own`, then the inner access). Inside `κ1`'s body, `κ2`'s
    node is then a `uniq_node` like any other.
  - So a node holds tokens either at every level or at none.

### Choices

- **(i) One outer set per enclosing uniq level (recommended).**
  - Each `uniq_node` / `uniq_bnode` holds, outside its body (next to `κ' ⊑ ty_lft ty`, under
    the same `▷^m`), `[∗ list] (κo, κl) ∈ lty_opens lt', lft_open κo κl ∗ κo ⊑ κ'`.
    `lty_opens` collects the opened nodes of `lt'` transitively, so it is indexed by the place
    type, and the core interpretation (`c = true`) agrees.
  - Opening at `K` issues `1 + length (pctx_ulfts K)` sets: the counts go up by that amount.
    Closing releases them all.
  - This is uniform and needs no new flag. But the open/close statements change: an iterated
    count premise, and the examples' `L'` counts become 2 (3 in the nested example).
- **(ii) Two sets, with an "outermost" flag.** `ltype_own_gcp` / `ltype_bown` (or the
  UniqLty case) get a flag that says whether an enclosing uniq node already holds the outer
  tokens. The flag must also be carried through `ltype_own_bown`, the plug lemmas and
  `cpd_own`. Exactly two sets, but a much larger change of the interpretation's signature.
- **(iii)** (a1): the outer set at the place root (`vplace_own`). The user rejected it earlier.

### Common to all choices: the generic closer

The closers (`pctx_gcloser`, `pctx_vcloser`, `pctx_vfcloser`) must re-establish the enclosing
nodes' tokens for the new hole `lt'`. Proposed form:
- The access result also returns the enclosing levels' tokens attributable to the hole:
  `[∗ list] κ ∈ pctx_ulfts K, lty_otoks κ lt`.
- The closer takes them for `lt'`.
- The open and close rules supply or return them.
- Every other caller has `lty_opens lt = lty_opens lt' = []` by computation, through a
  discharge lemma.

This touches every caller of the access closers: about 40 sites in the place files (the
`vroot_acc*` callers and `pctx_acc.v`), and `ltype.v` (`uniq_node`, `uniq_bnode` and their
lemmas). Removing the premise from the move rules is then direct.

### Next steps (once (i) or (ii) is chosen)

1. `ltype.v`: `lty_opens`, `lty_otoks`, plug lemmas. Add the tokens to
   `uniq_node`/`uniq_bnode`, and fix `uniq_node_bown`, `uniq_node_mono`, `uniq_node_nval` and
   the destructurings `(… #Incl & %d' & …)` (about 14).
2. `pctx_acc.v`: the hole-token conjunct in `pctx_gacc_res` and the closer.
   `pctx_acc_uniq_cpd` and `vroot_acc_uniq_cpd`: take the node's tokens into the guard
   (`G ∗ T`) before `cpd_rebody_gen`, and put them back in the closer. Replace the guard
   requirement `@[pctx_blft K]` by the lifetimes of the uniq levels whose node has no opened
   node on the path. That is `static` under `PctxMovable`.
3. The callers of the closers: the discharge lemma for opens-free holes.
4. `place_opened.v`: open/close issue/release the extra sets. Remove the alive premises of the
   move rules. Then item 2.

## 5. Decision (i) with unchanged public counts: how one count unit carries several tokens

The user decided (2026-11-21): one outer set of tokens per enclosing uniq level. The open/close
rules keep their statements, and the visible counts stay as they are (open +1 per key, close −1).

### Fractions of one token do not work directly

A share must be held by several independent holders: the opened node and each enclosing uniq
node. Each holder keeps its share under an existential (the uniq nodes are indexed by their place
type, and the opened node by its pattern). At close, the shares must be recombined into exactly
one unit:
- With a separate fractional protocol per open (`fractional.frac_alloc2`), the holders' ghost
  names `γ` need not agree, so the shares cannot be joined.
- With fractional refs of the counting protocol itself (`open_tok x q`), no name needs to
  agree. But close cannot know that the fractions it collects sum to 1. A uniq node does not know
  how many levels the open has, so fixed fractions such as `1/(1+depth)` cannot be stored either.

### Proposed internal design: whole tokens, plus a multiplicity per unit

- The tokens stay whole `cnt_ref`s of key `x`. One visible unit of `x` corresponds to `k`
  tokens, with `k = 1 + length (pctx_ulfts K)`, chosen at open.
- `llctx_elt_interp` for `κ ⊑ₗ{n} κs`:
  `∃ ks, ⌜length ks = n⌝ ∗ cnt_counter x (sum ks) ∗ own γm (● ks)`. This needs a new
  multiset ghost per key, added to `lcntGS` and allocated with the counter at
  `open_count_deposit`.
- `lft_open κ κl` (one token per key, and the guard) is unchanged. Every holder has exactly one
  such set, so any holder guards `@[κ]`.
- The opened node also holds the fragments `own γm (◯ {[k]})` for its keys. Close collects the
  `k` token sets (the node's and one per level) and the fragments, then removes `k` from `ks`.
  The counter goes down by `k` and the visible count by 1.
- `lctx_lft_alive_count E L κ κl L'` keeps its statement form. Its definition becomes
  "for every `k ≥ 1`: `k` copies of `lft_open κ κl` and the fragments `{[k]}`".
  `_static`, `_intersect` and `_local` keep their statements; only their proofs change. Likewise
  `llctx_release_sound` takes the `k` copies and the fragments.

This is an implementation choice inside the user's decision. It is recorded here so that it can
be revisited.

### Status and next steps

Done on `move-open-toks`: the manifest now lists the user-facing side-condition lemmas for
opening and closing:
- `lctx_lft_alive_count_static`, `_nil`, `_intersect`, `_cons`, `_local`, `_local'`,
  `_incl`;
- `llctx_release` printed with its constructors;
- `llctx_lookup_here` / `_there`.

`interface.md` / `interface.html` were regenerated. No `.v` change yet.

Next, in order:
1. `lft_count.v` / `lft_contexts.v`: the multiplicity ghost, the new `llctx_elt_interp`, and
   the definition of `lctx_lft_alive_count` with `k` copies; reprove the lemmas, `type_endlft`
   (count 0 ⇒ `ks = []` ⇒ withdraw) and adequacy (`lcnt_alloc`).
2. §4, steps 1–4: `lty_opens` / `lty_otoks` in the uniq nodes; the access takes the node's
   tokens into its guard; the closers transfer the hole's tokens; the open/close rules
   (`vplace_conv_open` / `_close` and the `_uniq` variants) hand out and collect the `k` sets.
   Then remove the move premises.
3. Item 2: one `type_move_place_instr` and one `type_memcpy_move_place_instr`.

## 6. The design of §5 cannot be proved: the close does not know the depth (2026-11-21)

Work on `move-open-toks` stopped before any `.v` change, at this point.

### The gap

In §5, one unit of key `x` is `k = 1 + length (pctx_ulfts K)` tokens. `K` is the path **at
open**. The opened node records `k` (the fragment `{[k]}`), and each enclosing uniq level holds
one set. Close runs at a path `K'`. There it collects the node's set and one set per level of
`K'`, so `1 + length (pctx_ulfts K')` tokens. It must give back exactly `k` tokens, because the
counter is `sum ks`. So the close proof needs `length (pctx_ulfts K') = k - 1`.

Nothing in the interpretation gives that equation:
- The opened node does not know how many uniq nodes enclose it. `ltype_own_gcp` /
  `ltype_bown` have no depth parameter. The pattern `PatOpened κo κl p` comes from the type
  (`lty_pat`), which has no `k`. The core (`opened_cnode`) uses the type's `κo κl`.
- A level knows only the opened nodes below it (`lty_opens lt'`), not the number of levels
  above it.
- Iris is affine. The precondition of the close lemma is satisfied by a state with
  `{[5]}` in the node and one enclosing level: the other three tokens were dropped. From that
  state, the counter cannot go down by 5.

In fact the typing rules never change the depth of an opened node, but no semantic invariant
records it. Other bookkeeping has the same gap: tickets per relative depth, per-level fragments,
a nested counter in the node whose references are held by the levels, or a chain of counters.
Each of them needs to know at close that every holder created at open is still on the path. No
holder can tell whether it is the outermost one.

The original (i) of §4 (visible counts: open at `K` issues `1 + |pctx_ulfts K|` units, and
close at `K'` releases `1 + |pctx_ulfts K'|`) does not have this problem. There every token is a
visible unit, so a mismatch only shows up in the user-visible counts. The user rejected that
because the public statements change.

A second, smaller problem: `own γm (● ks)` "per key, allocated with the counter" needs a
ghost name for each key that the holders of `{[k]}` can find. The counting protocol does not
make keys unique ("Several counters may exist for the same key", `guarding/lib/counting.v`).
So a global `gmap lkey (auth …)` cannot allocate `●` at a key without an extra invariant.

### Options

- **(F) Outermost flag, `k = 2` (recommended).** The interpretation gets a flag that says
  whether an enclosing uniq node already holds the outer tokens. Only the outermost uniq node
  on a path (flag off) holds, outside its body,
  `[∗ list] (κo, κl) ∈ lty_opens lt', lft_open κo κl`. Every uniq node keeps the persistent
  `κo ⊑ κ'` for the opened nodes below it, flag on or off. Bodies are interpreted with the
  flag on (`ltype_bown`, and `ltype_own_bown` at flag on).
  - The hole's flag is computed from the path ("`K` has a `PUniq`").
  - The access result and the generic closers carry one set for the hole (that of the
    outermost level), not one per level.
  - Each opened node then has exactly two holders: itself and the outermost level. So one
    visible unit is 2 tokens: `llctx_elt_interp` holds `open_count x (2 * n)`, and
    `lctx_lft_alive_count` means two copies of `lft_open κ κl`. No multiset ghost and no
    per-key ghost name are needed.
  - Public statements: unchanged (open +1, close −1). The move rules lose their premise.
  - Cost: a new bool on `ltype_own_gcp` / `ltype_bown`, about 400 uses (152 in `ltype.v`,
    47 in `bown_obs.v`, 30 in `pctx_acc.v`, …); mostly mechanical. This is §4's (ii), but
    with `k = 2` the counting part is trivial.
- **(D) Depth parameter + §5.** As (F), but the parameter is the number of enclosing uniq
  nodes. The opened node then checks `k = 1 + depth`. Same signature cost as (F), plus the
  multiset ghost and the per-key ghost problem. No advantage over (F).
- **(V) Visible counts** (original §4 (i)): cheapest correct variant, but the public
  open/close statements change (iterated count premises). Rejected earlier.
- **(B) Keep the premise** `lctx_lft_alive E L (pctx_blft K)` on the move rules (current
  state), and unify the move rules with a `static` side goal on owned paths (§3 (b)).

**Recommendation:** (F) if the premise-free move rules are required. Otherwise (B).

## 7. Option (F) as implemented (branch `move-open-toks`, 2026-11-21)

The user chose (F) with `k = 2`. This section is the design followed by the implementation.

### 7.1 Counting (`lft_contexts.v`)

- `llctx_elt_interp (κ ⊑ₗ{n} κs)` holds `open_count (κ, κs) (2 * n)`.
- `lctx_lft_alive_count E L κ κl L'` gives `llctx_interp L' ∗ lft_open κ κl ∗ lft_open κ κl`.
  The lemmas (`_static`, `_intersect`, `_local`, `_incl`, …) keep their statements; helper
  lemmas `lft_open_static`, `lft_open_intersect`, `lft_open_local`, `lft_open_incl`.
- `llctx_release_sound : llctx_release L κl L' → llctx_interp L -∗ open_toks κl -∗ open_toks κl -∗ llctx_interp L'`.
- `local_inv.v`: the closer of a local invariant keeps the second token set.
- `type_endlft`, `lcnt_alloc`, `function.v`: unchanged (count 0 is `2 * 0`).

### 7.2 The flag `o` of the interpretation (`ltype.v`)

`ltype_own_ogcp (o c v: bool)` and `ltype_obown (o c v: bool)` (mutual fixpoint);
`o = true` means "an enclosing unique borrow node already holds the outer tokens" (inside a
borrow body). Abbreviations keep the old names at `o = false`:
`Notation ltype_own_gcp := (ltype_own_ogcp false)`, `Notation ltype_bown := (ltype_obown false)`;
`ltype_own`, `ltype_vown`, `ltype_own_core` are at `o = false`. Every body (the children of
`uniq_node` / `uniq_bnode` / `cpd_own`, `uown_t` arguments, `opened_bnode` in Uniq mode, …) is at
`o = true`.

Definitions:
- `otoks (xs: list (lft * list lkey)) := [∗ list] x ∈ xs, lft_open x.1 x.2`.
- `pat_okeys : lpat → list lft`: the `κo` of the `PatOpened` nodes, transitively (as
  `pat_blk_lfts`; `pat_okeys p ⊆ pat_blk_lfts p`).
- `oincl κ p := [∗ list] κo ∈ pat_okeys p, κo ⊑ κ` (persistent).
- `lty_otoks {𝔄} (lt: lty 𝔄) (p: lpat) : list (lft * list lkey)`: the keys of the opened nodes of
  `lt` at the pattern `p`, following the pattern exactly as the interpretation does (`pat_uniq`,
  `pat_own`, `pat_struct` with `default PatLeaf (head ps)` / `tail ps`, `pat_sum`, `pat_nth`
  (arrays: `j < n`), `PatOpened κo κl p'` at `OpenedLty` (else `[]`)); `[]` at leaves, `ShrLty`,
  `ResUniqLty`. Through `UniqLty lt' κ'`: `lty_otoks lt' (pat_uniq p)` (transitive).
  `(lty_otoks lt p).*1 ⊆ pat_okeys p`.
- `utok o lt p := if o then emp else otoks (lty_otoks lt p)`.

Where `o` matters:
- `UniqLty lt' κ'` in `Owned` mode (both functions): the node gets a new parameter
  `T: iProp Σ` placed outside its `▷^m` (`uniq_node m κ' ty T child`, also `uniq_bnode`,
  `uniq_nval`; `uniq_rnval κ' ty T child`). The fixpoint passes
  `T := oincl κ' P ∗ utok o lt' P` with `P = pat_uniq p` (`c = false`) or `P = lty_pat lt'`
  (`c = true`, the core: pattern-independent). The child (the body) is at `o = true`.
- `OpenedLty` in `Owned` mode: `opened_node o …` (and `opened_bnode`, `opened_cnode`,
  `opened_cbnode`) hold `lft_open_m o κo κl` with
  `lft_open_m o κo κl := if o then lft_open κo κl else lft_open κo κl ∗ lft_open κo κl`.
- Compound places in `Uniq κ ξi` mode (struct, sum, union, array, concat, asslice, slice, owned
  pointer, unique pointer, opened): `… ∗ utok o lt p` next to the `cpd_own`. Leaves in `Uniq`
  mode are unchanged (`lty_otoks = []`).
- `lty_vown (UniqLty lt' κ')` (the root at a value): `uniq_rnval κ' ty (oincl κ' (lty_pat lt'))
  (λ ξi …, ltype_own (Uniq κ' ξi) lt' …)` — the tokens are in the `Uniq`-mode child at
  `o = false`.
- `pctx_gown` (owned paths): `POpened` holds `lft_open_m v_o κo κl` for the flag of the path.

Key lemmas:
- `ltype_own_ogcp_split : ltype_own_ogcp false false v lt k p r d g tid l ⊣⊢
   ltype_own_ogcp true false v lt k p r d g tid l ∗ otoks (lty_otoks lt p)` (both modes).
- `ltype_own_bown` / `ltype_bown_own` for any `o`; `uniq_node_bown` etc. with `T`.
- The plug lemmas: `lty_otoks (pctx_plug K lt) (pctx_pat K p) ≡ₚ pctx_otoks K ++ lty_otoks lt p`
  (`pctx_otoks K`: the frame, independent of the hole), and
  `pat_okeys (pctx_pat K p) ≡ₚ pctx_okeys K ++ pat_okeys p`.

Each opened node then has exactly two holders: itself and the outermost enclosing unique node
(or, at `o = false` outside every unique node, itself twice). The lender's vacuity
(`opened_bnode_dead`, `lft_open_dead`) uses the copy inside the body.

### 7.3 The access (`pctx_acc.v`)

- `pctx_gacc_stmt K o v lt`: from `ltype_own_ogcp o false v (pctx_plug K lt) (Owned m) …`, with a
  guard of `@[pctx_olft K o]`; the result hole and the closer's hole are at `o`
  (`ltype_own_ogcp o false (pctx_hfat K v) lt …`). The vroot-level lemmas are at `o = false`,
  so the callers' statements (`ltype_own …`) do not change.
- `pctx_fopen K : option lft`: the `κo` of the first `POpened` on the path (not below a shared
  reference). `pctx_olft K o`: as `pctx_blft`, but at `PUniq κ K` (no view below):
  `(match pctx_fopen K with Some κo => if o then κo else static | None => κ end) ⊓ pctx_olft K o`.
  `pctx_blft K ⊑ pctx_olft K false` (so `vroot_acc_gen` / `vroot_acc` keep their statements), and
  under `PctxMovable K`, `pctx_olft K false` is `static` (guarded by `True`).
- `pctx_acc_uniq_cpd` at `o = false`: after stripping `▷^m`, the node's `T` splits (plug lemma)
  into the frame tokens and the hole's tokens. The frame tokens join the guard (`G ∗ Tf`), which
  with the node's `oincl` gives `@[κ]` (if `pctx_fopen K = Some κo`) and `@[pctx_olft K true]` for
  the inner access. The inner result hole (at `o = true`) and the hole's tokens give the hole at
  `o = false` (`ltype_own_ogcp_split`). The closer splits the new hole the other way and rebuilds
  `T` for the new body pattern. At `o = true` there are no tokens; `@[κ]` comes from `@[κo]` in
  the guard and the node's `oincl`.
- `oincl` of the new body pattern in the closers: the pattern premise of the closers
  (`pctx_gcloser`, `pctx_vcloser`, `pctx_vfcloser`) becomes
  `⌜pat_blk_lfts p' ⊆ pat_blk_lfts p ∧ pat_okeys p' ⊆ pat_okeys p⌝ ∨ pat_mix (pctx_ulfts K) p p'`,
  and `pat_mix` requires, for an `α` kept from `p`, `α ∈ pat_okeys p' → α ∈ pat_okeys p`.

### 7.4 Rules (`place_opened.v`)

- Open: `Rin = lft_open κo κl ∗ lft_open κo κl` (both copies from `lctx_lft_alive_count`): the
  hole at `o = false` holds both (`lft_open_m false`); whole referent: one in the body
  (`cpd_open_uniq`), one in `utok false`.
- Close: `Rout = open_toks κl ∗ open_toks κl`, `llctx_release_sound`.
- Moves: `wp_vplace_macc_uniq` takes `@[pctx_olft K false]`; under `PctxMovable K` this is
  `static`, so `type_move_vplace_opened_instr` and `type_memcpy_move_vplace_opened_instr` lose
  their `lctx_lft_alive E L (pctx_blft K)` premise. Then item 2: one move rule and one memcpy-move
  rule.

### 7.5 Status (2026-11-21)

Done (steps C, 4, 5):
- The downstream files are ported to the flag `o` and the parameter `T` of the unique borrow
  nodes. The sharing of a referent into its view (`share_view_stmt`, `share_view_fstmt`,
  `typing/place_res_view.v`) is stated at `o = true` (it is always the body of a unique
  borrow); `ofty_array_asslice_bown` / `asslice_bown_ofty_array` at any `o`.
- `place_opened.v`: open takes both token sets from `lctx_lft_alive_count` (`Rin`: two
  `lft_open`); the hole at `o = false` keeps both (`lft_open_m false`); the whole referent
  keeps one in the body and one in `utok false` (`cpd_open_uniq`, `cpd_close_uniq`). Close
  returns both (`Rout = open_toks κl ∗ open_toks κl`, `llctx_release_sound`).
- One move rule and one memcpy-move rule: `type_move_place_instr` (`typing/place_own.v`) and
  `type_memcpy_move_place_instr` (`typing/place_memcpy.v`) take `PctxVRoot K` and
  `PctxMovable K` (instead of `PctxOwnedPath K`) and no lifetime premise. Their access is
  `wp_vplace_macc` (`place_own.v`): the guard `@[pctx_olft K false]` is free under
  `PctxMovable` (`pctx_olft_movable_guard`), and `pctx_uend K = None` follows from it
  (`pctx_gmovable_uend`). `type_move_vplace_opened_instr`,
  `type_memcpy_move_vplace_opened_instr` and `wp_vplace_macc_uniq` are deleted.

- The other closer callers: most `by iLeft` sites close the new conjunct by computation. The
  conversions in `Uniq` mode at the whole referent (`uniq_hole_conv_slice`,
  `typing/slice_uniq_place.v`; its `AsSliceLty` version in `place_proj_cases.v`;
  `vplace_conv_uniq_fhole`, `place_fat.v`) take the outer tokens of the old hole (`utok false`)
  to the contents at `o = false` (`ltype_own_ogcp_split`), convert, and split them off the new
  contents (`ltype_obown_split`). `place_share_comp.v`: the new leaves of a shared compound
  place keep no lifetime alive by an opened node (`lty_csleaf_okeys`).
- §7.6: the user chose (a); `pctx_res_open` has the premise
  `pat_okeys (lty_pat lt') ⊆ pat_okeys (lty_pat lt)`.

### 7.6 The resolve rule in opened contents (`pctx_res_open`): decided (a)

The closers (§7.3) need, for a new hole pattern `p'`, either
`pat_blk_lfts p' ⊆ pat_blk_lfts p ∧ pat_okeys p' ⊆ pat_okeys p` or `pat_mix (pctx_ulfts K) p p'`.
The case `pctx_res_open` of `type_resolve_place_instr` (`typing/place_res_rslv.v`, the access
below unique borrows) has only the premise `pat_blk_lfts (lty_pat lt') ⊆ pat_blk_lfts (lty_pat lt)`
of the public constructor `pctx_res_open` (`pctx_res` is printed in the interface report). The
missing `pat_okeys (lty_pat lt') ⊆ pat_okeys (lty_pat lt)` does not follow:
- `lty_res` is a semantic record; it does not say anything about the opened nodes of `lt'`.
- Well-formedness does not exclude new opened nodes: in opened contents (`wp_op = true`) an
  opened node is excluded, but inside a nested `UniqLty` of `lt'` the position is reset
  (`wpos_uniq`), so `lt'` may contain `UniqLty (… OpenedLty … κo …)` with a `κo` not in `lt`.
- The enclosing unique borrow node at `κ` then needs `κo ⊑ κ` (`oincl`), which is not known
  (the nested node only gives `κo ⊑ κ''` and `κ ⊑ κ''`).

Options:
- **(a) (recommended)** Add the premise `pat_okeys (lty_pat lt') ⊆ pat_okeys (lty_pat lt)` to
  `pctx_res_open`. Both lists are computed, so the examples close it with `done`
  (`examples/resolve_opened.v`: one more `done` per use).
- (b) Strengthen the existing premise to the conjunction
  `pat_blk_lfts (lty_pat lt') ⊆ pat_blk_lfts (lty_pat lt) ∧ pat_okeys (lty_pat lt') ⊆ pat_okeys (lty_pat lt)`
  (one premise, same content).
- (c) Add a field to `lty_res` (that `lt'` keeps the opened lifetimes of `lt`): every
  `lty_res` instance must prove it. Larger, and the same information.

