# `ShrBlocked` over a place type

Design pass, 2026-11-24, against `memory-model` at `ddf6d8a`. No `.v` file was changed and
nothing was built. Paths are relative to `src/lambda_verus/typing/`, and `file:N` is a line of
that commit. Claims marked *(expected)* were not checked in Coq.

The request (verbatim): "Redefine ShrBlocked so it takes an lty instead of a ty. Any place can
become ShrBlocked so long as it doesn't contain Moved, OpenedLty, or Blocked."

Background: `compound-read-share.md` (§5: the `Owned`-mode compound share with per-leaf states
and the padding state `pd`; §6: the whole referent of `&uniq`, where option (B), "the referent
lent as one", was rejected), `compound-share-gaps.md` (branch `compound-share-gaps-design`,
commit 4065026: gaps 1–7, decisions D1–D7), `box-bytes.md` (§4.1: stale bytes),
`two-phase-borrows.md` (`RsvBlocked`).

## 0. Summary

**What changes.** Today the share of a compound place `lt` at `α` rewrites it leaf by leaf
(`lty_csleaf lt lt'`, place_share.v:72): every `OfTy ty` becomes `ShrBlocked ty α`, and every
owned padding becomes `Some α`. The new constructor `ShrBlocked (lt: lty 𝔄) (α: lft)` records
the share once, at the root of the shared place, and keeps `lt` unchanged inside. Its
interpretation is the shared view of the folded type `lty_fold lt` at `α`, and an inheritance
that gives back the interpretation of `lt` at `[†α]`. The old leaf `ShrBlocked ty α` becomes
`ShrBlocked (OfTy ty) α`, with the same interpretation as today.

**The proof of the share stays the same.** The new place type does *not* remove the
combination of guards (`shr_view_struct`, `NoZCell`). An already-shared part of `lt`
(`ShrBlocked _ β`, `RsvBlocked _ _ β`) has given its bytes away, so the shared view of the whole
must still be built node by node from its parts, as `csleaf_share_gen` does
(place_share_comp.v:317). This is why option (B) of `compound-read-share.md` §6.3 was
rejected. What changes is the *result* of the induction: `[†α] ={lazyB}=∗ ltype_own lt r`
instead of `ltype_own lt' r`. That is simpler, because no node needs a "lent" state any more.

**Consequences.**

| | today | with `ShrBlocked lt α` |
|---|---|---|
| node states for a whole share | padding `pd: option lft` (done), rest of enums/unions (D1, decided), box pointer bytes (gap 4) | **none**: `pd` can be deleted, D1 is not needed |
| unblock | `lty_cunblk` (leaves at `α`, paddings `Some α`), `unblock_tctx_vplace_pad`, `lty_nrc` premise (D6) | one node: `ShrBlocked lt α ↦ lt`; the node holds a receipt, so D6 is not needed |
| shared-blocked `SliceLty` (D4) | a new state, with one receipt per element | `ShrBlocked (SliceLty ty) α`: no new state, one receipt |
| stale box bytes and union chunks (D2) | open | **still open**: the shared value is the value in memory, not the spec value |
| `NoZCell` (D7), alignment of fat slices (D3), fat accessors (gap 3) | open | unchanged |

**"Any place" is not provable as stated.** Besides `Moved`, `OpenedLty` and `Blocked`, the
following must be excluded or need extra premises (§2.3, §6):

- `ResUniqLty`: always excluded (the token of its prophecy variable was used up when it was
  resolved);
- `UniqLty lt' κ` whose referent is not a leaf: excluded (its prophecy variable is reserved,
  so there is no token);
- `OfRes ty` needs `ResOwn ty`;
- compound nodes whose fields have zero-sized cells (`NoZCell`, as today);
- unfolded boxes and unions: the exact share and read rules need `lty_bfree lt`, and a
  relational post is needed for the rest (D2 of the gaps doc);
- unsized positions: these need the fat accessors (gap 3).

**Staged plan (§5).** S0: syntax, with the leaf case only (1600–2600 lines, mostly churn).
S1: compound shares into `ShrBlocked lt α` for the nodes covered today, plus enums, `ShrLty`,
`OfRes` and `UniqLty` with a leaf referent; the per-leaf mechanism is deleted (1500–2300).
S2: `pd` is deleted (900–1400, churn). S3: boxes and unions, with the fresh rules (D2 of the
gaps doc). S4: fat positions. S5 (optional): fold and unfold under `ShrBlocked`, and a
`ShrLty lt` view of the new reference.

## 1. The current `ShrBlocked ty κ` and all its uses

### 1.1 Definition and interpretation

- **Syntax.** `ShrBlocked {𝔄} (ty: type 𝔄) (κ: lft) : lty 𝔄` (ltype.v:181). Its pattern is
  `PatShrBlocked α` (lstate.v:537). `lty_core` and `lty_fold` take it to `OfTy ty` and `ty`
  (ltype.v:218, 366). It is a leaf (`lty_leafb`, `lty_fatb`, `lty_blkleafb`, ltype.v:389, 397,
  4459). `lty_rfn` gives `inl (PlaceIn x)` (lpath.v:138), and `pat_blk_lfts` gives `[α]`
  (lstate.v:570).
- **Interpretation.** Leaves are interpreted by their pattern, so `OfTy ty` and
  `ShrBlocked ty α` have the same interpretation function (`ltype_own_ogcp`, ltype.v:1978, and
  `ltype_obown`, 2140), and the pattern selects the case:
  - `Owned`: `shr_blocked_owned{,_b}` (ltype.v:750, 783). It holds the frozen bytes `fbs` (the
    byte state is `fbs`, and `pbrel x fbs` holds), a guard `@[α]` of `bytes_frz`, `ty_shr α x`,
    `ty_gho_pers x`, and `[†α] ={lazyB}=∗ ofty_owned_at m ty x fbs`. The fat-position variant
    is `rshr_blocked_owned{,_b}` (755, 837). The dispatchers are `leaf_owned_s`,
    `rleaf_owned_s`, `leaf_bown` and `rleaf_bown` (791, 848, 873, 887).
  - `Uniq` (the whole referent of a `&uniq`): `shr_blocked_uniq` (685), the body of the borrow
    lent to `α` (`uniq_body_share`). It drops the token guard that `uniq_body_share_tok`
    gives (place_shr.v:82). The dispatcher is `leaf_uniq` (705).
  - Views: the `PatShrBlocked` case of `view_leaf` (1627): the shared view at `κ ⊓ α`, and
    `&{κ}` of the inheritance.
- **Counts and lemmas.** `lty_nrc` gives one receipt below a unique borrow (lpath.v:397), and
  `lty_vnrc` likewise. `lty_scnt` gives 0 (it is a leaf). The lemmas are
  `shr_blocked_owned_b_obs`, `…_depth_mono`, `leaf_owned_depth_mono`, `rleaf_owned_s_sized`,
  `leaf_owned_s_rleaf`, `ltype_own_gcp_intro`, `ltype_vown_intro_nshr` and
  `ltype_owned_bytes_unblock_gen` (ltype.v:2317–5734), `leaf_bown_obs`/`rleaf_bown_obs`/`lty_rok`
  (bown_obs.v:129–384) and `ltype_own_inl_sized` (lpath.v:1012).

### 1.2 Every use, and what happens to it

"Mechanical" means: `ShrBlocked ty α` becomes `ShrBlocked (OfTy ty) α`, or `ShrBlocked _ _`
stays as it is (it now binds an `lty`), and the proof does not change.

| file | items | change |
|---|---|---|
| ltype.v | `lty` (181), `lty_core`, `lty_pat`, `lty_fold`, `lty_ind'`, `lpat_ind'`, `lty_leafb`, `lty_fatb`, `lty_vin` | new constructor argument; `lty_core (ShrBlocked lt _) = lty_core lt`, `lty_pat = PatShrBlocked α (lty_pat lt)`, `lty_fold = lty_fold lt`; `lty_ind'` gets the IH for `lt`; `lty_fatb (ShrBlocked lt _) = lty_fatb lt`; `lty_vin (ShrBlocked lt _) = lty_vin lt` |
| ltype.v | `shr_blocked_uniq`, `leaf_uniq`, `shr_blocked_owned{,_b}`, `rshr_…`, `leaf_owned_s`, `rleaf_owned_s`, `leaf_bown`, `rleaf_bown`, `view_leaf` | match `PatShrBlocked α _` (the leaf case is unchanged). `shr_blocked_uniq` keeps the token guard (D13) |
| ltype.v | `ltype_own_ogcp`, `ltype_obown`, `lty_view` (1978, 2140, 1743) | the `ShrBlocked` case becomes the wrapper of §2.2: the leaf case as today, the compound case generic |
| ltype.v | `unblock_shr_blocked_owned` (3010), `unblock_shr_blocked_vown` (3298), `leaf_owned_s_rleaf` (3224), `ltype_own_gcp_intro` (3242), `ltype_vown_intro_nshr` (3252) | generalized to `ShrBlocked lt α`; the statements keep their form with `lt` for `OfTy ty` (the leaf statements are instances) |
| ltype.v | `lty_blkleafb`, `lty_nblkin`, `lty_uknode`, `lty_bfree`, `lty_nounion`, `lty_uok`/`lty_bok`, `lty_openedb` | `ShrBlocked lt _` recurses into `lt` where these recurse into children (`lty_bfree`, `lty_nounion`, `lty_uok`, `lty_nblkin`); `lty_blkleafb` stays `true` |
| ltype.v | `ltype_owned_bytes_unblock_gen` (5734) | a new case: at `[†α]`, run the inheritance, then recurse into `lt` (*expected*: the membership condition gives `[†α]`, since `α ∈ pat_blk_lfts`) |
| lstate.v | `lpat` (537), `pat_blk_lfts` (570) | `PatShrBlocked (α: lft) (p: lpat)`; `pat_blk_lfts = α :: pat_blk_lfts p`; new `pat_shr`. `pat_okeys` and `lty_otoks` recurse, and give `[]` (no `OpenedLty` inside) |
| lpath.v | `lty_rfn` (138), `lty_nrc` (397), `lty_blk_plain` (1463), `ltype_own_inl_sized` (1012) | `lty_rfn (ShrBlocked lt _) = lty_rfn lt` (D4); `lty_nrc = shr_nrc e + lty_nrc lt e mm`; `lty_blk_plain (ShrBlocked lt _) = lty_blk_plain lt` |
| bown_obs.v | `lty_rok`, `leaf_bown_obs`, `rleaf_bown_obs` | `lty_rok (ShrBlocked lt _) p = lty_rok lt (pat_shr p)`; the observation of a compound wrapper is the one stored in it (§2.2) |
| lty_wf.v | `lty_wfg` (87), `lty_lnode` (436) | `lty_wfg s (ShrBlocked lt _) = lty_wfg s lt ∧ lty_shrin lt` (§2.3); `lty_lnode` stays `True` only for `ShrBlocked (OfTy _) _` |
| place_share.v | `lty_csleaf` (72), `pad_sleaf`, `lty_sleaf` (129–138), `lty_scnt`, `lty_nskip`, `lty_vslft` (215) | `lty_csleaf` is **replaced** by `lty_shrok` (§2.3); `lty_sleaf_comp` gives `ShrBlocked lt α`; `lty_sleaf_shrblk` is at `ShrBlocked lt β` with the type `lty_fold lt`; `pad_sleaf` is deleted (S2) |
| place_share.v | `type_share_vplace_noshr{,_shrblk}`, `type_share_vplace_uend{,_shrblk}`, `wp_view_sacc` | mechanical for the leaf; `_shrblk` generalized to `ShrBlocked lt β` with `lty_bfree lt` (D5) |
| place_share_comp.v | `lty_cfacts`, `csleaf_share_gen`, `csleaf_owned_share`, `type_share_vplace_noshr_comp`, `lty_cunblk`, `unblock_tctx_oplace_comp`, `unblock_tctx_oplace_shr`, `unblock_tctx_vplace_comp_deep` | the share induction gives the inheritance of §3.1 instead of `lt'`; `lty_cunblk` keeps `cunblk_shr` (now `ShrBlocked lt α ↦ lt`) and loses the padding case (D9) |
| place_fat.v | `type_share_vplace_fat_instr` (59), `type_share_vplace_fat_shrblk` (145) | mechanical (leaf) |
| place_puniq.v | `unblock_shr_blocked_kind` (1819), `unblock_tctx_vplace_shr_deep` (1832), `unblock_tctx_vplace_pad` (1894) | generalized to `lt` (§3.4); `_pad` is deleted in S2 |
| place_read.v | `wp_vplace_racc_noshr` (889, 978) | mechanical; the compound read below gets the generalized `crleaf_shrblk` |
| place_res_ops.v | `lty_crleaf` (443), `lty_rlft` (468), `lty_rleaf` (491), `lty_vcleaf` (567) | `crleaf_shrblk lt β : Copy (lty_fold lt) → lty_bfree lt → …`; `lty_rleaf_shrblk lt β` at `lty_fold lt`, with `lty_bfree lt`; `vcleaf_shrblk lt β`; `lty_rlft (ShrBlocked _ β) = β` |
| place_res_view.v | `view_leaf_shrblk_tguards` (325), `lty_sbl` (346), `share_view_fshrblk` (979), `share_view_shrblk` (1043), `rleaf_bown_sized` | the view creation for the compound wrapper is new (§2.2, `view_shrblk`); the leaf lemmas are mechanical |
| place_resolve.v | `lty_mfreeb` (305), `lty_omem_gen` (402) | unchanged (`false`, `True`): a shared-blocked place is never freed |
| place_forget.v | `lty_fg` | unchanged (`False`): its bytes are not owned |
| place_proj_rules.v | `type_share_proj_instr`, `read_proj_shr_instr`, `proj_rd` (`prd_shr`), `solve_proj_rd` (768) | no change of statement. `prd_shr` now also applies to `ShrBlocked lt β` with `T = lty_fold lt` (§4.1); the tactic match `ShrBlocked _ ?β` is unchanged |
| place_shr.v, place_root.v | `ofty_owned_share`, `rofty_owned_share` | mechanical (their result is a leaf `PatShrBlocked α PatLeaf`) |
| examples (14 files, 78 occurrences) | see §5.3 | leaf uses are mechanical; compound shares change their result place (§5.3) |

## 2. The new constructor

### 2.1 Syntax

```coq
(* ltype.v *)
| ShrBlocked {𝔄} (lt: lty 𝔄) (κ: lft) : lty 𝔄

lty_core (ShrBlocked lt _) := lty_core lt
lty_pat  (ShrBlocked lt κ) := PatShrBlocked κ (lty_pat lt)
lty_fold (ShrBlocked lt _) := lty_fold lt
lty_leafb (ShrBlocked _ _) := true       (* no place step goes into it, see §4 *)

(* lstate.v *)
| PatShrBlocked (α: lft) (p: lpat)
Definition pat_shr (p: lpat) : lpat := match p with PatShrBlocked _ p' => p' | _ => PatLeaf end.
pat_blk_lfts (PatShrBlocked α p) := α :: pat_blk_lfts p

(* lpath.v *)
lty_rfn (ShrBlocked lt _) := lty_rfn lt
Definition shr_nrc (e: nat) : nat := match e with O => 0 | S _ => 1 end.
lty_nrc (ShrBlocked lt _) e mm := shr_nrc e + lty_nrc lt e mm
```

Normal form (`lty_wfg`): the child of a `ShrBlocked` is not itself a `ShrBlocked` or
`RsvBlocked` leaf. Sharing those again leaves them unchanged (`lty_sleaf_shrblk`,
`lty_sleaf_rsvblk`), so there is no nesting `ShrBlocked (ShrBlocked _ β) α`. Nesting *below* a
node is allowed: `ShrBlocked (StructLty [ShrBlocked (OfTy i32) β; OfTy i32]) α`.

**The refinement (D4).** `lty_rfn (ShrBlocked lt _) = lty_rfn lt` keeps the structured
refinement of `lt`. Today `lty_rfn (ShrBlocked ty _) = inl (PlaceIn x) = lty_rfn (OfTy ty)`, so
this is the same choice at a leaf. The spec value of the place does not change when it is
shared, and the unblock gives back `lt` at the same refinement, so the unblock rule needs no
value relation. An `RsvBlocked` leaf inside keeps its `PlaceGhost x ζ` (lpath.v:183), whose
prophecy comes from the blocking map, so `ζm` still matters below a `ShrBlocked`. The
alternative (b), a flat `inl (PlaceIn y)` at the shared value `y`, loses `ζm` for `RsvBlocked`.
It also needs a value relation at the unblock, since `y` and the refinement of `lt` differ at
stale box bytes and union chunks. Not recommended.

### 2.2 Interpretation

**Where the lifetime comes from.** As for blocked leaves and for `GStructLty`'s `pd`, the
interpretation takes `α` from the pattern (`PatShrBlocked α p'`), not from the constructor.

**D1: a structural case, or a pattern dispatch at every node.**

- **(a) A structural case (recommended).** `ltype_own_ogcp`, `ltype_obown` and `lty_view` get
  one real `ShrBlocked` case: the leaf case, as today, if `lt` is `OfTy`, and the generic
  wrapper otherwise. The bodies of unique borrows then depend on more than the core of the place
  type. That is acceptable: the generic closers already accept a new hole of the same folded type
  and size (`pctx_vfcloser`, pctx_acc.v:1697: `lty_fold lt' = lty_fold lt`,
  `lty_size lt' = lty_size lt`, `lty_rok`, and the pattern condition `pat_blk_lfts ⊆ … ∨ pat_mix`).
  They do this for the unfolds below unique borrows, which change the hole in the same way
  *(expected: the re-pinning in the closers does not rely on the core)*. The new `α` in
  `pat_blk_lfts` goes through `pat_mix (pctx_ulfts K)`, which needs `α ⊑` the enclosing borrow
  lifetimes, exactly as for the leaf share today (`lctx_lft_incl E L α (pctx_blft K)` in the
  rules).
- (b) A transparent `ShrBlocked` (`ltype_own_ogcp (ShrBlocked lt _) = ltype_own_ogcp lt`), with
  every node case of the three fixpoints first matching `PatShrBlocked α p'`. Then the
  interpretation depends only on the core, as for leaves today. But every lemma about a node
  at an abstract pattern (the states of `cpd_body` are abstract) gets an extra case: 17 node
  kinds × 3 fixpoints, and their lemmas. Much more churn; only if (a) fails in S0.

**The wrapper, in `Owned` mode** (for `lt` not a leaf; `F` is the interpretation of `lt` at
`p'`):

```coq
(* The shared value [y] of a refinement: its witness, up to the bytes of the unfolded boxes and
   the chunks of the unfolded unions, which the spec value does not keep up to date
   ([prfn_den_bt], bytes_layout.v:1645, reads them from the byte tree). Without unfolded boxes
   and unions ([lty_bfree]) it is the witness. *)
Definition prfn_sval {𝔄} (r: prfn 𝔄) (y: ~~𝔄) : Prop := prfn_wit r ≈ₛ y.  (* ≈ₛ: §2.4 *)

Definition shrblk_own {𝔄} (α: lft) (ty: type 𝔄)
    (F: prfn 𝔄 → nat → nat → thread_id → thin_ptr → iProp Σ)
    (r: prfn 𝔄) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
  ∃ y, ⌜prfn_sval r y⌝ ∗ shr_view α ty y d g tid l ∗
    ([†α] ={lazyB}=∗ F r d g tid l).

| ShrBlocked lt' _ => λ k p,                                    (* in ltype_own_ogcp *)
    if lty_ofty lt' then <the leaf case, at p, as today>
    else match k, p with
    | Owned m, PatShrBlocked α p' =>
        if c then ltype_own_ogcp o c v lt' (Owned m) p'
        else shrblk_own α (lty_fold lt') (ltype_own_ogcp o c v lt' (Owned m) p')
    | Uniq κ ξi, _ => ltype_own_ogcp o c v lt' (Uniq κ ξi) p    (* D3 (a): in the body *)
    | _, _ => False
    end
```

`shr_view` (place_pshr.v:76) is `vbytes_shr α (g+1) ty l y ∗ ty_shr α y d g tid ∗
ty_gho_pers y d g tid`. That is what `&shr{α} (lty_fold lt)` needs, and what resolution needs
(`ty_shr_guard_proph` of the folded type). The inheritance gives back the whole
interpretation of `lt`, including the inheritances of inner `ShrBlocked _ β` parts and the
blocked half of inner `RsvBlocked` leaves. These were never lent to `α`; they are only held
until `[†α]`.

**Byte mode** (the nodes of unique-borrow bodies, `ltype_obown`):

```coq
Definition shrblk_bown {𝔄} (α: lft) (ty: type 𝔄)
    (F: prfn 𝔄 → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ)
    (r: prfn 𝔄) (tπ: proph btree) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
  ∃ y fbs, ⌜prfn_sval r y⌝ ∗ ⌜∀ π, pbrel (vπ y π) fbs⌝ ∗
    (* the byte observation of [F] ([ltype_bown_obs]), kept outside the inheritance *)
    ⟨π, pbrel (prfn_den_b r tπ π) (bt_bytes (tπ π))⟩ ∗
    vbytes_grd_at (llft_alive α) (↑NllftG) (g+1) ty l y fbs ∗
    ty.(ty_shr) α y d g tid ∗ ty.(ty_gho_pers) y d g tid ∗
    ([†α] ={lazyB}=∗ F r tπ d g tid l).
```

The leaf wrapper pins the byte state to the frozen bytes (`∀ π, bπ π = fbs`,
shr_blocked_owned_b). The compound one does not pin the tree. An inner `RsvBlocked` leaf has a
*prophetic* byte state (`blocked_owned_b`), while its memory is frozen at its current bytes,
so the tree and `fbs` differ there. What the closers and `ltype_bown_obs` need from a node is
its byte observation, so the wrapper keeps that observation. It is persistent, and it is taken
from `F` when the place is shared, while `F` is still owned *(expected: `ltype_bown_obs_keep`
has a case per node, and this one is the stored observation)*.

**D2: the leaf case (recommended (a)).** (a) `ShrBlocked (OfTy ty) α` at
`PatShrBlocked α PatLeaf` keeps `shr_blocked_owned{,_b}`, `rshr_…` and `shr_blocked_uniq`
unchanged. All the leaf lemmas and the leaf share proofs (`ofty_owned_share`,
`rofty_owned_share`, `uniq_body_share`, the fat leaf rules) stay. (b) The generic wrapper for
leaves too: one definition fewer, but the frozen-byte facts that the leaf proofs use
(`bπ = fbs`) would have to be re-derived through `F`. That re-proves about 40 leaf lemmas for
no new capability.

**`Uniq` mode.**

- Leaf (the whole referent of a `&uniq`, `UniqLty (ShrBlocked (OfTy ty) α) κ`): this is
  `shr_blocked_uniq`, outside the borrow, as today. **D13 (recommended: yes):** keep the token
  guard `@[α] &&{↑NllftG; 1}&&> 1:[uniq_prvar x ξi]` that `uniq_body_share_tok` already gives
  (place_shr.v:82–88, it is dropped with `_` at 153). With it, an enclosing compound share can
  build `ty_shr (uniq_ty κ ty)` for a `UniqLty (ShrBlocked (OfTy ty) β) κ` field (§2.3). Cost:
  the definition and its unblock, depth and observation lemmas (about 100 lines).
- Compound referent (**D3**):
  - **(a) In the body (recommended).** The cpd borrow stays, and its state becomes
    `PatShrBlocked α p`. The node of the body at that state is `shrblk_bown` over the node at
    `p`. This is what `vroot_acc_cpd` (place_read.v:690) does today for the per-leaf form: it
    opens the body, shares in `Owned` mode (`ltype_bown_own`), and closes with the new hole
    through `pctx_vccloser`. A read of the shared referent goes through the accessor (`κ`
    alive, credits), as today.
  - (b) Outside the body: lend the whole cpd borrow to `α` (the compound version of
    `uniq_body_share_tok`, with `proph_bor_tok_share_gen` at a pinned, state-indexed body). It
    would give a persistent view outside the borrow and a token guard. But it needs a new
    borrow-sharing lemma, and for a compound referent the prophecy variable is reserved, so the
    token guard does not exist (ltype.v:1654). Not recommended.

**Views** (below a resolved unique borrow, `lty_view`): the generalization of the
`PatShrBlocked` case of `view_leaf` (ltype.v:1637):

```coq
Definition view_shrblk {𝔄} (κ α: lft) (ty: type 𝔄)
    (Fb: prfn 𝔄 → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ)
    (r: prfn 𝔄) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
  ∃ y, ⌜prfn_sval r y⌝ ∗ shr_view (κ ⊓ α) ty y d g tid l ∗
    ∃ d' g' tπ, ⌜d' ≤ d ∧ g' ≤ g⌝ ∗ &{κ} ([†α] ={lazyB}=∗ Fb r tπ d' g' tid l).
lty_view (ShrBlocked lt _) κ m p :=
  if lty_ofty lt then view_leaf κ m (lty_fold lt) p
  else match p with PatShrBlocked α p' => view_shrblk κ α (lty_fold lt) (ltype_obown … lt m p') | _ => False end
```

It is created from `shrblk_bown` by borrowing the inheritance at `κ` (as `share_view_shrblk`,
place_res_view.v:1043). `lty_vslft` (place_share.v:215) already intersects with `β` for a
`ShrBlocked _ β`. The view does *not* recurse into `lt`: what is below a shared-blocked node is
seen only through its folded type.

### 2.3 The side condition: which places can become `ShrBlocked`

The user's condition is "no `Moved`, `OpenedLty` or `Blocked` inside". `lty_fg` (place_forget.v:42)
does not fit: it excludes the shared-blocked parts, which must be allowed here. `lty_csleaf` is
the closest existing predicate; it becomes the following. There are two parts: a structural
predicate, which also goes into `lty_wfg` (so that it holds for every `ShrBlocked` in a
well-formed place), and the lifetime conditions of the share.

```coq
(* The contents of a shared-blocked node (place_share.v): no moved-out, blocked, opened or
   resolved-borrow node anywhere (also behind boxes and unique borrows), unique borrows only
   with a leaf referent, and compound nodes without zero-sized cells. *)
Fixpoint lty_shrin {𝔄} (lt: lty 𝔄) : Prop :=
  match lt with
  | OfTy _ | ShrLty _ _ => True
  | ShrBlocked lt' _ => lty_shrin lt'        (* also below a node: shared earlier at β *)
  | RsvBlocked _ _ _ => True
  | OfRes ty => ResOwn ty                    (* res_leaf has ty_gho_res only *)
  | Moved _ | Blocked _ _ | OpenedLty _ _ _ _ | ResUniqLty _ _ => False
  | UniqLty lt' _ => lty_leafb lt' = true ∧ lty_shrin lt'   (* OfTy, or ShrBlocked (OfTy) *)
  | OwnPtrLty _ lt' => lty_shrin lt'
  | GStructLty _ u _ lts => u = false ∧ forallb syn_nozcell _ ∧ ltys_shrin lts   (* u = true: S4 *)
  | SumLty _ _ i lt' => syn_nozcell _ ∧ lty_shrin lt'
  | UnionFieldLty _ _ _ lt' => syn_nocell (unionₛ _ _) ∧ lty_shrin lt'           (* S3 *)
  | AsSliceLty _ ty lt' => syn_nozcell _ ∧ lty_fold lt' = slice_ty ty ∧ lty_shrin lt'
  | ArrayLty _ lt' => lty_shrin lt'
  | ConcatLty l r _ => lty_fold l = lty_fold r ∧ lty_shrin l ∧ lty_shrin r
  | SliceLty _ => True                       (* only at fat positions: S4 *)
  end.

(* The lifetime conditions of a share at α: the type outlives α (ty_lft of a struct, an enum,
   a box … is the meet of those of its parts, so this covers every OfTy leaf), and α is
   included in the lifetimes of the parts already shared ([lty_rlft], extended to every node). *)
Definition lty_shrok (E: elctx) (L: llctx) (α: lft) {𝔄} (lt: lty 𝔄) : Prop :=
  lty_shrin lt ∧ elctx_sat E L (ty_outlives_E (lty_fold lt) α) ∧
  lctx_lft_incl E L α (lty_rlft lt).
```

Why the extra exclusions are needed (each is unprovable as stated, not only unimplemented):

1. **`ResUniqLty lt' κ`.** `ty_shr (uniq_ty κ ty)` (uniq_bor.v:74) contains a guard of
   `1:[uniq_prvar x0 ξi]`. A resolved borrow has used up its token (its prophecy is observed),
   so the shared view of the folded type `uniq_ty κ (lty_fold lt')` cannot be built.
2. **`UniqLty lt' κ` with a compound referent** (a cpd body, or `ShrBlocked lt'' β` with a
   compound `lt''` under D3 (a)). Its prophecy variable is reserved, so the token does not
   exist (ltype.v:1654). With a leaf referent: `OfTy ty` is shared by `uniq_body_share_tok`;
   `ShrBlocked (OfTy ty) β` needs D13. In Rust, `&s` is allowed while `&(*s.m).f` is live. Here
   that program needs `*s.m` to be shared whole first (`&*s.m` at `β`), and then `&s` at
   `α ⊑ β`.
3. **`OfRes ty` without `ResOwn ty`.** `res_leaf` holds `ty_gho_res`, which is weaker than
   `ty_gho_own`, and `ty_share` needs the latter (gap 6 of the gaps doc).
4. **Zero-sized cells.** The guards of the parts combine only without zero-sized cells
   (`shr_view_struct`, place_res_ops.v:273; gaps D7). This is unchanged.
5. **Unions with cell fields.** The join of the frozen bytes of a union with cells needs
   `frepr_union` (gaps §2.3). The first version requires `syn_nocell` of the union.

`Moved` (no value), `Blocked` (lent mutably; Rust E0502) and `OpenedLty` (its tokens; and
`lty_vin` of an opened node is `False`) are the user's exclusions. `RsvBlocked` is allowed: its
shared view at `β` is persistent (`rsv_lview`). `ShrLty` is allowed (gaps §4.2: the leaf
interpretation of `shr_ty`).

**Order of lifetimes (a limit, not a soundness problem).** The part shared first must
outlive the whole: `α ⊑ β`. Sharing a subplace at a lifetime not included in `α` while the
place is `ShrBlocked _ α` is impossible, because its bytes are lent to `α` until `[†α]`. So
`let r = &s; let a = &s.a; drop(r); s.b = 1; use(a)`, which Rust accepts, is not typable. The
per-leaf design has the same limit.

### 2.4 The shared value, and the refinement and prophecy story

- **The place's value does not change.** Its refinement stays `lty_rfn lt x ζm q`, and the
  denotation is that of `lt`: prophetic only through inner `RsvBlocked` leaves (their final
  values) and nested unique borrows (`π ξi`).
- **The shared value `y` is the current value**: the witness `prfn_wit r` (which is `x` for
  `lty_rfn lt x ζm q`, *expected*: a lemma `lty_rfn_wit`), with two exceptions. The pointee
  bytes of an unfolded box are those of the time of the unfold (box-bytes.md §4.1), and the
  chunks of an unfolded union likewise (`union_put` keeps them). `≈ₛ` is equality up to
  these two:
  - without unfolded unions (`lty_nounion lt`), `≈ₛ` is `≈ᵦ` (syn_type.v:771);
  - with them, it is the `lty_sval` of gaps §2.3 (the chunks refreshed to the field's frozen
    bytes);
  - with `lty_bfree lt` (no unfolded box or union, ltype.v:4572), it is `=`.

  In byte mode, `y` is `prfn_den_bt r t` at the frozen tree for the parts that are not
  prophetic *(expected)*.
- **Resolution while shared.** A unique borrow given up while a part of its referent is
  `ShrBlocked lt α` resolves the inner prophecies from `ty_shr (lty_fold lt) y` and
  `ty_gho_pers` (`ty_shr_guard_proph`), as the leaf does today ("the persistent predicate of the
  value is kept", ltype.v:779). The folded type's shared predicate makes this uniform.
- **Two-phase leaves inside.** `RsvBlocked ty κ β` with `α ⊑ β` becomes `Blocked ty κ` only at
  `[†β]`, which comes after `[†α]` (and after the unblock). Its prophecy stays in `ζm`.

### 2.5 The unblock: what comes back

After `[†α]`, `ShrBlocked lt α` becomes `lt` at the same refinement, value and depths:

```coq
Lemma unblock_shr_blocked_vown v k {𝔄} (lt: lty 𝔄) α r d g tid l :
  [†α] -∗ ltype_vown v k (ShrBlocked lt α) r d g tid l ={lazyE}=∗ ltype_vown v k lt r d g tid l.

Lemma unblock_tctx_vplace_shr_deep {𝔅 𝔄 𝔄l 𝔄l'} p α (K: pctx 𝔅 𝔄) `{!PctxNoShr K}
    `{!PctxVRoot K} (lt: lty 𝔅) (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
  lctx_lft_alive E L (pctx_alv K lt) → unblock_tctx E L α T T' f →
  unblock_tctx E L α (p ◁ₗ pctx_plug K (ShrBlocked lt α) +:: T) (p ◁ₗ pctx_plug K lt +:: T')
    (λ π '(x -:: xl), λ '(x' -:: xl'), x' = x ∧ f π xl xl').
```

This replaces the leaf version (place_puniq.v:1832; its statement is the instance
`lt = OfTy ty`). Below a unique borrow, the node's receipt (`shr_nrc e`) pays for opening the
enclosing borrows, as for the leaf. `pat_blk_lfts` loses `α`, which is a subset, so the closer
condition holds. In `Uniq` mode at a compound whole referent (D3 (a)), the body's state goes
back from `PatShrBlocked α p` to `p`. Inner `ShrBlocked _ β` and `RsvBlocked` parts come back
as they were, and they are unblocked later (`[†β]`).

**D9: the compound unblock (recommended (a)).** (a) Keep `lty_cunblk` (place_share_comp.v:635):
`cunblk_shr` becomes `ShrBlocked lt α ↦ lt`, and the padding case is deleted. It is still
useful for unblocking several separately shared parts at `α` at once below a unique borrow
(one access). The `lty_nrc` premise of `unblock_tctx_vplace_comp_deep` then always holds when
something is unblocked, because each `ShrBlocked` holds a receipt there; this settles gaps D6.
(b) Delete it and unblock node by node: simpler, but each node opens the enclosing borrows
again.

## 3. The share

### 3.1 The induction

`csleaf_share_gen` (place_share_comp.v:317) becomes:

```coq
Lemma shrin_share_gen F E L α : lazyE ⊆ F →
  ∀ 𝔄 (lt: lty 𝔄), lty_shrin lt →
  ∀ m y ζm q d g tid l, syn_sized 𝔄 → ptr_valid_range l (syn_bsize 𝔄) →
  ⊢ llft_ctx -∗ lty_cfacts α lt -∗ £(lty_scnt lt) -∗
    ltype_own (Owned m) lt (lty_rfn lt y ζm q) d g tid l ={F}=∗
    |={F}▷=>^m shr_proc F α d
      (([†α] ={lazyB}=∗ ltype_own (Owned m) lt (lty_rfn lt y ζm q) d g tid l) ∗
       node_view α (lty_fold lt) y d g tid l).
```

The cases:

- `OfTy`: `ofty_owned_share`; its leaf result is turned into the inheritance (the leaf
  `PatShrBlocked α PatLeaf` interpretation is exactly the shared view plus
  `[†α] ={lazyB}=∗ ofty_owned_at …`).
- `ShrBlocked lt' β` and `RsvBlocked`: the whole interpretation is kept for the inheritance
  (`[†α] ={lazyB}=∗` of a resource one already has). The shared view is the inner one at `β`,
  weakened with `α ⊑ β`.
- `GStructLty`: the children's inheritances are joined (`[†α]` is persistent). The padding is
  borrowed at `α` and turned into a guard and an inheritance, as `pd = None ↦ Some α` does
  today (place_share_comp.v:410–430), but kept inside the inheritance instead of in a
  `Some α` state. The views are combined with `shr_view_struct`.
- `SumLty`: the same for the enum rest (`shr_view_sum`, `bytes_grd_sum_r` of gaps §1.3), with no
  `rd` state.
- `UnionFieldLty`: the same for the union rest, with the refreshed value (S3).
- `OwnPtrLty n lt'`: the pointer cell is borrowed at `α`, and the pointee is shared by the IH in
  `Owned (m+1)` at `pred d`. The freeable token and `oroot_ok` stay in the inheritance.
  `own_ty`'s persistent predicate needs `syn_vfbytes_ok` of the *current* bytes, hence `≈ᵦ`
  (S3).
- `UniqLty (OfTy ty) κ'`: fold it to `OfTy (uniq_ty κ' ty)` (`uniq_ofty_fold_own`, two
  receipts), then take the leaf case. `uniq_body_share_tok` asks for `£(d+2)`, a depth-dependent
  credit count, so it is not usable inside a constant-credit induction; `ty_share`'s steps are
  *(expected)*. `UniqLty (ShrBlocked (OfTy ty) β) κ'`: the pointer cell is borrowed, and the
  view comes from `shr_blocked_uniq` with its token guard (D13).
- `ShrLty`, `OfRes` (with `ResOwn`): the leaf case of their folded type.
- Slice nodes: as today.

`lty_scnt` gets the new nodes (one step for each owned leaf and for each node that owns bytes:
struct padding, enum or union rest, box cell, `&uniq` cell). `lty_nskip` keeps its definition.

### 3.2 The rule

`lty_sleaf` (place_share.v:127):

```coq
| lty_sleaf_ofty ty : elctx_sat E L (ty_outlives_E ty α) → lctx_lft_alive E L α →
    lty_sleaf E L α true (OfTy ty) ty (ShrBlocked (OfTy ty) α)
| lty_sleaf_shrblk b lt β : lctx_lft_incl E L α β → lty_bfree lt →
    lty_sleaf E L α b (ShrBlocked lt β) (lty_fold lt) (ShrBlocked lt β)
| lty_sleaf_comp lt : lty_leafb lt = false → syn_sized 𝔄 → lctx_lft_alive E L α →
    lty_shrok E L α lt → lty_bfree lt →
    lty_sleaf E L α true lt (lty_fold lt) (ShrBlocked lt α)
```

`lty_bfree lt` keeps the post of `type_share_place_instr` (place_fat.v:817) exact. The new
reference's value is `pctx_get K x.1`, the spec value. For the existing uses it holds by
computation (`OfTy`, structs and arrays of leaves). Without it the exact post is **false** for a
place with an unfolded box or union (§6, flag 5). The fresh rules of gaps D2 (a) lift it in S3.

`type_share_place_instr` keeps its statement. Only the meaning of `pctx_sleaf` changes, and
its compound case now gives `ShrBlocked lt α` (§5.3, D7). At the whole referent of a unique
borrow, `vroot_acc_cpd` is used as today (D3 (a)).

## 4. Reads, copies and further shares through `ShrBlocked lt β`; fold and unfold under it

### 4.1 Projections into a shared-blocked place

- **Through the folded type (works with no new rule).** `prd_shr` (place_proj_rules.v:669) and
  `type_share_proj_instr` (place_proj_rules.v:533) take `pctx_sleaf E L K α lt T lt`. With
  `lty_sleaf_shrblk` at `ShrBlocked lt β`, `T = lty_fold lt`, and the projection `proj_ctx pjs T
  K' ty` is on the folded type (fields, box pointees, `&uniq`/`&shr` referents, indices). So
  reading a `Copy` subplace, and re-sharing a subplace at `γ ⊑ β`, work at once, with the place
  unchanged. Example: `x: Box<(i32, (i32, i32))>`, `&(*x).1` at `β` (with `(*x).1.0` shared
  earlier inside), then `(*x).1.1` is read, and `&(*x).1.0` is taken at `γ ⊑ β`.
- **Whole reads.** `lty_rleaf_shrblk lt β : Copy (lty_fold lt) → lty_bfree lt →
  lty_rleaf (ShrBlocked lt β) (lty_fold lt) β`, and the same in `crleaf_shrblk`. With stale
  parts, the value read is `y`, not the spec value (S3: the fresh read rule).
- **What the folded type loses.** A projection whose step needs place information has none: the
  variant of an `enum` (`proj_ctx` has no enum step; the variant is known only from `SumLty` in
  `lt`), or the parts of a split slice. **D11:** (a) now: the folded-type projections only
  (recommended). (b) later (S5): the new reference viewed as `ShrLty lt β` instead of
  `ShrLty (OfTy T) β` in `type_share_proj_instr`, with `lty_vin lt y`. `lty_vin` is about the
  variants of the sums of `lt` and the fold equations of its slice parts. It follows from the
  interpretation of `lt` at `lty_rfn lt x` (a sum node at another variant is `False`,
  ltype.v:1245), so it can be stored as a pure fact in the wrapper. Then the `PShr` steps of
  `place_pshr.v` navigate the view by the structure of `lt` (about 300–500 lines).
- **Writes, moves, unique borrows** into a shared-blocked place: excluded. The place is frozen,
  and Rust has the same rule (E0506, E0502).

### 4.2 Fold and unfold under `ShrBlocked`

Earlier answer: "more granular places are needed". `ShrBlocked lt α` now *is* that more granular
place. But only some folds are possible below it:

- **`Owned` mode, below no unique borrow: an equivalence.** The wrapper is monotone in `F`: if
  `ltype_own (Owned m) lt r ⊣⊢ ltype_own (Owned m) lt' r'` (an `ltype_eq`) with
  `lty_fold lt = lty_fold lt'`, `prfn_wit r' = prfn_wit r` and `lty_shrin lt'`, then
  `ShrBlocked lt α` and `ShrBlocked lt' α` are equivalent at those refinements. The proof
  rewrites under `[†α] ={lazyB}=∗`. This covers the struct fold and unfold
  (`StructLty (hmap OfTy tyl) ≡ OfTy (struct_ty L tyl)`), the array/slice-place conversions, and
  the enum unfold at a known variant (the variant is pure in the value). Box and `&uniq`
  folds and unfolds are lazy view shifts with receipts, and box folds change the spec value
  (`∀ fb`, box-bytes.md). Under the wrapper they need their receipts inside the inheritance;
  they are not included *(expected possible, not planned)*.
- **Below a unique borrow: no.** The body of the borrow is pinned to the place type below it, and
  changing `lt` under the wrapper changes the body. That needs the borrow opened (`κ` alive,
  credits, the closer), and a lazy rewrite inside the inheritance cannot do it. A lazy
  `[†α]`-step that rewrote the pinned body would be **unsound** (§6, flag 7).
- **What it gives.** No new share. The parts under `ShrBlocked lt α` stay lent to `α` (§2.3,
  order limit). It changes the shape that comes back at the unblock. Reads already go through
  the folded type (§4.1).

**D10:** (a) only the `Owned`-mode congruence `shrblk_ltype_eq` (recommended, about 150 lines,
S5); (b) none; (c) also below unique borrows, as an accessor-based rule that needs `κ` alive
(300–500 lines, unclear benefit).

## 5. Interaction with `compound-share-gaps.md`, plan, decisions

### 5.1 The gaps doc, item by item

| gap / decision | effect of `ShrBlocked lt α` |
|---|---|
| §1 enums, **D1** (decided: `option lft` on `SumLty`/`UnionFieldLty`/`PatSum`) | **Superseded.** The rest is lent inside the wrapper's inheritance; no state, no syntax change of `SumLty`/`PatSum`. Still needed: `shr_view_sum`, `bytes_grd_sum_r`, `syn_nozcell` at enums, `crleaf_sum`, `vcleaf_sum`. The 1400–2000 lines of D1 (a) drop to the share case (about 500–800) |
| §2 unions, **D2** (open; two rules recommended) | the rest state is superseded; **the stale chunks remain**: the refreshed value is intrinsic (the wrapper's `y`). D2 (a) stays the recommendation, with `lty_staleb lt := ¬ lty_bfree lt` (that predicate exists, ltype.v:4572). For boxes only, `lty_sval` is `≈ᵦ` |
| §3 fat positions, **D3** (alignment), **D4** (shared-blocked `SliceLty`) | D3 unchanged. **D4 resolved**: `ShrBlocked (SliceLty ty) α` is the shared-blocked slice, with one receipt for the node (the per-element receipt problem of D4 (a) disappears). `vroot_acc_cpd_fat` and the fat share are still needed |
| §4 pointer nodes, **D5** | `ShrLty`: a `lty_shrin` case. Boxes: **no state on `OwnPtrLty`** (the pointer cell is lent inside the inheritance); the stale bytes need D2. `&uniq`: allowed with a leaf referent (D13), excluded otherwise, as D5 (a) |
| §5 views | unchanged (validity in `view_own`/`view_uniq`, `pctx_noptr_last`). New: `view_shrblk` (§2.2) |
| §6 opened, `RsvBlocked`, `OfRes`, `Moved`, `Blocked` | `OpenedLty`: excluded, per the user (gap 6 had proposed allowing it). `OfRes`: with `ResOwn`. `RsvBlocked`: allowed. `Moved`/`Blocked`: excluded |
| §7.1 `lty_nrc` premise, **D6** | settled (D9 (a)): each `ShrBlocked` holds a receipt below a unique borrow |
| §7.2 compound unblock at an owned value root | settled: `unblock_tctx_vplace_shr_deep` at `ShrBlocked lt α` works at any value root |
| §7.3 `NoZCell`, **D7** | unchanged |
| §8 S1–S5 | S1 (cheap cases): enums, `ShrLty`, `OfRes` and opened nodes move into S1 here; opened nodes are dropped. S2 (rest state): **deleted**. S3 (unions): needs only the refreshed value and the rest guard. S4 (fat): unchanged but D4. S5 (boxes): only the share case and `≈ᵦ`, no syntax change |

Harder: nothing gets harder in substance. Two things move: the result of the share induction
(§3.1), and `ltype_bown_obs_keep`, which needs a case for the stored observation.

### 5.2 Staged plan

Each stage is a branch from `memory-model`, with a clean full build, the interface report
regenerated (the `lty` description at manifest line 721, `lty_sleaf`, `lty_csleaf` →
`lty_shrok`/`lty_shrin`, `lty_cunblk`, the unblock rules), and examples.

- **S0. Syntax, leaf case only (about 1600–2600 lines, mostly churn; risk: medium).**
  - The constructor, `PatShrBlocked α p`, `pat_shr`, and every fixpoint of §1.2.
  - The structural case (D1 (a)), with the compound case `False`.
  - `ShrBlocked (OfTy ty) α` everywhere (78 example occurrences).
  - `lty_wfg`: the child of `ShrBlocked` is `OfTy` for now.
  - Risk: the bodies of unique borrows (check D1 (a) here: the closers must accept
    `ShrBlocked (OfTy ty) α` as they do today; for the leaf case this is the same function, so
    S0 itself is safe), `lpat_ind'` users, and every proof that destructs a pattern.
- **S1. Compound shares into `ShrBlocked lt α` (about 1500–2300 lines; risk: medium).**
  - The wrappers `shrblk_own`, `shrblk_bown`, `view_shrblk`, and their depth, observation,
    `intro` and unblock lemmas.
  - `lty_shrin`/`lty_shrok`; `shrin_share_gen` (§3.1) for the nodes of today's
    `lty_csleaf`, and also `SumLty` (`shr_view_sum`, `bytes_grd_sum_r`), `ShrLty`, `OfRes`
    (`ResOwn`), and `UniqLty` with a leaf referent (D13).
  - The generalized unblock (§2.5); `lty_cunblk` without the padding case (D9).
  - `crleaf_shrblk`, `lty_rleaf_shrblk`, `vcleaf_shrblk` at `lt`.
  - **Delete**: the `csleaf_*` result `lt'`, `lty_csleaf` (replaced), `pad_sleaf`, the `Some α`
    branches of the share induction.
  - Examples: the compound examples rewritten (§5.3); new: `Box<Option<i32>>` shared whole with
    the payload shared; a struct with a `&mut i32` field shared whole while `*s.m` is shared;
    `S { r: &T, x: i32 }` with `s.r` unfolded as `ShrLty`.
- **S2. Delete the padding state (about 900–1400 lines of churn; risk: low).** `GStructLty L u lts`
  (205 occurrences in 29 files), `PatStruct ps` (32), `pad_lfts`, `pad_nrc`, `pad_cfacts`,
  `pad_rlft`, `struct_pad_lent`, `struct_pad_own`, `pat_pad` (71 uses), `unblock_tctx_vplace_pad`,
  and the `pd` condition of `lty_nblkin`/`lty_fg`. `StructLty` stays a notation. (**D6**; S2 can
  come after S3/S4 if the churn should wait.)
- **S3. Boxes and unions (about 1200–1800 lines; risk: medium).**
  - `OwnPtrLty` and `UnionFieldLty` in `lty_shrin` (`lty_bfree` false).
  - The fresh rules of gaps D2 (a) (`type_share_place_fresh_instr`,
    `type_read_place_fresh_instr`, post `∀ y', lty_sval lt (pctx_get K x.1) y' → …`;
    `lty_sval` is `≈ᵦ` without unions).
  - The union rest guard and `bytes_grd_union_r` (`NoCell` unions first).
- **S4. Fat positions (gaps §3, minus D4).** `ShrBlocked (SliceLty ty) α`, tail structs
  `u = true`, `vroot_acc_cpd_fat`, the alignment (D3 (a)). About 1300–2000 lines.
- **S5 (optional).** `shrblk_ltype_eq` (D10 (a), about 150 lines); the `ShrLty lt` view of
  the new reference (D11 (b), 300–500 lines).

### 5.3 Statement changes, and the "only weaker premises" rule

- The leaf statements change only by `ShrBlocked ty α` becoming `ShrBlocked (OfTy ty) α`, plus
  the premise `lty_bfree lt` (true by computation at a leaf) in `lty_sleaf_shrblk`,
  `lty_rleaf_shrblk` and `crleaf_shrblk`.
- `type_share_place_instr`, `type_read_place_instr`, `type_share_proj_instr`,
  `type_read_proj_instr` and `type_endlft` keep their statements.
- **The result of a compound share changes** (`lty_sleaf_comp`: `lt'` becomes
  `ShrBlocked lt α`). The examples `share_whole_padded`, `share_whole_unpadded`,
  `share_whole_pcell_pair`, `share_whole_below_uniq` (compound_share.v), `share_array_whole`
  (compound_slice.v), `unblock_field_uniq`/`unblock_whole_uniq{,_padded}` (compound_uniq.v),
  `share_view_whole` (compound_view.v), `pcell_compound_type` and the nested box examples get
  different intermediate place types, and the unblock calls change (one `ShrBlocked` node
  instead of `lty_cunblk` over leaves and paddings). This is not a weaker premise; it is a
  different (simpler) post. **D7.**

### 5.4 Open decisions

| # | decision | options | recommendation |
|---|---|---|---|
| D1 | the interpretation of the new node | (a) one structural `ShrBlocked` case in the three fixpoints (unique-borrow bodies follow the hole through the closers); (b) transparent node, pattern dispatch at every node | **(a)**, checked in S0; (b) if the closers turn out to rely on the core |
| D2 | the leaf case | (a) keep `shr_blocked_owned{,_b}`/`rshr_…`/`shr_blocked_uniq` at `PatShrBlocked α PatLeaf`; (b) the generic wrapper for leaves too | **(a)** |
| D3 | a compound whole referent of `&uniq` | (a) in the body: cpd state `PatShrBlocked α p`, through `vroot_acc_cpd`; (b) lend the whole cpd borrow | **(a)**; (b) has no token for a compound referent |
| D4 | the refinement of `ShrBlocked lt α` | (a) `lty_rfn lt` (structured, value unchanged); (b) flat `PlaceIn y` | **(a)** |
| D5 | stale box bytes and union chunks | (a) exact rules need `lty_bfree lt`, fresh rules in S3 (gaps D2 (a)); (b) a relational post everywhere now | **(a)** |
| D6 | the padding state `pd` | (a) delete it (S2); (b) keep it, always `None`; (c) keep both mechanisms | **(a)**, as a separate stage |
| D7 | the per-leaf compound share | (a) replace it by `ShrBlocked lt α` (the result of the compound share changes); (b) keep both forms | **(a)**: two forms of the same share double the unblock and read cases |
| D8 | exclusions beyond the user's three | (a) exclude `ResUniqLty`, `UniqLty` with a compound referent, `OfRes` without `ResOwn`, zero-sized cells, cell unions, unsized positions until S4; (b) try to lift some | **(a)**: the first three are unprovable (§2.3), the rest are later stages |
| D9 | the compound unblock | (a) keep `lty_cunblk` with `ShrBlocked lt α ↦ lt`, delete the padding case; (b) unblock node by node only | **(a)** |
| D10 | fold/unfold under `ShrBlocked` | (a) `Owned`-mode `ltype_eq` congruence only; (b) none; (c) also below unique borrows (an accessor rule) | **(a)**, in S5 |
| D11 | navigation through `ShrBlocked lt β` | (a) folded-type projections (existing rules); (b) also a `ShrLty lt β` view of the new reference | **(a)** now, (b) in S5 if enum or split-slice reads under a share are needed |
| D12 | the leaf spelling | (a) `ShrBlocked (OfTy ty) α` everywhere; (b) a notation for it | **(a)**: a notation with the old name would hide the change, and a new name is one more thing to learn |
| D13 | the token guard in `shr_blocked_uniq` | (a) keep it (`uniq_body_share_tok`); (b) drop it as today | **(a)**: about 100 lines; it allows `&mut` fields with a shared referent inside a shared compound |

## 6. Soundness and provability flags

1. **`ResUniqLty` inside a shared place is unprovable**: `ty_shr (uniq_ty κ ty)` needs a guard of
   the prophecy token, which resolution used up (uniq_bor.v:74). Exclude it (D8).
2. **`UniqLty` with a compound referent is unprovable**: the reserved prophecy variable has no
   token (ltype.v:1654). Exclude it, or share the referent whole first, with D13.
3. **`OfRes` without `ResOwn` is unprovable**: `ty_share` needs `ty_gho_own`, and `res_leaf` has
   only `ty_gho_res`.
4. **Zero-sized cells**: the guard combination is unprovable without `NoZCell` (unchanged).
5. **The exact share and read posts are false with stale parts.** For `lt` with an unfolded box
   or union, the value in memory (the shared value `y`) differs from the spec value
   `pctx_get K x.1` in the pointee bytes or chunks. Stating `&shr` at the spec value would claim
   `own_ty`'s `syn_vfbytes_ok` for bytes that are not in memory. Hence `lty_bfree lt` in the
   exact rules (D5).
6. **An inner `RsvBlocked` byte state is prophetic.** The compound byte wrapper must not pin the
   tree to the frozen bytes (the leaf wrapper does); it keeps the byte observation instead.
   *Expected* sound; checked in S1.
7. **Fold/unfold under `ShrBlocked` below a unique borrow** cannot be a lazy step inside the
   inheritance: it changes the pinned body (§4.2). Only the `Owned`-mode congruence is proposed.
8. **D1 (a) relies on the closers** (`pctx_vfcloser`) accepting a hole of a different core
   below unique borrows, as for unfolds. If that turns out to need the same core, D1 (b) (the
   dispatch) is the fallback. S0 checks this before any compound case is added.
9. **Order of lifetimes**: a subplace cannot be shared at a lifetime outliving the
   `ShrBlocked` around it (§2.3). This is a limit, not unsoundness; the per-leaf design has it
   too.

## 7. Design check: a weaker `ty_shr_guard_proph` (Phase 0)

Checked against `memory-model` at `d694569`, by reading the sources (no `.v` file changed,
nothing built). It answers: which statement, which consumers change, and whether the three D8
cases that the user wants included ((1) `ResUniqLty`, (2) `UniqLty` with a compound referent,
(3) `OfRes ty`) go through. **Result: (1) and (3) go through with a reshaped law; (2) does not
go through with the weakened law, nor with a guard "from the reservation"; it needs a separate
decision (§7.6).** The reshaped law also changes the prophecy equalizer of `prophecy.v`
(§7.4), which is more than the plan expected.

### 7.1 Why the per-variable form does not work

The form first proposed is, for each `ξ ∈ ξl x`, either `R &&{…}&&> 1:[ξ]` or a persistent
observation "ξ is resolved to a function of the other variables". No consumer can use it:

- **Resolution needs unresolved dependencies.** The log invariant (`proph_log_ok`,
  prophecy.v:190) requires the value of a new entry not to depend on any variable of the log
  (`vπ ./~ ξ :: res L`), resolved or reserved. `proph_resolve` (1013) checks it with the tokens
  of the dependencies (`proph_tok_out`). A value that depends on a resolved `ζ` can only be
  resolved after substituting `ζ` by its value, recursively; the per-variable form gives no
  order for this (a resolved `ζ` may depend on another resolved variable of `ξl x`, or on a
  variable that has been *reserved* since, which no resolution may depend on at all).
- **A resolved `&uniq` pins only the first component.** `resolve_uniq_body` (uniq_util.v:1682)
  gives `⟨π, (π ξ).1 = vπ x0 π⟩`; the bytes component `(π ξ).2` is not a function of the
  other variables (the denotation of a `&uniq` value reads only `.1`, lstate.v:263).
- **A relational form ("on the observed worlds, `vπ x` is determined by `ζl`") is not usable
  either**: a resolution needs a *function*, and turning the relational dependency into one
  needs the constraints of the observation to hold at every assignment, or choice
  (only `classic` is accepted).

### 7.2 The statement

The law gives an explicit function of the guarded variables, equal to the value as an
observation:

```coq
(* type.v: the prophecy of a value is, as an observation, a function of variables whose
   tokens are guarded by [R]. *)
Definition proph_grd {A} (R: iProp Σ) (n: nat) (vπ: proph A) : iProp Σ :=
  ∃ (wπ: proph A) (ζl: list proph_var), ⌜wπ ./ ζl⌝ ∗ ⟨π, vπ π = wπ π⟩ ∗
    [∗ list] ζ ∈ ζl, R &&{↑NllftG; n}&&> 1:[ζ].

ty_shr_guard_proph κ x n d g tid R :
    llft_ctx -∗ κ ⊑ lft_intersect_list ty_lfts -∗
    ty_gho_pers x d g tid -∗ ty_shr κ x d g tid -∗
    ▷^(d*(g+2)) ((R &&{↑NllftG; n}&&> @[κ]) -∗ proph_grd R (n + (d+1)*(g+1)) (vπ x));
```

The old law is the instance `wπ = vπ x`, `ζl = ξl x` (`syn_indep`); a lemma
`proph_grd_of_toks` gives the new form from the old one, so the types without prophecy
variables, and those whose sharing predicate keeps token guards, change by one line.
`guard_proph_stmt` (type.v:269, for `default_shr`) is weakened in the same way, and
`default_shr_guard_proph` follows.

`uniq_ty` (uniq_bor.v:74) gets the disjunct:

```coq
ty_shr κ0 (l, x0, ξi, d', g', idx) d g tid :=
  ⌜ty_vvalid ty l x0⌝ ∗ ⌜S d' ≤ d ∧ g' ≤ g⌝ ∗ vbytes_shr (κ0 ⊓ κ) (g+1) ty l x0 ∗
  ((@[κ0 ⊓ κ] &&{↑NllftG; g+1}&&> 1:[uniq_prvar x0 ξi]) ∨
   ⟨π, (π (uniq_prvar x0 ξi)).1 = vπ x0 π⟩) ∗
  ▷ ty.(ty_shr) (κ0 ⊓ κ) x0 d' g tid ∗ ▷ ▷ ty.(ty_gho_pers) x0 d' g' tid
```

Its `ty_shr_guard_proph`: from the referent, `proph_grd` for `vπ x0` with `(wπ0, ζl0)`; in the
token case `wπ = λ π, (wπ0 π, (π ξ).1)` with `ζl = ξ :: ζl0`; in the resolved case
`wπ = λ π, (wπ0 π, wπ0 π)` with `ζl = ζl0`. `ty_gho_res` of `uniq_ty` (its resolved disjunct)
also keeps the observation, which `resolve_uniq_body` already returns.

### 7.3 The proofs of the types

Every `ty_shr_guard_proph` obligation changes (struct.v, sum.v, union.v, own.v, shr_bor.v,
uniq_bor.v, slice_ty.v, pcell.v, mod_ty.v, tracked.v, fixpoint.v, reserved_uniq.v,
uniq_drop.v, type.v:944, and the types closed by `solve_default_shr`). The structural ones
combine the `proph_grd` of their parts: the function of the node applied to the functions of
the parts, the concatenation of the lists (`proph_dep_constr2`, and a list/`plist` version for
slices, arrays and structs). `fixpoint.v:174` needs the new statement to be limit preserving;
it is still an entailment between non-expansive propositions. `mod_ty` transports `wπ` along
the morphism. No case is expected to be hard.

### 7.4 The consumers

| consumer | change |
|---|---|
| `resolve_uniq_body` (uniq_util.v:1682), `proph_idx_bor_gen_resolve_share` (util/proph_bor.v:824), `uniq_resolve_guarded` (uniq_cmra.v:632) | the `Share` callback returns a `proph_grd` of the pinned prophecy instead of guards for a fixed `ζl`; the cell is resolved at `wπ1 = λ π, (wπ π, (wπ0 π).2)`, whose constraint follows from that of `wπ0` and `⟨vπ x0 = wπ⟩`; the result `⟨π ξ = wπ0 π⟩` follows by `proph_obs_and`. About 60 lines |
| `proph_eqz_obs_by_share` (vplace.v:365), `proph_eqz_obs_by_share_b` (place_res_ops.v:769), and their 7 callers | the equalizer `xπ :== vπ x` must be usable at a target known only as an observation (`⟨vπ x = wπ⟩`, `wπ ./ ζl`): see below |
| `view_tguards` (place_res_view.v:281) and the view resolution (place_res_view.v, place_res_rslv.v) | `view_tguards κ ηl` (a list of variables with guards) becomes a `proph_grd` of the denotation of the view: the per-leaf functions are combined along the structure of the view (`fields_node`, slices, sums, nested `view_uniq`) into one function of the denotation; the reserved part `ζl` stays as it is. About 300–500 lines |
| `&shr` (shr_bor.v:95), `own` (own.v:1131), `pcell` (pcell.v:360), `uniq_drop` (124), `reserved_uniq` (127) | pass the `proph_grd` of the contents through |

**The equalizer.** `proph_eqz_res uπ vπ` (prophecy.v:1625) quantifies over `ξl` with
`⌜vπ ./ ξl⌝`. It must become `∀ E ξl R wπ, ⌜wπ ./ ξl⌝ -∗ ⟨π, vπ π = wπ π⟩ -∗ … ` (a target up
to an observation). The token and reservation equalizers resolve at `wπ` and conclude by the
observation. But the combinators that transfer dependencies (`proph_eqz_combine1/2`,
`proph_eqz_constr` with `Inj f`, `proph_eqz_constr_refl`, `proph_eqz_bimpl`,
`proph_eqz_fst_const`) then need a *function* that computes the target of the inner equalizer
from that of the outer one: for `f ∘ vπ` with `f` injective, `f⁻¹ ∘ wπ`. Without choice there
is no `f⁻¹` in general, so their premises become explicit left inverses (`g (f a) = a`) or
explicit projections (`v = h ∘ V` instead of `V π = V π' → v π = v π'`). All the uses found
have them (pairs, tuple shuffles, `pinj`, `psnoc`, list/array conversions), but one premise
becomes stronger: `uniq_gbody_map_dep` and `uniq_body_transform_{dep,bdep}` (uniq_util.v:1880,
2054; used by slice_uniq.v, unsize_uniq.v, protocol_borrow.v) ask their callers for
`∀ ξl, (λ π, fp (vπ y1 π)) ./ ξl → vπ y1 ./ ξl` (a map `fp` only injective on the values of
the borrow); this becomes "a `g` with `g (fp (vπ y1 π)) = vπ y1 π`". These are internal
lemmas (no such premise is in `interface.md`), and the callers' maps have total left inverses
on their ranges (array → list, unsizing), so no interface statement gets a stronger premise
*(expected)*. About 40 use sites; 300–500 lines.

Total for the weakened law: about 1000–1700 lines, mostly in `prophecy.v`, `place_res_view.v`
and the type files.

### 7.5 Cases (1) and (3)

- **(3) `OfRes ty`.** A new law on `type`, the analogue of `ty_share` for the resolved
  ownership:

  ```coq
  ty_share_res E κ x d g tid G :
    ↑Nllft ∪ ↑prophN ∪ ↑uniqN ∪ ↑gmbN ⊆ E → Timeless G →
    llft_ctx -∗ κ ⊑ ty_lft -∗ (G &&{↑NllftG}&&> @[κ]) -∗ G -∗
    &{κ} (ty_gho_res x d g tid) ={E}=∗ |={E}▷=>^d |={E}=> G ∗ ty_shr κ x d g tid ∗
      ty_gho_pers x d g tid;
  ```

  It returns the persistent predicate, because `ty_gho_res` does not give it (for `&uniq`,
  the resolved disjunct holds no body). It is proved structurally where `ty_gho_res` is
  structural (`own_ty`, products, sums, `mod_ty`, `tracked`), from `ty_share` where
  `ty_gho_res = ty_gho_own` (the other types, through `ResOwn`-style lemmas), and for
  `uniq_ty` from the two disjuncts: the unresolved one by the existing proof, the resolved one
  by the new disjunct of `ty_shr` (the referent's guard, sharing and persistent predicates are
  already there, and persistent). `OfRes ty` then needs no `ResOwn ty` in `lty_shrin`.
- **(1) `ResUniqLty lt' κ`.** Its folded type is `uniq_ty κ (lty_fold lt')`. The pointer cell
  is lent at `α`, the referent's view `lty_view lt' κ` gives the shared view at `α ⊓ κ` (no
  `Blocked` inside, by `lty_shrin`), and the resolved disjunct needs the resolution
  observation, which `res_node` (ltype.v:1770) does not keep today: it gets
  `⟨π, (π (uniq_prvar (prfn_wit r') ξi)).1 = prfn_den r' π⟩`, which the resolution rules of
  `place_res.v` have when they create the node. About 200–300 lines.
- **D13 stays needed.** `UniqLty (ShrBlocked (OfTy ty) β) κ'` is a live borrow: its variable
  is unresolved, so only the token disjunct applies.

### 7.6 Case (2): `UniqLty lt' κ` with a compound referent — does not go through

The prophecy variable of a compound referent is *reserved* (`proph_bor_tok_rsv … ζl` in
`cpd_own_t`, ltype.v:1542; the reservation lets the place be resolved while leaves are
blocked). The `ty_shr` of `uniq_ty` needs, for that variable, a guard of its token or a
resolution observation.

- **A guard from the reservation: no.** A reservation is not a token, and no resolution may
  depend on a reserved variable: a reserved entry is in `res L`, so the log invariant forbids
  any later value to depend on it (prophecy.v:190, 774). A guarded reservation would therefore
  not let anyone resolve a value that contains the shared `&uniq`.
- **Through the weakened law: no.** The variable is not resolved, and it cannot be resolved at
  share time (the borrow is still live, and its final value is written after the unblock).
- **What would work, in a restricted case.** At share time, *unreserve* (`proph_unreserve`,
  prophecy.v:1120, gives `1:[ξ]` back), lend the token at `α` and take the guard; at `[†α]`,
  reserve again (`proph_reserve` needs `q:+[ζl]` for the dependencies of the prophetic leaves
  of the referent). These tokens are not available at the unblock in general: they belong to
  the lenders of `RsvBlocked` leaves, and to the bodies of nested unique borrows (inside
  borrows at their lifetimes). So it works only for a referent whose refinement is not
  prophetic (`prfn_rsv r []`: no `RsvBlocked` and no nested `UniqLty` below the referent; it
  may contain `OfTy`, `ShrBlocked`, `ShrLty`, boxes). Besides, the share must lend the whole
  compound body at `α` (as `uniq_body_share_tok` does for a leaf: the compound case of
  `proph_bor_tok_share_gen`, which is D3 (b), rejected in §2.2 because it needs a new
  borrow-sharing lemma), and share the node of the body *in byte mode* inside that borrow (a
  byte-mode version of the share induction of §3.1). The doc's D3 (a) (share in the body
  through `vroot_acc_cpd`) does not help here: it changes the state of the body, which an
  inheritance cannot change back at `[†α]` without `κ` alive (flag 7).
  Cost: about 900–1400 lines.

**Options for case (2):**

- (A) the restricted case above: `lty_shrin (UniqLty lt' κ)` with a compound `lt'` requires
  `lty_nprophb lt' = true` (no `RsvBlocked`, no `UniqLty` inside), proved by unreserving and
  lending the whole compound body;
- (B) keep case (2) excluded (D8 (a) for it), with the workaround of §2.3 (share `*s.m` whole
  first, or fold its referent to a leaf when it has no shared parts);
- (C) change the prophecy model so that a reserved variable can be shared (a "guarded
  reservation" whose resolution re-reserves): a change of the core prophecy model, not
  estimated.

**Recommendation: (B) now, (A) later if needed.** (A) covers only referents without nested
borrows or two-phase leaves, and costs as much as S3.

### 7.7 Case (2), option (A): the token-ordering argument (checked) and the fallback

User decisions (after §7.6): no `RsvBlocked` anywhere in a shared place; the reshaped law of
§7.2 is approved; case (2) is option (A), first without the "no nested `UniqLty`" restriction,
by recovering the tokens of the nested borrows at `[†α]` and re-reserving the outer variable.

**The argument fails for nested borrows.** The `Tok` of `uniq_body` (destructured in
`resolve_uniq_body`) is `proph_bor_tok ξ x idx = .VO[ξ] x ∗ idx_bor_tok idx`
(util/proph_bor.v:45), not the prophecy token. The token `1:[ξ]` is in the controller
`.PC[ξ]` (uniq_cmra.v:171), which is inside the borrow of the body at the borrow's lifetime
(`pbor_body_gen`, proph_bor.v:78); `uniq_proph_tok` needs both halves. So at `[†α]` the
inheritance gets back `.VO` of each nested borrow, but a fraction of its token only by opening
the nested borrow, which needs its lifetime alive; an inheritance does not know that. For the
same reason, re-reserving the *outer* variable (`uniq_reserve`) needs the outer controller,
which is inside the outer borrow (at `κ`), so even with `ζl = []` the re-reservation cannot be
done inside the inheritance.

**Fallback (pre-approved):** no `UniqLty` place below the referent of a compound `UniqLty`
that is shared; with no `Blocked`/`RsvBlocked` either, the refinement of the referent is not
prophetic (`prfn_rsv r []`). Since the outer controller is not reachable at `[†α]`, the owner
of a compound body may hold its observer unreserved: the token of `cpd_own_t` becomes
`proph_bor_tok_rsv … ζl ∨ ⌜ζl = []⌝ ∗ proph_bor_tok …`, and an accessor that opens the body
(it has a guard of `κ`) re-reserves with `[]` first (`proph_idx_bor_gen_reserve`,
proph_bor.v:233, at `ζl = []`).

## 8. Implementation notes and deviations

### 8.1 The weaker `ty_shr_guard_proph` (done first)

- The law is the `proph_grd` form of §7.2. `st_guard_proph` of simple types and
  `guard_proph_stmt` (for `default_shr`) are in the same form, since `shr_ty` (a simple type)
  needs its referent's law.
- The equalizer (`prophecy.v`) takes an observational target; the combinators take explicit
  maps: `proph_eqz_combine1/2` a map from the derived right-hand side to the given one,
  `proph_eqz_constr f g` and `proph_eqz_constr_refl f g` a left inverse (on the values for the
  latter), `proph_eqz_bimpl` a map `h`. `proph_eqz_constr3` and `proph_eqz_vinsert` (unused)
  are deleted.
- Stronger internal premises (all callers have total left inverses): `uniq_gbody_map_dep`,
  `uniq_body_transform_{dep,bdep}` (an explicit left inverse of `fp` on the values), and, beyond
  the list of §7.4, `uniq_body_transform_bytes` and `gmb_lend_uniq` (an explicit left inverse
  instead of `Inj`; their callers use `snd`). `proph_ctrl_eqz_compose` lost its dependency
  premise (weaker).
- The view resolution: `view_tguards` is replaced by `view_pgrd κ ρ vπ d g` (under the laters,
  for every guard `R` of `κ`, a function `wπ` of the reserved variables and of guarded ones,
  equal to `vπ` as an observation). The resolution of a compound unique borrow needs the
  denotation at a byte tree as a function of the denotation: `prfn_bt_val` and
  `prfn_den_bt_val` (bytes_layout.v).

### 8.2 S0: the syntax, leaf case only

- **Syntax** (as §2.1). `ShrBlocked {𝔄} (lt: lty 𝔄) (κ: lft)`, `PatShrBlocked (α: lft) (p: lpat)`,
  `pat_shr`, `shr_nrc` (lpath.v; unfolded by `simpl`, so that the receipt counts compute as
  before). `lty_core`, `lty_pat`, `lty_fold`, `lty_vin`, `lty_rfn` (D4),
  `lty_nrc` (`shr_nrc e + lty_nrc lt e mm`), `lty_blk_plain`, `lty_pmok`, `lty_nblkin`,
  `lty_bfree`, `lty_nounion`, `lty_uok`/`lty_bok` recurse into the contents; `lty_ind'` and
  `lpat_ind'` have the induction hypothesis of the contents; `pat_blk_lfts (PatShrBlocked α p) =
  α :: pat_blk_lfts p`. `lty_leafb`, `lty_blkleafb`, `lty_uknode`, `lty_rlft`, `lty_cfacts`,
  `lty_sbl`, `lty_vslft`, `lty_mfreeb`, `lty_omem_gen` treat the node as a leaf, as before.
- **Interpretation (D1 (a), D2 (a)).** `ltype_own_ogcp`, `ltype_obown` and `lty_view` have a
  structural `ShrBlocked lt' _` case: `if lty_ofty lt' then <the leaf case at lty_fold lt'> else
  False`. The leaf definitions (`shr_blocked_owned{,_b}`, `rshr_…`, `shr_blocked_uniq`,
  `view_leaf`) are unchanged and match `PatShrBlocked α _`, so `OfTy ty` and
  `ShrBlocked (OfTy ty) α` still have the same interpretation function, selected by the
  pattern. `lty_rok` follows the interpretation: `if lty_ofty lt' then leaf_rok p else
  lty_rok lt' (pat_shr p)`. In proofs, the case split is `lty_ofty_case` (an `OfTy` leaf or
  `lty_ofty lt' = false`), with the tactics `shrblk_case` and `shrblk_icase H` (ltype.v).
- **Well-formedness.** `lty_wfg s (ShrBlocked lt' _)` and `lty_lnode` require
  `lty_ofty lt' = true`.
- **D1 (a) checked (flag 8).** The closers below unique borrows accept the leaf
  `ShrBlocked (OfTy ty) α` without change: `vroot_acc_gen`, `vplace_own_close`,
  `pctx_vfcloser` and the unblock `unblock_tctx_vplace_shr_deep` (place_puniq.v) compile with
  only the spelling change. (This was expected: for the leaf the interpretation is the same
  function. The compound case, where the core differs, is checked in S1.)
- **Deviations.**
  - `lty_fatb (ShrBlocked _ _)` stays `true` (§1.2 has `lty_fatb lt`): with the recursion,
    `lty_uknode_utail_cpd` (a tail that does not depend on the flag is compound) fails for a
    shared-blocked slice place. In S0 the node is a leaf of its folded type; S1 decides the
    compound case.
  - `lty_otoks` and `pat_okeys` give `[]` for a shared-blocked node (unchanged): its contents
    have no opened nodes.
  - New `lty_ileafb` (ltype.v): the leaves interpreted as leaves of their folded types (a
    `ShrBlocked lt' _` only for `lty_ofty lt'`). The internal lemmas that conclude the leaf
    interpretation, or the well-formedness or foldability of a leaf, of an arbitrary leaf `lt'`
    take `lty_ileafb lt' = true` instead of `lty_leafb lt' = true`: `ltype_own_gcp_leafb`,
    `lty_wfg_leaf`, `lty_wf_plug_leaf`, `lty_wfg_leaf_any`, `lty_uok_leaf`, `lty_gok_leaf`,
    `lty_hok_hole_leaf`, `lty_wfg_unfold_{struct,sum,union,uniq,shr,own}` (their leaf children),
    `lty_wf_plug_res_leaf`, `share_view_fleaf`; `lty_leafb_hmap_ofty` is renamed `lty_ileafb_hmap_ofty`. The two agree
    on every leaf but a shared-blocked compound place (`lty_wfg_ileafb`: in a well-formed place
    they agree), and every use is at a concrete leaf or has the well-formedness at hand, so no
    typing rule changes. `ltype_bown_leafb` is an entailment instead of an equivalence (its
    only use).
- **Examples.** Every `ShrBlocked ty α` is `ShrBlocked (OfTy ty) α` (D12); the statements and
  proofs are otherwise unchanged. The per-leaf compound share (`lty_csleaf`, `lty_cunblk`)
  still produces and unblocks leaves `ShrBlocked (OfTy ty) α`.
- **Left for S1.** The compound case of the three fixpoints (the wrappers of §2.2), `lty_fatb`
  and the leaf lemmas at a compound `ShrBlocked` (`lty_ileafb`), `lty_wfg` with `lty_shrin`,
  `lty_rok` of the compound case, and the generalized unblock and read rules.

### 8.3 S1 core: compound shares into `ShrBlocked lt α`

- **Interpretation (D1 (a), D3 (a)).** For a compound child (`lty_ofty lt = false`):
  - byte mode (`ltype_obown`): `shrblk_bnode (lty_fold lt) (ltype_obown true false false lt m)`,
    i.e. at `PatShrBlocked α p` the wrapper `shrblk_bown α ty F r tπ`: `shrblk_facts r tπ`
    (sizedness, `prfn_inr r`, the dependencies, lengths and pins of the tree, the byte
    observation), the shared view `shr_view α ty (prfn_wit r)` and
    `[†α] ={lazyB}=∗ ∃ d' g', ⌜d' ≤ d ∧ g' ≤ g⌝ ∗ F r tπ d' g'`;
  - `Owned` mode: `shrblk_node` (`∃ tπ`, the same node), so `ltype_own_bown` holds by definition;
  - `Uniq` mode (the whole referent of `&uniq`): `cpd_own κ ξi (lty_fold lt) p (shrblk_bnode …)`:
    the shared-blocked compound place is a compound place (`lty_is_cpd`, `lty_cpdb`), its body's
    state is `PatShrBlocked α p`;
  - views (`lty_view`): `view_shrblk κ ty p r := shr_view (κ ⊓ α) ty (prfn_wit r)` at
    `PatShrBlocked α _` (persistent);
  - the core interpretation (`c = true`) is `⌜syn_sized 𝔄⌝ ∗` that of the contents.
- **Deviations from §2.2.**
  - The inheritance gives the contents back at *smaller* depths (`∃ d' g' ≤`), so no
    depth-monotonicity of `ltype_obown` was needed; the unblock restores the depths with the
    `Owned`-mode depth monotonicity.
  - The children are at `o = true` and at a non-fat position (`v = false`): a shared-blocked
    compound place has no opened nodes (`lty_shrin`) and is sized (`shrblk_facts`).
    `lty_fatb (ShrBlocked lt _) = lty_ofty lt` (the compound case is not fat), and
    `lty_uok k (ShrBlocked lt _) = … lty_uok (uk_in k) lt` (likewise `lty_bok`).
  - The byte-mode wrapper keeps the facts of the node instead of pinning the tree: they are
    taken from the node when it is shared (`ltype_bown_dep_gen`, `ltype_bown_pin_gen` and
    `ltype_bown_obs_gen` at `UIn`, `lty_shrin_bok`).
  - The view keeps no inheritance (nothing unblocks a view, and `lty_view` is defined before
    `ltype_obown`).
  - The shared value is the witness `prfn_wit r` (§2.4 with `≈ₛ` = `=`);
    `lty_rfn_wit`/`lty_rfn_den` (lty_wf.v) give `prfn_wit (lty_rfn lt x _ _) = x` and the
    denotation for a shareable place.
  - The `ty_lft`-based condition of §2.3 is replaced by per-node conditions `lty_sok`
    (`lty_shrok := lty_shrin ∧ lty_sok`, place_share.v), as `lty_csleaf` had: `ty_lft` of an
    empty array does not bound the element type.
  - `view_uniq` takes `lty_ileafb lt'` (a shared-blocked compound referent has no token guard).
- **`lty_shrin` (lty_wf.v).** `OfTy`, `ShrLty`, `ShrBlocked lt' _` (with `lty_shrin lt'` and, for a
  compound `lt'`, sizedness and `lty_is_cpd lt'`), structs without a tail with an owned padding
  (`pd = None`) whose fields have no zero-sized cells, the slice place of an array (`NoZCell`
  elements, `lty_sshape`, fold equation), arrays and split slices. Everything else is `False`:
  `RsvBlocked` (user premise), `Blocked`, `Moved`, `OpenedLty`, `OfRes`, `ResUniqLty`, `UniqLty`,
  boxes, unions, `SliceLty`, and (**deviation**) enums: `SumLty` is left out (its share needs
  `bytes_grd_sum_r` and a node-based proof of `prfn_den (lty_rfn lt x) = vπ x`, the refinement
  of a sum at another variant being `prfn_dummy`). `lty_wfg s (ShrBlocked lt' _)` is
  `lty_shrin lt' ∧ (compound → sized ∧ cpd) ∧ lty_wfg (wpos_child s (uk_in (wp_uk s))) lt'`.
- **The share (§3).** `shrin_share` (place_share_comp.v) is the induction of §3.1 *in byte mode*
  (at the tree of the node, so that the inheritance gives back the node at the same tree, which
  the wrapper needs): leaves and shared references lent (`leaf_bown_share`), shared-blocked parts
  kept and shared again from their views, the struct padding lent, slice nodes in parallel.
  `lty_sleaf_comp lt : lty_leafb lt = false → lty_is_cpd lt → syn_sized 𝔄 → lctx_lft_alive E L α
  → lty_shrok E L α lt → lty_bfree lt → lty_sleaf E L α true lt (lty_fold lt) (ShrBlocked lt α)`.
  `lty_scnt` counts shared references and the slice place of an array too (one receipt for the
  new node). Deleted: `lty_csleaf` (and its schemes/lemmas), `pad_sleaf`, `pad_cfacts`,
  `csleaf_share_gen`, `csleaf_owned_share`.
- **Unblock (§2.5, D9).** `unblock_shr_blocked_vown` (ltype.v, for any `lt` without opened
  nodes), `unblock_tctx_vplace_shr_deep` (place_share_comp.v, any `lt`; the leaf version is
  `unblock_tctx_vplace_shr_deep_ofty` of place_puniq.v); `lty_cunblk`: `cunblk_shr` is
  `ShrBlocked lt α ↦ lt` (with `lty_shrin lt`), the padding case is deleted;
  `unblock_tctx_vplace_comp_deep` takes `lty_is_cpd lt ∧ lty_is_cpd lt'` instead of
  `lty_leafb lt = false`.
- **Reads and further shares (§4.1).** `crleaf_shrblk lt β`, `lty_rleaf_shrblk lt β`,
  `vcleaf_shrblk lt β` and `lty_sleaf_shrblk b lt β` at `lty_fold lt`, with `lty_bfree lt` and
  `lty_shrin lt` (the latter for `lty_rfn_wit`; it also holds by well-formedness);
  `lty_compb (ShrBlocked lt _)` is `negb (lty_ofty lt)`: a shared-blocked compound place is read
  through the compound read (`vroot_acc_cpd`, also at the whole referent of a unique borrow),
  shared again by `type_share_vplace_noshr_shrblk_cpd` (place_share_comp.v, both modes), and in a
  view from `view_shrblk`. `lty_rleaf_comp_inv` takes the `Copy` instance.
- **Examples.** compound_share.v, compound_slice.v, compound_uniq.v, pcell_compound.v: the
  compound shares give `ShrBlocked lt α`, the unblocks are `unblock_tctx_vplace_shr_deep` /
  `cunblk_shr`, the reads of the shared referent `lty_rleaf_shrblk`; new: `share_whole_nested` (a
  struct shared whole while a field, itself a struct, was shared whole), `unblock_whole_box`,
  `read_shared_whole_box`, `share_again_whole_box`. `share_array_whole` takes
  `lty_nskip` steps (one more: the node).
- **Left for the second S1 agent and later stages.** D8 cases (1) `ResUniqLty`, (2) `UniqLty`
  with a compound referent (option (A) of §7.7), (3) `OfRes` via `ty_share_res`; also
  `UniqLty` with a leaf referent (D13: `uniq_body_share_tok` and the token guard of
  `shr_blocked_uniq`) — all are `False` in `lty_shrin` today, and need a shared value
  relation `≈ₛ` instead of `prfn_wit r` (the witness of a `&uniq` refinement forgets its depths
  and index); enums (`SumLty`: `bytes_grd_sum_r`, `shr_view_sum`, and a node-based
  `prfn_den (lty_rfn lt x) = vπ x`); `pd` (S2); boxes and unions (S3); fat positions (S4);
  fold/unfold under `ShrBlocked` and the `ShrLty lt` view (S5). The `ltype_eq` congruence and the
  projections that need the place structure (D11 (b)) are not done.

### 8.4 S1 continued: enums, unique borrows with leaf referents, shared values

- **The shared value (§2.4, deviation 1 of §8.3 resolved).** `prfn_sval r y` (lstate.v): `y` is
  the value of the refinement `r` as it is in memory: its leaves are current values
  (`PlaceIn y`), and its structured unique borrows (`inr (l', r', ξi)`) have the location, the
  referent (`prfn_sval` again) and the prophecy variable of `r`, at *any* depths and index. This
  is the cleanest fix for `&uniq`: the refinement of a unique borrow forgets the depths and the
  index of its body (they change at reborrows), while `ty_shr`/`ty_gho_pers` of `&uniq` need
  those of the body. The relation is refinement-directed, not type-directed (`≈ₛ` of §2.4 on
  values): a leaf `OfTy (&uniq ty)` stays exact, and `prfn_sval r y → prfn_den r = vπ y`
  (`prfn_sval_den`) holds without any sum or blocked-leaf side condition (a leaf
  `PlaceProph`, e.g. a sum at another variant, has no shared value). The wrappers keep
  `shr_sview α ty r := ∃ y, ⌜prfn_sval r y⌝ ∗ shr_view α ty y` (`shrblk_bown`,
  `view_shrblk`); the share induction gives `node_sview` (`shrin_share_stmt`).
- **Exact and relational shareable places.** `lty_shrinb u lt` (lty_wf.v), with the notations
  `lty_shrin := lty_shrinb false` and `lty_ushrin := lty_shrinb true`. Without nested unique
  borrows (`lty_shrin`) the shared value is the value of the place (`lty_rfn_nu`,
  `prfn_sval_nu`, `lty_rfn_sval_exact`), so the statements that state the exact value
  (`lty_sleaf_comp` through `lty_shrok`, `lty_sleaf_shrblk`, `lty_rleaf_shrblk`,
  `crleaf_shrblk`, `vcleaf_shrblk`) keep their premises. `lty_wfg (ShrBlocked lt _)`,
  `cunblk_shr` and `unblock_tctx_vplace_shr_deep` take the weaker `lty_ushrin`. The contents of
  slice nodes are exact (`lty_shrinb false` below `ArrayLty`, `ConcatLty`, `AsSliceLty`), so the
  slice cases of the share need no list of shared values.
- **Enums (deviation 2 of §8.3 resolved).** `SumLty EL tyl i lt` is shareable with
  `syn_nozcell (𝔄l !!ₗ i)`; the rest of the bytes is lent to `α` and guarded
  (`enum_rest_grd`), and `bytes_grd_sum_r`/`shr_view_sum` (place_res_ops.v) combine the guards
  of the rest and of the payload. `lty_scnt (SumLty _ _ _ lt) = S (lty_scnt lt)`. The
  node-based `prfn_den = vπ x` that §8.3 asked for is not needed: the sum at another variant has
  no shared value. `lty_rfn_den` is deleted (replaced by `prfn_sval_den`).
- **Unique borrows with a leaf referent (D13).** `lty_ushrin (UniqLty lt κ)` for `lty_uleaf lt`
  (`OfTy ty`, or `ShrBlocked (OfTy ty) β`). `shr_blocked_uniq` keeps, besides the shared view
  of the referent, the token guard `@[α] &&{↑NllftG; 1}&&> 1:[uniq_prvar x ξi]` of
  `uniq_body_share_tok` and the persistent component of the body at its index (the inheritance
  gives back the body at that index); `uniq_body_share` is deleted. `uniq_leaf_share`
  (place_share_comp.v): the pointer cell is lent to `α`; an unblocked referent (the body) is
  lent and shared by `ty_share` of `&uniq{κ} ty` (one credit for the inheritance at
  `Owned 0`, `lty_scnt = 1`); a shared-blocked referent is kept and gives the sharing predicate
  of `&uniq{κ} ty` at `α ⊑ β`. `lty_sok`/`lty_cfacts` of `UniqLty lt κ`: `&uniq{κ} (lty_fold
  lt)` outlives `α`, and those of `lt`.
- **The relational rule.** `type_share_place_ucomp_instr` (place_share_comp.v): a sized
  compound place below no shared reference (`PctxNoShr`), shareable with `lty_ushrin` and
  `lty_sok`, becomes `ShrBlocked lt α`; the post is
  `∀ y, prfn_sval (lty_rfn lt (pctx_get K x.1) x.2 (pctx_vpath K)) y → post ((thin_ptr, y), x)`.
  It is proved by `type_share_vplace_noshr_ucomp` (the former proof, with a related value,
  `share_wp_u`); `type_share_vplace_noshr_comp` (exact, used by `type_share_place_instr`) is its
  corollary. Not done: the relational share *again* of a shared-blocked place with unique
  borrows, and reads through it (both need the exact value; they keep `lty_shrin`).
- **`ShrLty` children** were already shareable (S1 core); example `share_whole_shr_field`.
- **Examples** (compound_share.v): `share_whole_enum` (`Box<Option<i32>>` at `Some` with the
  payload shared), `share_whole_shr_field`, `share_whole_uniq_field` (`{ m: &mut i32, x: i32 }`
  with `m` unfolded), `share_whole_uniq_field_shared` (the same while `*m` is shared). In the
  examples, `syn_sized` of an enum and `syn_nozcell` are decided by `vm_compute` (`done`
  does not terminate in reasonable time there), and `type_share_place_ucomp_instr` is applied
  with its arguments and its `Sized` instance given (unification with the goal otherwise does
  not terminate in reasonable time).
- **Build.** Clean full build at `-j8`: 35:38 wall time (5450 s user), no errors, no `Admitted`;
  the interface report regenerated with the axiom checks (102 checks, 4 of them the new
  examples: only the accepted axioms).
- **Boxes** are not in `lty_shrinb` (S3: stale pointee bytes need `≈ᵦ`); the box examples of S1
  core share a compound pointee, not a box node.
- **Not done (the D8 cases of the user's revised D8).**
  - (1) `ResUniqLty`: `res_node` must keep the resolution observation *and the persistent
    component of the body* (`ty_gho_pers (&uniq{κ} ty)` needs `uniq_body_pers_component` even
    for a resolved borrow). For a leaf referent both are available at resolution
    (`uniq_res_leaf`: `uniq_body_pers_component_impl` before `resolve_uniq_body`). For a
    compound referent the body is a compound body (`cpd_gbody`), whose index borrow is not that
    of `uniq_gbody`, so there is no persistent component of `uniq_body`: this needs either a
    weaker `ty_gho_pers` of `&uniq` (a disjunct for a resolved borrow, a change of the type's
    laws) or a restriction to leaf referents. Also, `lty_shrin_bok` (the byte facts of the
    shared node, `lty_bok UIn`) excludes resolved nodes today, so `bown_obs.v` needs a case.
  - (2) `UniqLty` with a compound referent (fallback of §7.7): not started (`cpd_own_t` token
    disjunction and the re-reservation in every accessor that opens a compound body).
  - (3) `OfRes` via `ty_share_res`: not started. Recommended form (simpler than §7.5's
    borrow form, because the resolved ownership of `&uniq` is a disjunction, which a borrow
    cannot be split on without a step): `ty_gho_res x d g tid ={E}=∗ |={E}▷=>^d |={E}=> G ∗
    ty_shr κ x d g tid ∗ ty_gho_pers x d g tid ∗ ([†κ] ={↑Nllft}=∗ ▷ ty_gho_res x d g tid)`
    (given the guard `G` of `@[κ]`, as `ty_share`); about 25 type definitions get the
    obligation (by `ty_share` where `ty_gho_res = ty_gho_own`, structurally otherwise), and
    the resolved disjunct of `ty_gho_res (&uniq{κ} ty)` must also keep the persistent component
    of the body and the resolution observation.

### 8.5 The D8 cases: resolved leaves, resolved unique borrows, compound referents

- **The new laws of `type` (case (3)).** Two fields after `ty_gho_res_of_own`:
  `ty_gho_pers_of_res : ty_gho_res x d g tid -∗ ty_gho_pers x d g tid`, and the sharing law of
  the resolved ownership,

  ```coq
  ty_share_res E κ x d g tid G :
    ↑Nllft ∪ ↑prophN ∪ ↑uniqN ∪ ↑gmbN ⊆ E → Timeless G →
    llft_ctx -∗ κ ⊑ lft_intersect_list ty_lfts -∗
    (G &&{↑NllftG}&&> @[κ]) -∗ G -∗ ty_gho_res x d g tid ={E}=∗
      |={E}▷=>^d |={E}=> G ∗ ty_shr κ x d g tid ∗ ([†κ] ={↑Nllft}=∗ ▷ ty_gho_res x d g tid);
  ```

  the form recommended in §8.4: from the resolved ownership itself (owned), not from a borrow
  of it (a borrow of the disjunction of `&uniq` cannot be split without a step); the
  persistent predicate is not a premise, since `ty_gho_pers_of_res` gives it. Every type
  proves both: by `default_shr_share_res` (in `solve_default_shr`) for the types with
  `default_shr`; structurally for products, sums, unions, slices, boxes, `PCell` points-to,
  `mod_ty`, `tracked`, `gstruct_of`; by borrowing the resolved ownership and `ty_share` where
  it is the ownership (`fix_ty`, by the limit argument; `uniq_drop_ty`, `local_inv_ty`,
  `gsp_sty`; `reserved_uniq_ty` keeps it, its sharing predicate is persistent). For
  `&uniq{κ} ty`, the share of the body is the lemma `uniq_ty_share_body` (the former proof of
  its `ty_share`), and the resolved disjunct of `ty_gho_res` also keeps the observation of
  the resolution and the persistent component of the body (`uniq_resolve_keep` has both), so
  that its persistent and sharing predicates follow (§7.5).
- **`OfRes ty` in a shared place.** `lty_shrinb (OfRes _) = True` (no `ResOwn`);
  `lty_sok`/`lty_cfacts` as an unblocked leaf, `lty_scnt = 1` (the credit of the inheritance in
  `Owned 0`). `res_bleaf_share` (place_share_comp.v): the frozen bytes are lent to `α`, the
  resolved ownership (at its smaller depths) is shared by `ty_share_res`; the inheritance gives
  back `res_bleaf`. `OfRes` places are exactly shareable (their refinement is `PlaceIn`).
- **`ResUniqLty lt' κ` (case (1)), leaf referents only (option (b) of §8.4; the user's decision
  between (a) and (b) is open).** `lty_ruleaf lt'` (ltype.v) classifies the whole referents
  of resolved borrows: `OfTy`/`ShrLty` (`Some true`), compound (`Some false`), other leaves
  (`None`: never whole referents of a resolved borrow, the node is `False`; this keeps the
  unblock below a resolved borrow, `unblock_tctx_oplace_res`, sound at an empty context).
  `res_node`, `res_bnode` and `res_nval` take it and keep `res_upers` under their laters: for a
  leaf referent, the resolved disjunct of the resolved ownership of `&uniq{κ'} ty` (guard of
  the bytes, sharing and persistent predicates at `κ'`, the observation of the resolution and
  the persistent component of the body, at the depths and index of the body), taken by
  `uniq_res_leaf` before and after `resolve_uniq_body`. `lty_shrinb u (ResUniqLty lt' _)` is
  `u = true ∧ lty_ruleaf lt' = Some true ∧ syn_sized 𝔅` (relational, as `UniqLty`: the shared
  value has the depths and index of the body). `res_bnode_share`: the pointer cell is lent to
  `α`, `res_upers` is the resolved ownership of `&uniq{κ'} ty`, shared by `ty_share_res`; the
  node is kept (no step: `lty_scnt` is 0; `lty_sok`/`lty_cfacts`: `&uniq{κ'} (lty_fold lt')`
  outlives `α`). Option (a) can be added later by giving `res_upers` a case for compound
  referents (`Some false`) once `ty_gho_pers` of `&uniq` has a resolved disjunct.
- **`bown_obs.v`.** A resolved unique borrow of a sized referent is byte-observable at `UIn` and
  `URoot` (`lty_bknode`): its byte state is its pointer bytes (cases of `ltype_bown_obs_gen`
  and `ltype_bown_pin_gen`), so it can be in a shared-blocked node below a unique borrow
  (`lty_shrin_bok`). Its well-formedness does not change (`lty_wknode`: only in the owned
  part of a place, which `pctx_nores_of_wfg` needs), so **deviation**: `lty_wknode_gknode` is
  an implication instead of an equivalence (its only use, `lty_wfg_gok`, needs that
  direction).
- **Unblocking below a resolved borrow** (`unblock_tctx_oplace_res`): the referent is
  compound (`res_upers` is `True` before and after), or the blocked leaf is the whole referent,
  whose node is `False` (`lty_ruleaf_plug_blocked`).
- **Examples** (compound_share.v): `share_whole_res_field` (`{ m: &mut i32, x: i32 }` in a box
  with `m` resolved, `OfRes (&uniq{κ} i32)`, shared whole by `type_share_place_instr`; its side
  conditions are given explicitly, as instance search does not solve `lty_sok` of the resolved
  leaf) and `share_whole_resuniq_field` (the same with `m` unfolded and resolved,
  `ResUniqLty (OfTy i32) κ`, by `type_share_place_ucomp_instr`).
- **Case (2), `UniqLty lt' κ` with a compound referent: not done; it needs a design decision.**
  Besides the token (the §7.7 fallback: unreserve, lend the whole compound body, the token
  disjunction in `cpd_own_t` and the re-reservation in the accessors), the sharing of
  `&uniq{κ} (lty_fold lt')` needs its persistent predicate, `uniq_body_pers_component` of the
  value: the persistent index borrow of a *`uniq_gbody`*. A compound referent has a
  `cpd_gbody` instead (the same obstacle as for (1) with a compound referent, §8.4), and the
  compound body cannot be re-bodied into a `uniq_gbody` at share time, since its parts shared
  earlier (at `β`) hold only inheritances `[†β] ={lazyB}=∗ …`, not the guarded lazy ownership
  of the folded value that `uniq_gbody` holds. Options: (A) weaken `ty_gho_pers` of `&uniq`
  to the persistent component of *some* body (a `uniq_gbody` or a compound body at a pattern),
  with `ty_share` of `&uniq` opening the borrow of the ownership to get the index borrow of a
  `uniq_gbody` (it has `d ≥ 1` steps and the guard); this would also give (1)(a); (B) keep
  case (2) excluded (share `*s.m` first, or fold the referent when nothing in it is shared).
  Recommendation: (B) until (1)(a) is decided; if (a) is chosen, (A) is its natural
  generalization and the token part of the §7.7 fallback can then be added.
- **Build.** Clean full build at `-j8`: 36:44 wall time (5552 s user), no errors, no `Admitted`;
  the interface report regenerated with the axiom checks (104 checks, 2 of them the new
  examples: only the accepted axioms).

### 8.6 S2: the padding state deleted (D6 (a))

- **Syntax.** `GStructLty L u lts` (no `pd`), `PatStruct ps`, `GPField L u lb K la`
  (`PField L lb K la` stays a notation, as `StructLty L lts`). The padding of a struct node is
  always owned: `struct_node L u cs ps r …` and `struct_bnode` hold `struct_vpad` /
  `struct_vpad_at` directly.
- **Deleted.** `pat_pad`, `pad_lfts` (lstate.v); `struct_pad_lent`, `struct_pad_own`,
  `struct_pad_bown`, `struct_pad_own_ex`, `struct_pad_own_layout`,
  `struct_pad_own_depth_mono`, `struct_pad_bown_ok` (replaced by `struct_vpad_at_ok`),
  `struct_pad_bown_unblock`, `struct_vpad_at_layout` and `pad_own_at_sizes` (only used by the
  lent case) (ltype.v); `pad_nrc` (lpath.v); `pad_rlft` (place_res_ops.v);
  `struct_pad_own_omem` (place_resolve.v); `unblock_struct_pad_vown`, `lty_wfg_pad`
  (place_shr.v); `unblock_tctx_vplace_pad` (place_puniq.v). `struct_pad_own_retype` is
  `struct_pad_retype` (lpath.v, at `struct_pad`).
- **Conditions removed** (weaker premises, or definitions that lose a `pd = None` conjunct):
  `lty_nblkin` (struct case), `lty_fg`, `lty_shrinb`, `lty_mfreeb`, `lty_omem_gen` (the padding is
  always owned), `lty_rlft` (no `pad_rlft pd ⊓`), `lty_nrc`/`pctx_nrc` (no `pad_nrc`),
  `pat_blk_lfts`/`pctx_pat` (no padding lifetime). The constructors `crleaf_struct`,
  `vcleaf_struct`, `cunblk_struct` and the lemmas `lty_*_struct`, `lty_*_field` lose the
  `pd` argument.
- **Examples.** Every `GPField L u None` is `GPField L u`; `read_whole_below_uniq`
  (compound_share.v) reads `StructLty PL +[ShrBlocked (OfTy i32t) β; OfTy i32t]` (its former
  state with a lent padding no longer exists); `box_free.v` gives one argument less to
  `lty_resolve_struct`. Manifest: `pad_rlft` and `unblock_tctx_vplace_pad` removed, the `lty`
  description and the texts of `lty_rlft`, `lty_fg` and the unblock section no longer mention
  lent paddings.
- **Build.** Clean full build at `-j8`: 36:25 wall time (5524 s user), no errors, no `Admitted`;
  the interface report regenerated with the axiom checks (104 checks: only the accepted
  axioms).

### 8.7 S3: boxes and unfolded unions in shared places (D5 (a))

- **Shareable places.** `lty_shrinb true` (`lty_ushrin`, the relational case) admits
  `OwnPtrLty n lt` with a sized pointee and `UnionFieldLty UL tyl i lt` whose field has no
  zero-sized cells (`syn_nozcell`; weaker than `NoCell` of the union: the frozen bytes of a
  union whose only valid entry is the field join with `bytes_frz_union_fold_exact`, which
  allows cells in the field). `lty_shrinb false` (exact) does not: the exact rules keep
  `lty_bfree`. `lty_sok`/`lty_cfacts` recurse; `lty_scnt` is `S (lty_scnt lt)` for both nodes
  (one credit pays for the later of the guard opened in the share, below).
- **The shared value (`prfn_sval`, moved from lstate.v to bytes_layout.v, after
  `union_merge`).** A box `inr (l', bs, r')`: `y.1.1 = l'`, `prfn_sval r' y.2` and
  `syn_vfbytes_ok y.2 y.1.2` (some fancy bytes of the pointee: those in memory; the stale
  `bs` are not kept; this is ≈ᵦ plus the fact that `own_ty`'s persistent predicate needs). A
  union `inr (rc, s)` at field `i`: `y = (union_merge UL 𝔅l rc i fb, ponly i (Some z))` with
  `prfn_sval r' z` and `syn_fbytes_ok z fb` (`prfn_sval_union`): the refreshed value of gaps
  §2.3. `prfn_nu` is `False` at structured boxes and unions, so `prfn_sval_nu` and
  `lty_rfn_sval_exact` are unchanged. `prfn_sval_den` becomes
  `prfn_den r π = prfn_sden r (vπ y π)`, where `prfn_sden r` puts back the stale bytes and
  chunks of `r` (used by the view resolution, `view_pgrd_map`).
- **Deviation: a guard of the frozen bytes in the share.** `own_ty`'s persistent predicate
  needs `syn_vfbytes_ok` of the pointee *outside* any guard, and the shared view of the pointee
  (`vbytes_shr`, at `g+1` laters) has the frozen bytes only inside its guard. So the share
  induction also returns a guard of the frozen bytes of the shared value with one later (that
  of a borrow turned into a guard): `node_szview = ∃ y, prfn_sval ∗ node_view ∗ node_zgrd`
  (place_share_comp.v; for slice nodes one guard per element). At a box, the process of the
  pointee gives back the guard `H` of `@[α]`, the guards compose, and one credit opens the
  composed guard to get `syn_fbytes_ok` (`shr_proc_wand_guard`, `grd_extract_frz`); the union
  case does the same for `syn_fbytes_ok` of its field. For this, the parts shared earlier keep
  that guard: `shr_blocked_owned_b`/`rshr_blocked_owned_b` store the guard of their frozen
  bytes at one later instead of `g+1` (their users weaken it), and the compound wrapper
  `shrblk_bown` stores `shr_zsview` (the shared view and the guard) instead of `shr_sview`.
- **The new cases of `shrin_share`.** A box: the pointer cell is lent to `α`, the pointee
  (at `Owned (m+1)`, at a fat position: `ltype_bown_vsized`, a shareable sized place does not
  depend on the flag) is shared by the induction hypothesis, its extra later taken in the first
  step of the box's process (`d ≠ 0`), the shared view of `own_ty` built from the pointee's view
  and the extracted bytes. A union: the rest is lent, the field shared, the guard of the union's
  bytes is `bytes_grd_union_r` (place_res_ops.v; the converse of `bytes_grd_union`, from the
  guard of the rest, `urest_ok` and the field's frozen bytes), the sharing and persistent
  predicates of `union_ty` at `ponly i (Some z)` are those of the field
  (`union_ty_shr_ponly`, `union_ty_pers_ponly`, union.v).
- **The fresh rules (gaps D2 (a)).** The share is `type_share_place_ucomp_instr` (unchanged
  statement; its premise `lty_ushrin` now admits boxes and unions). `share_wp_u` takes the new
  hole as a parameter; `type_share_vplace_noshr_shrblk_ucpd` shares a shared-blocked compound
  place again at the shared value its node keeps (the exact `type_share_vplace_noshr_shrblk_cpd`
  is its corollary); `type_share_ctx_u_instr` is `type_share_ctx_instr` at a related value;
  `type_read_proj_ushrblk_instr` (place_proj_rules.v) reads a `Copy` value at a projection
  inside `ShrBlocked lt β` (below no shared reference) with the post
  `∀ y, prfn_sval (lty_rfn lt (pctx_get K x.1) x.2 (pctx_vpath K)) y → o zs y ∧ post (g zs y …)`.
  The exact rules (`lty_sleaf_comp`, `lty_sleaf_shrblk`, `lty_rleaf_shrblk`, `crleaf_shrblk`)
  keep `lty_bfree`.
- **Examples** (examples/compound_box_union.v): `share_whole_box` (`Box<Box<(i32, i32)>>` with
  the inner box unfolded and a field shared earlier; the post states the reference at the same
  location and pointee with some fancy bytes of the pointee), `share_whole_box_field` (a box in
  a struct), `read_shared_box_field` (`(**x).0` through the shared box, the value read is the
  field of the spec value), `share_whole_union` (a union unfolded at a field shared earlier; the
  chunks refreshed). The examples are single instructions (`apply`/`eapply` of the rules, as in
  compound_share.v).
- **Not done.** The relational share of a subplace through a shared-blocked place with boxes
  (`type_share_proj_instr` with a relational `pctx_sleaf`); the relational whole read
  (`lty_rleaf_shrblk` without `lty_bfree`); boxes with unsized pointees and fat positions (S4);
  views (below resolved unique borrows) of compound places with boxes and unions
  (`lty_vcleaf`); the compound unblock (`lty_cunblk`) through box and union nodes (each
  `ShrBlocked` node is unblocked by `unblock_tctx_vplace_shr_deep`).
- **Build.** Clean full build at `-j8`: 37:00 wall time, no errors, no `Admitted`; the
  interface report regenerated with the axiom checks (108 checks, 4 of them the new examples:
  only the accepted axioms).

### 8.8 S4: slice places shared as a whole at fat positions

- **The node (D1 (a) at a fat position).** A shared-blocked compound place may be unsized: a
  slice place (`lty_sshape`: `ArrayLty`, `ConcatLty`, `SliceLty`) at a fat position.
  `shrblk_facts b r tπ` holds `syn_sized 𝔄 ∨ b = true`; the node of `ShrBlocked lt' _` is at
  `b = v && lty_sshapeb lt'` (`v` the flag of a fat position; in `Uniq` mode, the whole referent
  of a unique borrow, `b = lty_sshapeb lt'`). The contents stay at `v = false` (a slice place
  does not depend on the flag). Consequently `lty_fatb (ShrBlocked lt' _) = lty_ofty lt' ||
  lty_sshapeb lt'` (the interpretation depends on the flag), `ltype_own_gcp_sized`,
  `ltype_own_gcp_intro` and `share_view_leaf_sized` have a compound case
  (`shrblk_bnode_sized_b`, `shrblk_node_false_b`), and the lemmas that need sizedness use it only
  where the flag is false (`ltype_bown_shrblk_sized_nf`, `ltype_own_shrblk_sized_nf`); at a fat
  position the metadata and the metadata observation come from the slice refinement
  (`ltype_own_grfn_pmeta`, `ltype_own_shrblk_mobs`).
- **Positions.** `lty_uok`/`lty_bok` take the contents of a shared-blocked slice place at the
  position of the node (`URoot`, `UTail`; a slice place is not foldable at `UIn`), and
  `ltype_owned_bytes_unblock_gen` folds them back at a fat position (the inheritance, then the
  contents). `lty_wfg (ShrBlocked lt' _)` admits `lty_sshape lt'` outside the referents of
  resolved unique borrows, with elements without zero-sized cells; the contents are at
  `wpos_child s (wp_uk s)` (`lty_wfg_sshape_child`, `lty_wfg_shrblk_intro_fat`). Views of such
  places at a fat position: `share_view_shrblk_fcpd`.
- **Shareable slices of folded elements (D4 resolved).** `lty_shrinb _ (SliceLty ty) = True`;
  `lty_sok`/`lty_cfacts`: the element type outlives `α`; `lty_scnt (SliceLty _) = 1`. The share
  induction (`shrin_share`) shares the elements in parallel (`leaf_bown_share_l`: the inheritance
  gives the ghost ownership back under a later); one credit pays for the later of all the
  inheritances, so the step count does not depend on the length. `leaf_bown_share` is its
  corollary.
- **Alignment (deviation from gaps D3 (a)).** The slice nodes do not hold the alignment. As for
  the folds at fat holes (`fhole_conv`, `fat_meta`, `design_docs/nested-box-slice-places.md`
  §3.4), it comes from the facts of the root: the whole referent of the innermost unique borrow
  (`cpd_meta`, returned by `vroot_acc_cpd_fat`) and the whole pointee of the root box
  (`oroot_ok`, `vroot_own_falign_aligned`). The rule takes `pctx_falign K` (one of the two).
  The alignment is needed only for the shared view of the whole slice (the guard of its frozen
  bytes, also for an empty slice); the per-element views of the induction need none
  (`shr_view_slice_of_slice_view`, `vbytes_grd_slice_of_elems`).
- **The fat accessor (gap 3).** `vroot_acc_cpd_fat` (place_read.v): `vroot_acc_cpd` for any
  compound hole that is not a whole part of a slice place (`pctx_hnsl`), at the flag
  `pctx_cfat K` (true at the whole referent of a unique borrow, `pctx_vfat K` otherwise), with
  the closer `pctx_vccloser_gen`; at the whole referent of a unique borrow it also gives the
  alignment and the validity of the metadata. `vroot_acc_cpd` is its corollary for sized holes.
- **The rules.** `type_share_vplace_noshr_fcomp` / `type_share_place_fcomp_instr` (exact:
  `lty_shrok`, `syn_nozcell` of the elements, `pctx_falign K`, `pctx_hnsl K`): the place becomes
  `ShrBlocked lt α`, the shared reference is the fat pointer to the hole (`pctx_vptr`, after
  `lty_scnt lt` steps; the receipt of the node is taken from the receipt of the share's own
  step). `type_share_vplace_noshr_shrblk_fcpd`: a shared-blocked slice place at a fat position
  shared again; `share_place_wp` (and so `type_share_place_instr`) uses it at a tail path below
  the last pointer step and at the whole referent of a unique borrow, where the compound case
  was excluded. Unblock: `unblock_tctx_vplace_shr_deep` (unchanged statement) works at fat
  positions; `unblock_tctx_vplace_comp_deep` takes `syn_sized 𝔅 ∨ pctx_hnsl K ∧ lty_pmok lt`
  instead of `Sized 𝔅` (weaker).
- **Examples** (examples/compound_fat.v): `share_whole_box_slice` / `unblock_whole_box_slice`
  (`b: Box<[i32]>` split as `ConcatLty (ArrayLty 1 (ShrBlocked (OfTy i32) β)) (SliceLty i32)
  (ConstLength 1)`, `&*b` at `α ⊑ β`, one step), `share_whole_uniq_slice` /
  `unblock_whole_uniq_slice` (the same referent of `x: &mut [i32]`).
- **Not done.** Structs with an unsized tail (`u = true`) shared as a whole (the share induction
  for a tail struct needs the combination of the guards of a tail struct, a `vbytes`-level
  `bytes_grd_struct_r`, and the facts of the node a tail-struct case of the metadata
  observation); slice places at other fat positions (the tail of a struct, the pointee of a
  nested box: their alignment is in the enclosing node, which the accessors do not expose — the
  slice nodes holding it, gaps D3 (a), would lift this); boxes with unsized pointees inside shared
  places (`lty_shrinb (OwnPtrLty _ _)` keeps a sized pointee); relational (`lty_ushrin`)
  fat shares; reads of a shared-blocked slice place (not `Copy`).
- **Build.** Clean full build at `-j8`: 38:07 wall time, no errors, no `Admitted`; the interface
  report regenerated with the axiom checks (112 checks, 4 of them the new examples: only the
  accepted axioms).

### 8.9 S5: fold and unfold under `ShrBlocked`, a structured view of the new reference

- **Why not the `ltype_eq` congruence of §4.2 as stated.** The compound wrapper is in byte
  mode: `shrblk_bown` keeps the facts of its node at a byte tree `tπ` (dependencies, lengths,
  pins, byte observation) *outside* the inheritance, and the inheritance gives the contents back
  at that tree. An `Owned`-mode equivalence `ltype_own (Owned m) lt r ⊣⊢ ltype_own (Owned m) lt' r'`
  hides the tree (`∃ tπ`), so the facts of the new node cannot be stated before `[†α]`. And the
  main instance, folding a shared compound place back into a leaf, goes to the *leaf*
  interpretation (D2 (a)), not to another compound wrapper. So the conversions are stated at
  byte trees: a compound place whose refinement is a node of unblocked `PlaceIn` leaves
  (`prfn_lconv r x`: an `inr` node, no reservation for any `ζl`, no pins, the denotation of `x`
  at every tree, and `x` its only shared value) has a constant tree (its dependencies are `[]`,
  `proph_dep_nil_const`), which is the leaf of the bytes of the place (`bt_fill_leaves`,
  `bt_concat_leaves`). `shrblk_leaf_fold` / `shrblk_leaf_unfold` (place_shrblk_conv.v) convert
  `ShrBlocked lt α` to `ShrBlocked (OfTy (lty_fold lt)) α` and back, given the conversion of the
  contents at the leaf tree of some frozen bytes (in both directions, with `▷^m` of the ghost
  ownership). A congruence between two compound contents is not provided: it needs a
  conversion of the contents at the same tree, and the place steps do not go into the contents
  of a `ShrBlocked` node, so there is no place context to convert a subplace inside them.
- **The shared-blocked leaf is weaker (deviation).** Folded back, the leaf has the guard of the
  shared view of the whole (of some frozen bytes of the value) and, separately, the bytes of the
  tree of the contents; the share induction does not relate the two. So
  `shr_blocked_owned_b`/`rshr_blocked_owned_b` (ltype.v) now hold a guard of *some* frozen bytes
  of the value (`bytes_grd`/`vbytes_grd` at one later, instead of `bytes_grd_at … fbs`), and,
  for the frozen bytes `fbs` of the byte state, their length (sized) and the observation
  `⟨π, pbrel (vπ x π) fbs⟩` instead of the pure `∀ π, pbrel (vπ x π) fbs` (the compound node keeps
  only the observation). No consumer needed more: reads and further shares use the guard, the
  unblocks the inheritance, `shr_blocked_owned_b_obs` the observation and `leaf_bown_pin` the
  length. `bytes_grd_at`/`vbytes_grd_at` and their lemmas are deleted. No typing rule
  changed.
- **The rules (D10 (a), flag 7).** Conversions of the hole (`type_change_vplace_ctx_instr`, a
  ghost `Seq Skip Skip`) at `pctx_uend K = None` (below no unique borrow; `Owned` mode, also
  below boxes): `type_shrblk_fold_struct_instr` / `type_shrblk_unfold_struct_instr`
  (`StructLty L (hmap OfTy tyl)` ⇄ `OfTy (struct_ty L tyl)`; the unfold needs
  `forallb syn_nozcell`, for `lty_shrin` of the struct), `type_shrblk_fold_array_instr` /
  `type_shrblk_unfold_array_instr` (`AsSliceLty n ty (SliceLty ty)` ⇄ `OfTy (array_ty n ty)`,
  `syn_nozcell` of the elements for the unfold). Byte lemmas at `▷^m` (`struct_ofty_frz_bown`,
  `struct_bown_ofty_frz`, `ofty_array_frz_bown`, `asslice_bown_ofty_array_frz`); well-formedness
  `lty_wfg_shrblk_ofty`, `lty_wfg_ofty_shrblk`.
- **Not done (D10).** The enum unfold at a known variant (`SumLty EL tyl i (OfTy _)` ⇄ the leaf at
  `pinj i z`): its tree is `bt_mid` of the rest and the payload, which is a leaf of the bytes
  (`bt_mid_leaf`), but the byte lemma of the enum (`bytes_frz_sum`) gives the rest as erased
  bytes, and the converse (the frozen bytes of the enum from the rest and the payload) is not
  there; and the conversion needs the variant as a precondition (`type_change_vplace_ctx_instr`
  has none). Folds of boxes, unique borrows and nested places (a field of a shared-blocked
  struct unfolded) are not done (§4.2).
- **D11 (b), as a view of the reference (deviation).** The new reference is viewed as
  `ShrLty lt' α` by `tctx_shr_to_view` (place_shrblk_conv.v):
  `p ◁ᵥ &shr{α} (lty_fold lt') ⊢ p ◁ₗ ShrLty lt' α` with the precondition `lty_vin lt' x.2`
  (the referent of the variants and slice facts of `lt'`), composed of `tctx_ty_to_vplace`,
  `tctx_vplace_unfold_shr` and `tctx_vplace_shr_change_gen`. It applies to the reference made by
  `type_share_place_instr` (at the value of the place), so `type_share_proj_instr` and the share
  rules keep their statements. The fact `lty_vin lt y` is *not* stored in the compound wrapper:
  the wrapper is parameterized by the interpretation of its contents and not by `lt`, and adding
  it changes the shape of `shrblk_bown` in every proof that builds or opens it (the share
  induction, the closers, the unblock, the views), with a full rebuild for each step. The
  variants are known to the caller from the case analysis that made the `SumLty` (its branch
  hypothesis), and the split points from the split rules (their preconditions), so the
  precondition is dischargeable where the structured view is wanted. Storing the fact (to derive
  it from the place, as §4.1 proposes) remains possible later: a pure conjunct
  `⌜lty_vin lt' (prfn_wit r)⌝` in the `ShrBlocked` case of the three interpretations.
- **Examples** (examples/shrblk_conv.v): `shrblk_struct_fold` / `shrblk_struct_unfold`
  (`x: Box<(i32, i32)>` shared as a whole, folded into the shared-blocked leaf and unfolded
  again), `shrblk_array_fold` / `shrblk_array_unfold` (`x: Box<[i32; 2]>`),
  `read_payload_shr_view` (`r: &Option<i32>` at `Some` viewed as `ShrLty (SumLty …) β`, the
  payload read by `type_read_place_instr` at `PShr β (PSum … PHole)`, without a case analysis).
- **Build.** Clean full build at `-j8`: 38:01 wall time (5712 s user), no errors, no `Admitted`;
  the interface report regenerated with the axiom checks (117 checks, 5 of them the new
  examples: only the accepted axioms).

## 9. The remaining gaps (branch `shrblocked-gaps`)

### 9.1 Removing the index borrow from the persistent predicate of `&uniq`

Checked against `memory-model` at `c004569`, by reading the sources. The proposal: drop
`uniq_body_pers_component` (the persistent index borrow `uniq_persγ` of the body) from
`ty_gho_pers (&uniq{κ} ty)`, keeping only `ty_vvalid` and `S d' ≤ d ∧ g' ≤ g`; the index borrow
stays in `ty_gho_own` (in `uniq_body`, where it already is). Then a compound share would not
have to produce an index borrow of a `uniq_gbody` for the shared value. `ty_shr_guard_proph`
of `&uniq` does not read its persistent premise (uniq_bor.v, the premise is `_`).

| consumer of `ty_gho_pers (&uniq{κ} ty)` | needs the index borrow? |
|---|---|
| `ty_shr_guard_proph`, `ty_shr_lft_mono`, `ty_shr_depth_mono`, depth monotonicity | no |
| `ty_gho_pers_of_res`, the resolved disjunct of `ty_gho_res`, `ty_share_res` on it | no: the resolved share uses the resolution observation, not the token |
| non-expansiveness, `TypeContractive`, `Sync` | no (fewer obligations) |
| `uniq_ty_subtype` (subtype.v:209; :191 takes it from the owned body) | no |
| `view_uniq` (place_res_view.v:1518, place_res_ops.v:175), `shr_blocked_uniq`, `res_upers` (ltype.v), place_share.v:669, place_res_rslv.v:244 | they keep the leaf component taken from an *owned* body (`uniq_body_pers_component_impl`); place_res_view.v:1495 takes it with `ty_gho_pers_impl` from a borrowed ownership and would take it with `uniq_body_pers_component_impl` instead |
| place_puniq.v, place_opened.v, slice_uniq.v, ltype.v (`uniq_persγ_retarget` at the unfold/fold/rebody sites), gsp/protocol files | these use the index borrow of an owned `uniq_body`, not the persistent predicate |
| **`ty_share` of `&uniq` (`uniq_ty_share_body`)** | **yes, before its first step** |

**Why `ty_share` fails.** `ty_share` gets `ty_gho_pers x` and a *borrow* `&{κ0} (ty_gho_own x)`.
Its proof shares the token of the borrow with `proph_bor_tok_share_gen`, which unnests the
borrowed `idx_bor_tok idx` with the index borrow (`llftl_idx_bor_unnest`), and only then can it
open the borrowed lazy payload, whose later is stripped by the first step; the remaining `d'`
steps are those of `ty_share` of the referent (which needs the persistent predicate of the
referent, obtained by running the payload). So the index borrow is needed before the first
step, and the budget is exactly `S d' ≤ d` (`ty_gho_own`). Without it in `ty_gho_pers`, the
index borrow must come out of the borrowed ownership: a borrow's contents come out under a
later (`llftl_bor_acc_guarded`, `llftl_bor_guarded_extract`), and an index borrow is not
timeless (a slice holds the agreement of `Next P`), so this costs a step before the share of
the token can start. With `d = S d'` the proof is one step short. Moving the component into
`ty_gho_own` does not help: it is there already, and `ty_share` only has a borrow of it.

**Result: the removal does not work.** The only consumer that needs the component is the
sharing law of `&uniq` itself. Options:

- (A) the weaker persistent predicate (leaf or compound index borrow) of the next section
  (needs approval);
- (B) one more step in the depth budget of `&uniq`: `S (S d') ≤ d` in `ty_gho_own` (and
  `ty_gho_res`), so that `ty_share` can first extract the index borrow; then the component can
  leave `ty_gho_pers`. Every creation of a `&uniq` value (borrow, reborrow, the folds of
  `UniqLty`, the transformations of uniq_util.v) must give one more depth; not estimated, and
  it may surface in the depth arithmetic of typing rules;
- (C) a lifetime-logic lemma that unnests with an index borrow under a later
  (`▷ &{κ,i} P -∗ &{κ'} (idx_bor_tok i) ={E}=∗ &{κ ⊓ κ'} P`): a change of `lifetime_full.v`,
  whose soundness was not checked;
- (D) keep case (2) excluded (D8 (a)).

Case (1) with a compound referent (`ResUniqLty lt' κ`, `lty_ruleaf lt' = Some false`) has the
same obstacle: its token is not needed (the resolution observation replaces it), but the
persistent predicate of the shared value still needs an index borrow of a `uniq_gbody`, which a
compound body does not have. Both cases of gap 1 are stopped here.

### 9.2 Option (A), checked but not implemented: a weaker persistent predicate of `&uniq`

Checked against `memory-model` at `c004569`, by reading the sources, before any change.

**The proposal.** `ty_gho_pers (&uniq{κ} ty) (l, x0, ξi, d', g', idx)` keeps `ty_vvalid` and
`S d' ≤ d ∧ g' ≤ g`, and its third part becomes `uniq_wpers`: the persistent component of
*some* body at `idx`, either that of a leaf body (`uniq_body_pers_component`, the index borrow
of a `uniq_gbody`) or that of a compound body (`∃ κp γf node, κ ⊑ κp ∗ proph_idx_bor_gen κ
(uniq_prvar x0 ξi) idx (cpd_gbody κp γf ty (syn_pmeta x0) node tid l)`, which `cpd_own`
holds). This is what the share of a place containing `UniqLty lt' κ` with a compound referent
can state for the shared value, which has the index of the compound body.

**The consumers of `ty_gho_pers` of `&uniq`, one by one.**

| consumer | uses | with `uniq_wpers` |
|---|---|---|
| `ty_share` (`uniq_ty_share_body`, uniq_bor.v) | the index borrow, to unnest the borrowed token (`proph_bor_tok_share_gen`, through `llftl_idx_bor_unnest`) and to rewrite the borrowed body (`uniq_gbody_triv_iff`) | **not as proposed in §8.5**: see below |
| `ty_share_res`, `ty_gho_pers_of_res` (uniq_bor.v) | the resolved disjunct of `ty_gho_res` keeps the component; the unresolved one goes through `uniq_ty_share_body` | the resolved disjunct keeps `uniq_wpers`; otherwise as `ty_share` |
| `ty_shr_guard_proph`, `ty_shr_lft_mono`, `ty_shr_depth_mono`, depth monotonicity | nothing (the persistent predicate of the borrow is not read) | unchanged |
| non-expansiveness, `TypeContractive`, `Sync` (uniq_bor.v) | `uniq_pers_component_{ne,contractive,proper}` | the same lemmas for the compound component: `cpd_gbody` depends on `ty` only through `uniq_gbody`/`leaf_contents` and `@[ty_lft ty]`, inside the index borrow (contractive); for `Sync`, the node is re-parameterized at the other thread id |
| `uniq_ty_subtype` (subtype.v) | `incl_uniq_body_pers_component` | the same for `cpd_gbody` (an `eqtype` gives the ownership and lifetime equivalences that `uniq_gbody_iff` uses; the node does not depend on `ty`) |
| the view of a leaf referent below a resolved borrow (place_res_view.v:1518), `view_uniq` and its users (place_res_ops.v:175) | the leaf component, extracted from the borrowed ownership with `ty_gho_pers_impl` | extracted with `uniq_body_pers_component_impl` instead (the ownership has the leaf body); `view_uniq` keeps the leaf component |
| `shr_blocked_uniq`, `res_upers` (ltype.v) | the leaf component, from the body (`uniq_body_share_tok`, `uniq_res_leaf`) | unchanged (leaf referents) |
| every other type (boxes, structs, `&shr`, …) | passes the persistent predicate of its parts through | unchanged |

**`ty_share` does not go through as §8.5 proposed it.** §8.5 suggested opening the borrowed
ownership to get the index borrow of the `uniq_gbody`. The contents of a borrow come out under
a later, and an index borrow is not timeless, so this costs one step before the share of the
token can start. The proof of `uniq_ty_share_body` already uses all of its `S d' ≤ d` steps
(one for the lazy payload, `d'` for the share of the referent), so the budget is short by one
step whenever `d = S d'`.

**What works instead: unnest with the compound index borrow.** `llftl_idx_bor_unnest` accepts
*any* index borrow at `idx`, so the token can be unnested with the compound one; the borrowed
body is then `.PC[ξ] ∗ cpd_gbody …`, and the share needs, at the state `lstate_triv x0` that
the owner of the leaf ownership holds (`uniq_tokγ`),

    ghost_var γ ½ (lstate_triv x0) ∗ cpd_gbody κp γf ty pm node tid l c wπ
      ⊣⊢ ghost_var γ ½ (lstate_triv x0) ∗ cpd_tok γf ∗ uniq_gbody κp ty pm tid l c wπ,

after which the proof of `uniq_ty_share_body` applies (with `cpd_tok γf` carried in the
frame). The right disjunct of `cpd_gbody` is exactly this. The left one, `cpd_body` at the
state `lstate_triv x0` (`PatLeaf`, `inl (PlaceIn x0)`), is **not** contradictory today:
`cpd_body` admits any state. It holds the leaf view only inside a conjunction with the lazy
node (`cpd_contents`), so it cannot be rewritten into the form that the share of the token
needs either. Hence one more definitional change, internal:

- `cpd_body` requires its state to be a compound one: `⌜lst_cpd p r⌝` with
  `lst_cpd p r := p ≠ PatLeaf ∨ prfn_inr r`. Every compound place satisfies it at its own
  pattern and refinement (`lty_is_cpd lt → lst_cpd (lty_pat lt) (lty_rfn lt x ζm q)`: the slice
  place of folded elements has `PatLeaf` and a structured refinement, every other compound node
  has a node pattern). The rebody lemmas (`cpd_rebody`, `cpd_rebody_gen`) take it for the new
  state; their callers close at the pattern and refinement of a compound place.

With it, the left disjunct is contradictory at the leaf state (`lstate_t_inj`), and
`uniq_ty_share_body` takes the index borrow of any body `P` with
`▷ □ ∀ wπ, (ghost_var γ ½ (lstate_triv x0) ∗ P c wπ) ↔ (ghost_var γ ½ (lstate_triv x0) ∗ R ∗
uniq_gbody … c wπ)` (`R = True` for the leaf, `cpd_tok γf` for the compound body).

**Interface.** No statement of `interface.md` gets a stronger premise: `ty_gho_pers` of `&uniq`
is a definition (weaker), `cpd_body`, `cpd_rebody{,_gen}` and the share lemmas are internal.
**Result: (A) is provable, with the `lst_cpd` restriction of compound bodies.**

### 9.3 Case (2): how the shared referent would be reached (with (A) or (B))

The sharing predicate of `&uniq{κ} (lty_fold lt')` needs the shared view of the referent at
`α ⊓ κ` and a guard of the token of the borrow.

- **The referent.** A compound referent is in the body of the borrow (`cpd_own`). §7.6
  proposed lending the whole body at `α` and sharing its node *inside that borrow*: a second,
  borrowed version of the share induction (`shrin_share` works on an owned node), whose
  shared-blocked parts give their views only after a step. Instead, the case covered here is
  the referent shared whole first (D3 (a)): `UniqLty (ShrBlocked lt'' β) κ` with a compound
  `lt''`, whose body's node (`shrblk_bnode`) holds the persistent shared view of the referent at
  `β`. The share opens the body (a guard of `κ` from `α ⊑ κ`, one credit), copies that view
  out and closes it unchanged. A compound referent not shared yet is shared whole first (at
  `α`, `type_share_place_instr` on `*p.f`), or folded back to a leaf if nothing in it is
  shared. This keeps the inheritance of the enclosing node exact: the body's state is not
  changed by the share of the enclosing place.
- **The token (the fallback of §7.7).** The referent has no unique borrow, `Blocked` or
  `RsvBlocked` place inside, so its refinement is not prophetic (`prfn_rsv r []`). The observer
  is unreserved (`proph_idx_bor_gen_unreserve`, with the guard of `κ`), the token of the borrow
  with the owner's half of the state and `cpd_tok` is lent to `α`, and the guard of `1:[ξ]` is
  taken as in `proph_bor_tok_share_gen`, with `cpd_gbody_pin`. At `[†α]` the inheritance gives
  back the unreserved observer, so `cpd_own_t` admits it: its token is
  `proph_bor_tok_rsv … ζl ∨ ⌜ζl = []⌝ ∗ proph_bor_tok …`; the accesses that open a compound
  body (they have a guard of `κ`) reserve it again at `[]` first (`proph_idx_bor_gen_reserve`).
- **The persistent predicate** is `uniq_wpers` at the compound index borrow (§9.1).

### 9.4 Relational shares and reads through a shared-blocked place (S3, S1)

- **The relational share of a subplace.** `type_share_proj_ushrblk_instr` (place_proj_rules.v):
  a subplace at the projections `pjs` (on the folded type) of a shared-blocked compound place
  `ShrBlocked lt β` below no shared reference and no resolved unique borrow is shared at
  `α ⊑ β` from the shared view of the node, at the projection of the shared value that the node
  keeps (`∀ y, prfn_sval (lty_rfn lt …) y → …`); the place does not change. It is the share
  analogue of `type_read_proj_ushrblk_instr`, through `type_share_ctx_u_instr` and
  `type_share_vplace_noshr_shrblk_ucpd`. No `lty_bfree` and no `lty_shrin`: `lt` may contain
  unfolded boxes and unions and nested unique borrows.
- **The relational share again of a whole shared place, and whole reads.** These are the
  instances `pjs = []` (`proj_ctx [] T PHole T`) of the two rules; no separate rule.
- **Places with unique borrows (S1).** The same two rules cover a shared place containing
  `&uniq` (shared before by `type_share_place_ucomp_instr`): neither rule reads the contents of
  the node, only its shared view.
- **Exact corollaries** (`type_read_proj_ushrblk_exact_instr`, `type_share_proj_ushrblk_exact_instr`):
  when the shared values agree with the value along the projection (`lty_sagree`), the value
  read and the reference are at the projection of the value of the place (exact-bytes.md §9.6).
- **Examples** (examples/shrblk_relational.v): `reshare_whole_uniq_field` (`x: Box<S>`,
  `S { m: &mut i32, n: i32 }` with `x.m` unfolded, shared as a whole at `α` and again at
  `γ ⊑ α`), `read_shared_uniq_field` (`(*x).n` read through it; the value is the field of the
  spec value), `share_shared_box_field` (`&(**x).0` through `*x: Box<(i32, i32)>` unfolded and
  shared as a whole; the reference is at the field of the pointee of the spec value).

### 9.5 Fold and unfold under `ShrBlocked` below unique borrows (D10 (c))

- **Inside the body of a unique borrow: already covered.** The conversions of §8.9
  (`type_shrblk_{fold,unfold}_{struct,array}_instr`) require `pctx_uend K = None`. That is not
  "below no unique borrow" (§8.9 says so, imprecisely): `pctx_uend K` is `Some κ` only when the
  hole is the *whole referent* of a unique borrow (pctx_acc.v, `PUniq κ PHole`). Strictly inside
  a body the hole is in `Owned` mode (`pctx_kind_owned`), the conversion is the same
  `Owned`-mode one, and `type_change_vplace_ctx_instr` opens and closes the enclosing borrows
  with their accessors (`κ` alive), so the body is changed by a rebody, not by a lazy step.
  Example: `shrblk_struct_fold_below_uniq` (examples/shrblk_conv.v, the field `(*x).0` of
  `x: &mut ((i32, i32), u8)`).
- **At the whole referent of a unique borrow: not done, not provable as a lazy step.** There the
  shared-blocked compound referent is the state `PatShrBlocked α p` of a compound body
  (`cpd_own`, D3 (a)), and its leaf form is `shr_blocked_uniq`: the body lent to `α` as a *leaf*
  body (`uniq_body_share_tok`), whose inheritance gives back `uniq_body`. The fold would have to
  turn the compound body into a leaf body when `α` ends, and the unfold the converse; both change
  the predicate of the index borrow at `κ` (a rebody), which needs `κ` alive, and the inheritance
  of `α` cannot assume it (flag 7). An accessor-based rule could do the rebody at the time of
  the conversion only for the borrow, not for the share already made at `α`; skipped.

### 9.6 The compound unblock through box nodes (S3)

`lty_cunblk` has a box case, `cunblk_own n lt lt'` (from `lty_cunblk α lt lt'` for the pointee):
the unblock of the box node unblocks its pointee at `Owned (m+1)` at a fat position
(`cunblk_vown_gen`); `cunblk_nrc_S_gen` is stated for any mode counter `k` of the receipts given
back (`lty_nrc lt 1 k`), which a box increases. Example `unblock_box_field`
(examples/shrblk_relational.v). Not done: union nodes (`UnionFieldLty`: the unblock of the
rest), and views (`lty_vcleaf`) of compound places with boxes and unions (the views below a
resolved unique borrow, `view_own`, would need a view of a shared-blocked box node).
`lty_cunblk`, `unblock_tctx_oplace_comp` and `unblock_tctx_vplace_comp_deep` are kept: one
access unblocks several nodes, which repeated `unblock_tctx_vplace_shr_deep` cannot do at an
owned root (`PctxOwnedPath`, no value root).

### 9.7 Design check: `ty_shr_guard_proph` without the persistent predicate

Checked against `shrblocked-gaps` at `a430368`, by reading the sources. The proposal: drop the
premise `ty_gho_pers x d g tid` of `ty_shr_guard_proph`; a type whose guard of its prophecy
tokens needs more than its sharing predicate keeps it in its sharing predicate. Then the
shared views (`shr_view`, the compound wrappers, the views below resolved borrows) and the
ownership of `&shr` need no persistent predicate of the shared value, so the share of a place
containing `&uniq{κ} (lty_fold lt')` with a compound referent needs only `ty_shr (&uniq …)`,
which has no index borrow.

**The proofs of the law.** Every `ty_shr_guard_proph` obligation, by type:

| types | uses of the persistent premise | without it |
|---|---|---|
| no prophecy variables (`solve_guard_proph_nil`, `solve_default_shr`: ints, bool, unit, uninit, base types, atomic and local invariants, spawn, gsp types, plain and ghost types, `pcell` ids, function pointers) | none | unchanged |
| constructors (struct, union, sum, slice, array, own, `pcell` points-to, `mod_ty`, `tracked`, `fix_ty`, `uniq_drop`, `reserved_uniq`, `&uniq`) | they pass the persistent predicates of their parts (taken from their own persistent premise, or from their sharing predicate for `&uniq` and `reserved_uniq`) to the law of the parts; the sharing predicates of the parts come from their own sharing predicate | the law of the parts needs only their sharing predicates, which they have: unchanged otherwise; `&uniq` no longer needs `▷ ▷ ty_gho_pers` of its referent in its sharing predicate |
| simple types (`ty_of_st`), whose law (`st_guard_proph`) takes the ownership `st_gho` itself (their persistent predicate) | only `&shr` (shr_bor.v): it reads the sharing predicate of its referent from its ownership, outright | `ty_of_st`'s sharing predicate becomes `default_shr st_gho ∗ ▷ st_gho` (one later), and `st_guard_proph` takes `▷ st_gho`: `&shr`'s proof strips that later inside its budget (`d ≥ 1` for a `&shr` value); the other simple types ignore the premise |

**Laws and classes of the sharing predicate of simple types with `▷ st_gho`.** Lifetime
monotonicity: `st_gho` does not depend on `κ`. Depth monotonicity: `st_gho_depth_mono`.
`ty_share`/`ty_share_res`: they receive the persistent predicate (`st_gho`), or the resolved
ownership, which gives it. `Copy` (`copy_shr`): from the `default_shr` part. `Sync`: `st_gho`
is thread-independent where `Sync` is proved (`shr_ty` of a `Sync` referent). Contractiveness
(`TypeContractive`, type.v:1612: the sharing predicate may use the sharing predicate of the
argument `n`-later-close and its ownership and persistent predicate `(n-1)`-later-close): the
only simple-type constructor with an argument in its ownership is `&shr`, whose `st_gho` has the
sharing predicate of its referent (unguarded) and `▷^(g+1)` of its persistent predicate; under
the one later both are close enough. Non-expansiveness: unchanged.

**The consumers of the persistent predicate of a shared value.** Besides the law:

- the ownership of `&shr{κ} ty` (`▷^(g+1) ty_gho_pers` of the referent, shr_bor.v): only
  read by the law of `&shr`; dropped. Its creators (the share rules, `shr_bor_own_intro`, the
  reads of `&&T`, the views) give less; its consumers (`place_pshr.v`, `tctx_shr_to_view`, the
  reads through shared places) only rebuild `&shr` ownership, which no longer needs it;
- `shr_view` (`vbytes_shr ∗ ty_shr ∗ ty_gho_pers`) and the stored views (`shr_blocked_owned`,
  `shrblk_bown`, `node_sview`/`node_szview`, `view_leaf`, `view_uniq`, `res_upers`,
  `shr_blocked_uniq`): their persistent parts are read only to build `&shr` ownership or for the
  law (the resolution of views, `proph_eqz_obs_by_share{,_b}` and its callers); dropped;
- `Copy` reads (`copy_shr`) produce the ownership; the persistent predicate of a copied value
  comes from its ownership (`ty_gho_pers_impl`);
- subtyping of `&shr` (`shr_ty_type_incl`): fewer obligations.

**Kept.** `ty_share` keeps its persistent premise (the share of `&uniq` uses the index borrow
of its body, §9.1), and `ty_gho_pers` itself stays (unsizing, `ty_share`, resolution of owned
values).

**Interface.** `interface.md` does not state the laws of `type`; `shr_view` is listed by its
signature only (unchanged); no typing rule has `ty_gho_pers` in a premise. No statement gets a
stronger premise. The obligation of the law for a user-defined type is stronger (it has one
hypothesis less); this is the intended change.

**Result: positive.** Plan: (1) the law and the types (type.v, shr_bor.v, uniq_bor.v and the
constructors), the consumers of the law; (2) the persistent parts of the shared views and of
`&shr` ownership dropped; (3) cases (1) and (2) of gap 1 on top (§9.3 for the token).

**Implementation (stages 1 and 2).**

- *Stage 1 (the law).* `ty_shr_guard_proph`, `guard_proph_stmt` and `default_shr_guard_proph`
  take the sharing predicate only. Simple types: `ty_shr (ty_of_st st) := default_shr st_gho ∗ ▷
  st_gho`, and `st_guard_proph` takes `▷ st_gho` (`copy_shr_st`, `sync_st` replace the default-share
  lemmas for simple types). At depth 0 the guard needs a false sharing predicate *outside* any
  later: the sharing predicates of boxes and droppable borrows are `⌜…⌝ ∗ [S d' := d] ▷ (…)`
  (before, `▷ [S d' := d] …`); `base` has a false sharing predicate; the law of `&shr` uses the
  guard of its (false) ownership at depth 0.
- *Stage 2 (the consumers).* Dropped: `▷^(g+1) ty_gho_pers` from the ownership of `&shr`;
  `▷ ▷ ty_gho_pers` from the sharing predicate of `&uniq` (and from `uniq_ty_share_body`); the
  persistent predicate of the referent from the resolved disjunct of `ty_gho_res (&uniq …)`;
  and the persistent predicate from `shr_view`, `fields_shr_view`, `rsv_view`, `rsv_lview`,
  `shr_blocked_owned_b`, `rshr_blocked_owned_b`, `shr_blocked_uniq` (it keeps the persistent
  component of the body), `res_upers` (likewise), `view_leaf`; lemma statements that lose a
  premise: `shr_bor_own_intro`, `shr_bor_own_vintro`, `slice_view_intro`, `shr_view_pgrd`,
  `ghost_shr_intro`. Two consumers read the persistent predicate of a referent of `&shr`
  (the cell ids of a `PCell` in `pcell_lend_open` and in the slice unsizing of
  `pcell_slice.v`); they take it from the sharing predicate of the referent, a simple type
  (`▷ st_gho`). Lemmas that produce a persistent predicate besides a share
  (`resolve_uniq_body`, `uniq_body_share_tok`, `rofty_owned_share`) keep it in their results.
- *Build.* Clean full build at `-j8`: 28:36 wall time, no errors.

### 9.8 Case (2) implemented: a shared-blocked compound referent of `&uniq` in a shared place

On top of §9.7 (shared values carry no persistent predicate), case (2) of gap 1 is done for a
referent shared whole first (§9.3): `UniqLty (ShrBlocked lt' β) κ` inside a place shared whole
at `α ⊑ β` (relational, `type_share_place_ucomp_instr`).

- **Shareable places (lty_wf.v).** `lty_shrinb u (UniqLty lt _)` admits, besides a leaf
  referent (`lty_uleaf`), a shared-blocked compound referent (`lty_ucpd`): `lty_ofty lt' = false`,
  sized, `lty_is_cpd lt'`, `lty_uok UIn lt'`, and `lty_shrinb false lt'` (exactly shareable: no
  unique borrow, box or union inside). **Deviation from §9.3:** boxes and unions inside the
  referent are excluded too, so that the refinement is not prophetic by a simple induction
  (`lty_rfn_shrin_rsv`: `prfn_rsv (lty_rfn lt x ζm q) ζl` for any `ζl`). *(Later: boxes are
  admitted since exact-bytes.md §9.1/§9.2, see §9.4 there; unions are still excluded.)*
  `lty_sok`/`lty_cfacts`/`lty_scnt` need no change (`α ⊑ β`, one credit).
- **The token of the owner of a compound body (ltype.v).** `cpd_rtok ξ x idx ζl :=
  proph_bor_tok_rsv ξ x idx ζl ∨ ⌜ζl = []⌝ ∗ proph_bor_tok ξ x idx` in `cpd_own_t`/`cpd_own`.
  `cpd_rtok_rsv` reserves it again at `[]` (with a guard of `κ`), `cpd_rtok_unreserve` gives
  the unreserved token; the accesses that open a compound body use one of them (`cpd_rebody`,
  `cpd_rebody_gen`, the resolutions in place_resolve.v and place_res_rslv.v, the unfold/fold
  sites of ltype.v, place_opened.v, place_puniq.v). `cpd_rtok_unnest` (place_res_view.v)
  replaces `proph_bor_tok_rsv_unnest` (deleted) for the borrowed owner of the views.
- **The share (place_share_comp.v).** `uniq_cpd_share`, a case of `shrin_share` (whose
  statement and `fields_shrin_share` now take `proph_ctx` and `uniq_ctx`): the pointer cell is
  lent to `α`; the observer is unreserved; the body is opened with its index-borrow token
  (`llftl_bor_idx_acc_guarded`, half of the guard of `α`, the node's credit), its lazy node run
  to copy out the shared view of the referent kept by `shrblk_bown` (at `β`), and closed with
  the same state (`cpd_contents_eager_fat`, then `cpd_contents_agree` back to the tree of the
  state); the token with the owner's half of the state and `cpd_tok` is lent to `α`, and
  `proph_bor_tok_share_gen` with `cpd_gbody_pin` gives the guard `@[α ⊓ κ] &&{↑NllftG; 1}&&>
  1:[ξ]`. The sharing predicate of `&uniq{κ} (lty_fold lt')` is built at the shared value
  `(l', y0, ξi, d', g', idx)` from the view of the referent at `α ⊓ κ ⊑ β`
  (`uniq_prvar_irrel` for the variable). The inheritance gives back the cell and the owner with
  the unreserved token (`ζl = []`).
- **Example.** `share_whole_uniq_cpd_field` (examples/compound_share.v): `x: Box<S2>`,
  `S2 { m: &mut (i32, i32), x: i32 }`, `*x.m` unfolded and shared as a whole at `β`, `&*x`
  shared as a whole at `α ⊑ β`.
- *Build.* Clean full build at `-j8`: 39:28 wall time, no errors, no `Admitted`.
- Case (1) with a compound referent (`ResUniqLty`) is not done.

### 9.9 Case (1) implemented: a resolved `&uniq` with a compound referent in a shared place

- **What the node keeps** (`res_upers`, ltype.v). For a compound referent (`lty_ruleaf lt' =
  Some false`) the node of a resolved unique borrow keeps the observation of the resolution at
  the denotation of the refinement of the referent, `⌜prfn_bfree r'⌝ → ⟨π, (π (uniq_prvar
  (prfn_wit r') ξi)).1 = prfn_den r' π⟩` (instead of `True`). The compound resolution
  (`uniq_nval_res_cpd`, place_res_rslv.v) gives it from its observation at the byte tree of the
  body (`prfn_den_bt_bfree`).
- **The unblock below a resolved borrow** (`unblock_tctx_oplace_res`, unchanged statement): a
  blocked leaf of the referent becomes an unblocked leaf at its final value; the observation
  is carried over with the equality of the final value and the prophecy of the leaf
  (`Obs1b`) and `pctx_rfn_den_change` (place_res_ops.v: the denotation of the refinement of a
  place context, and the absence of unfolded boxes and unions, depend only on those of its
  hole).
- **Shareable referents** (`lty_shrinb u (ResUniqLty lt' _)`, lty_wf.v): besides the leaf
  referents, `lty_is_cpd lt' ∧ lty_vcl lt' ∧ lty_shrinb false lt'`, where `lty_vcl` (lty_wf.v)
  is: unblocked leaves, structs without a tail of such places, and shared-blocked such places.
  `lty_vcl_rfn`: such a place is refined at its value (`prfn_sval (lty_rfn lt x …) x`, no
  structured unique borrow, box or union), so the denotation is the value
  (`prfn_sval_nu_den`, bytes_layout.v) and the observation is that of `ty_shr (&uniq …)`.
- **Lifetimes** (`lty_sok`/`lty_cfacts` of `ResUniqLty lt' κ`, place_share.v): for a compound
  referent, also `α ⊑ lty_rlft lt'` (the view of the referent is at the lifetimes of its
  shared-blocked parts); for a leaf referent the extra conjunct is `True`.
- **The share** (`res_bnode_cpd_share`, place_share_comp.v, a case of `shrin_share`): the
  pointer cell is lent to `α`; the view of the referent gives its shared view at its value
  (`vcleaf_view_gen`, through `lty_vcl_vcleaf`) at `κ ⊓ lty_rlft lt' ⊒ α ⊓ κ`; with the
  observation, this is `ty_shr (&uniq{κ} (lty_fold lt'))` at `(l', x0, ξi, d', g', idx)` (any
  index, the depths of the view). The inheritance gives back the cell; the rest of the node is
  kept.
- **Deviations.** The compound referents are restricted to `lty_vcl` (no enums, slice places,
  boxes, unions, shared references or nested borrows inside the referent): these are the ones
  whose views give a shared view at the value (`lty_vcleaf`) and whose refinement is the value.
  `lty_sok`/`lty_cfacts` of a resolved borrow get a conjunct that is `True` for the leaf
  referents covered before.
- **Example** (examples/compound_share.v): `share_whole_resuniq_cpd_field`
  (`{ m: &mut (i32, i32), x: i32 }` in a box, `*m` unfolded with its second field shared at
  `β`, `m` resolved, shared as a whole at `α ⊑ β`).
- **Build.** Clean full build at `-j8` (after `make clean`): 37:48 wall time, no errors, no
  `Admitted`.

### 9.10 Not done in this round, and why

- **S4 (fat positions).** (The first two items are done on branch `shrblocked-fat`, §10.1 and
  §10.2.)
  - Structs with an unsized tail shared as a whole: the share induction needs the combination
    of the guards of a tail struct (a `vbytes`-level `bytes_grd_struct_r`, the tail at the
    metadata of the whole) and the node facts need a tail-struct case of the metadata
    observation (`shrblk_facts`); not started.
  - Slice places at other fat positions (the tail of a struct, the pointee of a nested box):
    the share needs the alignment of the slice, which is in the enclosing node and which the
    accessors do not expose; gaps D3 (a) (the alignment in the slice nodes) is a change of the
    slice nodes and of every rule that builds one. Not started.
  - Boxes with unsized pointees in shared places: the box case of `shrin_share` is written for a
    sized pointee (`syn_vbsize_sized`, the thin pointer cell, `node_view_sized`); an unsized
    pointee needs the fat pointer cell, the alignment from `oroot_ok` and the slice case of the
    pointee's view. Not started.
  - Relational fat shares and `lty_cunblk` at fat positions: they come after the two items above.
- **S5.**
  - The enum unfold under `ShrBlocked` at a known variant: it needs the converse of
    `bytes_frz_sum` (the frozen bytes of an enum from its rest and its payload) and a conversion
    rule with a precondition on the value (`type_change_vplace_ctx_instr` has none). Not started.
  - Storing `lty_vin` in the wrapper (to derive `tctx_shr_to_view`'s precondition from the
    place): a pure conjunct in the `ShrBlocked` case of the three interpretations, touching every
    proof that builds or opens `shrblk_bown`; not started (the precondition is dischargeable by
    the caller, §8.9).
  - Box and `&uniq` folds under `ShrBlocked`: lazy view shifts with receipts, which would have to
    run inside the inheritance; a box fold changes the spec value (`∀ fb`, box-bytes.md), so the
    wrapper's refinement would change at the fold. **Decision needed** if wanted: (a) a
    relational conversion rule (`∀ y'`, as the fresh rules), (b) leave it out.
  - Conversions below unique borrows (D10 (c)): covered strictly inside a body (§9.5); at the
    whole referent of a unique borrow not provable as a lazy step (§9.5).
- **S3.** Views (`lty_vcleaf`) of compound places with boxes and unions, and `lty_cunblk` through
  union nodes (§9.6).
- **Gap 1.** Compound referents of a live `&uniq` that are not shared whole first (§9.8), and
  compound referents of a resolved `&uniq` beyond `lty_vcl` (§9.9).

## 10. Fat positions, continued (branch `shrblocked-fat`)

### 10.1 Slice places at other fat positions

- **Approach (instead of gaps D3 (a)).** The slice nodes still hold no alignment. The accessors
  expose it instead, through the pointer facts they already return: `pctx_ptrs` and
  `pctx_vptrs` (pctx_acc.v) keep, at an owned-pointer step, `syn_sized 𝔄' ∨ thin_ptr_aligned l'
  (syn_align 𝔄')` of the pointee (from `oroot_ok`, `oroot_ok_falign`), and at a unique-borrow
  step whose referent is not the hole, the alignment of the referent (from `cpd_meta` of its
  body; `pctx_uacc_res` returns it). Along a tail path the alignment goes from the struct to
  its tail (`thin_ptr_aligned_tstruct_tail`, `pctx_fat_aligned`), so an unsized hole on a tail path
  below the last pointer step is aligned (`pctx_ptrs_ltail_aligned`,
  `pctx_vptrs_ltail_aligned`). The change is local to the accessors (pctx_acc.v and the two
  `ltail_valid` lemmas of place_puniq.v): the callers pass `pctx_ptrs`/`pctx_vptrs` through
  unchanged. No slice node and no rule that builds one changes.
- **The rule.** `pctx_falign K` is now `pctx_uend K ≠ None ∨ pctx_ltail K = true` (the whole
  referent of the innermost unique borrow, or any hole on a tail path below the last pointer
  step: the pointee of a box at any depth, the slice tail of a struct in a box or in the referent
  of a unique borrow). It was `pctx_uend K ≠ None ∨` (the whole pointee of the root box), which
  implies the new one: the premise of `type_share_place_fcomp_instr` is weaker, its statement is
  unchanged. `vroot_own_holeb_aligned` and `vroot_own_falign_aligned` are deleted.
- **Examples** (examples/compound_fat.v): `share_box_tail_slice` / `unblock_box_tail_slice`
  (`&b.data` for `b: Box<S>`, `struct S { len: usize, data: [i32] }`, the tail split as in §8.8),
  `share_box_box_slice` / `unblock_box_box_slice` (`&**b` for `b: Box<Box<[i32]>>`),
  `share_uniq_tail_slice` (`&x.data` for `x: &mut S`).

### 10.2 Structs with a slice tail shared as a whole

- **Scope.** A struct with an unsized tail whose last field is a slice place type
  (`GStructLty L true (lb h++ +[lt])`, `lty_sshape lt`, e.g. `Sp = GStructLty S_head true
  +[OfTy usize; SliceLty i32]` of examples/tstruct.v, or its tail split), at a fat position
  (`pctx_falign`, as §10.1), head fields and tail elements without zero-sized cells. A leaf tail
  (`OfTy (slice_ty ty)` at a fat position, `tstruct_fplace`) is not covered: the tail can be
  converted into the slice place of its elements first (`tctx_oplace_tstruct_tail_to_slice`,
  `type_uniq_tstruct_tail_to_slice_instr`).
- **Places.** `lty_shrinb (GStructLty L u lts)` is `(if u then ltys_tshrin lts else forallb
  syn_nozcell 𝔄l) ∧ fields` (`ltys_tshrin`: heads without zero-sized cells, the last field a
  slice place of elements without zero-sized cells); a sized shareable struct has no tail
  (`lty_shrin_struct_sized`, `ltys_tshrin_unsized`). The flag of the node of a shared-blocked
  compound place is `v && lty_ushapeb lt'` (`lty_ushapeb`: the slice place types, and the
  structs with an unsized tail whose last field is one), instead of `v && lty_sshapeb lt'`;
  its contents stay at the flag `false` (such a struct does not depend on the flag,
  `lty_ushapeb_fatb`). `lty_fatb`, `lty_uok`, `lty_bok`, `lty_wfg` of `ShrBlocked` follow
  (`lty_wfg_shrblk_intro_ufat`, `lty_wfg_ushape_child`).
- **Node facts.** `shrblk_facts b r tπ` also keeps `b = true → prfn_fmeta r` (the metadata of
  the refinement is that of its denotations): the metadata observation of a shared-blocked
  place at a fat position (`ltype_own_shrblk_mobs`) no longer needs the shape of the
  refinement (a slice node is structured, a struct node only at its root).
- **The share.** `tstruct_shrin_share` (not a case of `shrin_share`, whose statement is
  unchanged: it needs the validity of the metadata, which the rule has from the root or the
  body of the borrow): the head fields (`fields_shrin_share`) and the tail (`shrin_share`) in
  parallel, the padding lent to `α`; the shared view of the struct is built from those of the
  heads, the slice view of the tail (aligned by the padding, `thin_ptr_aligned_tstruct_tail`) and the
  guard of the padding (`shr_view_tstruct_r`, `vbytes_grd_tstruct_r`: the guard of the frozen
  bytes at the sized instance of the struct, `bytes_grd_struct_r`).
- **The rule.** `type_share_place_tcomp_instr` (new; `type_share_vplace_noshr_tcomp`), as
  `type_share_place_fcomp_instr`. The share again at fat positions
  (`type_share_vplace_noshr_shrblk_fcpd`) and the unblock (`unblock_tctx_vplace_shr_deep`)
  work for these places unchanged in statement.
- **Examples** (examples/compound_fat.v): `share_whole_box_tstruct` /
  `unblock_whole_box_tstruct` (`&*b` for `b: Box<S>`), `share_whole_uniq_tstruct` /
  `unblock_whole_uniq_tstruct` (`&*x` for `x: &mut S`).

### 10.3 Left

- Structs with an unsized tail whose tail is a leaf (`OfTy (slice_ty ty)` at a fat position),
  shared-blocked (`ShrBlocked _ β`, shared first), or again a struct with an unsized tail: the
  contents of a shared-blocked node are interpreted at the flag `false`, which is only right for
  contents that do not depend on the flag (`lty_ushapeb_fatb`); a leaf or a shared-blocked tail
  would need the contents at the flag of the node (a change of the three interpretations of
  `ShrBlocked` and of the proofs that open them), and a nested tail a recursive
  `vbytes_grd_tstruct_r`.
- Relational fat shares (`lty_ushrin` at a fat position, a `prfn_sval` rule as
  `type_share_place_ucomp_instr`) and `lty_cunblk` at fat positions (the compound unblock in
  `Owned` mode of a place with a slice or tail-struct `ShrBlocked` part): the fat rules are exact
  (`lty_shrok`), and `lty_cunblk` keeps sized parts; neither follows from §10.1–§10.2 without
  new cases (the relational share of a tail struct would need `prfn_sval` of the slice view at
  the tail).
- Held by the user: boxes with unsized pointees inside shared places; box and `&uniq` folds
  under `ShrBlocked`.
