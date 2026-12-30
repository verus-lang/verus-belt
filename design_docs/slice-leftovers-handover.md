# Slice leftovers (slice-leftovers): handover

Branch `slice-leftovers` (from `origin/main` 0a654e83). Implements the remaining items of
`design_docs/slice-followup-handover.md` ("Next") and of `design_docs/slice-unfold-handover.md`
("Follow-up", items 3–7), with bounded skips (`max_usize`) for per-element costs. Paths are
relative to `src/lambda_verus/typing/`.

## 1. Clean-up: one name `pctx_cfat` (done)

Two definitions had the name `pctx_cfat`: the flag of the hole of `vroot_bacc_cpd_fat`
(place_read.v: `if pctx_uend K is Some _ then true else pctx_vfat K`) and the tail-path predicate
of slice_unblock_own.v (printed, named by its manifest description). The one of place_read.v is
renamed `pctx_uvfat` (with `pctx_falign_uvfat`, `pctx_uvfat_falign` in place_share_comp.v); the
qualified uses `place_read.pctx_cfat` are gone. Internal (not printed). Clean `make -j16 vos &&
make -j16 vok`.

## 2. The zero-sized-element gap (done)

The per-element rules of slice-followup had the premise `0 < syn_bsize 𝔄`, because the length
bound came from the byte range of the slice (`max_usize_len`). Now it comes from the metadata of
the slice, a `usize`:
- place_ghost.v: `max_usize_slice_len : pm_valid (PMLen (length ys)) → length ys ≤ max_usize`
  replaces `max_usize_len`.
- place_puniq.v: `pctx_ptrs_uend_pm_valid` and `pctx_vbptrs_uend_pm_valid` moved here from
  place_raw.v; new `pctx_vbptrs_vrmeta_valid` (the metadata of the referent of the root pointer is
  valid: it is kept by `pctx_vbptrs` for a root box or unique borrow, thin otherwise) and
  `pctx_vbptrs_hole_pm_valid` (the metadata of the hole is valid when `is_Some (pctx_uend K) ∨
  pctx_ltail K = true`: the cell of the innermost unique borrow, or the root metadata along the
  tail path).
- place_slice_uniq.v: `vplace_conv_genmWIPX` gets the hypothesis `is_Some (pctx_uend K) ∨
  pctx_ltail K = true → pm_valid (syn_pmeta (pctx_get K x))`, proved in
  `vplace_ghost_change_genmWIPX` from the pointer cells of the access.
- The conversions use it (`Hpmv`); `share_absorb_case` takes the metadata fact. All the
  per-element rules have one of the two disjuncts as a premise already.
- **Printed changes (pure weakenings):** the premise `0 < syn_bsize 𝔄` is removed from
  `type_vplace_slice_share_absorb_gen_instr`, `type_vplace_slice_share_absorb_sumany_gen_instr`,
  `type_vplace_slice_uniq_unfold_instr`, `type_vplace_slice_uniq_unfold_own_instr`,
  `type_vplace_slice_uniq_absorb_instr`, `type_vplace_slice_uniq_share_absorb_instr`; the comment
  of `max_usize` changed. The examples lose their `M_bsize_pos` lemmas and the `syn_bsize`
  bullets.
- Clean `make -j16 vos && make -k -j16 vok`.

## Printed changes against `origin/main` (0a654e83) so far

| items | change | class |
|---|---|---|
| `type_vplace_slice_share_absorb_gen_instr`, `type_vplace_slice_share_absorb_sumany_gen_instr`, `type_vplace_slice_uniq_unfold_instr`, `type_vplace_slice_uniq_unfold_own_instr`, `type_vplace_slice_uniq_absorb_instr`, `type_vplace_slice_uniq_share_absorb_instr` | premise `0 < syn_bsize 𝔄` removed | pure weakening |
| `max_usize` | comment only (the bound from the metadata) | no change of meaning |

## Next

3. Stage-C rests: the `Owned`-mode share-absorb and unblock of a shared column through `UniqLty`
   (`Box<[(&mut T, U)]>`, in progress, see below); prophecy-dependent `&mut` referents.
4. The stage-4/5/6/7/2 leftovers of `design_docs/slice-unfold-handover.md` ("Follow-up", items
   3–7).
5. Stage 9 column forms (`design_docs/slice-followup-handover.md`, "Stage 9 column forms:
   analysis").
