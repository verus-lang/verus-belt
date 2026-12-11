# Handover: hidden validity flag on moved-out leaves (branch `moved-flag`)

Worktree `~/verus-belt-movedflag`, branch `moved-flag` from `memory-model`
at b5f5505e. Design and findings: `design_docs/moved-flag.md`.

## State

Decision (user, 2026-12-03): option (C) of `moved-flag.md` §4 (internal validity flag),
replacing the MovedF plan. Implemented (S1–S5 in one stage, commit 36a44afb; details in
`moved-flag.md` §5):
- `ltype_own_ogcp`/`ltype_obown (o c v iv)`: the new flag; children: `true` below sums/SumAnyLty,
  `false` below unions and pointer pointees and in the `Uniq`-mode bodies (whole referents),
  inherited elsewhere. `moved_leaf`/`moved_bleaf iv` carry `moved_rd iv 𝔄 bs`.
  `ltype_own_iv_false`
  (weakening), `ltype_own_uniq_iv` (Uniq mode ignores it).
- Frames `pctx_ogown`/`pctx_obgown (o v iv)`, `fields_*own (… iv …)`, `hole_bown (o v iv)`,
  `pctx_hinv K iv` (lpath.v), `pctx_hinv_retype`, `pctx_uend_hinv`.
- Semantic judgments: `∀ iv` in `hole_bconv`, `hole_wconv`, `opened_conv`, `fhole_conv`,
  `lty_res_upd`, `pctx_gacc_stmt`, the `*_bytes_unblock` statements, `bown_*_stmt`,
  `fgw_stmt`, `share_view(_f)stmt`, `shrin_share_stmt`; `lty_wold_fg` `∃ iv`; hole-specific
  defs at `pctx_hinv K false` (`vplace_*conv*`, `pctx_vbcloser_gen`, `vplace_conv_r`,
  `vhole_conv`, `pctx_vbccloser`); `uniq_hole_conv` at `false`.
- S2: `wp_gcont_load_move`/`wp_bytes_own_move`/memcopy expose the decode/reads fact; the move
  closer of `wp_vplace_macc` takes `pb_reads_ok`.
- S3: `fg_out iv` / `mem_rd iv` (lty_forget.v), structs via `bytes_fields_pad_sl`.
- S4: `mem_cellv`, `drop_lender α 𝔄 l`, `udrop_body` keeps the reads fact,
  `mem_cellv_forget` (place_own.v), `mem_cellv_box_kind` (uniq_drop.v).
- S5: `ltype_obown_peek` (place_sum_any.v), `sumany_discr` = `discr_rest ∨ lty_forget`.
- Example `examples/niche_moved.v` (manifest: `!assumptions` line).
- Final checks (2026-12-03): `make clean && make -j16` RC 0 in 2830 s; `make interface` and
  `make interface-axioms` (223 s) RC 0, axioms `functional_extensionality_dep`, `eq_rect_eq`,
  `Classical_Prop.classic`; `tools/unused_items.py`: only the pre-existing
  `pctx_wty_moved_strong`; no `Admitted`. Merged into memory-model (`--no-ff`).

## Notes

- Initial clean build of the worktree: 2818 s at `-j16`; rebuild after S0 (from bytes_layout.v): 2453 s, no OOM.
- Workflow update (orchestrator): stage-end and intermediate builds use `make -j16 vos && make -j16 vok`; full `make clean && make -j16` only before the final merge and before `make interface-axioms`.
- memory-model moved to 7f347aff (coordinator, 2026-12-03): `make interface-axioms` now runs one
  `Print Assumptions` for all checked theorems (~4 min, 30 min bound suffices); interface.md/.html
  and AGENT-WORKFLOW.md changed there: regenerate the reports after merging, do not hand-merge.
- Script used to add the flag name to `lty_ind'` intro patterns (21 alternatives; the 11th is
  the moved-out leaf):

```python
import re, sys
def process(src):
    pos, res, n = 0, [], 0
    for m in re.finditer(r"using\s+lty_ind'", src):
        j = m.start() - 1
        while j >= 0 and src[j] in " \t\n": j -= 1
        if src[j] != ']': continue
        close, depth, k = j, 0, j
        while k >= 0:
            if src[k] == ']': depth += 1
            elif src[k] == '[':
                depth -= 1
                if depth == 0: break
            k -= 1
        body, alts, d, cur = src[k+1:close], [], 0, ''
        for ch in body:
            if ch in '[(': d += 1
            elif ch in '])': d -= 1
            if ch == '|' and d == 0: alts.append(cur); cur = ''
            else: cur += ch
        alts.append(cur)
        if len(alts) != 21: continue
        a = alts[10]; toks = a.split()
        if toks:
            lead = a[:len(a) - len(a.lstrip())]
            alts[10] = lead + toks[0] + ' vm' + a.lstrip()[len(toks[0]):]
        res += [src[pos:k+1], '|'.join(alts)]; pos = close; n += 1
    res.append(src[pos:]); return ''.join(res), n
for f in sys.argv[1:]:
    s = open(f).read(); t, n = process(s)
    if t != s: open(f, 'w').write(t)
    print(f, n)
```
