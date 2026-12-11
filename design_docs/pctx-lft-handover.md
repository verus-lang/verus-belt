# `pctx_lft`: handover

Branch `pctx-lft`, from `main` (d7361406). Paths are relative to `src/lambda_verus/typing/`.

## 1. Task

Replace `pctx_alft` and `pctx_salv` (pctx_acc.v) by the user's accumulator definitions:

```coq
Fixpoint pctx_lft' {𝔅 𝔄} (K: pctx 𝔅 𝔄) (κ: lft) : lft :=
  match K with
  | PHole => κ
  | GPField _ _ _ K _ | POwn _ K | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K
  | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PAsSlice _ _ K
  | PAsArray _ _ _ K => pctx_lft' K κ
  | POpened _ _ _ K => pctx_lft' K static
  | PUniq κ' K | PShr κ' K | PResUniq κ' K => pctx_lft' K (κ ⊓ κ')
  end.

Definition pctx_lft {𝔅 𝔄} (K: pctx 𝔅 𝔄) : lft :=
  pctx_lft' K static.
```

`pctx_lft` replaces `pctx_alft` and `pctx_lft'` replaces `pctx_salv` everywhere (rules,
manifest, examples). `pctx_slft` and `pctx_blft` are unchanged.

## 2. Status

| item | status |
|---|---|
| definitions, rename | in progress |
| lemmas in pctx_acc.v | in progress |
| proofs downstream | in progress |
| full build, interface, axioms, unused items, closure check | open |

## 3. The invariant

The old and the new definitions differ only when an opened node (`POpened`) is below a shared
reference or a resolved unique borrow (`pctx_lft'` drops the lifetimes above an opened node,
`pctx_salv` did not). The new lemmas (pctx_acc.v):

- `pctx_no_opened K`: no opened node on the path;
- `pctx_lft'_no_opened`: `pctx_no_opened K → pctx_lft' K κ = κ ⊓ pctx_lft K`;
- `pctx_lft'_fopen`: below no shared reference, `pctx_lft' K κ` is `κ` (if there is no opened
  node, `pctx_fopen`) and `pctx_lft K` (the former `pctx_alft` at a `PUniq`);
- unconditional: `pctx_lft'_app`, `pctx_lft'_mono(_subseteq)`, `pctx_lft'_lft`,
  `pctx_lft'_uend_subseteq`, `pctx_lft_uniq`/`_shr`/`_res`;
- under `pctx_no_opened`: `pctx_lft'_incl`, `pctx_lft'_slft` (the former `pctx_salv_incl`,
  `pctx_salv_slft`).

Where the invariant comes from: see §4 (filled in as the proofs are fixed).

## 4. Where the invariant is derived

The invariant `pctx_no_opened K` (for a context `K` in a view) is never a premise of a rule. It
is derived in three ways:

1. From the well-formedness of the place (`lty_wf`, carried by `p ◁ₗ lt`, typing/vplace.v):
   `OpenedLty` is well-formed only at positions outside views (`wp_view s = false`), and the
   referent of a shared reference is at `wpos_shr` (a view). Lemmas (pctx_acc.v):
   `pctx_no_opened_of_wfg` (`wp_view s = true → lty_wfg s (pctx_plug K lt) → pctx_no_opened K`)
   and `pctx_no_opened_shr_of_wf` (`lty_wf (pctx_plug K (ShrLty (pctx_plug K2 lt) κ)) →
   pctx_no_opened K2`). Used by the rules through a shared reference: `pctx_lft_app_shr`
   (place_read.v) in the share/read rules of place_fat.v, place_read.v, place_share.v, and the
   shared-view guards (`pctx_lft'_slft`) of the case rules of place_pshr.v and the read rules
   of place_read.v.
2. From the refinement facts of a shared reference: `pctx_vin K y → pctx_no_opened K`
   (`pctx_vin_no_opened`, place_pshr.v; `pctx_vin` of `POpened` is `False`). Used by
   `shr_pctx_view` (its premise `pctx_vin K y`).
3. From a view itself (`lty_view` of `OpenedLty` is `False`): `view_pctx_acc_gen`
   (place_res_ops.v) now also returns `pctx_no_opened K` (its induction gets it from the
   recursive call, before it needs `pctx_lft'_incl` at the pointer steps), and
   `view_pctx_no_opened` / `view_pctx_shr_no_opened` (place_res_ops.v) extract it without
   consuming the view (an access with the lifetime token itself as the guard,
   `guards_refl`). Used by the view accesses below resolved unique borrows, where `lty_wf` does
   not exclude opened nodes (`wpos_res` keeps `wp_view`): `wp_view_racc` (place_read.v),
   `wp_view_case_ofty`, `wp_view_case_sumany` (place_res_case.v), `wp_view_sacc`
   (place_share.v). Their case "resolved unique borrow in a view" (an empty view) needs no
   guard at all now (`guards_refl`).

Below a resolved unique borrow at an owned path the new definition coincides with the old one
up to set equality (`pctx_lft_app_res`, `pctx_lft_res`): no invariant is needed there.

## 5. Statement changes

(to be completed: statement-level diff of design_docs/interface.md vs origin/main)
