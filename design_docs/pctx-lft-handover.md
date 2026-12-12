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
| definitions, rename | done |
| lemmas in pctx_acc.v | done |
| proofs downstream | done |
| full build, interface, axioms, unused items, closure check | see §7 |

## 3. The invariant

The old and the new definitions differ only when an opened node (`POpened`) is below a shared
reference or a resolved unique borrow (`pctx_lft'` drops the lifetimes above an opened node,
`pctx_salv` did not). The new lemmas (pctx_acc.v):

- `pctx_no_opened K`: no opened node on the path;
- `pctx_lft'_no_opened`: `pctx_no_opened K → pctx_lft' K κ = κ ⊓ pctx_lft K`;
- `pctx_lft'_fopen`: below no shared reference, `pctx_lft' K κ` is `κ` (if there is no opened
  node, `pctx_fopen`) and `pctx_lft K` (the former `pctx_alft` at a `PUniq`);
- unconditional: `pctx_lft'_app`, `pctx_lft'_mono(_subseteq)`, `pctx_lft'_union_subseteq`,
  `pctx_lft'_subseteq`, `pctx_lft'_uend_subseteq`, `pctx_lft_shr`/`_res`;
- under `pctx_no_opened`: `pctx_lft'_incl`, `pctx_lft'_slft` (the former `pctx_salv_incl`,
  `pctx_salv_slft`).

Where the invariant comes from: see §4.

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

Statement-level diff of design_docs/interface.md against `origin/main` (locations, status lines
and the axiom sentence ignored): every rule statement changes only by the rename
`pctx_alft` → `pctx_lft` (about 110 occurrences, e.g. `lctx_lft_alive E L (pctx_lft K)`,
`lctx_lft_alive E L (pctx_lft (PShr α K'))`) and `pctx_salv` → `pctx_lft'`
(`lctx_lft_alive E L (pctx_lft' K2 κ)` in `type_case_vplace_pshr_root`,
`type_case_vplace_pshr`, `type_case_oplace_pshr`, `unblock_tctx_oplace_res`). No premise was
added or removed. The only other changes are the two definitions:

```coq
(* removed *)
Fixpoint pctx_alft {𝔅 𝔄} (K: pctx 𝔅 𝔄) : lft :=
  match K with
  | PHole => static
  | GPField _ _ _ K _ | POwn _ K | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K => pctx_alft K
  | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PAsSlice _ _ K | POpened _ _ _ K
  | PAsArray _ _ _ K => pctx_alft K
  | PUniq κ K => (match pctx_fopen K with Some _ => static | None => κ end) ⊓ pctx_alft K
  | PShr κ K | PResUniq κ K => pctx_salv K κ
  end.
Fixpoint pctx_salv {𝔅 𝔄} (K: pctx 𝔅 𝔄) (κ: lft) : lft :=
  match K with
  | PHole => κ
  | GPField _ _ _ K _ | POwn _ K | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K => pctx_salv K κ
  | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PAsSlice _ _ K | POpened _ _ _ K
  | PAsArray _ _ _ K => pctx_salv K κ
  | PUniq κ' K | PResUniq κ' K => pctx_salv K (κ ⊓ κ')
  | PShr κ' K => κ ⊓ pctx_salv K κ'
  end.
(* added: pctx_lft' and pctx_lft as in §1 *)
```

## 6. Internal statement changes

- `view_pctx_acc_gen` (place_res_ops.v) also returns `pctx_no_opened K`;
  `view_pctx_no_opened`, `view_pctx_shr_no_opened` are new.
- place_read.v: `pctx_lft_app` (with `pctx_vstart`) is replaced by `pctx_lft_app_shr`
  (premise `pctx_no_opened K2` instead of `pctx_no_shr K1`) and `pctx_lft_app_res`; the
  former `pctx_salv_app` is the general `pctx_lft'_app` (pctx_acc.v);
  `pctx_lft'_slft_noshr` has the extra premise `pctx_no_opened K`.
- `lctx_lft_alive_pctx_lft_app` (place_proj.v): same statement, proved from
  `pctx_lft'_subseteq` (its `pctx_no_shr K1` premise is no longer needed).
- Deleted as unused: `pctx_vstart`, `pctx_fopen_app_vstart`, `pctx_fopen_app_none`.

## 7. Checks

- `make clean && make -j16`: clean (then an incremental `make -j16` after deleting the unused
  items: clean); no `Admitted`.
- `make interface`, `make interface-axioms`: accepted axioms only
  (`functional_extensionality_dep`, `Eq_rect_eq.eq_rect_eq`, `Classical_Prop.classic`).
- `tools/interface/closure_check.py`: 0 referenced definitions without an entry.
- `tools/unused_items.py`: 0 items (after deleting `pctx_vstart`, `pctx_fopen_app_vstart` and
  two unused new lemmas).

## 8. Follow-up request: no "Auxiliary names" sections (user, 2026-12-12)

Request: remove the "Auxiliary names" subsections of the interface report; print every item of
them, with its definition in most or all cases, in a fitting section.

Done in tools/interface/manifest.txt only (no .v change):

- The five `== Auxiliary names` subsections (Language, Types, Place typing, Soundness) and their
  `sigs` lines are deleted. Each `sigs` group became a `=== TITLE` sub-subsection (same titles:
  "Integers and bytes", "Operators", …) of the `== Definitions used by the statements`
  subsection of the same section, with one `print NAME -- DESCRIPTION` entry per name (218
  names). Soundness had no such subsection; it now has one.
- `closure_check.py` run to a fixpoint: 52 further definitions referenced by the new prints
  were added as `print` entries to the flat lists of the `Definitions used by the statements`
  subsections (final: 0 referenced definitions without an entry).
- Header only (`decl`) instead of `print`, because their bodies pull in the ownership model,
  the ghost-state plumbing or the byte/prophecy machinery (each would cascade into dozens of
  internal definitions):
  - ghost state: `typeG`, `typePreG`, `typeΣ`, `lrustGpreS`, `lrustGS`;
  - lifetime logic and counting: `llctx_interp`, `lcnt_ctx`, `lft_open`;
  - time receipts and races: `time_ctx`, `nonracing_threadpool`;
  - ownership/sharing model: `ltype_vown`, `shr_view`, `lty_resolve`, `lty_rslv`;
  - byte/prophecy machinery: `prfn_den`, `PlaceGhost`, `union_fval`, `syn_bincl`,
    `syn_bytes_pres`.
- Not changed: the `sigs Sized NoCell NoCellL Copy Send Sync ListCopy ListSend ListSync`
  block of the Classes subsection ("Send, Sync, Copy"), which is not an "Auxiliary names"
  section (the classes are explained in the prose above it).
- `make interface`, `make interface-axioms` (accepted axioms only), `tools/unused_items.py`: see
  §7 (unchanged results).
