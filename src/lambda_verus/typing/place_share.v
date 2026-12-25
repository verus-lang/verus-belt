(** * Shared borrows of places

  The lemmas of one rule, [type_share_place_instr] (stated and proved in [place_fat.v], with
  the fat holes), which borrows shared the leaf at the hole of any place rooted at a value
  ([p ◁ₗ pctx_plug K lt], [vplace.v]), with the instruction [&ˢ (pctx_vexpr K p)] for a sized
  leaf ([share], the pointer value of the address of the hole). The contexts are those of the read
  rule ([PctxVRoot], [typing/place_read.v]): fields, sums, owned pointers, unique
  borrows, shared references and resolved unique borrows, in any order and nesting. What is
  shared, and what becomes of the place, is computed from [K]; the lifetime [α] of the new
  reference [&shr{α} ty] is given, constrained by side conditions:
  - [α] is included in [pctx_blft K] ([pctx_acc.v]): below no shared reference and no
    resolved unique borrow, the enclosing unique borrow lifetimes; otherwise the lifetime of
    the view of the hole below the first shared reference or resolved unique borrow;
  - the shared leaf and the new place type [pctx_sleaf E L K α lt ty lt'] (a computed
    relation, as [pctx_rleaf], with the leaf cases [lty_sleaf]): below no shared reference
    and no resolved unique borrow, an unblocked leaf [OfTy ty] (also the whole referent of a
    unique borrow, shared in the body of the borrow, [shr_blocked_uniq]), whose type outlives [α], with
    [α] alive, becomes shared-blocked, [lt' = ShrBlocked (OfTy ty) α], until [α] ends
    ([unblock_tctx_vplace_shr_deep] of [place_share_comp.v]), and a shared-blocked leaf
    [ShrBlocked (OfTy ty) β] with [α ⊑ β] is shared again (unchanged), and a sized compound place is
    shared as a whole and becomes [ShrBlocked lt α] ([lty_sleaf_comp], also the whole referent of
    a unique borrow, [place_share_comp.v]); below a shared reference,
    any leaf [lt], at its folded type, and the place does not change; below a resolved
    unique borrow, an unblocked or shared-blocked ([α ⊑ β]) leaf of its view, or any leaf
    below a shared reference in the view ([pctx_vsleaf]), or a compound place at any hole of
    the view ([pctx_vcsleaf], [pctx_rsleaf]), and the place does not change;
  - the lifetimes to access the hole are alive ([pctx_lft K], as for the other place
    rules).

  Each lemma is the share as the evaluation of the pointer to the hole ([share_wp]), with the time
  receipt of a step paid in advance: it gives the credits and, for a shared-blocked leaf below a
  unique borrow, the receipt of the leaf ([lty_num_receipts]). The rule takes it from the step of [share]
  itself ([type_share_of_wp]); the projection rules from a step before ([type_share_ctx_instr]). The proof
  splits [K] as the read access does ([pctx_read_split]): below no shared reference, the access
  [vroot_bacc] to the leaf and [ofty_owned_share_atb] (at the whole referent of a unique borrow,
  [uniq_body_lift_share]); below a shared reference,
  [wp_pshr_open], [wp_pshr_open_root] ([place_pshr.v]); below a resolved unique borrow, the view
  access [wp_view_sacc] (from [view_pctx_acc] of [place_res_ops.v] and [shr_pctx_view]). *)

From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export type ltype lpath pctx_acc vplace place_own shr_bor place_pshr place_read pctx_tree.
From lrust.typing Require Import type_context programs lft_contexts uniq_util uniq_bor own bytes_layout value_ctx unit freeable_util place_shr place_puniq place_res place_res_view place_res_ops bytes_comb.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅: syn_type.

(** * Compound places shareable as a whole *)

Section shrin.
  Context `{!typeG Σ}.

  (** The lifetime conditions of a compound share at [α]: the types of the unblocked leaves
      and of the shared references outlive [α], and [α] is included in the lifetimes of the
      parts shared earlier. *)
  Fixpoint lty_shr_bor_ok (E: elctx) (L: llctx) (α: lft) {𝔄} (lt: lty 𝔄) : Prop :=
    match lt with
    | OfTy ty | OfRes ty => elctx_sat E L (ty_outlives_E ty α)
    | SliceLty ty => elctx_sat E L (ty_outlives_E ty α)
    | ShrLty lt' κ => elctx_sat E L (ty_outlives_E (shr_ty κ (lty_fold lt')) α)
    | UniqLty lt' κ => elctx_sat E L (ty_outlives_E (uniq_ty κ (lty_fold lt')) α) ∧ lty_shr_bor_ok E L α lt'
    (* A compound referent is viewed at the lifetimes of its shared-blocked parts. *)
    | ResUniqLty lt' κ => elctx_sat E L (ty_outlives_E (uniq_ty κ (lty_fold lt')) α) ∧
        match lty_ruleaf lt' with Some false => lctx_lft_incl E L α (lty_rlft lt') | _ => True end
    | ShrBlocked _ β => lctx_lft_incl E L α β
    | GStructLty _ _ lts => (fix go {𝔅l} (lts: hlist lty 𝔅l) : Prop :=
        match lts with
        | +[] => True
        | lt' +:: lts' => lty_shr_bor_ok E L α lt' ∧ go lts'
        end) _ lts
    | SumLty _ _ _ lt' | ArrayLty _ lt' | AsSliceLty _ _ lt' | OwnPtrLty _ lt' => lty_shr_bor_ok E L α lt'
    | UnionLty _ _ lts => foldr and True
        (hcmap (λ _ ol, match ol with Some lt' => lty_shr_bor_ok E L α lt' | None => True end) lts)
    | ConcatLty l r _ => lty_shr_bor_ok E L α l ∧ lty_shr_bor_ok E L α r
    | _ => True
    end.

  (** A place shareable as a whole at [α] ([design_docs/shrblocked-lty.md] §2.3): its contents
      ([lty_shrin]) and the lifetime conditions ([lty_shr_bor_ok]). *)
  Definition lty_shrok (E: elctx) (L: llctx) (α: lft) {𝔄} (lt: lty 𝔄) : Prop :=
    lty_shrin lt ∧ lty_shr_bor_ok E L α lt.

  (** The lifetime facts of a compound share at [α]. *)
  Fixpoint lty_cfacts (α: lft) {𝔄} (lt: lty 𝔄) : iProp Σ :=
    match lt with
    | OfTy ty | OfRes ty => α ⊑ ty_lft ty
    | SliceLty ty => α ⊑ ty_lft ty
    | ShrLty lt' κ => α ⊑ ty_lft (shr_ty κ (lty_fold lt'))
    | UniqLty lt' κ => α ⊑ ty_lft (uniq_ty κ (lty_fold lt')) ∗ lty_cfacts α lt'
    | ResUniqLty lt' κ => α ⊑ ty_lft (uniq_ty κ (lty_fold lt')) ∗
        match lty_ruleaf lt' with Some false => α ⊑ lty_rlft lt' | _ => True end
    | ShrBlocked _ β => α ⊑ β
    | GStructLty _ _ lts => foldr bi_sep True (hcmap (λ _ lt, lty_cfacts α lt) lts)
    | SumLty _ _ _ lt | ArrayLty _ lt | AsSliceLty _ _ lt | OwnPtrLty _ lt => lty_cfacts α lt
    | UnionLty _ _ lts => foldr bi_sep True
        (hcmap (λ _ ol, match ol with Some lt => lty_cfacts α lt | None => True end) lts)
    | ConcatLty l r _ => lty_cfacts α l ∗ lty_cfacts α r
    | _ => True
    end%I.

  Global Instance lty_cfacts_persistent α {𝔄} (lt: lty 𝔄) : Persistent (lty_cfacts α lt).
  Proof.
    induction 𝔄, lt using lty_ind'; simpl; try apply _;
      try (apply bi.sep_persistent; [apply _|]; destruct (lty_ruleaf _) as [[]|]; apply _).
    all: repeat match goal with t : typel _ |- _ => clear t end;
      match goal with H : context [HForall] |- _ =>
      induction H as [|?? ol ? Hx _ IHx]; cbn; [apply _|apply bi.sep_persistent; [|exact IHx]] end;
      first [exact Hx|destruct ol; [by apply Hx|apply _]].
  Qed.

  Global Instance ltys_cfacts_persistent α {𝔄l} (lts: hlist lty 𝔄l) :
    Persistent (foldr bi_sep True%I (hcmap (λ _ lt, lty_cfacts α lt) lts)).
  Proof. induction lts; simpl; apply _. Qed.

  Global Instance ultys_cfacts_persistent α {𝔄l} (lts: hlist (λ 𝔄, option (lty 𝔄)) 𝔄l) :
    Persistent (foldr bi_sep True%I
      (hcmap (λ _ ol, match ol with Some lt => lty_cfacts α lt | None => True%I end) lts)).
  Proof. induction lts as [|?? [?|]]; cbn; apply _. Qed.

  Lemma lty_shr_bor_ok_cfacts E L α {𝔄} (lt: lty 𝔄) :
    lty_shr_bor_ok E L α lt → ⊢ llctx_interp L -∗ elctx_interp E -∗ lty_cfacts α lt.
  Proof.
    induction 𝔄, lt using lty_ind'; simpl; try (by iIntros (?) "_ _");
      try (intros Hs; iIntros "L #E"; iDestruct (Hs with "L E") as "#Out";
        by iApply elctx_interp_ty_outlives_E);
      try (intros Hs; iIntros "L #E"; by iApply (Hs with "L E"));
      try (intros Hs; iIntros "L #E"; by iApply (IHlt with "L E")).
    - intros [Hs Hs']. iIntros "L #E". iDestruct (Hs with "L E") as "#Out".
      iDestruct (IHlt Hs' with "L E") as "#F".
      by iDestruct (elctx_interp_ty_outlives_E (uniq_ty κ (lty_fold lt)) with "Out") as "$".
    - intros Hs. match goal with H : context [HForall] |- _ => revert Hs;
        induction H as [|???? Hx _ IHx]; simpl; [by iIntros|] end.
      intros [H1 H2]. specialize (Hx H1). specialize (IHx H2). iIntros "L #E".
      iDestruct (Hx with "L E") as "#F". iDestruct (IHx with "L E") as "#Fs".
      by iFrame "F Fs".
    - intros Hs. iIntros "L #E". iDestruct (Hs with "L E") as "#Out".
      by iDestruct (elctx_interp_ty_outlives_E (shr_ty κ (lty_fold lt)) with "Out") as "$".
    - intros [Hs Hr]. iIntros "L #E". iDestruct (Hs with "L E") as "#Out".
      iDestruct (elctx_interp_ty_outlives_E (uniq_ty κ (lty_fold lt)) with "Out") as "$".
      destruct (lty_ruleaf lt) as [[]|]; [done| |done]. by iApply (Hr with "L E").
    - intros [H1 H2]. iIntros "L #E". iDestruct (IHlt1 H1 with "L E") as "#F1".
      iDestruct (IHlt2 H2 with "L E") as "#F2". by iFrame "F1 F2".
    - repeat match goal with t : typel _ |- _ => clear t end.
      match goal with H : context [HForall] |- _ =>
        induction H as [|?? ol ? Hx _ IHx]; cbn; [by iIntros|] end.
      intros [H1 H2]. specialize (IHx H2). iIntros "L #E".
      iDestruct (IHx with "L E") as "#Fs". iFrame "Fs".
      destruct ol as [lt'|]; [by iApply (Hx lt' eq_refl H1 with "L E")|done].
  Qed.

End shrin.

(** Solving [lty_shrok] for a concrete place: the shape by computation, the lifetime conditions
    by [solve_typing]. *)
Ltac solve_lty_shrin := cbn; repeat split; try done; intros [=].
Ltac solve_lty_shrok := split; [solve_lty_shrin|cbn [lty_shr_bor_ok]; split_and?; try exact I; solve_typing].

(** * The shared leaf and the new place *)

Section pctx_share.
  Context `{!typeG Σ}.

  (** The number of program steps of the share of a place ([type_share_place_instr], the
      program [skips (lty_num_skips lt) _]): none for a leaf; for a compound place, one for each
      unblocked leaf, shared reference and unique borrow (each element of an array place [ArrayLty n _]
      counts) and resolved leaf, each struct, enum, union and box node, the slice place of an
      array, and a slice of folded elements (its elements are shared in parallel, one credit pays
      for the laters of their inheritances) (the time receipt and the later credit of each leaf,
      padding and node it lends, [lty_num_receipts]). *)
  Fixpoint lty_scnt {𝔄} (lt: lty 𝔄) : nat :=
    match lt with
    | OfTy _ | OfRes _ | ShrLty _ _ | UniqLty _ _ | SliceLty _ => 1
    | GStructLty _ _ lts => S (hsum (λ _ lt, lty_scnt lt) lts)
    | SumLty _ _ _ lt | OwnPtrLty _ lt => S (lty_scnt lt)
    | UnionLty _ _ lts => S (hsum (λ _ ol, match ol with Some lt => lty_scnt lt | None => 0 end) lts)
    | ArrayLty n lt => n * lty_scnt lt
    | ConcatLty l r _ => lty_scnt l + lty_scnt r
    | AsSliceLty _ _ lt => S (lty_scnt lt)
    | _ => 0
    end.
  Definition lty_num_skips {𝔄} (lt: lty 𝔄) : nat := if lty_leafb lt then 0 else lty_scnt lt.

  (** A compound share takes at least one step (the receipt of the new node). *)
  Lemma lty_scnt_cpd {𝔄} (lt: lty 𝔄) :
    lty_ushrin lt → syn_sized 𝔄 → lty_is_cpd lt → lty_leafb lt = false → 1 ≤ lty_scnt lt.
  Proof. destruct lt; simpl; try done; try lia; intros _ Hz; by apply syn_sized_slice in Hz. Qed.

  (** The shareable leaves at a lifetime [α], and the new leaf: [b] if the leaf is in the
      owned part of the place (below no resolved unique borrow), where an unblocked leaf
      becomes shared-blocked at [α] (its type outlives [α], and [α] is alive); in a view
      (below a resolved unique borrow) an unblocked leaf is shared at the lifetime of the
      view and does not change; a shared-blocked leaf (at [β ⊒ α]) is shared again. In the
      owned part, a sized compound place is shared as a whole ([lty_shrok], with [α]
      alive), also at the whole referent of a unique borrow. *)
  Inductive lty_sleaf {𝔄} (E: elctx) (L: llctx) (α: lft) :
      bool → lty 𝔄 → type 𝔄 → lty 𝔄 → Prop :=
  | lty_sleaf_ofty ty :
      elctx_sat E L (ty_outlives_E ty α) → lctx_lft_alive E L α →
      lty_sleaf E L α true (OfTy ty) ty (ShrBlocked (OfTy ty) α)
  | lty_sleaf_view ty : lty_sleaf E L α false (OfTy ty) ty (OfTy ty)
  (* A shared-blocked place (at [β ⊒ α]) is shared again from its shared view, at its folded
     type; the place does not change. *)
  | lty_sleaf_shrblk b lt β :
      lctx_lft_incl E L α β → lty_shrin lt →
      lty_sleaf E L α b (ShrBlocked lt β) (lty_fold lt) (ShrBlocked lt β)
  (* A sized compound place, shared as a whole ([lty_shrok]; its shared value is the value of
     the place, by the exactness of its byte tree), becomes shared-blocked. *)
  | lty_sleaf_comp lt :
      lty_leafb lt = false → lty_is_cpd lt → syn_sized 𝔄 → lctx_lft_alive E L α →
      lty_shrok E L α lt →
      lty_sleaf E L α true lt (lty_fold lt) (ShrBlocked lt α).

  (** A shared-blocked leaf is shared again. *)
  Lemma lty_sleaf_shrblk_ofty {𝔄} E L α b (ty: type 𝔄) β :
    lctx_lft_incl E L α β → lty_sleaf E L α b (ShrBlocked (OfTy ty) β) ty (ShrBlocked (OfTy ty) β).
  Proof. intros. by apply (lty_sleaf_shrblk E L α b (OfTy ty) β). Qed.

  (** The shareable leaves in a view (below a resolved unique borrow): [lty_sleaf] in the
      view, and any leaf below a shared reference. *)
  Fixpoint pctx_vsleaf {𝔅 𝔄} (E: elctx) (L: llctx) (K: pctx 𝔅 𝔄) (α: lft) :
      lty 𝔅 → type 𝔅 → Prop :=
    match K in pctx 𝔅 𝔄 return lty 𝔅 → type 𝔅 → Prop with
    | PHole => λ lt ty, lty_sleaf E L α false lt ty lt
    | GPField _ _ _ K _ | GPOwn _ _ K | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | PUniq _ K | POpened _ _ _ K =>
        pctx_vsleaf E L K α
    | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PAsSlice _ _ K | PAsArray _ _ _ K => pctx_vsleaf E L K α
    | PShr _ _ => λ lt ty, ty = lty_fold lt
    | PResUniq _ _ => λ _ _, False
    end.

  (** A compound place shared as a whole in a view (at any hole: below a shared reference, as
      any place), at [α] included in the lifetimes of its shared-blocked leaves ([lty_rlft]);
      the place does not change. *)
  Definition pctx_vcsleaf {𝔅 𝔄} (E: elctx) (L: llctx) (K: pctx 𝔅 𝔄) (α: lft) (lt: lty 𝔅)
      (ty: type 𝔅) : Prop :=
    lty_compb lt = true ∧ lty_vcleaf 𝔅 lt ∧ lctx_lft_incl E L α (lty_rlft lt) ∧ ty = lty_fold lt.

  (** The shareable places in the view of a resolved referent: [pctx_vsleaf], and for a
      compound node also [pctx_vcsleaf]. *)
  Definition pctx_rsleaf {𝔅 𝔄} (E: elctx) (L: llctx) (K: pctx 𝔅 𝔄) (α: lft) (lt: lty 𝔅)
      (ty: type 𝔅) : Prop :=
    if lty_compb lt then pctx_vsleaf E L K α lt ty ∨ pctx_vcsleaf E L K α lt ty
    else pctx_vsleaf E L K α lt ty.

  Lemma pctx_rsleaf_or {𝔅 𝔄} E L (K: pctx 𝔅 𝔄) α lt ty :
    pctx_rsleaf E L K α lt ty → pctx_vsleaf E L K α lt ty ∨ pctx_vcsleaf E L K α lt ty.
  Proof. rewrite /pctx_rsleaf. destruct (lty_compb lt); auto. Qed.

  (** Sharing the leaf [lt] at the hole of [K] at [α] gives [&shr{α} ty] and leaves [lt'] at
      the hole. The hole may be the whole referent of a unique borrow ([PUniq κ PHole], in
      [Uniq] mode: a shared-blocked leaf is [shr_blocked_uniq]; a compound place is shared
      in the body of the borrow, [vroot_bacc_cpd]). *)
  Fixpoint pctx_sleaf {𝔅 𝔄} (E: elctx) (L: llctx) (K: pctx 𝔅 𝔄) (α: lft) :
      lty 𝔅 → type 𝔅 → lty 𝔅 → Prop :=
    match K in pctx 𝔅 𝔄 return lty 𝔅 → type 𝔅 → lty 𝔅 → Prop with
    | PHole => lty_sleaf E L α true
    | GPField _ _ _ K _ | GPOwn _ _ K | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | PUniq _ K | POpened _ _ _ K =>
        pctx_sleaf E L K α
    | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PAsSlice _ _ K | PAsArray _ _ _ K => pctx_sleaf E L K α
    | PShr _ _ => λ lt ty lt', ty = lty_fold lt ∧ lt' = lt
    | PResUniq _ K => λ lt ty lt', pctx_rsleaf E L K α lt ty ∧ lt' = lt
    end.

  Lemma pctx_sleaf_noshr {𝔅 𝔄} E L (K: pctx 𝔅 𝔄) α lt ty lt' :
    pctx_no_shr K → pctx_sleaf E L K α lt ty lt' → lty_sleaf E L α true lt ty lt'.
  Proof. induction K; simpl; [done|auto|auto|auto|auto|done|done|naive_solver..]. Qed.

  Lemma pctx_sleaf_app {ℭ 𝔅 𝔄} E L (K1: pctx 𝔅 𝔄) (K2: pctx ℭ 𝔅) α lt ty lt' :
    pctx_no_shr K1 → pctx_sleaf E L (pctx_app K1 K2) α lt ty lt' → pctx_sleaf E L K2 α lt ty lt'.
  Proof. induction K1 in K2 |- *; simpl; [done|auto|auto|auto|auto|done|done|naive_solver..]. Qed.

  Lemma pctx_vsleaf_noshr {𝔅 𝔄} E L (K: pctx 𝔅 𝔄) α lt ty :
    pctx_no_shr K → pctx_vsleaf E L K α lt ty → lty_sleaf E L α false lt ty lt.
  Proof.
    induction K; simpl; [done|auto|auto|auto| |done|done|naive_solver..]. intros HK. auto.
  Qed.

  Lemma pctx_vsleaf_app_r {ℭ 𝔅 𝔄} E L (K1: pctx 𝔅 𝔄) (K2: pctx ℭ 𝔅) α lt ty :
    pctx_no_shr K1 → pctx_vsleaf E L K2 α lt ty → pctx_vsleaf E L (pctx_app K1 K2) α lt ty.
  Proof.
    induction K1 in K2 |- *; simpl; [done|auto|auto|auto| |done|done|naive_solver..].
    intros HK. auto.
  Qed.

  Lemma pctx_vsleaf_app {ℭ 𝔅 𝔄} E L (K1: pctx 𝔅 𝔄) (K2: pctx ℭ 𝔅) α lt ty :
    pctx_no_shr K1 → pctx_vsleaf E L (pctx_app K1 K2) α lt ty → pctx_vsleaf E L K2 α lt ty.
  Proof.
    induction K1 in K2 |- *; simpl; [done|auto|auto|auto| |done|done|naive_solver..].
    intros HK. auto.
  Qed.

  (** The lifetime of the shared view of the hole of [K] in a view at [κ] (below a resolved
      unique borrow): the lifetime of the view of the hole ([pctx_slft]), intersected with
      the lifetime of a shared-blocked leaf (which is shared at both, [view_leaf]), or with
      those of the shared-blocked leaves of a compound node ([lty_rlft]). *)
  Definition lty_vslft {𝔄} (κ: lft) (lt: lty 𝔄) : lft :=
    if lty_compb lt then κ ⊓ lty_rlft lt else match lt with ShrBlocked _ β => κ ⊓ β | _ => κ end.

  Fixpoint pctx_vslft {𝔅 𝔄} (K: pctx 𝔅 𝔄) (κ: lft) : lty 𝔅 → lft :=
    match K with
    | PHole => λ lt, lty_vslft κ lt
    | GPField _ _ _ K _ | GPOwn _ _ K | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | POpened _ _ _ K => pctx_vslft K κ
    | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PAsSlice _ _ K | PAsArray _ _ _ K => pctx_vslft K κ
    | PUniq κ' K | PResUniq κ' K => pctx_vslft K (κ ⊓ κ')
    | PShr κ' K => λ _, pctx_slft K κ'
    end.

  Lemma pctx_vslft_noshr {𝔅 𝔄} (K: pctx 𝔅 𝔄) κ lt :
    pctx_no_shr K → pctx_vslft K κ lt = lty_vslft (pctx_slft K κ) lt.
  Proof.
    induction K in κ, lt |- *; simpl; [done|auto|auto|auto| |done|done|naive_solver..].
    intros HK. auto.
  Qed.

  Lemma pctx_vslft_app {ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) (K2: pctx ℭ 𝔅) κ lt :
    pctx_no_shr K1 → pctx_vslft (pctx_app K1 K2) κ lt = pctx_vslft K2 (pctx_slft K1 κ) lt.
  Proof.
    induction K1 in K2, κ, lt |- *; simpl; [done|auto|auto|auto| |done|done|naive_solver..].
    intros HK. auto.
  Qed.

  Lemma pctx_vslft_incl {𝔅 𝔄} E L (K: pctx 𝔅 𝔄) κ α lt ty :
    pctx_vsleaf E L K α lt ty ∨ pctx_vcsleaf E L K α lt ty → lctx_lft_incl E L α (pctx_slft K κ) →
    lctx_lft_incl E L α (pctx_vslft K κ lt).
  Proof.
    intros [Hl|(Hc & _ & Hr & _)] Hi; last first.
    { move: Hi Hc Hr. clear. induction K in κ, lt |- *; simpl; intros Hi Hc Hr; try done;
        try by eapply IHK.
      rewrite /lty_vslft Hc. by apply lctx_lft_incl_intersect. }
    move: Hl Hi. induction K in κ, lt, ty |- *; simpl; intros Hl Hi;
      [|by eapply IHK|by eapply IHK|by eapply IHK|by eapply IHK|done|done|by eapply IHK..].
    inversion Hl; subst; [done|]. rewrite /lty_vslft /=.
    destruct (lty_ofty _); by apply lctx_lft_incl_intersect.
  Qed.

  Lemma pctx_vloc_app_shr {ℭ 𝔅 𝔄} (K1: pctx (at_thin_ptrₛ 𝔅) 𝔄) κ (K2: pctx ℭ 𝔅) n x :
    pctx_vloc (pctx_app K1 (PShr κ K2)) n x =
      pctx_thin_ptr K2 n (pctx_get K1 x).2 (pctx_get K1 x).1.
  Proof. by rewrite /pctx_vloc pctx_thin_ptr_app. Qed.
End pctx_share.

(** * Sharing, by the shape of the context *)

Section share.
  Context `{!typeG Σ}.

  (** [ofty_owned_share_at] at a backend [bk]: the guard of the bytes in the borrow is converted
      to a guard of the frozen bytes ([guards_bytes_frz_b]); the inheritance gives back the
      leaf at [bk]. *)
  Lemma ofty_owned_share_atb {𝔄} E m bk (ty: type 𝔄) α x fbs d g tid (l: thin_ptr) G :
    Timeless G → lazyE ⊆ E → syn_sized 𝔄 → ptr_valid_range l (ty_bsize ty) →
    llft_ctx -∗ bk_wf bk -∗ α ⊑ ty_lft ty -∗ (G &&{↑NllftG}&&> @[α]) -∗ G -∗ £(d + 1) -∗
    bkfrz bk ty l x fbs -∗ ty.(ty_gho_own) x d g tid ={E}=∗
      G ∗ ty.(ty_gho_pers) x d g tid ∗
      shr_blocked_owned_bb bk m ty α (PlaceIn x) (λ _, fbs) d g tid l.
  Proof.
    iIntros (? HE Hsz Hl) "#LFT #W #Incl #Gα G [£d £1] Pt Gho".
    have ?: ↑Nllft ⊆ E. { trans lazyE; [rewrite /lazyE; solve_ndisj|done]. }
    iDestruct (ty_gho_pers_impl with "Gho") as "#Pers".
    iDestruct (bkfrz_pbrel with "Pt") as %Hpb.
    iEval (rewrite bkfrz_b) in "Pt". iDestruct (bytes_frz_b_length with "Pt") as %Hlen.
    iMod (llftl_borrow _ α (bytes_frz_b bk ty l x fbs ∗ ty.(ty_gho_own) x d g tid)
      with "LFT [Pt Gho]") as "[Bor Inh]"; [done|by iFrame|].
    iMod (llftl_sep_split with "LFT Bor") as "[BorPt BorGho]"; [done|].
    iMod (llftl_bor_guard with "LFT BorPt") as "#GPt"; [done|].
    iDestruct (guards_bytes_frz_b with "W GPt") as "#GPt'"; [solve_ndisj|].
    iMod (ty_share with "LFT Incl Pers Gα G BorGho") as "Upd"; [done..|].
    iMod (lc_step_fupdN_elim_later with "£d Upd") as ">[$ #Shr]".
    iModIntro. iSplitR; [done|]. rewrite /shr_blocked_owned_bb.
    iExists x, fbs. iSplitR; [done|]. iSplitR; [done|].
    iSplitR; [iSplit; [iPureIntro; by split|by iApply proph_obs_true]|].
    iSplitR; [by iSplit|].
    iFrame "Shr". iIntros "#†α".
    iMod (fupd_mask_mono with "(Inh †α)") as "Pl"; [rewrite /lazyE; solve_ndisj|].
    iMod (lc_fupd_elim_later with "£1 Pl") as "[Pt $]". iModIntro. by rewrite bkfrz_b.
  Qed.

  Lemma share_vptr_closed {𝔅 𝔄} (K: pctx 𝔅 𝔄) p v :
    pctx_pclosed K → eval_path p = Some v → Closed [] (share (pctx_vptr K p)).
  Proof.
    intros Hc Hp. have ? : Closed [] (pctx_vptr K p).
    { apply pctx_vptr_closed; [done|by eapply eval_path_closed]. }
    rewrite /share. solve_closed.
  Qed.

  (** ** The share as the evaluation of the pointer to the place

      [share_wp_b t b E L p K α lt ty lt' k]: the share of the leaf [lt] at the hole of [K] (in
      the place rooted at the value [p]) at [α] as the evaluation of the pointer to the hole
      ([pctx_vptr], for [b]) or of its address ([pctx_vexpr]), or, for [t], of the pair of either
      and its flag [aligned] ([pe_eval]), the place open at its depth [D].
      The time receipt of its step ([⧗(S (S D))], for the credits and the receipt of the share)
      and the receipts and credits of the [k] steps before it ([skips k]) are paid in advance. The
      result is the shared reference [&shr{α} ty] to the hole and the place with the leaf [lt'].
      The rules apply it in an evaluation context ([type_share_of_wp], [type_share_ctx_instr]). *)
  Definition share_wp_b {𝔅 𝔄} (t b: bool) (E: elctx) (L: llctx) (p: path) (K: pctx 𝔅 𝔄) (α: lft)
      (lt: lty 𝔅) (ty: type 𝔅) (lt': lty 𝔅) (k: nat) : Prop :=
    ∀ tid x₀ ζm D v,
      eval_path p = Some v → lty_wf (pctx_plug K lt) →
      llft_ctx -∗ lcnt_ctx -∗ time_ctx -∗ proph_ctx -∗ uniq_ctx -∗ elctx_interp E -∗
      llctx_interp L -∗ ⧖D -∗ ⧗(S (S D)) -∗ ⧗k -∗ £k -∗ ⧗(lty_vnrc (pctx_plug K lt)) -∗
      vroot_own (pctx_plug K lt) (pctx_vrfn K x₀ ζm (lty_rfn lt (pctx_get K x₀) ζm (pctx_vpath K)))
        D tid v -∗
      WP pe_eval t b (pctx_place K (PEVal p)) @ ⊤ ∖ ↑advN {{ w,
        ⌜w = pe_tres t b (pctx_vloc K (lty_size lt) x₀) (syn_pmeta (pctx_get K x₀))⌝ ∗
        llctx_interp L ∗
        tctx_elt_interp tid
          (MLitV (ptr_value (pctx_vloc K (lty_size lt) x₀) (syn_pmeta (pctx_get K x₀))) ◁ᵥ
            &shr{α} ty) (pctx_vloc K (lty_size lt) x₀, pctx_get K x₀) ∗
        tctx_elt_interp tid (p ◁ₗ pctx_plug K lt') (x₀, ζm) }}.

  Definition share_wp {𝔅 𝔄} (E: elctx) (L: llctx) (p: path) (K: pctx 𝔅 𝔄) (α: lft)
      (lt: lty 𝔅) (ty: type 𝔅) (lt': lty 𝔅) (k: nat) : Prop :=
    ∀ t b, share_wp_b t b E L p K α lt ty lt' k.

  Lemma share_wp_wf {𝔅 𝔄} E L p (K: pctx 𝔅 𝔄) α lt ty lt' k :
    (lty_wf (pctx_plug K lt) → share_wp E L p K α lt ty lt' k) → share_wp E L p K α lt ty lt' k.
  Proof. intros Hs t b tid x₀ ζm D v Hp Hwf. by apply Hs. Qed.

  (** Steps before the share that it does not need. *)
  Lemma share_wp_b_skips {𝔅 𝔄} t b E L p (K: pctx 𝔅 𝔄) α lt ty lt' k :
    share_wp_b t b E L p K α lt ty lt' 0 → share_wp_b t b E L p K α lt ty lt' k.
  Proof.
    iIntros (Hs tid x₀ ζm D v Hp Hwf) "LFT LCNT TIME PROPH UNIQ E L ⧖ ⧗ _ _ ⧗p Own".
    iMod cumulative_time_receipt_0 as "⧗0". iMod lc_zero as "£0".
    iApply (Hs with "LFT LCNT TIME PROPH UNIQ E L ⧖ ⧗ ⧗0 £0 ⧗p Own"); done.
  Qed.

  Lemma share_wp_skips {𝔅 𝔄} E L p (K: pctx 𝔅 𝔄) α lt ty lt' k :
    share_wp E L p K α lt ty lt' 0 → share_wp E L p K α lt ty lt' k.
  Proof. intros Hs t b. by apply share_wp_b_skips. Qed.

  (** The credits and the persistent receipt of the step of the share. *)
  Lemma share_wp_credits E D :
    ↑timeN ⊆ E → time_ctx -∗ ⧗(S (S D)) -∗ ⧖D ={E}=∗ £(advance_credits D) ∗ ⧖(S D).
  Proof.
    iIntros (?) "#TIME ⧗ #⧖". iDestruct (cumulative_time_receipt_sep 1 (S D) with "⧗") as "[⧗ _]".
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗ ⧖") as "[⧖S $]"; [done|].
    by rewrite Nat.add_1_r.
  Qed.

  (** The typed instruction of a share: the receipts and credits of the [k] steps before it, and
      the time receipt of its own step. *)
  Lemma type_share_of_wp {𝔅 𝔄} E L I p (K: pctx 𝔅 𝔄) `{!PctxVRoot K} α lt ty lt' k :
    share_wp E L p K α lt ty lt' k →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt] (skips k (&ˢ (pctx_vptr K p))%E)
      (λ v, +[v ◁ᵥ &shr{α} ty; p ◁ₗ pctx_plug K lt'])
      (λ post '-[x], post -[(pctx_vloc K (lty_size lt) x.1, pctx_get K x.1); x]).
  Proof.
    intros Hs tid post mask iκs [x []]. iIntros "#LFT #LCNT #TIME #PROPH #UNIQ #E L I [T _] Obs".
    destruct x as [x₀ ζm]. iDestruct "T" as (v Hp) "T". iEval (rewrite vplace_own_open) in "T".
    iDestruct "T" as (Hwf D) "(#⧖ & ⧗p & Own)".
    have ?: Closed [] (&ˢ (pctx_vptr K p))%E
      by eapply share_vptr_closed; [exact (pctx_pclosed_of_wf _ _ Hwf)|done].
    iApply (wp_skips with "TIME ⧖"); [solve_ndisj|].
    iIntros "⧗k £k". rewrite /share.
    iApply (wp_cumulative_time_receipt_linear with "TIME ⧖"); [solve_ndisj|]. iIntros "⧗".
    wp_bind (pctx_vptr K p).
    iApply (wp_wand with "[L ⧗ ⧗k £k ⧗p Own]").
    { iApply (Hs false true with "LFT LCNT TIME PROPH UNIQ E L ⧖ ⧗ ⧗k £k ⧗p Own"); done. }
    iIntros (w) "(-> & L & W & P)". rewrite /pe_tres. wp_pure _.
    iExists -[_; (x₀, ζm)]. by iFrame.
  Qed.

  (** The share of the hole of [K] in an evaluation context [Kc], whose program continues with
      the pointer [b] or the address of the hole: the time receipt of the share is taken
      from a step before it. *)
  Lemma type_share_ctx_instr {𝔅 𝔄 𝔄l 𝔅l} E L I p (K: pctx 𝔅 𝔄) `{!PctxVRoot K} α lt ty lt' k
      (T: tctx 𝔄l) (Kc: list ectx_item) (t b: bool) (T': val → tctx 𝔅l) tr :
    share_wp E L p K α lt ty lt' k →
    Closed [] (fill Kc (pe_eval t b (pctx_place K (PEVal p)))) →
    (∀ l pm, pm_kind pm = syn_kind 𝔅 →
      typed_instr E L I (MLitV (ptr_value l pm) ◁ᵥ &shr{α} ty +:: p ◁ₗ pctx_plug K lt' +:: T)
        (fill Kc (pe_tres t b l pm)) T' tr) →
    typed_instr E L I (p ◁ₗ pctx_plug K lt +:: T)
      (skips (S k) (fill Kc (pe_eval t b (pctx_place K (PEVal p))))) T'
      (λ post '(x -:: xl), tr post
        ((pctx_vloc K (lty_size lt) x.1, pctx_get K x.1) -:: x -:: xl)).
  Proof.
    intros Hs HC Hk tid post mask iκs [x xl].
    iIntros "#LFT #LCNT #TIME #PROPH #UNIQ #E L I [T TT] Obs".
    destruct x as [x₀ ζm]. iDestruct "T" as (v Hp) "T". iEval (rewrite vplace_own_open) in "T".
    iDestruct "T" as (Hwf D) "(#⧖ & ⧗p & Own)".
    cbn [skips]. wp_bind Skip.
    iApply (wp_cumulative_time_receipt_linear with "TIME ⧖"); [solve_ndisj|]. iIntros "⧗".
    wp_let. wp_let. iApply (wp_skips with "TIME ⧖"); [solve_ndisj|]. iIntros "⧗k £k".
    iApply (wp_bind (fill Kc)). iApply (wp_mask_mono _ (⊤ ∖ ↑advN)); [solve_ndisj|].
    iApply (wp_wand with "[L ⧗ ⧗k £k ⧗p Own]").
    { iApply (Hs t b with "LFT LCNT TIME PROPH UNIQ E L ⧖ ⧗ ⧗k £k ⧗p Own"); done. }
    iIntros (w) "(-> & L & W & P)".
    iDestruct (Hk (pctx_vloc K (lty_size lt) x₀) (syn_pmeta (pctx_get K x₀)) with
      "LFT LCNT TIME PROPH UNIQ E L I [W P TT] Obs") as "WP"; [apply syn_kind_pmeta| |].
    { iSplitL "W"; [iExact "W"|]. iSplitL "P"; [iExact "P"|]. iExact "TT". }
    done.
  Qed.

  (** Below no shared reference and no resolved unique borrow (below any number of unique
      borrows, the hole in [Owned] mode): the leaf is shared at [α] (included in the
      enclosing borrow lifetimes) and becomes shared-blocked; its value does not change, so
      no reservation is extended. *)
  Lemma type_share_vplace_noshr {𝔅 𝔄} `{!Sized 𝔅} E L p (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxVRoot K}
      (ty: type 𝔅) α :
    pctx_uend K = None → elctx_sat E L (ty_outlives_E ty α) →
    lctx_lft_incl E L α (pctx_blft K) → lctx_lft_alive E L (pctx_lft K ⊓ α) →
    share_wp E L p K α (OfTy ty) ty (ShrBlocked (OfTy ty) α) 0.
  Proof.
    intros Hu Out Inclα Alv t b tid x₀ ζm D v Hp Hwf.
    iIntros "#LFT #LCNT #TIME #PROPH #UNIQ #E L #⧖ ⧗ _ _ ⧗p Own".
    rewrite (syn_pmeta_sized (pctx_get K x₀) sized). have Hdl: 1 ≤ pctx_dlev K by apply pctx_vroot_dlev.
    have ?: Closed [] (pctx_vexpr K p).
    { apply pctx_vexpr_closed; [exact (pctx_pclosed_of_wf _ _ Hwf)|by eapply eval_path_closed]. }
    iDestruct (Out with "L E") as "#Out".
    iDestruct (elctx_interp_ty_outlives_E with "Out") as "#InclT".
    iDestruct (Inclα with "L E") as "#Inclα".
    iDestruct (Alv with "LCNT L E") as "#Alv".
    (* The time receipt of the share gives the credits and a cumulative time receipt (for the
       unblocking, if the leaf is below a unique borrow, see [lty_num_receipts]). *)
    iDestruct (cumulative_time_receipt_sep 1 (S D) with "⧗") as "[⧗c ⧗1]".
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗c ⧖") as "[_ £]";
      [solve_ndisj|].
    iDestruct (cumulative_time_receipt_mono 1 with "⧗1") as "⧗1"; [lia|].
    iMod (llctx_interp_make_guarded with "L") as (γh) "[H1 [H2 [#Ghalf #Halfback]]]";
      [solve_ndisj|].
    iAssert (fractional.half γh &&{↑NllftG}&&> @[pctx_lft K ⊓ α])%I as "#Hua".
    { iApply (guards_transitive with "Ghalf"). iApply (guards_transitive with "Alv").
      iApply llftl_incl_glb; [|iApply llftl_intersect_incl_r].
      iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|]. iApply guards_refl. }
    iAssert (fractional.half γh &&{↑NllftG}&&> @[pctx_lft K])%I as "#Hu".
    { iApply (guards_transitive with "Hua"). iApply llftl_intersect_incl_l. }
    iAssert (fractional.half γh &&{↑NllftG}&&> @[α])%I as "#Hα".
    { iApply (guards_transitive with "Hua"). iApply llftl_intersect_incl_r. }
    set y := pctx_get K x₀.
    iDestruct (lc_weaken (pctx_vacc_cred K D + (D + (D + 1))) with "£") as "[£a [£k £s]]";
      [have := pctx_vacc_cred_le K D; rewrite /advance_credits; nia|].
    iMod (vroot_bacc K (OfTy ty) with "LFT PROPH UNIQ Hu H1 £a Own")
      as (G' dh gh tπh bkh bss) "(% & G' & #G'G & -> & %Hdh & %Hagr & (_ & _ & #Wf) & H & P & #UI & Cl)";
      [done|solve_ndisj|solve_pmeta|solve_lshape|].
    destruct Hdh as (Hdh & Hgh & Hin).
    have Hm := pctx_hmode_le K 0.
    iEval (rewrite (pctx_kind_owned K) //) in "H". iSimpl in "H".
    iEval (rewrite /pctx_vbcloser_gen (pctx_kind_owned K) //) in "Cl".
    set mh := pctx_hmode K 0.
    set lK := pctx_vloc K (lty_size (OfTy ty)) x₀.
    iDestruct (pctx_vbptrs_valid K _ with "P") as %HlK; [done|].
    iDestruct "H" as (bπ Htπ ? fbs -> Hb) "[Pt1 Gho1]".
    iDestruct (bkfrz_aligned with "Pt1") as %Hal1.
    (* The address of the hole. *)
    iApply wp_fupd.
    iApply (wp_wand with "[P G']").
    { iApply (wp_pctx_vbptrs_prog _ K (lty_size (OfTy ty)) G' x₀ bss p True%I t b with "[G'] P"); [solve_ndisj|by eapply pctx_mok_of_wf|].
      iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->". by iFrame. }
    iIntros (w) "(-> & _ & G' & P)".
    iDestruct (lc_weaken mh with "£k") as "£k"; [lia|].
    iMod (lc_fupd_elim_laterN with "£k Gho1") as "Gho1".
    (* Share the contents of the leaf, at its bytes. *)
    iMod (ofty_owned_share_atb _ mh with "LFT Wf InclT Hα H2 [£s] Pt1 Gho1") as "(H2 & #Pers & Leaf)";
      [solve_ndisj|exact sized|by rewrite ty_bsize_eq|..].
    { iApply (lc_weaken with "£s"). lia. }
    iAssert (bytes_shr α (gh+1) ty lK y ∗
      ty.(ty_shr) α y dh gh tid)%I as "#[GPt Shr]".
    { iDestruct "Leaf" as (? fbs' ->) "(_ & _ & #G & #$ & _)". iApply (bytes_xgrd_grd_mono with "G"); lia. }
    iMod ("Cl" $! (ShrBlocked (OfTy ty) α) (inl (PlaceIn y)) dh gh D [] 1%Qp True%I None tπh
      with "[//] [//] [//] [%] [%] [%] [//] [%] [%] [//] [//] [] ⧖ G' P [] [Leaf]") as "(Own & H1 & _)".
    { intros ??. apply prfn_rsv_in. }
    { solve_pmeta. }
    { apply lty_rok_in. }
    { lia. }
    { split; [apply hole_cond_same|apply hole_ucond_same]. }
    { iRight. iApply pat_mix_of_ok. by iApply (pat_ok_blft with "Inclα"); [apply pctx_no_shr_holds|]. }
    { done. }
    { iIntros "_ !>". iSplitL; [|done]. iExists (λ _, fbs). iFrame "Leaf". iPureIntro.
      intros π. by rewrite Htπ Hb. }
    iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
    iModIntro. iSplit; [iPureIntro; by destruct t, b|]. iFrame "L". iSplitR.
    { iExists _. iSplit; [by rewrite eval_path_of_val|].
      rewrite -(val_own_intro_sep _ _ _ _ _ D); [|done|by eapply syn_val_at_thin_ptr_valid].
      iFrame "⧖".
      destruct D as [|D']; [lia|].
      iApply (shr_bor_own_intro with "[] Shr"); [lia|lia|by rewrite ty_bsize_eq|done|].
      iApply (bytes_grd_later_mono with "GPt"). lia. }
    iExists _. iSplit; [done|].
    iApply (vplace_own_close with "⧖ [⧗p ⧗1]"); [by apply (lty_wf_plug_leaf K (OfTy ty))| |done].
    iDestruct (cumulative_time_receipt_sep with "[$⧗p $⧗1]") as "⧗".
    iApply (cumulative_time_receipt_mono with "⧗"). rewrite !lty_vnrc_plug /=.
    destruct (pctx_vne K); lia.
  Qed.

  (** Sharing a leaf at a fat position at its frozen bytes [fbs]: the shared-blocked leaf is at
      them. *)
  Lemma rofty_owned_share_at {𝔄} E m (ty: type 𝔄) α x fbs d g tid (l: thin_ptr) G :
    Timeless G → lazyE ⊆ E → ty_vvalid ty l x →
    llft_ctx -∗ α ⊑ ty_lft ty -∗ (G &&{↑NllftG}&&> @[α]) -∗ G -∗ £(d + 1) -∗
    vbytes_frz ty l x fbs -∗ ty.(ty_gho_own) x d g tid ={E}=∗
      G ∗ ty.(ty_gho_pers) x d g tid ∗ rshr_blocked_owned_b m ty α (PlaceIn x) (λ _, fbs) d g tid l.
  Proof.
    iIntros (? HE Hl) "#LFT #Incl #Gα G [£d £1] Pt Gho".
    have ?: ↑Nllft ⊆ E. { trans lazyE; [rewrite /lazyE; solve_ndisj|done]. }
    iDestruct (ty_gho_pers_impl with "Gho") as "#Pers".
    iDestruct (vbytes_frz_vsize with "Pt") as %Hvs.
    iDestruct (vbytes_frz_pbrel with "Pt") as %Hpb.
    iDestruct (vbytes_frz_length with "Pt") as %Hlen.
    iMod (llftl_borrow _ α (vbytes_frz ty l x fbs ∗ ty.(ty_gho_own) x d g tid)
      with "LFT [Pt Gho]") as "[Bor Inh]"; [done|by iFrame|].
    iMod (llftl_sep_split with "LFT Bor") as "[BorPt BorGho]"; [done|].
    iMod (llftl_bor_guard with "LFT BorPt") as "#GPt"; [done|].
    iMod (ty_share with "LFT Incl Pers Gα G BorGho") as "Upd"; [done..|].
    iMod (lc_step_fupdN_elim_later with "£d Upd") as ">[$ #Shr]".
    iModIntro. iSplitR; [done|]. rewrite /rshr_blocked_owned_b.
    iExists x, fbs. iSplitR; [done|]. iSplitR; [done|]. iSplitR; [done|].
    iSplitR.
    { iSplit; [|by iApply proph_obs_true]. iPureIntro. by rewrite Hlen Hvs. }
    iSplitR; [by iSplit|].
    iFrame "Shr". iIntros "#†α".
    iMod (fupd_mask_mono with "(Inh †α)") as "Pl"; [rewrite /lazyE; solve_ndisj|].
    iMod (lc_fupd_elim_later with "£1 Pl") as "[$ Gho]". iModIntro. by iNext.
  Qed.

  (** The share, at [α], of the body of a unique borrow (at [κ ⊒ α]) of a leaf at its current
      value [y]: the body becomes a compound body of one node ([ofty_uniq_cpd]), whose leaf is
      shared as an [Owned 0] leaf ([rofty_owned_share_at]); the body is closed at the
      shared-blocked node ([shr_blocked_uniq]), its observer unreserved. *)
  Lemma uniq_body_lift_share {𝔄} E κ ξi α (ty: type 𝔄) y d g tid l G :
    Timeless G → lazyE ⊆ E → ty_vvalid ty l y →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[α]) -∗ α ⊑ κ -∗ α ⊑ ty_lft ty -∗
    ⧖(S d `max` g) -∗ G -∗ £1 -∗ £(d + 1) -∗ ofty_uniq κ ξi ty (PlaceIn y) d g tid l ={E}=∗
      shr_blocked_uniq κ ξi ty α (PlaceIn y) d g tid l ∗ G.
  Proof.
    iIntros (? HE Hv) "#LFT #PROPH #UNIQ #Gα #Iακ #Iαt #⧖ G £1 £d H".
    have ?: ↑Nllft ∪ ↑prophN ⊆ E. { etrans; [|done]. rewrite /lazyE. set_solver. }
    iAssert (G &&{↑NllftG}&&> @[κ])%I as "#Gκ". { iApply (guards_transitive with "Gα Iακ"). }
    iMod (ofty_uniq_cpd with "LFT PROPH UNIQ Gκ G H") as "[C G]"; [done|].
    iMod (fractional.frac_split_guard_in_half NllftG G G with "G []")
      as (γh) "[A [B [#Gh #Back]]]"; [solve_ndisj|iApply guards_refl|].
    iAssert (fractional.half γh &&{↑NllftG}&&> @[κ])%I as "#Aκ". { iApply (guards_transitive with "Gh Gκ"). }
    iAssert (fractional.half γh &&{↑NllftG}&&> @[α])%I as "#Bα". { iApply (guards_transitive with "Gh Gα"). }
    iAssert (fractional.half γh &&{↑NllftG}&&> @[ty_lft ty])%I as "#Bty".
    { iApply (guards_transitive with "Bα Iαt"). }
    iMod (cpd_rebody_gen with "LFT PROPH UNIQ Aκ A C")
      as (κp x₀ tπ0) "(%Hcm & _ & #Inclp & _ & Upd & Close)"; [done|].
    iMod (lc_fupd_elim_later with "£1 Upd") as "Upd".
    iMod (guarded_upd_run with "Bty B Upd") as "(B & _ & %tπ1 & _ & N)"; [done|].
    iDestruct "N" as (bπ Htπ x' fbs -> ? Hb) "[Pt Gho]".
    iMod (rofty_owned_share_at E 0 ty α y fbs d g tid l with "LFT Iαt Bα B £d Pt Gho")
      as "(B & _ & S)"; [done|done|].
    iDestruct "S" as (x1 fbs1) "(%Hx1 & %Hpm1 & %Hb1 & [%Hl1 #Ob] & #Z & #Shr & Inh)".
    simpl in Hx1. subst x1.
    iMod ("Close" $! (leaf_cnode ty) (PatShrBlocked α PatLeaf) (inl (PlaceIn y)) d g [] 1%Qp True%I
      with "[%] [%] [] [] [Inh]") as "(C & A & _)".
    { intros ??. apply prfn_rsv_in. }
    { done. }
    { by iApply proph_obs_true. }
    { done. }
    { iIntros "_". iModIntro. iExists (λ _, bt_leaf fbs1).
      iSplitR; [iApply (proph_obs_impl with "Ob")=> π ?; by rewrite prfn_den_in|].
      iSplitR; [iPureIntro; by eapply prfn_bok_in|].
      iSplitR; [iNext; rewrite /pat_ok /=; iSplit; [iApply (llftl_incl_trans with "Iακ Inclp")|done]|].
      iSplitL; [|done]. iNext.
      destruct Hcm as (Hm0 & _ & _). rewrite prfn_pmeta_inl /= in Hm0. rewrite -Hm0.
      iApply (cpd_contents_shrblk_leaf κp ty α PatLeaf y (λ _, bt_leaf fbs1) d g tid l with "⧖").
      rewrite /leaf_cnode /= /bleaf /=. iExists (λ _, fbs1). iSplit; [done|].
      iExists y, fbs1. by iFrame "Ob Z Shr Inh". }
    iMod (fupd_mask_mono with "(Back A B)") as "$"; [etrans; [apply lazyE_NllftG|done]|].
    iModIntro. iFrame "C". rewrite /shr_lview /=. iSplit; [|done].
    iApply (vbytes_xgrd_grd_mono with "Z"). lia.
  Qed.

  (** The whole referent of the innermost unique borrow ([pctx_uend K = Some κ], in [Uniq κ]
      mode; see [design_docs/deep-projection-rules.md]), of any type (its
      pointers are valid, [pctx_vbptrs_uend_vsized]): the referent is shared at [α] in the body
      of the borrow ([uniq_body_lift_share]), the leaf becomes shared-blocked
      ([shr_blocked_uniq]); the borrow is kept. The shared reference is the pointer to the referent ([pctx_vptr]:
      a fat pointer for a slice). *)
  Lemma type_share_vplace_uend {𝔅 𝔄} E L p (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxVRoot K}
      (ty: type 𝔅) α κ :
    pctx_uend K = Some κ → elctx_sat E L (ty_outlives_E ty α) →
    lctx_lft_incl E L α (pctx_blft K) → lctx_lft_alive E L (pctx_lft K ⊓ α) →
    share_wp E L p K α (OfTy ty) ty (ShrBlocked (OfTy ty) α) 0.
  Proof.
    intros Hu Out Inclα Alv t b tid x₀ ζm D v Hp Hwf.
    iIntros "#LFT #LCNT #TIME #PROPH #UNIQ #E L #⧖ ⧗ _ _ ⧗p Own". have Hdl: 1 ≤ pctx_dlev K by apply pctx_vroot_dlev.
    have ?: Closed [] (pctx_vptr K p).
    { apply pctx_vptr_closed; [exact (pctx_pclosed_of_wf _ _ Hwf)|by eapply eval_path_closed]. }
    iDestruct (Out with "L E") as "#Out".
    iDestruct (elctx_interp_ty_outlives_E with "Out") as "#InclT".
    iDestruct (Inclα with "L E") as "#Inclα".
    iDestruct (Alv with "LCNT L E") as "#Alv".
    have Hκ := pctx_uend_ulfts K κ Hu.
    iDestruct (cumulative_time_receipt_sep 1 (S D) with "⧗") as "[⧗c ⧗1]".
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗c ⧖") as "[_ £]";
      [solve_ndisj|].
    iDestruct (cumulative_time_receipt_mono 1 with "⧗1") as "⧗1"; [lia|].
    iMod (llctx_interp_make_guarded with "L") as (γh) "[H1 [H2 [#Ghalf #Halfback]]]";
      [solve_ndisj|].
    iAssert (fractional.half γh &&{↑NllftG}&&> @[pctx_lft K ⊓ α])%I as "#Hua".
    { iApply (guards_transitive with "Ghalf"). iApply (guards_transitive with "Alv").
      iApply llftl_incl_glb; [|iApply llftl_intersect_incl_r].
      iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|]. iApply guards_refl. }
    iAssert (fractional.half γh &&{↑NllftG}&&> @[pctx_lft K])%I as "#Hu".
    { iApply (guards_transitive with "Hua"). iApply llftl_intersect_incl_l. }
    iAssert (fractional.half γh &&{↑NllftG}&&> @[α])%I as "#Hα".
    { iApply (guards_transitive with "Hua"). iApply llftl_intersect_incl_r. }
    set y := pctx_get K x₀.
    iDestruct (lc_weaken (pctx_vacc_cred K D + (D + 2)) with "£") as "[£a £s]";
      [have := pctx_vacc_cred_le K D; rewrite /advance_credits; nia|].
    iMod (vroot_bacc_gen K (OfTy ty) with "LFT PROPH UNIQ Hu H1 £a Own")
      as (G' dh gh tπh bkh bss) "(% & G' & #G'G & -> & %Hdh & %Hagr & _ & H & P & #UI & Cl)"; [solve_hnsl|done|solve_ndisj|solve_pmeta|solve_lshape|].
    destruct Hdh as (Hdh & Hgh & Hin).
    iEval (rewrite (pctx_kind_uniq K κ) //) in "H". iEval (rewrite /hole_bown) in "H".
    iEval (rewrite ltype_own_gcp_uniq) in "H".
    iEval (rewrite /pctx_vbcloser_gen (pctx_kind_uniq K κ) //) in "Cl". iEval (rewrite /hole_bown) in "Cl".
    set lK := pctx_vloc K (lty_size (OfTy ty)) x₀.
    iDestruct (pctx_vbptrs_uend_valid K κ with "P") as %HlK; [done|].
    iDestruct (pctx_vbptrs_uend_vsized K κ with "P") as %Hvs; [done|].
    iDestruct (pctx_vbptrs_uend_vptr K κ with "P") as "#Vpk"; [done|].
    iDestruct "H" as (? idx -> [Hpm Hpmv]) "Body".
    have Hv: ty_vvalid ty lK y by apply ty_vvalid_intro_vbsize.
    (* The pointer to the hole. *)
    iApply wp_fupd.
    iApply (wp_wand with "[P G']").
    { iApply (wp_pctx_vbb _ K (lty_size (OfTy ty)) G' x₀ bss p True%I t b with "[G'] P");
        [solve_ndisj|intros _; by eapply pctx_uend_ptail|by eapply pctx_mok_of_wf|].
      iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->". by iFrame. }
    iIntros (w) "(-> & _ & G' & P)".
    (* Share the referent of the borrow. *)
    iAssert (α ⊑ κ)%I as "#Inclακ".
    { iApply (llftl_incl_trans with "Inclα"). iApply pctx_blft_incl; [apply pctx_no_shr_holds|done]. }
    iAssert (⧖(S dh `max` gh))%I as "#⧖h".
    { iApply (persistent_time_receipt_mono with "⧖"). lia. }
    iDestruct (lc_weaken (1 + (dh + 1)) with "£s") as "[£1 £d]"; [lia|].
    have HE: lazyE ⊆ ⊤ ∖ ↑advN by rewrite /lazyE; solve_ndisj.
    iMod (uniq_body_lift_share _ κ (pctx_hξi K x₀) α ty y dh gh tid lK (fractional.half γh) _ HE Hv
      with "LFT PROPH UNIQ Hα Inclακ InclT ⧖h H2 £1 £d [Body]") as "[Hole H2]".
    { iExists y, idx. by iFrame "Body". }
    iDestruct "Hole" as "[#[GPt Shr] Hole]".
    iMod ("Cl" $! (ShrBlocked (OfTy ty) α) (inl (PlaceIn y)) dh gh D [] 1%Qp True%I None tπh
      with "[//] [//] [//] [%] [%] [%] [//] [%] [%] [//] [//] [] ⧖ G' P [] [Hole]") as "(Own & H1 & _)".
    { intros ??. apply prfn_rsv_in. }
    { solve_pmeta. }
    { apply lty_rok_in. }
    { lia. }
    { done. }
    { iRight. iApply pat_mix_of_ok. by iApply (pat_ok_blft with "Inclα"); [apply pctx_no_shr_holds|]. }
    { done. }
    { iIntros "_ !>". iSplit; [|done]. rewrite ltype_own_gcp_uniq ltype_own_uniq_iv /=.
      by iFrame "GPt Shr Hole". }
    iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
    iModIntro. iSplit; [done|]. iFrame "L". iSplitR.
    { iExists _. iSplit; [by rewrite eval_path_of_val|].
      rewrite -(val_own_intro_sep _ _ _ _ _ D); [|done|].
      2: { rewrite -ty_val_eq. exact (ptr_val_vvalid ty lK y Hv). }
      iFrame "⧖". destruct D as [|D']; [lia|].
      iApply (shr_bor_gho_of_view with "Vpk"). iApply (shr_view_depth_mono _ _ _ dh gh); [lia|lia|].
      by iFrame "GPt Shr". }
    iExists _. iSplit; [done|].
    iApply (vplace_own_close with "⧖ [⧗p ⧗1]"); [by apply (lty_wf_plug_leaf K (OfTy ty))| |done].
    iDestruct (cumulative_time_receipt_sep with "[$⧗p $⧗1]") as "⧗".
    iApply (cumulative_time_receipt_mono with "⧗"). rewrite !lty_vnrc_plug /=.
    destruct (pctx_vne K); lia.
  Qed.

  (** The shared reference is the root ([p ◁ₗ ShrLty (K2[lt]) κ]): any sub-place, at a
      lifetime included in the lifetime of its view. The place does not change. The root
      pointer (of kind [k]; [c]: of the metadata of the value of the referent) is the value of
      [ea]. *)
  Lemma share_vplace_pshr_root_at {ℭ 𝔅} `{!Sized ℭ} E L κ (K2: pctx ℭ 𝔅) (lt: lty ℭ) α
      tid x ζm D v (r: place_expr) (c: bool) (t b: bool) :
    (b → pe_kind (pctx_place K2 r) = MKThin) → pe_nonval r →
    lctx_lft_incl E L α (pctx_slft K2 κ) → lctx_lft_alive E L (pctx_lft (PShr κ K2)) →
    lty_wf (pctx_plug (PShr κ K2) lt) → (c → pctx_fat K2 true = false) → pctx_mok K2 c →
    (⌜v = MLitV (ptr_value x.1 (syn_pmeta x.2))⌝ -∗ ⌜lm_tvalid (syn_meta 𝔅)⌝ -∗
      vptr_ok x.1 x.2 -∗ pe_wp (pctx_mflag K2 false && c) (⊤ ∖ ↑advN) r (λ l0 pm0,
        ⌜l0 = x.1 ∧ (c → pm0 = syn_pmeta x.2)⌝)) -∗
    llft_ctx -∗ lcnt_ctx -∗ time_ctx -∗ elctx_interp E -∗ llctx_interp L -∗ ⧖D -∗ ⧗(S (S D)) -∗
    ⧗(lty_vnrc (pctx_plug (PShr κ K2) lt)) -∗
    vroot_own (pctx_plug (PShr κ K2) lt)
      (pctx_vrfn (PShr κ K2) x ζm (lty_rfn lt (pctx_get (PShr κ K2) x) ζm (pctx_vpath (PShr κ K2))))
      D tid v -∗
    WP pe_eval t b (pctx_place K2 r) @ ⊤ ∖ ↑advN {{ w,
      ⌜w = pe_tres t false (pctx_vloc (PShr κ K2) (lty_size lt) x) PMThin⌝ ∗ llctx_interp L ∗
      tctx_elt_interp tid (#(pctx_vloc (PShr κ K2) (lty_size lt) x) ◁ᵥ &shr{α} (lty_fold lt))
        (pctx_vloc (PShr κ K2) (lty_size lt) x, pctx_get (PShr κ K2) x) ∗
      ⌜lty_wf (pctx_plug (PShr κ K2) lt)⌝ ∗ ⧖D ∗ ⧗(lty_vnrc (pctx_plug (PShr κ K2) lt)) ∗
      vroot_own (pctx_plug (PShr κ K2) lt)
        (pctx_vrfn (PShr κ K2) x ζm (lty_rfn lt (pctx_get (PShr κ K2) x) ζm (pctx_vpath (PShr κ K2))))
        D tid v }}.
  Proof.
    iIntros (Hb Hr Inclα Alv Hwf Hcf Hmk) "WPa #LFT #LCNT #TIME #E L #⧖ ⧗ ⧗p Own". simpl.
    have ? : PctxSized K2 by apply (pctx_sized_shr_of_wf PHole κ K2 lt Hwf).
    iDestruct (Inclα with "L E") as "#Inclα".
    iDestruct (Alv with "LCNT L E") as "#Alv".
    iMod (share_wp_credits with "TIME ⧗ ⧖") as "[£ #⧖S]"; [solve_ndisj|]. iApply wp_fupd.
    iMod (llctx_interp_make_guarded with "L") as (γh) "[H1 [H2 [#Ghalf #Halfback]]]";
      [solve_ndisj|].
    iAssert (fractional.half γh &&{↑NllftG}&&> @[pctx_lft' K2 κ])%I as "#Hs".
    { iApply (guards_transitive with "Ghalf"). iApply (guards_transitive with "Alv").
      rewrite pctx_lft_shr. iApply guards_refl. }
    iDestruct (lc_weaken (pshr_cred D) with "£") as "£a";
      [have := pshr_cred_step D; lia|].
    iApply (wp_pshr_open_root_gen _ κ K2 lt (pctx_plug K2 lt) x D tid v r c (fractional.half γh) t b
      with "Hs H1 £a WPa Own"); [done|done|solve_ndisj|done|done|done|done|].
    iIntros (dh Hdh (Hin2 & Hvin & _ & Hal)) "H1 Own #V".
    iEval (rewrite node_view_sized) in "V".
    iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
    iModIntro. iSplit; [done|]. iFrame "L". iSplitR "Own ⧗p"; [|iSplit; [done|]; iFrame "⧖ ⧗p Own"].
    { rewrite tctx_val_val. iExists D. iFrame "⧖". iSplit.
      { iDestruct "V" as "(VPt & _)". iEval (rewrite vbytes_grd_sized) in "VPt".
        iDestruct (bytes_grd_valid with "VPt") as %?.
        iPureIntro. by eapply syn_val_at_thin_ptr_valid. }
      destruct D as [|D']; [lia|].
      iDestruct (shr_view_depth_mono _ _ _ _ _ D' (S D') with "V") as "#V'"; [lia|lia|].
      iApply (shr_bor_gho_of_view with "[]"); [iEval (rewrite vptr_ok_Sized); by iPureIntro|].
      by iApply (shr_view_lft_mono with "Inclα V'"). }
  Qed.

  Lemma type_share_vplace_pshr_root {ℭ 𝔅} `{!Sized ℭ} E L p κ (K2: pctx ℭ 𝔅) (lt: lty ℭ) α :
    lctx_lft_incl E L α (pctx_slft K2 κ) → lctx_lft_alive E L (pctx_lft (PShr κ K2)) →
    share_wp E L p (PShr κ K2) α lt (lty_fold lt) lt 0.
  Proof.
    iIntros (Inclα Alv t b tid x ζm D v Hp Hwf) "#LFT #LCNT #TIME _ _ #E L #⧖ ⧗ _ _ ⧗p Own".
    rewrite (syn_pmeta_sized _ sized). cbn [pctx_place].
    iApply (wp_wand with "[-]").
    { iApply (share_vplace_pshr_root_at _ _ _ _ _ _ _ x ζm _ _ _ (negb (pctx_fat K2 true)) t b
        with "[] LFT LCNT TIME E L ⧖ ⧗ ⧗p Own");
        [intros _; apply pctx_place_kind_thin; [done|apply syn_kind_sized, sized]|done|done|done|done|by destruct (pctx_fat K2 true)|apply pctx_mok_nfat; by eapply (pctx_mok_shr_of_wf PHole)|].
      iIntros (-> Htv) "#Vp". cbn [pe_wp]. iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->".
      iExists x.1, (syn_pmeta x.2). iSplit; [iPureIntro; split; [done|apply syn_kind_pmeta]|].
      iSplit; [by iApply (vptr_ok_dok with "Vp")|done]. }
    iIntros (w) "(-> & $ & $ & % & ⧖' & ⧗p & Own)". iSplitR; [iPureIntro; by destruct t, b|].
    iExists _. iSplit; [done|].
    iEval (rewrite vplace_own_open). iSplit; [done|]. iExists D. by iFrame.
  Qed.

  (** A share at the root [ptr_value l pm] of a place below a shared reference, as the
      evaluation [e] of the pointer to the hole (the programs of the second part of the
      projection rules, [type_share_proj_instr]). *)
  Lemma type_share_root_local_instr {ℭ 𝔅} E L I l pm κ (K2: pctx ℭ 𝔅) (lt: lty ℭ) (ty: type ℭ) α e :
    (lty_wf (pctx_plug (PShr κ K2) lt) → Closed [] e) →
    (∀ tid x ζm D, lty_wf (pctx_plug (PShr κ K2) lt) →
      llft_ctx -∗ lcnt_ctx -∗ time_ctx -∗ elctx_interp E -∗ llctx_interp L -∗ ⧖D -∗ ⧗(S (S D)) -∗
      ⧗(lty_vnrc (pctx_plug (PShr κ K2) lt)) -∗
      vroot_own (pctx_plug (PShr κ K2) lt) (pctx_vrfn (PShr κ K2) x ζm
        (lty_rfn lt (pctx_get (PShr κ K2) x) ζm (pctx_vpath (PShr κ K2)))) D tid (MLitV (ptr_value l pm)) -∗
      WP e @ ⊤ ∖ ↑advN {{ w,
        ⌜w = MLitV (ptr_value (pctx_vloc (PShr κ K2) (lty_size lt) x) (syn_pmeta (pctx_get (PShr κ K2) x)))⌝ ∗
        llctx_interp L ∗
        tctx_elt_interp tid (MLitV (ptr_value (pctx_vloc (PShr κ K2) (lty_size lt) x)
          (syn_pmeta (pctx_get (PShr κ K2) x))) ◁ᵥ &shr{α} ty)
          (pctx_vloc (PShr κ K2) (lty_size lt) x, pctx_get (PShr κ K2) x) ∗
        ⧗(lty_vnrc (pctx_plug (PShr κ K2) lt)) ∗
        vroot_own (pctx_plug (PShr κ K2) lt) (pctx_vrfn (PShr κ K2) x ζm
          (lty_rfn lt (pctx_get (PShr κ K2) x) ζm (pctx_vpath (PShr κ K2)))) D tid (MLitV (ptr_value l pm)) }}) →
    typed_instr E L I +[MLitV (ptr_value l pm) ◁ₗ pctx_plug (PShr κ K2) lt] (&ˢ e)
      (λ v, +[v ◁ᵥ &shr{α} ty; MLitV (ptr_value l pm) ◁ₗ pctx_plug (PShr κ K2) lt])
      (λ post '-[x], post -[(pctx_vloc (PShr κ K2) (lty_size lt) x.1, pctx_get (PShr κ K2) x.1); x]).
  Proof.
    intros He Hs.
    iIntros (tid post mask iκs [x []]) "#LFT #LCNT #TIME #PROPH #UNIQ #E L I [T _] Obs".
    destruct x as [x ζm]. iDestruct "T" as (v Hp) "T". iEval (rewrite vplace_own_open) in "T".
    iDestruct "T" as (Hwf D) "(#⧖ & ⧗p & Own)". rewrite eval_path_of_val in Hp. injection Hp as <-.
    have ? := He Hwf.
    rewrite /share. iApply (wp_cumulative_time_receipt_linear with "TIME ⧖"); [solve_ndisj|].
    iIntros "⧗". wp_bind e.
    iApply (wp_wand with "[L ⧗ ⧗p Own]"); [by iApply (Hs tid x ζm D Hwf with "LFT LCNT TIME E L ⧖ ⧗ ⧗p Own")|].
    iIntros (w) "(-> & L & W & ⧗p & Own)". wp_pure _.
    iExists -[(pctx_vloc (PShr κ K2) (lty_size lt) x, pctx_get (PShr κ K2) x); (x, ζm)].
    iFrame "L I Obs W". iSplit; [|done]. iExists _.
    iSplit; [done|]. by iApply (vplace_own_close (PShr κ K2) _ _ _ D with "⧖ ⧗p Own").
  Qed.

  (** The share of a sized place below the shared reference [ptr_value l pm] at the root, from
      the evaluation of its referent ([PELocal]: the pair of the pointer, for [m], or of the
      address [l], and the flag [aligned]). *)
  Lemma type_share_vplace_pshr_root_local_instr {ℭ 𝔅} `{!Sized ℭ} E L I l pm κ (K2: pctx ℭ 𝔅)
      (lt: lty ℭ) α (m: bool) :
    lctx_lft_incl E L α (pctx_slft K2 κ) → lctx_lft_alive E L (pctx_lft (PShr κ K2)) →
    (pctx_mflag K2 false = true → m = true) → (m = true → pctx_mflag K2 false = false → pm = PMThin) →
    typed_instr E L I +[MLitV (ptr_value l pm) ◁ₗ pctx_plug (PShr κ K2) lt]
      (&ˢ (pe_ptr (pctx_place K2 (PELocal (pe_tres true m l pm)))))
      (λ v, +[v ◁ᵥ &shr{α} (lty_fold lt); MLitV (ptr_value l pm) ◁ₗ pctx_plug (PShr κ K2) lt])
      (λ post '-[x], post -[(pctx_vloc (PShr κ K2) (lty_size lt) x.1,
        pctx_get (PShr κ K2) x.1); x]).
  Proof.
    intros Inclα Alv Hm1 Hm2. apply type_share_root_local_instr.
    { intros Hwf. apply pe_ptr_closed, pctx_place_closed.
      split; [exact (pctx_pclosed_of_wf (PShr κ K2) _ Hwf)|apply is_closed_of_val]. }
    iIntros (tid x ζm D Hwf) "#LFT #LCNT #TIME #E L #⧖ ⧗ ⧗p Own".
    have Hmk : pctx_mok K2 (negb (pctx_fat K2 true)).
    { apply pctx_mok_nfat. by eapply (pctx_mok_shr_of_wf PHole). }
    iApply (wp_wand with "[-]").
    { iApply (share_vplace_pshr_root_at _ _ _ _ _ _ _ x ζm _ _ _ (negb (pctx_fat K2 true)) false true
        with "[] LFT LCNT TIME E L ⧖ ⧗ ⧗p Own");
        [intros _; apply pctx_place_kind_thin; [done|apply syn_kind_sized, sized]|done|done|done|done|
         by destruct (pctx_fat K2 true)|done|].
      iIntros (Hv _) "_". rewrite pctx_mflag_andc //.
      iApply (pe_wp_local_tup _ m _ l pm x.1 (syn_pmeta x.2)); [done|done|done|].
      iPureIntro. split; [done|by intros _]. }
    iIntros (w) "(-> & $ & W & _ & _ & $ & $)". rewrite (syn_pmeta_sized _ sized). by iFrame.
  Qed.

  (** Below the shared reference at the hole of [K1] (below a root owned pointer or unique
      borrow): [&( *r).f] for [r: &T], [&( **x).0] for [x: &mut &(T, U)], … The place does not
      change; [K1]'s borrows need only be alive during the instruction. *)
  Lemma type_share_vplace_pshr {ℭ 𝔅 𝔄} `{!Sized ℭ} E L p (K1: pctx (at_thin_ptrₛ 𝔅) 𝔄)
      `{!PctxNoShr K1} `{!PctxVRoot K1} κ (K2: pctx ℭ 𝔅) (lt: lty ℭ) α :
    let K := pctx_app K1 (PShr κ K2) in
    lctx_lft_incl E L α (pctx_slft K2 κ) → lctx_lft_alive E L (pctx_lft K) →
    share_wp E L p K α lt (lty_fold lt) lt 0.
  Proof.
    intros K Inclα Alv t b tid x₀ ζm D v Hp Hwf.
    rewrite /K pctx_plug_app pctx_vprog_app // pctx_vrfn_app_shr (syn_pmeta_sized _ sized).
    cbn [pctx_vrkind pctx_place].
    rewrite /K pctx_plug_app in Hwf. rewrite pctx_vloc_app_shr pctx_get_app /=.
    iIntros "#LFT #LCNT #TIME #PROPH #UNIQ #E L #⧖ ⧗ _ _ ⧗p Own".
    iDestruct (Inclα with "L E") as "#Inclα".
    iDestruct (Alv with "LCNT L E") as "#Alv".
    iMod (share_wp_credits with "TIME ⧗ ⧖") as "[£ #⧖S]"; [solve_ndisj|]. iApply wp_fupd.
    iMod (llctx_interp_make_guarded with "L") as (γh) "[H1 [H2 [#Ghalf #Halfback]]]";
      [solve_ndisj|].
    iAssert (fractional.half γh &&{↑NllftG}&&>
      @[pctx_lft K1 ⊓ pctx_lft' K2 κ])%I as "#Hus".
    { iApply (guards_transitive with "Ghalf"). iApply (guards_transitive with "Alv").
      iApply pctx_lft_app_shr. exact (pctx_no_opened_shr_of_wf _ _ _ _ Hwf). }
    iAssert (fractional.half γh &&{↑NllftG}&&> @[pctx_lft K1])%I
      as "#Hu". { iApply (guards_transitive with "Hus"). iApply llftl_intersect_incl_l. }
    iAssert (fractional.half γh &&{↑NllftG}&&> @[pctx_lft' K2 κ])%I as "#Hs".
    { iApply (guards_transitive with "Hus"). iApply llftl_intersect_incl_r. }
    iDestruct (lc_weaken (pshr_cred D) with "£") as "£a";
      [have := pshr_cred_step D; lia|].
    set y := pctx_get K1 x₀.
    iApply (wp_pshr_open _ K1 κ K2 lt (pctx_plug K2 lt) x₀ ζm D tid _ p (fractional.half γh) t b
      with "LFT PROPH UNIQ Hu Hs H1 £a ⧖ [] Own"); [solve_ndisj|done|done|done|..].
    { iApply wp_wand; [by iApply wp_eval_path|]. by iIntros (?) "->". }
    iIntros (dh Hdh (Hin1 & Hin2 & Hvin & _ & Hal)) "H1 Own #V".
    iEval (rewrite node_view_sized) in "V".
    iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
    iModIntro. iSplit; [iPureIntro; by destruct t, b|]. iFrame "L". iSplitR "Own ⧗p".
    { rewrite tctx_val_val. iExists D. iFrame "⧖". iSplit.
      { iDestruct "V" as "(VPt & _)". iEval (rewrite vbytes_grd_sized) in "VPt".
        iDestruct (bytes_grd_valid with "VPt") as %?.
        iPureIntro. by eapply syn_val_at_thin_ptr_valid. }
      destruct D as [|D']; [lia|].
      iDestruct (shr_view_depth_mono _ _ _ _ _ D' (S D') with "V") as "#V'"; [lia|lia|].
      iApply (shr_bor_gho_of_view with "[]"); [iEval (rewrite vptr_ok_Sized); by iPureIntro|].
      by iApply (shr_view_lft_mono with "Inclα V'"). }
    iExists _. iSplit; [done|]. by iApply (vplace_own_close with "⧖ ⧗p").
  Qed.

  (** ** Sharing in a view

      The shared view of the hole of [K] in the view of a place at [l] (the referent of a
      resolved unique borrow, at [κ], at a valid location): the access to a sub-place of the
      view ([view_pctx_acc]) down to the hole (an unblocked leaf, shared at the lifetime of the
      view; a compound place, from the views of its parts, [vcleaf_view_shared], at the valid
      location of the hole, [view_pctx_valid]) or to the first shared reference, whose shared view is then pushed through the
      rest of the context ([shr_pctx_view]). The base address [e] is evaluated first; [R] is
      what its evaluation keeps. The view is given back at once. *)
  Lemma wp_view_sacc {ℭ 𝔅} `{!Sized ℭ} E (K: pctx ℭ 𝔅) `{!PctxSized K} `{!pctx_read K} κ (lt: lty ℭ) (ty: type ℭ)
      El Ll α m z ζm q d g tid (l: thin_ptr) M (G R: iProp Σ) (r: place_expr) (t b: bool) (Φ: val → iProp Σ) :
    (syn_kind 𝔅 = MKThin → pe_kind r = MKThin) → ↑NllftG ⊆ E → pe_nonval r → pctx_mok K false → Timeless G → pctx_vsleaf El Ll K α lt ty ∨ pctx_vcsleaf El Ll K α lt ty →
    d ≤ M → g ≤ M → ptr_valid_range l (syn_vbsize z) → thin_ptr_aligned l (syn_align 𝔅) →
    let V := lty_view (pctx_plug K lt) κ m (pctx_pat K (lty_pat lt))
      (pctx_rfn K z ζm q (lty_rfn lt (pctx_get K z) ζm (pctx_path K q))) d g tid l in
    (G &&{↑NllftG}&&> @[pctx_lft' K κ]) -∗ G -∗ £(view_cred M) -∗ V -∗
    pe_wp false E r (λ l0 _, ⌜l0 = l⌝ ∗ R) -∗
    (∀ dh, ⌜dh ≤ d ∧ thin_ptr_aligned (pctx_thin_ptr K (lty_size lt) z l) (syn_align ℭ)⌝ -∗
      shr_view (pctx_vslft K κ lt) ty (pctx_get K z) dh M tid (pctx_thin_ptr K (lty_size lt) z l) -∗
      R -∗ G -∗ V -∗ Φ (pe_tres t false (pctx_thin_ptr K (lty_size lt) z l) PMThin)) -∗
    WP pe_eval t b (pctx_place K r) @ E {{ Φ }}.
  Proof.
    intros Hrk HE Hr Hmk ? Hl Hd Hg Hvz Hal0 V.
    have Hb : b → pe_kind (pctx_place K r) = MKThin.
    { intros _. apply pctx_place_kind_thin; [done|apply syn_kind_sized, sized]. } subst V. iIntros "#Gs G £ V WPe HΦ".
    iApply wp_fupd.
    (* A compound place below a shared reference is shared as any place there, and below a
       nested resolved unique borrow the view is empty. *)
    assert (Hcs : pctx_vsleaf El Ll K α lt ty ∨
      (pctx_no_shr K ∧ pctx_swf K ∧ pctx_tpmok K ∧ pctx_vcsleaf El Ll K α lt ty) ∨
      (∃ 𝔅' κ' (K1: pctx (uniq_borₛ 𝔅') 𝔅) (K2: pctx ℭ 𝔅'),
        K = pctx_app K1 (PResUniq κ' K2) ∧ pctx_owned K1 ∧ pctx_swf K1 ∧ pctx_tpmok K1)).
    { destruct Hl as [Hl|Hl]; [by left|].
      destruct (pctx_read_split K ltac:(assumption))
        as [(HK & Hsw & Htm)|[(𝔅' & κ' & K1 & K2 & -> & HK1 & _)|
          (𝔅' & κ' & K1 & K2 & -> & HK1 & Hsw & Htm & _)]].
      - right; left. by split_and!.
      - left. apply pctx_vsleaf_app_r; [done|]. by destruct Hl as (_ & _ & _ & ->).
      - right; right. by eexists _, _, _, _. }
    clear Hl. destruct Hcs as [Hl|[(HK & Hsw & Htm & Hc & Hvc & _ & ->)|
      (𝔅' & κ' & K1 & K2 & -> & HK1 & Hsw & Htm)]].
    2: { (* A compound place below no shared reference: shared from the views of its parts. *)
      have ? : PctxNoShr K := HK. have ? : PctxSwf K := conj Hsw Htm.
      rewrite pctx_vslft_noshr // /lty_vslft Hc.
      iDestruct (view_pctx_valid K κ lt m (lty_pat lt) _ z ζm q d g tid l with "V")
        as "[V %Hval]"; [apply sized|solve_lshape|done|].
      iDestruct (view_pctx_acc K κ lt m (lty_pat lt) _ z ζm q d g tid l G with "Gs V")
        as (dh gh) "([%Hdh [%Hgh %Hin]] & Vh & #Gp & [Cl _])"; [solve_lshape|apply prfn_pmeta_syn_sized, sized|..].
      iDestruct (vcleaf_view_shared with "Vh") as "[Vh #Vs0]"; [done| |].
      { rewrite /lty_size. by apply Hval. }
      iAssert (shr_view (pctx_slft K κ ⊓ lty_rlft lt) (lty_fold lt) (pctx_get K z) dh M tid
        (pctx_thin_ptr K (lty_size lt) z l)) as "#Vs".
      { iApply (shr_view_depth_mono _ _ _ dh gh with "Vs0"); lia. }
      iDestruct (lc_weaken (2 * (g + 1) * pctx_dlev K) with "£") as "£s";
        [rewrite /view_cred; nia|].
      iApply (wp_pctx_sexpr_b E K (lty_size lt) (g + 1) G z l r t b); [done|done|done|by apply pctx_mokb_flag|].
      iApply (pe_wp_mono with "[-WPe] WPe"). iIntros (l0 pm0) "[-> R]".
      iFrame "Gp £s G". iSplit; [done|]. iIntros "G !>".
      iDestruct (pctx_sguards_aligned K with "Gp") as %HalK; [apply pctx_sized_prop|].
      iApply ("HΦ" with "[%] Vs R G"); [split; [lia|by apply HalK]|].
      iApply ("Cl" $! lt (lty_pat lt) _ dh gh d g with "[//] [//] [%] [//] [//] [%] [%] Vh"); [by right|lia|right; apply hole_vsame_refl]. }
    destruct (pctx_read_split K ltac:(assumption))
      as [(HK & Hsw & Htm)|[(𝔅' & κ' & K1 & K2 & -> & HK1 & Hsw & Htm)|
        (𝔅' & κ' & K1 & K2 & -> & HK1 & Hsw & Htm & _)]].
    - (* Below no shared reference: the leaf is shared in the view. *)
      have ? : PctxNoShr K := HK. have ? : PctxSwf K := conj Hsw Htm.
      have Hl' := pctx_vsleaf_noshr El Ll K α lt ty HK Hl.
      rewrite pctx_vslft_noshr //.
      inversion Hl'; subst.
      + (* An unblocked leaf, shared at the lifetime of the view. *)
        iDestruct (view_pctx_acc K κ (OfTy ty) m (lty_pat (OfTy ty)) _ z ζm q d g tid l G with "Gs V") as (dh gh) "([%Hdh [%Hgh %Hin]] & #Vh & #Gp & [Cl _])"; [solve_lshape|apply prfn_pmeta_syn_sized, sized|..].
        iEval (rewrite /= /view_leaf) in "Vh".
        iDestruct "Vh" as (z' ->) "(#Gpt & #Shr)".
        iAssert (shr_view (pctx_slft K κ) ty (pctx_get K z) dh M tid
          (pctx_thin_ptr K (lty_size (OfTy ty)) z l)) as "#Vs".
        { iApply (shr_view_depth_mono _ _ _ dh gh); [lia|lia|].
          by iFrame "Gpt Shr". }
        iDestruct (lc_weaken (2 * (g + 1) * pctx_dlev K) with "£") as "£s";
          [rewrite /view_cred; nia|].
        iApply (wp_pctx_sexpr_b E K (lty_size (OfTy ty)) (g + 1) G z l r t b); [done|done|done|by apply pctx_mokb_flag|].
        iApply (pe_wp_mono with "[-WPe] WPe"). iIntros (l0 pm0) "[-> R]".
        iFrame "Gp £s G". iSplit; [done|]. iIntros "G !>".
        iDestruct (pctx_sguards_aligned K with "Gp") as %HalK; [apply pctx_sized_prop|].
      iApply ("HΦ" with "[%] Vs R G"); [split; [lia|by apply HalK]|].
        iApply ("Cl" $! (OfTy ty) (lty_pat (OfTy ty)) _ dh gh d g with "[//] [//] [%] [//] [//] [%] [%]");
          [by right|lia|right; apply hole_vsame_refl|].
        rewrite /= /view_leaf. iExists (pctx_get K z). by iFrame "Gpt Shr".
      + (* A shared-blocked place (at [β]), shared at the lifetime of the view and [β]. *)
        rename select (lty_shrin _) into Hsh.
        destruct (lty_ofty_case lt0) as [[ty ->]|Hn]; last first.
        { (* A compound place: its view is its shared view. *)
          iDestruct (view_pctx_acc K κ (ShrBlocked lt0 β) m (lty_pat (ShrBlocked lt0 β)) _ z ζm q
            d g tid l G with "Gs V") as (dh gh) "([%Hdh [%Hgh %Hin]] & Vh & #Gp & [Cl _])"; [solve_lshape|apply prfn_pmeta_syn_sized, sized|..].
          iEval (cbn [lty_view]; rewrite Hn /=) in "Vh". iDestruct "Vh" as "#Vh".
          have Hz : syn_sized ℭ by rename select (Sized ℭ) into Hz'; exact Hz'.
          have He : ∀ 𝔇, ℭ = sliceₛ 𝔇 → syn_sized 𝔇 by intros ? ->; apply syn_sized_slice in Hz.
          iAssert (shr_view (pctx_slft K κ ⊓ β) (lty_fold lt0) (pctx_get K z) dh M tid
            (pctx_thin_ptr K (lty_size (ShrBlocked lt0 β)) z l)) as "#Vs".
          { iDestruct "Vh" as (y' Hy') "Vh'".
            rewrite -(lty_rfn_sval_exact lt0 Hsh (or_introl Hz) He _ _ _ _ Hy').
            iApply (shr_view_depth_mono _ _ _ dh gh with "Vh'"); lia. }
          rewrite /lty_vslft /= Hn /=.
          iDestruct (lc_weaken (2 * (g + 1) * pctx_dlev K) with "£") as "£s";
            [rewrite /view_cred; nia|].
          iApply (wp_pctx_sexpr_b E K (lty_size (ShrBlocked lt0 β)) (g + 1) G z l r t b); [done|done|done|by apply pctx_mokb_flag|].
          iApply (pe_wp_mono with "[-WPe] WPe"). iIntros (l0 pm0) "[-> R]".
          iFrame "Gp £s G". iSplit; [done|]. iIntros "G !>".
          iDestruct (pctx_sguards_aligned K with "Gp") as %HalK; [apply pctx_sized_prop|].
      iApply ("HΦ" with "[%] Vs R G"); [split; [lia|by apply HalK]|].
          iApply ("Cl" $! (ShrBlocked lt0 β) (lty_pat (ShrBlocked lt0 β)) _ dh gh d g
            with "[//] [//] [%] [//] [%] [%] [%]");
            [by right|exact (lty_rfn_lshape _ _ _ _)|lia|right; apply hole_vsame_refl|].
          by rewrite /= Hn /=. }
        iDestruct (view_pctx_acc K κ (ShrBlocked (OfTy ty) β) m (lty_pat (ShrBlocked (OfTy ty) β)) _ z ζm q
          d g tid l G with "Gs V") as (dh gh) "([%Hdh [%Hgh %Hin]] & Vh & #Gp & [Cl _])"; [solve_lshape|apply prfn_pmeta_syn_sized, sized|..].
        iEval (rewrite /= /view_leaf) in "Vh".
        iDestruct "Vh" as (z' ->) "(#Gpt & #Shr)".
        iAssert (shr_view (pctx_slft K κ ⊓ β) ty (pctx_get K z) dh M tid
          (pctx_thin_ptr K (lty_size (ShrBlocked (OfTy ty) β)) z l)) as "#Vs".
        { iApply (shr_view_depth_mono _ _ _ dh gh); [lia|lia|].
          by iFrame "Gpt Shr". }
        iDestruct (lc_weaken (2 * (g + 1) * pctx_dlev K) with "£") as "£s";
          [rewrite /view_cred; nia|].
        iApply (wp_pctx_sexpr_b E K (lty_size (ShrBlocked (OfTy ty) β)) (g + 1) G z l r t b); [done|done|done|by apply pctx_mokb_flag|].
        iApply (pe_wp_mono with "[-WPe] WPe"). iIntros (l0 pm0) "[-> R]".
        iFrame "Gp £s G". iSplit; [done|]. iIntros "G !>".
        iDestruct (pctx_sguards_aligned K with "Gp") as %HalK; [apply pctx_sized_prop|].
      iApply ("HΦ" with "[%] Vs R G"); [split; [lia|by apply HalK]|].
        iApply ("Cl" $! (ShrBlocked (OfTy ty) β) (lty_pat (ShrBlocked (OfTy ty) β)) _ dh gh d g
          with "[//] [//] [%] [//] [//] [%] [%]"); [by right|lia|right; apply hole_vsame_refl|].
        rewrite /= /view_leaf. iExists (pctx_get K z). by iFrame "Gpt Shr".
    - (* Below a shared reference at the hole of [K1] in the view. *)
      have ? : PctxNoShr K1 := HK1. have ? : PctxSwf K1 := conj Hsw Htm.
      have Hl' := pctx_vsleaf_app El Ll K1 (PShr κ' K2) α lt ty HK1 Hl. simpl in Hl'. subst ty.
      rewrite pctx_plug_app pctx_pat_app pctx_rfn_app pctx_get_app pctx_path_app_ctx
        pctx_place_app pctx_thin_ptr_app pctx_lft'_app // pctx_vslft_app // ?pctx_slft_app //.
      cbn [pctx_plug pctx_pat pctx_rfn pctx_get pctx_lft' pctx_slft pctx_vslft pctx_thin_ptr].
      iDestruct (view_pctx_shr_no_opened with "V") as "[V [%Hno1 %Hno2]]".
      rewrite (pctx_lft'_slft_noshr K1) //.
      iDestruct (view_pctx_acc K1 κ (ShrLty (pctx_plug K2 lt) κ') m PatLeaf
        (inl (PlaceIn (pctx_get K1 z))) z ζm q d g tid l G with "[] V")
        as (dh gh) "([%Hdh [%Hgh %Hin]] & Vh & #Gp & [Cl _])"; [solve_lshape|by rewrite prfn_pmeta_inl|..].
      { iApply (guards_transitive with "Gs"). rewrite (pctx_lft'_slft_noshr K1) //.
        iApply llftl_incl_trans; [by iApply pctx_lft'_incl|]. iApply llftl_intersect_incl_l. }
      set y := pctx_get K1 z. set κh := pctx_slft K1 κ.
      set lh := pctx_thin_ptr K1 (lty_size (ShrLty (pctx_plug K2 lt) κ')) z l.
      iDestruct "Vh" as "[Vl %Hvin]". iEval (rewrite /= /view_leaf) in "Vl".
      iDestruct "Vl" as (? ->) "#(Gb & Shr)".
      simpl in Hvin. have Hvin0 := Hvin. apply lty_vin_plug in Hvin as (Hvin2 & _ & Hfe).
      iDestruct (lc_weaken (2 * (g + 1) * pctx_dlev K1 + (dh * (gh + 3) +
        2 * (g + 1) * (M + 1))) with "£") as "(£s & £v & £s2)".
      { rewrite /view_cred. nia. }
      iMod (shr_pctx_view (PShr κ' K2) κh lt y dh gh tid lh G with "[] £v []")
        as "[#Gp2 [%Hal2 (%dh' & %Hdh' & #Vh2)]]".
      { done. }
      { done. }
      { rename select (PctxSized _) into HS. by apply pctx_sized_app in HS as [_ ?]. }
      { done. }
      { iExact "Gs". }
      { rewrite /node_view /= /shr_view. by iFrame "Gb Shr". }
      iEval (rewrite node_view_sized) in "Vh2".
      iDestruct (shr_view_depth_mono _ _ _ dh' gh dh' M with "Vh2") as "#Vh2'"; [lia|lia|].
      iApply (wp_pctx_sexpr_b E (PShr κ' K2) (lty_size lt) (gh + 1) G y lh (pctx_place K1 r) t b);
        [intros _; cbn [pctx_place]; apply pctx_place_kind_thin; [done|apply syn_kind_sized, sized]|done
        |apply pctx_place_nonval, Hr|exact (pctx_mokb_flag _ _ _ (pctx_mok_app_r _ _ _ _ Hmk))|].
      iApply (pctx_sguards_pe_wp E K1 (lty_size (ShrLty (pctx_plug K2 lt) κ')) (g + 1) G z l r false);
        [done|done|by intros []|exact (pctx_mok_app_l _ _ _ _ Hmk)|].
      rewrite andb_false_r. iApply (pe_wp_mono with "[-WPe] WPe"). iIntros (l0 pm0) "[-> R]".
      iSplit; [iPureIntro; split; [done|by intros []]|]. iSplitR; [iExact "Gp"|]. iSplitL "£s"; [iExact "£s"|].
      iSplitL "G"; [iExact "G"|]. iIntros "G".
      iSplit; [done|]. iSplitR; [iExact "Gp2"|].
      iSplitL "£s2"; [iApply (lc_weaken with "£s2"); simpl in *; nia|].
      iSplitL "G"; [iExact "G"|]. iIntros "G !>".
      iApply ("HΦ" with "[%] Vh2' R G"); [split; [simpl in *; lia|done]|].
      iApply ("Cl" $! (ShrLty (pctx_plug K2 lt) κ') PatLeaf (inl (PlaceIn y)) dh gh d g
        with "[//] [//] [%] [//] [//] [%] [%] []"); [by right|lia|right; apply hole_vsame_refl|].
      rewrite /=. iSplit; [|done]. rewrite /view_leaf. iExists y. by iFrame "Gb Shr".
    - (* A resolved unique borrow in a view: nothing is shareable. *)
      by have := pctx_vsleaf_app El Ll K1 (PResUniq κ' K2) α lt ty (pctx_owned_noshr K1 HK1) Hl.
    - (* A compound place below a nested resolved unique borrow: its view is empty. *)
      have ? : PctxNoShr K1 := pctx_owned_noshr K1 HK1. have ? : PctxSwf K1 := conj Hsw Htm.
      rewrite pctx_plug_app pctx_pat_app pctx_rfn_app.
      iDestruct (view_pctx_acc K1 κ (ResUniqLty (pctx_plug K2 lt) κ') m _ _ _ _ _ _ _ _ _ _ with "[] V")
        as (dh gh) "(_ & [] & _)"; [solve_lshape|by apply prfn_pmeta_syn_sized|..].
      iApply guards_refl.
  Qed.

  (** Below a resolved unique borrow at the hole of [K1] (in the owned part of a place rooted
      at an owned location): the pointer of the resolved borrow is loaded, and the hole is
      shared in the view of its referent. The place does not change. *)
  Lemma type_share_vplace_res {ℭ 𝔅 𝔄} `{!Sized ℭ} E L p (ob: bool) n (K1: pctx (uniq_borₛ 𝔅) 𝔄) `{!PctxOwnedPath K1}
      κ (K2: pctx ℭ 𝔅) (lt: lty ℭ) (ty: type ℭ) α :
    let K := GPOwn ob n (pctx_app K1 (PResUniq κ K2)) in
    pctx_rsleaf E L K2 α lt ty → lctx_lft_incl E L α (pctx_slft K2 κ) →
    lctx_lft_alive E L (pctx_lft K) →
    share_wp E L p K α lt ty lt 0.
  Proof.
    have ?: PctxNoShr K1 by apply pctx_owned_noshr.
    intros K Hl Inclα Alv. apply pctx_rsleaf_or in Hl.
    have Inclα' := pctx_vslft_incl E L K2 κ α lt ty Hl Inclα.
    intros t b tid x ζm D v Hp Hwf. rewrite (syn_pmeta_sized _ sized). destruct x as [[l bs0] x₀].
    iIntros "#LFT #LCNT #TIME #PROPH #UNIQ #E L #⧖ ⧗ _ _ ⧗p Own".
    iDestruct (Inclα' with "L E") as "#Inclα".
    iDestruct (Alv with "LCNT L E") as "#Alv".
    iMod (share_wp_credits with "TIME ⧗ ⧖") as "[£ #⧖S]"; [solve_ndisj|]. iApply wp_fupd.
    iMod (llctx_interp_make_guarded with "L") as (γh) "[H1 [H2 [#Ghalf #Halfback]]]";
      [solve_ndisj|].
    iAssert (fractional.half γh &&{↑NllftG}&&> @[pctx_lft' K2 κ])%I as "#Hs".
    { iApply (guards_transitive with "Ghalf"). iApply (guards_transitive with "Alv").
      iApply pctx_lft_app_res. }
    rewrite /K /= pctx_plug_app in Hwf.
    destruct (pctx_res_view_of_wf (GPOwn ob n K1) κ K2 lt Hwf) as (? & ? & ?).
    rewrite /K (pctx_vprog_app (GPOwn ob n K1) (PResUniq κ K2)). cbn [pctx_vrkind pctx_place].
    rewrite /= pctx_plug_app pctx_rfn_app pctx_get_app pctx_path_app_ctx /pctx_vloc /= pctx_thin_ptr_app /=.
    have ? : PctxSized K2 by done. have ? : pctx_read K2 by done.
    have ? : PctxSwf K1 by apply (pctx_swf_of_wf_ns (GPOwn ob n K1) (ResUniqLty (pctx_plug K2 lt) κ) (λ H, H) Hwf).
    iDestruct "Own" as (d g -> Hvr) "(#Vp & %Hle & Fr & Own)".
    have HKw : pctx_swf K1 by apply pctx_swf_c.
    rewrite (oroot_ok_pmeta l x₀) in Hvr; [|apply (pctx_rfn_pmeta_sized K1); first [done|solve_tpmok]].
    iEval (rewrite (oroot_fr_pmeta n x₀); [|apply (pctx_rfn_pmeta_sized K1); first [done|solve_tpmok]]) in "Fr".
    iEval (rewrite (vptr_ok_pmeta l _ x₀); [|apply (pctx_rfn_pmeta_sized K1); first [done|solve_tpmok]]) in "Vp".
    set lt1 := ResUniqLty (pctx_plug K2 lt) κ.
    iDestruct (vroot_bown_gplug_open with "Own") as (tπh bkh) "(H & Rest & _)";
      [solve_lshape|by rewrite prfn_pmeta_sized; [|exact sized]; rewrite syn_pmeta_sized; [|exact sized]|by destruct Hvr|].
    iDestruct (vroot_bframe_mode_le with "Rest") as %Hk.
    iDestruct (bi.persistent_entails_r _ _ (vroot_bframe_hole_bk _ _ _ _ _ _ _ _ _ _ _ _ _ _) with "Rest")
      as "[Rest [_ #Wf]]".
    set y := pctx_get K1 x₀.
    set q0 := pctx_path K1 [].
    set lK := pctx_thin_ptr K1 (lty_size lt1) x₀ l.
    destruct y as [[[[[ly z] ξi] d0] g0] idx0] eqn:Hy.
    rewrite /= /res_bnodeb /=. iDestruct "H" as "(Pt & %Hvn & #Vpn & N)".
    iDestruct (vptr_ok_salign with "Vpn") as %Haly.
    iDestruct (lc_weaken (pctx_mode K1 1 + view_cred D) with "£") as "[£m £]";
      [rewrite /advance_credits /view_cred pctx_mode_add; nia|].
    iMod (lc_fupd_elim_laterN with "£m N") as "(#Incl & #Up & %d' & %g' & %Hle' & V)".
    rewrite lty_pat_plug.
    have ?: pctx_depth K1 d ≤ d by (rewrite pctx_depth_sub; lia).
    iApply (wp_view_sacc _ K2 κ lt ty E L α 0 z ζm (false :: q0) d' g' tid ly D (fractional.half γh)
      (ptr_bcellb bkh lK ly (prfn_pmeta (pctx_rfn K2 z ζm (false :: q0)
         (lty_rfn lt (pctx_get K2 z) ζm (pctx_path K2 (false :: q0))))) tπh ∗
       vroot_bframe K1 (lty_size lt1) _ x₀ ζm _ tπh _ bkh bs0 d g tid l)%I
      with "Hs H1 £ V [Pt Rest]"); [done|solve_ndisj|done|by eapply (pctx_mok_res_of_wf (GPOwn ob n K1))|done|lia|lia| |exact Haly|..].
    { have ? : Sized 𝔅 by done. rewrite syn_vbsize_sized; [|done].
      by rewrite ty_vvalid_sized_syn in Hvn. }
    { have ? : Sized 𝔅 by done. cbn [pe_wp]. wp_bind (pctx_vexpr _ _). rewrite /pctx_vexpr; cbn [pctx_place].
      iApply (wp_wand with "[Rest]").
      { iApply (wp_vroot_bframe_gptr ob _ K1 (lty_size lt1) _ x₀ ζm _ tπh _ bkh bs0 d g tid l _ True True with "Vp [] Rest");
          [solve_ndisj|exact (pctx_mok_of_wf (GPOwn ob n K1) _ false Hwf)|by eapply oroot_ok_pm_valid|exact (proj1 Hvr)|
           by eapply syn_vbsize_tvalid, (proj1 Hvr)|].
        iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->".
        rewrite (pctx_rfn_pmeta_sized K1); [by iFrame|first [done|solve_tpmok]..]. }
      iIntros (w) "(-> & _ & _ & Rest)".
      wp_bind (Load _ _ _). iApply (wp_wand with "[Pt]").
      { iApply (wp_ptr_bcellb_load _ _ (syn_kind 𝔅) with "Wf Pt"); [solve_ndisj|].
        rewrite prfn_pmeta_sized; [|exact sized]. symmetry. apply syn_kind_sized, sized. }
      iIntros (w) "[-> Pt]". iExists ly, _. iSplit.
      { iPureIntro. split; [done|]. rewrite prfn_pmeta_sized; [|exact sized]. symmetry. apply syn_kind_sized, sized. }
      iSplitR.
      { rewrite prfn_pmeta_sized; [|exact sized]. iApply (vptr_okm_dok with "[]");
          [symmetry; apply syn_kind_sized, sized|by eapply lm_valid_tvalid, ty_vvalid_lm_valid|].
        iEval (rewrite /vptr_ok (syn_pmeta_sized _ sized)) in "Vpn". iExact "Vpn". }
      iSplit; [done|]. by iFrame. }
    iIntros (dh [Hdh Halh]) "#Vs [Pt Rest] H1 V".
    iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
    iModIntro. iSplit; [iPureIntro; by destruct t, b|]. iFrame "L". iSplitR "Pt Rest V ⧗p Fr".
    { rewrite tctx_val_val. iExists D. iFrame "⧖". iSplit.
      { iDestruct "Vs" as "(VPt & _)". iEval (rewrite vbytes_grd_sized) in "VPt".
        iDestruct (bytes_grd_valid with "VPt") as %?.
        iPureIntro. by eapply syn_val_at_thin_ptr_valid. }
      destruct D as [|D']; [lia|].
      iDestruct (shr_view_depth_mono _ _ _ _ _ D' (S D') with "Vs") as "#V'"; [lia|lia|].
      iApply (shr_bor_gho_of_view with "[]"); [iEval (rewrite vptr_ok_Sized); by iPureIntro|].
      by iApply (shr_view_lft_mono with "Inclα V'"). }
    iExists _. iSplit; [done|].
    iApply (vplace_own_close (GPOwn ob n K1) _ _ _ D with "⧖ ⧗p"); [done|].
    rewrite (pctx_rfn_pmeta_sized K1) //; [|solve_tpmok].
    iApply (vroot_own_own_intro n (pctx_plug K1 lt1) l bs0
      (pctx_rfn K1 x₀ ζm [] (lty_rfn lt1 (pctx_get K1 x₀) ζm (pctx_path K1 []))) x₀ D d g
      with "[//] Vp Fr");
      [apply (pctx_rfn_pmeta_sized K1); first [done|solve_tpmok]|lia|lia|].
    rewrite -/y Hy /= lty_rfn_plug.
    iApply (vroot_bown_gplug_close with "[Pt V] Rest"); [solve_lshape|..].
    rewrite /= /res_bnodeb /=. iFrame "Pt". iSplit; [done|]. iSplit; [iExact "Vpn"|].
    iApply bi.laterN_intro. iFrame "Incl". iSplitR; [by rewrite ?lty_rfn_plug|].
    iExists d', g'. iSplit; [done|]. by rewrite lty_pat_plug.
  Qed.

  (** Below the resolved unique borrow at the root ([p ◁ₗ ResUniqLty (K2[lt]) κ]). *)
  Lemma type_share_vplace_res_root {ℭ 𝔅} `{!Sized ℭ} E L p κ (K2: pctx ℭ 𝔅) (lt: lty ℭ)
      (ty: type ℭ) α :
    pctx_rsleaf E L K2 α lt ty → lctx_lft_incl E L α (pctx_slft K2 κ) →
    lctx_lft_alive E L (pctx_lft (PResUniq κ K2)) →
    share_wp E L p (PResUniq κ K2) α lt ty lt 0.
  Proof.
    intros Hl Inclα Alv. apply pctx_rsleaf_or in Hl.
    have Inclα' := pctx_vslft_incl E L K2 κ α lt ty Hl Inclα.
    intros t b tid x₀ ζm D v Hp Hwf. rewrite (syn_pmeta_sized _ sized).
    iIntros "#LFT #LCNT #TIME #PROPH #UNIQ #E L #⧖ ⧗ _ _ ⧗p Own".
    destruct (pctx_res_view_of_wf PHole κ K2 lt Hwf) as (Hs𝔅 & ? & ?).
    cbn [pctx_place].
    have ? : PctxSized K2 by done. have ? : pctx_read K2 by done.
    iDestruct (Inclα' with "L E") as "#Inclα".
    iDestruct (Alv with "LCNT L E") as "#Alv".
    iMod (share_wp_credits with "TIME ⧗ ⧖") as "[£ #⧖S]"; [solve_ndisj|]. iApply wp_fupd.
    iMod (llctx_interp_make_guarded with "L") as (γh) "[H1 [H2 [#Ghalf #Halfback]]]";
      [solve_ndisj|].
    iAssert (fractional.half γh &&{↑NllftG}&&> @[pctx_lft' K2 κ])%I as "#Hs".
    { rewrite -(pctx_lft_res K2 κ). iApply (guards_transitive with "Ghalf Alv"). }
    rewrite /pctx_vloc /=.
    destruct x₀ as [[[[[lx z] ξi] d0] g0] idx0].
    iDestruct "Own" as (d g [Hd Hg]) "[-> (%Hvrr & #Vpr & #Incl & #Up & %d' & %g' & %Hle' & V)]".
    iDestruct (vptr_ok_salign with "Vpr") as %Halx.
    rewrite lty_pat_plug.
    iDestruct (lc_weaken (view_cred D) with "£") as "£";
      [rewrite /advance_credits /view_cred; nia|].
    iApply (wp_view_sacc _ K2 κ lt ty E L α 0 z ζm [] d' g' tid lx D (fractional.half γh)
      True%I with "Hs H1 £ V [] [-]"); [done|solve_ndisj|done|by eapply (pctx_mok_res_of_wf PHole)|done|lia|lia| |exact Halx|..].
    { have ? : Sized 𝔅 by exact Hs𝔅. rewrite syn_vbsize_sized; [|exact Hs𝔅].
      by rewrite ty_vvalid_sized_syn in Hvrr. }
    { have ? : Sized 𝔅 by exact Hs𝔅. cbn [pe_wp].
      iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->". iExists lx, PMThin.
      iSplit; [iPureIntro; split; [done|symmetry; apply syn_kind_sized, sized]|].
      iSplitR; [iApply (vptr_okm_dok with "[]");
        [symmetry; apply syn_kind_sized, sized|by eapply lm_valid_tvalid, ty_vvalid_lm_valid|];
        iEval (rewrite /vptr_ok (syn_pmeta_sized _ sized)) in "Vpr"; iExact "Vpr"|].
      iFrame; by iPureIntro. }
    iIntros (dh [Hdh Halh]) "#Vs _ H1 V".
    iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
    iModIntro. iSplit; [iPureIntro; by destruct t, b|]. iFrame "L". iSplitR "V ⧗p".
    { rewrite tctx_val_val. iExists D. iFrame "⧖". iSplit.
      { iDestruct "Vs" as "(VPt & _)". iEval (rewrite vbytes_grd_sized) in "VPt".
        iDestruct (bytes_grd_valid with "VPt") as %?.
        iPureIntro. by eapply syn_val_at_thin_ptr_valid. }
      destruct D as [|D']; [lia|].
      iDestruct (shr_view_depth_mono _ _ _ _ _ D' (S D') with "Vs") as "#V'"; [lia|lia|].
      iApply (shr_bor_gho_of_view with "[]"); [iEval (rewrite vptr_ok_Sized); by iPureIntro|].
      by iApply (shr_view_lft_mono with "Inclα V'"). }
    iExists _. iSplit; [done|].
    iApply (vplace_own_close (PResUniq κ K2) _ _ _ D with "⧖ ⧗p"); [done|]. rewrite /=.
    iExists d, g. iSplit; [done|]. iSplit; [done|]. iSplit; [done|]. iFrame "Vpr Incl Up".
    iExists d', g'. iSplit; [done|]. by rewrite lty_pat_plug.
  Qed.
End share.
