(** * Enums at any variant

  An enum place reached on several control-flow paths that opened different variants is the
  place [SumAnyLty EL lts] ([ltype.v]): a place type [lts +!! j] for every variant [j], of which
  the one of the variant of the value is owned. This file has its rules, for places rooted at an
  owned location ([p ◁ₗown{n} _]; [design_docs/multi-variant-sum.md], §3):
  - the introduction from a sum place at a known variant ([tctx_oplace_sum_sumany], the join of
    the paths), and from a leaf ([tctx_oplace_ofty_sumany]);
  - the elimination of a conversion that holds at every variant ([tctx_incl_oplace_sumany_elim]),
    hence the fold ([tctx_fold_oplace_sumany]) and the pointwise conversion
    ([tctx_oplace_sumany_map]); the elimination to the variant known to the specification
    ([tctx_oplace_sumany_sum]);
  - the reads of the discriminant for the case ([type_case_vplace_sumany_deep]), which can be read if the payload
    owns its bytes (moved-out leaves there keep valid bytes, [ltype_obown_peek]) or if no read
    of the discriminator overlaps it ([sumany_discr]);
  - the unblocking of the leaves of the payloads ([unblock_tctx_oplace_sumany]).
  There is no context step into a component: a component is read, written, borrowed or moved
  after a case (or the elimination to the variant of the specification). *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export type ltype lpath place_own place_sum sum.
From lrust.typing Require Import type_context programs lft_contexts uniq_util bytes_layout bytes_exact value_ctx pctx_tree lty_wf place_resolve lty_forget pbrel_nodes gmb_cells place_res_view place_ghost.
From lrust.lang Require Import minirust.
From lrust.prophecy Require Import pbrel.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅: syn_type.

(** The folded types of the components. *)
Notation sumany_tyl lts := (hmap (λ _ lt, lty_fold lt) lts).

(** The exclusive bytes [Xs] (of components of an enum at any variant) are empty if the frame
    sees the bytes of the hole as exclusive bytes of an unfolded union ([pctx_xseen K]): the
    exclusive bytes of an enum at any variant are empty ([lty_excl]), so the frame keeps its
    exclusive bytes when the enum becomes a sum place at a variant whose component has none.
    Decided by computation; true on every path without such a union step. *)
Section no_excl_blocked_under_union.
  Context `{!typeG Σ}.

  Class PctxNoExclBlockedUnderUnion {𝔅 𝔄} (K: pctx 𝔅 𝔄) (Xs: list (list nat)) : Prop :=
    pctx_no_excl_blocked_under_union : implb (pctx_xseen K) (forallb (λ X, bool_decide (X = [])) Xs).

  Lemma pctx_no_excl_blocked_under_union_elem {𝔅 𝔄} (K: pctx 𝔅 𝔄) Xs `{!PctxNoExclBlockedUnderUnion K Xs} X :
    X ∈ Xs → pctx_xseen K → X = [].
  Proof.
    rename select (PctxNoExclBlockedUnderUnion K Xs) into H. rewrite /PctxNoExclBlockedUnderUnion in H. intros HX Hx.
    destruct (pctx_xseen K); [|done]. simpl in H. apply forallb_True in H.
    rewrite Forall_forall in H. specialize (H X HX). by apply bool_decide_unpack in H.
  Qed.

  Lemma pctx_no_excl_blocked_under_union_hcmap {𝔅 𝔄 𝔄l} (K: pctx 𝔅 𝔄) (lts: hlist lty 𝔄l)
      `{!PctxNoExclBlockedUnderUnion K (hcmap (λ _ lt, lty_excl lt) lts)} j :
    pctx_xseen K → lty_excl (lts +!! j) = [].
  Proof.
    apply (pctx_no_excl_blocked_under_union_elem K (hcmap (λ _ lt, lty_excl lt) lts)). apply elem_of_list_lookup_2 with (fin_to_nat j).
    by rewrite hcmap_lookup.
  Qed.

  Lemma pctx_no_excl_blocked_under_union_one {𝔅 𝔄 ℭ} (K: pctx 𝔅 𝔄) (lt: lty ℭ) `{!PctxNoExclBlockedUnderUnion K ([lty_excl lt])} :
    pctx_xseen K → lty_excl lt = [].
  Proof. apply (pctx_no_excl_blocked_under_union_elem K [lty_excl lt]). by left. Qed.
End no_excl_blocked_under_union.
Global Hint Extern 0 (PctxNoExclBlockedUnderUnion _ _) => exact I : typeclass_instances.

Section sum_any.
  Context `{!typeG Σ}.

  Lemma lty_rfn_sumany_pinj {EL 𝔄l} (lts: hlist lty 𝔄l) j a ζm q :
    lty_rfn (SumAnyLty EL lts) (pinj j a) ζm q = prfn_sum (EL:=EL) j (lty_rfn (lts +!! j) a ζm (false :: q)).
  Proof. by rewrite /= to_xsum_pinj hmap_hlookup. Qed.

  Lemma lty_fold_sumany_sum {EL 𝔄l} (lts: hlist lty 𝔄l) j :
    lty_fold (SumLty EL (sumany_tyl lts) j (lts +!! j)) = lty_fold (SumAnyLty EL lts).
  Proof.
    have E : lty_fold (lts +!! j) = sumany_tyl lts +!! j by rewrite hmap_hlookup.
    by rewrite /= E hlist_set_hlookup.
  Qed.

  Lemma lty_num_receipts_sumany_ge {EL 𝔄l} (lts: hlist lty 𝔄l) j e mm :
    lty_num_receipts (lts +!! j) e mm ≤ lty_num_receipts (SumAnyLty EL lts) e mm.
  Proof. exact (foldr_max_hcmap_ge (λ 𝔅 (lt: lty 𝔅), lty_num_receipts lt e mm) lts j). Qed.

  (** The well-formedness of an enum at any variant: outside views, not at a fat tail or a slice
      part, with its components well-formed at the position of a payload and without opened
      nodes. *)
  Lemma lty_wfg_sumany_inv s {EL 𝔄l} (lts: hlist lty 𝔄l) :
    lty_wfg s (SumAnyLty EL lts) →
      wp_part s = false ∧ (wp_uk s = UNone ∨ wp_uk s = UIn ∨ wp_uk s = URoot) ∧ wp_view s = false ∧
      (∀ j, Sized (𝔄l !!ₗ j)) ∧
      ∀ j, lty_wfg (wpos_child s (uk_in (wp_uk s))) (lts +!! j) ∧ lty_no_open (lts +!! j).
  Proof.
    cbn [lty_wfg]. rewrite foldr_and_hcmap HForall_hlookup_iff.
    intros (Hp & _ & Hk & Hv & H). split_and!; [by destruct (wp_part s)| |done|apply H|apply H].
    revert Hk. rewrite /lty_wknode /lty_uknode. destruct (wp_uk s); naive_solver.
  Qed.

  Lemma lty_wf_to_sumany_sum s {EL 𝔄l} (lts: hlist lty 𝔄l) (tyl: typel 𝔄l) j :
    lty_wf_to s (SumAnyLty EL lts) (SumLty EL tyl j (lts +!! j)).
  Proof.
    rewrite /lty_wf_to /lty_wf_at. intros Hw.
    destruct (lty_wfg_sumany_inv _ _ Hw) as (Hp & Hk & Hv & Hz & H).
    revert Hw. cbn [lty_wfg]. intros (_ & Hr & _).
    rewrite Hp /lty_wknode. split_and!; [done| |by destruct Hk as [->|[->| ->]]|apply Hz|apply (H j)].
    destruct (wp_res s); [|done]. destruct Hr as [?|[=]]. by left.
  Qed.

  (** The well-formedness of the join of a sum place at variant [i] (at a position outside
      views: owned, inside the referent of a unique borrow or that whole referent): the other
      components are well-formed at the position of the payload, and no component has opened
      nodes. *)
  Lemma lty_wf_to_sum_sumany_uk s {EL 𝔄l} (lts: hlist lty 𝔄l) (tyl: typel 𝔄l) i :
    wp_view s = false → (wp_uk s = UNone ∨ wp_uk s = UIn ∨ wp_uk s = URoot) →
    (∀ j, Sized (𝔄l !!ₗ j)) → (∀ j, lty_no_open (lts +!! j)) →
    (∀ j, j ≠ i → lty_wfg (wpos_child s (uk_in (wp_uk s))) (lts +!! j)) →
    lty_wf_to s (SumLty EL tyl i (lts +!! i)) (SumAnyLty EL lts).
  Proof.
    intros Hv Hk Hz Ho Hj. rewrite /lty_wf_to /lty_wf_at. cbn [lty_wfg].
    rewrite foldr_and_hcmap HForall_hlookup_iff /lty_wknode.
    intros (Hp & Hr & _ & _ & H). split_and!; [|done| |done|].
    - destruct (wp_part s); simpl in *; done.
    - by destruct Hk as [->|[->| ->]].
    - intros j. split_and!; [done| |done]. destruct (decide (j = i)) as [->|]; [done|by apply Hj].
  Qed.

  Lemma lty_wf_to_sum_sumany s {EL 𝔄l} (lts: hlist lty 𝔄l) (tyl: typel 𝔄l) i :
    wp_view s = false → wp_uk s = UNone → (∀ j, Sized (𝔄l !!ₗ j)) → (∀ j, lty_no_open (lts +!! j)) →
    (∀ j, j ≠ i → lty_wfg (wpos_child s (uk_in (wp_uk s))) (lts +!! j)) →
    lty_wf_to s (SumLty EL tyl i (lts +!! i)) (SumAnyLty EL lts).
  Proof. intros Hv Hk. apply lty_wf_to_sum_sumany_uk; [done|by left]. Qed.

  (** The components of an enum at any variant changed for components well-formed at the
      position of a payload, without opened nodes. *)
  Lemma lty_wf_to_sumany s {EL 𝔄l} (lts lts': hlist lty 𝔄l) :
    (∀ j, lty_no_open (lts' +!! j)) →
    (∀ j, lty_wfg (wpos_child s (uk_in (wp_uk s))) (lts' +!! j)) →
    lty_wf_to s (SumAnyLty EL lts) (SumAnyLty EL lts').
  Proof.
    intros Ho Hj. rewrite /lty_wf_to /lty_wf_at. cbn [lty_wfg].
    rewrite !foldr_and_hcmap !HForall_hlookup_iff. intros (Hp & Hr & Hk & Hv & Hz).
    split_and!; [exact Hp|exact Hr|exact Hk|exact Hv|]. intros j. split_and!; [apply Hz|apply Hj|apply Ho].
  Qed.

  (** A refinement of an enum at the variant [j] of its value. *)
  Lemma pinj_cases {EL 𝔄l} (y: ~~ (enumₛ EL 𝔄l)) : ∃ j a, y = pinj j a.
  Proof. apply psum_pinj_surj. Qed.

  (** * Changing the hole of an owned place element *)

  (** The conversion of the hole of an owned place element at its byte tree, at the backend
      of the hole ([[]] at a fat position), at the current value [y], keeping the bytes and the
      masks of the hole ([hole_keep]). *)
  Definition elt_bconv (v: bool) (m: nat) {𝔅} (lt lt': lty 𝔅) (y: ~~𝔅) : Prop :=
    ∀ bk iv ζm q tπ d g tid l, (v → bk = []) →
      bk_wf bk -∗
      ltype_obownb bk false false v iv lt m (lty_pat lt) (lty_rfn lt y ζm q) tπ d g tid l ={⊤}=∗
      ∃ tπ', ⌜hole_keep (lty_rfn lt y ζm q) (lty_rfn lt' y ζm q) tπ tπ'⌝ ∗
        ltype_obownb bk false false v iv lt' m (lty_pat lt') (lty_rfn lt' y ζm q) tπ' d g tid l.

  (** Changing the place type of the hole of an owned place element at its current value
      ([tctx_oplace_change_bhole]), with a conversion that keeps the bytes and the masks of the
      hole ([elt_bconv]) and may use the well-formedness of the new hole, with no more
      receipts in the new hole, and keeping the exclusive bytes of the hole if the frame sees
      them ([hole_xok]). *)
  Lemma oplace_elt_change_bhole_rc {𝔅 𝔄} tid p n (K: pctx 𝔅 𝔄) `{!PctxOwnedPath K} (lt lt': lty 𝔅) x
      k k' :
    (lty_snode lt → pctx_hnsl K) → lty_wf_to (pctx_pos (POwn n K)) lt lt' → lty_fold lt' = lty_fold lt →
    lty_num_receipts lt' (pctx_ne K 0 0) (pctx_nmm K 0 0) + k' ≤ lty_num_receipts lt (pctx_ne K 0 0) (pctx_nmm K 0 0) + k →
    hole_xok K lt lt' →
    (lty_wf_at (pctx_pos (POwn n K)) lt' → elt_bconv (pctx_hfat K true) (pctx_mode K 1) lt lt' (pctx_get K x.1.2)) →
    ⧗k -∗ tctx_elt_interp tid (p ◁ₗown{n} pctx_plug K lt) x ={⊤}=∗
    tctx_elt_interp tid (p ◁ₗown{n} pctx_plug K lt') x ∗ ⧗k'.
  Proof.
    intros Hh Hto Hf Hnb Hx Hown. destruct x as [[[l bs] x₀] ζm].
    iIntros "⧗k T". iDestruct "T" as (v Hp Hwf D d g) "(⧖ & ⧗ & -> & %Hvr & Vp & %Hle & Fr & Own)".
    have ? : PctxSwf K.
    { apply (pctx_swf_of_wf (POwn n K) lt); [|done].
      have [Hs|Hs] : lty_snode lt ∨ ¬ lty_snode lt by destruct lt; simpl; tauto.
      - by apply Hh.
      - by eapply pctx_hnsl_of_wf. }
    have Hwf' : lty_wf_at (pctx_pos (POwn n K)) lt' by apply Hto, (lty_wf_plug (POwn n K)).
    rewrite !lty_rfn_plug.
    iDestruct (vroot_bown_gplug_pmeta with "Own") as %Hpm.
    iDestruct (vroot_bown_gplug_open_rfn with "Own") as (tπh bkh) "(H & Rest & _)"; [by destruct Hvr|].
    iDestruct (vroot_bframe_hole_bk with "Rest") as "[%Hbv #BK]".
    iMod (Hown Hwf' with "BK H") as (tπh' Hc) "H"; [done|].
    have Hpm' : prfn_pmeta (lty_rfn lt' (pctx_get K x₀) ζm (pctx_path K [])) = syn_pmeta (pctx_get K x₀).
    { have Hok' : lty_pmok lt' by apply (lty_pmok_of_wf_to (POwn n K) lt lt' Hwf Hto).
      by rewrite lty_rfn_pmeta. }
    iDestruct (vroot_bframe_change K _ _ _ _ _ (lty_rfn lt' (pctx_get K x₀) ζm (pctx_path K [])) _ tπh'
      _ _ _ _ _ _ _ None with "Rest") as "Rest"; [done|by rewrite Hpm'|by apply hole_keep_cond|by apply hole_keep_ucond|].
    rewrite vroot_xbytes_none.
    (* The frame at the exclusive bytes of the new hole. *)
    iAssert (vroot_bframe K (lty_size lt) (syn_pmeta (pctx_get K x₀)) x₀ ζm
      (lty_rfn lt' (pctx_get K x₀) ζm (pctx_path K [])) tπh' (lty_xexcl lt') bkh bs d g tid l)%I
      with "[Rest]" as "Rest".
    { destruct (pctx_xseen K) eqn:Hxs.
      - rewrite Hx; [done|by rewrite Hxs].
      - rewrite /vroot_bframe. by setoid_rewrite (pctx_obgownb_xh K _ _ _ _ _ _ _ _ _ (lty_xexcl lt) (lty_xexcl lt')). }
    iCombine "⧗ ⧗k" as "⧗".
    iDestruct (cumulative_time_receipt_mono (lty_num_receipts (pctx_plug K lt') 0 0 + k')
      with "⧗") as "[⧗ $]".
    { rewrite /= !lty_num_receipts_plug. lia. }
    iModIntro. rewrite /tctx_elt_interp. iExists _. iSplit; [done|].
    iSplit; [iPureIntro; by apply (lty_wf_plug_to (POwn n K) lt lt')|]. iExists D, d, g.
    iFrame "⧖ ⧗ Fr".
    iSplit; [done|]. iSplit; [done|]. iSplit; [done|]. iSplit; [done|].
    rewrite !lty_rfn_plug.
    iApply (vroot_bown_gplug_close with "H"); [apply lty_rfn_lshape|]. rewrite Hpm'. iFrame.
  Qed.

  Lemma oplace_elt_change_bhole {𝔅 𝔄} tid p n (K: pctx 𝔅 𝔄) `{!PctxOwnedPath K} (lt lt': lty 𝔅) x :
    (lty_snode lt → pctx_hnsl K) → lty_wf_to (pctx_pos (POwn n K)) lt lt' → lty_fold lt' = lty_fold lt →
    (∀ e mm, lty_num_receipts lt' e mm ≤ lty_num_receipts lt e mm) → hole_xok K lt lt' →
    (lty_wf_at (pctx_pos (POwn n K)) lt' → elt_bconv (pctx_hfat K true) (pctx_mode K 1) lt lt' (pctx_get K x.1.2)) →
    tctx_elt_interp tid (p ◁ₗown{n} pctx_plug K lt) x ={⊤}=∗
    tctx_elt_interp tid (p ◁ₗown{n} pctx_plug K lt') x.
  Proof.
    intros Hh Hto Hf Hnb Hx Hown. iIntros "T". iMod cumulative_time_receipt_0 as "⧗".
    have Hn0 : lty_num_receipts lt' (pctx_ne K 0 0) (pctx_nmm K 0 0) + 0 ≤
      lty_num_receipts lt (pctx_ne K 0 0) (pctx_nmm K 0 0) + 0.
    { specialize (Hnb (pctx_ne K 0 0) (pctx_nmm K 0 0)). lia. }
    by iMod (oplace_elt_change_bhole_rc _ _ _ K lt lt' x 0 0 Hh Hto Hf Hn0 Hx Hown with "⧗ T") as "[$ _]".
  Qed.

  (** * The core conversions at the element level *)

  (** A sum place at variant [i] is an enum at any variant whose component [i] is its payload
      (the other components are not owned). *)
  Lemma oplace_elt_sum_sumany_rc {EL 𝔄l 𝔄} tid p n (K: pctx (enumₛ EL 𝔄l) 𝔄) `{!PctxOwnedPath K}
      (tyl: typel 𝔄l) i (lts: hlist lty 𝔄l) x k k' :
    sumany_tyl lts = hlist_set tyl i (lty_fold (lts +!! i)) →
    lty_wf_to (pctx_pos (POwn n K)) (SumLty EL tyl i (lts +!! i)) (SumAnyLty EL lts) →
    lty_num_receipts (SumAnyLty EL lts) (pctx_ne K 0 0) (pctx_nmm K 0 0) + k' ≤
      lty_num_receipts (lts +!! i) (pctx_ne K 0 0) (pctx_nmm K 0 0) + k →
    (pctx_xseen K → lty_excl (lts +!! i) = []) →
    ⧗k -∗ tctx_elt_interp tid (p ◁ₗown{n} pctx_plug K (SumLty EL tyl i (lts +!! i))) x ={⊤}=∗
    tctx_elt_interp tid (p ◁ₗown{n} pctx_plug K (SumAnyLty EL lts)) x ∗ ⧗k'.
  Proof.
    intros Hf Hto Hn Hx. apply (oplace_elt_change_bhole_rc tid p n K); [by intros []|done|by rewrite /= Hf|done| |].
    { intros Hs. apply lty_xexcl_ext=> ?. cbn [slty_excl]. by rewrite Hx. }
    intros Hwf bk iv ζm q tπ d g tid' l _. iIntros "_". rewrite lty_rfn_sum. case_match eqn:Ha; last first.
    { cbn [ltype_obownb]. rewrite /sum_bnodeb /prfn_dummy. by iIntros "[]". }
    apply psum_proj_Some in Ha. rewrite Ha lty_rfn_sumany_pinj. iIntros "H".
    iModIntro. iExists tπ. iSplit.
    { iPureIntro. apply hole_keep_bytes; [done|done|by apply hole_rpin_same_marks]. }
    rewrite (sumany_sum_obown _ _ _ _ _ tyl) (pat_nth_sumany (EL:=EL)). iFrame "H". iPureIntro.
    apply lty_wfg_sumany_inv in Hwf as (_ & _ & _ & _ & Hc). apply Hc.
  Qed.

  Lemma oplace_elt_sum_sumany {EL 𝔄l 𝔄} tid p n (K: pctx (enumₛ EL 𝔄l) 𝔄) `{!PctxOwnedPath K}
      (tyl: typel 𝔄l) i (lts: hlist lty 𝔄l) x :
    sumany_tyl lts = hlist_set tyl i (lty_fold (lts +!! i)) →
    lty_wf_to (pctx_pos (POwn n K)) (SumLty EL tyl i (lts +!! i)) (SumAnyLty EL lts) →
    (∀ e mm, lty_num_receipts (SumAnyLty EL lts) e mm ≤ lty_num_receipts (lts +!! i) e mm) →
    (pctx_xseen K → lty_excl (lts +!! i) = []) →
    tctx_elt_interp tid (p ◁ₗown{n} pctx_plug K (SumLty EL tyl i (lts +!! i))) x ={⊤}=∗
    tctx_elt_interp tid (p ◁ₗown{n} pctx_plug K (SumAnyLty EL lts)) x.
  Proof.
    intros Hf Hto Hn Hx. iIntros "T". iMod cumulative_time_receipt_0 as "⧗".
    iMod (oplace_elt_sum_sumany_rc _ _ _ K tyl i lts x 0 0 Hf Hto with "⧗ T") as "[$ _]"; [|done|done].
    specialize (Hn (pctx_ne K 0 0) (pctx_nmm K 0 0)). lia.
  Qed.

  (** An enum at any variant, whose value is of variant [j], is the sum place at variant [j]
      whose payload is the component [j]. *)
  Lemma oplace_elt_sumany_sum_rc {EL 𝔄l 𝔄} tid p n (K: pctx (enumₛ EL 𝔄l) 𝔄) `{!PctxOwnedPath K}
      (lts: hlist lty 𝔄l) j x :
    (∃ a, pctx_get K x.1.2 = pinj j a) → (pctx_xseen K → lty_excl (lts +!! j) = []) →
    tctx_elt_interp tid (p ◁ₗown{n} pctx_plug K (SumAnyLty EL lts)) x ={⊤}=∗
    tctx_elt_interp tid (p ◁ₗown{n} pctx_plug K (SumLty EL (sumany_tyl lts) j (lts +!! j))) x ∗
    ⧗(lty_num_receipts (SumAnyLty EL lts) (pctx_ne K 0 0) (pctx_nmm K 0 0) -
      lty_num_receipts (lts +!! j) (pctx_ne K 0 0) (pctx_nmm K 0 0)).
  Proof.
    intros [a Hy] Hx. iIntros "T". iMod cumulative_time_receipt_0 as "⧗".
    iApply (oplace_elt_change_bhole_rc tid p n K with "⧗ T");
      [by intros []|apply lty_wf_to_sumany_sum|by rewrite lty_fold_sumany_sum|
       have := lty_num_receipts_sumany_ge (EL:=EL) lts j (pctx_ne K 0 0) (pctx_nmm K 0 0); simpl; lia|
       intros Hs; apply lty_xexcl_ext=> ?; cbn [slty_excl]; by rewrite Hx|].
    intros _ bk iv ζm q tπ d g tid' l _. iIntros "_". rewrite Hy lty_rfn_sumany_pinj lty_rfn_sum_in. iIntros "H !>".
    iExists tπ. iSplit.
    { iPureIntro. apply hole_keep_bytes; [done|done|by apply hole_rpin_same_marks]. }
    rewrite (sumany_sum_obown _ _ _ _ _ (sumany_tyl lts)) (pat_nth_sumany (EL:=EL)).
    by iDestruct "H" as "[_ $]".
  Qed.

  Lemma oplace_elt_sumany_sum {EL 𝔄l 𝔄} tid p n (K: pctx (enumₛ EL 𝔄l) 𝔄) `{!PctxOwnedPath K}
      (lts: hlist lty 𝔄l) j x :
    (∃ a, pctx_get K x.1.2 = pinj j a) → (pctx_xseen K → lty_excl (lts +!! j) = []) →
    tctx_elt_interp tid (p ◁ₗown{n} pctx_plug K (SumAnyLty EL lts)) x ={⊤}=∗
    tctx_elt_interp tid (p ◁ₗown{n} pctx_plug K (SumLty EL (sumany_tyl lts) j (lts +!! j))) x.
  Proof. iIntros (Hy Hx) "T". by iMod (oplace_elt_sumany_sum_rc with "T") as "[$ _]". Qed.

  (** * Introduction: the join of paths that opened different variants *)

  (** A sum place at variant [i] becomes an enum at any variant whose component [i] is its
      payload; the components of the other variants are any places of the folded types of the
      variants (in a join, the payloads of the other paths), with no more receipts than the
      payload. *)
  Lemma tctx_oplace_sum_sumany {EL 𝔄l 𝔄} E L p n (K: pctx (enumₛ EL 𝔄l) 𝔄) `{!PctxOwnedPath K}
      (tyl: typel 𝔄l) i (lts: hlist lty 𝔄l) `{!PctxNoExclBlockedUnderUnion K ([lty_excl (lts +!! i)])} :
    sumany_tyl lts = hlist_set tyl i (lty_fold (lts +!! i)) →
    lty_wf_to (pctx_pos (POwn n K)) (SumLty EL tyl i (lts +!! i)) (SumAnyLty EL lts) →
    (∀ j e mm, lty_num_receipts (lts +!! j) e mm ≤ lty_num_receipts (lts +!! i) e mm) →
    tctx_incl E L +[p ◁ₗown{n} pctx_plug K (SumLty EL tyl i (lts +!! i))]
      +[p ◁ₗown{n} pctx_plug K (SumAnyLty EL lts)] (λ post '-[x], post -[x]).
  Proof.
    intros Hf Hto Hn. split; [intros ?? Heq [? []] ??; simpl; by apply Heq|].
    iIntros (G tid [x []] mask post ?) "_ _ _ _ _ _ $ [T _] Obs".
    iMod (oplace_elt_sum_sumany with "T") as "T"; [done|done| |by apply pctx_no_excl_blocked_under_union_one|].
    { intros e mm. apply (foldr_max_hcmap_lub (λ 𝔅 (lt: lty 𝔅), lty_num_receipts lt e mm))=> j. apply Hn. }
    iModIntro. iExists -[x]. by iFrame.
  Qed.

  (** The join with more receipts: as [tctx_oplace_sum_sumany], but the enum at any variant may
      hold up to [k] more receipts than the sum place, e.g. when the component of another
      variant has a blocked leaf and the payload has none (one path borrows, the other does
      not); the [k] steps pay them. *)
  Lemma type_sum_sumany_oplace_instr {EL 𝔄l 𝔄} E L I p n (K: pctx (enumₛ EL 𝔄l) 𝔄)
      `{!PctxOwnedPath K} (tyl: typel 𝔄l) i (lts: hlist lty 𝔄l) k
      `{!PctxNoExclBlockedUnderUnion K ([lty_excl (lts +!! i)])} :
    sumany_tyl lts = hlist_set tyl i (lty_fold (lts +!! i)) →
    lty_wf_to (pctx_pos (POwn n K)) (SumLty EL tyl i (lts +!! i)) (SumAnyLty EL lts) →
    lty_num_receipts (pctx_plug K (SumAnyLty EL lts)) 0 0 ≤
      lty_num_receipts (pctx_plug K (SumLty EL tyl i (lts +!! i))) 0 0 + k →
    typed_instr E L I +[p ◁ₗown{n} pctx_plug K (SumLty EL tyl i (lts +!! i))] (skips k Skip)
      (const +[p ◁ₗown{n} pctx_plug K (SumAnyLty EL lts)]) (λ post '-[x], post -[x]).
  Proof.
    intros Hf Hto Hn. iIntros (tid post mask iκs [x []]) "_ _ #TIME _ _ _ L I [T _] Obs".
    iDestruct (tctx_elt_vplace_at with "T") as (v D Hp) "T".
    iDestruct "T" as "(% & #⧖ & T)".
    have Hm : ↑advN ∪ ↑timeN ⊆ (⊤: coPset) by solve_ndisj.
    iApply (wp_skips ⊤ k Skip _ D Hm ltac:(apply _) with "TIME ⧖"). iIntros "⧗k _".
    iMod (oplace_elt_sum_sumany_rc tid p n K tyl i lts x k 0 with "⧗k [T]") as "[T _]";
      [done|done| |by apply pctx_no_excl_blocked_under_union_one| |].
    { rewrite !lty_num_receipts_plug in Hn. cbn [lty_num_receipts] in Hn |- *. lia. }
    { iApply tctx_elt_vplace_at. iExists v, D. by iFrame "∗#%". }
    wp_seq. iExists -[x]. iFrame "L I Obs T".
  Qed.

  (** The position of the hole of an owned path is owned, outside views. *)
  Lemma pctx_pos_oplace {𝔅 𝔄} n (K: pctx 𝔅 𝔄) `{!PctxOwnedPath K} :
    wp_view (pctx_pos (POwn n K)) = false ∧ wp_uk (pctx_pos (POwn n K)) = UNone ∧
    wp_res (pctx_pos (POwn n K)) = false.
  Proof.
    have HO : PctxOwnedPath (POwn n K) by apply _.
    have [Hv _] := pctx_gpos_uk (POwn n K) wpos_top (pctx_owned_noshr (POwn n K) HO) eq_refl.
    have [Hk Hr] := pctx_gpos_owned (POwn n K) wpos_top HO eq_refl eq_refl.
    done.
  Qed.

  Lemma hmap_ofty_fold {𝔄l} (tyl: typel 𝔄l) : sumany_tyl (hmap (λ _ ty, OfTy ty) tyl) = tyl.
  Proof. induction tyl as [|??? tyl IH]; [done|]. by rewrite /= IH. Qed.

  (** A leaf of an enum with sized payloads is an enum at any variant whose components are the
      leaves of the variants. *)
  Lemma tctx_oplace_ofty_sumany {EL 𝔄l 𝔄} `{!TCForall Sized 𝔄l} E L p n (K: pctx (enumₛ EL 𝔄l) 𝔄)
      `{!PctxOwnedPath K} (tyl: typel 𝔄l) :
    tctx_incl E L +[p ◁ₗown{n} pctx_plug K (OfTy (enum_ty EL tyl))]
      +[p ◁ₗown{n} pctx_plug K (SumAnyLty EL (hmap (λ _ ty, OfTy ty) tyl))] (λ post '-[x], post -[x]).
  Proof.
    split; [intros ?? Heq [? []] ??; simpl; by apply Heq|].
    iIntros (G tid [x []] mask post ?) "_ _ _ _ _ _ $ [T _] Obs".
    destruct (pinj_cases (pctx_get K x.1.2)) as (j & a & Hy).
    iMod (oplace_elt_change_bhole _ p n K with "T") as "T"; last first.
    { iModIntro. iExists -[x]. by iFrame. }
    - intros _ bk iv ζm q tπ d g tid' l Hv. iIntros "_ H". rewrite Hy.
      iEval (rewrite ltype_obownb_unfat //) in "H".
      iDestruct "H" as (bπ Ht xh fbs Hxh Hb) "[Pt1 Gho1]". simpl in Hxh. simplify_eq.
      iDestruct (ofty_sum_bown bk (pctx_mode K 1) tyl j a ζm q
        with "[$Pt1 $Gho1]") as (tπ' Hb' Hm') "L1".
      iModIntro. iExists tπ'. iSplit.
      { iPureIntro. apply hole_keep_bytes; [intros π; by rewrite Hb' Ht Hb| |].
        - intros n' π. rewrite lty_rfn_sumany_pinj hmap_hlookup.
          rewrite -(lty_rfn_sum_in (EL:=EL) tyl j (OfTy (tyl +!! j))) prfn_bmask_sum_ofty.
          by rewrite prfn_bmask_inl.
        - apply hole_rpin_nomarks. intros π. by rewrite Hm'. }
      rewrite ltype_obownb_unfat // lty_rfn_sumany_pinj (sumany_sum_obown _ _ _ _ _ tyl) (pat_nth_sumany (EL:=EL)).
      rewrite lty_rfn_sum_in. rewrite !hmap_hlookup. iFrame "L1". done.
    - done.
    - intros e mm. apply (foldr_max_hcmap_lub (λ 𝔅 (lt: lty 𝔅), lty_num_receipts lt e mm))=> j'.
      by rewrite hmap_hlookup.
    - by rewrite /= hmap_ofty_fold.
    - destruct (pctx_pos_oplace n K) as (Hv & Hk & Hr).
      rewrite /lty_wf_to /lty_wf_at. intros (Hp & _). cbn [lty_wfg].
      rewrite foldr_and_hcmap HForall_hlookup_iff /lty_wknode Hk Hr Hv.
      split_and!; [by destruct (wp_part (pctx_pos (POwn n K)))|done..|].
      intros j'. rewrite hmap_hlookup. split_and!; [apply _|done|by intros ?].
    - by intros [].
  Qed.

  (** The well-formedness of an owned place element. *)
  Lemma oplace_elt_wf {𝔄} tid p n (lt: lty 𝔄) x :
    tctx_elt_interp tid (p ◁ₗown{n} lt) x ⊢ ⌜lty_wf (OwnPtrLty n lt)⌝ ∗ tctx_elt_interp tid (p ◁ₗown{n} lt) x.
  Proof. iIntros "T". iDestruct "T" as (v Hp Hwf) "T". iSplit; [done|]. iExists v. by iFrame. Qed.

  (** * Elimination *)

  (** A conversion that holds at every variant (to the same target) holds at any variant: the
      enum is at the variant of its value. *)
  Lemma tctx_incl_oplace_sumany_elim {EL 𝔄l 𝔄 𝔅l ℭl} E L p n (K: pctx (enumₛ EL 𝔄l) 𝔄)
      `{!PctxOwnedPath K} (lts: hlist lty 𝔄l) `{!PctxNoExclBlockedUnderUnion K (hcmap (λ _ lt, lty_excl lt) lts)}
      (T: tctx 𝔅l) (T': tctx ℭl) trs :
    (∀ j, tctx_incl E L (p ◁ₗown{n} pctx_plug K (SumLty EL (sumany_tyl lts) j (lts +!! j)) +:: T) T'
      (trs j)) →
    tctx_incl E L (p ◁ₗown{n} pctx_plug K (SumAnyLty EL lts) +:: T) T'
      (λ post '(x -:: xl), let 'xinj j _ := to_xsum (pctx_get K x.1.2) in trs j post (x -:: xl)).
  Proof.
    intros H. split.
    { intros post post' Heq [x xl] mask π. simpl. destruct (to_xsum _) as [j a].
      by apply (proj1 (H j)). }
    iIntros (G tid [x xl] mask post ?) "LFT LCNT PROPH UNIQ E L G [Tp T] Obs".
    destruct (to_xsum (pctx_get K x.1.2)) as [j a] eqn:Ej.
    have Hy : pctx_get K x.1.2 = pinj j a.
    { by rewrite -(semi_iso' to_xsum of_xsum (pctx_get K x.1.2)) Ej. }
    iMod (oplace_elt_sumany_sum _ p n K lts j x with "Tp") as "Tp";
      [by exists a|by apply (pctx_no_excl_blocked_under_union_hcmap K lts)|].
    iApply ((proj2 (H j)) with "LFT LCNT PROPH UNIQ E L G [Tp T] Obs").
    iSplitL "Tp"; [iExact "Tp"|iExact "T"].
  Qed.

  (** Folding: an enum at any variant whose components are the leaves of the variants is the
      leaf of the enum. *)
  Lemma tctx_fold_oplace_sumany {EL 𝔄l 𝔄} E L p n (K: pctx (enumₛ EL 𝔄l) 𝔄) `{!PctxOwnedPath K}
      (tyl: typel 𝔄l) :
    tctx_incl E L +[p ◁ₗown{n} pctx_plug K (SumAnyLty EL (hmap (λ _ ty, OfTy ty) tyl))]
      +[p ◁ₗown{n} pctx_plug K (OfTy (enum_ty EL tyl))] (λ post '-[x], post -[x]).
  Proof.
    eapply tctx_incl_impl.
    { have ? : PctxNoExclBlockedUnderUnion K (hcmap (λ _ lt, lty_excl lt) (hmap (λ _ ty, OfTy ty) tyl)).
      { rewrite /PctxNoExclBlockedUnderUnion. destruct (pctx_xseen K); [|done]. simpl. apply forallb_True, Forall_forall.
        intros X (k & Hk)%elem_of_list_lookup_1.
        apply hcmap_lookup_inv in Hk as (j & <- & ->). by rewrite hmap_hlookup. }
      apply (tctx_incl_oplace_sumany_elim _ _ _ _ K _ +[] _
        (λ _ (post: predl [oplaceₛ 𝔄]) '-[x], post -[x])).
      intros j. rewrite hmap_ofty_fold hmap_hlookup. apply (tctx_fold_oplace_sum _ _ _ _ K). }
    - intros post [x []] mask π Hπ. simpl. by destruct (to_xsum _).
    - intros ?? Heq [? []] ??; simpl; by apply Heq.
  Qed.

  (** The components are converted at their variants (each in place, keeping the folded
      types). *)
  Lemma tctx_oplace_sumany_map {EL 𝔄l 𝔄} E L p n (K: pctx (enumₛ EL 𝔄l) 𝔄) `{!PctxOwnedPath K}
      (lts lts': hlist lty 𝔄l) `{!PctxNoExclBlockedUnderUnion K (hcmap (λ _ lt, lty_excl lt) lts)}
      `{!PctxNoExclBlockedUnderUnion K (hcmap (λ _ lt, lty_excl lt) lts')} trs :
    sumany_tyl lts' = sumany_tyl lts →
    lty_wf_to (pctx_pos (POwn n K)) (SumAnyLty EL lts) (SumAnyLty EL lts') →
    (∀ j e mm, lty_num_receipts (SumAnyLty EL lts') e mm ≤ lty_num_receipts (lts' +!! j) e mm) →
    (∀ j, tctx_incl E L +[p ◁ₗown{n} pctx_plug K (SumLty EL (sumany_tyl lts) j (lts +!! j))]
      +[p ◁ₗown{n} pctx_plug K (SumLty EL (sumany_tyl lts) j (lts' +!! j))] (trs j)) →
    tctx_incl E L +[p ◁ₗown{n} pctx_plug K (SumAnyLty EL lts)]
      +[p ◁ₗown{n} pctx_plug K (SumAnyLty EL lts')]
      (λ post '-[x], let 'xinj j _ := to_xsum (pctx_get K x.1.2) in trs j post -[x]).
  Proof.
    intros Hf Hto Hn H. split.
    { intros post post' Heq [x []] mask π. simpl. destruct (to_xsum _) as [j a].
      by apply (proj1 (H j)). }
    iIntros (G tid [x []] mask post ?) "LFT LCNT PROPH UNIQ E L G [Tp _] Obs".
    iDestruct (oplace_elt_wf with "Tp") as "[%Hwf Tp]".
    destruct (to_xsum (pctx_get K x.1.2)) as [j a] eqn:Ej.
    have Hy : pctx_get K x.1.2 = pinj j a.
    { by rewrite -(semi_iso' to_xsum of_xsum (pctx_get K x.1.2)) Ej. }
    iMod (oplace_elt_sumany_sum _ p n K lts j x with "Tp") as "Tp";
      [by exists a|by apply (pctx_no_excl_blocked_under_union_hcmap K lts)|].
    iMod ((proj2 (H j)) with "LFT LCNT PROPH UNIQ E L G [Tp] Obs") as ([x' []]) "(G & [Tp _] & Obs)".
    { iSplitL "Tp"; [iExact "Tp"|done]. }
    iMod (oplace_elt_sum_sumany _ p n K (sumany_tyl lts) j lts' x' with "Tp") as "Tp".
    { have Ej' : lty_fold (lts' +!! j) = sumany_tyl lts' +!! j by rewrite hmap_hlookup.
      by rewrite -Hf Ej' hlist_set_hlookup. }
    { intros _. apply Hto, (lty_wf_plug (POwn n K)), Hwf. }
    { apply Hn. }
    { by apply (pctx_no_excl_blocked_under_union_hcmap K lts'). }
    iModIntro. iExists -[x']. by iFrame.
  Qed.

  (** The variant known to the specification: an enum at any variant is the sum place at that
      variant (without reading its discriminant). *)
  Lemma tctx_oplace_sumany_sum {EL 𝔄l 𝔄} E L p n (K: pctx (enumₛ EL 𝔄l) 𝔄) `{!PctxOwnedPath K}
      (lts: hlist lty 𝔄l) i `{!PctxNoExclBlockedUnderUnion K ([lty_excl (lts +!! i)])} :
    tctx_incl E L +[p ◁ₗown{n} pctx_plug K (SumAnyLty EL lts)]
      +[p ◁ₗown{n} pctx_plug K (SumLty EL (sumany_tyl lts) i (lts +!! i))]
      (λ post '-[x], λ mask π, (∃ y, pctx_get K x.1.2 = pinj i y) ∧ post -[x] mask π).
  Proof.
    split; [intros ?? Heq [? []] ??; simpl; by setoid_rewrite Heq|].
    iIntros (G tid [x []] mask post ?) "_ _ #PROPH _ _ _ $ [Tp _] #Obs".
    iMod (proph_obs_sat with "PROPH Obs") as "(%π & %Hπ & _)"; [done|].
    have Hy : ∃ a, pctx_get K x.1.2 = pinj i a by simpl in Hπ; naive_solver.
    iMod (oplace_elt_sumany_sum _ p n K lts i x with "Tp") as "Tp"; [exact Hy|by apply pctx_no_excl_blocked_under_union_one|].
    iModIntro. iExists -[x]. iFrame "Tp".
    iApply (proph_obs_impl with "Obs"). by intros π' [_ ?].
  Qed.
End sum_any.

(** * The bytes of a place that owns its bytes, without changing it

    A place that owns its bytes ([lty_forget]) at a backend [bk] gives fancy bytes of its size
    at [bk] at its location, valid at the reads of its type at a valid position ([moved_rd]),
    and the place back from them ([ltype_obownb_peek]). The bytes are those of the conversion
    [ltype_obownb_xr] (an unfolded union exchanges them with its storage); they are read
    through the guard of the storages ([wp_get_discr_bkfbytes]). *)
Section peek.
  Context `{!typeG Σ}.

  Lemma fb_erase_inr (bs: list abyte) : fb_erase <$> ((inr <$> bs): list fbyte) = bs.
  Proof. induction bs as [|b bs IH]; [done|]. rewrite !fmap_cons IH. done. Qed.

  Local Lemma moved_rd_sem iv {𝔄} (v: 𝔄) fbs :
    pbrel v fbs → length fbs = syn_bsize 𝔄 → moved_rd iv 𝔄 (fb_erase <$> fbs).
  Proof. intros Hr Hl. apply moved_rd_reads, pb_reads_ok_sem. by eapply pbrel_pb_sem. Qed.

  (** The bytes [fbs] of a place of type [𝔄] at [bk], valid at the reads of [𝔄], and [P] back
      from them at any backend. *)
  Definition bk_xrd (iv: bool) (𝔄: syn_type) (E: coPset) (P: bkend → iProp Σ) (l: thin_ptr) (bk: bkend)
      : iProp Σ :=
    ∃ fbs, ⌜length fbs = syn_bsize 𝔄 ∧ moved_rd iv 𝔄 (fb_erase <$> fbs)⌝ ∗ bkfbytes bk l fbs ∗
      ∀ bk', bk_wf bk' -∗ bkfbytes bk' l fbs ={E}=∗ P bk'.

  Lemma bk_xrd_mono iv 𝔄 E (P Q: bkend → iProp Σ) l bk :
    (∀ bk', P bk' ={E}=∗ Q bk') -∗ bk_xrd iv 𝔄 E P l bk -∗ bk_xrd iv 𝔄 E Q l bk.
  Proof.
    iIntros "PQ (%fbs & %Hf & B & W)". iExists fbs. iFrame "B". iSplit; [done|].
    iIntros (bk') "Wf B". iMod ("W" with "Wf B") as "P". by iApply "PQ".
  Qed.

  Local Lemma bkfrz_xrd iv {𝔄} bk (ty: type 𝔄) l x fbs :
    bkfrz bk ty l x fbs ⊢ ⌜length fbs = syn_bsize 𝔄 ∧ moved_rd iv 𝔄 (fb_erase <$> fbs)⌝ ∗
      bkfbytes bk l fbs ∗ ∀ bk', bkfbytes bk' l fbs -∗ bkfrz bk' ty l x fbs.
  Proof.
    iIntros "Fz". iDestruct (bkfrz_pbrel with "Fz") as %Hy.
    iDestruct (bkfrz_xr with "Fz") as "(%Hl & $ & $)". iPureIntro. split; [done|].
    by apply (moved_rd_sem iv (vπ x inhabitant)).
  Qed.

  Local Lemma bleaf_leaf_xrd {𝔄} iv E bk m (ty: type 𝔄) p r tπ d g tid l :
    pat_tok p → bleaf (leaf_bownb bk false m ty p) r tπ d g tid l ⊢
      bk_xrd iv 𝔄 E (λ bk', bleaf (leaf_bownb bk' false m ty p) r tπ d g tid l) l bk.
  Proof.
    iIntros (Hp) "(%bπ & %Hb & H)". rewrite leaf_bownb_tok //. destruct r as [lr|]; [|done].
    rewrite /ofty_rel_bb /ofty_owned_atb. iDestruct "H" as (x fbs) "(Rel & %Hbπ & Fz & Gho)".
    iDestruct (bkfrz_xrd iv with "Fz") as "(%Hl & B & W)". iExists fbs. iFrame "B". iSplit; [done|].
    iIntros (bk') "_ B !>". iExists bπ. iSplit; [done|]. rewrite leaf_bownb_tok //.
    rewrite /ofty_rel_bb /ofty_owned_atb. iExists x, fbs. iFrame. iSplit; [done|]. by iApply "W".
  Qed.

  Local Lemma moved_xrd {𝔄} E bk iv (ty: type 𝔄) r tπ l :
    moved_bleafb bk iv ty r tπ l ⊢ bk_xrd iv 𝔄 E (λ bk', moved_bleafb bk' iv ty r tπ l) l bk.
  Proof.
    destruct r as [lr|]; [|by iIntros "[]"].
    iIntros "(%bs & %fbs & %Ht & %Hw & [Pt %Hl] & %Ha & %Hs & %Hrd)". rewrite bkmt_b /bkbytes.
    iExists (inr <$> bs). iFrame "Pt".
    iSplit; [iPureIntro; rewrite fb_erase_inr; split; [by rewrite length_fmap Hl ty_bsize_eq|done]|].
    iIntros (bk') "_ B !>". iExists bs, fbs. rewrite bkmt_b /bkbytes. by iFrame.
  Qed.

  Local Lemma res_xrd {𝔄} iv E bk m (ty: type 𝔄) r tπ d g tid l :
    res_bleafb bk m ty r tπ d g tid l ⊢
      bk_xrd iv 𝔄 E (λ bk', res_bleafb bk' m ty r tπ d g tid l) l bk.
  Proof.
    destruct r as [lr|]; [|by iIntros "[]"]. iIntros "(%x & %fbs & Rel & %Ht & Fz & G)".
    iDestruct (bkfrz_xrd iv with "Fz") as "(%Hl & B & W)". iExists fbs. iFrame "B". iSplit; [done|].
    iIntros (bk') "_ B !>". iExists x, fbs. iFrame. iSplit; [done|]. by iApply "W".
  Qed.

  Local Lemma ptr_xrd {𝔅} iv 𝔄 E bk l l' (r': prfn 𝔅) tπ (Q: bkend → iProp Σ) :
    syn_bsize 𝔄 = mty_size (ptr_mty (syn_kind 𝔅)) →
    (∀ bs, ptr_vbytes l' (prfn_pmeta r') bs → pb_reads_ok (syn_pbytes 𝔄) bs) →
    ptr_bcellb bk l l' (prfn_pmeta r') tπ ∗ (∀ bk', ptr_bcellb bk' l l' (prfn_pmeta r') tπ -∗ Q bk') ⊢
      bk_xrd iv 𝔄 E Q l bk.
  Proof.
    iIntros (Hsz Hrd) "[C Q]". iDestruct "C" as (bs Ht) "C". rewrite ptr_vcell_atb_eq bkmt_b /bkbytes.
    iDestruct "C" as "(B & %Hpv & %Ha)". iExists (inr <$> bs). iFrame "B". iSplit.
    { iPureIntro. rewrite fb_erase_inr. split; [|by apply moved_rd_reads, Hrd].
      rewrite length_fmap (ptr_vbytes_length _ _ _ Hpv) Hsz /prfn_pmeta syn_kind_pmeta. done. }
    iIntros (bk') "_ B !>". iApply "Q". iExists bs. iSplit; [done|].
    rewrite ptr_vcell_atb_eq bkmt_b /bkbytes. by iFrame.
  Qed.

  (** The statement. *)
  Definition peek_stmt {𝔄} (lt: lty 𝔄) : Prop :=
    ∀ E bk o iv m p r tπ d g tid l, ↑bkN ⊆ E → lty_forget lt → pat_tok p →
      bk_wf bk -∗ ltype_obownb bk o false false iv lt m p r tπ d g tid l ={E}=∗
      bk_xrd iv 𝔄 E (λ bk', ltype_obownb bk' o false false iv lt m p r tπ d g tid l) l bk.

  Local Lemma fields_xrd E bk o iv m {𝔄l} (lts: hlist lty 𝔄l) offsets ps rs tπs d g tid l :
    ↑bkN ⊆ E → HForall (λ _ lt, peek_stmt lt) lts → ltys_forget lts →
    Forall (λ p, pat_tok p) ps → length offsets = length 𝔄l →
    bk_wf bk -∗ fields_bnode offsets (hmap (λ _ lt, ltype_obownb bk o false false iv lt m) lts) ps rs tπs d g tid l
    ={E}=∗ ∃ fbss, ⌜Forall2 (λ 𝔅 fb, length fb = syn_bsize 𝔅 ∧ moved_rd iv 𝔅 (fb_erase <$> fb)) 𝔄l fbss⌝ ∗
      ([∗ list] o; fb ∈ offsets; fbss, bkfbytes bk (l +ₗ Z.of_nat o) fb) ∗
      ∀ bk', bk_wf bk' -∗ ([∗ list] o; fb ∈ offsets; fbss, bkfbytes bk' (l +ₗ Z.of_nat o) fb) ={E}=∗
        fields_bnode offsets (hmap (λ _ lt, ltype_obownb bk' o false false iv lt m) lts) ps rs tπs d g tid l.
  Proof.
    intros HE IH. revert offsets ps rs tπs. induction IH as [|𝔅 𝔅l lt lts IHh IHt IH'];
      intros offsets ps rs tπs Hf Hps Hlo; iIntros "#BK H".
    - destruct offsets; [|done]. iModIntro. iExists []. iSplit; [done|]. iSplit; [done|].
      iIntros (bk') "_ _ !>". done.
    - destruct offsets as [|o0 offsets]; [done|]. destruct tπs as [|tπ tπs]; [done|].
      destruct Hf as (_ & Hfl & Hf). cbn [fields_bnode hmap].
      iDestruct "H" as "[H Hs]".
      have Hp : pat_tok (default PatLeaf (head ps)) by destruct ps; [done|by apply Forall_cons in Hps as [? _]].
      have Hps' : Forall (λ p, pat_tok p) (tail ps) by destruct ps; [constructor|by apply Forall_cons in Hps as [_ ?]].
      iMod (IHh with "BK H") as (fb Hfb) "[B W]"; [done|done|done|].
      iMod (IH' with "BK Hs") as (fbss Hfbss) "[Bs Ws]"; [done|done|simpl in Hlo; lia|].
      iModIntro. iExists (fb :: fbss). iSplit; [iPureIntro; by constructor|]. iFrame "B Bs".
      iIntros (bk') "#BK' [B Bs]". iMod ("W" with "BK' B") as "$". by iApply ("Ws" with "BK' Bs").
  Qed.

  (** The slices at the fields of fancy bytes filled with the fields. *)
  Local Lemma fill_fields_slice_at (fs: list (nat * mty)) (fbss: list (list fbyte)) base k f fb :
    fields_disjoint fs → Forall (λ f, f.1 + mty_size f.2 ≤ length base)%nat fs →
    Forall2 (λ f fb, length fb = mty_size f.2) fs fbss →
    fs !! k = Some f → fbss !! k = Some fb →
    list_slice f.1 (mty_size f.2) (fill_fields (zip fs.*1 fbss) base) = fb.
  Proof.
    intros Hdisj Hin Hl Hf Hb.
    have Hlk : ∀ k f fb, fs !! k = Some f → fbss !! k = Some fb → length fb = mty_size f.2.
    { intros k' f' fb' Hf' Hb'. exact (Forall2_lookup_lr _ _ _ _ _ _ Hl Hf' Hb'). }
    rewrite -(Hlk k f fb Hf Hb).
    apply (list_slice_fill_fields _ _ k); [by rewrite lookup_zip_with list_lookup_fmap Hf /= Hb| |].
    - intros k' o' e' Hk' Hi.
      rewrite lookup_zip_with list_lookup_fmap in Hi.
      destruct (fs !! k') as [f'|] eqn:Hf'; [|done]. simpl in Hi.
      destruct (fbss !! k') as [fb'|] eqn:Hb'; [|done]. simpl in Hi. injection Hi as <- <-.
      rewrite (Hlk k' f' fb' Hf' Hb') (Hlk k f fb Hf Hb).
      destruct f as [o fm], f' as [o2 fm2]; simpl in *.
      destruct (Hdisj k' k o2 fm2 o fm) as [?|?]; [done|done|done|lia|lia].
    - rewrite (Hlk k f fb Hf Hb). exact (Forall_lookup_1 _ _ _ _ Hin Hf).
  Qed.

  (** The bytes of a struct filled with those of its fields are valid at its reads if those of
      the fields are. *)
  Local Lemma struct_moved_rd iv L {𝔄l} (fbss: list (list fbyte)) bs :
    Forall2 (λ 𝔅 fb, length fb = syn_bsize 𝔅 ∧ moved_rd iv 𝔅 (fb_erase <$> fb)) 𝔄l fbss →
    length bs = struct_size L 𝔄l →
    moved_rd iv (structₛ L 𝔄l) (fb_erase <$> fill_fields (zip (struct_offsets L 𝔄l) fbss) (inr <$> bs)).
  Proof.
    intros Hfbss Hbs. destruct iv; [|done]. rewrite /moved_rd.
    have Hfst : (struct_fields L 𝔄l).*1 = struct_offsets L 𝔄l.
    { rewrite /struct_fields fst_zip // length_fmap length_struct_offsets. lia. }
    have Hl : Forall2 (λ f fb, length fb = mty_size f.2) (struct_fields L 𝔄l) fbss.
    { rewrite /struct_fields. have Ho := length_struct_offsets L 𝔄l.
      clear -Hfbss Ho. revert Ho. generalize (struct_offsets L 𝔄l) as offsets.
      induction Hfbss as [|𝔅 fb 𝔅l fbss [Hl _] _ IH]; intros [|o offsets] Ho; simpl in *;
        try done; try lia. constructor; [done|]. apply IH. lia. }
    have Hdisj := struct_fields_disjoint L 𝔄l. have Hin := struct_fields_bounds L 𝔄l.
    rewrite -Hbs in Hin.
    change (syn_pbytes (structₛ L 𝔄l)) with
      (PBTuple (zip (struct_offsets L 𝔄l) (syn_pbytes <$> 𝔄l)) (struct_size L 𝔄l)).
    apply pb_reads_ok_tuple. apply Forall_lookup. intros k [o0 pb] Hk. cbn [fst snd].
    rewrite lookup_zip_with in Hk. destruct (struct_offsets L 𝔄l !! k) as [o'|] eqn:Ho;
      [|by simpl in Hk].
    simpl in Hk. rewrite list_lookup_fmap in Hk. destruct (𝔄l !! k) as [𝔅|] eqn:H𝔅;
      [|by simpl in Hk].
    injection Hk as <- <-.
    destruct (Forall2_lookup_l _ _ _ _ _ Hfbss H𝔅) as (fbk & Hbk & _ & Hrk).
    rewrite syn_pbytes_size /list_slice -fmap_drop -fmap_take -/(list_slice o' (syn_bsize 𝔅) _).
    rewrite -Hfst.
    rewrite (fill_fields_slice_at (struct_fields L 𝔄l) fbss (inr <$> bs) k (o', syn_mty 𝔅) fbk);
      [done|done|by rewrite length_fmap|done| |done].
    by rewrite /struct_fields lookup_zip_with Ho /= list_lookup_fmap H𝔅.
  Qed.

  Lemma ltype_obownb_peek {𝔄} (lt: lty 𝔄) : peek_stmt lt.
  Proof.
    induction 𝔄, lt as [𝔄 ty|𝔄 ty α|𝔄 lt κ' IH|𝔄 n lt IH|𝔄l L u lts IH|𝔄 ltc α IHc|𝔄l EL tyl i lt IH|𝔄 lt κ' IH|𝔄 ty|𝔄 lt κ' IH|𝔄 ty|𝔄 ty0|𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2|𝔄 n Hn ty0 lt IH|𝔄l UL tyl ults IHu|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX]
      using lty_ind';
      iIntros (E bk o iv m p r tπ d g tid l HE Hf Hp) "#BK H"; try done.
    - (* OfTy *)
      cbn [ltype_obownb]. iModIntro. by iApply bleaf_leaf_xrd.
    - (* UniqLty *)
      cbn [ltype_obownb]. destruct r as [?|[[l' r'] ξi]]; [done|].
      iDestruct "H" as (tπ') "(C & H)". iModIntro.
      iApply (ptr_xrd iv (uniq_borₛ 𝔄)); [by rewrite syn_bsize_uniq_bor|intros bs Hpv; by apply (pb_reads_ok_ptr l' (prfn_wit r'))|].
      iFrame "C". iIntros (bk') "C". iExists tπ'. iFrame.
    - (* OwnPtrLty *)
      cbn [ltype_obownb]. destruct r as [?|[[l' bs] r']]; [done|].
      iDestruct "H" as (tπ') "(C & H)". iModIntro.
      iApply (ptr_xrd iv (boxₛ 𝔄)); [by rewrite syn_bsize_box|intros bs' Hpv; by apply (pb_reads_ok_ptr l' (prfn_wit r'))|].
      iFrame "C". iIntros (bk') "C". iExists tπ'. iFrame.
    - (* GStructLty *)
      apply lty_forget_struct in Hf as [-> Hf]. cbn [ltype_obownb].
      destruct r as [?|rs]; [done|]. iDestruct "H" as (tπs bs Htπ) "[N Pad]".
      rewrite (hmap_lastb_const (λ _ lt, ltype_obownb bk o false false iv lt m)).
      iMod (fields_xrd with "BK N") as (fbss Hfbss) "[Bs W]";
        [done|done|done|by apply pat_tok_pat_struct|by rewrite length_struct_offsets|].
      have Hfl : Forall2 (λ 𝔅 fb, length fb = syn_bsize 𝔅) 𝔄l fbss.
      { eapply Forall2_impl; [exact Hfbss|]. by intros ?? [? _]. }
      rewrite struct_vpad_atb_eq. iDestruct "Pad" as "[[%Hbs Pad] %Ha]".
      iCombine "Bs Pad" as "B". rewrite (struct_bytes_xr bk L fbss l bs) //.
      iModIntro. iExists _. iFrame "B". iSplit.
      { iPureIntro. split; [rewrite length_fill_fields length_fmap Hbs; by rewrite syn_bsize_struct|].
        by apply struct_moved_rd. }
      iIntros (bk') "#BK' B". rewrite -(struct_bytes_xr bk' L fbss l bs) //. iDestruct "B" as "[Bs Pad]".
      iMod ("W" with "BK' Bs") as "N". iModIntro. iExists tπs, bs. iSplit; [done|].
      rewrite (hmap_lastb_const (λ _ lt, ltype_obownb bk' o false false iv lt m)). iFrame "N".
      rewrite struct_vpad_atb_eq. by iFrame.
    - (* SumLty *)
      destruct Hf as [_ Hf]. cbn [ltype_obownb]. destruct r as [?|s]; [done|].
      rewrite /sum_bnodeb. destruct (psum_proj i s) as [r'|] eqn:Hs; [|done].
      iDestruct "H" as (b1 b2 tπ' Htπ) "[R C]".
      iMod (IH with "BK C") as (fp [Hfp _]) "[P W]"; [done|done|by apply pat_tok_sum|].
      iDestruct (enum_rest_xr with "[$R $P]") as (Hl) "[B W']"; [done|].
      iModIntro. iExists _. iFrame "B". iSplit.
      { iPureIntro. split; [by rewrite Hl syn_bsize_enum|]. apply moved_rd_reads, pb_reads_ok_enum. }
      iIntros (bk') "#BK' B". iDestruct ("W'" with "B") as "[R P]".
      iMod ("W" with "BK' P") as "C". iModIntro. iExists b1, b2, tπ'. by iFrame.
    - (* ShrLty *)
      cbn [ltype_obownb]. iDestruct "H" as "[H %Hv]". iModIntro.
      iDestruct (bleaf_leaf_xrd iv E with "H") as "H"; [done|].
      iApply (bk_xrd_mono with "[] H"). iIntros (bk') "H !>". by iFrame.
    - (* OfRes *)
      cbn [ltype_obownb]. iModIntro. by iApply res_xrd.
    - (* ResUniqLty *)
      cbn [ltype_obownb]. rewrite /res_bnodeb. destruct r as [?|[[l' r'] ξi]]; [done|].
      iDestruct "H" as "(C & H)". iModIntro.
      iApply (ptr_xrd iv (uniq_borₛ 𝔄)); [by rewrite syn_bsize_uniq_bor|intros bs Hpv; by apply (pb_reads_ok_ptr l' (prfn_wit r'))|].
      iFrame "C". iIntros (bk') "C". iFrame.
    - (* Moved *)
      cbn [ltype_obownb]. iModIntro. by iApply moved_xrd.
    - (* UnionLty: the bytes of the conversion; every byte list is valid at the reads of a union *)
      iMod (ltype_obownb_xr (UnionLty UL tyl ults) with "BK H") as (fbs Hl) "[B W]"; [done..|].
      iModIntro. iExists fbs. iFrame "B W". iPureIntro. split; [done|].
      apply moved_rd_reads, pb_reads_ok_union.
    - (* OpenedLty *)
      cbn [ltype_obownb]. rewrite /opened_bnode. destruct p as [| | | | | | |κo' κl' p']; try done.
      iDestruct "H" as "[O H]". iMod (IHo with "BK H") as "H"; [done|done|done|]. iModIntro.
      iApply (bk_xrd_mono with "[O] H"). iIntros (bk') "H !>". by iFrame.
    - (* SumAnyLty *)
      have {}Hf := proj1 (lty_forget_sumany ELs ltss) Hf. cbn [ltype_obownb]. rewrite /sum_any_bnodeb.
      destruct r as [?|s]; [done|]. destruct (to_xsum s) as [j r'].
      iDestruct "H" as (b1 b2 tπ' Htπ) "(R & C)". rewrite hmap_hlookup.
      iDestruct "C" as "[%Hot C]". destruct (Hf j) as [_ Hfj].
      have IHj := HForall_hlookup _ _ j IHs.
      iMod (IHj with "BK C") as (fp [Hfp _]) "[P W]"; [done|done|by apply pat_tok_nth, pat_tok_sum|].
      iDestruct (enum_rest_xr with "[$R $P]") as (Hl) "[B W']"; [done|].
      iModIntro. iExists _. iFrame "B". iSplit.
      { iPureIntro. split; [by rewrite Hl syn_bsize_enum|]. apply moved_rd_reads, pb_reads_ok_enum. }
      iIntros (bk') "#BK' B". iDestruct ("W'" with "B") as "[R P]".
      iMod ("W" with "BK' P") as "C". iModIntro. iExists b1, b2, tπ'. iFrame "R".
      iSplit; [done|]. rewrite hmap_hlookup. by iFrame.
    - (* MaybeMoved *)
      cbn [ltype_obownb]. iDestruct "H" as (b) "[T H]". iModIntro. destruct b.
      + iDestruct (bleaf_leaf_xrd iv E with "H") as "H"; [done|].
        iApply (bk_xrd_mono with "[T] H"). iIntros (bk') "H !>". iExists true. by iFrame.
      + iDestruct (moved_xrd E with "H") as "H".
        iApply (bk_xrd_mono with "[T] H"). iIntros (bk') "H !>". iExists false. by iFrame.
  Qed.
End peek.

(** * Reading the discriminant of an enum at any variant *)

(** No read of the discriminator of [EL] overlaps the payload of variant [j] (as for a tagged
    layout): the discriminant is read from the rest of the bytes of the variant alone
    ([wp_get_discr_rest]). *)
Definition discr_rest (EL: enum_layout) (𝔄l: syn_typel) (j: fin (length 𝔄l)) : Prop :=
  ∀ offset it, (offset, it) ∈ discr_reads (enum_discr EL 𝔄l) →
    (offset + int_size it ≤ enum_offset EL 𝔄l j ∨ enum_offset EL 𝔄l j + syn_bsize (𝔄l !!ₗ j) ≤ offset)%nat.

(** The discriminant of an enum at any variant can be read: at every variant, no read of the
    discriminator overlaps the payload, or the payload owns its bytes ([lty_forget]): they are
    valid at the reads of its type ([ltype_obownb_peek]; the payload is at a valid position,
    where moved-out leaves keep the bytes of their moved value). A blocked leaf owns no bytes:
    the discriminant of a niche layout is not read through it. *)
Definition sumany_discr `{!typeG Σ} (EL: enum_layout) {𝔄l} (lts: hlist lty 𝔄l) : Prop :=
  ∀ j, discr_rest EL 𝔄l j ∨ lty_forget (lts +!! j).

Section discr.
  Context `{!typeG Σ}.

  (** Tagged layouts: the discriminator reads the tag only, before every payload. *)
  Lemma discr_rest_tagged (𝔄l: syn_typel) (j: fin (length 𝔄l)) :
    discr_rest (tagged_layout (syn_mty <$> 𝔄l)) 𝔄l j.
  Proof.
    set ms := syn_mty <$> 𝔄l.
    have Hly : enum_ly (tagged_layout ms) 𝔄l = tagged_layout ms.
    { apply enum_lay_tagged; [|by rewrite !length_fmap].
      apply Forall_fmap, Forall_forall=> ??. apply syn_mty_wf. }
    have Hr : discr_reads (seq_discr (length ms)) = [(0%nat, enum_tag (length ms))].
    { rewrite /seq_discr /=. f_equal. generalize (seq 0 (length ms)) as ns.
      intros ns. induction ns as [|k ns IH]; [done|]. by rewrite /= IH. }
    intros offset it. rewrite /enum_discr /enum_offset Hly /tagged_layout. cbn [el_discr el_vars].
    rewrite Hr. intros Hin. apply elem_of_list_singleton in Hin. injection Hin as -> ->. left.
    rewrite list_lookup_imap.
    have [m Hm] : is_Some (ms !! fin_to_nat j).
    { apply lookup_lt_is_Some. rewrite /ms length_fmap. apply fin_to_nat_lt. }
    rewrite Hm /=. apply align_up_ge.
  Qed.

  Lemma sumany_discr_tagged {𝔄l} (lts: hlist lty 𝔄l) :
    sumany_discr (tagged_layout (syn_mty <$> 𝔄l)) lts.
  Proof. intros j. left. apply discr_rest_tagged. Qed.

  (** Reading the discriminant of an enum at variant [j] from the rest of its bytes, if no
      read of the discriminator overlaps the payload, through a guard [G] of the rest, with the
      allocation witness of the enum. *)
  Lemma wp_get_discr_rest E EL 𝔄l (j: fin (length 𝔄l)) l b1 b2 (G: iProp Σ) Φ :
    ↑naN ⊆ E → discr_rest EL 𝔄l j → enum_rest_ok EL 𝔄l j b1 b2 →
    thin_ptr_aligned l (syn_align (enumₛ EL 𝔄l)) → enum_wit EL 𝔄l l -∗
    (G &&{↑naN}&&> l ↦b b1 ∗ (l +ₗ (enum_offset EL 𝔄l j + syn_bsize (𝔄l !!ₗ j))%nat) ↦b b2) -∗
    G -∗ (G -∗ Φ (MLitV (VInt (Z.of_nat (fin_to_nat j))))) -∗
    WP GetDiscr (syn_mty (enumₛ EL 𝔄l)) (MLit (VPtr l)) @ E {{ Φ }}.
  Proof.
    iIntros (HE Hr Hok Hal) "#Wt #Gd G HΦ".
    pose proof Hok as (Hl1 & Hl2 & pb & Hlp & _ & Hd).
    have Hwf := syn_mty_wf (enumₛ EL 𝔄l). rewrite syn_mty_enum in Hwf |- *.
    have Hal' := Hal. rewrite syn_align_enum in Hal'.
    set l2 := l +ₗ (enum_offset EL 𝔄l j + syn_bsize (𝔄l !!ₗ j))%nat.
    iApply (wp_get_discr_gen _ _ _ _ _ _ (bytes_reader (b1 ++ pb ++ b2))
      (λ offset it, thin_ptr_aligned (l +ₗ offset) (mty_align (MInt it)) ∧ (0 < int_size it)%nat ∧
        ((offset + int_size it ≤ length b1)%nat ∨ (length b1 + syn_bsize (𝔄l !!ₗ j) ≤ offset)%nat))
      (λ _, G) _ (discr_depth _) with "[] G [HΦ]");
      [done|exact Hd|done| | |by iIntros (k) "G"; iApply "HΦ"].
    { intros offset it Hin. split_and!; [by apply (discr_aligned_enum _ _ _ _ _ Hwf Hal')| |].
      - by eapply discr_reads_pos_enum.
      - rewrite Hl1. by apply Hr. }
    iIntros "!>" (offset it z k) "%Hok' %Hz G". destruct Hok' as (Hao & Hpos & Hlg). iMod lc_zero as "£0".
    iDestruct (enum_wit_read with "Wt") as "#Hw"; [done|done|done|done|].
    iApply (wp_load_na_inb_guarded _ _ _ _ (VInt z) G (l ↦b b1 ∗ l2 ↦b b2)
      (λ bs, decode_value (MInt it) bs = Some (VInt z)) 0 with "[$G $£0 $Gd]");
      [done|intros ??; exact Hao|done| |solve_check_value_triv| |].
    { intros bs Hbs ->. apply decode_value_length in Hbs. simpl in Hbs. lia. }
    { iIntros "!> [H1 H2]". destruct Hlg as [Hle|Hge].
      - iAssert (gfbytes l (inr <$> b1)) with "[H1]" as "H1"; [by rewrite gfbytes_bytes|].
        iDestruct (gfbytes_read_acc l (inr <$> b1) offset it z with "H1") as (bs) "(%Hbs & Hbs & Cl)".
        { rewrite fb_erase_inr -Hz /bytes_reader list_slice_app_le //. }
        iExists bs. iFrame "Hbs Hw". iSplit; [done|]. iIntros "Hbs". iFrame "H2".
        iDestruct ("Cl" with "Hbs") as "H1". by rewrite gfbytes_bytes.
      - iAssert (gfbytes l2 (inr <$> b2)) with "[H2]" as "H2"; [by rewrite gfbytes_bytes|].
        set offset' := (offset - (length b1 + syn_bsize (𝔄l !!ₗ j)))%nat.
        iDestruct (gfbytes_read_acc l2 (inr <$> b2) offset' it z with "H2") as (bs) "(%Hbs & Hbs & Cl)".
        { rewrite fb_erase_inr -Hz /bytes_reader list_slice_app_ge; [|lia].
          rewrite list_slice_app_ge; [|lia]. rewrite /offset' Hlp. do 2 f_equal. lia. }
        have Hl : l2 +ₗ offset' = l +ₗ offset.
        { rewrite /l2 /offset' shift_thin_ptr_assoc_nat. f_equal. f_equal. lia. }
        rewrite Hl. iExists bs. iFrame "Hbs Hw". iSplit; [done|]. iIntros "Hbs". iFrame "H1".
        rewrite -Hl. iDestruct ("Cl" with "Hbs") as "H2". by rewrite gfbytes_bytes. }
    iIntros "!> G". iSplit; [done|]. iFrame.
  Qed.

  Lemma enum_rest_atb_pure bk EL 𝔄l (j: fin (length 𝔄l)) l b1 b2 :
    enum_rest_atb bk EL 𝔄l j l b1 b2 ⊢
      ⌜enum_rest_ok EL 𝔄l j b1 b2 ∧ thin_ptr_aligned l (syn_align (enumₛ EL 𝔄l))⌝.
  Proof. rewrite enum_rest_atb_eq. iIntros "(_ & _ & % & % & _)". done. Qed.

  Lemma enum_rest_atb_wit bk EL 𝔄l (j: fin (length 𝔄l)) l b1 b2 :
    enum_rest_atb bk EL 𝔄l j l b1 b2 ⊢ enum_wit EL 𝔄l l.
  Proof. rewrite enum_rest_atb_eq. iIntros "(_ & _ & _ & _ & $)". Qed.

End discr.

Section case.
  Context `{!typeG Σ}.

End case.

Section unblock.
  Context `{!typeG Σ}.

  (** The unblocking of the head element and of the rest of a context, together. *)
  Lemma unblock_tctx_cons {𝔄 𝔄' 𝔄l 𝔄l'} (t: tctx_elt 𝔄) (t': tctx_elt 𝔄') (T: tctx 𝔄l)
      (T': tctx 𝔄l') κ E L g f :
    unblock_tctx E L κ +[t] +[t'] g → unblock_tctx E L κ T T' f →
    unblock_tctx E L κ (t +:: T) (t' +:: T')
      (λ π '(x -:: xl), λ '(x' -:: xl'), g π -[x] -[x'] ∧ f π xl xl').
  Proof.
    iIntros (Ut Un G tid [x xl] ?) "#LFT #LCNT #TIME #PROPH #UNIQ #E #L G #†κ /=[t T]".
    iMod (fractional.frac_split_guard_in_half with "G L") as (γ) "[H1 [H2 [#Gh #Back]]]";
      [solve_ndisj|].
    iMod (Un with "LFT LCNT TIME PROPH UNIQ E Gh H1 †κ T") as (dT xl') "[#⧖T ToT']".
    iMod (Ut _ tid -[x] with "LFT LCNT TIME PROPH UNIQ E Gh H2 †κ [t]") as (dt xl1) "[#⧖t Tot]";
      [iSplitL "t"; [iExact "t"|done]|].
    destruct xl1 as [x' []]. set d := dT `max` dt.
    iModIntro. iExists d, (x' -:: xl'). iCombine "⧖T ⧖t" as "$".
    iMod "ToT'". iMod "Tot". iModIntro. iNext. iMod "ToT'". iMod "Tot". iModIntro.
    iDestruct (step_fupdN_nmono _ (d * (d + 1)) with "ToT'") as "ToT'"; [nia|].
    iDestruct (step_fupdN_nmono _ (d * (d + 1)) with "Tot") as "Tot"; [nia|].
    iCombine "ToT' Tot" as "X". iApply (step_fupdN_wand with "X").
    iIntros "[>(H1 & T' & ObsT) >(H2 & [t' _] & Obst)]".
    iMod (fupd_mask_mono with "(Back H1 H2)") as "$"; [solve_ndisj|].
    iModIntro. iFrame. iCombine "Obst ObsT" as "Obs". iApply (proph_obs_impl with "Obs").
    by intros π [??].
  Qed.

  (** The unblocking of the leaves of an enum at any variant: the unblocking of the sum place
      at the variant of its value. The receipts held by the enum (those of the variant that holds
      the most) pay for the unblocking at each variant. *)
  Lemma unblock_tctx_oplace_sumany1 {EL 𝔄l 𝔄} p n α (K: pctx (enumₛ EL 𝔄l) 𝔄)
      `{!PctxOwnedPath K} (lts lts': hlist lty 𝔄l) `{!PctxNoExclBlockedUnderUnion K (hcmap (λ _ lt, lty_excl lt) lts)}
      `{!PctxNoExclBlockedUnderUnion K (hcmap (λ _ lt, lty_excl lt) lts')} E L fs :
    sumany_tyl lts' = sumany_tyl lts →
    lty_wf_to (pctx_pos (POwn n K)) (SumAnyLty EL lts) (SumAnyLty EL lts') →
    (∀ j e mm, lty_num_receipts (SumAnyLty EL lts') e mm + lty_num_receipts (lts +!! j) e mm ≤
      lty_num_receipts (SumAnyLty EL lts) e mm + lty_num_receipts (lts' +!! j) e mm) →
    (∀ j, unblock_tctx E L α +[p ◁ₗown{n} pctx_plug K (SumLty EL (sumany_tyl lts) j (lts +!! j))]
      +[p ◁ₗown{n} pctx_plug K (SumLty EL (sumany_tyl lts) j (lts' +!! j))] (fs j)) →
    unblock_tctx E L α +[p ◁ₗown{n} pctx_plug K (SumAnyLty EL lts)]
      +[p ◁ₗown{n} pctx_plug K (SumAnyLty EL lts')]
      (λ π '-[x] '-[x'], let 'xinj j _ := to_xsum (pctx_get K x.1.2) in fs j π -[x] -[x']).
  Proof.
    intros Hf Hto Hn Hj.
    iIntros (G tid [x []] ?) "LFT LCNT TIME PROPH UNIQ E L G †α /=[Tp _]".
    iDestruct (oplace_elt_wf with "Tp") as "[%Hwf Tp]".
    destruct (to_xsum (pctx_get K x.1.2)) as [j a] eqn:Ej.
    have Hy : pctx_get K x.1.2 = pinj j a.
    { by rewrite -(semi_iso' to_xsum of_xsum (pctx_get K x.1.2)) Ej. }
    iMod (oplace_elt_sumany_sum_rc _ p n K lts j x with "Tp") as "[Tp ⧗]";
      [by exists a|by apply (pctx_no_excl_blocked_under_union_hcmap K lts)|].
    iMod (Hj j G tid -[x] with "LFT LCNT TIME PROPH UNIQ E L G †α [Tp]") as (d xl') "[⧖ Upd]";
      [iSplitL "Tp"; [iExact "Tp"|done]|].
    destruct xl' as [x' []].
    iModIntro. iExists d, -[x']. iFrame "⧖".
    iMod "Upd". iModIntro. iNext. iMod "Upd". iModIntro.
    iApply (step_fupdN_wand with "Upd"). iIntros ">(G & [Tp _] & Obs)".
    iMod (oplace_elt_sum_sumany_rc _ p n K (sumany_tyl lts) j lts' x' _ 0 with "⧗ Tp") as "[Tp _]".
    { have Ej' : lty_fold (lts' +!! j) = sumany_tyl lts' +!! j by rewrite hmap_hlookup.
      by rewrite -Hf Ej' hlist_set_hlookup. }
    { intros _. apply Hto, (lty_wf_plug (POwn n K)), Hwf. }
    { have := Hn j (pctx_ne K 0 0) (pctx_nmm K 0 0).
      have := lty_num_receipts_sumany_ge (EL:=EL) lts j (pctx_ne K 0 0) (pctx_nmm K 0 0). lia. }
    { by apply (pctx_no_excl_blocked_under_union_hcmap K lts'). }
    iModIntro. iFrame "G". iSplitL "Tp"; [iSplitL "Tp"; [iExact "Tp"|done]|]. done.
  Qed.

  (** The unblocking of an enum at any variant and of the rest of the context. *)
  Lemma unblock_tctx_oplace_sumany {EL 𝔄l 𝔄 𝔄l1 𝔄l1'} p n α (K: pctx (enumₛ EL 𝔄l) 𝔄)
      `{!PctxOwnedPath K} (lts lts': hlist lty 𝔄l) `{!PctxNoExclBlockedUnderUnion K (hcmap (λ _ lt, lty_excl lt) lts)}
      `{!PctxNoExclBlockedUnderUnion K (hcmap (λ _ lt, lty_excl lt) lts')} (T: tctx 𝔄l1) (T': tctx 𝔄l1') E L f fs :
    sumany_tyl lts' = sumany_tyl lts →
    lty_wf_to (pctx_pos (POwn n K)) (SumAnyLty EL lts) (SumAnyLty EL lts') →
    (∀ j e mm, lty_num_receipts (SumAnyLty EL lts') e mm + lty_num_receipts (lts +!! j) e mm ≤
      lty_num_receipts (SumAnyLty EL lts) e mm + lty_num_receipts (lts' +!! j) e mm) →
    (∀ j, unblock_tctx E L α +[p ◁ₗown{n} pctx_plug K (SumLty EL (sumany_tyl lts) j (lts +!! j))]
      +[p ◁ₗown{n} pctx_plug K (SumLty EL (sumany_tyl lts) j (lts' +!! j))] (fs j)) →
    unblock_tctx E L α T T' f →
    unblock_tctx E L α (p ◁ₗown{n} pctx_plug K (SumAnyLty EL lts) +:: T)
      (p ◁ₗown{n} pctx_plug K (SumAnyLty EL lts') +:: T')
      (λ π '(x -:: xl) '(x' -:: xl'),
        (let 'xinj j _ := to_xsum (pctx_get K x.1.2) in fs j π -[x] -[x']) ∧ f π xl xl').
  Proof.
    intros Hf Hto Hn Hj Un.
    exact (unblock_tctx_cons _ _ T T' α E L _ f
      (unblock_tctx_oplace_sumany1 p n α K lts lts' E L fs Hf Hto Hn Hj) Un).
  Qed.
End unblock.

Section resolve.
  Context `{!typeG Σ}.

  (** Resolving an enum at any variant resolves the payload of the variant of its value: the
      criterion is a case on the variant ("if the enum is at variant [j], the criterion of
      component [j]"). (Boxes in the payloads are not freed, [lty_mfreeb].) *)
  Lemma lty_resolve_sumany {EL 𝔄l} E L (lts: hlist lty 𝔄l)
      (Φs: ∀ j: fin (length 𝔄l), ~~ (𝔄l !!ₗ j) → proph_asn → Prop) :
    (∀ j, lty_resolve E L (lts +!! j) (Φs j)) →
    lty_resolve E L (SumAnyLty EL lts) (λ x π, let 'xinj j y := to_xsum x in Φs j y π).
  Proof.
    intros H. apply lty_resolve_intro; [by left|].
    iIntros (G F m x ζm q d g tid l ??) "LFT LCNT PROPH UNIQ TIME E L G Own".
    destruct (pinj_cases x) as (j & a & ->).
    rewrite lty_rfn_sumany_pinj /ltype_own ltype_own_sumany_pinj (pat_nth_sumany (EL:=EL)).
    iDestruct "Own" as "(_ & _ & C)". iDestruct (ltype_own_iv_false with "C") as "C".
    iMod ((proj1 (H j)) with "LFT LCNT PROPH UNIQ TIME E L G C") as "[_ Upd]"; [done|].
    iModIntro. iSplitR; [done|]. by rewrite to_xsum_pinj.
  Qed.
End resolve.
