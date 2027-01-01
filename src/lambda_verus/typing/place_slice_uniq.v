(** * Indexing below a unique borrow of an array

A unique borrow of an array [&uniq [T; n]] is indexed through the slice place of its
referent: the referent [OfTy (array_ty n ty)] is unfolded into
[AsSliceLty n ty (SliceLty (OfTy ty))] below the borrow ([type_unfold_vplace_asslice_instr]; the
body of the borrow is switched, [cpd_unfold_uniq], as for a struct), and the slice place is
split and its parts converted as for owned places, below the borrow (the split/join/sub-array
rules [type_vplace_asslice_*_instr] of [place_proj_cases.v], at the hole of any [K] whose
hole is the whole referent of a unique borrow, e.g. [K = PUniq κ PHole]: the node of the
compound body is switched, [cpd_rebody], at the same refinement and value). The generic place
rules then reach an element through [PUniq κ (PAsSlice n ty …)]: the slice steps are
well-formed below the borrow ([pctx_swf]), given the fold equations recorded by the [Uniq]
interpretation of [AsSliceLty] ([lty_ufeq]). *)

From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export place_slice place_puniq.
From lrust.typing Require Import type_context programs lft_contexts uniq_util uniq_bor own shr_bor bytes_layout value_ctx unit freeable_util int.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

Section uniq_slice.
  Context `{!typeG Σ}.

  (** ** Refinements *)

  Lemma lty_rfn_asslice_slice {𝔄} n `{!ArrayLen n} (ty: type 𝔄) (y: ~~(arrayₛ n 𝔄)) ζm q :
    lty_rfn (AsSliceLty n ty (SliceLty (OfTy ty))) y ζm q = prfn_fields_in (array_lay n 𝔄) y.
  Proof.
    rewrite /= ?imap_place_in /prfn_fields_in. f_equal.
    etrans; [|apply (parray_set_to_list n (pmap (λ _ x, inl (PlaceIn x)) y))].
    f_equal. by rewrite parray_to_list_pmap.
  Qed.

  (** The slice places of folded elements have the refinement of [SliceLty]. *)
  Lemma lty_rfn_concat_slice {𝔄} (ty: type 𝔄) px ys ζm q :
    lty_rfn (ConcatLty (SliceLty (OfTy ty)) (SliceLty (OfTy ty)) px) ys ζm q = lty_rfn (SliceLty (OfTy ty)) ys ζm q.
  Proof. rewrite /= !imap_place_in -fmap_app take_drop //. Qed.

  Lemma lty_rfn_array_ofty {𝔄} (ty: type 𝔄) k ys ζm q :
    lty_rfn (ArrayLty k (OfTy ty)) ys ζm q = lty_rfn (SliceLty (OfTy ty)) ys ζm q.
  Proof.
    rewrite /= !imap_place_in -fmap_app take_drop //.
  Qed.

  Lemma pat_blk_array_ofty {𝔄} (ty: type 𝔄) k : pat_blk_lfts (lty_pat (ArrayLty k (OfTy ty))) = [].
  Proof. cbn [lty_pat]. rewrite pat_blk_lfts_struct fmap_replicate. by induction k. Qed.

  (** ** Changing the referent of a unique borrow, with a precondition *)

  (** The condition on the exclusive bytes of the hole ([hole_xok]) for a conversion that keeps
      the value [y] of the hole and takes the new refinement at the blocking map [G y ζm]. *)
  Definition hole_xokm {𝔅 𝔄} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅) (G: ~~𝔅 → blk_map → blk_map) : Prop :=
    pctx_xseen K → lty_wfs lt → ∀ y y' ζm q, y' = y → lty_topin lt y →
      slty_vexcl (pctx_hlen K) lt' (lty_rfn lt' y' (G y ζm) q) = slty_vexcl (pctx_hlen K) lt (lty_rfn lt y ζm q).

  Lemma hole_xokm_rxok {𝔅 𝔄} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅) G y ζm q :
    hole_xokm K lt lt' G → lty_wfs lt → (pctx_xseen K → lty_topin lt y) →
    hole_rxok K lt (lty_rfn lt y ζm q) lt' (lty_rfn lt' y (G y ζm) q).
  Proof. intros H Hw Ht Hs. apply H; auto. Qed.

  Lemma hole_xokm_of_eq {𝔅 𝔄} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅) G :
    lty_sumany_free lt → lty_sumany_free lt' → lty_xexcl lt' = lty_xexcl lt → hole_xokm K lt lt' G.
  Proof. intros Hf Hf' H Hs _ y y' ζm q _ _. by apply hole_rxok_of_eq. Qed.

  Lemma hole_xokm_of_nil {𝔅 𝔄} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅) G :
    (∀ m, slty_excl m lt = []) → (∀ m, slty_excl m lt' = []) → hole_xokm K lt lt' G.
  Proof. intros H H' Hs _ y y' ζm q _ _. by apply hole_rxok_of_nil. Qed.

  Lemma hole_xokm_unseen {𝔅 𝔄} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅) G :
    pctx_xseen K = false → hole_xokm K lt lt' G.
  Proof. intros H Hs. by rewrite H in Hs. Qed.

  (** As [vplace_conv] (the value does not change; the hole at its backend [bkh]; a token for
      [pctx_ulft K lt] only), consuming the facts [Q] of a context [T], under the precondition
      [P] (on the value of the hole, the blocking map and the context), and learning the fact
      [R]. *)
  (** The same with a new blocking map [F y ζm] for the new place ([y] the value of the hole):
      the new refinement of the hole is taken at it. *)
  Definition vplace_conv_genmF {𝔅 𝔄 ℭl} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅) (F: ~~𝔅 → blk_map → blk_map)
      (Q: plist (~~) ℭl → Prop) (P: ~~𝔅 → blk_map → plist (~~) ℭl → Prop) (R: Prop) : Prop :=
    hole_xokm K lt lt' F ∧ (lty_hok K lt' →
    ∀ xl (x: ~~𝔄) ζm dh gh D tid lh tπh bkh (G: iProp Σ) E, Q xl → P (pctx_get K x) ζm xl →
      Timeless G → lazyE ∪ ↑timeN ⊆ E → pctx_dlev K ≤ D → dh < D ∧ gh ≤ D → (pctx_vfat K → bkh = []) →
      ptr_valid_range lh (syn_vbsize (pctx_get K x)) →
    ⊢ llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ time_ctx -∗ bk_wf bkh -∗
      (G &&{↑NllftG}&&> @[pctx_ulft K lt]) -∗ G -∗
      ⧖D -∗ £(D + 1) -∗ ⧗(D + 2) -∗
      hole_bown bkh false (pctx_vfat K) (pctx_hinv K false) lt (pctx_kind K (Owned 0) x) (lty_pat lt)
        (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K)) tπh dh gh tid lh ={E}=∗
      ⌜R⌝ ∗ ∃ ζl' (q: Qp) tπh',
        ⟨π, sem_pmeta (prfn_den (lty_rfn lt' (pctx_get K x) (F (pctx_get K x) ζm) (pctx_vpath K)) π) =
          sem_pmeta (prfn_den (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K)) π)⟩ ∗
        ⌜∀ ζl, prfn_rsv (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K)) ζl →
          prfn_rsv (lty_rfn lt' (pctx_get K x) (F (pctx_get K x) ζm) (pctx_vpath K)) (ζl ++ ζl')⌝ ∗
        ⌜hole_ok K (pctx_kind K (Owned 0) x) None (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K))
          (lty_rfn lt' (pctx_get K x) (F (pctx_get K x) ζm) (pctx_vpath K)) tπh tπh'⌝ ∗
        q:+[ζl'] ∗ (q:+[ζl'] ={E}=∗
          hole_bown bkh false (pctx_vfat K) (pctx_hinv K false) lt' (pctx_kind K (Owned 0) x) (lty_pat lt')
            (lty_rfn lt' (pctx_get K x) (F (pctx_get K x) ζm) (pctx_vpath K)) tπh' dh gh tid lh ∗ G)).

  Definition vplace_conv_genm {𝔅 𝔄 ℭl} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅)
      (Q: plist (~~) ℭl → Prop) (P: ~~𝔅 → blk_map → plist (~~) ℭl → Prop) (R: Prop) : Prop :=
    hole_xok K lt lt' (λ y y', y' = y) ∧ (lty_hok K lt' →
    ∀ xl (x: ~~𝔄) ζm dh gh D tid lh tπh bkh (G: iProp Σ) E, Q xl → P (pctx_get K x) ζm xl →
      Timeless G → lazyE ∪ ↑timeN ⊆ E → pctx_dlev K ≤ D → dh < D ∧ gh ≤ D → (pctx_vfat K → bkh = []) →
      ptr_valid_range lh (syn_vbsize (pctx_get K x)) →
    ⊢ llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ time_ctx -∗ bk_wf bkh -∗
      (G &&{↑NllftG}&&> @[pctx_ulft K lt]) -∗ G -∗
      ⧖D -∗ £(D + 1) -∗ ⧗(D + 2) -∗
      hole_bown bkh false (pctx_vfat K) (pctx_hinv K false) lt (pctx_kind K (Owned 0) x) (lty_pat lt)
        (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K)) tπh dh gh tid lh ={E}=∗
      ⌜R⌝ ∗ ∃ ζl' (q: Qp) tπh',
        ⟨π, sem_pmeta (prfn_den (lty_rfn lt' (pctx_get K x) ζm (pctx_vpath K)) π) =
          sem_pmeta (prfn_den (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K)) π)⟩ ∗
        ⌜∀ ζl, prfn_rsv (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K)) ζl →
          prfn_rsv (lty_rfn lt' (pctx_get K x) ζm (pctx_vpath K)) (ζl ++ ζl')⌝ ∗
        ⌜hole_ok K (pctx_kind K (Owned 0) x) None (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K))
          (lty_rfn lt' (pctx_get K x) ζm (pctx_vpath K)) tπh tπh'⌝ ∗
        q:+[ζl'] ∗ (q:+[ζl'] ={E}=∗
          hole_bown bkh false (pctx_vfat K) (pctx_hinv K false) lt' (pctx_kind K (Owned 0) x) (lty_pat lt')
            (lty_rfn lt' (pctx_get K x) ζm (pctx_vpath K)) tπh' dh gh tid lh ∗ G)).

  (** The same with a precondition [P] on the value of the hole and the context. *)
  Definition vplace_conv_gen {𝔅 𝔄 ℭl} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅)
      (Q: plist (~~) ℭl → Prop) (P: ~~𝔅 → plist (~~) ℭl → Prop) (R: Prop) : Prop :=
    vplace_conv_genm K lt lt' Q (λ y _ xl, P y xl) R.

  (** The refinement of a place does not depend on the entries of the blocking map at the
      paths below the hole of [K]. *)
  Lemma pctx_vrfn_blk_irrel {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxVRoot K} x ζm ζm' r :
    (∀ t, (∀ s, t ≠ s ++ pctx_vpath K) → blk_lookup_opt ζm t = blk_lookup_opt ζm' t) →
    pctx_vrfn K x ζm r = pctx_vrfn K x ζm' r.
  Proof.
    rename select (PctxVRoot K) into HK. intros Hm.
    destruct K; try (exfalso; exact HK); simpl in Hm |- *; try done;
      (rewrite (pctx_rfn_blk_irrel _ _ ζm ζm'); [done|]); intros t; rewrite app_nil_r; apply Hm.
  Qed.

  (** As [type_change_vplace_instr], with a context [T] consumed and a context [T']
      produced, and a new blocking map [F y ζm] ([y] the value of the hole) that agrees with the
      old one outside the paths below the hole. *)
  (** The same with an existential parameter [w] of the conversion (e.g. fresh prophecy variables):
      the new blocking map is [F w y ζm], the conversion gives the fact [S w y ζm] and, with the new
      hole, the observation [Φ w y ζm]; the conversion also gets a token of a lifetime [κx] (e.g.
      the lifetime of a type whose values it shares). *)
  Definition vplace_conv_genmW {𝔅 𝔄 ℭl W} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅) (F: W → ~~𝔅 → blk_map → blk_map)
      (S: W → ~~𝔅 → blk_map → Prop) (Φ: W → ~~𝔅 → blk_map → proph_asn → Prop)
      (Q: plist (~~) ℭl → Prop) (P: ~~𝔅 → blk_map → plist (~~) ℭl → Prop) (R: Prop) (κx: lft) : Prop :=
    (∀ w, hole_xokm K lt lt' (F w)) ∧ (lty_hok K lt' →
    ∀ xl (x: ~~𝔄) ζm dh gh D tid lh tπh bkh (G: iProp Σ) E, Q xl → P (pctx_get K x) ζm xl →
      Timeless G → lazyE ∪ ↑timeN ⊆ E → pctx_dlev K ≤ D → dh < D ∧ gh ≤ D → (pctx_vfat K → bkh = []) →
      ptr_valid_range lh (syn_vbsize (pctx_get K x)) →
    ⊢ llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ time_ctx -∗ bk_wf bkh -∗
      (G &&{↑NllftG}&&> @[pctx_ulft K lt ⊓ κx]) -∗ G -∗
      ⧖D -∗ £(D + 1) -∗ ⧗(D + 2) -∗
      hole_bown bkh false (pctx_vfat K) (pctx_hinv K false) lt (pctx_kind K (Owned 0) x) (lty_pat lt)
        (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K)) tπh dh gh tid lh ={E}=∗
      ⌜R⌝ ∗ ∃ w ζl' (q: Qp) tπh', ⌜S w (pctx_get K x) ζm⌝ ∗
        ⟨π, sem_pmeta (prfn_den (lty_rfn lt' (pctx_get K x) (F w (pctx_get K x) ζm) (pctx_vpath K)) π) =
          sem_pmeta (prfn_den (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K)) π)⟩ ∗
        ⌜∀ ζl, prfn_rsv (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K)) ζl →
          prfn_rsv (lty_rfn lt' (pctx_get K x) (F w (pctx_get K x) ζm) (pctx_vpath K)) (ζl ++ ζl')⌝ ∗
        ⌜hole_ok K (pctx_kind K (Owned 0) x) None (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K))
          (lty_rfn lt' (pctx_get K x) (F w (pctx_get K x) ζm) (pctx_vpath K)) tπh tπh'⌝ ∗
        q:+[ζl'] ∗ (q:+[ζl'] ={E}=∗
          hole_bown bkh false (pctx_vfat K) (pctx_hinv K false) lt' (pctx_kind K (Owned 0) x) (lty_pat lt')
            (lty_rfn lt' (pctx_get K x) (F w (pctx_get K x) ζm) (pctx_vpath K)) tπh' dh gh tid lh ∗ G ∗ ⟨π, Φ w (pctx_get K x) ζm π⟩)).

  (** The same, where the conversion also gets the relation of the blocked lifetimes of the new
      place to those of the old one and to the enclosing unique borrows ([pat_mix], from
      [lty_blk_ok]): a new place may block a new lifetime included in theirs. *)
  Definition vplace_conv_genmWI {𝔅 𝔄 ℭl W} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅) (F: W → ~~𝔅 → blk_map → blk_map)
      (S: W → ~~𝔅 → blk_map → Prop) (Φ: W → ~~𝔅 → blk_map → proph_asn → Prop)
      (Q: plist (~~) ℭl → Prop) (P: ~~𝔅 → blk_map → plist (~~) ℭl → Prop) (R: Prop) (κx: lft) : Prop :=
    (∀ w, hole_xokm K lt lt' (F w)) ∧ (lty_hok K lt' →
    ∀ xl (x: ~~𝔄) ζm dh gh D tid lh tπh bkh (G: iProp Σ) E, Q xl → P (pctx_get K x) ζm xl →
      Timeless G → lazyE ∪ ↑timeN ⊆ E → pctx_dlev K ≤ D → dh < D ∧ gh ≤ D → (pctx_vfat K → bkh = []) →
      ptr_valid_range lh (syn_vbsize (pctx_get K x)) →
    ⊢ llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ pat_mix (pctx_ulfts K) (lty_pat lt) (lty_pat lt') -∗
      time_ctx -∗ bk_wf bkh -∗
      (G &&{↑NllftG}&&> @[pctx_ulft K lt ⊓ κx]) -∗ G -∗
      ⧖D -∗ £(D + 1) -∗ ⧗(D + 2) -∗
      hole_bown bkh false (pctx_vfat K) (pctx_hinv K false) lt (pctx_kind K (Owned 0) x) (lty_pat lt)
        (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K)) tπh dh gh tid lh ={E}=∗
      ⌜R⌝ ∗ ∃ w ζl' (q: Qp) tπh', ⌜S w (pctx_get K x) ζm⌝ ∗
        ⟨π, sem_pmeta (prfn_den (lty_rfn lt' (pctx_get K x) (F w (pctx_get K x) ζm) (pctx_vpath K)) π) =
          sem_pmeta (prfn_den (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K)) π)⟩ ∗
        ⌜∀ ζl, prfn_rsv (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K)) ζl →
          prfn_rsv (lty_rfn lt' (pctx_get K x) (F w (pctx_get K x) ζm) (pctx_vpath K)) (ζl ++ ζl')⌝ ∗
        ⌜hole_ok K (pctx_kind K (Owned 0) x) None (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K))
          (lty_rfn lt' (pctx_get K x) (F w (pctx_get K x) ζm) (pctx_vpath K)) tπh tπh'⌝ ∗
        q:+[ζl'] ∗ (q:+[ζl'] ={E}=∗
          hole_bown bkh false (pctx_vfat K) (pctx_hinv K false) lt' (pctx_kind K (Owned 0) x) (lty_pat lt')
            (lty_rfn lt' (pctx_get K x) (F w (pctx_get K x) ζm) (pctx_vpath K)) tπh' dh gh tid lh ∗ G ∗ ⟨π, Φ w (pctx_get K x) ζm π⟩)).

  Lemma vplace_conv_genmW_WI {𝔅 𝔄 ℭl W} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅) (F: W → ~~𝔅 → blk_map → blk_map)
      (S: W → ~~𝔅 → blk_map → Prop) (Φ: W → ~~𝔅 → blk_map → proph_asn → Prop)
      (Q: plist (~~) ℭl → Prop) (P: ~~𝔅 → blk_map → plist (~~) ℭl → Prop) (R: Prop) (κx: lft) :
    vplace_conv_genmW K lt lt' F S Φ Q P R κx → vplace_conv_genmWI K lt lt' F S Φ Q P R κx.
  Proof.
    intros [Hx Hc]. split; [done|].
    iIntros (Hok xl x ζm dh gh D tid lh tπh bkh G E HQ HP ? HE ??? Hvl) "LFT PROPH UNIQ _".
    iApply (Hc Hok xl x ζm dh gh D tid lh tπh bkh G E HQ HP with "LFT PROPH UNIQ"); done.
  Qed.

  (** The same, where the conversion also gets a persistent fact [Pp] of the lifetime context
      (e.g. the inclusion of a lifetime in the lifetime of a type, from [ty_outlives_E], for a
      share inside the conversion). *)
  Definition vplace_conv_genmWIP {𝔅 𝔄 ℭl W} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅) (F: W → ~~𝔅 → blk_map → blk_map)
      (S: W → ~~𝔅 → blk_map → Prop) (Φ: W → ~~𝔅 → blk_map → proph_asn → Prop)
      (Q: plist (~~) ℭl → Prop) (P: ~~𝔅 → blk_map → plist (~~) ℭl → Prop) (R: Prop) (κx: lft)
      (Pp: iProp Σ) : Prop :=
    (∀ w, hole_xokm K lt lt' (F w)) ∧ (lty_hok K lt' →
    ∀ xl (x: ~~𝔄) ζm dh gh D tid lh tπh bkh (G: iProp Σ) E, Q xl → P (pctx_get K x) ζm xl →
      Timeless G → lazyE ∪ ↑timeN ⊆ E → pctx_dlev K ≤ D → dh < D ∧ gh ≤ D → (pctx_vfat K → bkh = []) →
      ptr_valid_range lh (syn_vbsize (pctx_get K x)) →
    ⊢ llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ pat_mix (pctx_ulfts K) (lty_pat lt) (lty_pat lt') -∗
      □ Pp -∗ time_ctx -∗ bk_wf bkh -∗
      (G &&{↑NllftG}&&> @[pctx_ulft K lt ⊓ κx]) -∗ G -∗
      ⧖D -∗ £(D + 1) -∗ ⧗(D + 2) -∗
      hole_bown bkh false (pctx_vfat K) (pctx_hinv K false) lt (pctx_kind K (Owned 0) x) (lty_pat lt)
        (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K)) tπh dh gh tid lh ={E}=∗
      ⌜R⌝ ∗ ∃ w ζl' (q: Qp) tπh', ⌜S w (pctx_get K x) ζm⌝ ∗
        ⟨π, sem_pmeta (prfn_den (lty_rfn lt' (pctx_get K x) (F w (pctx_get K x) ζm) (pctx_vpath K)) π) =
          sem_pmeta (prfn_den (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K)) π)⟩ ∗
        ⌜∀ ζl, prfn_rsv (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K)) ζl →
          prfn_rsv (lty_rfn lt' (pctx_get K x) (F w (pctx_get K x) ζm) (pctx_vpath K)) (ζl ++ ζl')⌝ ∗
        ⌜hole_ok K (pctx_kind K (Owned 0) x) None (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K))
          (lty_rfn lt' (pctx_get K x) (F w (pctx_get K x) ζm) (pctx_vpath K)) tπh tπh'⌝ ∗
        q:+[ζl'] ∗ (q:+[ζl'] ={E}=∗
          hole_bown bkh false (pctx_vfat K) (pctx_hinv K false) lt' (pctx_kind K (Owned 0) x) (lty_pat lt')
            (lty_rfn lt' (pctx_get K x) (F w (pctx_get K x) ζm) (pctx_vpath K)) tπh' dh gh tid lh ∗ G ∗ ⟨π, Φ w (pctx_get K x) ζm π⟩)).

  Lemma vplace_conv_genmWI_WIP {𝔅 𝔄 ℭl W} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅) (F: W → ~~𝔅 → blk_map → blk_map)
      (S: W → ~~𝔅 → blk_map → Prop) (Φ: W → ~~𝔅 → blk_map → proph_asn → Prop)
      (Q: plist (~~) ℭl → Prop) (P: ~~𝔅 → blk_map → plist (~~) ℭl → Prop) (R: Prop) (κx: lft) Pp :
    vplace_conv_genmWI K lt lt' F S Φ Q P R κx → vplace_conv_genmWIP K lt lt' F S Φ Q P R κx Pp.
  Proof.
    intros [Hx Hc]. split; [done|].
    iIntros (Hok xl x ζm dh gh D tid lh tπh bkh G E HQ HP ? HE ??? Hvl) "LFT PROPH UNIQ Mix _".
    iApply (Hc Hok xl x ζm dh gh D tid lh tπh bkh G E HQ HP with "LFT PROPH UNIQ Mix"); done.
  Qed.

  (** The same, where the conversion also gets [c'] packages (for a cost per element of a
      slice, [max_usize] of them). *)
  Definition vplace_conv_genmWIPX {𝔅 𝔄 ℭl W} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅) (F: W → ~~𝔅 → blk_map → blk_map)
      (S: W → ~~𝔅 → blk_map → Prop) (Φ: W → ~~𝔅 → blk_map → proph_asn → Prop)
      (Q: plist (~~) ℭl → Prop) (P: ~~𝔅 → blk_map → plist (~~) ℭl → Prop) (R: Prop) (κx: lft)
      (Pp: iProp Σ) (c': nat) : Prop :=
    (∀ w, hole_xokm K lt lt' (F w)) ∧ (lty_hok K lt' →
    ∀ xl (x: ~~𝔄) ζm dh gh D tid lh tπh bkh (G: iProp Σ) E, Q xl → P (pctx_get K x) ζm xl →
      Timeless G → lazyE ∪ ↑timeN ⊆ E → pctx_dlev K ≤ D → dh < D ∧ gh ≤ D → (pctx_vfat K → bkh = []) →
      ptr_valid_range lh (syn_vbsize (pctx_get K x)) →
      (is_Some (pctx_uend K) ∨ pctx_ltail K = true → pm_valid (syn_pmeta (pctx_get K x))) →
    ⊢ llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ pat_mix (pctx_ulfts K) (lty_pat lt) (lty_pat lt') -∗
      □ Pp -∗ time_ctx -∗ bk_wf bkh -∗
      (G &&{↑NllftG}&&> @[pctx_ulft K lt ⊓ κx]) -∗ G -∗
      ⧖D -∗ £(D + 1) -∗ ⧗(D + 2) -∗ ⧗(c' * (2 + D)) -∗
      hole_bown bkh false (pctx_vfat K) (pctx_hinv K false) lt (pctx_kind K (Owned 0) x) (lty_pat lt)
        (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K)) tπh dh gh tid lh ={E}=∗
      ⌜R⌝ ∗ ∃ w ζl' (q: Qp) tπh', ⌜S w (pctx_get K x) ζm⌝ ∗
        ⟨π, sem_pmeta (prfn_den (lty_rfn lt' (pctx_get K x) (F w (pctx_get K x) ζm) (pctx_vpath K)) π) =
          sem_pmeta (prfn_den (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K)) π)⟩ ∗
        ⌜∀ ζl, prfn_rsv (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K)) ζl →
          prfn_rsv (lty_rfn lt' (pctx_get K x) (F w (pctx_get K x) ζm) (pctx_vpath K)) (ζl ++ ζl')⌝ ∗
        ⌜hole_ok K (pctx_kind K (Owned 0) x) None (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K))
          (lty_rfn lt' (pctx_get K x) (F w (pctx_get K x) ζm) (pctx_vpath K)) tπh tπh'⌝ ∗
        q:+[ζl'] ∗ (q:+[ζl'] ={E}=∗
          hole_bown bkh false (pctx_vfat K) (pctx_hinv K false) lt' (pctx_kind K (Owned 0) x) (lty_pat lt')
            (lty_rfn lt' (pctx_get K x) (F w (pctx_get K x) ζm) (pctx_vpath K)) tπh' dh gh tid lh ∗ G ∗ ⟨π, Φ w (pctx_get K x) ζm π⟩)).

  Lemma vplace_conv_genmWIP_WIPX {𝔅 𝔄 ℭl W} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅) (F: W → ~~𝔅 → blk_map → blk_map)
      (S: W → ~~𝔅 → blk_map → Prop) (Φ: W → ~~𝔅 → blk_map → proph_asn → Prop)
      (Q: plist (~~) ℭl → Prop) (P: ~~𝔅 → blk_map → plist (~~) ℭl → Prop) (R: Prop) (κx: lft) Pp :
    vplace_conv_genmWIP K lt lt' F S Φ Q P R κx Pp → vplace_conv_genmWIPX K lt lt' F S Φ Q P R κx Pp 0.
  Proof.
    intros [Hx Hc]. split; [done|].
    iIntros (Hok xl x ζm dh gh D tid lh tπh bkh G E HQ HP ? HE ??? Hvl _)
      "LFT PROPH UNIQ Mix Pp TIME Wf Gk G ⧖ £ ⧗ _".
    iApply (Hc Hok xl x ζm dh gh D tid lh tπh bkh G E HQ HP with "LFT PROPH UNIQ Mix Pp TIME Wf Gk G ⧖ £ ⧗");
      done.
  Qed.

  Lemma vplace_ghost_change_genmWIPX {𝔅 𝔄 ℭl ℭl' W} E L p (K: pctx 𝔅 𝔄) `{!PctxNoShr K}
      `{!PctxVRoot K} (lt lt': lty 𝔅) (T: tctx ℭl) (T': tctx ℭl') (f: plist (~~) ℭl')
      (F: W → ~~𝔅 → blk_map → blk_map)
      (S: W → ~~𝔅 → blk_map → Prop) (Φ: W → ~~𝔅 → blk_map → proph_asn → Prop)
      (Q: plist (~~) ℭl → Prop) (P: ~~𝔅 → blk_map → plist (~~) ℭl → Prop) (R: Prop) (c: nat) (κx: lft)
      (Pp: iProp Σ) (c': nat) :
    (⊢ llctx_interp L -∗ elctx_interp E -∗ □ Pp) →
    lctx_lft_alive E L (pctx_lft K) → lctx_lft_alive E L κx →
    lty_fold lt' = lty_fold lt → lty_size lt' = lty_size lt →
    lty_num_receipts lt' (pctx_vne K) (pctx_vnmm K) ≤ lty_num_receipts lt (pctx_vne K) (pctx_vnmm K) + c →
    lty_blk_ok E L K lt lt' →
    pctx_hnsl K → (∀ xl, Q xl → lty_wf_to (pctx_pos K) lt lt') →
    (∀ w y ζm t, (∀ s, t ≠ s ++ pctx_vpath K) → blk_lookup_opt (F w y ζm) t = blk_lookup_opt ζm t) →
    (∀ tid xl, tctx_interp tid T xl -∗ ⌜Q xl⌝) →
    vplace_conv_genmWIPX K lt lt' F S Φ Q P R κx Pp c' →
    (R → ∀ tid D, ⧖D -∗ tctx_interp tid T' f) →
    vplace_ghost E L p (pctx_plug K lt) T (pctx_plug K lt') T' (c + c' + 2)
      (λ post '(x -:: xl), λ mask π, P (pctx_get K x.1) x.2 xl ∧
        (Q xl → ∀ w, S w (pctx_get K x.1) x.2 → Φ w (pctx_get K x.1) x.2 π →
          post ((x.1, F w (pctx_get K x.1) x.2) -:: f) mask π)).
  Proof.
    intros HPp Alv0 Alvx Hf Hsz Hnrc Hp Hh Hto HF HQ [Hxo Hconv] HT' tid post mask x xl D v Hpv.
    have Alv := lctx_lft_alive_intersect _ _ _ _ Alv0 Alvx.
    iIntros "#LFT #LCNT #TIME #PROPH #UNIQ #E L ⧗ T TT #Obs".
    iDestruct (pkg_split (c + c') 2 with "⧗") as "[⧗c ⧗]".
    iDestruct (pkg_split c c' with "⧗c") as "[⧗c ⧗x]".
    iDestruct (HQ with "TT") as %Hq. have {}Hto := Hto xl Hq.
    iMod (proph_obs_sat with "PROPH Obs") as %[π0 [HP _]]; [solve_ndisj|].
    destruct x as [x₀ ζm]. simpl in HP.
    iDestruct (vplace_at_plug with "T") as (Hwf) "(#⧖ & ⧗p & Own)". have Hdl: 1 ≤ pctx_dlev K by apply pctx_vroot_dlev.
    have Hs : lty_hok K lt' by apply lty_hok_hole_of_wf, Hto, lty_wf_plug.
    have Hok : lty_pmok lt by apply (lty_pmok_of_wf K lt Hwf).
    have Hok' : lty_pmok lt' by apply (lty_pmok_of_wf_to K lt lt' Hwf Hto).
    iDestruct (pkg_split 1 1 with "⧗") as "[⧗1 ⧗]". rewrite Nat.mul_1_l.
    iMod (pkg_credits with "TIME ⧗1 ⧖") as "[£ _]"; [solve_ndisj|].
    iDestruct (Alv with "LCNT L E") as "#Alv".
    iDestruct (HPp with "L E") as "#Pp".
    iAssert (pat_mix (pctx_ulfts K) (lty_pat lt) (lty_pat lt'))%I as "#Mix".
    { iApply (pat_mix_of_blk_ok with "L E"); [apply pctx_no_shr_holds|done]. }
    iMod (llctx_interp_make_guarded_lft with "Alv L") as (γh)
      "(H1 & H2 & #Ghalf & #Hux & #Halfback)"; [solve_ndisj|].
    iAssert (fractional.half γh &&{↑NllftG}&&> @[pctx_lft K])%I as "#Hu".
    { iApply (guards_transitive with "Hux"). iApply llftl_intersect_incl_l. }
    iDestruct (lc_weaken (pctx_vacc_cred K D + (D + 1)) with "£") as "[£a £c]";
      [have := pctx_vacc_cred_le K D; rewrite /advance_credits; nia|].
    iMod (vroot_bacc_gen K lt with "LFT PROPH UNIQ Hu H1 £a Own")
      as (G' dh gh tπh bkh bss) "(% & G' & #G'G & -> & %Hdh & %Hagr & (%Hvf & _ & #Wf) & H & P & #UI & Cl)";
      [solve_hnsl|done|solve_ndisj|by apply lty_rfn_pmeta|solve_lshape|].
    destruct Hdh as (Hdh & Hgh & Hin).
    iDestruct (cumulative_time_receipt_mono (D + 2) with "⧗") as "⧗"; [lia|].
    iDestruct (pctx_vbptrs_hvalid with "P") as %Hhv.
    iAssert ⌜is_Some (pctx_uend K) ∨ pctx_ltail K = true → pm_valid (syn_pmeta (pctx_get K x₀))⌝%I
      as %Hhpm.
    { destruct (decide (is_Some (pctx_uend K) ∨ pctx_ltail K = true)) as [Ht|Ht].
      - iDestruct (pctx_vbptrs_hole_pm_valid K _ _ _ Ht with "P") as %?. by iPureIntro.
      - iPureIntro. by intros ?. }
    iAssert (fractional.half γh &&{↑NllftG}&&> @[pctx_ulft K lt ⊓ κx])%I as "#Hul".
    { iApply (guards_transitive with "Hux"). iApply llftl_incl_glb.
      - iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|by iApply pctx_ulft_uincl].
      - iApply llftl_intersect_incl_r. }
    iDestruct (hole_bown_topin with "H") as %Htop.
    iMod (Hconv Hs xl x₀ ζm dh gh D tid _ tπh bkh (fractional.half γh) with "LFT PROPH UNIQ Mix Pp TIME Wf Hul H2 ⧖ £c ⧗ ⧗x H")
      as "[%HR (%w & %ζl' & %q & %tπh' & %HS & #Hsm & %Hrsv & %Hhok & toks & VS)]"; [done|done|solve_ndisj|lia|lia|done|exact Hhv|exact Hhpm|].
    set ζm' := F w (pctx_get K x₀) ζm.
    iMod ("Cl" $! lt' (lty_rfn lt' (pctx_get K x₀) ζm' (pctx_vpath K)) dh gh D ζl' q
      (fractional.half γh ∗ ⟨π, Φ w (pctx_get K x₀) ζm π⟩)%I None tπh' with "[//] [//] [//] [//] [%] [%] [//] [%] [//] [%] Hsm [] ⧖ G' P toks VS")
      as "(Own & H1 & H2 & #ObΦ)".
    { by rewrite !lty_rfn_pmeta. }
    { apply lty_rok_rfn. }
    { lia. }
    { apply (hole_xokm_rxok K lt lt' (F w)); [done|by apply (lty_wfs_plug K wpos_top)|done]. }
    { by iRight. }
    iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
    iModIntro. iExists (x₀, ζm'), f. iFrame "L". iSplitR "Obs"; last first.
    { iSplitR; [by iApply HT'|]. iCombine "Obs ObΦ" as "O". iApply (proph_obs_impl with "O")=> π [[_ Hπ] HΦ].
      by apply Hπ. }
    iApply vplace_at_plug. iSplit; [iPureIntro; by apply (lty_wf_plug_to K lt lt' Hto Hf Hwf)|].
    iFrame "⧖". iSplitR "Own"; last first.
    { rewrite (pctx_vrfn_blk_irrel K x₀ ζm' ζm); [iExact "Own"|]. intros t Ht. by apply HF. }
    (* The receipts of the new place: those of the old one and [c] minted from the packages. *)
    iDestruct (cumulative_time_receipt_mono c with "⧗c") as "⧗c"; [nia|].
    iDestruct (cumulative_time_receipt_sep with "[$⧗p $⧗c]") as "⧗n".
    iApply (cumulative_time_receipt_mono with "⧗n"). rewrite !lty_vnrc_plug. lia.
  Qed.


  Lemma vplace_ghost_change_genmWIP {𝔅 𝔄 ℭl ℭl' W} E L p (K: pctx 𝔅 𝔄) `{!PctxNoShr K}
      `{!PctxVRoot K} (lt lt': lty 𝔅) (T: tctx ℭl) (T': tctx ℭl') (f: plist (~~) ℭl')
      (F: W → ~~𝔅 → blk_map → blk_map)
      (S: W → ~~𝔅 → blk_map → Prop) (Φ: W → ~~𝔅 → blk_map → proph_asn → Prop)
      (Q: plist (~~) ℭl → Prop) (P: ~~𝔅 → blk_map → plist (~~) ℭl → Prop) (R: Prop) (c: nat) (κx: lft)
      (Pp: iProp Σ) :
    (⊢ llctx_interp L -∗ elctx_interp E -∗ □ Pp) →
    lctx_lft_alive E L (pctx_lft K) → lctx_lft_alive E L κx →
    lty_fold lt' = lty_fold lt → lty_size lt' = lty_size lt →
    lty_num_receipts lt' (pctx_vne K) (pctx_vnmm K) ≤ lty_num_receipts lt (pctx_vne K) (pctx_vnmm K) + c →
    lty_blk_ok E L K lt lt' →
    pctx_hnsl K → (∀ xl, Q xl → lty_wf_to (pctx_pos K) lt lt') →
    (∀ w y ζm t, (∀ s, t ≠ s ++ pctx_vpath K) → blk_lookup_opt (F w y ζm) t = blk_lookup_opt ζm t) →
    (∀ tid xl, tctx_interp tid T xl -∗ ⌜Q xl⌝) →
    vplace_conv_genmWIP K lt lt' F S Φ Q P R κx Pp →
    (R → ∀ tid D, ⧖D -∗ tctx_interp tid T' f) →
    vplace_ghost E L p (pctx_plug K lt) T (pctx_plug K lt') T' (c + 2)
      (λ post '(x -:: xl), λ mask π, P (pctx_get K x.1) x.2 xl ∧
        (Q xl → ∀ w, S w (pctx_get K x.1) x.2 → Φ w (pctx_get K x.1) x.2 π →
          post ((x.1, F w (pctx_get K x.1) x.2) -:: f) mask π)).
  Proof.
    intros HPp Alv0 Alvx Hf Hsz Hnrc Hp Hh Hto HF HQ Hc HT'.
    rewrite (_: c + 2 = c + 0 + 2); [|lia].
    apply (vplace_ghost_change_genmWIPX E L p K lt lt' T T' f F S Φ Q P R c κx Pp 0); try done.
    by apply vplace_conv_genmWIP_WIPX.
  Qed.

  Lemma vplace_ghost_change_genmWI {𝔅 𝔄 ℭl ℭl' W} E L p (K: pctx 𝔅 𝔄) `{!PctxNoShr K}
      `{!PctxVRoot K} (lt lt': lty 𝔅) (T: tctx ℭl) (T': tctx ℭl') (f: plist (~~) ℭl')
      (F: W → ~~𝔅 → blk_map → blk_map)
      (S: W → ~~𝔅 → blk_map → Prop) (Φ: W → ~~𝔅 → blk_map → proph_asn → Prop)
      (Q: plist (~~) ℭl → Prop) (P: ~~𝔅 → blk_map → plist (~~) ℭl → Prop) (R: Prop) (c: nat) (κx: lft) :
    lctx_lft_alive E L (pctx_lft K) → lctx_lft_alive E L κx →
    lty_fold lt' = lty_fold lt → lty_size lt' = lty_size lt →
    lty_num_receipts lt' (pctx_vne K) (pctx_vnmm K) ≤ lty_num_receipts lt (pctx_vne K) (pctx_vnmm K) + c →
    lty_blk_ok E L K lt lt' →
    pctx_hnsl K → (∀ xl, Q xl → lty_wf_to (pctx_pos K) lt lt') →
    (∀ w y ζm t, (∀ s, t ≠ s ++ pctx_vpath K) → blk_lookup_opt (F w y ζm) t = blk_lookup_opt ζm t) →
    (∀ tid xl, tctx_interp tid T xl -∗ ⌜Q xl⌝) →
    vplace_conv_genmWI K lt lt' F S Φ Q P R κx →
    (R → ∀ tid D, ⧖D -∗ tctx_interp tid T' f) →
    vplace_ghost E L p (pctx_plug K lt) T (pctx_plug K lt') T' (c + 2)
      (λ post '(x -:: xl), λ mask π, P (pctx_get K x.1) x.2 xl ∧
        (Q xl → ∀ w, S w (pctx_get K x.1) x.2 → Φ w (pctx_get K x.1) x.2 π →
          post ((x.1, F w (pctx_get K x.1) x.2) -:: f) mask π)).
  Proof.
    intros Alv0 Alvx Hf Hsz Hnrc Hp Hh Hto HF HQ Hc HT'.
    apply (vplace_ghost_change_genmWIP E L p K lt lt' T T' f F S Φ Q P R c κx True%I); try done.
    - by iIntros "_ _ !>".
    - by apply vplace_conv_genmWI_WIP.
  Qed.

  Lemma vplace_ghost_change_genmW {𝔅 𝔄 ℭl ℭl' W} E L p (K: pctx 𝔅 𝔄) `{!PctxNoShr K}
      `{!PctxVRoot K} (lt lt': lty 𝔅) (T: tctx ℭl) (T': tctx ℭl') (f: plist (~~) ℭl')
      (F: W → ~~𝔅 → blk_map → blk_map)
      (S: W → ~~𝔅 → blk_map → Prop) (Φ: W → ~~𝔅 → blk_map → proph_asn → Prop)
      (Q: plist (~~) ℭl → Prop) (P: ~~𝔅 → blk_map → plist (~~) ℭl → Prop) (R: Prop) (c: nat) (κx: lft) :
    lctx_lft_alive E L (pctx_lft K) → lctx_lft_alive E L κx →
    lty_fold lt' = lty_fold lt → lty_size lt' = lty_size lt →
    lty_num_receipts lt' (pctx_vne K) (pctx_vnmm K) ≤ lty_num_receipts lt (pctx_vne K) (pctx_vnmm K) + c →
    lty_blk_ok E L K lt lt' →
    pctx_hnsl K → (∀ xl, Q xl → lty_wf_to (pctx_pos K) lt lt') →
    (∀ w y ζm t, (∀ s, t ≠ s ++ pctx_vpath K) → blk_lookup_opt (F w y ζm) t = blk_lookup_opt ζm t) →
    (∀ tid xl, tctx_interp tid T xl -∗ ⌜Q xl⌝) →
    vplace_conv_genmW K lt lt' F S Φ Q P R κx →
    (R → ∀ tid D, ⧖D -∗ tctx_interp tid T' f) →
    vplace_ghost E L p (pctx_plug K lt) T (pctx_plug K lt') T' (c + 2)
      (λ post '(x -:: xl), λ mask π, P (pctx_get K x.1) x.2 xl ∧
        (Q xl → ∀ w, S w (pctx_get K x.1) x.2 → Φ w (pctx_get K x.1) x.2 π →
          post ((x.1, F w (pctx_get K x.1) x.2) -:: f) mask π)).
  Proof.
    intros Alv0 Alvx Hf Hsz Hnrc Hp Hh Hto HF HQ Hc HT'.
    exact (vplace_ghost_change_genmWI E L p K lt lt' T T' f F S Φ Q P R c κx Alv0 Alvx Hf Hsz Hnrc Hp Hh
      Hto HF HQ (vplace_conv_genmW_WI K lt lt' F S Φ Q P R κx Hc) HT').
  Qed.

  (** The same as [vplace_conv_genmF], where the conversion also gets the relation of the
      blocked lifetimes ([pat_mix]), as in [vplace_conv_genmWI]. *)
  Definition vplace_conv_genmFI {𝔅 𝔄 ℭl} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅) (F: ~~𝔅 → blk_map → blk_map)
      (Q: plist (~~) ℭl → Prop) (P: ~~𝔅 → blk_map → plist (~~) ℭl → Prop) (R: Prop) : Prop :=
    hole_xokm K lt lt' F ∧ (lty_hok K lt' →
    ∀ xl (x: ~~𝔄) ζm dh gh D tid lh tπh bkh (G: iProp Σ) E, Q xl → P (pctx_get K x) ζm xl →
      Timeless G → lazyE ∪ ↑timeN ⊆ E → pctx_dlev K ≤ D → dh < D ∧ gh ≤ D → (pctx_vfat K → bkh = []) →
      ptr_valid_range lh (syn_vbsize (pctx_get K x)) →
    ⊢ llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ pat_mix (pctx_ulfts K) (lty_pat lt) (lty_pat lt') -∗
      time_ctx -∗ bk_wf bkh -∗
      (G &&{↑NllftG}&&> @[pctx_ulft K lt]) -∗ G -∗
      ⧖D -∗ £(D + 1) -∗ ⧗(D + 2) -∗
      hole_bown bkh false (pctx_vfat K) (pctx_hinv K false) lt (pctx_kind K (Owned 0) x) (lty_pat lt)
        (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K)) tπh dh gh tid lh ={E}=∗
      ⌜R⌝ ∗ ∃ ζl' (q: Qp) tπh',
        ⟨π, sem_pmeta (prfn_den (lty_rfn lt' (pctx_get K x) (F (pctx_get K x) ζm) (pctx_vpath K)) π) =
          sem_pmeta (prfn_den (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K)) π)⟩ ∗
        ⌜∀ ζl, prfn_rsv (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K)) ζl →
          prfn_rsv (lty_rfn lt' (pctx_get K x) (F (pctx_get K x) ζm) (pctx_vpath K)) (ζl ++ ζl')⌝ ∗
        ⌜hole_ok K (pctx_kind K (Owned 0) x) None (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K))
          (lty_rfn lt' (pctx_get K x) (F (pctx_get K x) ζm) (pctx_vpath K)) tπh tπh'⌝ ∗
        q:+[ζl'] ∗ (q:+[ζl'] ={E}=∗
          hole_bown bkh false (pctx_vfat K) (pctx_hinv K false) lt' (pctx_kind K (Owned 0) x) (lty_pat lt')
            (lty_rfn lt' (pctx_get K x) (F (pctx_get K x) ζm) (pctx_vpath K)) tπh' dh gh tid lh ∗ G)).

  Lemma vplace_conv_genmF_FI {𝔅 𝔄 ℭl} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅) (F: ~~𝔅 → blk_map → blk_map)
      (Q: plist (~~) ℭl → Prop) (P: ~~𝔅 → blk_map → plist (~~) ℭl → Prop) (R: Prop) :
    vplace_conv_genmF K lt lt' F Q P R → vplace_conv_genmFI K lt lt' F Q P R.
  Proof.
    intros [Hx Hc]. split; [done|].
    iIntros (Hok xl x ζm dh gh D tid lh tπh bkh G E HQ HP ? HE ??? Hvl) "LFT PROPH UNIQ _".
    iApply (Hc Hok xl x ζm dh gh D tid lh tπh bkh G E HQ HP with "LFT PROPH UNIQ"); done.
  Qed.

  Lemma vplace_conv_genmFI_WI {𝔅 𝔄 ℭl} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅) (F: ~~𝔅 → blk_map → blk_map)
      (Q: plist (~~) ℭl → Prop) (P: ~~𝔅 → blk_map → plist (~~) ℭl → Prop) (R: Prop) κx :
    vplace_conv_genmFI K lt lt' F Q P R →
    vplace_conv_genmWI K lt lt' (λ _: unit, F) (λ _ _ _, True) (λ _ _ _ _, True) Q P R κx.
  Proof.
    intros [Hx Hc]. split; [by intros _|].
    iIntros (Hok xl x ζm dh gh D tid lh tπh bkh G E HQ HP ? HE ??? Hvl)
      "LFT PROPH UNIQ Mix TIME Wf #Gk G ⧖ £ ⧗ H".
    iAssert (G &&{↑NllftG}&&> @[pctx_ulft K lt])%I as "#Gk'".
    { iApply (guards_transitive with "Gk"). iApply llftl_intersect_incl_l. }
    iMod (Hc Hok xl x ζm dh gh D tid lh tπh bkh G E HQ HP with "LFT PROPH UNIQ Mix TIME Wf Gk' G ⧖ £ ⧗ H")
      as "[$ (%ζl' & %q & %tπh' & Hsm & Hrsv & Hhok & toks & VS)]"; [done..|].
    iModIntro. iExists (), ζl', q, tπh'. iSplit; [done|]. iFrame. iIntros "toks".
    iMod ("VS" with "toks") as "[$ $]". iModIntro. by iApply proph_obs_true.
  Qed.

  Lemma vplace_ghost_change_genmFI {𝔅 𝔄 ℭl ℭl'} E L p (K: pctx 𝔅 𝔄) `{!PctxNoShr K}
      `{!PctxVRoot K} (lt lt': lty 𝔅) (T: tctx ℭl) (T': tctx ℭl') (f: plist (~~) ℭl')
      (F: ~~𝔅 → blk_map → blk_map)
      (Q: plist (~~) ℭl → Prop) (P: ~~𝔅 → blk_map → plist (~~) ℭl → Prop) (R: Prop) (c: nat) :
    lctx_lft_alive E L (pctx_lft K) →
    lty_fold lt' = lty_fold lt → lty_size lt' = lty_size lt →
    lty_num_receipts lt' (pctx_vne K) (pctx_vnmm K) ≤ lty_num_receipts lt (pctx_vne K) (pctx_vnmm K) + c →
    lty_blk_ok E L K lt lt' →
    pctx_hnsl K → (∀ xl, Q xl → lty_wf_to (pctx_pos K) lt lt') →
    (∀ y ζm t, (∀ s, t ≠ s ++ pctx_vpath K) → blk_lookup_opt (F y ζm) t = blk_lookup_opt ζm t) →
    (∀ tid xl, tctx_interp tid T xl -∗ ⌜Q xl⌝) →
    vplace_conv_genmFI K lt lt' F Q P R →
    (R → ∀ tid D, ⧖D -∗ tctx_interp tid T' f) →
    vplace_ghost E L p (pctx_plug K lt) T (pctx_plug K lt') T' (c + 2)
      (λ post '(x -:: xl), λ mask π, P (pctx_get K x.1) x.2 xl ∧
        (Q xl → post ((x.1, F (pctx_get K x.1) x.2) -:: f) mask π)).
  Proof.
    intros Alv Hf Hsz Hnrc Hp Hh Hto HF HQ Hc HT'.
    eapply vplace_ghost_tr; [|exact (vplace_ghost_change_genmWI E L p K lt lt' T T' f (λ _: unit, F)
      (λ _ _ _, True) (λ _ _ _ _, True) Q P R c static Alv (lctx_lft_alive_static E L) Hf Hsz Hnrc Hp Hh Hto
      (λ _, HF) HQ (vplace_conv_genmFI_WI K lt lt' F Q P R static Hc) HT')].
    intros post [[x₀ ζm] xl] mask π [HP Hpost]. split; [done|]. intros Hq w _ _. by apply Hpost.
  Qed.

  Lemma vplace_ghost_change_genmF {𝔅 𝔄 ℭl ℭl'} E L p (K: pctx 𝔅 𝔄) `{!PctxNoShr K}
      `{!PctxVRoot K} (lt lt': lty 𝔅) (T: tctx ℭl) (T': tctx ℭl') (f: plist (~~) ℭl')
      (F: ~~𝔅 → blk_map → blk_map)
      (Q: plist (~~) ℭl → Prop) (P: ~~𝔅 → blk_map → plist (~~) ℭl → Prop) (R: Prop) (c: nat) :
    lctx_lft_alive E L (pctx_lft K) →
    lty_fold lt' = lty_fold lt → lty_size lt' = lty_size lt →
    lty_num_receipts lt' (pctx_vne K) (pctx_vnmm K) ≤ lty_num_receipts lt (pctx_vne K) (pctx_vnmm K) + c →
    lty_blk_ok E L K lt lt' →
    pctx_hnsl K → (∀ xl, Q xl → lty_wf_to (pctx_pos K) lt lt') →
    (∀ y ζm t, (∀ s, t ≠ s ++ pctx_vpath K) → blk_lookup_opt (F y ζm) t = blk_lookup_opt ζm t) →
    (∀ tid xl, tctx_interp tid T xl -∗ ⌜Q xl⌝) →
    vplace_conv_genmF K lt lt' F Q P R →
    (R → ∀ tid D, ⧖D -∗ tctx_interp tid T' f) →
    vplace_ghost E L p (pctx_plug K lt) T (pctx_plug K lt') T' (c + 2)
      (λ post '(x -:: xl), λ mask π, P (pctx_get K x.1) x.2 xl ∧
        (Q xl → post ((x.1, F (pctx_get K x.1) x.2) -:: f) mask π)).
  Proof.
    intros Alv Hf Hsz Hnrc Hp Hh Hto HF HQ Hc HT'.
    exact (vplace_ghost_change_genmFI E L p K lt lt' T T' f F Q P R c Alv Hf Hsz Hnrc Hp Hh Hto HF HQ
      (vplace_conv_genmF_FI K lt lt' F Q P R Hc) HT').
  Qed.

  (** As [type_change_vplace_instr], with a context [T] consumed and a context [T']
      produced. *)
  Lemma vplace_ghost_change_genm {𝔅 𝔄 ℭl ℭl'} E L p (K: pctx 𝔅 𝔄) `{!PctxNoShr K}
      `{!PctxVRoot K} (lt lt': lty 𝔅) (T: tctx ℭl) (T': tctx ℭl') (f: plist (~~) ℭl')
      (Q: plist (~~) ℭl → Prop) (P: ~~𝔅 → blk_map → plist (~~) ℭl → Prop) (R: Prop) (c: nat) :
    lctx_lft_alive E L (pctx_lft K) →
    lty_fold lt' = lty_fold lt → lty_size lt' = lty_size lt →
    lty_num_receipts lt' (pctx_vne K) (pctx_vnmm K) ≤ lty_num_receipts lt (pctx_vne K) (pctx_vnmm K) + c →
    lty_blk_ok E L K lt lt' →
    pctx_hnsl K → (∀ xl, Q xl → lty_wf_to (pctx_pos K) lt lt') →
    (∀ tid xl, tctx_interp tid T xl -∗ ⌜Q xl⌝) →
    vplace_conv_genm K lt lt' Q P R →
    (R → ∀ tid D, ⧖D -∗ tctx_interp tid T' f) →
    vplace_ghost E L p (pctx_plug K lt) T (pctx_plug K lt') T' (c + 2)
      (λ post '(x -:: xl), λ mask π, P (pctx_get K x.1) x.2 xl ∧ (Q xl → post (x -:: f) mask π)).
  Proof.
    intros Alv Hf Hsz Hnrc Hp Hh Hto HQ Hc HT'.
    eapply vplace_ghost_tr; [|exact (vplace_ghost_change_genmF E L p K lt lt' T T' f (λ _ ζm, ζm) Q P R c
      Alv Hf Hsz Hnrc Hp Hh Hto (λ _ _ _ _, eq_refl) HQ Hc HT')].
    intros post [[x₀ ζm] xl] mask π [HP Hpost]. split; [done|]. intros Hq. by apply Hpost.
  Qed.

  Lemma vplace_ghost_change_gen {𝔅 𝔄 ℭl ℭl'} E L p (K: pctx 𝔅 𝔄) `{!PctxNoShr K}
      `{!PctxVRoot K} (lt lt': lty 𝔅) (T: tctx ℭl) (T': tctx ℭl') (f: plist (~~) ℭl')
      (Q: plist (~~) ℭl → Prop) (P: ~~𝔅 → plist (~~) ℭl → Prop) (R: Prop) :
    lctx_lft_alive E L (pctx_lft K) →
    lty_fold lt' = lty_fold lt → lty_size lt' = lty_size lt → (∀ e mm, lty_num_receipts lt' e mm ≤ lty_num_receipts lt e mm) →
    lty_blk_ok E L K lt lt' →
    pctx_hnsl K → (∀ xl, Q xl → lty_wf_to (pctx_pos K) lt lt') →
    (∀ tid xl, tctx_interp tid T xl -∗ ⌜Q xl⌝) →
    vplace_conv_gen K lt lt' Q P R →
    (R → ∀ tid D, ⧖D -∗ tctx_interp tid T' f) →
    vplace_ghost E L p (pctx_plug K lt) T (pctx_plug K lt') T' 2
      (λ post '(x -:: xl), λ mask π, P (pctx_get K x.1) xl ∧ (Q xl → post (x -:: f) mask π)).
  Proof.
    intros Alv Hf Hsz Hnrc. apply (vplace_ghost_change_genm E L p K lt lt' T T' f Q (λ y _ xl, P y xl) R 0);
      [done|done|done|rewrite Nat.add_0_r; apply Hnrc].
  Qed.

  Lemma type_change_vplace_gen_instr {𝔅 𝔄 ℭl ℭl'} E L I p (K: pctx 𝔅 𝔄) `{!PctxNoShr K}
      `{!PctxVRoot K} (lt lt': lty 𝔅) (T: tctx ℭl) (T': tctx ℭl') (f: plist (~~) ℭl')
      (Q: plist (~~) ℭl → Prop) (P: ~~𝔅 → plist (~~) ℭl → Prop) (R: Prop) :
    lctx_lft_alive E L (pctx_lft K) →
    lty_fold lt' = lty_fold lt → lty_size lt' = lty_size lt → (∀ e mm, lty_num_receipts lt' e mm ≤ lty_num_receipts lt e mm) →
    lty_blk_ok E L K lt lt' →
    pctx_hnsl K → lty_wf_to (pctx_pos K) lt lt' →
    (∀ tid xl, tctx_interp tid T xl -∗ ⌜Q xl⌝) →
    vplace_conv_gen K lt lt' Q P R →
    (R → ∀ tid D, ⧖D -∗ tctx_interp tid T' f) →
    typed_instr E L I (p ◁ₗ pctx_plug K lt +:: T) (Seq Skip Skip)
      (const (p ◁ₗ pctx_plug K lt' +:: T'))
      (λ post '(x -:: xl), λ mask π, P (pctx_get K x.1) xl ∧ (Q xl → post (x -:: f) mask π)).
  Proof.
    intros Alv Hf Hsz Hnrc Hp Hh Hto HQ Hc HT'. apply typed_instr_of_ghost2.
    exact (vplace_ghost_change_gen E L p K lt lt' T T' f Q P R Alv Hf Hsz Hnrc Hp Hh (λ _ _, Hto) HQ Hc HT').
  Qed.

  (** ** Rule 1: an array is the slice place of its elements (in any mode) *)

  Local Lemma big_sepL2_leaf_trees {A} (Φ: nat → A → list fbyte → iProp Σ) (xs: list A)
      (tπs: list (proph btree)) :
    ([∗ list] j ↦ x; tπ ∈ xs; tπs, ∃ fb, ⌜tπ = λ _, bt_leaf fb⌝ ∗ Φ j x fb) ⊢
    ∃ fbss, ⌜tπs = (λ fb, λ _: proph_asn, bt_leaf fb) <$> fbss⌝ ∗
      [∗ list] j ↦ x; fb ∈ xs; fbss, Φ j x fb.
  Proof.
    revert Φ tπs. induction xs as [|x xs IH]; intros Φ [|tπ tπs]; simpl;
      try (by iIntros "[]"); [iIntros "_"; iExists []; by iSplit|].
    iIntros "[(%fb & -> & H) T]". iDestruct (IH (λ j, Φ (S j)) with "T") as (fbss ->) "T".
    iExists (fb :: fbss). by iFrame.
  Qed.

  (** The fancy bytes of a concatenation of chunks of [sz] bytes, chunk by chunk. *)
  Local Lemma bkfbytes_concat bk l sz (fbss: list (list fbyte)) :
    Forall (λ fb, length fb = sz) fbss →
    bkfbytes bk l (concat fbss) ⊣⊢ [∗ list] j ↦ fb ∈ fbss, bkfbytes bk (l +ₗ (j * sz)%nat) fb.
  Proof.
    revert l. induction fbss as [|fb fbss IH]=> l Hf; [done|].
    apply Forall_cons in Hf as [Hl Hf]. rewrite /= bkfbytes_app IH // shift_thin_ptr_0 Hl.
    f_equiv. apply big_sepL_proper=> j fb' _. rewrite shift_thin_ptr_assoc_nat. by do 2 f_equiv.
  Qed.

  (** The frozen bytes of an array at [bk]: those of its elements (the padding of an array
      is empty, it only holds the alignment). *)
  Lemma bkfrz_array_elems {𝔄} bk n `{!ArrayLen n} (ty: type 𝔄) (y: ~~(arrayₛ n 𝔄)) l fbs :
    bkfrz bk (array_ty n ty) l y fbs ⊣⊢
      ∃ fbss, ⌜fbs = concat fbss⌝ ∗
        ([∗ list] j ↦ x; fb ∈ array_to_list y; fbss,
          bkfrz bk ty (l +ₗ (j * syn_bsize 𝔄)%nat) x fb) ∗
        struct_pad (array_lay n 𝔄) (replicate n 𝔄) l.
  Proof.
    have Hlens : ∀ fbss: list (list fbyte), ([∗ list] j ↦ x; fb ∈ array_to_list y; fbss,
        bytes_frz_g ty (l +ₗ (j * syn_bsize 𝔄)%nat) x fb) -∗
      ⌜Forall (λ fb, length fb = syn_bsize 𝔄) fbss⌝.
    { iIntros (fbss) "Bs". iDestruct (big_sepL2_length with "Bs") as %Hl.
      rewrite Forall_lookup. iIntros (j fb Hj).
      destruct (lookup_lt_is_Some_2 (array_to_list y) j) as [x Hx].
      { rewrite Hl. by eapply lookup_lt_Some. }
      iDestruct (big_sepL2_lookup with "Bs") as "B"; [done|done|].
      iApply (bytes_frz_g_length with "B"). }
    setoid_rewrite bkfrz_g. iSplit.
    - iIntros "[B G]". iDestruct (bytes_frz_g_aligned with "G") as %Hal.
      iDestruct (bytes_frz_g_array_split with "G") as (fbss ->) "G".
      iDestruct (Hlens with "G") as %Hf. iDestruct (big_sepL2_length with "G") as %Hl.
      iExists fbss. iSplit; [done|]. iSplitL.
      + rewrite bkfbytes_concat //. iApply big_sepL2_sep. iFrame "G".
        iApply big_sepL2_const_sepL_r. by iFrame.
      + iApply struct_pad_array. by rewrite ty_align_eq syn_align_array in Hal.
    - iIntros "(%fbss & -> & Bs & Pad)". iDestruct "Pad" as "[_ %Hal]".
      iDestruct (big_sepL2_sep with "Bs") as "[B G]". iDestruct (Hlens with "G") as %Hf.
      iDestruct (big_sepL2_const_sepL_r with "B") as "[_ B]". rewrite bkfbytes_concat //.
      iFrame "B". by iApply (bytes_frz_g_array_elems with "G").
  Qed.

  (** The same in [Owned m] mode at [bk], with the ghost ownership of the leaves under [m]
      laters. *)
  Lemma ofty_array_frz_bown {iv: bool} {o bk} m {𝔄} n `{!ArrayLen n} (ty: type 𝔄) y fbs d g tid l :
    bkfrz bk (array_ty n ty) l y fbs ∗ ▷^m ty_gho_own (array_ty n ty) y d g tid ⊢
    ltype_obownb bk o false false iv (AsSliceLty n ty (SliceLty (OfTy ty))) m
      (lty_pat (AsSliceLty n ty (SliceLty (OfTy ty)))) (prfn_fields_in (array_lay n 𝔄) y)
      (λ _, bt_leaf fbs) d g tid l.
  Proof.
    rewrite bkfrz_array_elems array_ty_own_slice. iIntros "[(%fbss & -> & B & Pad) Gho]".
    iAssert ([∗ list] x ∈ array_to_list y, ▷^m ty.(ty_gho_own) x d g tid)%I with "[Gho]" as "Gho".
    { rewrite -big_sepL_laterN. iExact "Gho". }
    rewrite /= /prfn_fields_in parray_to_list_pmap -array_to_list_parray. iFrame "Pad".
    iExists ((λ fb, λ _: proph_asn, bt_leaf fb) <$> fbss). iSplit.
    { iPureIntro. intros π.
      by rewrite /elems_tree -list_fmap_compose (list_fmap_ext _ bt_leaf) // bt_concat_leaves. }
    rewrite /elems_bnode big_sepL2_fmap_l big_sepL2_fmap_r.
    iDestruct (big_sepL2_sep_sepL_l with "[$Gho $B]") as "B".
    iApply (big_sepL2_mono with "B"). iIntros (j x fb _ _) "[G B]".
    iExists (λ _, fb). iSplit; [done|]. iExists x, fb. by iFrame.
  Qed.

  Lemma asslice_bown_ofty_array_frz {iv: bool} {o bk} m {𝔄} n `{!ArrayLen n} (ty: type 𝔄) y tπ d g tid l :
    ltype_obownb bk o false false iv (AsSliceLty n ty (SliceLty (OfTy ty))) m
      (lty_pat (AsSliceLty n ty (SliceLty (OfTy ty)))) (prfn_fields_in (array_lay n 𝔄) y) tπ d g tid l ⊢
    ∃ fbs, ⌜∀ π, tπ π = bt_leaf fbs⌝ ∗ bkfrz bk (array_ty n ty) l y fbs ∗
      ▷^m ty_gho_own (array_ty n ty) y d g tid.
  Proof.
    rewrite /= /prfn_fields_in parray_to_list_pmap -array_to_list_parray.
    iIntros "[(%tπs & %Htπ & E) Pad]". rewrite /elems_bnode big_sepL2_fmap_l.
    iAssert ([∗ list] j ↦ x; tπ' ∈ array_to_list y; tπs, ∃ fb, ⌜tπ' = λ _, bt_leaf fb⌝ ∗
      (▷^m ty_gho_own ty x d g tid ∗ bkfrz bk ty (l +ₗ (j * syn_bsize 𝔄)%nat) x fb))%I
      with "[E]" as "E".
    { iApply (big_sepL2_mono with "E").
      iIntros (j x tπ' _ _) "(%bπl & %Ht & %x' & %fb & -> & %Hb & B & G)".
      iExists fb. iFrame. iPureIntro. fun_ext=> π. by rewrite Ht Hb. }
    iDestruct (big_sepL2_leaf_trees with "E") as (fbss ->) "E".
    iExists (concat fbss). iSplit.
    { iPureIntro. intros π.
      by rewrite Htπ /elems_tree -list_fmap_compose (list_fmap_ext _ bt_leaf) // bt_concat_leaves. }
    rewrite bkfrz_array_elems array_ty_own_slice.
    iDestruct (big_sepL2_sep with "E") as "[G B]".
    iSplitL "B Pad"; [iExists fbss; by iFrame|].
    iDestruct (big_sepL2_const_sepL_l with "G") as "[_ G]".
    rewrite -big_sepL_laterN. iExact "G".
  Qed.

  Lemma vplace_conv_asslice_unfold {𝔄 𝔅} n `{!ArrayLen n} (K: pctx (arrayₛ n 𝔄) 𝔅) κx (ty: type 𝔄) :
    vplace_conv K κx (OfTy (array_ty n ty)) (AsSliceLty n ty (SliceLty (OfTy ty))) (=).
  Proof.
    destruct (pctx_uend K) as [κ|] eqn:Hu.
    - apply vplace_conv_of_uniq; [by eexists|].
      apply vplace_uconv_sized. iIntros (x ζm dh gh D tid lh G E ? HE ???) "#LFT #PROPH #UNIQ _ #Gk G _ _ _ H".
      iModIntro. iExists (pctx_get K x), [], 1%Qp. iSplit; [done|]. iSplit.
      { iPureIntro. intros ??. rewrite lty_rfn_asslice_slice. apply prfn_rsv_fields_in. }
      iSplitR; [done|]. iIntros "_".
      rewrite (pctx_kind_uniq K κ) //.
      iApply (cpd_unfold_uniq (AsSliceLty n ty (SliceLty (OfTy ty))) with "LFT PROPH UNIQ [] G H");
        [done|done|done|by eexists| | | |done|done| | |].
      + rewrite lty_rfn_asslice_slice. apply prfn_rsv_fields_in.
      + intros. rewrite lty_rfn_asslice_slice. apply prfn_bpins_t_fields_in.
      + intros π. by rewrite lty_rfn_asslice_slice prfn_den_fields_in.
      + iIntros (d g fbs) "[Gho B] !>". rewrite lty_rfn_asslice_slice vbytes_frz_sized.
        rewrite (ltype_bown_nonleaf false (AsSliceLty n ty (SliceLty (OfTy ty)))) //.
        iExists _. iSplit; [iPureIntro; apply bt_agree_refl|].
        iApply (ofty_array_frz_bown 0). by iFrame.
      + trans lazyE; [|set_solver]. rewrite /lazyE. solve_ndisj.
      + iApply (guards_transitive with "Gk"). iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|].
        by iApply pctx_ulft_uend.
    - apply vplace_conv_sized; [hole_xok_solve|].
      iIntros (x ζm dh gh D tid lh tπh bkh G E ? HE ???) "_ _ _ _ _ _ G _ _ _ H".
      rewrite (pctx_kind_owned K) //. cbn [hole_bown].
      iDestruct "H" as (bπ Ht y fbs -> Hb) "[B Gh]".
      iModIntro. iExists (pctx_get K x), [], 1%Qp, (λ _, bt_leaf fbs). iSplit; [done|].
      iSplit; [iPureIntro; intros ??; rewrite lty_rfn_asslice_slice; apply prfn_rsv_fields_in|].
      iSplit.
      { iPureIntro. apply hole_keep_ok, hole_keep_bytes; [intros π; by rewrite Ht Hb| |apply hole_rpin_leaf].
        intros n' π. by rewrite lty_rfn_asslice_slice prfn_bmask_fields_in prfn_bmask_inl. }
      iSplitR; [done|]. iIntros "_ !>". iFrame "G". rewrite lty_rfn_asslice_slice.
      iApply ofty_array_frz_bown. iFrame.
  Qed.

  Lemma vplace_conv_asslice_fold {𝔄 𝔅} n `{!ArrayLen n} (K: pctx (arrayₛ n 𝔄) 𝔅) κx (ty: type 𝔄) :
    vplace_conv K κx (AsSliceLty n ty (SliceLty (OfTy ty))) (OfTy (array_ty n ty)) (=).
  Proof.
    destruct (pctx_uend K) as [κ|] eqn:Hu.
    - apply vplace_conv_of_uniq; [by eexists|].
      apply vplace_uconv_sized. iIntros (x ζm dh gh D tid lh G E ? HE ???) "#LFT #PROPH #UNIQ _ #Gk G _ £ _ H".
      iDestruct (lc_weaken 1 with "£") as "£"; [lia|].
      iModIntro. iExists (pctx_get K x), [], 1%Qp. iSplit; [done|]. iSplit.
      { iPureIntro. intros ??. apply prfn_rsv_in. }
      iSplitR; [done|]. iIntros "_".
      rewrite (pctx_kind_uniq K κ) //.
      iEval (rewrite lty_rfn_asslice_slice) in "H".
      iApply (cpd_fold_uniq (AsSliceLty n ty (SliceLty (OfTy ty))) with "LFT PROPH UNIQ [] [] G £ H");
        [done|done| |trans lazyE; [|set_solver]; done| |].
      + iIntros (x₀ bπ d g _) "H !>". setoid_rewrite vbytes_frz_sized.
        iEval (rewrite (ltype_bown_nonleaf false (AsSliceLty n ty (SliceLty (OfTy ty)))) //) in "H".
        iDestruct (asslice_bown_ofty_array_frz 0 with "H") as (fbs _) "[B G]". iExists fbs. iFrame.
      + iApply (guards_transitive with "Gk"). iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|].
        by iApply pctx_ulft_uend.
      + iApply (guards_transitive with "Gk"). by iApply pctx_ulft_uend_fold_l.
    - apply vplace_conv_sized; [hole_xok_solve|].
      iIntros (x ζm dh gh D tid lh tπh bkh G E ? HE ???) "_ _ _ _ _ _ G _ _ _ H".
      rewrite (pctx_kind_owned K) //. cbn [hole_bown]. rewrite lty_rfn_asslice_slice.
      iDestruct (asslice_bown_ofty_array_frz with "H") as (fbs Ht) "[B Gh]".
      iModIntro. iExists (pctx_get K x), [], 1%Qp, (λ _, bt_leaf fbs). iSplit; [done|].
      iSplit; [iPureIntro; intros ??; apply prfn_rsv_in|]. iSplit.
      { iPureIntro. apply hole_keep_ok, hole_keep_bytes; [intros π; by rewrite Ht| |apply hole_rpin_leaf].
        intros n' π. by rewrite prfn_bmask_fields_in prfn_bmask_inl. }
      iSplitR; [done|]. iIntros "_ !>". iFrame "G".
      iExists (λ _, fbs). iSplit; [done|]. iExists (pctx_get K x), fbs. by iFrame.
  Qed.

  Lemma lty_num_receipts_asslice_slice {𝔄} n `{!ArrayLen n} (ty: type 𝔄) :
    lty_num_receipts (AsSliceLty n ty (SliceLty (OfTy ty))) = lty_num_receipts (OfTy (array_ty n ty)).
  Proof. fun_ext=> e. by fun_ext=> mm. Qed.

  Lemma ghost_unfold_vplace_asslice {𝔄 𝔅} `{!Sized 𝔄} E L p n `{!ArrayLen n} (K: pctx (arrayₛ n 𝔄) 𝔅)
      `{!PctxNoShr K} `{!PctxVRoot K} (ty: type 𝔄) :
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K (OfTy (array_ty n ty))) +[] (pctx_plug K (AsSliceLty n ty (SliceLty (OfTy ty)))) +[] 2
      (λ post '-[x], post -[x]).
  Proof.
    intros Alv. eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change _ _ _ K static _ _ (=)); [by apply lctx_lft_alive_static_r|done|done|
        apply lty_num_receipts_le_of_eq, lty_num_receipts_asslice_slice|done|by apply pctx_hnsl_nslice|
        apply lty_wf_to_all=> s Hs; exact (lty_wfg_ofty_asslice s n ty _ Hs)|by intros ?? ->|
        apply vplace_conv_asslice_unfold]].
    intros post [[x₀ ζm] []] mask π Hπ [x₀' ζm'] Hζ Hin (y' & <- & Hx).
    simpl in *. subst. by rewrite pctx_set_get.
  Qed.

  Lemma ghost_fold_vplace_asslice {𝔄 𝔅} E L p n `{!ArrayLen n} (K: pctx (arrayₛ n 𝔄) 𝔅)
      `{!PctxNoShr K} `{!PctxVRoot K} (ty: type 𝔄) :
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K (AsSliceLty n ty (SliceLty (OfTy ty)))) +[] (pctx_plug K (OfTy (array_ty n ty))) +[] 2
      (λ post '-[x], post -[x]).
  Proof.
    intros Alv. eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change _ _ _ K static _ _ (=)); [by apply lctx_lft_alive_static_r|done|done|
        by rewrite lty_num_receipts_asslice_slice|done|by apply pctx_hnsl_nslice|
        apply lty_wf_to_all=> s; apply lty_wfg_asslice_ofty|by intros ?? ->|
        apply vplace_conv_asslice_fold]].
    intros post [[x₀ ζm] []] mask π Hπ [x₀' ζm'] Hζ Hin (y' & <- & Hx).
    simpl in *. subst. by rewrite pctx_set_get.
  Qed.

End uniq_slice.
