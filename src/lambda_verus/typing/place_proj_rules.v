(** * Deep projections: the rules ([design_docs/deep-projection-rules.md])

The place rules at the place reached by a projection sequence, derived from the unfolding
along it as ghost changes ([ghost_proj_unfold], [ghost_proj_fold] of [place_proj.v], paid by
leading [Skip]s) and the generic place rules. *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export place_proj place_res_view place_res_rslv place_resolve place_fat.
From lrust.typing Require Import type_context programs lft_contexts uniq_util uniq_bor own shr_bor
  value_ctx int bytes_comb bown_frepr.
From lrust.lifetime Require Import lifetime_full.
Set Default Proof Using "Type".

Implicit Type (𝔄 𝔅 ℭ: syn_type) (𝔄l 𝔅l: syn_typel).

(** ** The rules *)

Section proj_rules.
  Context `{!typeG Σ}.

  Lemma typed_instr_frame_l {𝔄l 𝔅l ℭl} E L I (T: tctx 𝔄l) (T': val → tctx 𝔅l) (Tf: tctx ℭl)
      e tr :
    typed_instr E L I T e T' tr →
    typed_instr E L I (Tf h++ T) e (λ v, Tf h++ T' v) (trans_lower tr).
  Proof.
    iIntros (H tid post mask iκs xl) "#LFT #LCNT #TIME #PROPH #UNIQ #E L I T Obs".
    move: (papp_ex xl)=> [cl [al ->]]. iDestruct "T" as "[Tf T]".
    iApply (wp_wand with "[L I T Obs]").
    { iApply (H with "LFT LCNT TIME PROPH UNIQ E L I T").
      iApply proph_obs_eq; [|done]=> ?. by rewrite /trans_lower papp_sepl papp_sepr. }
    iIntros (v) "(%bl & L & I & T & Obs)". iExists (cl -++ bl). iFrame "L I T Tf Obs".
  Qed.

  (** The contexts of a projection have no union step. *)
  Lemma proj_ctx_uexcl pjs {𝔄} (ty: type 𝔄) {𝔅} (K: pctx 𝔅 𝔄) tyh g s o :
    proj_ctx pjs ty K tyh g s o → PctxUExcl K.
  Proof. induction 1; rewrite /PctxUExcl /= //. Qed.

  Lemma proj_unf_uexcl {𝔄 ℭ 𝔅} E L (K: pctx ℭ 𝔄) pjs T (K': pctx 𝔅 ℭ) ty g s o k :
    proj_unf E L K pjs T K' ty g s o k → PctxUExcl K'.
  Proof.
    induction 1; try (apply pctx_uexcl_app_intro; [exact I|done]); rewrite /PctxUExcl /= //;
      by eapply proj_ctx_uexcl.
  Qed.

  Lemma lty_sbl_ofty_fields {𝔄l} (tyl: typel 𝔄l) κ :
    foldr meet κ (hcmap (λ _ lt, lty_sbl lt) (hmap (λ _ ty, OfTy ty) tyl)) = κ.
  Proof. induction tyl as [|?? ty tyl IH]; [done|]. by rewrite /= IH left_id_L. Qed.

  Lemma lty_no_opened_ofty_fields {𝔄l} (tyl: typel 𝔄l) b :
    foldr andb b (hcmap (λ _ lt, lty_no_opened lt) (hmap (λ _ ty, OfTy ty) tyl)) = b.
  Proof. induction tyl as [|?? ty tyl IH]; [done|]. by rewrite /= IH. Qed.

  (** The siblings made by [proj_unf] are folded leaves, slice places and views: the place
      [pctx_plug K' X] has no shared-blocked leaf and no opened node if [X] has none. *)
  Lemma proj_unf_sbl_no_opened {𝔄 ℭ 𝔅} E L (K: pctx ℭ 𝔄) pjs T (K': pctx 𝔅 ℭ) ty g s o k X :
    proj_unf E L K pjs T K' ty g s o k → lty_sbl X = static → lty_no_opened X = true →
    lty_sbl (pctx_plug K' X) = static ∧ lty_no_opened (pctx_plug K' X) = true.
  Proof.
    intros Hu HX HX'. induction Hu; rewrite ?pctx_plug_app; cbn [pctx_plug];
      try (destruct (IHHu X HX HX') as [IH1 IH2]); cbn [lty_sbl lty_no_opened];
      rewrite ?hcmap_app ?lft_intersect_list_app ?foldr_app;
      cbn [hcmap lft_intersect_list foldr lty_sbl lty_no_opened];
      rewrite ?lty_sbl_ofty_fields ?lty_no_opened_ofty_fields ?IH1 ?IH2 ?left_id_L ?right_id_L
        ?andb_true_r; try done.
    all: rewrite ?hcmap_app ?foldr_app; cbn [hcmap foldr lty_sbl lty_no_opened];
      rewrite ?lty_sbl_ofty_fields ?lty_no_opened_ofty_fields ?left_id_L ?right_id_L //.
  Qed.

  (** A type outliving a live lifetime is alive. *)
  Lemma lctx_lft_alive_outlives E L {𝔄} (ty: type 𝔄) α :
    elctx_sat E L (ty_outlives_E ty α) → lctx_lft_alive E L α → lctx_lft_alive E L (ty_lft ty).
  Proof.
    intros Hout Alv. eapply lctx_lft_alive_incl; [exact Alv|].
    iIntros "L". iDestruct (Hout with "L") as "#H". iIntros "!> E".
    rewrite -elctx_interp_ty_outlives_E. by iApply "H".
  Qed.

  Lemma pctx_ulfts_app {ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) (K2: pctx ℭ 𝔅) :
    pctx_ulfts (pctx_app K1 K2) = pctx_ulfts K1 ++ pctx_ulfts K2.
  Proof. induction K1; simpl; by rewrite ?IHK1. Qed.

  (** The first step of [proj_unf] below a unique borrow holds the liveness of [pctx_ulft K]
      at the folded type; without a step, [T] is the type of the hole. *)
  Lemma proj_unf_ulft_start {𝔄 ℭ 𝔅} E L (K: pctx ℭ 𝔄) pjs T (K': pctx 𝔅 ℭ) ty g s o k :
    proj_unf E L K pjs T K' ty g s o k → pctx_ulfts K ≠ [] → lctx_lft_alive E L (ty_lft ty) →
    (lctx_lft_alive E L (ty_lft T) → lctx_lft_alive E L (pctx_lft K)) →
    lctx_lft_alive E L (pctx_lft K).
  Proof.
    destruct 1; intros Hne Alv Hs; try by apply Hs.
    all: try done; try by eapply lctx_lft_alive_l.
    all: by rewrite /= pctx_ulfts_owned in Hne.
  Qed.

  (** Below a unique borrow, the lifetimes to access the hole reached by [proj_unf] are
      alive if those of the start and the type of the hole are. *)
  Lemma proj_unf_ulft_alive {𝔄 ℭ 𝔅} E L (K: pctx ℭ 𝔄) pjs T (K': pctx 𝔅 ℭ) ty g s o k :
    proj_unf E L K pjs T K' ty g s o k → pctx_ulfts K ≠ [] → pctx_no_shr K' →
    lctx_lft_alive E L (ty_lft ty) → lctx_lft_alive E L (pctx_lft K) →
    lctx_lft_alive E L (pctx_lft (pctx_app K K')).
  Proof.
    induction 1; intros Hne HNS Alv AlvK.
    all: try by (simpl in HNS).
    all: try by rewrite /= pctx_ulfts_owned in Hne.
    { by rewrite pctx_app_hole_r. }
    all: match goal with
      | IH: _ → _ → _ → _ → lctx_lft_alive _ _ (pctx_lft (pctx_app ?K1 _)),
        Hu: proj_unf _ _ ?K1 _ _ _ _ _ _ _ _ |- _ =>
          have Hs := proj_unf_ulft_start _ _ _ _ _ _ _ _ _ _ _ Hu;
          move: IH; rewrite pctx_app_assoc; cbn [pctx_app]; intros IH; apply IH; clear IH
      end.
    all: try (rewrite pctx_ulfts_app; by intros [? _]%app_eq_nil).
    all: try (by cbn [pctx_app pctx_no_shr] in HNS).
    all: try done.
    all: apply Hs; [rewrite pctx_ulfts_app; by intros [? _]%app_eq_nil|done|intros Alvt].
    all: apply lctx_lft_alive_pctx_lft_app; [apply pctx_no_shr_holds|exact AlvK|].
    all: unfold pctx_lft; cbn [pctx_lft' pctx_fopen];
      repeat apply lctx_lft_alive_intersect; try apply lctx_lft_alive_static; try done.
    by eapply lctx_lft_alive_r.
  Qed.

  (** The liveness premise of the borrow at the hole reached by [proj_unf] below a unique
      borrow at [α]: from [α] alive and the type of the hole outliving [α]. *)
  Lemma proj_unf_borrow_alive {𝔄 𝔅} E L α pjs (T: type 𝔄) (K': pctx 𝔅 𝔄) (ty: type 𝔅)
      g s o k :
    proj_unf E L (PUniq α PHole) pjs T K' ty g s o k → PctxNoShr (PUniq α K') →
    elctx_sat E L (ty_outlives_E ty α) → lctx_lft_alive E L α →
    lctx_lft_alive E L (pctx_lft (PUniq α K') ⊓ pctx_balv (PUniq α K') α).
  Proof.
    intros Hu HNS Hout Alvα. have Alv := lctx_lft_alive_outlives E L ty α Hout Alvα.
    apply lctx_lft_alive_intersect;
      [|rewrite /pctx_balv; case_match; [done|apply lctx_lft_alive_static]].
    apply (proj_unf_ulft_alive _ _ _ _ _ _ _ _ _ _ _ Hu); [done|exact HNS|done|].
    apply (proj_unf_ulft_start _ _ _ _ _ _ _ _ _ _ _ Hu); [done|done|]. intros AlvT.
    unfold pctx_lft; cbn [pctx_lft' pctx_fopen].
    repeat apply lctx_lft_alive_intersect; [apply lctx_lft_alive_static|done].
  Qed.

  (** *** Read (a copy) *)

  (** The unfoldable case of [type_read_proj_instr] ([prd_unf]): copying the value of the
      place reached by [pjs] from the leaf [OfTy T] at the hole of [K], as one read at the
      address of the place of the projection ([proj_place K K' p]), after [k + S k] steps that
      pay for the ghost changes: unfold along [pjs] ([ghost_proj_unfold]), the read at the hole
      of [pctx_app K K'] ([wp_read_place]), fold back ([ghost_proj_fold]). The place type does
      not change; its value changes only in the metadata of the unfolded unique borrows
      ([pctx_meq], [x1 = x.1] without them). The index elements are given back. *)
  Lemma read_proj_unf_instr {𝔄 ℭ 𝔅} E L I p (K: pctx ℭ 𝔄) `{!PctxVRoot K} pjs
      (T: type ℭ) (K': pctx 𝔅 ℭ) (ty: type 𝔅) g s o k n e :
    proj_unf E L K pjs T K' ty g s o k →
    Copy ty → lctx_lft_alive E L (ty_lft ty) →
    lctx_lft_alive E L (pctx_lft (pctx_app K K')) →
    skips n (!ᶜ{ty_mty ty} (pe_addr (proj_place K K' p)))%E = e → k + S k ≤ n →
    typed_instr E L I (p ◁ₗ pctx_plug K (OfTy T) +:: idx_tctx (proj_paths pjs)) e
      (λ v, v ◁ᵥ ty +:: p ◁ₗ pctx_plug K (OfTy T) +:: idx_tctx (proj_paths pjs))
      (λ post '(x -:: zs), λ mask π, o (idx_vals zs) (pctx_get K x.1) ∧
        ∀ x1, pctx_meq K' K x.1 x1 →
          post (g (idx_vals zs) (pctx_get K x.1) -:: (x1, x.2) -:: zs) mask π).
  Proof.
    intros Hu HCp Alvt Alv <- Hn. apply typed_instr_vplace_closed=> ? Hwf0 Hpc.
    have HcK : pctx_pclosed (pctx_app K K').
    { apply pctx_pclosed_app. split; [exact (pctx_pclosed_of_wf _ _ Hwf0)|].
      eapply proj_unf_pclosed; [exact Hu|exact Hpc]. }
    have HcK' : pctx_pclosed K' := proj2 (proj1 (pctx_pclosed_app K K') HcK). rewrite pe_addr_proj_place.
    have ?: Closed [] (pctx_vexpr (pctx_app K K') p) by apply pctx_vexpr_closed.
    pose proof (ghost_proj_unfold E L p K pjs T K' ty g s o k Hu ltac:(apply _)) as HU.
    pose proof (ghost_proj_fold E L p K pjs T K' ty g s o k Hu ltac:(apply _)) as HF.
    have Alv' := lctx_lft_alive_intersect E L _ _ Alv (lctx_lft_alive_static E L).
    iIntros (tid post mask iκs [x zs]) "#LFT #LCNT #TIME #PROPH #UNIQ #E L I [P T] Obs".
    iDestruct (idx_tctx_ok with "T") as %[Hok Hnn].
    iDestruct (tctx_elt_vplace_at with "P") as (v D Hp) "P".
    iDestruct "P" as "(% & #⧖ & P)".
    iApply (wp_skips_pkg with "TIME ⧖"); [solve_ndisj|]. iIntros "⧗".
    iDestruct (pkg_mono _ (k + (1 + k)) _ D with "⧗") as "⧗"; [nia|].
    iDestruct (pkg_split k (1 + k) with "⧗") as "[⧗u ⧗]".
    iDestruct (pkg_split 1 k with "⧗") as "[⧗r ⧗f]". rewrite Nat.mul_1_l.
    iApply fupd_wp.
    iMod (HU _ (λ (xl1: plist (~~) [vplaceₛ 𝔄]) mask π, ∀ x2, pctx_meq K' K (phd xl1).1 x2 →
        post (pctx_get (pctx_app K K') (phd xl1).1 -:: (x2, (phd xl1).2) -:: zs) mask π)
      with "LFT LCNT TIME PROPH UNIQ E L ⧗u [P] T [Obs]") as ([x1 ζ1] []) "(L & P & _ & Obs)";
      [done|by iFrame "∗#%"| |].
    { iApply (proph_obs_impl with "Obs")=> π [Ho Hπ]. split; [done|]. intros _ x2 Hm.
      rewrite pctx_get_app (proj_unf_get Hu (idx_vals zs)) //. by apply Hπ. }
    iModIntro. iApply wp_fupd. iApply (wp_mask_mono _ (⊤ ∖ ↑advN)); [solve_ndisj|].
    iApply (wp_wand with "[L ⧗r P]").
    { iApply (wp_read_place E L p (pctx_app K K') (OfTy ty) ty static
        with "LFT LCNT TIME PROPH UNIQ E L ⧗r P"); [apply pctx_rleaf_ofty|done..]. }
    iIntros (w) "(L & W & P)".
    iMod (HF tid (λ xl2 mask π, post (pctx_get (pctx_app K K') x1 -:: xl2) mask π) mask _ -[]
      with "LFT LCNT TIME PROPH UNIQ E L ⧗f P [//] [Obs]") as (x2 zs2) "(L & P & T & Obs)";
      [done| |].
    { iApply (proph_obs_impl with "Obs")=> π Hπ x3 Hm. rewrite (idx_models_eq _ _ Hok Hnn).
      by apply Hπ. }
    iModIntro. iExists (_ -:: x2 -:: zs2). iFrame "L I W T Obs".
    iApply tctx_elt_vplace_at. iExists v, D. by iFrame.
  Qed.

  (** *** Write (of the same type) *)

  (** As [typed_instr_vplace_closed], with an element [t] between the place and the index
      elements. *)
  Lemma typed_instr_vplace_closed_mid {𝔄 ℭ 𝔅l} E L I p (lt: lty 𝔄) (t: tctx_elt ℭ) pis e
      (T': val → tctx 𝔅l) tr :
    (Closed [] p → lty_wf lt → Forall (λ pi, Closed [] pi) pis →
      typed_instr E L I (p ◁ₗ lt +:: t +:: idx_tctx pis) e T' tr) →
    typed_instr E L I (p ◁ₗ lt +:: t +:: idx_tctx pis) e T' tr.
  Proof.
    iIntros (H tid post mask iκs [x [y xl]]) "LFT LCNT TIME PROPH UNIQ E L I (Hp & Ht & T) Obs".
    iDestruct "Hp" as (v Hv) "Hp". iDestruct (vplace_own_unfold with "Hp") as "[%Hwf Hp]".
    iDestruct (idx_tctx_closed with "T") as (Hc) "T".
    iApply (H (eval_path_closed _ _ Hv) Hwf Hc with "LFT LCNT TIME PROPH UNIQ E L I [Hp Ht T] Obs").
    iFrame "Ht T". iExists v. iSplit; [done|]. iApply vplace_own_unfold. by iFrame.
  Qed.

  (** Writing [pb ◁ᵥ ty] into the place reached by [pjs] (a same-type write), as one write at the
      address of the place of the projection, after the steps that pay for the ghost changes:
      unfold, the write at the hole of [pctx_app K K'] (below no shared reference,
      [wp_write_place]), fold back (at the depth of the place after the write, at most
      [pctx_dlev (pctx_app K K')] above the depths of the place and of the value). The old value
      is resolved ([Φ]); the new value of the hole of [K] is [s ks x0 b] (up to the metadata of
      the unfolded unique borrows). *)
  Lemma type_write_proj_instr {𝔄 ℭ 𝔅} E L I p pb (K: pctx ℭ 𝔄) `{!PctxVRoot K} `{!PctxUExcl K} pjs
      (T: type ℭ) (K': pctx 𝔅 ℭ) (ty: type 𝔅) g s o k n Φ e :
    proj_unf E L K pjs T K' ty g s o k →
    PctxNoShr (pctx_app K K') → resolve E L ty Φ →
    lctx_lft_alive E L (pctx_lft (pctx_app K K')) →
    skips n (pe_addr (proj_place K K' p) <-{ty_mty ty} pb)%E = e →
    k + S (S (pctx_dlev (pctx_app K K')) * k) ≤ n →
    typed_instr E L I (p ◁ₗ pctx_plug K (OfTy T) +:: pb ◁ᵥ ty +:: idx_tctx (proj_paths pjs)) e
      (λ _, p ◁ₗ pctx_plug K (OfTy T) +:: idx_tctx (proj_paths pjs))
      (λ post '(x -:: b -:: zs), λ mask π, o (idx_vals zs) (pctx_get K x.1) ∧
        (Φ (g (idx_vals zs) (pctx_get K x.1)) π → ∀ fb, syn_sbytes b fb →
         ∀ x1, pctx_meq K' K (pctx_bset (pctx_app K K')
             (pctx_set K x.1 (s (idx_vals zs) (pctx_get K x.1) b)) 0 fb) x1 →
           post ((x1, x.2) -:: zs) mask π)).
  Proof.
    intros Hu HNS HΦ Alv <- Hn. apply typed_instr_vplace_closed_mid=> ? Hwf0 Hpc.
    have HcK : pctx_pclosed (pctx_app K K').
    { apply pctx_pclosed_app. split; [exact (pctx_pclosed_of_wf _ _ Hwf0)|].
      eapply proj_unf_pclosed; [exact Hu|exact Hpc]. }
    have HcK' : pctx_pclosed K' := proj2 (proj1 (pctx_pclosed_app K K') HcK). rewrite pe_addr_proj_place.
    have ?: Closed [] (pctx_vexpr (pctx_app K K') p) by apply pctx_vexpr_closed.
    pose proof (ghost_proj_unfold E L p K pjs T K' ty g s o k Hu ltac:(apply _)) as HU.
    pose proof (ghost_proj_fold E L p K pjs T K' ty g s o k Hu ltac:(apply _)) as HF.
    set N := pctx_dlev (pctx_app K K').
    iIntros (tid post mask iκs [x [b zs]]) "#LFT #LCNT #TIME #PROPH #UNIQ #E L I (P & B & T) Obs".
    iDestruct (idx_tctx_ok with "T") as %[Hok Hnn].
    iDestruct (tctx_elt_vplace_at with "P") as (v D Hp) "P".
    iDestruct (tctx_elt_val_own_at with "B") as (vb db Hpb) "B".
    have ?: Closed [] pb by eapply eval_path_closed.
    iDestruct "P" as "(% & #⧖ & P)".
    iAssert (⧖db)%I as "#⧖b". { by iDestruct "B" as (??) "(_ & _ & $ & _)". }
    iCombine "⧖ ⧖b" as "⧖m".
    iApply (wp_skips_pkg with "TIME ⧖m"); [solve_ndisj|]. iIntros "⧗".
    iDestruct (pkg_mono _ (k + (1 + S N * k)) _ (D `max` db) with "⧗") as "⧗"; [nia|].
    iDestruct (pkg_split k (1 + S N * k) with "⧗") as "[⧗u ⧗]".
    iDestruct (pkg_split 1 (S N * k) with "⧗") as "[⧗w ⧗f]". rewrite Nat.mul_1_l.
    iDestruct (pkg_mono _ k _ D with "⧗u") as "⧗u"; [nia|].
    iDestruct (cumulative_time_receipt_mono (S (S D)) with "⧗w") as "⧗w"; [lia|].
    iDestruct (pkg_mono _ k _ (D `max` (N + db)) with "⧗f") as "⧗f"; [nia|].
    iApply fupd_wp.
    iMod (HU _ (λ (xl1: plist (~~) [vplaceₛ 𝔄]) mask π, Φ (pctx_get (pctx_app K K') (phd xl1).1) π →
        ∀ fb, syn_sbytes b fb → ∀ x2, pctx_meq K' K
          (pctx_bset (pctx_app K K') (pctx_set (pctx_app K K') (phd xl1).1 b) 0 fb) x2 →
          post ((x2, (phd xl1).2) -:: zs) mask π)
      with "LFT LCNT TIME PROPH UNIQ E L ⧗u [P] T [Obs]") as ([x1 ζ1] []) "(L & P & _ & Obs)";
      [done|by iFrame "∗#%"| |].
    { iApply (proph_obs_impl with "Obs")=> π [Ho Hπ]. split; [done|]. intros Hidx HΦπ fb Hfb x2 Hm.
      rewrite pctx_get_app (proj_unf_get Hu (idx_vals zs)) in HΦπ. apply (Hπ HΦπ fb Hfb).
      - by rewrite pctx_set_app (proj_unf_set Hu (idx_vals zs)) in Hm.
      - done.
      - done. }
    iModIntro. iApply wp_fupd. iApply (wp_mask_mono _ (⊤ ∖ ↑advN)); [solve_ndisj|].
    iApply (wp_wand with "[L I ⧗w P B]").
    { iApply (wp_write_place E L I p pb (pctx_app K K') (OfTy ty) ty (pctx_app K K')
        (pctx_set (pctx_app K K')) Φ with "LFT LCNT TIME PROPH UNIQ E L I ⧗w P B");
        [apply pctx_wty_same, pctx_uexcl_app_intro; [apply _|exact (proj_unf_uexcl _ _ _ _ _ _ _ _ _ _ _ Hu)]|done..]. }
    iIntros (?) "(L & I & ObsΦ & %fb & %Hfb & P)".
    iCombine "Obs ObsΦ" as "Obs".
    iMod (HF tid post mask _ -[] with "LFT LCNT TIME PROPH UNIQ E L ⧗f P [//] [Obs]") as (x2 zs2) "(L & P & T & Obs)";
      [done| |].
    { iApply (proph_obs_impl with "Obs")=> π [Hπ HΦπ] x3 Hm. rewrite (idx_models_eq _ _ Hok Hnn).
      by apply (Hπ HΦπ fb Hfb). }
    iModIntro. iExists (x2 -:: zs2). iFrame "L I T Obs".
    iApply tctx_elt_vplace_at. iExists v, _. by iFrame.
  Qed.

  (** *** Shared and mutable borrows, leaving the place unfolded (the (U) forms) *)

  (** The shared borrow of the place reached by [pjs]: unfold, [type_share_place_instr] at
      [pctx_app K K']. The index elements live in the place (in its slice places) until it is
      folded back (by the fold rules, after the unblocking). *)
  Lemma type_share_proj_unfolded_instr {𝔄 ℭ 𝔅} E L I p (K: pctx ℭ 𝔄) `{!PctxVRoot K}
      pjs (T: type ℭ) (K': pctx 𝔅 ℭ) (ty: type 𝔅) g s o k n α lt' e :
    proj_unf E L K pjs T K' ty g s o k → pctx_shr_bor_ok (pctx_app K K') →
    pctx_sleaf E L (pctx_app K K') α (OfTy ty) ty lt' →
    lctx_lft_incl E L α (pctx_blft (pctx_app K K')) →
    lctx_lft_alive E L (pctx_lft (pctx_app K K')) →
    skips n (&ˢ (pe_ptr (proj_place K K' p)))%E = e → k ≤ n →
    typed_instr E L I (p ◁ₗ pctx_plug K (OfTy T) +:: idx_tctx (proj_paths pjs)) e
      (λ v, +[v ◁ᵥ &shr{α} ty; p ◁ₗ pctx_plug (pctx_app K K') lt'])
      (λ post '(x -:: zs), λ mask π, o (idx_vals zs) (pctx_get K x.1) ∧
        (proj_idx_ok (proj_paths pjs) (idx_vals zs) →
          post -[(pctx_vloc (pctx_app K K') (lty_size (OfTy ty)) x.1,
            g (idx_vals zs) (pctx_get K x.1)); x] mask π)).
  Proof.
    intros Hu Hsok Hl Hincl Alv <- Hn. apply typed_instr_vplace_closed=> ? Hwf0 Hpc.
    have HcK : pctx_pclosed (pctx_app K K').
    { apply pctx_pclosed_app. split; [exact (pctx_pclosed_of_wf _ _ Hwf0)|].
      eapply proj_unf_pclosed; [exact Hu|exact Hpc]. }
    have HcK' : pctx_pclosed K' := proj2 (proj1 (pctx_pclosed_app K K') HcK). rewrite pe_ptr_proj_place.
    have ?: Closed [] (pctx_vptr (pctx_app K K') p) by apply pctx_vptr_closed.
    pose proof (vplace_ghost_mono _ _ _ _ _ _ _ _ n _ _ Hn (λ _ _ _ _ H, H)
      (ghost_proj_unfold E L p K pjs T K' ty g s o k Hu _)) as HU.
    pose proof (@type_share_place_instr _ _ _ _ E L I p (pctx_app K K') _ α (OfTy ty) ty lt'
      Hsok Hl Hincl Alv) as HS.
    eapply typed_instr_tr_eq; [eapply typed_instr_ghost_pre; [rewrite /share; solve_closed|exact HU|exact HS]|].
    intros post [x zs] mask π [Ho Hp]. split; [done|]. intros Hok.
    rewrite pctx_get_app (proj_unf_get Hu (idx_vals zs)) //. by apply Hp.
  Qed.

  (** The mutable borrow of the place reached by [pjs]: unfold, [type_borrow_place_instr] at
      [pctx_app K K']. *)
  Lemma type_borrow_proj_unfolded_instr {𝔄 ℭ 𝔅} E L I p (K: pctx ℭ 𝔄) `{!PctxVRoot K}
      pjs (T: type ℭ) (K': pctx 𝔅 ℭ) (ty: type 𝔅) g s o k n α e :
    proj_unf E L K pjs T K' ty g s o k → pctx_uniq_bor_ok (pctx_app K K') →
    PctxNoShr (pctx_app K K') →
    elctx_sat E L (ty_outlives_E ty α) → lctx_lft_incl E L α (pctx_blft (pctx_app K K')) →
    lctx_lft_alive E L (pctx_lft (pctx_app K K') ⊓ pctx_balv (pctx_app K K') α) →
    skips n (&ᵘ (pe_ptr (proj_place K K' p)))%E = e → k ≤ n →
    typed_instr E L I (p ◁ₗ pctx_plug K (OfTy T) +:: idx_tctx (proj_paths pjs)) e
      (λ w, +[w ◁ᵥ &uniq{α} ty; p ◁ₗ pctx_plug (pctx_app K K') (UniqBlocked ty α)])
      (λ post '(x -:: zs), λ mask π, o (idx_vals zs) (pctx_get K x.1) ∧
        (proj_idx_ok (proj_paths pjs) (idx_vals zs) →
          ∀ m1: ~~ (uniq_borₛ 𝔅), uniq_bor_current m1 = g (idx_vals zs) (pctx_get K x.1) →
          post -[m1; (x.1, (pctx_vpath (pctx_app K K'), uniq_bor_ξi m1) :: x.2)] mask π)).
  Proof.
    intros Hu Hbok HNS Hout Hincl Alv <- Hn. apply typed_instr_vplace_closed=> ? Hwf0 Hpc.
    have HcK : pctx_pclosed (pctx_app K K').
    { apply pctx_pclosed_app. split; [exact (pctx_pclosed_of_wf _ _ Hwf0)|].
      eapply proj_unf_pclosed; [exact Hu|exact Hpc]. }
    have HcK' : pctx_pclosed K' := proj2 (proj1 (pctx_pclosed_app K K') HcK). rewrite pe_ptr_proj_place.
    have ?: Closed [] (pctx_vptr (pctx_app K K') p) by apply pctx_vptr_closed.
    pose proof (vplace_ghost_mono _ _ _ _ _ _ _ _ n _ _ Hn (λ _ _ _ _ H, H)
      (ghost_proj_unfold E L p K pjs T K' ty g s o k Hu _)) as HU.
    pose proof (@type_borrow_place_instr _ _ _ _ E L I p (pctx_app K K') HNS _ α ty
      Hbok Hout Hincl Alv) as HB.
    eapply typed_instr_tr_eq; [eapply typed_instr_ghost_pre; [rewrite /borrow_uniq; solve_closed|exact HU|exact HB]|].
    intros post [x zs] mask π [Ho Hp]. split; [done|]. intros Hok m1 Hm1.
    apply Hp; [done|]. by rewrite Hm1 pctx_get_app (proj_unf_get Hu (idx_vals zs)).
  Qed.
End proj_rules.

(** ** Borrows blocking the whole leaf (the (W) forms) *)

Section proj_whole.
  Context `{!typeG Σ}.
  Local Arguments subst : simpl nomatch.


  (** The programs of the shared rules: a shared borrow or a read in an evaluation context. *)
  Local Instance share_body_closed : Closed (BAnon :b: [BNamed "_v"] +b+ []) (Var "_v").
  Proof. done. Qed.
  Lemma share_fill e : (&ˢ e)%E = fill [LetCtx (BNamed "_v") (Var "_v")] e.
  Proof. done. Qed.
  Lemma read_fill m e : (!ᶜ{m} e)%E = fill [LoadCtx Na1Ord m] e.
  Proof. done. Qed.

  Lemma pm_kind_thin pm : pm_kind pm = MKThin → pm = PMThin.
  Proof. by destruct pm. Qed.

  (** *** Mutable borrows blocking the whole leaf *)

  (** The pointer to the place below a unique borrow [ptr_value l pm], rooted at the evaluation
      of its referent ([PELocal]: the pair of the pointer, if [K'] keeps the metadata of its
      root, or of the address [l], and the flag [aligned]). *)
  Lemma pctx_beval_uniq_root {𝔅 ℭ} α (K': pctx 𝔅 ℭ) l pm :
    pctx_uniq_bor_ok (PUniq α K') → pm_kind pm = syn_kind ℭ →
    pctx_beval (PUniq α K') (MLitV (ptr_value l pm)) false true
      (pe_ptr (pctx_place K' (PELocal (pe_tres true (pctx_mflag K' true) l pm)))).
  Proof.
    intros Hok Hpm. iIntros (E n G x bss HE Hmu Hp) "G (%Hv & #Vp & P)".
    rewrite eval_path_of_val in Hp. injection Hp as Hp.
    have Hmk : pctx_mok K' true by exact Hmu.
    rewrite /pctx_vloc /=. destruct (syn_sized 𝔅) eqn:Hs.
    - have ?: Sized 𝔅 by rewrite /Sized Hs.
      iApply (wp_pe_eval_thin false true).
      { intros _. apply pctx_place_kind_thin; [done|apply syn_kind_sized, sized]. }
      iApply (pctx_bptrs_pe_wp _ K' n _ _ bss _ false true G with "[G] P");
        [done|by intros []|done|done|..].
      + rewrite andb_true_r.
        iApply (pe_wp_local_tup _ (pctx_mflag K' true) _ l pm (uniq_bor_thin_ptr x)
          (syn_pmeta (uniq_bor_current x)) with "[G]"); [by f_equal|by apply pctx_mflag_mono|..].
        { intros Hm Hm'. apply pm_kind_thin. rewrite Hpm. apply (pctx_mflag_thin K' Hm Hm'), syn_kind_sized, sized. }
        iFrame "G". iSplit; [iPureIntro; split; [done|]; intros _; split; [done|]; intros _; by destruct Hv as (_ & _ & ?)|].
        iApply (tail_vfacts_intro with "Vp"). exact (proj1 Hv).
      + iIntros (pm' _) "G P". iSplit; [iPureIntro; by rewrite (syn_pmeta_sized _ sized)|]. by iFrame "∗#%".
    - have Ht : pctx_ptail (PUniq α K') false.
      { apply pctx_uniq_bor_ok_spec in Hok. destruct Hok as [Hok|[[κ Hu]|[_ Ht]]];
          [exfalso; by rewrite Hs in Hok|by eapply pctx_uend_ptail|by apply pctx_ltail_ptail]. }
      iApply (wp_pe_eval false true).
      iApply (pctx_bptrs_pe_wp _ K' n _ _ bss _ true true G with "[G] P");
        [done|intros _; exact Ht|done|done|..].
      + rewrite andb_true_r.
        iApply (pe_wp_local_tup _ (pctx_mflag K' true) _ l pm (uniq_bor_thin_ptr x)
          (syn_pmeta (uniq_bor_current x)) with "[G]"); [by f_equal|done|intros ??; congruence|].
        iFrame "G". iSplit; [iPureIntro; split; [done|]; intros _; split; [done|]; intros _; by destruct Hv as (_ & _ & ?)|].
        iApply (tail_vfacts_intro with "Vp"). exact (proj1 Hv).
      + iIntros (pm' Hpm') "G P". rewrite (Hpm' I). iSplit; [done|]. by iFrame "∗#%".
  Qed.

  (** The root form as the evaluation [e] of the pointer to the place reached by [pjs] below a
      unique borrow value [w ◁ᵥ &uniq{α} T] at its depth [D], with [k + 4] packages: [w] as a
      place ([ghost_uniq_to_vplace]), unfold below [w] at [PUniq α PHole] ([ghost_proj_unfold]),
      the borrow at [PUniq α K'] ([borrow_place_wp]), give up [w]
      ([ghost_giveup_vplace_uniq]). *)
  Lemma borrow_proj_root_wp {𝔄 𝔅} E L w α pjs (T: type 𝔄) (K': pctx 𝔅 𝔄) (ty: type 𝔅)
      g s o k e tid (post: predl (uniq_borₛ 𝔅 :: replicate (length (proj_paths pjs)) (intₛ usize)))
      mask mw (zs: plist (~~) (replicate (length (proj_paths pjs)) (intₛ usize))) D v :
    proj_unf E L (PUniq α PHole) pjs T K' ty g s o k → pctx_uniq_bor_ok (PUniq α K') →
    PctxNoShr (PUniq α K') → elctx_sat E L (ty_outlives_E ty α) →
    lctx_lft_incl E L α (pctx_blft (PUniq α K')) → lctx_lft_alive E L α →
    pctx_beval (PUniq α K') w false true e → eval_path w = Some v →
    llft_ctx -∗ lcnt_ctx -∗ time_ctx -∗ proph_ctx -∗ uniq_ctx -∗ elctx_interp E -∗
    llctx_interp L -∗ ⧗((k + 4) * S (S D)) -∗ val_at (&uniq{α} T) mw D tid v -∗
    tctx_interp tid (idx_tctx (proj_paths pjs)) zs -∗
    ⟨π, o (idx_vals zs) (uniq_bor_current mw) ∧
      ∀ me: ~~ (uniq_borₛ 𝔅), uniq_bor_current me = g (idx_vals zs) (uniq_bor_current mw) →
        uniq_bor_future mw π = prfn_den (lty_rfn (pctx_plug K' (UniqBlocked ty α))
          (uniq_bor_current mw) [(pctx_vpath (PUniq α K'), uniq_bor_ξi me)] []) π →
        post (me -:: zs) mask π⟩ -∗
    WP e {{ λ r: val, ∃ me, llctx_interp L ∗ tctx_elt_interp tid (r ◁ᵥ &uniq{α} ty) me ∗
      tctx_interp tid (idx_tctx (proj_paths pjs)) zs ∗ ⟨π, post (me -:: zs) mask π⟩ }}.
  Proof.
    intros Hu Hbok HNS Hout Hincl Alvα Hev Hp.
    have Alv := proj_unf_borrow_alive E L α pjs T K' ty g s o k Hu HNS Hout Alvα.
    have [Hsbl Hnb] := proj_unf_sbl_no_opened E L _ _ _ _ _ _ _ _ k (UniqBlocked ty α) Hu
      eq_refl eq_refl.
    have Alvs: lctx_lft_alive E L (lty_sbl (pctx_plug K' (UniqBlocked ty α))).
    { rewrite Hsbl. apply lctx_lft_alive_static. }
    iIntros "#LFT #LCNT #TIME #PROPH #UNIQ #E L ⧗ V T Obs".
    iDestruct (idx_tctx_ok with "T") as %[Hok Hnn]. iDestruct (idx_tctx_pxok with "T") as %Hpx.
    iDestruct (pkg_mono _ (1 + (k + (2 + 1))) _ D with "⧗") as "⧗"; [nia|].
    iDestruct (pkg_split 1 (k + (2 + 1)) with "⧗") as "[⧗r ⧗]".
    iDestruct (pkg_split k (2 + 1) with "⧗") as "[⧗u ⧗]".
    iDestruct (pkg_split 2 1 with "⧗") as "[⧗b ⧗g]". rewrite !Nat.mul_1_l.
    iMod (ghost_uniq_to_vplace with "TIME V ⧗r") as "P".
    pose proof (ghost_proj_unfold E L w (PUniq α PHole) pjs T K' ty g s o k Hu _) as HU.
    cbn [pctx_app pctx_plug] in HU.
    iMod (HU tid (λ xl1 _ π, ∀ me: ~~ (uniq_borₛ 𝔅),
        uniq_bor_current me = pctx_get (PUniq α K') (phd xl1).1 →
        uniq_bor_future (phd xl1).1 π = prfn_den (lty_rfn (pctx_plug K' (UniqBlocked ty α))
          (uniq_bor_current (phd xl1).1)
          ((pctx_vpath (PUniq α K'), uniq_bor_ξi me) :: (phd xl1).2) []) π →
        post (me -:: zs) mask π) mask (mw, []) zs D v Hp
      with "LFT LCNT TIME PROPH UNIQ E L ⧗u P T [Obs]") as ([x1 ζ1] []) "(L & P & _ & Obs)".
    { iApply (proph_obs_impl with "Obs")=> π [Ho Hπ]. split; [done|]. intros Hok' me Hme Hfut.
      apply Hπ; [|done]. rewrite Hme /=. exact (proj_unf_get Hu (idx_vals zs) _ Hok' Ho). }
    iApply wp_fupd. iApply (wp_wand with "[L ⧗b P]").
    { iApply (borrow_place_wp E L w (PUniq α K') α ty false true e (λ _, True) Hbok Hout Hincl Alv
        (pctx_bevalP_of _ _ _ _ _ _ _ Hev) tid x1 ζ1 D v Logic.I Hp with "LFT LCNT TIME PROPH UNIQ E L ⧗b P"). }
    iIntros (r) "(-> & L & %m1 & %Hm1 & V & P)".
    iMod (ghost_giveup_vplace_uniq E L α (pctx_plug K' (UniqBlocked ty α))
      with "LFT LCNT TIME PROPH UNIQ E L ⧗g P") as "[L Obs']"; [done..|].
    iMod persistent_time_receipt_0 as "⧖0".
    iModIntro. iExists m1. iFrame "L". iSplitL "V".
    { by iApply val_at_tctx_elt. }
    iSplitR "Obs Obs'".
    { rewrite -(idx_models_eq _ _ Hok Hnn). by iApply idx_tctx_intro. }
    iCombine "Obs Obs'" as "Obs". iApply (proph_obs_impl with "Obs")=> π [Hπ Hfut]. by apply Hπ.
  Qed.

  (** The root form: a unique borrow value [w] of the whole [T] is reborrowed at the place
      reached by [pjs], as one mutable borrow of the place of the projection
      ([proj_place (PUniq α PHole) K' w], after [n] steps that pay for the ghost changes:
      [borrow_proj_root_wp]), and given up: its final value is, up to the bytes of the boxes
      the denotation of its unfolded referent with the new borrow at the hole. *)
  Lemma type_borrow_proj_root_instr {𝔄 𝔅} E L I w α pjs (T: type 𝔄) (K': pctx 𝔅 𝔄) (ty: type 𝔅)
      g s o k n e :
    proj_unf E L (PUniq α PHole) pjs T K' ty g s o k → pctx_uniq_bor_ok (PUniq α K') →
    PctxNoShr (PUniq α K') → elctx_sat E L (ty_outlives_E ty α) →
    lctx_lft_incl E L α (pctx_blft (PUniq α K')) → lctx_lft_alive E L α →
    skips n (&ᵘ (pe_ptr (proj_place (PUniq α PHole) K' w)))%E = e → k + 4 ≤ n →
    typed_instr E L I (w ◁ᵥ &uniq{α} T +:: idx_tctx (proj_paths pjs)) e
      (λ v, v ◁ᵥ &uniq{α} ty +:: idx_tctx (proj_paths pjs))
      (λ post '(mw -:: zs), λ mask π, o (idx_vals zs) (uniq_bor_current mw) ∧
        ∀ me: ~~ (uniq_borₛ 𝔅), uniq_bor_current me = g (idx_vals zs) (uniq_bor_current mw) →
          uniq_bor_future mw π = prfn_den (lty_rfn (pctx_plug K' (UniqBlocked ty α))
            (uniq_bor_current mw) [(pctx_vpath (PUniq α K'), uniq_bor_ξi me)] []) π →
          post (me -:: zs) mask π).
  Proof.
    intros Hu Hbok HNS Hout Hincl Alvα <- Hn. apply typed_instr_path_closed=> ?.
    apply typed_instr_idx_closed=> Hpc.
    have HcK : pctx_pclosed K'.
    { eapply proj_unf_pclosed; [exact Hu|exact Hpc]. }
    rewrite pe_ptr_proj_place. cbn [pctx_app].
    have ?: Closed [] (pctx_vptr (PUniq α K') w) by apply pctx_vptr_closed.
    iIntros (tid post mask iκs [mw zs]) "#LFT #LCNT #TIME #PROPH #UNIQ #E L I [V T] Obs".
    iDestruct (tctx_elt_val_at with "V") as (v D Hp) "V".
    iAssert (⧖D)%I as "#⧖". { by iDestruct "V" as (?) "(_ & $ & _)". }
    iApply (wp_skips_pkg with "TIME ⧖"); [solve_ndisj|].
    iIntros "⧗". iDestruct (pkg_mono _ (k + 4) _ D with "⧗") as "⧗"; [nia|].
    rewrite /borrow_uniq. wp_bind (Seq Skip Skip). wp_bind Skip. wp_let. wp_let. wp_let. wp_let.
    iApply (wp_wand with "[L ⧗ V T Obs]").
    { iApply (borrow_proj_root_wp with "LFT LCNT TIME PROPH UNIQ E L ⧗ V T Obs");
        [done..|by apply pctx_beval_vptr|done]. }
    iIntros (r) "(%me & L & V & T & Obs)". iExists (me -:: zs). iFrame.
  Qed.

  (** The place form: the leaf [OfTy T] at the hole of [K] is reborrowed whole (the leaf becomes
      [UniqBlocked T α]) while the pointer (or the address) of the hole of [K] is evaluated
      ([borrow_place_wp]), and the reborrow [mw] is reborrowed at [pjs] by the root form
      ([borrow_proj_root_wp], below [mw] from its pointer or its address, [pctx_beval_uniq_root]),
      as one mutable borrow of the place of the projection ([proj_place K K' p], after [n] steps
      that pay for the ghost changes). After [α], the existing unblocking rules give back
      [K[OfTy T]] at the final value of [mw]. *)
  Lemma type_borrow_proj_instr {𝔄 ℭ 𝔅} E L I p (K: pctx ℭ 𝔄) `{!PctxVRoot K} α pjs (T: type ℭ)
      (K': pctx 𝔅 ℭ) (ty: type 𝔅) g s o k n e :
    proj_unf E L (PUniq α PHole) pjs T K' ty g s o k → pctx_uniq_bor_ok K → pctx_uniq_bor_ok (PUniq α K') →
    PctxNoShr K → elctx_sat E L (ty_outlives_E T α) → lctx_lft_incl E L α (pctx_blft K) →
    lctx_lft_alive E L (pctx_lft K ⊓ pctx_balv K α) →
    PctxNoShr (PUniq α K') → elctx_sat E L (ty_outlives_E ty α) →
    lctx_lft_incl E L α (pctx_blft (PUniq α K')) → lctx_lft_alive E L α →
    skips n (&ᵘ (pe_ptr (proj_place K K' p)))%E = e → k + 6 ≤ n →
    typed_instr E L I (p ◁ₗ pctx_plug K (OfTy T) +:: idx_tctx (proj_paths pjs)) e
      (λ v, v ◁ᵥ &uniq{α} ty +:: p ◁ₗ pctx_plug K (UniqBlocked T α) +:: idx_tctx (proj_paths pjs))
      (λ post '(x -:: zs), λ mask π, o (idx_vals zs) (pctx_get K x.1) ∧
        ∀ (mw: ~~ (uniq_borₛ ℭ)) (me: ~~ (uniq_borₛ 𝔅)),
          uniq_bor_current mw = pctx_get K x.1 →
          uniq_bor_current me = g (idx_vals zs) (pctx_get K x.1) →
          uniq_bor_future mw π = prfn_den (lty_rfn (pctx_plug K' (UniqBlocked ty α))
            (pctx_get K x.1) [(pctx_vpath (PUniq α K'), uniq_bor_ξi me)] []) π →
          post (me -:: (x.1, (pctx_vpath K, uniq_bor_ξi mw) :: x.2) -:: zs) mask π).
  Proof.
    intros Hu HSℭ HS𝔅 HNS Hout Hincl Alv HNS' Hout' Hincl' Alvα <- Hn.
    apply typed_instr_vplace_closed=> ? Hwf0 Hpc.
    have HcK : pctx_pclosed (pctx_app K K').
    { apply pctx_pclosed_app. split; [exact (pctx_pclosed_of_wf _ _ Hwf0)|].
      eapply proj_unf_pclosed; [exact Hu|exact Hpc]. }
    have HcK' : pctx_pclosed K' := proj2 (proj1 (pctx_pclosed_app K K') HcK).
    have ?: Closed [] (pe_ptr (proj_place K K' p)).
    { apply pe_ptr_closed. rewrite /proj_place pctx_place_closed. by split. }
    have Hev: pctx_beval K p true (pctx_mflag K' true)
      (pe_eval true (pctx_mflag K' true) (pctx_place K (PEVal p))).
    { destruct (pctx_mflag K' true); [exact (pctx_beval_vptr K p true HSℭ)|by apply (pctx_beval_vb K p true false)]. }
    iIntros (tid post mask iκs [[x₀ ζm] zs]) "#LFT #LCNT #TIME #PROPH #UNIQ #E L I [P T] Obs".
    iDestruct (tctx_elt_vplace_at with "P") as (v D Hp) "P".
    iAssert (⧖D)%I as "#⧖". { by iDestruct "P" as "(_ & $ & _)". }
    iApply (wp_skips_pkg with "TIME ⧖"); [solve_ndisj|].
    iIntros "⧗". iDestruct (pkg_mono _ (2 + (k + 4)) _ D with "⧗") as "⧗"; [nia|].
    iDestruct (pkg_split 2 (k + 4) with "⧗") as "[⧗b ⧗]".
    rewrite /borrow_uniq. wp_bind (Seq Skip Skip). wp_bind Skip. wp_let. wp_let. wp_let. wp_let.
    rewrite (proj_place_pctx _ _ _ HcK'). iApply (wp_bind (fill (pctx_pctx K' ++ [ProjCtx 0]))).
    iApply (wp_wand with "[L ⧗b P]").
    { iApply (borrow_place_wp E L p K α T _ _ _ (λ _, True) HSℭ Hout Hincl Alv
        (pctx_bevalP_of _ _ _ _ _ _ _ Hev) tid x₀ ζm D v Logic.I Hp
        with "LFT LCNT TIME PROPH UNIQ E L ⧗b P"). }
    iIntros (r0) "(-> & L & %m1 & %Hm1 & V & P)". rewrite -(pe_ptr_local _ _ HcK').
    iApply (wp_wand with "[L ⧗ V T Obs]").
    { iApply (borrow_proj_root_wp E L _ α pjs T K' ty g s o k _ tid
        (λ '(me -:: zs') mask π, post (me -:: (x₀, (pctx_vpath K, uniq_bor_ξi m1) :: ζm) -:: zs') mask π)
        mask m1 zs D _ Hu HS𝔅 HNS' Hout' Hincl' Alvα
        (pctx_beval_uniq_root α K' _ _ HS𝔅 (syn_kind_pmeta _)) (eval_path_of_val _)
        with "LFT LCNT TIME PROPH UNIQ E L ⧗ V T [Obs]").
      iApply (proph_obs_impl with "Obs")=> π [Ho Hπ]. rewrite Hm1. split; [done|].
      intros me Hme Hfut. by apply Hπ. }
    iIntros (r) "(%me & L & V & T & Obs)".
    iExists (me -:: (x₀, (pctx_vpath K, uniq_bor_ξi m1) :: ζm) -:: zs). iFrame "L I V T Obs".
    iApply tctx_elt_vplace_at. iExists v, D. by iFrame.
  Qed.


  (** The second share of [type_share_proj_instr]: the place below the new shared reference
      [ptr_value l pm], rooted at the evaluation of the place of the hole of the first part
      ([PELocal]: the pair of its pointer, if [K'] keeps the metadata of its root, or of its
      address [l], and its flag [aligned]): sized, the whole pointee of a box, or an unsized hole
      on a tail path ([pctx_shr_bor_ok (PShr α K')]). *)
  Lemma type_share_shr_root_ctx_instr {ℭ 𝔅} E L I α (K': pctx 𝔅 ℭ) (ty: type 𝔅) l pm :
    pm_kind pm = syn_kind ℭ → pctx_shr_bor_ok (PShr α K') →
    lctx_lft_incl E L α (pctx_blft (PShr α K')) →
    lctx_lft_alive E L (pctx_lft (PShr α K')) →
    typed_instr E L I +[MLitV (ptr_value l pm) ◁ₗ pctx_plug (PShr α K') (OfTy ty)]
      (&ˢ (pe_ptr (pctx_place K' (PELocal (pe_tres true (pctx_mflag K' true) l pm)))))
      (λ v, +[v ◁ᵥ &shr{α} ty; MLitV (ptr_value l pm) ◁ₗ pctx_plug (PShr α K') (OfTy ty)])
      (λ post '-[x], post -[(pctx_vloc (PShr α K') (lty_size (OfTy ty)) x.1,
        pctx_get (PShr α K') x.1); x]).
  Proof.
    intros Hpm HS Incl Alv.
    destruct (pctx_lown K') eqn:Hlo.
    { (* The whole pointee of a box. *)
      destruct (pctx_lown_split K' Hlo) as (ob & n & K2 & ->).
      rewrite pctx_mflag_app. cbn [pctx_mflag].
      cbn [pctx_blft] in Incl. rewrite pctx_slft_app in Incl. cbn [pctx_slft] in Incl.
      exact (type_share_vplace_pbox_root_local_instr E L I l pm α K2 ob n (OfTy ty) α Incl Alv). }
    destruct (syn_sized 𝔅) eqn:Hs.
    { have ?: Sized 𝔅 by rewrite /Sized Hs.
      apply (type_share_vplace_pshr_root_local_instr E L I l pm α K' (OfTy ty) α _ Incl Alv).
      - apply pctx_mflag_mono.
      - intros Hm Hm'. apply pm_kind_thin. rewrite Hpm. apply (pctx_mflag_thin K' Hm Hm'), syn_kind_sized, sized. }
    (* Below a fat referent: an unsized hole on a tail path. *)
    move: HS. rewrite /pctx_shr_bor_ok /= Hlo Hs !andb_false_r !orb_false_r.
    destruct (syn_kind 𝔅) eqn:Hk𝔅; [done|..]; simpl; intros Hf;
      apply Is_true_true_1, orb_true_iff in Hf as [Hf|Hf];
      [exact (type_share_vplace_shr_tail_root_local_instr E L I l pm α K' (OfTy ty) α Hf Incl)|
       exact (type_share_vplace_shr_rtail_root_local_instr E L I l pm α K' (OfTy ty) α Hf Incl)|
       exact (type_share_vplace_shr_tail_root_local_instr E L I l pm α K' (OfTy ty) α Hf Incl)|
       exact (type_share_vplace_shr_rtail_root_local_instr E L I l pm α K' (OfTy ty) α Hf Incl)].
  Qed.

  (** The read of [read_proj_shr_instr] below the new shared reference [ptr_value l pm], rooted
      at the evaluation of the place of the hole of the first part ([PELocal]). *)
  Lemma type_read_shr_root_ctx_instr {ℭ 𝔅} E L I α (K': pctx 𝔅 ℭ) (ty: type 𝔅) l pm :
    Copy ty → lctx_lft_alive E L (pctx_lft (PShr α K')) → lctx_lft_alive E L (ty_lft ty) →
    typed_instr E L I +[MLitV (ptr_value l pm) ◁ₗ pctx_plug (PShr α K') (OfTy ty)]
      (!ᶜ{ty_mty ty} (pe_addr (pctx_place K' (PELocal (pe_tres true (pctx_mflag K' false) l pm)))))
      (λ v, +[v ◁ᵥ ty; MLitV (ptr_value l pm) ◁ₗ pctx_plug (PShr α K') (OfTy ty)])
      (λ post '-[x], post -[pctx_get (PShr α K') x.1; x]).
  Proof.
    intros HCp Alv Alvt.
    have Alv' := lctx_lft_alive_intersect E L _ _ Alv (lctx_lft_alive_static E L).
    apply (type_read_vplace_pshr_root_local_instr E L I l pm α K' (OfTy ty) ty static
      _ (conj eq_refl eq_refl) HCp Alv' Alvt); [done|intros ??; congruence].
  Qed.

  Lemma type_read_shr_root_ctx_sized_instr {ℭ 𝔅} `{!Sized ℭ} E L I α (K': pctx 𝔅 ℭ) (ty: type 𝔅) l pm :
    Copy ty → lctx_lft_alive E L (pctx_lft (PShr α K')) → lctx_lft_alive E L (ty_lft ty) →
    typed_instr E L I +[MLitV (ptr_value l pm) ◁ₗ pctx_plug (PShr α K') (OfTy ty)]
      (!ᶜ{ty_mty ty} (pe_addr (pctx_place K' (PELocal (pe_tres true false l pm)))))
      (λ v, +[v ◁ᵥ ty; MLitV (ptr_value l pm) ◁ₗ pctx_plug (PShr α K') (OfTy ty)])
      (λ post '-[x], post -[pctx_get (PShr α K') x.1; x]).
  Proof.
    intros HCp Alv Alvt. have Hp := type_read_shr_root_ctx_instr E L I α K' ty l pm HCp Alv Alvt.
    rewrite (pctx_mflag_sized K') in Hp; [exact Hp|exact sized].
  Qed.

  (** The shared borrow blocking the whole leaf, as one shared borrow of the place of the
      projection ([proj_place K K' p], after [S (lty_num_skips lt)] steps): the leaf [lt] at the hole
      of [K] is shared at [α] while the pointer (or the address) to the hole of [K] is evaluated
      ([share_place_wp], [type_share_ctx_instr]: an owned [OfTy T] becomes [ShrBlocked (OfTy T) α]; a
      shared-blocked leaf, or a leaf below a shared reference, does not change; [T] may be
      unsized at the whole referent of a unique borrow or at a fat tail, [pctx_shr_bor_ok]), the new
      reference is viewed ([ShrLty (OfTy T) α]), the view is changed along [pjs] at once
      (consuming and giving back the index elements, [tctx_vplace_shr_change_gen]), the place
      reached is shared at the root of the view ([type_share_shr_root_ctx_instr]: sized,
      unsized on a tail path of the view, or the whole pointee of a box,
      [pctx_shr_bor_ok (PShr α K')]), and the view is dropped. *)
  Lemma type_share_proj_instr {𝔄 ℭ 𝔅} E L I p (K: pctx ℭ 𝔄) `{!PctxVRoot K} α (lt lt': lty ℭ)
      pjs (T: type ℭ) (K': pctx 𝔅 ℭ) (ty: type 𝔅) g s o e :
    proj_ctx pjs T K' ty g s o → pctx_shr_bor_ok K → pctx_shr_bor_ok (PShr α K') →
    pctx_sleaf E L K α lt T lt' →
    lctx_lft_incl E L α (pctx_blft K) → lctx_lft_alive E L (pctx_lft K) →
    lctx_lft_incl E L α (pctx_blft (PShr α K')) →
    lctx_lft_alive E L (pctx_lft (PShr α K')) →
    skips (S (lty_num_skips lt)) (&ˢ (pe_ptr (proj_place K K' p)))%E = e →
    typed_instr E L I (p ◁ₗ pctx_plug K lt +:: idx_tctx (proj_paths pjs)) e
      (λ v, v ◁ᵥ &shr{α} ty +:: p ◁ₗ pctx_plug K lt' +:: idx_tctx (proj_paths pjs))
      (λ post '(x -:: zs), λ mask π, o (idx_vals zs) (pctx_get K x.1) ∧
        post ((pctx_vloc (PShr α K') (lty_size (OfTy ty))
                (pctx_vloc K (lty_size lt) x.1, pctx_get K x.1),
              g (idx_vals zs) (pctx_get K x.1)) -:: x -:: zs) mask π).
  Proof.
    intros Hc HSℭ HS𝔅 Hsl Hincl Alv Hincl' Alv' <-. apply typed_instr_vplace_closed=> ? Hwf0 Hpc.
    have HcK : pctx_pclosed (pctx_app K K').
    { apply pctx_pclosed_app. split; [exact (pctx_pclosed_of_wf _ _ Hwf0)|].
      eapply proj_ctx_pclosed; [exact Hc|exact Hpc]. }
    have HcK' : pctx_pclosed K' := proj2 (proj1 (pctx_pclosed_app K K') HcK).
    have ?: Closed [] (pe_ptr (proj_place K K' p)).
    { apply pe_ptr_closed. rewrite /proj_place pctx_place_closed. by split. }
    have Hf := proj_ctx_fold _ _ _ _ _ _ _ Hc.
    rewrite (proj_place_pctx _ _ _ HcK') share_fill -fill_app.
    eapply typed_instr_tr_eq.
    { eapply (type_share_ctx_instr E L I p K α lt T lt' _ (idx_tctx (proj_paths pjs)) _
        true (pctx_mflag K' true)).
      - by apply share_place_wp.
      - rewrite fill_app -share_fill -(proj_place_pctx _ _ _ HcK'). rewrite /share. solve_closed.
      - intros l pm Hpm. rewrite fill_app -share_fill -(pe_ptr_local _ _ HcK'). set v := MLitV (ptr_value l pm).
        eapply typed_instr_incl_l.
        { eapply tctx_incl_trans; [apply tctx_incl_swap|].
          eapply (tctx_incl_frame_l _ _ +[_]).
          eapply tctx_incl_trans; [eapply (tctx_incl_frame_r +[_] +[_]), tctx_ty_to_vplace|].
          eapply tctx_incl_trans; [eapply (tctx_incl_frame_r +[_] +[_]), tctx_vplace_unfold_shr|].
          apply (tctx_vplace_shr_change_q E L v α PHole (OfTy T) (pctx_plug K' (OfTy ty))
            (idx_tctx (proj_paths pjs)) (idx_tctx (proj_paths pjs)) (idx_models (proj_paths pjs))
            (λ zs, (proj_idx_ok (proj_paths pjs) (idx_vals zs) ∧ idx_nonneg zs) ∧
              idx_pxok (proj_paths pjs))
            (λ y zs, o (idx_vals zs) y) (idx_pxok (proj_paths pjs))).
          - by rewrite Hf.
          - by eapply lty_num_receipts_le_of_eq, proj_ctx_nrc.
          - intros ? [_ Hpx] _. eapply lty_wfg_proj_view; [eassumption|exact (idx_pxok_closed _ Hpx)|done..].
          - iIntros (tid zs) "T". iDestruct (idx_tctx_ok with "T") as %?.
            iDestruct (idx_tctx_pxok with "T") as %?. done.
          - intros zs y [[??]?] Ho _. split; [done|]. by eapply proj_ctx_vin.
          - intros ? tid D. iIntros "⧖". by iApply idx_tctx_intro. }
        eapply typed_instr_incl_r.
        { eapply (typed_instr_frame_l E L I _ _ +[_]).
          exact (typed_instr_frame E L I _ _ (idx_tctx (proj_paths pjs)) _ _
            (type_share_shr_root_ctx_instr E L I α K' ty l pm Hpm HS𝔅 Hincl' Alv')). }
        intros ?. eapply tctx_incl_trans; [|apply tctx_incl_swap].
        eapply (tctx_incl_frame_l _ _ +[_]), (tctx_incl_frame_l _ _ +[_]), tctx_incl_resolve_head. }
    intros post [x zs] mask π [Ho Hp].
    rewrite /trans_lower /trans_upper /=. split; [done|]. intros [[Hok Hnn] _].
    rewrite (idx_models_eq _ _ Hok Hnn) (proj_ctx_get _ _ _ _ _ _ _ Hc (idx_vals zs)) //.
  Qed.

  (** The case of [type_read_proj_instr] where the leaf is not unfolded ([prd_shr]): reading a
      [Copy] value inside a leaf [lt] that is shared at [α] without change ([pctx_sleaf E L K α
      lt T lt]: a shared-blocked leaf [ShrBlocked (OfTy T) β], [α ⊑ β], or a
      leaf below a shared reference or in a view), as one read at the address of the place of
      the projection ([proj_place K K' p], after [S (lty_num_skips lt)] steps): a shared reference
      to the hole of [K] is made from the existing shared view while the address of the hole is
      evaluated ([share_place_wp], [type_share_ctx_instr]), viewed and changed along [pjs], the
      place reached is read ([type_read_shr_root_ctx_instr]), and the view is dropped. *)
  Lemma read_proj_shr_instr {𝔄 ℭ 𝔅} E L I p (K: pctx ℭ 𝔄) `{!PctxVRoot K} α (lt: lty ℭ)
      pjs (T: type ℭ) (K': pctx 𝔅 ℭ) (ty: type 𝔅) g s o e :
    proj_ctx pjs T K' ty g s o → pctx_shr_bor_ok K →
    pctx_sleaf E L K α lt T lt →
    lctx_lft_incl E L α (pctx_blft K) → lctx_lft_alive E L (pctx_lft K) →
    Copy ty → lctx_lft_alive E L (ty_lft ty) → lctx_lft_alive E L (pctx_lft (PShr α K')) →
    skips (S (lty_num_skips lt)) (!ᶜ{ty_mty ty} (pe_addr (proj_place K K' p)))%E = e →
    typed_instr E L I (p ◁ₗ pctx_plug K lt +:: idx_tctx (proj_paths pjs)) e
      (λ v, v ◁ᵥ ty +:: p ◁ₗ pctx_plug K lt +:: idx_tctx (proj_paths pjs))
      (λ post '(x -:: zs), λ mask π, o (idx_vals zs) (pctx_get K x.1) ∧
        post (g (idx_vals zs) (pctx_get K x.1) -:: x -:: zs) mask π).
  Proof.
    intros Hc HSℭ Hsl Hincl Alv HCp Alvt Alv' <-. apply typed_instr_vplace_closed=> ? Hwf0 Hpc.
    have HcK : pctx_pclosed (pctx_app K K').
    { apply pctx_pclosed_app. split; [exact (pctx_pclosed_of_wf _ _ Hwf0)|].
      eapply proj_ctx_pclosed; [exact Hc|exact Hpc]. }
    have HcK' : pctx_pclosed K' := proj2 (proj1 (pctx_pclosed_app K K') HcK).
    have ?: Closed [] (pe_addr (proj_place K K' p)).
    { apply pe_addr_closed. rewrite /proj_place pctx_place_closed. by split. }
    have Hf := proj_ctx_fold _ _ _ _ _ _ _ Hc.
    rewrite (proj_place_actx _ _ _ HcK') read_fill -fill_app.
    eapply typed_instr_tr_eq.
    { eapply (type_share_ctx_instr E L I p K α lt T lt _ (idx_tctx (proj_paths pjs)) _
        true (pctx_mflag K' false)).
      - by apply share_place_wp.
      - rewrite fill_app -read_fill -(proj_place_actx _ _ _ HcK'). solve_closed.
      - intros l pm Hpm. rewrite fill_app -read_fill -(pe_addr_local _ _ HcK'). set v := MLitV (ptr_value l pm).
        eapply typed_instr_incl_l.
        { eapply tctx_incl_trans; [apply tctx_incl_swap|].
          eapply (tctx_incl_frame_l _ _ +[_]).
          eapply tctx_incl_trans; [eapply (tctx_incl_frame_r +[_] +[_]), tctx_ty_to_vplace|].
          eapply tctx_incl_trans; [eapply (tctx_incl_frame_r +[_] +[_]), tctx_vplace_unfold_shr|].
          apply (tctx_vplace_shr_change_q E L v α PHole (OfTy T) (pctx_plug K' (OfTy ty))
            (idx_tctx (proj_paths pjs)) (idx_tctx (proj_paths pjs)) (idx_models (proj_paths pjs))
            (λ zs, (proj_idx_ok (proj_paths pjs) (idx_vals zs) ∧ idx_nonneg zs) ∧
              idx_pxok (proj_paths pjs))
            (λ y zs, o (idx_vals zs) y) (idx_pxok (proj_paths pjs))).
          - by rewrite Hf.
          - by eapply lty_num_receipts_le_of_eq, proj_ctx_nrc.
          - intros ? [_ Hpx] _. eapply lty_wfg_proj_view; [eassumption|exact (idx_pxok_closed _ Hpx)|done..].
          - iIntros (tid zs) "T". iDestruct (idx_tctx_ok with "T") as %?.
            iDestruct (idx_tctx_pxok with "T") as %?. done.
          - intros zs y [[??]?] Ho _. split; [done|]. by eapply proj_ctx_vin.
          - intros ? tid D. iIntros "⧖". by iApply idx_tctx_intro. }
        eapply typed_instr_incl_r.
        { eapply (typed_instr_frame_l E L I _ _ +[_]).
          exact (typed_instr_frame E L I _ _ (idx_tctx (proj_paths pjs)) _ _
            (type_read_shr_root_ctx_instr E L I α K' ty l pm HCp Alv' Alvt)). }
        intros ?. eapply tctx_incl_trans; [|apply tctx_incl_swap].
        eapply (tctx_incl_frame_l _ _ +[_]), (tctx_incl_frame_l _ _ +[_]), tctx_incl_resolve_head. }
    intros post [x zs] mask π [Ho Hp].
    rewrite /trans_lower /trans_upper /=. split; [done|]. intros [[Hok Hnn] _].
    rewrite (idx_models_eq _ _ Hok Hnn) (proj_ctx_get _ _ _ _ _ _ _ Hc (idx_vals zs)) //.
  Qed.

  (** The read of a [Copy] value inside a shared-blocked compound place [ShrBlocked lt β] below
      no shared reference and no resolved unique borrow (also with unfolded boxes and unions and
      nested unique borrows, [lty_ushrin]), through its shared view at [α ⊑ β], as
      [read_proj_shr_instr]: the value read is the projection of the shared value that the node
      keeps, related to the value of the place by [prfn_sval] (the bytes of the pointees of the
      boxes and the chunks of the unions are the current ones). *)
  Lemma type_read_proj_ushrblk_instr {𝔄 ℭ 𝔅} `{!Sized ℭ} E L I p (K: pctx ℭ 𝔄) `{!PctxNoShr K}
      `{!PctxVRoot K} (lt: lty ℭ) β α pjs (K': pctx 𝔅 ℭ) (ty: type 𝔅) g s o e :
    proj_ctx pjs (lty_fold lt) K' ty g s o → lty_ofty lt = false →
    lctx_lft_incl E L α β → lctx_lft_alive E L (pctx_lft K) →
    Copy ty → lctx_lft_alive E L (ty_lft ty) → lctx_lft_alive E L (pctx_lft (PShr α K')) →
    skips 1 (!ᶜ{ty_mty ty} (pe_addr (proj_place K K' p)))%E = e →
    typed_instr E L I (p ◁ₗ pctx_plug K (ShrBlocked lt β) +:: idx_tctx (proj_paths pjs)) e
      (λ v, v ◁ᵥ ty +:: p ◁ₗ pctx_plug K (ShrBlocked lt β) +:: idx_tctx (proj_paths pjs))
      (λ post '(x -:: zs), λ mask π,
        ∀ y, prfn_sval (lty_rfn lt (pctx_get K x.1) x.2 (pctx_vpath K)) y →
          o (idx_vals zs) y ∧ post (g (idx_vals zs) y -:: x -:: zs) mask π).
  Proof.
    intros Hc Hn Inclα Alv HCp Alvt Alv' <-. apply typed_instr_vplace_closed=> ? Hwf0 Hpc.
    have HcK : pctx_pclosed (pctx_app K K').
    { apply pctx_pclosed_app. split; [exact (pctx_pclosed_of_wf _ _ Hwf0)|].
      eapply proj_ctx_pclosed; [exact Hc|exact Hpc]. }
    have HcK' : pctx_pclosed K' := proj2 (proj1 (pctx_pclosed_app K K') HcK).
    have ?: Closed [] (pe_addr (proj_place K K' p)).
    { apply pe_addr_closed. rewrite /proj_place pctx_place_closed. by split. }
    have Hf := proj_ctx_fold _ _ _ _ _ _ _ Hc.
    have Hpe : pe_addr (proj_place K K' p) =
      fill (pctx_actx K' ++ [pe_check_ctx]) (pe_eval true false (pctx_place K (PEVal p))).
    { by rewrite (proj_place_actx _ _ _ HcK') (pctx_mflag_sized K'). }
    rewrite Hpe read_fill -fill_app.
    eapply typed_instr_tr_eq.
    { eapply (type_share_ctx_u_instr E L I p K α (ShrBlocked lt β) (ShrBlocked lt β) 0
        (idx_tctx (proj_paths pjs)) _ true).
      - by apply type_share_vplace_noshr_shrblk_ucpd.
      - rewrite fill_app -read_fill -Hpe. solve_closed.
      - intros l pm Hpm. rewrite fill_app -read_fill -(pe_addr_local _ _ HcK'). set v := MLitV (ptr_value l pm).
        eapply typed_instr_incl_l.
        { eapply tctx_incl_trans; [apply tctx_incl_swap|].
          eapply (tctx_incl_frame_l _ _ +[_]).
          eapply tctx_incl_trans; [eapply (tctx_incl_frame_r +[_] +[_]), tctx_ty_to_vplace|].
          eapply tctx_incl_trans; [eapply (tctx_incl_frame_r +[_] +[_]), tctx_vplace_unfold_shr|].
          apply (tctx_vplace_shr_change_q E L v α PHole (OfTy (lty_fold lt)) (pctx_plug K' (OfTy ty))
            (idx_tctx (proj_paths pjs)) (idx_tctx (proj_paths pjs)) (idx_models (proj_paths pjs))
            (λ zs, (proj_idx_ok (proj_paths pjs) (idx_vals zs) ∧ idx_nonneg zs) ∧
              idx_pxok (proj_paths pjs))
            (λ y zs, o (idx_vals zs) y) (idx_pxok (proj_paths pjs))).
          - by rewrite Hf.
          - by eapply lty_num_receipts_le_of_eq, proj_ctx_nrc.
          - intros ? [_ Hpx] _. eapply lty_wfg_proj_view; [eassumption|exact (idx_pxok_closed _ Hpx)|done..].
          - iIntros (tid zs) "T". iDestruct (idx_tctx_ok with "T") as %?.
            iDestruct (idx_tctx_pxok with "T") as %?. done.
          - intros zs y [[??]?] Ho _. split; [done|]. by eapply proj_ctx_vin.
          - intros ? tid D. iIntros "⧖". by iApply idx_tctx_intro. }
        eapply typed_instr_incl_r.
        { eapply (typed_instr_frame_l E L I _ _ +[_]).
          exact (typed_instr_frame E L I _ _ (idx_tctx (proj_paths pjs)) _ _
            (type_read_shr_root_ctx_sized_instr E L I α K' ty l pm HCp Alv' Alvt)). }
        intros ?. eapply tctx_incl_trans; [|apply tctx_incl_swap].
        eapply (tctx_incl_frame_l _ _ +[_]), (tctx_incl_frame_l _ _ +[_]), tctx_incl_resolve_head. }
    intros post [x zs] mask π Hp y Hy. destruct (Hp y Hy) as [Ho Hp'].
    rewrite /trans_lower /trans_upper /=. split; [done|]. intros [[Hok Hnn] _].
    rewrite (idx_models_eq _ _ Hok Hnn) (proj_ctx_get _ _ _ _ _ _ _ Hc (idx_vals zs)) //.
  Qed.
  (** The share of a subplace inside a shared-blocked compound place [ShrBlocked lt β] below no
      shared reference and no resolved unique borrow (also with unfolded boxes and unions and
      nested unique borrows), through its shared view at [α ⊑ β], as [type_share_proj_instr]:
      the new reference is at the projection of the shared value that the node keeps, related
      to the value of the place by [prfn_sval]; the place does not change. *)
  Lemma type_share_proj_ushrblk_instr {𝔄 ℭ 𝔅} `{!Sized ℭ} E L I p (K: pctx ℭ 𝔄) `{!PctxNoShr K}
      `{!PctxVRoot K} (lt: lty ℭ) β α pjs (K': pctx 𝔅 ℭ) (ty: type 𝔅) g s o e :
    proj_ctx pjs (lty_fold lt) K' ty g s o → pctx_shr_bor_ok (PShr α K') →
    lty_ofty lt = false → lctx_lft_incl E L α β → lctx_lft_alive E L (pctx_lft K) →
    lctx_lft_incl E L α (pctx_blft (PShr α K')) →
    lctx_lft_alive E L (pctx_lft (PShr α K')) →
    skips 1 (&ˢ (pe_ptr (proj_place K K' p)))%E = e →
    typed_instr E L I (p ◁ₗ pctx_plug K (ShrBlocked lt β) +:: idx_tctx (proj_paths pjs)) e
      (λ v, v ◁ᵥ &shr{α} ty +:: p ◁ₗ pctx_plug K (ShrBlocked lt β) +:: idx_tctx (proj_paths pjs))
      (λ post '(x -:: zs), λ mask π,
        ∀ y, prfn_sval (lty_rfn lt (pctx_get K x.1) x.2 (pctx_vpath K)) y →
          o (idx_vals zs) y ∧
          post ((pctx_vloc (PShr α K') (lty_size (OfTy ty))
                  (pctx_vloc K (lty_size (ShrBlocked lt β)) x.1, y),
                g (idx_vals zs) y) -:: x -:: zs) mask π).
  Proof.
    intros Hc HS𝔅 Hn Inclα Alv Hincl' Alv' <-. apply typed_instr_vplace_closed=> ? Hwf0 Hpc.
    have HcK : pctx_pclosed (pctx_app K K').
    { apply pctx_pclosed_app. split; [exact (pctx_pclosed_of_wf _ _ Hwf0)|].
      eapply proj_ctx_pclosed; [exact Hc|exact Hpc]. }
    have HcK' : pctx_pclosed K' := proj2 (proj1 (pctx_pclosed_app K K') HcK).
    have ?: Closed [] (pe_ptr (proj_place K K' p)).
    { apply pe_ptr_closed. rewrite /proj_place pctx_place_closed. by split. }
    have Hf := proj_ctx_fold _ _ _ _ _ _ _ Hc.
    have Hpe : pe_ptr (proj_place K K' p) =
      fill (pctx_pctx K' ++ [ProjCtx 0]) (pe_eval true false (pctx_place K (PEVal p))).
    { rewrite (proj_place_pctx _ _ _ HcK'). destruct (pctx_mflag K' true); [|done]. rewrite /pe_eval pe_place_thin //.
      apply pctx_place_kind_thin; [done|apply syn_kind_sized, sized]. }
    rewrite Hpe share_fill -fill_app.
    eapply typed_instr_tr_eq.
    { eapply (type_share_ctx_u_instr E L I p K α (ShrBlocked lt β) (ShrBlocked lt β) 0
        (idx_tctx (proj_paths pjs)) _ true).
      - by apply type_share_vplace_noshr_shrblk_ucpd.
      - rewrite fill_app -share_fill -Hpe. rewrite /share. solve_closed.
      - intros l pm Hpm. rewrite fill_app -share_fill -(pe_ptr_local _ _ HcK'). set v := MLitV (ptr_value l pm).
        have Hv : pe_tres true false l PMThin = pe_tres true (pctx_mflag K' true) l pm.
        { have ->: pm = PMThin; [|by rewrite pe_tres_thin].
          apply pm_kind_thin. rewrite Hpm. by apply syn_kind_sized. }
        rewrite Hv.
        eapply typed_instr_incl_l.
        { eapply tctx_incl_trans; [apply tctx_incl_swap|].
          eapply (tctx_incl_frame_l _ _ +[_]).
          eapply tctx_incl_trans; [eapply (tctx_incl_frame_r +[_] +[_]), tctx_ty_to_vplace|].
          eapply tctx_incl_trans; [eapply (tctx_incl_frame_r +[_] +[_]), tctx_vplace_unfold_shr|].
          apply (tctx_vplace_shr_change_q E L v α PHole (OfTy (lty_fold lt)) (pctx_plug K' (OfTy ty))
            (idx_tctx (proj_paths pjs)) (idx_tctx (proj_paths pjs)) (idx_models (proj_paths pjs))
            (λ zs, (proj_idx_ok (proj_paths pjs) (idx_vals zs) ∧ idx_nonneg zs) ∧
              idx_pxok (proj_paths pjs))
            (λ y zs, o (idx_vals zs) y) (idx_pxok (proj_paths pjs))).
          - by rewrite Hf.
          - by eapply lty_num_receipts_le_of_eq, proj_ctx_nrc.
          - intros ? [_ Hpx] _. eapply lty_wfg_proj_view; [eassumption|exact (idx_pxok_closed _ Hpx)|done..].
          - iIntros (tid zs) "T". iDestruct (idx_tctx_ok with "T") as %?.
            iDestruct (idx_tctx_pxok with "T") as %?. done.
          - intros zs y [[??]?] Ho _. split; [done|]. by eapply proj_ctx_vin.
          - intros ? tid D. iIntros "⧖". by iApply idx_tctx_intro. }
        eapply typed_instr_incl_r.
        { eapply (typed_instr_frame_l E L I _ _ +[_]).
          exact (typed_instr_frame E L I _ _ (idx_tctx (proj_paths pjs)) _ _
            (type_share_shr_root_ctx_instr E L I α K' ty l pm Hpm HS𝔅 Hincl' Alv')). }
        intros ?. eapply tctx_incl_trans; [|apply tctx_incl_swap].
        eapply (tctx_incl_frame_l _ _ +[_]), (tctx_incl_frame_l _ _ +[_]), tctx_incl_resolve_head. }
    intros post [x zs] mask π Hp y Hy. destruct (Hp y Hy) as [Ho Hp'].
    rewrite /trans_lower /trans_upper /=. split; [done|]. intros [[Hok Hnn] _].
    rewrite (idx_models_eq _ _ Hok Hnn) (proj_ctx_get _ _ _ _ _ _ _ Hc (idx_vals zs)) //.
  Qed.

  (** *** Exact reads and shares through a shared-blocked compound place

      [pctx_agree K y x]: the values [y] and [x] agree along [K]: the same locations of the
      pointers on the way to the hole and the same value at the hole (and the same values
      below other steps than fields and pointers). *)
  Fixpoint pctx_agree {𝔅 𝔄} (K: pctx 𝔅 𝔄) : ~~𝔄 → ~~𝔄 → Prop :=
    match K in pctx 𝔅 𝔄 return ~~𝔄 → ~~𝔄 → Prop with
    | PHole => λ y x, y = x
    | GPField _ _ _ K _ => λ y x, pctx_agree K (phd (psepr y)) (phd (psepr x))
    | GPOwn _ _ K => λ y x, y.1.1 = x.1.1 ∧ pctx_agree K y.2 x.2
    | PShr _ K => λ y x, y.1 = x.1 ∧ pctx_agree K y.2 x.2
    | PUniq _ K | PResUniq _ K => λ y x, uniq_bor_thin_ptr y = uniq_bor_thin_ptr x ∧
        pctx_agree K (uniq_bor_current y) (uniq_bor_current x)
    | _ => λ y x, y = x
    end.

  Lemma pctx_agree_refl {𝔅 𝔄} (K: pctx 𝔅 𝔄) x : pctx_agree K x x.
  Proof. induction K; simpl; auto. Qed.

  (** [vmagree y x]: the values [y] and [x] have the same metadata at their structs (on which
      the offsets of the fields depend, [struct_goffset]), through the fields of their structs,
      the elements of their slices and the referents of their pointers. *)
  Fixpoint vmagree {𝔄} : ~~𝔄 → ~~𝔄 → Prop :=
    match 𝔄 return ~~𝔄 → ~~𝔄 → Prop with
    | uniq_borₛ 𝔅 => λ y x,
        match y, x with (_, y0, _, _, _, _), (_, x0, _, _, _, _) => vmagree y0 x0 end
    | boxₛ 𝔅 => λ y x, vmagree y.2 x.2
    | at_thin_ptrₛ 𝔅 => λ y x, vmagree y.2 x.2
    | gstructₛ L u 𝔅l => λ y x, syn_pmeta (𝔄:=gstructₛ L u 𝔅l) y = syn_pmeta x ∧
        (fix go (𝔅l: list syn_type) : plist (~~) 𝔅l → plist (~~) 𝔅l → Prop :=
           match 𝔅l return plist (~~) 𝔅l → plist (~~) 𝔅l → Prop with
           | [] => λ _ _, True
           | 𝔅 :: 𝔅l' => λ ys xs, vmagree (phd ys) (phd xs) ∧ go 𝔅l' (ptl ys) (ptl xs)
           end) 𝔅l y x
    | sliceₛ 𝔅 => λ ys xs, Forall2 (λ y x, vmagree y x) ys xs
    | _ => λ _ _, True
    end.

  Fixpoint vmagrees {𝔅l} : plist (~~) 𝔅l → plist (~~) 𝔅l → Prop :=
    match 𝔅l return plist (~~) 𝔅l → plist (~~) 𝔅l → Prop with
    | [] => λ _ _, True
    | 𝔅 :: 𝔅l' => λ ys xs, vmagree (phd ys) (phd xs) ∧ vmagrees (ptl ys) (ptl xs)
    end.

  Lemma vmagree_struct {𝔅l} L u (y x: ~~(gstructₛ L u 𝔅l)) :
    vmagree y x ↔ syn_pmeta y = syn_pmeta x ∧ vmagrees y x.
  Proof.
    cbn [vmagree]. f_equiv. revert y x. induction 𝔅l as [|𝔅 𝔅l IH]; intros y x; [done|].
    simpl. f_equiv. apply IH.
  Qed.

  Lemma vmagrees_sepr {𝔄lb 𝔅l} (y x: plist (~~) (𝔄lb ++ 𝔅l)) :
    vmagrees y x → vmagrees (psepr y) (psepr x).
  Proof.
    induction 𝔄lb as [|𝔄 𝔄lb IH]; [done|]. destruct y as [y0 y], x as [x0 x].
    intros [_ H]. by apply IH.
  Qed.

  Lemma vmagree_refl {𝔄} (x: ~~𝔄) : vmagree x x.
  Proof.
    move: 𝔄 x. fix FIX 1. move=> 𝔄 x. destruct 𝔄; cbn [vmagree]; try done; try apply FIX.
    - by destruct x as [[[[[??]?]?]?]?].
    - split; [done|]. revert x. induction l as [|𝔅 𝔅l IH]; intros x; [done|].
      split; [apply FIX|apply IH].
    - induction x as [|x0 x IH]; constructor; [apply FIX|apply IH].
  Qed.

  Lemma vmagree_trans {𝔄} (z y x: ~~𝔄) : vmagree z y → vmagree y x → vmagree z x.
  Proof.
    move: 𝔄 z y x. fix FIX 1. move=> 𝔄 z y x. destruct 𝔄; cbn [vmagree]; try done; try apply FIX.
    - destruct z as [[[[[??]?]?]?]?], y as [[[[[??]?]?]?]?], x as [[[[[??]?]?]?]?]. apply FIX.
    - intros [Hp1 H1] [Hp2 H2]. split; [by rewrite Hp1 Hp2|]. clear Hp1 Hp2. revert z y x H1 H2.
      induction l as [|𝔅 𝔅l IH]; intros z y x; [done|].
      intros [Ha1 Hb1] [Ha2 Hb2]. split; [by eapply FIX|by eapply IH].
    - intros H1 H2. revert x H2. induction H1 as [|z0 y0 z y Hzy _ IH]; intros x H2;
        inversion H2; subst; constructor; [by eapply FIX|by apply IH].
  Qed.

  (** A shared value of a refinement agrees with its witness. *)
  Lemma prfn_sval_vmagree {𝔄} (r: prfn 𝔄) y : prfn_sval r y → vmagree y (prfn_wit r).
  Proof.
    move: 𝔄 r y. fix FIX 1. move=> 𝔄 r y.
    destruct r as [lr|r]; [rewrite prfn_sval_inl prfn_wit_inl; intros ->; apply vmagree_refl|].
    destruct 𝔄; cbn [prfn_sval prfn_wit vmagree]; try (destruct r; fail); try done.
    - destruct r as [[l' r'] ξi], y as [[[[[l y0] ξ] ?] ?] ?]. intros (_ & H & _). by apply FIX.
    - intros Hs. split.
      { have := prfn_sval_pmeta (𝔄:=gstructₛ s b l) (inr r) y Hs. by rewrite /prfn_pmeta. }
      revert r y Hs. induction l as [|𝔅 𝔅l IH]; intros rs ys; [done|].
      destruct rs as [r rs], ys as [y ys]. intros [H1 H2]. split; [by apply FIX|by apply IH].
    - intros Hs. induction Hs as [|r0 y0 rs ys H _ IH]; constructor; [by apply FIX|done].
    - destruct r as [[l' bs] r']. intros [_ H]. by apply FIX.
  Qed.

  (** The elements of a part seen as an array. *)
  Lemma arr_split_wit {𝔄 k} (r: prfn (arrayₛ k 𝔄)) :
    prfn_wit <$> arr_split r = array_to_list (prfn_wit r).
  Proof.
    destruct r as [[x|x₀ f fb]|rs]; cbn [arr_split prfn_wit].
    - rewrite -list_fmap_compose (list_fmap_ext _ id); [apply list_fmap_id|].
      intros ??. by rewrite /= prfn_wit_in.
    - apply list_eq=> j. rewrite list_lookup_fmap list_lookup_imap /=.
      destruct (array_to_list x₀ !! j); simpl; [by rewrite prfn_wit_inl|done].
    - rewrite array_to_list_parray /= parray_to_list_pmap //.
  Qed.

  Lemma pmap_wit_in {𝔅l} (x: plist (~~) 𝔅l) :
    pmap (λ _ r', prfn_wit r') (pmap (G:=λ 𝔅, prfn 𝔅) (λ _ y, inl (PlaceIn y)) x) = x.
  Proof.
    induction 𝔅l as [|𝔅 𝔅l IH]; [by destruct x|]. destruct x as [y x]. simpl.
    by rewrite prfn_wit_in IH.
  Qed.

  Lemma vmagrees_parray_set {𝔄} n (xs: plist (~~) (replicate n 𝔄)) ws :
    Forall2 (λ w x, vmagree w x) ws (parray_to_list xs) → vmagrees (parray_set n xs ws) xs.
  Proof.
    revert xs ws. induction n as [|n IH]; intros xs ws; [done|]. destruct xs as [x xs].
    rewrite parray_to_list_cons. intros H. inversion H as [|w x' ws' xs' Hw Hws]; subst.
    split; [done|]. by apply IH.
  Qed.

  Lemma vmagrees_parray {𝔄} n (ys xs: plist (~~) (replicate n 𝔄)) :
    vmagrees ys xs → Forall2 (λ y x, vmagree y x) (parray_to_list ys) (parray_to_list xs).
  Proof.
    revert ys xs. induction n as [|n IH]; intros ys xs; [constructor|].
    destruct ys as [y ys], xs as [x xs]. rewrite !parray_to_list_cons. intros [H1 H2].
    constructor; [done|by apply IH].
  Qed.

  (** The witness of the refinement of a well-formed place outside views agrees with its
      value (the refinements have the metadata of the values, [lty_wfg_pmok]; the parts of
      split slices are structured, [lty_wfg_sshape]). *)
  Lemma lty_rfn_wit_vmagree {𝔄} (lt: lty 𝔄) s :
    wp_view s = false → lty_wfg s lt → ∀ x ζm q, vmagree (prfn_wit (lty_rfn lt x ζm q)) x.
  Proof.
    revert s.
    induction 𝔄, lt as [𝔄 ty| |𝔄 lt κ IH|𝔄 n lt IH|𝔄l L u lts IH|𝔄 ltc α IHc|𝔄l EL tyl i lt IH|
      𝔄 lt κ IH| |𝔄 lt κ IH| |𝔄 lte IHe|𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2|𝔄 n ? ty lt IH|𝔄l UL tyl lts IH|
      𝔄 lto tyo κo κlo IHo| |Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX] using lty_ind';
      intros s Hv Hw x ζm q;
      try (cbn [lty_rfn]; rewrite ?prfn_wit_in; apply vmagree_refl); try (cbn [lty_rfn]; done).
    - (* UniqBlocked *) cbn [lty_rfn]. rewrite prfn_wit_inl blk_rfn_wit. apply vmagree_refl.
    - (* UniqLty *)
      destruct Hw as (_ & _ & _ & Hw). destruct x as [[[[[l x0] ξ] ?] ?] ?].
      cbn [lty_rfn prfn_wit vmagree]. eapply IH; [|exact Hw]. by rewrite /= Hv.
    - (* OwnPtrLty *)
      destruct Hw as (_ & _ & _ & Hw). cbn [lty_rfn prfn_wit vmagree]. eapply IH; [|exact Hw]. by rewrite /= Hv.
    - (* GStructLty *)
      have Hpm := lty_rfn_pmeta (GStructLty L u lts) x ζm q (lty_wfg_pmok _ _ Hv Hw).
      apply vmagree_struct. split; [exact Hpm|]. rewrite lty_rfn_struct. cbn [prfn_wit].
      rewrite lty_wfg_struct in Hw. destruct Hw as (_ & _ & _ & _ & _ & Hw).
      clear Hpm. generalize 0%nat as j. revert x.
      induction IH as [|𝔅 𝔅l lt lts Hlt _ IH']; intros x j; [done|].
      destruct x as [y x]. destruct Hw as [Hw1 Hw2]. rewrite fields_rfn_cons /=.
      split; [eapply Hlt; [|exact Hw1]; by rewrite /= Hv|by apply IH'].
    - (* ShrBlocked *)
      destruct Hw as (_ & _ & _ & _ & Hw). eapply IHc; [|exact Hw]. by rewrite /= Hv.
    - (* ResUniqLty *)
      destruct Hw as (_ & _ & _ & Hw). destruct x as [[[[[l x0] ξ] ?] ?] ?].
      cbn [lty_rfn prfn_wit vmagree]. eapply IH; [|exact Hw]. by rewrite /= Hv.
    - (* SliceLty *)
      destruct Hw as (_ & _ & _ & _ & Hw & _). cbn [lty_rfn prfn_wit vmagree].
      apply Forall2_lookup=> j. rewrite list_lookup_fmap list_lookup_imap.
      destruct (x !! j) as [i|] eqn:Ej; rewrite Ej /=; constructor.
      eapply IHe; [|exact Hw]. by rewrite /= Hv.
    - (* ArrayLty *)
      destruct Hw as (_ & _ & _ & _ & Hw). cbn [lty_rfn prfn_wit vmagree].
      rewrite fmap_app -{3}(take_drop n x). apply Forall2_app.
      + apply Forall2_lookup=> j. rewrite list_lookup_fmap list_lookup_imap.
        destruct (take n x !! j) as [i|] eqn:Ej; rewrite Ej /=; constructor.
        eapply IH; [|exact Hw]. by rewrite /= Hv.
      + rewrite -list_fmap_compose (list_fmap_ext _ id);
        [rewrite list_fmap_id|intros ??; by rewrite /= prfn_wit_in]. apply (vmagree_refl (𝔄:=sliceₛ _)).
    - (* ConcatLty *)
      destruct Hw as (_ & _ & _ & _ & Hw1 & Hw2).
      have Hs1 : lty_sshape lt1 by eapply lty_wfg_sshape; [| |exact Hw1]; rewrite /= ?Hv.
      have Hs2 : lty_sshape lt2 by eapply lty_wfg_sshape; [| |exact Hw2]; rewrite /= ?Hv.
      have W1 := IH1 (wpos_slice s) ltac:(by rewrite /= Hv) Hw1 (take (px_len px (length x)) x) ζm (fcode 0 ++ q).
      have W2 := IH2 (wpos_slice s) ltac:(by rewrite /= Hv) Hw2 (drop (px_len px (length x)) x) ζm (fcode 1 ++ q).
      rewrite (lty_rfn_sshape lt1) // in W1. rewrite (lty_rfn_sshape lt2) // in W2.
      cbn [lty_rfn prfn_wit vmagree] in W1, W2 |- *. rewrite fmap_app.
      have W := Forall2_app W1 W2. by rewrite take_drop in W.
    - (* AsSliceLty *)
      destruct Hw as (_ & _ & _ & _ & Hw).
      have Hs : lty_sshape lt by eapply lty_wfg_sshape; [| |exact Hw]; rewrite /= ?Hv.
      have Hl := length_lty_rfn_sshape lt (array_to_list x) ζm (fcode 0 ++ q) Hs.
      rewrite length_array_to_list in Hl.
      have W := IH (wpos_slice s) ltac:(by rewrite /= Hv) Hw (array_to_list x) ζm (fcode 0 ++ q).
      rewrite (lty_rfn_sshape lt) // in W. cbn [prfn_wit vmagree] in W.
      apply vmagree_struct. split; [done|]. cbn [lty_rfn prfn_wit].
      rewrite pmap_parray_set //.
      rewrite pmap_wit_in.
      apply vmagrees_parray_set. by rewrite -array_to_list_parray.
    - (* OpenedLty *)
      destruct Hw as (_ & _ & _ & _ & _ & _ & Hw). eapply IHo; [|exact Hw]. by rewrite /= Hv.
    - (* AsArrayLty *)
      destruct Hw as (_ & _ & _ & Hk & _ & Hw). cbn [lty_rfn prfn_wit vmagree]. rewrite /arr_rfn.
      case_decide as Hl; last first.
      { rewrite -list_fmap_compose (list_fmap_ext _ id);
        [rewrite list_fmap_id|intros ??; by rewrite /= prfn_wit_in]. apply (vmagree_refl (𝔄:=sliceₛ _)). }
      rewrite arr_split_wit.
      have W := IHa (wpos_child s (uk_in (wp_uk s))) ltac:(by rewrite /= Hv) Hw (parray_set ka wa x) ζm (fcode 0 ++ q).
      apply vmagree_struct in W as [_ W]. apply vmagrees_parray in W.
      rewrite parray_to_list_set in W; [|done]. by rewrite array_to_list_parray.
    - (* SliceAtLty *)
      destruct Hw as (_ & _ & _ & _ & HwS & _ & HwX). cbn [lty_rfn prfn_wit vmagree].
      apply Forall2_lookup=> j. rewrite list_lookup_fmap list_lookup_imap.
      destruct (x !! j) as [i|] eqn:Ej; rewrite Ej /=; constructor.
      case_decide; [eapply IHX; [|exact HwX]|eapply IHS; [|exact HwS]]; by rewrite /= Hv.
  Qed.

  (** Values that agree along [K] ([pctx_agree]), with the same metadata at their structs
      ([vmagree]), have the same location of the hole. *)
  Lemma pctx_agree_thin_ptr {𝔅 𝔄} (K: pctx 𝔅 𝔄) n y x l :
    pctx_agree K y x → vmagree y x → pctx_thin_ptr K n y l = pctx_thin_ptr K n x l.
  Proof.
    revert l. induction K; with_strategy opaque [syn_pmeta] simpl; try (intros ? -> _; done).
    - intros l H Hm. apply vmagree_struct in Hm as [Hpm Hm]. rewrite Hpm. apply IHK; [done|].
      by apply vmagrees_sepr in Hm as [? _].
    - intros l [-> H] Hm. by apply IHK.
    - intros l [-> H] Hm. apply IHK; [done|]. move: Hm.
      destruct y as [[[[[??]?]?]?]?], x as [[[[[??]?]?]?]?]. done.
    - intros l [-> H] Hm. by apply IHK.
    - intros l [-> H] Hm. apply IHK; [done|]. move: Hm.
      destruct y as [[[[[??]?]?]?]?], x as [[[[[??]?]?]?]?]. done.
  Qed.

  (** The projection functions of [proj_ctx] at values that agree along its context. *)
  Lemma proj_ctx_agree {𝔄 𝔅} pjs (T: type 𝔄) (K: pctx 𝔅 𝔄) ty g s o :
    proj_ctx pjs T K ty g s o → ∀ y x, pctx_agree K y x →
    ∀ ks, g ks y = g ks x ∧ (o ks y ↔ o ks x).
  Proof.
    induction 1; simpl; try (intros y x -> ks; done).
    - intros y x Hy ks. by apply IHproj_ctx.
    - intros y x [_ Hy] ks. by apply IHproj_ctx.
    - intros y x [_ Hy] ks. by apply IHproj_ctx.
    - intros y x [_ Hy] ks. by apply IHproj_ctx.
  Qed.

  (** [lty_sagree lt K']: every shared value of the place [lt] ([prfn_sval] of its refinement)
      agrees with its value along [K'] ([pctx_agree]): the parts of [lt] on the way to the hole
      of [K'] and at it have no nested unique borrow with a structured refinement and no
      unfolded union, except as pointers on the way (a unique borrow's location and current
      value are those of the place). An exactly shareable sized place agrees along any
      context ([lty_sagree_shrin]). *)
  Definition lty_sagree {ℭ 𝔅} (lt: lty ℭ) (K': pctx 𝔅 ℭ) : Prop :=
    ∀ x ζm q y, prfn_sval (lty_rfn lt x ζm q) y → pctx_agree K' y x.

  Lemma lty_sagree_shrin {ℭ 𝔅} (lt: lty ℭ) (K': pctx 𝔅 ℭ) :
    lty_shrin lt → syn_sized ℭ → lty_sagree lt K'.
  Proof.
    intros Hs Hz x ζm q y Hy.
    have He : ∀ 𝔇, ℭ = sliceₛ 𝔇 → syn_sized 𝔇 by intros ? ->; apply syn_sized_slice in Hz.
    rewrite (lty_rfn_sval_exact lt Hs (or_introl Hz) He _ _ _ _ Hy). apply pctx_agree_refl.
  Qed.

  (** The exact read inside a shared-blocked compound place, as [type_read_proj_ushrblk_instr],
      when the shared values of the place agree with its value along the projection
      ([lty_sagree]; e.g. a field beside an unfolded unique borrow, or through it): the value
      read is the projection of the value of the place. *)
  Lemma type_read_proj_ushrblk_exact_instr {𝔄 ℭ 𝔅} `{!Sized ℭ} E L I p (K: pctx ℭ 𝔄)
      `{!PctxNoShr K} `{!PctxVRoot K} (lt: lty ℭ) β α pjs (K': pctx 𝔅 ℭ) (ty: type 𝔅) g s o e :
    proj_ctx pjs (lty_fold lt) K' ty g s o → lty_sagree lt K' →
    lty_ofty lt = false →
    lctx_lft_incl E L α β → lctx_lft_alive E L (pctx_lft K) →
    Copy ty → lctx_lft_alive E L (ty_lft ty) → lctx_lft_alive E L (pctx_lft (PShr α K')) →
    skips 1 (!ᶜ{ty_mty ty} (pe_addr (proj_place K K' p)))%E = e →
    typed_instr E L I (p ◁ₗ pctx_plug K (ShrBlocked lt β) +:: idx_tctx (proj_paths pjs)) e
      (λ v, v ◁ᵥ ty +:: p ◁ₗ pctx_plug K (ShrBlocked lt β) +:: idx_tctx (proj_paths pjs))
      (λ post '(x -:: zs), λ mask π, o (idx_vals zs) (pctx_get K x.1) ∧
        post (g (idx_vals zs) (pctx_get K x.1) -:: x -:: zs) mask π).
  Proof.
    intros Hc Ha Hn Inclα Alv HCp Alvt Alv' He. eapply typed_instr_tr_eq.
    { by eapply (type_read_proj_ushrblk_instr E L I p K lt β α pjs K' ty g s o e). }
    intros post [x zs] mask π [Ho Hp] y Hy.
    destruct (proj_ctx_agree _ _ _ _ _ _ _ Hc _ _ (Ha _ _ _ _ Hy) (idx_vals zs)) as [-> Hoe].
    by rewrite Hoe.
  Qed.

  (** The exact share of a subplace inside a shared-blocked compound place, as
      [type_share_proj_ushrblk_instr], when the shared values of the place agree with its value
      along the projection ([lty_sagree]): the new reference is at the projection of the value
      of the place. *)
  Lemma type_share_proj_ushrblk_exact_instr {𝔄 ℭ 𝔅} `{!Sized ℭ} E L I p (K: pctx ℭ 𝔄)
      `{!PctxNoShr K} `{!PctxVRoot K} (lt: lty ℭ) β α pjs (K': pctx 𝔅 ℭ) (ty: type 𝔅) g s o e :
    proj_ctx pjs (lty_fold lt) K' ty g s o → lty_sagree lt K' → pctx_shr_bor_ok (PShr α K') →
    lty_ofty lt = false → lctx_lft_incl E L α β →
    lctx_lft_alive E L (pctx_lft K) →
    lctx_lft_incl E L α (pctx_blft (PShr α K')) →
    lctx_lft_alive E L (pctx_lft (PShr α K')) →
    skips 1 (&ˢ (pe_ptr (proj_place K K' p)))%E = e →
    typed_instr E L I (p ◁ₗ pctx_plug K (ShrBlocked lt β) +:: idx_tctx (proj_paths pjs)) e
      (λ v, v ◁ᵥ &shr{α} ty +:: p ◁ₗ pctx_plug K (ShrBlocked lt β) +:: idx_tctx (proj_paths pjs))
      (λ post '(x -:: zs), λ mask π, o (idx_vals zs) (pctx_get K x.1) ∧
        post ((pctx_vloc (PShr α K') (lty_size (OfTy ty))
                (pctx_vloc K (lty_size (ShrBlocked lt β)) x.1, pctx_get K x.1),
              g (idx_vals zs) (pctx_get K x.1)) -:: x -:: zs) mask π).
  Proof.
    intros Hc Ha HS Hn Inclα Alv Hincl' Alv' He.
    apply typed_instr_vplace_closed=> _ Hwf0 _.
    (* The contents of the shared-blocked node are well-formed outside views. *)
    have Hw := lty_wf_plug K _ Hwf0. destruct Hw as (_ & _ & _ & _ & Hw).
    have Hv : wp_view (pctx_pos K) = false.
    { apply pctx_gpos_view; [done|done]. }
    eapply typed_instr_tr_eq.
    { by eapply (type_share_proj_ushrblk_instr E L I p K lt β α pjs K' ty g s o e). }
    intros post [x zs] mask π [Ho Hp] y Hy. have Hag := Ha _ _ _ _ Hy.
    have Hm : vmagree y (pctx_get K x.1).
    { eapply vmagree_trans; [by apply prfn_sval_vmagree|].
      eapply lty_rfn_wit_vmagree; [|exact Hw]. by rewrite /= Hv. }
    destruct (proj_ctx_agree _ _ _ _ _ _ _ Hc _ _ Hag (idx_vals zs)) as [-> Hoe].
    rewrite /pctx_vloc /= (pctx_agree_thin_ptr _ _ _ _ _ Hag Hm). by rewrite Hoe.
  Qed.

End proj_whole.

(** ** Read (a copy), by the case of the leaf *)

Section proj_read.
  Context `{!typeG Σ}.

  (** [proj_rd E L K lt pjs T K' ty g o m c]: how the read of [type_read_proj_instr] reaches the
      place [K'[OfTy ty]] at the projections [pjs] of the leaf [lt] (of type [T]) at the hole of
      [K]; [g] and [o] as in [proj_ctx]; [m x x'] relates the value [x] of the place before the
      read to the value [x'] after it; [c] is the number of leading [Skip]s the read needs.
      - [prd_unf]: an unblocked leaf [OfTy T] that [proj_unf] unfolds along [pjs] (ghost unfold,
        the read, ghost fold back; [m] is [pctx_meq K' K]: the metadata of the unfolded unique
        borrows and boxes may change).
      - [prd_shr]: a leaf that is shared at some [α] without change ([pctx_sleaf E L K α lt T
        lt]: a shared-blocked leaf [ShrBlocked (OfTy T) β] with [α ⊑ β], a leaf
        below a shared reference or in a view), read through its shared view along [pjs]
        ([proj_ctx]); the place is not unfolded and its value does not change. *)
  Inductive proj_rd (E: elctx) (L: llctx) {𝔄 ℭ} (K: pctx ℭ 𝔄) : lty ℭ → list proj → type ℭ →
      ∀ {𝔅}, pctx 𝔅 ℭ → type 𝔅 → (list nat → ~~ℭ → ~~𝔅) → (list nat → ~~ℭ → Prop) →
      (~~𝔄 → ~~𝔄 → Prop) → nat → Prop :=
  | prd_unf pjs (T: type ℭ) {𝔅} (K': pctx 𝔅 ℭ) (ty: type 𝔅) g s o k :
      proj_unf E L K pjs T K' ty g s o k →
      lctx_lft_alive E L (pctx_lft (pctx_app K K')) →
      proj_rd E L K (OfTy T) pjs T K' ty g o (pctx_meq K' K) (k + S k)
  | prd_shr α (lt: lty ℭ) pjs (T: type ℭ) {𝔅} (K': pctx 𝔅 ℭ) (ty: type 𝔅) g s o :
      proj_ctx pjs T K' ty g s o → pctx_shr_bor_ok K →
      pctx_sleaf E L K α lt T lt →
      lctx_lft_incl E L α (pctx_blft K) → lctx_lft_alive E L (pctx_lft K) →
      lctx_lft_alive E L (pctx_lft (PShr α K')) →
      proj_rd E L K lt pjs T K' ty g o (λ x x', x' = x) (S (lty_num_skips lt)).

  Local Lemma skips_add a b e : skips (a + b) e = skips a (skips b e).
  Proof. induction a as [|a IH]; [done|]. by rewrite /= IH. Qed.

  (** Copying the value of the place reached by [pjs] inside the leaf [lt] at the hole of [K],
      as one read at the address of the place of the projection ([proj_place K K' p]), after
      [n ≥ c] steps, by the case of the leaf ([proj_rd]): an unblocked leaf is unfolded and
      folded back ([read_proj_unf_instr]); a shared-blocked leaf, or a leaf below a shared
      reference or in a view, is read through its shared view ([read_proj_shr_instr]). The
      place type does not change and the leaf is not blocked; the value of the place changes
      only as [m] allows. The index elements are given back. The lifetimes of [ty] are
      alive. *)
  Lemma type_read_proj_instr {𝔄 ℭ 𝔅} E L I p (K: pctx ℭ 𝔄) `{!PctxVRoot K} (lt: lty ℭ) pjs
      (T: type ℭ) (K': pctx 𝔅 ℭ) (ty: type 𝔅) g o m c n e :
    proj_rd E L K lt pjs T K' ty g o m c → Copy ty → lctx_lft_alive E L (ty_lft ty) →
    skips n (!ᶜ{ty_mty ty} (pe_addr (proj_place K K' p)))%E = e → c ≤ n →
    typed_instr E L I (p ◁ₗ pctx_plug K lt +:: idx_tctx (proj_paths pjs)) e
      (λ v, v ◁ᵥ ty +:: p ◁ₗ pctx_plug K lt +:: idx_tctx (proj_paths pjs))
      (λ post '(x -:: zs), λ mask π, o (idx_vals zs) (pctx_get K x.1) ∧
        ∀ x1, m x.1 x1 → post (g (idx_vals zs) (pctx_get K x.1) -:: (x1, x.2) -:: zs) mask π).
  Proof.
    intros Hrd. destruct Hrd as [pjs T 𝔅 K' ty g s o k Hu Alv|α lt pjs T 𝔅 K' ty g s o Hc HS Hsl
      Hincl Alv Alv']; intros HCp Alvt <- Hn.
    { by eapply read_proj_unf_instr. }
    apply typed_instr_vplace_closed=> ? Hwf0 Hpc.
    have HcK : pctx_pclosed (pctx_app K K').
    { apply pctx_pclosed_app. split; [exact (pctx_pclosed_of_wf _ _ Hwf0)|].
      eapply proj_ctx_pclosed; [exact Hc|exact Hpc]. }
    have HcK' : pctx_pclosed K' := proj2 (proj1 (pctx_pclosed_app K K') HcK).
    have ?: Closed [] (pe_addr (proj_place K K' p)).
    { apply pe_addr_closed. rewrite /proj_place pctx_place_closed. by split. }
    have ?: Closed [] (!ᶜ{ty_mty ty} (pe_addr (proj_place K K' p)))%E by solve_closed.
    rewrite -(Nat.sub_add (S (lty_num_skips lt)) n) // skips_add.
    eapply typed_instr_tr_eq.
    { eapply (typed_instr_ghost_pre E L I p _ _ _ _ _ (n - S (lty_num_skips lt)) (λ post, post));
        [by apply skips_closed| |].
      - eapply (vplace_ghost_mono _ _ _ _ _ _ _ 0 _ (λ post, post)); [lia|by intros|apply vplace_ghost_nil].
      - by eapply read_proj_shr_instr. }
    intros post [[x1 x2] zs] mask π [Ho Hp]. split; [done|]. by apply Hp.
  Qed.
End proj_read.

(** ** Solving the elaboration *)

(** Splits a concrete hlist [tyl] at [i]: [k tyb ty tya] with [tyl = tyb h++ ty +:: tya]. *)
Ltac proj_hsplit i tyl k :=
  lazymatch i with
  | Datatypes.O => lazymatch tyl with (?ty +:: ?tya) => k (+[] : typel []) ty tya end
  | Datatypes.S ?i' => lazymatch tyl with
    | (?t +:: ?tyl') => proj_hsplit i' tyl' ltac:(fun tyb ty tya => k (t +:: tyb) ty tya)
    end
  end.

(** The premise of [pj_field]: the fields are sized but the unsized tail. *)
Ltac solve_field_sized := first [done | simpl; apply TCForall_Forall; apply _].

Ltac solve_proj_side :=
  first [done | apply _ | solve_typing].

(** [solve_proj_unf]: builds the derivation of [proj_unf] (and of [proj_ctx] below a shared
    reference) along the projection sequence; the side conditions are solved by computation or
    [solve_typing]. A constant index of a slice is elaborated from the start, unless the
    context of the goal is already the from-end one ([Kidx ty (EndLength k) …]) or [fe] is
    [true] ([solve_proj_ctx_end], [solve_proj_unf_end]: every constant index of a slice from
    the end). *)
Ltac solve_proj_ctx_with fe :=
  repeat (first [
    eapply pj_nil |
    match goal with |- proj_ctx (PjConstIndex _ :: _) (slice_ty _) (PConcatR _ _ (EndLength _)) _ _ _ _ =>
      eapply pj_cindex_slice_end; [solve [lia|solve_proj_side]..|] end |
    match fe with true => eapply pj_cindex_slice_end; [solve [lia|solve_proj_side]..|] end |
    match goal with |- proj_ctx (PjSubslice _ (S _) true :: _) (slice_ty _) _ _ _ _ _ =>
      eapply pj_subslice_slice_end; [solve [lia|solve_proj_side]..|] end |
    match goal with |- proj_ctx (PjField ?i :: _) (gstruct_ty ?Lay ?u ?tyl) _ _ _ _ _ =>
      proj_hsplit i tyl ltac:(fun tyb ty tya => refine (pj_field Lay u tyb ty tya _ _ _ _ _ _ _ ltac:(solve_field_sized))) end |
    eapply pj_own | eapply pj_uniq | eapply pj_shr |
    eapply pj_index_array | eapply pj_index_slice | eapply pj_cindex_array | eapply pj_cindex_slice |
    match goal with |- proj_ctx (PjSubslice ?from ?to ?fe :: _) (array_ty ?n _) _ _ _ _ _ =>
      let k := eval vm_compute in (sub_len n from to fe) in
      eapply (pj_subslice_array n _ from to fe k); [done|lia|] end |
    match goal with |- proj_ctx (PjSubslice _ 0 true :: _) (slice_ty _) _ _ _ _ _ =>
      eapply pj_subslice_slice end ]).
Ltac solve_proj_ctx := solve_proj_ctx_with false.
Ltac solve_proj_ctx_end := solve_proj_ctx_with true.

Ltac solve_proj_unf_with fe :=
  repeat (first [
    eapply pu_nil |
    match goal with |- proj_unf _ _ _ (PjConstIndex _ :: _) (slice_ty _) (PConcatR _ _ (EndLength _)) _ _ _ _ _ =>
      eapply pu_cindex_uslice_end; [solve [lia|solve_proj_side]..|] end |
    match fe with true => eapply pu_cindex_uslice_end; [solve [lia|solve_proj_side]..|] end |
    (eapply pu_tindex_own; [solve_proj_side..|]) | (eapply pu_tindex_uniq; [solve_proj_side..|]) |
    (eapply pu_tcindex_own; [solve_proj_side..|]) | (eapply pu_tcindex_uniq; [solve_proj_side..|]) |
    match goal with |- proj_unf _ _ (POwn _ _) (PjField ?i :: _) (gstruct_ty ?SL true (?tyl h++ +[slice_ty ?te])) _ _ _ _ _ _ =>
      proj_hsplit i tyl ltac:(fun tyb ty tya =>
        refine (pu_hfield_own _ _ _ SL _ tyb ty tya te _ _ _ _ _ _ _ _ _ _); [solve_proj_side..|]) end |
    match goal with |- proj_unf _ _ _ (PjField ?i :: _) (gstruct_ty ?SL true (?tyl h++ +[slice_ty ?te])) _ _ _ _ _ _ =>
      proj_hsplit i tyl ltac:(fun tyb ty tya =>
        refine (pu_hfield_uniq _ _ SL _ tyb ty tya te _ _ _ _ _ _ _ _ _ _ _); [solve_proj_side..|]) end |
    (eapply pu_index_uarr; [solve_proj_side..|]) | (eapply pu_cindex_uarr; [solve_proj_side..|]) |
    match goal with |- proj_unf _ _ _ (PjSubslice ?from ?to ?fe :: _) (array_ty ?n _) _ _ _ _ _ _ =>
      let k := eval vm_compute in (sub_len n from to fe) in
      eapply (pu_subslice_uarr _ _ n _ _ from to fe k); [done|lia|solve_proj_side..|] end |
    (eapply pu_index_uslice; [solve_proj_side..|]) | (eapply pu_cindex_uslice; [solve_proj_side..|]) |
    (eapply pu_index_oslice; [solve_proj_side..|]) | (eapply pu_cindex_oslice; [solve_proj_side..|]) |
    (eapply pu_own; [solve_proj_side..|]) | (eapply pu_uniq; [solve_proj_side..|]) |
    (eapply pu_shr; [solve_proj_side..|solve_proj_ctx_with fe]) |
    match goal with |- proj_unf _ _ _ (PjField ?i :: _) (struct_ty ?Lay ?tyl) _ _ _ _ _ _ =>
      proj_hsplit i tyl ltac:(fun tyb ty tya =>
        refine (pu_field _ _ Lay _ tyb ty tya _ _ _ _ _ _ _ _ _ _); [solve_proj_side..|]) end ]).
Ltac solve_proj_unf := solve_proj_unf_with false.
Ltac solve_proj_unf_end := solve_proj_unf_with true.

(** [solve_proj_rd]: builds the derivation of [proj_rd] for the read of [type_read_proj_instr]:
    [prd_unf] if [solve_proj_unf] elaborates the projections of an unblocked leaf, otherwise
    [prd_shr], with the lifetime of the share [β] for a shared-blocked leaf at [β], and [pctx_blft K] otherwise (below a shared reference or in a view). *)
Ltac solve_proj_sleaf :=
  simpl; first [done | by split |
    by apply lty_sleaf_shrblk; [solve_typing|solve_lty_shrin] |
    by apply lty_sleaf_view].

Ltac solve_proj_rd :=
  lazymatch goal with |- proj_rd _ _ ?K ?lt _ _ _ _ _ _ _ _ =>
    first [
      solve [eapply prd_unf; [solve_proj_unf|first [solve_typing|simpl; solve_typing]]] |
      let α := lazymatch lt with
        | ShrBlocked _ ?β => β
        | _ => let a := eval simpl in (pctx_blft K) in a end in
      solve [eapply (prd_shr _ _ _ α);
        [solve_proj_ctx|done|solve_proj_sleaf|simpl; solve_typing..]] ]
  end.

(** [solve_proj_skips]: the number of leading [Skip]s of a program [skips ?n a = e] whose [e] is
    given (literally, or unfolded by [simpl]). *)
Ltac count_skips e :=
  lazymatch e with
  | skips ?m _ => m
  | (Seq Skip ?e') => let k := count_skips e' in constr:(S k)
  | _ => constr:(O)
  end.

Ltac solve_proj_skips :=
  lazymatch goal with |- skips ?n _ = ?e => let k := count_skips e in unify n k end.
