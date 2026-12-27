(** * Two-phase borrows as an address and a borrow at a given pointer

A two-phase borrow ([design_docs/two-phase-p-design.md]) is a reservation and an activation:
- the reservation [type_reserve_place_instr] computes the pointer to the hole of [K] (MiniRust
  [&raw mut place]): a raw pointer [rptr_ty], at the address and the metadata of the hole; the
  place is unchanged, whatever its state at the hole (a leaf, a shared-blocked leaf or a
  compound place);
- the activation [type_activate_place_instr] is the mutable borrow of [type_borrow_place_instr]
  with the pointer taken from the reservation; its specification requires the pointer to be
  the pointer to the hole at activation. *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export type ltype lpath pctx_acc vplace place_own place_puniq rptr.
From lrust.typing Require Import type_context programs lft_contexts uniq_util uniq_bor own
  value_ctx freeable_util place_shr place_resolve.
From lrust.util Require Import proph_bor.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

Implicit Type 𝔅 𝔄: syn_type.

Section raw.
  Context `{!typeG Σ}.

  (** The metadata of the whole referent of the innermost unique borrow is valid: it is that
      of the pointer cell of the borrow. *)
  Lemma pctx_ptrs_uend_pm_valid {𝔅 𝔄} (K: pctx 𝔅 𝔄) κ n x l :
    pctx_uend K = Some κ → pctx_ptrs K n x l -∗ ⌜pm_valid (syn_pmeta (pctx_get K x))⌝.
  Proof.
    induction K in x, l |- *; simpl; try done; intros Hu;
      try (iIntros "Ptrs"; by iApply IHK); try (iIntros "(_ & Ptrs)"; by iApply IHK);
      try (iIntros "(_ & _ & Ptrs)"; by iApply IHK); try (iIntros "(_ & _ & _ & Ptrs)"; by iApply IHK).
    destruct K; simpl in *;
      [iIntros "(C & _ & _)"; by iDestruct (ptr_bkcell_valid with "C") as %[_ ?]|..];
      iIntros "(_ & _ & _ & Ptrs)"; by iApply IHK.
  Qed.

  Lemma pctx_vbptrs_uend_pm_valid {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxVRoot K} κ n x bss :
    pctx_uend K = Some κ → pctx_vbptrs K n x bss -∗ ⌜pm_valid (syn_pmeta (pctx_get K x))⌝.
  Proof.
    rename select (PctxVRoot K) into HR.
    destruct K as [| |𝔅 𝔄' ? n' K| |𝔅 𝔄' κ' K|𝔅 𝔄' κ' K|𝔅 𝔄' κ' K| | | | | |? ? tyo κo κlo K|Ba Aa ka Hka tya wa Ka|];
      try done; simpl; intros Hu;
      try (destruct K; [by iIntros "[(_ & _ & %) _]"|..]);
      iIntros "(_ & _ & P)"; iDestruct (pctx_bptrs_ptrs with "P") as "P";
      by iApply (pctx_ptrs_uend_pm_valid with "P").
  Qed.

  (** The pointer to a hole of [pctx_uniq_bor_ok] is a valid pointer with valid metadata. *)
  Lemma pctx_vbptrs_rptr_valid {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxVRoot K} x bss :
    pctx_uniq_bor_ok K → pm_valid (pctx_vrmeta K x) →
    pctx_vbptrs K (syn_bsize 𝔅) x bss -∗
    ⌜ptr_valid (pctx_vloc K (syn_bsize 𝔅) x) ∧ pm_valid (syn_pmeta (pctx_get K x))⌝.
  Proof.
    iIntros (Hok%pctx_uniq_bor_ok_spec Hrm) "P".
    destruct (syn_sized 𝔅) eqn:Hs.
    { iDestruct (pctx_vbptrs_valid K with "P") as %Hv; [by rewrite Hs|].
      iPureIntro. split; [by eapply ptr_valid_range_valid|].
      have ?: Sized 𝔅 by rewrite /Sized Hs. by rewrite (syn_pmeta_sized _ sized). }
    destruct Hok as [Hok|[[κ Hu]|[_ Ht]]]; [done| |].
    - iDestruct (pctx_vbptrs_uend_valid K κ with "P") as %Hv; [done|].
      iDestruct (pctx_vbptrs_uend_pm_valid K κ with "P") as %?; [done|].
      iPureIntro. split; [by eapply ptr_valid_range_valid|done].
    - iDestruct (pctx_vbptrs_ltail_valid K with "P") as %[Hv ?]; [done|done|].
      iPureIntro. split; [by eapply ptr_valid_range_valid|done].
  Qed.

  (** ** The reservation

      The pointer to the hole of [K] (at the positions of [type_borrow_place_instr], with the
      same program), as a raw pointer of the metadata kind of the hole: an access to the hole,
      for the pointer cells of the path, closed at the same place. The hole may be in any
      state but a slice node. *)
  Lemma type_reserve_place_instr {𝔅 𝔄} E L I p (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxVRoot K}
      (lt: lty 𝔅) :
    pctx_uniq_bor_ok K → ¬ lty_snode lt → lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt] (&ᵘ (pctx_vptr K p))
      (λ w, +[w ◁ᵥ rptr_ty (syn_kind 𝔅); p ◁ₗ pctx_plug K lt])
      (λ post '-[x], λ mask π,
        post -[(pctx_vloc K (syn_bsize 𝔅) x.1, syn_pmeta (pctx_get K x.1)); x] mask π).
  Proof.
    intros Hok Hsn Alv tid post mask iκs [[x₀ ζm] []].
    iIntros "#LFT #LCNT #TIME #PROPH #UNIQ #E L I [P _] Obs".
    iDestruct (tctx_elt_vplace_at with "P") as (v D Hp) "P".
    iEval (rewrite vplace_at_plug) in "P".
    iDestruct "P" as (Hwf) "(#⧖ & ⧗p & Own)".
    have ?: Closed [] (pctx_vptr K p).
    { apply pctx_vptr_closed; [exact (pctx_pclosed_of_wf _ _ Hwf)|by eapply eval_path_closed]. }
    have Hh := pctx_hnsl_of_wf K lt Hsn Hwf.
    have Hpmr : prfn_pmeta (lty_rfn lt (pctx_get K x₀) ζm (pctx_vpath K)) = syn_pmeta (pctx_get K x₀).
    { apply lty_rfn_pmeta, (lty_pmok_of_wf K lt Hwf). }
    iDestruct (vroot_own_vrmeta_valid K with "Own") as %Hpmv; [solve_hnsl|done|done|].
    iDestruct (Alv with "LCNT L E") as "#Alv".
    (* A step, for the credits of the access. *)
    rewrite /borrow_uniq. wp_bind (Seq Skip Skip). wp_bind Skip. iApply wp_fupd.
    iApply (wp_persistent_time_receipt with "TIME ⧖"); [set_solver|].
    iIntros "£ _". wp_let. iModIntro. wp_let. wp_let. wp_let.
    iMod (llctx_interp_make_guarded_lft with "Alv L") as (γh)
      "(H1 & H2 & #Ghalf & #Hu & #Halfback)"; [solve_ndisj|].
    iDestruct (lc_weaken (pctx_vacc_cred K D) with "£") as "£";
      [have := pctx_vacc_cred_le K D; rewrite /advance_credits; nia|].
    iMod (vroot_bacc_gen K lt with "LFT PROPH UNIQ Hu H1 £ Own")
      as (G' dh gh tπh bkh bss) "(% & G' & #G'G & -> & %Hdh & %Hagr & _ & H & P & #UI & Cl)";
      [solve_hnsl|done|solve_ndisj|done|solve_lshape|].
    destruct Hdh as (Hdh & Hgh & Hin).
    iDestruct (pctx_vbptrs_rptr_valid K with "P") as %[Hl Hpm]; [done|done|].
    (* The pointer to the hole. *)
    iApply wp_fupd.
    iApply (wp_wand with "[P G']").
    { iApply (pctx_beval_vptr K p false Hok ⊤ (lty_size lt) G' x₀ with "G' P");
        [done|by eapply pctx_mok_of_wf|done]. }
    iIntros (w) "(%Hw & G' & P)". simpl in Hw. subst w.
    (* The place, closed unchanged. *)
    iMod ("Cl" $! lt _ dh gh D [] 1%Qp True%I None tπh
      with "[%] [//] [//] [%] [//] [%] [%] [%] [%] [%] [] [] ⧖ G' P [] [H]") as "(Own & H1 & _)".
    { apply lty_hok_hole_of_wf; [done|]. by apply lty_wf_plug. }
    { intros ζl. by rewrite app_nil_r. }
    { apply lty_rok_rfn. }
    { solve_lshape. }
    { lia. }
    { apply hole_ok_same. }
    { by intros. }
    { by iApply proph_obs_true. }
    { by iLeft. }
    { done. }
    { iIntros "_ !>". by iFrame "H". }
    iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
    iModIntro. iExists -[(pctx_vloc K (syn_bsize 𝔅) x₀, syn_pmeta (pctx_get K x₀)); (x₀, ζm)].
    iFrame "L I Obs". iSplitR "Own ⧗p".
    { iExists _. iSplit; [by rewrite eval_path_of_val|].
      rewrite -(val_own_intro_sep _ _ _ _ _ D); [|done|].
      2: { rewrite -ty_val_eq syn_val_rptr. split_and!; [apply syn_kind_pmeta|done..]. }
      by iFrame "⧖". }
    iSplit; [|done]. iApply tctx_elt_vplace_at. iExists _, D. iSplit; [done|].
    by iApply (vplace_at_close with "⧖ ⧗p").
  Qed.

  (** ** The activation

      The mutable borrow of [type_borrow_place_instr] (at the same positions, with the same
      side conditions and result), with the pointer to the hole taken from the reservation [w]:
      the specification requires [w] to be the pointer to the hole at the value of the place. *)
  Lemma type_activate_place_instr {𝔅 𝔄} E L I p w (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxVRoot K}
      α (ty: type 𝔅) :
    pctx_uniq_bor_ok K → elctx_sat E L (ty_outlives_E ty α) →
    lctx_lft_incl E L α (pctx_blft K) → lctx_lft_alive E L (pctx_lft K ⊓ pctx_balv K α) →
    typed_instr E L I +[w ◁ᵥ rptr_ty (syn_kind 𝔅); p ◁ₗ pctx_plug K (OfTy ty)] (&ᵘ w)
      (λ w', +[w' ◁ᵥ &uniq{α} ty; p ◁ₗ pctx_plug K (UniqBlocked ty α)])
      (λ post '-[a; x], λ mask π,
        a = (pctx_vloc K (lty_size (OfTy ty)) x.1, syn_pmeta (pctx_get K x.1)) ∧
        ∀ m1: ~~ (uniq_borₛ 𝔅), uniq_bor_current m1 = pctx_get K x.1 →
          post -[m1; (x.1, (pctx_vpath K, uniq_bor_ξi m1) :: x.2)] mask π).
  Proof.
    intros Hok Out Incl Alv tid post mask iκs [a [[x₀ ζm] []]].
    iIntros "#LFT #LCNT #TIME #PROPH #UNIQ #E L I (W & P & _) #Obs".
    iDestruct (tctx_elt_val_at with "W") as (vw dw Hw) "(%ww & [-> %Hww] & _)".
    have ?: Closed [] w by eapply eval_path_closed.
    rewrite -ty_val_eq syn_val_rptr in Hww. destruct Hww as (_ & -> & _).
    iDestruct (tctx_elt_vplace_at with "P") as (v D Hp) "P".
    iAssert (⧖D)%I as "#⧖". { by iDestruct "P" as "(_ & $ & _)". }
    iMod (proph_obs_sat with "PROPH Obs") as %[π0 [Ha _]]; [solve_ndisj|].
    have Hev: pctx_bevalP K p false true w (lty_size (OfTy ty)) (λ x, x = x₀).
    { iIntros (E' G x bss -> _ _ _) "G P". iApply wp_wand; [by iApply wp_eval_path|].
      iIntros (?) "->". iFrame "G P". by rewrite Ha. }
    rewrite /borrow_uniq. wp_bind (Seq Skip Skip). wp_bind Skip.
    iApply (wp_cumulative_time_receipt_linear with "TIME ⧖"); [solve_ndisj|]. iIntros "⧗1".
    wp_let. wp_let.
    iApply (wp_cumulative_time_receipt_linear with "TIME ⧖"); [solve_ndisj|]. iIntros "⧗2".
    wp_let. wp_let.
    iDestruct (cumulative_time_receipt_sep with "[$⧗1 $⧗2]") as "⧗".
    rewrite (_: S (S D) + S (S D) = 2 * S (S D)); [|lia].
    iApply (wp_wand with "[L ⧗ P]").
    { iApply (borrow_place_wp E L p K α ty false true w (λ x, x = x₀) Hok Out Incl Alv Hev
        tid x₀ ζm D v eq_refl Hp with "LFT LCNT TIME PROPH UNIQ E L ⧗ P"). }
    iIntros (w') "(-> & L & %m1 & %Hm1 & V & P)".
    iExists -[m1; (x₀, (pctx_vpath K, uniq_bor_ξi m1) :: ζm)]. iFrame "L I".
    iSplitR "Obs".
    - iSplitL "V".
      { by iApply val_at_tctx_elt. }
      iSplit; [|done]. iApply tctx_elt_vplace_at. iExists v, D. by iFrame.
    - iApply (proph_obs_impl with "Obs")=> π [_ Hπ]. by apply Hπ.
  Qed.
  (** A shared reference is a raw pointer to its referent (MiniRust: the same pointer
      value). With a shared reborrow of a projection inside a shared-blocked leaf
      ([type_share_proj_instr]), it gives the reservation of the projection. *)
  Lemma tctx_shr_to_rptr {𝔄} p κ (ty: type 𝔄) E L :
    tctx_incl E L +[p ◁ᵥ &shr{κ} ty] +[p ◁ᵥ rptr_ty (syn_kind 𝔄)]
      (λ post '-[r], post -[(r.1, syn_pmeta r.2)]).
  Proof.
    split; [by intros ??? [? []]|].
    iIntros (G tid [r []] mask post ?) "_ _ _ _ _ _ $ [T _] Obs".
    iDestruct (tctx_val_elim with "T") as (v Hp w d [-> Hw]) "[⧖ _]".
    rewrite -ty_val_eq /= in Hw.
    iModIntro. iExists -[(r.1, syn_pmeta r.2)]. iFrame "Obs". iSplit; [|done].
    iApply (tctx_val_intro with "⧖ [-]"); [done| |done].
    rewrite -ty_val_eq /= decide_True //. apply syn_kind_pmeta.
  Qed.
End raw.
