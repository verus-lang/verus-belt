(** * Fold and unfold rules at any hole, below shared references too

The fold, unfold, split, join and view-conversion rules on place types hold at any hole of
a context [K] whose first view step, if any, is a shared reference ([PctxNoRes K]):

- Below no shared reference ([PctxNoShr K]), the rule changes the owned or uniquely borrowed
  place at the hole (the accesses of [pctx_acc.v], [vplace_ghost_change]).
- Below a shared reference, [K = K1[PShr κ K2]] with [PctxNoShr K1] ([pctx_view_split]), the
  referent is frozen and the place types of [K2] are a view: the interpretation of
  [ShrLty (K2[lt]) κ] is the leaf of [&shr{κ} (lty_fold (K2[lt]))] and the facts [lty_vin] of
  the referent. A rule there changes the view: the new place type has the same folded type,
  no more receipts, is well formed at the view position, and its view facts follow from the
  old ones and the precondition of the rule. The value does not change.

[type_change_vplace_view] and [type_change_vplace_view_ctx] (with context elements consumed
and produced, e.g. the index [pi ◁ᵥ int_ty usize] of a split at a path) turn the owned case
and the facts of the view case into a rule at any such hole. *)
From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export place_slice_uniq place_pshr place_deep.
From lrust.typing Require Import type_context programs lft_contexts uniq_util uniq_bor own shr_bor
  bytes_layout value_ctx int sum.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

Section view.
  Context `{!typeG Σ}.

  (** ** The first view step *)

  Lemma pctx_view_split {𝔅 𝔄} (K: pctx 𝔅 𝔄) :
    pctx_no_shr K = false → pctx_no_res K →
    ∃ 𝔄' κ (K1: pctx (at_thin_ptrₛ 𝔄') 𝔄) (K2: pctx 𝔅 𝔄'),
      K = pctx_app K1 (PShr κ K2) ∧ pctx_no_shr K1.
  Proof.
    induction K; simpl; intros Hs Hr; try discriminate; try done;
      try (destruct (IHK Hs Hr) as (? & ? & K1 & K2 & -> & HK1));
      first [by eexists _, _, PHole, _
            |by eexists _, _, (GPField _ _ _ K1 _), _
            |by eexists _, _, (GPOwn _ _ K1), _
            |by eexists _, _, (PSum _ _ _ _ K1), _
            |by eexists _, _, (PUniq _ K1), _
            |by eexists _, _, (PConcatL K1 _ _), _
            |by eexists _, _, (PConcatR _ K1 _), _
            |by eexists _, _, (PElem _ K1), _
            |by eexists _, _, (PAsSlice _ _ K1), _
            |by eexists _, _, (PUnionF _ _ _ _ _ K1), _
            |by eexists _, _, (POpened _ _ _ K1), _
            |by eexists _, _, (PAsArray _ _ _ K1), _
            |by eexists _, _, (PSliceAt _ _ _ K1), _].
  Qed.

  (** Every position of a view is in a view, where no opened node is well formed. *)
  Lemma lty_wfg_view_no_opened {𝔅 𝔄} (K: pctx 𝔅 𝔄) s (lt: lty 𝔅) :
    wp_view s = true → lty_wfg s (pctx_plug K lt) → pctx_no_opened K.
  Proof.
    induction K in s, lt |- *; cbn [pctx_plug pctx_no_opened]; intros Hv; [by intros|..];
      first [intros (_ & _ & _ & _ & H & _ & _); by rewrite H in Hv
            |rewrite lty_wfg_struct ltys_wfg_app; intros (_ & _ & _ & _ & _ & _ & H & _); eapply IHK; [|exact H]; by rewrite /= ?Hv
            |intros (_ & _ & _ & H); apply foldr_and_hlist_set_at in H; destruct H as [_ H]; eapply IHK; [|exact H]; by rewrite /= ?Hv
            |intros (_ & _ & _ & H); eapply IHK; [|exact H]; by rewrite /= ?Hv
            |intros (_ & _ & _ & _ & H); eapply IHK; [|exact H]; by rewrite /= ?Hv
            |intros (_ & _ & _ & _ & H & _); eapply IHK; [|exact H]; by rewrite /= ?Hv
            |intros (_ & _ & _ & _ & _ & H); eapply IHK; [|exact H]; by rewrite /= ?Hv
            |intros (_ & _ & _ & _ & _ & _ & H); eapply IHK; [|exact H]; by rewrite /= ?Hv].
  Qed.

  Lemma lctx_lft_alive_view E L {𝔅 𝔄' 𝔄} (K1: pctx (at_thin_ptrₛ 𝔄') 𝔄) κ (K2: pctx 𝔅 𝔄') :
    pctx_no_opened K2 → lctx_lft_alive E L (pctx_lft (pctx_app K1 (PShr κ K2))) →
    lctx_lft_alive E L (pctx_lft K1).
  Proof.
    intros Ho Alv. eapply lctx_lft_alive_incl; [exact Alv|]. iIntros "_ !> _".
    iApply lft_incl_subseteq. rewrite /pctx_lft pctx_lft'_app /= (pctx_lft'_no_opened K2) //.
    unfold meet, llft_intersect. set_solver.
  Qed.

  (** A place type that is not well formed is not owned. *)
  Lemma typed_instr_not_wf {𝔄 𝔄l 𝔅l} E L I p (lt: lty 𝔄) (T: tctx 𝔄l) e (T': val → tctx 𝔅l) tr :
    ¬ lty_wf lt → typed_instr E L I (p ◁ₗ lt +:: T) e T' tr.
  Proof.
    iIntros (Hn tid post mask iκs [x xl]) "_ _ _ _ _ _ _ _ [P _] _".
    iDestruct (tctx_elt_vplace_at with "P") as (v D Hp) "[%Hwf _]". done.
  Qed.

  (** The change of a view below a shared reference, at the hole of [K]: the leaf keeps its
      value; its view facts give those of the changed view, and the value is in the view. *)
  Lemma vplace_conv_pre_shr_vin {ℭ 𝔄} (K: pctx (at_thin_ptrₛ ℭ) 𝔄) κx κ (lt lt': lty ℭ)
      (P: ~~ℭ → Prop) :
    lty_fold lt' = lty_fold lt → (∀ y, lty_vin lt y → P y → lty_vin lt' y) →
    vplace_conv_pre K κx (ShrLty lt κ) (ShrLty lt' κ) (λ z, P z.2) (λ z z', z' = z ∧ lty_vin lt z.2).
  Proof.
    intros Hf Hv. split; [by intros _|].
    iIntros (x ζm dh gh D tid lh tπh bkh G E HP ? HE ?? Hvf ?) "_ _ _ _ _ _ G _ _ _ H".
    rewrite !hole_bown_unfat //.
    iAssert (⌜lty_vin lt (pctx_get K x).2⌝)%I as %Hin.
    { destruct (pctx_kind K (Owned 0) x); rewrite /=; iDestruct "H" as "[_ %Hin]"; iPureIntro;
        move: Hin; by rewrite /prfn_vin /=. }
    iModIntro. iExists (pctx_get K x), [], 1%Qp, tπh. iSplit; [done|].
    iSplitR; [by iApply prfn_sem_sized|].
    iSplit; [iPureIntro; intros ??; rewrite app_nil_r; apply prfn_rsv_in|].
    iSplit; [iPureIntro; apply hole_ok_same|]. iSplitR; [done|].
    iIntros "_ !>". iFrame "G".
    destruct (pctx_kind K (Owned 0) x); rewrite /=; iDestruct "H" as "[H _]";
      rewrite Hf; iFrame "H"; iPureIntro; move: Hin; rewrite /prfn_vin /=; intros ?; by apply Hv.
  Qed.

  (** A change of a view below a shared reference, consuming and producing context elements. *)

  Lemma vplace_conv_gen_shr_ctx {ℭ 𝔄 𝔇l} (K: pctx (at_thin_ptrₛ ℭ) 𝔄) κ (lt lt': lty ℭ)
      (Q: plist (~~) 𝔇l → Prop) (P: ~~ℭ → plist (~~) 𝔇l → Prop) (R: Prop) :
    lty_fold lt' = lty_fold lt → (∀ xl y, Q xl → P y xl → lty_vin lt y → R ∧ lty_vin lt' y) →
    vplace_conv_gen K (ShrLty lt κ) (ShrLty lt' κ) Q (λ y xl, P y.2 xl) R.
  Proof.
    intros Hf Hv. split; [by intros _|].
    iIntros (_ xl x ζm dh gh D tid lh tπh bkh G E HQ HP ? HE ?? Hvf ?) "_ _ _ _ _ _ G _ _ _ H".
    rewrite !hole_bown_unfat //.
    iAssert (⌜lty_vin lt (pctx_get K x).2⌝)%I as %Hin.
    { destruct (pctx_kind K (Owned 0) x); rewrite /=; iDestruct "H" as "[_ %Hin]"; iPureIntro;
        move: Hin; by rewrite /prfn_vin /=. }
    destruct (Hv xl _ HQ HP Hin) as [HR Hin'].
    iModIntro. iSplit; [done|]. iExists [], 1%Qp, tπh.
    iSplitR; [by iApply proph_obs_true|].
    iSplit; [iPureIntro; intros ??; rewrite ?app_nil_r; done|].
    iSplit; [iPureIntro; apply hole_ok_same|]. iSplitR; [done|].
    iIntros "_ !>". iFrame "G".
    destruct (pctx_kind K (Owned 0) x); rewrite /=; iDestruct "H" as "[H _]"; rewrite Hf; by iFrame "H".
  Qed.

  Lemma ghost_change_vplace_shr_ctx {ℭ 𝔅 𝔄 𝔇l 𝔇l'} E L p (K: pctx (at_thin_ptrₛ 𝔅) 𝔄)
      `{!PctxNoShr K} `{!PctxVRoot K} κ (K2: pctx ℭ 𝔅) (lt lt': lty ℭ) (T: tctx 𝔇l)
      (T': tctx 𝔇l') (f: plist (~~) 𝔇l') (Q: plist (~~) 𝔇l → Prop)
      (P: ~~ℭ → plist (~~) 𝔇l → Prop) (R: Prop) :
    lctx_lft_alive E L (pctx_lft K) →
    lty_fold lt' = lty_fold lt → (∀ e mm, lty_num_receipts lt' e mm ≤ lty_num_receipts lt e mm) →
    (∀ xl, Q xl → lty_wf_to (pctx_pos (PShr κ K2)) lt lt') →
    (∀ tid xl, tctx_interp tid T xl -∗ ⌜Q xl⌝) →
    (∀ xl y, Q xl → P y xl → lty_vin lt y → R ∧ lty_vin lt' y) →
    (R → ∀ tid D, ⧖D -∗ tctx_interp tid T' f) →
    vplace_ghost E L p (pctx_plug K (ShrLty (pctx_plug K2 lt) κ)) T (pctx_plug K (ShrLty (pctx_plug K2 lt') κ)) T' 2
      (λ post '(x -:: xl), λ mask π,
        P (pctx_get K2 (pctx_get K x.1).2) xl ∧ (Q xl → post (x -:: f) mask π)).
  Proof.
    intros Alv Hf Hn Ht HQ Hv HT'.
    have Hf': lty_fold (pctx_plug K2 lt') = lty_fold (pctx_plug K2 lt) by apply lty_fold_plug_eq'.
    apply (vplace_ghost_change_gen E L p K
      (ShrLty (pctx_plug K2 lt) κ) (ShrLty (pctx_plug K2 lt') κ) T T' f Q
      (λ y xl, P (pctx_get K2 y.2) xl) R).
    - done.
    - by rewrite /= Hf'.
    - done.
    - intros e mm. rewrite /=. by apply lty_num_receipts_plug_le.
    - done.
    - by apply pctx_hnsl_nslice.
    - intros xl Hq. apply lty_wf_to_all=> s. by apply (lty_wfg_shr_change _ κ K2 lt lt' (Ht xl Hq)).
    - done.
    - apply (vplace_conv_gen_shr_ctx K κ _ _ Q (λ y xl, P (pctx_get K2 y) xl)); [done|].
      intros xl y Hq HP Hy. apply lty_vin_plug in Hy as (Hk & Hh & Hfe).
      destruct (Hv xl _ Hq HP Hh) as [HR Hh']. split; [done|].
      apply lty_vin_plug. split_and!; [done|done|]. by apply (pctx_feq_fold K2 lt' lt).
    - done.
  Qed.

  (** ** A change at any hole *)

  (** The view case of [type_change_vplace_view]. *)
  Lemma type_change_vplace_shr_vin {ℭ 𝔅 𝔄} E L I p (K: pctx (at_thin_ptrₛ 𝔅) 𝔄)
      `{!PctxNoShr K} `{!PctxVRoot K} κ (K2: pctx ℭ 𝔅) (lt lt': lty ℭ) (P: ~~ℭ → Prop) :
    lctx_lft_alive E L (pctx_lft K) →
    lty_fold lt' = lty_fold lt → (∀ e mm, lty_num_receipts lt' e mm ≤ lty_num_receipts lt e mm) →
    lty_wf_to (pctx_pos (PShr κ K2)) lt lt' → (∀ y, lty_vin lt y → P y → lty_vin lt' y) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (ShrLty (pctx_plug K2 lt) κ)] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (ShrLty (pctx_plug K2 lt') κ)])
      (λ post '-[x], λ mask π, P (pctx_get K2 (pctx_get K x.1).2) ∧
        (pctx_in K x.1 → pctx_vin K2 (pctx_get K x.1).2 → post -[x] mask π)).
  Proof.
    intros Alv Hf Hn Ht Hv.
    have Hf': lty_fold (pctx_plug K2 lt') = lty_fold (pctx_plug K2 lt) by apply lty_fold_plug_eq'.
    apply typed_instr_of_ghost2. eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_pre _ _ _ K static (ShrLty (pctx_plug K2 lt) κ)
              (ShrLty (pctx_plug K2 lt') κ) (λ z, P (pctx_get K2 z.2))
              (λ z z', z' = z ∧ lty_vin (pctx_plug K2 lt) z.2))].
    - intros post [[x₀ ζm] []] mask π [HP Hπ]. split; [done|].
      intros [x₀' ζm'] Hζ Hin (y' & [-> Hy] & Hx). simpl in *. subst.
      rewrite pctx_set_get //. apply lty_vin_plug in Hy as (Hk & _ & _). by apply Hπ.
    - by apply lctx_lft_alive_static_r.
    - by rewrite /= Hf'.
    - done.
    - intros e mm. rewrite /=. by apply lty_num_receipts_plug_le.
    - done.
    - by apply pctx_hnsl_nslice.
    - apply lty_wf_to_all=> s. by apply (lty_wfg_shr_change _ κ K2 lt lt').
    - by intros ?? [-> _].
    - apply (vplace_conv_pre_shr_vin K static κ _ _ (λ y, P (pctx_get K2 y))); [done|]. intros y Hy HP.
      apply (lty_vin_plug_change K2 lt lt' y); [done| |done]. intros. by apply Hv.
  Qed.

  (** At the root ([K = PShr κ K2]), the change of the view is a context inclusion
      ([tctx_vplace_shr_change_vin]). *)
  Lemma type_skip2_instr {𝔄l} E L I (T: tctx 𝔄l) :
    typed_instr E L I T (Seq Skip Skip) (const T) (λ post, post).
  Proof.
    iIntros (tid post mask iκs xl) "_ _ _ _ _ _ L I T Obs". wp_seq. wp_seq. wp_seq. iExists xl.
    iFrame.
  Qed.

  (** The view case below a root pointer, at [K1[PShr κ K2]]. *)
  Lemma type_change_vplace_view_below {𝔅 𝔄' 𝔄} E L I p (K1: pctx (at_thin_ptrₛ 𝔄') 𝔄)
      `{!PctxVRoot K1} κ (K2: pctx 𝔅 𝔄') (lt lt': lty 𝔅) (P: ~~𝔅 → Prop) tr :
    let K := pctx_app K1 (PShr κ K2) in
    pctx_no_shr K1 →
    lctx_lft_alive E L (pctx_lft K) ∧ lty_fold lt' = lty_fold lt ∧
      (∀ e mm, lty_num_receipts lt' e mm ≤ lty_num_receipts lt e mm) ∧
      lty_wf_to (pctx_pos K) lt lt' ∧ (∀ y, lty_vin lt y → P y → lty_vin lt' y) ∧
      (∀ post x mask π, tr post -[x] mask π → P (pctx_get K x.1) ∧
        (pctx_set K x.1 (pctx_get K x.1) = x.1 → post -[x] mask π)) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt] (Seq Skip Skip) (const +[p ◁ₗ pctx_plug K lt']) tr.
  Proof.
    intros K HK1 (Alv & Hf & Hn & Ht & Hv & Htr). subst K.
    have ? : PctxNoShr K1 := HK1.
    rewrite /pctx_pos pctx_gpos_app /= in Ht. rewrite !pctx_plug_app /=.
    destruct (pctx_no_opened K2) eqn:Ho;
      [|apply typed_instr_not_wf; intros Hwf; apply lty_wf_plug in Hwf;
        destruct Hwf as (_ & _ & _ & Hwf);
        apply (lty_wfg_view_no_opened K2 wpos_shr lt) in Hwf; [by rewrite Ho in Hwf|done]].
    eapply typed_instr_tr_impl; [|apply (type_change_vplace_shr_vin E L I p K1 κ K2 lt lt' P);
      [exact (lctx_lft_alive_view E L K1 κ K2 ltac:(by rewrite Ho) Alv)|done..]].
    intros post [x []] mask π Hπ. destruct (Htr _ _ _ _ Hπ) as [HP Hpost].
    rewrite pctx_get_app /= in HP. split; [done|]. intros Hin Hk. apply Hpost.
    rewrite pctx_set_app pctx_get_app /= pctx_set_get_vin // -surjective_pairing.
    by apply pctx_set_get.
  Qed.

  (** A change of the place type [lt] at the hole of [K] to [lt'], under the precondition [P]
      on the value of the hole: the owned case (below no shared reference), and the facts of
      the view case. *)
  Lemma type_change_vplace_view {𝔅 𝔄} E L I p (K: pctx 𝔅 𝔄) `{!PctxVRoot K} `{!PctxNoRes K}
      (lt lt': lty 𝔅) (P: ~~𝔅 → Prop) tr :
    (PctxNoShr K → typed_instr E L I +[p ◁ₗ pctx_plug K lt] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K lt']) tr) →
    (pctx_no_shr K = false →
      lctx_lft_alive E L (pctx_lft K) ∧ lty_fold lt' = lty_fold lt ∧
      (∀ e mm, lty_num_receipts lt' e mm ≤ lty_num_receipts lt e mm) ∧
      lty_wf_to (pctx_pos K) lt lt' ∧ (∀ y, lty_vin lt y → P y → lty_vin lt' y) ∧
      (∀ post x mask π, tr post -[x] mask π → P (pctx_get K x.1) ∧
        (pctx_set K x.1 (pctx_get K x.1) = x.1 → post -[x] mask π))) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt] (Seq Skip Skip) (const +[p ◁ₗ pctx_plug K lt']) tr.
  Proof.
    intros Hown Hview. destruct (pctx_no_shr K) eqn:Hns; [apply Hown; by rewrite /PctxNoShr Hns|].
    specialize (Hview eq_refl). rename select (PctxVRoot K) into HR.
    rename select (PctxNoRes K) into Hr. rewrite /PctxNoRes in Hr.
    destruct K; try (exfalso; exact HR); simpl in Hns, Hr; try discriminate; try done.
    - destruct (pctx_view_split _ Hns Hr) as (? & κ & K1 & K2 & -> & HK1).
      by apply (type_change_vplace_view_below _ _ _ _ (GPOwn _ _ K1) κ K2 lt lt' P).
    - destruct (pctx_view_split _ Hns Hr) as (? & κ' & K1 & K2 & -> & HK1).
      by apply (type_change_vplace_view_below _ _ _ _ (PUniq _ K1) κ' K2 lt lt' P).
    - destruct Hview as (_ & Hf & Hn & Ht & Hv & Htr).
      eapply typed_instr_tr_impl; [|eapply typed_instr_incl_l;
        [apply (tctx_vplace_shr_change_vin E L p _ K lt lt' +[] +[] -[] (λ _, True)
          (λ y _, P y) True)|apply type_skip2_instr]].
      + intros post [x []] mask π Hπ. destruct (Htr _ _ _ _ Hπ) as [HP Hpost].
        rewrite /= in HP. split; [done|]. intros _ Hk. apply Hpost.
        rewrite /= pctx_set_get_vin //. by destruct x as [[??]?].
      + done.
      + done.
      + by intros.
      + by iIntros.
      + intros _ y _ HP Hy. split; [done|]. by apply Hv.
      + by iIntros.
  Qed.

  (** The same consuming the context [T] (which gives the fact [Q]) and producing [T'] (from
      the fact [R] learnt from the view), under the precondition [P] on the value of the hole
      and the consumed values. *)
  Lemma type_change_vplace_view_ctx_below {𝔅 𝔄' 𝔄 𝔇l 𝔇l'} E L I p (K1: pctx (at_thin_ptrₛ 𝔄') 𝔄)
      `{!PctxVRoot K1} κ (K2: pctx 𝔅 𝔄') (lt lt': lty 𝔅) (T: tctx 𝔇l) (T': tctx 𝔇l')
      (f: plist (~~) 𝔇l') (Q: plist (~~) 𝔇l → Prop) (P: ~~𝔅 → plist (~~) 𝔇l → Prop) (R: Prop) tr :
    let K := pctx_app K1 (PShr κ K2) in
    pctx_no_shr K1 →
    lctx_lft_alive E L (pctx_lft K) ∧ lty_fold lt' = lty_fold lt ∧
      (∀ e mm, lty_num_receipts lt' e mm ≤ lty_num_receipts lt e mm) ∧
      (∀ xl, Q xl → lty_wf_to (pctx_pos K) lt lt') ∧ (∀ tid xl, tctx_interp tid T xl -∗ ⌜Q xl⌝) ∧
      (∀ xl y, Q xl → P y xl → lty_vin lt y → R ∧ lty_vin lt' y) ∧
      (R → ∀ tid D, ⧖D -∗ tctx_interp tid T' f) ∧
      (∀ post xl mask π, tr post xl mask π →
        (λ post '(x -:: xl), λ mask π, P (pctx_get K x.1) xl ∧ (Q xl → post (x -:: f) mask π))
          post xl mask π) →
    typed_instr E L I (p ◁ₗ pctx_plug K lt +:: T) (Seq Skip Skip)
      (const (p ◁ₗ pctx_plug K lt' +:: T')) tr.
  Proof.
    intros K HK1 (Alv & Hf & Hn & Ht & HQ & Hv & HT' & Htr). subst K.
    have ? : PctxNoShr K1 := HK1.
    rewrite /pctx_pos pctx_gpos_app /= in Ht. rewrite !pctx_plug_app /=.
    destruct (pctx_no_opened K2) eqn:Ho;
      [|apply typed_instr_not_wf; intros Hwf; apply lty_wf_plug in Hwf;
        destruct Hwf as (_ & _ & _ & Hwf);
        apply (lty_wfg_view_no_opened K2 wpos_shr lt) in Hwf; [by rewrite Ho in Hwf|done]].
    apply typed_instr_of_ghost2. eapply vplace_ghost_tr;
      [|apply (ghost_change_vplace_shr_ctx E L p K1 κ K2 lt lt' T T' f Q P R);
        [exact (lctx_lft_alive_view E L K1 κ K2 ltac:(by rewrite Ho) Alv)|done..]].
    intros post [x xl] mask π Hπ. destruct (Htr _ _ _ _ Hπ) as [HP Hpost].
    rewrite pctx_get_app /= in HP. by split.
  Qed.

  Lemma type_change_vplace_view_ctx {𝔅 𝔄 𝔇l 𝔇l'} E L I p (K: pctx 𝔅 𝔄) `{!PctxVRoot K}
      `{!PctxNoRes K} (lt lt': lty 𝔅) (T: tctx 𝔇l) (T': tctx 𝔇l') (f: plist (~~) 𝔇l')
      (Q: plist (~~) 𝔇l → Prop) (P: ~~𝔅 → plist (~~) 𝔇l → Prop) (R: Prop) tr :
    (PctxNoShr K → typed_instr E L I (p ◁ₗ pctx_plug K lt +:: T) (Seq Skip Skip)
      (const (p ◁ₗ pctx_plug K lt' +:: T')) tr) →
    (pctx_no_shr K = false →
      lctx_lft_alive E L (pctx_lft K) ∧ lty_fold lt' = lty_fold lt ∧
      (∀ e mm, lty_num_receipts lt' e mm ≤ lty_num_receipts lt e mm) ∧
      (∀ xl, Q xl → lty_wf_to (pctx_pos K) lt lt') ∧ (∀ tid xl, tctx_interp tid T xl -∗ ⌜Q xl⌝) ∧
      (∀ xl y, Q xl → P y xl → lty_vin lt y → R ∧ lty_vin lt' y) ∧
      (R → ∀ tid D, ⧖D -∗ tctx_interp tid T' f) ∧
      (∀ post xl mask π, tr post xl mask π →
        (λ post '(x -:: xl), λ mask π, P (pctx_get K x.1) xl ∧ (Q xl → post (x -:: f) mask π))
          post xl mask π)) →
    typed_instr E L I (p ◁ₗ pctx_plug K lt +:: T) (Seq Skip Skip)
      (const (p ◁ₗ pctx_plug K lt' +:: T')) tr.
  Proof.
    intros Hown Hview. destruct (pctx_no_shr K) eqn:Hns; [apply Hown; by rewrite /PctxNoShr Hns|].
    specialize (Hview eq_refl). rename select (PctxVRoot K) into HR.
    rename select (PctxNoRes K) into Hr. rewrite /PctxNoRes in Hr.
    destruct K; try (exfalso; exact HR); simpl in Hns, Hr; try discriminate; try done.
    - destruct (pctx_view_split _ Hns Hr) as (? & κ & K1 & K2 & -> & HK1).
      by apply (type_change_vplace_view_ctx_below _ _ _ _ (GPOwn _ _ K1) κ K2 lt lt' T T' f Q P R).
    - destruct (pctx_view_split _ Hns Hr) as (? & κ' & K1 & K2 & -> & HK1).
      by apply (type_change_vplace_view_ctx_below _ _ _ _ (PUniq _ K1) κ' K2 lt lt' T T' f Q P R).
    - destruct Hview as (_ & Hf & Hn & Ht & HQ & Hv & HT' & Htr).
      eapply typed_instr_tr_impl; [|eapply typed_instr_incl_l;
        [apply (tctx_vplace_shr_change_q E L p _ K lt lt' T T' f Q P R)|apply type_skip2_instr]];
        [|done..].
      intros post [x xl] mask π Hπ. by destruct (Htr _ _ _ _ Hπ).
  Qed.
End view.

(** ** Unsized holes *)

Section fhole.
  Context `{!typeG Σ}.

  (** [K] is a tail path whose other fields block no lifetime: the empty context, or the
      unsized tail of a struct ([GPField L true lb K +[]]) whose head fields [lb] have no
      blocked lifetimes, with such a path [K]. [w]: the empty context only. *)
  Fixpoint pctx_btail {𝔅 𝔄} (w: bool) (K: pctx 𝔅 𝔄) : bool :=
    match K with
    | PHole => true
    | GPField _ u lb K la => negb w && u && hnilb la &&
        (if pat_blk_lfts (PatStruct (hcmap (λ _ lt, lty_pat lt) lb)) is [] then true else false) &&
        pctx_btail w K
    | _ => false
    end.

  (** The hole is on a tail path ([pctx_btail w]) of the pointee of a box of [K]:
      [K = pctx_app K0 (POwn n K2)] with [pctx_btail w K2]. *)
  Fixpoint pctx_nbin {𝔅 𝔄} (w: bool) (K: pctx 𝔅 𝔄) : bool :=
    match K with
    | PHole | PShr _ _ | PResUniq _ _ => false
    | GPOwn b _ K => (negb b && pctx_btail w K) || pctx_nbin w K
    | GPField _ _ _ K _ | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | PElem _ K | PUniq _ K
    | PConcatL K _ _ | PConcatR _ K _ | PAsSlice _ _ K | POpened _ _ _ K
    | PAsArray _ _ _ K | PSliceAt _ _ _ K => pctx_nbin w K
    end.

  (** The hole is on a tail path of the pointee of a box that is not the root of the place
      ([pctx_nbin] below the root pointer of [K]). *)
  Definition pctx_nbfat {𝔅 𝔄} (w: bool) (K: pctx 𝔅 𝔄) : bool :=
    match K with GPOwn _ _ K | PUniq _ K => pctx_nbin w K | _ => false end.

  (** The hole is a whole place of its own metadata, at which an unsized hole may be unfolded or
      converted: below no shared reference, the whole referent of the innermost unique borrow or
      a hole on a tail path of the pointee of a box that is not the root ([pctx_nbfat false]);
      or any hole of a view that is not below a resolved unique borrow. *)
  Definition pctx_fhole {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool :=
    if pctx_no_shr K then (if pctx_uend K is Some _ then true else false) || pctx_nbfat false K
    else negb (wp_res (pctx_pos K)).

  (** The same, with only the whole pointee of a box that is not the root
      ([pctx_nbfat true]) below no shared reference. *)
  Definition pctx_fwhole {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool :=
    if pctx_no_shr K then (if pctx_uend K is Some _ then true else false) || pctx_nbfat true K
    else negb (wp_res (pctx_pos K)).

  Lemma pctx_fhole_own {𝔅 𝔄} (K: pctx 𝔅 𝔄) :
    pctx_fhole K → pctx_no_shr K → is_Some (pctx_uend K) ∨ pctx_nbfat false K = true.
  Proof.
    rewrite /pctx_fhole. intros Hf Hs. destruct (pctx_no_shr K); [|done].
    destruct (pctx_uend K); [by left; eexists|right]. by destruct (pctx_nbfat false K).
  Qed.

  Lemma pctx_fwhole_own {𝔅 𝔄} (K: pctx 𝔅 𝔄) :
    pctx_fwhole K → pctx_no_shr K → is_Some (pctx_uend K) ∨ pctx_nbfat true K = true.
  Proof.
    rewrite /pctx_fwhole. intros Hf Hs. destruct (pctx_no_shr K); [|done].
    destruct (pctx_uend K); [by left; eexists|right]. by destruct (pctx_nbfat true K).
  Qed.

  Lemma pctx_fhole_view {𝔅 𝔄} (K: pctx 𝔅 𝔄) :
    pctx_fhole K → pctx_no_shr K = false → wp_res (pctx_pos K) = false.
  Proof. rewrite /pctx_fhole. intros Hf Hs. rewrite Hs in Hf. by destruct (wp_res _). Qed.

  Lemma pctx_fwhole_view {𝔅 𝔄} (K: pctx 𝔅 𝔄) :
    pctx_fwhole K → pctx_no_shr K = false → wp_res (pctx_pos K) = false.
  Proof. rewrite /pctx_fwhole. intros Hf Hs. rewrite Hs in Hf. by destruct (wp_res _). Qed.

  Lemma pctx_nbin_split {𝔅 𝔄} w (K: pctx 𝔅 𝔄) :
    pctx_nbin w K = true →
    ∃ ℭ (K0: pctx (boxₛ ℭ) 𝔄) n (K2: pctx 𝔅 ℭ), K = pctx_app K0 (POwn n K2) ∧ pctx_btail w K2 = true.
  Proof.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la Lay u lb K IH la|𝔅 𝔄' bo n K IH|𝔅 𝔄l EL tyl i w' K IH|
      𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄s K IH r px|𝔅 𝔄s l K IH px|𝔅 𝔄s w' K IH|
      𝔅 𝔄s n Hn ty K IH|𝔅 𝔄l UL tyl os i w' K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s ltS0 pxS wS K IH];
      simpl; try done.
    - intros H. destruct (IH H) as (ℭ & K0 & n & K2 & -> & ?).
      by exists ℭ, (GPField Lay u lb K0 la), n, K2.
    - intros [H|H]%orb_true_iff.
      + destruct bo; [done|]. exists 𝔄', PHole, n, K. split; [done|exact H].
      + destruct (IH H) as (ℭ & K0 & n' & K2 & -> & ?). by exists ℭ, (GPOwn bo n K0), n', K2.
    - intros H. destruct (IH H) as (ℭ & K0 & n & K2 & -> & ?).
      by exists ℭ, (PSum EL tyl i w' K0), n, K2.
    - intros H. destruct (IH H) as (ℭ & K0 & n & K2 & -> & ?). by exists ℭ, (PUniq κ K0), n, K2.
    - intros H. destruct (IH H) as (ℭ & K0 & n & K2 & -> & ?). by exists ℭ, (PConcatL K0 r px), n, K2.
    - intros H. destruct (IH H) as (ℭ & K0 & n & K2 & -> & ?). by exists ℭ, (PConcatR l K0 px), n, K2.
    - intros H. destruct (IH H) as (ℭ & K0 & n & K2 & -> & ?). by exists ℭ, (PElem w' K0), n, K2.
    - intros H. destruct (IH H) as (ℭ & K0 & n' & K2 & -> & ?). by exists ℭ, (PAsSlice n ty K0), n', K2.
    - intros H. destruct (IH H) as (ℭ & K0 & n & K2 & -> & ?).
      by exists ℭ, (PUnionF UL tyl os i w' K0), n, K2.
    - intros H. destruct (IH H) as (ℭ & K0 & n & K2 & -> & ?). by exists ℭ, (POpened tyo κo κlo K0), n, K2.
    - intros H. destruct (IH H) as (ℭ & K0 & n & K2 & -> & ?). by exists ℭ, (PAsArray ka tya wa K0), n, K2.
    - intros H. destruct (IH H) as (ℭ & K0 & n & K2 & -> & ?). by exists ℭ, (PSliceAt ltS0 pxS wS K0), n, K2.
  Qed.

  Lemma pctx_nbfat_split {𝔅 𝔄} w (K: pctx 𝔅 𝔄) :
    pctx_nbfat w K = true →
    ∃ ℭ (K0: pctx (boxₛ ℭ) 𝔄) n (K2: pctx 𝔅 ℭ),
      K = pctx_app K0 (POwn n K2) ∧ PctxVRoot K0 ∧ pctx_btail w K2 = true.
  Proof.
    intros H. destruct K; cbn [pctx_nbfat] in H; try done;
      destruct (pctx_nbin_split _ _ H) as (ℭ & K0 & n' & K2 & -> & Hb).
    - eexists ℭ, (GPOwn _ _ K0), n', K2. split_and!; [done|apply _|done].
    - eexists ℭ, (PUniq _ K0), n', K2. split_and!; [done|apply _|done].
  Qed.

  Lemma pctx_btail_facts {𝔅 𝔄} w (K: pctx 𝔅 𝔄) :
    pctx_btail w K = true →
    pctx_owned K ∧ pctx_fat K true = true ∧ (w = true → pctx_holeb K = true) ∧
    ∀ lt, pat_blk_lfts (lty_pat (pctx_plug K lt)) = pat_blk_lfts (lty_pat lt).
  Proof.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la Lay u lb K IH la| | | | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH]; cbn [pctx_btail]; try done.
    intros Hb. destruct w; [by simpl in Hb|]. destruct u; [|by simpl in Hb]. destruct la; [|by simpl in Hb].
    match type of Hb with context [match ?c with [] => _ | _ :: _ => _ end] =>
      destruct c eqn:Hlb; [|done] end.
    destruct (IH Hb) as (Ho & Hf & _ & Hp). split_and!; [exact Ho|exact Hf|intros; discriminate|]. intros lt.
    cbn [pctx_plug lty_pat]. move: Hlb.
    rewrite !pat_blk_lfts_struct hcmap_app fmap_app concat_app=> ->. by rewrite /= Hp app_nil_r.
  Qed.

  Lemma pctx_btail_gpos {𝔅 𝔄} w (K: pctx 𝔅 𝔄) s (lt: lty 𝔅) :
    pctx_btail w K = true → wp_part s = false → wp_res s = false → wp_root s = false →
    (wp_uk s = UNone ∨ wp_uk s = URoot ∨ wp_uk s = UTail) → lty_wfg s (pctx_plug K lt) →
    wp_part (pctx_gpos K s) = false ∧ wp_res (pctx_gpos K s) = false ∧
    wp_root (pctx_gpos K s) = false ∧
    (wp_uk (pctx_gpos K s) = UNone ∨ wp_uk (pctx_gpos K s) = URoot ∨ wp_uk (pctx_gpos K s) = UTail) ∧
    (w = true → pctx_gpos K s = s).
  Proof.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la Lay u lb K IH la| | | | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH] in s, lt |- *; cbn [pctx_btail];
      try done.
    intros Hb Hp Hr Hrt Hk Hw. destruct w; [by simpl in Hb|]. destruct u; [|by simpl in Hb]. destruct la; [|by simpl in Hb].
    match type of Hb with context [match ?c with [] => _ | _ :: _ => _ end] =>
      destruct c; [|done] end.
    have Hw' := lty_wfg_plug (GPField Lay true lb PHole +[]) s (pctx_plug K lt) Hw.
    destruct (lty_wfg_node _ _ Hw) as (_ & _ & Hn).
    edestruct (IH (wpos_field s true true) lt Hb) as (Hp' & Hr' & Hrt' & Hk' & _);
      [done|done|done| |exact Hw'|].
    { cbn. destruct Hk as [Hk|[Hk|Hk]]; rewrite Hk; [by left|by right; right|].
      rewrite /lty_wknode Hk in Hn. done. }
    split_and!; [exact Hp'|exact Hr'|exact Hrt'|exact Hk'|intros; discriminate].
  Qed.

  (** The position of a hole on a tail path of the pointee of a box that is not the root, in a
      well-formed place: not a part of a slice place, not below a resolved unique borrow, not the
      root, of a kind that is not a field ([UIn]) nor a slice part; at the whole pointee ([w]),
      the kind of the pointee of a box. *)
  Lemma pctx_nbfat_pos {𝔅 𝔄} w (K: pctx 𝔅 𝔄) (lt: lty 𝔅) :
    pctx_nbfat w K = true → lty_wf (pctx_plug K lt) →
    wp_part (pctx_pos K) = false ∧ wp_res (pctx_pos K) = false ∧ wp_root (pctx_pos K) = false ∧
    (wp_uk (pctx_pos K) = UNone ∨ wp_uk (pctx_pos K) = URoot ∨ wp_uk (pctx_pos K) = UTail) ∧
    (w = true → wp_uk (pctx_pos K) = UNone ∨ wp_uk (pctx_pos K) = URoot).
  Proof.
    intros Hnb. destruct (pctx_nbfat_split w K Hnb) as (ℭ & K0 & n & K2 & -> & _ & Hb).
    rewrite pctx_plug_app /pctx_pos pctx_gpos_app. cbn [pctx_gpos pctx_plug]. intros Hw.
    set s0 := wpos_own (pctx_gpos K0 wpos_top).
    have Hw0 : lty_wfg s0 (pctx_plug K2 lt).
    { have Hw0 := lty_wfg_plug K0 wpos_top _ Hw. by destruct Hw0 as (_ & _ & _ & Hw0). }
    have Hk0 : wp_uk s0 = UNone ∨ wp_uk s0 = URoot.
    { rewrite /s0 /=. destruct (wp_uk _); [by left|by right..]. }
    destruct (pctx_btail_gpos w K2 s0 lt Hb) as (Hp & Hr & Hrt & Hk & Hs); [done|done|done|naive_solver|done|].
    split_and!; [done..|]. intros ->. by rewrite (Hs eq_refl).
  Qed.

  Lemma pctx_gpos_view_root {𝔅 𝔄} (K: pctx 𝔅 𝔄) s :
    wp_root s = false → wp_root (pctx_gpos K s) = false.
  Proof. induction K in s |- *; simpl; try done; intros Hr; apply IHK; by rewrite /= ?Hr. Qed.

  (** Below a shared reference (the first view step), the hole is in a view, not a part of a
      slice place, below no unique borrow of the view, and not at the root. *)
  Lemma pctx_pos_view_facts {𝔅 𝔄} (K: pctx 𝔅 𝔄) :
    pctx_no_shr K = false → pctx_no_res K →
    wp_view (pctx_pos K) = true ∧ wp_part (pctx_pos K) = false ∧ wp_uk (pctx_pos K) = UNone ∧
      wp_root (pctx_pos K) = false.
  Proof.
    rewrite /pctx_pos. generalize wpos_top.
    induction K; simpl; intros s Hs Hr; try discriminate; try done; try by apply IHK.
    destruct (pctx_gpos_view_nopart K wpos_shr) as (? & ? & ?); [done..|].
    split_and!; [done..|by apply pctx_gpos_view_root].
  Qed.
End fhole.

(** ** The fold and unfold rules at any hole

Below a shared reference these are changes of the view ([type_change_vplace_view]). *)
Section rules.
  Context `{!typeG Σ}.

  Lemma type_unfold_vplace_struct_instr {𝔅l 𝔄} `{!TCForall Sized 𝔅l} E L I p Lay (K: pctx (structₛ Lay 𝔅l) 𝔄)
      `{!PctxNoRes K} `{!PctxVRoot K} (tyl: typel 𝔅l) :
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (OfTy (struct_ty Lay tyl))] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl))])
      (λ post '-[x], post -[x]).
  Proof.
    intros Alv. apply (type_change_vplace_view _ _ _ _ K _ _ (λ _, True)).
    - intros ?. apply typed_instr_of_ghost2. by eapply ghost_unfold_vplace_struct.
    - intros _. split_and!; [done|by rewrite /= lty_fold_ofty_fields|by rewrite lty_num_receipts_struct_ofty|apply lty_wf_to_all=> s; apply lty_wfg_unfold_struct; [by apply TCForall_Forall|apply lty_ileafb_hmap_ofty]|intros y _ _; apply ltys_vin_ofty|intros post x mask π Hp; split; [done|intros _; exact Hp]].
  Qed.

  Lemma type_fold_vplace_struct_instr {𝔅l 𝔄} E L I p Lay (K: pctx (structₛ Lay 𝔅l) 𝔄)
      `{!PctxNoRes K} `{!PctxVRoot K} (tyl: typel 𝔅l) :
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl))]
      (Seq Skip Skip) (const +[p ◁ₗ pctx_plug K (OfTy (struct_ty Lay tyl))])
      (λ post '-[x], post -[x]).
  Proof.
    intros Alv. apply (type_change_vplace_view _ _ _ _ K _ _ (λ _, True)).
    - intros ?. apply typed_instr_of_ghost2. by eapply ghost_fold_vplace_struct.
    - intros _. split_and!; [done|by rewrite /= lty_fold_ofty_fields|by rewrite lty_num_receipts_struct_ofty|apply lty_wf_to_all=> s; apply lty_wfg_fold_ofty; [by intros []|done]|done|intros post x mask π Hp; split; [done|intros _; exact Hp]].
  Qed.

  Lemma type_unfold_vplace_uniq_instr {𝔅 𝔄} E L I p (K: pctx (uniq_borₛ 𝔅) 𝔄) `{!PctxNoRes K} `{!PctxVRoot K} (ty: type 𝔅) κ' :
    lctx_lft_alive E L (pctx_lft K ⊓ κ') →
    typed_instr E L I +[p ◁ₗ pctx_plug K (OfTy (&uniq{κ'} ty))] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (UniqLty (OfTy ty) κ')])
      (λ post '-[x], post -[x]).
  Proof.
    intros Alv. apply (type_change_vplace_view _ _ _ _ K _ _ (λ _, True)).
    - intros ?. apply typed_instr_of_ghost2. by eapply ghost_unfold_vplace_uniq.
    - intros _. split_and!; [eapply lctx_lft_alive_incl; [exact Alv|]; iIntros "_ !> _"; iApply lft_incl_subseteq; unfold meet, llft_intersect; set_solver|done|done|apply lty_wf_to_all=> s; by apply lty_wfg_unfold_uniq|done|intros post x mask π Hp; split; [done|intros _; exact Hp]].
  Qed.

  Lemma type_fold_vplace_uniq_instr {𝔅 𝔄} E L I p (K: pctx (uniq_borₛ 𝔅) 𝔄) `{!PctxNoRes K} `{!PctxVRoot K} (ty: type 𝔅) κ' :
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (UniqLty (OfTy ty) κ')] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (OfTy (&uniq{κ'} ty))])
      (λ post '-[x], λ mask π, ∀ d g idx,
        post -[(pctx_set K x.1 (uniq_bor_set_meta (pctx_get K x.1) d g idx), x.2)]
          mask π).
  Proof.
    intros Alv. apply (type_change_vplace_view _ _ _ _ K _ _ (λ _, True)).
    - intros ?. apply typed_instr_of_ghost2. by eapply ghost_fold_vplace_uniq.
    - intros _. split_and!; [done|done|done|apply lty_wf_to_all=> s; apply lty_wfg_fold_ofty; [by intros []|done]|done|intros post [x ζm] mask π Hp; split; [done|]; intros Hs; simpl in *; destruct (pctx_get K x) as [[[[[l y] ξi] d] g] idx] eqn:Hg; move: (Hp d g idx); by rewrite /uniq_bor_set_meta /= Hs].
  Qed.

  Lemma type_unfold_vplace_shr_instr {𝔅 𝔄} E L I p (K: pctx (at_thin_ptrₛ 𝔅) 𝔄) `{!PctxNoRes K}
      `{!PctxVRoot K} κ (ty: type 𝔅) :
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (OfTy (&shr{κ} ty)%T)] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (ShrLty (OfTy ty) κ)])
      (λ post '-[x], post -[x]).
  Proof.
    intros Alv. apply (type_change_vplace_view _ _ _ _ K _ _ (λ _, True)).
    - intros ?. apply typed_instr_of_ghost2. by eapply ghost_unfold_vplace_shr.
    - intros _. split_and!; [done|done|done|apply lty_wf_to_all=> s; by apply lty_wfg_unfold_shr|done|intros post x mask π Hp; split; [done|intros _; exact Hp]].
  Qed.

  Lemma type_fold_vplace_shr_instr {𝔅 𝔄} E L I p (K: pctx (at_thin_ptrₛ 𝔅) 𝔄) `{!PctxNoRes K}
      `{!PctxVRoot K} κ (ty: type 𝔅) :
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (ShrLty (OfTy ty) κ)] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (OfTy (&shr{κ} ty)%T)])
      (λ post '-[x], post -[x]).
  Proof.
    intros Alv. apply (type_change_vplace_view _ _ _ _ K _ _ (λ _, True)).
    - intros ?. apply typed_instr_of_ghost2. by eapply ghost_fold_vplace_shr.
    - intros _. split_and!; [done|done|done|apply lty_wf_to_all=> s; apply lty_wfg_fold_ofty; [by intros []|done]|done|intros post x mask π Hp; split; [done|intros _; exact Hp]].
  Qed.

  Lemma type_unfold_vplace_asslice_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p n `{!ArrayLen n} (K: pctx (arrayₛ n 𝔄) 𝔅)
      `{!PctxNoRes K} `{!PctxVRoot K} (ty: type 𝔄) :
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (OfTy (array_ty n ty))] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (AsSliceLty n ty (SliceLty (OfTy ty)))])
      (λ post '-[x], post -[x]).
  Proof.
    intros Alv. apply (type_change_vplace_view _ _ _ _ K _ _ (λ _, True)).
    - intros ?. apply typed_instr_of_ghost2. by eapply ghost_unfold_vplace_asslice.
    - intros _. split_and!; [done|done|apply lty_num_receipts_le_of_eq, lty_num_receipts_asslice_slice|apply lty_wf_to_all=> s Hs; exact (lty_wfg_ofty_asslice s n ty _ Hs)|done|intros post x mask π Hp; split; [done|intros _; exact Hp]].
  Qed.

  Lemma type_fold_vplace_asslice_instr {𝔄 𝔅} E L I p n `{!ArrayLen n} (K: pctx (arrayₛ n 𝔄) 𝔅)
      `{!PctxNoRes K} `{!PctxVRoot K} (ty: type 𝔄) :
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (AsSliceLty n ty (SliceLty (OfTy ty)))] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (OfTy (array_ty n ty))])
      (λ post '-[x], post -[x]).
  Proof.
    intros Alv. apply (type_change_vplace_view _ _ _ _ K _ _ (λ _, True)).
    - intros ?. apply typed_instr_of_ghost2. by eapply ghost_fold_vplace_asslice.
    - intros _. split_and!; [done|done|by rewrite lty_num_receipts_asslice_slice|apply lty_wf_to_all=> s; apply lty_wfg_asslice_ofty|done|intros post x mask π Hp; split; [done|intros _; exact Hp]].
  Qed.

  Lemma type_fold_vplace_sum_deep_instr {EL 𝔄l 𝔄} E L I p (K: pctx (enumₛ EL 𝔄l) 𝔄) `{!PctxNoRes K} `{!PctxVRoot K}
      (tyl: typel 𝔄l) i :
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (SumLty EL tyl i (OfTy (tyl +!! i)))] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (OfTy (enum_ty EL tyl))])
      (λ post '-[x], post -[x]).
  Proof.
    intros Alv. apply (type_change_vplace_view _ _ _ _ K _ _ (λ _, True)).
    - intros ?.
      eapply typed_instr_tr_impl; [|apply (type_change_vplace_instr _ _ _ _ K static _ _ (=));
        [by apply lctx_lft_alive_static_r|by rewrite lty_fold_sum_ofty|by rewrite lty_size_sum_ofty|
         done|done|by apply pctx_hnsl_nslice|
         apply lty_wf_to_all=> s; apply lty_wfg_fold_ofty; [by intros []|done]|
         by intros ?? ->|apply vplace_conv_sum_fold]].
      intros post [[x₀ ζm] []] mask π Hπ [x₀' ζm'] Hζ Hin (y' & <- & Hx).
      simpl in *. subst. by rewrite pctx_set_get.
    - intros _. split_and!; [done|by rewrite lty_fold_sum_ofty|done|
        apply lty_wf_to_all=> s; apply lty_wfg_fold_ofty; [by intros []|done]|done|intros post x mask π Hp; split; [done|intros _; exact Hp]].
  Qed.

End rules.
