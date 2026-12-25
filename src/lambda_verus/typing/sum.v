From iris.proofmode Require Import proofmode.
From lrust.typing Require Import lft_contexts mod_ty bytes_layout.
From lrust.typing Require Export type.
From guarding Require Import guard tactics guard_later_pers.
From lrust.lifetime Require Import lifetime_full.
Set Default Proof Using "Type".

(** * Enums

[enum_ty EL tyl : type (enumₛ EL 𝔄l)] is an enum whose variants have the payload types
[tyl], laid out by the explicit layout [EL] (see [design_docs/minirust-layout.md], §7.5).
Its value is the [psum] of the values of the variants; the ghost parts are those of the
variant, and the bytes are those of [syn_mty (enumₛ EL 𝔄l)] ([enum_mty]): the payload at
[enum_offset EL 𝔄l i] and the rest of the bytes ([enum_rest_ok], [typing/bytes_layout.v]). *)

Implicit Type (𝔄 𝔅: syn_type) (𝔄l 𝔅l: syn_typel).

Section sum.
  Context `{!typeG Σ}.
        
  Lemma lft_intersect_tyl_lfts_lookup_incl {𝔄l} (tyl: typel 𝔄l) i :
    ⊢ lft_intersect_list (tyl_lfts tyl) ⊑ lft_intersect_list (ty_lfts (tyl +!! i)).
  Proof.
    apply lft_intersect_list_submseteq_incl, sublist_submseteq, tyl_lfts_lookup_sublist.
  Qed.

  (** The check of a variant of an enum: that of its payload, whose references reading their
      referent ([mty_nsafe]) are no more than those of the enum. *)
  (** A value that agrees with a variant at the type of an enum passes the check, or is the
      variant of a value that agrees with the payload. *)
  Lemma enum_mty_variant_agree σ EL 𝔄l (i: fin (length 𝔄l)) fw v :
    fv_agree (syn_mty (enumₛ EL 𝔄l)) (FVVariant (Z.of_nat (fin_to_nat i)) fw) v →
    check_value σ (syn_mty (enumₛ EL 𝔄l)) v ∨
    ∃ w, v = VVariant (Z.of_nat (fin_to_nat i)) w ∧ fv_agree (syn_mty (𝔄l !!ₗ i)) fw w.
  Proof.
    rewrite /syn_mty. cbn [syn_meta]. rewrite /enum_meta. cbn [lm_mty sm_mty].
    rewrite /enum_mty /el_mty.
    destruct v as [| | | | |t w|]; intros Hag; try (by left).
    apply (proj1 (fv_agree_enum _ _ _ _ _ _ _ _)) in Hag as [<- Hag]. move: Hag.
    rewrite check_value_enum Nat2Z.id.
    destruct (zip_with _ _ _ !! fin_to_nat i) as [[[vm o] tg]|] eqn:Hz; [|by left].
    intros Hag. right. exists w. split; [done|]. move: Hag (Hz).
    rewrite lookup_zip_with list_lookup_fmap llookup_lookup /=.
    destruct (el_vars _ !! fin_to_nat i) as [p|]; [|done]. by intros ? [= <- _ _].
  Qed.

  Lemma enum_mty_variant σ EL 𝔄l (i: fin (length 𝔄l)) w :
    check_value σ (syn_mty (enumₛ EL 𝔄l)) (VVariant (Z.of_nat (fin_to_nat i)) w) ∨
    (mty_nsafe (syn_mty (𝔄l !!ₗ i)) ≤ mty_nsafe (syn_mty (enumₛ EL 𝔄l)))%nat ∧
    (check_value σ (syn_mty (𝔄l !!ₗ i)) w →
      check_value σ (syn_mty (enumₛ EL 𝔄l)) (VVariant (Z.of_nat (fin_to_nat i)) w)).
  Proof.
    rewrite /syn_mty. cbn [syn_meta]. rewrite /enum_meta. cbn [lm_mty sm_mty].
    rewrite /enum_mty /el_mty check_value_enum Nat2Z.id.
    destruct (zip_with _ _ _ !! fin_to_nat i) as [[[vm o] tg]|] eqn:Hz; [right|by left].
    move: (Hz). rewrite lookup_zip_with list_lookup_fmap llookup_lookup /=.
    destruct (el_vars _ !! fin_to_nat i) as [p|]; [|done]. intros [= <- _ _].
    split; [|done]. by eapply (mty_nsafe_enum_le _ DInvalid 0 0).
  Qed.

  Program Definition enum_ty {𝔄l} (EL: enum_layout) (tyl: typel 𝔄l)
      : type (enumₛ EL 𝔄l) := {|
    ty_lfts := tyl_lfts tyl;
    ty_E := tyl_E tyl;
    ty_gho_own x d g tid :=
        match to_xsum x return iProp Σ with
          xinj i x0 => @ty_gho_own _ _ (𝔄l !!ₗ i) (tyl +!! i) x0 d g tid
        end ;
    ty_gho_res x d g tid :=
        match to_xsum x return iProp Σ with
          xinj i x0 => @ty_gho_res _ _ (𝔄l !!ₗ i) (tyl +!! i) x0 d g tid
        end ;
    ty_gho_pers x d g tid :=
        match to_xsum x return iProp Σ with
          xinj i x0 => @ty_gho_pers _ _ (𝔄l !!ₗ i) (tyl +!! i) x0 d g tid
        end ;
    ty_meta := syn_meta _; ty_val := syn_val; ty_meta_eq := eq_refl; ty_val_eq _ := eq_refl;
    ty_fval := syn_fval; ty_fval_eq _ := eq_refl;
    ty_shr κ x d g tid :=
        match to_xsum x return iProp Σ with
          xinj i x0 => @ty_shr _ _ (𝔄l !!ₗ i) (tyl +!! i) κ x0 d g tid
        end ;
  |}%I.
  Next Obligation.
    intros 𝔄l EL tyl d g d' g' x tid H1 H2. simpl.
    refine (match (to_xsum x) with | xinj i x0 => _ end).
    apply ty_gho_own_depth_mono; trivial.
  Qed.
  Next Obligation.
    intros 𝔄l EL tyl d g d' g' x tid H1 H2. simpl.
    refine (match (to_xsum x) with | xinj i x0 => _ end).
    apply ty_gho_pers_depth_mono; trivial.
  Qed.
  Next Obligation.
    intros 𝔄l EL tyl x d g tid.
    refine (match (to_xsum x) with | xinj i x0 => _ end).
  Qed.
  Next Obligation.
    intros 𝔄l EL tyl x d g tid.
    refine (match (to_xsum x) with | xinj i x0 => _ end).
    apply ty_gho_pers_impl.
  Qed.
  Next Obligation.
    intros 𝔄l EL tyl κ x d g tid. simpl.
    refine (match (to_xsum x) with | xinj i x0 => _ end).
  Qed.
  Next Obligation.
    intros 𝔄l EL tyl κ κ' x d g tid. simpl.
    refine (match (to_xsum x) with | xinj i x0 => _ end).
    apply ty_shr_lft_mono.
  Qed.
  Next Obligation.
    intros 𝔄l EL tyl κ d g d' g' x tid ??. simpl.
    refine (match (to_xsum x) with | xinj i x0 => _ end).
    by apply ty_shr_depth_mono.
  Qed.
  Next Obligation.
    intros 𝔄l EL tyl E κ x d g tid G ??. simpl.
    refine (match (to_xsum x) with | xinj i x0 => _ end).
    iIntros "#LFT #Incl Pers Gκ G Bor".
    iApply (ty_share with "LFT [] Pers Gκ G Bor"); [done..|].
    iApply (guards_transitive with "Incl []").
    iApply lft_intersect_tyl_lfts_lookup_incl.
  Qed.
  Next Obligation.
    intros 𝔄l EL tyl κ x n d g tid R. simpl.
    replace x with (of_xsum (to_xsum x)); last by rewrite semi_iso'.
    destruct (to_xsum x) as [i x0]. rewrite /= to_xsum_pinj.
    iIntros "#LFT #Incl #Shr".
    iDestruct (ty_shr_guard_proph _ _ _ n _ _ _ R with "LFT [] Shr") as "G".
    { iApply (guards_transitive with "Incl []"). iApply lft_intersect_tyl_lfts_lookup_incl. }
    iApply (proph_grd_laterN_map _ _ _ _ (pinj i) with "G").
    intros π. by rewrite /= psum_map1_pinj.
  Qed.
  Next Obligation.
    intros 𝔄l EL tyl x d g tid. simpl.
    refine (match (to_xsum x) with | xinj i x0 => _ end). apply ty_gho_res_of_own.
  Qed.
  Next Obligation.
    intros 𝔄l EL tyl x d g tid. simpl.
    refine (match (to_xsum x) with | xinj i x0 => _ end). apply ty_gho_pers_of_res.
  Qed.
  Next Obligation.
    intros 𝔄l EL tyl E κ x d g tid G ??. simpl.
    refine (match (to_xsum x) with | xinj i x0 => _ end).
    iIntros "#LFT #Incl Gκ G R".
    iApply (ty_share_res with "LFT [] Gκ G R"); [done..|].
    iApply (guards_transitive with "Incl []").
    iApply lft_intersect_tyl_lfts_lookup_incl.
  Qed.
  Next Obligation. solve_vtable_nil. Qed.
  Next Obligation.
    intros 𝔄l EL tyl E x d g tid G σ fv v ? Hfv Hag. iIntros "#LFT #Gκ G σ Own".
    destruct (to_xsum x) as [i x0] eqn:Hx.
    have Hx' : x = pinj i x0 by rewrite -(semi_iso' to_xsum of_xsum x) Hx.
    subst x. rewrite /= psum_map1_pinj to_xsum_pinj in Hfv.
    destruct (syn_fval x0) as [fw|] eqn:Hw; simpl in Hfv; simplify_eq.
    destruct (enum_mty_variant_agree σ EL 𝔄l i fw v Hag) as [Hc|(w & -> & Hagw)];
      [iFrame; by iApply laterN_except_0_pure_intro|].
    destruct (enum_mty_variant σ EL 𝔄l i w) as [Hc|[Hle Hc]];
      [iFrame; by iApply laterN_except_0_pure_intro|].
    iMod (ty_check with "LFT [] G σ Own") as "(Hcw & $ & $ & $)"; [done|done|done| |].
    { iIntros (Hn). iApply (guards_transitive with "[]"); [iApply "Gκ"; iPureIntro; lia|].
      iApply lft_intersect_tyl_lfts_lookup_incl. }
    iModIntro. by iApply (laterN_except_0_pure_mono with "Hcw").
  Qed.

  Global Instance enum_ty_ne {𝔄l} EL :
    NonExpansive (λ tyl, @enum_ty 𝔄l EL tyl).
  Proof.
    move=> n tyl tyl' Eqv.
    split=>/=.
    - rewrite /tyl_lfts. elim: Eqv=>/= [|>Eqv ? ->]; [done|]. f_equiv. apply Eqv.
    - rewrite /tyl_E. elim: Eqv=>/= [|>Eqv ? ->]; [done|]. f_equiv. apply Eqv.
    - intros x d g tid.
      replace x with (of_xsum (to_xsum x)); last by rewrite semi_iso'.
      refine (match (to_xsum x) with | xinj i x0 => _ end).
      simpl.
      have Eqv': tyl +!! i ≡{n}≡ tyl' +!! i by apply @hlookup_ne.
      unfold ty_gho_own, enum_ty. rewrite to_xsum_pinj. apply Eqv'.
    - intros x d g tid.
      replace x with (of_xsum (to_xsum x)); last by rewrite semi_iso'.
      refine (match (to_xsum x) with | xinj i x0 => _ end).
      simpl.
      have Eqv': tyl +!! i ≡{n}≡ tyl' +!! i by apply @hlookup_ne.
      unfold ty_gho_pers, enum_ty. rewrite to_xsum_pinj. apply Eqv'.
    - intros κ x d g tid.
      replace x with (of_xsum (to_xsum x)); last by rewrite semi_iso'.
      refine (match (to_xsum x) with | xinj i x0 => _ end).
      simpl.
      have Eqv': tyl +!! i ≡{n}≡ tyl' +!! i by apply @hlookup_ne.
      unfold ty_shr, enum_ty. rewrite to_xsum_pinj. apply Eqv'.
  Qed.
End sum.


Section typing.
  Context `{!typeG Σ}.

  Lemma enum_lft_morphism {𝔅 𝔄l} EL (Tl: hlist (λ 𝔄, type 𝔅 → type 𝔄) 𝔄l)
      :
    TCHForall (λ 𝔄, TypeLftMorphism) Tl →
    TypeLftMorphism (λ ty: type 𝔅, @enum_ty _ _ _ EL (Tl +$ ty))%T.
  Proof.
    move=> All.
    set T := λ ty, (tyl_lfts (Tl +$ ty), tyl_E (Tl +$ ty)).
    have [[?[?[?[??]]]]|[?[?[??]]]]:
      ((∃α βs E, (∀ty, ⊢ lft_intersect_list (T ty).1 ≡ₗ α ⊓ ty_lft ty) ∧
        (∀ty, elctx_interp (T ty).2 ⊣⊢
          elctx_interp E ∗ elctx_interp ty.(ty_E) ∗ [∗ list] β ∈ βs, lifetime_full.llft_incl β (ty_lft ty))) ∨
      (∃α E, (∀ty, ⊢ lft_intersect_list (T ty).1 ≡ₗ α) ∧
        (∀ty, elctx_interp (T ty).2 ⊣⊢ elctx_interp E))); [|by eleft|by eright].
    induction All as [|???? H ? IH]=>/=.
    { right. exists static, []. split=> ?; by [|apply lft_equiv_refl]. }
    setoid_rewrite lft_intersect_list_app.
    destruct (Xl).
    { inv_hlist xl => ???.
      simpl. destruct H as [α βs E Hα HE | α E Hα HE].
      - left; exists α, βs, E; split.
        + move => ty /=. by rewrite lft_intersect_right_id.
        + move => ty /=; cbn. by rewrite app_nil_r.
      - right; exists α, E; split.
        + move => ty /=. by rewrite lft_intersect_right_id.
        + move => ty /=; cbn. by rewrite app_nil_r.
    }
    case IH=> [[α[βs[E[Hα HE]]]]|[α[E[Hα HE]]]];
    case H=> [α' βs' E' Hα' HE'|α' E' Hα' HE'].
    - left. exists (α' ⊓ α), (βs' ++ βs), (E' ++ E). split=> ?.
      + iApply lft_equiv_trans.
        { iApply lft_intersect_equiv_proper; [iApply Hα'|iApply Hα]. }
        rewrite -!assoc (comm (⊓) _ (α ⊓ _)) -!assoc.
        repeat iApply lft_intersect_equiv_proper; try iApply lft_equiv_refl.
        iApply lft_intersect_equiv_idemp.
      + rewrite !elctx_interp_app HE' HE big_sepL_app -!assoc.
        iSplit; iIntros "#H"; repeat iDestruct "H" as "[?H]"; iFrame "#".
    - left. exists (α' ⊓ α), βs, (E' ++ E). split=> ?.
      + rewrite -assoc. iApply lft_intersect_equiv_proper; [iApply Hα'|iApply Hα].
      + by rewrite !elctx_interp_app HE' HE -!assoc.
    - left. exists (α' ⊓ α), βs', (E' ++ E). split=> ?.
      + rewrite -!assoc (comm (⊓) α _) !assoc.
        iApply lft_intersect_equiv_proper; [iApply Hα'|iApply Hα].
      + rewrite/= !elctx_interp_app HE' HE -!assoc.
        iSplit; iIntros "#H"; repeat iDestruct "H" as "[? H]"; iFrame "#".
    - right. exists (α' ⊓ α), (E' ++ E). split=> ?.
      + iApply lft_intersect_equiv_proper; [iApply Hα'|iApply Hα].
      + by rewrite !elctx_interp_app HE HE'.
  Qed.

  Global Instance enum_type_ne {𝔄 𝔅l} EL (T: type 𝔄 → typel 𝔅l)
      :
    ListTypeNonExpansive T → TypeNonExpansive (λ ty, @enum_ty _ _ _ EL (T ty))%T.
  Proof.
    move=> [Tl[->All]].
    split=>/=.
    - apply enum_lft_morphism. eapply TCHForall_impl; [|done]. by move=> >[].
    - move=> ? ty ty' H1 H2 H3 H4 H5 x d g tid.
      unfold enum_ty, ty_gho_own. simpl.
      refine (match (to_xsum x) with | xinj i x0 => _ end).
      eapply TCHForall_lookup in All. rewrite !hlookup_apply.
      by apply All.
    - move=> ? ty ty' H1 H2 H3 H4 H5 x d g tid.
      unfold enum_ty, ty_gho_pers. simpl.
      refine (match (to_xsum x) with | xinj i x0 => _ end).
      eapply TCHForall_lookup in All. rewrite !hlookup_apply.
      by apply All.
    - move=> ? ty ty' H1 H2 H3 H4 H5 κ x d g tid.
      unfold enum_ty, ty_shr. simpl.
      refine (match (to_xsum x) with | xinj i x0 => _ end).
      eapply TCHForall_lookup in All. rewrite !hlookup_apply.
      by apply All.
  Qed.

  Global Instance enum_type_contractive {𝔄 𝔅l} EL (T: type 𝔄 → typel 𝔅l)
      :
    ListTypeContractive T → TypeContractive (λ ty, @enum_ty _ _ _ EL (T ty))%T.
  Proof.
    move=> [Tl[->All]].
    split=>/=.
    - apply enum_lft_morphism. eapply TCHForall_impl; [|done]. by move=> >[].
    - move=> ? ty ty' H1 H2 H3 H4 H5 x d g tid.
      unfold enum_ty, ty_gho_own. simpl.
      refine (match (to_xsum x) with | xinj i x0 => _ end).
      eapply TCHForall_lookup in All. rewrite !hlookup_apply.
      by apply All.
    - move=> ? ty ty' H1 H2 H3 H4 H5 x d g tid.
      unfold enum_ty, ty_gho_pers. simpl.
      refine (match (to_xsum x) with | xinj i x0 => _ end).
      eapply TCHForall_lookup in All. rewrite !hlookup_apply.
      by apply All.
    - move=> ? ty ty' H1 H2 H3 H4 H5 κ x d g tid.
      unfold enum_ty, ty_shr. simpl.
      refine (match (to_xsum x) with | xinj i x0 => _ end).
      eapply TCHForall_lookup in All. rewrite !hlookup_apply.
      by apply All.
  Qed.

  Global Instance enum_copy {EL 𝔄l} (tyl: typel 𝔄l) : ListCopy tyl → Copy (enum_ty EL tyl).
  Proof.
    move=> ?. have Copy: ∀i, Copy (hlookup tyl i).
    { move=> *. by apply TCHForall_lookup. }
    split.
    - apply _.
    - intros x d g tid. unfold ty_gho_own, enum_ty.
      refine (match (to_xsum x) with | xinj i x0 => _ end).
    - intros κ x d g tid. unfold ty_shr, ty_gho_own, enum_ty.
      refine (match (to_xsum x) with | xinj i x0 => _ end).
      have Cpyi := Copy i. apply copy_shr.
  Qed.

  Global Instance enum_send {EL 𝔄l} (tyl: typel 𝔄l) : ListSend tyl → Send (enum_ty EL tyl).
  Proof.
    move=> ?. have Send: ∀i, Send (hlookup tyl i).
    { move=> *. by apply TCHForall_lookup. }
    intros tid tid' x d g. unfold ty_gho_own, enum_ty.
    refine (match (to_xsum x) with | xinj i x0 => _ end). apply Send.
  Qed.

  Global Instance enum_sync {EL 𝔄l} (tyl: typel 𝔄l) : ListSync tyl → Sync (enum_ty EL tyl).
  Proof.
    move=> ?. have Sync: ∀i, Sync (hlookup tyl i).
    { move=> *. by apply TCHForall_lookup. }
    intros tid tid' x d g.
   
    unfold ty_gho_own, ty_gho_pers, ty_shr, enum_ty.
    refine (match (to_xsum x) with | xinj i x0 => _ end).
    destruct (Sync i tid tid' x0 d g) as [Hb [Hc Hd]].
    split; last split; trivial.
  Qed.

  Lemma enum_resolve {EL 𝔄l} E L (tyl: typel 𝔄l) Φl :
    resolvel E L tyl Φl →
    resolve E L (enum_ty EL tyl) (λ s, let 'xinj i x := to_xsum s in (Φl -!! i) x).
  Proof.
    iIntros (Rslv G vπ x ??? Ti Ma) "#LFT #LCNT #PROPH #E #L G T".
    unfold ty_gho_own, enum_ty.
    refine (match (to_xsum x) with | xinj i x0 => _ end).
    eapply HForall_1_lookup in Rslv.
    instantiate (1 := i) in Rslv.
    iApply (Rslv with "[] [] [] [] [] G T"); trivial.
  Qed.

  Global Instance enum_res_own {EL 𝔄l} (tyl: typel 𝔄l) :
    TCHForall (λ 𝔄, @ResOwn _ _ 𝔄) tyl → ResOwn (enum_ty EL tyl).
  Proof.
    move=> Hres x d g tid. rewrite /ty_gho_res /ty_gho_own /=.
    refine (match (to_xsum x) with | xinj i x0 => _ end).
    have ?: ResOwn (tyl +!! i) by apply TCHForall_lookup. by rewrite res_own.
  Qed.

  Lemma enum_resolve_just {EL 𝔄l} E L (tyl: typel 𝔄l) :
    HForall (λ _ ty, resolve E L ty (const (const True))) tyl → resolve E L (enum_ty EL tyl) (const (const True)).
  Proof. move=> ?. apply resolve_just. Qed.

  Lemma psum_map_p2lookup_pinj {𝔄l 𝔅l} {F G}
      (f : ∀ 𝔄 𝔅, F 𝔄 𝔅 → G 𝔄 → G 𝔅)
      (fl : plist2 F 𝔄l 𝔅l)
      (i : fin (length 𝔄l))
      (x0 : G (𝔄l !!ₗ i))
  : 
      psum_map (f -2<$> fl) (pinj i x0) =
        pinj (fin_renew_by_plist2 fl i) (f _ _ (fl -2!! i) x0).
  Proof.
      generalize x0. generalize i. generalize fl. generalize f. generalize 𝔅l.
      clear x0. clear i. clear fl. clear f. clear 𝔅l.
      induction 𝔄l; intros 𝔅l f fl i x0.
      - inversion i.
      - destruct 𝔅l; first by contradiction. destruct fl as [f1 fl1].
        simpl in i. inv_fin i.
        + intros x0. trivial.
        + intros i x0. simpl. rewrite IH𝔄l. trivial.
  Qed.

  Lemma syn_bincl_enum_map {𝔄l 𝔅l} EL (fl: plist2 (λ 𝔄 𝔅, 𝔄 →ₛ 𝔅) 𝔄l 𝔅l) :
    (∀ i, syn_bincl (fl -2!! i)) → syn_bincl (enum_mapₛ EL fl).
  Proof.
    intros Hb.
    have Hly : enum_ly EL 𝔄l = enum_ly EL 𝔅l.
    { destruct (proj1 (syn_layouts_eq _ _) (layout_plist2_bincl fl Hb)) as [Hs Ha].
      apply enum_lay_layouts; [apply syn_mty_wf_list|apply syn_mty_wf_list|done|done|
        apply syn_pbytes_sizes|apply syn_pbytes_sizes|apply syn_pbytes_le_mtys|
        apply syn_pbytes_le_mtys|].
      eapply Forall2_impl; [exact (pbytes_plist2_bincl fl Hb)|]. by intros ?? []. }
    have Hoffset : ∀ j, enum_offset EL 𝔄l j = enum_offset EL 𝔅l j by intros; rewrite /enum_offset Hly.
    have Hsize : enum_size EL 𝔄l = enum_size EL 𝔅l by rewrite /enum_size Hly.
    have Hdiscr : enum_discr EL 𝔄l = enum_discr EL 𝔅l by rewrite /enum_discr Hly.
    split; [by rewrite !syn_bsize_enum|].
    split; [|split; [|split; [by rewrite !syn_align_enum Hly|by intros ??]]].
    - intros x R fbs.
      replace x with (@of_xsum _ (~~) (𝔄l) (to_xsum x)); last by rewrite semi_iso'.
      destruct (to_xsum x) as [i y]. simpl.
      rewrite psum_map_p2lookup_pinj !syn_fbytes_enum //.
      destruct (Hb i) as (Hs & Hf & _ & _ & Hv).
      rewrite /enum_rest_ok /enum_reads_valid fin_to_nat_fin_renew -Hoffset -Hsize -Hdiscr -Hs.
      rewrite /pb_read_eq in Hv. setoid_rewrite <-Hv. by setoid_rewrite (Hf y).
    - intros x.
      replace x with (@of_xsum _ (~~) (𝔄l) (to_xsum x)); last by rewrite semi_iso'.
      destruct (to_xsum x) as [i y]. intros R fbs fv fv' Hbx Hx Hx'.
      have Hx'' : syn_fval (𝔄:=enumₛ EL 𝔅l)
          (pinj (fin_renew_by_plist2 fl i) ((fl -2!! i) ~~$ₛ y)) = Some fv'.
      { rewrite -psum_map_p2lookup_pinj. exact Hx'. }
      apply (syn_fbytes_enum R i y) in Hbx as (b1 & fp & b2 & _ & _ & Hfp).
      destruct (mcells_enum_pinj i y fv Hx) as (fy & Hfy & ->).
      destruct (mcells_enum_pinj (fin_renew_by_plist2 fl i) ((fl -2!! i) ~~$ₛ y) fv' Hx'')
        as (fy' & Hfy' & ->).
      destruct (Hb i) as (_ & _ & Hc & _). rewrite fin_to_nat_fin_renew -Hoffset (Hc y R fp fy fy') //.
  Qed.

  (** An enum at another, equal, layout parameter. *)
  Lemma syn_bincl_enum_relay {𝔄l} EL EL' : EL = EL' → syn_bincl (enum_relayₛ (𝔄l:=𝔄l) EL EL').
  Proof. intros <-. apply syn_bincl_same; [done|by intros ??|]. by intros ?. Qed.

  Lemma enum_subtype {EL 𝔄l 𝔅l} E L (tyl: typel 𝔄l) (tyl': typel 𝔅l) fl :
    subtypel E L tyl tyl' fl → subtype E L (enum_ty EL tyl) (enum_ty EL tyl') ((enum_mapₛ EL fl)).
  Proof. 
    move=> Subs. iIntros "L".
    iAssert (□ (elctx_interp E -∗ tyl_lft tyl' ⊑ tyl_lft tyl))%I as "#InLft".
    {
      iInduction Subs as [|?????????? Sub Subs] "IH".
      { iIntros "!>_". by iApply lft_incl_refl. }
      iDestruct (Sub with "L") as "#Sub".
      destruct Xl.
      { destruct Yl => //. 
        inv_hlist xl; inv_hlist yl => /= _.
        iIntros "!> E /=". 
        iDestruct ("Sub" with "E") as "#(_&Hlfts&?)". 
        by rewrite /tyl_lft/tyl_lfts /= !app_nil_r. }
      iDestruct ("IH" with "L") as "#IH'".
      iIntros "!> E /=". iDestruct ("Sub" with "E") as "#[_ [? _]]".
      iDestruct ("IH'" with "E") as "#?".
      rewrite /tyl_lft !lft_intersect_list_app. by iApply lft_intersect_mono. }
    move/subtypel_llctx_lookup in Subs. iDestruct (Subs with "L") as "#InTyl".
    iIntros "!> #E".
    iSpecialize ("InLft" with "E"). iSpecialize ("InTyl" with "E").
    (* iSplit; simpl; [iPureIntro; by f_equal|]. iSplit; [done|]. *)
    (* iSplit; first iModIntro; iIntros "*". *)
    (* iDestruct ("InTyl" $! i) as (?) "[#?[#InOwn %Hphys]]". *)
    iAssert ⌜∀ i, syn_bincl (fl -2!! i)⌝%I as %Hb.
    { rewrite bi.pure_forall. iIntros (i). by iDestruct ("InTyl" $! i) as "[$ _]". }
    iSplit; [iPureIntro; by apply syn_bincl_enum_map|].
    iSplit; [done|].
    iSplit. { (* gho *)
      iModIntro. iIntros (x d g tid).
      replace x with (@of_xsum _ (~~) (𝔄l) (to_xsum x)); last by rewrite semi_iso'; trivial.
      refine (match (to_xsum x) with | xinj i x0 => _ end).
    
      iDestruct ("InTyl" $! i) as "(_ & Incl & #Gho & _)".
      iSpecialize ("Gho" $! x0 d g tid). simpl.
      
      rewrite psum_map_p2lookup_pinj.
      (*replace (psum_map (@syn_type_morphism_fn -2<$> fl) (pinj i x0))
         with (pinj (fin_renew_by_plist2 fl i) ((~~!ₛ) (fl -2!! i) x0)).
        2: { symmetry. apply psum_map_p2lookup_pinj. }*)
      unfold ty_gho_own, enum_ty. rewrite to_xsum_pinj. rewrite to_xsum_pinj. iFrame "Gho".
    } 
    iSplit. { (* gho_pers *)
      iModIntro. iIntros (x d g tid).
      replace x with (@of_xsum _ (~~) (𝔄l) (to_xsum x)); last by rewrite semi_iso'; trivial.
      refine (match (to_xsum x) with | xinj i x0 => _ end).
      iDestruct ("InTyl" $! i) as "(_ & Incl & _ & #GhoPers & _)".
      iSpecialize ("GhoPers" $! x0 d g tid). simpl.
      rewrite psum_map_p2lookup_pinj.
      unfold ty_gho_pers, enum_ty. rewrite to_xsum_pinj. rewrite to_xsum_pinj. iFrame "GhoPers".
    }
    { (* shr *)
      iModIntro. iIntros (κ x d g tid).
      replace x with (@of_xsum _ (~~) (𝔄l) (to_xsum x)); last by rewrite semi_iso'; trivial.
      refine (match (to_xsum x) with | xinj i x0 => _ end).
      iDestruct ("InTyl" $! i) as "(_ & Incl & _ & _ & #Shr)".
      iSpecialize ("Shr" $! κ x0 d g tid). simpl.
      rewrite psum_map_p2lookup_pinj.
      unfold ty_shr, enum_ty. rewrite to_xsum_pinj. rewrite to_xsum_pinj. iFrame "Shr".
    }
  Qed.

  Lemma enum_eqtype {EL 𝔄l 𝔅l} E L (tyl: typel 𝔄l) (tyl': typel 𝔅l) fl gl :
    eqtypel E L tyl tyl' fl gl →
    eqtype E L (enum_ty EL tyl) (enum_ty EL tyl') ((enum_mapₛ EL fl)) ((enum_mapₛ EL gl)).
  Proof.
    move=> /eqtypel_subtypel[??]. by split; apply enum_subtype.
  Qed.

  (** An enum at another, equal, layout parameter. *)
  Lemma enum_relay_eqtype {𝔄l} E L EL EL' (tyl: typel 𝔄l) :
    EL = EL' →
    eqtype E L (enum_ty EL tyl) (enum_ty EL' tyl) (enum_relayₛ EL EL') (enum_relayₛ EL' EL).
  Proof. intros <-. eapply eqtype_eq; [apply eqtype_refl|by apply extensₛ..]. Qed.
  
End typing.

Global Hint Resolve enum_resolve | 5 : lrust_typing.
(* After [enum_resolve], which learns the predicates of the variants. *)
Global Hint Resolve enum_resolve_just | 10 : lrust_typing.
Global Hint Resolve enum_subtype enum_eqtype : lrust_typing.
