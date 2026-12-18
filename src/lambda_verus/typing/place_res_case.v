(** * Case analysis on enums inside resolved referents

  A runtime case ([case: GetDiscr …]) on an enum place in the view of the referent of a
  resolved unique borrow ([PResUniq κ K2] on the path, [design_docs/view-case-handover.md]).
  The view owns nothing: the discriminant is read through the guards of the view (as the
  reads in views, [wp_view_racc] of [place_read.v]), and the view is closed at the new hole
  ([view_pctx_acc]); the value of the referent does not change.
  - An [OfTy] enum ([wp_view_case_ofty]) is unfolded into the sum place at the variant of its
    value, [SumLty EL tyl j (OfTy (tyl +!! j))]: its view is a shared view of the enum
    ([wp_get_discr_shr_view]), which gives the view of the sum place ([view_ofty_sum]). Below a
    shared reference in the view, the shared view of the referent is pushed to the hole
    ([shr_pctx_view]) and the shared reference keeps its folded type.
  - An enum at any variant ([wp_view_case_sumany]) becomes the sum place at the variant of its
    value (the views coincide, [view_sumany_sum]); the discriminant is read from the guard of
    the rest of the bytes of the variant if no read of the discriminator overlaps the payload
    ([wp_discr_expr_rest_grd], [discr_rest]), and else also through the guards of the bytes of
    the valid reads of the payload, which owns its bytes ([wp_discr_expr_rest_view],
    [lty_forget]; [sumany_discr]).
  The rules are for the resolved unique borrow at the root ([p ◁ₗ pctx_plug (PResUniq κ K2) _],
  [type_case_vplace_res_view], [type_case_vplace_res_view_sumany]) and at the hole of an owned
  path ([p ◁ₗown{n} pctx_plug K1 (ResUniqLty (pctx_plug K2 _) κ)], [type_case_oplace_res_view],
  [type_case_oplace_res_view_sumany]: the pointer of the borrow is loaded first). The address of
  the hole is computed first (with the credits of a time receipt, or of the step of [GetDiscr]
  if it is the root itself); the reads of the discriminator follow, each with the credits of a
  time receipt ([vcase_read]). The hole is closed at the same masks and denotation, so the bytes
  of the unfolded unions on the path in the view do not change ([hole_vsame]). *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export type ltype lpath vplace place_own place_sum place_sum_any.
From lrust.typing Require Import type_context programs lft_contexts uniq_util bytes_layout value_ctx
  pctx_acc pctx_tree place_pshr place_res place_res_view place_res_ops place_read sum bmask_plug
  view_discr.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅: syn_type.

Section view_case.
  Context `{!typeG Σ}.

  (** ** Conversions of the hole in a view *)

  (** The view of an [OfTy] enum at a variant [j] is its shared view, and the view of the sum
      place at [j]. *)
  Lemma view_ofty_sum {EL 𝔄l} κ m (tyl: typel 𝔄l) (j: fin (length 𝔄l)) a ζm q d g tid (l: loc) :
    lty_view (OfTy (enum_ty EL tyl)) κ m (lty_pat (OfTy (enum_ty EL tyl)))
      (lty_rfn (OfTy (enum_ty EL tyl)) (pinj j a) ζm q) d g tid l ⊢
    shr_view κ (enum_ty EL tyl) (pinj j a) d g tid l ∗
    lty_view (SumLty EL tyl j (OfTy (tyl +!! j))) κ m (lty_pat (SumLty EL tyl j (OfTy (tyl +!! j))))
      (lty_rfn (SumLty EL tyl j (OfTy (tyl +!! j))) (pinj j a) ζm q) d g tid l.
  Proof.
    rewrite lty_rfn_sum_in. cbn [lty_view lty_pat lty_rfn].
    rewrite /view_leaf /view_sum /prfn_sum psum_proj_pinj.
    iIntros "(%x & -> & #Pt & #Shr)".
    iEval (rewrite vbytes_grd_sized) in "Pt".
    iDestruct (bytes_grd_sum _ _ _ j (tyl +!! j) with "Pt") as "[#R #Pt']".
    iDestruct (bytes_grd_valid with "Pt'") as %Hv. rewrite ty_bsize_eq in Hv.
    have ? : Sized (𝔄l !!ₗ j) := ptr_valid_range_Sized _ Hv.
    iSplit. { rewrite /shr_view vbytes_grd_sized. by iFrame "Pt Shr". }
    iFrame "R". iExists a. iSplit; [done|]. rewrite vbytes_grd_sized -enum_shr_pinj.
    by iFrame "Pt' Shr".
  Qed.

  (** The view of an enum at any variant, at the variant [j] of its value: the guard of the
      rest of the bytes of the variant, and the view of the sum place at [j] (at the same
      refinement). *)
  Lemma view_sumany_sum {EL 𝔄l} κ m (lts: hlist lty 𝔄l) (j: fin (length 𝔄l)) a ζm q d g tid
      (l: loc) :
    lty_view (SumAnyLty EL lts) κ m (lty_pat (SumAnyLty EL lts))
      (lty_rfn (SumAnyLty EL lts) (pinj j a) ζm q) d g tid l ⊢
    enum_rest_grd (@[κ]) (g+1) EL 𝔄l j l ∗
    lty_view (SumLty EL (sumany_tyl lts) j (lts +!! j)) κ m
      (lty_pat (SumLty EL (sumany_tyl lts) j (lts +!! j)))
      (lty_rfn (SumLty EL (sumany_tyl lts) j (lts +!! j)) (pinj j a) ζm q) d g tid l.
  Proof.
    rewrite lty_rfn_sumany_pinj lty_rfn_sum_in. cbn [lty_view].
    rewrite /view_sum_any /view_sum /prfn_sum to_xsum_pinj psum_proj_pinj hmap_hlookup pat_nth_sumany.
    iIntros "[#R V]". iFrame "R". iExact "V".
  Qed.

  (** The refinements of the hole before and after the case, at a value of variant [j]: the
      conditions of [res_upers_hole_change] (and the masks and denotations of [hole_vsame]). *)
  Definition hole_res_ok {EL 𝔄l} (lt0: lty (enumₛ EL 𝔄l)) (lt1: fin (length 𝔄l) → lty (enumₛ EL 𝔄l))
      : Prop :=
    ∀ j a ζm q, let r := lty_rfn lt0 (pinj j a) ζm q in let r' := lty_rfn (lt1 j) (pinj j a) ζm q in
      (∀ n π, prfn_bmask r' n π = prfn_bmask r n π) ∧ (∀ π, prfn_den r' π = prfn_den r π) ∧
      prfn_wit r' = prfn_wit r ∧
      (lty_ruleaf (lt1 j) = lty_ruleaf lt0 ∨
        lty_ruleaf lt0 = Some true ∧ lty_ruleaf (lt1 j) = Some false ∧
        ∀ π, prfn_den r π = vπ (prfn_wit r) π).

  Lemma hole_res_ok_ofty {EL 𝔄l} (tyl: typel 𝔄l) :
    hole_res_ok (OfTy (enum_ty EL tyl)) (λ j, SumLty EL tyl j (OfTy (tyl +!! j))).
  Proof.
    intros j a ζm q. cbn zeta. rewrite lty_rfn_sum_in. cbn [lty_rfn]. split_and!.
    - intros n π. by rewrite prfn_bmask_sum !prfn_bmask_inl /= list_inserts_replicate_none.
    - intros π. rewrite prfn_den_sum !prfn_den_in /= psum_map1_pinj. done.
    - rewrite prfn_wit_in /prfn_sum /= psum_map1_pinj prfn_wit_in. done.
    - right. split_and!; [done|done|]. intros π. by rewrite prfn_den_in prfn_wit_in.
  Qed.

  Lemma hole_res_ok_sumany {EL 𝔄l} (lts: hlist lty 𝔄l) :
    hole_res_ok (SumAnyLty EL lts) (λ j, SumLty EL (sumany_tyl lts) j (lts +!! j)).
  Proof.
    intros j a ζm q. cbn zeta. rewrite lty_rfn_sumany_pinj lty_rfn_sum_in. split_and!; [done..|].
    by left.
  Qed.

  (** The reads of the discriminator of an enum at [lh] at the variant [j], through [G] (the
      credits of each read from a time receipt), after which [V] holds. *)
  Definition vcase_read (EL: enum_layout) (𝔄l: syn_typel) (j: fin (length 𝔄l)) (lh: loc)
      (G V: iProp Σ) (M: nat) : iProp Σ :=
    ∀ E' n (Ψ: val → iProp Σ),
      ⌜↑advN ∪ ↑timeN ⊆ E' ∧ ↑NllftG ⊆ E' ∖ ↑advN ∧ (2 * (M + 1) ≤ advance_credits n)%nat⌝ -∗
      time_ctx -∗ ⧖n -∗ G -∗ (G -∗ V -∗ Ψ (MLitV (VInt (Z.of_nat (fin_to_nat j))))) -∗
      WP discr_expr (enum_discr EL 𝔄l) lh @ E' {{ Ψ }}.

  (** ** The case on an [OfTy] enum in a view

      The view of [K[OfTy (enum_ty EL tyl)]] at [κ] (the referent of a resolved unique
      borrow at [l]), whose hole is at the variant [j]: the address of the hole is computed
      from [e] (as in [wp_view_racc]), the discriminant [j] is read from the shared view of
      the hole, and the view is given back at the sum place at [j]. *)
  Lemma wp_view_case_ofty {EL 𝔄l 𝔅} E (K: pctx (enumₛ EL 𝔄l) 𝔅) `{!pctx_read K} `{!PctxSized K}
      κ (tyl: typel 𝔄l) (j: fin (length 𝔄l)) a m z ζm q d g tid (l: loc) M (G R: iProp Σ)
      (e: expr) (Φ: val → iProp Σ) :
    ↑NllftG ⊆ E → pctx_mok K false → Timeless G →
    d ≤ M → g ≤ M → pctx_get K z = pinj j a →
    (G &&{↑NllftG}&&> @[pctx_lft' K κ]) -∗ G -∗ £(view_cred M) -∗
    lty_view (pctx_plug K (OfTy (enum_ty EL tyl))) κ m (pctx_pat K (lty_pat (OfTy (enum_ty EL tyl))))
      (pctx_rfn K z ζm q (lty_rfn (OfTy (enum_ty EL tyl)) (pctx_get K z) ζm (pctx_path K q)))
      d g tid l -∗
    WP e @ E {{ v, ⌜v = #(l)⌝ ∗ R }} -∗
    (∀ lh: loc, ⌜loc_aligned lh (syn_align (enumₛ EL 𝔄l))⌝ -∗ R -∗ G -∗
      vcase_read EL 𝔄l j lh G
        (lty_view (pctx_plug K (SumLty EL tyl j (OfTy (tyl +!! j)))) κ m
          (pctx_pat K (lty_pat (SumLty EL tyl j (OfTy (tyl +!! j)))))
          (pctx_rfn K z ζm q (lty_rfn (SumLty EL tyl j (OfTy (tyl +!! j))) (pctx_get K z) ζm
            (pctx_path K q))) d g tid l) M -∗
      Φ #lh) -∗
    WP pctx_expr K e @ E {{ Φ }}.
  Proof.
    intros HE Hmk ? Hd Hg Hz.
    iIntros "#Gs G £ V WPe HΦ".
    set lt0 := OfTy (enum_ty EL tyl). set lt1 := SumLty EL tyl j (OfTy (tyl +!! j)).
    have Hf1 : lty_fold lt1 = lty_fold lt0 by apply lty_fold_sum_ofty.
    destruct (pctx_read_split K ltac:(assumption))
      as [(HK & Hsw & Htm)|[(𝔅' & κ' & K1 & K2 & -> & HK1 & Hsw & Htm)|
        (𝔅' & κ' & K1 & K2 & -> & HK1 & Hsw & Htm & _)]].
    - (* Below no shared reference: the hole is accessed in the view. *)
      have ? : PctxNoShr K := HK. have ? : PctxSwf K := conj Hsw Htm.
      iDestruct (view_pctx_acc_gen K κ lt0 m (lty_pat lt0) _ z ζm q d g tid l G with "Gs V")
        as (dh gh) "([%Hdh [%Hgh [%Hin %Hno]]] & Vh & #Gp & [Cl _])"; [solve_lshape|by apply lty_rfn_pmeta|].
      iEval (rewrite Hz) in "Vh".
      iDestruct (view_ofty_sum with "Vh") as "[#Vs Vh]".
      iAssert (G &&{↑NllftG}&&> @[pctx_slft K κ])%I as "#Gsl".
      { iApply (guards_transitive with "Gs"). by iApply pctx_lft'_slft. }
      iDestruct (lc_weaken (2 * (g + 1) * pctx_dlev K + (gh + 1)) with "£") as "[£s £d]";
        [rewrite /view_cred; nia|].
      iMod (shr_view_enum_aligned E with "Gsl G £d Vs") as "[G %Hal]"; [done|].
      iApply (wp_pctx_sexpr E K (lty_size lt0) (g + 1) G z l e); [done|by apply pctx_mokb_flag|].
      iApply (wp_wand with "WPe"). iIntros (v) "[-> R]".
      iFrame "Gp £s G". iSplit; [done|]. iIntros "G".
      iApply ("HΦ" with "[//] R G"). iIntros (E' n Ψ (?&?&?)) "TIME ⧖ G HΨ".
      iApply (wp_discr_expr_shr_view with "TIME ⧖ Gsl G Vs"); [done|done|lia|].
      iIntros "G". iApply ("HΨ" with "G").
      iApply ("Cl" $! lt1 (lty_pat lt1) (lty_rfn lt1 (pctx_get K z) ζm (pctx_path K q)) dh gh d g
        with "[%] [%] [%] [%] [%] [%] [%] [Vh]").
      + by rewrite !lty_size_fold Hf1.
      + exact Hf1.
      + right. by intros [].
      + by rewrite !prfn_pmeta_sized.
      + apply lty_rfn_lshape.
      + lia.
      + right. rewrite Hz.
        destruct (hole_res_ok_ofty (EL:=EL) tyl j a ζm (pctx_path K q)) as (? & ? & _).
        by apply hole_vsame_nil.
      + rewrite Hz. iExact "Vh".
    - (* Below a shared reference at the hole of [K1] in the view. *)
      have ? : PctxNoShr K1 := HK1. have ? : PctxSwf K1 := conj Hsw Htm.
      rewrite pctx_get_app in Hz.
      rewrite !pctx_plug_app !pctx_pat_app !pctx_rfn_app pctx_expr_app // pctx_lft'_app //.
      cbn [pctx_plug pctx_pat pctx_rfn pctx_get pctx_lft'].
      iDestruct (view_pctx_shr_no_opened with "V") as "[V [%Hno1 %Hno2]]".
      rewrite (pctx_lft'_slft_noshr K1) //.
      set y := pctx_get K1 z. set κh := pctx_slft K1 κ.
      set sl0 := ShrLty (pctx_plug K2 lt0) κ'. set sl1 := ShrLty (pctx_plug K2 lt1) κ'.
      iDestruct (view_pctx_acc K1 κ sl0 m PatLeaf (inl (PlaceIn y)) z ζm q d g tid l G with "[] V")
        as (dh gh) "([%Hdh [%Hgh %Hin]] & Vh & #Gp & [Cl _])"; [solve_lshape|by rewrite prfn_pmeta_inl|..].
      { iApply (guards_transitive with "Gs"). rewrite (pctx_lft'_slft_noshr K1) //.
        iApply llftl_incl_trans; [by iApply pctx_lft'_incl|]. iApply llftl_intersect_incl_l. }
      set lh := pctx_loc K1 (lty_size sl0) z l.
      iDestruct "Vh" as "[Vl %Hvin]". iEval (rewrite /= /view_leaf) in "Vl".
      iDestruct "Vl" as (? ->) "#(Gb & Shr)".
      simpl in Hvin. have Hvin0 := Hvin. apply lty_vin_plug in Hvin as (Hvin2 & _ & Hfe).
      iDestruct (lc_weaken (2 * (g + 1) * pctx_dlev K1 + (dh * (gh + 3) +
        (2 * (g + 1) * (M + 1) + (M + 1)))) with "£") as "(£s & £v & £s2 & £d)".
      { rewrite /view_cred. nia. }
      iApply wp_fupd.
      iMod (shr_pctx_view (PShr κ' K2) κh lt0 y dh gh tid lh G with "[] £v []")
        as "[#Gp2 [%Hal2 (%dh' & %Hdh' & #Vh2)]]".
      { done. }
      { done. }
      { rename select (PctxSized _) into HS. by apply pctx_sized_app in HS as [_ ?]. }
      { done. }
      { iExact "Gs". }
      { rewrite /node_view /= /shr_view. by iFrame "Gb Shr". }
      have Hz' : pctx_get (PShr κ' K2) y = pinj j a by exact Hz.
      iEval (rewrite node_view_sized Hz') in "Vh2".
      iAssert (G &&{↑NllftG}&&> @[pctx_slft K2 κ'])%I as "#Gsl".
      { iApply (guards_transitive with "Gs").
        iApply llftl_incl_trans; [|by iApply pctx_lft'_slft].
        iApply pctx_lft'_mono. unfold meet, llft_intersect. set_solver. }
      iDestruct (shr_view_depth_mono _ _ _ dh' gh dh' gh with "Vh2") as "#Vh2'"; [lia|lia|].
      iDestruct (lc_weaken (gh + 1) with "£d") as "£d"; [lia|].
      iMod (shr_view_enum_aligned E with "Gsl G £d Vh2'") as "[G %Hal]"; [done|].
      iApply (wp_pctx_sexpr E (PShr κ' K2) (lty_size lt0) (gh + 1) G y lh (pctx_expr K1 e));
        [done|exact (pctx_mokb_flag _ _ _ (pctx_mok_app_r _ _ _ _ Hmk))|].
      iApply (wp_pctx_sexpr E K1 (lty_size sl0) (g + 1) G z l e); [done|exact (pctx_mok_app_l _ _ _ _ Hmk)|].
      iApply (wp_wand with "WPe"). iIntros (v) "[-> R]".
      iSplit; [done|]. iSplitR; [iExact "Gp"|]. iSplitL "£s"; [iExact "£s"|].
      iSplitL "G"; [iExact "G"|]. iIntros "G".
      iSplit; [done|]. iSplitR; [iExact "Gp2"|].
      iSplitL "£s2"; [iApply (lc_weaken with "£s2"); simpl in *; nia|].
      iSplitL "G"; [iExact "G"|]. iIntros "G !>".
      iApply ("HΦ" with "[//] R G"). iIntros (E' n Ψ (?&?&?)) "TIME ⧖ G HΨ".
      iApply (wp_discr_expr_shr_view with "TIME ⧖ Gsl G Vh2'"); [done|done|lia|].
      iIntros "G". iApply ("HΨ" with "G").
      have Hfs : lty_fold sl1 = lty_fold sl0.
      { rewrite /sl1 /sl0. cbn [lty_fold]. by rewrite (lty_fold_plug_eq' K2 lt1 lt0). }
      iApply ("Cl" $! sl1 PatLeaf (inl (PlaceIn y)) dh gh d g
        with "[%] [%] [%] [//] [//] [%] [%] []").
      + by rewrite !lty_size_fold Hfs.
      + exact Hfs.
      + by right.
      + lia.
      + right. by apply hole_vsame_nil.
      + rewrite /sl1 /= /view_leaf (lty_fold_plug_eq' K2 lt1 lt0) //. iSplit.
        { iExists y. by iFrame "Gb Shr". }
        iPureIntro. apply (lty_vin_plug_change K2 lt0 lt1); [done| |done].
        intros _. change (pctx_get K2 y.2) with (pctx_get (PShr κ' K2) y). by rewrite Hz' /= psum_proj_pinj.
    - (* A resolved unique borrow in a view: its view is empty. *)
      have ? : PctxNoShr K1 := pctx_owned_noshr K1 HK1. have ? : PctxSwf K1 := conj Hsw Htm.
      rewrite pctx_plug_app pctx_pat_app pctx_rfn_app.
      iDestruct (view_pctx_acc K1 κ (ResUniqLty (pctx_plug K2 lt0) κ') m _ _ _ _ _ _ _ _ _ _ with "[] V")
        as (dh gh) "(_ & [] & _)"; [solve_lshape|by apply prfn_pmeta_syn_sized|..].
      iApply guards_refl.
  Qed.

  (** ** Reading the discriminant from the rest of the bytes, through a guard *)

  (** The guard of the rest of the bytes of an enum at variant [j] gives (with [£k]) the
      facts of the rest outside the guard: the bytes are fixed outside it. *)
  Lemma enum_rest_grd_ok F EL 𝔄l (j: fin (length 𝔄l)) (l: loc) (G: iProp Σ) κ k :
    ↑NllftG ⊆ F →
    (G &&{↑NllftG}&&> @[κ]) -∗ G -∗ £k -∗ enum_rest_grd (@[κ]) k EL 𝔄l j l ={F}=∗
      G ∗ ∃ b1 b2, ⌜enum_rest_ok EL 𝔄l j b1 b2 ∧ loc_aligned l (syn_align (enumₛ EL 𝔄l))⌝ ∗
        (G &&{↑NllftG; k}&&> enum_rest_at EL 𝔄l j l b1 b2).
  Proof.
    iIntros (HF) "#Gκ G £ (%b1 & %b2 & #Gr)".
    iAssert (G &&{↑NllftG; k}&&> enum_rest_at EL 𝔄l j l b1 b2)%I as "#Guard".
    { iApply (guards_transitive_right with "Gκ Gr"). }
    iMod (guards_extract_persistent_later G _
      ⌜enum_rest_ok EL 𝔄l j b1 b2 ∧ loc_aligned l (syn_align (enumₛ EL 𝔄l))⌝%I
      with "Guard G []") as "Upd";
      [done|iIntros "(_ & _ & % & % & _)"; iPureIntro; by split|].
    iMod (lc_fupd_elim_laterN with "£ Upd") as "Upd". iMod "Upd" as "[$ %Hf]".
    iModIntro. iExists b1, b2. by iFrame "Guard".
  Qed.

  (** The reads of the discriminator of an enum at [l] at variant [j] through the guard of the
      rest of its bytes (no read overlaps the payload, [discr_rest]): each read opens the guard
      anew, with the credits of the time receipt [⧖n]. *)
  Lemma wp_discr_expr_rest_grd E EL 𝔄l (j: fin (length 𝔄l)) (l: loc) (G: iProp Σ) k n b1 b2 Φ :
    ↑advN ∪ ↑timeN ⊆ E → ↑NllftG ⊆ E ∖ ↑advN → (2 * k ≤ advance_credits n)%nat →
    discr_rest EL 𝔄l j → enum_rest_ok EL 𝔄l j b1 b2 → loc_aligned l (syn_align (enumₛ EL 𝔄l)) →
    time_ctx -∗ ⧖n -∗ (G &&{↑NllftG; k}&&> enum_rest_at EL 𝔄l j l b1 b2) -∗ G -∗
    (G -∗ Φ (MLitV (VInt (Z.of_nat (fin_to_nat j))))) -∗
    WP discr_expr (enum_discr EL 𝔄l) l @ E {{ Φ }}.
  Proof.
    iIntros (HE1 HE2 Hk Hr Hok Hal) "#TIME #⧖ #Guard G HΦ".
    pose proof Hok as (Hl1 & Hl2 & pb & Hlp & _ & Hd).
    have Hwf := syn_mty_wf (enumₛ EL 𝔄l). rewrite syn_mty_enum in Hwf.
    have Hal' := Hal. rewrite syn_align_enum in Hal'.
    set bs := b1 ++ pb ++ b2.
    set l2 := l +ₗ (enum_off EL 𝔄l j + syn_bsize (𝔄l !!ₗ j))%nat.
    set rd := λ off it, if decide ((off + int_size it ≤ length b1)%nat ∨
      (length b1 + syn_bsize (𝔄l !!ₗ j) ≤ off)%nat) then bytes_reader bs off it else None.
    iApply (wp_discr_expr_frozen _ _ l G (enum_rest_at EL 𝔄l j l b1 b2) rd True k n
      with "TIME ⧖ Guard [] G HΦ"); [done|solve_ndisj|done| | | | |].
    { intros _. by eapply discr_aligned_enum. }
    { by eapply discr_reads_pos_enum. }
    { by exists (bytes_reader bs). }
    { intros _. rewrite -Hd /decode_discr. apply discr_eval_agree. intros off it Hin.
      rewrite /rd decide_True //. rewrite Hl1. by apply Hr. }
    iIntros "!> R". iDestruct (enum_rest_at_wit with "R") as "#Wt".
    iDestruct "R" as "(H1 & H2 & %Hok0 & %Hal0 & _)". iSplit; [done|]. iIntros (off it z Hp Hz).
    rewrite /rd in Hz. case_decide as Hlg; [|done].
    iSplit; [by iApply (enum_wit_read with "Wt")|].
    destruct Hlg as [Hle|Hge].
    - iAssert (gfbytes l (inr <$> b1)) with "[H1]" as "H1"; [by rewrite gfbytes_bytes|].
      iDestruct (gfbytes_read_acc l (inr <$> b1) off it z with "H1") as (bs') "(%Hbs & Hbs & Cl)".
      { rewrite fb_erase_inr -Hz /bytes_reader /bs list_slice_app_le //. }
      iExists bs'. iFrame "Hbs". iSplit; [done|]. iIntros "Hbs". iFrame "H2".
      iDestruct ("Cl" with "Hbs") as "H1". rewrite gfbytes_bytes. by iFrame "∗ #".
    - iAssert (gfbytes l2 (inr <$> b2)) with "[H2]" as "H2"; [by rewrite gfbytes_bytes|].
      set off' := (off - (length b1 + syn_bsize (𝔄l !!ₗ j)))%nat.
      iDestruct (gfbytes_read_acc l2 (inr <$> b2) off' it z with "H2") as (bs') "(%Hbs & Hbs & Cl)".
      { rewrite fb_erase_inr -Hz /bytes_reader /bs list_slice_app_ge; [|lia].
        rewrite list_slice_app_ge; [|lia]. rewrite /off' Hlp. do 2 f_equal. lia. }
      have Hl : l2 +ₗ off' = l +ₗ off.
      { rewrite /l2 /off' shift_loc_assoc_nat. f_equal. f_equal. lia. }
      rewrite Hl. iExists bs'. iFrame "Hbs". iSplit; [done|]. iIntros "Hbs". iFrame "H1".
      rewrite -Hl. iDestruct ("Cl" with "Hbs") as "H2". rewrite gfbytes_bytes. by iFrame "∗ #".
  Qed.

  (** ** The case on an enum at any variant in a view

      As [wp_view_case_ofty], for an enum at any variant below no shared reference in the
      view: the view of the hole at the variant [j] of its value is that of the sum place at
      [j], and the discriminant is read from the guard of the rest of the bytes, and from the
      guards of the bytes of the view of the payload if a read overlaps it ([view_sum_rd]). *)
  Lemma wp_view_case_sumany {EL 𝔄l 𝔅} E (K: pctx (enumₛ EL 𝔄l) 𝔅) `{!PctxNoShr K} `{!PctxSwf K}
      κ (lts: hlist lty 𝔄l) (j: fin (length 𝔄l)) a m z ζm q d g tid (l: loc) M (G R: iProp Σ)
      (e: expr) (Φ: val → iProp Σ) :
    ↑NllftG ⊆ E → pctx_mok K false → Timeless G →
    discr_rest EL 𝔄l j ∨ lty_forget (lts +!! j) → d ≤ M → g ≤ M → pctx_get K z = pinj j a →
    (G &&{↑NllftG}&&> @[pctx_lft' K κ]) -∗ G -∗ £(view_cred M) -∗
    lty_view (pctx_plug K (SumAnyLty EL lts)) κ m (pctx_pat K (lty_pat (SumAnyLty EL lts)))
      (pctx_rfn K z ζm q (lty_rfn (SumAnyLty EL lts) (pctx_get K z) ζm (pctx_path K q)))
      d g tid l -∗
    WP e @ E {{ v, ⌜v = #(l)⌝ ∗ R }} -∗
    (∀ lh: loc, ⌜loc_aligned lh (syn_align (enumₛ EL 𝔄l))⌝ -∗ R -∗ G -∗
      vcase_read EL 𝔄l j lh G
        (lty_view (pctx_plug K (SumLty EL (sumany_tyl lts) j (lts +!! j))) κ m
          (pctx_pat K (lty_pat (SumLty EL (sumany_tyl lts) j (lts +!! j))))
          (pctx_rfn K z ζm q (lty_rfn (SumLty EL (sumany_tyl lts) j (lts +!! j)) (pctx_get K z) ζm
            (pctx_path K q))) d g tid l) M -∗
      Φ #lh) -∗
    WP pctx_expr K e @ E {{ Φ }}.
  Proof.
    intros HE Hmk ? Hr Hd Hg Hz.
    iIntros "#Gs G £ V WPe HΦ".
    set lt0 := SumAnyLty EL lts. set lt1 := SumLty EL (sumany_tyl lts) j (lts +!! j).
    have Hf1 : lty_fold lt1 = lty_fold lt0 by apply lty_fold_sumany_sum.
    iDestruct (view_pctx_no_opened K κ lt0 with "V") as "[V %Hno]"; [solve_lshape|by apply lty_rfn_pmeta|].
    iDestruct (view_pctx_acc K κ lt0 m (lty_pat lt0) _ z ζm q d g tid l G with "Gs V")
      as (dh gh) "([%Hdh [%Hgh %Hin]] & Vh & #Gp & [Cl _])"; [solve_lshape|by apply lty_rfn_pmeta|].
    iEval (rewrite Hz) in "Vh".
    iDestruct (view_sumany_sum with "Vh") as "[#Gr Vh]".
    iAssert (G &&{↑NllftG}&&> @[pctx_slft K κ])%I as "#Gsl".
    { iApply (guards_transitive with "Gs"). by iApply pctx_lft'_slft. }
    iDestruct (lc_weaken (2 * (g + 1) * pctx_dlev K + (gh + 1)) with "£") as "[£s £d]";
      [rewrite /view_cred; nia|].
    iMod (enum_rest_grd_ok E with "Gsl G £d Gr") as "[G (%b1 & %b2 & [%Hok %Hal] & #Gr')]";
      [done|].
    iAssert (⌜discr_rest EL 𝔄l j⌝ ∨ view_rd G (gh + 1) (syn_pbytes (𝔄l !!ₗ j)) (syn_bsize (𝔄l !!ₗ j))
      (pctx_loc K (lty_size lt0) z l +ₗ enum_off EL 𝔄l j))%I as "#Pay".
    { destruct Hr as [Hr|Hf]; [by iLeft|iRight]. iApply (view_rdd_trans with "Gsl").
      by iApply (view_sum_rd with "Vh"). }
    iApply (wp_pctx_sexpr E K (lty_size lt0) (g + 1) G z l e); [done|by apply pctx_mokb_flag|].
    iApply (wp_wand with "WPe"). iIntros (v) "[-> R]".
    iFrame "Gp £s G". iSplit; [done|]. iIntros "G".
    iApply ("HΦ" with "[//] R G"). iIntros (E' n Ψ (?&?&?)) "TIME ⧖ G HΨ".
    iAssert (G -∗ Ψ (MLitV (VInt (Z.of_nat (fin_to_nat j)))))%I with "[- TIME ⧖ G]" as "HΨ";
      last first.
    { iDestruct "Pay" as "[%Hr'|Pay]".
      - iApply (wp_discr_expr_rest_grd with "TIME ⧖ Gr' G HΨ"); [done|done|lia|done|done|done].
      - iApply (wp_discr_expr_rest_view with "TIME ⧖ Gr' Pay G HΨ"); [done|done|lia|done|done]. }
    iIntros "G". iApply ("HΨ" with "G").
    iApply ("Cl" $! lt1 (lty_pat lt1) (lty_rfn lt1 (pctx_get K z) ζm (pctx_path K q)) dh gh d g
      with "[%] [%] [%] [%] [%] [%] [%] [Vh]").
    + by rewrite !lty_size_fold Hf1.
    + exact Hf1.
    + by right.
    + by rewrite !prfn_pmeta_sized.
    + apply lty_rfn_lshape.
    + lia.
    + right. rewrite Hz.
      destruct (hole_res_ok_sumany (EL:=EL) lts j a ζm (pctx_path K q)) as (? & ? & _).
      by apply hole_vsame_nil.
    + rewrite Hz. iExact "Vh".
  Qed.
End view_case.

(** * The rules *)

Section rules.
  Context `{!typeG Σ}.

  (** The denotation of the refinement of [K] at a hole depends only on the denotation, the
      masks and the metadata of the refinement of the hole. *)
  Definition pctx_rext {ℭ 𝔅} (K: pctx ℭ 𝔅) : Prop :=
    ∀ x ζm q (r r': prfn ℭ), prfn_pmeta r' = prfn_pmeta r →
      (∀ n π, prfn_bmask r' n π = prfn_bmask r n π) → (∀ π, prfn_den r' π = prfn_den r π) →
      ∀ π, prfn_den (pctx_rfn K x ζm q r') π = prfn_den (pctx_rfn K x ζm q r) π.

  Lemma pctx_rext_swf {ℭ 𝔅} (K: pctx ℭ 𝔅) : pctx_swf K → pctx_rext K.
  Proof.
    intros Hsw x ζm q r r' Hpm Hb Hd π.
    by destruct (pctx_rfn_ext K x ζm q r r' Hsw Hpm Hb Hd) as (_ & H & _).
  Qed.

  (** Below a shared reference, the refinement of the path does not depend on the hole. *)
  Lemma pctx_rext_shr {ℭ 𝔅 𝔅'} (K1: pctx (at_locₛ 𝔅') 𝔅) κ (K2: pctx ℭ 𝔅') :
    pctx_rext (pctx_app K1 (PShr κ K2)).
  Proof. intros x ζm q r r' _ _ _ π. by rewrite !pctx_rfn_app. Qed.

  Lemma pctx_no_shr_app_false {ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) (K3: pctx ℭ 𝔅) :
    pctx_no_shr K3 = false → pctx_no_shr (pctx_app K1 K3) = false.
  Proof. intros H. induction K1; simpl; by rewrite ?IHK1. Qed.

  (** The persistent part of a resolved node of kind [Some false] at a new hole of its
      referent, of the same masks, denotation and metadata. *)
  Lemma res_upers_false_change {ℭ 𝔅} (K: pctx ℭ 𝔅) (ty: type 𝔅) κ' x ζm q (r r': prfn ℭ)
      ξi d g tid l' :
    pctx_rext K → prfn_pmeta r' = prfn_pmeta r → (∀ n π, prfn_bmask r' n π = prfn_bmask r n π) →
    (∀ π, prfn_den r' π = prfn_den r π) →
    res_upers (Some false) κ' ty (pctx_rfn K x ζm q r) ξi d g tid l' ⊢
    res_upers (Some false) κ' ty (pctx_rfn K x ζm q r') ξi d g tid l'.
  Proof.
    intros Hsw Hpm Hm Hden. rewrite /res_upers. iIntros "Up".
    iApply (proph_obs_impl with "Up")=> π Hπ.
    rewrite (uniq_prvar_app_irrel _ (prfn_wit (pctx_rfn K x ζm q r))) Hπ.
    symmetry. by apply Hsw.
  Qed.

  (** The persistent part of a resolved node at a new hole of its referent of the same
      folded type and denotation: the kinds ([lty_ruleaf]) agree, or a leaf becomes compound at
      the whole referent (whose denotation is that of its witness). *)
  Lemma res_upers_hole_change {ℭ 𝔅} (K: pctx ℭ 𝔅) (lt lt': lty ℭ) κ' x ζm q (r r': prfn ℭ)
      ξi d g tid l' :
    pctx_rext K → lty_fold lt' = lty_fold lt →
    (∀ n π, prfn_bmask r' n π = prfn_bmask r n π) → (∀ π, prfn_den r' π = prfn_den r π) →
    prfn_wit r' = prfn_wit r →
    (lty_ruleaf lt' = lty_ruleaf lt ∨
      lty_ruleaf lt = Some true ∧ lty_ruleaf lt' = Some false ∧ ∀ π, prfn_den r π = vπ (prfn_wit r) π) →
    res_upers (lty_ruleaf (pctx_plug K lt)) κ' (lty_fold (pctx_plug K lt)) (pctx_rfn K x ζm q r)
      ξi d g tid l' ⊢
    res_upers (lty_ruleaf (pctx_plug K lt')) κ' (lty_fold (pctx_plug K lt)) (pctx_rfn K x ζm q r')
      ξi d g tid l'.
  Proof.
    intros Hsw Hf Hb Hden Hw Hru.
    have Hpm : prfn_pmeta r' = prfn_pmeta r by rewrite /prfn_pmeta Hw.
    destruct K; cbn [pctx_plug lty_ruleaf]; last first.
    all: try (by iApply res_upers_false_change).
    all: try (by iIntros "[]").
    all: try (cbn [pctx_rfn]; by iIntros "$").
    cbn [pctx_rfn]. destruct Hru as [->|(-> & -> & Hv)].
    - destruct (lty_ruleaf lt) as [[]|]; rewrite /res_upers.
      + rewrite Hw. by iIntros "$".
      + iIntros "Up". iApply (proph_obs_impl with "Up")=> π Hπ. by rewrite Hw Hden.
      + by iIntros "[]".
    - rewrite /res_upers. iIntros "(%d' & %g' & %idx & _ & _ & _ & Obs & _)".
      iApply (proph_obs_impl with "Obs")=> π Hπ. by rewrite Hw Hden Hπ Hv.
  Qed.

  (** The case at the hole of [K] in a view, from [lt0] to [lt1 j] at the variant [j] of the
      value ([wp_view_case_ofty], [wp_view_case_sumany]). *)
  Definition view_case {EL 𝔄l 𝔅} (K: pctx (enumₛ EL 𝔄l) 𝔅) (lt0: lty (enumₛ EL 𝔄l))
      (lt1: fin (length 𝔄l) → lty (enumₛ EL 𝔄l)) : Prop :=
    pctx_read K → pctx_sized K → pctx_mok K false →
    ∀ E κ (j: fin (length 𝔄l)) a m z ζm q d g tid (l: loc) M (G R: iProp Σ) (e: expr)
      (Φ: val → iProp Σ),
    ↑NllftG ⊆ E → Timeless G → d ≤ M → g ≤ M → pctx_get K z = pinj j a →
    (G &&{↑NllftG}&&> @[pctx_lft' K κ]) -∗ G -∗ £(view_cred M) -∗
    lty_view (pctx_plug K lt0) κ m (pctx_pat K (lty_pat lt0))
      (pctx_rfn K z ζm q (lty_rfn lt0 (pctx_get K z) ζm (pctx_path K q))) d g tid l -∗
    WP e @ E {{ v, ⌜v = #(l)⌝ ∗ R }} -∗
    (∀ lh: loc, ⌜loc_aligned lh (syn_align (enumₛ EL 𝔄l))⌝ -∗ ⌜pctx_rext K⌝ -∗ R -∗ G -∗
      vcase_read EL 𝔄l j lh G
        (lty_view (pctx_plug K (lt1 j)) κ m (pctx_pat K (lty_pat (lt1 j)))
          (pctx_rfn K z ζm q (lty_rfn (lt1 j) (pctx_get K z) ζm (pctx_path K q))) d g tid l) M -∗
      Φ #lh) -∗
    WP pctx_expr K e @ E {{ Φ }}.

  Lemma view_case_ofty {EL 𝔄l 𝔅} (K: pctx (enumₛ EL 𝔄l) 𝔅) (tyl: typel 𝔄l) :
    view_case K (OfTy (enum_ty EL tyl)) (λ j, SumLty EL tyl j (OfTy (tyl +!! j))).
  Proof.
    intros HK HS Hmk E κ j a m z ζm q d g tid l M G R e Φ ?????.
    iIntros "#Gs G £ V WPe HΦ".
    have ? : pctx_read K := HK. have ? : PctxSized K := HS.
    have Hx : pctx_rext K ∨ ∃ 𝔅' κ' (K1: pctx (uniq_borₛ 𝔅') 𝔅) (K2: pctx (enumₛ EL 𝔄l) 𝔅'),
        K = pctx_app K1 (PResUniq κ' K2) ∧ PctxNoShr K1 ∧ PctxSwf K1.
    { destruct (pctx_read_split K HK)
        as [(_ & Hsw & _)|[(𝔅' & κ' & K1 & K2 & -> & _)|(𝔅' & κ' & K1 & K2 & -> & HK1 & Hsw & Htm & _)]].
      - left. by apply pctx_rext_swf.
      - left. apply pctx_rext_shr.
      - right. exists 𝔅', κ', K1, K2. split; [done|]. split; [exact (pctx_owned_noshr K1 HK1)|done]. }
    destruct Hx as [Hx|(𝔅' & κ' & K1 & K2 & -> & ? & ?)].
    - iApply (wp_view_case_ofty with "Gs G £ V WPe [HΦ]"); try done.
      iIntros (lh Hal). by iApply "HΦ".
    - (* A resolved unique borrow in a view: its view is empty. *)
      rewrite pctx_plug_app pctx_pat_app pctx_rfn_app.
      iDestruct (view_pctx_acc K1 κ (ResUniqLty (pctx_plug K2 (OfTy (enum_ty EL tyl))) κ') m _ _ _ _ _ _ _ _ _ _ with "[] V")
        as (dh gh) "(_ & [] & _)"; [solve_lshape|by apply prfn_pmeta_syn_sized|..].
      iApply guards_refl.
  Qed.

  Lemma view_case_sumany {EL 𝔄l 𝔅} (K: pctx (enumₛ EL 𝔄l) 𝔅) `{!PctxNoShr K} (lts: hlist lty 𝔄l) :
    sumany_discr EL lts →
    view_case K (SumAnyLty EL lts) (λ j, SumLty EL (sumany_tyl lts) j (lts +!! j)).
  Proof.
    intros Hr HK HS Hmk E κ j a m z ζm q d g tid l M G R e Φ ?????.
    iIntros "#Gs G £ V WPe HΦ".
    destruct (pctx_read_split K HK)
      as [(HK' & Hsw & Htm)|[(𝔅' & κ' & K1 & K2 & -> & HK1 & Hsw & Htm)|
        (𝔅' & κ' & K1 & K2 & -> & HK1 & Hsw & Htm & _)]].
    - have ? : PctxSwf K := conj Hsw Htm.
      iApply (wp_view_case_sumany with "Gs G £ V WPe [HΦ]"); try done; try exact (Hr j).
      iIntros (lh Hal). iApply "HΦ"; [done|]. iPureIntro. by apply pctx_rext_swf.
    - exfalso. rename select (PctxNoShr _) into Hns. rewrite /PctxNoShr pctx_no_shr_app_false in Hns; done.
    - (* A resolved unique borrow in a view: its view is empty. *)
      have ? : PctxNoShr K1 := pctx_owned_noshr K1 HK1. have ? : PctxSwf K1 := conj Hsw Htm.
      rewrite pctx_plug_app pctx_pat_app pctx_rfn_app.
      iDestruct (view_pctx_acc K1 κ (ResUniqLty (pctx_plug K2 (SumAnyLty EL lts)) κ') m _ _ _ _ _ _ _ _ _ _ with "[] V")
        as (dh gh) "(_ & [] & _)"; [solve_lshape|by apply prfn_pmeta_syn_sized|..].
      iApply guards_refl.
  Qed.

  (** At the root: the case on the enum at the hole of [K2] in the view of the resolved unique
      borrow at the root. *)
  Lemma type_case_vplace_res_view_gen {EL 𝔄l 𝔅 𝔅l 𝔇} E L I (C: cctx 𝔇) p κ
      (K2: pctx (enumₛ EL 𝔄l) 𝔅) (lt0: lty (enumₛ EL 𝔄l)) (lt1: fin (length 𝔄l) → lty (enumₛ EL 𝔄l))
      (T: tctx 𝔅l) el el' trl :
    IntoPlistc el el' →
    view_case K2 lt0 lt1 → hole_res_ok lt0 lt1 →
    (∀ j, lty_fold (lt1 j) = lty_fold lt0) →
    (∀ j e mm, lty_num_receipts (lt1 j) e mm ≤ lty_num_receipts lt0 e mm) →
    (∀ j, lty_wf_to (pctx_pos (PResUniq κ K2)) lt0 (lt1 j)) →
    lctx_lft_alive E L (pctx_lft (PResUniq κ K2)) →
    ([∗ nat] i < length 𝔄l, typed_body E L I C
      (p ◁ₗ pctx_plug (PResUniq κ K2) (lt1 i) +:: T) (el' -!! i) (trl -!! i)) -∗
    typed_body E L I C (p ◁ₗ pctx_plug (PResUniq κ K2) lt0 +:: T)
      (case: (GetDiscr (syn_mty (enumₛ EL 𝔄l)) (pctx_vexpr (PResUniq κ K2) p)) of el)
      (λ post '(x -:: cl), let 'xinj i _ := to_xsum (pctx_get (PResUniq κ K2) x.1) in
        (trl -!! i) post (x -:: cl))%type.
  Proof.
    move=> -> Hvc Hro Hf Hnr Hto Alv. iIntros "el".
    iIntros (tid [x xl] mask post iκs) "#LFT #LCNT #TIME #PROPH #UNIQ #E L I C [Tp T] #Obs".
    destruct x as [x₀ ζm].
    iDestruct "Tp" as (v Hp) "Tp". iEval (rewrite vplace_own_open) in "Tp".
    iDestruct "Tp" as (Hwf D) "(#⧖ & ⧗p & Own)".
    destruct (pctx_res_view_of_wf PHole κ K2 lt0 Hwf) as (Hs𝔅 & HS & HR).
    destruct (to_xsum (pctx_get (PResUniq κ K2) x₀)) as [j a] eqn:Hj.
    have Hy: pctx_get (PResUniq κ K2) x₀ = pinj j a.
    { by rewrite -(semi_iso' to_xsum of_xsum (pctx_get (PResUniq κ K2) x₀)) Hj. }
    have Hwf' : lty_wf (pctx_plug (PResUniq κ K2) (lt1 j)).
    { apply (lty_wf_plug_to (PResUniq κ K2) lt0); [apply Hto|apply Hf|done]. }
    iDestruct (Alv with "LCNT L E") as "#Alv".
    rewrite pctx_vexpr_res_sized; [|exact Hs𝔅|exact (pctx_mflag_sized K2 Hs𝔅)].
    destruct x₀ as [[[[[lx z] ξi] d0] g0] idx0].
    iDestruct "Own" as (d g [Hd Hg]) "[-> (%Hvrr & #Vpr & #Incl & #Up & %d' & %g' & %Hle' & V)]".
    rewrite lty_pat_plug.
    wp_bind (GetDiscr _ _).
    match goal with |- environments.envs_entails _ (wp _ _ _ ?Q) => set Ψc := Q end.
    iMod (llctx_interp_make_guarded with "L") as (γh) "[H1 [H2 [#Ghalf #Halfback]]]";
      [solve_ndisj|].
    iAssert (fractional.half γh &&{↑NllftG}&&> @[pctx_lft' K2 κ])%I as "#Hs".
    { rewrite -(pctx_lft_res K2 κ). iApply (guards_transitive with "Ghalf Alv"). }
    set Vn := lty_view (pctx_plug K2 (lt1 j)) κ 0 (pctx_pat K2 (lty_pat (lt1 j)))
      (pctx_rfn K2 z ζm [] (lty_rfn (lt1 j) (pctx_get K2 z) ζm (pctx_path K2 []))) d' g' tid lx.
    (* After the address: the reads of the discriminator, the case and the branch. *)
    iAssert (∀ lh, ⌜pctx_rext K2⌝ -∗ fractional.half γh -∗
      vcase_read EL 𝔄l j lh (fractional.half γh) Vn D -∗
      WP discr_expr (enum_discr EL 𝔄l) lh {{ Ψc }})%I with "[H2 el T C I ⧗p]" as "Tail".
    { iIntros (lh Hrx) "H1 Dr".
      iApply ("Dr" $! ⊤ D Ψc with "[%] TIME ⧖ H1");
        [split_and!; [solve_ndisj|solve_ndisj|apply advance_credits_view]|].
      iIntros "H1 V". rewrite /Ψc.
      iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
      wp_case. { split; [lia|]. by rewrite Nat2Z.id -vlookup_lookup plistc_to_vec_lookup. }
      iDestruct (big_sepN_lookup _ _ j with "el") as "el".
      iApply ("el" $! _ (((((((lx, z), ξi), d0), g0), idx0), ζm) -:: xl)
        with "LFT LCNT TIME PROPH UNIQ E L I C [-] []"); last first.
      { iApply proph_obs_impl; [|done]=>/= ?. by rewrite Hj. }
      iFrame "T". iExists _. iSplit; [done|].
      iApply (vplace_own_close (PResUniq κ K2) (lt1 j) (lx, z, ξi, d0, g0, idx0) ζm D with "⧖ [⧗p]"); [done| |].
      { iApply (cumulative_time_receipt_mono with "⧗p"). simpl.
        rewrite !lty_num_receipts_plug. have := Hnr j (pctx_ne K2 1 0) (pctx_nmm K2 1 0). lia. }
      have Hf2 : lty_fold (pctx_plug K2 (lt1 j)) = lty_fold (pctx_plug K2 lt0).
      { apply lty_fold_plug_eq'. apply Hf. }
      have ? : Sized 𝔅 := Hs𝔅.
      rewrite /= Hf2. iExists d, g. iSplit; [done|]. iSplit; [done|].
      iSplit. { iPureIntro. rewrite ty_vvalid_sized_syn. by rewrite ty_vvalid_sized_syn in Hvrr. }
      iSplit; [iApply (vptr_ok_pmeta_wand with "Vpr"); by apply syn_pmeta_eq_sized|].
      iFrame "Incl". iSplitR.
      { cbn in Hy. destruct (Hro j a ζm (pctx_path K2 [])) as (Hb & Hden & Hw & Hru).
        iAssert (res_upers (lty_ruleaf (pctx_plug K2 lt0)) κ (lty_fold (pctx_plug K2 lt0))
          (pctx_rfn K2 z ζm [] (lty_rfn lt0 (pinj j a) ζm (pctx_path K2 []))) ξi d g tid lx)%I
          as "Up'".
        { rewrite -Hy. iExact "Up". }
        iDestruct (res_upers_hole_change K2 lt0 (lt1 j) with "Up'") as "U";
          [exact Hrx|apply Hf|done|done|done|done|].
        iEval (rewrite -Hy) in "U". iExact "U". }
      iExists d', g'. iSplit; [done|]. by rewrite lty_pat_plug. }

    destruct (to_val (pctx_expr K2 p)) as [w|] eqn:Htv.
    - (* The address is the root, a value: the credits of the step of [GetDiscr]. *)
      have Hpv : pctx_expr K2 p = of_val #lx.
      { destruct (pctx_expr_val K2 p) as [Hn|Hpe]; [by rewrite Hn in Htv|].
        rewrite Hpe in Htv |- *. rewrite -(of_to_val _ _ Htv).
        rewrite -(of_to_val _ _ Htv) eval_path_of_val in Hp. by injection Hp as ->. }
      iAssert (£(view_cred D) -∗ WP pctx_expr K2 p @ ⊤∖↑advN {{ w, ∃ lh: loc,
        ⌜w = #lh ∧ loc_aligned lh (syn_align (enumₛ EL 𝔄l)) ∧ pctx_rext K2⌝ ∗ fractional.half γh ∗
        vcase_read EL 𝔄l j lh (fractional.half γh) Vn D }})%I with "[H1 V]" as "WPa".
      { iIntros "£".
        iApply (Hvc HR HS (pctx_mok_res_of_wf PHole κ K2 lt0 Hwf) (⊤∖↑advN) κ j a 0 z ζm [] d' g' tid lx D (fractional.half γh) True%I p _
          ltac:(solve_ndisj) _ ltac:(lia) ltac:(lia) Hy with "Hs H1 £ V [] [-]").
        { iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->". by iSplit. }
        iIntros (lh Hal Hrx) "_ H1 Dr". iExists lh. by iFrame. }
      rewrite Hpv.
      change (enum_mty EL ((λ 𝔄, lm_mty (syn_meta 𝔄)) <$> 𝔄l) ((λ 𝔄, lm_pbytes (syn_meta 𝔄)) <$> 𝔄l)) with (syn_mty (enumₛ EL 𝔄l)).
      rewrite syn_mty_enum.
      iApply (wp_pure_persistent_time_receipt_pre _ _ _ _ _
        (⌜pctx_rext K2⌝ ∗ fractional.half γh ∗ vcase_read EL 𝔄l j lx (fractional.half γh) Vn D)%I
        with "TIME ⧖ [WPa] [Tail]"); [solve_ndisj|..].
      { iIntros "£". iDestruct (lc_weaken (view_cred D) with "£") as "£";
          [rewrite /advance_credits /view_cred; nia|].
        iDestruct ("WPa" with "£") as "WPa". iEval (rewrite wp_value_fupd') in "WPa".
        iMod "WPa" as (lh ([= <-] & Hal & Hrx)) "[H1 Dr]". iModIntro.
        rewrite syn_align_enum in Hal. by iFrame. }
      iIntros "(% & H1 & Dr) _". by iApply ("Tail" with "[//] H1 Dr").
    - (* The address is computed with the credits of a time receipt. *)
      wp_bind (pctx_expr K2 p).
      iApply (wp_persistent_time_receipt with "TIME ⧖"); [by rewrite Htv|solve_ndisj|].
      iIntros "£ _". iDestruct (lc_weaken (view_cred D) with "£") as "£";
        [rewrite /advance_credits /view_cred; nia|].
      iApply (Hvc HR HS (pctx_mok_res_of_wf PHole κ K2 lt0 Hwf) (⊤∖↑advN) κ j a 0 z ζm [] d' g' tid lx D (fractional.half γh) True%I p _
        ltac:(solve_ndisj) _ ltac:(lia) ltac:(lia) Hy with "Hs H1 £ V [] [-]").
      { iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->". by iSplit. }
      iIntros (lh Hal Hrx) "_ H1 Dr". rewrite syn_align_enum in Hal.
      change (enum_mty EL ((λ 𝔄, lm_mty (syn_meta 𝔄)) <$> 𝔄l) ((λ 𝔄, lm_pbytes (syn_meta 𝔄)) <$> 𝔄l)) with (syn_mty (enumₛ EL 𝔄l)).
      rewrite syn_mty_enum.
      wp_pure (GetDiscr _ _). by iApply ("Tail" with "[//] H1 Dr").
  Qed.

  (** At an owned root: the case on the enum at the hole of [K2] in the view of the resolved
      unique borrow at the hole of the owned path [K1]. The pointer of the resolved borrow is
      loaded (with the credits of a time receipt), the case is in the view as at the root, and
      the node of the borrow is closed at the new referent (its pointer cell unchanged). *)
  Lemma type_case_oplace_res_view_gen {EL 𝔄l 𝔅 𝔄 𝔅l 𝔇} E L I (C: cctx 𝔇) p n
      (K1: pctx (uniq_borₛ 𝔅) 𝔄) `{!PctxOwnedPath K1} κ (K2: pctx (enumₛ EL 𝔄l) 𝔅)
      (lt0: lty (enumₛ EL 𝔄l)) (lt1: fin (length 𝔄l) → lty (enumₛ EL 𝔄l))
      (T: tctx 𝔅l) el el' trl :
    IntoPlistc el el' →
    view_case K2 lt0 lt1 → hole_res_ok lt0 lt1 →
    (∀ j, lty_fold (lt1 j) = lty_fold lt0) →
    (∀ j e mm, lty_num_receipts (lt1 j) e mm ≤ lty_num_receipts lt0 e mm) →
    (∀ j, lty_wf_to (pctx_pos (POwn n (pctx_app K1 (PResUniq κ K2)))) lt0 (lt1 j)) →
    lctx_lft_alive E L (pctx_lft (POwn n (pctx_app K1 (PResUniq κ K2)))) →
    ([∗ nat] i < length 𝔄l, typed_body E L I C
      (p ◁ₗown{n} pctx_plug K1 (ResUniqLty (pctx_plug K2 (lt1 i)) κ) +:: T) (el' -!! i) (trl -!! i)) -∗
    typed_body E L I C (p ◁ₗown{n} pctx_plug K1 (ResUniqLty (pctx_plug K2 lt0) κ) +:: T)
      (case: (GetDiscr (syn_mty (enumₛ EL 𝔄l)) (pctx_vexpr (POwn n (pctx_app K1 (PResUniq κ K2))) p)) of el)
      (λ post '(x -:: cl), let 'xinj i _ := to_xsum (pctx_get (POwn n (pctx_app K1 (PResUniq κ K2))) x.1) in
        (trl -!! i) post (x -:: cl))%type.
  Proof.
    have HKp : ∀ X, OwnPtrLty n (pctx_plug K1 (ResUniqLty (pctx_plug K2 X) κ)) =
      pctx_plug (POwn n (pctx_app K1 (PResUniq κ K2))) X.
    { intros X. by rewrite /= pctx_plug_app. }
    move=> -> Hvc Hro Hf Hnr Hto Alv. iIntros "el".
    iIntros (tid [x xl] mask post iκs) "#LFT #LCNT #TIME #PROPH #UNIQ #E L I C [Tp T] #Obs".
    destruct x as [x₀ ζm].
    iDestruct "Tp" as (v Hp) "Tp". rewrite HKp. iEval (rewrite vplace_own_open) in "Tp".
    iDestruct "Tp" as (Hwf D) "(#⧖ & ⧗p & Own)".
    have Hwf1 : lty_wf (pctx_plug (POwn n K1) (ResUniqLty (pctx_plug K2 lt0) κ)).
    { rewrite /= HKp. exact Hwf. }
    have ? : PctxNoShr K1 by apply pctx_owned_noshr.
    destruct (pctx_res_view_of_wf (POwn n K1) κ K2 lt0 Hwf1) as (Hs𝔅 & HS & HR).
    have ? : PctxSwf K1.
    { by apply (pctx_swf_of_wf_ns (POwn n K1) (ResUniqLty (pctx_plug K2 lt0) κ) (λ H, H) Hwf1). }
    destruct (to_xsum (pctx_get (POwn n (pctx_app K1 (PResUniq κ K2))) x₀)) as [j a] eqn:Hj.
    have Hy: pctx_get (POwn n (pctx_app K1 (PResUniq κ K2))) x₀ = pinj j a.
    { by rewrite -(semi_iso' to_xsum of_xsum (pctx_get (POwn n (pctx_app K1 (PResUniq κ K2))) x₀)) Hj. }
    have Hwf' : lty_wf (pctx_plug (POwn n (pctx_app K1 (PResUniq κ K2))) (lt1 j)).
    { apply (lty_wf_plug_to (POwn n (pctx_app K1 (PResUniq κ K2))) lt0); [apply Hto|apply Hf|done]. }
    iDestruct (Alv with "LCNT L E") as "#Alv".
    destruct x₀ as [[l bs0] x₁].
    rewrite (pctx_vexpr_app (POwn n K1) (PResUniq κ K2)) // pctx_expr_res;
      [|by apply pctx_mflag_sized]. rewrite ptr_load_expr_sized; [|exact sized].
    cbn [pctx_plug pctx_vrfn pctx_get fst snd] in Hy |- *.
    rewrite pctx_plug_app pctx_rfn_app pctx_get_app ?pctx_path_app_ctx.
    rewrite pctx_get_app in Hy.
    cbn [pctx_vpath]. rewrite pctx_path_app_ctx.
    iDestruct "Own" as (d g -> Hvr) "(Vp & %Hle & Fr & Own)".
    rewrite (oroot_ok_pmeta l x₁) in Hvr; [|apply (pctx_rfn_pmeta_sized K1); [by apply pctx_swf_c|solve_tpmok|exact sized]].
    iEval (rewrite (oroot_fr_pmeta n x₁); [|apply (pctx_rfn_pmeta_sized K1); [by apply pctx_swf_c|solve_tpmok|exact sized]]) in "Fr".
    iEval (rewrite (vptr_ok_pmeta l _ x₁); [|apply (pctx_rfn_pmeta_sized K1); [by apply pctx_swf_c|solve_tpmok|exact sized]]) in "Vp".
    set lr := ResUniqLty (pctx_plug K2 lt0) κ.
    iDestruct (vroot_bown_gplug_open K1 lr with "Own") as (tπh bkh) "(H & Rest & _)";
      [solve_lshape|by rewrite prfn_pmeta_sized; [|exact sized]; rewrite syn_pmeta_sized; [|exact sized]|by destruct Hvr|].
    iDestruct (vroot_bframe_mode_le with "Rest") as %Hk.
    iDestruct (bi.persistent_entails_r _ _ (vroot_bframe_hole_bk _ _ _ _ _ _ _ _ _ _ _ _ _ _) with "Rest")
      as "[Rest [_ #Wf]]".
    set y := pctx_get K1 x₁.
    set q0 := pctx_path K1 [].
    set lK := pctx_loc K1 (lty_size lr) x₁ l.
    destruct y as [[[[[ly z] ξi] d0] g0] idx0] eqn:Hyy.
    rewrite /= /res_bnodeb /=. iDestruct "H" as "(Pt & %Hvn & #Vpn & N)".
    iEval (rewrite prfn_pmeta_sized; [|exact sized]) in "Pt".
    rewrite lty_pat_plug.
    wp_bind (GetDiscr _ _).
    match goal with |- environments.envs_entails _ (wp _ _ _ ?Q) => set Ψc := Q end.
    iMod (llctx_interp_make_guarded with "L") as (γh) "[H1 [H2 [#Ghalf #Halfback]]]";
      [solve_ndisj|].
    iAssert (fractional.half γh &&{↑NllftG}&&> @[pctx_lft' K2 κ])%I as "#Hs".
    { iApply (guards_transitive with "Ghalf"). iApply (guards_transitive with "Alv").
      iApply pctx_lft_app_res. }
    wp_bind (pctx_expr K2 _).
    iApply (wp_persistent_time_receipt with "TIME ⧖");
      [destruct (pctx_expr_val K2 (Load Na1Ord MPtr (pctx_vexpr (POwn n K1) p))) as [Hn|Hn]; rewrite Hn; done|solve_ndisj|].
    iIntros "£ _".
    iDestruct (lc_weaken (pctx_mode K1 1 + view_cred D) with "£") as "[£m £]";
      [rewrite /advance_credits /view_cred pctx_mode_add; nia|].
    iMod (lc_fupd_elim_laterN with "£m N") as "(#Incl & #Up & %d' & %g' & %Hle' & V)".
    have Hz : pctx_get K2 z = pinj j a.
    { move: Hy. rewrite -/y Hyy. done. }
    have ?: pctx_depth K1 d ≤ d by (rewrite pctx_depth_sub; lia).
    iApply (Hvc HR HS (pctx_mok_res_of_wf (POwn n K1) κ K2 lt0 Hwf1) (⊤∖↑advN) κ j a 0 z ζm
      (false :: q0) d' g' tid ly D (fractional.half γh)
      (ptr_bcellb bkh lK ly PMThin tπh ∗ vroot_bframe K1 (lty_size lr)
        (prfn_pmeta (inr (ly, pctx_rfn K2 z ζm (false :: q0)
          (lty_rfn lt0 (pctx_get K2 z) ζm (pctx_path K2 (false :: q0))), ξi) : prfn (uniq_borₛ 𝔅))) x₁ ζm
        (inr (ly, pctx_rfn K2 z ζm (false :: q0)
          (lty_rfn lt0 (pctx_get K2 z) ζm (pctx_path K2 (false :: q0))), ξi) : prfn (uniq_borₛ 𝔅))
        tπh [] bkh bs0 d g tid l)%I
      _ _ ltac:(solve_ndisj) _ ltac:(lia) ltac:(lia) Hz with "Hs H1 £ V [Pt Rest] [-]").
    { rewrite /pctx_vexpr; cbn [pctx_place].
      wp_bind (pe_addr _).
      iApply (wp_wand with "[Rest]").
      { iApply (wp_vroot_bframe_ptr _ K1 (lty_size lr) _ x₁ ζm _ tπh _ bkh bs0 d g tid l _ True True with "[] Rest");
          [solve_ndisj|exact (pctx_mok_of_wf (POwn n K1) _ false Hwf1)|by eapply oroot_ok_pm_valid|].
        iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->".
        rewrite (pctx_rfn_pmeta_sized K1); [by iFrame|by apply pctx_swf_c|solve_tpmok|exact sized]. }
      iIntros (w) "(-> & _ & _ & Rest)".
      iApply (wp_wand with "[Pt]").
      { iApply (wp_ptr_bcellb_load _ _ MKThin with "Wf Pt"); [solve_ndisj|done]. }
      iIntros (w) "[-> Pt]". iSplit; [done|]. iFrame. }
    iIntros (lh Hal Hrx) "[Pt Rest] H1 Dr". rewrite syn_align_enum in Hal.
    change (enum_mty EL ((λ 𝔄, lm_mty (syn_meta 𝔄)) <$> 𝔄l) ((λ 𝔄, lm_pbytes (syn_meta 𝔄)) <$> 𝔄l)) with (syn_mty (enumₛ EL 𝔄l)).
    rewrite syn_mty_enum.
    wp_pure (GetDiscr _ _).
    iApply ("Dr" $! ⊤ D Ψc with "[%] TIME ⧖ H1");
      [split_and!; [solve_ndisj|solve_ndisj|apply advance_credits_view]|].
    iIntros "H1 V". rewrite /Ψc.
    iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
    wp_case. { split; [lia|]. by rewrite Nat2Z.id -vlookup_lookup plistc_to_vec_lookup. }
    iDestruct (big_sepN_lookup _ _ j with "el") as "el".
    iApply ("el" $! _ ((((l, bs0), x₁), ζm) -:: xl)
      with "LFT LCNT TIME PROPH UNIQ E L I C [-] []"); last first.
    { iApply proph_obs_impl; [|done]=>/= ?. by rewrite Hz to_xsum_pinj. }
    iFrame "T". iExists _. iSplit; [done|].
    rewrite HKp.
    iApply (vplace_own_close (POwn n (pctx_app K1 (PResUniq κ K2))) (lt1 j) ((l, bs0), x₁) ζm D
      with "⧖ [⧗p]"); [done| |].
    { iApply (cumulative_time_receipt_mono with "⧗p").
      have := lty_vnrc_plug_le (POwn n (pctx_app K1 (PResUniq κ K2))) lt0 (lt1 j) (Hnr j).
      rewrite -!HKp /=. lia. }
    cbn [pctx_plug pctx_vrfn pctx_get fst snd].
    rewrite pctx_plug_app pctx_rfn_app pctx_get_app. cbn [pctx_vpath]. rewrite pctx_path_app_ctx.
    rewrite (pctx_rfn_pmeta_sized K1); [|by apply pctx_swf_c|solve_tpmok|exact sized].
    iApply (vroot_own_own_intro n _ l bs0 _ x₁ D d g with "[//] Vp Fr");
      [apply (pctx_rfn_pmeta_sized K1); [by apply pctx_swf_c|solve_tpmok|exact sized]|lia|lia|].
    set r1 : prfn (uniq_borₛ 𝔅) := inr (ly, pctx_rfn K2 z ζm (false :: q0)
      (lty_rfn (lt1 j) (pctx_get K2 z) ζm (pctx_path K2 (false :: q0))), ξi).
    iDestruct (vroot_bframe_change K1 _ _ _ _ _ r1 _ tπh _ _ _ _ _ _ _ None with "Rest") as "Rest";
      [done|by rewrite !prfn_pmeta_sized; [|apply sized..]|by apply hole_cond_nomask|
       by right; split; [|split]|].
    rewrite vroot_xbytes_none.
    rewrite -/y -/q0 Hyy. iEval (rewrite /pctx_xset) in "Rest".
    cbn [pctx_rfn pctx_get pctx_path pctx_plug].
    iApply (vroot_bown_gplug_close K1 (ResUniqLty (pctx_plug K2 (lt1 j)) κ) r1 with "[-Rest] [Rest]");
      [solve_lshape| |].
    2: { rewrite !prfn_pmeta_sized; [|apply sized..]. iExact "Rest". }
    have Hf2 : lty_fold (pctx_plug K2 (lt1 j)) = lty_fold (pctx_plug K2 lt0).
    { apply lty_fold_plug_eq'. apply Hf. }
    rewrite /= /res_bnodeb /= prfn_pmeta_sized; [|exact sized]. iFrame "Pt". rewrite Hf2.
    iSplit. { iPureIntro. rewrite ty_vvalid_sized_syn. by rewrite ty_vvalid_sized_syn in Hvn. }
    iSplit; [iApply (vptr_ok_pmeta_wand with "Vpn"); by apply syn_pmeta_eq_sized|].
    iApply bi.laterN_intro. iFrame "Incl". iSplitR.
    { destruct (Hro j a ζm (pctx_path K2 (false :: q0))) as (Hb & Hden & Hw & Hru).
      iAssert (res_upers (lty_ruleaf (pctx_plug K2 lt0)) κ (lty_fold (pctx_plug K2 lt0))
        (pctx_rfn K2 z ζm (false :: q0) (lty_rfn lt0 (pinj j a) ζm (pctx_path K2 (false :: q0))))
        ξi (pctx_depth K1 d) g tid ly)%I as "Up'".
      { rewrite -Hz. iExact "Up". }
      iDestruct (res_upers_hole_change K2 lt0 (lt1 j) with "Up'") as "U";
        [exact Hrx|apply Hf|done|done|done|done|].
      iEval (rewrite -Hz) in "U". iExact "U". }
    iExists d', g'. iSplit; [done|]. by rewrite lty_pat_plug.
  Qed.
End rules.

Section public.
  Context `{!typeG Σ}.

  (** A runtime case on an [OfTy] enum at the hole of [K2] in the view of the resolved unique
      borrow at the root (also below shared references in the view): the branch of the variant
      [i] of the value gets the sum place [SumLty EL tyl i (OfTy (tyl +!! i))] at the hole. The
      discriminant is read through the guards of the view; the first step (the address) gives
      the credits. *)
  Lemma type_case_vplace_res_view {EL 𝔄l 𝔅 𝔅l 𝔇} E L I (C: cctx 𝔇) p κ (K2: pctx (enumₛ EL 𝔄l) 𝔅)
      (tyl: typel 𝔄l) (T: tctx 𝔅l) el el' trl :
    IntoPlistc el el' →
    lctx_lft_alive E L (pctx_lft (PResUniq κ K2)) →
    ([∗ nat] i < length 𝔄l, typed_body E L I C
      (p ◁ₗ pctx_plug (PResUniq κ K2) (SumLty EL tyl i (OfTy (tyl +!! i))) +:: T)
      (el' -!! i) (trl -!! i)) -∗
    typed_body E L I C (p ◁ₗ pctx_plug (PResUniq κ K2) (OfTy (enum_ty EL tyl)) +:: T)
      (case: (GetDiscr (syn_mty (enumₛ EL 𝔄l)) (pctx_vexpr (PResUniq κ K2) p)) of el)
      (λ post '(x -:: cl), let 'xinj i _ := to_xsum (pctx_get (PResUniq κ K2) x.1) in
        (trl -!! i) post (x -:: cl))%type.
  Proof.
    intros ? ?.
    apply (type_case_vplace_res_view_gen E L I C p κ K2 (OfTy (enum_ty EL tyl))
      (λ j, SumLty EL tyl j (OfTy (tyl +!! j))));
      [done|by apply view_case_ofty|apply hole_res_ok_ofty|
       intros j; apply lty_fold_sum_ofty|intros j e mm; simpl; lia|
       intros j; apply lty_wf_to_all=> s; by apply lty_wfg_unfold_sum|done].
  Qed.

  (** A runtime case on an enum at any variant ([SumAnyLty EL lts]) at the hole of [K2] in the
      view of the resolved unique borrow at the root: the branch of the variant [i] of the
      value gets the sum place at [i] whose payload is the component [i]. The discriminant is
      read from the rest of the bytes of the variant, and from the bytes of the payload if a
      read of the discriminator overlaps it and the payload owns its bytes ([sumany_discr]). *)
  Lemma type_case_vplace_res_view_sumany {EL 𝔄l 𝔅 𝔅l 𝔇} E L I (C: cctx 𝔇) p κ
      (K2: pctx (enumₛ EL 𝔄l) 𝔅) `{!PctxNoShr K2} (lts: hlist lty 𝔄l) (T: tctx 𝔅l) el el' trl :
    IntoPlistc el el' → sumany_discr EL lts →
    lctx_lft_alive E L (pctx_lft (PResUniq κ K2)) →
    ([∗ nat] i < length 𝔄l, typed_body E L I C
      (p ◁ₗ pctx_plug (PResUniq κ K2) (SumLty EL (sumany_tyl lts) i (lts +!! i)) +:: T)
      (el' -!! i) (trl -!! i)) -∗
    typed_body E L I C (p ◁ₗ pctx_plug (PResUniq κ K2) (SumAnyLty EL lts) +:: T)
      (case: (GetDiscr (syn_mty (enumₛ EL 𝔄l)) (pctx_vexpr (PResUniq κ K2) p)) of el)
      (λ post '(x -:: cl), let 'xinj i _ := to_xsum (pctx_get (PResUniq κ K2) x.1) in
        (trl -!! i) post (x -:: cl))%type.
  Proof.
    intros ? Hr ?.
    apply (type_case_vplace_res_view_gen E L I C p κ K2 (SumAnyLty EL lts)
      (λ j, SumLty EL (sumany_tyl lts) j (lts +!! j)));
      [done|by apply view_case_sumany|apply hole_res_ok_sumany|
       intros j; apply lty_fold_sumany_sum|intros j e mm; apply lty_num_receipts_sumany_ge|
       intros j; apply lty_wf_to_sumany_sum|done].
  Qed.

  (** [type_case_vplace_res_view] at an owned root: the resolved unique borrow at the hole of
      the owned path [K1]. *)
  Lemma type_case_oplace_res_view {EL 𝔄l 𝔅 𝔄 𝔅l 𝔇} E L I (C: cctx 𝔇) p n
      (K1: pctx (uniq_borₛ 𝔅) 𝔄) `{!PctxOwnedPath K1} κ (K2: pctx (enumₛ EL 𝔄l) 𝔅)
      (tyl: typel 𝔄l) (T: tctx 𝔅l) el el' trl :
    IntoPlistc el el' →
    lctx_lft_alive E L (pctx_lft (POwn n (pctx_app K1 (PResUniq κ K2)))) →
    ([∗ nat] i < length 𝔄l, typed_body E L I C
      (p ◁ₗown{n} pctx_plug K1 (ResUniqLty (pctx_plug K2 (SumLty EL tyl i (OfTy (tyl +!! i)))) κ) +:: T)
      (el' -!! i) (trl -!! i)) -∗
    typed_body E L I C
      (p ◁ₗown{n} pctx_plug K1 (ResUniqLty (pctx_plug K2 (OfTy (enum_ty EL tyl))) κ) +:: T)
      (case: (GetDiscr (syn_mty (enumₛ EL 𝔄l)) (pctx_vexpr (POwn n (pctx_app K1 (PResUniq κ K2))) p))
        of el)
      (λ post '(x -:: cl),
        let 'xinj i _ := to_xsum (pctx_get (POwn n (pctx_app K1 (PResUniq κ K2))) x.1) in
        (trl -!! i) post (x -:: cl))%type.
  Proof.
    intros ? ?.
    apply (type_case_oplace_res_view_gen E L I C p n K1 κ K2 (OfTy (enum_ty EL tyl))
      (λ j, SumLty EL tyl j (OfTy (tyl +!! j))));
      [done|by apply view_case_ofty|apply hole_res_ok_ofty|
       intros j; apply lty_fold_sum_ofty|intros j e mm; simpl; lia|
       intros j; apply lty_wf_to_all=> s; by apply lty_wfg_unfold_sum|done].
  Qed.

  (** [type_case_vplace_res_view_sumany] at an owned root. *)
  Lemma type_case_oplace_res_view_sumany {EL 𝔄l 𝔅 𝔄 𝔅l 𝔇} E L I (C: cctx 𝔇) p n
      (K1: pctx (uniq_borₛ 𝔅) 𝔄) `{!PctxOwnedPath K1} κ (K2: pctx (enumₛ EL 𝔄l) 𝔅)
      `{!PctxNoShr K2} (lts: hlist lty 𝔄l) (T: tctx 𝔅l) el el' trl :
    IntoPlistc el el' → sumany_discr EL lts →
    lctx_lft_alive E L (pctx_lft (POwn n (pctx_app K1 (PResUniq κ K2)))) →
    ([∗ nat] i < length 𝔄l, typed_body E L I C
      (p ◁ₗown{n} pctx_plug K1 (ResUniqLty (pctx_plug K2 (SumLty EL (sumany_tyl lts) i (lts +!! i))) κ)
        +:: T) (el' -!! i) (trl -!! i)) -∗
    typed_body E L I C
      (p ◁ₗown{n} pctx_plug K1 (ResUniqLty (pctx_plug K2 (SumAnyLty EL lts)) κ) +:: T)
      (case: (GetDiscr (syn_mty (enumₛ EL 𝔄l)) (pctx_vexpr (POwn n (pctx_app K1 (PResUniq κ K2))) p))
        of el)
      (λ post '(x -:: cl),
        let 'xinj i _ := to_xsum (pctx_get (POwn n (pctx_app K1 (PResUniq κ K2))) x.1) in
        (trl -!! i) post (x -:: cl))%type.
  Proof.
    intros ? Hr ?.
    apply (type_case_oplace_res_view_gen E L I C p n K1 κ K2 (SumAnyLty EL lts)
      (λ j, SumLty EL (sumany_tyl lts) j (lts +!! j)));
      [done|by apply view_case_sumany|apply hole_res_ok_sumany|
       intros j; apply lty_fold_sumany_sum|intros j e mm; apply lty_num_receipts_sumany_ge|
       intros j; apply lty_wf_to_sumany_sum|done].
  Qed.
End public.
