(** * Column unblock through enums at any variant inside the elements of a uniform slice place

The column unblock of [slice_unblock_box.v] at a column inside the payload of the variant [j] of
the enums at a column position [Ke] of every element ([SumAnyLty]; the column blocked by
[type_vplace_slice_absorb_sumany_instr] or frozen by [type_vplace_slice_freeze_sumany_instr]):
after [κ], every element at variant [j] gets the leaf at the position [Kc] of its payload back, as
at the position [Ke], [PSum j], [Kc] ([pctx_cposs]); the elements at another variant are
unchanged. *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export slice_enum_place.
From lrust.typing Require Import type_context programs lft_contexts uniq_util own value_ctx bmask_plug pctx_tree
  pctx_retype uniq_cmra bown_obs bytes_layout place_read place_puniq pctx_acc place_own slice_unblock_place
  slice_unblock_own slice_unblock_box place_sum place_sum_any.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

Section slice_enum_unblock.
  Context `{!typeG Σ}.

  (** The value of an element after the column unblock at the position [Kc] of the payload of the
      variant [j] of its enum at [Ke]: at variant [j] (and [z = Some z']), the leaf at the value
      [z'.1], with the bytes [z'.2] written into the records of the boxes above it ([pctx_wset]
      through the payload); otherwise unchanged. *)
  Definition sumany_col_wset {𝔄 𝔇 𝔅l} EL (Ke: pctx (enumₛ EL 𝔅l) 𝔄) (tyl: typel 𝔅l)
      (j: fin (length 𝔅l)) (Kc: pctx 𝔇 (𝔅l !!ₗ j)) (y: ~~𝔄) (z: option (~~𝔇 * list fbyte)) : ~~𝔄 :=
    match z, psum_proj j (pctx_get Ke y) with
    | Some z', Some a => pctx_wset (pctx_app Ke (PSum EL tyl j a Kc)) y z'.1 z'.2
    | _, _ => y
    end.

  (** ** Lists *)

  Lemma forallb_insert_mono (L: list bool) i (a b: bool) :
    (a = true → b = true) → forallb id (<[i:=a]> L) = true → forallb id (<[i:=b]> L) = true.
  Proof.
    induction L as [|c L IH] in i |- *; [done|]. destruct i as [|i]; simpl; rewrite !andb_true_iff;
      intros Hab [H1 H2].
    - split; [by apply Hab|done].
    - split; [done|by apply IH].
  Qed.

  Lemma filter_true_insert_le (L: list bool) i (a b: bool) :
    (a = true → b = true) →
    length (filter (λ c: bool, c = true) (<[i:=a]> L)) ≤ length (filter (λ c: bool, c = true) (<[i:=b]> L)).
  Proof.
    induction L as [|c L IH] in i |- *; [done|]. destruct i as [|i]; simpl; intros Hab;
      rewrite !filter_cons.
    - destruct a, b; repeat case_decide; simpl; try lia; exfalso; naive_solver.
    - case_decide; simpl; [apply le_n_S|]; by apply IH.
  Qed.

  Lemma big_sepL_omap_dep {𝔇 B} (zs: list (option (~~𝔇 * B))) ζL :
    ([∗ list] w ∈ omap id zs, ∃ wπ, ⌜wπ ./ ζL⌝ ∗ ⟨π, vπ w.1 π = wπ π⟩) -∗
    [∗ list] z ∈ zs, ∃ wπ, ⌜wπ ./ ζL⌝ ∗ ⟨π, ((λ z', vπ z'.1 π) <$> z) = wπ π⟩.
  Proof.
    induction zs as [|[z|] zs IH]; simpl; [by iIntros|..].
    - iIntros "[(%wπ & %Hd & O) H]". iSplitL "O".
      + iExists (Some ∘ wπ). iSplit; [iPureIntro; by apply proph_dep_constr|].
        iApply (proph_obs_impl with "O")=> π /= ->. done.
      + by iApply IH.
    - iIntros "H". iSplitR; [|by iApply IH]. iExists (λ _, None).
      iSplit; [iPureIntro; by intros ???|]. by iApply proph_obs_true.
  Qed.

  Lemma big_sepL_omap_opt {A} (Φ: A → iProp Σ) (zs: list (option A)) :
    ([∗ list] z ∈ zs, match z with Some z' => Φ z' | None => True end) ⊣⊢ [∗ list] w ∈ omap id zs, Φ w.
  Proof. induction zs as [|[z|] zs IH]; simpl; [done| |]; rewrite IH //. by rewrite left_id. Qed.

  (** ** Contexts through the payload of a variant *)

  Lemma pctx_cposs_app {ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) (K2: pctx ℭ 𝔅) :
    pctx_cposs (pctx_app K1 K2) = pctx_cposs K1 && pctx_cposs K2.
  Proof. induction K1; simpl; rewrite ?IHK1; try done; by rewrite andb_assoc. Qed.

  Lemma pctx_mode_app {ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) (K2: pctx ℭ 𝔅) m :
    pctx_mode (pctx_app K1 K2) m = pctx_mode K2 (pctx_mode K1 m).
  Proof. induction K1 in K2, m |- *; simpl; by rewrite ?IHK1. Qed.

  Lemma pctx_depth_app {ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) (K2: pctx ℭ 𝔅) d :
    pctx_depth (pctx_app K1 K2) d = pctx_depth K2 (pctx_depth K1 d).
  Proof. induction K1 in K2, d |- *; simpl; by rewrite ?IHK1. Qed.

  Lemma pctx_cpos_in_app {ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) (K2: pctx ℭ 𝔅) x :
    pctx_cpos K1 → pctx_in (pctx_app K1 K2) x ↔ pctx_in K2 (pctx_get K1 x).
  Proof.
    induction K1 in K2, x |- *; simpl; try done; intros H; apply andb_True in H as [_ H]; by apply IHK1.
  Qed.

  Lemma pctx_cposs_in_set {𝔅 𝔄} (K: pctx 𝔅 𝔄) x y : pctx_cposs K → pctx_in K (pctx_set K x y).
  Proof.
    induction K in x, y |- *; simpl; try done; intros H.
    - apply andb_True in H as [_ H]. rewrite papp_sepr /=. by apply IHK.
    - apply andb_True in H as [_ H]. by apply IHK.
    - rewrite psum_proj_pinj. by apply IHK.
  Qed.

  Lemma pctx_cposs_noshr {𝔅 𝔄} (K: pctx 𝔅 𝔄) : pctx_cposs K → PctxNoShr K.
  Proof.
    rewrite /PctxNoShr. induction K; simpl; try done; intros H;
      try (apply andb_True in H as [_ H]); by apply IHK.
  Qed.

  Lemma pctx_cposs_rsv_bset {𝔅 𝔄} (K: pctx 𝔅 𝔄) x o fb ζm q r ζl :
    pctx_cposs K →
    prfn_rsv (pctx_rfn K (pctx_bset K x o fb) ζm q r) ζl ↔ prfn_rsv (pctx_rfn K x ζm q r) ζl.
  Proof.
    intros HK. induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' b n' K IH|𝔅 𝔄l EL tyl i w K IH| | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH]
      in x, q, r, HK |- *; simpl in HK; try done.
    - apply andb_True in HK as [_ HK]. cbn [pctx_rfn pctx_bset].
      rewrite papp_sepl papp_sepr. rewrite !prfn_rsv_struct !pforall_app /=.
      rewrite (IH _ _ _ HK). done.
    - apply andb_True in HK as [_ HK]. cbn [pctx_rfn pctx_bset]. simpl. by apply IH.
    - cbn [pctx_rfn pctx_bset]. destruct (psum_proj i x) as [y|] eqn:Ex; [|simpl; by rewrite Ex].
      rewrite psum_proj_pinj !prfn_rsv_sum. by apply IH.
  Qed.

  Lemma lty_has_ublk_plug_cpos {𝔅 𝔄} (K: pctx 𝔅 𝔄) (ty: type 𝔅) κ :
    pctx_cpos K → lty_has_ublk (pctx_plug K (UniqBlocked ty κ)) = true.
  Proof.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' b n' K IH| | | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH];
      simpl; try done; intros H; apply andb_True in H as [_ H].
    - rewrite hcmap_app existsb_app /= IH //. apply orb_true_iff. by right.
    - by apply IH.
  Qed.

  Lemma lty_has_ublk_plug_eq {𝔅 𝔄} (K: pctx 𝔅 𝔄) (X X': lty 𝔅) :
    pctx_cpos K → lty_has_ublk X = lty_has_ublk X' →
    lty_has_ublk (pctx_plug K X) = lty_has_ublk (pctx_plug K X').
  Proof.
    intros HK Heq. induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' b n' K IH| | | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH];
      simpl in HK |- *; try done; apply andb_True in HK as [_ HK].
    - rewrite !hcmap_app !existsb_app /= (IH X X' HK Heq) //.
    - by apply IH.
  Qed.

  Lemma lty_colok_sumany_set b {EL 𝔅l} (lts0: hlist lty 𝔅l) j (A: lty (𝔅l !!ₗ j)) :
    (lty_colok false A = true → lty_colok false (lts0 +!! j) = true) →
    (lty_has_ublk (lts0 +!! j) = true → lty_has_ublk A = true) →
    lty_colok b (SumAnyLty EL (hlist_set lts0 j A)) = true → lty_colok b (SumAnyLty EL lts0) = true.
  Proof.
    intros Hc Hu. rewrite -{2}(hlist_set_hlookup lts0 j). cbn [lty_colok].
    rewrite !hcmap_hlist_set !andb_true_iff !bool_decide_eq_true. intros [H1 H2]. split.
    - revert H1. by apply forallb_insert_mono.
    - etrans; [|exact H2]. by apply filter_true_insert_le.
  Qed.

  Section sumany_unblock.
    Context {𝔄 𝔇 𝔅l} (EL: enum_layout) (Ke: pctx (enumₛ EL 𝔅l) 𝔄) (lts: hlist lty 𝔅l)
      (j: fin (length 𝔅l)) (Kc: pctx 𝔇 (𝔅l !!ₗ j)) (ty: type 𝔇) (κ: lft).

    Local Notation lts' := (hlist_set lts j (pctx_plug Kc (UniqBlocked ty κ))).
    Local Notation ltS := (pctx_plug Ke (SumAnyLty EL lts)).
    Local Notation ltS' := (pctx_plug Ke (SumAnyLty EL lts')).
    Local Notation tyl := (sumany_tyl lts).
    Local Notation Kf w := (pctx_app Ke (PSum EL (sumany_tyl lts) j w Kc)).
    Local Notation wsetf := (sumany_col_wset EL Ke (sumany_tyl lts) j Kc).
    (** The final value of the blocked leaf of an element, if at variant [j], and the value given
        back. *)
    Local Notation SF ζm q y := (λ π, (λ a, place_rfn_den (blk_rfn (pctx_get Kc a) ζm
      (pctx_path Kc (false :: pctx_path Ke q))) π) <$> psum_proj j (pctx_get Ke y)).
    Local Notation SV z := (λ π, (λ z': ~~𝔇 * list fbyte, vπ z'.1 π) <$> z).

    Lemma lty_rfn_sumany_at (lts0: hlist lty 𝔅l) (X: lty 𝔇) w y a ζm q :
      lts0 +!! j = pctx_plug Kc X → psum_proj j (pctx_get Ke y) = Some a →
      lty_rfn (pctx_plug Ke (SumAnyLty EL lts0)) y ζm q =
        pctx_rfn (Kf w) y ζm q (lty_rfn X (pctx_get Kc a) ζm (pctx_path Kc (false :: pctx_path Ke q))).
    Proof.
      intros Hj Ea. have Hy := psum_proj_Some _ _ _ Ea.
      rewrite lty_rfn_plug pctx_rfn_app. cbn [pctx_rfn]. rewrite Ea Hy lty_rfn_sumany_pinj Hj lty_rfn_plug.
      done.
    Qed.

    (** An element at variant [j], with the component [lts0 +!! j = pctx_plug Kc X], as the plug of
        [X] at [Ke], [PSum j], [Kc]. *)
    Lemma obown_sumany_at {iv: bool} m (lts0: hlist lty 𝔅l) (X: lty 𝔇) w y a ζm q tπ d g tid l :
      pctx_cpos Ke → lts0 +!! j = pctx_plug Kc X → psum_proj j (pctx_get Ke y) = Some a →
      lty_no_open (pctx_plug Kc X) →
      ltype_obownb [] true false false iv (pctx_plug Ke (SumAnyLty EL lts0)) m
        (lty_pat (pctx_plug Ke (SumAnyLty EL lts0))) (lty_rfn (pctx_plug Ke (SumAnyLty EL lts0)) y ζm q)
        tπ d g tid l ⊣⊢
      ltype_obownb [] true false false iv (pctx_plug (Kf w) X) m (pctx_pat (Kf w) (lty_pat X))
        (pctx_rfn (Kf w) y ζm q (lty_rfn X (pctx_get Kc a) ζm (pctx_path Kc (false :: pctx_path Ke q))))
        tπ d g tid l.
    Proof.
      intros HK Hj Ea Hno. have Hy := psum_proj_Some _ _ _ Ea.
      rewrite lty_pat_plug pctx_plug_app pctx_pat_app pctx_rfn_app. cbn [pctx_plug pctx_pat pctx_rfn].
      rewrite Ea lty_rfn_plug Hy lty_rfn_sumany_pinj Hj lty_rfn_plug.
      apply bi.equiv_entails; split; iIntros "H"; (iApply (obown_plug_cpos_wand with "[] H"); [done|]);
        iIntros (iv' m' d' tπ' l' _) "H".
      - rewrite (sumany_sum_obown _ _ _ _ _ tyl) pat_nth_sumany Hj lty_pat_plug.
        by iDestruct "H" as "[_ H]".
      - rewrite (sumany_sum_obown _ _ _ _ _ tyl) pat_nth_sumany Hj lty_pat_plug.
        iSplit; [iPureIntro; apply Hno|]. iExact "H".
    Qed.

    (** An element at another variant than [j] does not depend on the component [j]. *)
    Lemma obown_sumany_set_other {iv: bool} m (lts0: hlist lty 𝔅l) (X: lty (𝔅l !!ₗ j)) y ζm q tπ d g tid l :
      pctx_cpos Ke → psum_proj j (pctx_get Ke y) = None →
      ltype_obownb [] true false false iv (pctx_plug Ke (SumAnyLty EL lts0)) m
        (lty_pat (pctx_plug Ke (SumAnyLty EL lts0))) (lty_rfn (pctx_plug Ke (SumAnyLty EL lts0)) y ζm q)
        tπ d g tid l ⊣⊢
      ltype_obownb [] true false false iv (pctx_plug Ke (SumAnyLty EL (hlist_set lts0 j X))) m
        (lty_pat (pctx_plug Ke (SumAnyLty EL (hlist_set lts0 j X))))
        (lty_rfn (pctx_plug Ke (SumAnyLty EL (hlist_set lts0 j X))) y ζm q) tπ d g tid l.
    Proof.
      intros HK Ea. destruct (pinj_cases (pctx_get Ke y)) as (i & b & Hy).
      destruct (decide (i = j)) as [->|Hij]; [by rewrite Hy psum_proj_pinj in Ea|].
      have Hr : lty_rfn (pctx_plug Ke (SumAnyLty EL (hlist_set lts0 j X))) y ζm q =
        lty_rfn (pctx_plug Ke (SumAnyLty EL lts0)) y ζm q.
      { rewrite !lty_rfn_plug Hy !lty_rfn_sumany_pinj hlookup_hlist_set_ne //. }
      rewrite Hr !lty_pat_plug !lty_rfn_plug.
      apply bi.equiv_entails; split; iIntros "H"; (iApply (obown_plug_cpos_wand with "[] H"); [done|]);
        iIntros (iv' m' d' tπ' l' _) "H";
        rewrite Hy lty_rfn_sumany_pinj !ltype_obown_sumany_pinj !pat_nth_sumany hlookup_hlist_set_ne //.
    Qed.

    Lemma sumany_col_wset_some `{!Sized 𝔇} y a z ζm q r :
      pctx_cpos Ke → pctx_cpos Kc → psum_proj j (pctx_get Ke y) = Some a →
      ∃ b, psum_proj j (pctx_get Ke (wsetf y (Some z))) = Some b ∧ pctx_get Kc b = z.1 ∧
        pctx_rfn (Kf a) (wsetf y (Some z)) ζm q r = pctx_rfn (Kf a) (pctx_bset (Kf a) y 0 z.2) ζm q r.
    Proof.
      intros HK HKc Ea. rewrite /sumany_col_wset Ea. cbn beta iota.
      have HKf : pctx_cposs (Kf a).
      { rewrite pctx_cposs_app /=. apply andb_True. split; by apply pctx_cpos_cposs. }
      have ? := pctx_cposs_noshr _ HKf.
      have Hin : pctx_in (Kf a) y.
      { apply pctx_cpos_in_app; [done|]. simpl. rewrite Ea. by apply pctx_cpos_in. }
      have Hin' : pctx_in (Kf a) (pctx_bset (Kf a) y 0 z.2) by apply pctx_in_bset.
      rewrite /pctx_wset pctx_bset_set //; [|apply syn_pmeta_eq_sized].
      set yy := pctx_set (Kf a) (pctx_bset (Kf a) y 0 z.2) z.1.
      have Hin2 : pctx_in (Kf a) yy by apply pctx_cposs_in_set.
      apply pctx_cpos_in_app in Hin2; [|done]. cbn [pctx_in] in Hin2.
      destruct (psum_proj j (pctx_get Ke yy)) as [b|] eqn:Eb; [|done].
      exists b. split; [done|]. split.
      - have Hg : pctx_get (Kf a) yy = z.1 by apply pctx_get_set.
        rewrite pctx_get_app in Hg. cbn [pctx_get] in Hg. rewrite /psum_proj_or Eb in Hg. done.
      - by rewrite pctx_rfn_set.
    Qed.

    Lemma colok_comp_ub :
      lty_colok false (SumAnyLty EL lts') = true → lty_colok false (pctx_plug Kc (UniqBlocked ty κ)) = true.
    Proof.
      cbn [lty_colok]. intros Hc. apply andb_true_iff in Hc as [Hc _].
      have := forallb_hcmap_hlookup (λ _ lt, lty_colok false lt) lts' j Hc. by rewrite /= hlookup_hlist_set.
    Qed.

    Lemma colok_comp_ofty :
      pctx_cpos Kc → lty_colok false (SumAnyLty EL lts') = true → lty_colok false (pctx_plug Kc (OfTy ty)) = true.
    Proof.
      intros HKc Hc. apply (lty_colok_plug_cpos Kc false (UniqBlocked ty κ)); [done|by intros ? ?|].
      by apply colok_comp_ub.
    Qed.

    (** ** One element *)

    Lemma elem_col_unblock_sumany {iv: bool} `{!Sized 𝔄} `{!Sized 𝔇} m y ζm q tπ d g tid l :
      pctx_cpos Ke → pctx_cpos Kc → lts +!! j = pctx_plug Kc (OfTy ty) →
      lty_colok false (SumAnyLty EL lts') = true → ptr_valid_range l (syn_bsize 𝔄) →
      [†κ] -∗ ⧖((m + S d) `max` g) -∗
      ltype_obownb [] true false false iv ltS' m (lty_pat ltS') (lty_rfn ltS' y ζm q) tπ d g tid l ={lazyB}=∗
      guarded_upd lazyE @[ty_lft ty] (∃ (z: option (~~𝔇 * list fbyte)) d' g' tπ',
        ⌜d ≤ d' ∧ g ≤ g' ∧ (is_Some z ↔ is_Some (psum_proj j (pctx_get Ke y)))⌝ ∗ ⧖((m + S d') `max` g') ∗
        ▷ (SF ζm q y :== SV z) ∗
        ltype_obownb [] true false false iv ltS m (lty_pat ltS) (lty_rfn ltS (wsetf y z) ζm q) tπ' d' g' tid l).
    Proof.
      intros HK HKc Hj Hc Hl. iIntros "#† #⧖ H".
      destruct (psum_proj j (pctx_get Ke y)) as [a|] eqn:Ea; last first.
      { iModIntro. iApply guarded_upd_intro. iModIntro. iExists None, d, g, tπ. iFrame "⧖".
        iSplit; [iPureIntro; split_and!; [lia|lia|split; intros [? [=]]]|].
        iSplitR; [iNext; rewrite ?Ea; iApply proph_eqz_refl|]. rewrite /sumany_col_wset. cbn beta iota.
        by rewrite (obown_sumany_set_other m lts (pctx_plug Kc (UniqBlocked ty κ)) y ζm q tπ d g tid l HK Ea). }
      have Hcu := colok_comp_ub Hc. have Hco := colok_comp_ofty HKc Hc.
      iEval (rewrite (obown_sumany_at m lts' (UniqBlocked ty κ) a y a ζm q tπ d g tid l HK
        ltac:(by rewrite hlookup_hlist_set) Ea (lty_colok_no_open _ _ Hcu))) in "H".
      iEval (cbn [lty_rfn]) in "H".
      have HKf : pctx_cposs (Kf a).
      { rewrite pctx_cposs_app /=. apply andb_True. split; by apply pctx_cpos_cposs. }
      iMod (elem_col_unblock_cposs_gen (Kf a) m ty κ y ζm q with "† H") as "U"; [done|done|solve_lshape|].
      iModIntro. iApply (guarded_upd_mono with "[] U").
      iIntros "(%x' & %fbs & %d1 & %g1 & %tπ' & #⧖' & Eqz & _ & H) !>".
      iExists (Some (x', fbs)), (d `max` d1), (g `max` g1), tπ'.
      iSplit. { iPureIntro. split_and!; [lia|lia|]. split; intros _; by eexists. }
      iSplit. { iCombine "⧖ ⧖'" as "⧖2". iApply (persistent_time_receipt_mono with "⧖2"). lia. }
      iSplitL "Eqz".
      { iNext. iDestruct (proph_eqz_constr (λ a, Some a) (default (vπ x' inhabitant)) with "Eqz") as "Eqz"; [done|].
        iExact "Eqz". }
      destruct (sumany_col_wset_some y a (x', fbs) ζm q (inl (PlaceIn x')) HK HKc Ea) as (b & Eb & Hb & Hrf).
      rewrite (obown_sumany_at m lts (OfTy ty) a _ b ζm q _ _ _ tid l HK Hj Eb (lty_colok_no_open _ _ Hco)).
      cbn [lty_rfn]. rewrite Hb Hrf /=.
      iApply (ltype_bown_owned_depth_mono with "H"); lia.
    Qed.

    (** ** The elements and the node *)

    Lemma elems_col_unblock_sumany {iv: bool} `{!Sized 𝔄} `{!Sized 𝔇} m ζm q k (ys: list (~~𝔄)) tπs d g tid l :
      pctx_cpos Ke → pctx_cpos Kc → lts +!! j = pctx_plug Kc (OfTy ty) →
      lty_colok false (SumAnyLty EL lts') = true →
      (∀ i, i < length ys → ptr_valid_range (l +ₗ ((k + i) * syn_bsize 𝔄)%nat) (syn_bsize 𝔄)) →
      [†κ] -∗ ⧖((m + S d) `max` g) -∗
      ([∗ list] i ↦ y; tπ ∈ ys; tπs, ltype_obownb [] true false false iv ltS' m (lty_pat ltS')
        (lty_rfn ltS' y ζm (fcode (k + i) ++ q)) tπ d g tid (l +ₗ ((k + i) * syn_bsize 𝔄)%nat)) ={lazyB}=∗
      guarded_upd lazyE @[ty_lft ty] (∃ (zs: list (option (~~𝔇 * list fbyte))) d' g' tπs',
        ⌜length zs = length ys ∧ d ≤ d' ∧ g ≤ g' ∧
          ∀ i y z, ys !! i = Some y → zs !! i = Some z → (is_Some z ↔ is_Some (psum_proj j (pctx_get Ke y)))⌝ ∗
        ⧖((m + S d') `max` g') ∗
        ▷ ([∗ list] i ↦ y; z ∈ ys; zs, SF ζm (fcode (k + i) ++ q) y :== SV z) ∗
        [∗ list] i ↦ y; tπ ∈ zip_with wsetf ys zs; tπs',
          ltype_obownb [] true false false iv ltS m (lty_pat ltS) (lty_rfn ltS y ζm (fcode (k + i) ++ q))
            tπ d' g' tid (l +ₗ ((k + i) * syn_bsize 𝔄)%nat)).
    Proof.
      intros HK HKc Hj Hc. revert k tπs. induction ys as [|y ys IH]; intros k tπs Hv; iIntros "#† #⧖ H".
      - iDestruct (big_sepL2_nil_inv_l with "H") as %->. iModIntro.
        iApply guarded_upd_intro. iModIntro. iExists [], d, g, []. iFrame "⧖".
        iSplit; [iPureIntro; split_and!; [done|done|done|]; by intros ?? ? []|]. iSplit; [by iIntros "!>"|done].
      - iDestruct (big_sepL2_cons_inv_l with "H") as (tπ tπs0 ->) "[H1 H]".
        rewrite Nat.add_0_r.
        iMod (elem_col_unblock_sumany with "† ⧖ H1") as "U1"; [done..| |].
        { have H0 := Hv 0. rewrite Nat.add_0_r in H0. apply H0. simpl. lia. }
        iMod (IH (S k) with "† ⧖ [H]") as "U2".
        { intros i Hi. replace (S k + i) with (k + S i) by lia. apply Hv. simpl. lia. }
        { iApply (big_sepL2_mono with "H"). intros i y' tπ' _ _. by rewrite Nat.add_succ_r. }
        iModIntro. iDestruct (guarded_upd_sep with "U1 U2") as "U".
        iApply (guarded_upd_mono with "[] U").
        iIntros "[(%z1 & %d1 & %g1 & %tπ1 & %Hd1 & #⧖1 & Eqz1 & H1)
          (%zs & %d2 & %g2 & %tπs2 & %Hd2 & #⧖2 & Eqz2 & H2)] !>".
        iExists (z1 :: zs), (d1 `max` d2), (g1 `max` g2), (tπ1 :: tπs2).
        iSplit.
        { iPureIntro. destruct Hd1 as (? & ? & Hz1). destruct Hd2 as (? & ? & ? & Hzs). split_and!; [simpl; lia|lia|lia|].
          intros [|i] y' z' Hy' Hz'; simpl in Hy', Hz'; [by simplify_eq|]. by apply (Hzs i). }
        iCombine "⧖1 ⧖2" as "⧖3".
        iSplit; [iApply (persistent_time_receipt_mono with "⧖3"); lia|].
        iSplitL "Eqz1 Eqz2".
        { iNext. rewrite big_sepL2_cons Nat.add_0_r. iFrame "Eqz1".
          iApply (big_sepL2_mono with "Eqz2"). intros i y' x' _ _. by rewrite Nat.add_succ_r. }
        cbn [zip_with]. rewrite big_sepL2_cons Nat.add_0_r. iSplitL "H1".
        + iApply (ltype_bown_owned_depth_mono with "H1"); lia.
        + iApply (big_sepL2_mono with "H2"). iIntros (i y' tπ' _ _) "H". rewrite Nat.add_succ_r.
          iApply (ltype_bown_owned_depth_mono with "H"); lia.
    Qed.

    Lemma slice_col_unblock_bown_sumany {iv: bool} {o v} `{!Sized 𝔄} `{!Sized 𝔇} m ζm (ys: list (~~𝔄)) q
        tπ d g tid l :
      pctx_cpos Ke → pctx_cpos Kc → lts +!! j = pctx_plug Kc (OfTy ty) →
      lty_colok false (SumAnyLty EL lts') = true → ptr_valid_range l (length ys * syn_bsize 𝔄) →
      [†κ] -∗ ⧖((m + S d) `max` g) -∗
      ltype_obownb [] o false v iv (SliceLty ltS') m (lty_pat (SliceLty ltS'))
        (lty_rfn (SliceLty ltS') ys ζm q) tπ d g tid l ={lazyB}=∗
      guarded_upd lazyE @[ty_lft ty] (∃ (zs: list (option (~~𝔇 * list fbyte))) d' g' tπ',
        ⌜length zs = length ys ∧ d ≤ d' ∧ g ≤ g' ∧
          ∀ i y z, ys !! i = Some y → zs !! i = Some z → (is_Some z ↔ is_Some (psum_proj j (pctx_get Ke y)))⌝ ∗
        ⧖((m + S d') `max` g') ∗
        ▷ ([∗ list] i ↦ y; z ∈ ys; zs, SF ζm (fcode i ++ q) y :== SV z) ∗
        ltype_obownb [] o false v iv (SliceLty ltS) m (lty_pat (SliceLty ltS))
          (lty_rfn (SliceLty ltS) (zip_with wsetf ys zs) ζm q) tπ' d' g' tid l).
    Proof.
      iIntros (HK HKc Hj Hc Hl) "#† #⧖ H". cbn [ltype_obownb lty_pat lty_rfn].
      rewrite /slice_bnode /elems_bnode /pat_nth /=.
      iDestruct "H" as (tπs Ht) "H". rewrite big_sepL2_imap_l'.
      have Hv : ∀ i, i < length ys → ptr_valid_range (l +ₗ ((0 + i) * syn_bsize 𝔄)%nat) (syn_bsize 𝔄).
      { intros i Hi. apply (ptr_valid_range_shift _ _ _ _ Hl). simpl. nia. }
      iMod (elems_col_unblock_sumany m ζm q 0 ys tπs with "† ⧖ H") as "U"; [done..|].
      iModIntro. iApply (guarded_upd_mono with "[] U").
      iIntros "(%zs & %d' & %g' & %tπs' & %Hl' & ⧖' & Eqz & H) !>".
      iExists zs, d', g', (elems_tree tπs'). iFrame "⧖' Eqz". iSplit; [done|].
      iExists tπs'. iSplit; [done|]. rewrite big_sepL2_imap_l'. iExact "H".
    Qed.

    (** ** The ghost ownership of the unblocked leaves *)

    Local Notation GZ m d g tid z := (match z with
      | Some z' => ▷^(pctx_mode Kc (pctx_mode Ke m)) ty.(ty_gho_own) (z': ~~𝔇 * list fbyte).1
          (pctx_depth Kc (pctx_depth Ke d)) g tid
      | None => True end)%I.

    Lemma elem_sumany_gho {iv: bool} `{!Sized 𝔇} m y z ζm q tπ d g tid l :
      pctx_cpos Ke → pctx_cpos Kc → lts +!! j = pctx_plug Kc (OfTy ty) →
      lty_colok false (SumAnyLty EL lts') = true →
      (is_Some z ↔ is_Some (psum_proj j (pctx_get Ke y))) →
      ltype_obownb [] true false false iv ltS m (lty_pat ltS) (lty_rfn ltS (wsetf y z) ζm q) tπ d g tid l -∗
      ⌜is_Some z → pctx_mode Kc (pctx_mode Ke 0) ≤ d⌝ ∗ GZ m d g tid z ∗
      (GZ m d g tid z -∗
        ltype_obownb [] true false false iv ltS m (lty_pat ltS) (lty_rfn ltS (wsetf y z) ζm q) tπ d g tid l).
    Proof.
      intros HK HKc Hj Hc Hz. destruct z as [z'|]; last first.
      { iIntros "H". iSplit; [by iIntros ([? [=]])|]. iSplit; [done|]. by iIntros "_". }
      destruct (psum_proj j (pctx_get Ke y)) as [a|] eqn:Ea; [|by destruct (proj1 Hz)].
      have Hco := colok_comp_ofty HKc Hc.
      destruct (sumany_col_wset_some y a z' ζm q (inl (PlaceIn z'.1)) HK HKc Ea) as (b & Eb & Hb & _).
      rewrite (obown_sumany_at m lts (OfTy ty) a _ b ζm q _ _ _ tid l HK Hj Eb (lty_colok_no_open _ _ Hco)).
      cbn [lty_rfn]. rewrite Hb.
      have HKf : pctx_cposs (Kf a).
      { rewrite pctx_cposs_app /=. apply andb_True. split; by apply pctx_cpos_cposs. }
      iIntros "H". iDestruct (obown_plug_cposs_gho with "H") as "(%Hk & G & Cl)"; [done|].
      rewrite pctx_mode_app /= in Hk.
      rewrite !pctx_mode_app !pctx_depth_app /=. iFrame "G Cl". iPureIntro. intros _. done.
    Qed.

    Lemma elems_sumany_gho {iv: bool} `{!Sized 𝔇} m ζm q k (ys: list (~~𝔄))
        (zs: list (option (~~𝔇 * list fbyte))) tπs d g tid l :
      pctx_cpos Ke → pctx_cpos Kc → lts +!! j = pctx_plug Kc (OfTy ty) →
      lty_colok false (SumAnyLty EL lts') = true → length zs = length ys →
      (∀ i y z, ys !! i = Some y → zs !! i = Some z → (is_Some z ↔ is_Some (psum_proj j (pctx_get Ke y)))) →
      ([∗ list] i ↦ y; tπ ∈ zip_with wsetf ys zs; tπs,
        ltype_obownb [] true false false iv ltS m (lty_pat ltS) (lty_rfn ltS y ζm (fcode (k + i) ++ q))
          tπ d g tid (l +ₗ ((k + i) * syn_bsize 𝔄)%nat)) -∗
      ⌜omap id zs = [] ∨ pctx_mode Kc (pctx_mode Ke 0) ≤ d⌝ ∗
      ([∗ list] w ∈ omap id zs, GZ m d g tid (Some w)) ∗
      (([∗ list] w ∈ omap id zs, GZ m d g tid (Some w)) -∗
        [∗ list] i ↦ y; tπ ∈ zip_with wsetf ys zs; tπs,
          ltype_obownb [] true false false iv ltS m (lty_pat ltS) (lty_rfn ltS y ζm (fcode (k + i) ++ q))
            tπ d g tid (l +ₗ ((k + i) * syn_bsize 𝔄)%nat)).
    Proof.
      intros HK HKc Hj Hc. revert k zs tπs. induction ys as [|y ys IH]; intros k [|z zs] tπs Hlz Hcons;
        simpl in Hlz; try lia.
      - iIntros "H". iSplit; [by iLeft|]. iSplit; [done|]. by iIntros "_".
      - cbn [zip_with]. iIntros "H". iDestruct (big_sepL2_cons_inv_l with "H") as (tπ tπs0 ->) "[H1 H]".
        rewrite Nat.add_0_r.
        iDestruct (elem_sumany_gho with "H1") as "(%Hk1 & G1 & Cl1)"; [done..|by apply (Hcons 0)|].
        iDestruct (IH (S k) zs tπs0 with "[H]") as "(%Hk2 & G2 & Cl2)";
          [lia|intros i y' z' ??; by apply (Hcons (S i))| |].
        { iApply (big_sepL2_mono with "H"). intros i y' tπ' _ _. by rewrite Nat.add_succ_r. }
        destruct z as [z'|].
        + rewrite (_: omap id (Some z' :: zs) = z' :: omap id zs); [|done]. rewrite big_sepL_cons.
          iSplit; [iPureIntro; right; by apply Hk1|]. iFrame "G1 G2". iIntros "[G1 G2]".
          rewrite big_sepL2_cons Nat.add_0_r. iSplitL "G1 Cl1"; [by iApply "Cl1"|].
          iDestruct ("Cl2" with "G2") as "H". iApply (big_sepL2_mono with "H"). intros i y' tπ' _ _.
          by rewrite Nat.add_succ_r.
        + rewrite (_: omap id (None :: zs) = omap id zs); [|done].
          iSplit; [iPureIntro; exact Hk2|]. iFrame "G2". iIntros "G2".
          rewrite big_sepL2_cons Nat.add_0_r. iSplitL "G1 Cl1"; [by iApply "Cl1"|].
          iDestruct ("Cl2" with "G2") as "H". iApply (big_sepL2_mono with "H"). intros i y' tπ' _ _.
          by rewrite Nat.add_succ_r.
    Qed.

    Lemma slice_sumany_gho_split {iv: bool} {o v} `{!Sized 𝔇} m ζm (ys: list (~~𝔄))
        (zs: list (option (~~𝔇 * list fbyte))) q tπ d g tid l :
      pctx_cpos Ke → pctx_cpos Kc → lts +!! j = pctx_plug Kc (OfTy ty) →
      lty_colok false (SumAnyLty EL lts') = true → length zs = length ys →
      (∀ i y z, ys !! i = Some y → zs !! i = Some z → (is_Some z ↔ is_Some (psum_proj j (pctx_get Ke y)))) →
      ltype_obownb [] o false v iv (SliceLty ltS) m (lty_pat (SliceLty ltS))
        (lty_rfn (SliceLty ltS) (zip_with wsetf ys zs) ζm q) tπ d g tid l -∗
      ⌜omap id zs = [] ∨ pctx_mode Kc (pctx_mode Ke 0) ≤ d⌝ ∗
      ([∗ list] w ∈ omap id zs, GZ m d g tid (Some w)) ∗
      (([∗ list] w ∈ omap id zs, GZ m d g tid (Some w)) -∗
        ltype_obownb [] o false v iv (SliceLty ltS) m (lty_pat (SliceLty ltS))
          (lty_rfn (SliceLty ltS) (zip_with wsetf ys zs) ζm q) tπ d g tid l).
    Proof.
      iIntros (HK HKc Hj Hc Hlz Hcons) "H". cbn [ltype_obownb lty_pat lty_rfn].
      rewrite /slice_bnode /elems_bnode /pat_nth /=.
      iDestruct "H" as (tπs Ht) "H". rewrite big_sepL2_imap_l'.
      iDestruct (elems_sumany_gho m ζm q 0 ys zs tπs with "H") as "($ & $ & Cl)"; [done..|].
      iIntros "G". iExists tπs. iSplit; [done|]. rewrite big_sepL2_imap_l'. by iApply "Cl".
    Qed.

    (** ** Receipts, well-formedness, reservations *)

    Lemma lty_ncol_unblock_sumany e mm :
      pctx_cpos Ke → pctx_cpos Kc → lts +!! j = pctx_plug Kc (OfTy ty) →
      lty_ncol ltS' e mm = lty_ncol ltS e mm + S e.
    Proof.
      intros HK HKc Hj.
      have H1 := lty_ncol_plug_cpos_eq Ke (SumAnyLty EL lts') (SumAnyLty EL lts) e mm HK.
      have H5 : lty_ncol (SumAnyLty EL lts') (pctx_ne Ke e mm) (pctx_nmm Ke e mm) +
          lty_ncol (pctx_plug Kc (OfTy ty)) (pctx_ne Ke e mm) (pctx_nmm Ke e mm) =
        lty_ncol (SumAnyLty EL lts) (pctx_ne Ke e mm) (pctx_nmm Ke e mm) +
          lty_ncol (pctx_plug Kc (UniqBlocked ty κ)) (pctx_ne Ke e mm) (pctx_nmm Ke e mm).
      { rewrite -Hj. cbn [lty_ncol].
        exact (hsum_hlist_set (λ _ lt, lty_ncol lt (pctx_ne Ke e mm) (pctx_nmm Ke e mm)) lts j
          (pctx_plug Kc (UniqBlocked ty κ))). }
      have H6 := lty_ncol_plug_cpos_eq Kc (UniqBlocked ty κ) (OfTy ty) (pctx_ne Ke e mm) (pctx_nmm Ke e mm) HKc.
      simpl in H6. rewrite !(pctx_cpos_ne Kc _ _ HKc) in H6. rewrite !(pctx_cpos_ne Ke _ _ HK) in H1 H5 H6.
      lia.
    Qed.

    Lemma lty_wfg_sumany_unblock s :
      pctx_cpos Kc → lts +!! j = pctx_plug Kc (OfTy ty) → lty_colok false (SumAnyLty EL lts') = true →
      lty_wfg s (SumAnyLty EL lts') → lty_wfg s (SumAnyLty EL lts).
    Proof.
      intros HKc Hj Hc. cbn [lty_wfg]. intros (Hp & Hr & Hk & Hv & Hw).
      split; [exact Hp|]. split; [exact Hr|]. split; [exact Hk|]. split; [done|].
      apply foldr_and_hcmap, HForall_hlookup_iff=> i.
      have Hi := HForall_hlookup _ _ i (proj1 (foldr_and_hcmap _ _) Hw). cbv beta in Hi |- *.
      destruct (decide (i = j)) as [->|Hij]; [|by rewrite hlookup_hlist_set_ne in Hi].
      rewrite hlookup_hlist_set in Hi. rewrite Hj. destruct Hi as (Hs & Hwi & _).
      split_and!; [done| |].
      - eapply (lty_wfg_plug_change Kc _ (UniqBlocked ty κ)); [done|exact Hwi|].
        eapply (lty_wfg_leaf _ (UniqBlocked ty κ)); [done|done|]. by eapply lty_wfg_plug.
      - apply (lty_colok_no_open false). by apply colok_comp_ofty.
    Qed.

    Lemma lty_colok_sumany_unblock b :
      pctx_cpos Kc → lts +!! j = pctx_plug Kc (OfTy ty) →
      lty_colok b (SumAnyLty EL lts') = true → lty_colok b (SumAnyLty EL lts) = true.
    Proof.
      intros HKc Hj. apply lty_colok_sumany_set.
      - rewrite Hj. intros Hc. apply (lty_colok_plug_cpos Kc false (UniqBlocked ty κ)); [done|by intros ? ?|exact Hc].
      - intros _. by apply lty_has_ublk_plug_cpos.
    Qed.

    Lemma lty_wfg_slice_col_unblock_sumany s :
      pctx_cpos Ke → pctx_cpos Kc → lts +!! j = pctx_plug Kc (OfTy ty) →
      lty_wfg s (SliceLty ltS') → lty_wfg s (SliceLty ltS).
    Proof.
      intros HK HKc Hj. cbn [lty_wfg]. intros (H1 & H2 & H3 & Hs & Hw & Hc).
      have Hcs : lty_colok false (SumAnyLty EL lts') = true.
      { destruct (lty_colok_plug_cpos_hole Ke false _ HK Hc) as [[|] Hb]; exact Hb. }
      split_and!; try done.
      - eapply (lty_wfg_plug_change Ke _ (SumAnyLty EL lts')); [|exact Hw|].
        + symmetry. by apply lty_fold_sumany_col.
        + apply lty_wfg_sumany_unblock; [done|done|done|]. by eapply lty_wfg_plug.
      - eapply lty_colok_plug_cpos; [done| |exact Hc]. intros b. by apply lty_colok_sumany_unblock.
    Qed.

    Lemma prfn_rsv_unblock_sumany `{!Sized 𝔇} y z ζm q ζl :
      pctx_cpos Ke → pctx_cpos Kc → lts +!! j = pctx_plug Kc (OfTy ty) →
      (is_Some z ↔ is_Some (psum_proj j (pctx_get Ke y))) →
      prfn_rsv (lty_rfn ltS' y ζm q) ζl → prfn_rsv (lty_rfn ltS (wsetf y z) ζm q) ζl.
    Proof.
      intros HK HKc Hj Hz.
      destruct (psum_proj j (pctx_get Ke y)) as [a|] eqn:Ea; last first.
      { destruct z; [by destruct (proj1 Hz)|]. rewrite /sumany_col_wset.
        destruct (pinj_cases (pctx_get Ke y)) as (i & b & Hy).
        destruct (decide (i = j)) as [->|Hij]; [by rewrite Hy psum_proj_pinj in Ea|].
        rewrite !lty_rfn_plug Hy !lty_rfn_sumany_pinj hlookup_hlist_set_ne //. }
      destruct z as [z'|]; [|by destruct (proj2 Hz)].
      have HKf : pctx_cposs (Kf a).
      { rewrite pctx_cposs_app /=. apply andb_True. split; by apply pctx_cpos_cposs. }
      destruct (sumany_col_wset_some y a z' ζm q (inl (PlaceIn z'.1)) HK HKc Ea) as (b & Eb & Hb & Hrf).
      rewrite (lty_rfn_sumany_at lts' (UniqBlocked ty κ) a y a ζm q (hlookup_hlist_set _ _ _) Ea).
      rewrite (lty_rfn_sumany_at lts (OfTy ty) a _ b ζm q Hj Eb). cbn [lty_rfn]. rewrite Hb Hrf.
      rewrite pctx_cposs_rsv_bset //.
      apply pctx_rfn_rsv_mono; [by apply pctx_cposs_swf_c| |done|intros _; apply prfn_rsv_in].
      exact (rshape_ok_fit _ _ (lty_rfn_lshape (UniqBlocked ty κ) (pctx_get Kc a) ζm
        (pctx_path Kc (false :: pctx_path Ke q)))).
    Qed.


    Lemma pat_blk_lfts_sumany_unblock :
      lts +!! j = pctx_plug Kc (OfTy ty) →
      pat_blk_lfts (lty_pat (SumAnyLty EL lts)) ⊆ pat_blk_lfts (lty_pat (SumAnyLty EL lts')).
    Proof.
      intros Hj α. cbn [lty_pat]. change (pat_blk_lfts (PatSum ?x)) with (pat_blk_lfts x).
      rewrite !pat_blk_lfts_struct hcmap_hlist_set.
      have Hl : hcmap (λ _ lt, lty_pat lt) lts =
        <[fin_to_nat j := lty_pat (lts +!! j)]> (hcmap (λ _ lt, lty_pat lt) lts).
      { symmetry. apply list_insert_id. apply hcmap_lookup. }
      rewrite {1}Hl. intros Hα.
      destruct (elem_of_concat_insert _ _ _ _ (lty_pat (pctx_plug Kc (UniqBlocked ty κ))) _ Hα) as [Hα'|Hα'];
        [|done].
      apply elem_of_concat_insert_at; [rewrite length_hcmap; apply fin_to_nat_lt|].
      rewrite Hj lty_pat_plug in Hα'. rewrite lty_pat_plug.
      destruct (pat_blk_lfts_plug Kc (lty_pat (UniqBlocked ty κ)) (lty_pat (OfTy ty)) α Hα') as [H|H];
        [simpl in H; set_solver|done].
    Qed.

    Lemma pat_okeys_sumany_unblock α :
      pctx_cpos Kc → lts +!! j = pctx_plug Kc (OfTy ty) →
      α ∈ pat_okeys (lty_pat (SumAnyLty EL lts)) → α ∈ pat_okeys (lty_pat (SumAnyLty EL lts')).
    Proof.
      intros HKc Hj. cbn [lty_pat]. change (pat_okeys (PatSum ?x)) with (pat_okeys x).
      rewrite !pat_okeys_struct hcmap_hlist_set.
      have Hl : hcmap (λ _ lt, lty_pat lt) lts =
        <[fin_to_nat j := lty_pat (lts +!! j)]> (hcmap (λ _ lt, lty_pat lt) lts).
      { symmetry. apply list_insert_id. apply hcmap_lookup. }
      rewrite {1}Hl. intros Hα.
      destruct (elem_of_concat_insert _ _ _ _ (lty_pat (pctx_plug Kc (UniqBlocked ty κ))) _ Hα) as [Hα'|Hα'];
        [|done].
      apply elem_of_concat_insert_at; [rewrite length_hcmap; apply fin_to_nat_lt|].
      rewrite Hj lty_pat_plug in Hα'. rewrite lty_pat_plug.
      rewrite (pat_okeys_plug Kc) in Hα'; [|exact (pctx_cpos_noshr Kc HKc)].
      rewrite (pat_okeys_plug Kc); [|exact (pctx_cpos_noshr Kc HKc)].
      simpl in Hα' |- *. done.
    Qed.

  End sumany_unblock.

  (** ** The rule *)

  (** The column unblock at the whole referent of a unique borrow of a slice, at the position [Kc]
      of the payload of the variant [j] of the enums at a column position [Ke] of the elements:
      after [κ], every element at variant [j] gets the leaf at [Kc] back, at the denotation of the
      refinement of its blocked leaf, with some bytes written into the records of the boxes above
      it ([sumany_col_wset]); the elements at another variant are unchanged. *)
  Lemma unblock_tctx_vplace_slice_col_sumany {𝔄 𝔅 𝔇 𝔅l 𝔄l 𝔄l'} `{!Sized 𝔄} `{!Sized 𝔇} p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} EL (Ke: pctx (enumₛ EL 𝔅l) 𝔄)
      (lts lts': hlist lty 𝔅l) j (Kc: pctx 𝔇 (𝔅l !!ₗ j)) (ty: type 𝔇) κ
      (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
    pctx_cpos Ke → pctx_cpos Kc →
    lts +!! j = pctx_plug Kc (OfTy ty) → lts' = hlist_set lts j (pctx_plug Kc (UniqBlocked ty κ)) →
    pctx_hnsl K → is_Some (pctx_uend K) →
    lctx_lft_alive E L (pctx_lft K ⊓ ty_lft ty) → unblock_tctx E L κ T T' f →
    unblock_tctx E L κ (p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (SumAnyLty EL lts'))) +:: T)
      (p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (SumAnyLty EL lts))) +:: T')
      (λ π '(x -:: xl), λ '(x' -:: xl'), x'.2 = x.2 ∧
        (∃ zs: list (option (~~𝔇 * list fbyte)), length zs = length (pctx_get K x.1) ∧
          x'.1 = pctx_set K x.1 (zip_with (sumany_col_wset EL Ke (sumany_tyl lts) j Kc) (pctx_get K x.1) zs) ∧
          ∀ i y a, pctx_get K x.1 !! i = Some y → psum_proj j (pctx_get Ke y) = Some a →
            ∃ z, zs !! i = Some (Some z) ∧
              vπ z.1 π = place_rfn_den (blk_rfn (pctx_get Kc a) x.2
                (pctx_path Kc (false :: pctx_path Ke (fcode i ++ pctx_vpath K)))) π) ∧
        f π xl xl').
  Proof.
    iIntros (HKe HKc Hj -> Hh [κu Hu] Alv Un G tid [x xl] ?) "#LFT #LCNT #TIME #PROPH #UNIQ #E #L G #†κ /=[(%v & %Hp & Own) T]".
    destruct x as [x₀ ζm].
    set lt := SliceLty (pctx_plug Ke (SumAnyLty EL (hlist_set lts j (pctx_plug Kc (UniqBlocked ty κ))))).
    set lt' := SliceLty (pctx_plug Ke (SumAnyLty EL lts)).
    have ? := pctx_cpos_noshr Ke HKe.
    iEval (rewrite vplace_own_open) in "Own". iDestruct "Own" as (Hwf D) "(#⧖0 & ⧗ & Own)".
    have Hc : lty_colok false (SumAnyLty EL (hlist_set lts j (pctx_plug Kc (UniqBlocked ty κ)))) = true.
    { have Hws := lty_wf_plug K lt Hwf. rewrite /lty_wf_at in Hws. subst lt. cbn [lty_wfg] in Hws.
      destruct Hws as (_ & _ & _ & _ & _ & Hc).
      destruct (lty_colok_plug_cpos_hole Ke false _ HKe Hc) as [[|] Hb]; exact Hb. }
    have Hfold : lty_fold lt' = lty_fold lt.
    { subst lt lt'. cbn [lty_fold]. f_equal. apply lty_fold_plug_eq'. symmetry. by apply lty_fold_sumany_col. }
    have Hwf' : lty_wf (pctx_plug K lt').
    { eapply lty_wf_plug_change; [exact Hwf| |exact Hfold].
      apply (lty_wfg_slice_col_unblock_sumany EL Ke lts j Kc ty κ); [done|done|done|]. exact (lty_wf_plug K lt Hwf). }
    have Hnr : lty_vnrc (pctx_plug K lt) = lty_vnrc (pctx_plug K lt') + S (pctx_vne K).
    { subst lt lt'. rewrite !lty_vnrc_plug. cbn [lty_num_receipts].
      have := lty_ncol_unblock_sumany EL Ke lts j Kc ty κ (pctx_vne K) (pctx_vnmm K) HKe HKc Hj. lia. }
    rewrite Hnr. iDestruct (cumulative_time_receipt_sep with "⧗") as "[⧗r ⧗]".
    iDestruct (cumulative_time_receipt_sep 1 (pctx_vne K) with "⧗") as "[⧗1 ⧗e]".
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗1 ⧖0") as "[_ £]"; [solve_ndisj|].
    iDestruct (lc_weaken (pctx_vacc_cred K D + 1 + 1) with "£") as "[£a £e]";
      [have := pctx_vacc_cred_le K D; rewrite /advance_credits; nia|].
    have Hdl: pctx_dlev K ≤ pctx_hmode K 0 + pctx_vne K + 1 by apply pctx_vhmode_ne_ge.
    have Hhm : pctx_hmode K 0 = 0 by apply (pctx_hmode_uend K κu).
    have Hdl1 : 1 ≤ pctx_dlev K by apply pctx_vroot_dlev.
    leaf_open "L" with "G" as "[L1 back]"; [set_solver|].
    iDestruct (Alv with "LCNT L1 E") as "#Lα". iMod ("back" with "L1") as "G".
    iMod (fractional.frac_split_guard_in_half with "G L") as (γ1) "[GT [GP [#GhT #BackT]]]";
      [solve_ndisj|].
    iMod (Un with "LFT LCNT TIME PROPH UNIQ E GhT GT †κ T") as (dT xl') "[#⧖T ToT']".
    iMod (fractional.frac_split_guard_in_half NllftG (fractional.half γ1) (fractional.half γ1)
      with "GP []") as (γ2) "[H1 [H2 [#Gh2 #Back2]]]"; [solve_ndisj|iApply guards_refl|].
    iAssert (fractional.half γ2 &&{↑NllftG}&&> @[pctx_lft K])%I as "#Hu".
    { iApply (guards_transitive with "Gh2"). iApply (guards_transitive with "GhT").
      iApply (guards_transitive with "Lα"). iApply llftl_intersect_incl_l. }
    iAssert (fractional.half γ2 &&{↑NllftG}&&> @[ty_lft ty])%I as "#Hty".
    { iApply (guards_transitive with "Gh2"). iApply (guards_transitive with "GhT").
      iApply (guards_transitive with "Lα"). iApply llftl_intersect_incl_r. }
    have Hpm : prfn_pmeta (lty_rfn lt (pctx_get K x₀) ζm (pctx_vpath K)) = syn_pmeta (pctx_get K x₀).
    { by apply lty_rfn_pmeta, (lty_pmok_of_wf K lt Hwf). }
    iMod (vroot_bacc_cpd_fat K lt with "LFT PROPH UNIQ Hu H1 £a Own")
      as (G' dh gh tπ bkh bss) "(% & G' & #G'G & -> & %Hdh & _ & (%Hvf & _ & _) & Hb & P & #UI & Cl)";
      [done|done|done|solve_ndisj|done|solve_lshape|].
    destruct Hdh as (Hdh & Hgh & Hin).
    have -> : bkh = [] by apply Hvf; rewrite /pctx_uvfat Hu.
    have Hcm : pctx_cmode K x₀ = 0 by rewrite /pctx_cmode (pctx_kind_uniq K κu 0 x₀ Hu).
    rewrite Hcm.
    iDestruct (pctx_vbptrs_hvalid with "P") as %Hvl.
    have Hvl' : ptr_valid_range (pctx_vloc K (lty_size lt) x₀) (length (pctx_get K x₀) * syn_bsize 𝔄)
      by exact Hvl.
    iDestruct (slice_col_unblock_bown_sumany EL Ke lts j Kc ty κ 0 ζm (pctx_get K x₀) (pctx_vpath K) _ dh gh
      tid _ HKe HKc Hj Hc Hvl' with "†κ [] Hb") as "U".
    { iApply (persistent_time_receipt_mono with "⧖0"). lia. }
    iMod (fupd_mask_mono with "U") as "U"; [solve_ndisj|].
    iMod (guarded_upd_run with "Hty H2 U")
      as "(H2 & %zs & %d' & %g' & %tπ' & (%Hl & %Hd' & %Hg' & %Hcons) & #⧖1 & Eqz & Hb)";
      [rewrite /lazyE; solve_ndisj|].
    iMod (lc_fupd_elim_later with "£e Eqz") as "Eqz".
    (* One receipt of the batch for the credits of the share and of the laters of the boxes, the
       others for the depth. *)
    have Hne : 1 ≤ pctx_vne K.
    { destruct (decide (pctx_vne K = 0)) as [Hz|Hz]; [|lia]. exfalso.
      by apply (pctx_uend_ulfts_ne K κu Hu), pctx_vne_ulfts. }
    iDestruct (cumulative_time_receipt_mono (1 + (pctx_vne K - 1)) with "⧗e") as "⧗e"; [lia|].
    iDestruct (cumulative_time_receipt_sep with "⧗e") as "[⧗c ⧗e]".
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗c ⧖1") as "[#⧖1' £s]";
      [solve_ndisj|].
    set ys' := zip_with (sumany_col_wset EL Ke (sumany_tyl lts) j Kc) (pctx_get K x₀) zs.
    set dd := pctx_depth Kc (pctx_depth Ke d'). set kb := pctx_mode Kc (pctx_mode Ke 0).
    have Hdd : dd ≤ d' by rewrite /dd (pctx_depth_sub Kc) (pctx_depth_sub Ke); lia.
    iDestruct (slice_sumany_gho_split EL Ke lts j Kc ty κ 0 ζm (pctx_get K x₀) zs with "Hb")
      as "(%Hk & Gs & Hb)"; [done..|].
    iDestruct (lc_weaken ((dd + dd * (g' + 2) + (0 + (dd + 1) * (g' + 1)) + 1 + 1) + (kb `min` d'))
      with "£s") as "[£s £k]"; [rewrite /advance_credits; nia|].
    iAssert (|={⊤}=> [∗ list] w ∈ omap id zs, ty.(ty_gho_own) w.1 dd g' tid)%I
      with "[Gs £k]" as ">Gs".
    { destruct Hk as [He|Hk].
      - iModIntro. rewrite He. done.
      - rewrite Nat.min_l; [|exact Hk]. iEval (rewrite -big_sepL_laterN) in "Gs".
        iApply (lc_fupd_elim_laterN with "£k Gs"). }
    iMod (share_guarded_list_c ty ⊤ (omap id zs) fst dd g' tid (fractional.half γ2)
      (⟨π, ∀ i y z, pctx_get K x₀ !! i = Some y → zs !! i = Some z →
        ((λ a, place_rfn_den (blk_rfn (pctx_get Kc a) ζm
          (pctx_path Kc (false :: pctx_path Ke (fcode i ++ pctx_vpath K)))) π) <$> psum_proj j (pctx_get Ke y)) =
        ((λ z': ~~𝔇 * list fbyte, vπ z'.1 π) <$> z)⟩)%I
      with "LFT Hty H2 £s Gs [Eqz]") as "(H2 & #Obs1 & Gs)"; [solve_ndisj| |].
    { iIntros (G0 n ζL) "#Gt £ Ws G0".
      iApply (proph_eqzs_use_guarded_i ⊤ (↑NllftG) n G0 (pctx_get K x₀) zs
        (λ i y π, (λ a, place_rfn_den (blk_rfn (pctx_get Kc a) ζm
          (pctx_path Kc (false :: pctx_path Ke (fcode i ++ pctx_vpath K)))) π) <$> psum_proj j (pctx_get Ke y))
        (λ _ z π, (λ z': ~~𝔇 * list fbyte, vπ z'.1 π) <$> z) with "Gt £ Eqz [Ws] G0");
        [apply prophN_sub_NllftG|solve_ndisj|].
      by iApply big_sepL_omap_dep. }
    iDestruct ("Hb" with "[Gs]") as "Hb".
    { iApply (big_sepL_mono with "Gs"). iIntros (? ? ?) "G". by iApply bi.laterN_intro. }
    iMod (cumulative_persistent_time_receipt with "TIME ⧗e ⧖1'") as "#⧖2"; [solve_ndisj|].
    set Dn := D `max` (pctx_vne K + (0 + S d') `max` g').
    iCombine "⧖0 ⧖2" as "⧖D".
    iMod ("Cl" $! lt' (lty_rfn lt' ys' ζm (pctx_vpath K)) d' g' Dn tπ'
      with "[%] [//] [%] [//] [%] [%] [%] [%] [%] [%] [%] [] [] [⧖D] G' P [Hb]") as "(Own & H1)".
    { apply lty_hok_hole_of_wf; [apply _|]. by apply lty_wf_plug. }
    { exact Hfold. }
    { intros ζl. subst lt lt'. cbn [lty_rfn prfn_rsv]. rewrite !Forall_lookup. intros Hr0 i r' Hi.
      rewrite list_lookup_imap in Hi. apply fmap_Some in Hi as (y' & Hy' & ->).
      rewrite /ys' lookup_zip_with in Hy'. apply bind_Some in Hy' as (y & Hy & Hy').
      apply bind_Some in Hy' as (z & Hz & [= <-]).
      have Hr := Hr0 i (lty_rfn (pctx_plug Ke (SumAnyLty EL (hlist_set lts j (pctx_plug Kc (UniqBlocked ty κ)))))
        y ζm (fcode i ++ pctx_vpath K)).
      rewrite list_lookup_imap Hy in Hr. specialize (Hr eq_refl).
      apply (prfn_rsv_unblock_sumany EL Ke lts j Kc ty κ); [done|done|done|by apply (Hcons i)|done]. }
    { rewrite !lty_rfn_pmeta //. rewrite /ys' /= length_zip_with Hl Nat.min_id //. }
    { apply lty_rok_rfn. }
    { apply lty_rfn_lshape. }
    { rewrite /Dn. lia. }
    { by rewrite /hole_ok (pctx_kind_uniq K κu 0 x₀ Hu). }
    { rewrite /hole_rxok (proj2 (pctx_uend_xseen K κu Hu)). by intros []. }
    { iApply proph_obs_true=> π. rewrite !lty_rfn_sem_sshape //. rewrite /ys' length_zip_with Hl Nat.min_id //. }
    { iLeft. iPureIntro. subst lt lt'. cbn [lty_pat]. rewrite !pat_blk_lfts_struct !pat_okeys_struct /= !app_nil_r !lty_pat_plug.
      split; [apply pat_blk_lfts_plug_mono; by apply (pat_blk_lfts_sumany_unblock EL lts j Kc ty κ)|].
      rewrite (pat_okeys_plug Ke (lty_pat (SumAnyLty EL lts))) //
        (pat_okeys_plug Ke (lty_pat (SumAnyLty EL (hlist_set lts j (pctx_plug Kc (UniqBlocked ty κ)))))) //.
      intros α. rewrite !elem_of_app. intros [?|Hα]; [by left|right].
      by apply (pat_okeys_sumany_unblock EL lts j Kc ty κ). }
    { iApply (persistent_time_receipt_mono with "⧖D"). rewrite /Dn. lia. }
    { by rewrite Hcm. }
    iMod (fupd_mask_mono with "(Back2 H1 H2)") as "GP"; [solve_ndisj|].
    iModIntro. iExists dT, ((pctx_set K x₀ ys', ζm) -:: xl').
    iSplitR; [done|].
    iMod "ToT'". iModIntro. iNext. iMod "ToT'". iModIntro.
    iApply (step_fupdN_wand with "ToT'"). iIntros ">(GT & T' & #Obs')".
    iMod (fupd_mask_mono with "(BackT GT GP)") as "$"; [solve_ndisj|].
    iModIntro. iSplitR "Obs'".
    { iFrame "T'". iExists _. iSplit; [done|].
      iApply (vplace_own_close K _ _ _ Dn with "[] [⧗r]"); [done|..].
      { iApply (persistent_time_receipt_mono with "⧖D"). rewrite /Dn. lia. }
      { iApply (cumulative_time_receipt_mono with "⧗r"). lia. }
      rewrite pctx_get_set // pctx_vrfn_set //. }
    iCombine "Obs1 Obs'" as "Obs". iApply (proph_obs_impl with "Obs")=> π [Ho Hf] /=.
    split; [done|]. split; [|done]. exists zs. split; [done|]. split; [done|].
    intros i y a Hy Ha.
    destruct (zs !! i) as [z|] eqn:Hz; last first.
    { exfalso. apply lookup_ge_None in Hz. apply lookup_lt_Some in Hy. lia. }
    have Hcz := Hcons i y z Hy Hz. rewrite Ha in Hcz.
    destruct z as [z'|]; [|by destruct (proj2 Hcz)].
    exists z'. split; [done|]. have := Ho i y (Some z') Hy Hz. rewrite Ha /=. by intros [= ->].
  Qed.
End slice_enum_unblock.
