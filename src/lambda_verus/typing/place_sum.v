(** * Sum places

  A leaf [OfTy (enum_ty EL tyl)] of a place rooted at an owned location ([p ◁ₗown{n} lt]) holds a
  sum. Reading its discriminant ([type_case_vplace_deep], place_deep.v) branches on the
  variant [i] of its value and, in branch [i], unfolds the leaf into a _sum place_ at
  variant [i], [SumLty EL tyl i (OfTy (tyl +!! i))] (whose payload is the leaf of the
  variant; the specification of the branch knows the variant). The payload is reached
  by the context step [PSum EL tyl i w K] (at [enum_offset EL 𝔄l i], [lpath.v]), so that the general rules
  for unfolding, reborrowing, shared borrows, reading, writing and unblocking leaves,
  and for dropping a place while its leaves are blocked, apply to the payload and its
  subplaces. A sum place is folded back unconditionally ([tctx_fold_oplace_sum]). A leaf
  of an owned place is assigned a whole new variant by a typed [Store] of a variant value
  ([type_mk_variant_val_instr], [type_write_place_instr]). For places rooted at a value (e.g. at a unique borrow), below any number of unique borrows,
  see the rules of [place_deep.v]. *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export type ltype lpath place_own sum.
From lrust.typing Require Import type_context programs lft_contexts uniq_util uniq_bor own shr_bor bytes_layout value_ctx unit uninit freeable_util pctx_tree.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅: syn_type.

Section place_sum.
  Context `{!typeG Σ}.

  Lemma lty_rfn_sum_in {EL 𝔄l} (tyl: typel 𝔄l) i (lt: lty (𝔄l !!ₗ i)) a ζm q :
    lty_rfn (SumLty EL tyl i lt) (pinj i a) ζm q = prfn_sum i (lty_rfn lt a ζm (false :: q)).
  Proof. by rewrite lty_rfn_sum /= psum_proj_pinj. Qed.

  (** The global part of the frozen bytes of an enum at variant [i]: those of its payload, at
      its offset, between the plain bytes [b1], [b2] of the rest. *)
  Lemma bytes_frz_g_sum_split {EL 𝔄l} (ty: type (enumₛ EL 𝔄l)) i (tyi: type (𝔄l !!ₗ i)) y l fbs :
    bytes_frz_g ty l (pinj i y) fbs ⊢
    ∃ b1 b2 fp, ⌜fbs = (inr <$> b1) ++ fp ++ (inr <$> b2) ∧ enum_rest_ok EL 𝔄l i b1 b2 ∧
      thin_ptr_aligned l (syn_align (enumₛ EL 𝔄l))⌝ ∗ bytes_frz_g tyi (l +ₗ enum_offset EL 𝔄l i) y fp.
  Proof.
    iIntros "[%Hal (%R & %fv & (%Hfb & %HR & %Hfv) & C)]".
    rewrite ty_align_eq in Hal. have Hal' := thin_ptr_aligned_enum_payload EL 𝔄l i l Hal.
    have Hfb' := Hfb. rewrite ty_fbytes_syn syn_fbytes_enum in Hfb'.
    destruct Hfb' as (b1 & fp & b2 & -> & Hr & Hp).
    have [fv' [Hfv' Hc]] : ∃ fv', tyi.(ty_fval) y = Some fv' ∧
        ∀ l, gcells l (ty_mty ty) fv ⊣⊢ gcells (l +ₗ enum_offset EL 𝔄l i) (ty_mty tyi) fv'.
    { move: Hfv. rewrite -!ty_fval_eq -!ty_mty_eq syn_fval_pinj.
      destruct (syn_fval y) as [fv'|]; [|done]. intros [= <-]. exists fv'. split; [done|].
      intros l0. destruct (enum_vars_lookup EL 𝔄l i) as [tg Hv].
      rewrite syn_mty_enum gcells_enum Nat2Z.id Hv. done. }
    iEval (rewrite Hc) in "C".
    iExists b1, b2, fp. iSplit; [done|]. iSplit; [by rewrite ty_align_eq|].
    iExists R, fv'. iFrame "C". iPureIntro. split_and!; [|done|done]. by rewrite ty_fbytes_syn.
  Qed.

  (** The frozen bytes of an enum at variant [i] at a backend [bk]: its rest and its payload. *)
  Lemma bkfrz_sum {EL 𝔄l} bk (ty: type (enumₛ EL 𝔄l)) i (tyi: type (𝔄l !!ₗ i)) y l fbs :
    bkfrz bk ty l (pinj i y) fbs ⊣⊢
      ∃ b1 b2 fp, ⌜fbs = (inr <$> b1) ++ fp ++ (inr <$> b2)⌝ ∗
        enum_rest_atb bk EL 𝔄l i l b1 b2 ∗ bkfrz bk tyi (l +ₗ enum_offset EL 𝔄l i) y fp.
  Proof.
    setoid_rewrite bkfrz_g. setoid_rewrite enum_rest_atb_eq. iSplit.
    - iIntros "[B G]".
      iDestruct (bytes_frz_g_sum_split _ i tyi with "G") as (b1 b2 fp (-> & Hr & Hal)) "G".
      iDestruct (bytes_frz_g_length with "G") as %Hfp.
      iDestruct (enum_wit_bkfbytes EL 𝔄l with "B") as "[B #W]".
      { rewrite !length_app !length_fmap Hfp. destruct Hr as (_ & ? & _). lia. }
      have Hb1 : length b1 = enum_offset EL 𝔄l i by destruct Hr as (? & _).
      rewrite !bkfbytes_app !length_fmap Hb1 Hfp shift_thin_ptr_assoc_nat.
      iDestruct "B" as "(B1 & Bp & B2)". iExists b1, b2, fp. iSplit; [done|].
      rewrite !bkmt_b. by iFrame "∗ #".
    - iIntros "(%b1 & %b2 & %fp & -> & (B1 & B2 & %Hr & %Hal & _) & Bp & G)".
      iDestruct (bytes_frz_g_length with "G") as %Hfp.
      have Hb1 : length b1 = enum_offset EL 𝔄l i by destruct Hr as (? & _).
      rewrite !bkfbytes_app !length_fmap Hb1 Hfp shift_thin_ptr_assoc_nat !bkmt_b. iFrame "B1 Bp B2".
      by iApply (bytes_frz_g_sum _ i tyi with "G").
  Qed.

  (** A sum place at variant [i] of a leaf, at a backend [bk]: the leaf has the bytes of the sum
      tree. *)
  Lemma sum_ofty_bown_rfn {iv: bool} bk m {EL 𝔄l} (tyl: typel 𝔄l) i (y: ~~ (enumₛ EL 𝔄l)) ζm q tπ d g tid l :
    ltype_obownb bk false false false iv (SumLty EL tyl i (OfTy (tyl +!! i))) m
      (lty_pat (SumLty EL tyl i (OfTy (tyl +!! i))))
      (lty_rfn (SumLty EL tyl i (OfTy (tyl +!! i))) y ζm q) tπ d g tid l ⊢
    ∃ fbs, ⌜∀ π, bt_bytes (tπ π) = fbs⌝ ∗ ⌜∃ y', y = pinj i y'⌝ ∗
      ltype_obownb bk false false false iv (OfTy (enum_ty EL tyl)) m (lty_pat (OfTy (enum_ty EL tyl)))
        (inl (PlaceIn y)) (λ _, bt_leaf fbs) d g tid l.
  Proof.
    rewrite lty_rfn_sum. case_match eqn:Ha; last first.
    { rewrite /= /sum_bnodeb /prfn_dummy. by iIntros "[]". }
    apply psum_proj_Some in Ha. simpl in Ha. subst y.
    rewrite /= /sum_bnodeb /prfn_sum psum_proj_pinj.
    iIntros "(%b1 & %b2 & %tπ' & %Htπ & Rest & %bπ & %Ht' & %x & %fp & -> & %Hb & B & Gho)".
    iExists ((inr <$> b1) ++ fp ++ (inr <$> b2)). iSplit; [|iSplit; [by iExists _|]].
    { iPureIntro. intros π. by rewrite Htπ /bt_mid /= Ht' Hb. }
    iExists (λ _, (inr <$> b1) ++ fp ++ (inr <$> b2)). iSplit; [done|].
    iExists (pinj i _), _. iSplit; [done|]. iSplit; [done|].
    rewrite /ofty_owned_atb (bkfrz_sum _ _ i (tyl +!! i)) enum_gho_own_pinj.
    iFrame "Gho". iExists b1, b2, fp. by iFrame.
  Qed.

  (** The converse at byte trees: the leaf of a sum at its frozen bytes at [bk] is the sum place
      at the variant of its value, at a tree with the same bytes. *)
  Lemma ofty_sum_bown {iv: bool} bk m {EL 𝔄l} (tyl: typel 𝔄l) i a ζm q fbs d g tid l :
    bkfrz bk (enum_ty EL tyl) l (pinj i a) fbs ∗ ▷^m ty_gho_own (enum_ty EL tyl) (pinj i a) d g tid ⊢
    ∃ tπ, ⌜∀ π, bt_bytes (tπ π) = fbs⌝ ∗
      ⌜∀ π, bt_marks (tπ π) = replicate (length (bt_bytes (tπ π))) None⌝ ∗
      ltype_obownb bk false false false iv (SumLty EL tyl i (OfTy (tyl +!! i))) m
        (lty_pat (SumLty EL tyl i (OfTy (tyl +!! i))))
        (lty_rfn (SumLty EL tyl i (OfTy (tyl +!! i))) (pinj i a) ζm q) tπ d g tid l.
  Proof.
    rewrite lty_rfn_sum psum_proj_pinj.
    rewrite /= /sum_bnodeb /prfn_sum psum_proj_pinj.
    rewrite (bkfrz_sum _ _ i (tyl +!! i)) enum_gho_own_pinj.
    iIntros "[(%b1 & %b2 & %fp & -> & Rest & B) Gho]".
    iExists (λ _, bt_mid (inr <$> b1) (bt_leaf fp) (inr <$> b2)). iSplit; [done|].
    iSplit; [iPureIntro; intros π; by rewrite bt_marks_mid bt_marks_leaf /= !length_app -!replicate_add|].
    iExists b1, b2, (λ _, bt_leaf fp). iSplit; [done|]. iFrame "Rest".
    iExists (λ _, fp). iSplit; [done|]. iExists a, fp. iFrame. by iPureIntro.
  Qed.

  (** The masks of a sum place at a variant whose payload is a leaf at a value. *)
  Lemma prfn_bmask_sum_ofty {EL 𝔄l} (tyl: typel 𝔄l) i a ζm q n π :
    prfn_bmask (lty_rfn (SumLty EL tyl i (OfTy (tyl +!! i))) (pinj i a) ζm q) n π = replicate n None.
  Proof.
    rewrite lty_rfn_sum psum_proj_pinj /prfn_sum. cbn [prfn_bmask].
    by rewrite psum_at_offset_pinj /bmask_at prfn_bmask_inl list_inserts_replicate_none.
  Qed.

  (** Reading the discriminant of an enum from its bytes at a backend [bk], through the guard of
      the storages ([bkfbytes_guard]; no later, no credit). *)
  Lemma wp_get_discr_bkfbytes E EL 𝔄l bk l fbs t Φ :
    ↑naN ⊆ E → thin_ptr_aligned l (syn_align (enumₛ EL 𝔄l)) →
    decode_discr (enum_discr EL 𝔄l) (fb_erase <$> fbs) = Some t →
    bk_wf bk -∗ bkfbytes bk l fbs -∗ (bkfbytes bk l fbs -∗ Φ (MLitV (VInt t))) -∗
    WP GetDiscr (syn_mty (enumₛ EL 𝔄l)) (MLit (VPtr l)) @ E {{ Φ }}.
  Proof.
    iIntros (HE Hal Hd) "#W H HΦ". have Hwf := syn_mty_wf (enumₛ EL 𝔄l). rewrite syn_mty_enum in Hwf |- *.
    rewrite syn_align_enum in Hal.
    iAssert (bkfbytes bk l fbs &&{↑naN}&&> gfbytes l fbs)%I as "#Gd".
    { iApply bkfbytes_guard; [|done]. trans (↑NllftG : coPset); [rewrite /bkN; solve_ndisj|done]. }
    iApply (wp_get_discr_gen _ _ _ _ _ _ (bytes_reader (fb_erase <$> fbs))
      (λ offset it, thin_ptr_aligned (l +ₗ offset) (mty_align (MInt it)) ∧ (0 < int_size it)%nat)
      (λ _, bkfbytes bk l fbs) _ (discr_depth _) with "[] H [HΦ]");
      [done|exact Hd|done| | |by iIntros (k)].
    { intros offset it Hr. split; [by apply (discr_aligned_enum _ _ _ _ _ Hwf Hal)|].
      by eapply discr_reads_pos_enum. }
    iIntros "!>" (offset it z k [Hoffset Hpos] Hz) "H". iMod lc_zero as "£0".
    iApply (wp_load_na_inb_guarded _ _ _ _ (VInt z) (bkfbytes bk l fbs) (gfbytes l fbs)
      (λ bs, decode_value (MInt it) bs = Some (VInt z)) 0 with "[$H $£0 $Gd]");
      [done|intros ??; exact Hoffset|done| |solve_check_value_triv| |].
    { intros bs Hbs ->. apply decode_value_length in Hbs. simpl in Hbs. lia. }
    { iIntros "!> HP". iDestruct (gfbytes_read_wit with "HP") as "[HP #Hw]"; [done|done|].
      iDestruct (gfbytes_read_acc with "HP") as (bs) "(%Hbs & Hbs & Cl)"; [done|].
      iExists bs. iFrame "Hbs Hw". iSplit; [done|]. iIntros "Hbs". by iApply "Cl". }
    iIntros "!> H". iSplit; [done|]. iFrame.
  Qed.

  (** Reading the discriminant of an enum from its frozen bytes at a backend [bk]. *)
  Lemma wp_get_discr_frz {EL 𝔄l} E bk (ty: type (enumₛ EL 𝔄l)) (i: fin (length 𝔄l)) y l fbs Φ :
    ↑naN ⊆ E →
    bk_wf bk -∗ bkfrz bk ty l (pinj i y) fbs -∗
    (bkfrz bk ty l (pinj i y) fbs -∗ Φ (MLitV (VInt (Z.of_nat (fin_to_nat i))))) -∗
    WP GetDiscr (syn_mty (enumₛ EL 𝔄l)) (MLit (VPtr l)) @ E {{ Φ }}.
  Proof.
    iIntros (HE) "#W B HΦ". rewrite bkfrz_g. iDestruct "B" as "[Hfbs G]".
    iDestruct "G" as "(%Hal0 & %R & %fv & %H & C)".
    have Hal : thin_ptr_aligned l (syn_align (enumₛ EL 𝔄l)) by rewrite -(ty_align_eq ty).
    destruct H as (Hfb & HR & Hfv).
    iApply (wp_get_discr_bkfbytes with "W Hfbs"); [done|done|by eapply ty_fbytes_discr|].
    iIntros "Hfbs". iApply "HΦ". iFrame "Hfbs". iSplit; [done|]. iExists R, fv. iFrame. by iPureIntro.
  Qed.
End place_sum.

Section typing.
  Context `{!typeG Σ}.

  (** * Places rooted at a unique borrow *)

  (** ** Folding a sum place *)

  (** ** Reading the discriminant *)

  Lemma big_sepN_lookup n (Φ: fin n → iProp Σ) i : ([∗ nat] j < n, Φ j) -∗ Φ i.
  Proof.
    iIntros "All". iInduction n as [|n] "IH"; [by inv_fin i|]=>/=.
    iDestruct "All" as "[Φ All]". inv_fin i; [done|]=> i. by iApply ("IH" $! (λ j, Φ (FS j))).
  Qed.

  (** * Places rooted at an owned location *)

  Lemma tctx_fold_oplace_sum {EL 𝔄l 𝔄} E L p n (K: pctx (enumₛ EL 𝔄l) 𝔄) `{!PctxOwnedPath K} (tyl: typel 𝔄l) i :
    tctx_incl E L +[p ◁ₗown{n} pctx_plug K (SumLty EL tyl i (OfTy (tyl +!! i)))]
      +[p ◁ₗown{n} pctx_plug K (OfTy (enum_ty EL tyl))] (λ post '-[x], post -[x]).
  Proof.
    apply (tctx_oplace_change_bhole _ _ _ _ K);
      [intros; by apply pctx_hnsl_nslice|apply lty_wf_to_all=> s; apply lty_wfg_fold_ofty; [by intros []|done]|
       by rewrite lty_fold_sum_ofty|done|done|hole_xok_solve|].
    iIntros (bk iv y ζm q tπ d g tid l Hv) "_ H !>".
    iEval (rewrite ltype_obownb_unfat //) in "H".
    iDestruct (sum_ofty_bown_rfn with "H") as (fbs Hb [y0 ->]) "H". iExists _, (λ _, bt_leaf fbs).
    rewrite ltype_obownb_unfat //. iFrame "H". iPureIntro. split; [done|]. apply hole_keep_bytes; [intros π; by rewrite Hb| |apply hole_rpin_leaf].
    intros n' π. rewrite prfn_bmask_inl lty_rfn_sum psum_proj_pinj /prfn_sum. cbn [prfn_bmask].
    by rewrite psum_at_offset_pinj /bmask_at prfn_bmask_inl list_inserts_replicate_none.
  Qed.

  (* Assigning a variant: on bytes, a variant is a MiniRust value
     ([type_mk_variant_val_instr]) that is written to the leaf with a typed [Store]
     ([type_write_place_instr]); there is no separate rule. *)
End typing.
