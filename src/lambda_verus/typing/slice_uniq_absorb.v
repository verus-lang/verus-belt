(** * Unique borrows inside the elements of a uniform slice place: the absorb of a reborrow

When the whole referent of the unique borrow at a position [Kf] of one element is reborrowed (the
element is [pctx_plug Kf (UniqLty (UniqBlocked ty κ) κ')]), the other elements get the phantom of
that reborrow: the body of each of their borrows is rebodied as a compound body of one node at the
pattern [PatUniqBlocked κ], at its current value, with no reserved variable ([uniq_blocked_uniq]
at [PlaceIn], [ofty_uniq_phantom]). The rebodies take one later credit per element, paid by the
packages minted by the [Skip]s of the rule ([max_usize] of them). The same holds in [Owned] mode,
for the slice in a box ([type_vplace_slice_uniq_absorb_own_instr]: the packages also pay the
laters of the bodies). See [design_docs/slice-unfold-d8-design.md], §4.2. *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From guarding Require Import guard tactics.
From guarding.lib Require Import fractional.
From lrust.typing Require Export slice_uniq_col.
From lrust.typing Require Import type_context programs lft_contexts uniq_util own value_ctx bmask_plug pctx_tree
  bytes_comb place_ghost place_slice_uniq place_puniq uniq_bor slice_absorb_place.
Set Default Proof Using "Type".

Section slice_uniq_absorb.
  Context `{!typeG Σ}.

  (** ** The phantom of a leaf in [Uniq] mode *)

  (** A blocked leaf at a fat position from which nothing was lent: the inheritance gives back
      the bytes and the ghost ownership at once. *)
  Lemma uniq_blocked_fat_owned_b_intro {𝔄} m (ty: type 𝔄) α x fbs d g tid l :
    ⧖((m + S d) `max` g) -∗ vbytes_frz ty l x fbs -∗ ▷^m ty.(ty_gho_own) x d g tid -∗
    uniq_blocked_fat_owned_b m ty α (PlaceIn x) (λ _, fbs) tid l.
  Proof.
    iIntros "#⧖ B G". iDestruct (vbytes_frz_pbrel with "B") as %Hpb.
    iDestruct (vbytes_frz_length with "B") as %Hlen. iDestruct (vbytes_frz_vsize with "B") as %Hvs.
    iSplit; [by iApply proph_obs_true|].
    iSplit; [iPureIntro; intros ? _; by apply (proph_dep_const_fun _ fbs)|].
    iSplit; [iPureIntro=> _; by rewrite Hlen Hvs|]. iSplit; [done|].
    iSplit; [iApply place_rfn_mobs_in|].
    iDestruct "B" as "[%Hal (%R & %fv & Pt & %Hb & C)]". destruct Hb as (Hfb & HR & Hfv).
    iIntros "_ !>". iExists fv, fbs. iSplitL "Pt C".
    { iExists x. iSplit; [done|]. iSplit; [done|]. iSplit; [done|]. iExists R, fv. by iFrame. }
    iApply guarded_upd_intro. iIntros "!>". iExists d, g. iFrame "⧖". iExists x. iFrame "G".
    iSplit; [done|]. iSplit; [done|]. iIntros "!>". iApply proph_eqz_refl.
  Qed.

  (** The phantom of the body of a unique borrow (at [κ ⊒ α]) of a leaf at its current value
      [y]: the body becomes a compound body of one node ([ofty_uniq_cpd]), rebodied at the
      blocked node at [y] ([uniq_blocked_uniq] at [PlaceIn]), with no reserved variable. *)
  Lemma ofty_uniq_phantom {𝔄} κ ξi α (ty: type 𝔄) y d g tid l G E :
    Timeless G → lazyE ⊆ E →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[κ]) -∗
    (G &&{↑NllftG}&&> @[ty_lft ty]) -∗ α ⊑ κ -∗ G -∗ £1 -∗
    ofty_uniq κ ξi ty (PlaceIn y) d g tid l ={E}=∗
    uniq_blocked_uniq κ ξi ty α (PlaceIn y) d g tid l ∗ G.
  Proof.
    iIntros (? HE) "#LFT #PROPH #UNIQ #Gκ #Gty #Iακ G £1 H".
    have ?: ↑NllftG ⊆ E. { trans lazyE; [apply lazyE_NllftG|done]. }
    have ?: ↑Nllft ∪ ↑prophN ⊆ E. { trans lazyE; [rewrite /lazyE; solve_ndisj|done]. }
    iMod (ofty_uniq_cpd with "LFT PROPH UNIQ Gκ G H") as "[C G]"; [done|].
    iMod (fractional.frac_split_guard_in_half NllftG G G with "G []")
      as (γh) "[A [B [#Gh #Back]]]"; [done|iApply guards_refl|].
    iAssert (fractional.half γh &&{↑NllftG}&&> @[κ])%I as "#Aκ". { iApply (guards_transitive with "Gh Gκ"). }
    iAssert (fractional.half γh &&{↑NllftG}&&> @[ty_lft ty])%I as "#Bty".
    { iApply (guards_transitive with "Gh Gty"). }
    iMod (cpd_rebody_gen with "LFT PROPH UNIQ Aκ A C")
      as (κp x₀ tπ0) "(%Hcm & _ & #Inclp & _ & Upd & Close)"; [done|].
    iMod (lc_fupd_elim_later with "£1 Upd") as "Upd".
    iMod (guarded_upd_run with "Bty B Upd") as "(B & #⧖ & %tπ1 & _ & N)"; [done|].
    iDestruct "N" as (bπ Htπ x' fbs -> ? Hb) "[Pt Gho]".
    iDestruct (vbytes_frz_pbrel with "Pt") as %Hpb.
    iMod ("Close" $! (leaf_cnode ty) (PatUniqBlocked α) (inl (PlaceIn y)) d g [] 1%Qp True%I
      with "[%] [%] [] [] [Pt Gho]") as "(C & A & _)".
    { intros ζl _. by rewrite prfn_rsv_inl. }
    { done. }
    { by iApply proph_obs_true. }
    { done. }
    { iIntros "_ !>". iExists (λ _, bt_leaf fbs).
      iSplitR; [iApply proph_obs_true=> π; rewrite prfn_den_inl /=; apply Hpb|].
      iSplitR.
      { iPureIntro. split.
        - intros ζl _. intros π π' _. done.
        - intros π. by rewrite prfn_bpins_t_inl. }
      iSplitR; [iNext; iApply pat_ok_uniq_blocked; iApply (llftl_incl_trans with "Iακ Inclp")|].
      iSplitL; [|done].
      iNext. destruct Hcm as (Hm0 & _ & _). rewrite prfn_pmeta_inl /= in Hm0. rewrite -Hm0.
      iApply (cpd_contents_blk_leaf κp ty α (PlaceIn y) (λ _, bt_leaf fbs) d g tid l with "⧖").
      rewrite /leaf_cnode /= /bleaf /=. iExists (λ _, fbs). iSplitR; [done|].
      iApply (uniq_blocked_fat_owned_b_intro 0 with "[] Pt Gho").
      iApply (persistent_time_receipt_mono with "⧖"). lia. }
    iMod (fupd_mask_mono with "(Back A B)") as "$"; [done|].
    by iFrame "C".
  Qed.

  (** The node of a unique borrow at [β] whose whole referent is an unblocked leaf at its current
      value, to the phantom of a reborrow at [α ⊑ β], in [Owned m] mode ([£m] for the laters of the
      body). *)
  Lemma uniq_node_phantom {iv: bool} bk m {𝔄} (ty: type 𝔄) α β l' y ξi tπ d g tid l E G :
    Timeless G → lazyE ⊆ E →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[β]) -∗ α ⊑ β -∗ G -∗ £(m + 1) -∗
    ltype_obownb bk true false false iv (UniqLty (OfTy ty) β) m (lty_pat (UniqLty (OfTy ty) β))
      (inr (l', inl (PlaceIn y), ξi)) tπ d g tid l ={E}=∗
    ltype_obownb bk true false false iv (UniqLty (UniqBlocked ty α) β) m
      (lty_pat (UniqLty (UniqBlocked ty α) β)) (inr (l', inl (PlaceIn y), ξi)) tπ d g tid l ∗ G.
  Proof.
    iIntros (? HE) "#LFT #PROPH #UNIQ #Gβ #Iαβ G £ H".
    cbn [ltype_obownb lty_pat lty_fold]. rewrite /uniq_bnodeb /uown_t /=.
    iDestruct "H" as (tπ') "(Pt & Vv & Vp & ⧗ & TIME & T & In)".
    iDestruct (lc_split m 1 with "£") as "[£m £]".
    iMod (lc_fupd_elim_laterN with "£m In") as "(#Ity & %d' & %g' & Hle & [L Hc])".
    iAssert (G &&{↑NllftG}&&> @[ty_lft ty])%I as "#Gty". { iApply (guards_transitive with "Gβ Ity"). }
    iMod (ofty_uniq_phantom with "LFT PROPH UNIQ Gβ Gty Iαβ G £ L") as "[L $]"; [solve_ndisj..|].
    iModIntro. iExists tπ'. iFrame "Pt Vv Vp ⧗ TIME T". iNext. iFrame "Ity". iExists d', g'. iFrame.
  Qed.

  (** The same at a position of an element (struct fields), with an update. *)
  Lemma obown_plug_fields_upd {iv: bool} {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) bk m (X X': lty 𝔅) p p' r r' x ζm q
      tπ d g tid l E (P Z: iProp Σ) :
    pctx_fields Ke →
    (∀ (iv: bool) tπ l, P -∗ ltype_obownb bk true false false iv X m p r tπ d g tid l ={E}=∗
      ltype_obownb bk true false false iv X' m p' r' tπ d g tid l ∗ Z) -∗
    P -∗ ltype_obownb bk true false false iv (pctx_plug Ke X) m (pctx_pat Ke p) (pctx_rfn Ke x ζm q r)
      tπ d g tid l ={E}=∗
    ltype_obownb bk true false false iv (pctx_plug Ke X') m (pctx_pat Ke p') (pctx_rfn Ke x ζm q r')
      tπ d g tid l ∗ Z.
  Proof.
    intros HK. induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la| | | | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH]
      in iv, X, X', p, p', r, r', x, q, tπ, l, HK |- *; simpl in HK; try done.
    { iIntros "HX P H". iApply ("HX" with "P H"). }
    apply andb_True in HK as [Hu HK]. destruct u; [done|].
    cbn [pctx_plug pctx_pat pctx_rfn]. rewrite !(ltype_obown_gstruct_field bk).
    iIntros "HX P (%tπsb & %tπk & %tπsa & %bs & %Ht & B & K & A & Pd)".
    iMod (IH with "HX P K") as "[K $]"; [done|].
    iModIntro. iExists tπsb, tπk, tπsa, bs. iSplit; [iPureIntro; exact Ht|]. by iFrame.
  Qed.

  (** Updates threading [G] through the elements of a list, with one [C] each. *)
  Lemma big_sepL2_upd_thread {A B D} E (G C: iProp Σ) (Φ Ψ: nat → A → B → iProp Σ) (l0: list D)
      (l1: list A) (l2: list B) :
    length l0 = length l1 →
    □ (∀ k a b, ⌜l1 !! k = Some a⌝ → ⌜l2 !! k = Some b⌝ → C -∗ Φ k a b -∗ G ={E}=∗ Ψ k a b ∗ G) -∗
    ([∗ list] _ ∈ l0, C) -∗ ([∗ list] k ↦ a; b ∈ l1; l2, Φ k a b) -∗ G ={E}=∗
    ([∗ list] k ↦ a; b ∈ l1; l2, Ψ k a b) ∗ G.
  Proof.
    iInduction l1 as [|a l1 IH] forall (l0 l2 Φ Ψ); iIntros (Hl) "#W Cs B G".
    { iDestruct (big_sepL2_nil_inv_l with "B") as %->. by iFrame. }
    destruct l0 as [|c l0]; [done|]. iDestruct "Cs" as "[C Cs]".
    iDestruct (big_sepL2_cons_inv_l with "B") as (b l2' ->) "[H B]".
    iMod ("W" $! 0 a b with "[//] [//] C H G") as "[H G]".
    iMod ("IH" $! l0 l2' (λ k, Φ (S k)) (λ k, Ψ (S k)) with "[%] [] Cs B G") as "[B $]".
    { simpl in Hl. lia. }
    { iIntros "!>" (k a' b' H1 H2). by iApply ("W" $! (S k)). }
    iModIntro. by iFrame.
  Qed.

  (** ** The refinement of the absorb *)

  Lemma lty_rfn_uabsorb {𝔄 𝔅} (Kf: pctx (uniq_borₛ 𝔅) 𝔄) (ty: type 𝔅) α β px xs ζm q :
    syn_pindep 𝔅 = true →
    (∀ p, col_path (pctx_path (pctx_app Kf (PUniq β PHole)) []) q (Some (px_len px 0)) p →
      blk_lookup_opt ζm p = None) →
    lty_rfn (SliceLty (pctx_plug Kf (UniqLty (UniqBlocked ty α) β))) xs ζm q =
    lty_rfn (SliceAtLty (pctx_plug Kf (UniqLty (OfTy ty) β)) px (pctx_plug Kf (UniqLty (UniqBlocked ty α) β)))
      xs ζm q.
  Proof.
    intros Hi Hn. have := lty_rfn_absorb (pctx_app Kf (PUniq β PHole)) ty α px xs ζm q Hi Hn.
    by rewrite !pctx_plug_app.
  Qed.

  (** ** The node: the focused slice place to the uniform one *)

  Lemma slice_uniq_absorb_bconv {iv: bool} {o 𝔄 𝔅} (Kf: pctx (uniq_borₛ 𝔅) 𝔄) (ty: type 𝔅) α β px b m
      ζm ys q tπ d g tid l E G :
    let lt := pctx_plug Kf (UniqLty (OfTy ty) β) in
    let lt' := pctx_plug Kf (UniqLty (UniqBlocked ty α) β) in
    pctx_fields Kf → syn_pindep 𝔅 = true → lty_colok b lt' = true →
    (∀ p, col_path (pctx_path (pctx_app Kf (PUniq β PHole)) []) q (Some (px_len px 0)) p →
      blk_lookup_opt ζm p = None) →
    Timeless G → lazyE ⊆ E →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[β]) -∗ α ⊑ β -∗
    ([∗ list] _ ∈ ys, £(m + 1)) -∗ G -∗
    ltype_obownb [] o false false iv (SliceAtLty lt px lt') m (lty_pat (SliceAtLty lt px lt'))
      (lty_rfn (SliceAtLty lt px lt') ys ζm q) tπ d g tid l ={E}=∗
    ltype_obownb [] o false false iv (SliceLty lt') m (lty_pat (SliceLty lt'))
      (lty_rfn (SliceLty lt') ys ζm q) tπ d g tid l ∗ G.
  Proof.
    intros lt lt' HK Hi Hc Hn ? HE. rewrite (lty_rfn_uabsorb Kf ty α β px ys ζm q Hi Hn).
    subst lt lt'. cbn [ltype_obownb lty_pat lty_rfn].
    rewrite /slice_bnode /sliceat_bnode /elems_bnode /pat_nth.
    iIntros "#LFT #PROPH #UNIQ #Gβ #Iαβ £s G (_ & %tπs & %Ht & B)".
    iMod (big_sepL2_upd_thread with "[] £s B G") as "[B $]"; [by rewrite length_imap| |].
    2:{ iModIntro. iExists tπs. by iFrame. }
    iIntros "!>" (j e tπ' He _) "£ H G".
    rewrite list_lookup_imap in He. apply fmap_Some in He as (y & Hy & ->).
    destruct (decide (j = px_len px 0)) as [->|Hj].
    { iModIntro. iFrame "G". destruct o; [done|by rewrite (ltype_obownb_colok_o [] false false b)]. }
    rewrite !lty_rfn_plug !lty_pat_plug /=.
    iApply (obown_plug_fields_upd Kf [] m _ _ _ _ _ _ y ζm _ _ d g tid _ E (£(m + 1) ∗ G)%I G
      with "[] [£ G] H"); [done| |by iFrame].
    iIntros (iv' tπ'' l'') "[£ G] H".
    by iApply (uniq_node_phantom [] m with "LFT PROPH UNIQ Gβ Iαβ G £ H").
  Qed.

  (** ** The absorb at the whole referent of a unique borrow *)

  Lemma vplace_conv_slice_uniq_absorb {𝔄 𝔅 𝔇} `{!Sized 𝔄} (K: pctx (sliceₛ 𝔄) 𝔅) κ
      (Kf: pctx (uniq_borₛ 𝔇) 𝔄) (ty: type 𝔇) α β px c' :
    let lt := pctx_plug Kf (UniqLty (OfTy ty) β) in
    let lt' := pctx_plug Kf (UniqLty (UniqBlocked ty α) β) in
    let rc := pctx_path (pctx_app Kf (PUniq β PHole)) [] in
    pctx_uend K = Some κ → pctx_fields Kf → syn_pindep 𝔇 = true → lty_colok false lt' = true →
    max_usize ≤ c' →
    vplace_conv_genmWIPX K (SliceAtLty lt px lt') (SliceLty lt')
      (λ _: unit, λ _ ζm, ζm) (λ _ _ _, True) (λ _ _ _ _, True)
      (λ _: plist (~~) [], True)
      (λ _ ζm _, ∀ p, col_path rc (pctx_vpath K) (Some (px_len px 0)) p → blk_lookup_opt ζm p = None)
      True β (α ⊑ β) c'.
  Proof.
    intros lt lt' rc Hu HK Hi Hc Hc'.
    split; [first [apply hole_xokm_unseen|intros ?; apply hole_xokm_unseen|apply hole_xok_unseen]; exact (proj2 (pctx_uend_xseen K κ Hu))|].
    iIntros (Huk xl x ζm dh gh D tid lh tπh bkh G E _ Hn ? HE ? Hdh ? Hvl Hpmv)
      "#LFT #PROPH #UNIQ _ #Iαβ #TIME _ #Gk G #⧖D £ ⧗ ⧗x H".
    have Huok := lty_hok_uend K κ _ Hu Huk.
    set ys := pctx_get K x. set q := pctx_vpath K.
    set X := SliceAtLty lt px lt'. set X' := SliceLty lt'.
    have Hf : lty_fold X' = lty_fold X.
    { rewrite /X /X' /lt /lt'. cbn [lty_fold]. f_equal. by apply lty_fold_plug_eq'. }
    have Hr : lty_rfn X' ys ζm q = lty_rfn X ys ζm q by apply lty_rfn_uabsorb.
    cbv beta. rewrite Hr.
    rewrite (pctx_kind_uniq K κ) // (pctx_uend_hinv K κ false Hu). cbn [hole_bown hole_ok].
    rewrite !ltype_own_gcp_uniq.
    have Hc1 : lty_is_cpd X by done. have Hn1 : lty_fatb X = false by done.
    rewrite ltype_own_cp_uniq_cpd //. iDestruct "H" as "[[_ C] _]".
    iAssert (G &&{↑NllftG}&&> @[κ ⊓ ty_lft (lty_fold X)])%I as "#Gk'".
    { iApply (guards_transitive with "Gk").
      iApply llftl_incl_glb; (iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|]);
        [by iApply pctx_ulft_uend|by iApply pctx_ulft_uend_fold]. }
    have ?: ↑NllftG ⊆ E. { trans lazyE; [apply lazyE_NllftG|set_solver]. }
    have ?: ↑Nllft ∪ ↑prophN ⊆ E. { trans lazyE; [rewrite /lazyE; solve_ndisj|set_solver]. }
    have ?: lazyE ⊆ E by set_solver.
    have ?: ↑timeN ⊆ E by set_solver.
    iMod (fractional.frac_split_guard_in_half NllftG G G with "G []")
      as (γh) "[H1 [H2 [#Gh #Back]]]"; [done|iApply guards_refl|].
    iAssert (fractional.half γh &&{↑NllftG}&&> @[κ])%I as "#Hκ".
    { iApply (guards_transitive with "Gh"). iApply (guards_transitive with "Gk'").
      iApply llftl_intersect_incl_l. }
    iAssert (fractional.half γh &&{↑NllftG}&&> @[ty_lft (lty_fold X)])%I as "#Hty".
    { iApply (guards_transitive with "Gh"). iApply (guards_transitive with "Gk'").
      iApply llftl_intersect_incl_r. }
    iAssert (fractional.half γh &&{↑NllftG}&&> @[β])%I as "#Hβ".
    { iApply (guards_transitive with "Gh"). iApply (guards_transitive with "Gk").
      iApply llftl_intersect_incl_r. }
    iMod (cpd_rebody_gen κ (pctx_hξi K x) (lty_fold X) (lty_pat X) (ltype_obown true false false false X 0)
      (lty_rfn X ys ζm q) dh gh tid lh E (fractional.half γh) with "LFT PROPH UNIQ Hκ H1 C")
      as (κp x₀p bπ) "(%Hcm & #Mo & #Inclp & #Ok & Upd & Close)"; [done|].
    iDestruct (lc_split with "£") as "[£D £1]".
    iMod (lc_fupd_elim_later with "£1 Upd") as "Upd".
    iMod (guarded_upd_run with "Hty H2 Upd") as "(H2 & #⧖' & %tπ0 & _ & N)"; [set_solver|].
    have Hlen : length ys ≤ c'.
    { have := max_usize_slice_len ys (Hpmv (or_introl (mk_is_Some _ _ Hu))). lia. }
    iDestruct (pkg_split_list ys c' (2 + D) Hlen with "⧗x") as "Ps".
    iAssert (|={E}=> [∗ list] _ ∈ ys, £(0 + 1))%I with "[Ps]" as ">£s".
    { iApply big_sepL_fupd. iApply (big_sepL_impl with "Ps"). iIntros "!>" (j y _) "P".
      iMod (pkg_credits with "TIME P ⧖D") as "[£ _]"; [done|]. iModIntro.
      iApply (lc_weaken with "£"). rewrite /advance_credits. nia. }
    iMod (slice_uniq_absorb_bconv (o:=true) Kf ty α β px false 0 ζm ys q tπ0 dh gh tid lh E
      (fractional.half γh) with "LFT PROPH UNIQ Hβ Iαβ £s H2 N") as "[N H2]"; [done..|].
    iModIntro. iSplit; [done|]. iExists (), [], 1%Qp, tπh. iSplit; [done|].
    iSplitR; [by iApply proph_obs_true|].
    iSplit; [iPureIntro; intros ζl; by rewrite app_nil_r|]. iSplit; [done|].
    iSplitR; [done|]. iIntros "_".
    iMod ("Close" $! (ltype_obown true false false false X' 0) (lty_pat X') (lty_rfn X ys ζm q) dh gh []
      1%Qp (fractional.half γh) with "[%] [%] [] [] [N H2]") as "(C' & H1 & H2)".
    { intros ζl. by rewrite app_nil_r. }
    { done. }
    { by iApply proph_obs_true. }
    { done. }
    { iIntros "_".
      iAssert (prfn_mobs (lty_rfn X ys ζm q)) as "#Mo'"; [done|].
      rewrite -Hr.
      iMod (ltype_bown_obs_keep X' URoot false with "[] N") as "(#Ob & %Hbd & N)";
        [done|by apply lty_uok_bok|apply lty_rok_rfn|by rewrite Hr|].
      iAssert (▷ pat_ok κp (lty_pat X'))%I as "#Ok'".
      { iNext. iApply (pat_ok_sub with "Ok"). apply pat_blk_absorb. }
      iModIntro. iExists tπ0. iSplitR; [iExact "Ob"|]. iSplit; [done|]. iSplitR; [iExact "Ok'"|].
      iFrame "H2". iNext. iEval (rewrite -Hf).
      iApply (cpd_contents_eager with "LFT PROPH UNIQ Ok' ⧖' Ob N"); [done|].
      right. split_and!; [exact Huok|done|]. rewrite Hf Hr. exact Hcm. }
    iMod (fupd_mask_mono with "(Back H1 H2)") as "G"; [done|].
    iModIntro. iFrame "G". iSplitL; [|by iApply proph_obs_true].
    rewrite ltype_own_cp_uniq_cpd //. iEval (rewrite -Hf) in "C'". iFrame "C'".
    iSplit; [iPureIntro; by apply lty_feq_ufeq, (lty_uok_feq _ URoot)|]. iApply utok_slice_nil.
  Qed.

  Lemma lty_num_receipts_uabsorb {𝔄 𝔇} (Kf: pctx (uniq_borₛ 𝔇) 𝔄) (ty: type 𝔇) α β px e mm :
    pctx_fields Kf →
    lty_num_receipts (SliceLty (pctx_plug Kf (UniqLty (UniqBlocked ty α) β))) e mm ≤
    lty_num_receipts (SliceAtLty (pctx_plug Kf (UniqLty (OfTy ty) β)) px
      (pctx_plug Kf (UniqLty (UniqBlocked ty α) β))) e mm.
  Proof.
    intros HK. cbn [lty_num_receipts].
    have H1 := lty_ncol_plug_fields_eq Kf (UniqLty (UniqBlocked ty α) β) (UniqLty (OfTy ty) β) e mm HK.
    have H2 := lty_num_receipts_plug_fields_ge Kf (UniqLty (UniqBlocked ty α) β) e mm HK.
    simpl in H1, H2. lia.
  Qed.

  Lemma lty_vrfn_uabsorb_filter {𝔄 𝔅 𝔇} (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxVRoot K} (Kf: pctx (uniq_borₛ 𝔇) 𝔄)
      (ty: type 𝔇) α β px y ζm :
    let X := SliceAtLty (pctx_plug Kf (UniqLty (OfTy ty) β)) px (pctx_plug Kf (UniqLty (UniqBlocked ty α) β)) in
    lty_vrfn (pctx_plug K X) y (blk_col_filter (pctx_path (pctx_app Kf (PUniq β PHole)) []) (pctx_vpath K)
      (Some (px_len px 0)) ζm) = lty_vrfn (pctx_plug K X) y ζm.
  Proof.
    intros X. have H := lty_vrfn_absorb_filter K (pctx_app Kf (PUniq β PHole)) ty α px y ζm.
    cbv zeta in H. rewrite !pctx_plug_app in H. apply H. apply _.
  Qed.

  (** The absorb at the whole referent of a unique borrow of a slice: the other elements get the
      phantom of the reborrow at [α] of the whole referent of the unique borrow (at [β]) at the
      position [Kf] of the focused element; the blocking map loses its entries at that position in
      the other elements. One package per element pays the later credit of the rebody of its
      borrow ([max_usize] of them). *)
  Lemma ghost_vplace_slice_uniq_absorb {𝔄 𝔅 𝔇} `{!Sized 𝔄} E L p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Kf: pctx (uniq_borₛ 𝔇) 𝔄) (ty: type 𝔇)
      α β px :
    let lt := pctx_plug Kf (UniqLty (OfTy ty) β) in
    let lt' := pctx_plug Kf (UniqLty (UniqBlocked ty α) β) in
    pctx_fields Kf → syn_pindep 𝔇 = true → lty_colok false lt = true →
    is_Some (pctx_uend K) → lctx_lft_alive E L (pctx_lft K) → lctx_lft_alive E L β →
    lctx_lft_incl E L α β →
    vplace_ghost E L p (pctx_plug K (SliceAtLty lt px lt')) +[] (pctx_plug K (SliceLty lt')) +[]
      (0 + (0 + max_usize + 2))
      (λ post '-[a], post -[(a.1, blk_col_filter (pctx_path (pctx_app Kf (PUniq β PHole)) [])
        (pctx_vpath K) (Some (px_len px 0)) a.2)]).
  Proof.
    intros lt lt' HK Hi Hc [κ Hu] Alv Alvβ Incl.
    have Hc' : lty_colok false lt' = true by apply (lty_colok_plug_fields Kf false (UniqLty (OfTy ty) β)).
    set rc := pctx_path (pctx_app Kf (PUniq β PHole)) []. set k := px_len px 0.
    eapply vplace_ghost_tr; [|eapply (vplace_ghost_seq E L p _ (pctx_plug K (SliceAtLty lt px lt')) _
      +[] +[] +[] 0 (0 + max_usize + 2));
      [apply (vplace_ghost_blk_map _ _ _ _ _ (blk_col_filter rc (pctx_vpath K) (Some k)))|
       apply (vplace_ghost_change_genmWIPX E L p K (SliceAtLty lt px lt') (SliceLty lt') +[] +[] -[]
         (λ _: unit, λ _ ζm, ζm) (λ _ _ _, True) (λ _ _ _ _, True) (λ _, True)
         (λ _ ζm _, ∀ p, col_path rc (pctx_vpath K) (Some k) p → blk_lookup_opt ζm p = None) True 0 β
         (α ⊑ β)%I max_usize)]].
    - intros post [a []] mask π Hpost. simpl. split.
      + intros p' Hp'. by apply blk_lookup_opt_col_filter_out.
      + intros _ [] _ _. exact Hpost.
    - intros y ζm. exact (lty_vrfn_uabsorb_filter K Kf ty α β px y ζm).
    - iIntros "L E". iDestruct (Incl with "L E") as "#I". by iModIntro.
    - exact Alv.
    - exact Alvβ.
    - rewrite /lt /lt'. cbn [lty_fold]. f_equal. by apply lty_fold_plug_eq'.
    - done.
    - rewrite Nat.add_0_r. by apply lty_num_receipts_uabsorb.
    - apply lty_blk_ok_absorb.
    - by apply (pctx_hnsl_uend K κ).
    - intros _ _. apply lty_wf_to_all=> s. by apply lty_wfg_slice_absorb.
    - done.
    - by iIntros.
    - by apply (vplace_conv_slice_uniq_absorb K κ).
    - by iIntros.
  Qed.

  Lemma type_vplace_slice_uniq_absorb_instr {𝔄 𝔅 𝔇} `{!Sized 𝔄} E L I p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Kf: pctx (uniq_borₛ 𝔇) 𝔄) (ty: type 𝔇)
      α β px :
    let lt := pctx_plug Kf (UniqLty (OfTy ty) β) in
    let lt' := pctx_plug Kf (UniqLty (UniqBlocked ty α) β) in
    pctx_fields Kf → syn_pindep 𝔇 = true → lty_colok false lt = true →
    is_Some (pctx_uend K) → lctx_lft_alive E L (pctx_lft K) → lctx_lft_alive E L β →
    lctx_lft_incl E L α β →
    typed_instr E L I +[p ◁ₗ pctx_plug K (SliceAtLty lt px lt')] (skips max_usize (Seq Skip Skip))
      (const +[p ◁ₗ pctx_plug K (SliceLty lt')])
      (λ post '-[a], post -[(a.1, blk_col_filter (pctx_path (pctx_app Kf (PUniq β PHole)) [])
        (pctx_vpath K) (Some (px_len px 0)) a.2)]).
  Proof. intros. apply typed_instr_of_ghost_skips. by apply ghost_vplace_slice_uniq_absorb. Qed.

  (** In [Owned] mode at the end of the allocation ([pctx_ltail K], e.g. the slice in a box): the
      node at the hole; one package per element pays the later credit of the rebody of its borrow
      and the laters of its body. *)
  Lemma vplace_conv_slice_uniq_absorb_own {𝔄 𝔅 𝔇} `{!Sized 𝔄} (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxVRoot K}
      (Kf: pctx (uniq_borₛ 𝔇) 𝔄) (ty: type 𝔇) α β px c' :
    let lt := pctx_plug Kf (UniqLty (OfTy ty) β) in
    let lt' := pctx_plug Kf (UniqLty (UniqBlocked ty α) β) in
    let rc := pctx_path (pctx_app Kf (PUniq β PHole)) [] in
    pctx_ltail K = true → pctx_fields Kf → syn_pindep 𝔇 = true → lty_colok false lt' = true →
    max_usize ≤ c' →
    vplace_conv_genmWIPX K (SliceAtLty lt px lt') (SliceLty lt')
      (λ _: unit, λ _ ζm, ζm) (λ _ _ _, True) (λ _ _ _ _, True)
      (λ _: plist (~~) [], True)
      (λ _ ζm _, ∀ p, col_path rc (pctx_vpath K) (Some (px_len px 0)) p → blk_lookup_opt ζm p = None)
      True β (α ⊑ β) c'.
  Proof.
    intros lt lt' rc Htl HK Hi Hc Hc'.
    split; [first [apply hole_xokm_unseen|intros ?; apply hole_xokm_unseen|apply hole_xok_unseen]; exact (pctx_ltail_xseen K Htl)|].
    iIntros (Huk xl x ζm dh gh D tid lh tπh bkh G E _ Hn ? HE Hdl [Hdh Hgh] Hvf Hvl Hpmv)
      "#LFT #PROPH #UNIQ _ #Iαβ #TIME _ #Gk G #⧖D £ ⧗ ⧗x H".
    have Hu := pctx_ltail_uend K Htl.
    have Hvt : pctx_vfat K = true by apply pctx_ltail_vfat.
    set ys := pctx_get K x. set q := pctx_vpath K.
    set X := SliceAtLty lt px lt'. set X' := SliceLty lt'.
    set m := pctx_hmode K 0.
    have Hm : m ≤ D by have := pctx_hmode_le K 0; lia.
    have Hr : lty_rfn X' ys ζm q = lty_rfn X ys ζm q by apply lty_rfn_uabsorb.
    cbv beta.
    rewrite (pctx_kind_owned K) //. cbn [hole_bown hole_ok]. rewrite Hvt. rewrite Hvt in Hvf.
    rewrite (Hvf I).
    rewrite (ltype_bown_nonleaf false X) // (ltype_bown_nonleaf false X') //.
    have ?: lazyE ⊆ E by set_solver.
    have ?: ↑timeN ⊆ E by set_solver.
    iAssert (G &&{↑NllftG}&&> @[β])%I as "#Gβ".
    { iApply (guards_transitive with "Gk"). iApply llftl_intersect_incl_r. }
    have Hlen : length ys ≤ c'.
    { have := max_usize_slice_len ys (Hpmv (or_intror Htl)). lia. }
    iDestruct (pkg_split_list ys c' (2 + D) Hlen with "⧗x") as "Ps".
    iAssert (|={E}=> [∗ list] _ ∈ ys, £(m + 1))%I with "[Ps]" as ">£s".
    { iApply big_sepL_fupd. iApply (big_sepL_impl with "Ps"). iIntros "!>" (j y _) "P".
      iMod (pkg_credits with "TIME P ⧖D") as "[£ _]"; [done|]. iModIntro.
      iApply (lc_weaken with "£"). rewrite /advance_credits. nia. }
    rewrite Hr.
    iMod (slice_uniq_absorb_bconv Kf ty α β px false m ζm ys q tπh dh gh tid lh E G
      with "LFT PROPH UNIQ Gβ Iαβ £s G H") as "[N G]"; [done..|].
    iModIntro. iSplit; [done|]. iExists (), [], 1%Qp, tπh. iSplit; [done|].
    iSplitR; [by iApply proph_obs_true|].
    iSplit; [iPureIntro; intros ζl Hrs; by rewrite app_nil_r|].
    iSplit; [iPureIntro; split; [apply hole_cond_same|left; by apply pctx_ltail_uexcl]|].
    iSplitR; [done|]. iIntros "_ !>". iFrame "G". iSplitL "N"; [by rewrite -Hr|].
    by iApply proph_obs_true.
  Qed.

  Lemma ghost_vplace_slice_uniq_absorb_own {𝔄 𝔅 𝔇} `{!Sized 𝔄} E L p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Kf: pctx (uniq_borₛ 𝔇) 𝔄) (ty: type 𝔇)
      α β px :
    let lt := pctx_plug Kf (UniqLty (OfTy ty) β) in
    let lt' := pctx_plug Kf (UniqLty (UniqBlocked ty α) β) in
    pctx_fields Kf → syn_pindep 𝔇 = true → lty_colok false lt = true →
    pctx_hnsl K → pctx_ltail K = true → lctx_lft_alive E L (pctx_lft K) → lctx_lft_alive E L β →
    lctx_lft_incl E L α β →
    vplace_ghost E L p (pctx_plug K (SliceAtLty lt px lt')) +[] (pctx_plug K (SliceLty lt')) +[]
      (0 + (0 + max_usize + 2))
      (λ post '-[a], post -[(a.1, blk_col_filter (pctx_path (pctx_app Kf (PUniq β PHole)) [])
        (pctx_vpath K) (Some (px_len px 0)) a.2)]).
  Proof.
    intros lt lt' HK Hi Hc Hh Htl Alv Alvβ Incl.
    have Hc' : lty_colok false lt' = true by apply (lty_colok_plug_fields Kf false (UniqLty (OfTy ty) β)).
    set rc := pctx_path (pctx_app Kf (PUniq β PHole)) []. set k := px_len px 0.
    eapply vplace_ghost_tr; [|eapply (vplace_ghost_seq E L p _ (pctx_plug K (SliceAtLty lt px lt')) _
      +[] +[] +[] 0 (0 + max_usize + 2));
      [apply (vplace_ghost_blk_map _ _ _ _ _ (blk_col_filter rc (pctx_vpath K) (Some k)))|
       apply (vplace_ghost_change_genmWIPX E L p K (SliceAtLty lt px lt') (SliceLty lt') +[] +[] -[]
         (λ _: unit, λ _ ζm, ζm) (λ _ _ _, True) (λ _ _ _ _, True) (λ _, True)
         (λ _ ζm _, ∀ p, col_path rc (pctx_vpath K) (Some k) p → blk_lookup_opt ζm p = None) True 0 β
         (α ⊑ β)%I max_usize)]].
    - intros post [a []] mask π Hpost. simpl. split.
      + intros p' Hp'. by apply blk_lookup_opt_col_filter_out.
      + intros _ [] _ _. exact Hpost.
    - intros y ζm. exact (lty_vrfn_uabsorb_filter K Kf ty α β px y ζm).
    - iIntros "L E". iDestruct (Incl with "L E") as "#I". by iModIntro.
    - exact Alv.
    - exact Alvβ.
    - rewrite /lt /lt'. cbn [lty_fold]. f_equal. by apply lty_fold_plug_eq'.
    - done.
    - rewrite Nat.add_0_r. by apply lty_num_receipts_uabsorb.
    - apply lty_blk_ok_absorb.
    - done.
    - intros _ _. apply lty_wf_to_all=> s. by apply lty_wfg_slice_absorb.
    - done.
    - by iIntros.
    - by apply vplace_conv_slice_uniq_absorb_own.
    - by iIntros.
  Qed.

  (** The absorb of a reborrow of the whole referent of an element's unique borrow in [Owned]
      mode (the slice in a box): as [type_vplace_slice_uniq_absorb_instr], at [pctx_ltail K]. *)
  Lemma type_vplace_slice_uniq_absorb_own_instr {𝔄 𝔅 𝔇} `{!Sized 𝔄} E L I p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Kf: pctx (uniq_borₛ 𝔇) 𝔄) (ty: type 𝔇)
      α β px :
    let lt := pctx_plug Kf (UniqLty (OfTy ty) β) in
    let lt' := pctx_plug Kf (UniqLty (UniqBlocked ty α) β) in
    pctx_fields Kf → syn_pindep 𝔇 = true → lty_colok false lt = true →
    pctx_hnsl K → pctx_ltail K = true → lctx_lft_alive E L (pctx_lft K) → lctx_lft_alive E L β →
    lctx_lft_incl E L α β →
    typed_instr E L I +[p ◁ₗ pctx_plug K (SliceAtLty lt px lt')] (skips max_usize (Seq Skip Skip))
      (const +[p ◁ₗ pctx_plug K (SliceLty lt')])
      (λ post '-[a], post -[(a.1, blk_col_filter (pctx_path (pctx_app Kf (PUniq β PHole)) [])
        (pctx_vpath K) (Some (px_len px 0)) a.2)]).
  Proof. intros. apply typed_instr_of_ghost_skips. by apply ghost_vplace_slice_uniq_absorb_own. Qed.

End slice_uniq_absorb.
