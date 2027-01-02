(** * Unique borrows inside the elements of a uniform slice place: the column unblock

After [α], the column [SliceLty (pctx_plug Kf (UniqLty (UniqBlocked ty α) β))] (made by
[type_vplace_slice_uniq_absorb_instr]: the real lender and the phantoms of the other elements) is
unblocked at once, to [SliceLty (pctx_plug Kf (UniqLty (OfTy ty) β))]: the borrow of every element
is opened at [β] and its blocked body folded back ([uniq_blocked_uniq_unblock]), the element of the
real lender at the final value of the reborrow, the other elements at their current value. The
borrows of all the elements are opened at once, so that one later credit strips the laters of all
their bodies ([gopen]); the final values are observed by sharing the contents of all the bodies at
once ([share_guarded_list]). The same holds in [Owned] mode, for the slice in a box
([unblock_tctx_vplace_slice_ucol_own]: the laters of the mode are stripped at once, [lgopen]). See
[design_docs/slice-unfold-d8-design.md], §4.2. *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From guarding Require Import guard tactics.
From guarding.lib Require Import fractional.
From lrust.typing Require Export slice_uniq_absorb.
From lrust.typing Require Import type_context programs lft_contexts uniq_util own value_ctx bmask_plug pctx_tree
  bytes_comb place_ghost place_slice_uniq place_puniq uniq_bor slice_absorb_place slice_unblock_place.
From lrust.lifetime Require Import lifetime_full.
Set Default Proof Using "Type".

Section slice_uniq_unblock.
  Context `{!typeG Σ}.

  (** ** Openings under a guard, with one later

      [gopen E P Z]: with any timeless [G0] that guards [P], something is opened behind one later;
      once the later is stripped, [Z G0] (which gives [G0] back when it is closed). Openings at
      the same guard are combined, so that one later credit strips the laters of all of them. *)
  Definition gopen (E: coPset) (P: iProp Σ) (Z: iProp Σ → iProp Σ) : iProp Σ :=
    ∀ G0, ⌜Timeless G0⌝ -∗ (G0 &&{↑NllftG}&&> P) -∗ G0 ={E}=∗ ∃ A: iProp Σ, ▷ A ∗ (A ={E}=∗ Z G0).

  Lemma gopen_mono E P (Z Z': iProp Σ → iProp Σ) :
    (∀ G0, Z G0 ={E}=∗ Z' G0) -∗ gopen E P Z -∗ gopen E P Z'.
  Proof.
    iIntros "W O" (G0 ?) "#Gd G0". iMod ("O" with "[//] Gd G0") as (A) "[A Cl]".
    iModIntro. iExists A. iFrame "A". iIntros "A". iMod ("Cl" with "A") as "Z". by iApply "W".
  Qed.

  Lemma gopen_intro E P (Z: iProp Σ → iProp Σ) : (∀ G0, G0 ={E}=∗ Z G0) -∗ gopen E P Z.
  Proof.
    iIntros "W" (G0 ?) "_ G0". iMod ("W" with "G0") as "Z". iModIntro. iExists True%I.
    iSplit; [by iNext|]. by iIntros "_ !>".
  Qed.

  (** Two openings at once: the guard is split in halves. *)
  Lemma gopen_sep E P (Z1 Z2: iProp Σ → iProp Σ) :
    ↑NllftG ⊆ E →
    gopen E P Z1 -∗ gopen E P Z2 -∗
    gopen E P (λ G0, ∃ G1 G2, Z1 G1 ∗ Z2 G2 ∗ (G1 -∗ G2 ={E}=∗ G0))%I.
  Proof.
    iIntros (HE) "O1 O2". iIntros (G0 ?) "#Gd G0".
    iMod (frac_split_guard_in_half NllftG G0 P with "G0 Gd") as (γh) "[H1 [H2 [#Gh #Back]]]"; [done|].
    iMod ("O1" with "[%] Gh H1") as (A1) "[A1 Cl1]"; [apply _|].
    iMod ("O2" with "[%] Gh H2") as (A2) "[A2 Cl2]"; [apply _|].
    iModIntro. iExists (A1 ∗ A2)%I. iSplitL "A1 A2"; [iNext; iFrame|].
    iIntros "[A1 A2]". iMod ("Cl1" with "A1") as "Z1". iMod ("Cl2" with "A2") as "Z2".
    iModIntro. iExists _, _. iFrame "Z1 Z2". iIntros "H1 H2".
    iApply (fupd_mask_mono with "(Back H1 H2)"). done.
  Qed.

  (** Running an opening: one later credit. *)
  Lemma gopen_run E E' P Z G :
    Timeless G → E ⊆ E' →
    (G &&{↑NllftG}&&> P) -∗ G -∗ £1 -∗ gopen E P Z ={E'}=∗ Z G.
  Proof.
    iIntros (? HE) "#Gd G £ O". iMod (fupd_mask_mono with "(O [//] Gd G)") as (A) "[A Cl]"; [done|].
    iMod (lc_fupd_elim_later with "£ A") as "A". iApply (fupd_mask_mono with "(Cl A)"). done.
  Qed.

  (** [lgopen m E P Z]: an opening ([gopen]) available once [m] laters are stripped (the body of
      a node in [Owned m] mode). Openings are combined, so that [£m] strips the laters of all of
      them. *)
  Definition lgopen (m: nat) (E: coPset) (P: iProp Σ) (Z: iProp Σ → iProp Σ) : iProp Σ :=
    ∃ A: iProp Σ, ▷^m A ∗ (A -∗ gopen E P Z).

  Lemma lgopen_mono m E P (Z Z': iProp Σ → iProp Σ) :
    (∀ G0, Z G0 ={E}=∗ Z' G0) -∗ lgopen m E P Z -∗ lgopen m E P Z'.
  Proof.
    iIntros "W (%A & A & O)". iExists A. iFrame "A". iIntros "A".
    iApply (gopen_mono with "W"). by iApply "O".
  Qed.

  Lemma lgopen_intro m E P (Z: iProp Σ → iProp Σ) : gopen E P Z -∗ lgopen m E P Z.
  Proof. iIntros "O". iExists True%I. iSplit; [by iApply bi.laterN_intro|]. by iIntros "_". Qed.

  Lemma lgopen_sep m E P (Z1 Z2: iProp Σ → iProp Σ) :
    ↑NllftG ⊆ E →
    lgopen m E P Z1 -∗ lgopen m E P Z2 -∗
    lgopen m E P (λ G0, ∃ G1 G2, Z1 G1 ∗ Z2 G2 ∗ (G1 -∗ G2 ={E}=∗ G0))%I.
  Proof.
    iIntros (HE) "(%A1 & A1 & O1) (%A2 & A2 & O2)". iExists (A1 ∗ A2)%I.
    iSplitL "A1 A2"; [iNext; iFrame|]. iIntros "[A1 A2]".
    iApply (gopen_sep with "(O1 A1) (O2 A2)"). done.
  Qed.

  Lemma lgopen_run m E E' P Z G :
    Timeless G → E ⊆ E' →
    (G &&{↑NllftG}&&> P) -∗ G -∗ £m -∗ £1 -∗ lgopen m E P Z ={E'}=∗ Z G.
  Proof.
    iIntros (? HE) "#Gd G £m £ (%A & A & O)". iMod (lc_fupd_elim_laterN with "£m A") as "A".
    iApply (gopen_run with "Gd G £ (O A)"); done.
  Qed.

  (** ** One blocked whole referent in [Uniq] mode

      The opening of [uniq_blocked_uniq_unblock]: the body of the borrow is opened (one later),
      the blocked leaf unblocked; the value [x] and its ghost ownership are given out, and the
      body is closed at any depths not below those of [x]. *)
  Lemma uniq_blocked_uniq_unblock_open {𝔄} κ ξi (ty: type 𝔄) α lr d g tid l :
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ κ ⊑ ty_lft ty -∗ [†α] -∗
    uniq_blocked_uniq κ ξi ty α lr d g tid l -∗
    gopen lazyE @[κ] (λ G0, ∃ x d' g', ▷ (place_rfn_den lr :== vπ x) ∗
      ⌜syn_pmeta x = syn_pmeta (place_rfn_wit lr) ∧ pm_valid (syn_pmeta x)⌝ ∗
      ⧖(S d' `max` g') ∗ ty.(ty_gho_own) x d' g' tid ∗
      (∀ d'' g'', ⌜d' ≤ d'' ∧ g' ≤ g''⌝ -∗ ⧖(S d'' `max` g'') -∗ ty.(ty_gho_own) x d'' g'' tid ={lazyE}=∗
        G0 ∗ ∃ idx, uniq_body ty x ξi d'' g'' idx κ tid l))%I.
  Proof.
    iIntros "#LFT #PROPH #UNIQ #Iκ #†α U" (G ?) "#Gκ G".
    rewrite /uniq_blocked_uniq.
    iDestruct (cpd_own_meta with "U") as "[%Hm U]". destruct Hm as (x₁ & Hm0 & Hpv & _).
    iDestruct (cpd_own_ex with "U") as (tπ) "Own".
    have Hfold : owned0_unblock_fold (UniqBlocked ty α) α tid.
    { apply fat_bytes_unblock_fold, fat_bytes_unblock_leaf. done. }
    iAssert (pat_ok α (PatUniqBlocked α)) as "#Ok". { iApply pat_ok_uniq_blocked. iApply guards_refl. }
    iAssert (G &&{↑NllftG}&&> @[ty_lft ty])%I as "#Gty". { by iApply (guards_transitive with "Gκ"). }
    iDestruct "Own" as (x₀ κp γ γf idx ζl) "(#Incl & _ & %Hcm & _ & Tok & [Gh %Hdep0] & Tf & ⧗ & #Bor)".
    iMod (cpd_rtok_unreserve with "LFT PROPH UNIQ Gκ G Tok Bor") as "[Tok G]";
      [rewrite /lazyE; solve_ndisj|].
    iMod (frac_split_guard_in_half NllftG G G with "G []")
      as (γh) "[H1 [H2 [#Ghh #Back]]]"; [rewrite /lazyE; solve_ndisj|iApply guards_refl|].
    iDestruct (guards_transitive with "Ghh Gκ") as "#Hκ".
    iDestruct (guards_transitive with "Ghh Gty") as "#Hty".
    have ?: Inhabited (~~𝔄) := populate x₀.
    iMod (proph_idx_bor_gen_acc_rebody_guarded lazyE κ (uniq_prvar x₀ ξi) (uniq_cell x₀ d g γ)
      idx _ (uniq_gbody κp ty (syn_pmeta x₀) tid l) with "LFT UNIQ Hκ Tok Bor H1") as (wπ) "[Body Close]";
      [rewrite /lazyE; solve_ndisj|].
    iModIntro. iExists _. iFrame "Body". iIntros "Body".
    iDestruct "Body" as "[Body|[Tf' _]]"; last first.
    { iDestruct (cpd_tok_excl with "Tf Tf'") as "[]". }
    rewrite cpd_body_cell.
    iDestruct "Body" as (p1 r1 t1) "(_ & _ & _ & _ & Gh' & Upd)".
    iDestruct (ghost_var_agree with "Gh Gh'") as %(<- & <- & <-)%lstate_t_inj.
    iDestruct (cpd_contents_guarded with "Upd") as "Upd".
    iMod (guarded_upd_run with "Hty H2 Upd") as "(H2 & #⧖1 & (%t1' & %Hag & N))"; [done|].
    iMod (Hfold false (PatUniqBlocked α) (inl lr) t1' d g l x₀ with "LFT PROPH UNIQ Hty Ok †α H2 ⧖1 N")
      as "[H2 (%x & %d2 & %g2 & Eqz & %Hpm & #⧖2 & Pt & Gho)]"; [done|].
    iModIntro. iExists x, d2, g2. iFrame "⧖2 Gho". iSplitL "Eqz"; [by rewrite prfn_den_inl|].
    iSplit.
    { iPureIntro. destruct Hcm as [Hc0 _]. rewrite Hpm -Hc0. split; [by rewrite prfn_pmeta_inl|].
      by rewrite Hm0. }
    iIntros (d3 g3 [Hd3 Hg3]) "#⧖3 Gho".
    iMod (ghost_var_update_halves (lstate_triv x) with "Gh Gh'") as "[Gh Gh']".
    iMod (uniq_gbody_triv_close_ex κp ty γ tid l x d3 g3 d3 g3 γ with "Gh' [Pt Gho]")
      as (fbs Hfbs) "Body".
    { iNext. iApply (uniq_payload_intro with "⧖3 Gho Pt"). }
    iSpecialize ("Close" $! (uniq_cell x d3 g3 γ) (uniq_cellπ x fbs d3 g3 γ)).
    iMod (fupd_mask_mono with "(Close [] [Body] [Tf])") as (idx') "(Tok & #Bor' & H1)";
      [rewrite /lazyE; solve_ndisj|by iApply uniq_pc_upd_cellπ| | |].
    { by rewrite Hpm. }
    { iIntros "!>" (c2 w2) "P". iModIntro. iNext. iRight. iFrame. }
    iMod (fupd_mask_mono with "(Back H1 H2)") as "$"; [rewrite /lazyE; solve_ndisj|].
    iModIntro. iExists idx'.
    iApply (uniq_body_from_parts with "Incl [Gh Tok] ⧗ [Bor']").
    - rewrite /uniq_tokγ (uniq_bor_tok_retarget _ x₀). iFrame.
    - by rewrite /uniq_persγ Hpm (uniq_idx_bor_gen_retarget _ _ x₀).
  Qed.

  (** ** The node of a unique borrow whose whole referent is blocked *)

  (** The node of [UniqLty (UniqBlocked ty α) β] in [Owned m] mode once [α] has ended: the body of
      the borrow is opened at [β] (behind the [m] laters of the mode); the node is closed at
      [UniqLty (OfTy ty) β] at the new value [x] of the referent, at the same byte tree, at any
      depths [dn' ≥ dn] (the depths of [x] are [dn - 1] and [gn]). *)
  Lemma uniq_node_unblock_open {iv: bool} bk m {𝔄} (ty: type 𝔄) α β (v: ~~(uniq_borₛ 𝔄)) ζm q tπ d g
      tid l :
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ [†α] -∗ ⧖(S d `max` g) -∗
    ltype_obownb bk true false false iv (UniqLty (UniqBlocked ty α) β) m
      (lty_pat (UniqLty (UniqBlocked ty α) β)) (lty_rfn (UniqLty (UniqBlocked ty α) β) v ζm q) tπ d g tid l -∗
    lgopen m lazyE @[β] (λ G0, ∃ x dn gn, ⌜d ≤ dn ∧ g ≤ gn ∧ 1 ≤ dn⌝ ∗ ⧖(dn `max` gn) ∗
      ▷ ((λ π, place_rfn_den (blk_rfn (uniq_bor_current v) ζm (false :: q)) π) :== (λ π, vπ x π)) ∗
      ty.(ty_gho_own) x (dn - 1) gn tid ∗
      (∀ dn' gn', ⌜dn ≤ dn' ∧ gn ≤ gn'⌝ -∗ ⧖(dn' `max` gn') -∗ ty.(ty_gho_own) x (dn' - 1) gn' tid ={lazyE}=∗
        G0 ∗ ltype_obownb bk true false false iv (UniqLty (OfTy ty) β) m (lty_pat (UniqLty (OfTy ty) β))
          (lty_rfn (UniqLty (OfTy ty) β) (uniq_bor_set_current v x) ζm q) tπ dn' gn' tid l))%I.
  Proof.
    iIntros "#LFT #PROPH #UNIQ #†α #⧖ H".
    cbn [ltype_obownb lty_pat lty_fold lty_rfn]. rewrite /uniq_bnodeb /uown_t /=.
    iDestruct "H" as (tπ') "(Pt & %Vv & #Vp & ⧗ & #TIME & T & In)".
    iExists _. iFrame "In". iIntros "(#Ity & %d' & %g' & %Hle & [L %Hc])".
    iDestruct (uniq_blocked_uniq_unblock_open with "LFT PROPH UNIQ Ity †α L") as "O".
    iApply (gopen_mono with "[Pt ⧗ T] O").
    iIntros (G0) "(%x & %d2 & %g2 & Eqz & [%Hm %Hpv] & #⧖2 & Gho & Cl)".
    iDestruct (ty_gho_own_depth_mono _ _ _ ((S d2 `max` d) - 1) (g2 `max` g) with "Gho") as "[Gho _]";
      [lia|lia|].
    iModIntro. iExists x, (S d2 `max` d), (g2 `max` g). iSplit; [iPureIntro; lia|].
    iSplit. { iCombine "⧖ ⧖2" as "⧖3". iApply (persistent_time_receipt_mono with "⧖3"). lia. }
    iFrame "Eqz Gho". iIntros (dn' gn' [Hd Hg]) "#⧖' Gho".
    iMod ("Cl" $! (dn' - 1) gn' with "[%] [] Gho") as "[$ [%idx Body]]"; [lia| |].
    { iApply (persistent_time_receipt_mono with "⧖'"). lia. }
    iModIntro. rewrite uniq_bor_thin_ptr_set uniq_bor_ξi_set uniq_bor_current_set.
    iExists tπ'. rewrite !prfn_pmeta_inl !prfn_wit_inl /= in Hm |- *. rewrite !prfn_wit_inl blk_rfn_wit in Hm Vv.
    iEval (rewrite blk_rfn_wit) in "Pt Vp".
    rewrite Hm. iFrame "Pt ⧗ TIME". iSplit; [iPureIntro; by rewrite (ty_vvalid_pmeta _ _ x (uniq_bor_current v))|].
    iSplit; [by rewrite (vptr_ok_pmeta _ x (uniq_bor_current v))|].
    iSplitL "T". { rewrite /oincl /utok /=. done. }
    iNext. iFrame "Ity". iExists (dn' - 1), gn'. iSplit; [iPureIntro; lia|]. iSplit; [|done].
    rewrite /ofty_uniq. iExists x, idx. iFrame "Body". iSplit; [done|]. iPureIntro. split; [|done].
    by rewrite /= Hm.
  Qed.

  (** An opening of a node at a position [Ke] of an element (struct fields), at the same byte
      tree: the depths of the other fields follow those of the node. *)
  Lemma obown_plug_fields_gopen {iv: bool} {W 𝔇 𝔄} (Ke: pctx 𝔇 𝔄) bk m (X X': lty 𝔇) p p' (r: prfn 𝔇)
      (r': W → prfn 𝔇) x ζm q (R S: W → nat → nat → iProp Σ) P tπ d g tid l :
    pctx_fields Ke →
    (∀ (iv: bool) tπ l, ltype_obownb bk true false false iv X m p r tπ d g tid l -∗
      lgopen m lazyE P (λ G0, ∃ w dn gn, ⌜d ≤ dn ∧ g ≤ gn⌝ ∗ R w dn gn ∗
        (∀ dn' gn', ⌜dn ≤ dn' ∧ gn ≤ gn'⌝ -∗ S w dn' gn' ={lazyE}=∗
          G0 ∗ ltype_obownb bk true false false iv X' m p' (r' w) tπ dn' gn' tid l))) -∗
    ltype_obownb bk true false false iv (pctx_plug Ke X) m (pctx_pat Ke p) (pctx_rfn Ke x ζm q r)
      tπ d g tid l -∗
    lgopen m lazyE P (λ G0, ∃ w dn gn, ⌜d ≤ dn ∧ g ≤ gn⌝ ∗ R w dn gn ∗
      (∀ dn' gn', ⌜dn ≤ dn' ∧ gn ≤ gn'⌝ -∗ S w dn' gn' ={lazyE}=∗
        G0 ∗ ltype_obownb bk true false false iv (pctx_plug Ke X') m (pctx_pat Ke p')
          (pctx_rfn Ke x ζm q (r' w)) tπ dn' gn' tid l)).
  Proof.
    intros HK. induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la| | | | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH]
      in iv, X, X', p, p', r, r', x, q, tπ, l, HK |- *; simpl in HK; try done.
    { iIntros "HX". iApply "HX". }
    apply andb_True in HK as [Hu HK]. destruct u; [done|].
    iIntros "HX H". cbn [pctx_plug pctx_pat pctx_rfn]. rewrite (ltype_obown_gstruct_field bk).
    iDestruct "H" as (tπsb tπk tπsa bs Ht) "(B & K & A & Pd)".
    iDestruct (IH with "HX K") as "O"; [done|].
    iApply (lgopen_mono with "[B A Pd] O").
    iIntros (G0) "(%w & %dn & %gn & %Hd & Rw & Cl) !>".
    iExists w, dn, gn. iFrame "Rw". iSplit; [done|].
    iIntros (dn' gn' [Hd1 Hg1]) "Sw".
    iMod ("Cl" with "[%] Sw") as "[$ K]"; [lia|]. iModIntro.
    rewrite (ltype_obown_gstruct_field bk). iExists tπsb, tπk, tπsa, bs.
    iSplit; [iPureIntro; exact Ht|].
    iFrame "K Pd". iSplitL "B"; [iApply (fields_obown_depth_mono with "B"); lia|].
    iApply (fields_ogbown_depth_mono with "A"); lia.
  Qed.

  (** The unblock of the borrow at a position [Kf] of an element (struct fields). *)
  Lemma elem_uniq_unblock_open {iv: bool} bk m {𝔅 𝔄} (Kf: pctx (uniq_borₛ 𝔅) 𝔄) (ty: type 𝔅) α β v ζm q'
      y q tπ d g tid l :
    pctx_fields Kf →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ [†α] -∗ ⧖(S d `max` g) -∗
    ltype_obownb bk true false false iv (pctx_plug Kf (UniqLty (UniqBlocked ty α) β)) m
      (pctx_pat Kf (lty_pat (UniqLty (UniqBlocked ty α) β)))
      (pctx_rfn Kf y ζm q (lty_rfn (UniqLty (UniqBlocked ty α) β) v ζm q')) tπ d g tid l -∗
    lgopen m lazyE @[β] (λ G0, ∃ x dn gn, ⌜d ≤ dn ∧ g ≤ gn⌝ ∗
      (⌜1 ≤ dn⌝ ∗ ⧖(dn `max` gn) ∗
        ▷ ((λ π, place_rfn_den (blk_rfn (uniq_bor_current v) ζm (false :: q')) π) :== (λ π, vπ x π)) ∗
        ty.(ty_gho_own) x (dn - 1) gn tid) ∗
      (∀ dn' gn', ⌜dn ≤ dn' ∧ gn ≤ gn'⌝ -∗ (⧖(dn' `max` gn') ∗ ty.(ty_gho_own) x (dn' - 1) gn' tid) ={lazyE}=∗
        G0 ∗ ltype_obownb bk true false false iv (pctx_plug Kf (UniqLty (OfTy ty) β)) m
          (pctx_pat Kf (lty_pat (UniqLty (OfTy ty) β)))
          (pctx_rfn Kf y ζm q (lty_rfn (UniqLty (OfTy ty) β) (uniq_bor_set_current v x) ζm q'))
          tπ dn' gn' tid l))%I.
  Proof.
    iIntros (HK) "#LFT #PROPH #UNIQ #†α #⧖ H".
    iApply (obown_plug_fields_gopen Kf bk m _ _ _ _ _ (λ x, lty_rfn (UniqLty (OfTy ty) β) (uniq_bor_set_current v x) ζm q')
      with "[] H"); [done|].
    iIntros (iv' tπ' l') "H".
    iDestruct (uniq_node_unblock_open with "LFT PROPH UNIQ †α ⧖ H") as "O".
    iApply (lgopen_mono with "[] O"). iIntros (G0) "(%x & %dn & %gn & [%Hd [%Hg %H1]] & ⧖' & Eqz & Gho & Cl) !>".
    iExists x, dn, gn. iSplit; [done|]. iFrame "⧖' Eqz Gho". iSplit; [done|].
    iIntros (dn' gn' Hd') "[⧖'' Gho]".
    iMod ("Cl" with "[//] ⧖'' Gho") as "[$ H]". iModIntro. iExact "H".
  Qed.

  (** The new value of an element: the referent of the borrow at [Kf] at [x]. *)
  Definition elem_set_ucur {𝔅 𝔄} (Kf: pctx (uniq_borₛ 𝔅) 𝔄) (y: ~~𝔄) (x: ~~𝔅) : ~~𝔄 :=
    pctx_set Kf y (uniq_bor_set_current (pctx_get Kf y) x).

  (** The elements at the offsets [k + j]. *)
  Lemma elems_uniq_unblock_open {iv: bool} bk m {𝔅 𝔄} (Kf: pctx (uniq_borₛ 𝔅) 𝔄) (ty: type 𝔅) α β ζm q k
      (ys: list (~~𝔄)) tπs d g tid (l: thin_ptr) (sz: nat) :
    pctx_fields Kf →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ [†α] -∗ ⧖(S d `max` g) -∗
    ([∗ list] j ↦ y; tπ ∈ ys; tπs, ltype_obownb bk true false false iv
      (pctx_plug Kf (UniqLty (UniqBlocked ty α) β)) m (lty_pat (pctx_plug Kf (UniqLty (UniqBlocked ty α) β)))
      (lty_rfn (pctx_plug Kf (UniqLty (UniqBlocked ty α) β)) y ζm (fcode (k + j) ++ q))
      tπ d g tid (l +ₗ ((k + j) * sz)%nat)) -∗
    lgopen m lazyE @[β] (λ G0, ∃ xs dn gn, ⌜length xs = length ys ∧ d ≤ dn ∧ g ≤ gn ∧ 1 ≤ dn⌝ ∗
      ⧖(dn `max` gn) ∗
      ▷ ([∗ list] j ↦ y; x ∈ ys; xs, (λ π, place_rfn_den (blk_rfn (uniq_bor_current (pctx_get Kf y)) ζm
        (false :: pctx_path Kf (fcode (k + j) ++ q))) π) :== (λ π, vπ x π)) ∗
      ([∗ list] x ∈ xs, ty.(ty_gho_own) x (dn - 1) gn tid) ∗
      (∀ dn' gn', ⌜dn ≤ dn' ∧ gn ≤ gn'⌝ -∗ ⧖(dn' `max` gn') -∗
        ([∗ list] x ∈ xs, ty.(ty_gho_own) x (dn' - 1) gn' tid) ={lazyE}=∗
        G0 ∗ [∗ list] j ↦ y; tπ ∈ zip_with (elem_set_ucur Kf) ys xs; tπs,
          ltype_obownb bk true false false iv (pctx_plug Kf (UniqLty (OfTy ty) β)) m
            (lty_pat (pctx_plug Kf (UniqLty (OfTy ty) β)))
            (lty_rfn (pctx_plug Kf (UniqLty (OfTy ty) β)) y ζm (fcode (k + j) ++ q))
            tπ dn' gn' tid (l +ₗ ((k + j) * sz)%nat)))%I.
  Proof.
    intros HK. have ? := pctx_fields_noshr Kf HK.
    revert k tπs. induction ys as [|y ys IH]; intros k tπs; iIntros "#LFT #PROPH #UNIQ #†α #⧖ H".
    - iDestruct (big_sepL2_nil_inv_l with "H") as %->. iApply lgopen_intro. iApply gopen_intro.
      iIntros (G0) "G0 !>".
      iExists [], (S d), g. iSplit; [iPureIntro; simpl; lia|].
      iSplit; [iApply (persistent_time_receipt_mono with "⧖"); lia|].
      iSplit; [by iIntros "!>"|]. iSplit; [done|]. iIntros (dn' gn' _) "_ _ !>". by iFrame "G0".
    - iDestruct (big_sepL2_cons_inv_l with "H") as (tπ tπs0 ->) "[H1 H]".
      rewrite Nat.add_0_r. iEval (rewrite lty_rfn_plug lty_pat_plug) in "H1".
      iDestruct (elem_uniq_unblock_open with "LFT PROPH UNIQ †α ⧖ H1") as "O1"; [done|].
      iDestruct (IH (S k) with "LFT PROPH UNIQ †α ⧖ [H]") as "O2".
      { iApply (big_sepL2_mono with "H"). intros j y' tπ' _ _. by rewrite Nat.add_succ_r. }
      iDestruct (lgopen_sep with "O1 O2") as "O"; [apply lazyE_NllftG|].
      iApply (lgopen_mono with "[] O").
      iIntros (G0) "(%G1 & %G2 & (%x1 & %dn1 & %gn1 & %Hd1 & (%H11 & #⧖1 & Eqz1 & Gho1) & Cl1) &
        (%xs & %dn2 & %gn2 & %Hd2 & #⧖2 & Eqz2 & Gho2 & Cl2) & Back)".
      iDestruct (ty_gho_own_depth_mono _ _ _ ((dn1 `max` dn2) - 1) (gn1 `max` gn2) with "Gho1") as "[Gho1 _]";
        [lia|lia|].
      iAssert ([∗ list] x ∈ xs, ty.(ty_gho_own) x ((dn1 `max` dn2) - 1) (gn1 `max` gn2) tid)%I
        with "[Gho2]" as "Gho2".
      { iApply (big_sepL_impl with "Gho2"). iIntros "!>" (j x _) "G".
        iDestruct (ty_gho_own_depth_mono _ _ _ ((dn1 `max` dn2) - 1) (gn1 `max` gn2) with "G") as "[$ _]"; lia. }
      iModIntro. iExists (x1 :: xs), (dn1 `max` dn2), (gn1 `max` gn2).
      iSplit; [iPureIntro; simpl; lia|]. iCombine "⧖1 ⧖2" as "⧖3".
      iSplit; [iApply (persistent_time_receipt_mono with "⧖3"); lia|].
      iSplitL "Eqz1 Eqz2".
      { iNext. rewrite big_sepL2_cons Nat.add_0_r. iFrame "Eqz1".
        iApply (big_sepL2_mono with "Eqz2"). intros j y' x' _ _. by rewrite Nat.add_succ_r. }
      iFrame "Gho1 Gho2". iIntros (dn' gn' [Hd' Hg']) "#⧖' [Gh1 Gh2]".
      iMod ("Cl1" with "[%] [$⧖' $Gh1]") as "[G1 H1]"; [lia|].
      iMod ("Cl2" with "[%] ⧖' Gh2") as "[G2 H2]"; [lia|].
      iMod ("Back" with "G1 G2") as "$". iModIntro.
      cbn [zip_with]. rewrite big_sepL2_cons Nat.add_0_r. iSplitL "H1".
      + rewrite /elem_set_ucur lty_rfn_plug lty_pat_plug pctx_get_set; [|by apply pctx_fields_in].
        rewrite pctx_rfn_set; [|by apply pctx_fields_in]. iExact "H1".
      + iApply (big_sepL2_mono with "H2"). iIntros (j y' tπ' _ _) "H". by rewrite Nat.add_succ_r.
  Qed.

  (** The node: the uniform slice place with the column unblocked, at the values
      [elem_set_ucur Kf y x] of the elements. *)
  Lemma slice_uniq_unblock_bown {iv: bool} {o v} bk m {𝔅 𝔄} (Kf: pctx (uniq_borₛ 𝔅) 𝔄) (ty: type 𝔅) α β ζm
      (ys: list (~~𝔄)) q tπ d g tid l :
    pctx_fields Kf →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ [†α] -∗ ⧖(S d `max` g) -∗
    ltype_obownb bk o false v iv (SliceLty (pctx_plug Kf (UniqLty (UniqBlocked ty α) β))) m
      (lty_pat (SliceLty (pctx_plug Kf (UniqLty (UniqBlocked ty α) β))))
      (lty_rfn (SliceLty (pctx_plug Kf (UniqLty (UniqBlocked ty α) β))) ys ζm q) tπ d g tid l -∗
    lgopen m lazyE @[β] (λ G0, ∃ xs dn gn, ⌜length xs = length ys ∧ d ≤ dn ∧ g ≤ gn ∧ 1 ≤ dn⌝ ∗
      ⧖(dn `max` gn) ∗
      ▷ ([∗ list] j ↦ y; x ∈ ys; xs, (λ π, place_rfn_den (blk_rfn (uniq_bor_current (pctx_get Kf y)) ζm
        (false :: pctx_path Kf (fcode j ++ q))) π) :== (λ π, vπ x π)) ∗
      ([∗ list] x ∈ xs, ty.(ty_gho_own) x (dn - 1) gn tid) ∗
      (∀ dn' gn', ⌜dn ≤ dn' ∧ gn ≤ gn'⌝ -∗ ⧖(dn' `max` gn') -∗
        ([∗ list] x ∈ xs, ty.(ty_gho_own) x (dn' - 1) gn' tid) ={lazyE}=∗
        G0 ∗ ltype_obownb bk o false v iv (SliceLty (pctx_plug Kf (UniqLty (OfTy ty) β))) m
          (lty_pat (SliceLty (pctx_plug Kf (UniqLty (OfTy ty) β))))
          (lty_rfn (SliceLty (pctx_plug Kf (UniqLty (OfTy ty) β))) (zip_with (elem_set_ucur Kf) ys xs) ζm q)
          tπ dn' gn' tid l))%I.
  Proof.
    iIntros (HK) "#LFT #PROPH #UNIQ #†α #⧖ H". cbn [ltype_obownb lty_pat lty_rfn].
    rewrite /slice_bnode /elems_bnode /pat_nth /=.
    iDestruct "H" as (tπs Ht) "H". rewrite big_sepL2_imap_l'.
    iDestruct (elems_uniq_unblock_open bk m Kf ty α β ζm q 0 ys tπs d g tid l (syn_bsize 𝔄)
      with "LFT PROPH UNIQ †α ⧖ [H]") as "O"; [done|..].
    { iApply (big_sepL2_mono with "H"). iIntros (j y tπ' _ _) "H". iExact "H". }
    iApply (lgopen_mono with "[] O"). iIntros (G0) "(%xs & %dn & %gn & %Hl & ⧖' & Eqz & Gho & Cl) !>".
    iExists xs, dn, gn. iFrame "⧖' Eqz Gho". iSplit; [done|].
    iIntros (dn' gn' Hd') "⧖'' Gho". iMod ("Cl" with "[//] ⧖'' Gho") as "[$ H]".
    iModIntro. iExists tπs. iSplit; [done|]. rewrite big_sepL2_imap_l'.
    iApply (big_sepL2_mono with "H"). iIntros (j y tπ' _ _) "H". iExact "H".
  Qed.

  Lemma lty_wfg_slice_ucol_unblock s {𝔄 𝔇} (Kf: pctx (uniq_borₛ 𝔇) 𝔄) (ty: type 𝔇) α β :
    pctx_fields Kf →
    lty_wfg s (SliceLty (pctx_plug Kf (UniqLty (UniqBlocked ty α) β))) →
    lty_wfg s (SliceLty (pctx_plug Kf (UniqLty (OfTy ty) β))).
  Proof.
    intros HK. cbn [lty_wfg]. intros (H1 & H2 & H3 & Hs & Hw & Hc).
    split_and!; try done.
    - change (UniqLty (OfTy ty) β) with (pctx_plug (PUniq β PHole) (OfTy ty)).
      change (UniqLty (UniqBlocked ty α) β) with (pctx_plug (PUniq β PHole) (UniqBlocked ty α)) in Hw.
      rewrite -pctx_plug_app. rewrite -pctx_plug_app in Hw.
      eapply (lty_wfg_plug_change _ _ (UniqBlocked ty α)); [done|exact Hw|].
      eapply (lty_wfg_leaf _ (UniqBlocked ty α)); [done|done|]. by eapply lty_wfg_plug.
    - eapply lty_colok_plug_fields; [done| |exact Hc]. done.
  Qed.

  (** ** The rule *)

  (** The column unblock at the whole referent of a unique borrow of a slice: after [α], the
      referent of the unique borrow (at [β]) at the position [Kf] of every element is given back:
      the borrows of all the elements are opened at once at [β], their blocked bodies folded back;
      each element's referent at the denotation of the refinement of its blocked leaf
      ([place_rfn_den] of [blk_rfn]): the final value of the reborrow of a real lender, the current
      value of the other elements. The equalizers become observations with the tokens of the
      dependencies of the new values, from a share of all the referents at a fresh lifetime
      ([share_guarded_list]). *)
  Lemma unblock_tctx_vplace_slice_ucol {𝔄 𝔅 𝔇 𝔄l 𝔄l'} `{!Sized 𝔄} p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Kf: pctx (uniq_borₛ 𝔇) 𝔄) (ty: type 𝔇) α β
      (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
    pctx_fields Kf → pctx_hnsl K → is_Some (pctx_uend K) →
    lctx_lft_alive E L (pctx_lft K ⊓ ty_lft ty) → lctx_lft_alive E L β → unblock_tctx E L α T T' f →
    unblock_tctx E L α (p ◁ₗ pctx_plug K (SliceLty (pctx_plug Kf (UniqLty (UniqBlocked ty α) β))) +:: T)
      (p ◁ₗ pctx_plug K (SliceLty (pctx_plug Kf (UniqLty (OfTy ty) β))) +:: T')
      (λ π '(x -:: xl), λ '(x' -:: xl'), x'.2 = x.2 ∧
        (∃ zs, length zs = length (pctx_get K x.1) ∧
          x'.1 = pctx_set K x.1 (zip_with (elem_set_ucur Kf) (pctx_get K x.1) zs) ∧
          ∀ j y z, pctx_get K x.1 !! j = Some y → zs !! j = Some z →
            vπ z π = place_rfn_den (blk_rfn (uniq_bor_current (pctx_get Kf y)) x.2
              (false :: pctx_path Kf (fcode j ++ pctx_vpath K))) π) ∧
        f π xl xl').
  Proof.
    iIntros (HKf Hh [κu Hu] Alv0 Alvβ Un G tid [x xl] ?)
      "#LFT #LCNT #TIME #PROPH #UNIQ #E #L G #†α /=[(%v & %Hp & Own) T]".
    destruct x as [x₀ ζm].
    set lt := SliceLty (pctx_plug Kf (UniqLty (UniqBlocked ty α) β)).
    set lt' := SliceLty (pctx_plug Kf (UniqLty (OfTy ty) β)).
    have ? := pctx_fields_noshr Kf HKf.
    have Alv := lctx_lft_alive_intersect _ _ _ _ Alv0 Alvβ.
    iEval (rewrite vplace_own_open) in "Own". iDestruct "Own" as (Hwf D) "(#⧖0 & ⧗ & Own)".
    have Hfold : lty_fold lt' = lty_fold lt.
    { subst lt lt'. cbn [lty_fold]. f_equal. by apply lty_fold_plug_eq'. }
    have Hwf' : lty_wf (pctx_plug K lt').
    { eapply lty_wf_plug_change; [exact Hwf| |exact Hfold].
      apply (lty_wfg_slice_ucol_unblock _ Kf ty α β); [done|]. exact (lty_wf_plug K lt Hwf). }
    have Hnr : lty_vnrc (pctx_plug K lt) = lty_vnrc (pctx_plug K lt') + S (pctx_vne K + pctx_vnmm K + 1).
    { rewrite !lty_vnrc_plug. cbn [lty_num_receipts].
      have := lty_ncol_plug_fields_eq Kf (UniqLty (UniqBlocked ty α) β) (UniqLty (OfTy ty) β)
        (pctx_vne K) (pctx_vnmm K) HKf.
      simpl. lia. }
    rewrite Hnr. iDestruct (cumulative_time_receipt_sep with "⧗") as "[⧗r ⧗]".
    have Hne : 1 ≤ pctx_vne K.
    { destruct (decide (pctx_vne K = 0)) as [Hz|Hz]; [|lia]. exfalso.
      by apply (pctx_uend_ulfts_ne K κu Hu), pctx_vne_ulfts. }
    iDestruct (cumulative_time_receipt_mono (1 + (1 + (1 + (pctx_vne K - 1)))) with "⧗") as "⧗"; [lia|].
    iDestruct (cumulative_time_receipt_sep with "⧗") as "[⧗1 ⧗]".
    iDestruct (cumulative_time_receipt_sep with "⧗") as "[⧗c ⧗]".
    iDestruct (cumulative_time_receipt_sep with "⧗") as "[⧗d ⧗e]".
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗1 ⧖0") as "[_ £]"; [solve_ndisj|].
    iDestruct (lc_weaken (pctx_vacc_cred K D + 1 + 1 + 1) with "£") as "[[£a £g] £e]";
      [have := pctx_vacc_cred_le K D; rewrite /advance_credits; nia|].
    have Hdl : pctx_dlev K ≤ pctx_hmode K 0 + pctx_vne K + 1 by apply pctx_vhmode_ne_ge.
    have Hhm : pctx_hmode K 0 = 0 by apply (pctx_hmode_uend K κu).
    have Hdl1 : 1 ≤ pctx_dlev K by apply pctx_vroot_dlev.
    leaf_open "L" with "G" as "[L1 back]"; [set_solver|].
    iDestruct (Alv with "LCNT L1 E") as "#Lα". iMod ("back" with "L1") as "G".
    iMod (fractional.frac_split_guard_in_half with "G L") as (γ1) "[GT [GP [#GhT #BackT]]]";
      [solve_ndisj|].
    iMod (Un with "LFT LCNT TIME PROPH UNIQ E GhT GT †α T") as (dT xl') "[#⧖T ToT']".
    iMod (fractional.frac_split_guard_in_half NllftG (fractional.half γ1) (fractional.half γ1)
      with "GP []") as (γ2) "[H1 [H2 [#Gh2 #Back2]]]"; [solve_ndisj|iApply guards_refl|].
    iAssert (fractional.half γ2 &&{↑NllftG}&&> @[pctx_lft K ⊓ ty_lft ty])%I as "#Hk".
    { iApply (guards_transitive with "Gh2"). iApply (guards_transitive with "GhT").
      iApply (guards_transitive with "Lα"). iApply llftl_intersect_incl_l. }
    iAssert (fractional.half γ2 &&{↑NllftG}&&> @[pctx_lft K])%I as "#Hu".
    { iApply (guards_transitive with "Hk"). iApply llftl_intersect_incl_l. }
    iAssert (fractional.half γ2 &&{↑NllftG}&&> @[ty_lft ty])%I as "#Hty".
    { iApply (guards_transitive with "Hk"). iApply llftl_intersect_incl_r. }
    iAssert (fractional.half γ2 &&{↑NllftG}&&> @[β])%I as "#Hβ".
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
    iDestruct (slice_uniq_unblock_bown [] 0 Kf ty α β ζm (pctx_get K x₀) (pctx_vpath K) _ dh gh tid _ HKf
      with "LFT PROPH UNIQ †α [] Hb") as "O".
    { iApply (persistent_time_receipt_mono with "⧖0"). lia. }
    iMod (fractional.frac_split_guard_in_half NllftG (fractional.half γ2) (fractional.half γ2)
      with "H2 []") as (γ3) "[H2 [H3 [#Gh3 #Back3]]]"; [solve_ndisj|iApply guards_refl|].
    iDestruct (guards_transitive with "Gh3 Hβ") as "#H3β".
    iDestruct (guards_transitive with "Gh3 Hty") as "#H3ty".
    iMod lc_zero as "£0".
    iMod (lgopen_run with "H3β H2 £0 £g O")
      as "(%xs & %dn & %gn & (%Hl & %Hd' & %Hg' & %H1d) & #⧖1 & Eqz & Gs & ClE)"; [solve_ndisj|].
    iMod (lc_fupd_elim_later with "£e Eqz") as "Eqz".
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗c ⧖1") as "[#⧖1' £s]";
      [solve_ndisj|].
    iMod (share_guarded_list ty ⊤ xs (λ z, z) (dn - 1) gn tid (fractional.half γ3) (dn `max` gn)
      (⟨π, ∀ j y z, pctx_get K x₀ !! j = Some y → xs !! j = Some z →
        place_rfn_den (blk_rfn (uniq_bor_current (pctx_get Kf y)) ζm
          (false :: pctx_path Kf (fcode j ++ pctx_vpath K))) π = vπ z π⟩)%I
      with "LFT H3ty H3 £s Gs [Eqz]") as "(H3 & #Obs1 & Gs)"; [solve_ndisj|lia|lia| |].
    { iIntros (G0 n ζL) "#Gt £ Ws G0".
      iApply (proph_eqzs_use_guarded ⊤ (↑NllftG) n G0 (pctx_get K x₀) xs
        (λ j y π, place_rfn_den (blk_rfn (uniq_bor_current (pctx_get Kf y)) ζm
          (false :: pctx_path Kf (fcode j ++ pctx_vpath K))) π)
        (λ z π, vπ z π) with "Gt £ Eqz Ws G0"); [apply prophN_sub_NllftG|solve_ndisj]. }
    iSpecialize ("ClE" $! dn gn with "[] ⧖1 Gs"); [iPureIntro; lia|].
    iMod (fupd_mask_mono with "ClE") as "[H2 Hb]"; [solve_ndisj|].
    iMod (fupd_mask_mono with "(Back3 H2 H3)") as "H2"; [solve_ndisj|].
    iMod (cumulative_persistent_time_receipt with "TIME ⧗d ⧖1'") as "#⧖1''"; [solve_ndisj|].
    iMod (cumulative_persistent_time_receipt with "TIME ⧗e ⧖1''") as "#⧖2"; [solve_ndisj|].
    set ys' := zip_with (elem_set_ucur Kf) (pctx_get K x₀) xs.
    set Dn := D `max` (pctx_vne K + (0 + S dn) `max` gn).
    iCombine "⧖0 ⧖2" as "⧖D".
    iMod ("Cl" $! lt' (lty_rfn lt' ys' ζm (pctx_vpath K)) dn gn Dn tπ
      with "[%] [//] [%] [//] [%] [%] [%] [%] [%] [%] [%] [] [] [⧖D] G' P [Hb]") as "(Own & H1)".
    { apply lty_hok_hole_of_wf; [apply _|]. by apply lty_wf_plug. }
    { exact Hfold. }
    { intros ζl. subst lt lt'. cbn [lty_rfn prfn_rsv]. rewrite !Forall_lookup. intros Hr0 j r' Hj.
      rewrite list_lookup_imap in Hj. apply fmap_Some in Hj as (y' & Hy' & ->).
      rewrite /ys' lookup_zip_with in Hy'. apply bind_Some in Hy' as (y & Hy & Hy').
      apply bind_Some in Hy' as (z & Hz & [= <-]).
      have Hr := Hr0 j (lty_rfn (pctx_plug Kf (UniqLty (UniqBlocked ty α) β)) y ζm (fcode j ++ pctx_vpath K)).
      rewrite list_lookup_imap Hy in Hr. specialize (Hr eq_refl).
      rewrite !lty_rfn_plug in Hr |- *. rewrite /elem_set_ucur.
      rewrite pctx_get_set; [|by apply pctx_fields_in]. rewrite pctx_rfn_set; [|by apply pctx_fields_in].
      revert Hr. apply pctx_rfn_rsv_mono; [by apply pctx_fields_swf| |done|].
      - exact (rshape_ok_fit _ _ (lty_rfn_lshape (UniqLty (UniqBlocked ty α) β) (pctx_get Kf y) ζm
          (pctx_path Kf (fcode j ++ pctx_vpath K)))).
      - cbn [lty_rfn prfn_rsv]. rewrite ?uniq_bor_thin_ptr_set ?uniq_bor_ξi_set ?uniq_bor_current_set.
        intros [_ Hd]. split; [apply prfn_rsv_in|]. rewrite !prfn_wit_inl in Hd |- *.
        rewrite blk_rfn_wit in Hd. by eapply uniq_prvar_dep_irrel. }
    { rewrite !lty_rfn_pmeta //. rewrite /ys' /= length_zip_with Hl Nat.min_id //. }
    { apply lty_rok_rfn. }
    { apply lty_rfn_lshape. }
    { rewrite /Dn. lia. }
    { by rewrite /hole_ok (pctx_kind_uniq K κu 0 x₀ Hu). }
    { rewrite /hole_rxok (proj2 (pctx_uend_xseen K κu Hu)). by intros []. }
    { iApply proph_obs_true=> π. rewrite !lty_rfn_sem_sshape //. rewrite /ys' length_zip_with Hl Nat.min_id //. }
    { iLeft. iPureIntro. subst lt lt'. cbn [lty_pat].
      rewrite !pat_blk_lfts_struct !pat_okeys_struct /= !app_nil_r !lty_pat_plug.
      split; [apply pat_blk_lfts_plug_mono; set_solver|].
      rewrite (pat_okeys_plug Kf (lty_pat (UniqLty (OfTy ty) β))) //
        (pat_okeys_plug Kf (lty_pat (UniqLty (UniqBlocked ty α) β))) //; set_solver. }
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
    split; [done|]. split; [|done]. exists xs. split; [done|]. split; [done|].
    intros j y z Hy Hz. symmetry. by apply (Ho j y z).
  Qed.

  (** ** The rule in [Owned] mode *)

  Lemma pctx_ne_nmm_dlev {𝔅 𝔄} (K: pctx 𝔅 𝔄) e mm :
    pctx_ne K e mm + pctx_nmm K e mm = e + mm + pctx_dlev K.
  Proof. induction K in e, mm |- *; simpl; rewrite ?IHK; lia. Qed.

  (** The levels of a place rooted at a value: at most one more than the receipts counted by
      [pctx_vne] and [pctx_vnmm] (the root box is not counted). *)
  Lemma pctx_dlev_vne_vnmm {𝔅 𝔄} (K: pctx 𝔅 𝔄) : pctx_dlev K ≤ pctx_vne K + pctx_vnmm K + 1.
  Proof.
    have H := pctx_ne_nmm_dlev K 0 0.
    destruct K; rewrite /pctx_vne /pctx_vnmm; simpl in *; try lia.
    match goal with |- context [pctx_ne ?K' 0 0] => have := pctx_ne_nmm_dlev K' 0 0 end. lia.
  Qed.

  (** The masks of the elements do not change at the unblock: those of the nodes of unique borrows
      are empty. *)
  Lemma prfn_bmask_slice_ucol {𝔅 𝔄} (Kf: pctx (uniq_borₛ 𝔅) 𝔄) (ty: type 𝔅) α β ys xs ζm q n π :
    pctx_fields Kf → length xs = length ys →
    prfn_bmask (lty_rfn (SliceLty (pctx_plug Kf (UniqLty (OfTy ty) β))) (zip_with (elem_set_ucur Kf) ys xs)
      ζm q) n π =
    prfn_bmask (lty_rfn (SliceLty (pctx_plug Kf (UniqLty (UniqBlocked ty α) β))) ys ζm q) n π.
  Proof.
    intros HK Hl. have ? := pctx_fields_noshr Kf HK. cbn [lty_rfn prfn_bmask]. f_equal.
    apply list_eq=> j. rewrite !list_lookup_imap lookup_zip_with.
    destruct (ys !! j) as [y|] eqn:Hy; simpl; [|done].
    destruct (xs !! j) as [x|] eqn:Hx; simpl.
    - do 2 f_equal.
      rewrite !lty_rfn_plug /elem_set_ucur pctx_get_set; [|by apply pctx_fields_in].
      rewrite pctx_rfn_set; [|by apply pctx_fields_in].
      apply (prfn_bmask_pctx_fields Kf y ζm _ _ _ HK); [done|]. intros ? ?. done.
    - exfalso. apply lookup_ge_None in Hx. apply lookup_lt_Some in Hy. lia.
  Qed.

  (** The column unblock of [unblock_tctx_vplace_slice_ucol] in [Owned] mode, at the whole pointee
      of a box (also the tail of a struct there, or a split part: [pctx_box_tail K]): the bodies of
      the elements' borrows are under the [mh] laters of the mode, stripped at once by one [£mh]
      ([lgopen]); the byte tree does not change (the bytes of an element's borrow are its
      pointer). *)
  Lemma unblock_tctx_vplace_slice_ucol_own {𝔄 𝔅 𝔇 𝔄l 𝔄l'} `{!Sized 𝔄} p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Kf: pctx (uniq_borₛ 𝔇) 𝔄) (ty: type 𝔇) α β
      (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
    pctx_fields Kf → pctx_hnsl K → pctx_box_tail K = true →
    lctx_lft_alive E L (pctx_lft K ⊓ ty_lft ty) → lctx_lft_alive E L β → unblock_tctx E L α T T' f →
    unblock_tctx E L α (p ◁ₗ pctx_plug K (SliceLty (pctx_plug Kf (UniqLty (UniqBlocked ty α) β))) +:: T)
      (p ◁ₗ pctx_plug K (SliceLty (pctx_plug Kf (UniqLty (OfTy ty) β))) +:: T')
      (λ π '(x -:: xl), λ '(x' -:: xl'), x'.2 = x.2 ∧
        (∃ zs, length zs = length (pctx_get K x.1) ∧
          x'.1 = pctx_set K x.1 (zip_with (elem_set_ucur Kf) (pctx_get K x.1) zs) ∧
          ∀ j y z, pctx_get K x.1 !! j = Some y → zs !! j = Some z →
            vπ z π = place_rfn_den (blk_rfn (uniq_bor_current (pctx_get Kf y)) x.2
              (false :: pctx_path Kf (fcode j ++ pctx_vpath K))) π) ∧
        f π xl xl').
  Proof.
    iIntros (HKf Hh Hbw Alv0 Alvβ Un G tid [x xl] ?)
      "#LFT #LCNT #TIME #PROPH #UNIQ #E #L G #†α /=[(%v & %Hp & Own) T]".
    destruct x as [x₀ ζm].
    have Hu := pctx_box_tail_uend K Hbw.
    set lt := SliceLty (pctx_plug Kf (UniqLty (UniqBlocked ty α) β)).
    set lt' := SliceLty (pctx_plug Kf (UniqLty (OfTy ty) β)).
    have ? := pctx_fields_noshr Kf HKf.
    have Alv := lctx_lft_alive_intersect _ _ _ _ Alv0 Alvβ.
    iEval (rewrite vplace_own_open) in "Own". iDestruct "Own" as (Hwf D) "(#⧖0 & ⧗ & Own)".
    have Hfold : lty_fold lt' = lty_fold lt.
    { subst lt lt'. cbn [lty_fold]. f_equal. by apply lty_fold_plug_eq'. }
    have Hwf' : lty_wf (pctx_plug K lt').
    { eapply lty_wf_plug_change; [exact Hwf| |exact Hfold].
      apply (lty_wfg_slice_ucol_unblock _ Kf ty α β); [done|]. exact (lty_wf_plug K lt Hwf). }
    have Hnr : lty_vnrc (pctx_plug K lt) = lty_vnrc (pctx_plug K lt') + S (pctx_vne K + pctx_vnmm K + 1).
    { rewrite !lty_vnrc_plug. cbn [lty_num_receipts].
      have := lty_ncol_plug_fields_eq Kf (UniqLty (UniqBlocked ty α) β) (UniqLty (OfTy ty) β)
        (pctx_vne K) (pctx_vnmm K) HKf.
      simpl. lia. }
    set mh := pctx_hmode K 0.
    have Hmd : mh ≤ pctx_dlev K by have := pctx_hmode_le K 0; lia.
    have Hdl : pctx_dlev K ≤ pctx_vne K + pctx_vnmm K + 1 by apply pctx_dlev_vne_vnmm.
    have Hdl1 : 1 ≤ pctx_dlev K by apply pctx_vroot_dlev.
    rewrite Hnr. iDestruct (cumulative_time_receipt_sep with "⧗") as "[⧗r ⧗]".
    iDestruct (cumulative_time_receipt_mono (1 + (1 + (pctx_vne K + pctx_vnmm K))) with "⧗") as "⧗"; [lia|].
    iDestruct (cumulative_time_receipt_sep with "⧗") as "[⧗1 ⧗]".
    iDestruct (cumulative_time_receipt_sep with "⧗") as "[⧗c ⧗e]".
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗1 ⧖0") as "[_ £]"; [solve_ndisj|].
    have Hvc := pctx_vacc_cred_le K D.
    iDestruct (lc_weaken (pctx_vacc_cred K D + (advance_credits D - pctx_vacc_cred K D)) with "£")
      as "[£a £r]"; [rewrite /advance_credits; lia|].
    leaf_open "L" with "G" as "[L1 back]"; [set_solver|].
    iDestruct (Alv with "LCNT L1 E") as "#Lα". iMod ("back" with "L1") as "G".
    iMod (fractional.frac_split_guard_in_half with "G L") as (γ1) "[GT [GP [#GhT #BackT]]]";
      [solve_ndisj|].
    iMod (Un with "LFT LCNT TIME PROPH UNIQ E GhT GT †α T") as (dT xl') "[#⧖T ToT']".
    iMod (fractional.frac_split_guard_in_half NllftG (fractional.half γ1) (fractional.half γ1)
      with "GP []") as (γ2) "[H1 [H2 [#Gh2 #Back2]]]"; [solve_ndisj|iApply guards_refl|].
    iAssert (fractional.half γ2 &&{↑NllftG}&&> @[pctx_lft K ⊓ ty_lft ty])%I as "#Hk".
    { iApply (guards_transitive with "Gh2"). iApply (guards_transitive with "GhT").
      iApply (guards_transitive with "Lα"). iApply llftl_intersect_incl_l. }
    iAssert (fractional.half γ2 &&{↑NllftG}&&> @[pctx_lft K])%I as "#Hu".
    { iApply (guards_transitive with "Hk"). iApply llftl_intersect_incl_l. }
    iAssert (fractional.half γ2 &&{↑NllftG}&&> @[ty_lft ty])%I as "#Hty".
    { iApply (guards_transitive with "Hk"). iApply llftl_intersect_incl_r. }
    iAssert (fractional.half γ2 &&{↑NllftG}&&> @[β])%I as "#Hβ".
    { iApply (guards_transitive with "Gh2"). iApply (guards_transitive with "GhT").
      iApply (guards_transitive with "Lα"). iApply llftl_intersect_incl_r. }
    have Hpm : prfn_pmeta (lty_rfn lt (pctx_get K x₀) ζm (pctx_vpath K)) = syn_pmeta (pctx_get K x₀).
    { by apply lty_rfn_pmeta, (lty_pmok_of_wf K lt Hwf). }
    iMod (vroot_xbacc_gen K lt with "LFT PROPH UNIQ Hu H1 £a Own")
      as (G' dh gh tπh bkh bss) "(% & G' & #G'G & -> & %Hdh & %Hagr & #(_ & %Hbk & _) & Hb & P & #UI & Cl)";
      [done|done|solve_ndisj|exact Hpm|solve_lshape|..].
    { intros _ Hx. by rewrite (pctx_box_tail_xseen K Hbw) in Hx. }
    have -> : bkh = [] by apply Hbk.
    destruct Hdh as (Hdh & Hgh & Hin).
    iDestruct (lc_weaken (mh + 1 + 1) with "£r") as "[[£m £g] £e]"; [rewrite /advance_credits; nia|].
    iEval (rewrite (pctx_kind_owned K) //) in "Hb".
    iEval (rewrite /pctx_vbcloser /pctx_vbcloser_gen (pctx_kind_owned K) //) in "Cl".
    iEval (cbn [hole_bown]) in "Hb".
    iDestruct (slice_uniq_unblock_bown [] mh Kf ty α β ζm (pctx_get K x₀) (pctx_vpath K) _ dh gh tid _ HKf
      with "LFT PROPH UNIQ †α [] Hb") as "O".
    { iApply (persistent_time_receipt_mono with "⧖0"). lia. }
    iMod (fractional.frac_split_guard_in_half NllftG (fractional.half γ2) (fractional.half γ2)
      with "H2 []") as (γ3) "[H2 [H3 [#Gh3 #Back3]]]"; [solve_ndisj|iApply guards_refl|].
    iDestruct (guards_transitive with "Gh3 Hβ") as "#H3β".
    iDestruct (guards_transitive with "Gh3 Hty") as "#H3ty".
    iMod (lgopen_run with "H3β H2 £m £g O")
      as "(%xs & %dn & %gn & (%Hl & %Hd' & %Hg' & %H1d) & #⧖1 & Eqz & Gs & ClE)"; [solve_ndisj|].
    iMod (lc_fupd_elim_later with "£e Eqz") as "Eqz".
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗c ⧖1") as "[#⧖1' £s]";
      [solve_ndisj|].
    iMod (share_guarded_list ty ⊤ xs (λ z, z) (dn - 1) gn tid (fractional.half γ3) (dn `max` gn)
      (⟨π, ∀ j y z, pctx_get K x₀ !! j = Some y → xs !! j = Some z →
        place_rfn_den (blk_rfn (uniq_bor_current (pctx_get Kf y)) ζm
          (false :: pctx_path Kf (fcode j ++ pctx_vpath K))) π = vπ z π⟩)%I
      with "LFT H3ty H3 £s Gs [Eqz]") as "(H3 & #Obs1 & Gs)"; [solve_ndisj|lia|lia| |].
    { iIntros (G0 n ζL) "#Gt £ Ws G0".
      iApply (proph_eqzs_use_guarded ⊤ (↑NllftG) n G0 (pctx_get K x₀) xs
        (λ j y π, place_rfn_den (blk_rfn (uniq_bor_current (pctx_get Kf y)) ζm
          (false :: pctx_path Kf (fcode j ++ pctx_vpath K))) π)
        (λ z π, vπ z π) with "Gt £ Eqz Ws G0"); [apply prophN_sub_NllftG|solve_ndisj]. }
    iSpecialize ("ClE" $! dn gn with "[] ⧖1 Gs"); [iPureIntro; lia|].
    iMod (fupd_mask_mono with "ClE") as "[H2 Hb]"; [solve_ndisj|].
    iMod (fupd_mask_mono with "(Back3 H2 H3)") as "H2"; [solve_ndisj|].
    iMod (cumulative_persistent_time_receipt with "TIME ⧗e ⧖1'") as "#⧖2"; [solve_ndisj|].
    set ys' := zip_with (elem_set_ucur Kf) (pctx_get K x₀) xs.
    set Dn := D `max` (pctx_vne K + pctx_vnmm K + (dn `max` gn + 1)).
    iCombine "⧖0 ⧖2" as "⧖D".
    iMod ("Cl" $! lt' (lty_rfn lt' ys' ζm (pctx_vpath K)) dn gn Dn [] 1%Qp True%I None tπh
      with "[%] [%] [//] [%] [%] [%] [%] [%] [%] [%] [] [] [⧖D] G' P [] [Hb]") as "(Own & H1 & _)".
    { apply lty_hok_hole_of_wf; [apply _|]. by apply lty_wf_plug. }
    { exact Hfold. }
    { intros ζl. rewrite app_nil_r. subst lt lt'. cbn [lty_rfn prfn_rsv]. rewrite !Forall_lookup.
      intros Hr0 j r' Hj.
      rewrite list_lookup_imap in Hj. apply fmap_Some in Hj as (y' & Hy' & ->).
      rewrite /ys' lookup_zip_with in Hy'. apply bind_Some in Hy' as (y & Hy & Hy').
      apply bind_Some in Hy' as (z & Hz & [= <-]).
      have Hr := Hr0 j (lty_rfn (pctx_plug Kf (UniqLty (UniqBlocked ty α) β)) y ζm (fcode j ++ pctx_vpath K)).
      rewrite list_lookup_imap Hy in Hr. specialize (Hr eq_refl).
      rewrite !lty_rfn_plug in Hr |- *. rewrite /elem_set_ucur.
      rewrite pctx_get_set; [|by apply pctx_fields_in]. rewrite pctx_rfn_set; [|by apply pctx_fields_in].
      revert Hr. apply pctx_rfn_rsv_mono; [by apply pctx_fields_swf| |done|].
      - exact (rshape_ok_fit _ _ (lty_rfn_lshape (UniqLty (UniqBlocked ty α) β) (pctx_get Kf y) ζm
          (pctx_path Kf (fcode j ++ pctx_vpath K)))).
      - cbn [lty_rfn prfn_rsv]. rewrite ?uniq_bor_thin_ptr_set ?uniq_bor_ξi_set ?uniq_bor_current_set.
        intros [_ Hd]. split; [apply prfn_rsv_in|]. rewrite !prfn_wit_inl in Hd |- *.
        rewrite blk_rfn_wit in Hd. by eapply uniq_prvar_dep_irrel. }
    { rewrite !lty_rfn_pmeta //. rewrite /ys' /= length_zip_with Hl Nat.min_id //. }
    { apply lty_rok_rfn. }
    { apply lty_rfn_lshape. }
    { rewrite /Dn. lia. }
    { split; [|left; by apply pctx_box_tail_uexcl].
      apply hole_cond_same_bytes; [done| |apply hole_rpin_same].
      intros n π. by apply prfn_bmask_slice_ucol. }
    { intros Hx. by rewrite (pctx_box_tail_xseen K Hbw) in Hx. }
    { iApply proph_obs_true=> π. rewrite !lty_rfn_sem_sshape //. rewrite /ys' length_zip_with Hl Nat.min_id //. }
    { iLeft. iPureIntro. subst lt lt'. cbn [lty_pat].
      rewrite !pat_blk_lfts_struct !pat_okeys_struct /= !app_nil_r !lty_pat_plug.
      split; [apply pat_blk_lfts_plug_mono; set_solver|].
      rewrite (pat_okeys_plug Kf (lty_pat (UniqLty (OfTy ty) β))) //
        (pat_okeys_plug Kf (lty_pat (UniqLty (UniqBlocked ty α) β))) //; set_solver. }
    { iApply (persistent_time_receipt_mono with "⧖D"). rewrite /Dn. lia. }
    { done. }
    { iIntros "_ !>". iSplit; [|done]. cbn [hole_bown]. iExact "Hb". }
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
    split; [done|]. split; [|done]. exists xs. split; [done|]. split; [done|].
    intros j y z Hy Hz. symmetry. by apply (Ho j y z).
  Qed.

End slice_uniq_unblock.
