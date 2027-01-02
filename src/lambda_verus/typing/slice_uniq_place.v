(** * Places rooted at a unique borrow of a slice

A unique borrow of a slice [&uniq{κ} (slice_ty ty)] is a place [p ◁ₗ{κ} SliceLty (OfTy ty)] rooted at
its value, a fat pointer ([type_uniq_slice_to_vplace_instr], [type_vplace_slice_to_uniq_instr]):
the referent is the compound place of the slice node, in the body of the borrow, at the fixed
length of the borrow (the metadata of the body, [cpd_meta]). The slice place is split and its
parts converted as at any slice-typed hole ([type_vplace_slice_split_path_instr] and the
following rules of [place_proj_cases.v], at [K = PUniq κ PHole], through
[uniq_hole_conv_slice]). The generic place rules then reach an element through
[PUniq κ (PConcatR _ (PConcatL (PElem _ PHole) _ _) _)].
See [design_docs/layout-meta-and-slices.md], §10. *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export place_slice_uniq slice place_read.
From lrust.typing Require Import type_context programs lft_contexts uniq_util uniq_bor own bytes_layout
  value_ctx int.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

Section slice_uniq_place.
  Context `{!typeG Σ}.

  (** ** The referent of a slice borrow and the slice place of its elements *)

  Lemma lty_rfn_slice_rsv {𝔄} (ty: type 𝔄) xs ζm q ζl :
    prfn_rsv (lty_rfn (SliceLty (OfTy ty)) xs ζm q) ζl.
  Proof. rewrite lty_rfn_slice_ofty. apply Forall_fmap, Forall_forall=> x _ /=. apply prfn_rsv_in. Qed.

  Lemma lty_rfn_slice_wit {𝔄} (ty: type 𝔄) xs ζm q :
    prfn_wit (lty_rfn (SliceLty (OfTy ty)) xs ζm q) = xs.
  Proof.
    rewrite lty_rfn_slice_ofty /= -list_fmap_compose. etrans; [|apply list_fmap_id].
    apply list_fmap_ext=> ???. apply prfn_wit_in.
  Qed.

  Lemma lty_rfn_slice_den {𝔄} (ty: type 𝔄) xs ζm q π :
    prfn_den (lty_rfn (SliceLty (OfTy ty)) xs ζm q) π = vπ xs π.
  Proof.
    rewrite lty_rfn_slice_ofty /= -list_fmap_compose. apply list_fmap_ext=> ???. by rewrite /= prfn_den_in.
  Qed.

  (** The same at the byte-indexed interpretation, at exact bytes. *)
  Lemma ltype_bown_slice {iv: bool} {o 𝔄} (ty: type 𝔄) m xs ζm q bπ d g tid l :
    ltype_obown o false false iv (SliceLty (OfTy ty)) m (lty_pat (SliceLty (OfTy ty))) (lty_rfn (SliceLty (OfTy ty)) xs ζm q)
      bπ d g tid l ⊣⊢
    ∃ bπs, ⌜∀ π, bπ π = elems_tree bπs π⌝ ∗
      [∗ list] j ↦ x; bπ' ∈ xs; bπs,
        bleaf (leaf_bown false m ty PatLeaf) (inl (PlaceIn x)) bπ' d g tid
          (l +ₗ (j * syn_bsize 𝔄)%nat).
  Proof. rewrite lty_rfn_slice_ofty /= /slice_bnode /elems_bnode. by setoid_rewrite big_sepL2_fmap_l. Qed.

  Lemma slice_ofty_bown_l {iv: bool} {o 𝔄} `{!Sized 𝔄} (ty: type 𝔄) xs ζm q fbs d g tid l :
    ArrayLen (length xs) →
    ty_gho_own (slice_ty ty) xs d g tid ∗ vbytes_frz (slice_ty ty) l xs fbs ⊢
    ltype_obown o false false iv (SliceLty (OfTy ty)) 0 (lty_pat (SliceLty (OfTy ty)))
      (lty_rfn (SliceLty (OfTy ty)) xs ζm q) (λ _, bt_leaf fbs) d g tid l.
  Proof.
    intros ?. rewrite ltype_bown_slice vbytes_frz_slice_elems.
    iIntros "[Gho (%fbss & -> & Bs & _)]".
    iExists ((λ fb, λ _: proph_asn, bt_leaf fb) <$> fbss). iSplit.
    { iPureIntro. intros π.
      by rewrite /elems_tree -list_fmap_compose (list_fmap_ext _ bt_leaf) // bt_concat_leaves. }
    iDestruct (big_sepL2_sep_sepL_l with "[$Gho $Bs]") as "H".
    rewrite big_sepL2_fmap_r. iApply (big_sepL2_mono with "H").
    iIntros (j x fb _ _) "[G B]". iExists (λ _, fb). iSplit; [done|].
    iExists x, fb. iFrame. by iPureIntro.
  Qed.

  Lemma slice_ofty_bown_r {iv: bool} {o 𝔄} `{!Sized 𝔄} (ty: type 𝔄) xs ζm q bπ d g tid l :
    ArrayLen (length xs) → thin_ptr_aligned l (syn_align 𝔄) →
    ltype_obown o false false iv (SliceLty (OfTy ty)) 0 (lty_pat (SliceLty (OfTy ty)))
      (lty_rfn (SliceLty (OfTy ty)) xs ζm q) bπ d g tid l ⊢
    ∃ fbs, ty_gho_own (slice_ty ty) xs d g tid ∗ vbytes_frz (slice_ty ty) l xs fbs.
  Proof.
    intros ? Hal. rewrite ltype_bown_slice. iIntros "(%bπs & _ & H)".
    iExists (concat ((λ bπ', bt_bytes (bπ' inhabitant)) <$> bπs)). rewrite vbytes_frz_slice_elems.
    iAssert ([∗ list] j ↦ x; fb ∈ xs; (λ bπ', bt_bytes (bπ' inhabitant)) <$> bπs,
      ty_gho_own ty x d g tid ∗ bytes_frz ty (l +ₗ (j * syn_bsize 𝔄)%nat) x fb)%I
      with "[H]" as "H".
    { rewrite big_sepL2_fmap_r. iApply (big_sepL2_mono with "H").
      iIntros (j x bπ' _ _) "(%bπl & %Ht & %x' & %fb & -> & %Hb & B & G)".
      rewrite (Ht inhabitant) /= (Hb inhabitant). iFrame. }
    rewrite big_sepL2_sep_sepL_l. iDestruct "H" as "[Gho B]". iFrame "Gho".
    iExists _. iSplit; [done|]. iFrame "B". by iApply struct_pad_array.
  Qed.

  (** ** A unique borrow of a slice and the place of its referent *)

  (** The value of a unique borrow of a slice is the place of its referent, the slice place of
      its elements: the body of the borrow is switched to the slice node ([cpd_unfold_uniq]).
      A step, for the cumulative time receipts of the root. *)
  (** The well-formedness of the conversions of a part of a slice place. *)
  Lemma lty_wfg_concats_conv {𝔄 𝔅} (Ks: pctx (sliceₛ 𝔄) 𝔅) (X X': lty (sliceₛ 𝔄)) s :
    lty_fold X' = lty_fold X → (∀ s, lty_wfg s X → lty_wfg s X') →
    lty_wfg s (pctx_plug Ks X) → lty_wfg s (pctx_plug Ks X').
  Proof.
    intros Hf H Hw. eapply lty_wfg_plug_change; [done|exact Hw|]. apply H, (lty_wfg_plug Ks _ _ Hw).
  Qed.

  (** The whole referent of the innermost unique borrow on the path is at a root position. *)
  Lemma pctx_gpos_uend {𝔅 𝔄} (K: pctx 𝔅 𝔄) κ s :
    pctx_uend K = Some κ → pctx_no_shr K → wp_view s = false →
    wp_uk (pctx_gpos K s) = URoot ∧ wp_part (pctx_gpos K s) = false ∧
    wp_res (pctx_gpos K s) = false ∧ wp_view (pctx_gpos K s) = false.
  Proof.
    induction K in s |- *; simpl; try done; intros Hu HK Hv;
      try (apply IHK; [done|done|by rewrite /= ?Hv]).
    destruct K; try (apply IHK; [done|done|by rewrite /= ?Hv]). by rewrite /= Hv.
  Qed.

  Lemma type_uniq_slice_to_vplace_instr {𝔄} `{!Sized 𝔄} E L I p κ (ty: type 𝔄) :
    lctx_lft_alive E L κ →
    typed_instr E L I +[p ◁ᵥ &uniq{κ} (slice_ty ty)] Skip
      (λ _, +[p ◁ₗ{κ} SliceLty (OfTy ty)]) (λ post '-[m], post -[(m, [])]).
  Proof.
    iIntros (Alv tid post mask iκs [m []]) "#LFT #LCNT #TIME #PROPH #UNIQ #E L I [T _] Obs".
    iDestruct (tctx_val_elim with "T") as (v Hp w D [-> Hw]) "(#⧖ & Gho)".
    destruct m as [[[[[l' xs] ξi] d'] g'] idx].
    rewrite -ty_val_eq in Hw. apply syn_val_uniq_bor_gen in Hw as (-> & Hl & Hn).
    iDestruct "Gho" as "(#Incl & %Hvr & Vp & %Hle' & Body)".
    have ? : ArrayLen (length xs) := slice_ty_vvalid_len _ _ _ Hvr.
    iDestruct (Alv with "LCNT L E") as "#Alv".
    iMod (llctx_interp_make_guarded with "L") as (γ) "[H1 [H2 [#Ghalf #Halfback]]]";
      [solve_ndisj|].
    set r := lty_rfn (SliceLty (OfTy ty)) xs [] [].
    iMod (cpd_unfold_uniq (SliceLty (OfTy ty)) κ ξi xs r d' g' tid l' ⊤ (fractional.half γ)
      with "LFT PROPH UNIQ [] H1 [Body]") as "[Own H1]";
      [done|done|done|by eexists|apply lty_rfn_slice_rsv|intros t π _ j e He; rewrite /r /= ?imap_place_in list_lookup_fmap in He; apply fmap_Some in He as [? [_ ->]]; apply prfn_bpins_t_in|apply lty_rfn_slice_den|
       by rewrite /prfn_pmeta lty_rfn_slice_wit|done| |solve_ndisj| | |].
    { iIntros (dd gg fbs) "H !>". rewrite (ltype_bown_nonleaf false (SliceLty (OfTy ty))) //.
      iExists _. iSplit; [iPureIntro; apply bt_agree_refl|]. by iApply slice_ofty_bown_l. }
    { iApply (guards_transitive with "Ghalf Alv"). }
    { rewrite /ltype_own /=. iExists xs, idx. iFrame. iPureIntro. by split. }
    iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
    iMod cumulative_time_receipt_0 as "⧗0".
    iApply (wp_cumulative_time_receipt_linear with "TIME ⧖"); [solve_ndisj|].
    iIntros "⧗". wp_seq.
    iExists -[((l', xs, ξi, d', g', idx), [])]. iFrame "L I Obs". iSplit; [|done].
    iExists _. iSplit; [done|]. iSplit; [iPureIntro; solve_lty_wf|].
    iExists D. iFrame "⧖ ⧗0". iExists D, D. iSplit; [done|].
    iSplit; [iPureIntro; by rewrite /prfn_pmeta lty_rfn_slice_wit|].
    iSplit; [iPureIntro; by rewrite lty_rfn_slice_wit|]. iSplitL "Vp"; [by rewrite lty_rfn_slice_wit|].
    iSplitL "⧗".
    { iApply (cumulative_time_receipt_mono with "⧗"). lia. }
    iFrame "TIME Incl". iSplitR; [by rewrite /oincl /=|]. iExists d', g'. iSplit; [done|]. done.
  Qed.

  (** Back: the slice node is folded into the root bytes of the slice (at the fixed length of
      the borrow, [cpd_fold_uniq]), in a step (for the later credit). *)
  Lemma type_vplace_slice_to_uniq_instr {𝔄} `{!Sized 𝔄} E L I p κ (ty: type 𝔄) :
    lctx_lft_alive E L κ →
    typed_instr E L I +[p ◁ₗ{κ} SliceLty (OfTy ty)] Skip
      (λ _, +[p ◁ᵥ &uniq{κ} (slice_ty ty)])
      (λ post '-[x], λ mask π, ∀ (d g: nat) (idx: Idx), post -[uniq_bor_set_meta (𝔄:=sliceₛ 𝔄) x.1 d g idx] mask π).
  Proof.
    iIntros (Alv tid post mask iκs [[m ζm] []]) "#LFT #LCNT #TIME #PROPH #UNIQ #E L I [T _] Obs".
    destruct m as [[[[[l' xs] ξi] d0] g0] idx0].
    iDestruct "T" as (v Hp _ D)
      "(#⧖ & _ & %d & %g & %Hle & -> & %Hvr & #Vp & _ & _ & _ & #Incl & %d' & %g' & %Hle' & Own)".
    rewrite lty_rfn_slice_wit in Hvr. simpl in Hvr. iEval (rewrite lty_rfn_slice_wit) in "Vp".
    iDestruct (Alv with "LCNT L E") as "#Alv".
    iMod (llctx_interp_make_guarded with "L") as (γ) "[H1 [H2 [#Ghalf #Halfback]]]";
      [solve_ndisj|].
    iApply (wp_persistent_time_receipt with "TIME ⧖"); [solve_ndisj|]. iIntros "£ _".
    iDestruct (lc_weaken 1 with "£") as "£"; [rewrite /advance_credits; nia|].
    iMod (cpd_fold_uniq (SliceLty (OfTy ty)) κ ξi xs (lty_rfn (SliceLty (OfTy ty)) xs ζm []) d' g' tid l' (⊤∖↑advN)
      (fractional.half γ) with "LFT PROPH UNIQ [] [] H1 £ Own") as "[Own H1]";
      [done|by rewrite /prfn_pmeta lty_rfn_slice_wit| |solve_ndisj| | |].
    { iIntros (x₀ bπ dd gg (Hpm & Hpv & Hal)) "N !>".
      rewrite -Hpm /prfn_pmeta lty_rfn_slice_wit in Hpv.
      have ? : ArrayLen (length xs) by apply array_len_of_range.
      iEval (rewrite (ltype_bown_nonleaf false (SliceLty (OfTy ty))) //) in "N".
      iApply (slice_ofty_bown_r with "N"). move: Hal. by rewrite ty_align_eq syn_align_slice. }
    { iApply (guards_transitive with "Ghalf Alv"). }
    { iApply (guards_transitive with "[] Incl"). iApply (guards_transitive with "Ghalf Alv"). }
    rewrite /ltype_own /=. iDestruct "Own" as (? idx -> _) "Body".
    iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
    wp_seq. iExists -[(l', xs, ξi, d', g', idx)]. iFrame "L I".
    iSplitR "Obs"; [|iApply (proph_obs_impl with "Obs")=> π Hπ; apply (Hπ d' g' idx)].
    iSplit; [|done].
    iApply (tctx_val_intro tid p (&uniq{κ} (slice_ty ty)) (l', xs, ξi, d', g', idx) _ D
      with "⧖ [Body]"); [by rewrite /prfn_pmeta lty_rfn_slice_wit in Hp| |].
    { rewrite -ty_val_eq. apply syn_val_uniq_bor_gen. split; [done|].
      have := ptr_val_vvalid (slice_ty ty) l' xs Hvr. rewrite /ptr_val.
      case_decide; [|done]. case_match; [done|..]; case_decide; naive_solver. }
    iFrame "Incl Body Vp". iPureIntro. split; [done|lia].
  Qed.

  (** ** Changing the referent at the root of a unique borrow *)

  (** A conversion of the referent of a unique borrow (in [Uniq] mode), at any path [q], for
      one of the same value, consuming the facts [Q] of a context, under the precondition [P] (on
      the value of the referent, the blocking map, the path and the context), learning [R]. *)
  Definition uniq_hole_convm {𝔄 ℭl} (κ: lft) (lt lt': lty 𝔄)
      (Q: plist (~~) ℭl → Prop) (P: ~~𝔄 → blk_map → lpath → plist (~~) ℭl → Prop) (R: Prop) : Prop :=
    lty_uok URoot lt' →
    ∀ xl (x: ~~𝔄) ζm q ξi d g tid l (G: iProp Σ) E, Q xl → P x ζm q xl → Timeless G → lazyE ⊆ E →
      ptr_valid_range l (syn_vbsize x) →
    ⊢ llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[κ ⊓ ty_lft (lty_fold lt)]) -∗
      G -∗ £1 -∗ ltype_own_cp false false lt (Uniq κ ξi) (lty_pat lt) (lty_rfn lt x ζm q) d g tid l ={E}=∗
      ⌜R⌝ ∗ ltype_own_cp false false lt' (Uniq κ ξi) (lty_pat lt') (lty_rfn lt' x ζm q) d g tid l ∗ G.

  (** The same with a new blocking map [F x q ζm] for the new referent. *)
  Definition uniq_hole_convmF {𝔄 ℭl} (κ: lft) (lt lt': lty 𝔄) (F: ~~𝔄 → lpath → blk_map → blk_map)
      (Q: plist (~~) ℭl → Prop) (P: ~~𝔄 → blk_map → lpath → plist (~~) ℭl → Prop) (R: Prop) : Prop :=
    lty_uok URoot lt' →
    ∀ xl (x: ~~𝔄) ζm q ξi d g tid l (G: iProp Σ) E, Q xl → P x ζm q xl → Timeless G → lazyE ⊆ E →
      ptr_valid_range l (syn_vbsize x) →
    ⊢ llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[κ ⊓ ty_lft (lty_fold lt)]) -∗
      G -∗ £1 -∗ ltype_own_cp false false lt (Uniq κ ξi) (lty_pat lt) (lty_rfn lt x ζm q) d g tid l ={E}=∗
      ⌜R⌝ ∗ ltype_own_cp false false lt' (Uniq κ ξi) (lty_pat lt') (lty_rfn lt' x (F x q ζm) q) d g tid l ∗ G.

  (** The same, where every blocked lifetime of the new referent is one of the old referent or
      is included in [κ] (a new blocked lifetime, as for a borrow). *)
  Definition uniq_hole_convmFI {𝔄 ℭl} (κ: lft) (lt lt': lty 𝔄) (F: ~~𝔄 → lpath → blk_map → blk_map)
      (Q: plist (~~) ℭl → Prop) (P: ~~𝔄 → blk_map → lpath → plist (~~) ℭl → Prop) (R: Prop) : Prop :=
    lty_uok URoot lt' →
    ∀ xl (x: ~~𝔄) ζm q ξi d g tid l (G: iProp Σ) E, Q xl → P x ζm q xl → Timeless G → lazyE ⊆ E →
      ptr_valid_range l (syn_vbsize x) →
    ⊢ llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗
      ([∗ list] α ∈ pat_blk_lfts (lty_pat lt'), ⌜α ∈ pat_blk_lfts (lty_pat lt)⌝ ∨ α ⊑ κ) -∗
      (G &&{↑NllftG}&&> @[κ ⊓ ty_lft (lty_fold lt)]) -∗
      G -∗ £1 -∗ ltype_own_cp false false lt (Uniq κ ξi) (lty_pat lt) (lty_rfn lt x ζm q) d g tid l ={E}=∗
      ⌜R⌝ ∗ ltype_own_cp false false lt' (Uniq κ ξi) (lty_pat lt') (lty_rfn lt' x (F x q ζm) q) d g tid l ∗ G.

  Lemma uniq_hole_convmFI_sub {𝔄 ℭl} κ (lt lt': lty 𝔄) (F: ~~𝔄 → lpath → blk_map → blk_map)
      (Q: plist (~~) ℭl → Prop) (P: ~~𝔄 → blk_map → lpath → plist (~~) ℭl → Prop) (R: Prop) :
    pat_blk_lfts (lty_pat lt') ⊆ pat_blk_lfts (lty_pat lt) →
    uniq_hole_convmFI κ lt lt' F Q P R → uniq_hole_convmF κ lt lt' F Q P R.
  Proof.
    intros Hp Hc Huok xl x ζm q ξi d g tid l G E HQ HP ? HE Hvl.
    iIntros "LFT PROPH UNIQ". iApply (Hc Huok xl x ζm q ξi d g tid l G E HQ HP with "LFT PROPH UNIQ");
      [done..|]. iApply big_sepL_intro. iIntros "!>" (i α Hi). iLeft. iPureIntro.
    apply elem_of_list_lookup_2 in Hi. by apply Hp.
  Qed.

  (** The same with a precondition [P] on the value of the referent and the context. *)
  Definition uniq_hole_conv {𝔄 ℭl} (κ: lft) (lt lt': lty 𝔄)
      (Q: plist (~~) ℭl → Prop) (P: ~~𝔄 → plist (~~) ℭl → Prop) (R: Prop) : Prop :=
    uniq_hole_convm κ lt lt' Q (λ x _ _ xl, P x xl) R.

  Lemma lty_sshape_is_cpd {𝔄} (lt: lty 𝔄) : lty_sshape lt → lty_is_cpd lt.
  Proof. by destruct lt. Qed.


  (** A refinement [r'] that can replace [r] at a hole of the same value: the same metadata,
      denotation and masks, and the reservations of [r] ([rfn_conv r r']). *)
  Definition rfn_conv {𝔄} (r r': prfn 𝔄) : Prop :=
    prfn_pmeta r' = prfn_pmeta r ∧ (∀ π, prfn_den r' π = prfn_den r π) ∧
    (∀ ζl, prfn_rsv r ζl → prfn_rsv r' ζl) ∧ (∀ n π, prfn_bmask r' n π = prfn_bmask r n π).

  Lemma rfn_conv_eq {𝔄} (r r': prfn 𝔄) : r' = r → rfn_conv r r'.
  Proof. intros ->. split_and!; done. Qed.

  (** The slice place at the hole of [Ks] (concatenation steps) at the root of a slice
      borrow is changed for a slice place whose refinement can replace the old one
      ([rfn_conv]): the node of the compound body is switched ([cpd_rebody]), and the contents
      are converted in [Owned 0] mode, as for owned places. *)
  Lemma uniq_hole_conv_slice_rfn {𝔄 ℭl} `{!Sized 𝔄} κ (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄))
      (X X': lty (sliceₛ 𝔄)) (Q: plist (~~) ℭl → Prop) (P: list (~~𝔄) → plist (~~) ℭl → Prop)
      (R: Prop) :
    pctx_concats Ks → lty_sshape X → lty_sshape X' → lty_fold X' = lty_fold X →
    pat_blk_lfts (lty_pat X') ⊆ pat_blk_lfts (lty_pat X) →
    (∀ xl xs ζm q, Q xl → P (pctx_get Ks xs) xl →
      rfn_conv (lty_rfn (pctx_plug Ks X) xs ζm q) (lty_rfn (pctx_plug Ks X') xs ζm q)) →
    (∀ xl, Q xl → ∀ E ζm ys q tπ d g tid l, lazyE ⊆ E → P ys xl →
      ltype_obown false false false false X 0 (lty_pat X) (lty_rfn X ys ζm q) tπ d g tid l ={E}=∗
      ⌜R⌝ ∗ ltype_obown false false false false X' 0 (lty_pat X') (lty_rfn X' ys ζm q) tπ d g tid l) →
    uniq_hole_conv κ (pctx_plug Ks X) (pctx_plug Ks X') Q (λ xs xl, P (pctx_get Ks xs) xl) R.
  Proof.
    intros HKs HX HX' Hf Hp Hr Hc.
    set lt := pctx_plug Ks X. set lt' := pctx_plug Ks X'.
    have Hf': lty_fold lt' = lty_fold lt by apply lty_fold_plug_eq'.
    have Hc1 : lty_is_cpd lt by apply lty_sshape_is_cpd, lty_sshape_concats.
    have Hc1' : lty_is_cpd lt' by apply lty_sshape_is_cpd, lty_sshape_concats.
    have Hn1 : lty_fatb lt = false by apply lty_sshape_fatb, lty_sshape_concats.
    have Hn1' : lty_fatb lt' = false by apply lty_sshape_fatb, lty_sshape_concats.
    iIntros (Huok xl x ζm q0 ξi d g tid l G E HQ HP ? HE Hvl) "#LFT #PROPH #UNIQ #Gk G £ H".
    destruct (Hr xl x ζm q0 HQ HP) as (Hpm & Hden & Hrsv & _).
    have ?: ↑NllftG ⊆ E. { trans lazyE; [apply lazyE_NllftG|done]. }
    have ?: ↑Nllft ∪ ↑prophN ⊆ E. { trans lazyE; [rewrite /lazyE; solve_ndisj|done]. }
    rewrite ltype_own_cp_uniq_cpd //. iDestruct "H" as "[[_ C] U]".
    iMod (fractional.frac_split_guard_in_half NllftG G G with "G []")
      as (γh) "[H1 [H2 [#Gh #Back]]]"; [done|iApply guards_refl|].
    iAssert (fractional.half γh &&{↑NllftG}&&> @[κ])%I as "#Hκ".
    { iApply (guards_transitive with "Gh"). iApply (guards_transitive with "Gk").
      iApply llftl_intersect_incl_l. }
    iAssert (fractional.half γh &&{↑NllftG}&&> @[ty_lft (lty_fold lt)])%I as "#Hty".
    { iApply (guards_transitive with "Gh"). iApply (guards_transitive with "Gk").
      iApply llftl_intersect_incl_r. }
    iMod (cpd_rebody κ _ (lty_fold lt) (lty_pat lt) _ (ltype_obown true false false false lt' 0)
      with "LFT PROPH UNIQ Hκ H1 C") as (κp x₀p bπ) "(%Hcm & #Mo & #Inclp & #Ok & Upd & Close)";
      [done|].
    iMod (lc_fupd_elim_later with "£ Upd") as "Upd".
    iMod (guarded_upd_run with "Hty H2 Upd") as "(H2 & #⧖' & %tπ0 & _ & N)"; [set_solver|].
    (* The contents with the outer tokens of their opened nodes, at [o = false]. *)
    rewrite utok_false. iCombine "N U" as "N". iEval (rewrite -ltype_obown_split) in "N".
    iMod (concats_bconv Ks X X' (λ ys, P ys xl) R 0 E ζm HKs HX HX'
        (λ ys q tπ d g tid l HPy, Hc xl HQ E ζm ys q tπ d g tid l HE HPy) x q0 tπ0 d g tid l with "N")
      as "[%HR N]"; [done|].
    (* The new contents, at the same byte tree, related to the new refinement. *)
    set bπ' := tπ0.
    iDestruct (ltype_obown_split with "N") as "[N U]".
    iAssert (⟨π, sem_pmeta (prfn_den (lty_rfn lt' x ζm q0) π) =
      sem_pmeta (prfn_den (lty_rfn lt x ζm q0) π)⟩)%I as "#Hsem".
    { iApply prfn_sem_den=> π. by rewrite Hden. }
    iDestruct (prfn_mobs_change with "Hsem Mo") as "#Mo'"; [done|].
    iMod (ltype_bown_obs_keep lt' URoot false with "Mo' N") as "(#Ob & %Hbd & N)";
      [done|by apply lty_uok_bok|apply lty_rok_rfn|].
    iMod ("Close" $! (lty_pat lt') (lty_rfn lt' x ζm q0) bπ' d g with "[%] [%] Hsem Ob [//] [] [N]")
      as "[C' H1]".
    { exact Hrsv. }
    { exact Hpm. }
    { iNext. rewrite /lt /lt' !lty_pat_plug. iApply (pat_ok_sub with "Ok"). try rewrite /lt. rewrite ?lty_pat_plug. by apply pat_blk_lfts_plug_mono. }
    { iNext. rewrite -Hf'. iApply (cpd_contents_eager with "LFT PROPH UNIQ [] ⧖' Ob N"); [done| |].
      - right. split_and!; [exact Huok|done|]. rewrite Hf'. destruct Hcm as (Hcm1 & Hcm2).
        split; [by rewrite Hpm|done].
      - rewrite /lt /lt' !lty_pat_plug. iApply (pat_ok_sub with "Ok"). try rewrite /lt. rewrite ?lty_pat_plug. by apply pat_blk_lfts_plug_mono. }
    iMod (fupd_mask_mono with "(Back H1 H2)") as "G"; [done|].
    iModIntro. iSplit; [done|]. iFrame "G". rewrite ltype_own_cp_uniq_cpd // Hf' utok_false. iFrame "C' U".
    iPureIntro. by apply lty_feq_ufeq, (lty_uok_feq _ URoot).
  Qed.

  (** The same for a slice place of the same refinement. *)
  Lemma uniq_hole_conv_slice {𝔄 ℭl} `{!Sized 𝔄} κ (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄))
      (X X': lty (sliceₛ 𝔄)) (Q: plist (~~) ℭl → Prop) (P: list (~~𝔄) → plist (~~) ℭl → Prop)
      (R: Prop) :
    pctx_concats Ks → lty_sshape X → lty_sshape X' → lty_fold X' = lty_fold X →
    pat_blk_lfts (lty_pat X') = [] →
    (∀ xl ys ζm q, Q xl → P ys xl → lty_rfn X' ys ζm q = lty_rfn X ys ζm q) →
    (∀ xl, Q xl → ∀ E ζm ys q tπ d g tid l, P ys xl →
      ltype_obown false false false false X 0 (lty_pat X) (lty_rfn X ys ζm q) tπ d g tid l ={E}=∗
      ⌜R⌝ ∗ ltype_obown false false false false X' 0 (lty_pat X') (lty_rfn X' ys ζm q) tπ d g tid l) →
    uniq_hole_conv κ (pctx_plug Ks X) (pctx_plug Ks X') Q (λ xs xl, P (pctx_get Ks xs) xl) R.
  Proof.
    intros HKs HX HX' Hf Hp Hr Hc. apply uniq_hole_conv_slice_rfn; [done..|rewrite Hp; apply list_subseteq_nil| |].
    2:{ intros xl HQ E ζm ys q tπ d g tid l _. by apply Hc. }
    intros xl xs ζm q HQ HP. apply rfn_conv_eq. by rewrite !lty_rfn_plug (Hr xl _ _ _ HQ HP).
  Qed.

  (** The same at a compound referent ([lty_is_cpd], not at a fat position), with a precondition
      that also sees the blocking map and the path of the referent, for a new place whose blocked
      lifetimes are among those of the old one; the conversion of the contents in [Owned 0]
      mode gets the receipt of their depths. *)
  Lemma uniq_hole_conv_cpd_rfnmFI {𝔄 ℭl} κ (X X': lty 𝔄)
      (F: ~~𝔄 → lpath → blk_map → blk_map)
      (Q: plist (~~) ℭl → Prop) (P: ~~𝔄 → blk_map → lpath → plist (~~) ℭl → Prop) (R: Prop) :
    lty_is_cpd X → lty_is_cpd X' → lty_fatb X = false → lty_fatb X' = false → lty_fold X' = lty_fold X →
    (∀ xl xs ζm q, Q xl → P xs ζm q xl → rfn_conv (lty_rfn X xs ζm q) (lty_rfn X' xs (F xs q ζm) q)) →
    (∀ xl, Q xl → ∀ E ζm ys q tπ d g tid l, lazyE ⊆ E → ptr_valid_range l (syn_vbsize ys) →
      P ys ζm q xl → ⧖(S d `max` g) -∗
      ltype_obown false false false false X 0 (lty_pat X) (lty_rfn X ys ζm q) tπ d g tid l ={E}=∗
      ⌜R⌝ ∗ ltype_obown false false false false X' 0 (lty_pat X') (lty_rfn X' ys (F ys q ζm) q) tπ d g tid l) →
    uniq_hole_convmFI κ X X' F Q P R.
  Proof.
    intros Hc1 Hc1' Hn1 Hn1' Hf Hr Hc.
    iIntros (Huok xl x ζm q0 ξi d g tid l G E HQ HP ? HE Hvl) "#LFT #PROPH #UNIQ #Mx #Gk G £ H".
    destruct (Hr xl x ζm q0 HQ HP) as (Hpm & Hden & Hrsv & _).
    have ?: ↑NllftG ⊆ E. { trans lazyE; [apply lazyE_NllftG|done]. }
    have ?: ↑Nllft ∪ ↑prophN ⊆ E. { trans lazyE; [rewrite /lazyE; solve_ndisj|done]. }
    rewrite ltype_own_cp_uniq_cpd //. iDestruct "H" as "[[_ C] U]".
    iMod (fractional.frac_split_guard_in_half NllftG G G with "G []")
      as (γh) "[H1 [H2 [#Gh #Back]]]"; [done|iApply guards_refl|].
    iAssert (fractional.half γh &&{↑NllftG}&&> @[κ])%I as "#Hκ".
    { iApply (guards_transitive with "Gh"). iApply (guards_transitive with "Gk").
      iApply llftl_intersect_incl_l. }
    iAssert (fractional.half γh &&{↑NllftG}&&> @[ty_lft (lty_fold X)])%I as "#Hty".
    { iApply (guards_transitive with "Gh"). iApply (guards_transitive with "Gk").
      iApply llftl_intersect_incl_r. }
    iMod (cpd_rebody κ _ (lty_fold X) (lty_pat X) _ (ltype_obown true false false false X' 0)
      with "LFT PROPH UNIQ Hκ H1 C") as (κp x₀p bπ) "(%Hcm & #Mo & #Inclp & #Ok & Upd & Close)";
      [done|].
    iMod (lc_fupd_elim_later with "£ Upd") as "Upd".
    iMod (guarded_upd_run with "Hty H2 Upd") as "(H2 & #⧖' & %tπ0 & _ & N)"; [set_solver|].
    (* The contents with the outer tokens of their opened nodes, at [o = false]. *)
    rewrite utok_false. iCombine "N U" as "N". iEval (rewrite -ltype_obown_split) in "N".
    iMod (Hc xl HQ E ζm x q0 tπ0 d g tid l HE Hvl HP with "⧖' N") as "[%HR N]".
    (* The new contents, at the same byte tree, related to the new refinement. *)
    iDestruct (ltype_obown_split with "N") as "[N U]".
    iAssert (⟨π, sem_pmeta (prfn_den (lty_rfn X' x (F x q0 ζm) q0) π) =
      sem_pmeta (prfn_den (lty_rfn X x ζm q0) π)⟩)%I as "#Hsem".
    { iApply prfn_sem_den=> π. by rewrite Hden. }
    iDestruct (prfn_mobs_change with "Hsem Mo") as "#Mo'"; [done|].
    iMod (ltype_bown_obs_keep X' URoot false with "Mo' N") as "(#Ob & %Hbd & N)";
      [done|by apply lty_uok_bok|apply lty_rok_rfn|].
    iAssert (▷ pat_ok κp (lty_pat X'))%I as "#Ok'".
    { iNext. rewrite /pat_ok. iApply big_sepL_intro. iIntros "!>" (i α Hi).
      iDestruct (big_sepL_lookup with "Mx") as "[%Hα|Hακ]"; [done| |].
      - by iApply (big_sepL_elem_of with "Ok").
      - by iApply (llftl_incl_trans with "Hακ Inclp"). }
    iMod ("Close" $! (lty_pat X') (lty_rfn X' x (F x q0 ζm) q0) tπ0 d g with "[%] [%] Hsem Ob [//] [] [N]")
      as "[C' H1]".
    { exact Hrsv. }
    { exact Hpm. }
    { iExact "Ok'". }
    { iNext. rewrite -Hf. iApply (cpd_contents_eager with "LFT PROPH UNIQ Ok' ⧖' Ob N"); [done|].
      right. split_and!; [exact Huok|done|]. rewrite Hf. destruct Hcm as (Hcm1 & Hcm2).
      split; [by rewrite Hpm|done]. }
    iMod (fupd_mask_mono with "(Back H1 H2)") as "G"; [done|].
    iModIntro. iSplit; [done|]. iFrame "G". rewrite ltype_own_cp_uniq_cpd // Hf utok_false. iFrame "C' U".
    iPureIntro. by apply lty_feq_ufeq, (lty_uok_feq _ URoot).
  Qed.

  (** The same at a slice-typed referent (without concatenation steps). *)
  Lemma uniq_hole_conv_slice_rfnmFI {𝔄 ℭl} `{!Sized 𝔄} κ (X X': lty (sliceₛ 𝔄))
      (F: list (~~𝔄) → lpath → blk_map → blk_map)
      (Q: plist (~~) ℭl → Prop) (P: list (~~𝔄) → blk_map → lpath → plist (~~) ℭl → Prop) (R: Prop) :
    lty_sshape X → lty_sshape X' → lty_fold X' = lty_fold X →
    (∀ xl xs ζm q, Q xl → P xs ζm q xl → rfn_conv (lty_rfn X xs ζm q) (lty_rfn X' xs (F xs q ζm) q)) →
    (∀ xl, Q xl → ∀ E ζm ys q tπ d g tid l, lazyE ⊆ E → ptr_valid_range l (syn_vbsize (𝔄:=sliceₛ 𝔄) ys) →
      P ys ζm q xl → ⧖(S d `max` g) -∗
      ltype_obown false false false false X 0 (lty_pat X) (lty_rfn X ys ζm q) tπ d g tid l ={E}=∗
      ⌜R⌝ ∗ ltype_obown false false false false X' 0 (lty_pat X') (lty_rfn X' ys (F ys q ζm) q) tπ d g tid l) →
    uniq_hole_convmFI κ X X' F Q P R.
  Proof.
    intros HX HX' Hf Hr Hc. apply uniq_hole_conv_cpd_rfnmFI;
      [by apply lty_sshape_is_cpd|by apply lty_sshape_is_cpd|by apply lty_sshape_fatb|by apply lty_sshape_fatb|done..].
  Qed.

  Lemma uniq_hole_conv_slice_rfnmF {𝔄 ℭl} `{!Sized 𝔄} κ (X X': lty (sliceₛ 𝔄))
      (F: list (~~𝔄) → lpath → blk_map → blk_map)
      (Q: plist (~~) ℭl → Prop) (P: list (~~𝔄) → blk_map → lpath → plist (~~) ℭl → Prop) (R: Prop) :
    lty_sshape X → lty_sshape X' → lty_fold X' = lty_fold X →
    pat_blk_lfts (lty_pat X') ⊆ pat_blk_lfts (lty_pat X) →
    (∀ xl xs ζm q, Q xl → P xs ζm q xl → rfn_conv (lty_rfn X xs ζm q) (lty_rfn X' xs (F xs q ζm) q)) →
    (∀ xl, Q xl → ∀ E ζm ys q tπ d g tid l, P ys ζm q xl → ⧖(S d `max` g) -∗
      ltype_obown false false false false X 0 (lty_pat X) (lty_rfn X ys ζm q) tπ d g tid l ={E}=∗
      ⌜R⌝ ∗ ltype_obown false false false false X' 0 (lty_pat X') (lty_rfn X' ys (F ys q ζm) q) tπ d g tid l) →
    uniq_hole_convmF κ X X' F Q P R.
  Proof.
    intros HX HX' Hf Hp Hr Hc. apply uniq_hole_convmFI_sub; [done|].
    exact (uniq_hole_conv_slice_rfnmFI κ X X' F Q P R HX HX' Hf Hr
      (λ xl HQ E ζm ys q tπ d g tid l _ _ HP, Hc xl HQ E ζm ys q tπ d g tid l HP)).
  Qed.

  Lemma uniq_hole_conv_slice_rfnm {𝔄 ℭl} `{!Sized 𝔄} κ (X X': lty (sliceₛ 𝔄))
      (Q: plist (~~) ℭl → Prop) (P: list (~~𝔄) → blk_map → lpath → plist (~~) ℭl → Prop) (R: Prop) :
    lty_sshape X → lty_sshape X' → lty_fold X' = lty_fold X →
    pat_blk_lfts (lty_pat X') ⊆ pat_blk_lfts (lty_pat X) →
    (∀ xl xs ζm q, Q xl → P xs ζm q xl → rfn_conv (lty_rfn X xs ζm q) (lty_rfn X' xs ζm q)) →
    (∀ xl, Q xl → ∀ E ζm ys q tπ d g tid l, P ys ζm q xl → ⧖(S d `max` g) -∗
      ltype_obown false false false false X 0 (lty_pat X) (lty_rfn X ys ζm q) tπ d g tid l ={E}=∗
      ⌜R⌝ ∗ ltype_obown false false false false X' 0 (lty_pat X') (lty_rfn X' ys ζm q) tπ d g tid l) →
    uniq_hole_convm κ X X' Q P R.
  Proof.
    intros HX HX' Hf Hp Hr Hc.
    exact (uniq_hole_conv_slice_rfnmF κ X X' (λ _ _ ζm, ζm) Q P R HX HX' Hf Hp Hr Hc).
  Qed.

  (** ** Slice places below a unique borrow that is not at the root
      ([design_docs/deep-projection-rules.md], [design_docs/layout-meta-and-slices.md] §14)

      The referent of the innermost unique borrow on the path of [K] ([pctx_uend K = Some κ],
      e.g. [K = POwn n (PField … (PUniq κ PHole) …)] for a field [f: &mut [T]] of a local, a
      fat pointer node [uniq_node]) is changed in [Uniq κ] mode as at the root: the unfolding of
      the slice into the slice place of its elements ([vplace_conv_uniq_slice_unfold]) and back,
      and the splits and joins ([vplace_conv_gen_uniq_hole], from the conversions
      [uniq_hole_conv_slice]; the rules are [type_vplace_slice_*_instr] of
      [place_proj_cases.v], at any slice-typed hole). The enclosing unique borrows fold the new
      slice place back for their lenders ([lty_uok]: the referent of a nested unique borrow is
      at a fat position). *)

  Lemma vplace_conv_gen_uniq_hole_rfnmF {𝔅 𝔄 ℭl} (K: pctx 𝔅 𝔄) κ (lt lt': lty 𝔅)
      (F: ~~𝔅 → lpath → blk_map → blk_map)
      (Q: plist (~~) ℭl → Prop) (P: ~~𝔅 → blk_map → lpath → plist (~~) ℭl → Prop) (R: Prop) :
    pctx_uend K = Some κ →
    (∀ xl y ζm q, Q xl → P y ζm q xl → rfn_conv (lty_rfn lt y ζm q) (lty_rfn lt' y (F y q ζm) q)) →
    uniq_hole_convmF κ lt lt' F Q P R →
    vplace_conv_genmF K lt lt' (λ y ζm, F y (pctx_vpath K) ζm) Q (λ y ζm xl, P y ζm (pctx_vpath K) xl) R.
  Proof.
    intros Hu Hr Hc. split; [intros Hx; by rewrite (proj2 (pctx_uend_xseen K κ Hu)) in Hx|].
    iIntros (Huk xl x ζm dh gh D tid lh tπh bkh G E HQ HP ? HE ??? Hvl)
      "#LFT #PROPH #UNIQ _ _ #Gk G _ £ _ H".
    destruct (Hr xl _ ζm (pctx_vpath K) HQ HP) as (_ & Hden & Hrsv & _).
    rewrite (pctx_kind_uniq K κ) // (pctx_uend_hinv K κ false Hu). cbn [hole_bown hole_ok]. rewrite !ltype_own_gcp_uniq.
    iDestruct (lc_weaken 1 with "£") as "£"; [lia|].
    iMod (Hc (lty_hok_uend K κ lt' Hu Huk) xl (pctx_get K x) ζm (pctx_vpath K) (pctx_hξi K x) dh gh tid lh G E HQ HP
      with "LFT PROPH UNIQ [] G £ H") as "($ & H & G)"; [set_solver|exact Hvl| |].
    { iApply (guards_transitive with "Gk"). iApply llftl_incl_glb; [by iApply pctx_ulft_uend|by iApply pctx_ulft_uend_fold]. }
    iModIntro. iExists [], 1%Qp, tπh.
    iSplitR; [iApply prfn_sem_den; intros π; by rewrite Hden|].
    iSplit; [iPureIntro; intros ζl; rewrite app_nil_r; apply Hrsv|].
    iSplit; [done|]. iSplitR; [done|]. iIntros "_ !>". by iFrame.
  Qed.

  (** The same for a conversion of the referent that may block new lifetimes included in that of
      the borrow. *)
  Lemma vplace_conv_gen_uniq_hole_rfnmFI {𝔅 𝔄 ℭl} (K: pctx 𝔅 𝔄) κ (lt lt': lty 𝔅)
      (F: ~~𝔅 → lpath → blk_map → blk_map)
      (Q: plist (~~) ℭl → Prop) (P: ~~𝔅 → blk_map → lpath → plist (~~) ℭl → Prop) (R: Prop) :
    pctx_uend K = Some κ →
    (∀ xl y ζm q, Q xl → P y ζm q xl → rfn_conv (lty_rfn lt y ζm q) (lty_rfn lt' y (F y q ζm) q)) →
    uniq_hole_convmFI κ lt lt' F Q P R →
    vplace_conv_genmFI K lt lt' (λ y ζm, F y (pctx_vpath K) ζm) Q (λ y ζm xl, P y ζm (pctx_vpath K) xl) R.
  Proof.
    intros Hu Hr Hc. split; [intros Hx; by rewrite (proj2 (pctx_uend_xseen K κ Hu)) in Hx|].
    iIntros (Huk xl x ζm dh gh D tid lh tπh bkh G E HQ HP ? HE ??? Hvl)
      "#LFT #PROPH #UNIQ #Mix _ _ #Gk G _ £ _ H".
    destruct (Hr xl _ ζm (pctx_vpath K) HQ HP) as (_ & Hden & Hrsv & _).
    rewrite (pctx_kind_uniq K κ) // (pctx_uend_hinv K κ false Hu). cbn [hole_bown hole_ok]. rewrite !ltype_own_gcp_uniq.
    iDestruct (lc_weaken 1 with "£") as "£"; [lia|].
    iAssert ([∗ list] α ∈ pat_blk_lfts (lty_pat lt'), ⌜α ∈ pat_blk_lfts (lty_pat lt)⌝ ∨ α ⊑ κ)%I as "#Mx".
    { iApply (big_sepL_impl with "Mix"). iIntros "!>" (i α _) "[[%Hα _]|Hall]"; [by iLeft|iRight].
      iApply (big_sepL_elem_of with "Hall"). by apply pctx_uend_ulfts. }
    iMod (Hc (lty_hok_uend K κ lt' Hu Huk) xl (pctx_get K x) ζm (pctx_vpath K) (pctx_hξi K x) dh gh tid lh G E HQ HP
      with "LFT PROPH UNIQ Mx [] G £ H") as "($ & H & G)"; [set_solver|exact Hvl| |].
    { iApply (guards_transitive with "Gk"). iApply llftl_incl_glb; [by iApply pctx_ulft_uend|by iApply pctx_ulft_uend_fold]. }
    iModIntro. iExists [], 1%Qp, tπh.
    iSplitR; [iApply prfn_sem_den; intros π; by rewrite Hden|].
    iSplit; [iPureIntro; intros ζl; rewrite app_nil_r; apply Hrsv|].
    iSplit; [done|]. iSplitR; [done|]. iIntros "_ !>". by iFrame.
  Qed.

  Lemma vplace_conv_gen_uniq_hole_rfnm {𝔅 𝔄 ℭl} (K: pctx 𝔅 𝔄) κ (lt lt': lty 𝔅)
      (Q: plist (~~) ℭl → Prop) (P: ~~𝔅 → blk_map → lpath → plist (~~) ℭl → Prop) (R: Prop) :
    pctx_uend K = Some κ →
    (∀ xl y ζm q, Q xl → P y ζm q xl → rfn_conv (lty_rfn lt y ζm q) (lty_rfn lt' y ζm q)) →
    uniq_hole_convm κ lt lt' Q P R → vplace_conv_genm K lt lt' Q (λ y ζm xl, P y ζm (pctx_vpath K) xl) R.
  Proof.
    intros Hu Hr Hc.
    exact (vplace_conv_gen_uniq_hole_rfnmF K κ lt lt' (λ _ _ ζm, ζm) Q P R Hu Hr Hc).
  Qed.

  Lemma vplace_conv_gen_uniq_hole_rfn {𝔅 𝔄 ℭl} (K: pctx 𝔅 𝔄) κ (lt lt': lty 𝔅)
      (Q: plist (~~) ℭl → Prop) (P: ~~𝔅 → plist (~~) ℭl → Prop) (R: Prop) :
    pctx_uend K = Some κ →
    (∀ xl y ζm q, Q xl → P y xl → rfn_conv (lty_rfn lt y ζm q) (lty_rfn lt' y ζm q)) →
    uniq_hole_conv κ lt lt' Q P R → vplace_conv_gen K lt lt' Q P R.
  Proof. intros Hu Hr Hc. exact (vplace_conv_gen_uniq_hole_rfnm K κ lt lt' Q (λ y _ _ xl, P y xl) R Hu Hr Hc). Qed.

  Lemma vplace_conv_gen_uniq_hole {𝔅 𝔄 ℭl} (K: pctx 𝔅 𝔄) κ (lt lt': lty 𝔅)
      (Q: plist (~~) ℭl → Prop) (P: ~~𝔅 → plist (~~) ℭl → Prop) (R: Prop) :
    pctx_uend K = Some κ →
    (∀ xl y ζm q, Q xl → P y xl → lty_rfn lt' y ζm q = lty_rfn lt y ζm q) →
    uniq_hole_conv κ lt lt' Q P R → vplace_conv_gen K lt lt' Q P R.
  Proof.
    intros Hu Hr. apply vplace_conv_gen_uniq_hole_rfn; [done|].
    intros. apply rfn_conv_eq. eauto.
  Qed.

  (** The slice of the referent is the slice place of its elements, and back. *)
  Lemma vplace_conv_uniq_slice_unfold {𝔄 𝔅} `{!Sized 𝔄} (K: pctx (sliceₛ 𝔄) 𝔅) κx κ (ty: type 𝔄) :
    pctx_uend K = Some κ → vplace_uconv K κx (OfTy (slice_ty ty)) (SliceLty (OfTy ty)) (=).
  Proof.
    intros Hu. iIntros (x ζm dh gh D tid lh G E ? HE ???) "#LFT #PROPH #UNIQ _ #Gk G _ _ _ H".
    rewrite (pctx_kind_uniq K κ) // !ltype_own_gcp_uniq. set xs := pctx_get K x.
    iAssert ⌜pm_valid (syn_pmeta xs)⌝%I as %Hpv.
    { rewrite /= /leaf_uniq /ofty_uniq. by iDestruct "H" as (x' idx -> [_ ?]) "_". }
    have ? : ArrayLen (length xs) by apply array_len_of_range.
    set r := lty_rfn (SliceLty (OfTy ty)) xs ζm (pctx_vpath K).
    iMod (cpd_unfold_uniq (SliceLty (OfTy ty)) κ (pctx_hξi K x) xs r dh gh tid lh E G
      with "LFT PROPH UNIQ [] G [H]") as "[Own G]";
      [done|done|done|by eexists|apply lty_rfn_slice_rsv|intros t π _ j e He; rewrite /r /= ?imap_place_in list_lookup_fmap in He; apply fmap_Some in He as [? [_ ->]]; apply prfn_bpins_t_in|apply lty_rfn_slice_den|
       by rewrite /prfn_pmeta lty_rfn_slice_wit|done| |trans lazyE; [rewrite /lazyE; solve_ndisj|set_solver]| | |].
    { iIntros (dd gg fbs) "H !>". rewrite (ltype_bown_nonleaf false (SliceLty (OfTy ty))) //.
      iExists _. iSplit; [iPureIntro; apply bt_agree_refl|]. by iApply slice_ofty_bown_l. }
    { iApply (guards_transitive with "Gk"). iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|].
      by iApply pctx_ulft_uend. }
    { iExact "H". }
    iModIntro. iExists xs, [], 1%Qp. iSplit; [done|].
    iSplitR; [iApply prfn_sem_den=> π; rewrite lty_rfn_slice_den; cbn [lty_rfn];
      by rewrite prfn_den_in|].
    iSplit; [iPureIntro; intros ??; apply lty_rfn_slice_rsv|]. iSplitR; [done|].
    iIntros "_ !>". iFrame.
  Qed.

  Lemma vplace_conv_uniq_slice_fold {𝔄 𝔅} `{!Sized 𝔄} (K: pctx (sliceₛ 𝔄) 𝔅) κx κ (ty: type 𝔄) :
    pctx_uend K = Some κ → vplace_uconv K κx (SliceLty (OfTy ty)) (OfTy (slice_ty ty)) (=).
  Proof.
    intros Hu. iIntros (x ζm dh gh D tid lh G E ? HE ???) "#LFT #PROPH #UNIQ _ #Gk G _ £ _ H".
    rewrite (pctx_kind_uniq K κ) // !ltype_own_gcp_uniq. set xs := pctx_get K x.
    iDestruct (lc_weaken 1 with "£") as "£"; [lia|].
    iMod (cpd_fold_uniq (SliceLty (OfTy ty)) κ (pctx_hξi K x) xs (lty_rfn (SliceLty (OfTy ty)) xs ζm (pctx_vpath K))
      dh gh tid lh E G with "LFT PROPH UNIQ [] [] G £ H") as "[Own G]";
      [done|by rewrite /prfn_pmeta lty_rfn_slice_wit| |set_solver| | |].
    { iIntros (x₀ bπ dd gg (Hpm & Hpv & Hal)) "N !>".
      rewrite -Hpm /prfn_pmeta lty_rfn_slice_wit in Hpv.
      have ? : ArrayLen (length xs) by apply array_len_of_range.
      iEval (rewrite (ltype_bown_nonleaf false (SliceLty (OfTy ty))) //) in "N".
      iApply (slice_ofty_bown_r with "N"). move: Hal. by rewrite ty_align_eq syn_align_slice. }
    { iApply (guards_transitive with "Gk"). iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|].
      by iApply pctx_ulft_uend. }
    { iApply (guards_transitive with "Gk"). by iApply pctx_ulft_uend_fold_l. }
    iModIntro. iExists xs, [], 1%Qp. iSplit; [done|].
    iSplitR; [iApply prfn_sem_den=> π; rewrite lty_rfn_slice_den; cbn [lty_rfn];
      by rewrite prfn_den_in|].
    iSplit; [iPureIntro; intros ??; apply prfn_rsv_in|]. iSplitR; [done|].
    iIntros "_ !>". iFrame.
  Qed.

  (** The hole of [K] is the whole referent of a unique borrow. *)
  Lemma pctx_gpos_uend_child {𝔅 𝔄} (K: pctx 𝔅 𝔄) κ s :
    pctx_uend K = Some κ →
    wp_part (pctx_gpos K s) = false ∧ wp_res (pctx_gpos K s) = false ∧
    (wp_uk (pctx_gpos K s) = UNone ∨ wp_uk (pctx_gpos K s) = UIn ∨ wp_uk (pctx_gpos K s) = URoot).
  Proof.
    induction K in s |- *; simpl; try done; intros Hu; try by apply IHK.
    destruct K; try by apply IHK. simpl. destruct (wp_view s), (wp_uk s); naive_solver.
  Qed.

  Lemma ghost_unfold_vplace_uniq_slice {𝔄 𝔅} `{!Sized 𝔄} E L p (K: pctx (sliceₛ 𝔄) 𝔅)
      `{!PctxNoShr K} `{!PctxVRoot K} κ (ty: type 𝔄) :
    pctx_uend K = Some κ →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K (OfTy (slice_ty ty))) +[] (pctx_plug K (SliceLty (OfTy ty))) +[] 2 (λ post '-[x], post -[x]).
  Proof.
    intros Hu Alv. eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change _ _ _ K static _ _ (=)); [by apply lctx_lft_alive_static_r|done|done| |done|
        by eapply pctx_hnsl_uend| |by intros ?? ->|
        apply vplace_conv_of_uniq; [by eexists|by eapply vplace_conv_uniq_slice_unfold]]].
    - intros post [[x₀ ζm] []] mask π Hπ [x₀' ζm'] Hζ Hin (y' & <- & Hx).
      simpl in *. subst. by rewrite pctx_set_get.
    - apply lty_num_receipts_le_of_eq; fun_ext=> e. by fun_ext=> mm.
    - intros _. destruct (pctx_gpos_uend K κ wpos_top) as (Hk & Hp & Hr & _); [done..|].
      rewrite /lty_wf_at /pctx_pos. split_and!; by rewrite /= ?Hp ?Hr ?Hk.
  Qed.

  Lemma ghost_fold_vplace_uniq_slice {𝔄 𝔅} `{!Sized 𝔄} E L p (K: pctx (sliceₛ 𝔄) 𝔅)
      `{!PctxNoShr K} `{!PctxVRoot K} κ (ty: type 𝔄) :
    pctx_uend K = Some κ →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K (SliceLty (OfTy ty))) +[] (pctx_plug K (OfTy (slice_ty ty))) +[] 2 (λ post '-[x], post -[x]).
  Proof.
    intros Hu Alv. eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change _ _ _ K static _ _ (=)); [by apply lctx_lft_alive_static_r|done|done| |done|
        by eapply pctx_hnsl_uend| |by intros ?? ->|
        apply vplace_conv_of_uniq; [by eexists|by eapply vplace_conv_uniq_slice_fold]]].
    - intros post [[x₀ ζm] []] mask π Hπ [x₀' ζm'] Hζ Hin (y' & <- & Hx).
      simpl in *. subst. by rewrite pctx_set_get.
    - apply lty_num_receipts_le_of_eq; fun_ext=> e. by fun_ext=> mm.
    - intros _. destruct (pctx_gpos_uend_child K κ wpos_top) as (Hp & Hr & Hk); [done|].
      rewrite /lty_wf_at /pctx_pos. split_and!; [by rewrite ?Hp|by rewrite ?Hr| |done].
      rewrite /=. by destruct Hk as [->|[->| ->]].
  Qed.

  (** ** Views below a shared reference that is not at the root, with a precondition

      As [type_change_vplace_shr_instr], for a new view whose variants hold under a precondition
      [P] on the value of the hole of [K2] (e.g. a constant split [k ≤ length], see
      [design_docs/layout-meta-and-slices.md] §14.4): the precondition is on the (unchanging)
      referent of the shared reference, which is part of the refinement of the place. *)
  Lemma vplace_conv_gen_shr {ℭ 𝔄} (K: pctx (at_thin_ptrₛ ℭ) 𝔄) κ (lt lt': lty ℭ) (P: ~~ℭ → Prop) :
    lty_fold lt' = lty_fold lt → (∀ y, lty_vin lt y → P y → lty_vin lt' y) →
    vplace_conv_gen (ℭl:=[]) K (ShrLty lt κ) (ShrLty lt' κ) (λ _, True) (λ y _, P y.2) True.
  Proof.
    intros Hf Hv. split; [by intros _|].
    iIntros (_ xl x ζm dh gh D tid lh tπh bkh G E _ HP ? HE ?? Hvf ?) "_ _ _ _ _ _ G _ _ _ H".
    rewrite !hole_bown_unfat //. iModIntro. iSplit; [done|]. iExists [], 1%Qp, tπh.
    iSplitR; [by iApply prfn_sem_sized|].
    iSplit; [iPureIntro; intros ??; rewrite app_nil_r; apply prfn_rsv_in|].
    iSplit; [iPureIntro; apply hole_ok_same|]. iSplitR; [done|].
    iIntros "_ !>". iFrame "G".
    destruct (pctx_kind K (Owned 0) x); rewrite /=; iDestruct "H" as "[H %Hin]";
      rewrite Hf; iFrame "H"; iPureIntro; move: Hin; rewrite /prfn_vin /=; intros ?; by apply Hv.
  Qed.

  Lemma type_change_vplace_shr_gen_instr {ℭ 𝔅 𝔄} E L I p (K: pctx (at_thin_ptrₛ 𝔅) 𝔄) `{!PctxNoShr K}
      `{!PctxVRoot K} κ (K2: pctx ℭ 𝔅) (lt lt': lty ℭ) (P: ~~ℭ → Prop) :
    lctx_lft_alive E L (pctx_lft K) →
    lty_fold lt' = lty_fold lt → (∀ e mm, lty_num_receipts lt' e mm ≤ lty_num_receipts lt e mm) → lty_wf_to (pctx_pos (PShr κ K2)) lt lt' →
    (∀ y, lty_vin lt y → P y → lty_vin lt' y) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (ShrLty (pctx_plug K2 lt) κ)] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (ShrLty (pctx_plug K2 lt') κ)])
      (λ post '-[x], λ mask π, P (pctx_get K2 (pctx_get K x.1).2) ∧ post -[x] mask π).
  Proof.
    intros Alv Hf Hn Ht Hv.
    have Hf': lty_fold (pctx_plug K2 lt') = lty_fold (pctx_plug K2 lt) by apply lty_fold_plug_eq'.
    eapply typed_instr_tr_impl; [|apply (type_change_vplace_gen_instr E L I p K
      (ShrLty (pctx_plug K2 lt) κ) (ShrLty (pctx_plug K2 lt') κ) +[] +[] -[] (λ _, True)
      (λ y _, P (pctx_get K2 y.2)) True)].
    - intros post [x []] mask π [HP Hpost]. split; [done|]. by intros _.
    - done.
    - by rewrite /= Hf'.
    - done.
    - intros e mm. rewrite /=. by apply lty_num_receipts_plug_le.
    - done.
    - by apply pctx_hnsl_nslice.
    - apply lty_wf_to_all=> s. by apply (lty_wfg_shr_change _ κ K2 lt lt').
    - by iIntros.
    - apply (vplace_conv_gen_shr K κ _ _ (λ y, P (pctx_get K2 y))); [done|].
      intros y Hy HP. apply (lty_vin_plug_change K2 lt lt' y); [done| |done]. intros. by apply Hv.
    - by iIntros.
  Qed.

End slice_uniq_place.
