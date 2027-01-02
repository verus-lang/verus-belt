(** * Whole-tail reborrows at the fat positions of owned places

  The tail of a struct with an unsized tail at a fat position of an owned place is at a fat
  position itself ([pctx_fat], [ltype_own_gcp]): a leaf there holds the root bytes of its value,
  e.g. the whole slice tail [OfTy (slice_ty ty)] of a box [b: Box<S>]
  ([design_docs/layout-meta-and-slices.md], §13.5).

  A leaf at such a hole is mutably borrowed whole by the generic [type_borrow_place_instr]
  ([&mut b.data], via [borrow_wp_fat] of [place_puniq.v]) or shared by
  [type_share_place_instr] ([&b.data], via [type_share_vplace_fat_instr]): the program is the
  fat pointer to the hole ([pctx_vptr]: here [widen p], the address of the hole and the
  metadata of the root, the root evaluated once, MiniRust's [widen(root.ptr.metadata)]), and the leaf becomes blocked or shared-blocked. Afterwards the
  unblocking rules ([unblock_tctx_oplace], [unblock_tctx_oplace_shr]) give back the
  leaf.

  The stepwise conversions at a fat position: the leaf [OfTy S] of a struct with a
  slice tail is the place of its fields with the tail as such a leaf ([tstruct_fplace]), at a
  hole of an owned place ([tctx_unfold_oplace_tstruct], [tctx_fold_oplace_tstruct]; the
  metadata of the hole is the root's, valid by [oroot_ok], [tctx_oplace_change_fhole]) and at
  the whole referent of a unique borrow ([type_unfold_vplace_tstruct_instr],
  [type_fold_vplace_tstruct_instr]); the tail leaf is the slice place of its elements, in place
  ([tctx_oplace_tstruct_tail_to_slice], [type_tstruct_tail_to_slice_instr] and back). A box
  of [S] is thus the place of its fields ([tctx_own_to_oplace_gen] and these). *)

From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export type ltype lpath vplace place_own place_shr place_share place_share_comp place_puniq
  place_root tstruct_place.
From lrust.typing Require Import type_context programs lft_contexts uniq_util uniq_bor own shr_bor
  bytes_layout value_ctx unit freeable_util slice tstruct_ty place_shr place_res place_res_view
  place_res_ops slice_uniq_place.
From lrust.typing Require Import pctx_tree bmask_plug.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅: syn_type.

(** The place of a struct with a slice tail at a fat position: its head fields, and its tail as
    a leaf (at a fat position, so holding the root bytes of the slice). *)
Notation tstruct_fplace L tyl ty :=
  (GStructLty L true (hmap (λ _ ty', OfTy ty') tyl h++ +[OfTy (slice_ty ty)])).

(** The place of a struct with an unsized tail: its fields, the tail included, as leaves. *)
Notation tstruct_lplace L tyl ty := (GStructLty L true (hmap (λ _ ty', OfTy ty') (tyl h++ +[ty]))).

Section place_fat.
  Context `{!typeG Σ}.

  (** ** Sharing a leaf at a fat hole *)

  (** The leaf at a fat position on a tail path below the last pointer step (an owned pointer,
      the whole pointee included, or a unique borrow, [pctx_ltail], at any depth), of a type with
      a length, is shared at [α]: the shared reference is the fat pointer to the hole
      ([pctx_vptr], as [borrow_wp_fat] for the mutable borrow; [&*b], [&b.data]
      for a box [b], [&s.data] for [s: &mut S]); the leaf becomes shared-blocked. *)
  Lemma type_share_vplace_fat_instr {𝔅 𝔄} E L p (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxVRoot K}
      α (ty: type 𝔅) :
    pctx_ltail K = true → syn_kind 𝔅 ≠ MKThin →
    elctx_sat E L (ty_outlives_E ty α) → lctx_lft_incl E L α (pctx_blft K) →
    lctx_lft_alive E L (pctx_lft K ⊓ α) →
    share_wp E L p K α (OfTy ty) ty (ShrBlocked (OfTy ty) α) 0.
  Proof.
    intros Ht Hk Out Inclα Alv t b tid x₀ ζm D v Hp Hwf.
    iIntros "#LFT #LCNT #TIME #PROPH #UNIQ #E L #⧖ ⧗ _ _ ⧗p Own".
    have Hdl: 1 ≤ pctx_dlev K by apply pctx_vroot_dlev.
    have ?: Closed [] p by eapply eval_path_closed.
    have ?: Closed [] (pctx_vptr K p).
    { apply pctx_vptr_closed; [exact (pctx_pclosed_of_wf _ _ Hwf)|done]. }
    have Hfat := pctx_ltail_vfat K Ht.
    have Hu := pctx_ltail_uend K Ht.
    set y := pctx_get K x₀.
    iDestruct (vroot_own_vrmeta_valid K with "Own") as %Hpmv; [solve_hnsl|done|solve_pmeta|].
    iDestruct (Out with "L E") as "#Out".
    iDestruct (elctx_interp_ty_outlives_E with "Out") as "#InclT".
    iDestruct (Inclα with "L E") as "#Inclα".
    iDestruct (Alv with "LCNT L E") as "#Alv".
    (* The time receipt of the share gives the credits. *)
    iDestruct (cumulative_time_receipt_sep 1 (S D) with "⧗") as "[⧗c ⧗1]".
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗c ⧖") as "[_ £]";
      [solve_ndisj|].
    iDestruct (cumulative_time_receipt_mono 1 with "⧗1") as "⧗1"; [lia|].
    iMod (llctx_interp_make_guarded with "L") as (γh) "[H1 [H2 [#Ghalf #Halfback]]]";
      [solve_ndisj|].
    iAssert (fractional.half γh &&{↑NllftG}&&> @[pctx_lft K ⊓ α])%I as "#Hua".
    { iApply (guards_transitive with "Ghalf"). iApply (guards_transitive with "Alv").
      iApply llftl_incl_glb; [|iApply llftl_intersect_incl_r].
      iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|]. iApply guards_refl. }
    iAssert (fractional.half γh &&{↑NllftG}&&> @[pctx_lft K])%I as "#Hu".
    { iApply (guards_transitive with "Hua"). iApply llftl_intersect_incl_l. }
    iAssert (fractional.half γh &&{↑NllftG}&&> @[α])%I as "#Hα".
    { iApply (guards_transitive with "Hua"). iApply llftl_intersect_incl_r. }
    iDestruct (lc_weaken (pctx_vacc_cred K D + (D + (D + 1))) with "£") as "[£a [£k £s]]";
      [have := pctx_vacc_cred_le K D; rewrite /advance_credits; nia|].
    iMod (vroot_bacc_gen K (OfTy ty) with "LFT PROPH UNIQ Hu H1 £a Own")
      as (G' dh gh tπh bkh bss) "(% & G' & #G'G & -> & %Hdh & %Hagr & (%Hvf & _ & #Wf) & H & P & #UI & Cl)"; [solve_hnsl|done|solve_ndisj|solve_pmeta|solve_lshape|].
    destruct Hdh as (Hdh & Hgh & Hin).
    rewrite Hfat in Hvf. have ? := Hvf I. subst bkh.
    have Hm := pctx_hmode_le K 0.
    iEval (rewrite Hfat (pctx_kind_owned K) //) in "H". iSimpl in "H".
    iEval (rewrite /pctx_vbcloser /pctx_vbcloser_gen Hfat (pctx_kind_owned K) //) in "Cl".
    set mh := pctx_hmode K 0.
    set lK := pctx_vloc K (lty_size (OfTy ty)) x₀.
    iDestruct (pctx_vbptrs_ltail_valid K with "P") as %[HlK Hpmy]; [done|done|].
    iDestruct (pctx_vbptrs_ltail_vptr K with "P") as "#Vpk"; [done|].
    iDestruct "H" as (bπ Htπ ? fbs -> ? Hb) "[Pt1 Gho1]".
    iDestruct (vbytes_frz_vsize with "Pt1") as %Hsz.
    have Hv: ty_vvalid ty lK y by apply fat_vvalid.
    (* The fat pointer to the hole. *)
    iApply wp_fupd.
    iApply (wp_wand with "[P G']").
    { iApply (wp_pctx_vbb _ K (lty_size (OfTy ty)) G' x₀ bss p True%I t b with "[G'] P");
        [solve_ndisj|intros _; by apply pctx_ltail_ptail|by eapply pctx_mok_of_wf|].
      iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->". by iFrame. }
    iIntros (w) "(-> & _ & G' & P)".
    iDestruct (lc_weaken mh with "£k") as "£k"; [lia|].
    iMod (lc_fupd_elim_laterN with "£k Gho1") as "Gho1".
    (* Share the contents of the leaf. *)
    iMod (rofty_owned_share_at _ mh with "LFT InclT Hα H2 [£s] Pt1 Gho1") as "(H2 & #Pers & Leaf)";
      [solve_ndisj|done|..].
    { iApply (lc_weaken with "£s"). lia. }
    iAssert (vbytes_shr α (gh+1) ty lK y ∗ ty.(ty_shr) α y dh gh tid)%I as "#[GPt Shr]".
    { iDestruct "Leaf" as (? fbs' -> ?) "(_ & _ & #G & #$ & _)". iApply (vbytes_xgrd_grd_mono with "G"); lia. }
    iMod ("Cl" $! (ShrBlocked (OfTy ty) α) (inl (PlaceIn y)) dh gh D [] 1%Qp True%I None tπh
      with "[//] [//] [//] [%] [%] [%] [//] [%] [%] [%] [//] [] ⧖ G' P [] [Leaf]") as "(Own & H1 & _)".
    { intros ??. apply prfn_rsv_in. }
    { solve_pmeta. }
    { apply lty_rok_in. }
    { simpl in *. lia. }
    { apply hole_ok_same. }
    { by intros _. }
    { iRight. iApply pat_mix_of_ok. by iApply (pat_ok_blft with "Inclα"); [apply pctx_no_shr_holds|]. }
    { done. }
    { iIntros "_ !>". iSplitL; [|done]. iExists (λ _, fbs). iFrame "Leaf". iPureIntro.
      intros π. by rewrite Htπ Hb. }
    iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
    iModIntro. iSplit; [done|]. iFrame "L". iSplitR.
    { iExists _. iSplit; [by rewrite eval_path_of_val|].
      rewrite -(val_own_intro_sep _ _ _ _ _ D); [|done|].
      2: { rewrite -ty_val_eq /=. have := ptr_val_vvalid ty lK y Hv. done. }
      iFrame "⧖". destruct D as [|D']; [lia|].
      iApply (shr_bor_own_vintro with "[] [] Shr"); [lia|lia|done|iExact "Vpk"|].
      iApply (vbytes_grd_later_mono with "GPt"). lia. }
    iExists _. iSplit; [done|].
    iApply (vplace_own_close K (ShrBlocked (OfTy ty) α) with "⧖ [⧗p ⧗1]"); [by apply (lty_wf_plug_leaf K (OfTy ty))|..].
    { iDestruct (cumulative_time_receipt_sep with "[$⧗p $⧗1]") as "⧗".
      iApply (cumulative_time_receipt_mono with "⧗"). rewrite !lty_vnrc_plug /= ?lty_num_receipts_plug /=.
      destruct (pctx_vne K); lia. }
    iExact "Own".
  Qed.

  (** ** Sharing a hole on a tail path below a shared reference

      [&*r], [&( *r)[..]] for [r: &[T]], [&s.data] for [s: &S], [&s.y] for [s: &S<dyn Tr>]:
      the hole is on a tail path [K2] ([pctx_fat], possibly empty) of the referent of a shared
      reference, the root one or one stored at the hole of a path [K1] below the root pointer
      and no other shared reference, and unsized ([pctx_stail]); a trait-object hole has the
      vtable of the metadata of the root ([vptr_ok_fat]). The new shared reference is the fat pointer to
      the hole ([pctx_vptr], as for the borrows below an owned pointer or a unique borrow): the
      root reference itself, or the stored one loaded ([Load]), or the address of the hole and
      the metadata of the root or of the loaded reference ([widen]). The
      shared view of the referent gives that of the hole ([shr_view_fat]: the guard of the root
      bytes of a struct narrowed to its tail, [vbytes_grd_tstruct_tfield]). The place does not
      change. *)
  Lemma pctx_fat_slft {𝔅 𝔄} (K: pctx 𝔅 𝔄) b κ : pctx_fat K b = true → pctx_slft K κ = κ.
  Proof. induction K; simpl; try done. intros [_ ?]%andb_prop. by apply IHK. Qed.

  (** A tail path below a shared reference: through no opened node (there is none in a view;
      the folded type of an opened node is its own). *)
  Fixpoint pctx_sfat {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool :=
    match K with
    | PHole => true
    | GPField _ u _ K la => u && hnilb la && pctx_sfat K
    | _ => false
    end.

  Lemma pctx_sfat_fat {𝔅 𝔄} (K: pctx 𝔅 𝔄) : pctx_sfat K = true → pctx_fat K true = true.
  Proof. induction K; simpl; try done. intros [H1 H2]%andb_prop. by rewrite IHK // andb_true_r. Qed.

  (** The shared view of a hole on a tail path, from that of the root. *)
  Lemma shr_view_fat {𝔅 𝔄} (K: pctx 𝔅 𝔄) κ (lt: lty 𝔅) y d g tid l n :
    pctx_sfat K = true →
    shr_view κ (lty_fold (pctx_plug K lt)) y d g tid l -∗
    shr_view κ (lty_fold lt) (pctx_get K y) d g tid (pctx_thin_ptr K n y l).
  Proof.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la| | | | | | | | | | |? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s ltS0 pxS wS K IH] in y, l, lt |- *; simpl; try done.
    - by iIntros (_) "$".
    - intros Hf. destruct u; [|done]. destruct la as [|? ? ? ?]; [|simpl in Hf; by destruct (pctx_sfat K)].
      simpl in Hf. iIntros "#(Pt & Shr)". iApply IH; [done|].
      iSplit; [by iApply (vbytes_grd_tstruct_tfield with "Pt")|].
      iEval (rewrite /= hmap_app fields_ty_shr_app) in "Shr".
      iDestruct "Shr" as "[_ [$ _]]".
  Qed.

  (** A tail path holds no pointer cell. *)
  Lemma pctx_fat_ptrs {𝔅 𝔄} (K: pctx 𝔅 𝔄) n x l : pctx_fat K true = true → ⊢ pctx_ptrs K n x l.
  Proof.
    induction K in x, l |- *; simpl; try done; [|by apply IHK].
    intros [_ ?]%andb_prop. by apply IHK.
  Qed.

  (** The pointer ([b]) or the address of a hole on a tail path below a shared reference,
      from the evaluation of the place [r] of its referent (or, for [t], the pair of either and
      its flag [aligned]): the referent itself, or the address of the hole with its metadata
      ([widen]). *)
  Lemma wp_shr_vb_fat_gen {𝔅 𝔄'} E (K2: pctx 𝔅 𝔄') n (l: thin_ptr) (x: ~~𝔄') (r: place_expr)
      (P: iProp Σ) (t b: bool) :
    ↑naN ⊆ E → pctx_fat K2 true = true → pe_nonval r →
    pe_wp (pctx_mflag K2 b) E r (λ l0 pm0, ⌜l0 = l ∧ pm0 = syn_pmeta x⌝ ∗ tail_vfacts true x l ∗ P) -∗
    WP pe_eval t b (pctx_place K2 r) @ E
      {{ w, ⌜w = pe_tres t b (pctx_thin_ptr K2 n x l) (syn_pmeta (pctx_get K2 x))⌝ ∗ P }}.
  Proof.
    iIntros (HE Hf Hr) "WP". iApply wp_pe_eval.
    iApply (pctx_ptrs_pe_wp _ K2 n x l r b true P with "[WP] []");
      [done|intros _; by apply pctx_fat_ptail|done|by apply pctx_fat_mok|..].
    - rewrite andb_true_r. iApply (pe_wp_mono with "[] WP"). iIntros (l0 pm0) "[[-> ->] [$ $]]".
      iPureIntro. split; [done|]. intros _. split; [done|]. by rewrite Hf.
    - by iApply pctx_fat_ptrs.
    - iIntros (pm Hpm) "P _". iFrame. iPureIntro. destruct b; [by rewrite Hpm|done].
  Qed.

  (** The same below the shared reference [e] (the root one, or one loaded from its cell), with
      the obligation [pe_dok] of its dereference. *)
  Lemma wp_shr_vb_fat {𝔅 𝔄'} E κ (K2: pctx 𝔅 𝔄') n (l: thin_ptr) (x: ~~𝔄') (e: expr) (P: iProp Σ)
      (t b: bool) :
    ↑naN ⊆ E → pctx_fat K2 true = true →
    WP e @ E {{ w, ⌜w = MLitV (ptr_value l (syn_pmeta x))⌝ ∗
      pe_dok E (syn_kind 𝔄') (lm_strategy (syn_meta 𝔄')) l (syn_pmeta x) ∗ tail_vfacts true x l ∗ P }} -∗
    WP pe_eval t b (pctx_place (PShr κ K2) (PEVal e)) @ E
      {{ w, ⌜w = pe_tres t b (pctx_thin_ptr K2 n x l) (syn_pmeta (pctx_get K2 x))⌝ ∗ P }}.
  Proof.
    iIntros (HE Hf) "WP".
    iApply (wp_shr_vb_fat_gen E K2 n l x (PEPtr 𝔄' (PEVal e)) P t b with "[WP]"); [done..|].
    cbn [pe_wp]. iApply (wp_wand with "WP"). iIntros (v) "(-> & Dok & P)". iExists l, (syn_pmeta x).
    iSplit; [iPureIntro; split; [done|apply syn_kind_pmeta]|]. by iFrame.
  Qed.

  Lemma vroot_own_shr_val {𝔄} κ (lt: lty 𝔄) (x: ~~(at_thin_ptrₛ 𝔄)) D tid v :
    vroot_own (ShrLty lt κ) (inl (PlaceIn x)) D tid v -∗
      ⌜v = MLitV (ptr_value x.1 (syn_pmeta x.2))⌝ ∗ vroot_own (ShrLty lt κ) (inl (PlaceIn x)) D tid v.
  Proof.
    iIntros "Own". iDestruct "Own" as (d g Hle) "[Leaf %Hvin]".
    iDestruct "Leaf" as (x' Hx') "[%Hrep #Gho]". subst x'.
    destruct Hrep as (w & Hvw & Hw). have Hw0 := Hw.
    rewrite -ty_val_eq in Hw. apply syn_val_at_thin_ptr_gen in Hw as (Hw & _ & _).
    iSplit; [iPureIntro; by subst|]. iExists d, g. iSplit; [done|]. iSplit; [|done].
    iExists x. iSplit; [done|]. iSplit; [|done]. iPureIntro. by exists w.
  Qed.

  Local Lemma share_vplace_shr_tail_root_at {𝔅 𝔄'} E L κ (K2: pctx 𝔅 𝔄') (lt: lty 𝔅) α tid x ζm D v
      (r: place_expr) (t b: bool) :
    pe_nonval r → pctx_sfat K2 = true →
    lctx_lft_incl E L α (pctx_slft K2 κ) →
    (⌜v = MLitV (ptr_value x.1 (syn_pmeta x.2))⌝ -∗ ⌜lm_tvalid (syn_meta 𝔄')⌝ -∗ vptr_ok x.1 x.2 -∗
      pe_wp (pctx_mflag K2 b) (⊤ ∖ ↑advN) r (λ l0 pm0, ⌜l0 = x.1 ∧ pm0 = syn_pmeta x.2⌝)) -∗
    llft_ctx -∗ time_ctx -∗ elctx_interp E -∗ llctx_interp L -∗ ⧖D -∗ ⧗(S (S D)) -∗
    ⧗(lty_vnrc (pctx_plug (PShr κ K2) lt)) -∗
    vroot_own (pctx_plug (PShr κ K2) lt)
      (pctx_vrfn (PShr κ K2) x ζm (lty_rfn lt (pctx_get (PShr κ K2) x) ζm (pctx_vpath (PShr κ K2))))
      D tid v -∗
    WP pe_eval t b (pctx_place K2 r) @ ⊤ ∖ ↑advN {{ w,
      ⌜w = pe_tres t b (pctx_vloc (PShr κ K2) (lty_size lt) x) (syn_pmeta (pctx_get (PShr κ K2) x))⌝ ∗
      llctx_interp L ∗
      tctx_elt_interp tid
        (MLitV (ptr_value (pctx_vloc (PShr κ K2) (lty_size lt) x) (syn_pmeta (pctx_get (PShr κ K2) x))) ◁ᵥ
          &shr{α} (lty_fold lt)) (pctx_vloc (PShr κ K2) (lty_size lt) x, pctx_get (PShr κ K2) x) ∗
      ⧗(lty_vnrc (pctx_plug (PShr κ K2) lt)) ∗
      vroot_own (pctx_plug (PShr κ K2) lt)
        (pctx_vrfn (PShr κ K2) x ζm (lty_rfn lt (pctx_get (PShr κ K2) x) ζm (pctx_vpath (PShr κ K2))))
        D tid v }}.
  Proof.
    intros Hr Hsf. have Hf := pctx_sfat_fat K2 Hsf. revert Hf.
    iIntros (Hf Inclα) "WPa #LFT #TIME #E L #⧖ ⧗ ⧗p Own". simpl.
    iDestruct (vroot_own_shr_val with "Own") as (Hv) "Own".
    rewrite (pctx_fat_slft K2 true κ Hf) in Inclα.
    iDestruct (Inclα with "L E") as "#Inclα".
    set z := pctx_get K2 x.2.
    set lh := pctx_thin_ptr K2 (lty_size lt) x.2 x.1.
    have Hpmz : syn_pmeta z = syn_pmeta x.2 by apply (pctx_fat_pmeta K2 true).
    (* The shared view of the referent, and of the hole. *)
    iDestruct "Own" as (d g Hle) "[Leaf %Hvin]".
    iDestruct "Leaf" as (x' Hx') "[%Hrep #Gho]". subst x'.
    iDestruct (shr_ty_gho_vptr_ok with "Gho") as "#Vp".
    iMod (share_wp_credits with "TIME ⧗ ⧖") as "[£ #⧖S]"; [solve_ndisj|]. iApply wp_fupd.
    iDestruct (shr_bor_gho_view with "Gho") as "[%Hd V0]".
    iDestruct (lc_weaken (g + 1) with "£") as "£"; [rewrite /advance_credits; nia|].
    iMod (lc_fupd_elim_laterN with "£ V0") as "#V".
    iDestruct (shr_view_fat K2 κ lt _ _ _ _ _ (lty_size lt) with "V") as "#Vh"; [done|].
    iDestruct "Vh" as "(VPt & _)".
    iDestruct (vbytes_grd_valid with "VPt") as %Hvtable.
    iPoseProof "V" as "[VPt0 _]". iDestruct (vbytes_grd_valid with "VPt0") as %Hvtable0.
    iAssert ⌜lm_tvalid (syn_meta 𝔄')⌝%I as %Htv.
    { iPureIntro. by eapply lm_valid_tvalid, ty_vvalid_lm_valid. }
    iApply (wp_wand with "[WPa]").
    { iApply (wp_shr_vb_fat_gen _ K2 (lty_size lt) x.1 x.2 r True%I t b); [solve_ndisj|done|done|].
      iApply (pe_wp_mono with "[] (WPa [//] [//] Vp)"). iIntros (l0 pm0 [-> ->]). iSplit; [done|].
      iSplit; [|done]. iApply (tail_vfacts_intro with "Vp"). by eapply ty_vvalid_vbsize. }
    iIntros (w) "[-> _]". iModIntro. iSplit; [done|]. iFrame "L". iSplitR "⧗p".
    { iExists _. iSplit; [done|].
      rewrite -(val_own_intro_sep _ _ _ _ _ D); [|done|].
      2: { rewrite -ty_val_eq /=. exact (ptr_val_vvalid (lty_fold lt) lh z Hvtable). }
      iFrame "⧖". destruct D as [|D']; [lia|].
      iDestruct (shr_view_fat K2 κ lt _ _ _ _ _ (lty_size lt) with "V") as "#Vh'"; [done|].
      iDestruct (shr_view_depth_mono _ _ _ _ _ D' (S D') with "Vh'") as "#V'"; [lia|lia|].
      iApply (shr_bor_gho_of_view with "[]"); [|by iApply (shr_view_lft_mono with "Inclα V'")].
      iApply (vptr_ok_fat K2 true with "Vp"); [done|by eapply ty_vvalid_vbsize]. }
    iFrame "⧗p". iExists d, g. iSplit; [done|]. iSplit; [|done].
    iExists x. iSplit; [done|]. by iFrame "Gho".
  Qed.

  Local Lemma type_share_vplace_shr_tail_root {𝔅 𝔄'} E L p κ (K2: pctx 𝔅 𝔄') (lt: lty 𝔅) α :
    pctx_sfat K2 = true →
    lctx_lft_incl E L α (pctx_slft K2 κ) →
    lctx_lft_alive E L (pctx_lft (PShr κ K2)) →
    share_wp E L p (PShr κ K2) α lt (lty_fold lt) lt 0.
  Proof.
    iIntros (Hsf Inclα Alv t b tid x ζm D v Hp Hwf) "#LFT #LCNT #TIME #PROPH #UNIQ #E L #⧖ ⧗ _ _ ⧗p Own".
    have ?: Closed [] p by eapply eval_path_closed.
    iApply (wp_wand with "[-]").
    { iApply (share_vplace_shr_tail_root_at E L κ K2 lt α tid x ζm D v (PEPtr 𝔄' (PEVal p)) t b
        with "[] LFT TIME E L ⧖ ⧗ ⧗p Own"); [done|done|done|].
      iIntros (-> Htv) "#Vp". cbn [pe_wp]. iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->".
      iExists x.1, (syn_pmeta x.2). iSplit; [iPureIntro; split; [done|apply syn_kind_pmeta]|].
      iSplit; [by iApply (vptr_ok_dok with "Vp")|done]. }
    iIntros (w) "($ & $ & $ & ⧗p & Own)". iExists _. iSplit; [done|].
    iEval (rewrite vplace_own_open). iSplit; [done|]. iExists D. by iFrame.
  Qed.

  (** The same at the root [ptr_value l pm] of a place rooted at the evaluation of the referent
      ([PELocal]: the pair of the pointer and the flag [aligned]): the program of the second part
      of the projection rules ([type_share_proj_instr]). *)
  Lemma type_share_vplace_shr_tail_root_local_instr {𝔅 𝔄'} E L I l pm κ (K2: pctx 𝔅 𝔄') (lt: lty 𝔅) α :
    pctx_sfat K2 = true →
    lctx_lft_incl E L α (pctx_slft K2 κ) →
    typed_instr E L I +[MLitV (ptr_value l pm) ◁ₗ pctx_plug (PShr κ K2) lt]
      (&ˢ (pe_ptr (pctx_place K2 (PELocal (pe_tres true (pctx_mflag K2 true) l pm)))))
      (λ v, +[v ◁ᵥ &shr{α} (lty_fold lt); MLitV (ptr_value l pm) ◁ₗ pctx_plug (PShr κ K2) lt])
      (λ post '-[x], post -[(pctx_vloc (PShr κ K2) (lty_size lt) x.1,
        pctx_get (PShr κ K2) x.1); x]).
  Proof.
    intros Hsf Inclα. apply type_share_root_local_instr.
    { intros Hwf. apply pe_ptr_closed, pctx_place_closed.
      split; [exact (pctx_pclosed_of_wf (PShr κ K2) _ Hwf)|apply is_closed_of_val]. }
    iIntros (tid x ζm D Hwf) "#LFT #LCNT #TIME #E L #⧖ ⧗ ⧗p Own".
    iApply (share_vplace_shr_tail_root_at E L κ K2 lt α tid x ζm D _ _ false true
      with "[] LFT TIME E L ⧖ ⧗ ⧗p Own"); [done|done|done|].
    iIntros (Hv _) "_".
    iApply (pe_wp_local_tup _ (pctx_mflag K2 true) _ l pm x.1 (syn_pmeta x.2)); [done|done|intros ??; congruence|].
    by iPureIntro.
  Qed.

  Local Lemma type_share_vplace_shr_tail_vroot {𝔄 𝔅 𝔄'} E L p (K1: pctx (at_thin_ptrₛ 𝔄') 𝔄)
      `{!PctxNoShr K1} `{!PctxVRoot K1} κ (K2: pctx 𝔅 𝔄') (lt: lty 𝔅) α :
    let K := pctx_app K1 (PShr κ K2) in
    pctx_sfat K2 = true →
    lctx_lft_incl E L α (pctx_slft K2 κ) →
    lctx_lft_alive E L (pctx_lft K) →
    share_wp E L p K α lt (lty_fold lt) lt 0.
  Proof.
    intros K Hsf Inclα Alv t b tid x₀ ζm D v Hp Hwf. have Hf := pctx_sfat_fat K2 Hsf.
    rewrite /K pctx_plug_app pctx_vrfn_app_shr pctx_vprog_app //.
    rewrite /K pctx_plug_app in Hwf. rewrite pctx_vloc_app_shr pctx_get_app /=.
    iIntros "#LFT #LCNT #TIME #PROPH #UNIQ #E L #⧖ ⧗ _ _ ⧗p Own".
    have ?: Closed [] p by eapply eval_path_closed.
    set y := pctx_get K1 x₀. set z := pctx_get K2 y.2.
    set lh := pctx_thin_ptr K2 (lty_size lt) y.2 y.1.
    rewrite (pctx_fat_slft K2 true κ Hf) in Inclα.
    iDestruct (Inclα with "L E") as "#Inclα".
    iDestruct (Alv with "LCNT L E") as "#Alv".
    iMod (share_wp_credits with "TIME ⧗ ⧖") as "[£ #⧖S]"; [solve_ndisj|]. iApply wp_fupd.
    iMod (llctx_interp_make_guarded with "L") as (γh) "[H1 [H2 [#Ghalf #Halfback]]]";
      [solve_ndisj|].
    iAssert (fractional.half γh &&{↑NllftG}&&> @[pctx_lft K1])%I
      as "#Hu".
    { iApply (guards_transitive with "Ghalf"). iApply (guards_transitive with "Alv").
      iApply llftl_incl_trans; [iApply pctx_lft_app_shr; exact (pctx_no_opened_shr_of_wf _ _ _ _ Hwf)|]. iApply llftl_intersect_incl_l. }
    iDestruct (lc_weaken (pshr_cred D) with "£") as "£a";
      [have := pshr_cred_step D; lia|].
    (* The stored fat pointer, loaded once. *)
    iApply (wp_wand with "[- ⧗p H2]").
    { iApply (wp_shr_vb_fat _ κ K2 (lty_size lt) y.1 y.2 _ (∃ dh, ⌜dh < D⌝ ∗ vptr_ok y.1 y.2 ∗
        fractional.half γh ∗ vroot_own (pctx_plug K1 (ShrLty (pctx_plug K2 lt) κ))
          (pctx_vrfn K1 x₀ ζm (inl (PlaceIn y))) D tid v ∗
        shr_view κ (lty_fold (pctx_plug K2 lt)) y.2 dh D tid y.1)%I t b); [solve_ndisj|done|].
      iApply (wp_pshr_open_val _ K1 κ (pctx_plug K2 lt) (pctx_plug K2 lt) x₀ ζm D tid _ p
        (fractional.half γh) with "LFT PROPH UNIQ Hu H1 £a ⧖ [] Own");
        [solve_ndisj|done|done|done|..].
      { iApply wp_wand; [by iApply wp_eval_path|]. by iIntros (?) "->". }
      iIntros (dh Hdh [Hin1 Hvin]) "#Vp H1 Own _ #V". iSplit; [done|].
      iPoseProof "V" as "[VPt0 _]". iDestruct (vbytes_grd_valid with "VPt0") as %Hvtable0.
      (iSplitR; [iApply (vptr_ok_dok with "Vp"); by eapply lm_valid_tvalid, ty_vvalid_lm_valid|]) || (iApply (pe_dokm_intro with "[]"); [iApply pe_dokm_own; iApply (vptr_ok_dok with "Vp"); by eapply lm_valid_tvalid, ty_vvalid_lm_valid|]).
      iSplitR; [iApply (tail_vfacts_intro with "Vp"); by eapply ty_vvalid_vbsize|].
      iExists dh. by iFrame "H1 Own V Vp". }
    iIntros (w) "(-> & %dh & %Hdh & #Vp & H1 & Own & #V)".
    iDestruct (shr_view_fat K2 κ lt _ _ _ _ _ (lty_size lt) with "V") as "#Vh"; [done|].
    iDestruct "Vh" as "(VPt & _)".
    iDestruct (vbytes_grd_valid with "VPt") as %Hvtable.
    iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
    iModIntro. iSplit; [done|]. iFrame "L". iSplitR "Own ⧗p".
    { iExists _. iSplit; [done|].
      rewrite -(val_own_intro_sep _ _ _ _ _ D); [|done|].
      2: { rewrite -ty_val_eq /=. exact (ptr_val_vvalid (lty_fold lt) lh z Hvtable). }
      iFrame "⧖". destruct D as [|D']; [lia|].
      iDestruct (shr_view_fat K2 κ lt _ _ _ _ _ (lty_size lt) with "V") as "#Vh'"; [done|].
      iDestruct (shr_view_depth_mono _ _ _ _ _ D' (S D') with "Vh'") as "#V'"; [lia|lia|].
      iApply (shr_bor_gho_of_view with "[]"); [|by iApply (shr_view_lft_mono with "Inclα V'")].
      iPoseProof "V" as "[VPt0 _]". iDestruct (vbytes_grd_valid with "VPt0") as %Hvtable0.
      iApply (vptr_ok_fat K2 true with "Vp"); [done|by eapply ty_vvalid_vbsize]. }
    iExists _. iSplit; [done|]. by iApply (vplace_own_close with "⧖ ⧗p").
  Qed.

  Local Lemma pctx_holeb_eq {𝔅 𝔄} (K: pctx 𝔅 𝔄) :
    pctx_holeb K = true →
    ∃ Heq: 𝔅 = 𝔄, match Heq in _ = 𝔄 return pctx 𝔅 𝔄 → Prop with eq_refl => λ K, K = PHole end K.
  Proof. destruct K; try done. intros _. by exists eq_refl. Qed.

  Local Lemma pctx_vroot_app_nhole {ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) (X: pctx ℭ 𝔅) :
    pctx_holeb K1 = false → PctxVRoot (pctx_app K1 X) → PctxVRoot K1.
  Proof. destruct K1; done. Qed.

  (** The rule, for the root shared reference ([K1 = PHole]) or one stored at the hole of [K1]
      ([K1]'s borrows need only be alive during the instruction). *)
  Lemma type_share_vplace_shr_tail {𝔄 𝔅 𝔄'} E L p (K1: pctx (at_thin_ptrₛ 𝔄') 𝔄)
      `{!PctxNoShr K1} κ (K2: pctx 𝔅 𝔄') (lt: lty 𝔅) α
      `{!PctxVRoot (pctx_app K1 (PShr κ K2))} :
    let K := pctx_app K1 (PShr κ K2) in
    pctx_sfat K2 = true →
    lctx_lft_incl E L α (pctx_slft K2 κ) → lctx_lft_alive E L (pctx_lft K) →
    share_wp E L p K α lt (lty_fold lt) lt 0.
  Proof.
    rename select (PctxVRoot _) into HR.
    destruct (pctx_holeb K1) eqn:Hb.
    - destruct (pctx_holeb_eq K1 Hb) as [Heq HK]. subst 𝔄. simpl in HK. subst K1.
      apply type_share_vplace_shr_tail_root.
    - have ? := pctx_vroot_app_nhole K1 _ Hb HR. intros K.
      by apply type_share_vplace_shr_tail_vroot.
  Qed.

  (** * The parts of split slices below a shared reference

      A hole reached from a shared reference by parts of split slices of sized elements whose
      other parts are slice place types ([pctx_rtail]): right parts and left parts (e.g. the
      middle part of [[a, rest @ .., b]], a left part at [EndLength]). Its shared view is a part
      of the view of the referent ([shr_view_rtail]), and its pointer is computed from the
      metadata of the referent ([pe_wp_rtail]: a right part by [sub_ptr], the address
      [from * size] further and the length [from] less; a left part at the same address with
      the length of the part). *)
  Fixpoint pctx_rtail {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool :=
    match K with
    | PHole => true
    | @PConcatL _ _ _ 𝔄' K r _ => syn_sized 𝔄' && lty_sshapeb r && pctx_rtail K
    | @PConcatR _ _ _ 𝔄' l K _ => syn_sized 𝔄' && lty_sshapeb l && pctx_rtail K
    | _ => false
    end.

  Lemma pctx_rtail_slft {𝔅 𝔄} (K: pctx 𝔅 𝔄) κ : pctx_rtail K = true → pctx_slft K κ = κ.
  Proof. induction K; simpl; try done; intros [_ ?]%andb_prop; by apply IHK. Qed.

  (** Along a tail path of a slice, the hole has the alignment fact of the root. *)
  Lemma vptr_ok_rtail {𝔅 𝔄} (K: pctx 𝔅 𝔄) n x l :
    pctx_rtail K = true → vptr_ok l x -∗ vptr_ok (pctx_thin_ptr K n x l) (pctx_get K x).
  Proof.
    induction K as [| | | | | | |𝔅 𝔄' K IH r px|𝔅 𝔄' l' K IH px| | | | | |𝔅 𝔄s ltS0 pxS wS K IH] in x, l |- *;
      simpl; intros Hr; try done.
    - by iIntros "$".
    - apply andb_prop in Hr as [[Hs _]%andb_prop Hr]. have ? : Sized 𝔄' by apply Is_true_true_2.
      iIntros "Vp". iApply (IH _ _ Hr). iEval (rewrite vptr_ok_slice) in "Vp".
      rewrite vptr_ok_slice. iExact "Vp".
    - apply andb_prop in Hr as [[Hs _]%andb_prop Hr]. have ? : Sized 𝔄' by apply Is_true_true_2.
      iIntros "Vp". iApply (IH _ _ Hr). iEval (rewrite vptr_ok_slice) in "Vp".
      rewrite vptr_ok_slice. iDestruct "Vp" as %Ha. iPureIntro.
      apply thin_ptr_aligned_shift_nat; [done|]. apply Nat.divide_mul_r.
      rewrite /syn_bsize /syn_align. apply mty_align_divide, syn_mty_wf.
  Qed.

  Local Lemma concat_drop_uniform {A} (fbss: list (list A)) sz k :
    Forall (λ fb, length fb = sz) fbss →
    drop (k * sz) (concat fbss) = concat (drop k fbss) ∧ take (k * sz) (concat fbss) = concat (take k fbss).
  Proof.
    revert fbss. induction k as [|k IH]; intros fbss Hf; [done|].
    destruct Hf as [|fb fbss Hfb Hf]; [by rewrite /= drop_nil take_nil|].
    replace (S k * sz) with (length fb + k * sz) by (simpl; lia). simpl.
    rewrite drop_app_add take_app_add. destruct (IH fbss Hf) as [-> ->]. done.
  Qed.

  (** The frozen bytes of a slice: those of the rest after its first [k] elements, and back. *)
  Lemma vbytes_frz_slice_drop {𝔄} `{!Sized 𝔄} (ty: type 𝔄) l (xs: list (~~𝔄)) fbs k :
    ArrayLen (length xs) → k ≤ length xs →
    vbytes_frz (slice_ty ty) l xs fbs ⊢
    vbytes_frz (slice_ty ty) (l +ₗ (k * syn_bsize 𝔄)%nat) (drop k xs) (drop (k * syn_bsize 𝔄) fbs) ∗
    (vbytes_frz (slice_ty ty) (l +ₗ (k * syn_bsize 𝔄)%nat) (drop k xs) (drop (k * syn_bsize 𝔄) fbs) -∗
      vbytes_frz (slice_ty ty) l xs fbs).
  Proof.
    intros ? Hk. have ? : ArrayLen (length (drop k xs)) by apply (array_len_le (length xs)); [|rewrite length_drop; lia].
    rewrite !vbytes_frz_slice_elems. iIntros "(%fbss & -> & Es & Pad)".
    iAssert ⌜Forall (λ fb, length fb = syn_bsize 𝔄) fbss ∧ length fbss = length xs⌝%I as %[Hf Hl].
    { iDestruct (big_sepL2_length with "Es") as %Hl.
      iAssert ⌜∀ j fb, fbss !! j = Some fb → length fb = syn_bsize 𝔄⌝%I as %Hj.
      { iIntros (j fb Hj). destruct (lookup_lt_is_Some_2 xs j) as [x Hx]; [apply lookup_lt_Some in Hj; lia|].
        iDestruct (big_sepL2_lookup with "Es") as "E"; [done|done|]. by iApply bytes_frz_length. }
      iPureIntro. split; [by apply Forall_lookup|done]. }
    destruct (concat_drop_uniform fbss (syn_bsize 𝔄) k Hf) as [Hd Ht].
    iAssert ⌜thin_ptr_aligned l (syn_align 𝔄)⌝%I as %Hal.
    { iDestruct "Pad" as "[_ %Hal]". iPureIntro. move: Hal. by rewrite syn_align_array. }
    have Hal' : thin_ptr_aligned (l +ₗ (k * syn_bsize 𝔄)%nat) (syn_align 𝔄).
    { apply thin_ptr_aligned_shift_nat; [done|]. apply Nat.divide_mul_r.
      rewrite /syn_bsize /syn_align. apply mty_align_divide, syn_mty_wf. }
    rewrite -{1}(take_drop k xs) -{1}(take_drop k fbss).
    iDestruct (big_sepL2_app_inv with "Es") as "[Es1 Es2]"; [left; rewrite !length_take; lia|].
    iSplitL "Es2".
    - iExists (drop k fbss). iSplit; [by rewrite Hd|]. iSplitL; [|by iApply struct_pad_array].
      iApply (big_sepL2_mono with "Es2"). intros j x fb _ _. rewrite length_take Nat.min_l //.
      by rewrite shift_thin_ptr_stride.
    - iIntros "(%fbss' & %Hd' & Es2' & _)". iExists (take k fbss ++ fbss').
      iSplit; [iPureIntro; by rewrite concat_app -Ht -Hd' take_drop|]. iFrame "Pad".
      rewrite -{3}(take_drop k xs). iApply (big_sepL2_app with "Es1").
      iApply (big_sepL2_mono with "Es2'"). intros j x fb _ _. rewrite length_take Nat.min_l //.
      by rewrite shift_thin_ptr_stride.
  Qed.

  (** The frozen bytes of a slice: those of its first [k] elements, and back. *)
  Lemma vbytes_frz_slice_take {𝔄} `{!Sized 𝔄} (ty: type 𝔄) l (xs: list (~~𝔄)) fbs k :
    ArrayLen (length xs) → k ≤ length xs →
    vbytes_frz (slice_ty ty) l xs fbs ⊢
    vbytes_frz (slice_ty ty) l (take k xs) (take (k * syn_bsize 𝔄) fbs) ∗
    (vbytes_frz (slice_ty ty) l (take k xs) (take (k * syn_bsize 𝔄) fbs) -∗
      vbytes_frz (slice_ty ty) l xs fbs).
  Proof.
    intros ? Hk. have ? : ArrayLen (length (take k xs)) by apply (array_len_le (length xs)); [|rewrite length_take; lia].
    rewrite !vbytes_frz_slice_elems. iIntros "(%fbss & -> & Es & Pad)".
    iAssert ⌜Forall (λ fb, length fb = syn_bsize 𝔄) fbss ∧ length fbss = length xs⌝%I as %[Hf Hl].
    { iDestruct (big_sepL2_length with "Es") as %Hl.
      iAssert ⌜∀ j fb, fbss !! j = Some fb → length fb = syn_bsize 𝔄⌝%I as %Hj.
      { iIntros (j fb Hj). destruct (lookup_lt_is_Some_2 xs j) as [x Hx]; [apply lookup_lt_Some in Hj; lia|].
        iDestruct (big_sepL2_lookup with "Es") as "E"; [done|done|]. by iApply bytes_frz_length. }
      iPureIntro. split; [by apply Forall_lookup|done]. }
    destruct (concat_drop_uniform fbss (syn_bsize 𝔄) k Hf) as [Hd Ht].
    iAssert ⌜thin_ptr_aligned l (syn_align 𝔄)⌝%I as %Hal.
    { iDestruct "Pad" as "[_ %Hal]". iPureIntro. move: Hal. by rewrite syn_align_array. }
    rewrite -{1}(take_drop k xs) -{1}(take_drop k fbss).
    iDestruct (big_sepL2_app_inv with "Es") as "[Es1 Es2]"; [left; rewrite !length_take; lia|].
    iSplitL "Es1".
    - iExists (take k fbss). iSplit; [by rewrite Ht|]. iFrame "Es1". by iApply struct_pad_array.
    - iIntros "(%fbss' & %Ht' & Es1' & _)". iExists (fbss' ++ drop k fbss).
      iSplit; [iPureIntro; by rewrite concat_app -Ht' -Hd take_drop|]. iFrame "Pad".
      iEval (rewrite -{1}(take_drop k xs)). iApply (big_sepL2_app with "Es1' Es2").
  Qed.

  (** The shared view of the first [k] elements of a slice. *)
  Lemma shr_view_slice_take {𝔄} `{!Sized 𝔄} κ (ty: type 𝔄) (ys: list (~~𝔄)) k d g tid l :
    k ≤ length ys →
    shr_view κ (slice_ty ty) ys d g tid l -∗
    shr_view κ (slice_ty ty) (take k ys) d g tid l.
  Proof.
    iIntros (Hk) "#[[%Hv (%fbs & #G)] Shr]". have ? : ArrayLen (length ys) := slice_ty_vvalid_len _ _ _ Hv.
    have Hsz : ∀ zs, ty_vsize (slice_ty ty) zs = (length zs * syn_bsize 𝔄)%nat.
    { intros zs. by rewrite /ty_vsize -ty_vmty_eq syn_vmty_slice // /syn_bsize. }
    iSplit; [iSplit|].
    - iPureIntro. move: Hv. rewrite !slice_ty_vvalid !Hsz length_take. intros [Hr Hi]. split.
      + apply (ptr_valid_range_le _ _ _ Hr). nia.
      + move: Hi. rewrite /int_in_range /=. lia.
    - iExists (take (k * syn_bsize 𝔄) fbs). iApply (guards_weaken_rhs_wand with "G").
      iIntros "!> P". by iApply (vbytes_frz_slice_take with "P").
    - iEval (rewrite /= -{1}(take_drop k ys) big_sepL_app) in "Shr". iDestruct "Shr" as "[$ _]".
  Qed.

  (** The shared view of the rest of a slice after its first [k] elements. *)
  Lemma shr_view_slice_drop {𝔄} `{!Sized 𝔄} κ (ty: type 𝔄) (ys: list (~~𝔄)) k d g tid l :
    k ≤ length ys →
    shr_view κ (slice_ty ty) ys d g tid l -∗
    shr_view κ (slice_ty ty) (drop k ys) d g tid (l +ₗ (k * syn_bsize 𝔄)%nat).
  Proof.
    iIntros (Hk) "#[[%Hv (%fbs & #G)] Shr]". have ? : ArrayLen (length ys) := slice_ty_vvalid_len _ _ _ Hv.
    have Hsz : ∀ zs, ty_vsize (slice_ty ty) zs = (length zs * syn_bsize 𝔄)%nat.
    { intros zs. by rewrite /ty_vsize -ty_vmty_eq syn_vmty_slice // /syn_bsize. }
    iSplit; [iSplit|].
    - iPureIntro. move: Hv. rewrite !slice_ty_vvalid !Hsz length_drop. intros [Hr Hi]. split.
      + apply (ptr_valid_range_shift _ _ _ _ Hr). rewrite -Nat.mul_add_distr_r (Nat.add_comm k) Nat.sub_add; [apply Nat.le_refl|exact Hk].
      + move: Hi. rewrite /int_in_range /=. lia.
    - iExists (drop (k * syn_bsize 𝔄) fbs). iApply (guards_weaken_rhs_wand with "G").
      iIntros "!> P". by iApply (vbytes_frz_slice_drop with "P").
    - iEval (rewrite /= -{1}(take_drop k ys) big_sepL_app) in "Shr". iDestruct "Shr" as "[_ $]".
  Qed.

  (** The shared view of a hole on the parts of split slices, from that of the root. *)
  Lemma shr_view_rtail {𝔅 𝔄} (K: pctx 𝔅 𝔄) κ (lt: lty 𝔅) y d g tid l n :
    pctx_rtail K = true → lty_vin (pctx_plug K lt) y →
    shr_view κ (lty_fold (pctx_plug K lt)) y d g tid l -∗
    shr_view κ (lty_fold lt) (pctx_get K y) d g tid (pctx_thin_ptr K n y l).
  Proof.
    induction K as [| | | | | | |𝔅 𝔄s K IH r0 px|𝔅 𝔄s l0 K IH px| | | | | |𝔅 𝔄s ltS0 pxS wS K IH] in y, l, lt |- *; simpl; try done.
    - by iIntros (_ _) "$".
    - intros [[Hz Hs]%andb_prop Hr]%andb_prop (_ & Hk & Hf & Hv & _).
      have ? : Sized 𝔄s by apply Is_true_true_2.
      destruct (lty_sshape_fold r0) as [ty Hty]; [by apply lty_sshapeb_sshape|].
      iIntros "V". iApply IH; [done|done|]. rewrite Hf Hty. iApply (shr_view_slice_take with "[V]"); [done|].
      by rewrite -Hty -Hf.
    - intros [[Hz Hs]%andb_prop Hr]%andb_prop (_ & Hk & Hf & _ & Hv).
      have ? : Sized 𝔄s by apply Is_true_true_2.
      destruct (lty_sshape_fold l0) as [ty Hty]; [by apply lty_sshapeb_sshape|].
      iIntros "V". iApply IH; [done|done|]. rewrite -Hf Hty. iApply (shr_view_slice_drop with "[V]"); [done|].
      by rewrite -Hty.
  Qed.
  (** The address and the pointer (at [b]) of a hole on the parts of split slices below the
      place expression [r] of the root: [PESubR] and [PESubL] compute them from the metadata of
      the root, a valid length ([pm_valid]). *)
  Lemma pe_wp_rtail {𝔅 𝔄} E (K: pctx 𝔅 𝔄) (lt: lty 𝔅) n x (l: thin_ptr) r (b: bool) (R: iProp Σ) :
    pctx_rtail K = true → pctx_pclosed K →
    pe_wp (pctx_mflag K b) E r (λ l0 pm0, ⌜l0 = l ∧ pm0 = syn_pmeta x ∧ lty_vin (pctx_plug K lt) x ∧
      pm_valid (syn_pmeta x)⌝ ∗ R) -∗
    pe_wp b E (pctx_place K r) (λ l0 pm0, ⌜l0 = pctx_thin_ptr K n x l ∧
      (b → pm0 = syn_pmeta (pctx_get K x))⌝ ∗ R).
  Proof.
    induction K as [| | | | | | |𝔅 𝔄s K IH r0 px|𝔅 𝔄s l0 K IH px| | | | | |𝔅 𝔄s ltS0 pxS wS K IH] in x, l, r, lt |- *; simpl; try done.
    - intros _ _. iIntros "H". iApply (pe_wp_mono with "[] H"). iIntros (l1 pm1) "[(-> & -> & _) $]". done.
    - intros [_ Hr]%andb_prop [Hc HKc]. iIntros "H". iApply (IH with "[H]"); [done|done|]. cbn [pe_wp].
      iSplit; [done|]. iApply (pe_wp_mono with "[] H"). iIntros (l1 pm1) "[(-> & -> & (%Hok & %Hk & _ & %Hv & _) & %Hval) R]".
      iFrame "R". iPureIntro. split_and!; [done| |done| |done|].
      + intros _. exists (length x). split; [done|]. split; [done|]. exact Hval.
      + by rewrite /= length_take Nat.min_l.
      + move: Hval. rewrite /= length_take /int_in_range /=. lia.
    - intros [_ Hr]%andb_prop [Hc HKc]. iIntros "H". iApply (IH with "[H]"); [done|done|]. cbn [pe_wp].
      iSplit; [done|]. iApply (pe_wp_mono with "[] H"). iIntros (l1 pm1) "[(-> & -> & (%Hok & %Hk & _ & _ & %Hv) & %Hval) R]".
      iFrame "R". iPureIntro. split_and!; [done| |done| |done|].
      + intros _. exists (length x). split; [done|]. split; [done|]. exact Hval.
      + by rewrite /= length_drop.
      + move: Hval. rewrite /= length_drop /int_in_range /=. lia.
  Qed.

  (** The pointer ([b]) or the address of a hole on the parts of split slices below a shared
      reference, from the evaluation of the place [r] of its referent (or, for [t], the pair of
      either and its flag [aligned]). *)
  Lemma wp_shr_vb_rtail_gen {𝔅 𝔄'} E (K2: pctx 𝔅 𝔄') (lt: lty 𝔅) n (l: thin_ptr) (x: ~~𝔄')
      (r: place_expr) (P: iProp Σ) (t b: bool) :
    pctx_rtail K2 = true → pctx_pclosed K2 →
    pe_wp (pctx_mflag K2 b) E r (λ l0 pm0, ⌜l0 = l ∧ pm0 = syn_pmeta x ∧ lty_vin (pctx_plug K2 lt) x ∧
      pm_valid (syn_pmeta x)⌝ ∗ P) -∗
    WP pe_eval t b (pctx_place K2 r) @ E
      {{ w, ⌜w = pe_tres t b (pctx_thin_ptr K2 n x l) (syn_pmeta (pctx_get K2 x))⌝ ∗ P }}.
  Proof.
    iIntros (Hr Hc) "H". iDestruct (pe_wp_rtail _ K2 lt n x l _ b P Hr Hc with "H") as "H".
    iApply wp_pe_eval. iApply (pe_wp_mono with "[] H"). iIntros (l1 pm1) "[%Hw $]".
    destruct Hw as [-> Hpm]. iPureIntro. destruct b; [by rewrite Hpm|done].
  Qed.

  (** The same below the shared reference [e]. *)
  Lemma wp_shr_vb_rtail {𝔅 𝔄'} E κ (K2: pctx 𝔅 𝔄') (lt: lty 𝔅) n (l: thin_ptr) (x: ~~𝔄') (e: expr)
      (P: iProp Σ) (t b: bool) :
    pctx_rtail K2 = true → pctx_pclosed K2 →
    WP e @ E {{ w, ⌜w = MLitV (ptr_value l (syn_pmeta x)) ∧ lty_vin (pctx_plug K2 lt) x ∧
      pm_valid (syn_pmeta x)⌝ ∗ pe_dok E (syn_kind 𝔄') (lm_strategy (syn_meta 𝔄')) l (syn_pmeta x) ∗
      P }} -∗
    WP pe_eval t b (pctx_place (PShr κ K2) (PEVal e)) @ E
      {{ w, ⌜w = pe_tres t b (pctx_thin_ptr K2 n x l) (syn_pmeta (pctx_get K2 x))⌝ ∗ P }}.
  Proof.
    iIntros (Hr Hc) "WP".
    iAssert (pe_wp (pctx_mflag K2 b) E (PEPtr 𝔄' (PEVal e)) (λ l0 pm0, ⌜l0 = l ∧
      pm0 = syn_pmeta x ∧ lty_vin (pctx_plug K2 lt) x ∧ pm_valid (syn_pmeta x)⌝ ∗ P))%I with "[WP]" as "H".
    { cbn [pe_wp]. iApply (wp_wand with "WP"). iIntros (v) "(%Hw & Dok & P)". destruct Hw as (-> & Hv & Hpm). iExists l, (syn_pmeta x).
      iSplit; [iPureIntro; split; [done|apply syn_kind_pmeta]|]. iFrame "Dok P". iPureIntro. split_and!; [done|done|done|done]. }
    by iApply (wp_shr_vb_rtail_gen E K2 lt n l x (PEPtr 𝔄' (PEVal e)) P t b Hr Hc with "H").
  Qed.

  (** The share of a hole on the parts of split slices below a shared reference. *)
  Local Lemma share_vplace_shr_rtail_root_at {𝔅 𝔄'} E L κ (K2: pctx 𝔅 𝔄') (lt: lty 𝔅) α tid x ζm D v
      (r: place_expr) (t b: bool) :
    pctx_rtail K2 = true → pctx_pclosed K2 →
    lctx_lft_incl E L α (pctx_slft K2 κ) →
    (⌜v = MLitV (ptr_value x.1 (syn_pmeta x.2))⌝ -∗ ⌜lm_tvalid (syn_meta 𝔄')⌝ -∗ vptr_ok x.1 x.2 -∗
      pe_wp (pctx_mflag K2 b) (⊤ ∖ ↑advN) r (λ l0 pm0, ⌜l0 = x.1 ∧ pm0 = syn_pmeta x.2⌝)) -∗
    llft_ctx -∗ time_ctx -∗ elctx_interp E -∗ llctx_interp L -∗ ⧖D -∗ ⧗(S (S D)) -∗
    ⧗(lty_vnrc (pctx_plug (PShr κ K2) lt)) -∗
    vroot_own (pctx_plug (PShr κ K2) lt)
      (pctx_vrfn (PShr κ K2) x ζm (lty_rfn lt (pctx_get (PShr κ K2) x) ζm (pctx_vpath (PShr κ K2))))
      D tid v -∗
    WP pe_eval t b (pctx_place K2 r) @ ⊤ ∖ ↑advN {{ w,
      ⌜w = pe_tres t b (pctx_vloc (PShr κ K2) (lty_size lt) x) (syn_pmeta (pctx_get (PShr κ K2) x))⌝ ∗
      llctx_interp L ∗
      tctx_elt_interp tid
        (MLitV (ptr_value (pctx_vloc (PShr κ K2) (lty_size lt) x) (syn_pmeta (pctx_get (PShr κ K2) x))) ◁ᵥ
          &shr{α} (lty_fold lt)) (pctx_vloc (PShr κ K2) (lty_size lt) x, pctx_get (PShr κ K2) x) ∗
      ⧗(lty_vnrc (pctx_plug (PShr κ K2) lt)) ∗
      vroot_own (pctx_plug (PShr κ K2) lt)
        (pctx_vrfn (PShr κ K2) x ζm (lty_rfn lt (pctx_get (PShr κ K2) x) ζm (pctx_vpath (PShr κ K2))))
        D tid v }}.
  Proof.
    iIntros (Hf Hc Inclα) "WPa #LFT #TIME #E L #⧖ ⧗ ⧗p Own". simpl.
    iDestruct (vroot_own_shr_val with "Own") as (Hv) "Own".
    rewrite (pctx_rtail_slft K2 κ Hf) in Inclα.
    iDestruct (Inclα with "L E") as "#Inclα".
    set z := pctx_get K2 x.2.
    set lh := pctx_thin_ptr K2 (lty_size lt) x.2 x.1.
    (* The shared view of the referent, and of the hole. *)
    iDestruct "Own" as (d g Hle) "[Leaf %Hvin]".
    iDestruct "Leaf" as (x' Hx') "[%Hrep #Gho]". subst x'.
    iDestruct (shr_ty_gho_vptr_ok with "Gho") as "#Vp".
    iMod (share_wp_credits with "TIME ⧗ ⧖") as "[£ #⧖S]"; [solve_ndisj|]. iApply wp_fupd.
    iDestruct (shr_bor_gho_view with "Gho") as "[%Hd V0]".
    iDestruct (lc_weaken (g + 1) with "£") as "£"; [rewrite /advance_credits; nia|].
    iMod (lc_fupd_elim_laterN with "£ V0") as "#V".
    iDestruct (shr_view_rtail K2 κ lt _ _ _ _ _ (lty_size lt) with "V") as "#Vh"; [done|done|].
    iDestruct "Vh" as "(VPt & _)".
    iDestruct (vbytes_grd_valid with "VPt") as %Hvtable.
    iAssert ⌜ty_vvalid (lty_fold (pctx_plug K2 lt)) x.1 x.2⌝%I as %Hv0.
    { iDestruct "V" as "((%Hv0 & _) & _)". done. }
    have Hpv := ty_vvalid_pm_valid _ _ _ Hv0.
    iAssert ⌜lm_tvalid (syn_meta 𝔄')⌝%I as %Htv.
    { iPureIntro. by eapply lm_valid_tvalid, ty_vvalid_lm_valid. }
    iApply (wp_wand with "[WPa]").
    { iApply (wp_shr_vb_rtail_gen _ K2 lt (lty_size lt) x.1 x.2 r True%I t b Hf Hc).
      iApply (pe_wp_mono with "[] (WPa [//] [//] Vp)"). iIntros (l0 pm0 [-> ->]).
      iSplit; [iPureIntro; split_and!; done|done]. }
    iIntros (w) "[-> _]". iModIntro. iSplit; [done|]. iFrame "L". iSplitR "⧗p".
    { iExists _. iSplit; [done|].
      rewrite -(val_own_intro_sep _ _ _ _ _ D); [|done|].
      2: { rewrite -ty_val_eq /=. exact (ptr_val_vvalid (lty_fold lt) lh z Hvtable). }
      iFrame "⧖". destruct D as [|D']; [lia|].
      iDestruct (shr_view_rtail K2 κ lt _ _ _ _ _ (lty_size lt) with "V") as "#Vh'"; [done|done|].
      iDestruct (shr_view_depth_mono _ _ _ _ _ D' (S D') with "Vh'") as "#V'"; [lia|lia|].
      iApply (shr_bor_gho_of_view with "[]");
        [by iApply (vptr_ok_rtail K2 with "Vp")|by iApply (shr_view_lft_mono with "Inclα V'")]. }
    iFrame "⧗p". iExists d, g. iSplit; [done|]. iSplit; [|done].
    iExists x. iSplit; [done|]. by iFrame "Gho".
  Qed.

  Local Lemma type_share_vplace_shr_rtail_root {𝔅 𝔄'} E L p κ (K2: pctx 𝔅 𝔄') (lt: lty 𝔅) α :
    pctx_rtail K2 = true →
    lctx_lft_incl E L α (pctx_slft K2 κ) →
    lctx_lft_alive E L (pctx_lft (PShr κ K2)) →
    share_wp E L p (PShr κ K2) α lt (lty_fold lt) lt 0.
  Proof.
    iIntros (Hf Inclα Alv t b tid x ζm D v Hp Hwf) "#LFT #LCNT #TIME #PROPH #UNIQ #E L #⧖ ⧗ _ _ ⧗p Own".
    have ?: Closed [] p by eapply eval_path_closed.
    iApply (wp_wand with "[-]").
    { iApply (share_vplace_shr_rtail_root_at E L κ K2 lt α tid x ζm D v (PEPtr 𝔄' (PEVal p)) t b
        with "[] LFT TIME E L ⧖ ⧗ ⧗p Own"); [done|exact (pctx_pclosed_of_wf (PShr κ K2) _ Hwf)|done|].
      iIntros (-> Htv) "#Vp". cbn [pe_wp]. iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->".
      iExists x.1, (syn_pmeta x.2). iSplit; [iPureIntro; split; [done|apply syn_kind_pmeta]|].
      iSplit; [by iApply (vptr_ok_dok with "Vp")|done]. }
    iIntros (w) "($ & $ & $ & ⧗p & Own)". iExists _. iSplit; [done|].
    iEval (rewrite vplace_own_open). iSplit; [done|]. iExists D. by iFrame.
  Qed.

  (** The same at the root [ptr_value l pm] of a place rooted at the evaluation of the referent
      ([PELocal]: the pair of the pointer and the flag [aligned]): the program of the second part
      of the projection rules ([type_share_proj_instr]). *)
  Lemma type_share_vplace_shr_rtail_root_local_instr {𝔅 𝔄'} E L I l pm κ (K2: pctx 𝔅 𝔄') (lt: lty 𝔅) α :
    pctx_rtail K2 = true →
    lctx_lft_incl E L α (pctx_slft K2 κ) →
    typed_instr E L I +[MLitV (ptr_value l pm) ◁ₗ pctx_plug (PShr κ K2) lt]
      (&ˢ (pe_ptr (pctx_place K2 (PELocal (pe_tres true (pctx_mflag K2 true) l pm)))))
      (λ v, +[v ◁ᵥ &shr{α} (lty_fold lt); MLitV (ptr_value l pm) ◁ₗ pctx_plug (PShr κ K2) lt])
      (λ post '-[x], post -[(pctx_vloc (PShr κ K2) (lty_size lt) x.1,
        pctx_get (PShr κ K2) x.1); x]).
  Proof.
    intros Hf Inclα. apply type_share_root_local_instr.
    { intros Hwf. apply pe_ptr_closed, pctx_place_closed.
      split; [exact (pctx_pclosed_of_wf (PShr κ K2) _ Hwf)|apply is_closed_of_val]. }
    iIntros (tid x ζm D Hwf) "#LFT #LCNT #TIME #E L #⧖ ⧗ ⧗p Own".
    iApply (share_vplace_shr_rtail_root_at E L κ K2 lt α tid x ζm D _ _ false true
      with "[] LFT TIME E L ⧖ ⧗ ⧗p Own"); [done|exact (pctx_pclosed_of_wf (PShr κ K2) _ Hwf)|done|].
    iIntros (Hv _) "_".
    iApply (pe_wp_local_tup _ (pctx_mflag K2 true) _ l pm x.1 (syn_pmeta x.2)); [done|done|intros ??; congruence|].
    by iPureIntro.
  Qed.

  Local Lemma type_share_vplace_shr_rtail_vroot {𝔄 𝔅 𝔄'} E L p (K1: pctx (at_thin_ptrₛ 𝔄') 𝔄)
      `{!PctxNoShr K1} `{!PctxVRoot K1} κ (K2: pctx 𝔅 𝔄') (lt: lty 𝔅) α :
    let K := pctx_app K1 (PShr κ K2) in
    pctx_rtail K2 = true →
    lctx_lft_incl E L α (pctx_slft K2 κ) →
    lctx_lft_alive E L (pctx_lft K) →
    share_wp E L p K α lt (lty_fold lt) lt 0.
  Proof.
    intros K Hf Inclα Alv t b tid x₀ ζm D v Hp Hwf.
    have [_ Hc2] := proj1 (pctx_pclosed_app K1 (PShr κ K2)) (pctx_pclosed_of_wf _ _ Hwf).
    rewrite /K pctx_plug_app pctx_vrfn_app_shr pctx_vprog_app //.
    rewrite /K pctx_plug_app in Hwf. rewrite pctx_vloc_app_shr pctx_get_app /=.
    iIntros "#LFT #LCNT #TIME #PROPH #UNIQ #E L #⧖ ⧗ _ _ ⧗p Own".
    have ?: Closed [] p by eapply eval_path_closed.
    set y := pctx_get K1 x₀. set z := pctx_get K2 y.2.
    set lh := pctx_thin_ptr K2 (lty_size lt) y.2 y.1.
    rewrite (pctx_rtail_slft K2 κ Hf) in Inclα.
    iDestruct (Inclα with "L E") as "#Inclα".
    iDestruct (Alv with "LCNT L E") as "#Alv".
    iMod (share_wp_credits with "TIME ⧗ ⧖") as "[£ #⧖S]"; [solve_ndisj|]. iApply wp_fupd.
    iMod (llctx_interp_make_guarded with "L") as (γh) "[H1 [H2 [#Ghalf #Halfback]]]";
      [solve_ndisj|].
    iAssert (fractional.half γh &&{↑NllftG}&&> @[pctx_lft K1])%I
      as "#Hu".
    { iApply (guards_transitive with "Ghalf"). iApply (guards_transitive with "Alv").
      iApply llftl_incl_trans; [iApply pctx_lft_app_shr; exact (pctx_no_opened_shr_of_wf _ _ _ _ Hwf)|]. iApply llftl_intersect_incl_l. }
    iDestruct (lc_weaken (pshr_cred D) with "£") as "£a";
      [have := pshr_cred_step D; lia|].
    (* The stored fat pointer, loaded once. *)
    iApply (wp_wand with "[- ⧗p H2]").
    { iApply (wp_shr_vb_rtail _ κ K2 lt (lty_size lt) y.1 y.2 _ (∃ dh, ⌜dh < D⌝ ∗ vptr_ok y.1 y.2 ∗
        fractional.half γh ∗ vroot_own (pctx_plug K1 (ShrLty (pctx_plug K2 lt) κ))
          (pctx_vrfn K1 x₀ ζm (inl (PlaceIn y))) D tid v ∗
        shr_view κ (lty_fold (pctx_plug K2 lt)) y.2 dh D tid y.1 ∗ ⌜lty_vin (pctx_plug K2 lt) y.2⌝)%I t b); [done|exact Hc2|].
      iApply (wp_pshr_open_val _ K1 κ (pctx_plug K2 lt) (pctx_plug K2 lt) x₀ ζm D tid _ p
        (fractional.half γh) with "LFT PROPH UNIQ Hu H1 £a ⧖ [] Own");
        [solve_ndisj|done|done|done|..].
      { iApply wp_wand; [by iApply wp_eval_path|]. by iIntros (?) "->". }
      iIntros (dh Hdh [Hin1 Hvin]) "#Vp H1 Own _ #V". iDestruct "V" as "#V".
      iAssert ⌜ty_vvalid (lty_fold (pctx_plug K2 lt)) y.1 y.2⌝%I as %Hv0.
      { iDestruct "V" as "((%Hv0 & _) & _)". done. }
      have Hpv := ty_vvalid_pm_valid _ _ _ Hv0.
      iSplit; [done|].
      (iSplitR; [iApply (vptr_ok_dok with "Vp"); by eapply lm_valid_tvalid, ty_vvalid_lm_valid|]) || (iApply (pe_dokm_intro with "[]"); [iApply pe_dokm_own; iApply (vptr_ok_dok with "Vp"); by eapply lm_valid_tvalid, ty_vvalid_lm_valid|]).
      iExists dh. by iFrame "H1 Own V Vp". }
    iIntros (w) "(-> & %dh & %Hdh & #Vp & H1 & Own & #V & %Hvin)".
    iDestruct (shr_view_rtail K2 κ lt _ _ _ _ _ (lty_size lt) with "V") as "#Vh"; [done|done|].
    iDestruct "Vh" as "(VPt & _)".
    iDestruct (vbytes_grd_valid with "VPt") as %Hvtable.
    iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
    iModIntro. iSplit; [done|]. iFrame "L". iSplitR "Own ⧗p".
    { iExists _. iSplit; [done|].
      rewrite -(val_own_intro_sep _ _ _ _ _ D); [|done|].
      2: { rewrite -ty_val_eq /=. exact (ptr_val_vvalid (lty_fold lt) lh z Hvtable). }
      iFrame "⧖". destruct D as [|D']; [lia|].
      iDestruct (shr_view_rtail K2 κ lt _ _ _ _ _ (lty_size lt) with "V") as "#Vh'"; [done|done|].
      iDestruct (shr_view_depth_mono _ _ _ _ _ D' (S D') with "Vh'") as "#V'"; [lia|lia|].
      iApply (shr_bor_gho_of_view with "[]");
        [by iApply (vptr_ok_rtail K2 with "Vp")|by iApply (shr_view_lft_mono with "Inclα V'")]. }
    iExists _. iSplit; [done|]. by iApply (vplace_own_close with "⧖ ⧗p").
  Qed.

  Lemma type_share_vplace_shr_rtail {𝔄 𝔅 𝔄'} E L p (K1: pctx (at_thin_ptrₛ 𝔄') 𝔄)
      `{!PctxNoShr K1} κ (K2: pctx 𝔅 𝔄') (lt: lty 𝔅) α
      `{!PctxVRoot (pctx_app K1 (PShr κ K2))} :
    let K := pctx_app K1 (PShr κ K2) in
    pctx_rtail K2 = true →
    lctx_lft_incl E L α (pctx_slft K2 κ) → lctx_lft_alive E L (pctx_lft K) →
    share_wp E L p K α lt (lty_fold lt) lt 0.
  Proof.
    rename select (PctxVRoot _) into HR.
    destruct (pctx_holeb K1) eqn:Hb.
    - destruct (pctx_holeb_eq K1 Hb) as [Heq HK]. subst 𝔄. simpl in HK. subst K1.
      apply type_share_vplace_shr_rtail_root.
    - have ? := pctx_vroot_app_nhole K1 _ Hb HR. intros K.
      by apply type_share_vplace_shr_rtail_vroot.
  Qed.

  (** * The whole pointee of a box below a shared reference

      [&**r] for [r: &Box<[T]>], [&*xs[i]] for [xs: &[Box<dyn Tr>; 2]]: the hole is the whole
      pointee of an owned pointer at the hole of a path [K2] ([pctx_lown]) of the referent of a
      shared reference, the root one or one stored at the hole of a path [K1] below the root
      pointer and no other shared reference ([pctx_sbox]). The new shared reference is the
      pointer stored in the box (a fat pointer for an unsized pointee): the address of the box
      is evaluated as for a sized hole below the shared reference ([wp_pshr_open_root_gen],
      [wp_pshr_open]), and the box is loaded from it; the shared view of the box gives that of
      its pointee, at the metadata of the box ([wp_shr_box_vb]). The place does not change. *)
  Fixpoint pctx_lown {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool :=
    match K with
    | PHole => false
    | GPOwn _ _ K => pctx_holeb K || pctx_lown K
    | GPField _ _ _ K _ | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | PUniq _ K | PShr _ K
    | PResUniq _ K | POpened _ _ _ K => pctx_lown K
    | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PAsSlice _ _ K | PAsArray _ _ _ K
    | PSliceAt _ _ _ K => pctx_lown K
    end.

  Lemma pctx_lown_split {𝔅 𝔄} (K: pctx 𝔅 𝔄) :
    pctx_lown K = true → ∃ ob n (K': pctx (boxₛ 𝔅) 𝔄), K = pctx_app K' (GPOwn ob n PHole).
  Proof.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la Lay u lb K IH la|𝔅 𝔄' bo n K IH|𝔅 𝔄l EL tyl i w K IH|
      𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄s K IH r px|𝔅 𝔄s l K IH px|𝔅 𝔄s w K IH|
      𝔅 𝔄s n Hn ty K IH|𝔅 𝔄l UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s ltS0 pxS wS K IH];
      simpl; try done.
    - intros H. destruct (IH H) as (ob' & n' & K' & ->). by exists ob', n', (GPField Lay u lb K' la).
    - intros [Hh|H]%orb_true_iff.
      + destruct (pctx_holeb_eq K Hh) as [Heq HK]. subst 𝔄'. simpl in HK. subst K.
        by exists bo, n, PHole.
      + destruct (IH H) as (ob' & n' & K' & ->). by exists ob', n', (GPOwn bo n K').
    - intros H. destruct (IH H) as (ob' & n' & K' & ->). by exists ob', n', (PSum EL tyl i w K').
    - intros H. destruct (IH H) as (ob' & n' & K' & ->). by exists ob', n', (PUniq κ K').
    - intros H. destruct (IH H) as (ob' & n' & K' & ->). by exists ob', n', (PShr κ K').
    - intros H. destruct (IH H) as (ob' & n' & K' & ->). by exists ob', n', (PResUniq κ K').
    - intros H. destruct (IH H) as (ob' & n' & K' & ->). by exists ob', n', (PConcatL K' r px).
    - intros H. destruct (IH H) as (ob' & n' & K' & ->). by exists ob', n', (PConcatR l K' px).
    - intros H. destruct (IH H) as (ob' & n' & K' & ->). by exists ob', n', (PElem w K').
    - intros H. destruct (IH H) as (ob' & n' & K' & ->). by exists ob', n', (PAsSlice n ty K').
    - intros H. destruct (IH H) as (ob' & n' & K' & ->). by exists ob', n', (PUnionF UL tyl os i w K').
    - intros H. destruct (IH H) as (ob' & n' & K' & ->). by exists ob', n', (POpened tyo κo κlo K').
    - intros H. destruct (IH H) as (ob' & n' & K' & ->). by exists ob', n', (PAsArray ka tya wa K').
    - intros H. destruct (IH H) as (ob' & n' & K' & ->). by exists ob', n', (PSliceAt ltS0 pxS wS K').
  Qed.

  (** The whole pointee of a box at the hole of a path below the first shared reference (below
      no resolved unique borrow). *)
  Fixpoint pctx_sbox {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool :=
    match K with
    | PHole | PResUniq _ _ | POpened _ _ _ _ => false
    | PShr _ K => pctx_lown K
    | GPField _ _ _ K _ | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | GPOwn _ _ K | PUniq _ K => pctx_sbox K
    | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PAsSlice _ _ K | PAsArray _ _ _ K
    | PSliceAt _ _ _ K => pctx_sbox K
    end.

  Lemma pctx_sbox_split {𝔅 𝔄} (K: pctx 𝔅 𝔄) :
    pctx_sbox K = true →
    ∃ 𝔄' κ (K1: pctx (at_thin_ptrₛ 𝔄') 𝔄) ob n (K2: pctx (boxₛ 𝔅) 𝔄'),
      K = pctx_app K1 (PShr κ (pctx_app K2 (GPOwn ob n PHole))) ∧ pctx_no_shr K1.
  Proof.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la Lay u lb K IH la|𝔅 𝔄' bo n K IH|𝔅 𝔄l EL tyl i w K IH|
      𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄s K IH r px|𝔅 𝔄s l K IH px|𝔅 𝔄s w K IH|
      𝔅 𝔄s n Hn ty K IH|𝔅 𝔄l UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s ltS0 pxS wS K IH];
      simpl; try done.
    - intros H. destruct (IH H) as (𝔄' & κ & K1 & ob & n & K2 & -> & ?).
      by exists 𝔄', κ, (GPField Lay u lb K1 la), ob, n, K2.
    - intros H. destruct (IH H) as (𝔄'' & κ & K1 & ob & n' & K2 & -> & ?).
      by exists 𝔄'', κ, (GPOwn bo n K1), ob, n', K2.
    - intros H. destruct (IH H) as (𝔄' & κ & K1 & ob & n & K2 & -> & ?).
      by exists 𝔄', κ, (PSum EL tyl i w K1), ob, n, K2.
    - intros H. destruct (IH H) as (𝔄'' & κ' & K1 & ob & n & K2 & -> & ?).
      by exists 𝔄'', κ', (PUniq κ K1), ob, n, K2.
    - intros H. destruct (pctx_lown_split K H) as (ob & n & K2 & ->). by exists 𝔄', κ, PHole, ob, n, K2.
    - intros H. destruct (IH H) as (𝔄' & κ & K1 & ob & n & K2 & -> & ?).
      by exists 𝔄', κ, (PConcatL K1 r px), ob, n, K2.
    - intros H. destruct (IH H) as (𝔄' & κ & K1 & ob & n & K2 & -> & ?).
      by exists 𝔄', κ, (PConcatR l K1 px), ob, n, K2.
    - intros H. destruct (IH H) as (𝔄' & κ & K1 & ob & n & K2 & -> & ?).
      by exists 𝔄', κ, (PElem w K1), ob, n, K2.
    - intros H. destruct (IH H) as (𝔄' & κ & K1 & ob & n' & K2 & -> & ?).
      by exists 𝔄', κ, (PAsSlice n ty K1), ob, n', K2.
    - intros H. destruct (IH H) as (𝔄' & κ & K1 & ob & n & K2 & -> & ?).
      by exists 𝔄', κ, (PUnionF UL tyl os i w K1), ob, n, K2.
    - intros H. destruct (IH H) as (𝔄' & κ & K1 & ob & n & K2 & -> & ?).
      by exists 𝔄', κ, (PAsArray ka tya wa K1), ob, n, K2.
    - intros H. destruct (IH H) as (𝔄' & κ & K1 & ob & n & K2 & -> & ?).
      by exists 𝔄', κ, (PSliceAt ltS0 pxS wS K1), ob, n, K2.
  Qed.

  (** The pointer ([b]) or the address of the whole pointee of a box at the hole of [K] (or, for
      [t], the pair of either and its flag [aligned]): the dereference of the box loaded from the
      address of the hole. *)
  Lemma pctx_vb_box {ℭ 𝔄} (K: pctx (boxₛ ℭ) 𝔄) (ob: bool) n e (t b: bool) :
    pe_nonval (pctx_place K (PEVal e)) →
    pe_eval t b (pctx_place (pctx_app K (GPOwn ob n PHole)) (PEVal e)) =
    pe_eval t b (PEDeref (syn_kind ℭ) (if ob then None else Some (lm_strategy (syn_meta ℭ))) (PEVal (Load Na1Ord (ptr_mty (syn_kind ℭ)) (pctx_vexpr K e)))).
  Proof.
    intros Hnl. rewrite pctx_place_app. cbn [pctx_place].
    exact (pe_eval_deref_load (PHole (𝔅:=ℭ)) _ _ _ t b Hnl).
  Qed.

  (** The root case, with the root pointer (of kind [k]; [c]: of the metadata of the value of
      the referent) the value of [ea]. *)
  Lemma share_vplace_pbox_root_at {𝔅 𝔄'} E L κ (K2: pctx (boxₛ 𝔅) 𝔄') (ob: bool) n (lt: lty 𝔅) α
      tid x ζm D v (r: place_expr) (c t b: bool) :
    let K := PShr κ (pctx_app K2 (GPOwn ob n PHole)) in
    pe_nonval r → lctx_lft_incl E L α (pctx_slft K2 κ) → lctx_lft_alive E L (pctx_lft K) →
    lty_wf (pctx_plug K lt) → pctx_mok K2 c →
    (⌜v = MLitV (ptr_value x.1 (syn_pmeta x.2))⌝ -∗ ⌜lm_tvalid (syn_meta 𝔄')⌝ -∗
      vptr_ok x.1 x.2 -∗ pe_wp (pctx_mflag K2 false && c) (⊤ ∖ ↑advN) r (λ l0 pm0,
        ⌜l0 = x.1 ∧ (c → pm0 = syn_pmeta x.2)⌝)) -∗
    llft_ctx -∗ lcnt_ctx -∗ time_ctx -∗ elctx_interp E -∗ llctx_interp L -∗ ⧖D -∗ ⧗(S (S D)) -∗
    ⧗(lty_vnrc (pctx_plug K lt)) -∗
    vroot_own (pctx_plug K lt) (pctx_vrfn K x ζm (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K)))
      D tid v -∗
    WP pe_eval t b (PEDeref (syn_kind 𝔅) (if ob then None else Some (lm_strategy (syn_meta 𝔅))) (PEVal
      (Load Na1Ord (ptr_mty (syn_kind 𝔅)) (pe_addr (pctx_place K2 r)))))
      @ ⊤ ∖ ↑advN {{ w,
      ⌜w = pe_tres t b (pctx_vloc K (lty_size lt) x) (syn_pmeta (pctx_get K x))⌝ ∗
      llctx_interp L ∗
      tctx_elt_interp tid
        (MLitV (ptr_value (pctx_vloc K (lty_size lt) x) (syn_pmeta (pctx_get K x))) ◁ᵥ
          &shr{α} (lty_fold lt)) (pctx_vloc K (lty_size lt) x, pctx_get K x) ∗
      ⧗(lty_vnrc (pctx_plug K lt)) ∗
      vroot_own (pctx_plug K lt) (pctx_vrfn K x ζm (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K)))
        D tid v }}.
  Proof.
    intros K Hr Inclα Alv Hwf Hmk. set ltb := OwnPtrLty n lt.
    have Hwf' : lty_wf (pctx_plug PHole (ShrLty (pctx_plug K2 ltb) κ)).
    { move: Hwf. by rewrite /K /= pctx_plug_app. }
    have ? : Sized (boxₛ 𝔅) by done.
    have ? : PctxSized K2 by apply (pctx_sized_shr_of_wf PHole κ K2 ltb Hwf').
    have HNo := pctx_no_opened_shr_of_wf PHole κ K2 ltb Hwf'.
    rewrite /K pctx_lft_shr pctx_lft'_app in Alv. cbn [pctx_lft'] in Alv.
    rewrite /K /pctx_vloc. cbn [pctx_thin_ptr pctx_get pctx_plug].
    rewrite pctx_thin_ptr_app pctx_get_app pctx_plug_app. cbn [pctx_thin_ptr pctx_get pctx_plug].
    iIntros "WPa #LFT #LCNT #TIME #E L #⧖ ⧗ ⧗p Own".
    iDestruct (Inclα with "L E") as "#Inclα".
    iDestruct (Alv with "LCNT L E") as "#Alv".
    iMod (share_wp_credits with "TIME ⧗ ⧖") as "[£ #⧖S]"; [solve_ndisj|]. iApply wp_fupd.
    iMod (llctx_interp_make_guarded with "L") as (γh) "[H1 [H2 [#Ghalf #Halfback]]]";
      [solve_ndisj|].
    iAssert (fractional.half γh &&{↑NllftG}&&> @[pctx_lft' K2 κ])%I as "#Hs".
    { iApply (guards_transitive with "Ghalf"). iApply "Alv". }
    iAssert (fractional.half γh &&{↑NllftG}&&> @[pctx_slft K2 κ])%I as "#Hb".
    { iApply (guards_transitive with "Hs"). by iApply pctx_lft'_slft. }
    iDestruct (lc_weaken (pshr_cred D + (2 * (D + 1) + 1)) with "£") as "[£a £b]";
      [have := pshr_cred_step D; lia|].
    iApply (wp_shr_box_vb _ t b (pctx_slft K2 κ) ob n (lty_fold lt) (pctx_get K2 x.2) D tid
      (pctx_thin_ptr K2 (lty_size ltb) x.2 x.1) _ (fractional.half γh) with "Hb"); [solve_ndisj|].
    iApply (wp_pshr_open_root_gen _ κ K2 ltb (pctx_plug K2 ltb) x D tid v r c (fractional.half γh)
      false false with "Hs H1 £a WPa Own"); [by intros []|done|solve_ndisj|done|done|done|].
    iIntros (dh Hdh _) "H1 Own #V".
    iEval (rewrite node_view_sized) in "V". iPoseProof "V" as "[_ (_ & #Vpo & _)]".
    iSplit; [done|]. iExists dh. iFrame "H1 £b V".
    iIntros (d' Hd') "H1 #Vp".
    iPoseProof "Vp" as "[VPt _]". iDestruct (vbytes_grd_valid with "VPt") as %Hvtable.
    iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
    iModIntro. iSplit; [done|]. iFrame "L ⧗p Own".
    iExists _. iSplit; [done|].
    rewrite -(val_own_intro_sep _ _ _ _ _ D); [|done|].
    2: { rewrite -ty_val_eq /=. exact (ptr_val_vvalid (lty_fold lt) _ _ Hvtable). }
    iFrame "⧖". destruct D as [|D']; [lia|].
    iDestruct (shr_view_depth_mono _ _ _ _ _ D' (S D') with "Vp") as "#V'"; [lia|lia|].
    iApply (shr_bor_gho_of_view with "Vpo"). by iApply (shr_view_lft_mono with "Inclα V'").
  Qed.

  Local Lemma type_share_vplace_shr_box_root {𝔅 𝔄'} E L p κ (K2: pctx (boxₛ 𝔅) 𝔄') (ob: bool) n
      (lt: lty 𝔅) α :
    let K := PShr κ (pctx_app K2 (GPOwn ob n PHole)) in
    lctx_lft_incl E L α (pctx_slft K2 κ) → lctx_lft_alive E L (pctx_lft K) →
    share_wp E L p K α lt (lty_fold lt) lt 0.
  Proof.
    intros K Inclα Alv t b tid x ζm D v Hp Hwf.
    iIntros "#LFT #LCNT #TIME _ _ #E L #⧖ ⧗ _ _ ⧗p Own".
    rewrite (_: pe_eval t b (pctx_place K (PEVal p)) =
      pe_eval t b (PEDeref (syn_kind 𝔅) (if ob then None else Some (lm_strategy (syn_meta 𝔅))) (PEVal (Load Na1Ord (ptr_mty (syn_kind 𝔅))
        (pe_addr (pctx_place K2 (PEPtr 𝔄' (PEVal p))))))));
      [|exact (pctx_vb_box (PShr κ K2) ob n p t b (pctx_vroot_nonval (PShr κ K2) p))].
    have Hwf' : lty_wf (pctx_plug PHole (ShrLty (pctx_plug K2 (OwnPtrLty n lt)) κ)).
    { move: Hwf. by rewrite /K /= pctx_plug_app. }
    iApply (wp_wand with "[-]").
    { iApply (share_vplace_pbox_root_at _ _ κ K2 ob n lt α tid x ζm D v _
        true t b with "[] LFT LCNT TIME E L ⧖ ⧗ ⧗p Own");
        [done|done|done|done|by eapply (pctx_mok_shr_of_wf PHole)|].
      iIntros (-> Htv) "#Vp". cbn [pe_wp]. iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->".
      iExists x.1, (syn_pmeta x.2). iSplit; [iPureIntro; split; [done|apply syn_kind_pmeta]|].
      iSplit; [by iApply (vptr_ok_dok with "Vp")|done]. }
    iIntros (w) "($ & $ & $ & ⧗p & Own)". iExists _. iSplit; [done|].
    iEval (rewrite vplace_own_open). iSplit; [done|]. iExists D. by iFrame.
  Qed.

  (** The same at the root [ptr_value l pm], from the evaluation of the referent ([PELocal]: the
      pair of the pointer, if the box below needs the metadata, or of the address [l], and the
      flag [aligned]): the program of the second part of the projection rules
      ([type_share_proj_instr]). *)
  Lemma type_share_vplace_pbox_root_local_instr {𝔅 𝔄'} E L I l pm κ (K2: pctx (boxₛ 𝔅) 𝔄') (ob: bool) n
      (lt: lty 𝔅) α :
    let K := PShr κ (pctx_app K2 (GPOwn ob n PHole)) in
    lctx_lft_incl E L α (pctx_slft K2 κ) → lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[MLitV (ptr_value l pm) ◁ₗ pctx_plug K lt]
      (&ˢ (pe_ptr (pctx_place (pctx_app K2 (GPOwn ob n PHole))
        (PELocal (pe_tres true (pctx_mflag K2 false) l pm)))))
      (λ v, +[v ◁ᵥ &shr{α} (lty_fold lt); MLitV (ptr_value l pm) ◁ₗ pctx_plug K lt])
      (λ post '-[x], post -[(pctx_vloc K (lty_size lt) x.1, pctx_get K x.1); x]).
  Proof.
    intros K Inclα Alv. set r := PELocal (pe_tres true (pctx_mflag K2 false) l pm).
    rewrite (_: pe_ptr (pctx_place (pctx_app K2 (GPOwn ob n PHole)) r) =
      pe_ptr (PEDeref (syn_kind 𝔅) (if ob then None else Some (lm_strategy (syn_meta 𝔅))) (PEVal (Load Na1Ord (ptr_mty (syn_kind 𝔅)) (pe_addr (pctx_place K2 r)))))); last first.
    { rewrite pctx_place_app. cbn [pctx_place].
      apply (pe_ptr_deref_load (PHole (𝔅:=𝔅))), pctx_place_nonval. done. }
    apply type_share_root_local_instr.
    { intros Hwf. have Hwf' : lty_wf (pctx_plug (PShr κ K2) (OwnPtrLty n lt)).
      { move: Hwf. by rewrite /K /= pctx_plug_app. }
      have ?: Closed [] (pe_addr (pctx_place K2 r)).
      { apply pe_addr_closed, pctx_place_closed.
        split; [exact (pctx_pclosed_of_wf (PShr κ K2) _ Hwf')|apply is_closed_of_val]. }
      apply pe_ptr_closed; cbn [pe_closed is_closed]; done. }
    iIntros (tid x ζm D Hwf) "#LFT #LCNT #TIME #E L #⧖ ⧗ ⧗p Own".
    have Hwf' : lty_wf (pctx_plug (PShr κ K2) (OwnPtrLty n lt)).
    { move: Hwf. by rewrite /K /= pctx_plug_app. }
    have Hmk : pctx_mok K2 true.
    { by eapply (pctx_mok_shr_of_wf PHole κ K2 (OwnPtrLty n lt)). }
    iApply (share_vplace_pbox_root_at _ _ _ _ _ _ _ _ _ x ζm _ _ _ true false true
      with "[] LFT LCNT TIME E L ⧖ ⧗ ⧗p Own"); [done|done|done|done|done|].
    iIntros (Hv _) "_". rewrite pctx_mflag_andc //.
    iApply (pe_wp_local_tup _ (pctx_mflag K2 false) _ l pm x.1 (syn_pmeta x.2)); [done|done|intros ??; congruence|].
    iPureIntro. split; [done|by intros _].
  Qed.

  Local Lemma type_share_vplace_shr_box_vroot {𝔄 𝔅 𝔄'} E L p (K1: pctx (at_thin_ptrₛ 𝔄') 𝔄)
      `{!PctxNoShr K1} `{!PctxVRoot K1} κ (K2: pctx (boxₛ 𝔅) 𝔄') (ob: bool) n (lt: lty 𝔅) α :
    let K := pctx_app K1 (PShr κ (pctx_app K2 (GPOwn ob n PHole))) in
    lctx_lft_incl E L α (pctx_slft K2 κ) → lctx_lft_alive E L (pctx_lft K) →
    share_wp E L p K α lt (lty_fold lt) lt 0.
  Proof.
    intros K Inclα Alv t b tid x₀ ζm D v Hp Hwf. set ltb := OwnPtrLty n lt.
    have HNob : pctx_no_opened (pctx_app K2 (GPOwn ob n PHole)).
    { apply (pctx_no_opened_shr_of_wf K1 κ _ lt). move: Hwf. by rewrite /K pctx_plug_app. }
    have HK : K = pctx_app (pctx_app K1 (PShr κ K2)) (GPOwn ob n PHole) by rewrite pctx_app_assoc.
    rewrite (_: pe_eval t b (pctx_place K (PEVal p)) =
      pe_eval t b (PEDeref (syn_kind 𝔅) (if ob then None else Some (lm_strategy (syn_meta 𝔅))) (PEVal (Load Na1Ord (ptr_mty (syn_kind 𝔅)) (pe_addr (pctx_place K2
        (ptr_root_place 𝔄' (Load Na1Ord (ptr_mty (syn_kind 𝔄')) (pctx_vexpr K1 p))))))))); last first.
    { rewrite HK pctx_vb_box; last first.
      { rewrite pctx_place_app. apply pctx_place_nonval. by apply pctx_vroot_nonval. }
      by rewrite pctx_vexpr_app. }
    rewrite /K pctx_vloc_app_shr pctx_thin_ptr_app. cbn [pctx_thin_ptr].
    rewrite ?pctx_get_app. cbn [pctx_get]. rewrite ?pctx_get_app. cbn [pctx_get].
    rewrite pctx_plug_app. cbn [pctx_plug]. rewrite pctx_plug_app. cbn [pctx_plug].
    rewrite pctx_vrfn_app_shr.
    rewrite /K pctx_plug_app in Hwf. cbn [pctx_plug] in Hwf. rewrite pctx_plug_app in Hwf.
    cbn [pctx_plug] in Hwf.
    iIntros "#LFT #LCNT #TIME #PROPH #UNIQ #E L #⧖ ⧗ _ _ ⧗p Own".
    have ? : Sized (boxₛ 𝔅) by done.
    have ? : PctxSized K2 by apply (pctx_sized_shr_of_wf K1 κ K2 ltb Hwf).
    have HNo := pctx_no_opened_shr_of_wf K1 κ K2 ltb Hwf.
    iDestruct (Inclα with "L E") as "#Inclα".
    iDestruct (Alv with "LCNT L E") as "#Alv".
    iMod (share_wp_credits with "TIME ⧗ ⧖") as "[£ #⧖S]"; [solve_ndisj|]. iApply wp_fupd.
    iMod (llctx_interp_make_guarded with "L") as (γh) "[H1 [H2 [#Ghalf #Halfback]]]";
      [solve_ndisj|].
    iAssert (fractional.half γh &&{↑NllftG}&&>
      @[pctx_lft K1 ⊓ pctx_lft' K2 κ])%I as "#Hus".
    { iApply (guards_transitive with "Ghalf"). iApply (guards_transitive with "Alv").
      rewrite (_: pctx_lft' K2 κ = pctx_lft' (pctx_app K2 (GPOwn ob n PHole)) κ);
        [|by rewrite pctx_lft'_app].
      by iApply (pctx_lft_app_shr K1 κ _ HNob). }
    iAssert (fractional.half γh &&{↑NllftG}&&> @[pctx_lft K1])%I
      as "#Hu". { iApply (guards_transitive with "Hus"). iApply llftl_intersect_incl_l. }
    iAssert (fractional.half γh &&{↑NllftG}&&> @[pctx_lft' K2 κ])%I as "#Hs".
    { iApply (guards_transitive with "Hus"). iApply llftl_intersect_incl_r. }
    iAssert (fractional.half γh &&{↑NllftG}&&> @[pctx_slft K2 κ])%I as "#Hb".
    { iApply (guards_transitive with "Hs"). by iApply pctx_lft'_slft. }
    iDestruct (lc_weaken (pshr_cred D + (2 * (D + 1) + 1)) with "£") as "[£a £b]";
      [have := pshr_cred_step D; lia|].
    set y := pctx_get K1 x₀.
    iApply (wp_shr_box_vb _ t b (pctx_slft K2 κ) ob n (lty_fold lt) (pctx_get K2 y.2) D tid
      (pctx_thin_ptr K2 (lty_size ltb) y.2 y.1) _ (fractional.half γh) with "Hb"); [solve_ndisj|].
    iApply (wp_pshr_open _ K1 κ K2 ltb (pctx_plug K2 ltb) x₀ ζm D tid _ p (fractional.half γh) false false
      with "LFT PROPH UNIQ Hu Hs H1 £a ⧖ [] Own"); [solve_ndisj|done|done|done|..].
    { iApply wp_wand; [by iApply wp_eval_path|]. by iIntros (?) "->". }
    iIntros (dh Hdh _) "H1 Own #V".
    iEval (rewrite node_view_sized) in "V". iPoseProof "V" as "[_ (_ & #Vpo & _)]".
    iSplit; [done|]. iExists dh. iFrame "H1 £b V".
    iIntros (d' Hd') "H1 #Vp".
    iPoseProof "Vp" as "[VPt _]". iDestruct (vbytes_grd_valid with "VPt") as %Hvtable.
    iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
    iModIntro. iSplit; [done|]. iFrame "L". iSplitR "Own ⧗p".
    { iExists _. iSplit; [done|].
      rewrite -(val_own_intro_sep _ _ _ _ _ D); [|done|].
      2: { rewrite -ty_val_eq /=. exact (ptr_val_vvalid (lty_fold lt) _ _ Hvtable). }
      iFrame "⧖". destruct D as [|D']; [lia|].
      iDestruct (shr_view_depth_mono _ _ _ _ _ D' (S D') with "Vp") as "#V'"; [lia|lia|].
      iApply (shr_bor_gho_of_view with "Vpo"). by iApply (shr_view_lft_mono with "Inclα V'"). }
    iExists _. iSplit; [done|]. by iApply (vplace_own_close with "⧖ ⧗p").
  Qed.

  (** The rule, for the root shared reference ([K1 = PHole]) or one stored at the hole of [K1]
      ([K1]'s borrows need only be alive during the instruction). *)
  Lemma type_share_vplace_shr_box {𝔄 𝔅 𝔄'} E L p (K1: pctx (at_thin_ptrₛ 𝔄') 𝔄)
      `{!PctxNoShr K1} κ (K2: pctx (boxₛ 𝔅) 𝔄') (ob: bool) n (lt: lty 𝔅) α
      `{!PctxVRoot (pctx_app K1 (PShr κ (pctx_app K2 (GPOwn ob n PHole))))} :
    let K := pctx_app K1 (PShr κ (pctx_app K2 (GPOwn ob n PHole))) in
    lctx_lft_incl E L α (pctx_slft K2 κ) → lctx_lft_alive E L (pctx_lft K) →
    share_wp E L p K α lt (lty_fold lt) lt 0.
  Proof.
    rename select (PctxVRoot _) into HR.
    destruct (pctx_holeb K1) eqn:Hb.
    - destruct (pctx_holeb_eq K1 Hb) as [Heq HK]. subst 𝔄. simpl in HK. subst K1.
      apply type_share_vplace_shr_box_root.
    - have ? := pctx_vroot_app_nhole K1 _ Hb HR. intros K.
      by apply type_share_vplace_shr_box_vroot.
  Qed.


  (** * The shared borrow at fat holes

      The share is of a sized leaf (anywhere below fields, sums, pointers and views), or, of a
      type with a length, of the whole referent of the innermost unique borrow or of a leaf on a
      tail path below the last pointer step, an owned pointer or a unique borrow, below no shared
      reference and no resolved unique borrow ([pctx_uniq_bor_ok], as for the mutable borrow), or of a
      leaf on a tail path or on the parts of split slices below the first shared reference
      ([pctx_stail]). *)
  Fixpoint pctx_stail {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool :=
    match K with
    | PHole | PResUniq _ _ => false
    | PShr _ K => pctx_sfat K || pctx_rtail K
    | GPField _ _ _ K _ | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | GPOwn _ _ K | PUniq _ K => pctx_stail K
    | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PAsSlice _ _ K | PAsArray _ _ _ K
    | PSliceAt _ _ _ K => pctx_stail K
    | POpened _ _ _ _ => false
    end.

  Lemma pctx_stail_split {𝔅 𝔄} (K: pctx 𝔅 𝔄) :
    pctx_stail K = true →
    ∃ 𝔄' κ (K1: pctx (at_thin_ptrₛ 𝔄') 𝔄) (K2: pctx 𝔅 𝔄'),
      K = pctx_app K1 (PShr κ K2) ∧ pctx_no_shr K1 ∧ (pctx_sfat K2 || pctx_rtail K2) = true.
  Proof.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la Lay u lb K IH la|𝔅 𝔄' bo n K IH|𝔅 𝔄l EL tyl i w K IH|
      𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄s K IH r px|𝔅 𝔄s l K IH px|𝔅 𝔄s w K IH|
      𝔅 𝔄s n Hn ty K IH| |? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s ltS0 pxS wS K IH]; simpl; try done.
    - intros H. destruct (IH H) as (𝔄' & κ & K1 & K2 & -> & ? & ?).
      by exists 𝔄', κ, (GPField Lay u lb K1 la), K2.
    - intros H. destruct (IH H) as (𝔄'' & κ & K1 & K2 & -> & ? & ?).
      by exists 𝔄'', κ, (GPOwn bo n K1), K2.
    - intros H. destruct (IH H) as (𝔄' & κ & K1 & K2 & -> & ? & ?).
      by exists 𝔄', κ, (PSum EL tyl i w K1), K2.
    - intros H. destruct (IH H) as (𝔄'' & κ' & K1 & K2 & -> & ? & ?).
      by exists 𝔄'', κ', (PUniq κ K1), K2.
    - intros H. by exists 𝔄', κ, PHole, K.
    - intros H. destruct (IH H) as (𝔄' & κ & K1 & K2 & -> & ? & ?).
      by exists 𝔄', κ, (PConcatL K1 r px), K2.
    - intros H. destruct (IH H) as (𝔄' & κ & K1 & K2 & -> & ? & ?).
      by exists 𝔄', κ, (PConcatR l K1 px), K2.
    - intros H. destruct (IH H) as (𝔄' & κ & K1 & K2 & -> & ? & ?).
      by exists 𝔄', κ, (PElem w K1), K2.
    - intros H. destruct (IH H) as (𝔄' & κ & K1 & K2 & -> & ? & ?).
      by exists 𝔄', κ, (PAsSlice n ty K1), K2.
    - intros H. destruct (IHK H) as (𝔄' & κ & K1 & K2 & -> & ? & ?).
      by exists 𝔄', κ, (PUnionF UL tyl os i w K1), K2.
    - intros H. destruct (IH H) as (𝔄' & κ & K1 & K2 & -> & ? & ?).
      by exists 𝔄', κ, (PAsArray ka tya wa K1), K2.
    - intros H. destruct (IH H) as (𝔄' & κ & K1 & K2 & -> & ? & ?).
      by exists 𝔄', κ, (PSliceAt ltS0 pxS wS K1), K2.
  Qed.

  (** The holes of a shared borrow below no shared reference: those of [pctx_uniq_bor_ok]
      without its exclusivity condition [pctx_uexcl] (a shared borrow freezes the bytes, so the
      valid siblings of a union field stay valid); below the first shared reference: an unsized
      leaf on a tail path or on right parts of split slices ([pctx_stail]), or the
      whole pointee of a box of any kind ([pctx_sbox]). *)
  Definition pctx_shr_bor_ok {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool :=
    syn_sized 𝔅 || pctx_no_shr K && ((if pctx_uend K is Some _ then true else false) ||
      (if syn_kind 𝔅 is MKThin then false else true) && pctx_ltail K) ||
    (if syn_kind 𝔅 is MKThin then false else true) && pctx_stail K ||
    (if syn_kind 𝔅 is MKThin then false else true) && pctx_sbox K.

  (** ** Sharing a blocked leaf again

      A shared-blocked leaf ([ShrBlocked (OfTy ty) β]) below no shared reference is shared at
      any [α ⊑ β], from its shared view at [β]; the place does not change
      ([lty_sleaf_shrblk]). In [Owned] mode (sized), as the whole referent
      of the innermost unique borrow, and at a fat position on a tail path below the last
      pointer step. *)
  Lemma type_share_vplace_noshr_blk {𝔅 𝔄} `{!Sized 𝔅} E L p (K: pctx 𝔅 𝔄) `{!PctxNoShr K}
      `{!PctxVRoot K} (lt: lty 𝔅) (ty: type 𝔅) β α :
    lt = ShrBlocked (OfTy ty) β →
    pctx_uend K = None → lctx_lft_incl E L α β →
    lctx_lft_alive E L (pctx_lft K) →
    share_wp E L p K α lt ty lt 0.
  Proof.
    intros Hlt Hu Inclα Alv t b tid x₀ ζm D v Hp Hwf.
    iIntros "#LFT #LCNT #TIME #PROPH #UNIQ #E L #⧖ ⧗ _ _ ⧗p Own".
    rewrite (syn_pmeta_sized (pctx_get K x₀) sized). have Hdl: 1 ≤ pctx_dlev K by apply pctx_vroot_dlev.
    have ?: Closed [] (pctx_vexpr K p).
    { apply pctx_vexpr_closed; [exact (pctx_pclosed_of_wf _ _ Hwf)|by eapply eval_path_closed]. }
    iDestruct (Inclα with "L E") as "#Inclα".
    iDestruct (Alv with "LCNT L E") as "#Alv".
    iMod (share_wp_credits with "TIME ⧗ ⧖") as "[£ #⧖S]"; [solve_ndisj|].
    iMod (llctx_interp_make_guarded_lft with "Alv L") as (γh)
      "(H1 & H2 & #Ghalf & #Hu & #Halfback)"; [solve_ndisj|].
    set y := pctx_get K x₀.
    iDestruct (lc_weaken (pctx_vacc_cred K D) with "£") as "£a";
      [have := pctx_vacc_cred_le K D; rewrite /advance_credits; nia|].
    iMod (vroot_bacc K lt with "LFT PROPH UNIQ Hu H1 £a Own")
      as (G' dh gh tπh bkh bss) "(% & G' & #G'G & -> & %Hdh & %Hagr & _ & H & P & #UI & Cl)";
      [done|solve_ndisj|subst lt; solve_pmeta|
       subst lt; solve_lshape|].
    destruct Hdh as (Hdh & Hgh & Hin).
    iEval (rewrite (pctx_kind_owned K) //) in "H".
    iEval (rewrite /pctx_vbcloser_gen (pctx_kind_owned K) //) in "Cl".
    set lK := pctx_vloc K (lty_size lt) x₀.
    iDestruct (pctx_vbptrs_valid K _ with "P") as %HlK; [done|].
    iDestruct (pctx_vbptrs_aligned K with "P") as %HalK; [exact (pctx_sized_of_wfg K _ _ sized Hwf)|].
    (* The address of the hole. *)
    iApply wp_fupd.
    iApply (wp_wand with "[P G']").
    { iApply (wp_pctx_vbptrs_prog _ K (lty_size lt) G' x₀ bss p True%I t b with "[G'] P"); [solve_ndisj|by eapply pctx_mok_of_wf|].
      iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->". by iFrame. }
    iIntros (w) "(-> & _ & G' & P)".
    (* Close the place unchanged; the shared view of the hole at [β]. *)
    iAssert (|={⊤ ∖ ↑advN}=> □ shr_view β ty y dh gh tid lK ∗ fractional.half γh ∗
      vroot_own (pctx_plug K lt) (pctx_vrfn K x₀ ζm (lty_rfn lt y ζm (pctx_vpath K))) D tid
        #(ptr_value (pctx_vrloc K (lty_size lt) x₀) (pctx_vrmeta K x₀)))%I
      with "[H Cl G' P]" as ">(#V & H1 & Own)".
    { subst lt; iSimpl in "H".
      - iDestruct "H" as (bπ Htπ ? fbs ->) "(%Hbπ & #Hpb & #GPt & #Shr & Inh)".
        iMod ("Cl" $! (ShrBlocked (OfTy ty) β) (inl (PlaceIn y)) dh gh D [] 1%Qp True%I None tπh
          with "[//] [//] [//] [%] [%] [%] [//] [%] [%] [//] [//] [] ⧖ G' P [] [Inh]") as "(Own & H1 & _)".
        { intros ??. apply prfn_rsv_in. }
        { solve_pmeta. }
        { apply lty_rok_in. }
        { lia. }
        { split; [apply hole_cond_same|apply hole_ucond_same]. }
        { by iLeft. }
        { done. }
        { iIntros "_ !>". iSplit; [|done]. iExists bπ. iSplit; [done|].
          iExists y, fbs. by iFrame "GPt Shr Inh Hpb". }
        iModIntro. iSplitR; [|iFrame "H1"; iExact "Own"]. iModIntro. rewrite shr_view_sized.
        iFrame "Shr". iApply (bytes_xgrd_grd_mono with "GPt"); lia. }
    iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
    iModIntro. iSplit; [by destruct t, b|]. iFrame "L". iSplitR.
    { iExists _. iSplit; [by rewrite eval_path_of_val|].
      rewrite -(val_own_intro_sep _ _ _ _ _ D); [|done|by eapply syn_val_at_thin_ptr_valid].
      iFrame "⧖". destruct D as [|D']; [lia|].
      iApply (shr_bor_gho_of_view with "[]"); [iEval (rewrite vptr_ok_Sized); by iPureIntro|].
      iApply (shr_view_depth_mono _ _ _ dh gh); [lia|lia|].
      by iApply (shr_view_lft_mono with "Inclα V"). }
    iExists _. iSplit; [done|].
    by iApply (vplace_own_close with "⧖ ⧗p").
  Qed.

  Lemma type_share_vplace_uend_blk {𝔅 𝔄} E L p (K: pctx 𝔅 𝔄) `{!PctxNoShr K}
      `{!PctxVRoot K} (lt: lty 𝔅) (ty: type 𝔅) β α κ :
    lt = ShrBlocked (OfTy ty) β →
    pctx_uend K = Some κ → lctx_lft_incl E L α β →
    lctx_lft_alive E L (pctx_lft K) →
    share_wp E L p K α lt ty lt 0.
  Proof.
    intros Hlt Hu Inclα Alv t b tid x₀ ζm D v Hp Hwf.
    iIntros "#LFT #LCNT #TIME #PROPH #UNIQ #E L #⧖ ⧗ _ _ ⧗p Own". have Hdl: 1 ≤ pctx_dlev K by apply pctx_vroot_dlev.
    have ?: Closed [] (pctx_vptr K p).
    { apply pctx_vptr_closed; [exact (pctx_pclosed_of_wf _ _ Hwf)|by eapply eval_path_closed]. }
    iDestruct (Inclα with "L E") as "#Inclα".
    iDestruct (Alv with "LCNT L E") as "#Alv".
    iMod (share_wp_credits with "TIME ⧗ ⧖") as "[£ #⧖S]"; [solve_ndisj|].
    iMod (llctx_interp_make_guarded_lft with "Alv L") as (γh)
      "(H1 & H2 & #Ghalf & #Hu & #Halfback)"; [solve_ndisj|].
    set y := pctx_get K x₀.
    iDestruct (lc_weaken (pctx_vacc_cred K D) with "£") as "£a";
      [have := pctx_vacc_cred_le K D; rewrite /advance_credits; nia|].
    iMod (vroot_bacc_gen K lt with "LFT PROPH UNIQ Hu H1 £a Own")
      as (G' dh gh tπh bkh bss) "(% & G' & #G'G & -> & %Hdh & %Hagr & _ & H & P & #UI & Cl)";
      [subst lt; solve_hnsl|done|solve_ndisj|
       subst lt; solve_pmeta|subst lt; solve_lshape|].
    destruct Hdh as (Hdh & Hgh & Hin).
    iEval (rewrite (pctx_kind_uniq K κ) //) in "H".
    iEval (rewrite /pctx_vbcloser /pctx_vbcloser_gen (pctx_kind_uniq K κ) //) in "Cl".
    set lK := pctx_vloc K (lty_size lt) x₀.
    iDestruct (pctx_vbptrs_uend_vptr K κ with "P") as "#Vpk"; [done|].
    (* The pointer to the hole. *)
    iApply wp_fupd.
    iApply (wp_wand with "[P G']").
    { iApply (wp_pctx_vbb _ K (lty_size lt) G' x₀ bss p True%I t b with "[G'] P");
        [solve_ndisj|intros _; by eapply pctx_uend_ptail|by eapply pctx_mok_of_wf|].
      iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->". by iFrame. }
    iIntros (w) "(-> & _ & G' & P)".
    (* Close the place unchanged; the shared view of the hole at [β]. *)
    iAssert (|={⊤ ∖ ↑advN}=> ⌜ty_vvalid ty lK y⌝ ∗ □ shr_view β ty y dh gh tid lK ∗
      fractional.half γh ∗
      vroot_own (pctx_plug K lt) (pctx_vrfn K x₀ ζm (lty_rfn lt y ζm (pctx_vpath K))) D tid
        #(ptr_value (pctx_vrloc K (lty_size lt) x₀) (pctx_vrmeta K x₀)))%I
      with "[H Cl G' P]" as ">(%Hv & #V & H1 & Own)".
    { subst lt.
      - iEval (rewrite /hole_bown) in "H". iEval (rewrite /hole_bown) in "Cl".
        iEval (rewrite ltype_own_gcp_uniq ltype_own_uniq_iv /=) in "H".
        iDestruct "H" as "[#[GPt Shr] Hole]".
        iDestruct (vbytes_grd_valid with "GPt") as %Hv.
        iMod ("Cl" $! (ShrBlocked (OfTy ty) β) (inl (PlaceIn y)) dh gh D [] 1%Qp True%I None tπh
          with "[//] [//] [//] [%] [%] [%] [//] [%] [%] [//] [//] [] ⧖ G' P [] [Hole]") as "(Own & H1 & _)".
        { intros ??. apply prfn_rsv_in. }
        { solve_pmeta. }
        { apply lty_rok_in. }
        { lia. }
        { done. }
        { by iLeft. }
        { done. }
        { iIntros "_ !>". iSplit; [|done]. rewrite ltype_own_gcp_uniq ltype_own_uniq_iv /=.
          by iFrame "GPt Shr Hole". }
        iModIntro. iSplit; [done|]. iSplitR; [by iFrame "GPt Shr"|]. iFrame "H1". iExact "Own". }
    iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
    iModIntro. iSplit; [done|]. iFrame "L". iSplitR.
    { iExists _. iSplit; [by rewrite eval_path_of_val|].
      rewrite -(val_own_intro_sep _ _ _ _ _ D); [|done|].
      2: { rewrite -ty_val_eq. exact (ptr_val_vvalid ty lK y Hv). }
      iFrame "⧖". destruct D as [|D']; [lia|].
      iApply (shr_bor_gho_of_view with "Vpk").
      iApply (shr_view_depth_mono _ _ _ dh gh); [lia|lia|].
      by iApply (shr_view_lft_mono with "Inclα V"). }
    iExists _. iSplit; [done|].
    by iApply (vplace_own_close with "⧖ ⧗p").
  Qed.

  Lemma type_share_vplace_fat_blk {𝔅 𝔄} E L p (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxVRoot K}
      (lt: lty 𝔅) (ty: type 𝔅) β α :
    lt = ShrBlocked (OfTy ty) β →
    pctx_ltail K = true → syn_kind 𝔅 ≠ MKThin → lctx_lft_incl E L α β →
    lctx_lft_alive E L (pctx_lft K) →
    share_wp E L p K α lt ty lt 0.
  Proof.
    intros Hlt Ht Hk Inclα Alv t b tid x₀ ζm D v Hp Hwf.
    iIntros "#LFT #LCNT #TIME #PROPH #UNIQ #E L #⧖ ⧗ _ _ ⧗p Own".
    have Hdl: 1 ≤ pctx_dlev K by apply pctx_vroot_dlev.
    have ?: Closed [] p by eapply eval_path_closed.
    have ?: Closed [] (pctx_vptr K p).
    { apply pctx_vptr_closed; [exact (pctx_pclosed_of_wf _ _ Hwf)|done]. }
    have Hfat := pctx_ltail_vfat K Ht.
    have Hu := pctx_ltail_uend K Ht.
    set y := pctx_get K x₀.
    iDestruct (vroot_own_vrmeta_valid K with "Own") as %Hpmv;
      [subst lt; solve_hnsl|done|subst lt; solve_pmeta|].
    iDestruct (Inclα with "L E") as "#Inclα".
    iDestruct (Alv with "LCNT L E") as "#Alv".
    iMod (share_wp_credits with "TIME ⧗ ⧖") as "[£ #⧖S]"; [solve_ndisj|].
    iMod (llctx_interp_make_guarded_lft with "Alv L") as (γh)
      "(H1 & H2 & #Ghalf & #Hu & #Halfback)"; [solve_ndisj|].
    iDestruct (lc_weaken (pctx_vacc_cred K D) with "£") as "£a";
      [have := pctx_vacc_cred_le K D; rewrite /advance_credits; nia|].
    iMod (vroot_bacc_gen K lt with "LFT PROPH UNIQ Hu H1 £a Own")
      as (G' dh gh tπh bkh bss) "(% & G' & #G'G & -> & %Hdh & %Hagr & (%Hvf & _ & #Wf) & H & P & #UI & Cl)";
      [subst lt; solve_hnsl|done|solve_ndisj|
       subst lt; solve_pmeta|subst lt; solve_lshape|].
    destruct Hdh as (Hdh & Hgh & Hin).
    rewrite Hfat in Hvf. have ? := Hvf I. subst bkh.
    iEval (rewrite Hfat (pctx_kind_owned K) //) in "H".
    iEval (rewrite /pctx_vbcloser /pctx_vbcloser_gen Hfat (pctx_kind_owned K) //) in "Cl".
    set lK := pctx_vloc K (lty_size lt) x₀.
    iDestruct (pctx_vbptrs_ltail_vptr K with "P") as "#Vpk"; [done|].
    (* The pointer to the hole. *)
    iApply wp_fupd.
    iApply (wp_wand with "[P G']").
    { iApply (wp_pctx_vbb _ K (lty_size lt) G' x₀ bss p True%I t b with "[G'] P");
        [solve_ndisj|intros _; by apply pctx_ltail_ptail|by eapply pctx_mok_of_wf|].
      iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->". by iFrame. }
    iIntros (w) "(-> & _ & G' & P)".
    (* Close the place unchanged; the shared view of the hole at [β]. *)
    iAssert (|={⊤ ∖ ↑advN}=> ⌜ty_vvalid ty lK y⌝ ∗ □ shr_view β ty y dh gh tid lK ∗
      fractional.half γh ∗
      vroot_own (pctx_plug K lt) (pctx_vrfn K x₀ ζm (lty_rfn lt y ζm (pctx_vpath K))) D tid
        #(ptr_value (pctx_vrloc K (lty_size lt) x₀) (pctx_vrmeta K x₀)))%I
      with "[H Cl G' P]" as ">(%Hv & #V & H1 & Own)".
    { subst lt; iSimpl in "H".
      - iEval (rewrite /rshr_blocked_owned_b) in "H".
        iDestruct "H" as (bπ Htπ ? fbs -> Hpmx) "(%Hbπ & #Hpb & #GPtA & #Shr & Inh)".
        iAssert (vbytes_shr β (gh+1) ty lK y) as "#GPt".
        { iApply (vbytes_xgrd_grd_mono with "GPtA"); lia. }
        iDestruct (vbytes_grd_valid with "GPt") as %Hv.
        iMod ("Cl" $! (ShrBlocked (OfTy ty) β) (inl (PlaceIn y)) dh gh D [] 1%Qp True%I None tπh
          with "[//] [//] [//] [%] [%] [%] [//] [%] [%] [%] [//] [] ⧖ G' P [] [Inh]") as "(Own & H1 & _)".
        { intros ??. apply prfn_rsv_in. }
        { solve_pmeta. }
        { apply lty_rok_in. }
        { simpl in *. lia. }
        { apply hole_ok_same. }
        { by intros _. }
        { by iLeft. }
        { done. }
        { iIntros "_ !>". iSplit; [|done]. iExists bπ. iSplit; [done|]. rewrite /rshr_blocked_owned_b.
          iExists y, fbs. by iFrame "GPtA Shr Inh Hpb". }
        iModIntro. iSplit; [done|]. iSplitR; [by iFrame "GPt Shr"|]. iFrame "H1". iExact "Own". }
    iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
    iModIntro. iSplit; [done|]. iFrame "L". iSplitR.
    { iExists _. iSplit; [by rewrite eval_path_of_val|].
      rewrite -(val_own_intro_sep _ _ _ _ _ D); [|done|].
      2: { rewrite -ty_val_eq /=. have := ptr_val_vvalid ty lK y Hv. done. }
      iFrame "⧖". destruct D as [|D']; [lia|].
      iApply (shr_bor_gho_of_view with "Vpk").
      iApply (shr_view_depth_mono _ _ _ dh gh); [lia|lia|].
      by iApply (shr_view_lft_mono with "Inclα V"). }
    iExists _. iSplit; [done|].
    iApply (vplace_own_close K lt with "⧖ ⧗p"); [done|..].
    iExact "Own".
  Qed.

  (** The share of [type_share_place_instr] as the evaluation of the pointer or of the address
      of the hole ([share_wp]), by the shape of [K]. *)
  Lemma share_place_wp {𝔅 𝔄} E L p (K: pctx 𝔅 𝔄) `{!PctxVRoot K}
      α (lt: lty 𝔅) (ty: type 𝔅) (lt': lty 𝔅) :
    pctx_shr_bor_ok K → pctx_sleaf E L K α lt ty lt' → lctx_lft_incl E L α (pctx_blft K) →
    lctx_lft_alive E L (pctx_lft K) →
    share_wp E L p K α lt ty lt' (lty_num_skips lt).
  Proof.
    intros Hok Hl Incl Alv. apply share_wp_wf. intros Hwf.
    destruct (syn_sized 𝔅) eqn:Hs.
    { (* A sized leaf, anywhere: the split of [K] as for the read access ([pctx_read_split]). *)
      have ?: Sized 𝔅 by rewrite /Sized Hs.
      have ? : pctx_read K by apply (pctx_read_of_wf K lt Hwf).
      (* Below no shared reference: an unblocked or a shared-blocked leaf. *)
      have Hnoshr: ∀ K: pctx 𝔅 𝔄, PctxNoShr K → PctxVRoot K →
        pctx_sleaf E L K α lt ty lt' → lctx_lft_incl E L α (pctx_blft K) →
        lctx_lft_alive E L (pctx_lft K) →
        share_wp E L p K α lt ty lt' (lty_num_skips lt).
      { clear dependent K. intros K ?? Hl Incl Alv.
        have Hl' : lty_sleaf E L α true lt ty lt'
          by eapply pctx_sleaf_noshr; [apply pctx_no_shr_holds|exact Hl].
        destruct (pctx_uend K) as [κ|] eqn:Hu.
        - inversion Hl' as [ty0 Out Alvα| |b lt0 β Inclβ Hsh|lt0 Hlb Hc _ Alvα Hok];
            subst.
          + apply (type_share_vplace_uend _ _ _ K ty α κ); [done..|].
            by apply lctx_lft_alive_intersect.
          + destruct (lty_ofty_case lt0) as [[ty0 ->]|Hn];
              [by apply (type_share_vplace_uend_blk _ _ _ K _ ty0 β α κ); [done|..]|].
            by apply (type_share_vplace_noshr_shrblk_cpd _ _ _ K lt0 β α).
          + (* A compound whole referent: its body is shared. *)
            rewrite /lty_num_skips Hlb.
            apply (type_share_vplace_noshr_comp _ _ _ K lt α); [done|done|done|done|].
            by apply lctx_lft_alive_intersect.
        - inversion Hl' as [ty0 Out Alvα| |b lt0 β Inclβ Hsh|lt0 Hlb Hc _ Alvα Hok];
            subst.
          + apply (type_share_vplace_noshr _ _ _ K ty α); [done|done|done|].
            by apply lctx_lft_alive_intersect.
          + destruct (lty_ofty_case lt0) as [[ty0 ->]|Hn];
              [by apply (type_share_vplace_noshr_blk _ _ _ K _ ty0 β α); [done|..]|].
            by apply (type_share_vplace_noshr_shrblk_cpd _ _ _ K lt0 β α).
          + rewrite /lty_num_skips Hlb.
            apply (type_share_vplace_noshr_comp _ _ _ K lt α); [done|done|done|done|].
            by apply lctx_lft_alive_intersect. }
      rename select (PctxVRoot K) into HR. rename select (pctx_read K) into HK.
      destruct K as [| |? ? bo n K| |? ? κ K|? ? κ K|? ? κ K| | | | | |? ? tyo κo κlo K|Ba Aa ka Hka tya wa Ka|]; try done;
        simpl in HK.
      - destruct (pctx_read_split K HK) as [(HK' & _ & _)|[(𝔅' & κ & K1 & K2 & -> & HK1 & _ & _)|
          (𝔅' & κ & K1 & K2 & -> & HK1 & _ & _ & _)]].
        + by apply Hnoshr.
        + have ?: PctxNoShr (GPOwn bo n K1) := HK1.
          have [-> ->] := pctx_sleaf_app _ _ (GPOwn bo n K1) (PShr κ K2) _ _ _ _ HK1 Hl.
          rewrite (pctx_blft_app_view (GPOwn bo n K1) (PShr κ K2) (pctx_slft K2 κ)) // in Incl.
          apply share_wp_skips.
          by apply (type_share_vplace_pshr _ _ _ (GPOwn bo n K1) κ K2 lt α).
        + have ?: PctxOwnedPath K1 := HK1. have HK1s : PctxNoShr K1 := pctx_owned_noshr K1 HK1.
          have [? ->] := pctx_sleaf_app _ _ (GPOwn bo n K1) (PResUniq κ K2) _ _ _ _ HK1s Hl.
          rewrite (pctx_blft_app_view (GPOwn bo n K1) (PResUniq κ K2) (pctx_slft K2 κ)) // in Incl.
          apply share_wp_skips.
          by apply (type_share_vplace_res _ _ _ bo n K1 κ K2 lt ty α).
      - destruct HK as [HKs HK].
        destruct (pctx_read_split K HK) as [(HK' & _ & _)|[(𝔅' & κ' & K1 & K2 & -> & HK1 & _ & _)|
          (𝔅' & κ' & K1 & K2 & -> & HK1 & _)]].
        + have ?: PctxNoShr (PUniq κ K) := HK'. by apply Hnoshr.
        + have ?: PctxNoShr (PUniq κ K1) := HK1.
          have [-> ->] := pctx_sleaf_app _ _ (PUniq κ K1) (PShr κ' K2) _ _ _ _ pctx_no_shr_holds Hl.
          rewrite (pctx_blft_app_view (PUniq κ K1) (PShr κ' K2) (pctx_slft K2 κ')) // in Incl.
          apply share_wp_skips.
          by apply (type_share_vplace_pshr _ _ _ (PUniq κ K1) κ' K2 lt α).
        + exfalso. apply (pctx_no_res_app_res K1 κ' K2); [by apply pctx_owned_noshr|done].
      - destruct Hl as [-> ->]. apply share_wp_skips.
          by apply (type_share_vplace_pshr_root _ _ _ κ K lt α).
      - destruct Hl as [? ->]. apply share_wp_skips.
          by apply (type_share_vplace_res_root _ _ _ κ K lt ty α).
    }
    rewrite /pctx_shr_bor_ok Hs /= in Hok. apply orb_True in Hok as [Hok|Hok]; last first.
    { (* The whole pointee of a box below the first shared reference. *)
      apply andb_True in Hok as [_ Ht].
      destruct (pctx_sbox_split K (Is_true_true_1 _ Ht)) as (𝔄' & κ & K1 & ob & n & K2 & -> & HN1).
      have ? : PctxNoShr K1 := HN1.
      have [-> ->] := pctx_sleaf_app _ _ K1 (PShr κ (pctx_app K2 (GPOwn ob n PHole))) _ _ _ _
        pctx_no_shr_holds Hl.
      rewrite (pctx_blft_app_view K1 (PShr κ _) (pctx_slft (pctx_app K2 (GPOwn ob n PHole)) κ)) //
        pctx_slft_app in Incl.
      apply share_wp_skips. by apply type_share_vplace_shr_box. }
    apply orb_True in Hok as [Hok|Hok]; last first.
    { (* Below the first shared reference. *)
      apply andb_True in Hok as [_ Ht].
      destruct (pctx_stail_split K (Is_true_true_1 _ Ht)) as (𝔄' & κ & K1 & K2 & -> & HN1 & Hf).
      rewrite pctx_plug_app in Hwf.
      have ? : PctxNoShr K1 := HN1. have ? : Sized (at_thin_ptrₛ 𝔄') by done.
      have [-> ->] := pctx_sleaf_app _ _ K1 (PShr κ K2) _ _ _ _ pctx_no_shr_holds Hl.
      rewrite (pctx_blft_app_view K1 (PShr κ K2) (pctx_slft K2 κ)) // in Incl.
      apply share_wp_skips. apply orb_true_iff in Hf as [Hf|Hf].
      - by apply type_share_vplace_shr_tail.
      - by apply type_share_vplace_shr_rtail. }
    apply andb_True in Hok as [HN Hok].
    have ? : PctxNoShr K := HN.
    have Hl' : lty_sleaf E L α true lt ty lt' by eapply pctx_sleaf_noshr.
    have {}Hok : is_Some (pctx_uend K) ∨ syn_kind 𝔅 ≠ MKThin ∧ pctx_ltail K = true.
    { destruct (pctx_uend K), (syn_kind 𝔅), (pctx_ltail K); naive_solver. }
    destruct Hok as [[κ Hu]|[Hk Ht]].
    - inversion Hl' as [ty0 Out Alvα| |b lt0 β Inclβ Hsh0|lt0 _ _ Hsz _ _]; subst.
      + apply (type_share_vplace_uend _ _ _ K ty α κ); [done..|].
        by apply lctx_lft_alive_intersect.
      + destruct (lty_ofty_case lt0) as [[ty0 ->]|Hn];
          [by apply (type_share_vplace_uend_blk _ _ _ K _ ty0 β α κ); [done|..]|].
        apply (type_share_vplace_noshr_shrblk_fcpd _ _ _ K lt0 β α);
          [done|done|by eapply pctx_uend_ptail|by rewrite /pctx_uvfat Hu|done|done].
      + by rewrite Hs in Hsz.
    - inversion Hl' as [ty0 Out Alvα| |b lt0 β Inclβ Hsh0|lt0 _ _ Hsz _ _]; subst.
      + apply (type_share_vplace_fat_instr _ _ _ K α ty); [done..|].
        by apply lctx_lft_alive_intersect.
      + destruct (lty_ofty_case lt0) as [[ty0 ->]|Hn];
          [by apply (type_share_vplace_fat_blk _ _ _ K _ ty0 β α); [done|..]|].
        apply (type_share_vplace_noshr_shrblk_fcpd _ _ _ K lt0 β α);
          [done|done|by apply pctx_ltail_ptail|
           by rewrite /pctx_uvfat (pctx_ltail_uend K) // pctx_ltail_vfat|done|done].
      + by rewrite Hs in Hsz.
  Qed.

  (** The shared borrow of the leaf [lt] at the hole of [K], in any place rooted at a value, at
      a given lifetime [α]: the shared reference [&shr{α} ty] to the hole, and the place with
      the leaf [lt'] ([pctx_sleaf]: an unblocked leaf of the owned part becomes
      shared-blocked until [α] ends; otherwise the place is unchanged). [α] is included in
      the bound [pctx_blft K] (the enclosing unique borrow lifetimes, or the lifetime of the
      view below a shared reference or a resolved unique borrow), and in the lifetime of a
      shared-blocked leaf ([pctx_sleaf]); the lifetimes to access the hole are alive
      ([pctx_lft]). The leaf is sized, or unsized on a tail path below the last
      pointer step or the first shared reference, or the whole pointee of a box below the first
      shared reference ([pctx_shr_bor_ok]). The program is the pointer to
      the hole ([pctx_vptr]: its address for a sized leaf, a fat pointer otherwise), after
      [lty_num_skips lt] steps (none for a leaf; for a compound hole shared as a whole, one for
      each of its unblocked leaves and struct nodes, [lty_scnt]). *)
  Lemma type_share_place_instr {𝔅 𝔄} E L I p (K: pctx 𝔅 𝔄) `{!PctxVRoot K}
      α (lt: lty 𝔅) (ty: type 𝔅) (lt': lty 𝔅) :
    pctx_shr_bor_ok K → pctx_sleaf E L K α lt ty lt' → lctx_lft_incl E L α (pctx_blft K) →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt] (skips (lty_num_skips lt) (&ˢ (pctx_vptr K p))%E)
      (λ v, +[v ◁ᵥ &shr{α} ty; p ◁ₗ pctx_plug K lt'])
      (λ post '-[x], post -[(pctx_vloc K (lty_size lt) x.1, pctx_get K x.1); x]).
  Proof. intros. apply (type_share_of_wp E L I p K). by apply share_place_wp. Qed.

  (** ** Boxes of structs with a slice tail as places with a fat tail leaf *)

  Lemma tstruct_fplace_pmok {𝔄l 𝔅} L (tyl: typel 𝔄l) (ty: type 𝔅) :
    lty_pmok (tstruct_fplace L tyl ty).
  Proof.
    rewrite lty_pmok_struct. induction tyl as [|?? t tyl IH]; [done|].
    destruct tyl; [done|]. exact IH.
  Qed.

  (** The same at the byte-indexed interpretation, at exact bytes (the node of a compound body). *)
  Lemma tstruct_fat_bown_l {iv: bool} {o 𝔄l 𝔅} `{!Sized 𝔅} m L (tyl: typel 𝔄l) (ty: type 𝔅)
      (x: ~~(tstructₛ L (𝔄l ++ [sliceₛ 𝔅]))) ζm q fbs d g tid l :
    ArrayLen (length (plast x)) →
    vbytes_frz (tstruct_ty L (tyl h++ +[slice_ty ty])) l x fbs ∗
      ▷^m ty_gho_own (tstruct_ty L (tyl h++ +[slice_ty ty])) x d g tid ⊢
    ltype_obown o false true iv (tstruct_fplace L tyl ty) m (lty_pat (tstruct_fplace L tyl ty))
      (lty_rfn (tstruct_fplace L tyl ty) x ζm q) (λ _, bt_leaf fbs) d g tid l.
  Proof.
    intros ?.
    have Hpm := lty_rfn_pmeta (tstruct_fplace L tyl ty) x ζm q (tstruct_fplace_pmok L tyl ty).
    rewrite vbytes_frz_tstruct_slice.
    iIntros "[(%fbss & %fbt & %bs & -> & Fs & T & Pad) Gho]".
    iDestruct (fields_bytes_frz_length with "Fs") as %Hlen.
    cbn [ltype_bown lty_pat pat_struct]. rewrite {1}lty_rfn_struct /struct_bnodeb -(lty_rfn_struct _ _) Hpm.
    iExists ((λ fb, λ _: proph_asn, bt_leaf fb) <$> (fbss ++ [fbt])), bs. iFrame "Pad".
    iSplit.
    { iPureIntro. intros π. rewrite (struct_goffsets_slice L true 𝔄l 𝔅 (syn_pmeta x) PMThin).
      by rewrite /struct_tree -list_fmap_compose (list_fmap_ext _ bt_leaf) // bt_fill_leaves. }
    rewrite fields_rfn_app fields_rfn_ofty hmap_lastb_app_last hcmap_app fields_bnode_app_gen.
    change (struct_goffsets L true ?A ?pm) with (tstruct_goffsets L A pm). rewrite tstruct_goffsets_snoc ?tail_align_slice fmap_app.
    rewrite !take_app_length' ?length_tstruct_offsets ?length_hcmap ?length_fmap //.
    rewrite !drop_app_length' ?length_tstruct_offsets ?length_hcmap ?length_fmap //.
    rewrite fields_ofty_bown. iEval (rewrite /= fields_ty_gho_own_app /= !bi.laterN_sep) in "Gho".
    iDestruct "Gho" as "[Gs [Gt _]]".
    iFrame "Fs Gs". iSplitL; [|done].
    rewrite /bleaf /rofty_rel_b /rofty_owned_at /tstruct_toffset syn_align_slice.
    iExists (λ _, fbt). iSplit; [done|].
    iExists _, fbt. iSplit; [done|]. iSplit; [done|]. iSplit; [done|]. iFrame "T Gt".
  Qed.

  Lemma tstruct_fat_bown_r {iv: bool} {o 𝔄l 𝔅} `{!Sized 𝔅} m L (tyl: typel 𝔄l) (ty: type 𝔅)
      (x: ~~(tstructₛ L (𝔄l ++ [sliceₛ 𝔅]))) ζm q bπ d g tid l :
    ArrayLen (length (plast x)) →
    ltype_obown o false true iv (tstruct_fplace L tyl ty) m (lty_pat (tstruct_fplace L tyl ty))
      (lty_rfn (tstruct_fplace L tyl ty) x ζm q) bπ d g tid l ⊢
    ∃ fbs, ⌜∀ π, bt_bytes (bπ π) = fbs⌝ ∗ vbytes_frz (tstruct_ty L (tyl h++ +[slice_ty ty])) l x fbs ∗
      ▷^m ty_gho_own (tstruct_ty L (tyl h++ +[slice_ty ty])) x d g tid.
  Proof.
    intros ?.
    have Hpm := lty_rfn_pmeta (tstruct_fplace L tyl ty) x ζm q (tstruct_fplace_pmok L tyl ty).
    cbn [ltype_bown lty_pat pat_struct]. rewrite {1}lty_rfn_struct /struct_bnodeb -(lty_rfn_struct _ _) Hpm.
    iIntros "(%bπs & %bs & %Htπ & F & Pad)".
    rewrite fields_rfn_app fields_rfn_ofty hmap_lastb_app_last hcmap_app fields_bnode_app_gen.
    change (struct_goffsets L true ?A ?pm) with (tstruct_goffsets L A pm). rewrite tstruct_goffsets_snoc ?tail_align_slice.
    rewrite !take_app_length' ?length_tstruct_offsets ?length_hcmap //.
    rewrite !drop_app_length' ?length_tstruct_offsets ?length_hcmap //.
    iDestruct "F" as "[Fh Ft]".
    iDestruct (fields_ofty_bown_const with "Fh") as %[fbss Hfbss]. rewrite Hfbss.
    rewrite fields_ofty_bown. iDestruct "Fh" as "[Fs Gs]".
    destruct (drop (length 𝔄l) bπs) as [|bπt rest] eqn:Hdr; [by iDestruct "Ft" as "[]"|].
    iDestruct "Ft" as "[(%bπl & %Ht & %x' & %fbt & -> & _ & %Hbt & T & Gt) %Hrest]".
    iExists (fill_fields (zip (tstruct_goffsets L (𝔄l ++ [sliceₛ 𝔅]) PMThin) (fbss ++ [fbt])) (inr <$> bs)).
    iSplit.
    { iPureIntro. intros π. rewrite Htπ.
      rewrite (struct_goffsets_slice L true 𝔄l 𝔅 _ PMThin).
      have -> : bπs = ((λ fb, λ _: proph_asn, bt_leaf fb) <$> fbss) ++ [bπt].
      { by rewrite -(take_drop (length 𝔄l) bπs) Hfbss Hdr Hrest. }
      rewrite /struct_tree /bt_fill /= !fmap_app /= Ht Hbt -!list_fmap_compose.
      do 3 f_equal. by rewrite (list_fmap_ext _ id) // list_fmap_id. }
    rewrite vbytes_frz_tstruct_slice. iEval (rewrite /= fields_ty_gho_own_app /= !bi.laterN_sep).
    iSplitR "Gs Gt"; [|by iFrame].
    iExists fbss, fbt, bs. rewrite /tstruct_toffset. iEval (rewrite syn_align_slice) in "T". by iFrame.
  Qed.

  Lemma lty_num_receipts_tstruct_fplace {𝔄l 𝔅} L (tyl: typel 𝔄l) (ty: type 𝔅) e mm :
    lty_num_receipts (tstruct_fplace L tyl ty) e mm = 0.
  Proof. rewrite /= hsum_app /=. induction tyl as [|?? t tyl IH]; [done|]. by rewrite /= IH. Qed.

  (** ** Stepwise conversions at the whole referent of a unique borrow

      The leaf [OfTy S] of a struct with a slice tail at the whole referent of the last unique
      borrow ([pctx_uend K = Some κ], in [Uniq] mode) is unfolded into the place of its fields
      with the tail as a leaf, and back (the body of the borrow is switched, [cpd_unfold_uniq], [cpd_fold_uniq], at a fat position). *)

  Lemma tstruct_fplace_eq {𝔄l 𝔅} L (tyl: typel 𝔄l) (ty: type 𝔅) :
    tstruct_fplace L tyl ty = GStructLty L true (hmap (λ _ ty', OfTy ty') (tyl h++ +[slice_ty ty])).
  Proof. by rewrite hmap_app. Qed.

  Lemma lty_fold_tstruct_fplace {𝔄l 𝔅} L (tyl: typel 𝔄l) (ty: type 𝔅) :
    lty_fold (tstruct_fplace L tyl ty) = tstruct_ty L (tyl h++ +[slice_ty ty]).
  Proof. by rewrite tstruct_fplace_eq /= lty_fold_ofty_fields. Qed.

  Lemma lty_rfn_tstruct_fplace {𝔄l 𝔅} L (tyl: typel 𝔄l) (ty: type 𝔅) x ζm q :
    lty_rfn (tstruct_fplace L tyl ty) x ζm q =
      inr (pmap (G:=λ 𝔅, prfn 𝔅) (λ _ x, inl (PlaceIn x)) x).
  Proof. by rewrite tstruct_fplace_eq lty_rfn_struct fields_rfn_ofty. Qed.

  Lemma tstruct_fplace_rsv {𝔄l 𝔅} L (tyl: typel 𝔄l) (ty: type 𝔅) x ζm q ζl :
    prfn_rsv (lty_rfn (tstruct_fplace L tyl ty) x ζm q) ζl.
  Proof.
    rewrite lty_rfn_tstruct_fplace. have := prfn_rsv_fields_in (𝔄l:=𝔄l ++ [sliceₛ 𝔅]) L x ζl.
    by rewrite /prfn_fields_in /=.
  Qed.

  Lemma tstruct_fplace_den {𝔄l 𝔅} L (tyl: typel 𝔄l) (ty: type 𝔅) x ζm q π :
    prfn_den (lty_rfn (tstruct_fplace L tyl ty) x ζm q) π = vπ x π.
  Proof.
    rewrite lty_rfn_tstruct_fplace. have := prfn_den_fields_in (𝔄l:=𝔄l ++ [sliceₛ 𝔅]) L x.
    rewrite /prfn_fields_in /=. intros H. by rewrite (f_equal (λ f, f π) H).
  Qed.

  Lemma tstruct_fplace_pat {𝔄l 𝔅} L (tyl: typel 𝔄l) (ty: type 𝔅) :
    pat_blk_lfts (lty_pat (tstruct_fplace L tyl ty)) = [].
  Proof. rewrite tstruct_fplace_eq. apply pat_blk_lfts_ofty_fields. Qed.

  Lemma tstruct_fplace_feq {𝔄l 𝔅} L (tyl: typel 𝔄l) (ty: type 𝔅) :
    lty_feq (tstruct_fplace L tyl ty).
  Proof. induction tyl as [|??? tyl IH]; [done|]. by split. Qed.

  Lemma vplace_conv_tstruct_unfold {𝔄l 𝔅 𝔄} `{!Sized 𝔅} L (K: pctx (tstructₛ L (𝔄l ++ [sliceₛ 𝔅])) 𝔄) κx
      (tyl: typel 𝔄l) (ty: type 𝔅) :
    is_Some (pctx_uend K) →
    vplace_uconv K κx (OfTy (tstruct_ty L (tyl h++ +[slice_ty ty]))) (tstruct_fplace L tyl ty) (=).
  Proof.
    intros [κ Hu]. iIntros (x ζm dh gh D tid lh G E ? HE ???) "#LFT #PROPH #UNIQ _ #Gk G _ _ _ Hl".
    rewrite (pctx_kind_uniq K κ) // !ltype_own_gcp_uniq.
    set y := pctx_get K x. set lt := tstruct_fplace L tyl ty.
    iDestruct "Hl" as (x' idx -> [_ Hpv]) "Body".
    have ? : ArrayLen (length (plast y)).
    { rewrite syn_pmeta_tstruct_slice in Hpv. by apply array_len_of_range. }
    iMod (cpd_unfold_uniq lt κ (pctx_hξi K x) y (lty_rfn lt y ζm (pctx_vpath K)) dh gh tid lh E G
      with "LFT PROPH UNIQ [] G [Body]") as "[Own G]";
      [done|apply tstruct_fplace_feq|apply tstruct_fplace_pat|
       by rewrite lty_rfn_tstruct_fplace; eexists|apply tstruct_fplace_rsv|intros; exact I|apply tstruct_fplace_den|
       apply lty_rfn_pmeta, tstruct_fplace_pmok|done| |trans lazyE; [|set_solver]; rewrite /lazyE; solve_ndisj| | |].
    { iIntros (dd gg fbs) "[Gho B] !>". rewrite lty_fold_tstruct_fplace.
      iExists _. iSplit; [iPureIntro; apply bt_agree_refl|].
      iApply (tstruct_fat_bown_l 0 with "[$B $Gho]"). }
    { iApply (guards_transitive with "Gk"). iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|].
      by iApply pctx_ulft_uend. }
    { rewrite /ltype_own lty_fold_tstruct_fplace /=. iExists y, idx. by iFrame. }
    iModIntro. iExists y, [], 1%Qp. iSplit; [done|].
    iSplitR; [iApply prfn_sem_den=> π; rewrite /lt tstruct_fplace_den; cbn [lty_rfn];
      by rewrite prfn_den_in|]. iSplit.
    { iPureIntro. intros ??. apply tstruct_fplace_rsv. }
    iSplitR; [done|]. iIntros "_ !>". iFrame "G". by rewrite /ltype_own.
  Qed.

  Lemma vplace_conv_tstruct_fold {𝔄l 𝔅 𝔄} `{!Sized 𝔅} L (K: pctx (tstructₛ L (𝔄l ++ [sliceₛ 𝔅])) 𝔄) κx
      (tyl: typel 𝔄l) (ty: type 𝔅) :
    is_Some (pctx_uend K) →
    vplace_uconv K κx (tstruct_fplace L tyl ty) (OfTy (tstruct_ty L (tyl h++ +[slice_ty ty]))) (=).
  Proof.
    intros [κ Hu]. iIntros (x ζm dh gh D tid lh G E ? HE ???) "#LFT #PROPH #UNIQ _ #Gk G _ £ _ Hl".
    iDestruct (lc_weaken 1 with "£") as "£"; [lia|].
    rewrite (pctx_kind_uniq K κ) // !ltype_own_gcp_uniq.
    set y := pctx_get K x. set lt := tstruct_fplace L tyl ty.
    iMod (cpd_fold_uniq lt κ (pctx_hξi K x) y (lty_rfn lt y ζm (pctx_vpath K)) dh gh tid lh E G
      with "LFT PROPH UNIQ [] [] G £ [Hl]") as "[Own G]";
      [done|by rewrite lty_rfn_pmeta; [|apply tstruct_fplace_pmok]| |
       trans lazyE; [|set_solver]; rewrite /lazyE; solve_ndisj| | | |].
    { iIntros (x₀ bπ dd gg (Hpm & Hpv' & Hal)) "N !>".
      rewrite lty_rfn_pmeta in Hpm; [|apply tstruct_fplace_pmok].
      rewrite -Hpm syn_pmeta_tstruct_slice in Hpv'.
      have ? : ArrayLen (length (plast y)) by apply array_len_of_range.
      rewrite lty_fold_tstruct_fplace.
      iDestruct (tstruct_fat_bown_r 0 with "N") as (fbs) "[_ [B G]]". iExists fbs. iFrame. }
    { iApply (guards_transitive with "Gk"). iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|].
      by iApply pctx_ulft_uend. }
    { iApply (guards_transitive with "Gk"). by iApply pctx_ulft_uend_fold_l. }
    { done. }
    iModIntro. iExists y, [], 1%Qp. iSplit; [done|].
    iSplitR; [iApply prfn_sem_den=> π; rewrite /lt tstruct_fplace_den; cbn [lty_rfn];
      by rewrite prfn_den_in|]. iSplit.
    { iPureIntro. intros ??. apply prfn_rsv_in. }
    iSplitR; [done|]. iIntros "_ !>". iFrame "G". rewrite /ltype_own lty_fold_tstruct_fplace. done.
  Qed.

  (** The well-formedness of the place of a struct with a slice tail. *)
  Lemma lty_wfg_tstruct_fplace s {𝔄l 𝔅} `{!TCForall Sized 𝔄l} `{!Sized 𝔅} L (tyl: typel 𝔄l)
      (ty: type 𝔅) :
    wp_part s = false → wp_res s = false → wp_uk s = UNone ∨ wp_uk s = URoot → wp_root s = false →
    lty_wfg s (tstruct_fplace L tyl ty).
  Proof.
    intros Hp Hr Hk Hrt. rewrite lty_wfg_struct ltys_wfg_app. split_and!.
    - by rewrite Hp.
    - by rewrite Hr.
    - destruct Hk as [-> | ->]; [done|]. simpl. by rewrite hnilb_app_cons.
    - rewrite /= removelast_last. by apply TCForall_Forall.
    - by rewrite Hrt.
    - clear. induction tyl; constructor; [|done]. apply lty_wfg_leaf_any; [done..|].
      try unfold lty_wknode in *; cbn [wpos_field wpos_child wp_uk]; destruct (wp_uk s); simpl; naive_solver.
    - split_and!; [done|done| |done]. cbn [wpos_field wpos_child wp_uk]. destruct Hk as [-> | ->]; simpl; [done|exact sized].
    - done.
  Qed.

  Lemma lty_wfg_tail_change s {𝔄lb 𝔄} L (lb: hlist lty 𝔄lb) (lt lt': lty 𝔄) :
    lty_fold lt' = lty_fold lt → lty_wfg (wpos_field s true true) lt' →
    lty_wfg s (GStructLty L true (lb h++ +[lt])) → lty_wfg s (GStructLty L true (lb h++ +[lt'])).
  Proof. intros Hf Ht H. by apply (lty_wfg_plug_change (GPField L true lb PHole +[]) s lt lt'). Qed.

  Lemma lty_wf_to_unone {𝔅 𝔄} n (K: pctx 𝔅 𝔄) `{!PctxOwnedPath K} (lt lt': lty 𝔅) :
    (∀ s, wp_uk s = UNone → wp_res s = false → wp_root s = false → lty_wfg s lt → lty_wfg s lt') →
    lty_wf_to (pctx_pos (POwn n K)) lt lt'.
  Proof.
    intros H. rewrite /lty_wf_to /lty_wf_at /pctx_pos /=.
    match goal with |- lty_wfg (pctx_gpos K ?s) _ → _ =>
      destruct (pctx_gpos_owned K s) as [??] end; [done..|]. apply H; [done|done|].
    by apply pctx_gpos_root.
  Qed.

  Lemma pctx_gpos_uend_root {𝔅 𝔄} (K: pctx 𝔅 𝔄) κ s :
    pctx_uend K = Some κ → wp_root (pctx_gpos K s) = false.
  Proof.
    induction K in s |- *; simpl; try done; intros Hu; try by apply IHK.
    destruct K; try by apply IHK. done.
  Qed.

  Lemma ghost_unfold_vplace_tstruct {𝔄l 𝔅 𝔄} `{!TCForall Sized 𝔄l} `{!Sized 𝔅} E L p H
      (K: pctx (tstructₛ H (𝔄l ++ [sliceₛ 𝔅])) 𝔄) `{!PctxNoShr K} `{!PctxVRoot K}
      (tyl: typel 𝔄l) (ty: type 𝔅) :
    is_Some (pctx_uend K) →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K (OfTy (tstruct_ty H (tyl h++ +[slice_ty ty])))) +[] (pctx_plug K (tstruct_fplace H tyl ty)) +[] 2
      (λ post '-[x], post -[x]).
  Proof.
    intros Hu Alv. eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change _ _ _ K static _ _ (=)); [by apply lctx_lft_alive_static_r|by rewrite lty_fold_tstruct_fplace|
        done|by apply lty_num_receipts_le_of_eq; fun_ext=> e; fun_ext=> mm; rewrite lty_num_receipts_tstruct_fplace|apply lty_blk_ok_nil, tstruct_fplace_pat|
        by apply pctx_hnsl_nslice| |by intros ?? ->|
        apply vplace_conv_of_uniq; [done|by apply vplace_conv_tstruct_unfold]]].
    2: { intros _. destruct Hu as [κ Hu]. destruct (pctx_gpos_uend K κ wpos_top) as (Hk & Hp & Hr & _); [done..|].
      apply (lty_wfg_tstruct_fplace (pctx_gpos K wpos_top) H tyl ty);
        [done|done|by right|by eapply pctx_gpos_uend_root]. }
    intros post [[x₀ ζm] []] mask π Hπ [x₀' ζm'] Hζ Hin (y' & <- & Hx).
    simpl in *. subst. by rewrite pctx_set_get.
  Qed.

  Lemma ghost_fold_vplace_tstruct {𝔄l 𝔅 𝔄} `{!Sized 𝔅} E L p H
      (K: pctx (tstructₛ H (𝔄l ++ [sliceₛ 𝔅])) 𝔄) `{!PctxNoShr K} `{!PctxVRoot K}
      (tyl: typel 𝔄l) (ty: type 𝔅) :
    is_Some (pctx_uend K) →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K (tstruct_fplace H tyl ty)) +[] (pctx_plug K (OfTy (tstruct_ty H (tyl h++ +[slice_ty ty])))) +[] 2
      (λ post '-[x], post -[x]).
  Proof.
    intros Hu Alv. eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change _ _ _ K static _ _ (=));
        [by apply lctx_lft_alive_static_r|by rewrite lty_fold_tstruct_fplace|done|
         by apply lty_num_receipts_le_of_eq; fun_ext=> e; fun_ext=> mm; rewrite lty_num_receipts_tstruct_fplace|done|by apply pctx_hnsl_nslice|
         apply lty_wf_to_all=> s; apply lty_wfg_fold_ofty; [cbn; tauto|done]|by intros ?? ->|
         apply vplace_conv_of_uniq; [done|by apply vplace_conv_tstruct_fold]]].
    intros post [[x₀ ζm] []] mask π Hπ [x₀' ζm'] Hζ Hin (y' & <- & Hx).
    simpl in *. subst. by rewrite pctx_set_get.
  Qed.

  (** ** Owned stepwise conversions at fat positions

      At a hole of an owned place on a tail path of the root ([pctx_hfat K true]: on a tail path of the root, [pctx_fat K true], or of the pointee of a box in the place), the metadata
      of the hole is the root's, which is valid ([oroot_ok]): [tctx_oplace_change_fhole] gives
      it to the conversion of the hole. With it, the leaf [OfTy S] of a struct with a slice tail
      is unfolded into the place of its fields with the tail as a leaf ([tstruct_fplace]), and
      the tail leaf [OfTy (slice_ty ty)] becomes the slice place of its elements, with any
      siblings (blocked ones too): the alignment of the tail is in the padding of the struct. *)

  (** The metadata of a hole at a fat position below an owned pointer (not on a tail path of
      the root) is valid: the facts of the pointee of the owned pointer ([oroot_okm]). *)
  Lemma pctx_own_hfat_pm {iv: bool} {o v: bool} {𝔅 𝔄} (K: pctx 𝔅 𝔄) bk n pm m x ζm q r tπh Xh bkh
      tπ d g tid l :
    pm = syn_pmeta (pctx_get K x) →
    pctx_obgownb bk o v iv K n pm m x ζm q r tπh Xh bkh tπ d g tid l -∗
    ⌜pctx_fat K v = false → pctx_hfat K v = true → pm_valid pm⌝.
  Proof.
    induction K in bk, iv, v, m, x, q, r, tπh, tπ, d, l |- *; cbn [pctx_obgownb pctx_fat pctx_hfat pctx_get];
      intros Hpm;
      [iIntros "_"; iPureIntro; by intros ->| | | |by iIntros "[]"|by iIntros "[]"|by iIntros "[]"| | | | | | | |].
    - iIntros "(% & % & % & % & _ & _ & _ & A & _)". iDestruct (IHK with "A") as %IH; [done|].
      iPureIntro. intros Hf Hh.
      destruct u, (hnilb la), v; simpl in *; apply IH; rewrite ?pctx_fat_false; done.
    - iIntros "(% & _ & %Hok & _ & _ & _ & _ & _ & _ & A)". iDestruct (IHK with "A") as %IH; [done|].
      iPureIntro. intros _ Hh.
      destruct (pctx_fat K true) eqn:Hf; [|by apply IH].
      rewrite (pctx_rpmeta_get K x.2 pm Hpm) in Hok. rewrite Hpm (pctx_fat_pmeta K true) //.
      destruct Hok as (_ & [Hs|(_ & ? & _)] & _); [|done]. by rewrite syn_pmeta_sized.
    - destruct (psum_proj i x) eqn:Hy; [|by iIntros "[]"]. iIntros "(% & % & % & _ & _ & A)".
      iDestruct (IHK with "A") as %IH; [by rewrite /psum_proj_or Hy in Hpm|].
      iPureIntro. intros _ Hh. apply IH; [apply pctx_fat_false|done].
    - iIntros "(_ & % & % & _ & A & _)". iDestruct (IHK with "A") as %IH; [done|]. iPureIntro.
      intros _ Hh. apply IH; [apply pctx_fat_false|done].
    - iIntros "(_ & % & % & _ & _ & _ & A)". iDestruct (IHK with "A") as %IH; [done|]. iPureIntro.
      intros _ Hh. apply IH; [apply pctx_fat_false|done].
    - iIntros "(_ & % & _ & A)". iDestruct (IHK with "A") as %IH; [done|]. iPureIntro. intros _ Hh.
      apply IH; [apply pctx_fat_false|done].
    - iIntros "(_ & A & _)". iDestruct (IHK with "A") as %IH; [done|]. iPureIntro. intros _ Hh.
      apply IH; [apply pctx_fat_false|done].
    - destruct (x.2 -!! i) eqn:Hy; [|by iIntros "[]"].
      iIntros "(_ & _ & %γ & % & % & _ & _ & _ & _ & _ & A)".
      iDestruct (IHK with "A") as %IH; [by rewrite /union_get Hy in Hpm|].
      iPureIntro. intros _ Hh. apply IH; [apply pctx_fat_false|done].
    - iIntros "(_ & A)". by iDestruct (IHK with "A") as %IH.
    - iIntros "(_ & A)". iDestruct (IHK with "A") as %IH; [done|]. iPureIntro. intros _ Hh.
      apply IH; [apply pctx_fat_false|done].
    - iIntros "(_ & %tπs & %tπk & _ & _ & _ & _ & A)". iDestruct (IHK with "A") as %IH; [done|].
      iPureIntro. intros _ Hh. apply IH; [apply pctx_fat_false|done].
  Qed.

  Lemma vroot_bframe_hfat_pm {𝔅 𝔄} (K: pctx 𝔅 𝔄) n pm x ζm r tπh Xh bkh bs d g tid l :
    pm = syn_pmeta (pctx_get K x) →
    vroot_bframe K n pm x ζm r tπh Xh bkh bs d g tid l -∗
    ⌜pctx_fat K true = false → pctx_hfat K true = true → pm_valid pm⌝.
  Proof.
    iIntros (?) "F". iDestruct (vroot_bframe_x with "F") as (tπ) "F". by iApply pctx_own_hfat_pm.
  Qed.

  (** A frame that does not see the exclusive bytes of the hole has its hole at the backend of
      the root (in the region of the root) or at [[]] (below a pointer step). *)
  Lemma pctx_obgownb_xunseen_bk {iv: bool} {o v: bool} {𝔅 𝔄} (K: pctx 𝔅 𝔄) bk n pm m x ζm q r tπh Xh
      bkh tπ d g tid l :
    pctx_obgownb bk o v iv K n pm m x ζm q r tπh Xh bkh tπ d g tid l ⊢
    ⌜pctx_xseen K = false → if pctx_in_region K then bkh = bk else bkh = []⌝.
  Proof.
    induction K in bk, iv, v, m, x, q, r, tπh, tπ, d, l |- *;
      cbn [pctx_obgownb pctx_xseen pctx_in_region].
    - iIntros "[_ ->] _". done.
    - iIntros "(% & % & % & % & _ & _ & _ & A & _)". by iApply IHK.
    - iIntros "(% & _ & _ & _ & _ & _ & _ & _ & _ & A)". iDestruct (IHK with "A") as %IH. iPureIntro.
      intros Hx. specialize (IH Hx). by destruct (pctx_in_region K).
    - destruct (psum_proj i x); [|by iIntros "[]"]. iIntros "(% & % & % & _ & _ & A)". by iApply IHK.
    - by iIntros "[]".
    - by iIntros "[]".
    - by iIntros "[]".
    - iIntros "(% & % & % & _ & A & _)". by iApply IHK.
    - iIntros "(% & % & % & _ & _ & _ & A)". by iApply IHK.
    - iIntros "(% & % & _ & A)". by iApply IHK.
    - iIntros "(% & A & _)". by iApply IHK.
    - destruct (x.2 -!! i) eqn:Hy; [|by iIntros "[]"].
      iIntros "(_ & _ & %γ & % & % & _ & _ & _ & _ & _ & A)". iDestruct (IHK with "A") as %IH.
      iPureIntro. intros [Hr Hx]%orb_false_iff. specialize (IH Hx). by rewrite Hr in IH |- *.
    - iIntros "(_ & A)". by iApply IHK.
    - iIntros "(% & A)". by iApply IHK.
    - iIntros "(_ & %tπs & %tπk & _ & _ & _ & _ & A)". by iApply IHK.
  Qed.

  Lemma vroot_bframe_xunseen {𝔅 𝔄} (K: pctx 𝔅 𝔄) n pm x ζm r tπh Xh bkh bs d g tid l :
    vroot_bframe K n pm x ζm r tπh Xh bkh bs d g tid l ⊢ ⌜pctx_xseen K = false → bkh = []⌝.
  Proof.
    iIntros "(%tπ & _ & _ & _ & _ & Fr)". iDestruct (pctx_obgownb_xunseen_bk with "Fr") as %H.
    iPureIntro. intros Hx. specialize (H Hx). by destruct (pctx_in_region K).
  Qed.

  (** A frame that does not see the exclusive bytes of the hole is at any of them. *)
  Lemma vroot_bframe_xh {𝔅 𝔄} (K: pctx 𝔅 𝔄) n pm x ζm r tπh Xh Xh' bkh bs d g tid l :
    pctx_xseen K = false →
    vroot_bframe K n pm x ζm r tπh Xh bkh bs d g tid l ⊢ vroot_bframe K n pm x ζm r tπh Xh' bkh bs d g tid l.
  Proof. intros Hx. rewrite /vroot_bframe. by setoid_rewrite (pctx_obgownb_xh K _ _ _ _ _ _ _ _ _ Xh Xh'). Qed.

  (** A hole at a fat position is not seen by the frame. *)
  Lemma pctx_hfat_xseen {𝔅 𝔄} (K: pctx 𝔅 𝔄) v : pctx_hfat K v = true → pctx_xseen K = false.
  Proof.
    induction K in v |- *; simpl; try by apply IHK.
    - done.
    - intros Hh. apply orb_false_iff. split; [|by eapply IHK].
      destruct (pctx_in_region K) eqn:Hr; [|done]. have := pctx_hfat_region_false K (Is_true_eq_left _ Hr). congruence.
  Qed.

  (** [tctx_oplace_change_hole] with the validity of the metadata of a hole at a fat position, for
      a change that keeps the bytes and the masks of the hole ([hole_keep]), at a hole whose
      exclusive bytes the frame does not see ([pctx_xseen K = false]: the hole is at the
      backend [[]]; true at every fat position, [pctx_hfat_xseen]). *)
  Lemma tctx_oplace_change_fhole {𝔅 𝔄} E L p n (K: pctx 𝔅 𝔄) `{!PctxOwnedPath K} (lt lt': lty 𝔅) :
    syn_nslice 𝔅 → pctx_xseen K = false → lty_wf_to (pctx_pos (POwn n K)) lt lt' →
    lty_size lt' = lty_size lt → (∀ e mm, lty_num_receipts lt' e mm ≤ lty_num_receipts lt e mm) →
    (∀ y ζm q tπ d g tid l, (pctx_hfat K true = true → pm_valid (syn_pmeta y)) →
       ltype_obown false false (pctx_hfat K true) (pctx_hinv K false) lt (pctx_mode K 1) (lty_pat lt) (lty_rfn lt y ζm q)
         tπ d g tid l ={⊤}=∗
       ∃ tπ', ⌜hole_keep (lty_rfn lt y ζm q) (lty_rfn lt' y ζm q) tπ tπ'⌝ ∗
         ltype_obown false false (pctx_hfat K true) (pctx_hinv K false) lt' (pctx_mode K 1) (lty_pat lt') (lty_rfn lt' y ζm q)
           tπ' d g tid l) →
    tctx_incl E L +[p ◁ₗown{n} pctx_plug K lt] +[p ◁ₗown{n} pctx_plug K lt']
      (λ post '-[x], post -[x]).
  Proof.
    intros Hns Hxs Hto Hsz Hnb Hown. split; [by intros ??? [? []]|].
    iIntros (G tid [[[[l bs0] x₀] ζm] []] mask post ?) "_ _ _ _ _ _ $ [T _] Obs".
    iDestruct "T" as (v Hp Hwf D d g) "(⧖ & ⧗ & -> & %Hvr & Vp & %Hle & Fr & Own)".
    have HwK : PctxSwf K by apply (pctx_swf_of_wf (POwn n K) lt (pctx_hnsl_nslice _ Hns) Hwf).
    rewrite !lty_rfn_plug.
    iDestruct (vroot_bown_gplug_pmeta with "Own") as %Hpm.
    iDestruct (vroot_bown_gplug_open_rfn with "Own") as (tπh bkh) "(H & Rest & _)"; [by destruct Hvr|].
    iDestruct (vroot_bframe_xunseen with "Rest") as %Hbk. have ? := Hbk Hxs. subst bkh.
    iDestruct (vroot_bframe_hfat_pm with "Rest") as %Hpn; [done|].
    have Hpv: pctx_hfat K true = true → pm_valid (syn_pmeta (pctx_get K x₀)).
    { intros Hh. destruct (pctx_fat K true) eqn:Hf.
      - rewrite (pctx_fat_pmeta K true) //. by eapply oroot_ok_pm_valid.
      - move: (Hpn eq_refl Hh). done. }
    iMod (Hown with "H") as (tπh' Hc) "H"; [done|].
    iDestruct (ltype_bown_grfn_pmeta with "H") as %Hpm'.
    iDestruct (vroot_bframe_change K _ _ _ _ _ (lty_rfn lt' (pctx_get K x₀) ζm (pctx_path K [])) _ tπh'
      _ _ _ _ _ _ _ None with "Rest") as "Rest";
      [done|done|by apply hole_keep_cond|by apply hole_keep_ucond|].
    rewrite vroot_xbytes_none (vroot_bframe_xh K _ _ _ _ _ _ (lty_vxexcl lt _)
      (lty_vxexcl lt' (lty_rfn lt' (pctx_get K x₀) ζm (pctx_path K [])))) //.
    iModIntro. iExists -[(((l, bs0), x₀), ζm)]. iFrame "Obs". iSplit; [|done].
    rewrite /tctx_elt_interp. iExists _. iSplit; [done|].
    iSplit; [iPureIntro; apply (lty_wf_plug_change_owned (POwn n K) lt); [done|];
      by apply Hto, (lty_wf_plug (POwn n K))|].
    iExists D, d, g.
    iDestruct (cumulative_time_receipt_mono (lty_num_receipts (pctx_plug K lt') 0 0) with "⧗") as "⧗";
      [by apply lty_num_receipts_plug_le|].
    iFrame "⧖ ⧗ Fr Vp".
    iSplit; [done|]. iSplit; [done|]. iSplit; [done|].
    rewrite !lty_rfn_plug.
    iApply (vroot_bown_gplug_close with "H"); [solve_lshape|..]. rewrite Hsz Hpm'. iFrame.
  Qed.

  (** The same as a ghost change (no package). *)
  Lemma vplace_ghost_oplace_fhole {𝔅 𝔄} E L p n (K: pctx 𝔅 𝔄) `{!PctxOwnedPath K} (lt lt': lty 𝔅) :
    syn_nslice 𝔅 → pctx_xseen K = false → lty_wf_to (pctx_pos (POwn n K)) lt lt' →
    lty_size lt' = lty_size lt → (∀ e mm, lty_num_receipts lt' e mm ≤ lty_num_receipts lt e mm) →
    (∀ y ζm q tπ d g tid l, (pctx_hfat K true = true → pm_valid (syn_pmeta y)) →
       ltype_obown false false (pctx_hfat K true) (pctx_hinv K false) lt (pctx_mode K 1) (lty_pat lt) (lty_rfn lt y ζm q)
         tπ d g tid l ={⊤}=∗
       ∃ tπ', ⌜hole_keep (lty_rfn lt y ζm q) (lty_rfn lt' y ζm q) tπ tπ'⌝ ∗
         ltype_obown false false (pctx_hfat K true) (pctx_hinv K false) lt' (pctx_mode K 1) (lty_pat lt') (lty_rfn lt' y ζm q)
           tπ' d g tid l) →
    vplace_ghost E L p (OwnPtrLty n (pctx_plug K lt)) +[] (OwnPtrLty n (pctx_plug K lt')) +[] 0
      (λ post '-[x], post -[x]).
  Proof.
    intros Hns Hxs Hto Hsz Hnb Hown tid post mask [[[l bs0] x₀] ζm] [] D v Hp.
    iIntros "_ _ _ _ _ _ L _ T _ Obs".
    iDestruct (vplace_at_own with "T") as (Hwf d g) "(⧖ & ⧗ & -> & %Hvr & Vp & %Hle & Fr & Own)".
    have HwK : PctxSwf K by apply (pctx_swf_of_wf (POwn n K) lt (pctx_hnsl_nslice _ Hns) Hwf).
    rewrite !lty_rfn_plug.
    iDestruct (vroot_bown_gplug_pmeta with "Own") as %Hpm.
    iDestruct (vroot_bown_gplug_open_rfn with "Own") as (tπh bkh) "(H & Rest & _)"; [by destruct Hvr|].
    iDestruct (vroot_bframe_xunseen with "Rest") as %Hbk. have ? := Hbk Hxs. subst bkh.
    iDestruct (vroot_bframe_hfat_pm with "Rest") as %Hpn; [done|].
    have Hpv: pctx_hfat K true = true → pm_valid (syn_pmeta (pctx_get K x₀)).
    { intros Hh. destruct (pctx_fat K true) eqn:Hf.
      - rewrite (pctx_fat_pmeta K true) //. by eapply oroot_ok_pm_valid.
      - move: (Hpn eq_refl Hh). done. }
    iMod (Hown with "H") as (tπh' Hc) "H"; [done|].
    iDestruct (ltype_bown_grfn_pmeta with "H") as %Hpm'.
    iDestruct (vroot_bframe_change K _ _ _ _ _ (lty_rfn lt' (pctx_get K x₀) ζm (pctx_path K [])) _ tπh'
      _ _ _ _ _ _ _ None with "Rest") as "Rest";
      [done|done|by apply hole_keep_cond|by apply hole_keep_ucond|].
    rewrite vroot_xbytes_none (vroot_bframe_xh K _ _ _ _ _ _ (lty_vxexcl lt _)
      (lty_vxexcl lt' (lty_rfn lt' (pctx_get K x₀) ζm (pctx_path K [])))) //.
    iModIntro. iExists (((l, bs0), x₀), ζm), -[]. iFrame "L Obs".
    iApply vplace_at_own.
    iSplit; [iPureIntro; apply (lty_wf_plug_change_owned (POwn n K) lt); [done|];
      by apply Hto, (lty_wf_plug (POwn n K))|].
    iExists d, g.
    iDestruct (cumulative_time_receipt_mono (lty_num_receipts (pctx_plug K lt') 0 0) with "⧗") as "⧗";
      [by apply lty_num_receipts_plug_le|].
    iFrame "⧖ ⧗ Fr Vp".
    iSplit; [done|]. iSplit; [done|]. iSplit; [done|].
    rewrite !lty_rfn_plug.
    iApply (vroot_bown_gplug_close with "H"); [solve_lshape|..]. rewrite Hsz Hpm'. iFrame.
  Qed.

  (** At the whole pointee of a root box (of any type): a conversion at a fat hole that may use
      the alignment of the pointee ([fhole_conv true]; the root facts [oroot_ok] give it). *)
  Lemma vplace_ghost_oroot_fhole {𝔅} E L p n (lt lt': lty 𝔅) :
    lty_wf_to (pctx_pos (POwn n (PHole (𝔅:=𝔅)))) lt lt' → lty_size lt' = lty_size lt →
    (∀ e mm, lty_num_receipts lt' e mm ≤ lty_num_receipts lt e mm) → fhole_conv true lt lt' →
    vplace_ghost E L p (OwnPtrLty n lt) +[] (OwnPtrLty n lt') +[] 0 (λ post '-[x], post -[x]).
  Proof.
    intros Hto Hsz Hnb [_ Hc] tid post mask [[[l bs0] x₀] ζm] [] D v Hp.
    iIntros "_ _ _ _ _ _ L _ T _ Obs".
    iDestruct (vplace_at_own with "T") as (Hwf d g) "(⧖ & ⧗ & -> & %Hvr & Vp & %Hle & Fr & Own)".
    have Hok : fhole_ok true x₀ l.
    { destruct Hvr as [_ Hr0]. split.
      - destruct Hr0 as [Hs|(_ & ? & _)]; [|done]. rewrite syn_pmeta_sized; [done|exact Hs].
      - intros _ Hf. destruct Hr0 as [Hs|(_ & _ & ? & _)]; [|by eapply lm_vmty_aligned]. exfalso. move: Hs. by rewrite Hf. }
    iDestruct "Own" as (tπ Hpin Hmk) "H".
    iDestruct (Hc with "H") as (tπ' [[Hb Hm] Hr]) "H"; [exact Hok|].
    iDestruct (ltype_bown_grfn_pmeta with "H") as %Hpm'.
    iModIntro. iExists (((l, bs0), x₀), ζm), -[]. iFrame "L Obs".
    iApply vplace_at_own.
    iSplit; [iPureIntro; apply (lty_wf_plug_change_owned (POwn n PHole) lt); [done|];
      by apply Hto, (lty_wf_plug (POwn n PHole))|].
    iExists d, g.
    iDestruct (cumulative_time_receipt_mono (lty_num_receipts lt' 0 0) with "⧗") as "⧗"; [apply Hnb|].
    iFrame "⧖ ⧗ Fr Vp". iSplit; [done|]. iSplit; [done|]. iSplit; [done|].
    iExists tπ'. iFrame "H". iPureIntro. split.
    - intros π. have Hl := f_equal length (Hpin π). rewrite /prfn_breg length_bover in Hl.
      rewrite Hb Hpin /prfn_breg -Hl (Hm π) //.
    - intros π. have Hl := f_equal length (Hpin π). rewrite /prfn_breg length_bover in Hl.
      apply bmark_ok_spec. intros j b Hj Hlt.
      destruct (Hr π j b Hj) as [Ho|[HM HB]].
      + exact (proj1 (bmark_ok_spec _ _) (Hmk π) j b Ho Hlt).
      + rewrite Hl in HM. rewrite Hpin /prfn_breg lookup_bover HM in HB.
        by destruct (bs0 !! j); simplify_eq.
  Qed.

  (** The slice pointee of a root box ([Box<[T]>]) is the slice place of its elements, and
      back. *)
  Lemma ghost_unfold_oroot_slice {𝔄} `{!Sized 𝔄} E L p n (ty: type 𝔄) :
    vplace_ghost E L p (OwnPtrLty n (OfTy (slice_ty ty))) +[] (OwnPtrLty n (SliceLty (OfTy ty))) +[] 0
      (λ post '-[x], post -[x]).
  Proof.
    apply vplace_ghost_oroot_fhole; [|done|done|apply fhole_conv_slice_unfold].
    apply lty_wf_to_slice_unfold; try done; first [by left|by right|apply _].
  Qed.

  Lemma ghost_fold_oroot_slice {𝔄} `{!Sized 𝔄} E L p n (ty: type 𝔄) :
    vplace_ghost E L p (OwnPtrLty n (SliceLty (OfTy ty))) +[] (OwnPtrLty n (OfTy (slice_ty ty))) +[] 0
      (λ post '-[x], post -[x]).
  Proof.
    apply vplace_ghost_oroot_fhole; [|done|done|apply fhole_conv_slice_fold].
    apply lty_wf_to_slice_fold; try done; first [by left|by right|apply _].
  Qed.

  Lemma lty_num_receipts_ofty_tstruct_fplace {𝔄l 𝔅} L (tyl: typel 𝔄l) (ty: type 𝔅) :
    lty_num_receipts (tstruct_fplace L tyl ty) = lty_num_receipts (OfTy (tstruct_ty L (tyl h++ +[slice_ty ty]))).
  Proof. fun_ext=> e. fun_ext=> mm. by rewrite lty_num_receipts_tstruct_fplace. Qed.

  (** The conversions between the leaf of a struct with a slice tail and its fields at a fat
      hole ([fhole_conv]). *)
  Lemma prfn_bmask_tstruct_fplace {𝔄l 𝔅} L (tyl: typel 𝔄l) (ty: type 𝔅) x ζm q n π :
    prfn_bmask (lty_rfn (tstruct_fplace L tyl ty) x ζm q) n π = replicate n None.
  Proof.
    rewrite lty_rfn_tstruct_fplace. apply struct_bmask_none.
    generalize (𝔄l ++ [sliceₛ 𝔅]) x. clear. intros 𝔄l x.
    induction 𝔄l as [|𝔅 𝔄l IH]; [done|]. destruct x as [x xs].
    split; [|apply IH]. intros ??. by rewrite prfn_bmask_inl.
  Qed.

  Lemma fhole_conv_tstruct_unfold {𝔄l 𝔅} `{!Sized 𝔅} al L (tyl: typel 𝔄l) (ty: type 𝔅) :
    fhole_conv al (OfTy (tstruct_ty L (tyl h++ +[slice_ty ty]))) (tstruct_fplace L tyl ty).
  Proof.
    split; [intros; apply tstruct_fplace_rsv|].
    iIntros (iv m y ζm q tπ d g tid l [Hpv _]) "H".
    have ?: ArrayLen (length (plast y)).
    { move: Hpv. rewrite syn_pmeta_tstruct_slice. apply array_len_of_range. }
    iDestruct "H" as (bπ Ht x fbs -> _ Hb) "[B Gho]".
    iExists (λ _, bt_leaf fbs). iSplit.
    { iPureIntro. apply hole_keep_bytes; [intros π; by rewrite Ht Hb| |apply hole_rpin_leaf].
      intros n' π. by rewrite prfn_bmask_tstruct_fplace prfn_bmask_inl. }
    iApply tstruct_fat_bown_l. iFrame.
  Qed.

  Lemma fhole_conv_tstruct_fold {𝔄l 𝔅} `{!Sized 𝔅} al L (tyl: typel 𝔄l) (ty: type 𝔅) :
    fhole_conv al (tstruct_fplace L tyl ty) (OfTy (tstruct_ty L (tyl h++ +[slice_ty ty]))).
  Proof.
    split; [intros; apply prfn_rsv_in|].
    iIntros (iv m y ζm q tπ d g tid l [Hpv _]) "H".
    have ?: ArrayLen (length (plast y)).
    { move: Hpv. rewrite syn_pmeta_tstruct_slice. apply array_len_of_range. }
    iDestruct (tstruct_fat_bown_r with "H") as (fbs Hb) "[B Gho]".
    iExists (λ _, bt_leaf fbs). iSplit.
    { iPureIntro. apply hole_keep_bytes; [intros π; by rewrite Hb| |apply hole_rpin_leaf].
      intros n' π. by rewrite prfn_bmask_tstruct_fplace prfn_bmask_inl. }
    iExists (λ _, fbs). iSplit; [done|]. iExists y, fbs. iFrame. iSplit; [done|]. iSplit; [done|].
    by iPureIntro.
  Qed.

  (** The stepwise unfolding of [OfTy S] at a fat position of an owned place. *)
  Lemma tctx_unfold_oplace_tstruct {𝔄l 𝔅 𝔄} `{!TCForall Sized 𝔄l} `{!Sized 𝔅} E L p n H
      (K: pctx (tstructₛ H (𝔄l ++ [sliceₛ 𝔅])) 𝔄) `{!PctxOwnedPath K} (tyl: typel 𝔄l) (ty: type 𝔅) :
    pctx_hfat K true = true →
    tctx_incl E L +[p ◁ₗown{n} pctx_plug K (OfTy (tstruct_ty H (tyl h++ +[slice_ty ty])))]
      +[p ◁ₗown{n} pctx_plug K (tstruct_fplace H tyl ty)] (λ post '-[x], post -[x]).
  Proof.
    intros Hf. apply (tctx_oplace_change_fhole _ _ _ _ K);
      [done|by eapply pctx_hfat_xseen|apply (lty_wf_to_unone n K)=> s Hk Hr Hrt Hw; apply (lty_wfg_tstruct_fplace s H tyl ty); [|done|by left|done];
        destruct (lty_wfg_node _ _ Hw) as [Hp _]; by destruct (wp_part s)|
       done|apply lty_num_receipts_le_of_eq, lty_num_receipts_ofty_tstruct_fplace|].
    iIntros (y ζm q tπ d g tid l Hpv) "H !>". rewrite Hf in Hpv |- *.
    iApply (proj2 (fhole_conv_tstruct_unfold false H tyl ty) with "H"). split; [by apply Hpv|done].
  Qed.

  Lemma ghost_unfold_oplace_tstruct {𝔄l 𝔅 𝔄} `{!TCForall Sized 𝔄l} `{!Sized 𝔅} E L p n H
      (K: pctx (tstructₛ H (𝔄l ++ [sliceₛ 𝔅])) 𝔄) `{!PctxOwnedPath K} (tyl: typel 𝔄l) (ty: type 𝔅) :
    pctx_hfat K true = true →
    vplace_ghost E L p (OwnPtrLty n (pctx_plug K (OfTy (tstruct_ty H (tyl h++ +[slice_ty ty]))))) +[]
      (OwnPtrLty n (pctx_plug K (tstruct_fplace H tyl ty))) +[] 0 (λ post '-[x], post -[x]).
  Proof.
    intros Hf. apply (vplace_ghost_oplace_fhole _ _ _ _ K);
      [done|by eapply pctx_hfat_xseen|apply (lty_wf_to_unone n K)=> s Hk Hr Hrt Hw; apply (lty_wfg_tstruct_fplace s H tyl ty); [|done|by left|done];
        destruct (lty_wfg_node _ _ Hw) as [Hp _]; by destruct (wp_part s)|
       done|apply lty_num_receipts_le_of_eq, lty_num_receipts_ofty_tstruct_fplace|].
    iIntros (y ζm q tπ d g tid l Hpv) "H !>". rewrite Hf in Hpv |- *.
    iApply (proj2 (fhole_conv_tstruct_unfold false H tyl ty) with "H"). split; [by apply Hpv|done].
  Qed.

  Lemma tctx_fold_oplace_tstruct {𝔄l 𝔅 𝔄} `{!Sized 𝔅} E L p n H
      (K: pctx (tstructₛ H (𝔄l ++ [sliceₛ 𝔅])) 𝔄) `{!PctxOwnedPath K} (tyl: typel 𝔄l) (ty: type 𝔅) :
    pctx_hfat K true = true →
    tctx_incl E L +[p ◁ₗown{n} pctx_plug K (tstruct_fplace H tyl ty)]
      +[p ◁ₗown{n} pctx_plug K (OfTy (tstruct_ty H (tyl h++ +[slice_ty ty])))] (λ post '-[x], post -[x]).
  Proof.
    intros Hf. apply (tctx_oplace_change_fhole _ _ _ _ K);
      [done|by eapply pctx_hfat_xseen|apply lty_wf_to_all=> s; apply lty_wfg_fold_ofty; [cbn; tauto|done]|
       done|by apply lty_num_receipts_le_of_eq; rewrite lty_num_receipts_ofty_tstruct_fplace|].
    iIntros (y ζm q tπ d g tid l Hpv) "H !>". rewrite Hf in Hpv |- *.
    iApply (proj2 (fhole_conv_tstruct_fold false H tyl ty) with "H"). split; [by apply Hpv|done].
  Qed.

  Lemma ghost_fold_oplace_tstruct {𝔄l 𝔅 𝔄} `{!Sized 𝔅} E L p n H
      (K: pctx (tstructₛ H (𝔄l ++ [sliceₛ 𝔅])) 𝔄) `{!PctxOwnedPath K} (tyl: typel 𝔄l) (ty: type 𝔅) :
    pctx_hfat K true = true →
    vplace_ghost E L p (OwnPtrLty n (pctx_plug K (tstruct_fplace H tyl ty))) +[]
      (OwnPtrLty n (pctx_plug K (OfTy (tstruct_ty H (tyl h++ +[slice_ty ty]))))) +[] 0 (λ post '-[x], post -[x]).
  Proof.
    intros Hf. apply (vplace_ghost_oplace_fhole _ _ _ _ K);
      [done|by eapply pctx_hfat_xseen|apply lty_wf_to_all=> s; apply lty_wfg_fold_ofty; [cbn; tauto|done]|
       done|by apply lty_num_receipts_le_of_eq; rewrite lty_num_receipts_ofty_tstruct_fplace|].
    iIntros (y ζm q tπ d g tid l Hpv) "H !>". rewrite Hf in Hpv |- *.
    iApply (proj2 (fhole_conv_tstruct_fold false H tyl ty) with "H"). split; [by apply Hpv|done].
  Qed.

  (** *** The tail leaf and the slice place of the tail *)

  Lemma ltys_lpmok_app_last {𝔄l 𝔅} (lts: hlist lty 𝔄l) (lt: lty 𝔅) :
    ltys_lpmok (lts h++ +[lt]) = lty_pmok lt.
  Proof. induction lts as [|?? lt' lts IH]; [done|]. destruct lts; [done|exact IH]. Qed.

  (** The refinement of a struct with a new tail [X'] (whose refinements depend on nothing)
      depends on what that with the tail [X] depends on, and has the same semantic metadata if
      the tails do. *)
  Lemma tstruct_tail_rsv {𝔄lb 𝔅} L (lb: hlist lty 𝔄lb) (X X': lty (sliceₛ 𝔅)) :
    (∀ ys ζm q ζl, prfn_rsv (lty_rfn X' ys ζm q) ζl) →
    ∀ y ζm q ζl, prfn_rsv (lty_rfn (GStructLty L true (lb h++ +[X])) y ζm q) ζl →
      prfn_rsv (lty_rfn (GStructLty L true (lb h++ +[X'])) y ζm q) ζl.
  Proof.
    intros Hrsv y ζm q ζl. rewrite !lty_rfn_struct !prfn_rsv_struct !fields_rfn_app !pforall_app.
    intros [? _]. split; [done|]. split; [apply Hrsv|done].
  Qed.

  Lemma tstruct_tail_sem {𝔄lb 𝔅} L (lb: hlist lty 𝔄lb) (X X': lty (sliceₛ 𝔅)) :
    (∀ ys ζm q π, sem_pmeta (prfn_den (lty_rfn X' ys ζm q) π) =
      sem_pmeta (prfn_den (lty_rfn X ys ζm q) π)) →
    ∀ y ζm q π, sem_pmeta (prfn_den (lty_rfn (GStructLty L true (lb h++ +[X'])) y ζm q) π) =
      sem_pmeta (prfn_den (lty_rfn (GStructLty L true (lb h++ +[X])) y ζm q) π).
  Proof.
    intros Hsem y ζm q π.
    have Eplug := λ X0, lty_rfn_plug (GPField L true lb PHole +[]) X0 y ζm q.
    cbn [pctx_plug] in Eplug. rewrite !Eplug. by apply pctx_rfn_sem.
  Qed.

  Lemma tstruct_tail_slice_sem {𝔅} `{!Sized 𝔅} (ty: type 𝔅) ys ζm q π :
    sem_pmeta (prfn_den (lty_rfn (SliceLty (OfTy ty)) ys ζm q) π) =
      sem_pmeta (prfn_den (lty_rfn (OfTy (slice_ty ty)) ys ζm q) π).
  Proof.
    rewrite (lty_rfn_sem_sshape (SliceLty (OfTy ty))) //. cbn [lty_rfn].
    by rewrite prfn_den_in sem_pmeta_vπ.
  Qed.

  (** The same at byte trees: the tree of the tail leaf and that of the slice place of the tail
      have the same bytes. *)
  Lemma tstruct_tail_slice_bown {iv: bool} {𝔄lb 𝔅} `{!Sized 𝔅} m L (lb: hlist lty 𝔄lb) (ty: type 𝔅)
      (x: ~~(tstructₛ L (𝔄lb ++ [sliceₛ 𝔅]))) ζm q tπ d g tid l :
    ArrayLen (length (plast x)) →
    ltype_obown false false true iv (GStructLty L true (lb h++ +[OfTy (slice_ty ty)])) m
      (lty_pat (GStructLty L true (lb h++ +[OfTy (slice_ty ty)])))
      (lty_rfn (GStructLty L true (lb h++ +[OfTy (slice_ty ty)])) x ζm q) tπ d g tid l ⊢
    ∃ tπ', ⌜∀ π, bt_bytes (tπ' π) = bt_bytes (tπ π)⌝ ∗ ⌜∀ π, bt_marks (tπ' π) = bt_marks (tπ π)⌝ ∗
      ltype_obown false false true iv (GStructLty L true (lb h++ +[SliceLty (OfTy ty)])) m
        (lty_pat (GStructLty L true (lb h++ +[SliceLty (OfTy ty)])))
        (lty_rfn (GStructLty L true (lb h++ +[SliceLty (OfTy ty)])) x ζm q) tπ' d g tid l.
  Proof.
    intros ?.
    have Hpm1 := lty_rfn_pmeta (GStructLty L true (lb h++ +[OfTy (slice_ty ty)])) x ζm q
      ltac:(by rewrite lty_pmok_struct ltys_lpmok_app_last).
    have Hpm2 := lty_rfn_pmeta (GStructLty L true (lb h++ +[SliceLty (OfTy ty)])) x ζm q
      ltac:(by rewrite lty_pmok_struct ltys_lpmok_app_last).
    cbn [ltype_obownb lty_pat pat_struct].
    rewrite {1}lty_rfn_struct /struct_bnodeb -(lty_rfn_struct _ _) Hpm1.
    rewrite Hpm2 lty_rfn_struct. cbv beta iota.
    rewrite !fields_rfn_app !hmap_lastb_app_last !hcmap_app.
    change (struct_goffsets L true ?A ?pm) with (tstruct_goffsets L A pm). rewrite tstruct_goffsets_snoc ?tail_align_slice.
    iIntros "(%tπs & %bs & %Htπ & F & Pad)".
    iEval (rewrite fields_bnode_app_gen) in "F".
    rewrite !take_app_length' ?length_tstruct_offsets ?length_hcmap //.
    rewrite !drop_app_length' ?length_tstruct_offsets ?length_hcmap //.
    iDestruct "F" as "[Fh Ft]".
    destruct (drop (length 𝔄lb) tπs) as [|tπt rest] eqn:Hdr; [by iDestruct "Ft" as "[]"|].
    iDestruct "Ft" as "[T %Hrest]".
    have Hlen : length 𝔄lb < length tπs.
    { apply (f_equal length) in Hdr. rewrite length_drop /= in Hdr. lia. }
    iEval (cbn) in "T". iDestruct "T" as (bπ Ht xt fbs -> _ Hb) "[B Gt]".
    iExists (struct_tree (sl_offsets (tstruct_lay L 𝔄lb) ++
      [hl_tail_offset (tstruct_lay L 𝔄lb) (syn_align (sliceₛ 𝔅))]) (take (length 𝔄lb) tπs ++ [λ _, bt_leaf fbs]) bs).
    iSplit.
    { iPureIntro. intros π. rewrite Htπ -{2}(take_drop (length 𝔄lb) tπs) Hdr Hrest /struct_tree /bt_fill /=
        !fmap_app /= Ht Hb. done. }
    iSplit.
    { iPureIntro. intros π. rewrite Htπ -{2}(take_drop (length 𝔄lb) tπs) Hdr Hrest /struct_tree !bt_marks_fill
        !fmap_app /= Ht Hb. done. }
    iExists (take (length 𝔄lb) tπs ++ [λ _, bt_leaf fbs]), bs. iSplit; [done|]. iFrame "Pad".
    iApply fields_bnode_app_gen.
    rewrite !take_app_length' ?length_tstruct_offsets ?length_hcmap ?length_take_le //; [|lia].
    rewrite !drop_app_length' ?length_tstruct_offsets ?length_hcmap ?length_take_le //; [|lia].
    iFrame "Fh". iSplitL; [|done]. cbn [andb].
    rewrite (ltype_bown_nonleaf false (SliceLty (OfTy ty))) //.
    have ? : ArrayLen (length (phd (psepr x))) by exact H.
    by iApply (slice_ofty_bown_gen with "[$Gt $B]").
  Qed.


  Lemma tstruct_slice_tail_bown {iv: bool} {𝔄lb 𝔅} `{!Sized 𝔅} m L (lb: hlist lty 𝔄lb) (ty: type 𝔅)
      (x: ~~(tstructₛ L (𝔄lb ++ [sliceₛ 𝔅]))) ζm q tπ d g tid l :
    ArrayLen (length (plast x)) →
    ltype_obown false false true iv (GStructLty L true (lb h++ +[SliceLty (OfTy ty)])) m
      (lty_pat (GStructLty L true (lb h++ +[SliceLty (OfTy ty)])))
      (lty_rfn (GStructLty L true (lb h++ +[SliceLty (OfTy ty)])) x ζm q) tπ d g tid l ⊢
    ∃ tπ', ⌜∀ π, bt_bytes (tπ' π) = bt_bytes (tπ π)⌝ ∗ ⌜∀ π, bt_marks (tπ' π) = bt_marks (tπ π)⌝ ∗
      ltype_obown false false true iv (GStructLty L true (lb h++ +[OfTy (slice_ty ty)])) m
        (lty_pat (GStructLty L true (lb h++ +[OfTy (slice_ty ty)])))
        (lty_rfn (GStructLty L true (lb h++ +[OfTy (slice_ty ty)])) x ζm q) tπ' d g tid l.
  Proof.
    intros ?.
    have Hpm1 := lty_rfn_pmeta (GStructLty L true (lb h++ +[OfTy (slice_ty ty)])) x ζm q
      ltac:(by rewrite lty_pmok_struct ltys_lpmok_app_last).
    have Hpm2 := lty_rfn_pmeta (GStructLty L true (lb h++ +[SliceLty (OfTy ty)])) x ζm q
      ltac:(by rewrite lty_pmok_struct ltys_lpmok_app_last).
    cbn [ltype_obownb lty_pat pat_struct].
    rewrite {1}lty_rfn_struct /struct_bnodeb -(lty_rfn_struct _ _) Hpm2.
    rewrite Hpm1 lty_rfn_struct. cbv beta iota.
    rewrite !fields_rfn_app !hmap_lastb_app_last !hcmap_app.
    change (struct_goffsets L true ?A ?pm) with (tstruct_goffsets L A pm). rewrite tstruct_goffsets_snoc ?tail_align_slice.
    iIntros "(%tπs & %bs & %Htπ & F & Pad)".
    iEval (rewrite fields_bnode_app_gen) in "F".
    rewrite !take_app_length' ?length_tstruct_offsets ?length_hcmap //.
    rewrite !drop_app_length' ?length_tstruct_offsets ?length_hcmap //.
    iDestruct "F" as "[Fh Ft]".
    destruct (drop (length 𝔄lb) tπs) as [|tπt rest] eqn:Hdr; [by iDestruct "Ft" as "[]"|].
    iDestruct "Ft" as "[T %Hrest]".
    have Hlen : length 𝔄lb < length tπs.
    { apply (f_equal length) in Hdr. rewrite length_drop /= in Hdr. lia. }
    iEval (cbn [struct_vpad_atb]; rewrite (struct_vpad_at_tstruct_slice L x (syn_pmeta x))) in "Pad".
    iDestruct (struct_vpad_at_ok with "Pad") as %[_ Hal].
    iEval (rewrite -(struct_vpad_at_tstruct_slice L x (syn_pmeta x))) in "Pad".
    have Hal' := tstruct_tail_aligned L 𝔄lb 𝔅 (length (plast x)) l Hal.
    iEval (cbn [andb]; rewrite (ltype_bown_nonleaf false (SliceLty (OfTy ty))) //) in "T".
    have ? : ArrayLen (length (phd (psepr x))) by exact H.
    iDestruct (slice_bown_nomarks with "T") as %Hnm.
    iDestruct (slice_bown_ofty_gen m ty (phd (psepr x)) ζm (fcode (0 + length 𝔄lb) ++ q) with "T")
      as (fbs Hb) "[Gt B]".
    { rewrite /tstruct_toffset in Hal'. by rewrite syn_align_slice. }
    iExists (struct_tree (sl_offsets (tstruct_lay L 𝔄lb) ++
      [hl_tail_offset (tstruct_lay L 𝔄lb) (syn_align (sliceₛ 𝔅))]) (take (length 𝔄lb) tπs ++ [λ _, bt_leaf fbs]) bs).
    iSplit.
    { iPureIntro. intros π. rewrite Htπ -{2}(take_drop (length 𝔄lb) tπs) Hdr Hrest /struct_tree /bt_fill /=
        !fmap_app /= Hb. done. }
    iSplit.
    { iPureIntro. intros π. rewrite Htπ -{2}(take_drop (length 𝔄lb) tπs) Hdr Hrest /struct_tree !bt_marks_fill
        !fmap_app /= bt_marks_leaf Hnm Hb. done. }
    iExists (take (length 𝔄lb) tπs ++ [λ _, bt_leaf fbs]), bs. iSplit; [done|]. iFrame "Pad".
    iApply fields_bnode_app_gen.
    rewrite !take_app_length' ?length_tstruct_offsets ?length_hcmap ?length_take_le //; [|lia].
    rewrite !drop_app_length' ?length_tstruct_offsets ?length_hcmap ?length_take_le //; [|lia].
    iFrame "Fh". iSplitL; [|done]. cbn.
    iExists (λ _, fbs). iSplit; [done|]. iExists (phd (psepr x)), fbs. iFrame. iSplit; [done|].
    iSplit; [done|]. by iPureIntro.
  Qed.
  Lemma tstruct_tail_bmask {𝔄lb 𝔅} L (lb: hlist lty 𝔄lb) (X X': lty (sliceₛ 𝔅)) :
    (∀ ys ζm q, prfn_wit (lty_rfn X' ys ζm q) = prfn_wit (lty_rfn X ys ζm q)) →
    (∀ ys ζm q n π, prfn_bmask (lty_rfn X' ys ζm q) n π = prfn_bmask (lty_rfn X ys ζm q) n π) →
    ∀ y ζm q n π, prfn_bmask (lty_rfn (GStructLty L true (lb h++ +[X'])) y ζm q) n π =
      prfn_bmask (lty_rfn (GStructLty L true (lb h++ +[X])) y ζm q) n π.
  Proof.
    intros Hw Hm y ζm q n π. rewrite !lty_rfn_struct !fields_rfn_app. cbn [prfn_bmask].
    rewrite !pmap_app.
    do 2 rewrite (struct_goffsets_slice L true 𝔄lb 𝔅 (prfn_pmeta _) PMThin).
    do 4 f_equal. cbn [pmap fields_rfn phd]. f_equal. by rewrite /fslot Hw Hm.
  Qed.

  (** The conversions between the slice tail leaf of a struct and the slice place of the tail at
      a fat hole. *)
  Lemma fhole_conv_tail_to_slice {𝔄lb 𝔅} `{!Sized 𝔅} al L (lb: hlist lty 𝔄lb) (ty: type 𝔅) :
    fhole_conv al (GStructLty L true (lb h++ +[OfTy (slice_ty ty)]))
      (GStructLty L true (lb h++ +[SliceLty (OfTy ty)])).
  Proof.
    split; [apply tstruct_tail_rsv; intros; rewrite ?lty_rfn_slice_ofty; apply Forall_fmap, Forall_forall=> ?? /=; apply prfn_rsv_in|].
    iIntros (iv m y ζm q tπ d g tid l [Hpv _]) "H".
    have ?: ArrayLen (length (plast y)).
    { move: Hpv. rewrite syn_pmeta_tstruct_slice. apply array_len_of_range. }
    iDestruct (tstruct_tail_slice_bown with "H") as (tπ' Hb Hm) "H". iExists tπ'. iFrame "H".
    iPureIntro. apply hole_keep_bytes; [done| |by apply hole_rpin_same_marks]. intros n π. apply tstruct_tail_bmask.
    - intros. rewrite lty_rfn_slice_wit. by cbn.
    - intros. rewrite prfn_bmask_slice_in. by cbn.
  Qed.

  Lemma fhole_conv_slice_to_tail {𝔄lb 𝔅} `{!Sized 𝔅} al L (lb: hlist lty 𝔄lb) (ty: type 𝔅) :
    fhole_conv al (GStructLty L true (lb h++ +[SliceLty (OfTy ty)]))
      (GStructLty L true (lb h++ +[OfTy (slice_ty ty)])).
  Proof.
    split; [apply tstruct_tail_rsv; intros; apply prfn_rsv_in|].
    iIntros (iv m y ζm q tπ d g tid l [Hpv _]) "H".
    have ?: ArrayLen (length (plast y)).
    { move: Hpv. rewrite syn_pmeta_tstruct_slice. apply array_len_of_range. }
    iDestruct (tstruct_slice_tail_bown with "H") as (tπ' Hb Hm) "H". iExists tπ'. iFrame "H".
    iPureIntro. apply hole_keep_bytes; [done| |by apply hole_rpin_same_marks]. intros n π. apply tstruct_tail_bmask.
    - intros. rewrite lty_rfn_slice_wit. by cbn.
    - intros. rewrite prfn_bmask_slice_in. by cbn.
  Qed.

  (** In place, at a fat position of an owned place (the siblings of the tail may be blocked):
      the tail leaf is the slice place of its elements, and back. *)
  Lemma tctx_oplace_tstruct_tail_to_slice {𝔄lb 𝔅 𝔄} `{!Sized 𝔅} E L p n H
      (K: pctx (tstructₛ H (𝔄lb ++ [sliceₛ 𝔅])) 𝔄) `{!PctxOwnedPath K} (lb: hlist lty 𝔄lb) (ty: type 𝔅) :
    pctx_hfat K true = true →
    tctx_incl E L +[p ◁ₗown{n} pctx_plug K (GStructLty H true (lb h++ +[OfTy (slice_ty ty)]))]
      +[p ◁ₗown{n} pctx_plug K (GStructLty H true (lb h++ +[SliceLty (OfTy ty)]))] (λ post '-[x], post -[x]).
  Proof.
    intros Hf. apply (tctx_oplace_change_fhole _ _ _ _ K);
      [done|by eapply pctx_hfat_xseen|apply (lty_wf_to_unone n K)=> s Hk Hr _; apply lty_wfg_tail_change; [done|]; rewrite /= Hk;
        split_and!; [done|done|done|exact sized|slice_ofty_wf..]|
       done|apply lty_num_receipts_le_of_eq; fun_ext=> e; fun_ext=> mm; by rewrite /= !hsum_app|].
    iIntros (y ζm q tπ d g tid l Hpv) "H !>". rewrite Hf in Hpv |- *.
    iApply (proj2 (fhole_conv_tail_to_slice false H lb ty) with "H"). split; [by apply Hpv|done].
  Qed.

  Lemma ghost_oplace_tstruct_tail_to_slice {𝔄lb 𝔅 𝔄} `{!Sized 𝔅} E L p n H
      (K: pctx (tstructₛ H (𝔄lb ++ [sliceₛ 𝔅])) 𝔄) `{!PctxOwnedPath K} (lb: hlist lty 𝔄lb) (ty: type 𝔅) :
    pctx_hfat K true = true →
    vplace_ghost E L p (OwnPtrLty n (pctx_plug K (GStructLty H true (lb h++ +[OfTy (slice_ty ty)])))) +[]
      (OwnPtrLty n (pctx_plug K (GStructLty H true (lb h++ +[SliceLty (OfTy ty)])))) +[] 0 (λ post '-[x], post -[x]).
  Proof.
    intros Hf. apply (vplace_ghost_oplace_fhole _ _ _ _ K);
      [done|by eapply pctx_hfat_xseen|apply (lty_wf_to_unone n K)=> s Hk Hr _; apply lty_wfg_tail_change; [done|]; rewrite /= Hk;
        split_and!; [done|done|done|exact sized|slice_ofty_wf..]|
       done|apply lty_num_receipts_le_of_eq; fun_ext=> e; fun_ext=> mm; by rewrite /= !hsum_app|].
    iIntros (y ζm q tπ d g tid l Hpv) "H !>". rewrite Hf in Hpv |- *.
    iApply (proj2 (fhole_conv_tail_to_slice false H lb ty) with "H"). split; [by apply Hpv|done].
  Qed.

  Lemma tctx_oplace_tstruct_slice_to_tail {𝔄lb 𝔅 𝔄} `{!Sized 𝔅} E L p n H
      (K: pctx (tstructₛ H (𝔄lb ++ [sliceₛ 𝔅])) 𝔄) `{!PctxOwnedPath K} (lb: hlist lty 𝔄lb) (ty: type 𝔅) :
    pctx_hfat K true = true →
    tctx_incl E L +[p ◁ₗown{n} pctx_plug K (GStructLty H true (lb h++ +[SliceLty (OfTy ty)]))]
      +[p ◁ₗown{n} pctx_plug K (GStructLty H true (lb h++ +[OfTy (slice_ty ty)]))] (λ post '-[x], post -[x]).
  Proof.
    intros Hf. apply (tctx_oplace_change_fhole _ _ _ _ K);
      [done|by eapply pctx_hfat_xseen|apply (lty_wf_to_unone n K)=> s Hk Hr _; apply lty_wfg_tail_change; [done|]; rewrite /= Hk;
        split_and!; [done|done|done|done]|
       done|apply lty_num_receipts_le_of_eq; fun_ext=> e; fun_ext=> mm; by rewrite /= !hsum_app|].
    iIntros (y ζm q tπ d g tid l Hpv) "H !>". rewrite Hf in Hpv |- *.
    iApply (proj2 (fhole_conv_slice_to_tail false H lb ty) with "H"). split; [by apply Hpv|done].
  Qed.

  Lemma ghost_oplace_tstruct_slice_to_tail {𝔄lb 𝔅 𝔄} `{!Sized 𝔅} E L p n H
      (K: pctx (tstructₛ H (𝔄lb ++ [sliceₛ 𝔅])) 𝔄) `{!PctxOwnedPath K} (lb: hlist lty 𝔄lb) (ty: type 𝔅) :
    pctx_hfat K true = true →
    vplace_ghost E L p (OwnPtrLty n (pctx_plug K (GStructLty H true (lb h++ +[SliceLty (OfTy ty)])))) +[]
      (OwnPtrLty n (pctx_plug K (GStructLty H true (lb h++ +[OfTy (slice_ty ty)])))) +[] 0 (λ post '-[x], post -[x]).
  Proof.
    intros Hf. apply (vplace_ghost_oplace_fhole _ _ _ _ K);
      [done|by eapply pctx_hfat_xseen|apply (lty_wf_to_unone n K)=> s Hk Hr _; apply lty_wfg_tail_change; [done|]; rewrite /= Hk;
        split_and!; [done|done|done|done]|
       done|apply lty_num_receipts_le_of_eq; fun_ext=> e; fun_ext=> mm; by rewrite /= !hsum_app|].
    iIntros (y ζm q tπ d g tid l Hpv) "H !>". rewrite Hf in Hpv |- *.
    iApply (proj2 (fhole_conv_slice_to_tail false H lb ty) with "H"). split; [by apply Hpv|done].
  Qed.

  (** *** Below a unique borrow: conversions of the whole referent

      A conversion at a fat hole of the whole referent of the innermost unique borrow
      ([pctx_uend K = Some κ], in [Uniq] mode), for values of the hole that satisfy a
      precondition [P] ([fhole_vconv]): the node of the compound body is switched
      ([cpd_rebody]), the body (at a fat position, with the facts [cpd_meta]) is converted as for
      owned places, and the new body is folded back for the lender ([cpd_contents_eager_fat],
      [lty_uok]). The new hole blocks only lifetimes that the old one blocks. *)
  Definition fhole_vconv {𝔅} (al: bool) (P: ~~𝔅 → Prop) (lt lt': lty 𝔅) : Prop :=
    ∀ iv m y ζm q tπ d g tid l, P y → fhole_ok al y l →
      ltype_obown false false true iv lt m (lty_pat lt) (lty_rfn lt y ζm q) tπ d g tid l ⊢
      ⌜∀ ζl, prfn_rsv (lty_rfn lt y ζm q) ζl → prfn_rsv (lty_rfn lt' y ζm q) ζl⌝ ∗
      ∃ tπ', ⌜hole_keep (lty_rfn lt y ζm q) (lty_rfn lt' y ζm q) tπ tπ'⌝ ∗
        ltype_obown false false true iv lt' m (lty_pat lt') (lty_rfn lt' y ζm q) tπ' d g tid l.

  Lemma fhole_conv_vconv {𝔅} al (lt lt': lty 𝔅) : fhole_conv al lt lt' → fhole_vconv al (λ _, True) lt lt'.
  Proof.
    intros [Hrs Hc] iv m y ζm q tπ d g tid l _ Hok. iIntros "H".
    iSplit; [iPureIntro; apply Hrs|]. by iApply Hc.
  Qed.

  (** In [Uniq] mode a conversion at byte trees ([vplace_conv]) is one in [Uniq] mode
      ([vplace_uconv]); the converse of [vplace_conv_of_uniq]. *)
  Lemma vplace_uconv_of_conv {𝔅 𝔄} (K: pctx 𝔅 𝔄) κx lt lt' f :
    is_Some (pctx_uend K) → vplace_conv K κx lt lt' f → vplace_uconv K κx lt lt' f.
  Proof.
    intros [κ Hu] [_ Hc]. iIntros (x ζm dh gh D tid lh G E ?????) "LFT PROPH UNIQ TIME Gk G ⧖ £ ⧗ H".
    have Hk := pctx_kind_uniq K κ 0 x Hu.
    iMod (Hc x ζm dh gh D tid lh (λ _, bt_leaf []) [] G E with "LFT PROPH UNIQ TIME [] Gk G ⧖ £ ⧗ [H]")
      as (y' ζl' q tπh' Hf) "(Hsm & %Hrsv & _ & toks & VS)"; [done..|by iApply bk_wf_nil| |].
    { rewrite Hk. iExact "H". }
    iModIntro. iExists y', ζl', q. iSplit; [done|]. iFrame "Hsm toks". iSplit; [done|].
    iIntros "toks". iMod ("VS" with "toks") as "[H $]". rewrite Hk. iExact "H".
  Qed.

  Lemma vplace_conv_uniq_fhole_bmix {𝔅 𝔄} (K: pctx 𝔅 𝔄) κx al (lt lt': lty 𝔅) P :
    is_Some (pctx_uend K) → lty_is_cpd lt → lty_is_cpd lt' → lty_uok URoot lt' →
    lty_fold lt' = lty_fold lt → lty_pmok lt → lty_pmok lt' →
    (∀ y ζm q π, sem_pmeta (prfn_den (lty_rfn lt' y ζm q) π) =
      sem_pmeta (prfn_den (lty_rfn lt y ζm q) π)) →
    fhole_vconv al P lt lt' →
    vplace_conv_bmix K κx lt lt' P (=).
  Proof.
    intros [κ Hu] Hcp Hcp' Hr' Hf' HX HX' Hsem Hc.
    split; [intros Hx; by rewrite (proj2 (pctx_uend_xseen K κ Hu)) in Hx|].
    have Hpm : ∀ y ζm q, prfn_pmeta (lty_rfn lt y ζm q) = syn_pmeta y.
    { intros. by apply lty_rfn_pmeta. }
    have Hpm' : ∀ y ζm q, prfn_pmeta (lty_rfn lt' y ζm q) = syn_pmeta y.
    { intros. by apply lty_rfn_pmeta. }
    iIntros (x ζm dh gh D tid lh tπh bkh G E HP ? HE ?? _ Hvl) "#Mix #LFT #PROPH #UNIQ _ _ #Gk G _ £ _ Hl".
    iDestruct (lc_weaken 1 with "£") as "£"; [lia|].
    have ?: ↑NllftG ⊆ E. { trans lazyE; [apply lazyE_NllftG|set_solver]. }
    have ?: ↑Nllft ∪ ↑prophN ⊆ E. { trans lazyE; [rewrite /lazyE; solve_ndisj|set_solver]. }
    rewrite (pctx_kind_uniq K κ) // (pctx_uend_hinv K κ false Hu). cbn [hole_bown hole_ok].
    rewrite !ltype_own_gcp_uniq.
    set y := pctx_get K x.
    rewrite (ltype_own_uniq_cpd lt) //. iDestruct "Hl" as "[[_ C] U]".
    iMod (fractional.frac_split_guard_in_half NllftG G G with "G []")
      as (γh) "[H1 [H2 [#Gh #Back]]]"; [done|iApply guards_refl|].
    iAssert (fractional.half γh &&{↑NllftG}&&> @[κ])%I as "#Hκ".
    { iApply (guards_transitive with "Gh"). iApply (guards_transitive with "Gk").
      iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|].
      by iApply pctx_ulft_uend. }
    iAssert (fractional.half γh &&{↑NllftG}&&> @[ty_lft (lty_fold lt)])%I as "#Hty".
    { iApply (guards_transitive with "Gh"). iApply (guards_transitive with "Gk").
      by iApply pctx_ulft_uend_fold_l. }
    iMod (cpd_rebody κ _ (lty_fold lt) (lty_pat lt) _ (ltype_obown true false true false lt' 0)
      with "LFT PROPH UNIQ Hκ H1 C") as (κp x₀p bπ) "(%Hcm & #Mo & #Inclp & #Ok & Upd & Close)";
      [done|].
    iMod (lc_fupd_elim_later with "£ Upd") as "Upd".
    iMod (guarded_upd_run with "Hty H2 Upd") as "(H2 & #⧖' & %tπ0 & _ & N)"; [set_solver|].
    have Hok : fhole_ok al y lh.
    { destruct Hcm as (Hm & Hv & Hal). rewrite Hpm in Hm. split; [by rewrite Hm|].
      intros _ _. by rewrite -(ty_align_eq (lty_fold lt)). }
    (* The contents with the outer tokens of their opened nodes, at [o = false]. *)
    rewrite utok_false. iCombine "N U" as "N". iEval (rewrite -ltype_obown_split) in "N".
    iDestruct (Hc false 0 with "N") as (Hrs bπ' _) "N"; [done|done|].
    (* The new contents, at a new byte state, related to the new refinement. *)
    iDestruct (ltype_obown_split with "N") as "[N U]".
    iAssert ⟨π, sem_pmeta (prfn_den (lty_rfn lt' y ζm (pctx_vpath K)) π) =
      sem_pmeta (prfn_den (lty_rfn lt y ζm (pctx_vpath K)) π)⟩%I as "#Hsm".
    { iApply proph_obs_true=> π. apply Hsem. }
    iDestruct (prfn_mobs_change with "Hsm Mo") as "#Mo'"; [by rewrite Hpm Hpm'|].
    iMod (ltype_bown_obs_keep lt' URoot true with "Mo' N") as "(#Ob & %Hbd & N)";
      [done|by apply lty_uok_bok|apply lty_rok_rfn|].
    iAssert (▷ pat_ok κp (lty_pat lt'))%I as "#Ok'".
    { iNext. rewrite /uniq_pat_lft. iApply (pat_ok_bmix κ with "Inclp Ok Mix").
      by apply pctx_uend_ulfts. }
    iMod ("Close" $! (lty_pat lt') (lty_rfn lt' y ζm (pctx_vpath K)) bπ' dh gh
      with "[%] [%] [] Ob [//] Ok' [N]") as "[C' H1]".
    { apply Hrs. }
    { by rewrite Hpm Hpm'. }
    { iApply "Hsm". }
    { iNext. rewrite -Hf'. iApply (cpd_contents_eager_fat with "LFT PROPH UNIQ Ok' ⧖' Ob N"); [done|].
      right. split; [done|]. rewrite Hf'. eapply cpd_meta_change; [|done]. by rewrite Hpm Hpm'. }
    iMod (fupd_mask_mono with "(Back H1 H2)") as "G"; [done|].
    iModIntro. iExists y, [], 1%Qp, tπh. iSplit; [done|]. iSplitR; [done|]. iSplit.
    { iPureIntro. intros ζl. rewrite app_nil_r. apply Hrs. }
    iSplit; [done|]. iSplitR; [done|]. iIntros "_ !>". iFrame "G".
    rewrite (ltype_own_uniq_cpd lt') // Hf' utok_false. iFrame "C' U".
    iPureIntro. by apply lty_feq_ufeq, (lty_uok_feq _ URoot).
  Qed.

  Lemma vplace_conv_uniq_fhole_pre {𝔅 𝔄} (K: pctx 𝔅 𝔄) κx al (lt lt': lty 𝔅) P :
    is_Some (pctx_uend K) → lty_is_cpd lt → lty_is_cpd lt' → lty_uok URoot lt' →
    lty_fold lt' = lty_fold lt → lty_pmok lt → lty_pmok lt' →
    pat_blk_lfts (lty_pat lt') ⊆ pat_blk_lfts (lty_pat lt) →
    (∀ y ζm q π, sem_pmeta (prfn_den (lty_rfn lt' y ζm q) π) =
      sem_pmeta (prfn_den (lty_rfn lt y ζm q) π)) →
    fhole_vconv al P lt lt' →
    vplace_conv_pre K κx lt lt' P (=).
  Proof.
    intros Hu Hcp Hcp' Hr' Hf' HX HX' Hp' Hsem Hc.
    apply vplace_conv_pre_of_bmix; [done|]. by apply (vplace_conv_uniq_fhole_bmix K κx al).
  Qed.

  Lemma vplace_conv_uniq_fhole {𝔅 𝔄} (K: pctx 𝔅 𝔄) κx al (lt lt': lty 𝔅) :
    is_Some (pctx_uend K) → lty_is_cpd lt → lty_is_cpd lt' → lty_uok URoot lt' →
    lty_fold lt' = lty_fold lt → lty_pmok lt → lty_pmok lt' →
    pat_blk_lfts (lty_pat lt') = [] →
    (∀ y ζm q π, sem_pmeta (prfn_den (lty_rfn lt' y ζm q) π) =
      sem_pmeta (prfn_den (lty_rfn lt y ζm q) π)) →
    fhole_conv al lt lt' →
    vplace_uconv K κx lt lt' (=).
  Proof.
    intros Hu Hcp Hcp' Hr' Hf' HX HX' Hp' Hsem Hc. apply vplace_uconv_of_conv; [done|].
    apply (vplace_conv_uniq_fhole_pre K κx al); [done..|rewrite Hp'; apply list_subseteq_nil|done|by apply fhole_conv_vconv].
  Qed.

  Lemma vplace_conv_tstruct_tail_to_slice {𝔄lb 𝔅 𝔄} `{!Sized 𝔅} H
      (K: pctx (tstructₛ H (𝔄lb ++ [sliceₛ 𝔅])) 𝔄) κx (lb: hlist lty 𝔄lb) (ty: type 𝔅) :
    is_Some (pctx_uend K) → lty_uok URoot (GStructLty H true (lb h++ +[SliceLty (OfTy ty)])) →
    pat_blk_lfts (lty_pat (GStructLty H true (lb h++ +[SliceLty (OfTy ty)]))) = [] →
    vplace_uconv K κx (GStructLty H true (lb h++ +[OfTy (slice_ty ty)]))
      (GStructLty H true (lb h++ +[SliceLty (OfTy ty)])) (=).
  Proof.
    intros Hu Hb Hp. apply (vplace_conv_uniq_fhole K _ true);
      [done|done|done|done|by rewrite /= !hmap_app| | |done| |apply fhole_conv_tail_to_slice];
      [by rewrite lty_pmok_struct ltys_lpmok_app_last..|].
    apply tstruct_tail_sem=> *. apply tstruct_tail_slice_sem.
  Qed.

  Lemma vplace_conv_tstruct_slice_to_tail {𝔄lb 𝔅 𝔄} `{!Sized 𝔅} H
      (K: pctx (tstructₛ H (𝔄lb ++ [sliceₛ 𝔅])) 𝔄) κx (lb: hlist lty 𝔄lb) (ty: type 𝔅) :
    is_Some (pctx_uend K) → lty_uok URoot (GStructLty H true (lb h++ +[OfTy (slice_ty ty)])) →
    pat_blk_lfts (lty_pat (GStructLty H true (lb h++ +[OfTy (slice_ty ty)]))) = [] →
    vplace_uconv K κx (GStructLty H true (lb h++ +[SliceLty (OfTy ty)]))
      (GStructLty H true (lb h++ +[OfTy (slice_ty ty)])) (=).
  Proof.
    intros Hu Hb Hp. apply (vplace_conv_uniq_fhole K _ true);
      [done|done|done|done|by rewrite /= !hmap_app| | |done| |apply fhole_conv_slice_to_tail];
      [by rewrite lty_pmok_struct ltys_lpmok_app_last..|].
    apply tstruct_tail_sem=> *. symmetry. apply tstruct_tail_slice_sem.
  Qed.

  (** The rules, at the whole referent of the innermost unique borrow. *)
  Lemma ghost_uniq_tstruct_tail_to_slice {𝔄lb 𝔅 𝔄} `{!Sized 𝔅} E L p H
      (K: pctx (tstructₛ H (𝔄lb ++ [sliceₛ 𝔅])) 𝔄) `{!PctxNoShr K} `{!PctxVRoot K}
      (lb: hlist lty 𝔄lb) (ty: type 𝔅) :
    is_Some (pctx_uend K) →
    pat_blk_lfts (lty_pat (GStructLty H true (lb h++ +[SliceLty (OfTy ty)]))) = [] →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K (GStructLty H true (lb h++ +[OfTy (slice_ty ty)]))) +[] (pctx_plug K (GStructLty H true (lb h++ +[SliceLty (OfTy ty)]))) +[] 2
      (λ post '-[x], post -[x]).
  Proof.
    intros Hu Hp Alv. apply vplace_ghost_wf. intros Hwf.
    have Hto : lty_wf_to (pctx_pos K) (GStructLty H true (lb h++ +[(OfTy (slice_ty ty))]))
      (GStructLty H true (lb h++ +[(SliceLty (OfTy ty))])).
    { intros Hw. apply (lty_wfg_tail_change _ H lb (OfTy (slice_ty ty)) (SliceLty (OfTy ty))); [done| |exact Hw].
      destruct Hu as [κ Hu]. destruct (pctx_gpos_uend_child K κ wpos_top) as (Hp' & Hr' & Hk'); [done|].
      destruct (lty_wfg_node _ _ Hw) as (_ & _ & Hu'). rewrite /pctx_pos in Hu' Hk' Hp' Hr' |- *.
      split_and!; [done|done| |try done; exact sized|slice_ofty_wf..].
      simpl in Hu' |- *. destruct Hk' as [Hk'|[Hk'|Hk']]; rewrite Hk'; rewrite Hk' in Hu'; simpl in *; try done; exact sized. }
    have Huok : lty_uok URoot (GStructLty H true (lb h++ +[(SliceLty (OfTy ty))])).
    { destruct Hu as [κ Hu].
      exact (lty_hok_uend K κ _ Hu (lty_hok_hole_of_wf K _ (Hto (lty_wf_plug K _ Hwf)))). }
    eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change _ _ _ K static _ _ (=)); [by apply lctx_lft_alive_static_r|by rewrite /= !hmap_app|done|
        apply lty_num_receipts_le_of_eq; fun_ext=> e; fun_ext=> mm; by rewrite /= !hsum_app|done|
        by apply pctx_hnsl_nslice|exact Hto|
        by intros ?? ->|apply vplace_conv_of_uniq; [done|by apply vplace_conv_tstruct_tail_to_slice]]].
    intros post [[x₀ ζm] []] mask π Hπ [x₀' ζm'] Hζ Hin (y' & <- & Hx).
    simpl in *. subst. by rewrite pctx_set_get.
  Qed.

  Lemma ghost_uniq_tstruct_slice_to_tail {𝔄lb 𝔅 𝔄} `{!Sized 𝔅} E L p H
      (K: pctx (tstructₛ H (𝔄lb ++ [sliceₛ 𝔅])) 𝔄) `{!PctxNoShr K} `{!PctxVRoot K}
      (lb: hlist lty 𝔄lb) (ty: type 𝔅) :
    is_Some (pctx_uend K) →
    pat_blk_lfts (lty_pat (GStructLty H true (lb h++ +[OfTy (slice_ty ty)]))) = [] →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K (GStructLty H true (lb h++ +[SliceLty (OfTy ty)]))) +[] (pctx_plug K (GStructLty H true (lb h++ +[OfTy (slice_ty ty)]))) +[] 2
      (λ post '-[x], post -[x]).
  Proof.
    intros Hu Hp Alv. apply vplace_ghost_wf. intros Hwf.
    have Hto : lty_wf_to (pctx_pos K) (GStructLty H true (lb h++ +[(SliceLty (OfTy ty))]))
      (GStructLty H true (lb h++ +[(OfTy (slice_ty ty))])).
    { intros Hw. apply (lty_wfg_tail_change _ H lb (SliceLty (OfTy ty)) (OfTy (slice_ty ty))); [done| |exact Hw].
      destruct Hu as [κ Hu]. destruct (pctx_gpos_uend_child K κ wpos_top) as (Hp' & Hr' & Hk'); [done|].
      destruct (lty_wfg_node _ _ Hw) as (_ & _ & Hu'). rewrite /pctx_pos in Hu' Hk' Hp' Hr' |- *.
      split_and!; [done|done| |try done; exact sized|slice_ofty_wf..].
      simpl in Hu' |- *. destruct Hk' as [Hk'|[Hk'|Hk']]; rewrite Hk'; rewrite Hk' in Hu'; simpl in *; try done; exact sized. }
    have Huok : lty_uok URoot (GStructLty H true (lb h++ +[(OfTy (slice_ty ty))])).
    { destruct Hu as [κ Hu].
      exact (lty_hok_uend K κ _ Hu (lty_hok_hole_of_wf K _ (Hto (lty_wf_plug K _ Hwf)))). }
    eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change _ _ _ K static _ _ (=)); [by apply lctx_lft_alive_static_r|by rewrite /= !hmap_app|done|
        apply lty_num_receipts_le_of_eq; fun_ext=> e; fun_ext=> mm; by rewrite /= !hsum_app|done|
        by apply pctx_hnsl_nslice|exact Hto|
        by intros ?? ->|apply vplace_conv_of_uniq; [done|by apply vplace_conv_tstruct_slice_to_tail]]].
    intros post [[x₀ ζm] []] mask π Hπ [x₀' ζm'] Hζ Hin (y' & <- & Hx).
    simpl in *. subst. by rewrite pctx_set_get.
  Qed.

  (** ** Conversions of the pointee of a box below unique borrows

      ([design_docs/nested-box-slice-places.md], §3.) A conversion at a fat hole ([fhole_conv])
      on a tail path [K2] of the pointee of a box is stated at the node of the box
      ([ownptr_fat_conv]), whose type is sized: in [Owned] mode (below the innermost unique
      borrow, [pctx_uend K = None]) it is a conversion of the node; at the whole referent of a
      unique borrow ([Uniq] mode) the body of the borrow is switched ([vplace_conv_uniq_fhole]).
      The instances are [fhole_conv_slice_unfold]/[_fold] (the leaf of a slice and the slice
      place of its elements), [fhole_conv_tstruct_unfold]/[_fold] (the leaf of a struct with a
      slice tail and its fields) and [fhole_conv_tail_to_slice]/[fhole_conv_slice_to_tail] (the
      tail leaf and the slice place of the tail). The new pointee has no blocked
      leaves. *)
  Lemma vplace_conv_own_fat {𝔄h ℭ 𝔄} (K: pctx (boxₛ ℭ) 𝔄) κx n (K2: pctx 𝔄h ℭ) `{!PctxOwnedPath K2}
      (lt lt': lty 𝔄h) :
    pctx_fat K2 true = true → fhole_conv (pctx_holeb K2) lt lt' → lty_fold lt' = lty_fold lt →
    (is_Some (pctx_uend K) → lty_uok URoot (OwnPtrLty n (pctx_plug K2 lt'))) →
    pat_blk_lfts (lty_pat (pctx_plug K2 lt')) = [] →
    vplace_conv K κx (OwnPtrLty n (pctx_plug K2 lt)) (OwnPtrLty n (pctx_plug K2 lt')) (=).
  Proof.
    intros Hf Hc Hfo Hu Hp. destruct (pctx_uend K) as [κ|] eqn:Hue.
    - apply vplace_conv_of_uniq; [by eexists|].
      apply (vplace_conv_uniq_fhole K _ false); [by eexists|done|done|by apply Hu; eexists| |done|done|done| |
        by apply fhole_conv_own_fat].
      + simpl. f_equal. by apply lty_fold_plug_eq'.
      + intros. by rewrite !sem_pmeta_sized.
    - apply vplace_conv_sized; [done|].
      iIntros (x ζm dh gh D tid lh tπh bkh G E ? HE HdK ??) "_ _ _ _ _ _ G _ _ _ H".
      rewrite (pctx_kind_owned K) //. cbn [hole_bown hole_ok].
      destruct (pctx_get K x) as [[l' bs] y] eqn:Hy.
      iDestruct (ownptr_fat_conv bkh with "H") as (tπ' Hb) "H"; [done|done|].
      iDestruct (ownptr_bown_nomarks with "H") as %Hm.
      iModIntro. iExists ((l', bs), y), [], 1%Qp, tπ'. iSplit; [done|].
      iSplit; [iPureIntro; intros ζl; rewrite app_nil_r;
        by apply (proj1 (fhole_conv_own_fat false n K2 lt lt' Hf Hc))|].
      iSplit; [iPureIntro; split; [apply hole_keep_cond|apply hole_keep_ucond]; by apply ownptr_fat_hole_cond|].
      iSplitR; [done|]. iIntros "_ !>". by iFrame "G".
  Qed.

  Lemma type_change_vplace_own_fat_instr {𝔄h ℭ 𝔄} E L I p (K: pctx (boxₛ ℭ) 𝔄) `{!PctxNoShr K}
      `{!PctxVRoot K} n (K2: pctx 𝔄h ℭ) `{!PctxOwnedPath K2} (lt lt': lty 𝔄h) :
    lctx_lft_alive E L (pctx_lft K) →
    pctx_fat K2 true = true → fhole_conv (pctx_holeb K2) lt lt' →
    lty_fold lt' = lty_fold lt → (∀ e mm, lty_num_receipts lt' e mm ≤ lty_num_receipts lt e mm) →
    pat_blk_lfts (lty_pat (pctx_plug K2 lt')) = [] →
    lty_wf_to (pctx_pos (pctx_app K (POwn n K2))) lt lt' →
    typed_instr E L I +[p ◁ₗ pctx_plug K (OwnPtrLty n (pctx_plug K2 lt))] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (OwnPtrLty n (pctx_plug K2 lt'))]) (λ post '-[x], post -[x]).
  Proof.
    intros Alv Hf Hc Hfo Hnrc Hp Hto. apply typed_instr_vplace_wf. intros Hwf.
    have HtoN : lty_wf_to (pctx_pos K) (OwnPtrLty n (pctx_plug K2 lt)) (OwnPtrLty n (pctx_plug K2 lt')).
    { intros Hw. apply (lty_wfg_plug_change (POwn n K2) _ lt lt'); [done|done|].
      rewrite /lty_wf_to /pctx_pos pctx_gpos_app in Hto. apply Hto.
      by apply (lty_wfg_plug (POwn n K2) _ lt). }
    have Huok : is_Some (pctx_uend K) → lty_uok URoot (OwnPtrLty n (pctx_plug K2 lt')).
    { intros [κ Hu]. exact (lty_hok_uend K κ _ Hu (lty_hok_hole_of_wf K _ (HtoN (lty_wf_plug K _ Hwf)))). }
    eapply typed_instr_tr_impl;
      [|apply (type_change_vplace_instr _ _ _ _ K static _ _ (=)); [by apply lctx_lft_alive_static_r| |done| |done|
        by apply pctx_hnsl_nslice|exact HtoN|by intros ?? ->|by apply vplace_conv_own_fat]].
    - intros post [[x₀ ζm] []] mask π Hπ [x₀' ζm'] Hζ Hin (y' & <- & Hx).
      simpl in *. subst. by rewrite pctx_set_get.
    - simpl. f_equal. by apply lty_fold_plug_eq'.
    - intros e mm. simpl. by apply lty_num_receipts_plug_le.
  Qed.

  (** ** Conversions at a whole unsized hole

      At a hole of [pctx_fhole K]: below no shared reference, the whole referent of the
      innermost unique borrow ([Uniq] mode, the rules above) or a hole on a tail path of the
      pointee of a box that is not the root ([pctx_nbfat]: a conversion of the node of the box,
      [type_change_vplace_own_fat_instr]); below a shared reference, a change of the view. The
      fold of a slice place into a leaf needs the alignment of the hole, which only the whole
      pointee of a box has ([pctx_fwhole]). *)
  Lemma pctx_no_shr_app_l {ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) (K2: pctx ℭ 𝔅) :
    pctx_no_shr (pctx_app K1 K2) → pctx_no_shr K1.
  Proof. induction K1; simpl; intros H; try done; by eapply IHK1. Qed.

  Lemma pctx_lft_app_owned {ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) (K2: pctx ℭ 𝔅) :
    pctx_owned K2 → pctx_lft (pctx_app K1 K2) = pctx_lft K1.
  Proof.
    rewrite /pctx_lft pctx_lft'_app. generalize (pctx_lft' K1 static) as κ.
    clear K1. induction K2; simpl; intros κx Ho; try done; try by destruct Ho. all: auto.
  Qed.

  Lemma type_change_vplace_nbfat {𝔅 𝔄} E L I p (K: pctx 𝔅 𝔄) `{!PctxNoShr K} w (lt lt': lty 𝔅) :
    pctx_nbfat w K = true → lctx_lft_alive E L (pctx_lft K) →
    fhole_conv w lt lt' → lty_fold lt' = lty_fold lt →
    (∀ e mm, lty_num_receipts lt' e mm ≤ lty_num_receipts lt e mm) →
    pat_blk_lfts (lty_pat lt') = [] →
    (lty_wf (pctx_plug K lt) → lty_wf_to (pctx_pos K) lt lt') →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt] (Seq Skip Skip) (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[x], post -[x]).
  Proof.
    intros Hnb Alv Hc Hfo Hnrc Hp Hto. apply typed_instr_vplace_wf. intros Hwf.
    specialize (Hto Hwf). rename select (PctxNoShr K) into Hns.
    destruct (pctx_nbfat_split w K Hnb) as (ℭ & K0 & n & K2 & -> & HR & Hb).
    destruct (pctx_btail_facts w K2 Hb) as (Ho & Hf & Hw & Hpat).
    have ? : PctxNoShr K0 by apply (pctx_no_shr_app_l K0 (POwn n K2)).
    have ? : PctxOwnedPath K2 by exact Ho.
    rewrite (pctx_lft_app_owned K0 (POwn n K2)) in Alv; [|exact Ho].
    rewrite !pctx_plug_app. cbn [pctx_plug].
    apply (type_change_vplace_own_fat_instr _ _ _ _ K0 n K2 lt lt');
      [done|done| |done|done|by rewrite Hpat|done].
    destruct w; [by rewrite (Hw eq_refl)|by apply fhole_conv_mono].
  Qed.

  Lemma type_unfold_vplace_tstruct_instr {𝔄l 𝔅 𝔄} `{!TCForall Sized 𝔄l} `{!Sized 𝔅} E L I p H
      (K: pctx (tstructₛ H (𝔄l ++ [sliceₛ 𝔅])) 𝔄) `{!PctxNoRes K} `{!PctxVRoot K}
      (tyl: typel 𝔄l) (ty: type 𝔅) :
    pctx_fhole K →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (OfTy (tstruct_ty H (tyl h++ +[slice_ty ty])))] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (tstruct_fplace H tyl ty)])
      (λ post '-[x], post -[x]).
  Proof.
    intros Hfh Alv. apply (type_change_vplace_view _ _ _ _ K _ _ (λ _, True)).
    - intros Hns. destruct (pctx_fhole_own K Hfh Hns) as [Hu|Hnb].
      + apply typed_instr_of_ghost2. by eapply ghost_unfold_vplace_tstruct.
      + apply (type_change_vplace_nbfat _ _ _ _ K false); [done|done|apply fhole_conv_tstruct_unfold|
          by rewrite lty_fold_tstruct_fplace|by rewrite lty_num_receipts_ofty_tstruct_fplace|
          apply tstruct_fplace_pat|].
        intros Hwf Hw. destruct (pctx_nbfat_pos false K _ Hnb Hwf) as (Hp & Hr & Hrt & Hk & _).
        destruct (lty_wfg_node _ _ Hw) as (_ & _ & Hn).
        have Hk' : wp_uk (pctx_pos K) = UNone ∨ wp_uk (pctx_pos K) = URoot.
        { destruct Hk as [Hk|[Hk|Hk]]; [by left|by right|]. rewrite /lty_wknode Hk in Hn. by simpl in Hn. }
        by apply lty_wfg_tstruct_fplace.
    - intros Hns. have Hr := pctx_fhole_view K Hfh Hns.
      destruct (pctx_pos_view_facts K Hns pctx_no_res_holds) as (Hv & Hp & Hk & Hrt).
      split_and!; [done|by rewrite lty_fold_tstruct_fplace|by apply lty_num_receipts_le_of_eq; fun_ext=> e; fun_ext=> mm; rewrite lty_num_receipts_tstruct_fplace|intros _; apply lty_wfg_tstruct_fplace; auto|intros y _ _; rewrite lty_vin_struct ltys_vin_app; split; [apply ltys_vin_ofty|done]|intros post x mask π Hπ; split; [done|intros _; exact Hπ]].
  Qed.

  Lemma type_fold_vplace_tstruct_instr {𝔄l 𝔅 𝔄} `{!Sized 𝔅} E L I p H
      (K: pctx (tstructₛ H (𝔄l ++ [sliceₛ 𝔅])) 𝔄) `{!PctxNoRes K} `{!PctxVRoot K}
      (tyl: typel 𝔄l) (ty: type 𝔅) :
    pctx_fhole K →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (tstruct_fplace H tyl ty)] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (OfTy (tstruct_ty H (tyl h++ +[slice_ty ty])))])
      (λ post '-[x], post -[x]).
  Proof.
    intros Hfh Alv. apply (type_change_vplace_view _ _ _ _ K _ _ (λ _, True)).
    - intros Hns. destruct (pctx_fhole_own K Hfh Hns) as [Hu|Hnb].
      + apply typed_instr_of_ghost2. by eapply ghost_fold_vplace_tstruct.
      + apply (type_change_vplace_nbfat _ _ _ _ K false); [done|done|apply fhole_conv_tstruct_fold|
          by rewrite lty_fold_tstruct_fplace|by rewrite lty_num_receipts_ofty_tstruct_fplace|done|].
        intros _. apply lty_wf_to_all=> s. apply lty_wfg_fold_ofty; [cbn; tauto|done].
    - intros Hns. have Hr := pctx_fhole_view K Hfh Hns.
      destruct (pctx_pos_view_facts K Hns pctx_no_res_holds) as (Hv & Hp & Hk & Hrt).
      split_and!; [done|by rewrite lty_fold_tstruct_fplace|by apply lty_num_receipts_le_of_eq; fun_ext=> e; fun_ext=> mm; rewrite lty_num_receipts_tstruct_fplace|apply lty_wf_to_all=> s; apply lty_wfg_fold_ofty; [cbn; tauto|done]|done|intros post x mask π Hπ; split; [done|intros _; exact Hπ]].
  Qed.

  Lemma type_tstruct_tail_to_slice_instr {𝔄lb 𝔅 𝔄} `{!Sized 𝔅} E L I p H
      (K: pctx (tstructₛ H (𝔄lb ++ [sliceₛ 𝔅])) 𝔄) `{!PctxNoRes K} `{!PctxVRoot K}
      (lb: hlist lty 𝔄lb) (ty: type 𝔅) :
    pctx_fhole K →
    pat_blk_lfts (lty_pat (GStructLty H true (lb h++ +[SliceLty (OfTy ty)]))) = [] →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (GStructLty H true (lb h++ +[OfTy (slice_ty ty)]))]
      (Seq Skip Skip) (const +[p ◁ₗ pctx_plug K (GStructLty H true (lb h++ +[SliceLty (OfTy ty)]))])
      (λ post '-[x], post -[x]).
  Proof.
    intros Hfh Hp0 Alv. apply (type_change_vplace_view _ _ _ _ K _ _ (λ _, True)).
    - intros Hns. destruct (pctx_fhole_own K Hfh Hns) as [Hu|Hnb].
      + apply typed_instr_of_ghost2. by eapply ghost_uniq_tstruct_tail_to_slice.
      + apply (type_change_vplace_nbfat _ _ _ _ K false); [done|done|apply fhole_conv_tail_to_slice|
          by rewrite /= !hmap_app|apply lty_num_receipts_le_of_eq; fun_ext=> e; fun_ext=> mm; by rewrite /= !hsum_app|
          done|].
        intros Hwf Hw. destruct (pctx_nbfat_pos false K _ Hnb Hwf) as (Hp & Hr & Hrt & Hk & _).
        destruct (lty_wfg_node _ _ Hw) as (_ & _ & Hn).
        have Hk' : wp_uk (pctx_pos K) = UNone ∨ wp_uk (pctx_pos K) = URoot.
        { destruct Hk as [Hk|[Hk|Hk]]; [by left|by right|]. rewrite /lty_wknode Hk in Hn. by simpl in Hn. }
        apply (lty_wfg_tail_change _ H lb (OfTy (slice_ty ty)) (SliceLty (OfTy ty))); [done| |exact Hw].
        split_and!; [done|done| |(first [exact sized|done])|slice_ofty_wf..].
        rewrite /lty_wknode /=. destruct Hk' as [-> | ->]; simpl; first [done|exact sized].
    - intros Hns. have Hr := pctx_fhole_view K Hfh Hns.
      destruct (pctx_pos_view_facts K Hns pctx_no_res_holds) as (Hv & Hp & Hk & Hrt).
      split_and!; [done|by rewrite /= !hmap_app|apply lty_num_receipts_le_of_eq; fun_ext=> e; fun_ext=> mm; by rewrite /= !hsum_app|intros Hw; apply (lty_wfg_tail_change _ H lb (OfTy (slice_ty ty)) (SliceLty (OfTy ty))); [done| |exact Hw]; split_and!; [done|done| |(first [exact sized|done])|slice_ofty_wf..]; by rewrite /lty_wknode /= Hk|intros y Hy _; move: Hy; rewrite !lty_vin_struct !ltys_vin_app; intros [? _]; by split|intros post x mask π Hπ; split; [done|intros _; exact Hπ]].
  Qed.

  Lemma type_tstruct_slice_to_tail_instr {𝔄lb 𝔅 𝔄} `{!Sized 𝔅} E L I p H
      (K: pctx (tstructₛ H (𝔄lb ++ [sliceₛ 𝔅])) 𝔄) `{!PctxNoRes K} `{!PctxVRoot K}
      (lb: hlist lty 𝔄lb) (ty: type 𝔅) :
    pctx_fhole K →
    pat_blk_lfts (lty_pat (GStructLty H true (lb h++ +[OfTy (slice_ty ty)]))) = [] →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (GStructLty H true (lb h++ +[SliceLty (OfTy ty)]))]
      (Seq Skip Skip) (const +[p ◁ₗ pctx_plug K (GStructLty H true (lb h++ +[OfTy (slice_ty ty)]))])
      (λ post '-[x], post -[x]).
  Proof.
    intros Hfh Hp0 Alv. apply (type_change_vplace_view _ _ _ _ K _ _ (λ _, True)).
    - intros Hns. destruct (pctx_fhole_own K Hfh Hns) as [Hu|Hnb].
      + apply typed_instr_of_ghost2. by eapply ghost_uniq_tstruct_slice_to_tail.
      + apply (type_change_vplace_nbfat _ _ _ _ K false); [done|done|apply fhole_conv_slice_to_tail|
          by rewrite /= !hmap_app|apply lty_num_receipts_le_of_eq; fun_ext=> e; fun_ext=> mm; by rewrite /= !hsum_app|
          done|].
        intros Hwf Hw. destruct (pctx_nbfat_pos false K _ Hnb Hwf) as (Hp & Hr & Hrt & Hk & _).
        destruct (lty_wfg_node _ _ Hw) as (_ & _ & Hn).
        have Hk' : wp_uk (pctx_pos K) = UNone ∨ wp_uk (pctx_pos K) = URoot.
        { destruct Hk as [Hk|[Hk|Hk]]; [by left|by right|]. rewrite /lty_wknode Hk in Hn. by simpl in Hn. }
        apply (lty_wfg_tail_change _ H lb (SliceLty (OfTy ty)) (OfTy (slice_ty ty))); [done| |exact Hw].
        split_and!; [done|done| |first [exact sized|done]].
        rewrite /lty_wknode /=. destruct Hk' as [-> | ->]; simpl; first [done|exact sized].
    - intros Hns. have Hr := pctx_fhole_view K Hfh Hns.
      destruct (pctx_pos_view_facts K Hns pctx_no_res_holds) as (Hv & Hp & Hk & Hrt).
      split_and!; [done|by rewrite /= !hmap_app|apply lty_num_receipts_le_of_eq; fun_ext=> e; fun_ext=> mm; by rewrite /= !hsum_app|intros Hw; apply (lty_wfg_tail_change _ H lb (SliceLty (OfTy ty)) (OfTy (slice_ty ty))); [done| |exact Hw]; split_and!; [done|done| |(first [exact sized|done])|slice_ofty_wf..]; by rewrite /lty_wknode /= Hk|intros y Hy _; move: Hy; rewrite !lty_vin_struct !ltys_vin_app; intros [? _]; by split|intros post x mask π Hπ; split; [done|intros _; exact Hπ]].
  Qed.

  Lemma type_vplace_ofty_to_slice_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p (K: pctx (sliceₛ 𝔄) 𝔅)
      `{!PctxNoRes K} `{!PctxVRoot K} (ty: type 𝔄) :
    pctx_fhole K →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (OfTy (slice_ty ty))] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (SliceLty (OfTy ty))]) (λ post '-[x], post -[x]).
  Proof.
    intros Hfh Alv. apply (type_change_vplace_view _ _ _ _ K _ _ (λ _, True)).
    - intros Hns. destruct (pctx_fhole_own K Hfh Hns) as [[κ Hu]|Hnb].
      + apply typed_instr_of_ghost2. by eapply ghost_unfold_vplace_uniq_slice.
      + apply (type_change_vplace_nbfat _ _ _ _ K false); [done|done|apply fhole_conv_slice_unfold|done|
          by apply lty_num_receipts_le_of_eq; fun_ext=> e; fun_ext=> mm|done|].
        intros Hwf _. destruct (pctx_nbfat_pos false K _ Hnb Hwf) as (Hp & Hr & Hrt & Hk & _).
        rewrite /lty_wf_at. split_and!; [by rewrite Hp|by rewrite Hr| |done|slice_ofty_wf..].
        rewrite /lty_wknode. destruct Hk as [-> |[-> | ->]]; simpl; first [done|exact sized].
    - intros Hns. have Hr := pctx_fhole_view K Hfh Hns.
      destruct (pctx_pos_view_facts K Hns pctx_no_res_holds) as (_ & Hp & Hk & _).
      split_and!; [done|done|by apply lty_num_receipts_le_of_eq; fun_ext=> e; fun_ext=> mm| |done|
        intros post x mask π Hπ; split; [done|intros _; exact Hπ]].
      intros _. rewrite /lty_wf_at. split_and!; [by rewrite Hp|by rewrite Hr|by rewrite /lty_wknode Hk|done|slice_ofty_wf..].
  Qed.

  Lemma type_vplace_slice_to_ofty_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p (K: pctx (sliceₛ 𝔄) 𝔅)
      `{!PctxNoRes K} `{!PctxVRoot K} (ty: type 𝔄) :
    pctx_fwhole K →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (SliceLty (OfTy ty))] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (OfTy (slice_ty ty))]) (λ post '-[x], post -[x]).
  Proof.
    intros Hfh Alv. apply (type_change_vplace_view _ _ _ _ K _ _ (λ _, True)).
    - intros Hns. destruct (pctx_fwhole_own K Hfh Hns) as [[κ Hu]|Hnb].
      + apply typed_instr_of_ghost2. by eapply ghost_fold_vplace_uniq_slice.
      + apply (type_change_vplace_nbfat _ _ _ _ K true); [done|done|apply fhole_conv_slice_fold|done|
          by apply lty_num_receipts_le_of_eq; fun_ext=> e; fun_ext=> mm|done|].
        intros Hwf. destruct (pctx_nbfat_pos true K _ Hnb Hwf) as (Hp & _ & _ & _ & Hk).
        apply lty_wf_to_slice_fold; [done|by apply Hk].
    - intros Hns. destruct (pctx_pos_view_facts K Hns pctx_no_res_holds) as (_ & Hp & Hk & _).
      split_and!; [done|done|by apply lty_num_receipts_le_of_eq; fun_ext=> e; fun_ext=> mm| |done|
        intros post x mask π Hπ; split; [done|intros _; exact Hπ]].
      intros _. rewrite /lty_wf_at.
      split_and!; [by rewrite Hp|by destruct (wp_res _); [right|]|by rewrite /lty_wknode Hk|done].
  Qed.

  (** ** Boxes of structs with a trait-object tail as places with a tail leaf *)

  Lemma tstruct_lplace_pmok {𝔄l 𝔗} L (tyl: typel 𝔄l) (ty: type 𝔗) :
    lty_pmok (tstruct_lplace L tyl ty).
  Proof.
    rewrite lty_pmok_struct. induction tyl as [|?? t tyl IH]; [done|].
    destruct tyl; [done|]. exact IH.
  Qed.

  Lemma lty_rfn_tstruct_lplace {𝔄l 𝔗} L (tyl: typel 𝔄l) (ty: type 𝔗) x ζm q :
    lty_rfn (tstruct_lplace L tyl ty) x ζm q =
      inr (pmap (G:=λ 𝔅, prfn 𝔅) (λ _ x, inl (PlaceIn x)) x).
  Proof. by rewrite lty_rfn_struct fields_rfn_ofty. Qed.

  Lemma prfn_bmask_tstruct_lplace {𝔄l 𝔗} L (tyl: typel 𝔄l) (ty: type 𝔗) x ζm q n π :
    prfn_bmask (lty_rfn (tstruct_lplace L tyl ty) x ζm q) n π = replicate n None.
  Proof.
    rewrite lty_rfn_tstruct_lplace. apply struct_bmask_none.
    generalize (𝔄l ++ [𝔗]) x. clear. intros 𝔄l x.
    induction 𝔄l as [|𝔅 𝔄l IH]; [done|]. destruct x as [x xs].
    split; [|apply IH]. intros ??. by rewrite prfn_bmask_inl.
  Qed.

  Lemma tstruct_lplace_rsv {𝔄l 𝔗} L (tyl: typel 𝔄l) (ty: type 𝔗) x ζm q ζl :
    prfn_rsv (lty_rfn (tstruct_lplace L tyl ty) x ζm q) ζl.
  Proof.
    rewrite lty_rfn_tstruct_lplace. have := prfn_rsv_fields_in (𝔄l:=𝔄l ++ [𝔗]) L x ζl.
    by rewrite /prfn_fields_in /=.
  Qed.

  (** The leaf of a struct with a trait-object tail as the place of its fields at a fat hole, at
      exact bytes: the head fields at their offsets, the tail at the tail offset of its
      value-dependent alignment. *)
  Lemma tstruct_vtable_bown_l {iv: bool} {o 𝔄l 𝔗} `{!TCForall Sized 𝔄l} m L (tyl: typel 𝔄l)
      (ty: type 𝔗) (x: ~~(tstructₛ L (𝔄l ++ [𝔗]))) ζm q fbs d g tid l :
    vbytes_frz (tstruct_ty L (tyl h++ +[ty])) l x fbs ∗
      ▷^m ty_gho_own (tstruct_ty L (tyl h++ +[ty])) x d g tid ⊢
    ltype_obown o false true iv (tstruct_lplace L tyl ty) m (lty_pat (tstruct_lplace L tyl ty))
      (lty_rfn (tstruct_lplace L tyl ty) x ζm q) (λ _, bt_leaf fbs) d g tid l.
  Proof.
    have Hpm := lty_rfn_pmeta (tstruct_lplace L tyl ty) x ζm q (tstruct_lplace_pmok L tyl ty).
    iIntros "[B Gho]". iDestruct (vbytes_frz_tstruct_vtable with "B") as (fbss fbt bs ->) "(Fs & T & Pad)".
    iDestruct (fields_bytes_frz_length with "Fs") as %Hlen.
    cbn [ltype_bown lty_pat pat_struct]. rewrite {1}lty_rfn_struct /struct_bnodeb -(lty_rfn_struct _ _) Hpm.
    iExists ((λ fb, λ _: proph_asn, bt_leaf fb) <$> (fbss ++ [fbt])), bs. iFrame "Pad".
    iSplit.
    { iPureIntro. intros π.
      by rewrite /struct_tree -list_fmap_compose (list_fmap_ext _ bt_leaf) // bt_fill_leaves. }
    rewrite hmap_app fields_rfn_app fields_rfn_ofty hmap_lastb_app_last hcmap_app fields_bnode_app_gen.
    change (struct_goffsets L true ?A ?pm) with (tstruct_goffsets L A pm). rewrite tstruct_goffsets_snoc fmap_app.
    rewrite !take_app_length' ?length_tstruct_offsets ?length_hcmap ?length_fmap //.
    rewrite !drop_app_length' ?length_tstruct_offsets ?length_hcmap ?length_fmap //.
    rewrite fields_ofty_bown. iEval (rewrite /= fields_ty_gho_own_app /= !bi.laterN_sep) in "Gho".
    iDestruct "Gho" as "[Gs [Gt _]]".
    iFrame "Fs Gs". iSplitL; [|done].
    rewrite /bleaf /rofty_rel_b /rofty_owned_at /tstruct_toffset (syn_pmeta_tstruct x) tail_align_vmty.
    iExists (λ _, fbt). iSplit; [done|].
    iExists _, fbt. iSplit; [done|]. iSplit; [done|]. iSplit; [done|]. iFrame "T Gt".
  Qed.

  Lemma fhole_conv_tstruct_vtable_unfold {𝔄l 𝔗} `{!TCForall Sized 𝔄l} al L (tyl: typel 𝔄l) (ty: type 𝔗) :
    fhole_conv al (OfTy (tstruct_ty L (tyl h++ +[ty]))) (tstruct_lplace L tyl ty).
  Proof.
    split; [intros; apply tstruct_lplace_rsv|].
    iIntros (iv m y ζm q tπ d g tid l _) "H".
    iDestruct "H" as (bπ Ht x fbs -> _ Hb) "[B Gho]".
    iExists (λ _, bt_leaf fbs). iSplit.
    { iPureIntro. apply hole_keep_bytes; [intros π; by rewrite Ht Hb| |apply hole_rpin_leaf].
      intros n' π. by rewrite prfn_bmask_tstruct_lplace prfn_bmask_inl. }
    iApply tstruct_vtable_bown_l. iFrame. Unshelve. apply _.
  Qed.

  Lemma lty_wfg_tstruct_lplace s {𝔄l 𝔗} `{!TCForall Sized 𝔄l} L (tyl: typel 𝔄l) (ty: type 𝔗) :
    wp_part s = false → wp_res s = false → wp_uk s = UNone → wp_root s = false →
    lty_wfg s (tstruct_lplace L tyl ty).
  Proof.
    intros Hp Hr Hk Hrt. rewrite hmap_app lty_wfg_struct ltys_wfg_app. split_and!.
    - by rewrite Hp.
    - by rewrite Hr.
    - by rewrite Hk.
    - rewrite /= removelast_last. by apply TCForall_Forall.
    - by rewrite Hrt.
    - clear. induction tyl; constructor; [|done]. apply lty_wfg_leaf_any; [done..|].
      try unfold lty_wknode in *; cbn [wpos_field wpos_child wp_uk]; destruct (wp_uk s); simpl; naive_solver.
    - cbn. rewrite Hk. done.
    - done.
  Qed.

  (** The stepwise unfolding of [OfTy S] at a fat position of an owned place, for a struct whose
      tail has a trait-object kind: the place of its fields with the tail as a leaf. *)
  Lemma tctx_unfold_oplace_tstruct_vtable {𝔄l 𝔗 𝔄} `{!TCForall Sized 𝔄l} E L p n H
      (K: pctx (tstructₛ H (𝔄l ++ [𝔗])) 𝔄) `{!PctxOwnedPath K} (tyl: typel 𝔄l) (ty: type 𝔗) :
    pctx_hfat K true = true →
    tctx_incl E L +[p ◁ₗown{n} pctx_plug K (OfTy (tstruct_ty H (tyl h++ +[ty])))]
      +[p ◁ₗown{n} pctx_plug K (tstruct_lplace H tyl ty)] (λ post '-[x], post -[x]).
  Proof.
    intros Hf. apply (tctx_oplace_change_fhole _ _ _ _ K);
      [done|by eapply pctx_hfat_xseen|apply (lty_wf_to_unone n K)=> s Hk Hr Hrt Hw; apply (lty_wfg_tstruct_lplace s H tyl ty); [|done|done|done];
        destruct (lty_wfg_node _ _ Hw) as [Hp _]; by destruct (wp_part s)|
       done| |].
    { intros e mm. apply Nat.eq_le_incl. rewrite /=. clear.
      induction tyl as [|?? t tyl IH]; [done|]. by rewrite /= IH. }
    iIntros (y ζm q tπ d g tid l Hpv) "H !>". rewrite Hf in Hpv |- *.
    iApply (proj2 (fhole_conv_tstruct_vtable_unfold false H tyl ty) with "H"). split; [by apply Hpv|done].
  Qed.
End place_fat.
