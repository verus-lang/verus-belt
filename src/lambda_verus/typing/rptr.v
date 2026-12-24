From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Import lft_contexts bytes_layout type_context programs value_ctx int uniq_util.
From lrust.typing Require Export type own array shr_bor slice pptr tracked.
From guarding Require Import guard tactics.
From lrust.lifetime Require Import lifetime_full.
From lrust.typing Require Import ghost.
Set Default Proof Using "Type".

(** * Raw slice pointers

[rptr_ty k : type (rptrₛ k)] is a raw pointer of metadata kind [k] (see
[design_docs/layout-meta-and-slices.md], §4.6): its model is the address and the metadata
([thin_ptr * ptr_meta]), its MiniRust value is [ptr_value l pm] (the address, and the length for a
fat pointer, [MKLen]), and it owns nothing (as [ptr_ty], which stays the thin raw pointer).
A fat raw pointer comes from a thin one by unsizing ([type_unsize_rptr_instr]), or from a box
of a slice ([typed_pptr_from_own_slice]); with the permission of a slice
([points_to_ty (slice_ty ty)]) it gives back a box of the slice ([typed_pptr_to_own_slice]),
and with a shared or unique borrow of the permission a shared reference to the slice or a
unique borrow of it ([typed_pptr_borrow_slice], [typed_pptr_borrow_mut_slice]); its length is
its metadata ([type_rptr_len_instr]). A thin raw pointer [rptr_ty MKThin] is a [ptr_ty]
([tctx_ptr_to_rptr], [tctx_rptr_to_ptr]). *)

Implicit Type 𝔄 𝔅: syn_type.

Section rptr.
  Context `{!typeG Σ}.

  Program Definition rptr_ty (k: meta_kind) : type (rptrₛ k) := {|
    pt_gho (x: ~~(rptrₛ k)) _ := True%I ;
  |}%I.
  Next Obligation. move=> *. trivial. Qed.
  Next Obligation. done. Qed.
  Next Obligation. done. Qed.
  Next Obligation. intros. iIntros "_ _ !%". rewrite /syn_mty /= ?/ptr_mty. by destruct v. Qed.

  Global Instance rptr_copy k : Copy (rptr_ty k).
  Proof.
    split. - apply _. - typeclasses eauto.
    - intros. by apply copy_shr_st.
  Qed.

  Global Instance rptr_send k : Send (rptr_ty k).
  Proof. done. Qed.

  Global Instance rptr_sync k : Sync (rptr_ty k).
  Proof. done. Qed.

  Lemma rptr_resolve E L k : resolve E L (rptr_ty k) (const (const True)).
  Proof. apply resolve_just. Qed.
End rptr.

Global Hint Resolve rptr_resolve : lrust_typing.

(** The length of a raw pointer: its metadata ([0] for a thin pointer). *)
Definition pm_len (pm: ptr_meta) : nat := if pm is PMLen n then n else 0.

Lemma syn_val_rptr k (x: ~~(rptrₛ k)) v :
  syn_val x = Some v ↔ pm_kind x.2 = k ∧ v = ptr_value x.1 x.2 ∧ ptr_valid x.1 ∧ pm_valid x.2.
Proof. rewrite /= -ptr_val_Some. case_decide; naive_solver. Qed.

Section rptr_rules.
  Context `{!typeG Σ}.

  (** A box of an unsized type owns its whole block, whatever its parameter. *)
  Lemma own_ty_unsized_gho {𝔄} n m (ty: type 𝔄) x d g tid :
    ¬ syn_sized 𝔄 →
    (own_ty n ty).(ty_gho_own) x d g tid ⊣⊢ (own_ty m ty).(ty_gho_own) x d g tid.
  Proof. intros Hs. destruct d; [done|]. by rewrite /= !own_blk_unsized. Qed.

  (** Unsizing a thin raw pointer: the fat pointer is the pair of the address and a length
      (in the range of [usize]). *)
  Lemma type_unsize_rptr_instr (n: nat) p E L I :
    int_in_range usize (Z.of_nat n) →
    typed_instr E L I +[p ◁ᵥ ptr_ty] (BinOp (ConstructWideOp (PTRaw MKLen)) p (MLit (VInt (Z.of_nat n))))
      (λ v, +[v ◁ᵥ rptr_ty MKLen]) (λ post '-[l], post -[(l, PMLen n)]).
  Proof.
    intros Hn. iIntros (tid post mask iκs [l []]) "_ _ _ _ _ _ $ $ [p _] Obs".
    wp_bind p. iApply (wp_val with "p"). iIntros (w d Hp Hw) "#⧖ _".
    rewrite -ty_val_eq /= in Hw. case_decide as Hl; [|done]. injection Hw as <-.
    eapply (tac_wp_pure []); [apply pure_wide_len|done|tc_solve|].
    simpl. iApply wp_value.
    iExists -[(l, PMLen n)]. iFrame "Obs". iSplit; [|done].
    rewrite tctx_val_val. iExists d. iFrame "⧖". iPureIntro.
    rewrite -ty_val_eq. by apply syn_val_rptr.
  Qed.

  (** The length of a fat raw pointer: its metadata. *)
  Lemma type_rptr_len_instr p E L I :
    typed_instr E L I +[p ◁ᵥ rptr_ty MKLen] (UnOp MetaOp p)
      (λ v, +[p ◁ᵥ rptr_ty MKLen; v ◁ᵥ int_ty usize])
      (λ post '-[x], post -[x; Z.of_nat (pm_len x.2)]).
  Proof.
    iIntros (tid post mask iκs [[l pm] []]) "_ _ _ _ _ _ $ $ [p _] Obs".
    wp_bind p. iApply (wp_val with "p"). iIntros (w d Hp Hw) "#⧖ #Own".
    have Hw0 := Hw. rewrite -ty_val_eq in Hw. apply syn_val_rptr in Hw as (Hk & -> & Hl & Hn).
    destruct pm as [|m|]; [done| |done]. simpl in Hn |- *.
    eapply (tac_wp_pure []); [apply pure_meta_len|done|tc_solve|].
    simpl. iApply wp_value.
    iExists -[(l, PMLen m); Z.of_nat m]. iFrame "Obs". iSplitR; [|iSplitR; [|done]].
    - iExists _. iSplit; [done|]. rewrite -(val_own_intro_sep _ _ _ _ _ d); [|done|done]. by iFrame "⧖ Own".
    - rewrite tctx_val_val. iExists d. iFrame "⧖". iPureIntro. by apply int_ty_val.
  Qed.

  (** A box of a slice gives a fat raw pointer (its value) and the permission of the slice. *)
  Lemma typed_pptr_from_own_slice {𝔄} n (p : path) (ty : type 𝔄) E L I :
    typed_instr E L I +[p ◁ᵥ own_ty n (slice_ty ty)] GhostOp
      (λ v, +[p ◁ᵥ rptr_ty MKLen; v ◁ᵥ points_to_ty (slice_ty ty)])
      (λ post '-[((l, bs), xs)], λ mask π, post -[(l, PMLen (length xs)); ((l, bs), xs)] mask π).
  Proof.
    iIntros (tid postπ mask iκs [[[l bs] xs] []]) "#LFT #LCNT #TIME #PROPH UNIQ E $ $ [Hp _] #Obs".
    iDestruct (tctx_val_elim with "Hp") as (vp Hp w d [-> Hw]) "[#Hd Hown]".
    have Hw0 := Hw. rewrite -ty_val_eq in Hw. apply syn_val_box_gen in Hw as (-> & Hl & Hn).
    iApply wp_ghost_op. iIntros "!> !>". iExists -[(l, PMLen (length xs)); ((l, bs), xs)]. iSplitL.
    - iSplitR; [|iSplitL; [|done]].
      + iExists _. iSplit; [done|].
        rewrite -(val_own_intro_sep _ _ _ _ _ d); [by iFrame "Hd"|done|].
        rewrite -ty_val_eq. by apply syn_val_rptr.
      + rewrite tctx_val_val. iExists d. iFrame "Hd". iSplit; [done|].
        iApply (own_ty_unsized_gho n (ty_bsize (slice_ty ty)) with "Hown").
        apply syn_sized_slice.
    - iApply (proph_obs_impl with "Obs"). intros π' Hpost. apply Hpost.
  Qed.

  (** A fat raw pointer and the permission of a slice at its address and of its length
      give a box of the slice. *)
  Lemma typed_pptr_to_own_slice {𝔄} (perm ptr : path) (ty : type 𝔄) E L I :
    typed_instr E L I +[ptr ◁ᵥ rptr_ty MKLen; perm ◁ᵥ points_to_ty (slice_ty ty)]
      (PPtr2Own [ptr; perm]) (λ v, +[v ◁ᵥ own_slice ty])
      (λ post '-[(l, pm); ((l', bs), xs)], λ mask π,
         l = l' ∧ pm = PMLen (length xs) ∧ post -[((l, bs), xs)] mask π).
  Proof.
    iIntros (tid postπ mask iκs [[l pm] [[[l' bs] xs] []]]) "#LFT #LCNT #TIME #PROPH UNIQ E $ $ (Hptr & Hperm & _) #Obs".
    iDestruct (tctx_val_elim with "Hptr") as (vp Hp w d [-> Hw]) "[_ _]".
    rewrite -ty_val_eq in Hw. apply syn_val_rptr in Hw as (Hk & -> & Hl & Hn).
    iDestruct (tctx_val_elim with "Hperm") as (vq Hq w' d' [-> _]) "[#Hd' Hown]".
    iMod (proph_obs_sat with "PROPH Obs") as %(π & <- & -> & _); [done|].
    rewrite /PPtr2Own.
    wp_bind ptr. iApply wp_wand; [by iApply wp_eval_path|]. iIntros (? ->).
    wp_bind perm. iApply wp_wand; [by iApply wp_eval_path|]. iIntros (? ->).
    wp_rec.
    iExists -[((l, bs), xs)]. iSplitL.
    - iSplit; [|done]. rewrite tctx_val_val. iExists d'. iFrame "Hd'". iSplit.
      + iPureIntro. rewrite -ty_val_eq. by apply (syn_val_box_gen (𝔄:=sliceₛ 𝔄) ((l, bs), xs)).
      + rewrite /= ?own_blk_slice. iEval (rewrite ?own_blk_slice) in "Hown". iFrame.
    - iApply (proph_obs_impl with "Obs"). intros π' (_ & _ & Hpost). done.
  Qed.

  (** A thin raw pointer [rptr_ty MKThin] is a [ptr_ty]: the same MiniRust value [VPtr l]. *)
  Lemma tctx_ptr_to_rptr p E L :
    tctx_incl E L +[p ◁ᵥ ptr_ty] +[p ◁ᵥ rptr_ty MKThin] (λ post '-[l], post -[(l, PMThin)]).
  Proof.
    split; [by intros ??? [? []]|].
    iIntros (G tid [l []] mask post ?) "_ _ _ _ _ _ $ [T _] Obs".
    iDestruct (tctx_val_elim with "T") as (v Hp w d [-> Hw]) "[⧖ _]".
    rewrite -ty_val_eq /= in Hw. case_decide as Hl; [|done]. injection Hw as <-.
    iModIntro. iExists -[(l, PMThin)]. iFrame "Obs". iSplit; [|done].
    iApply (tctx_val_intro with "⧖ [-]"); [done| |]. { rewrite -ty_val_eq. by apply syn_val_rptr. }
    done.
  Qed.

  Lemma tctx_rptr_to_ptr p E L :
    tctx_incl E L +[p ◁ᵥ rptr_ty MKThin] +[p ◁ᵥ ptr_ty] (λ post '-[x], post -[x.1]).
  Proof.
    split; [by intros ??? [? []]|].
    iIntros (G tid [[l pm] []] mask post ?) "_ _ _ _ _ _ $ [T _] Obs".
    iDestruct (tctx_val_elim with "T") as (v Hp w d [-> Hw]) "[⧖ _]".
    rewrite -ty_val_eq in Hw. apply syn_val_rptr in Hw as (Hk & -> & Hl & _).
    iModIntro. iExists -[l]. iSplitR "Obs"; [iSplit; [|done]|done].
    iApply (tctx_val_intro with "⧖ [-]"); [done| |done]. rewrite -ty_val_eq /=. rewrite decide_True //. destruct pm; [done|by simpl in Hk..].
  Qed.

  (** A fat raw pointer and a shared borrow of the permission of a slice at its address and
      of its length give a shared reference to the slice ([typed_pptr_borrow] for slices). *)
  Lemma typed_pptr_borrow_slice {𝔄} κ (ptr perm_ref : path) (ty : type 𝔄) E L I :
    typed_instr E L I +[ptr ◁ᵥ rptr_ty MKLen; perm_ref ◁ᵥ &shr{κ} (points_to_ty (slice_ty ty))]
      (PPtrBorrow [ptr; perm_ref]) (λ v, +[v ◁ᵥ &shr{κ} (slice_ty ty)])
      (λ post '-[(l, pm); (cl, ((l', _), xs))], λ mask π,
        l = l' ∧ pm = PMLen (length xs) ∧ post -[(l, xs)] mask π).
  Proof.
    iIntros (tid postπ mask iκs [[l pm] [[c [[l' bs] xs]] []]]) "#LFT #LCNT #TIME #PROPH #UNIQ #E $ $ (Hptr & Hperm & _) #Obs".
    iDestruct (tctx_val_elim with "Hptr") as (vp Hp w d [-> Hw]) "[_ _]".
    rewrite -ty_val_eq in Hw. apply syn_val_rptr in Hw as (Hk & -> & Hl & Hn).
    iDestruct (tctx_val_elim with "Hperm") as (vq Hq w' d' [-> _]) "[#Hd' Hshr]".
    iMod (proph_obs_sat with "PROPH Obs") as %(π & <- & -> & _); [done|].
    rewrite /PPtrBorrow.
    wp_bind ptr. iApply wp_wand; [by iApply wp_eval_path|]. iIntros (? ->).
    wp_bind perm_ref. iApply wp_wand; [by iApply wp_eval_path|]. iIntros (? ->).
    iApply wp_fupd.
    iApply (wp_persistent_time_receipt with "TIME Hd'"); [done|].
    iIntros "£ #Hd''".
    destruct d' as [|d']; [done|].
    iDestruct "Hshr" as "(_ & _ & _ & %Hvr' & #Vp & #Hshr0)". simpl.
    iDestruct (lc_weaken 1 with "£") as "£"; [rewrite /advance_credits; lia|].
    iMod (lc_fupd_elim_later with "£ Hshr0") as "Hshr1".
    destruct d' as [|d'']; [done|].
    iDestruct "Hshr1" as "[#Hpt #Hshr]".
    wp_rec. iModIntro.
    iExists -[(l, xs)]. iSplitL.
    - iSplit; [|done]. rewrite tctx_val_val. iExists (S (S (S d''))).
      iSplit.
      { iPureIntro. rewrite -ty_val_eq. apply syn_val_at_thin_ptr_gen. done. }
      iFrame "Hd''". simpl. iSplit; [done|]. iFrame "Vp". iSplit.
      + rewrite /shr_ty_own. iApply (vbytes_grd_later_mono with "Hpt"). lia.
      + iApply (ty_shr_depth_mono (slice_ty ty) with "Hshr"); lia.
    - iApply (proph_obs_impl with "Obs"). by intros π' (_ & _ & Hpost).
  Qed.

  (** A fat raw pointer and a unique borrow of the permission of a slice at its address and
      of its length give a unique borrow of the slice ([typed_pptr_borrow_mut] for slices):
      the final value of the slice has the length of its current value (the fixed length of
      the body of the new borrow), so it gives back a permission of the same block. *)
  Lemma typed_pptr_borrow_mut_slice {𝔄} κ (ptr perm_ref : path) (ty : type 𝔄) E L I :
    lctx_lft_alive E L κ →
    typed_instr E L I +[ptr ◁ᵥ rptr_ty MKLen; perm_ref ◁ᵥ &uniq{κ} (points_to_ty (slice_ty ty))]
      (PPtrMutBorrow [ptr; perm_ref]) (λ v, +[v ◁ᵥ &uniq{κ} (slice_ty ty)])
      (λ post '-[(l, pm); bor], λ mask π, let '(cl, ((l', _), xs), ξi, d, g, idx) := bor in
        l = l' ∧ pm = PMLen (length xs) ∧ ty_vvalid (slice_ty ty) l xs ∧
        ∀ bor': ~~(uniq_borₛ (sliceₛ 𝔄)), uniq_bor_current bor' = xs → uniq_bor_thin_ptr bor' = l →
        uniq_bor_future bor π = ((l, uniq_bor_fbytes bor' π), uniq_bor_future bor' π) →
        post -[bor'] mask π).
  Proof.
    iIntros (Alv tid postπ mask iκs [[l pm] [u []]]) "#LFT #LCNT #TIME #PROPH #UNIQ #E L $ (Hptr & Hperm & _) #Obs".
    iDestruct (Alv with "LCNT L E") as "#Alv".
    destruct u as [[[[[c [[l' bs] x]] ξi] d] g] ξidx].
    iDestruct (tctx_val_elim with "Hptr") as (vp Hp w d0 [-> Hw]) "[_ _]".
    rewrite -ty_val_eq in Hw. apply syn_val_rptr in Hw as (Hk & -> & Hl & Hn).
    iDestruct (tctx_val_elim with "Hperm") as (vq Hq w' d'' [-> _]) "[#Hd' Huniq]".
    iDestruct "Huniq" as "(#Incl & _ & _ & %Hineq & UniqBody)".
    rewrite /PPtrMutBorrow.
    wp_bind ptr. iApply wp_wand; [by iApply wp_eval_path|]. iIntros (? ->).
    wp_bind perm_ref. iApply wp_wand; [by iApply wp_eval_path|]. iIntros (? ->).
    iApply wp_fupd.
    iApply (wp_cumulative_time_receipt2 with "TIME"); [trivial |]; iIntros "⧗".
    iMod (proph_obs_sat with "PROPH Obs") as "(% & <- & -> & %Hvr' & _)" => //.
    1: solve_ndisj.
    wp_rec.

    iMod (llctx_interp_make_guarded with "L") as (γ) "[H1 [H2 [#Ghalf #Halfback]]]". { solve_ndisj. }
    iDestruct (guards_transitive with "Ghalf Alv") as "HguardsK".
    change 2 with (1 + 1).
    iDestruct "⧗" as "(⧗ & ⧗')".
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗ Hd'") as "(Hd'' & £)"; [trivial|..].
    iDestruct (lc_weaken (1 + 1) with "£") as "[£1' £f]"; [rewrite /advance_credits; nia|].

    iMod (uniq_body_transform_bytes (points_to_ty (slice_ty ty)) (slice_ty ty) ((l, bs), x) x d g ξi ξidx κ tid c l _ _
      (λ (y: ~~(sliceₛ 𝔄)) fbs, (((l, fbs), y) : ~~(trackedₛ (boxₛ (sliceₛ 𝔄)))))
      (λ (v: sliceₛ 𝔄) fbs, (((l, fbs), v) : trackedₛ (boxₛ (sliceₛ 𝔄)))) (λ _, []) (λ d g, (S d, g))
      (λ fbs fw' fw, rfbytes_at (slice_ty ty) (syn_pmeta x) l fw' fbs ∗ ⌜fw = FVTuple []⌝)%I (vptr_ok l x)
      with "LFT PROPH UNIQ Incl [] [⧗' £1'] HguardsK H1 £f [UniqBody]") as (ζi ζidx) "(#Vp & #Obs2 & UniqBody & H1)".
    { by exists snd. }
    { done. }
    { set_solver. }
    { intros ???. done. }
    { iApply guards_refl. }
    { iIntros "[gho _]".
      iMod (lc_fupd_elim_later with "£1' gho") as "gho".
      destruct d as [|d]; [done|].
      iDestruct "gho" as "[pt [(free & %Hfv & #Vp) gho]]".
      iModIntro. iFrame "Vp".
      iDestruct (ty_gho_own_depth_mono _ _ _ (S d) g with "gho") as "[gho _]". { lia. } { lia. }
      iFrame "gho". rewrite /rbytes /=. iSplitL "pt"; [by iApply vbytes_frz_own|]. iSplitL "⧗'".
      { iIntros (d2 g2) "⧖2".
        iMod (cumulative_persistent_time_receipt with "TIME ⧗' ⧖2") as "#⧖2'".
        { rewrite /lazyE. solve_ndisj. }
        iModIntro. iApply (persistent_time_receipt_mono with "⧖2'"). simpl. lia. }
      iSplitR.
      { iIntros (fw' fbs') "B". iModIntro. iExists (FVTuple []). iSplitR "B".
        - iExists ((l, bs), x). iSplit; [done|]. iSplit; [done|]. simpl.
          iApply (vbytes_own_zst (points_to_ty (slice_ty ty)) _ ((l, bs), x)); [by rewrite ty_vsize_sized|].
          rewrite -/(rbytes _ _ _) rbytes_sized /cbytes bytes_own_zst_true //.
        - by iFrame "B". }
      iIntros (x2 fbs2 d2 g2 fw' fw Hx2 _) "[B ->] gho". iModIntro. iSplit; [done|].
      rewrite (rfbytes_at_vbytes_frz (slice_ty ty) _ l x2 fw' fbs2 Hx2). iDestruct "B" as "[%Hpm B]".
      rewrite /= (own_blk_pmeta _ (slice_ty ty) x2 x) // (own_al_pmeta (slice_ty ty) x2 x) // (ty_vsize_pmeta (slice_ty ty) x2 x) // (ty_vvalid_pmeta (slice_ty ty) _ x2 x) // (vptr_ok_pmeta (𝔄:=sliceₛ 𝔄) l x2 x) //.
      by iFrame "free gho B Vp". }
    { iApply (uniq_body_thin_ptr with "UniqBody"). intros ??. by apply vbytes_frz_zst_thin_ptr. }
    iDestruct ("Halfback" with "H1 H2") as "X".
    iMod (fupd_mask_mono with "X") as "L". { set_solver. }
    iModIntro.
    iExists -[(l, x, ζi, d, g, ζidx)].
    iFrame "L". iSplit.
    - iSplit; [|done]. rewrite tctx_val_val. iExists _. iFrame "Hd''".
      iSplit.
      { iPureIntro. rewrite -ty_val_eq. apply syn_val_uniq_bor_gen.
        move: Hvr'. rewrite slice_ty_vvalid /=. intros [? ?]. split; [done|]. done. }
      iFrame "Incl UniqBody Vp". iPureIntro. split; [done|lia].
    - iCombine "Obs Obs2" as "Obs3".
      iApply (proph_obs_impl with "Obs3"). intros π [(_ & _ & _ & Ha) Hb].
      apply Ha; [done|done|]. rewrite /uniq_bor_future /uniq_bor_fbytes /=. by rewrite Hb.
  Qed.
End rptr_rules.
