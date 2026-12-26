From lrust.typing Require Export type tracked unit own shr_bor uniq_bor value_ctx.
From lrust.typing Require Import uniq_util type_context programs ghost.
From guarding Require Import guard tactics.
From lrust.lifetime Require Import lifetime_full.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅: syn_type.

(** * Verus-style raw pointers ([PPtr]) and their permissions ([PointsTo])

A [PPtr] is a MiniRust pointer value ([ptr_ty]). Its permission [points_to_ty ty] is a
tracked box ([tracked_ty (own_ty (ty_bsize ty) ty)]): a ghost value (the empty tuple) that
owns the bytes of the pointee. Its model is that of the box, [((l, bs), x)]: the location,
the fancy bytes of the pointee and its value. The operations take and return MiniRust
values ([◁ᵥ]):
- [typed_pptr_to_own]: a pointer and its permission give a box (at the same bytes);
- [typed_pptr_from_own]: a box gives a pointer (the box's pointer value itself) and its
  permission;
- [typed_pptr_borrow], [typed_pptr_borrow_mut]: a pointer and a shared/unique borrow of
  its permission give a shared/unique borrow of the pointee. The final value of a unique
  borrow of the permission is the location, the final bytes ([uniq_bor_fbytes]) and the
  final value of the new borrow. The new reference needs the validity of the addresses of
  the pointee ([ptr_valid_range]): a permission records it (in the ownership, the
  persistent and the sharing predicates of the box), but a unique borrow of it does not
  expose it, so [typed_pptr_borrow_mut] has it as a precondition. *)

Section ptr.
  Context `{!typeG Σ}.

  Program Definition ptr_ty : type thin_ptrₛ := {|
    pt_gho (l: ~~thin_ptrₛ) _ := True%I ;
  |}%I.
  Next Obligation. move=> *. trivial. Qed.
  Next Obligation. done. Qed.
  Next Obligation. done. Qed.
  Next Obligation. intros. iIntros "_ _ !%". rewrite /syn_mty /= ?/ptr_mty. by destruct v. Qed.

  Global Instance ptr_ghost_trivial: GhostTrivial ptr_ty.
  Proof. intros ????. done. Qed.

  Global Instance ptr_copy: Copy ptr_ty.
  Proof.
    split. - apply _. - typeclasses eauto.
    - intros. by apply copy_shr_st.
  Qed.

  Global Instance ptr_send: Send ptr_ty.
  Proof. done. Qed.

  Lemma ptr_resolve E L : resolve E L ptr_ty (const (const True)).
  Proof. apply resolve_just. Qed.
End ptr.

Section points_to.
  Context `{!typeG Σ}.

  Definition points_to_ty {𝔄} (ty: type 𝔄) := tracked_ty (own_ty (ty_bsize ty) ty).

  (** The exact bytes of a zero-sized value of alignment 1 (a permission) do not depend on the
      location. *)
  Lemma vbytes_frz_zst_thin_ptr {𝔄} `{!Sized 𝔄} (ty: type 𝔄) l l' x fbs :
    ty_bsize ty = 0 → ty_align ty = 1 → is_Some (ty.(ty_val) x) →
    vbytes_frz ty l x fbs ⊣⊢ vbytes_frz ty l' x fbs.
  Proof.
    intros Hz Ha [v Hv]. have Hfv := ty_fval_val' ty x v Hv.
    iSplit; iIntros "B"; iDestruct (vbytes_frz_length with "B") as %Hl;
      rewrite ty_vsize_sized Hz in Hl; destruct fbs; try done;
      iDestruct "B" as "(_ & %R & %fv & _ & %HR & _)";
      destruct HR as (? & ? & Hfv'); rewrite Hfv in Hfv'; injection Hfv' as <-;
      (iSplit; [iPureIntro; rewrite ty_vmty_sized; change (mty_align (ty_mty ty)) with (ty_align ty);
        rewrite Ha; apply thin_ptr_aligned_1|]);
      iExists R, (fv_lift v); rewrite /gfbytes /=; (iSplit; [done|]); (iSplit; [done|]);
      by rewrite fv_top_lift gcells_lift_iff.
  Qed.

  Global Instance points_to_ne {𝔄} : NonExpansive (@points_to_ty 𝔄).
  Proof.
    rewrite /points_to_ty /ty_bsize. move => m ty1 ty2 Eq.
    rewrite (ty_mty_same ty1 ty2). by do 2 f_equiv.
  Qed.

  Global Instance points_to_send {𝔄} (ty: type 𝔄) : Send ty → Send (points_to_ty ty).
  Proof. exact _. Qed.

  Global Instance points_to_sync {𝔄} (ty: type 𝔄) : Sync ty → Sync (points_to_ty ty).
  Proof. exact _. Qed.

End points_to.

Section typing.
  Context `{!typeG Σ}.

  Definition PPtr2Own : val := (λ: ["ptr"; "perm"], "ptr")%V.

  Lemma typed_pptr_to_own {𝔄} `{!Sized 𝔄} (perm ptr : path) (ty : type 𝔄) E L I :
    typed_instr E L I +[ptr ◁ᵥ ptr_ty; perm ◁ᵥ points_to_ty ty] (PPtr2Own [ptr; perm])
      (λ v, +[v ◁ᵥ own_ty (ty_bsize ty) ty])
      (λ post '-[l; ((l', bs), x)], λ mask π, l = l' ∧ post -[((l, bs), x)] mask π).
  Proof.
    iIntros (tid postπ mask iκs [l [[[l' bs] x] []]]) "#LFT #LCNT #TIME #PROPH UNIQ E $ $ (Hptr & Hperm & _) #Obs".
    iDestruct (tctx_val_elim with "Hptr") as (vp Hp w d [-> Hw]) "[_ _]". inv_ptr_val Hw.
    iDestruct (tctx_val_elim with "Hperm") as (vq Hq w' d' [-> _]) "[#Hd' Hown]".
    iMod (proph_obs_sat with "PROPH Obs") as "(% & <- & _)" => //.
    rewrite /PPtr2Own.
    wp_bind ptr. iApply wp_wand; [by iApply wp_eval_path|]. iIntros (? ->).
    wp_bind perm. iApply wp_wand; [by iApply wp_eval_path|]. iIntros (? ->).
    wp_rec.
    iExists -[((l, bs), x)]. iSplitL.
    - iSplit; [|done]. rewrite tctx_val_val. iExists d'.
      iDestruct (own_ty_val_valid (ty_bsize ty) ty ((l, bs), x) with "Hown") as %?.
      iFrame "Hd' Hown". done.
    - iApply (proph_obs_impl with "Obs"). intros π' [_ Hpost]. done.
  Qed.

  (** The pointer of the box is the [PPtr]; the operation itself is a no-op that returns
      the (ghost) permission. *)
  Notation PPtrFromOwn := GhostOp (only parsing).

  Lemma typed_pptr_from_own {𝔄} `{!Sized 𝔄} (p : path) (ty : type 𝔄) E L I :
    typed_instr E L I +[p ◁ᵥ own_ty (ty_bsize ty) ty] PPtrFromOwn
      (λ v, +[p ◁ᵥ ptr_ty; v ◁ᵥ points_to_ty ty])
      (λ post '-[((l, bs), x)], λ mask π, post -[l; ((l, bs), x)] mask π).
  Proof.
    iIntros (tid postπ mask iκs [[[l bs] x] []]) "#LFT #LCNT #TIME #PROPH UNIQ E $ $ [Hp _] #Obs".
    iDestruct (tctx_val_elim with "Hp") as (vp Hp w d [-> Hw]) "[#Hd Hown]". inv_ptr_val Hw.
    iApply wp_ghost_op. iIntros "!> !>". iExists -[l; ((l, bs), x)]. iSplitL.
    - iSplitR; [|iSplitL; [|done]].
      + iExists _. iSplit; [done|].
        rewrite -(val_own_intro_sep _ _ _ _ (VPtr l) d);
          [|done|by eapply syn_val_thin_ptr_valid].
        by iFrame "Hd".
      + rewrite tctx_val_val. iExists d. by iFrame "Hd Hown".
    - iApply (proph_obs_impl with "Obs"). intros π' Hpost. apply Hpost.
  Qed.

  Definition PPtrBorrow : val := (λ: ["ptr"; "perm_ref"], "ptr")%V.

  Lemma typed_pptr_borrow {𝔄} `{!Sized 𝔄} κ (ptr perm_ref : path) (ty : type 𝔄) E L I :
    typed_instr E L I +[ptr ◁ᵥ ptr_ty; perm_ref ◁ᵥ &shr{κ} (points_to_ty ty)]
      (PPtrBorrow [ptr; perm_ref]) (λ v, +[v ◁ᵥ &shr{κ} ty])
      (λ post '-[l; (cl, ((l', _), x))], λ mask π, l = l' ∧ post -[(l, x)] mask π).
  Proof.
    iIntros (tid postπ mask iκs [l [[c [[l' bs] x]] []]]) "#LFT #LCNT #TIME #PROPH #UNIQ #E $ $ (Hptr & Hperm & _) #Obs".
    iDestruct (tctx_val_elim with "Hptr") as (vp Hp w d [-> Hw]) "[_ _]". inv_ptr_val Hw.
    iDestruct (tctx_val_elim with "Hperm") as (vq Hq w' d' [-> _]) "[#Hd' Hshr]".
    iMod (proph_obs_sat with "PROPH Obs") as "(% & <- & _)" => //.
    rewrite /PPtrBorrow.
    wp_bind ptr. iApply wp_wand; [by iApply wp_eval_path|]. iIntros (? ->).
    wp_bind perm_ref. iApply wp_wand; [by iApply wp_eval_path|]. iIntros (? ->).
    iApply wp_fupd.
    iApply (wp_persistent_time_receipt with "TIME Hd'"); [done|].
    iIntros "£ #Hd''".
    destruct d' as [|d']; [done|].
    iDestruct "Hshr" as "(_ & _ & _ & %Hvr' & #Vp & #Hshr0)". simpl.
    rewrite ty_vvalid_sized in Hvr'.
    iDestruct (lc_weaken 1 with "£") as "£"; [rewrite /advance_credits; lia|].
    iMod (lc_fupd_elim_later with "£ Hshr0") as "Hshr1".
    destruct d' as [|d'']; [done|].
    iDestruct "Hshr1" as "[#Hpt #Hshr]".
    wp_rec. iModIntro.
    iExists -[(l, x)]. iSplitL.
    - iSplit; [|done]. rewrite tctx_val_val. iExists (S (S (S d''))).
      iSplit; [iPureIntro; by eapply syn_val_at_thin_ptr_valid|].
      iFrame "Hd'' Vp". simpl. iSplit; [by rewrite ty_vvalid_sized|]. iSplit.
      + rewrite /shr_ty_own. iApply (vbytes_grd_later_mono with "Hpt"). lia.
      + iApply (ty_shr_depth_mono with "Hshr"); lia.
    - iApply (proph_obs_impl with "Obs"). by intros π' [_ Hpost].
  Qed.

  Definition PPtrMutBorrow : val := (λ: ["ptr"; "perm_ref"], "ptr")%V.

  Lemma typed_pptr_borrow_mut {𝔄} `{!Sized 𝔄} κ (ptr perm_ref : path) (ty : type 𝔄) E L I :
    lctx_lft_alive E L κ →
    typed_instr E L I +[ptr ◁ᵥ ptr_ty; perm_ref ◁ᵥ &uniq{κ} (points_to_ty ty)]
      (PPtrMutBorrow [ptr; perm_ref]) (λ v, +[v ◁ᵥ &uniq{κ} ty])
      (λ post '-[l; bor], λ mask π, let '(cl, ((l', _), x), ξi, d, g, idx) := bor in l = l' ∧
        ptr_valid_range l (syn_bsize 𝔄) ∧
        ∀ bor', uniq_bor_current bor' = x → uniq_bor_thin_ptr bor' = l →
        uniq_bor_future bor π = ((l, uniq_bor_fbytes bor' π), uniq_bor_future bor' π) →
        post -[bor'] mask π).
  Proof.
    iIntros (Alv tid postπ mask iκs [l [u []]]) "#LFT #LCNT #TIME #PROPH #UNIQ #E L $ (Hptr & Hperm & _) #Obs".
    iDestruct (Alv with "LCNT L E") as "#Alv".
    destruct u as [[[[[c [[l' bs] x]] ξi] d] g] ξidx].
    iDestruct (tctx_val_elim with "Hptr") as (vp Hp w d0 [-> Hw]) "[_ _]". inv_ptr_val Hw.
    iDestruct (tctx_val_elim with "Hperm") as (vq Hq w' d'' [-> _]) "[#Hd' Huniq]".
    iDestruct "Huniq" as "(#Incl & _ & _ & %Hineq & UniqBody)".
    rewrite /PPtrMutBorrow.
    wp_bind ptr. iApply wp_wand; [by iApply wp_eval_path|]. iIntros (? ->).
    wp_bind perm_ref. iApply wp_wand; [by iApply wp_eval_path|]. iIntros (? ->).
    iApply wp_fupd.
    iApply (wp_cumulative_time_receipt2 with "TIME"); [trivial |]; iIntros "⧗".
    iMod (proph_obs_sat with "PROPH Obs") as "(% & <- & %Hvr' & _)" => //.
    1: solve_ndisj.
    wp_rec.

    iMod (llctx_interp_make_guarded with "L") as (γ) "[H1 [H2 [#Ghalf #Halfback]]]". { solve_ndisj. }
    iDestruct (guards_transitive with "Ghalf Alv") as "HguardsK".
    change 2 with (1 + 1).
    iDestruct "⧗" as "(⧗ & ⧗')".
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗ Hd'") as "(Hd'' & £)"; [trivial|..].
    iDestruct (lc_weaken (1 + 1) with "£") as "[£1' £f]"; [rewrite /advance_credits; nia|].

    iMod (uniq_body_transform_bytes (points_to_ty ty) ty ((l, bs), x) x d g ξi ξidx κ tid c l _ _
      (λ (y: ~~𝔄) fbs, (((l, fbs), y) : ~~(trackedₛ (boxₛ 𝔄))))
      (λ (v: 𝔄) fbs, (((l, fbs), v) : trackedₛ (boxₛ 𝔄))) (λ _, []) (λ d g, (S d, g))
      (λ fbs fw' fw, rfbytes_at ty (syn_pmeta x) l fw' fbs ∗ ⌜fw = FVTuple []⌝)%I (vptr_ok l x)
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
          iApply (vbytes_own_zst (points_to_ty ty) _ ((l, bs), x)); [by rewrite ty_vsize_sized|].
          rewrite -/(rbytes _ _ _) rbytes_sized /cbytes bytes_own_zst_true //.
        - by iFrame "B". }
      iIntros (x2 fbs2 d2 g2 fw' fw Hx2 _) "[B ->] gho". iModIntro. iSplit; [done|].
      rewrite (rfbytes_at_vbytes_frz ty _ l x2 fw' fbs2 Hx2). iDestruct "B" as "[_ B]".
      rewrite /= ?own_blk_sized ?own_al_sized !ty_vsize_sized !ty_vvalid_sized (vptr_ok_sized_eq l x2 x).
      iFrame "free gho B Vp". iPureIntro. by rewrite ty_vvalid_sized in Hfv. }
    { iApply (uniq_body_thin_ptr with "UniqBody"). intros ??. by apply vbytes_frz_zst_thin_ptr. }
    iDestruct ("Halfback" with "H1 H2") as "X".
    iMod (fupd_mask_mono with "X") as "L". { set_solver. }
    iModIntro.
    iExists -[(l, x, ζi, d, g, ζidx)].
    iFrame "L". iSplit.
    - iSplit; [|done]. rewrite tctx_val_val. iExists _. iFrame "Hd''".
      iSplit; [iPureIntro; by eapply syn_val_uniq_bor_valid|]. iFrame "Incl UniqBody Vp".
      iPureIntro. split; [by rewrite ty_vvalid_sized ty_bsize_eq|lia].
    - iCombine "Obs Obs2" as "Obs3".
      iApply (proph_obs_impl with "Obs3"). intros π [[_ [_ Ha]] Hb].
      apply Ha; [done|done|]. rewrite /uniq_bor_future /uniq_bor_fbytes /=. by rewrite Hb.
  Qed.

End typing.

Global Hint Resolve ptr_resolve : lrust_typing.
