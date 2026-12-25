From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export type.
From lrust.typing Require Import programs type_context lft_contexts uniq_util uniq_bor own shr_bor bytes_layout value_ctx gmb_cells uninit freeable_util.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

(** * Allocation and subtyping on bytes

  - [type_new_bytes_instr], [type_new_bytes]: [(Alloc #n #a)] gives a box of bytes of
    [n] uninitialized bytes aligned to [a], [v ◁ᵥ own_ty n (↯{a} n)] (a pointer value);
    it is then initialized with a typed [Store] (a strong update of the leaf [↯{a} n] by a
    value of the same size and alignment, [type_write_place_instr] of
    [typing/place_write.v]).
  - Subtyping: [type_incl ty ty' f] ([typing/type.v]) relates the ownership and sharing
    and requires [f] to preserve the (fancy) byte representations ([syn_bincl]): the
    parents own bytes, so a box, a unique borrow or a shared reference can be retyped only
    if the bytes of its referent represent the value at the new type too. Rules:
    [own_ty_subtype], [shr_ty_subtype], [uniq_ty_subtype], and
    [tctx_subtype_val] for MiniRust values (which needs the MiniRust types to agree up to
    their pointer types and the fancy values to agree, as for pointers). *)

Implicit Type 𝔄 𝔅: syn_type.

(** * Allocation *)

Section bnew.
  Context `{!typeG Σ}.

  Lemma uninit_bytes n a (junk: ~~ (uninitₛ n a)) bs :
    length bs = n → ty_bytes (↯{a} n) junk bs.
  Proof.
    intros Hlen. exists (VTuple []). split; [done|].
    rewrite -(ty_mty_eq (↯{a} n)) /= decide_True //.
  Qed.

  Lemma uninit_aligned n a l : thin_ptr_aligned l a → thin_ptr_aligned l (ty_align (↯{a} n)).
  Proof.
    intros Hal. rewrite ty_align_eq /syn_align /=.
    destruct (uninit_align_cases n a) as [->| ->]; [done|apply thin_ptr_aligned_1].
  Qed.

  (** [n] bytes aligned to [a]; the alignment must divide the size, so that it is the
      alignment of the type [↯{a} n] of the box, with which the block is freed. *)
  Lemma type_new_bytes_instr (n a: nat) E L I :
    (0 < n)%nat → int_in_range isize n → is_pow2 a → Nat.divide a n →
    typed_instr E L I +[] (Alloc #n #a) (λ v, +[v ◁ᵥ own_ty n (↯{a} n)])
      (λ post _ mask π, ∀ l junk, post -[((l, replicate n (inr Uninit)), junk)] mask π).
  Proof.
    iIntros (Hn Hni Ha Hd tid post mask iκs []) "_ _ #TIME _ _ _ $$ _ Obs". have ? := is_pow2_pos _ Ha.
    iMod persistent_time_receipt_0 as "⧖".
    iApply wp_fupd.
    iApply (wp_persistent_time_receipt with "TIME ⧖"); [solve_ndisj|].
    iIntros "_ #⧖1".
    wp_bind (Alloc _ _). iApply (wp_alloc_bytes with "[//]"); [lia|done|by rewrite Nat2Z.id|lia|].
    iIntros "!>" (l sz) "(%Hsz & %Hal & %Hvr & Fr & #Halg & Hbs)". have ?: sz = n by lia. subst sz.
    rewrite Nat2Z.id in Hal. iModIntro.
    set junk := (() : ~~ (uninitₛ n a)).
    iExists -[((l, replicate n (inr Uninit)), junk)]. iSplitR "Obs".
    - iSplit; [|done]. rewrite tctx_val_val. iExists 1%nat.
      iSplit; [iPureIntro; by eapply (syn_val_box_valid (𝔄:=uninitₛ n a) ((l, replicate n (inr Uninit)), junk))|].
      iFrame "⧖1".
      rewrite /= /by_succ vbytes_frz_sized ?own_blk_sized ?own_al_sized ty_vsize_sized ty_vvalid_sized. iSplitL "Hbs".
      + have Hb : ty_bytes (↯{a} n) junk (replicate n Uninit).
        { apply uninit_bytes. by rewrite length_replicate. }
        have Hb' := Hb. destruct Hb' as (v & Hv & _).
        iApply (bytes_frz_plain _ _ _ v); [done|]. rewrite !fmap_replicate /=. iFrame "Hbs".
        iPureIntro. split_and!; [by rewrite ?fmap_replicate|done|by apply uninit_aligned].
      + iSplitL "Fr"; [|iNext; by rewrite /syn_vtable_own /=].
        rewrite freeable_sz_full. iSplitL "Fr".
        { iLeft. iFrame "Fr". rewrite ty_align_eq /syn_align /= uninit_align_divide // Nat2Z.id //. }
        iSplit; [done|]. rewrite vptr_ok_sized // /syn_align /= uninit_align_divide //.
    - iApply (proph_obs_impl with "Obs")=> π Hπ. apply Hπ.
  Qed.

  Lemma type_new_bytes {𝔄l 𝔅}
 (n a: nat) x e tr E L (I: invctx) (C: cctx 𝔅) (T: tctx 𝔄l) :
    Closed (x :b: []) e → (0 < n)%nat → is_pow2 a → int_in_range isize n → Nat.divide a n →
    (∀v: val, typed_body E L I C (v ◁ᵥ own_ty n (↯{a} n) +:: T) (subst' x v e) tr) -∗
    typed_body E L I C T (let: x := (Alloc #n #a) in e)
      (λ post al mask π, forall l junk, tr post (((l, replicate n (inr Uninit)), junk) -:: al) mask π).
  Proof.
    iIntros. iApply type_let.
    - by apply type_new_bytes_instr.
    - solve_typing.
    - instantiate (1 := tr). done.
    - done.
  Qed.
End bnew.

(** * Subtyping *)

Section subtype.
  Context `{!typeG Σ}.

  Lemma bytes_frz_bincl {𝔄 𝔅} (ty: type 𝔄) (ty': type 𝔅) (f: 𝔄 →ₛ 𝔅) l x fbs :
    syn_bincl f → bytes_frz ty l x fbs ⊣⊢ bytes_frz ty' l (f ~~$ₛ x) fbs.
  Proof.
    intros (_ & Hb & Hc & Ha & _). apply bytes_frz_iff; [by rewrite !ty_align_eq|..].
    - intros. rewrite !ty_fbytes_syn. apply Hb.
    - intros R fv fv' Hfb Hx Hx'. rewrite -!ty_fval_eq in Hx Hx'. rewrite -!ty_mty_eq.
      rewrite ty_fbytes_syn in Hfb. by eapply Hc.
  Qed.

  Lemma bytes_grd_bincl {𝔄 𝔅} G E n (ty: type 𝔄) (ty': type 𝔅) (f: 𝔄 →ₛ 𝔅) l x :
    syn_bincl f → bytes_grd G E n ty l x ⊣⊢ bytes_grd G E n ty' l (f ~~$ₛ x).
  Proof.
    intros Hb. apply bytes_grd_iff; [rewrite !ty_bsize_eq; apply Hb|]=> fbs. by apply bytes_frz_bincl.
  Qed.

  (** ** Boxes of bytes *)

  Lemma own_ty_type_incl {𝔄 𝔅} `{!Sized 𝔄, !Sized 𝔅} n (f: 𝔄 →ₛ 𝔅) ty ty' :
    type_incl ty ty' f -∗ type_incl (own_ty n ty) (own_ty n ty') (box_mapₛ f).
  Proof.
    iIntros "(%Hb & #Incl & #InOwn & #InOwnPers & #InShr)".
    have Hsz : ty_bsize ty = ty_bsize ty' by rewrite !ty_bsize_eq; apply Hb.
    iSplit; [iPureIntro; apply syn_bincl_box_map, syn_pmeta_pres_sized|].
    iSplit; [done|].
    iSplit.
    { iIntros "!>" ([[l bs] x0] [|d] g tid) "Hown //=".
      rewrite !vbytes_frz_sized ?own_blk_sized ?own_al_sized !ty_vsize_sized !ty_vvalid_sized
        !vptr_ok_Sized !ty_align_eq (syn_bincl_align f Hb).
      iDestruct "Hown" as "(Hown & Hfree & Hgho)".
      iPoseProof ("InOwn" with "Hgho") as "(Hgho & Hwand)".
      rewrite (bytes_frz_bincl ty ty' f) // Hsz. iFrame.
      iIntros "(Hown & Hfree & Hgho)". rewrite -(bytes_frz_bincl ty ty' f) // -Hsz.
      iFrame. iNext. by iApply "Hwand". }
    iSplit.
    { iIntros "!>" ([[l bs] x0] [|d] g tid) "Hpers //=". rewrite !ty_vvalid_sized.
      rewrite !vptr_ok_Sized (syn_bincl_align f Hb).
      iDestruct "Hpers" as "([% %Hok] & Vp & Hpers)".
      iSplit; [iPureIntro; split; [by rewrite -Hsz|by apply (syn_vfbytes_ok_bincl f)]|].
      iFrame "Vp". by iApply "InOwnPers". }
    iIntros "!>" (κ [[l bs] x0] d g tid) "(% & Vp & Shr)". rewrite /= !ty_vvalid_sized in H |- *.
    rewrite !vptr_ok_Sized (syn_bincl_align f Hb).
    iSplit; [iPureIntro; by rewrite -Hsz|]. iFrame "Vp".
    destruct d as [|d]; [done|]. simpl. iNext. iDestruct "Shr" as "[Pt Shr]".
    rewrite !vbytes_grd_sized (bytes_grd_bincl _ _ _ ty ty' f) //. iFrame "Pt". by iApply "InShr".
  Qed.

  Lemma own_ty_subtype {𝔄 𝔅} `{!Sized 𝔄, !Sized 𝔅} E L n (f: 𝔄 →ₛ 𝔅) ty ty' :
    subtype E L ty ty' f → subtype E L (own_ty n ty) (own_ty n ty') (box_mapₛ f).
  Proof.
    move=> Sub. iIntros "L". iDestruct (Sub with "L") as "#Incl".
    iIntros "!> #E". iApply (own_ty_type_incl (𝔄:=𝔄) (𝔅:=𝔅)). by iApply "Incl".
  Qed.

  (** ** Shared references to bytes *)

  Lemma shr_ty_type_incl {𝔄 𝔅} `{!Sized 𝔄, !Sized 𝔅} κ κ' (f: 𝔄 →ₛ 𝔅) ty ty' :
    κ' ⊑ κ -∗ type_incl ty ty' f -∗ type_incl (&shr{κ} ty) (&shr{κ'} ty') (at_thin_ptr_mapₛ f).
  Proof.
    iIntros "#Incl (%Hb & #Incl2 & #Sub & #SubPers & #SubShr)".
    iApply (type_incl_simple_type _ _ _ (syn_bincl_at_thin_ptr_map f (syn_pmeta_pres_sized f))).
    - unfold ty_lfts, ty_of_st, st_lfts. by iApply lft_intersect_mono.
    - iModIntro. iIntros (x d g tid) "A". destruct x as [l x].
      destruct d as [|d]; [done|].
      rewrite /= /by_succ. iDestruct "A" as "(%Hv & #Vp & #Hpt & #Hshr)".
      rewrite !ty_vvalid_sized in Hv |- *. rewrite !shr_ty_own_sized.
      iSplit. { iPureIntro. destruct Hb as [Hs _]. rewrite /syn_bsize in Hs.
        rewrite /= /ty_bsize -!ty_mty_eq in Hv |- *. by rewrite -Hs. }
      iSplit. { rewrite !vptr_ok_Sized (syn_bincl_align f Hb). done. }
      iSplit.
      { rewrite /shr_ty_own -(bytes_grd_bincl _ _ _ ty ty' f) //.
        iApply (bytes_grd_trans_r with "Incl Hpt"). }
      iApply (ty_shr_lft_mono0 with "Incl"). iApply "SubShr". iFrame "Hshr".
  Qed.

  Lemma shr_ty_subtype {𝔄 𝔅} `{!Sized 𝔄, !Sized 𝔅} E L κ κ' (f: 𝔄 →ₛ 𝔅) ty ty' :
    lctx_lft_incl E L κ' κ → subtype E L ty ty' f →
    subtype E L (&shr{κ} ty) (&shr{κ'} ty') (at_thin_ptr_mapₛ f).
  Proof.
    move=> In Sub. iIntros "L". iDestruct (In with "L") as "#In".
    iDestruct (Sub with "L") as "#Sub". iIntros "!> #E".
    iApply (shr_ty_type_incl (𝔄:=𝔄) (𝔅:=𝔅)); by [iApply "In"|iApply "Sub"].
  Qed.

  (** ** Unique borrows of bytes (invariant in the referent) *)

  Lemma uniq_ty_subtype {𝔄} E L κ κ' (ty ty': type 𝔄) :
    lctx_lft_incl E L κ' κ → eqtype E L ty ty' idₛ idₛ →
    subtype E L (&uniq{κ} ty) (&uniq{κ'} ty') idₛ.
  Proof.
    move=> In.
    intros Eqt. rewrite <-eqtype_id_unfold in Eqt. iIntros "L".
    iDestruct (Eqt with "L") as "#Eqt". iDestruct (In with "L") as "#In". iIntros "!> #E".
    iDestruct ("Eqt" with "E") as "[[Lfts1 Lfts2][#EqOwn [#EqPers #EqShr]]]".
    iSpecialize ("In" with "E").
    iSplit; [iPureIntro; apply syn_bincl_id|].
    iSplit; [by iApply lft_intersect_mono|].
    iSplit. {
      iModIntro. iIntros (x d g tid) "[#Incl gho]".
      destruct x as [[[[[l x0] ξi] d'] g'] idx].
      iDestruct "gho" as "(%Hvr & #Vp & #Hineq & UniqBody)".
      iDestruct (uniq_body_pers_component_impl with "UniqBody") as "#Saved".
      iDestruct (incl_uniq_body ty ty' x0 ξi d' g' with "In [] EqOwn UniqBody") as "UniqBody".
      { iFrame "Lfts1 Lfts2". }
      iDestruct (guards_transitive with "In Incl") as "Incl'".
      iDestruct (guards_transitive with "Incl' Lfts1") as "Incl''".
      iFrame "UniqBody Incl'' Hineq Vp". iSplit; [by rewrite (ty_vvalid_same ty' ty)|].
      iIntros "(Hincl'' & _ & _ & Hineq'' & UniqBody)".
      iDestruct "UniqBody" as (κp' γ') "(_ & Tok & ⧗ & _)".
      iDestruct "Saved" as (κps) "[Inc P]".
      iSplitR; [iFrame "Incl"|]. iSplit; [done|].
      iExists κps, γ'. iFrame "∗#".
    }
    iSplit. {
      iModIntro. iIntros (x d g tid) "#Pers".
      destruct x as [[[[[l x0] ξi] d'] g'] idx].
      iDestruct "Pers" as "(%Hv & #Vp & A & C)".
      iSplit; [iPureIntro; by rewrite (ty_vvalid_same ty' ty)|]. iFrame "Vp".
      iSplitR; [iFrame "A"|].
      iApply (incl_uniq_body_pers_component with "In [] EqOwn C").
      iFrame "Lfts1 Lfts2".
    }
    iIntros "!>" (κ0 x d g tid) "Shr". destruct x as [[[[[l x0] ξi] d'] g'] idx]. simpl.
    iDestruct "Shr" as "(%Hv & $ & $ & Pt & Tok & Shr)".
    iSplit; [iPureIntro; by rewrite (ty_vvalid_same ty' ty)|].
    iAssert (κ0 ⊓ κ' ⊑ κ0 ⊓ κ)%I as "#Incl'".
    { iApply llftl_incl_glb; [iApply llftl_intersect_incl_l|].
      iApply llftl_incl_trans; [iApply llftl_intersect_incl_r|done]. }
    rewrite (vbytes_grd_same _ _ _ ty ty').
    iSplit; [iApply (vbytes_grd_trans_r with "Incl' Pt")|].
    iSplit; [iDestruct "Tok" as "[Tok|$]"; iLeft;
      iApply (guards_transitive_right with "Incl' Tok")|].
    iNext; iApply (ty_shr_lft_mono0 with "Incl'"); by iApply "EqShr".
  Qed.

  (** ** MiniRust values *)

  (** A value in transit at the MiniRust type of [𝔄] is one at that of [𝔅], along a
      byte-preserving map [f] that keeps its fancy value, if the two MiniRust types are equal
      up to their pointer types ([mty_erase]): the bytes and the cells of the value are the
      same ([syn_bincl]). *)
  Lemma val_cells_bincl {𝔄 𝔅} (f: 𝔄 →ₛ 𝔅) (x: ~~𝔄) fv w :
    syn_bincl f → mty_erase (syn_mty 𝔅) = mty_erase (syn_mty 𝔄) →
    syn_fval x = Some fv → syn_fval (f ~~$ₛ x) = Some fv →
    val_cells (syn_mty 𝔄) fv w -∗ val_cells (syn_mty 𝔅) fv w.
  Proof.
    rewrite /val_cells /gtransit.
    iIntros ((_ & Hbs & Hc & _) Hm Hx Hfx) "[[%Hwf %Hl] [%Hnd H]]".
    iSplit. { iPureIntro. split; [|done]. by rewrite -val_wf_erase Hm val_wf_erase. }
    iSplit; [done|]. iIntros (l' bs' Hd) "Hbs".
    have Hd' : decode_value (syn_mty 𝔄) bs' = Some w.
    { by rewrite -decode_value_erase -Hm decode_value_erase. }
    iMod ("H" with "[//] Hbs") as "(%R & Hfb & [%Hrep %HR] & C)".
    have Hlen := frepr_length _ _ _ _ HR Hrep.
    have Hfa : syn_fbytes R x (fb_mix (fv_fbytes (syn_mty 𝔄) fv) bs').
    { split; [by rewrite /syn_bsize|]. by exists fv. }
    destruct (proj1 (Hbs x R _) Hfa) as (_ & fv' & Hfx' & Hrep').
    rewrite Hfx in Hfx'. injection Hfx' as <-.
    have Hmc := Hc x R _ fv fv Hfa Hx Hfx.
    iModIntro. iApply (gcont_c_canon _ _ _ (fb_mix (fv_fbytes (syn_mty 𝔄) fv) bs') with "[Hfb C]").
    - apply syn_mty_wf.
    - rewrite (decode_value_length _ _ _ Hd) Hlen. by rewrite -mty_size_erase Hm mty_size_erase.
    - intros i b. apply fb_mix_lookup_inr.
    - iExists R. iFrame "Hfb". iSplit; [done|]. by rewrite !gcells_mcells -Hmc.
  Qed.

  (** A value of [ty] is a value of [ty'], if the MiniRust types agree up to their pointer
      types and the fancy values agree (e.g. pointers: boxes, references). The value may
      contain cells: they stay in transit. *)
  Lemma tctx_subtype_val {𝔄 𝔅 𝔄l} (ty: type 𝔄) (ty': type 𝔅) (f: 𝔄 →ₛ 𝔅) (T: tctx 𝔄l) p E L :
    subtype E L ty ty' f → mty_erase (ty_mty ty') = mty_erase (ty_mty ty) →
    (syn_bincl f → ∀ x, ty'.(ty_fval) (f ~~$ₛ x) = ty.(ty_fval) x) →
    tctx_incl E L (p ◁ᵥ ty +:: T) (p ◁ᵥ ty' +:: T)
      (λ post '(a -:: al), post (f ~~$ₛ a -:: al)).
  Proof.
    intros Sub Hm Hfv. split; [by intros ??? [??]|].
    iIntros (??[x wπl]???) "#LFT #LCNT _ _ E #L G /=[Tp T] Obs".
    iDestruct "Tp" as (v Hp w d fv [-> Hx]) "(Hc & ⧖ & Gho)".
    leaf_open "L" with "G" as "[L1 back]". { set_solver. }
    iDestruct (Sub with "L1 E") as "#(%Hb & _ & #InOwn & _)".
    iMod ("back" with "L1") as "G".
    iModIntro. iExists (f ~~$ₛ x -:: wπl). iFrame "G T".
    iSplitR "Obs".
    - iExists _. iSplit; [done|]. iExists w, d, fv. rewrite Hfv //. iFrame "⧖".
      iSplit; [done|]. iSplitL "Hc".
      { rewrite -!ty_mty_eq. iApply (val_cells_bincl f x with "Hc"); [done|by rewrite (ty_mty_eq ty) (ty_mty_eq ty')|
          by rewrite (ty_fval_eq ty)|by rewrite (ty_fval_eq ty') Hfv]. }
      iDestruct ("InOwn" with "Gho") as "[$ _]".
    - iApply (proph_obs_impl with "Obs"). intros. done.
  Qed.

  Lemma tctx_subtype_own_ty {𝔄 𝔅 𝔄l} `{!Sized 𝔄, !Sized 𝔅} n (ty: type 𝔄) (ty': type 𝔅) (f: 𝔄 →ₛ 𝔅)
      (T: tctx 𝔄l) p E L :
    subtype E L ty ty' f →
    tctx_incl E L (p ◁ᵥ own_ty n ty +:: T) (p ◁ᵥ own_ty n ty' +:: T)
      (λ post '(a -:: al), post (box_mapₛ f ~~$ₛ a -:: al)).
  Proof.
    intros. apply tctx_subtype_val; [by apply own_ty_subtype|by rewrite -!ty_mty_eq !syn_mty_box_sized|].
    intros _ [[??]?]. rewrite -!ty_fval_eq /= !syn_pmeta_sized //.
  Qed.

  Lemma tctx_subtype_shr_ty {𝔄 𝔅 𝔄l} `{!Sized 𝔄, !Sized 𝔅} κ κ' (ty: type 𝔄) (ty': type 𝔅) (f: 𝔄 →ₛ 𝔅)
      (T: tctx 𝔄l) p E L :
    lctx_lft_incl E L κ' κ → subtype E L ty ty' f →
    tctx_incl E L (p ◁ᵥ &shr{κ} ty +:: T) (p ◁ᵥ &shr{κ'} ty' +:: T)
      (λ post '(a -:: al), post (at_thin_ptr_mapₛ f ~~$ₛ a -:: al)).
  Proof.
    intros. apply tctx_subtype_val; [by apply shr_ty_subtype|by rewrite -!ty_mty_eq !syn_mty_at_thin_ptr_sized|].
    intros _ [??]. rewrite -!ty_fval_eq /= !syn_pmeta_sized //.
  Qed.

End subtype.
