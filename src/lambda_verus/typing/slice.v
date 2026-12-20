From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Import lft_contexts bytes_layout type_context programs value_ctx int place_resolve gmb_cells freeable_util.
From lrust.lang.lib Require Import new_delete.
From lrust.typing Require Export type own slice_ty array shr_bor.
From guarding Require Import guard tactics.
From lrust.lifetime Require Import lifetime_full.
Set Default Proof Using "Type".

Section slice_shr.
  Context `{!typeG Σ}.



  (** The length of a slice: the metadata of the reference. *)
  Lemma type_slice_len_instr {𝔄} κ (ty: type 𝔄) p E L I :
    typed_instr E L I +[p ◁ᵥ &shr{κ} (slice_ty ty)] (Proj 1 p)
      (λ v, +[p ◁ᵥ &shr{κ} (slice_ty ty); v ◁ᵥ int_ty usize])
      (λ post '-[a], post -[a; Z.of_nat (length a.2)]).
  Proof.
    iIntros (tid post mask iκs [[l xs] []]) "_ _ _ _ _ _ $ $ [p _] Obs".
    wp_bind p. iApply (wp_val with "p"). iIntros (w d Hp Hw) "#⧖ #Own".
    have Hw0 := Hw. rewrite -ty_val_eq in Hw. apply syn_val_at_loc_gen in Hw as (-> & Hl & Hn).
    simpl in Hn |- *.
    eapply (tac_wp_pure []); [apply (pure_proj 1 [VPtr l; VInt (Z.of_nat (length xs))] (VInt (Z.of_nat (length xs))))|done|tc_solve|].
    simpl. iApply wp_value.
    iExists -[(l, xs); Z.of_nat (length xs)]. iFrame "Obs". iSplitR; [|iSplitR; [|done]].
    - iExists _. iSplit; [done|]. rewrite -(val_own_intro_sep _ _ _ _ _ d); [|done|done]. by iFrame "⧖ Own".
    - rewrite tctx_val_val. iExists d. iFrame "⧖". iPureIntro. by apply int_ty_val.
  Qed.

  (** Borrowing the element at the index [q] of a slice: the address of the element is
      [Proj 0 p] offset by [q] elements. The index must be in bounds (a precondition in the
      transformer, as Verus's [requires i < s.len()]); the expression does no check. *)
  Definition slice_elem (p q: expr) (sz: nat) : expr :=
    BinOp OffsetOp (Proj 0 p) (BinOp MultOp q (MLit (VInt (Z.of_nat sz)))).

  Lemma type_slice_borrow_instr {𝔄} `{!Sized 𝔄} κ (ty: type 𝔄) p q E L I :
    typed_instr E L I +[p ◁ᵥ &shr{κ} (slice_ty ty); q ◁ᵥ int_ty usize]
      (slice_elem p q (syn_bsize 𝔄))
      (λ v, +[p ◁ᵥ &shr{κ} (slice_ty ty); v ◁ᵥ &shr{κ} ty])
      (λ post '-[a; i], λ mask π, ∃ x, a.2 !! Z.to_nat i = Some x ∧
         post -[a; (a.1 +ₗ (i * syn_bsize 𝔄), x)] mask π).
  Proof.
    iIntros (tid post mask iκs [[l xs] [i []]]) "_ _ _ #PROPH _ _ $ $ (p & q & _) #Obs".
    iMod (proph_obs_sat with "PROPH Obs") as %(π & x & Hx & _); [done|].
    rewrite /slice_elem. wp_bind p. iApply (wp_val with "p"). iIntros (w d Hp Hw) "#⧖ #Own".
    have Hw0 := Hw. rewrite -ty_val_eq in Hw. apply syn_val_at_loc_gen in Hw as (-> & Hl & Hn).
    simpl in Hn |- *.
    wp_bind (Proj _ _).
    eapply (tac_wp_pure []); [apply (pure_proj 0 [VPtr l; VInt (Z.of_nat (length xs))] (VPtr l))|done|tc_solve|].
    simpl. iApply wp_value. wp_bind q. iApply (wp_val with "q"). iIntros (wq dq Hq Hwq) "_ _".
    rewrite -ty_val_eq /= in Hwq. case_decide as Hi; [|done]. injection Hwq as <-.
    wp_op. wp_op. iExists -[(l, xs); (l +ₗ (i * syn_bsize 𝔄), x)].
    iSplitR "Obs"; last first.
    { iApply (proph_obs_impl with "Obs"). intros π' (x' & Hx' & ?). simpl in *.
      rewrite Hx in Hx'. by injection Hx' as ->. }
    have Hi0 : (0 ≤ i)%Z by move: Hi; rewrite /int_in_range /=; lia.
    simpl in Hx. have Hlt : (Z.to_nat i < length xs)%nat by eapply lookup_lt_Some.
    destruct d as [|d]; [done|]. iEval (rewrite /= /by_succ) in "Own".
    iDestruct "Own" as "(%Hv & #Vp & #Pt & #Shr)".
    iSplitR; [|iSplitR; [|done]].
    - iExists _. iSplit; [done|]. rewrite -(val_own_intro_sep _ _ _ _ _ (S d)); [|done|done].
      iFrame "⧖". rewrite /= /by_succ. by iFrame "Vp Pt Shr".
    - set o := (Z.to_nat i * syn_bsize 𝔄)%nat.
      have Ho : l +ₗ (i * syn_bsize 𝔄) = l +ₗ o.
      { rewrite /o. f_equal. rewrite Nat2Z.inj_mul Z2Nat.id //. }
      have Hsz : ty_vsize (slice_ty ty) xs = (length xs * syn_bsize 𝔄)%nat.
      { by rewrite /ty_vsize -ty_vmty_eq syn_vmty_slice. }
      have ? : ArrayLen (length xs) := slice_ty_vvalid_len _ _ _ Hv.
      have Hvo : ty_vvalid ty (l +ₗ o) x.
      { rewrite ty_vvalid_sized ty_bsize_eq. have Hs := ty_vvalid_range _ _ _ Hv.
        rewrite Hsz in Hs.
        have : (o + syn_bsize 𝔄 ≤ length xs * syn_bsize 𝔄)%nat.
        { rewrite /o. trans ((Z.to_nat i + 1) * syn_bsize 𝔄)%nat; [rewrite Nat.mul_add_distr_r; lia|apply Nat.mul_le_mono_r; rewrite Nat.add_1_r; exact Hlt]. }
        move: Hs. rewrite /ptr_valid_range /=. intros [??] ?. split; lia. }
      rewrite Ho tctx_val_val. iExists (S d). iFrame "⧖". iSplit.
      { iPureIntro. rewrite -ty_val_eq. apply (syn_val_at_loc_valid (l +ₗ o, x) (ty_bsize ty)).
        move: Hvo. by rewrite ty_vvalid_sized. }
      rewrite /= /by_succ. iSplit; [done|]. iSplit.
      { iDestruct (vptr_ok_salign with "Vp") as %Hal. rewrite syn_align_slice in Hal.
        rewrite vptr_ok_Sized. iPureIntro. apply loc_aligned_shift_nat; [done|].
        rewrite /o. apply Nat.divide_mul_r. rewrite /syn_bsize /syn_align.
        apply mty_align_divide, syn_mty_wf. }
      iSplit.
      + rewrite /shr_ty_own vbytes_grd_sized.
        iEval (rewrite /shr_ty_own -{1}(array_to_list_to_array xs) vbytes_grd_slice_array) in "Pt".
        iApply (bytes_grd_sub with "Pt").
        * rewrite !ty_bsize_eq syn_bsize_array /o.
          trans ((Z.to_nat i + 1) * syn_bsize 𝔄)%nat; [rewrite Nat.mul_add_distr_r; lia|apply Nat.mul_le_mono_r; rewrite Nat.add_1_r; exact Hlt].
        * intros fv Hfv. rewrite -!ty_fval_eq -syn_fval_array_to_list array_to_list_to_array in Hfv.
          destruct (array_mty_fv_sub xs _ x fv Hx Hfv) as (fvx & ? & ?). exists fvx.
          split; [by rewrite -ty_fval_eq|]. by rewrite -!ty_mty_eq syn_mty_array.
      + iDestruct (big_sepL_lookup with "Shr") as "$". done.
  Qed.
End slice_shr.


(** * Boxes of slices

A box of a slice [own_slice ty] ([own_ty 0 (slice_ty ty)]: the block size of a box of an
unsized type is the size of its value, [own_blk]) owns the whole block of its elements. It
is obtained from a box of an array by unsizing ([type_unsize_own_instr]); its length is
its metadata ([type_slice_len_own_instr]); and it is freed with its elements resolved
([type_delete_own_slice_instr]). Its elements are reached through the slice place of its
pointee ([slice_own_place.v]), and its whole pointee is a fat leaf at the root of the place,
which can be shared and borrowed whole ([typing/place_root.v]); the unsizings with a runtime
length ([type_unsize_shr_path_instr], [type_unsize_own_path_instr]) give slices. *)
Notation own_slice ty := (own_ty 0 (slice_ty ty)).

Section slice_own.
  Context `{!typeG Σ}.

  Lemma slice_ty_vsize {𝔄} `{!Sized 𝔄} (ty: type 𝔄) xs :
    ty_vsize (slice_ty ty) xs = (length xs * ty_bsize ty)%nat.
  Proof. by rewrite /ty_vsize -ty_vmty_eq syn_vmty_slice // ty_bsize_eq. Qed.

  (** The block of a box of a slice is that of its elements. *)
  Lemma own_blk_slice {𝔄} n (ty: type 𝔄) xs :
    own_blk n (slice_ty ty) xs = ty_vsize (slice_ty ty) xs.
  Proof. apply own_blk_unsized, syn_sized_slice. Qed.





  (** The length of a box of a slice: the metadata of its pointer. *)
  Lemma type_slice_len_own_instr {𝔄} n (ty: type 𝔄) p E L I :
    typed_instr E L I +[p ◁ᵥ own_ty n (slice_ty ty)] (Proj 1 p)
      (λ v, +[p ◁ᵥ own_ty n (slice_ty ty); v ◁ᵥ int_ty usize])
      (λ post '-[a], post -[a; Z.of_nat (length a.2)]).
  Proof.
    iIntros (tid post mask iκs [[[l bs0] xs] []]) "_ _ _ _ _ _ $ $ [p _] Obs".
    wp_bind p. iApply (wp_val with "p"). iIntros (w d Hp Hw) "#⧖ Own".
    have Hw0 := Hw. rewrite -ty_val_eq in Hw. apply (syn_val_at_loc_gen (𝔄:=sliceₛ 𝔄) (l, xs)) in Hw as (-> & Hl & Hn).
    simpl in Hn |- *.
    eapply (tac_wp_pure []); [apply (pure_proj 1 [VPtr l; VInt (Z.of_nat (length xs))] (VInt (Z.of_nat (length xs))))|done|tc_solve|].
    simpl. iApply wp_value.
    iExists -[((l, bs0), xs); Z.of_nat (length xs)]. iFrame "Obs". iSplitL "Own"; [|iSplitR; [|done]].
    - iExists _. iSplit; [done|]. rewrite -(val_own_intro_sep _ _ _ _ _ d); [|done|done]. by iFrame "⧖ Own".
    - rewrite tctx_val_val. iExists d. iFrame "⧖". iPureIntro. by apply int_ty_val.
  Qed.
End slice_own.

Section slice_own_rules.
  Context `{!typeG Σ}.

  (** Freeing a box of a slice: the elements are resolved, and the block (of the size of
      the elements, the length times the size of an element) is freed. *)
  Lemma type_delete_own_slice_instr {𝔄} `{!Sized 𝔄} n (ty: type 𝔄) p Φ E L I :
    resolve E L ty Φ →
    typed_instr E L I +[p ◁ᵥ own_ty n (slice_ty ty)]
      (new_delete.delete [BinOp MultOp (Proj 1 p) #(ty_bsize ty); #(ty_align ty); Proj 0 p])%E
      (λ _, +[]) (λ post '-[a], λ mask π, Forall (λ x, Φ x π) a.2 → post -[] mask π).
  Proof.
    intros Rslv. have Rslv' := slice_resolve E L ty Φ Rslv.
    iIntros (tid post mask iκs [[[l bs0] xs] []]) "#LFT #LCNT #TIME #PROPH #UNIQ #E L I [p _] Obs".
    iDestruct (invctx_interp_gcells with "I") as "[#GC I]".
    wp_bind p. iApply (wp_val with "p"). iIntros (w d Hp Hw) "#⧖ Own".
    have Hw0 := Hw. rewrite -ty_val_eq in Hw. apply (syn_val_at_loc_gen (𝔄:=sliceₛ 𝔄) (l, xs)) in Hw as (-> & Hl & Hn).
    simpl in Hn |- *.
    destruct d as [|d]; [done|]. iEval (rewrite /=) in "Own".
    iDestruct "Own" as "(Bytes & [Free _] & Gho)".
    have ? : ArrayLen (length xs) := array_len_of_range _ Hn.
    iApply (wp_persistent_time_receipt with "TIME ⧖"); [solve_ndisj|]. iIntros "£ _".
    iDestruct (lc_weaken (1 + (1 + d * (S d + 1))) with "£") as "(£1 & £2 & £)";
      [rewrite /advance_credits; nia|].
    iMod (lc_fupd_elim_later with "£1 Gho") as "Gho".
    iMod (llctx_interp_make_guarded with "L") as (γ) "[H1 [H2 [#Ghalf #Halfback]]]";
      [solve_ndisj|].
    iDestruct (Rslv' _ (⊤∖↑advN) with "LFT LCNT PROPH UNIQ TIME E Ghalf H1 Gho") as "Upd";
      [solve_ndisj|].
    iMod "Upd". iMod (lc_step_fupdN_elim_later with "£ Upd") as "Upd".
    iMod "Upd" as "[Obs' H1]".
    iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
    iDestruct (vbytes_frz_own with "Bytes") as "Bytes".
    iEval (rewrite -{1}(array_to_list_to_array xs) vbytes_own_slice_array) in "Bytes".
    iDestruct (bytes_own_aligned with "Bytes") as %Hal.
    iMod (bytes_own_forget with "GC £2 Bytes") as (bs) "[Hbs %Hlen]"; [solve_ndisj|].
    rewrite ty_bsize_eq syn_bsize_array -(ty_bsize_eq ty) in Hlen.
    rewrite !ty_align_eq syn_align_array -(ty_align_eq ty) in Hal.
    wp_bind (Proj _ _).
    eapply (tac_wp_pure []); [apply (pure_proj 1 [VPtr l; VInt (Z.of_nat (length xs))] (VInt (Z.of_nat (length xs))))|done|tc_solve|].
    simpl. iApply wp_value. wp_op.
    wp_bind p. iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->".
    wp_bind (Proj _ _).
    eapply (tac_wp_pure []); [apply (pure_proj 0 [VPtr l; VInt (Z.of_nat (length xs))] (VPtr l))|done|tc_solve|].
    simpl. iApply wp_value.
    rewrite own_blk_slice slice_ty_vsize own_al_nodyn // freeable_sz_full slice_ty_align.
    iApply (wp_delete_bytes bs with "[Hbs Free]");
      [solve_ndisj|by rewrite Hlen /ty_bsize Nat2Z.inj_mul|apply (mty_align_pow2 _ (ty_mty_wf ty))|..].
    { iFrame "Hbs". rewrite Hlen. iDestruct "Free" as "[$|%Hz]"; iRight; iPureIntro.
      rewrite Nat2Z.inj_mul in Hz. exact Hz. }
    iIntros "!> _". iExists -[]. iFrame "L I". iSplit; [done|].
    iCombine "Obs Obs'" as "Obs". iApply (proph_obs_impl with "Obs")=>/= ?[Imp ?]. by apply Imp.
  Qed.
End slice_own_rules.

Global Hint Resolve slice_resolve | 5 : lrust_typing.
Global Hint Resolve slice_resolve_just | 10 : lrust_typing.
