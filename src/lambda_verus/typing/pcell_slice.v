From lrust.typing Require Export pcell pcell_borrow slice uniq_bor.
From lrust.typing Require Import programs freeable_util uniq_util gmb_uniq bytes_layout value_ctx.
From guarding Require Import guard tactics.
From lrust.lifetime Require Import lifetime_full guarded_bor.
Set Default Proof Using "Type".

(** * Unsizing [PCell<[T; n]>] to [PCell<[T]>]

The cells of any contents, sized or not, are the one type [pcell_ty (syn_wlm 𝔄)]
([typing/pcell.v], §15 of [design_docs/layout-meta-and-slices.md]); its rules ([PCell::new],
[PCell::into_inner], [PCell::borrow], [PCell::borrow_mut]) hold for slices too. A cell of a
slice of elements of [𝔄] ([pcell_ty (syn_wlm (sliceₛ 𝔄))]) is unsized and its pointers are
fat; its id [g] encodes the length of the slice ([pcell_slice_len g]); it is registered at
the MiniRust type of the array of its contents ([syn_vmty_pcell_slice]). The id of a cell of
an array [[T; n]] encodes [n] (the fact of [pcell_ty] for sized cells), so the unsizing of a
cell keeps the id:
- [type_unsize_pcell_own_instr], [type_unsize_pcell_shr_instr]: [Box<PCell<[T; n]>>] and
  [&PCell<[T; n]>] to their slice forms;
- [tctx_cell_points_to_unsize], [tctx_shr_cell_points_to_unsize]: [PointsTo<[T; n]>] and
  [&PointsTo<[T; n]>] to [PointsTo<[T]>] and [&PointsTo<[T]>] (the permission is a sized ghost
  value, so the reference stays a thin pointer with the same value). *)

Implicit Type 𝔄 𝔅: syn_type.

Section pcell_slice.
  Context `{!typeG Σ}.

  Lemma syn_sized_pcell_slice 𝔄 : ¬ syn_sized (pcellₛ (syn_wlm (sliceₛ 𝔄))).
  Proof. rewrite syn_sized_pcell_wlm. apply syn_sized_slice. Qed.

  Lemma syn_pmeta_pcell_slice {𝔄} (g: ~~(pcellₛ (syn_wlm (sliceₛ 𝔄)))) :
    syn_pmeta g = PMLen (pcell_slice_len g).
  Proof. exact (syn_pmeta_pcell_wlm (𝔄:=sliceₛ 𝔄) g). Qed.

  (** A cell of a slice is registered at the array of its contents (with the pointer types
      erased). *)
  Lemma syn_vmty_pcell_slice {𝔄} `{Hs: !Sized 𝔄} (g: ~~(pcellₛ (syn_wlm (sliceₛ 𝔄)))) :
    syn_vmty g = array_mty (mty_erase (syn_mty 𝔄)) (pcell_slice_len g).
  Proof.
    rewrite /syn_vmty syn_pmeta_pcell_slice /= lm_vmty_cell_meta.
    { rewrite -mty_erase_array. f_equal. move: Hs. rewrite /Sized /syn_sized /syn_mty.
      by destruct (syn_meta 𝔄). }
    move: Hs. rewrite /Sized /syn_sized. by destruct (syn_meta 𝔄).
  Qed.

  (** A sized cell is registered at the MiniRust type of its contents (with the pointer types
      erased). *)
  Lemma syn_vmty_pcell_sized {𝔄} `{Hs: !Sized 𝔄} (g: ~~(pcellₛ (syn_wlm 𝔄))) :
    syn_vmty g = mty_erase (syn_mty 𝔄).
  Proof.
    move: Hs. rewrite /Sized /syn_sized /syn_vmty /syn_mty /=.
    by destruct (syn_meta 𝔄).
  Qed.

  Lemma syn_vmty_pcell_array {𝔄} n (g: ~~(pcellₛ (syn_wlm (arrayₛ n 𝔄)))) :
    syn_vmty g = array_mty (mty_erase (syn_mty 𝔄)) n.
  Proof. by rewrite syn_vmty_pcell_sized syn_mty_array mty_erase_array. Qed.

  (** The id of a cell of an array encodes its length. *)
  Lemma pcell_array_len {𝔄} n (g: positive) :
    (lm_sized (proj1_sig (syn_wlm (arrayₛ n 𝔄))) →
      pcell_slice_len g = mty_nfields (lm_mty (proj1_sig (syn_wlm (arrayₛ n 𝔄))))) →
    pcell_slice_len g = n.
  Proof.
    rewrite syn_wlm_meta lm_sized_cell_meta lm_mty_cell_meta mty_nfields_erase. intros H.
    rewrite H; [|done]. change (lm_mty (syn_meta (arrayₛ n 𝔄))) with (syn_mty (arrayₛ n 𝔄)).
    by rewrite syn_mty_array mty_nfields_array.
  Qed.

  Lemma pcell_slice_lm_unsized 𝔄 : ¬ lm_sized (proj1_sig (syn_wlm (sliceₛ 𝔄))).
  Proof. apply syn_sized_pcell_slice. Qed.

  (** A cell of a slice and a cell of an array of the same id have the same registry type. *)
  Lemma pcell_slice_vmty_array {𝔄} `{!Sized 𝔄} n (g: positive) :
    pcell_slice_len g = n →
    ty_vmty (pcell_ty (syn_wlm (sliceₛ 𝔄))) g = ty_vmty (pcell_ty (syn_wlm (arrayₛ n 𝔄))) g.
  Proof. intros Hl. by rewrite !pcell_ty_vmty syn_vmty_pcell_slice syn_vmty_pcell_array Hl. Qed.

  Lemma pcell_slice_vvalid_array {𝔄} `{!Sized 𝔄} n `{!ArrayLen n} (ty: type 𝔄) l g :
    pcell_slice_len g = n →
    ty_vvalid (pcell_ty (syn_wlm (sliceₛ 𝔄))) l g ↔
      ptr_valid_range l (ty_bsize (pcell_ty (syn_wlm (arrayₛ n 𝔄)))).
  Proof.
    intros Hl. rewrite ty_vvalid_unsized; [|apply syn_sized_pcell_slice].
    rewrite /ty_vsize (pcell_slice_vmty_array n g Hl) ty_vmty_sized syn_pmeta_pcell_slice Hl /=.
    have := array_len_range n. naive_solver.
  Qed.

  Lemma pcell_slice_val_array {𝔄} n `{!ArrayLen n} l (g: ~~(pcellₛ (syn_wlm (sliceₛ 𝔄)))) :
    pcell_slice_len g = n → ptr_valid l →
    syn_val (𝔄:=at_thin_ptrₛ (pcellₛ (syn_wlm (sliceₛ 𝔄)))) (l, g) =
      Some (VWPtr l (VMLen (Z.of_nat n))).
  Proof.
    intros Hl ?. change (ptr_val l (syn_pmeta g) = Some (VWPtr l (VMLen (Z.of_nat n)))).
    apply ptr_val_Some. rewrite syn_pmeta_pcell_slice Hl. split_and!; [done|done|].
    apply array_len_range. assumption.
  Qed.

  (** The frozen bytes of a cell of an array are those of the cell of the slice. *)
  Lemma vbytes_frz_pcell_slice_array {𝔄} `{!Sized 𝔄} n `{!ArrayLen n} (ty: type 𝔄) l g fbs :
    pcell_slice_len g = n →
    vbytes_frz (pcell_ty (syn_wlm (sliceₛ 𝔄))) l g fbs ⊣⊢
      bytes_frz (pcell_ty (syn_wlm (arrayₛ n 𝔄))) l g fbs.
  Proof.
    intros Hl. have Hk : syn_kind (pcellₛ (syn_wlm (sliceₛ 𝔄))) ≠ MKVtable.
    { rewrite syn_kind_meta. change (lm_kind (cell_meta (syn_meta (sliceₛ 𝔄))) ≠ MKVtable).
      by rewrite lm_kind_cell_meta -syn_kind_meta. }
    rewrite vbytes_frz_nodyn // /bytes_frz. setoid_rewrite ty_vfbytes_nodyn; [|done].
    rewrite /ty_fbytes /ty_vsize (pcell_slice_vmty_array n g Hl) ty_vmty_sized.
    by rewrite /ty_align.
  Qed.

  (** A cell of a slice owns no vtable. *)
  Lemma pcell_vtable_own_slice {𝔄} (g: ~~(pcellₛ (syn_wlm (sliceₛ 𝔄)))) : syn_vtable_own g ⊣⊢ True.
  Proof. apply pcell_vtable_own_nodyn. by rewrite syn_wlm_meta lm_kind_cell_meta -syn_kind_meta. Qed.

  (** [Box<PCell<[T; n]>>] to [Box<PCell<[T]>>]: the same cell (its id encodes [n]). *)
  Lemma type_unsize_pcell_own_instr {𝔄} `{!Sized 𝔄} k n `{!ArrayLen n} (ty: type 𝔄) p E L I :
    k = ty_bsize (array_ty n ty) →
    typed_instr E L I +[p ◁ᵥ own_ty k (pcell_ty (syn_wlm (arrayₛ n 𝔄)))]
      (BinOp (ConstructWideOp (syn_ptr_type (boxₛ (pcellₛ (syn_wlm (sliceₛ 𝔄)))))) p
        (MLit (VInt (Z.of_nat n))))
      (λ v, +[v ◁ᵥ own_ty 0 (pcell_ty (syn_wlm (sliceₛ 𝔄)))]) (λ post '-[a], post -[a]).
  Proof.
    intros ->. iIntros (tid post mask iκs [[[l bs] g] []]) "#LFT _ #TIME _ _ _ $ $ [p _] Obs".
    wp_bind p. iApply (wp_val with "p"). iIntros (w d Hp Hw) "#⧖ Own".
    inv_ptr_val Hw. cbn [of_val].
    destruct d as [|d]; [done|].
    iEval (rewrite /= vbytes_frz_sized own_blk_sized ?own_al_sized ty_vsize_sized ty_vvalid_sized) in "Own".
    iDestruct "Own" as "(Bytes & (Free & %Hv & #Vp) & Gho)".
    iDestruct (bytes_frz_aligned with "Bytes") as %Hal.
    iApply (wp_persistent_time_receipt with "TIME ⧖"); [done|]. iIntros "£ _".
    iDestruct (lc_weaken (1 + S (S d)) with "£") as "[£ £c]"; [rewrite /advance_credits; nia|].
    iMod (lc_fupd_elim_later with "£ Gho") as "Gho".
    iDestruct "Gho" as "[(%γ' & #Hp & %Hs) _]".
    have Hlen := pcell_array_len n g Hs.
    have Hvm := pcell_slice_vmty_array (𝔄:=𝔄) n g Hlen.
    have Hval : (own_ty 0 (pcell_ty (syn_wlm (sliceₛ 𝔄)))).(ty_val) ((l, bs), g) =
      Some (VWPtr l (VMLen (Z.of_nat n))).
    { rewrite -ty_val_eq. apply (pcell_slice_val_array n);
        first [assumption|done|by eapply ptr_valid_range_valid]. }
    iAssert ((own_ty 0 (pcell_ty (syn_wlm (sliceₛ 𝔄)))).(ty_gho_own) ((l, bs), g) (S d) (S d) tid)%I
      with "[Bytes Free]" as "Own'".
    { rewrite /=. iSplitL "Bytes"; [|iSplitL "Free"].
      - by rewrite vbytes_frz_pcell_slice_array.
      - rewrite own_blk_unsized; [|apply syn_sized_pcell_slice].
        rewrite own_al_vmty /ty_vsize Hvm ty_vmty_sized. iSplitL "Free"; [iExact "Free"|].
        iSplit; [iPureIntro; by apply (pcell_slice_vvalid_array n ty l g Hlen)|].
        iDestruct (vptr_ok_aligned (pcell_ty (syn_wlm (arrayₛ n 𝔄))) with "Vp") as %Ha.
        iApply (vptr_ok_intro (pcell_ty (syn_wlm (sliceₛ 𝔄)))); [by rewrite Hvm|].
        iDestruct pcell_vtable_own_slice as "[_ H]". by iApply "H".
      - iNext. iSplit; [|rewrite pcell_vtable_own_slice; iSplit; [done|iPureIntro; first [apply lm_erased_syn_wlm|apply lm_erased_cell_meta]]]. iExists γ'. iSplit.
        { change (@syn_vmty (pcellₛ (syn_wlm (sliceₛ 𝔄))) g) with
            (ty_vmty (pcell_ty (syn_wlm (sliceₛ 𝔄))) g). by rewrite Hvm. }
        iPureIntro. intros Hs'. by destruct (pcell_slice_lm_unsized 𝔄). }
    (* The check of the constructed pointer, from the law of the box. *)
    iApply (wp_wand with "[£c Own']").
    { iApply (wp_construct_wide_ty (own_ty 0 (pcell_ty (syn_wlm (sliceₛ 𝔄)))) _ _ _ _ _ tid True%I
        with "LFT [] [//] £c Own'"); [solve_ndisj|done|exact Hval|done|].
      iIntros (H). exfalso. by apply H. }
    iIntros (v) "(-> & _ & Own')".
    iExists -[((l, bs), g)]. iFrame "Obs". iSplit; [|done].
    rewrite tctx_val_val. iExists (S d). by iFrame "⧖ Own'".
  Qed.

  (** [&PCell<[T; n]>] to [&PCell<[T]>]. *)
  Lemma type_unsize_pcell_shr_instr {𝔄} `{!Sized 𝔄} κ n `{!ArrayLen n} (ty: type 𝔄) p E L I :
    typed_instr E L I +[p ◁ᵥ &shr{κ} (pcell_ty (syn_wlm (arrayₛ n 𝔄)))]
      (BinOp (ConstructWideOp (syn_ptr_type (at_thin_ptrₛ (pcellₛ (syn_wlm (sliceₛ 𝔄)))))) p
        (MLit (VInt (Z.of_nat n))))
      (λ v, +[v ◁ᵥ &shr{κ} (pcell_ty (syn_wlm (sliceₛ 𝔄)))]) (λ post '-[a], post -[a]).
  Proof.
    iIntros (tid post mask iκs [[l g] []]) "#LFT _ #TIME _ _ _ $ $ [p _] Obs".
    wp_bind p. iApply (wp_val with "p"). iIntros (w d Hp Hw) "#⧖ #Own".
    inv_ptr_val Hw. cbn [of_val].
    destruct d as [|d]; [done|]. rewrite /= /by_succ.
    iDestruct "Own" as "(%Hv & #Vp & #Pt & #Shr)".
    rewrite ty_vvalid_sized in Hv. iEval (rewrite shr_ty_own_sized) in "Pt".
    iApply (wp_persistent_time_receipt with "TIME ⧖"); [done|]. iIntros "£ _".
    iDestruct (lc_weaken (1 + S (S d)) with "£") as "[£ £c]"; [rewrite /advance_credits; nia|].
    iPoseProof "Shr" as "[_ Pers]".
    iMod (lc_fupd_elim_later with "£ Pers") as "Pers'".
    iAssert ((pcell_ty (syn_wlm (arrayₛ n 𝔄))).(ty_gho_pers) g d (S d) tid)%I
      with "[Pers']" as "Pers'"; [iExact "Pers'"|].
    iDestruct "Pers'" as "[(%γ & #Hp & %Hs) #Pvtable]".
    have Hlen := pcell_array_len n g Hs.
    have Hvm := pcell_slice_vmty_array (𝔄:=𝔄) n g Hlen.
    have Hval : (shr_ty κ (pcell_ty (syn_wlm (sliceₛ 𝔄)))).(ty_val) (l, g) =
      Some (VWPtr l (VMLen (Z.of_nat n))).
    { rewrite -ty_val_eq. apply (pcell_slice_val_array n);
        first [assumption|done|by eapply ptr_valid_range_valid]. }
    iAssert ((shr_ty κ (pcell_ty (syn_wlm (sliceₛ 𝔄)))).(ty_gho_own) (l, g) (S d) (S d) tid)%I
      as "#Own'".
    { rewrite /= /by_succ.
      have Hvs : ty_vvalid (pcell_ty (syn_wlm (sliceₛ 𝔄))) l g
        by apply (pcell_slice_vvalid_array n ty l g Hlen).
      iSplit; [done|]. iSplit.
      { iDestruct (vptr_ok_aligned (pcell_ty (syn_wlm (arrayₛ n 𝔄))) with "Vp") as %Ha.
        iApply (vptr_ok_intro (pcell_ty (syn_wlm (sliceₛ 𝔄)))); [by rewrite Hvm|].
        iDestruct pcell_vtable_own_slice as "[_ H]". by iApply "H". }
      iSplit.
      - iSplit; [done|]. iDestruct "Pt" as "[_ [%fbs Pt]]". iExists fbs.
        by rewrite (vbytes_frz_pcell_slice_array n ty).
      - iDestruct "Shr" as "[Shr _]". iSplit.
        { iDestruct "Shr" as (d0 g0 Hle) "Shr". iExists d0, g0. iSplit; [done|].
          iApply (guards_weaken_rhs_wand with "Shr"). iIntros "!> #H0".
          iDestruct "H0" as "[(%γ0 & Hp0 & _) _]". iSplit.
          + iSplit; [|rewrite pcell_vtable_own_slice; iSplit; [done|iPureIntro; first [apply lm_erased_syn_wlm|apply lm_erased_cell_meta]]].
            iExists γ0. iSplit; [|iPureIntro; intros ?; by destruct (pcell_slice_lm_unsized 𝔄)].
            change (@syn_vmty (pcellₛ (syn_wlm (sliceₛ 𝔄))) g) with
              (ty_vmty (pcell_ty (syn_wlm (sliceₛ 𝔄))) g). by rewrite Hvm.
          + iIntros "_". iSplit; [iExists γ0; by iFrame "Hp0"|]. iDestruct "Pvtable" as "($ & $)". }
        iNext. iSplit; [|rewrite pcell_vtable_own_slice; iSplit; [done|iPureIntro; first [apply lm_erased_syn_wlm|apply lm_erased_cell_meta]]].
        iExists γ. iSplit; [|iPureIntro; intros ?; by destruct (pcell_slice_lm_unsized 𝔄)].
        change (@syn_vmty (pcellₛ (syn_wlm (sliceₛ 𝔄))) g) with
          (ty_vmty (pcell_ty (syn_wlm (sliceₛ 𝔄))) g). by rewrite Hvm. }
    (* The check of the constructed pointer, from the law of the reference (a cell is not
       [Freeze]: no guard). *)
    iApply (wp_wand with "[£c]").
    { iApply (wp_construct_wide_ty (shr_ty κ (pcell_ty (syn_wlm (sliceₛ 𝔄)))) _ _ _ _ _ tid True%I
        with "LFT [] [//] £c Own'"); [solve_ndisj|done|exact Hval|done|].
      iIntros (H). exfalso. by apply H. }
    iIntros (v) "(-> & _ & _)".
    iExists -[(l, g)]. iFrame "Obs". iSplit; [|done].
    rewrite tctx_val_val. iExists (S d). by iFrame "⧖ Own'".
  Qed.

  (** The facts of a permission of an array hold for the slice of its elements (the same
      fancy value, the id encodes the same length, and the same registry type). *)
  Lemma cell_facts_unsize {𝔄} `{!Sized 𝔄} n `{!ArrayLen n} (ty: type 𝔄) g
      (xs: ~~(arrayₛ n 𝔄)) fv :
    ty_fval (array_ty n ty) xs = Some fv → cell_id g xs →
    ty_fval (slice_ty ty) (array_to_list xs) = Some fv ∧ cell_id (𝔄:=sliceₛ 𝔄) g (array_to_list xs) ∧
    ty_vmty (slice_ty ty) (array_to_list xs) = ty_vmty (array_ty n ty) xs.
  Proof.
    intros Hfv Hid. split; [|split].
    - by rewrite -(ty_fval_eq (slice_ty ty)) syn_fval_array_to_list (ty_fval_eq (array_ty n ty)).
    - rewrite /cell_id in Hid |- *. destruct Hid as [Hid _]. split; [|by intros ?? [=]]. rewrite Hid.
      change (mty_nfields (syn_mty (arrayₛ n 𝔄)) = length (array_to_list xs)).
      by rewrite syn_mty_array mty_nfields_array length_array_to_list.
    - by rewrite slice_ty_vmty_array ty_vmty_sized.
  Qed.

  Lemma cell_own_unsize {𝔄} `{!Sized 𝔄} n `{!ArrayLen n} (ty: type 𝔄) g xs :
    cell_own (array_ty n ty) g xs -∗ cell_own (slice_ty ty) g (array_to_list xs).
  Proof.
    iIntros "(%γ & %fv & %Hfv & %Hid & P)".
    destruct (cell_facts_unsize n ty g xs fv Hfv Hid) as (? & ? & Hvm). iExists γ, fv. rewrite Hvm. by iFrame.
  Qed.

  Lemma cell_shr_unsize {𝔄} `{!Sized 𝔄} n `{!ArrayLen n} (ty: type 𝔄) κ g xs k :
    cell_shr (array_ty n ty) κ g xs k -∗ cell_shr (slice_ty ty) κ g (array_to_list xs) k.
  Proof.
    iIntros "(%γ & %fv & %Hfv & %Hid & P)".
    destruct (cell_facts_unsize n ty g xs fv Hfv Hid) as (? & ? & Hvm). iExists γ, fv. rewrite Hvm. by iFrame.
  Qed.

  (** [PointsTo<[T; n]>] to [PointsTo<[T]>]: the same permission (a ghost value). *)
  Lemma tctx_cell_points_to_unsize {𝔄 𝔄l} `{!Sized 𝔄} n `{!ArrayLen n} (ty: type 𝔄) p
      (T: tctx 𝔄l) E L :
    tctx_incl E L (p ◁ᵥ cell_points_to_ty (array_ty n ty) +:: T)
      (p ◁ᵥ cell_points_to_ty (slice_ty ty) +:: T)
      (λ post '((g, xs) -:: al), post ((g, array_to_list xs) -:: al)).
  Proof.
    split; [by intros ??? [[??]?]|].
    iIntros (??[[g xs] al]???) "_ _ _ _ _ _ $ /=[p T] Obs !>".
    iDestruct (tctx_val_elim with "p") as "(%v & %Hp & %w & %d & [-> %Hw] & #⧖ & Pt & Gho)".
    iExists ((g, array_to_list xs) -:: al). iFrame "Obs T".
    iApply (tctx_val_intro with "⧖ [Pt Gho]"); [done|done|]. iSplitL "Pt".
    - by iApply (cell_own_unsize n).
    - by iApply (array_ty_own_slice n).
  Qed.

  (** [&PointsTo<[T; n]>] to [&PointsTo<[T]>]: the same reference. The permission is a
      zero-sized ghost value of a sized type, so the reference is a thin pointer and keeps
      its value; the guard of the permission and the sharing of the contents are carried over
      to the slice of the elements. *)
  Lemma tctx_shr_cell_points_to_unsize {𝔄 𝔄l} `{!Sized 𝔄} κ n `{!ArrayLen n} (ty: type 𝔄) p
      (T: tctx 𝔄l) E L :
    tctx_incl E L (p ◁ᵥ &shr{κ} (cell_points_to_ty (array_ty n ty)) +:: T)
      (p ◁ᵥ &shr{κ} (cell_points_to_ty (slice_ty ty)) +:: T)
      (λ post '((l, (g, xs)) -:: al), post ((l, (g, array_to_list xs)) -:: al)).
  Proof.
    split; [by intros ??? [[?[??]]?]|].
    iIntros (??[[l [g xs]] al]???) "_ _ _ _ _ _ $ /=[p T] Obs !>".
    iDestruct (tctx_val_elim with "p") as "(%v & %Hp & %w & %d & [-> %Hw] & #⧖ & Own)".
    iExists ((l, (g, array_to_list xs)) -:: al). iFrame "Obs T".
    iApply (tctx_val_intro with "⧖ [Own]"); [done|exact Hw|].
    destruct d as [|d]; [done|]. rewrite /= /by_succ.
    iDestruct "Own" as "(%Hv & _ & _ & [Pt Shr])".
    rewrite ty_vvalid_sized cell_points_to_bsize in Hv.
    iSplit; [by rewrite ty_vvalid_sized cell_points_to_bsize|].
    iSplit; [iApply (vptr_ok_zst (cell_points_to_ty (slice_ty ty))); [by rewrite ty_align_eq|done]|].
    iSplit.
    { iApply shr_ty_own_zst; [by eapply ptr_valid_range_valid|apply cell_points_to_bsize|
        by rewrite ty_align_eq|done]. }
    iSplitL "Pt"; [by iApply (cell_shr_unsize n)|by iApply (array_ty_shr_slice n)].
  Qed.
End pcell_slice.
