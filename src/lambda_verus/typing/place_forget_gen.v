From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.prophecy Require Import pbrel.
From lrust.typing Require Export type ltype lpath lty_wf pctx_acc vplace place_own place_ghost.
From lrust.typing Require Import type_context programs lft_contexts uniq_util own bytes_layout
  uninit uninit_lm gmb_cells place_resolve place_puniq place_write place_forget pctx_tree pctx_retype.
From lrust.typing Require Import bmask_plug.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

(** * Forgetting a place of any size into uninitialized memory

  [type_forget_oplace_uninit_gen_instr]: on an owned path without sums, a place whose memory is
  owned ([lty_mfreeb]), sized or unsized (at a fat position, [pctx_ltail]), becomes the leaf
  [OfTy (uninit (syn_ulm 𝔅))] of uninitialized memory of the layout of its type, at the
  metadata of its current value ([uninit_of]); the context is retyped ([pctx_retype]). As
  [type_forget_oplace_uninit_instr] (of a sized place, [typing/place_forget.v]), nothing is
  resolved, the ghost ownership is leaked and the cells of the bytes are dropped. The bytes of
  the place are its plain memory ([lty_omemb_bytes]); the facts of an unsized hole are those
  of the root or of the innermost owned pointer ([pctx_own_hfat_okm_root]), and they hold
  for uninitialized memory of its layout ([oroot_okm_ulm]), so that the context can be retyped
  at an unsized hole. *)

Implicit Type 𝔄 𝔅: syn_type.

Section forget_gen.
  Context `{!typeG Σ}.

  (** * The plain bytes of the memory of a place *)

  Local Lemma fields_omemb_bytes {𝔅l} (lts: hlist lty 𝔅l) m (l: thin_ptr) Lay u 𝔄l j pm :
    j + length 𝔅l ≤ length 𝔄l →
    HForall (λ 𝔄 lt, ∀ m pm (l: thin_ptr), lty_mfreeb lt = true → pm_kind pm = syn_kind 𝔄 →
      lty_omemb m lt pm l ⊢ mem_bytes l (lty_msize lt pm)) lts →
    fields_mfreeb u lts = true →
    (u = true → match last 𝔅l with Some 𝔗 => syn_vsized 𝔗 ∧ pm_kind pm = syn_kind 𝔗 | None => True end) →
    fields_omem mem_bytes m l u pm (drop j (struct_goffsets Lay u 𝔄l pm)) lts ⊢
    [∗ list] f ∈ zip (drop j (struct_goffsets Lay u 𝔄l pm)) (fmtys u pm 𝔅l),
      mem_bytes (l +ₗ Z.of_nat f.1) (mty_size f.2).
  Proof.
    intros Hj Hall. induction Hall as [|𝔄 𝔅l lt lts Hlt _ IH] in j, Hj |- *; intros Hf Hu.
    - iIntros "_". by destruct (drop j (struct_goffsets Lay u 𝔄l pm)).
    - rewrite (drop_S _ (struct_goffset Lay u 𝔄l pm j)); last first.
      { apply struct_goffset_lookup. simpl in Hj. lia. }
      set o := struct_goffset Lay u 𝔄l pm j. cbn [fields_mfreeb] in Hf.
      apply andb_true_iff in Hf as [Hf1 Hf2]. iIntros "[M1 M2]". simpl.
      iSplitL "M1".
      + rewrite hnilb_nil in Hf1 |- *. destruct u, 𝔅l; simpl in Hf1 |- *.
        * simpl in Hu. destruct (Hu eq_refl) as [Hv Hk].
          iDestruct (Hlt with "M1") as "B"; [done|done|]. by rewrite /lty_msize syn_msize_vmty.
        * apply andb_true_iff in Hf1 as [Hs Hf1]. rewrite Hs.
          iDestruct (Hlt with "M1") as "B";
            [done|exact (eq_sym (syn_kind_sized _ (lty_sized_sized _ Hs)))|].
          by rewrite /lty_msize (syn_msize_sized _ _ (lty_sized_sized _ Hs)).
        * apply andb_true_iff in Hf1 as [Hs Hf1]. rewrite Hs.
          iDestruct (Hlt with "M1") as "B";
            [done|exact (eq_sym (syn_kind_sized _ (lty_sized_sized _ Hs)))|].
          by rewrite /lty_msize (syn_msize_sized _ _ (lty_sized_sized _ Hs)).
        * apply andb_true_iff in Hf1 as [Hs Hf1]. rewrite Hs.
          iDestruct (Hlt with "M1") as "B";
            [done|exact (eq_sym (syn_kind_sized _ (lty_sized_sized _ Hs)))|].
          by rewrite /lty_msize (syn_msize_sized _ _ (lty_sized_sized _ Hs)).
      + iApply (IH with "M2"); [simpl in Hj; lia|done|].
        intros Hu'. specialize (Hu Hu'). simpl in Hu. by destruct 𝔅l.
  Qed.

  (** The plain memory of a place whose memory is owned ([lty_mfreeb]) is the bytes of its
      size at its metadata (the pointees of its owned pointers are not included). *)
  Lemma lty_omemb_bytes {𝔄} m (lt: lty 𝔄) pm l :
    lty_mfreeb lt = true → pm_kind pm = syn_kind 𝔄 →
    lty_omemb m lt pm l ⊢ mem_bytes l (lty_msize lt pm).
  Proof.
    revert m pm l.
    induction 𝔄, lt as [𝔄 ty| |𝔄 lt κ' IH|𝔄 n lt IH|𝔄l Lay u lts IH| |𝔄l EL tyl i lt IH|𝔄 lt κ' IH|𝔄 ty|𝔄 lt κ' IH|𝔄 ty|𝔄 ty0|𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2|𝔄 n Hn ty0 lt IH|𝔄l UL tyl i lt IH|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX]
      using lty_ind'; intros m pm l Hf Hk; cbn [lty_mfreeb] in Hf; try done;
      rewrite ?lty_omem_struct; cbn [lty_omem_gen]; iIntros "M".
    - (* OfTy *) rewrite Hf. by iDestruct "M" as "[M _]".
    - (* UniqLty *) by iDestruct "M" as "[M _]".
    - (* OwnPtrLty *)
      iDestruct "M" as (l' pm') "(Pt & %Hk' & _)".
      rewrite (_ : lty_msize (OwnPtrLty n lt) pm = syn_bsize (boxₛ 𝔄)); [|done].
      by iApply (ptr_vcell_mem_bytes_box with "Pt").
    - (* GStructLty *)
      apply andb_true_iff in Hf as [Hu Hf]. iDestruct "M" as "[M Pad]".
      iApply mem_bytes_gstruct. iFrame "Pad".
      iDestruct (fields_omemb_bytes _ _ _ Lay u 𝔄l 0 pm with "M") as "Bs"; [lia|done|done| |done].
      intros ->. destruct (last 𝔄l) as [𝔗|] eqn:Elast; [|done]. simpl in Hu.
      split; [by rewrite Hu|]. rewrite Hk /= fmap_last Elast. done.
    - (* SumLty *)
      apply andb_true_iff in Hf as [Hs Hf].
      have Hb := enum_offset_bound EL 𝔄l i.
      have Hsz: lty_msize (SumLty EL tyl i lt) pm = (enum_offset EL 𝔄l i + (lty_size lt +
          (enum_size EL 𝔄l - (enum_offset EL 𝔄l i + lty_size lt))))%nat.
      { rewrite /lty_msize (_: syn_msize (enumₛ EL 𝔄l) pm = syn_bsize (enumₛ EL 𝔄l)); [|done].
        rewrite syn_bsize_enum /lty_size. lia. }
      rewrite Hsz. rewrite Hs. iDestruct "M" as "(Rest & M)".
      have Hs0 := lty_sized_sized _ Hs.
      iDestruct (IH with "M") as "Pt"; [done|exact (eq_sym (syn_kind_sized _ Hs0))|].
      rewrite /lty_msize (syn_msize_sized _ _ Hs0).
      iDestruct "Rest" as (b1 b2) "(B1 & B2 & %Hr & _)". destruct Hr as (H1 & H2 & _).
      iApply mem_bytes_app. iSplitL "B1"; [iExists b1; by iFrame|].
      iApply mem_bytes_app. iFrame "Pt". iExists b2. rewrite shift_thin_ptr_assoc_nat. iFrame.
      iPureIntro. rewrite /lty_size. lia.
    - (* ShrLty *) by iDestruct "M" as "[M _]".
    - (* OfRes *) by iDestruct "M" as "[M _]".
    - (* ResUniqLty *) by iDestruct "M" as "[M _]".
    - (* Moved *) by iDestruct "M" as "[M _]".
    - (* SliceLty *) rewrite Hf. destruct pm as [|n|]; [done| |done]. by iApply mem_bytes_elems.
    - (* ArrayLty *)
      apply andb_true_iff in Hf as [Hs Hf]. iDestruct "M" as (->) "M". rewrite Hs.
      have Hs0 := lty_sized_sized _ Hs.
      iApply mem_bytes_elems. iApply (big_sepL_mono with "M"). intros j _ _. iIntros "M".
      iDestruct (IH with "M") as "B"; [done|exact (eq_sym (syn_kind_sized _ Hs0))|].
      by rewrite /lty_msize (syn_msize_sized _ _ Hs0).
    - (* ConcatLty *)
      apply andb_true_iff in Hf as [[_ Hf1]%andb_true_iff Hf2].
      iDestruct "M" as ([Hok Hle]) "[M1 M2]".
      destruct pm as [|k0|]; [done| |done]. simpl in Hle.
      iDestruct (IH1 with "M1") as "B1"; [done|done|].
      iDestruct (IH2 with "M2") as "B2"; [done|done|].
      rewrite /lty_msize /=.
      rewrite (_: (k0 * syn_bsize 𝔄)%nat = (px_len px k0 * syn_bsize 𝔄 + (k0 - px_len px k0) * syn_bsize 𝔄)%nat);
        [|nia].
      iApply mem_bytes_app. iFrame.
    - (* AsSliceLty *)
      iDestruct "M" as "[M _]".
      iDestruct (IH with "M") as "B"; [done|done|]. rewrite /lty_msize /= syn_bsize_array. done.
    - (* MaybeMoved *) rewrite Hf. by iDestruct "M" as "[M _]".
  Qed.

  (** * Uninitialized memory of the layout of a type *)

  Local Notation ulmₛ 𝔅 := (uninit_lmₛ (syn_ulm 𝔅)).

  Lemma syn_meta_ulm 𝔅 : syn_meta (ulmₛ 𝔅) = uninit_meta (syn_meta 𝔅).
  Proof. done. Qed.

  Lemma syn_layout_ulm 𝔅 : syn_layout (ulmₛ 𝔅) = syn_layout 𝔅.
  Proof.
    apply syn_layout_eq. rewrite /syn_bsize /syn_align /syn_mty syn_meta_ulm.
    by rewrite lm_mty_size_uninit_meta lm_mty_align_uninit_meta.
  Qed.

  Lemma syn_kind_ulm 𝔅 : syn_kind (ulmₛ 𝔅) = syn_kind 𝔅.
  Proof. by rewrite !syn_kind_meta syn_meta_ulm lm_kind_uninit_meta. Qed.

  Lemma syn_sized_ulm 𝔅 : syn_sized (ulmₛ 𝔅) = syn_sized 𝔅.
  Proof. by rewrite /syn_sized syn_meta_ulm lm_sized_uninit_meta. Qed.

  Lemma syn_msize_ulm 𝔅 pm :
    syn_vsized 𝔅 → pm_kind pm = syn_kind 𝔅 → syn_msize (ulmₛ 𝔅) pm = syn_msize 𝔅 pm.
  Proof.
    intros Hv Hk. rewrite (syn_msize_vmty 𝔅) //.
    change (mty_size (lm_vmty (syn_meta (ulmₛ 𝔅)) pm) = mty_size (lm_vmty (syn_meta 𝔅) pm)).
    by rewrite syn_meta_ulm lm_vmty_size_uninit_meta.
  Qed.

  (** The facts of a root of [𝔅] at the metadata [pm] are those of uninitialized memory of its
      layout. *)
  Lemma oroot_okm_ulm 𝔅 l pm :
    oroot_okm 𝔅 l pm → oroot_okm (ulmₛ 𝔅) l pm ∧ syn_msize (ulmₛ 𝔅) pm = syn_msize 𝔅 pm.
  Proof.
    intros (Hr & Hs & Hk). have Hv : syn_vsized 𝔅.
    { destruct Hs as [Hs|(_ & _ & _ & Hv)]; [by apply syn_vsized_sized|done]. }
    have Hm := syn_msize_ulm 𝔅 pm Hv Hk. split; [|done].
    rewrite /oroot_okm Hm syn_sized_ulm syn_kind_ulm.
    split_and!; [done| |done].
    destruct Hs as [Hs|(? & ? & Hal & _)]; [by left|right; split_and!; try done].
    by rewrite syn_meta_ulm lm_vmty_align_uninit_meta.
  Qed.

  Lemma syn_malign_ulm 𝔅 pm : syn_malign (ulmₛ 𝔅) pm = syn_malign 𝔅 pm.
  Proof.
    rewrite /syn_malign syn_sized_ulm. destruct (syn_sized 𝔅).
    - by have [_ Ha] := proj1 (syn_layout_eq _ _) (syn_layout_ulm 𝔅).
    - change (mty_align (lm_vmty (syn_meta (ulmₛ 𝔅)) pm) = mty_align (lm_vmty (syn_meta 𝔅) pm)).
      by rewrite syn_meta_ulm lm_vmty_align_uninit_meta.
  Qed.

  Lemma oroot_frm_ulm 𝔅 n pm l :
    oroot_okm 𝔅 l pm → oroot_frm (ulmₛ 𝔅) n pm l = oroot_frm 𝔅 n pm l.
  Proof. intros [_ Hm]%oroot_okm_ulm. by rewrite /oroot_frm Hm syn_sized_ulm syn_malign_ulm. Qed.

  (** * Retyping an owned path at a hole of any size *)

  Lemma pctx_hnsl_nosum {𝔅 𝔄} (K: pctx 𝔅 𝔄) : pctx_no_sum K → pctx_hnsl K.
  Proof. induction K; simpl; try done; try destruct u; try tauto. Qed.



  Lemma pctx_no_sum_fat_holeb {𝔅 𝔄} (K: pctx 𝔅 𝔄) b :
    pctx_no_sum K → pctx_fat K b = true → pctx_holeb K = true.
  Proof. destruct K; simpl; try done. by destruct u. Qed.

  (** The facts of the hole at a fat position below an owned pointer of an owned path without
      sums: the hole is the pointee of the innermost owned pointer, whose facts are in its node. *)
  Lemma pctx_own_hfat_okm {iv: bool} {o v: bool} {𝔅 𝔄} (K: pctx 𝔅 𝔄) bk n pm m x ζm q r tπh Xh bkh
      tπ d g tid l :
    pctx_no_sum K →
    pctx_obgownb bk o v iv K n pm m x ζm q r tπh Xh bkh tπ d g tid l -∗
    ⌜pctx_fat K v = false → pctx_hfat K v = true → oroot_okm 𝔅 (pctx_thin_ptr K n x l) pm⌝.
  Proof.
    induction K in bk, iv, v, m, x, q, r, tπh, tπ, d, l |- *; simpl; intros Hn; try done; try (by iIntros "[]").
    - iIntros "_". iPureIntro. by intros -> ?.
    - destruct u; [done|]. iIntros "(% & % & % & % & _ & _ & _ & A & _)". iDestruct (IHK with "A") as %IH; [done|].
      iPureIntro. intros _ Hh. rewrite andb_false_r /= in IH. apply IH; [apply pctx_fat_false|done].
    - iIntros "(% & _ & %Hok & _ & _ & _ & _ & _ & _ & A)". iDestruct (IHK with "A") as %IH; [done|].
      iPureIntro. intros _ Hh. destruct (pctx_fat K true) eqn:Hf; [|by apply IH].
      have Hh' := pctx_no_sum_fat_holeb K true Hn Hf. by destruct K.
  Qed.

  (** The vtable of the metadata of the hole at a fat position below an owned pointer of an
      owned path without sums: in the facts of the node of the innermost owned pointer, at the
      laters of the hole. *)
  Lemma pctx_own_hfat_vtable {iv: bool} {o v: bool} {𝔅 𝔄} (K: pctx 𝔅 𝔄) bk n pm m x ζm q r tπh Xh bkh
      tπ d g tid l :
    pctx_no_sum K → pctx_fat K v = false → pctx_hfat K v = true →
    pctx_obgownb bk o v iv K n pm m x ζm q r tπh Xh bkh tπ d g tid l -∗
    ▷^(pctx_mode K m) pm_vtable_own pm.
  Proof.
    induction K in bk, iv, v, m, x, q, r, tπh, tπ, d, l |- *; simpl; intros Hn Hf Hh;
      try done; try (by iIntros "[]").
    - by subst.
    - destruct u; [done|]. iIntros "(% & % & % & % & _ & _ & _ & A & _)".
      iApply (IHK with "A"); [done|by rewrite andb_false_r /= pctx_fat_false|by rewrite andb_false_r].
    - iIntros "(% & _ & _ & _ & Fr & _ & _ & _ & _ & A)".
      destruct (pctx_fat K true) eqn:Hf'; [|by iApply (IHK with "A")].
      have Hh' := pctx_no_sum_fat_holeb K true Hn Hf'. destruct K; try done. simpl.
      iEval (rewrite /oroot_frm) in "Fr". iDestruct "Fr" as "[_ Vtable]". by rewrite Nat.add_1_r bi.laterN_later.
  Qed.

  (** The same at the root: the vtable of the metadata of the hole at a fat position, from the
      facts of the root (for the root itself) or of the innermost owned pointer. *)
  Lemma vroot_bframe_hfat_vtable_root {𝔅 𝔄} (K: pctx 𝔅 𝔄) n' n pm (x: ~~𝔄) ζm r tπh Xh bkh bs d g tid l :
    pctx_no_sum K → pctx_hfat K true = true → pm = syn_pmeta (pctx_get K x) →
    oroot_fr n' x l -∗ vroot_bframe K n pm x ζm r tπh Xh bkh bs d g tid l -∗
    ▷^(pctx_mode K 1) pm_vtable_own pm.
  Proof.
    iIntros (Hn Hh ->) "Fr F". iDestruct (vroot_bframe_x with "F") as (tπ) "F".
    destruct (pctx_fat K true) eqn:Hf; [|by iApply (pctx_own_hfat_vtable with "F")].
    have Hh' := pctx_no_sum_fat_holeb K true Hn Hf. destruct K; try done. simpl.
    iEval (rewrite /oroot_fr) in "Fr". by iDestruct "Fr" as "[_ Vtable]".
  Qed.

  (** The facts of the hole at a fat position of an owned path without sums ([pctx_hfat]), from
      the facts of the root (for the root itself) or of the innermost owned pointer. *)
  Lemma pctx_own_hfat_okm_root {iv: bool} {o} {𝔅 𝔄} (K: pctx 𝔅 𝔄) bk n pm m (x: ~~𝔄) ζm q r tπh Xh bkh
      tπ d g tid l :
    pctx_no_sum K → pctx_hfat K true = true → pm = syn_pmeta (pctx_get K x) → oroot_ok l x →
    pctx_obgownb bk o true iv K n pm m x ζm q r tπh Xh bkh tπ d g tid l -∗ ⌜oroot_okm 𝔅 (pctx_thin_ptr K n x l) pm⌝.
  Proof.
    iIntros (Hn Hh -> Hok) "R". iDestruct (pctx_own_hfat_okm with "R") as %Hr; [done|].
    iPureIntro. destruct (pctx_fat K true) eqn:Hf; [|by apply Hr].
    have Hh' := pctx_no_sum_fat_holeb K true Hn Hf. destruct K; try done. simpl.
    by apply oroot_ok_m.
  Qed.

  Lemma vroot_bframe_hfat_okm_root {𝔅 𝔄} (K: pctx 𝔅 𝔄) n pm (x: ~~𝔄) ζm r tπh Xh bkh bs d g tid l :
    pctx_no_sum K → pctx_hfat K true = true → pm = syn_pmeta (pctx_get K x) → oroot_ok l x →
    vroot_bframe K n pm x ζm r tπh Xh bkh bs d g tid l ⊢ ⌜oroot_okm 𝔅 (pctx_thin_ptr K n x l) pm⌝.
  Proof.
    iIntros (????) "F". iDestruct (vroot_bframe_x with "F") as (tπ) "F".
    by iApply pctx_own_hfat_okm_root.
  Qed.

  Lemma pctx_root_sized_retype {𝔅 𝔄} (K: pctx 𝔅 𝔄) 𝔅' :
    pctx_no_sum K → pctx_owned K → (syn_sized 𝔅 → syn_sized 𝔅') → Sized 𝔄 →
    Sized (pctx_root K 𝔅').
  Proof. destruct K; simpl; try done; first [intros _ _ H; exact H | by destruct u]. Qed.

  Local Lemma lty_wfg_plug_retype_any {𝔅 𝔄 𝔅'} (K: pctx 𝔅 𝔄) s (lt: lty 𝔅) (ty': type 𝔅') :
    pctx_no_sum K → pctx_owned K → (syn_sized 𝔅 → syn_sized 𝔅') → wp_uk s = UNone →
    wp_res s = false → wp_part s = false →
    lty_wfg s (pctx_plug K lt) → lty_wfg s (pctx_plug (pctx_retype K 𝔅') (OfTy ty')).
  Proof.
    induction K in s, lt |- *; cbn [pctx_plug pctx_retype pctx_no_sum pctx_owned]; try done.
    - intros _ _ _ Hk Hr Hp _. split_and!; [by rewrite Hp|by rewrite Hr|by rewrite /= Hk|done].
    - destruct u; [done|]. intros Hns Hnu Hs Hk Hr Hp. rewrite !lty_wfg_struct !ltys_wfg_app.
      intros (? & _ & _ & Hz & _ & Hb & H & ?).
      split_and!; [done|by rewrite Hr|by rewrite /= Hk| |intros _; exact I|done| |done].
      + revert Hz. rewrite /= !Forall_app !Forall_cons. intros (? & ? & ?). split_and!; [done| |done].
        by apply (pctx_root_sized_retype K).
      + eapply IHK; [done..| | | |exact H]; by rewrite /= ?Hk.
    - intros Hns Hnu Hs Hk Hr Hp (? & _ & _ & H). split_and!; [done|by rewrite Hr|by rewrite /= Hk|].
      eapply IHK; [done..| | | |exact H]; by rewrite /= ?Hk.
  Qed.


  Lemma syn_pmeta_reset_ulm {𝔅 𝔄} (K: pctx 𝔅 𝔄) (x: ~~𝔄) :
    pctx_no_sum K → syn_pmeta (pctx_reset K x (uninit_of (pctx_get K x))) = syn_pmeta x.
  Proof.
    intros Hn. destruct (pctx_holeb K) eqn:Hh.
    - destruct K; try done. apply syn_pmeta_uninit_of.
    - rewrite !syn_pmeta_sized //; [apply (pctx_sized_nohole K)|apply (pctx_root_sized_nohole K)];
        done.
  Qed.

  Lemma oroot_reset_ulm {𝔅 𝔄} (K: pctx 𝔅 𝔄) n (x: ~~𝔄) l :
    pctx_no_sum K → oroot_ok l x →
    oroot_ok l (pctx_reset K x (uninit_of (pctx_get K x))) ∧
    (oroot_fr n (pctx_reset K x (uninit_of (pctx_get K x))) l ⊣⊢ oroot_fr n x l).
  Proof.
    intros Hn Hok. destruct (pctx_holeb K) eqn:Hh.
    - destruct K; try done. simpl. rewrite oroot_ok_m in Hok.
      rewrite oroot_ok_m !oroot_fr_m syn_pmeta_uninit_of.
      split; [by apply oroot_okm_ulm|by rewrite oroot_frm_ulm].
    - have HzA := pctx_sized_nohole K Hn Hh. have HzB := pctx_root_sized_nohole K (ulmₛ 𝔅) Hn Hh.
      have ? : Sized 𝔄 := HzA. have ? : Sized (pctx_root K (ulmₛ 𝔅)) := HzB.
      have [Hb Ha] := proj1 (syn_layout_eq _ _)
        (pctx_root_layout K _ Hn (syn_layout_ulm 𝔅) (syn_kind_ulm 𝔅)).
      rewrite oroot_ok_sized in Hok. rewrite oroot_ok_sized !oroot_fr_sized Hb Ha. done.
  Qed.

  Lemma lty_wf_plug_retype_ulm {𝔅 𝔄} n (K: pctx 𝔅 𝔄) `{!PctxOwnedPath K} (lt: lty 𝔅) :
    pctx_no_sum K → lty_wf (pctx_plug (POwn n K) lt) →
    lty_wf (pctx_plug (POwn n (pctx_retype K (ulmₛ 𝔅))) (OfTy (uninit (syn_ulm 𝔅)))).
  Proof.
    rename select (PctxOwnedPath K) into HK. intros Hn H.
    eapply (lty_wfg_plug_retype_any (POwn n K)); [done|done| |done..]. by rewrite syn_sized_ulm.
  Qed.

  (** * The rule *)

  (** Forgetting the place [lt] at the hole of an owned path without sums, at any size: it
      becomes uninitialized memory of the layout of its type, at the metadata of its current
      value ([uninit_of]). The memory of the place must be owned ([lty_mfreeb]: no blocked or
      shared-blocked leaf, no unfolded union or opened
      node); its ghost ownership is leaked, nothing is resolved; the cells of its bytes are
      dropped: the root and the boxes above the hole record the plain bytes [bs] of its memory.
      An unsized place must be at a fat position: the whole pointee of the root or of a box
      ([pctx_ltail]). *)
  Lemma type_forget_oplace_uninit_gen_instr {𝔅 𝔄} E L I p n (K: pctx 𝔅 𝔄) `{!PctxOwnedPath K}
      (lt: lty 𝔅) :
    pctx_no_sum K → lty_mfreeb lt = true → syn_sized 𝔅 ∨ pctx_ltail (POwn n K) = true →
    typed_instr E L I +[p ◁ₗown{n} pctx_plug K lt] (Seq Skip Skip)
      (const +[p ◁ₗown{n} pctx_plug (pctx_retype K (ulmₛ 𝔅)) (OfTy (uninit (syn_ulm 𝔅)))])
      (λ post '-[x], λ mask π, ∀ bs, length bs = syn_vbsize (pctx_get K x.1.2) →
        post -[(pctx_bset (POwn n (pctx_retype K (ulmₛ 𝔅)))
          (x.1.1, pctx_reset K x.1.2 (uninit_of (pctx_get K x.1.2))) 0 (inr <$> bs), x.2)] mask π).
  Proof.
    intros Hns Hf Hpos.
    iIntros (tid post mask iκs [[[[l bs0] x₀] ζm] []])
      "#LFT #LCNT #TIME #PROPH #UNIQ #E L I [(%v & %Hp & Own) _] Obs".
    iDestruct "Own" as (Hwf D d g) "(#⧖ & ⧗ & -> & %Hvr & Vp & %Hle & Fr & Own)".
    have HwK : PctxSwf K by apply (pctx_swf_of_wf (POwn n K) lt (pctx_hnsl_nosum K Hns) Hwf).
    iDestruct (invctx_interp_gcells with "I") as "[#GC I]".
    iApply (wp_persistent_time_receipt with "TIME ⧖"); [solve_ndisj|]. iIntros "£ _".
    iDestruct (lc_weaken 1 with "£") as "£1"; [rewrite /advance_credits; lia|].
    rewrite !lty_rfn_plug.
    iDestruct (vroot_bown_gplug_pmeta with "Own") as %Hpm.
    iDestruct (vroot_bown_gplug_open with "Own") as (tπh bkh) "(H & Rest & %Hlh)";
      [solve_lshape|done|by destruct Hvr|].
    iAssert ⌜bkh = []⌝%I as %->.
    { iDestruct "Rest" as (?) "(_ & _ & _ & _ & Fr0)".
      by iDestruct (pctx_obgownb_nosum_bk with "Fr0") as %[-> | ->]. }
    iDestruct (ltype_bown_own with "H") as "H".
    set y := pctx_get K x₀. set lK := pctx_thin_ptr K (lty_size lt) x₀ l.
    set lm := syn_ulm 𝔅. set y' := uninit_of y.
    iDestruct (ltype_own_gcp_omem with "H") as "M". rewrite Hpm.
    (* The facts of the new leaf: a valid metadata, the size and the (value-dependent)
       alignment of its bytes, and the vtable of a trait object. *)
    iAssert (⌜lm_valid (`lm) ∧ syn_vsized 𝔅 ∧
      thin_ptr_aligned lK (mty_align (lm_vmty (syn_meta 𝔅) (syn_pmeta y))) ∧
      (syn_sized 𝔅 ∨ pctx_hfat K true = true)⌝)%I
      as %(Hval & Hv & Hal & Hpos').
    { destruct (decide (syn_sized 𝔅)) as [Hs|Hs].
      - iDestruct (lty_omem_aligned with "M") as %Hal;
          [rewrite /lty_freeb Hf andb_true_r; by apply Is_true_true|].
        iPureIntro. split_and!; [|by apply syn_vsized_sized| |by left].
        + rewrite /lm syn_ulm_meta lm_valid_uninit_meta //. rewrite /syn_sized in Hs.
          by destruct (syn_meta 𝔅).
        + apply lm_vmty_aligned_nodyn; [by rewrite syn_kind_sized|done].
      - destruct Hpos as [|Hpos]; [done|].
        have Hh : pctx_hfat K true = true.
        { simpl in Hpos. apply orb_prop in Hpos as [Hfat|Ht];
            [by apply pctx_fat_hfat|by apply pctx_ltail_hfat]. }
        iDestruct (vroot_bframe_hfat_okm_root K with "Rest") as %Hok; [done|done|done|done|].
        destruct Hok as (Hr & [?|(Hk2 & _ & Hal & Hv)] & Hk); [done|].
        iPureIntro. split_and!; [|done|done|by right].
        apply (lm_vmty_invalid_size lK _ (syn_pmeta y)).
        rewrite /lm syn_ulm_meta lm_vmty_size_uninit_meta.
        rewrite -syn_msize_vmty //. }
    iAssert (▷^(pctx_mode K 1) pm_vtable_own (syn_pmeta y))%I as "#Vtable".
    { destruct Hpos' as [Hs|Hh].
      - rewrite syn_pmeta_sized //. iApply bi.laterN_intro. by rewrite /pm_vtable_own /=.
      - by iApply (vroot_bframe_hfat_vtable_root K with "Fr Rest"). }
    (* The plain bytes of the place. *)
    iMod (lty_omem_forget_gc with "GC £1 M") as "M"; [solve_ndisj|].
    iDestruct (lty_omemb_bytes with "M") as (bs) "[Hbs %Hlen]"; [done|by rewrite syn_kind_pmeta|..].
    have Hlen' : length bs = mty_size (lm_vmty (`lm) (syn_pmeta y')).
    { rewrite syn_pmeta_uninit_of Hlen /lty_msize /lm syn_ulm_meta lm_vmty_size_uninit_meta.
      apply syn_msize_vmty; [done|by rewrite syn_kind_pmeta]. }
    iDestruct (vbytes_own_uninit_intro lm lK y' bs with "Hbs") as "B"; [done|done| |].
    { by rewrite /lm syn_ulm_meta syn_pmeta_uninit_of lm_vmty_align_uninit_meta. }
    (* The new leaf. *)
    iAssert (ltype_own_gcp false (pctx_hfat K true) (pctx_hinv K false) (OfTy (uninit lm)) (Owned (pctx_mode K 1))
      PatLeaf (inl (PlaceIn y')) (pctx_depth K d) g tid lK)%I with "[B]" as "H".
    { destruct (pctx_hfat K true) eqn:Hh; cbn [ltype_own_cogcp].
      - rewrite /gleaf_own /rleaf_owned_s /rofty_rel /rofty_owned. iExists y'.
        iSplit; [done|]. iSplit; [done|]. iFrame "B". iNext.
        rewrite /= /syn_vtable_own. change (syn_vtables y') with (pm_vtables (syn_pmeta y')).
        by rewrite syn_pmeta_uninit_of.
      - destruct Hpos' as [Hs|]; [|done].
        have ? : Sized (ulmₛ 𝔅) by rewrite /Sized syn_sized_ulm.
        rewrite /leaf_own /leaf_owned_s /leaf_owned /ofty_owned /cbytes. iExists y'.
        iSplit; [done|]. iSplitL "B"; [by rewrite -vbytes_own_sized|].
        iNext. rewrite /= /syn_vtable_own. change (syn_vtables y') with (pm_vtables (syn_pmeta y')).
        by rewrite syn_pmeta_uninit_of. }
    (* The retyped place. *)
    have Hsz : lty_size (OfTy (uninit lm)) = lty_size lt.
    { rewrite /lty_size. apply (proj1 (proj1 (syn_layout_eq _ _) (syn_layout_ulm 𝔅))). }
    destruct (oroot_reset_ulm K n x₀ l Hns Hvr) as [Hvr' Hfr'].
    have ? : PctxSwf (pctx_retype K (ulmₛ 𝔅)) := pctx_swf_c_retype K _ Hns.
    rewrite ltype_own_bown. iDestruct "H" as (tπh') "H".
    iDestruct (ltype_obown_ofty_plain with "H") as %(fbs & Hfbs & Hlfbs);
      [intros u; eexists; by rewrite -ty_fval_eq /=|].
    iDestruct (ltype_obown_ofty_nomarks with "H") as %Hnm.
    have Hlfbs' : length fbs = syn_vbsize y.
    { rewrite Hlfbs. destruct (pctx_hfat K true) eqn:Hh.
      - rewrite /ty_vsize ty_vmty_uninit -Hlen' Hlen /lty_msize syn_vbsize_msize //.
      - destruct Hpos' as [Hs|]; [|done].
        rewrite ty_bsize_eq syn_vbsize_sized //. }
    wp_seq. wp_seq. wp_seq.
    iExists -[(pctx_bset (POwn n (pctx_retype K (ulmₛ 𝔅))) ((l, bs0), pctx_reset K x₀ y') 0
      (inr <$> fbs), ζm)].
    iFrame "L I". iSplitR "Obs"; last first.
    { iApply (proph_obs_impl with "Obs")=> π Hπ. by apply Hπ. }
    iSplit; [|done]. cbn [pctx_bset fst snd].
    rewrite pctx_in_region_retype // (pctx_hole_offset_reset K x₀ y' Hns (syn_layout_ulm 𝔅) (syn_kind_ulm 𝔅)).
    rewrite Nat.add_0_r -(vroot_xbytes_some K x₀).
    rewrite /tctx_elt_interp. iExists (MLitV (ptr_value l (syn_pmeta x₀))). iSplit; [done|].
    iSplit; [iPureIntro; by apply (lty_wf_plug_retype_ulm n K lt)|].
    iExists D, d, g. iFrame "⧖".
    iSplitL "⧗".
    { iApply (cumulative_time_receipt_mono with "⧗").
      rewrite !lty_num_receipts_plug pctx_nrc_retype //=. lia. }
    have Hpb : syn_pmeta (pctx_bset (pctx_retype K (ulmₛ 𝔅)) (pctx_reset K x₀ y') 0 (inr <$> fbs)) =
      syn_pmeta (pctx_reset K x₀ y') by apply syn_pmeta_bset.
    iSplit; [iPureIntro; by rewrite Hpb syn_pmeta_reset_ulm|].
    iSplit; [iPureIntro; by rewrite oroot_ok_m Hpb -oroot_ok_m|].
    have Hulm : ∀ l0 pm0, oroot_okm 𝔅 l0 pm0 →
      oroot_okm (ulmₛ 𝔅) l0 pm0 ∧ syn_msize (ulmₛ 𝔅) pm0 = syn_msize 𝔅 pm0 ∧
        syn_sized (ulmₛ 𝔅) = syn_sized 𝔅 ∧ syn_malign (ulmₛ 𝔅) pm0 = syn_malign 𝔅 pm0.
    { intros l0 pm0 Hok0. destruct (oroot_okm_ulm _ _ _ Hok0) as [? ?].
      split_and!; [done|done|apply syn_sized_ulm|].
      by rewrite /syn_malign syn_sized_ulm syn_meta_ulm lm_vmty_align_uninit_meta
        (proj2 (proj1 (syn_layout_eq _ _) (syn_layout_ulm _))). }
    iSplitL "Vp".
    { have Hokr : oroot_okm 𝔄 l (syn_pmeta x₀) by apply oroot_ok_m.
      destruct (pctx_root_okm_retype K (ulmₛ 𝔅) l (syn_pmeta x₀) Hns (syn_layout_ulm 𝔅)
        (syn_kind_ulm 𝔅) Hulm Hokr) as (_ & _ & _ & Halr).
      rewrite /vptr_ok Hpb syn_pmeta_reset_ulm //. by iApply (vptr_okm_malign_eq _ _ _ _ Halr with "Vp"). }
    iSplit; [done|].
    iSplitL "Fr".
    { rewrite (oroot_fr_m n (pctx_bset _ _ _ _)) syn_pmeta_bset.
      by rewrite -oroot_fr_m Hfr'. }
    rewrite lty_rfn_plug pctx_get_bset pctx_get_reset.
    iEval (rewrite -Hsz -{1}Hpm) in "Rest".
    iApply (vroot_bown_gplug_close_retype K _ _ _ _ _ _ _ tπh' _ _ _ _ _ _ _ (Some (inr <$> fbs))
      with "[H] Rest"); [done|apply syn_layout_ulm|apply syn_kind_ulm| |solve_lshape| | | | | | |].
    { exact Hulm. }
    { rewrite prfn_pmeta_inl /= Hpm. exact (syn_pmeta_uninit_of y). }
    { done. }
    { first [by rewrite !prfn_pmeta_sized // syn_pmeta_sized|by rewrite prfn_pmeta_inl|done]. }
    { exact Hvr. }
    { exact Hlh. }
    { split; [|by apply hole_rpin_nomarks]. intros π. rewrite Hfbs prfn_breg_in length_fmap Hlh Hlfbs' //. }
    rewrite Hsz. iExact "H".
  Qed.
End forget_gen.
