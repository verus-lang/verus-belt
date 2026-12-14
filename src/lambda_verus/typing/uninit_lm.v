From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type own uninit.
From lrust.typing Require Import gcont.
Set Default Proof Using "Type".

(** * Uninitialized memory of the layout of a syntactic type

[syn_ulm 𝔅]: the metadata of uninitialized memory of the layout of [𝔅] ([uninit_meta] of its
metadata), the index of the type [uninit (syn_ulm 𝔅)] that a place of type [𝔅] becomes when its
contents are forgotten or lent out for good; for a sized [𝔅] it is [ulm_sz] of its size and
alignment ([syn_ulm_sized]). [uninit_of y] is the value of uninitialized memory at the
metadata of [y]: nothing, the length of a slice, or the metadata of a trait object
([syn_pmeta_uninit_of]). *)

Definition syn_ulm (𝔅: syn_type) : wf_ulm :=
  mk_wf_ulm (uninit_meta (syn_meta 𝔅)) (ulm_wfb_uninit_meta _ (syn_meta_wf 𝔅)).

Lemma syn_ulm_meta 𝔅 : proj1_sig (syn_ulm 𝔅) = uninit_meta (syn_meta 𝔅).
Proof. done. Qed.

Lemma syn_ulm_sized 𝔅 : syn_sized 𝔅 → syn_ulm 𝔅 = ulm_sz (syn_bsize 𝔅) (syn_align 𝔅).
Proof.
  intros Hs. apply wf_ulm_eq. rewrite syn_ulm_meta /=.
  have Hp := mty_align_pow2 _ (syn_mty_wf 𝔅). have Hd := mty_align_divide _ (syn_mty_wf 𝔅).
  rewrite /syn_bsize /syn_align uninit_align_eq //. rewrite /syn_sized in Hs. rewrite /syn_mty.
  by destruct (syn_meta 𝔅).
Qed.

Lemma syn_ulm_kind 𝔅 : lm_kind (proj1_sig (syn_ulm 𝔅)) = syn_kind 𝔅.
Proof. by rewrite syn_ulm_meta lm_kind_uninit_meta -syn_kind_meta. Qed.

(** Uninitialized memory of the layout of a type that is not a trait object owns nothing. *)
Lemma uninit_ulm_own_nodyn `{!typeG Σ} 𝔅 x d g tid :
  syn_kind 𝔅 ≠ MKVt → (uninit (syn_ulm 𝔅)).(ty_gho_own) x d g tid ⊣⊢ True.
Proof. intros. apply uninit_own_nodyn. by rewrite syn_ulm_kind. Qed.

Lemma uninit_ulm_own_sized `{!typeG Σ} 𝔅 `{!Sized 𝔅} x d g tid :
  (uninit (syn_ulm 𝔅)).(ty_gho_own) x d g tid ⊣⊢ True.
Proof. apply uninit_ulm_own_nodyn. by rewrite syn_kind_sized. Qed.

Definition uninit_of {𝔅} (y: ~~𝔅) : ~~ (uninit_lmₛ (syn_ulm 𝔅)) :=
  match lm_kind (uninit_meta (syn_meta 𝔅)) as k return ulm_car k with
  | MKLen => match syn_pmeta y with PMLen n => n | _ => 0%nat end
  | MKVt => match syn_pmeta y with PMVt vt m => (vt, m) | _ => inhabitant end
  | MKThin => ()
  end.

Lemma syn_pmeta_uninit_of {𝔅} (y: ~~𝔅) : syn_pmeta (uninit_of y) = syn_pmeta y.
Proof.
  have Hk : pm_kind (syn_pmeta y) = lm_kind (uninit_meta (syn_meta 𝔅)).
  { by rewrite syn_kind_pmeta syn_kind_meta lm_kind_uninit_meta. }
  rewrite /uninit_of /=. revert Hk.
  by destruct (lm_kind (uninit_meta (syn_meta 𝔅))), (syn_pmeta y).
Qed.

Local Lemma decode_pad m bs : length bs = mty_size m → decode_value (pad_mty m) bs = Some (VTuple []).
Proof. intros Hl. rewrite decode_value_tuple decide_True //. Qed.

Local Lemma pad_fields_decode bs fs :
  Forall (λ f, (∃ m, f.2 = pad_mty m) ∧ (f.1 + mty_size f.2 ≤ length bs)%nat) fs →
  Forall2 (λ f v, decode_value f.2 (list_slice f.1 (mty_size f.2) bs) = Some v) fs
    (replicate (length fs) (VTuple [])).
Proof.
  induction 1 as [|[o m'] fs [[m Hm] Hb] _ IH]; simpl; constructor; [|done].
  simpl in Hm, Hb. subst m'. apply decode_pad. rewrite length_list_slice_le //.
Qed.

(** Every byte list of the right length decodes at the value-dependent MiniRust type of
    uninitialized memory of a valid metadata, to [ulm_val]. *)
Lemma uninit_meta_vmty_decode lm pm bs :
  lm_wf lm → lm_kind lm = pm_kind pm → lm_valid lm →
  length bs = mty_size (lm_vmty (uninit_meta lm) pm) →
  decode_value (lm_vmty (uninit_meta lm) pm) bs = Some (ulm_val (uninit_meta lm) pm).
Proof.
  revert bs. induction lm as [sm|em|H hms tm IH|k|u]; intros bs Hw Hk Hv Hl; cbn [lm_valid] in Hv.
  - by apply decode_pad.
  - destruct pm as [|n|]; [done| |done]. cbn [uninit_meta lm_vmty ulm_val] in Hl |- *.
    rewrite /array_mty /sl_mty decode_value_tuple decide_True //.
    apply fmap_Some. exists (replicate n (VTuple [])). split; [|done].
    apply mapM_Some.
    set fs := zip (array_offs n _) (replicate n _).
    have Hlz : length fs = n.
    { by rewrite /fs length_zip_with length_array_offs length_replicate Nat.min_id. }
    rewrite -Hlz. apply pad_fields_decode. apply Forall_lookup.
    intros i [o m] (Hi & -> & ->)%lookup_array_fields.
    split; [by eexists|]. rewrite Hl mty_size_array /=. nia.
  - destruct Hw as (Hh & _ & Ht). cbn [uninit_meta lm_vmty ulm_val lm_kind] in Hl, Hk |- *.
    have Hlh : length (sl_offs H) = length (pad_mty <$> hms) by rewrite length_fmap; apply Hh.
    rewrite /sl_mty decode_value_tuple decide_True //.
    apply fmap_Some. eexists. split; [|done]. apply mapM_Some.
    rewrite /tail_sized_layout /= zip_with_app //. apply Forall2_app.
    + have Hlz : length (zip (sl_offs H) (pad_mty <$> hms)) = length (pad_mty <$> hms).
      { by rewrite length_zip_with Hlh Nat.min_id. }
      rewrite -Hlz. apply pad_fields_decode. apply Forall_lookup. intros i [o m] Hi.
      apply lookup_zip_pad in Hi as (m0 & Hi & ->). split; [by eexists|].
      destruct Hh as (_ & _ & Hb). rewrite Forall_lookup in Hb. specialize (Hb i (o, m0) Hi).
      simpl in Hb |- *. rewrite Hl /=. etrans; [|apply align_up_ge].
      have := align_up_ge (sl_size H) (mty_align (lm_vmty (uninit_meta tm) pm)).
      rewrite /hl_tail_off. lia.
    + constructor; [|constructor]. simpl. apply IH; [done|done|done|].
      rewrite length_list_slice_le // Hl /=. apply align_up_ge.
  - done.
  - destruct pm as [| |vt m]; [by inversion Hk..|]. by apply decode_pad.
Qed.

Lemma lm_valid_uninit_meta lm : lm_valid (uninit_meta lm) ↔ lm_valid lm.
Proof. induction lm; simpl; done. Qed.

Lemma ulm_vmty_decode (lm: wf_ulm) pm bs :
  lm_kind (`lm) = pm_kind pm → lm_valid (`lm) → length bs = mty_size (lm_vmty (`lm) pm) →
  decode_value (lm_vmty (`lm) pm) bs = Some (ulm_val (`lm) pm).
Proof.
  rewrite -(wf_ulm_uninit lm). intros Hk Hv Hl.
  rewrite lm_kind_uninit_meta in Hk. rewrite lm_valid_uninit_meta in Hv.
  apply uninit_meta_vmty_decode; [apply wf_ulm_wf|done|done|done].
Qed.

Section uninit_bytes.
  Context `{!typeG Σ}.

  Lemma ty_vmty_uninit lm m : ty_vmty (uninit lm) m = lm_vmty (`lm) (syn_pmeta m).
  Proof. done. Qed.

  (** The bytes of uninitialized memory: any bytes of the size of its value-dependent
      MiniRust type ([vbytes_own_uninit_intro] needs a valid metadata). *)
  Lemma vbytes_own_uninit_bytes lm l m :
    vbytes_own (uninit lm) l m -∗
    ∃ bs, l ↦b bs ∗ ⌜length bs = mty_size (lm_vmty (`lm) (syn_pmeta m))⌝ ∗
      ⌜loc_aligned l (mty_align (lm_vmty (`lm) (syn_pmeta m)))⌝.
  Proof.
    iIntros "(%fv & %Hfv & %Hal & G)". simpl in Hfv. injection Hfv as <-.
    rewrite /ulm_fval fv_top_tag_lift.
    iDestruct (gcont_lift_bytes with "G") as (bs) "[Hbs %Hd]". iExists bs. iFrame "Hbs".
    iPureIntro. split; [by apply decode_value_length in Hd|done].
  Qed.

  Lemma vbytes_own_uninit_intro lm l m bs :
    lm_valid (`lm) → length bs = mty_size (lm_vmty (`lm) (syn_pmeta m)) →
    loc_aligned l (mty_align (lm_vmty (`lm) (syn_pmeta m))) → l ↦b bs -∗ vbytes_own (uninit lm) l m.
  Proof.
    iIntros (Hv Hl Hal) "Hbs". iExists _. iSplit; [done|]. iSplit; [done|].
    rewrite /ulm_fval fv_top_tag_lift. iApply (gcont_of_bytes with "Hbs"). rewrite ty_vmty_uninit. apply ulm_vmty_decode; [|done|done].
    rewrite syn_kind_pmeta /=. done.
  Qed.
  Lemma ty_vsize_uninit_of {𝔅} (ty: type 𝔅) y :
    ty_vsize (uninit (syn_ulm 𝔅)) (uninit_of y) = ty_vsize ty y.
  Proof.
    rewrite /ty_vsize ty_vmty_uninit syn_ulm_meta syn_pmeta_uninit_of lm_vmty_size_uninit_meta.
    by rewrite -(ty_vmty_eq ty).
  Qed.

End uninit_bytes.

