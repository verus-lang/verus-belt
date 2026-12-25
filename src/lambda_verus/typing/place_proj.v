(** * Deep projections: the place rules with projections beyond the context

([design_docs/deep-projection-rules.md].)

A place [p ◁ₗ pctx_plug K (OfTy T)] is accessed at the projections [pjs] (fields, derefs,
runtime and constant indices, sub-arrays) of its leaf [T]. The relation [proj_unf E L K pjs T K' ty g s o k]
gives the context [K'] of the projected place inside [T] (as [proj_ctx]), the type [ty] of the
projected place, its value [g], update [s] and bounds [o] in list normal form, and the number [k]
of packages ([place_ghost.v]) of the ghost changes of the unfolding along [pjs]
([ghost_proj_unfold]) and of the folding back ([ghost_proj_fold]); its constructors choose the
unfolding rule of each step by the mode of the hole (owned, below a unique borrow, below a shared
reference). The steps are the ghost forms of the generic unfold and fold rules; the rules of
[place_proj_rules.v] use them around one access. *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export place_proj_base place_proj_cases place_puniq place_pshr place_slice
  place_slice_uniq slice_uniq_place place_root place_read place_write place_share place_fat.
From lrust.typing Require Import type_context programs lft_contexts uniq_util uniq_bor own shr_bor
  value_ctx int.
From lrust.lifetime Require Import lifetime_full.
Set Default Proof Using "Type".

Implicit Type (𝔄 𝔅 ℭ: syn_type) (𝔄l 𝔅l: syn_typel).

(** ** Laws of contexts *)

Section pctx_laws.
  Context `{!typeG Σ}.

  Lemma pctx_set_app {ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) (K2: pctx ℭ 𝔅) x y :
    pctx_set (pctx_app K1 K2) x y = pctx_set K1 x (pctx_set K2 (pctx_get K1 x) y).
  Proof. induction K1 in K2, x, y |- *; simpl; by rewrite ?IHK1. Qed.

  Global Instance pctx_vroot_app {ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) `{!PctxVRoot K1} (K2: pctx ℭ 𝔅) :
    PctxVRoot (pctx_app K1 K2).
  Proof. rename select (PctxVRoot K1) into H. by destruct K1. Qed.

  Lemma pctx_owned_app {ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) (K2: pctx ℭ 𝔅) :
    PctxOwnedPath K1 → PctxOwnedPath K2 → PctxOwnedPath (pctx_app K1 K2).
  Proof. rewrite /PctxOwnedPath. induction K1; simpl; auto. Qed.

  Lemma hmap_ofty_app {𝔄lb 𝔄 𝔄la} (tyb: typel 𝔄lb) (ty: type 𝔄) (tya: typel 𝔄la) :
    hmap (λ _ ty, OfTy ty) (tyb h++ ty +:: tya) =
      hmap (λ _ ty, OfTy ty) tyb h++ OfTy ty +:: hmap (λ _ ty, OfTy ty) tya.
  Proof. by rewrite hmap_app. Qed.

  (** A leaf [OfTy ty] is readable at its own type. *)
  Lemma pctx_rleaf_ofty {𝔅 𝔄} (K: pctx 𝔅 𝔄) (ty: type 𝔅) : pctx_rleaf K (OfTy ty) ty static.
  Proof.
    revert ty. induction K; intros ty0; simpl; try done; try case_match;
      try (split; [apply IHK|done]); try apply IHK. constructor.
  Qed.
End pctx_laws.

(** Lengths of the parts of split slices. *)
Ltac proj_len := repeat rewrite ?length_take ?length_drop ?length_array_to_list;
  unfold px_len in *; lia.

(** ** Projections in a view (below a shared reference) *)

Section proj_view.
  Context `{!typeG Σ}.
  Local Arguments px_len : simpl never.

  Definition idx_pxok (pis: list path) : Prop := Forall (λ pi, px_ok (VariableLength pi)) pis.

  Lemma idx_pxok_closed pis : idx_pxok pis → Forall (λ pi, Closed [] pi) pis.
  Proof. intros H. eapply Forall_impl; [exact H|]. intros pi Hok. exact (px_ok_closed _ Hok). Qed.

  Lemma idx_tctx_pxok tid (pis: list path) zs :
    tctx_interp tid (idx_tctx pis) zs -∗ ⌜idx_pxok pis⌝.
  Proof.
    induction pis as [|pi pis IH]; simpl; [iIntros; iPureIntro; constructor|].
    destruct zs as [z zs]. iIntros "[Ti T]".
    iDestruct (tctx_val_elim with "Ti") as (v Hp w d [-> Hw]) "_".
    apply int_ty_val_inv in Hw as [-> Hr].
    iDestruct (IH with "T") as %?. iPureIntro. constructor; [|done]. by exists z.
  Qed.

  (** The index elements, given back at the models [idx_models]. *)
  Lemma idx_tctx_intro tid D (pis: list path) :
    idx_pxok pis → ⧖D -∗ tctx_interp tid (idx_tctx pis) (idx_models pis).
  Proof.
    induction pis as [|pi pis IH]; simpl; [by iIntros|].
    intros Hok. inversion Hok as [|?? [z [Hpz Hr]] Hok']; subst.
    iIntros "#⧖". iSplitR; [|by iApply IH].
    rewrite /px_len Hpz Z2Nat.id; [|by destruct Hr].
    iApply (tctx_val_intro with "⧖ []"); [done|by apply int_ty_val|done].
  Qed.

  Lemma ltys_vin_ofty {𝔄l} (tyl: typel 𝔄l) x : ltys_vin (hmap (λ _ ty, OfTy ty) tyl) x.
  Proof. induction tyl as [|𝔄 𝔄l ty tyl IH]; [done|]. destruct x. by split. Qed.

  Lemma lty_num_receipts_ofty_fields {𝔄l} (tyl: typel 𝔄l) e mm :
    hsum (λ _ lt, lty_num_receipts lt e mm) (hmap (λ _ ty, OfTy ty) tyl) = 0.
  Proof. induction tyl as [|𝔄 𝔄l ty tyl IH]; [done|]. by rewrite /= IH. Qed.

  Lemma proj_ctx_fold {𝔄 𝔅} pjs (T: type 𝔄) (K: pctx 𝔅 𝔄) ty g s o :
    proj_ctx pjs T K ty g s o → lty_fold (pctx_plug K (OfTy ty)) = T.
  Proof.
    induction 1; cbn [pctx_plug lty_fold]; try done; try by rewrite IHproj_ctx.
    rewrite hmap_app /= lty_fold_ofty_fields lty_fold_ofty_fields IHproj_ctx. done.
  Qed.

  Lemma proj_ctx_nrc {𝔄 𝔅} pjs (T: type 𝔄) (K: pctx 𝔅 𝔄) ty g s o :
    proj_ctx pjs T K ty g s o → lty_num_receipts (pctx_plug K (OfTy ty)) = lty_num_receipts (OfTy T).
  Proof.
    intros H. fun_ext=> e. fun_ext=> mm. simpl. revert e mm.
    induction H; intros e mm; cbn [pctx_plug lty_num_receipts]; try done; try by rewrite IHproj_ctx.
    all: rewrite ?hsum_app /= ?lty_num_receipts_ofty_fields ?IHproj_ctx; try done; lia.
  Qed.

  Lemma proj_ctx_feq {𝔄 𝔅} pjs (T: type 𝔄) (K: pctx 𝔅 𝔄) ty g s o :
    proj_ctx pjs T K ty g s o → pctx_feq K (OfTy ty).
  Proof.
    induction 1 as [| | | | |??????????????? IH|????????????? IH|??????????????? IH|????????????? IH|
      ?????????????????? Hsl Hk0 Hc IH|??????????? H IH|???????????? Hk H IH|
      ???????????? Hto H IH];
      cbn [pctx_feq pctx_plug lty_fold]; try done;
      first [rewrite (proj_ctx_fold _ _ _ _ _ _ _ H); done|
        split_and!; try done; by eapply proj_ctx_fold].
  Qed.

  Lemma proj_ctx_pctx_vin {𝔄 𝔅} pjs (T: type 𝔄) (K: pctx 𝔅 𝔄) ty g s o :
    proj_ctx pjs T K ty g s o → ∀ ks y, proj_idx_ok (proj_paths pjs) ks →
    idx_pxok (proj_paths pjs) → o ks y → pctx_vin K y.
  Proof.
    induction 1 as [| | | | |??????????????? IH|????????????? IH|??????????????? IH|
      ????????????? IH|?????????????????? Hsl Hk0 Hc IH|??????????? Hc IH|
      ???????????? Hk Hc IH|???????????? Hto Hc IH]; intros ks y Hks Hok Ho;
      cbn [pctx_vin]; simpl in Hks, Hok; try done; try by eauto.
    - split_and!; [apply ltys_vin_ofty|by eapply IHproj_ctx|apply ltys_vin_ofty].
    - destruct (proj_idx_ok_cons _ _ _ Hks) as [Hk Hks']. inversion Hok; subst.
      destruct Ho as [Hn Ho]. px_len_var0. rewrite Hk.
      split_and!; try done; [proj_len|proj_len|proj_len|].
      unfold px_len. rewrite (hd_take1_drop inhabitant); [eapply IH; eauto|rewrite ?length_array_to_list; first [exact Hn|lia]].
    - destruct (proj_idx_ok_cons _ _ _ Hks) as [Hk Hks']. inversion Hok; subst.
      destruct Ho as [Hn Ho]. px_len_var0. rewrite Hk.
      split_and!; try done; [proj_len|proj_len|proj_len|].
      unfold px_len. rewrite (hd_take1_drop inhabitant); [eapply IH; eauto|rewrite ?length_array_to_list; first [exact Hn|lia]].
    - destruct Ho as [Hn Ho].
      split_and!; try done; [proj_len|proj_len|proj_len|].
      unfold px_len. rewrite (hd_take1_drop inhabitant); [eapply IH; eauto|rewrite ?length_array_to_list; first [exact Hn|lia]].
    - destruct Ho as [Hn Ho].
      split_and!; try done; [proj_len|proj_len|proj_len|].
      unfold px_len. rewrite (hd_take1_drop inhabitant); [eapply IH; eauto|rewrite ?length_array_to_list; first [exact Hn|lia]].
    - destruct Ho as [Hn Ho]. unfold px_len.
      split_and!; try done; [proj_len|proj_len|proj_len|eapply IH; eauto].
    - destruct Ho as [Hn Ho]. unfold px_len. split_and!; try done; eapply IH; eauto.
    - destruct Ho as [Hn Ho]. change (list (~~𝔄)) in y. rewrite px_len_end //.
      split_and!; try done; rewrite ?length_take ?length_drop; unfold px_len; try (len_unify; lia).
      rewrite (hd_take1_drop inhabitant); [eapply IH; eauto|len_unify; lia].
    - destruct Ho as [Hn Ho]. change (list (~~𝔄)) in y.
      have Hf : ∀ n, px_len (ConstLength from) n = from by done.
      rewrite !Hf length_drop px_len_end; [|len_unify; lia].
      split_and!; try done; try (len_unify; proj_len). eapply IH; eauto.
  Qed.

  Lemma proj_ctx_vin {𝔄 𝔅} pjs (T: type 𝔄) (K: pctx 𝔅 𝔄) ty g s o ks y :
    proj_ctx pjs T K ty g s o → proj_idx_ok (proj_paths pjs) ks →
    idx_pxok (proj_paths pjs) → o ks y → lty_vin (pctx_plug K (OfTy ty)) y.
  Proof.
    intros H ???. apply lty_vin_plug. split_and!; [by eapply proj_ctx_pctx_vin|done|].
    by eapply proj_ctx_feq.
  Qed.

  (** A view of the projected place gives the facts of the index paths. *)
  Lemma proj_ctx_vin_pxok {𝔄 𝔅} pjs (T: type 𝔄) (K: pctx 𝔅 𝔄) ty g s o y :
    proj_ctx pjs T K ty g s o → pctx_vin K y → idx_pxok (proj_paths pjs).
  Proof.
    intros H. revert y. induction H; intros y Hv; cbn [pctx_vin] in Hv; simpl;
      try (by constructor); try by eauto.
    all: rewrite /idx_pxok; first [by destruct Hv as (_ & Hv & _); eapply IHproj_ctx|
      (try (constructor; [naive_solver|]));
      destruct Hv as (_ & _ & _ & _ & _ & [_ Hv] & _); by eapply IHproj_ctx|
      destruct Hv as (_ & _ & _ & _ & _ & (_ & _ & _ & Hv) & _); by eapply IHproj_ctx|
      destruct Hv as (_ & _ & _ & Hv); by eapply IHproj_ctx|
      destruct Hv as (_ & _ & _ & _ & _ & Hv & _); by eapply IHproj_ctx].
  Qed.
End proj_view.

Section comb.
  Context `{!typeG Σ}.
  Lemma typed_instr_frame_const {𝔄l 𝔅l ℭl} E L I (T: tctx 𝔄l) (T': tctx 𝔅l) (Tf: tctx ℭl) e tr :
    typed_instr E L I T e (const T') tr →
    typed_instr E L I (T h++ Tf) e (const (T' h++ Tf)) (trans_upper tr).
  Proof. apply typed_instr_frame. Qed.
End comb.

(** ** One step of the unfolding, and back *)

(** The context of a field (folded siblings). *)
Notation Kfield Lay tyb tya :=
  (PField Lay (hmap (λ _ ty, OfTy ty) tyb) PHole (hmap (λ _ ty, OfTy ty) tya)).

(** The context of a head field of a struct with a slice tail (the tail a leaf). *)
Notation Khead SL tyb tya te :=
  (GPField SL true (hmap (λ _ ty, OfTy ty) tyb) PHole
    (hmap (λ _ ty, OfTy ty) tya h++ +[OfTy (slice_ty te)])).

Section steps.
  Context `{!typeG Σ}.
  Local Arguments px_len : simpl never.

  (** *** A field *)

  Lemma proj_field_unfold {𝔄lb 𝔄 𝔄la ℭ} `{!TCForall Sized (𝔄lb ++ 𝔄 :: 𝔄la)} E L p Lay (K: pctx (structₛ Lay (𝔄lb ++ 𝔄 :: 𝔄la)) ℭ)
      `{!PctxNoShr K} `{!PctxVRoot K} (tyb: typel 𝔄lb) (ty: type 𝔄) (tya: typel 𝔄la) :
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K (OfTy (struct_ty Lay (tyb h++ ty +:: tya)))) +[]
      (pctx_plug (pctx_app K (Kfield Lay tyb tya)) (OfTy ty)) +[] 2
      (λ post '-[x], post -[x]).
  Proof.
    intros. rewrite pctx_plug_app /= -hmap_ofty_app. by apply ghost_unfold_vplace_struct.
  Qed.

  Lemma proj_field_fold {𝔄lb 𝔄 𝔄la ℭ} E L p Lay (K: pctx (structₛ Lay (𝔄lb ++ 𝔄 :: 𝔄la)) ℭ)
      `{!PctxNoShr K} `{!PctxVRoot K} (tyb: typel 𝔄lb) (ty: type 𝔄) (tya: typel 𝔄la) :
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug (pctx_app K (Kfield Lay tyb tya)) (OfTy ty)) +[]
      (pctx_plug K (OfTy (struct_ty Lay (tyb h++ ty +:: tya)))) +[] 2
      (λ post '-[x], post -[x]).
  Proof.
    intros Alv. rewrite pctx_plug_app /= -hmap_ofty_app. apply (ghost_fold_vplace_struct _ _ _ _ K).
    done.
  Qed.

  (** *** The pointee of an owned pointer (in either mode) *)

  Lemma proj_own_unfold {𝔄 ℭ} `{!Sized 𝔄} E L p (K: pctx (boxₛ 𝔄) ℭ) `{!PctxNoShr K}
      `{!PctxVRoot K} n (ty: type 𝔄) :
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K (OfTy (own_ty n ty))) +[]
      (pctx_plug (pctx_app K (POwn n PHole)) (OfTy ty)) +[] 2 (λ post '-[x], post -[x]).
  Proof. intros. rewrite pctx_plug_app /=. apply ghost_unfold_vplace_own_any; [apply _|apply _|left; apply sized|done]. Qed.

  Lemma proj_own_fold {𝔄 ℭ} `{!Sized 𝔄} E L p (K: pctx (boxₛ 𝔄) ℭ) `{!PctxNoShr K}
      `{!PctxVRoot K} n (ty: type 𝔄) :
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug (pctx_app K (POwn n PHole)) (OfTy ty)) +[]
      (pctx_plug K (OfTy (own_ty n ty))) +[] 2 (λ post '-[x], post -[x]).
  Proof.
    intros Alv. rewrite pctx_plug_app /=. apply (ghost_fold_vplace_own_any _ _ _ K).
    done.
  Qed.

  (** *** The referent of a unique borrow *)

  Lemma proj_uniq_unfold {𝔄 ℭ} E L p (K: pctx (uniq_borₛ 𝔄) ℭ) `{!PctxNoShr K}
      `{!PctxVRoot K} κ (ty: type 𝔄) :
    lctx_lft_alive E L (pctx_lft K ⊓ κ) →
    vplace_ghost E L p (pctx_plug K (OfTy (&uniq{κ} ty)%T)) +[]
      (pctx_plug (pctx_app K (PUniq κ PHole)) (OfTy ty)) +[] 2 (λ post '-[x], post -[x]).
  Proof. intros. rewrite pctx_plug_app /=. by apply ghost_unfold_vplace_uniq. Qed.

  Lemma proj_uniq_fold {𝔄 ℭ} E L p (K: pctx (uniq_borₛ 𝔄) ℭ) `{!PctxNoShr K}
      `{!PctxVRoot K} κ (ty: type 𝔄) :
    lctx_lft_alive E L (pctx_lft K ⊓ κ) →
    vplace_ghost E L p (pctx_plug (pctx_app K (PUniq κ PHole)) (OfTy ty)) +[]
      (pctx_plug K (OfTy (&uniq{κ} ty)%T)) +[] 2
      (λ post '-[x], λ mask π, ∀ d g idx,
        post -[(pctx_set K x.1 (uniq_bor_set_meta (pctx_get K x.1) d g idx), x.2)] mask π).
  Proof.
    intros Alv. rewrite pctx_plug_app /=. apply (ghost_fold_vplace_uniq _ _ _ K).

    eapply lctx_lft_alive_incl; [exact Alv|by apply lctx_lft_incl_intersect_l, lctx_lft_incl_refl].
  Qed.

  (** *** The sub-slice contexts of an element at an index *)

  Notation Ks1 ty px := (PConcatR (SliceLty ty) PHole px).
  Notation Ks2 ty px := (PConcatR (SliceLty ty) (PConcatL PHole (SliceLty ty) (ConstLength 1)) px).

  (** *** An element of an array or a slice, at the whole referent of a unique borrow *)

  Lemma proj_index_uarr_unfold {𝔄 𝔅} `{!Sized 𝔄} E L p n `{!ArrayLen n} (K: pctx (arrayₛ n 𝔄) 𝔅)
      `{!PctxNoShr K} `{!PctxVRoot K} (ty: type 𝔄) pi (w: ~~𝔄) :
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K (OfTy (array_ty n ty))) +[pi ◁ᵥ int_ty usize]
      (pctx_plug (pctx_app K (PAsSlice n ty (Kidx ty (VariableLength pi) w PHole))) (OfTy ty)) +[] (2 + (2 + (2 + 2)))
      (λ post '-[x; z], λ mask π,
        Z.to_nat z < n ∧ (px_len (VariableLength pi) 0 = Z.to_nat z → post -[x] mask π)).
  Proof.
    intros Alv.
    have Alv' : lctx_lft_alive E L (pctx_lft K).
    { done. }
    pose proof (ghost_unfold_vplace_asslice E L p n K ty Alv) as H1.
    pose proof (ghost_vplace_asslice_split_path E L p n K PHole ty pi
      ltac:(done) Alv') as H2.
    pose proof (ghost_vplace_asslice_split_const E L p n K (Ks1 ty (VariableLength pi))
      ty 1 ltac:(done) Alv') as H3.
    pose proof (ghost_vplace_asslice_subslice_to_array E L p n K
      (Ks2 ty (VariableLength pi)) ty 1 ltac:(done) Alv') as H4.
    cbv zeta in H2, H3, H4. cbn [pctx_plug] in H2, H3, H4.
    rewrite pctx_plug_app. cbn [pctx_plug].
    eapply vplace_ghost_tr_eq.
    { eapply vplace_ghost_seq; [exact (vplace_ghost_frame _ _ _ _ _ _ _ +[_] _ _ H1)|].
      eapply vplace_ghost_seq; [exact H2|].
      eapply vplace_ghost_seq; [exact H3|]. exact H4. }
    intros post [x [z []]] mask π [Hz Hpost]. rewrite /trans_upper /=.
    split; [proj_len|]. intros Hl. split; [proj_len|]. split; [proj_len|]. by apply Hpost.
  Qed.

  Lemma proj_index_uarr_fold {𝔄 𝔅} `{!Sized 𝔄} E L p n `{!ArrayLen n} (K: pctx (arrayₛ n 𝔄) 𝔅)
      `{!PctxNoShr K} `{!PctxVRoot K} (ty: type 𝔄) pi (w: ~~𝔄) :
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug (pctx_app K (PAsSlice n ty (Kidx ty (VariableLength pi) w PHole))) (OfTy ty)) +[]
      (pctx_plug K (OfTy (array_ty n ty))) +[pi ◁ᵥ int_ty usize] (2 + (2 + (2 + 2)))
      (λ post '-[x], post -[x; Z.of_nat (px_len (VariableLength pi) 0)]).
  Proof.
    intros Alv.
    have Alv' : lctx_lft_alive E L (pctx_lft K).
    { done. }
    pose proof (ghost_fold_vplace_asslice E L p n K ty Alv') as H1.
    pose proof (ghost_vplace_asslice_join_path E L p n K PHole ty pi
      ltac:(done) Alv') as H2.
    pose proof (ghost_vplace_asslice_join_const E L p n K (Ks1 ty (VariableLength pi))
      ty 1 ltac:(done) Alv') as H3.
    pose proof (ghost_vplace_asslice_array_to_subslice E L p n K
      (Ks2 ty (VariableLength pi)) ty 1 ltac:(done) Alv') as H4.
    cbv zeta in H2, H3, H4. cbn [pctx_plug] in H2, H3, H4.
    rewrite pctx_plug_app. cbn [pctx_plug].
    eapply vplace_ghost_tr_eq.
    { eapply vplace_ghost_seq; [exact H4|].
      eapply vplace_ghost_seq; [exact H3|].
      eapply vplace_ghost_seq; [exact H2|].
      exact (vplace_ghost_frame _ _ _ _ _ _ _ +[_] _ _ H1). }
    intros post [x []] mask π Hpost. done.
  Qed.

  Lemma proj_cindex_uarr_unfold {𝔄 𝔅} `{!Sized 𝔄} E L p n `{!ArrayLen n} (K: pctx (arrayₛ n 𝔄) 𝔅)
      `{!PctxNoShr K} `{!PctxVRoot K} (ty: type 𝔄) k (w: ~~𝔄) :
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K (OfTy (array_ty n ty))) +[]
      (pctx_plug (pctx_app K (PAsSlice n ty (Kidx ty (ConstLength k) w PHole))) (OfTy ty)) +[] (2 + (2 + (2 + 2)))
      (λ post '-[x], λ mask π, k < n ∧ post -[x] mask π).
  Proof.
    intros Alv.
    have Alv' : lctx_lft_alive E L (pctx_lft K).
    { done. }
    pose proof (ghost_unfold_vplace_asslice E L p n K ty Alv) as H1.
    pose proof (ghost_vplace_asslice_split_const E L p n K PHole ty k
      ltac:(done) Alv') as H2.
    pose proof (ghost_vplace_asslice_split_const E L p n K (Ks1 ty (ConstLength k))
      ty 1 ltac:(done) Alv') as H3.
    pose proof (ghost_vplace_asslice_subslice_to_array E L p n K
      (Ks2 ty (ConstLength k)) ty 1 ltac:(done) Alv') as H4.
    cbv zeta in H2, H3, H4. cbn [pctx_plug] in H2, H3, H4.
    rewrite pctx_plug_app. cbn [pctx_plug].
    eapply vplace_ghost_tr_eq.
    { eapply vplace_ghost_seq; [exact H1|].
      eapply vplace_ghost_seq; [exact H2|].
      eapply vplace_ghost_seq; [exact H3|]. exact H4. }
    intros post [x []] mask π [Hk Hpost]. rewrite /=.
    split; [proj_len|]. split; [proj_len|]. split; [proj_len|]. done.
  Qed.

  Lemma proj_cindex_uarr_fold {𝔄 𝔅} `{!Sized 𝔄} E L p n `{!ArrayLen n} (K: pctx (arrayₛ n 𝔄) 𝔅)
      `{!PctxNoShr K} `{!PctxVRoot K} (ty: type 𝔄) k (w: ~~𝔄) :
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug (pctx_app K (PAsSlice n ty (Kidx ty (ConstLength k) w PHole))) (OfTy ty)) +[]
      (pctx_plug K (OfTy (array_ty n ty))) +[] (2 + (2 + (2 + 2)))
      (λ post '-[x], post -[x]).
  Proof.
    intros Alv.
    have Alv' : lctx_lft_alive E L (pctx_lft K).
    { done. }
    pose proof (ghost_fold_vplace_asslice E L p n K ty Alv') as H1.
    pose proof (ghost_vplace_asslice_join_const E L p n K PHole ty k
      ltac:(done) Alv') as H2.
    pose proof (ghost_vplace_asslice_join_const E L p n K (Ks1 ty (ConstLength k))
      ty 1 ltac:(done) Alv') as H3.
    pose proof (ghost_vplace_asslice_array_to_subslice E L p n K
      (Ks2 ty (ConstLength k)) ty 1 ltac:(done) Alv') as H4.
    cbv zeta in H2, H3, H4. cbn [pctx_plug] in H2, H3, H4.
    rewrite pctx_plug_app. cbn [pctx_plug].
    eapply vplace_ghost_tr_eq.
    { eapply vplace_ghost_seq; [exact H4|].
      eapply vplace_ghost_seq; [exact H3|].
      eapply vplace_ghost_seq; [exact H2|]. exact H1. }
    intros post [x []] mask π Hpost. done.
  Qed.

  Lemma proj_index_uslice_unfold {𝔄 𝔅} `{!Sized 𝔄} E L p (K: pctx (sliceₛ 𝔄) 𝔅)
      `{!PctxNoShr K} `{!PctxVRoot K} κ (ty: type 𝔄) pi (w: ~~𝔄) :
    pctx_uend K = Some κ →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K (OfTy (slice_ty ty))) +[pi ◁ᵥ int_ty usize]
      (pctx_plug (pctx_app K (Kidx ty (VariableLength pi) w PHole)) (OfTy ty)) +[] (2 + (2 + (2 + 2)))
      (λ post '-[x; z], λ mask π, Z.to_nat z < length (pctx_get K x.1) ∧
        (px_len (VariableLength pi) 0 = Z.to_nat z → post -[x] mask π)).
  Proof.
    intros Hu Alv.
    have Alv' : lctx_lft_alive E L (pctx_lft K).
    { done. }
    pose proof (ghost_unfold_vplace_uniq_slice E L p K κ ty Hu Alv) as H1.
    pose proof (ghost_vplace_slice_split_path E L p K PHole ty pi (pctx_hnsl_uend K κ Hu)
      ltac:(done) Alv') as H2.
    pose proof (ghost_vplace_slice_split_const E L p K (Ks1 ty (VariableLength pi))
      ty 1 (pctx_hnsl_uend K κ Hu) ltac:(done) Alv') as H3.
    pose proof (ghost_vplace_slice_subslice_to_array E L p K
      (Ks2 ty (VariableLength pi)) ty 1 (pctx_hnsl_uend K κ Hu) ltac:(done)
      Alv') as H4.
    cbv zeta in H2, H3, H4. cbn [pctx_plug] in H2, H3, H4.
    rewrite pctx_plug_app. cbn [pctx_plug].
    eapply vplace_ghost_tr_eq.
    { eapply vplace_ghost_seq; [exact (vplace_ghost_frame _ _ _ _ _ _ _ +[_] _ _ H1)|].
      eapply vplace_ghost_seq; [exact H2|].
      eapply vplace_ghost_seq; [exact H3|]. exact H4. }
    intros post [x [z []]] mask π [Hz Hpost]. rewrite /trans_upper /=.
    split; [proj_len|]. intros Hl. split; [proj_len|]. split; [proj_len|]. by apply Hpost.
  Qed.

  Lemma proj_index_uslice_fold {𝔄 𝔅} `{!Sized 𝔄} E L p (K: pctx (sliceₛ 𝔄) 𝔅)
      `{!PctxNoShr K} `{!PctxVRoot K} κ (ty: type 𝔄) pi (w: ~~𝔄) :
    pctx_uend K = Some κ →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug (pctx_app K (Kidx ty (VariableLength pi) w PHole)) (OfTy ty)) +[]
      (pctx_plug K (OfTy (slice_ty ty))) +[pi ◁ᵥ int_ty usize] (2 + (2 + (2 + 2)))
      (λ post '-[x], post -[x; Z.of_nat (px_len (VariableLength pi) 0)]).
  Proof.
    intros Hu Alv.
    have Alv' : lctx_lft_alive E L (pctx_lft K).
    { done. }
    pose proof (ghost_fold_vplace_uniq_slice E L p K κ ty Hu Alv') as H1.
    pose proof (ghost_vplace_slice_join_path E L p K PHole ty pi (pctx_hnsl_uend K κ Hu)
      ltac:(done) Alv') as H2.
    pose proof (ghost_vplace_slice_join_const E L p K (Ks1 ty (VariableLength pi))
      ty 1 (pctx_hnsl_uend K κ Hu) ltac:(done) Alv') as H3.
    pose proof (ghost_vplace_slice_array_to_subslice E L p K
      (Ks2 ty (VariableLength pi)) ty 1 (pctx_hnsl_uend K κ Hu) ltac:(done)
      Alv') as H4.
    cbv zeta in H2, H3, H4. cbn [pctx_plug] in H2, H3, H4.
    rewrite pctx_plug_app. cbn [pctx_plug].
    eapply vplace_ghost_tr_eq.
    { eapply vplace_ghost_seq; [exact H4|].
      eapply vplace_ghost_seq; [exact H3|].
      eapply vplace_ghost_seq; [exact H2|].
      exact (vplace_ghost_frame _ _ _ _ _ _ _ +[_] _ _ H1). }
    intros post [x []] mask π Hpost. done.
  Qed.

  Lemma proj_cindex_uslice_unfold {𝔄 𝔅} `{!Sized 𝔄} E L p (K: pctx (sliceₛ 𝔄) 𝔅)
      `{!PctxNoShr K} `{!PctxVRoot K} κ (ty: type 𝔄) k (w: ~~𝔄) :
    pctx_uend K = Some κ →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K (OfTy (slice_ty ty))) +[]
      (pctx_plug (pctx_app K (Kidx ty (ConstLength k) w PHole)) (OfTy ty)) +[] (2 + (2 + (2 + 2)))
      (λ post '-[x], λ mask π, k < length (pctx_get K x.1) ∧ post -[x] mask π).
  Proof.
    intros Hu Alv.
    have Alv' : lctx_lft_alive E L (pctx_lft K).
    { done. }
    pose proof (ghost_unfold_vplace_uniq_slice E L p K κ ty Hu Alv) as H1.
    pose proof (ghost_vplace_slice_split_const E L p K PHole ty k (pctx_hnsl_uend K κ Hu)
      ltac:(done) Alv') as H2.
    pose proof (ghost_vplace_slice_split_const E L p K (Ks1 ty (ConstLength k))
      ty 1 (pctx_hnsl_uend K κ Hu) ltac:(done) Alv') as H3.
    pose proof (ghost_vplace_slice_subslice_to_array E L p K
      (Ks2 ty (ConstLength k)) ty 1 (pctx_hnsl_uend K κ Hu) ltac:(done)
      Alv') as H4.
    cbv zeta in H2, H3, H4. cbn [pctx_plug] in H2, H3, H4.
    rewrite pctx_plug_app. cbn [pctx_plug].
    eapply vplace_ghost_tr_eq.
    { eapply vplace_ghost_seq; [exact H1|].
      eapply vplace_ghost_seq; [exact H2|].
      eapply vplace_ghost_seq; [exact H3|]. exact H4. }
    intros post [x []] mask π [Hk Hpost]. rewrite /=.
    split; [proj_len|]. split; [proj_len|]. split; [proj_len|]. done.
  Qed.

  Lemma proj_cindex_uslice_fold {𝔄 𝔅} `{!Sized 𝔄} E L p (K: pctx (sliceₛ 𝔄) 𝔅)
      `{!PctxNoShr K} `{!PctxVRoot K} κ (ty: type 𝔄) k (w: ~~𝔄) :
    pctx_uend K = Some κ →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug (pctx_app K (Kidx ty (ConstLength k) w PHole)) (OfTy ty)) +[]
      (pctx_plug K (OfTy (slice_ty ty))) +[] (2 + (2 + (2 + 2)))
      (λ post '-[x], post -[x]).
  Proof.
    intros Hu Alv.
    have Alv' : lctx_lft_alive E L (pctx_lft K).
    { done. }
    pose proof (ghost_fold_vplace_uniq_slice E L p K κ ty Hu Alv') as H1.
    pose proof (ghost_vplace_slice_join_const E L p K PHole ty k (pctx_hnsl_uend K κ Hu)
      ltac:(done) Alv') as H2.
    pose proof (ghost_vplace_slice_join_const E L p K (Ks1 ty (ConstLength k))
      ty 1 (pctx_hnsl_uend K κ Hu) ltac:(done) Alv') as H3.
    pose proof (ghost_vplace_slice_array_to_subslice E L p K
      (Ks2 ty (ConstLength k)) ty 1 (pctx_hnsl_uend K κ Hu) ltac:(done)
      Alv') as H4.
    cbv zeta in H2, H3, H4. cbn [pctx_plug] in H2, H3, H4.
    rewrite pctx_plug_app. cbn [pctx_plug].
    eapply vplace_ghost_tr_eq.
    { eapply vplace_ghost_seq; [exact H4|].
      eapply vplace_ghost_seq; [exact H3|].
      eapply vplace_ghost_seq; [exact H2|]. exact H1. }
    intros post [x []] mask π Hpost. done.
  Qed.
  (** The whole referent of a unique borrow has the metadata of the place. *)
  Lemma pctx_gpos_uend_meta {𝔅 𝔄} (K: pctx 𝔅 𝔄) κ s :
    pctx_uend K = Some κ → wp_meta (pctx_gpos K s) = true.
  Proof.
    induction K in s |- *; simpl; try done; intros Hu; try by apply IHK.
    destruct K; try by apply IHK. done.
  Qed.

  Lemma proj_cindex_uslice_end_unfold {𝔄 𝔅} `{!Sized 𝔄} E L p (K: pctx (sliceₛ 𝔄) 𝔅)
      `{!PctxNoShr K} `{!PctxVRoot K} κ (ty: type 𝔄) k (w: ~~𝔄) :
    0 < k → pctx_uend K = Some κ →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K (OfTy (slice_ty ty))) +[]
      (pctx_plug (pctx_app K (Kidx ty (EndLength k) w PHole)) (OfTy ty)) +[] (2 + (2 + (2 + 2)))
      (λ post '-[x], λ mask π, k ≤ length (pctx_get K x.1) ∧ post -[x] mask π).
  Proof.
    intros Hk0 Hu Alv.
    have Alv' : lctx_lft_alive E L (pctx_lft K).
    { done. }
    pose proof (ghost_unfold_vplace_uniq_slice E L p K κ ty Hu Alv) as H1.
    pose proof (ghost_vplace_slice_split_end E L p K PHole ty k (pctx_hnsl_uend K κ Hu)
      ltac:(done) (pctx_gpos_uend_meta K κ _ Hu) Alv') as H2.
    pose proof (ghost_vplace_slice_split_const E L p K (Ks1 ty (EndLength k))
      ty 1 (pctx_hnsl_uend K κ Hu) ltac:(done) Alv') as H3.
    pose proof (ghost_vplace_slice_subslice_to_array E L p K
      (Ks2 ty (EndLength k)) ty 1 (pctx_hnsl_uend K κ Hu) ltac:(done)
      Alv') as H4.
    cbv zeta in H2, H3, H4. cbn [pctx_plug] in H2, H3, H4.
    rewrite pctx_plug_app. cbn [pctx_plug].
    eapply vplace_ghost_tr_eq.
    { eapply vplace_ghost_seq; [exact H1|].
      eapply vplace_ghost_seq; [exact H2|].
      eapply vplace_ghost_seq; [exact H3|]. exact H4. }
    intros post [x []] mask π [Hk Hpost]. rewrite /=.
    split; [proj_len|]. rewrite px_len_end; [|proj_len].
    split; [proj_len|]. split; [proj_len|]. done.
  Qed.

  Lemma proj_cindex_uslice_end_fold {𝔄 𝔅} `{!Sized 𝔄} E L p (K: pctx (sliceₛ 𝔄) 𝔅)
      `{!PctxNoShr K} `{!PctxVRoot K} κ (ty: type 𝔄) k (w: ~~𝔄) :
    pctx_uend K = Some κ →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug (pctx_app K (Kidx ty (EndLength k) w PHole)) (OfTy ty)) +[]
      (pctx_plug K (OfTy (slice_ty ty))) +[] (2 + (2 + (2 + 2)))
      (λ post '-[x], post -[x]).
  Proof.
    intros Hu Alv.
    have Alv' : lctx_lft_alive E L (pctx_lft K).
    { done. }
    pose proof (ghost_fold_vplace_uniq_slice E L p K κ ty Hu Alv') as H1.
    pose proof (ghost_vplace_slice_join_len E L p K PHole ty (EndLength k) (pctx_hnsl_uend K κ Hu)
      ltac:(done) Alv') as H2.
    pose proof (ghost_vplace_slice_join_const E L p K (Ks1 ty (EndLength k))
      ty 1 (pctx_hnsl_uend K κ Hu) ltac:(done) Alv') as H3.
    pose proof (ghost_vplace_slice_array_to_subslice E L p K
      (Ks2 ty (EndLength k)) ty 1 (pctx_hnsl_uend K κ Hu) ltac:(done)
      Alv') as H4.
    cbv zeta in H2, H3, H4. cbn [pctx_plug] in H2, H3, H4.
    rewrite pctx_plug_app. cbn [pctx_plug].
    eapply vplace_ghost_tr_eq.
    { eapply vplace_ghost_seq; [exact H4|].
      eapply vplace_ghost_seq; [exact H3|].
      eapply vplace_ghost_seq; [exact H2|]. exact H1. }
    intros post [x []] mask π Hpost. done.
  Qed.

  (** In a view, a projected place with closed index paths is well-formed (its pointees and
      elements are sized; a split at [EndLength] is at a position with the metadata of the
      slice). *)
  Lemma lty_wfg_proj_view_gen {𝔄 𝔅} pjs (T: type 𝔄) (K: pctx 𝔅 𝔄) ty g s o s0 :
    proj_ctx pjs T K ty g s o → Forall (λ pi, Closed [] pi) (proj_paths pjs) →
    wp_view s0 = true → wp_res s0 = false → wp_part s0 = false → wp_uk s0 = UNone →
    syn_sized 𝔄 = true ∨ wp_meta s0 = true → wp_root s0 = false →
    lty_wfg s0 (pctx_plug K (OfTy ty)).
  Proof.
    intros Hc. revert s0. induction Hc; intros s0 Hcl Hv Hr Hp Hk Hm Hrt; cbn [pctx_plug];
      try pose proof (Forall_inv Hcl) as Hpi.
    - split_and!; by rewrite /= ?Hp ?Hr ?Hk.
    - rewrite lty_wfg_struct ltys_wfg_app.
      split_and!; [by rewrite Hp|by rewrite Hr|by rewrite /= Hk|done|by rewrite Hrt| | |].
      + clear -Hk. induction tyb; constructor; [|done]. apply lty_wfg_leaf_any; [done..|]. rewrite /= Hk. by left.
      + apply IHHc; [done|..]; try by rewrite /= ?Hv ?Hk ?andb_false_r.
        match goal with Hs: Forall Sized _ |- _ =>
          destruct (struct_field_sized_or_tail _ Hs) as [?|[-> ->]]; [by left|] end.
        inv_hlist tya. destruct (syn_sized 𝔄) eqn:Hs; [by left|right].
        rewrite syn_sized_tstruct Hs in Hm. destruct Hm as [?|Hm]; [done|]. by rewrite /= Hm.
      + clear -Hk. induction tya; split; [|done]. apply lty_wfg_leaf_any; [done..|]. rewrite /= Hk. by left.
    - split_and!; [by rewrite Hp|by rewrite Hr|by rewrite /= Hk|]. apply IHHc; first [done|by eapply Forall_inv_tail|by rewrite /= ?Hv ?Hk ?andb_false_r|by right|
        left; apply Is_true_true_1, sized].
    - split_and!; [by rewrite Hp|by rewrite Hr|by rewrite /= Hk|]. apply IHHc; first [done|by eapply Forall_inv_tail|by rewrite /= ?Hv ?Hk ?andb_false_r|by right|
        left; apply Is_true_true_1, sized].
    - split_and!; [by rewrite Hp|by rewrite Hr|by rewrite /= Hk|]. apply IHHc; first [done|by eapply Forall_inv_tail|by rewrite /= ?Hv ?Hk ?andb_false_r|by right|
        left; apply Is_true_true_1, sized].
    - rewrite /=. rewrite Hp Hr Hk Hv. split_and!; try done; try exact sized. apply IHHc; first [done|by eapply Forall_inv_tail|by rewrite /= ?Hv ?Hk ?andb_false_r|by right|
        left; apply Is_true_true_1, sized].
    - rewrite /=. rewrite Hp Hr Hk Hv. split_and!; try done; try exact sized. apply IHHc; first [done|by eapply Forall_inv_tail|by rewrite /= ?Hv ?Hk ?andb_false_r|by right|
        left; apply Is_true_true_1, sized].
    - rewrite /=. rewrite Hp Hr Hk Hv. split_and!; try done; try exact sized. apply IHHc; first [done|by eapply Forall_inv_tail|by rewrite /= ?Hv ?Hk ?andb_false_r|by right|
        left; apply Is_true_true_1, sized].
    - rewrite /=. rewrite Hp Hr Hk Hv. split_and!; try done; try exact sized. apply IHHc; first [done|by eapply Forall_inv_tail|by rewrite /= ?Hv ?Hk ?andb_false_r|by right|
        left; apply Is_true_true_1, sized].
    - rewrite /=. rewrite Hp Hr Hk Hv. split_and!; try done; try exact sized; try lia.
      apply IHHc; first [done|by eapply Forall_inv_tail|by rewrite /= ?Hv ?Hk ?andb_false_r|by right|
        left; apply Is_true_true_1, sized].
    - rewrite /=. rewrite Hp Hr Hk Hv. split_and!; try done; try exact sized.
      apply IHHc; first [done|by eapply Forall_inv_tail|by rewrite /= ?Hv ?Hk ?andb_false_r|by right|
        left; apply Is_true_true_1, sized].
    - destruct Hm as [Hm|Hm]; [exfalso; apply (syn_sized_slice 𝔄); by rewrite Hm|].
      rewrite /=. rewrite Hp Hr Hk Hv. split_and!; try done; try exact sized; try lia.
      apply IHHc; first [done|by eapply Forall_inv_tail|by rewrite /= ?Hv ?Hk ?Hm ?andb_false_r|by right|
        left; apply Is_true_true_1, sized].
    - destruct Hm as [Hm|Hm]; [exfalso; apply (syn_sized_slice 𝔄); by rewrite Hm|].
      rewrite /=. rewrite Hp Hr Hk Hv. split_and!; try done; try exact sized; try lia.
      apply IHHc; first [done|by eapply Forall_inv_tail|by rewrite /= ?Hv ?Hk ?Hm ?andb_false_r|by right|
        left; apply Is_true_true_1, sized].
  Qed.

  Lemma lty_wfg_proj_view {𝔄 𝔅} pjs (T: type 𝔄) (K: pctx 𝔅 𝔄) ty g s o s0 :
    proj_ctx pjs T K ty g s o → Forall (λ pi, Closed [] pi) (proj_paths pjs) →
    wp_view s0 = true → wp_res s0 = false → wp_part s0 = false → wp_uk s0 = UNone →
    wp_meta s0 = true → wp_root s0 = false →
    lty_wfg s0 (pctx_plug K (OfTy ty)).
  Proof. intros. eapply lty_wfg_proj_view_gen; [done..|by right|done]. Qed.

  (** *** The referent of a shared reference: a view, changed at once along the rest *)

  Lemma proj_shr_unfold {𝔄 ℭ 𝔅} E L p (K: pctx (at_thin_ptrₛ 𝔄) ℭ) `{!PctxNoShr K} `{!PctxVRoot K}
      κ (ty: type 𝔄) pjs (K': pctx 𝔅 𝔄) tyh g s o :
    proj_ctx pjs ty K' tyh g s o →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K (OfTy (&shr{κ} ty)%T)) (idx_tctx (proj_paths pjs))
      (pctx_plug (pctx_app K (PShr κ K')) (OfTy tyh)) +[] (2 + 2)
      (λ post '(x -:: zs), λ mask π, o (idx_vals zs) (pctx_get K x.1).2 ∧
        (proj_idx_ok (proj_paths pjs) (idx_vals zs) → post -[x] mask π)).
  Proof.
    intros Hc Alv.
    pose proof (ghost_unfold_vplace_shr E L p K κ ty Alv) as H1.
    pose proof (ghost_change_vplace_shr_ctx E L p K κ PHole (OfTy ty) (pctx_plug K' (OfTy tyh))
      (idx_tctx (proj_paths pjs)) +[] -[]
      (λ zs, proj_idx_ok (proj_paths pjs) (idx_vals zs) ∧ idx_pxok (proj_paths pjs))
      (λ y zs, o (idx_vals zs) y) True) as H2.
    rewrite pctx_plug_app. cbn [pctx_plug].
    eapply vplace_ghost_tr_eq.
    { eapply vplace_ghost_seq; [exact (vplace_ghost_frame _ _ _ _ _ _ _ _ _ _ H1)|].
      apply H2.
      - done.
      - by eapply proj_ctx_fold.
      - by eapply lty_num_receipts_le_of_eq, proj_ctx_nrc.
      - intros zs [_ Hpx] _. eapply lty_wfg_proj_view; [done|exact (idx_pxok_closed _ Hpx)|done..].
      - iIntros (tid zs) "T". iDestruct (idx_tctx_ok with "T") as %[??].
        iDestruct (idx_tctx_pxok with "T") as %?. done.
      - intros zs y [??] Ho _. split; [done|]. by eapply proj_ctx_vin.
      - by iIntros. }
    intros post [x zs] mask π [Ho Hpost]. rewrite /trans_upper /=. split; [done|].
    intros [??]. by apply Hpost.
  Qed.

  Lemma proj_shr_fold {𝔄 ℭ 𝔅} E L p (K: pctx (at_thin_ptrₛ 𝔄) ℭ) `{!PctxNoShr K} `{!PctxVRoot K}
      κ (ty: type 𝔄) pjs (K': pctx 𝔅 𝔄) tyh g s o :
    proj_ctx pjs ty K' tyh g s o →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug (pctx_app K (PShr κ K')) (OfTy tyh)) +[]
      (pctx_plug K (OfTy (&shr{κ} ty)%T)) (idx_tctx (proj_paths pjs)) (2 + 2)
      (λ post '-[x], post (x -:: idx_models (proj_paths pjs))).
  Proof.
    intros Hc Alv. have Hf := proj_ctx_fold _ _ _ _ _ _ _ Hc.
    pose proof (ghost_fold_vplace_shr E L p K κ ty
      ltac:(done)) as H2.
    pose proof (ghost_change_vplace_shr_ctx E L p K κ PHole (pctx_plug K' (OfTy tyh)) (OfTy ty)
      +[] (idx_tctx (proj_paths pjs)) (idx_models (proj_paths pjs)) (λ _, True) (λ _ _, True)
      (idx_pxok (proj_paths pjs))) as H1.
    rewrite pctx_plug_app. cbn [pctx_plug].
    eapply vplace_ghost_tr_eq.
    { eapply vplace_ghost_seq; [ |exact (vplace_ghost_frame _ _ _ _ _ _ _ _ _ _ H2)].
      apply H1.
      - by rewrite /= ?Hf.
      - done.
      - apply lty_num_receipts_le_of_eq. symmetry. by eapply proj_ctx_nrc.
      - intros ? ? _. split_and!; done.
      - by iIntros.
      - intros _ y _ _ Hv. split; [|done]. apply lty_vin_plug in Hv as [Hv _].
        by eapply proj_ctx_vin_pxok.
      - intros ? tid D. iIntros "⧖". by iApply idx_tctx_intro. }
    intros post [x []] mask π Hpost. rewrite /trans_upper /=. split; [done|]. by intros _.
  Qed.
  (** *** The tail of a struct with a slice tail, at an index

      [b.data[i]] for [b: Box<S>] (an owned hole at a fat position) and [s.data[i]] for
      [s: &mut S] (the whole referent of a root unique borrow): the leaf [OfTy S] is unfolded into
      its fields with the tail as a leaf ([tctx_unfold_oplace_tstruct],
      [type_unfold_vplace_tstruct_instr]), the tail leaf becomes the slice place of its elements
      ([tctx_oplace_tstruct_tail_to_slice], [type_uniq_tstruct_tail_to_slice_instr]), which is
      split at the index as for a slice ([Kidx]). *)

  Lemma tstruct_place_pat {𝔄l 𝔅} SL (tyl: typel 𝔄l) (ty: type 𝔅) :
    pat_blk_lfts (lty_pat (GStructLty SL true (hmap (λ _ ty, OfTy ty) tyl h++ +[SliceLty ty]))) = [].
  Proof. rewrite /=. induction tyl as [|??? tyl IH]; [done|]. exact IH. Qed.


  (** The lifetimes of the hole of a context at a fat position (tail fields only). *)
  Lemma lctx_lft_alive_pctx_lft_fat E L {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxOwnedPath K} :
    pctx_fat K true = true → lctx_lft_alive E L (pctx_lft K).
  Proof.
    rename select (PctxOwnedPath K) into HK. rewrite /PctxOwnedPath in HK.
    induction K; simpl in *; try done; [intros _; apply lctx_lft_alive_static|].
    intros [_ ?]%andb_prop. by apply IHK.
  Qed.

  Lemma pctx_fat_app {ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) (K2: pctx ℭ 𝔅) b :
    pctx_fat (pctx_app K1 K2) b = pctx_fat K1 (pctx_fat K2 b).
  Proof. induction K1; simpl; by rewrite ?IHK1. Qed.

  Lemma pctx_no_shr_app_owned {ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) `{!PctxOwnedPath K1} (K2: pctx ℭ 𝔅)
      `{!PctxNoShr K2} : PctxNoShr (pctx_app K1 K2).
  Proof.
    rename select (PctxOwnedPath K1) into H1. rename select (PctxNoShr K2) into H2.
    rewrite /PctxOwnedPath in H1. rewrite /PctxNoShr. induction K1; simpl in *; try done; auto.
  Qed.

  Lemma proj_tindex_own_unfold {𝔄l 𝔄 𝔅} `{!TCForall Sized 𝔄l} `{!Sized 𝔄} E L p m SL
      (K0: pctx (tstructₛ SL (𝔄l ++ [sliceₛ 𝔄])) 𝔅) `{!PctxOwnedPath K0} (tyl: typel 𝔄l) (ty: type 𝔄)
      pi (w: ~~𝔄) :
    pctx_fat K0 true = true →
    vplace_ghost E L p (pctx_plug (POwn m K0) (OfTy (tstruct_ty SL (tyl h++ +[slice_ty ty])))) +[pi ◁ᵥ int_ty usize]
      (pctx_plug (pctx_app (POwn m K0) (GPField SL true (hmap (λ _ ty, OfTy ty) tyl)
        (Kidx ty (VariableLength pi) w PHole) +[])) (OfTy ty)) +[] (0 + (2 + (2 + 2)))
      (λ post '-[x; z], λ mask π,
        Z.to_nat z < length (plast (pctx_get K0 x.1.2)) ∧
        (px_len (VariableLength pi) 0 = Z.to_nat z → post -[x] mask π)).
  Proof.
    intros Hf. set lb := hmap (λ _ ty, OfTy ty) tyl.
    set Kt := POwn m (pctx_app K0 (GPField SL true lb PHole +[])).
    have ? : PctxNoShr Kt by apply (pctx_no_shr_app_owned K0 _).
    have Hft : pctx_fat (pctx_app K0 (GPField SL true lb PHole +[])) true = true
      by rewrite pctx_fat_app.
    have Hh : pctx_hnsl Kt by exact (pctx_hnsl_fat _ true Hft).
    have ? : PctxOwnedPath (pctx_app K0 (GPField SL true lb PHole +[])).
    { apply pctx_owned_app; [apply _|done]. }
    have Alv' : lctx_lft_alive E L (pctx_lft Kt).
    { exact (lctx_lft_alive_pctx_lft_fat E L _ Hft). }
    pose proof (vplace_ghost_seq _ _ _ _ _ _ _ _ _ _ _ _ _ (ghost_unfold_oplace_tstruct E L p m SL K0 tyl ty (pctx_fat_hfat K0 true Hf))
      (ghost_oplace_tstruct_tail_to_slice E L p m SL K0 lb ty (pctx_fat_hfat K0 true Hf))) as H01.
    pose proof (H01) as H1.
    pose proof (ghost_vplace_slice_split_path E L p Kt PHole ty pi
      Hh ltac:(done) Alv') as H2.
    pose proof (ghost_vplace_slice_split_const E L p Kt (Ks1 ty (VariableLength pi))
      ty 1 Hh ltac:(done) Alv') as H3.
    pose proof (ghost_vplace_slice_subslice_to_array E L p Kt
      (Ks2 ty (VariableLength pi)) ty 1 Hh ltac:(done) Alv') as H4.
    cbv zeta in H2, H3, H4. rewrite /Kt in H2 H3 H4. cbn [pctx_plug] in H1, H2, H3, H4.
    rewrite !pctx_plug_app in H2 H3 H4. cbn [pctx_plug] in H2, H3, H4.
    cbn [pctx_app pctx_plug]. rewrite pctx_plug_app. cbn [pctx_plug].
    eapply vplace_ghost_tr_eq.
    { eapply vplace_ghost_seq; [exact (vplace_ghost_frame _ _ _ _ _ _ _ +[_] _ _ H1)|].
      eapply vplace_ghost_seq; [exact H2|].
      eapply vplace_ghost_seq; [exact H3|]. exact H4. }
    intros post [x [z []]] mask π [Hz Hpost]. rewrite /plast in Hz.
    rewrite /trans_upper /compose /= !pctx_get_app /=.
    split; [proj_len|]. intros Hl. split; [proj_len|]. split; [proj_len|]. by apply Hpost.
  Qed.

  Lemma proj_tindex_own_fold {𝔄l 𝔄 𝔅} `{!Sized 𝔄} E L p m SL
      (K0: pctx (tstructₛ SL (𝔄l ++ [sliceₛ 𝔄])) 𝔅) `{!PctxOwnedPath K0} (tyl: typel 𝔄l) (ty: type 𝔄)
      pi (w: ~~𝔄) :
    pctx_fat K0 true = true →
    vplace_ghost E L p (pctx_plug (pctx_app (POwn m K0) (GPField SL true (hmap (λ _ ty, OfTy ty) tyl)
        (Kidx ty (VariableLength pi) w PHole) +[])) (OfTy ty)) +[]
      (pctx_plug (POwn m K0) (OfTy (tstruct_ty SL (tyl h++ +[slice_ty ty])))) +[pi ◁ᵥ int_ty usize] (2 + (2 + (2 + 0)))
      (λ post '-[x], post -[x; Z.of_nat (px_len (VariableLength pi) 0)]).
  Proof.
    intros Hf. set lb := hmap (λ _ ty, OfTy ty) tyl.
    set Kt := POwn m (pctx_app K0 (GPField SL true lb PHole +[])).
    have ? : PctxNoShr Kt by apply (pctx_no_shr_app_owned K0 _).
    have Hft : pctx_fat (pctx_app K0 (GPField SL true lb PHole +[])) true = true
      by rewrite pctx_fat_app.
    have Hh : pctx_hnsl Kt by exact (pctx_hnsl_fat _ true Hft).
    have ? : PctxOwnedPath (pctx_app K0 (GPField SL true lb PHole +[])).
    { apply pctx_owned_app; [apply _|done]. }
    have Alv' : lctx_lft_alive E L (pctx_lft Kt).
    { exact (lctx_lft_alive_pctx_lft_fat E L _ Hft). }
    pose proof (vplace_ghost_seq _ _ _ _ _ _ _ _ _ _ _ _ _ (ghost_oplace_tstruct_slice_to_tail E L p m SL K0 lb ty (pctx_fat_hfat K0 true Hf))
      (ghost_fold_oplace_tstruct E L p m SL K0 tyl ty (pctx_fat_hfat K0 true Hf))) as H01.
    pose proof (H01) as H1.
    pose proof (ghost_vplace_slice_join_path E L p Kt PHole ty pi
      Hh ltac:(done) Alv') as H2.
    pose proof (ghost_vplace_slice_join_const E L p Kt (Ks1 ty (VariableLength pi))
      ty 1 Hh ltac:(done) Alv') as H3.
    pose proof (ghost_vplace_slice_array_to_subslice E L p Kt
      (Ks2 ty (VariableLength pi)) ty 1 Hh ltac:(done) Alv') as H4.
    cbv zeta in H2, H3, H4. rewrite /Kt in H2 H3 H4. cbn [pctx_plug] in H1, H2, H3, H4.
    rewrite !pctx_plug_app in H2 H3 H4. cbn [pctx_plug] in H2, H3, H4.
    cbn [pctx_app pctx_plug]. rewrite pctx_plug_app. cbn [pctx_plug].
    eapply vplace_ghost_tr_eq.
    { eapply vplace_ghost_seq; [exact H4|].
      eapply vplace_ghost_seq; [exact H3|].
      eapply vplace_ghost_seq; [exact H2|].
      exact (vplace_ghost_frame _ _ _ _ _ _ _ +[_] _ _ H1). }
    intros post [x []] mask π Hpost. done.
  Qed.

  (** The same at a constant index [k] (the tail split at [k] and [1]). *)
  Lemma proj_tcindex_own_unfold {𝔄l 𝔄 𝔅} `{!TCForall Sized 𝔄l} `{!Sized 𝔄} E L p m SL
      (K0: pctx (tstructₛ SL (𝔄l ++ [sliceₛ 𝔄])) 𝔅) `{!PctxOwnedPath K0} (tyl: typel 𝔄l) (ty: type 𝔄)
      k (w: ~~𝔄) :
    pctx_fat K0 true = true →
    vplace_ghost E L p (pctx_plug (POwn m K0) (OfTy (tstruct_ty SL (tyl h++ +[slice_ty ty])))) +[]
      (pctx_plug (pctx_app (POwn m K0) (GPField SL true (hmap (λ _ ty, OfTy ty) tyl)
        (Kidx ty (ConstLength k) w PHole) +[])) (OfTy ty)) +[] (0 + (2 + (2 + 2)))
      (λ post '-[x], λ mask π, k < length (plast (pctx_get K0 x.1.2)) ∧ post -[x] mask π).
  Proof.
    intros Hf. set lb := hmap (λ _ ty, OfTy ty) tyl.
    set Kt := POwn m (pctx_app K0 (GPField SL true lb PHole +[])).
    have ? : PctxNoShr Kt by apply (pctx_no_shr_app_owned K0 _).
    have Hft : pctx_fat (pctx_app K0 (GPField SL true lb PHole +[])) true = true
      by rewrite pctx_fat_app.
    have Hh : pctx_hnsl Kt by exact (pctx_hnsl_fat _ true Hft).
    have ? : PctxOwnedPath (pctx_app K0 (GPField SL true lb PHole +[])).
    { apply pctx_owned_app; [apply _|done]. }
    have Alv' : lctx_lft_alive E L (pctx_lft Kt).
    { exact (lctx_lft_alive_pctx_lft_fat E L _ Hft). }
    pose proof (vplace_ghost_seq _ _ _ _ _ _ _ _ _ _ _ _ _ (ghost_unfold_oplace_tstruct E L p m SL K0 tyl ty (pctx_fat_hfat K0 true Hf))
      (ghost_oplace_tstruct_tail_to_slice E L p m SL K0 lb ty (pctx_fat_hfat K0 true Hf))) as H01.
    pose proof (H01) as H1.
    pose proof (ghost_vplace_slice_split_const E L p Kt PHole ty k
      Hh ltac:(done) Alv') as H2.
    pose proof (ghost_vplace_slice_split_const E L p Kt (Ks1 ty (ConstLength k))
      ty 1 Hh ltac:(done) Alv') as H3.
    pose proof (ghost_vplace_slice_subslice_to_array E L p Kt
      (Ks2 ty (ConstLength k)) ty 1 Hh ltac:(done) Alv') as H4.
    cbv zeta in H2, H3, H4. rewrite /Kt in H2 H3 H4. cbn [pctx_plug] in H1, H2, H3, H4.
    rewrite !pctx_plug_app in H2 H3 H4. cbn [pctx_plug] in H2, H3, H4.
    cbn [pctx_app pctx_plug]. rewrite pctx_plug_app. cbn [pctx_plug].
    eapply vplace_ghost_tr_eq.
    { eapply vplace_ghost_seq; [exact H1|].
      eapply vplace_ghost_seq; [exact H2|].
      eapply vplace_ghost_seq; [exact H3|]. exact H4. }
    intros post [x []] mask π [Hk Hpost]. rewrite /plast in Hk.
    rewrite /trans_upper /compose /= !pctx_get_app /=.
    split; [proj_len|]. split; [proj_len|]. split; [proj_len|]. done.
  Qed.

  Lemma proj_tcindex_own_fold {𝔄l 𝔄 𝔅} `{!Sized 𝔄} E L p m SL
      (K0: pctx (tstructₛ SL (𝔄l ++ [sliceₛ 𝔄])) 𝔅) `{!PctxOwnedPath K0} (tyl: typel 𝔄l) (ty: type 𝔄)
      k (w: ~~𝔄) :
    pctx_fat K0 true = true →
    vplace_ghost E L p (pctx_plug (pctx_app (POwn m K0) (GPField SL true (hmap (λ _ ty, OfTy ty) tyl)
        (Kidx ty (ConstLength k) w PHole) +[])) (OfTy ty)) +[]
      (pctx_plug (POwn m K0) (OfTy (tstruct_ty SL (tyl h++ +[slice_ty ty])))) +[] (2 + (2 + (2 + 0)))
      (λ post '-[x], post -[x]).
  Proof.
    intros Hf. set lb := hmap (λ _ ty, OfTy ty) tyl.
    set Kt := POwn m (pctx_app K0 (GPField SL true lb PHole +[])).
    have ? : PctxNoShr Kt by apply (pctx_no_shr_app_owned K0 _).
    have Hft : pctx_fat (pctx_app K0 (GPField SL true lb PHole +[])) true = true
      by rewrite pctx_fat_app.
    have Hh : pctx_hnsl Kt by exact (pctx_hnsl_fat _ true Hft).
    have ? : PctxOwnedPath (pctx_app K0 (GPField SL true lb PHole +[])).
    { apply pctx_owned_app; [apply _|done]. }
    have Alv' : lctx_lft_alive E L (pctx_lft Kt).
    { exact (lctx_lft_alive_pctx_lft_fat E L _ Hft). }
    pose proof (vplace_ghost_seq _ _ _ _ _ _ _ _ _ _ _ _ _ (ghost_oplace_tstruct_slice_to_tail E L p m SL K0 lb ty (pctx_fat_hfat K0 true Hf))
      (ghost_fold_oplace_tstruct E L p m SL K0 tyl ty (pctx_fat_hfat K0 true Hf))) as H01.
    pose proof (H01) as H1.
    pose proof (ghost_vplace_slice_join_const E L p Kt PHole ty k
      Hh ltac:(done) Alv') as H2.
    pose proof (ghost_vplace_slice_join_const E L p Kt (Ks1 ty (ConstLength k))
      ty 1 Hh ltac:(done) Alv') as H3.
    pose proof (ghost_vplace_slice_array_to_subslice E L p Kt
      (Ks2 ty (ConstLength k)) ty 1 Hh ltac:(done) Alv') as H4.
    cbv zeta in H2, H3, H4. rewrite /Kt in H2 H3 H4. cbn [pctx_plug] in H1, H2, H3, H4.
    rewrite !pctx_plug_app in H2 H3 H4. cbn [pctx_plug] in H2, H3, H4.
    cbn [pctx_app pctx_plug]. rewrite pctx_plug_app. cbn [pctx_plug].
    eapply vplace_ghost_tr_eq.
    { eapply vplace_ghost_seq; [exact H4|].
      eapply vplace_ghost_seq; [exact H3|].
      eapply vplace_ghost_seq; [exact H2|]. exact H1. }
    intros post [x []] mask π Hpost. done.
  Qed.

  (** An element of the slice pointee of a root box ([Box<[T]>]): the pointee unfolded to the
      slice place of its elements ([ghost_unfold_oroot_slice]), split at the index and at
      [1]; and back. *)
  Lemma proj_index_oslice_unfold {𝔄} `{!Sized 𝔄} E L p m (ty: type 𝔄) pi (w: ~~𝔄) :
    let K := POwn m (PHole (𝔅:=sliceₛ 𝔄)) in
    vplace_ghost E L p (pctx_plug K (OfTy (slice_ty ty))) +[pi ◁ᵥ int_ty usize]
      (pctx_plug (pctx_app K (Kidx ty (VariableLength pi) w PHole)) (OfTy ty)) +[] (0 + (2 + (2 + 2)))
      (λ post '-[x; z], λ mask π, Z.to_nat z < length (pctx_get K x.1) ∧
        (px_len (VariableLength pi) 0 = Z.to_nat z → post -[x] mask π)).
  Proof.
    intros K. have Hh : pctx_hnsl K by done.
    have Alv : lctx_lft_alive E L (pctx_lft K)
      by exact (lctx_lft_alive_pctx_lft_fat E L (PHole (𝔅:=sliceₛ 𝔄)) eq_refl).
    pose proof (ghost_unfold_oroot_slice E L p m ty) as H1.
    pose proof (ghost_vplace_slice_split_path E L p K PHole ty pi Hh ltac:(done) Alv) as H2.
    pose proof (ghost_vplace_slice_split_const E L p K (Ks1 ty (VariableLength pi))
      ty 1 Hh ltac:(done) Alv) as H3.
    pose proof (ghost_vplace_slice_subslice_to_array E L p K
      (Ks2 ty (VariableLength pi)) ty 1 Hh ltac:(done) Alv) as H4.
    cbv zeta in H2, H3, H4. rewrite /K in H2 H3 H4. cbn [pctx_plug] in H1, H2, H3, H4.
    rewrite /K pctx_plug_app. cbn [pctx_plug].
    eapply vplace_ghost_tr_eq.
    { eapply vplace_ghost_seq; [exact (vplace_ghost_frame _ _ _ _ _ _ _ +[_] _ _ H1)|].
      eapply vplace_ghost_seq; [exact H2|].
      eapply vplace_ghost_seq; [exact H3|]. exact H4. }
    intros post [x [z []]] mask π [Hz Hpost]. cbn [pctx_get] in Hz. rewrite /trans_upper /=.
    split; [proj_len|]. intros Hl. split; [proj_len|]. split; [proj_len|]. by apply Hpost.
  Qed.

  Lemma proj_index_oslice_fold {𝔄} `{!Sized 𝔄} E L p m (ty: type 𝔄) pi (w: ~~𝔄) :
    let K := POwn m (PHole (𝔅:=sliceₛ 𝔄)) in
    vplace_ghost E L p (pctx_plug (pctx_app K (Kidx ty (VariableLength pi) w PHole)) (OfTy ty)) +[]
      (pctx_plug K (OfTy (slice_ty ty))) +[pi ◁ᵥ int_ty usize] (2 + (2 + (2 + 0)))
      (λ post '-[x], post -[x; Z.of_nat (px_len (VariableLength pi) 0)]).
  Proof.
    intros K. have Hh : pctx_hnsl K by done.
    have Alv : lctx_lft_alive E L (pctx_lft K)
      by exact (lctx_lft_alive_pctx_lft_fat E L (PHole (𝔅:=sliceₛ 𝔄)) eq_refl).
    pose proof (ghost_fold_oroot_slice E L p m ty) as H1.
    pose proof (ghost_vplace_slice_join_path E L p K PHole ty pi Hh ltac:(done) Alv) as H2.
    pose proof (ghost_vplace_slice_join_const E L p K (Ks1 ty (VariableLength pi))
      ty 1 Hh ltac:(done) Alv) as H3.
    pose proof (ghost_vplace_slice_array_to_subslice E L p K
      (Ks2 ty (VariableLength pi)) ty 1 Hh ltac:(done) Alv) as H4.
    cbv zeta in H2, H3, H4. rewrite /K in H2 H3 H4. cbn [pctx_plug] in H1, H2, H3, H4.
    rewrite /K pctx_plug_app. cbn [pctx_plug].
    eapply vplace_ghost_tr_eq.
    { eapply vplace_ghost_seq; [exact H4|].
      eapply vplace_ghost_seq; [exact H3|].
      eapply vplace_ghost_seq; [exact H2|].
      exact (vplace_ghost_frame _ _ _ _ _ _ _ +[_] _ _ H1). }
    intros post [x []] mask π Hpost. done.
  Qed.

  Lemma proj_cindex_oslice_unfold {𝔄} `{!Sized 𝔄} E L p m (ty: type 𝔄) k (w: ~~𝔄) :
    let K := POwn m (PHole (𝔅:=sliceₛ 𝔄)) in
    vplace_ghost E L p (pctx_plug K (OfTy (slice_ty ty))) +[]
      (pctx_plug (pctx_app K (Kidx ty (ConstLength k) w PHole)) (OfTy ty)) +[] (0 + (2 + (2 + 2)))
      (λ post '-[x], λ mask π, k < length (pctx_get K x.1) ∧ post -[x] mask π).
  Proof.
    intros K. have Hh : pctx_hnsl K by done.
    have Alv : lctx_lft_alive E L (pctx_lft K)
      by exact (lctx_lft_alive_pctx_lft_fat E L (PHole (𝔅:=sliceₛ 𝔄)) eq_refl).
    pose proof (ghost_unfold_oroot_slice E L p m ty) as H1.
    pose proof (ghost_vplace_slice_split_const E L p K PHole ty k Hh ltac:(done) Alv) as H2.
    pose proof (ghost_vplace_slice_split_const E L p K (Ks1 ty (ConstLength k))
      ty 1 Hh ltac:(done) Alv) as H3.
    pose proof (ghost_vplace_slice_subslice_to_array E L p K
      (Ks2 ty (ConstLength k)) ty 1 Hh ltac:(done) Alv) as H4.
    cbv zeta in H2, H3, H4. rewrite /K in H2 H3 H4. cbn [pctx_plug] in H1, H2, H3, H4.
    rewrite /K pctx_plug_app. cbn [pctx_plug].
    eapply vplace_ghost_tr_eq.
    { eapply vplace_ghost_seq; [exact H1|].
      eapply vplace_ghost_seq; [exact H2|].
      eapply vplace_ghost_seq; [exact H3|]. exact H4. }
    intros post [x []] mask π [Hk Hpost]. cbn [pctx_get] in Hk. rewrite /=.
    split; [proj_len|]. split; [proj_len|]. split; [proj_len|]. done.
  Qed.

  Lemma proj_cindex_oslice_fold {𝔄} `{!Sized 𝔄} E L p m (ty: type 𝔄) k (w: ~~𝔄) :
    let K := POwn m (PHole (𝔅:=sliceₛ 𝔄)) in
    vplace_ghost E L p (pctx_plug (pctx_app K (Kidx ty (ConstLength k) w PHole)) (OfTy ty)) +[]
      (pctx_plug K (OfTy (slice_ty ty))) +[] (2 + (2 + (2 + 0)))
      (λ post '-[x], post -[x]).
  Proof.
    intros K. have Hh : pctx_hnsl K by done.
    have Alv : lctx_lft_alive E L (pctx_lft K)
      by exact (lctx_lft_alive_pctx_lft_fat E L (PHole (𝔅:=sliceₛ 𝔄)) eq_refl).
    pose proof (ghost_fold_oroot_slice E L p m ty) as H1.
    pose proof (ghost_vplace_slice_join_const E L p K PHole ty k Hh ltac:(done) Alv) as H2.
    pose proof (ghost_vplace_slice_join_const E L p K (Ks1 ty (ConstLength k))
      ty 1 Hh ltac:(done) Alv) as H3.
    pose proof (ghost_vplace_slice_array_to_subslice E L p K
      (Ks2 ty (ConstLength k)) ty 1 Hh ltac:(done) Alv) as H4.
    cbv zeta in H2, H3, H4. rewrite /K in H2 H3 H4. cbn [pctx_plug] in H1, H2, H3, H4.
    rewrite /K pctx_plug_app. cbn [pctx_plug].
    eapply vplace_ghost_tr_eq.
    { eapply vplace_ghost_seq; [exact H4|].
      eapply vplace_ghost_seq; [exact H3|].
      eapply vplace_ghost_seq; [exact H2|]. exact H1. }
    intros post [x []] mask π Hpost. done.
  Qed.

  Lemma pctx_no_shr_app {ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) (K2: pctx ℭ 𝔅) :
    PctxNoShr K1 → PctxNoShr K2 → PctxNoShr (pctx_app K1 K2).
  Proof. rewrite /PctxNoShr. induction K1; simpl; auto. Qed.

  (** *** A nonempty sub-array of an array anywhere below no shared reference

      The array is the slice place of its elements, split at [from] and at [from + k]; the
      part of [k > 0] elements is seen as the array of its elements, folded into a leaf. *)
  Notation Ks2k ty from k :=
    (PConcatR (SliceLty ty) (PConcatL PHole (SliceLty ty) (ConstLength k)) (ConstLength from)).

  Lemma proj_subslice_uarr_unfold {𝔄 𝔅} `{!Sized 𝔄} E L p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (ty: type 𝔄) from k `{!ArrayLen k}
      (w: ~~(arrayₛ k 𝔄)) :
    0 < k →
    lctx_lft_alive E L (pctx_lft K) →
    lctx_lft_alive E L (pctx_lft (pctx_app K (PAsSlice n ty (Ksub ty from k w PHole)))) →
    vplace_ghost E L p (pctx_plug K (OfTy (array_ty n ty))) +[]
      (pctx_plug (pctx_app K (PAsSlice n ty (Ksub ty from k w PHole))) (OfTy (array_ty k ty))) +[]
      (2 + (2 + (2 + (2 + 2))))
      (λ post '-[x], λ mask π, from + k ≤ n ∧ post -[x] mask π).
  Proof.
    intros Hk Alv Alvk.
    have Alv' : lctx_lft_alive E L (pctx_lft K).
    { done. }
    have ? : PctxNoShr (pctx_app K (PAsSlice n ty (Ksub ty from k w PHole))).
    { apply pctx_no_shr_app; [done|]. by rewrite /PctxNoShr. }
    pose proof (ghost_unfold_vplace_asslice E L p n K ty Alv) as H1.
    pose proof (ghost_vplace_asslice_split_const E L p n K PHole ty from
      ltac:(done) Alv') as H2.
    pose proof (ghost_vplace_asslice_split_const E L p n K (Ks1 ty (ConstLength from))
      ty k ltac:(done) Alv') as H3.
    pose proof (ghost_vplace_asslice_subslice_to_asarray E L p n K (Ks2k ty from k) ty k w Hk
      ltac:(done) Alv') as H4.
    have Alvk' : lctx_lft_alive E L (pctx_lft (pctx_app K (PAsSlice n ty (Ksub ty from k w PHole)))).
    { done. }
    pose proof (ghost_fold_vplace_asslice E L p k (pctx_app K (PAsSlice n ty (Ksub ty from k w PHole))) ty
      Alvk') as H5.
    cbv zeta in H2, H3, H4. cbn [pctx_plug] in H2, H3, H4.
    rewrite !pctx_plug_app in H5 |- *. cbn [pctx_plug] in H5 |- *.
    eapply vplace_ghost_tr_eq.
    { eapply vplace_ghost_seq; [exact H1|].
      eapply vplace_ghost_seq; [exact H2|].
      eapply vplace_ghost_seq; [exact H3|].
      eapply vplace_ghost_seq; [exact H4|]. exact H5. }
    intros post [x []] mask π [Hk' Hpost]. rewrite /=.
    split; [proj_len|]. split; [proj_len|]. split; [proj_len|]. done.
  Qed.

  Lemma proj_subslice_uarr_fold {𝔄 𝔅} `{!Sized 𝔄} E L p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (ty: type 𝔄) from k `{!ArrayLen k}
      (w: ~~(arrayₛ k 𝔄)) :
    0 < k →
    lctx_lft_alive E L (pctx_lft K) →
    lctx_lft_alive E L (pctx_lft (pctx_app K (PAsSlice n ty (Ksub ty from k w PHole)))) →
    vplace_ghost E L p
      (pctx_plug (pctx_app K (PAsSlice n ty (Ksub ty from k w PHole))) (OfTy (array_ty k ty))) +[]
      (pctx_plug K (OfTy (array_ty n ty))) +[] (2 + (2 + (2 + (2 + 2))))
      (λ post '-[x], post -[x]).
  Proof.
    intros Hk Alv Alvk.
    have Alv' : lctx_lft_alive E L (pctx_lft K).
    { done. }
    have ? : PctxNoShr (pctx_app K (PAsSlice n ty (Ksub ty from k w PHole))).
    { apply pctx_no_shr_app; [done|]. by rewrite /PctxNoShr. }
    pose proof (ghost_unfold_vplace_asslice E L p k (pctx_app K (PAsSlice n ty (Ksub ty from k w PHole)))
      ty Alvk) as H5.
    pose proof (ghost_vplace_asslice_asarray_to_subslice E L p n K (Ks2k ty from k) ty k w Hk
      ltac:(done) Alv') as H4.
    pose proof (ghost_vplace_asslice_join_const E L p n K (Ks1 ty (ConstLength from))
      ty k ltac:(done) Alv') as H3.
    pose proof (ghost_vplace_asslice_join_const E L p n K PHole ty from
      ltac:(done) Alv') as H2.
    pose proof (ghost_fold_vplace_asslice E L p n K ty Alv') as H1.
    cbv zeta in H2, H3, H4. cbn [pctx_plug] in H2, H3, H4.
    rewrite !pctx_plug_app in H5 |- *. cbn [pctx_plug] in H5 |- *.
    eapply vplace_ghost_tr_eq.
    { eapply vplace_ghost_seq; [exact H5|].
      eapply vplace_ghost_seq; [exact H4|].
      eapply vplace_ghost_seq; [exact H3|].
      eapply vplace_ghost_seq; [exact H2|]. exact H1. }
    intros post [x []] mask π Hpost. done.
  Qed.

  Lemma pctx_sstep_app {ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) (K2: pctx ℭ 𝔅) :
    pctx_sstep K1 → pctx_sstep (pctx_app K1 K2).
  Proof. induction K1; simpl; intros; try done; auto. Qed.

  Lemma pctx_hnsl_app {ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) (K2: pctx ℭ 𝔅) :
    pctx_hnsl K1 → pctx_hnsl K2 → pctx_hnsl (pctx_app K1 K2).
  Proof.
    induction K1; simpl; try done; try naive_solver.
    all: intros [Hs HK] H2; split; [by apply pctx_sstep_app|by apply IHK1].
  Qed.

  Lemma lctx_lft_alive_l E L κ κ' : lctx_lft_alive E L (κ ⊓ κ') → lctx_lft_alive E L κ.
  Proof.
    intros H. eapply lctx_lft_alive_incl; [exact H|].
    apply lctx_lft_incl_intersect_l, lctx_lft_incl_refl.
  Qed.
  Lemma lctx_lft_alive_r E L κ κ' : lctx_lft_alive E L (κ ⊓ κ') → lctx_lft_alive E L κ'.
  Proof.
    intros H. eapply lctx_lft_alive_incl; [exact H|].
    apply lctx_lft_incl_intersect_r, lctx_lft_incl_refl.
  Qed.

  Lemma lctx_lft_alive_pctx_lft_app E L {ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) (K2: pctx ℭ 𝔅) :
    pctx_no_shr K1 → lctx_lft_alive E L (pctx_lft K1) → lctx_lft_alive E L (pctx_lft K2) →
    lctx_lft_alive E L (pctx_lft (pctx_app K1 K2)).
  Proof.
    intros _ H1 H2. eapply lctx_lft_alive_incl; [exact (lctx_lft_alive_intersect _ _ _ _ H1 H2)|].
    iIntros "_ !> _". iApply lft_incl_subseteq. rewrite {1}/pctx_lft pctx_lft'_app.
    apply pctx_lft'_subseteq.
  Qed.

  Lemma proj_tindex_uniq_unfold {𝔄l 𝔄 𝔅} `{!TCForall Sized 𝔄l} `{!Sized 𝔄} E L p SL
      (K: pctx (tstructₛ SL (𝔄l ++ [sliceₛ 𝔄])) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (tyl: typel 𝔄l) (ty: type 𝔄) pi (w: ~~𝔄) :
    is_Some (pctx_uend K) →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K (OfTy (tstruct_ty SL (tyl h++ +[slice_ty ty])))) +[pi ◁ᵥ int_ty usize]
      (pctx_plug (pctx_app K (GPField SL true (hmap (λ _ ty, OfTy ty) tyl)
        (Kidx ty (VariableLength pi) w PHole) +[])) (OfTy ty)) +[] (2 + (2 + (2 + (2 + 2))))
      (λ post '-[x; z], λ mask π,
        Z.to_nat z < length (plast (pctx_get K x.1)) ∧
        (px_len (VariableLength pi) 0 = Z.to_nat z → post -[x] mask π)).
  Proof.
    intros Hu Alv. set lb := hmap (λ _ ty, OfTy ty) tyl.
    set T := tstruct_ty SL (tyl h++ +[slice_ty ty]).
    have Alv' : lctx_lft_alive E L (pctx_lft K).
    { done. }
    set Kt := pctx_app K (GPField SL true lb (PHole (𝔅:=sliceₛ 𝔄)) +[]).
    have ? : PctxNoShr Kt by apply pctx_no_shr_app.
    have Hh : pctx_hnsl Kt by apply pctx_hnsl_app; [by destruct Hu as [κ Hu]; eapply pctx_hnsl_uend|].
    have AlvS : lctx_lft_alive E L (pctx_lft Kt).
    { apply lctx_lft_alive_pctx_lft_app; [apply pctx_no_shr_holds|done|simpl; apply lctx_lft_alive_static]. }
    pose proof (ghost_unfold_vplace_tstruct E L p SL K tyl ty Hu Alv) as H0.
    pose proof (ghost_uniq_tstruct_tail_to_slice E L p SL K lb ty
      Hu (tstruct_place_pat SL tyl ty) Alv') as H1.
    pose proof (ghost_vplace_slice_split_path E L p Kt PHole ty pi
      Hh ltac:(done) AlvS) as H2.
    pose proof (ghost_vplace_slice_split_const E L p Kt (Ks1 ty (VariableLength pi))
      ty 1 Hh ltac:(done) AlvS) as H3.
    pose proof (ghost_vplace_slice_subslice_to_array E L p Kt
      (Ks2 ty (VariableLength pi)) ty 1 Hh ltac:(done) AlvS) as H4.
    cbv zeta in H2, H3, H4. rewrite /Kt !pctx_plug_app in H2 H3 H4.
    cbn [pctx_plug] in H0, H1, H2, H3, H4. rewrite pctx_plug_app. cbn [pctx_plug].
    eapply vplace_ghost_tr_eq.
    { eapply vplace_ghost_seq; [exact (vplace_ghost_frame _ _ _ _ _ _ _ +[_] _ _ H0)|].
      eapply vplace_ghost_seq; [exact (vplace_ghost_frame _ _ _ _ _ _ _ +[_] _ _ H1)|].
      eapply vplace_ghost_seq; [exact H2|].
      eapply vplace_ghost_seq; [exact H3|]. exact H4. }
    intros post [x [z []]] mask π [Hz Hpost]. rewrite /plast in Hz.
    rewrite /trans_upper /compose /= !pctx_get_app /=.
    split; [proj_len|]. intros Hl. split; [proj_len|]. split; [proj_len|]. by apply Hpost.
  Qed.

  Lemma proj_tindex_uniq_fold {𝔄l 𝔄 𝔅} `{!Sized 𝔄} E L p SL
      (K: pctx (tstructₛ SL (𝔄l ++ [sliceₛ 𝔄])) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (tyl: typel 𝔄l) (ty: type 𝔄) pi (w: ~~𝔄) :
    is_Some (pctx_uend K) →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug (pctx_app K (GPField SL true (hmap (λ _ ty, OfTy ty) tyl)
        (Kidx ty (VariableLength pi) w PHole) +[])) (OfTy ty)) +[]
      (pctx_plug K (OfTy (tstruct_ty SL (tyl h++ +[slice_ty ty])))) +[pi ◁ᵥ int_ty usize] (2 + (2 + (2 + (2 + 2))))
      (λ post '-[x], post -[x; Z.of_nat (px_len (VariableLength pi) 0)]).
  Proof.
    intros Hu Alv. set lb := hmap (λ _ ty, OfTy ty) tyl.
    set T := tstruct_ty SL (tyl h++ +[slice_ty ty]).
    have Alv' : lctx_lft_alive E L (pctx_lft K).
    { done. }
    set Kt := pctx_app K (GPField SL true lb (PHole (𝔅:=sliceₛ 𝔄)) +[]).
    have ? : PctxNoShr Kt by apply pctx_no_shr_app.
    have Hh : pctx_hnsl Kt by apply pctx_hnsl_app; [by destruct Hu as [κ Hu]; eapply pctx_hnsl_uend|].
    have AlvS : lctx_lft_alive E L (pctx_lft Kt).
    { apply lctx_lft_alive_pctx_lft_app; [apply pctx_no_shr_holds|done|simpl; apply lctx_lft_alive_static]. }
    pose proof (ghost_vplace_slice_array_to_subslice E L p Kt
      (Ks2 ty (VariableLength pi)) ty 1 Hh ltac:(done) AlvS) as H4.
    pose proof (ghost_vplace_slice_join_const E L p Kt (Ks1 ty (VariableLength pi)) ty 1
      Hh ltac:(done) AlvS) as H3.
    pose proof (ghost_vplace_slice_join_path E L p Kt PHole ty pi
      Hh ltac:(done) AlvS) as H2.
    pose proof (ghost_uniq_tstruct_slice_to_tail E L p SL K lb ty
      Hu (tstruct_fplace_pat SL tyl ty) Alv') as H1.
    pose proof (ghost_fold_vplace_tstruct E L p SL K tyl ty
      Hu Alv') as H0.
    cbv zeta in H2, H3, H4. rewrite /Kt !pctx_plug_app in H2 H3 H4.
    cbn [pctx_plug] in H0, H1, H2, H3, H4. rewrite pctx_plug_app. cbn [pctx_plug].
    eapply vplace_ghost_tr_eq.
    { eapply vplace_ghost_seq; [exact H4|].
      eapply vplace_ghost_seq; [exact H3|].
      eapply vplace_ghost_seq; [exact H2|].
      eapply vplace_ghost_seq; [exact (vplace_ghost_frame _ _ _ _ _ _ _ +[_] _ _ H1)|].
      exact (vplace_ghost_frame _ _ _ _ _ _ _ +[_] _ _ H0). }
    intros post [x []] mask π Hpost. done.
  Qed.

  (** The same at a constant index [k]. *)
  Lemma proj_tcindex_uniq_unfold {𝔄l 𝔄 𝔅} `{!TCForall Sized 𝔄l} `{!Sized 𝔄} E L p SL
      (K: pctx (tstructₛ SL (𝔄l ++ [sliceₛ 𝔄])) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (tyl: typel 𝔄l) (ty: type 𝔄) k (w: ~~𝔄) :
    is_Some (pctx_uend K) →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K (OfTy (tstruct_ty SL (tyl h++ +[slice_ty ty])))) +[]
      (pctx_plug (pctx_app K (GPField SL true (hmap (λ _ ty, OfTy ty) tyl)
        (Kidx ty (ConstLength k) w PHole) +[])) (OfTy ty)) +[] (2 + (2 + (2 + (2 + 2))))
      (λ post '-[x], λ mask π, k < length (plast (pctx_get K x.1)) ∧ post -[x] mask π).
  Proof.
    intros Hu Alv. set lb := hmap (λ _ ty, OfTy ty) tyl.
    set T := tstruct_ty SL (tyl h++ +[slice_ty ty]).
    have Alv' : lctx_lft_alive E L (pctx_lft K).
    { done. }
    set Kt := pctx_app K (GPField SL true lb (PHole (𝔅:=sliceₛ 𝔄)) +[]).
    have ? : PctxNoShr Kt by apply pctx_no_shr_app.
    have Hh : pctx_hnsl Kt by apply pctx_hnsl_app; [by destruct Hu as [κ Hu]; eapply pctx_hnsl_uend|].
    have AlvS : lctx_lft_alive E L (pctx_lft Kt).
    { apply lctx_lft_alive_pctx_lft_app; [apply pctx_no_shr_holds|done|simpl; apply lctx_lft_alive_static]. }
    pose proof (ghost_unfold_vplace_tstruct E L p SL K tyl ty Hu Alv) as H0.
    pose proof (ghost_uniq_tstruct_tail_to_slice E L p SL K lb ty
      Hu (tstruct_place_pat SL tyl ty) Alv') as H1.
    pose proof (ghost_vplace_slice_split_const E L p Kt PHole ty k
      Hh ltac:(done) AlvS) as H2.
    pose proof (ghost_vplace_slice_split_const E L p Kt (Ks1 ty (ConstLength k))
      ty 1 Hh ltac:(done) AlvS) as H3.
    pose proof (ghost_vplace_slice_subslice_to_array E L p Kt
      (Ks2 ty (ConstLength k)) ty 1 Hh ltac:(done) AlvS) as H4.
    cbv zeta in H2, H3, H4. rewrite /Kt !pctx_plug_app in H2 H3 H4.
    cbn [pctx_plug] in H0, H1, H2, H3, H4. rewrite pctx_plug_app. cbn [pctx_plug].
    eapply vplace_ghost_tr_eq.
    { eapply vplace_ghost_seq; [exact H0|].
      eapply vplace_ghost_seq; [exact H1|].
      eapply vplace_ghost_seq; [exact H2|].
      eapply vplace_ghost_seq; [exact H3|]. exact H4. }
    intros post [x []] mask π [Hk Hpost]. rewrite /plast in Hk.
    rewrite /trans_upper /compose /= !pctx_get_app /=.
    split; [proj_len|]. split; [proj_len|]. split; [proj_len|]. done.
  Qed.

  Lemma proj_tcindex_uniq_fold {𝔄l 𝔄 𝔅} `{!Sized 𝔄} E L p SL
      (K: pctx (tstructₛ SL (𝔄l ++ [sliceₛ 𝔄])) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (tyl: typel 𝔄l) (ty: type 𝔄) k (w: ~~𝔄) :
    is_Some (pctx_uend K) →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug (pctx_app K (GPField SL true (hmap (λ _ ty, OfTy ty) tyl)
        (Kidx ty (ConstLength k) w PHole) +[])) (OfTy ty)) +[]
      (pctx_plug K (OfTy (tstruct_ty SL (tyl h++ +[slice_ty ty])))) +[] (2 + (2 + (2 + (2 + 2))))
      (λ post '-[x], post -[x]).
  Proof.
    intros Hu Alv. set lb := hmap (λ _ ty, OfTy ty) tyl.
    set T := tstruct_ty SL (tyl h++ +[slice_ty ty]).
    have Alv' : lctx_lft_alive E L (pctx_lft K).
    { done. }
    set Kt := pctx_app K (GPField SL true lb (PHole (𝔅:=sliceₛ 𝔄)) +[]).
    have ? : PctxNoShr Kt by apply pctx_no_shr_app.
    have Hh : pctx_hnsl Kt by apply pctx_hnsl_app; [by destruct Hu as [κ Hu]; eapply pctx_hnsl_uend|].
    have AlvS : lctx_lft_alive E L (pctx_lft Kt).
    { apply lctx_lft_alive_pctx_lft_app; [apply pctx_no_shr_holds|done|simpl; apply lctx_lft_alive_static]. }
    pose proof (ghost_vplace_slice_array_to_subslice E L p Kt
      (Ks2 ty (ConstLength k)) ty 1 Hh ltac:(done) AlvS) as H4.
    pose proof (ghost_vplace_slice_join_const E L p Kt (Ks1 ty (ConstLength k)) ty 1
      Hh ltac:(done) AlvS) as H3.
    pose proof (ghost_vplace_slice_join_const E L p Kt PHole ty k
      Hh ltac:(done) AlvS) as H2.
    pose proof (ghost_uniq_tstruct_slice_to_tail E L p SL K lb ty
      Hu (tstruct_fplace_pat SL tyl ty) Alv') as H1.
    pose proof (ghost_fold_vplace_tstruct E L p SL K tyl ty
      Hu Alv') as H0.
    cbv zeta in H2, H3, H4. rewrite /Kt !pctx_plug_app in H2 H3 H4.
    cbn [pctx_plug] in H0, H1, H2, H3, H4. rewrite pctx_plug_app. cbn [pctx_plug].
    eapply vplace_ghost_tr_eq.
    { eapply vplace_ghost_seq; [exact H4|].
      eapply vplace_ghost_seq; [exact H3|].
      eapply vplace_ghost_seq; [exact H2|].
      eapply vplace_ghost_seq; [exact H1|].
      exact H0. }
    intros post [x []] mask π Hpost. done.
  Qed.

  (** *** A head field of a struct with a slice tail

      The fields of [S] split at a head field, [tyb h++ ty +:: (tya h++ +[slice_ty te])] (the
      list [𝔄lb ++ 𝔄 :: (𝔄la ++ [sliceₛ ℭ])], the index of the field step), and as the fields
      and the tail, [(tyb h++ ty +:: tya) h++ +[slice_ty te]] (the index [𝔄l ++ [sliceₛ ℭ]] of
      the struct-tail rules), are equal only up to associativity; a statement about the
      fields is transported along it ([hlist_app_assoc_P], no cast). *)
  Lemma hlist_app_assoc_P {A} {F: A → Type} (P: ∀ Xl, hlist F Xl → Prop)
      {Xl Yl Zl} (xl: hlist F Xl) (yl: hlist F Yl) (zl: hlist F Zl) :
    P _ ((xl h++ yl) h++ zl) → P _ (xl h++ (yl h++ zl)).
  Proof.
    induction xl as [|X Xl x xl IH] in P |- *; [done|].
    exact (IH (λ Xl' xl', P (X :: Xl') (x +:: xl'))).
  Qed.

  Lemma hmap_ofty_head {𝔄lb 𝔄 𝔄la ℭ} (tyb: typel 𝔄lb) (ty: type 𝔄) (tya: typel 𝔄la) (te: type ℭ) :
    hmap (λ _ ty, OfTy ty) (tyb h++ ty +:: (tya h++ +[slice_ty te])) =
      hmap (λ _ ty, OfTy ty) tyb h++ OfTy ty +:: (hmap (λ _ ty, OfTy ty) tya h++ +[OfTy (slice_ty te)]).
  Proof. rewrite hmap_app /= hmap_app. done. Qed.

  Lemma proj_hfield_own_unfold {𝔄lb 𝔄 𝔄la ℭ 𝔅} `{!TCForall Sized (𝔄lb ++ 𝔄 :: 𝔄la)} `{!Sized ℭ} E L p m SL
      (K0: pctx (tstructₛ SL (𝔄lb ++ 𝔄 :: (𝔄la ++ [sliceₛ ℭ]))) 𝔅) `{!PctxOwnedPath K0}
      (tyb: typel 𝔄lb) (ty: type 𝔄) (tya: typel 𝔄la) (te: type ℭ) :
    pctx_fat K0 true = true →
    vplace_ghost E L p (pctx_plug (POwn m K0) (OfTy (tstruct_ty SL (tyb h++ ty +:: (tya h++ +[slice_ty te]))))) +[]
      (pctx_plug (pctx_app (POwn m K0) (Khead SL tyb tya te)) (OfTy ty)) +[] 0
      (λ post '-[x], post -[x]).
  Proof.
    intros Hf. rewrite pctx_plug_app. cbn [pctx_plug pctx_app].
    rewrite -hmap_ofty_head. generalize dependent K0.
    refine (hlist_app_assoc_P (λ 𝔄s tyl, ∀ K0: pctx (tstructₛ SL 𝔄s) 𝔅, PctxOwnedPath K0 → pctx_fat K0 true = true →
      vplace_ghost E L p (OwnPtrLty m (pctx_plug K0 (OfTy (tstruct_ty SL tyl)))) +[]
        (OwnPtrLty m (pctx_plug K0 (GStructLty SL true (hmap (λ _ ty, OfTy ty) tyl)))) +[] 0
        (λ post '-[x], post -[x])) tyb (ty +:: tya) +[slice_ty te] _).
    intros K0 ? Hf. rewrite (hmap_app _ (tyb h++ ty +:: tya) +[slice_ty te]) /=.
    by apply ghost_unfold_oplace_tstruct, pctx_fat_hfat.
  Qed.

  Lemma proj_hfield_own_fold {𝔄lb 𝔄 𝔄la ℭ 𝔅} `{!Sized ℭ} E L p m SL
      (K0: pctx (tstructₛ SL (𝔄lb ++ 𝔄 :: (𝔄la ++ [sliceₛ ℭ]))) 𝔅) `{!PctxOwnedPath K0}
      (tyb: typel 𝔄lb) (ty: type 𝔄) (tya: typel 𝔄la) (te: type ℭ) :
    pctx_fat K0 true = true →
    vplace_ghost E L p (pctx_plug (pctx_app (POwn m K0) (Khead SL tyb tya te)) (OfTy ty)) +[]
      (pctx_plug (POwn m K0)
        (OfTy (tstruct_ty SL (tyb h++ ty +:: (tya h++ +[slice_ty te]))))) +[] 0
      (λ post '-[x], post -[x]).
  Proof.
    intros Hf. rewrite pctx_plug_app. cbn [pctx_plug pctx_app].
    rewrite -hmap_ofty_head. generalize dependent K0.
    refine (hlist_app_assoc_P (λ 𝔄s tyl, ∀ K0: pctx (tstructₛ SL 𝔄s) 𝔅, PctxOwnedPath K0 → pctx_fat K0 true = true →
      vplace_ghost E L p
        (OwnPtrLty m (pctx_plug K0 (GStructLty SL true (hmap (λ _ ty, OfTy ty) tyl)))) +[]
        (OwnPtrLty m (pctx_plug K0 (OfTy (tstruct_ty SL tyl)))) +[] 0
        (λ post '-[x], post -[x])) tyb (ty +:: tya) +[slice_ty te] _).
    intros K0 ? Hf. rewrite (hmap_app _ (tyb h++ ty +:: tya) +[slice_ty te]) /=.
    by apply ghost_fold_oplace_tstruct, pctx_fat_hfat.
  Qed.

  Lemma proj_hfield_uniq_unfold {𝔄lb 𝔄 𝔄la ℭ 𝔅} `{!TCForall Sized (𝔄lb ++ 𝔄 :: 𝔄la)} `{!Sized ℭ} E L p SL
      (K: pctx (tstructₛ SL (𝔄lb ++ 𝔄 :: (𝔄la ++ [sliceₛ ℭ]))) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (tyb: typel 𝔄lb) (ty: type 𝔄) (tya: typel 𝔄la) (te: type ℭ) :
    is_Some (pctx_uend K) →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K (OfTy (tstruct_ty SL (tyb h++ ty +:: (tya h++ +[slice_ty te]))))) +[]
      (pctx_plug (pctx_app K (Khead SL tyb tya te)) (OfTy ty)) +[] 2
      (λ post '-[x], post -[x]).
  Proof.
    rewrite pctx_plug_app. cbn [pctx_plug]. rewrite -hmap_ofty_head.
    generalize dependent K.
    refine (hlist_app_assoc_P (λ 𝔄s tyl, ∀ K: pctx (tstructₛ SL 𝔄s) 𝔅, PctxNoShr K → PctxVRoot K →
      is_Some (pctx_uend K) →
      lctx_lft_alive E L (pctx_lft K) →
      vplace_ghost E L p (pctx_plug K (OfTy (tstruct_ty SL tyl))) +[]
        (pctx_plug K (GStructLty SL true (hmap (λ _ ty, OfTy ty) tyl))) +[] 2
        (λ post '-[x], post -[x])) tyb (ty +:: tya) +[slice_ty te] _).
    intros K ?? Hu Alv. rewrite (hmap_app _ (tyb h++ ty +:: tya) +[slice_ty te]) /=.
    by apply ghost_unfold_vplace_tstruct.
  Qed.

  Lemma proj_hfield_uniq_fold {𝔄lb 𝔄 𝔄la ℭ 𝔅} `{!Sized ℭ} E L p SL
      (K: pctx (tstructₛ SL (𝔄lb ++ 𝔄 :: (𝔄la ++ [sliceₛ ℭ]))) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (tyb: typel 𝔄lb) (ty: type 𝔄) (tya: typel 𝔄la) (te: type ℭ) :
    is_Some (pctx_uend K) →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug (pctx_app K (Khead SL tyb tya te)) (OfTy ty)) +[]
      (pctx_plug K (OfTy (tstruct_ty SL (tyb h++ ty +:: (tya h++ +[slice_ty te]))))) +[] 2
      (λ post '-[x], post -[x]).
  Proof.
    rewrite pctx_plug_app. cbn [pctx_plug]. rewrite -hmap_ofty_head.
    generalize dependent K.
    refine (hlist_app_assoc_P (λ 𝔄s tyl, ∀ K: pctx (tstructₛ SL 𝔄s) 𝔅, PctxNoShr K → PctxVRoot K →
      is_Some (pctx_uend K) →
      lctx_lft_alive E L (pctx_lft K) →
      vplace_ghost E L p (pctx_plug K (GStructLty SL true (hmap (λ _ ty, OfTy ty) tyl))) +[]
        (pctx_plug K (OfTy (tstruct_ty SL tyl))) +[] 2
        (λ post '-[x], post -[x])) tyb (ty +:: tya) +[slice_ty te] _).
    intros K ?? Hu Alv. rewrite (hmap_app _ (tyb h++ ty +:: tya) +[slice_ty te]) /=.
    by apply ghost_fold_vplace_tstruct.
  Qed.

End steps.

(** The context of the tail of a struct with a slice tail (head fields as leaves). *)
Notation Ktail SL tyl := (GPField SL true (hmap (λ _ ty, OfTy ty) tyl) PHole +[]).

(** ** The unfolding along a projection sequence *)

Section proj_unf.
  Context `{!typeG Σ}.
  Local Arguments px_len : simpl never.

  Lemma pctx_app_hole_r {𝔅 𝔄} (K: pctx 𝔅 𝔄) : pctx_app K PHole = K.
  Proof. induction K; simpl; by rewrite ?IHK. Qed.

  (** [pctx_meq K' K x x']: [x'] is [x] (the value of a place with the hole of [K]) where the
      depths and the indices of the values of the unique borrows unfolded along [K'] (in [K'],
      below the hole of [K]) may have changed (as [type_fold_vplace_uniq_instr]), and the
      boxes unfolded along [K'] have the current bytes of their pointees (as
      [type_fold_vplace_own_any_instr]). Without a unique borrow or a box in [K'], it is
      [x' = x] by computation. *)
  Fixpoint pctx_meq {𝔅 ℭ} (K': pctx 𝔅 ℭ) : ∀ {𝔄}, pctx ℭ 𝔄 → ~~𝔄 → ~~𝔄 → Prop :=
    match K' in pctx 𝔅 ℭ return ∀ {𝔄}, pctx ℭ 𝔄 → ~~𝔄 → ~~𝔄 → Prop with
    | PHole => λ _ _ x x', x' = x
    | GPField Lay u lb K'' la => λ _ K, pctx_meq K'' (pctx_app K (GPField Lay u lb PHole la))
    | GPOwn b n K'' => λ _ K, pctx_meq K'' (pctx_app K (GPOwn b n PHole))
    | PSum EL tyl i w K'' => λ _ K, pctx_meq K'' (pctx_app K (PSum EL tyl i w PHole))
    | PUnionF UL tyl os i w K'' => λ _ K, pctx_meq K'' (pctx_app K (PUnionF UL tyl os i w PHole))
    | PUniq κ K'' => λ _ K x x', ∃ x1 d g idx, pctx_meq K'' (pctx_app K (PUniq κ PHole)) x x1 ∧
        x' = pctx_set K x1 (uniq_bor_set_meta (pctx_get K x1) d g idx)
    | PShr _ _ => λ _ _ x x', x' = x
    | PResUniq κ K'' => λ _ K, pctx_meq K'' (pctx_app K (PResUniq κ PHole))
    | PConcatL K'' r px => λ _ K, pctx_meq K'' (pctx_app K (PConcatL PHole r px))
    | PConcatR l K'' px => λ _ K, pctx_meq K'' (pctx_app K (PConcatR l PHole px))
    | PElem w K'' => λ _ K, pctx_meq K'' (pctx_app K (PElem w PHole))
    | PAsSlice n ty K'' => λ _ K, pctx_meq K'' (pctx_app K (PAsSlice n ty PHole))
    | POpened ty κo κl K'' => λ _ K, pctx_meq K'' (pctx_app K (POpened ty κo κl PHole))
    | PAsArray k ty w K'' => λ _ K, pctx_meq K'' (pctx_app K (PAsArray k ty w PHole))
    end.

  (** [proj_unf E L K pjs T K' ty g s o k]: the leaf [OfTy T] at the hole of [K] is unfolded
      along [pjs] into [K'[OfTy ty]] and folded back by ghost changes of [k] packages each way;
      [g], [s], [o] as in [proj_ctx]. The constructors are the steps, by the mode of the hole of [K]: a field
      (below no shared reference), the pointee of an owned pointer (also the whole referent of
      a unique borrow), the referent of a unique borrow, the referent of a shared reference
      (the rest of the projections is a view, [proj_ctx]), an element of an array anywhere below
      no shared reference (owned, or below any number of unique borrows, at any depth:
      [pu_index_uarr]), and of a slice that is the whole referent of a unique borrow
      ([pu_index_uslice]); the constant indices; a nonempty sub-array of an array anywhere
      below no shared reference ([pu_subslice_uarr]). The tail of a struct with a slice tail, at a runtime index, is reached at an
      owned fat position ([pu_tindex_own]) and at the whole referent of a unique borrow, at any
      depth ([pu_tindex_uniq]) ([b.data[i]], [s.data[i]], [( *p).data[i]]), and at a
      constant index likewise ([pu_tcindex_own], [pu_tcindex_uniq]: [b.data[2]], [s.data[2]]); a head
      field of such a struct likewise ([pu_hfield_own], [pu_hfield_uniq]: [b.len], [s.len]); the
      head fields of such a struct are sized. An
      element of the slice pointee of a root box, at a runtime or a constant index
      ([pu_index_oslice], [pu_cindex_oslice]: [( *b)[i]] for [b: Box<[T]>]). *)
  Inductive proj_unf (E: elctx) (L: llctx) : ∀ {𝔄 ℭ}, pctx ℭ 𝔄 → list proj → type ℭ →
      ∀ {𝔅}, pctx 𝔅 ℭ → type 𝔅 →
      (list nat → ~~ℭ → ~~𝔅) → (list nat → ~~ℭ → ~~𝔅 → ~~ℭ) → (list nat → ~~ℭ → Prop) →
      nat → Prop :=
  | pu_nil {𝔄 ℭ} (K: pctx ℭ 𝔄) (T: type ℭ) :
      proj_unf E L K [] T PHole T (λ _ x, x) (λ _ _ y, y) (λ _ _, True) 0
  | pu_field {𝔄 𝔄lb ℭ 𝔄la 𝔅} `{!TCForall Sized (𝔄lb ++ ℭ :: 𝔄la)} Lay (K: pctx (structₛ Lay (𝔄lb ++ ℭ :: 𝔄la)) 𝔄)
      (tyb: typel 𝔄lb) (ty: type ℭ) (tya: typel 𝔄la) pjs (K': pctx 𝔅 ℭ) tyh g s o c :
      PctxNoShr K →
      lctx_lft_alive E L (pctx_lft K) →
      proj_unf E L (pctx_app K (Kfield Lay tyb tya)) pjs ty K' tyh g s o c →
      proj_unf E L K (PjField (length 𝔄lb) :: pjs) (struct_ty Lay (tyb h++ ty +:: tya))
        (PField Lay (hmap (λ _ ty, OfTy ty) tyb) K' (hmap (λ _ ty, OfTy ty) tya)) tyh
        (λ ks x, g ks (pctx_get (Kfield Lay tyb tya) x))
        (λ ks x y, pctx_set (Kfield Lay tyb tya) x (s ks (pctx_get (Kfield Lay tyb tya) x) y))
        (λ ks x, o ks (pctx_get (Kfield Lay tyb tya) x))
        (2 + c)
  | pu_own {𝔄 ℭ 𝔅} `{!Sized ℭ} (K: pctx (boxₛ ℭ) 𝔄) n (ty: type ℭ) pjs (K': pctx 𝔅 ℭ)
      tyh g s o c :
      PctxNoShr K → lctx_lft_alive E L (pctx_lft K) →
      proj_unf E L (pctx_app K (POwn n PHole)) pjs ty K' tyh g s o c →
      proj_unf E L K (PjDeref :: pjs) (own_ty n ty) (POwn n K') tyh
        (λ ks x, g ks x.2) (λ ks x y, (x.1, s ks x.2 y)) (λ ks x, o ks x.2)
        (2 + c)
  | pu_uniq {𝔄 ℭ 𝔅} (K: pctx (uniq_borₛ ℭ) 𝔄) κ (ty: type ℭ) pjs (K': pctx 𝔅 ℭ)
      tyh g s o c :
      PctxNoShr K →
      lctx_lft_alive E L (pctx_lft K ⊓ κ) →
      proj_unf E L (pctx_app K (PUniq κ PHole)) pjs ty K' tyh g s o c →
      proj_unf E L K (PjDeref :: pjs) (&uniq{κ} ty)%T (PUniq κ K') tyh
        (λ ks x, g ks (uniq_bor_current x))
        (λ ks x y, uniq_bor_set_current x (s ks (uniq_bor_current x) y))
        (λ ks x, o ks (uniq_bor_current x))
        (2 + c)
  | pu_shr {𝔄 ℭ 𝔅} (K: pctx (at_thin_ptrₛ ℭ) 𝔄) κ (ty: type ℭ) pjs (K': pctx 𝔅 ℭ) tyh g s o :
      PctxNoShr K →
      lctx_lft_alive E L (pctx_lft K) →
      proj_ctx pjs ty K' tyh g s o →
      proj_unf E L K (PjDeref :: pjs) (&shr{κ} ty)%T (PShr κ K') tyh
        (λ ks x, g ks x.2) (λ ks x y, (x.1, s ks x.2 y)) (λ ks x, o ks x.2)
        4
  | pu_index_uarr {𝔄 ℭ 𝔅} `{!Sized ℭ} `{!Inhabited (~~ℭ)} n `{!ArrayLen n} (K: pctx (arrayₛ n ℭ) 𝔄)
      (ty: type ℭ) pi pjs (K': pctx 𝔅 ℭ) tyh g s o c :
      PctxNoShr K →
      lctx_lft_alive E L (pctx_lft K) →
      proj_unf E L (pctx_app K (PAsSlice n ty (Kidx ty (VariableLength pi) inhabitant PHole)))
        pjs ty K' tyh g s o c →
      proj_unf E L K (PjIndex pi :: pjs) (array_ty n ty)
        (PAsSlice n ty (Kidx ty (VariableLength pi) inhabitant K')) tyh
        (λ ks x, g (tail ks) (array_to_list x !!! hd 0 ks))
        (λ ks x y, parray_set n x
          (<[hd 0 ks := s (tail ks) (array_to_list x !!! hd 0 ks) y]> (array_to_list x)))
        (λ ks x, hd 0 ks < n ∧ o (tail ks) (array_to_list x !!! hd 0 ks))
        (8 + c)
  | pu_cindex_uarr {𝔄 ℭ 𝔅} `{!Sized ℭ} `{!Inhabited (~~ℭ)} n `{!ArrayLen n} (K: pctx (arrayₛ n ℭ) 𝔄)
      (ty: type ℭ) k pjs (K': pctx 𝔅 ℭ) tyh g s o c :
      PctxNoShr K →
      lctx_lft_alive E L (pctx_lft K) →
      proj_unf E L (pctx_app K (PAsSlice n ty (Kidx ty (ConstLength k) inhabitant PHole)))
        pjs ty K' tyh g s o c →
      proj_unf E L K (PjConstIndex k :: pjs) (array_ty n ty)
        (PAsSlice n ty (Kidx ty (ConstLength k) inhabitant K')) tyh
        (λ ks x, g ks (array_to_list x !!! k))
        (λ ks x y, parray_set n x (<[k := s ks (array_to_list x !!! k) y]> (array_to_list x)))
        (λ ks x, k < n ∧ o ks (array_to_list x !!! k))
        (8 + c)
  (* A nonempty sub-array of an array anywhere below no shared reference: [PjSubslice from to
     fe] is the sub-array of the [k = sub_len n from to fe] elements from [from]
     ([proj_subslice_uarr_unfold]). *)
  | pu_subslice_uarr {𝔄 ℭ 𝔅} `{!Sized ℭ} `{!Inhabited (~~ℭ)} n `{!ArrayLen n} (K: pctx (arrayₛ n ℭ) 𝔄)
      (ty: type ℭ) from to fe k `{!ArrayLen k} pjs (K': pctx 𝔅 (arrayₛ k ℭ)) tyh g s o c :
      sub_len n from to fe = k → 0 < k → PctxNoShr K →
      lctx_lft_alive E L (pctx_lft K) →
      lctx_lft_alive E L (pctx_lft (pctx_app K (Kss n ty from k))) →
      proj_unf E L (pctx_app K (Kss n ty from k)) pjs (array_ty k ty) K' tyh g s o c →
      proj_unf E L K (PjSubslice from to fe :: pjs) (array_ty n ty) (pctx_app (Kss n ty from k) K') tyh
        (λ ks x, g ks (pctx_get (Kss n ty from k) x))
        (λ ks x y, pctx_set (Kss n ty from k) x (s ks (pctx_get (Kss n ty from k) x) y))
        (λ ks x, from + k ≤ n ∧ o ks (pctx_get (Kss n ty from k) x))
        (10 + c)
  | pu_index_uslice {𝔄 ℭ 𝔅} `{!Sized ℭ} `{!Inhabited (~~ℭ)} (K: pctx (sliceₛ ℭ) 𝔄) κ
      (ty: type ℭ) pi pjs (K': pctx 𝔅 ℭ) tyh g s o c :
      PctxNoShr K → pctx_uend K = Some κ →
      lctx_lft_alive E L (pctx_lft K) →
      proj_unf E L (pctx_app K (Kidx ty (VariableLength pi) inhabitant PHole))
        pjs ty K' tyh g s o c →
      proj_unf E L K (PjIndex pi :: pjs) (slice_ty ty)
        (Kidx ty (VariableLength pi) inhabitant K') tyh
        (λ ks xs, g (tail ks) (xs !!! hd 0 ks))
        (λ ks xs y, <[hd 0 ks := s (tail ks) (xs !!! hd 0 ks) y]> xs)
        (λ ks xs, hd 0 ks < length xs ∧ o (tail ks) (xs !!! hd 0 ks))
        (8 + c)
  | pu_cindex_uslice {𝔄 ℭ 𝔅} `{!Sized ℭ} `{!Inhabited (~~ℭ)} (K: pctx (sliceₛ ℭ) 𝔄) κ
      (ty: type ℭ) k pjs (K': pctx 𝔅 ℭ) tyh g s o c :
      PctxNoShr K → pctx_uend K = Some κ →
      lctx_lft_alive E L (pctx_lft K) →
      proj_unf E L (pctx_app K (Kidx ty (ConstLength k) inhabitant PHole))
        pjs ty K' tyh g s o c →
      proj_unf E L K (PjConstIndex k :: pjs) (slice_ty ty)
        (Kidx ty (ConstLength k) inhabitant K') tyh
        (λ ks xs, g ks (xs !!! k)) (λ ks xs y, <[k := s ks (xs !!! k) y]> xs)
        (λ ks xs, k < length xs ∧ o ks (xs !!! k))
        (8 + c)
  (* The tail of a struct with a slice tail at an owned fat position, at a runtime index. *)
  | pu_tindex_own {𝔄 𝔄l ℭ 𝔅} `{!TCForall Sized 𝔄l} `{!Sized ℭ} `{!Inhabited (~~ℭ)} m SL
      (K0: pctx (tstructₛ SL (𝔄l ++ [sliceₛ ℭ])) 𝔄) (tyl: typel 𝔄l) (ty: type ℭ) pi pjs
      (K': pctx 𝔅 ℭ) tyh g s o c :
      PctxOwnedPath K0 → pctx_fat K0 true = true →
      proj_unf E L (pctx_app (POwn m K0) (GPField SL true (hmap (λ _ ty, OfTy ty) tyl)
        (Kidx ty (VariableLength pi) inhabitant PHole) +[])) pjs ty K' tyh g s o c →
      proj_unf E L (POwn m K0) (PjField (length 𝔄l) :: PjIndex pi :: pjs)
        (tstruct_ty SL (tyl h++ +[slice_ty ty]))
        (GPField SL true (hmap (λ _ ty, OfTy ty) tyl) (Kidx ty (VariableLength pi) inhabitant K') +[])
        tyh
        (λ ks x, g (tail ks) (pctx_get (Ktail SL tyl) x !!! hd 0 ks))
        (λ ks x y, pctx_set (Ktail SL tyl) x
          (<[hd 0 ks := s (tail ks) (pctx_get (Ktail SL tyl) x !!! hd 0 ks) y]> (pctx_get (Ktail SL tyl) x)))
        (λ ks x, hd 0 ks < length (pctx_get (Ktail SL tyl) x) ∧
          o (tail ks) (pctx_get (Ktail SL tyl) x !!! hd 0 ks))
        (6 + c)
  (* The same at the whole referent of a unique borrow (at any depth). *)
  | pu_tindex_uniq {𝔄 𝔄l ℭ 𝔅} `{!TCForall Sized 𝔄l} `{!Sized ℭ} `{!Inhabited (~~ℭ)} SL
      (K: pctx (tstructₛ SL (𝔄l ++ [sliceₛ ℭ])) 𝔄) (tyl: typel 𝔄l) (ty: type ℭ) pi pjs
      (K': pctx 𝔅 ℭ) tyh g s o c :
      PctxNoShr K → is_Some (pctx_uend K) →
      lctx_lft_alive E L (pctx_lft K) →
      proj_unf E L (pctx_app K (GPField SL true (hmap (λ _ ty, OfTy ty) tyl)
        (Kidx ty (VariableLength pi) inhabitant PHole) +[])) pjs ty K' tyh g s o c →
      proj_unf E L K (PjField (length 𝔄l) :: PjIndex pi :: pjs)
        (tstruct_ty SL (tyl h++ +[slice_ty ty]))
        (GPField SL true (hmap (λ _ ty, OfTy ty) tyl) (Kidx ty (VariableLength pi) inhabitant K') +[])
        tyh
        (λ ks x, g (tail ks) (pctx_get (Ktail SL tyl) x !!! hd 0 ks))
        (λ ks x y, pctx_set (Ktail SL tyl) x
          (<[hd 0 ks := s (tail ks) (pctx_get (Ktail SL tyl) x !!! hd 0 ks) y]> (pctx_get (Ktail SL tyl) x)))
        (λ ks x, hd 0 ks < length (pctx_get (Ktail SL tyl) x) ∧
          o (tail ks) (pctx_get (Ktail SL tyl) x !!! hd 0 ks))
        (10 + c)
  (* The tail at an owned fat position, at a constant index. *)
  | pu_tcindex_own {𝔄 𝔄l ℭ 𝔅} `{!TCForall Sized 𝔄l} `{!Sized ℭ} `{!Inhabited (~~ℭ)} m SL
      (K0: pctx (tstructₛ SL (𝔄l ++ [sliceₛ ℭ])) 𝔄) (tyl: typel 𝔄l) (ty: type ℭ) k pjs
      (K': pctx 𝔅 ℭ) tyh g s o c :
      PctxOwnedPath K0 → pctx_fat K0 true = true →
      proj_unf E L (pctx_app (POwn m K0) (GPField SL true (hmap (λ _ ty, OfTy ty) tyl)
        (Kidx ty (ConstLength k) inhabitant PHole) +[])) pjs ty K' tyh g s o c →
      proj_unf E L (POwn m K0) (PjField (length 𝔄l) :: PjConstIndex k :: pjs)
        (tstruct_ty SL (tyl h++ +[slice_ty ty]))
        (GPField SL true (hmap (λ _ ty, OfTy ty) tyl) (Kidx ty (ConstLength k) inhabitant K') +[])
        tyh
        (λ ks x, g ks (pctx_get (Ktail SL tyl) x !!! k))
        (λ ks x y, pctx_set (Ktail SL tyl) x
          (<[k := s ks (pctx_get (Ktail SL tyl) x !!! k) y]> (pctx_get (Ktail SL tyl) x)))
        (λ ks x, k < length (pctx_get (Ktail SL tyl) x) ∧ o ks (pctx_get (Ktail SL tyl) x !!! k))
        (6 + c)
  (* The same at the whole referent of a unique borrow (at any depth). *)
  | pu_tcindex_uniq {𝔄 𝔄l ℭ 𝔅} `{!TCForall Sized 𝔄l} `{!Sized ℭ} `{!Inhabited (~~ℭ)} SL
      (K: pctx (tstructₛ SL (𝔄l ++ [sliceₛ ℭ])) 𝔄) (tyl: typel 𝔄l) (ty: type ℭ) k pjs
      (K': pctx 𝔅 ℭ) tyh g s o c :
      PctxNoShr K → is_Some (pctx_uend K) →
      lctx_lft_alive E L (pctx_lft K) →
      proj_unf E L (pctx_app K (GPField SL true (hmap (λ _ ty, OfTy ty) tyl)
        (Kidx ty (ConstLength k) inhabitant PHole) +[])) pjs ty K' tyh g s o c →
      proj_unf E L K (PjField (length 𝔄l) :: PjConstIndex k :: pjs)
        (tstruct_ty SL (tyl h++ +[slice_ty ty]))
        (GPField SL true (hmap (λ _ ty, OfTy ty) tyl) (Kidx ty (ConstLength k) inhabitant K') +[])
        tyh
        (λ ks x, g ks (pctx_get (Ktail SL tyl) x !!! k))
        (λ ks x y, pctx_set (Ktail SL tyl) x
          (<[k := s ks (pctx_get (Ktail SL tyl) x !!! k) y]> (pctx_get (Ktail SL tyl) x)))
        (λ ks x, k < length (pctx_get (Ktail SL tyl) x) ∧ o ks (pctx_get (Ktail SL tyl) x !!! k))
        (10 + c)
  (* A head field of a struct with a slice tail at an owned fat position. *)
  | pu_hfield_own {𝔄 𝔄lb 𝔄h 𝔄la ℭ 𝔅} `{!TCForall Sized (𝔄lb ++ 𝔄h :: 𝔄la)} `{!Sized ℭ} m SL
      (K0: pctx (tstructₛ SL (𝔄lb ++ 𝔄h :: (𝔄la ++ [sliceₛ ℭ]))) 𝔄) (tyb: typel 𝔄lb) (ty: type 𝔄h)
      (tya: typel 𝔄la) (te: type ℭ) pjs (K': pctx 𝔅 𝔄h) tyh g s o c :
      PctxOwnedPath K0 → pctx_fat K0 true = true →
      proj_unf E L (pctx_app (POwn m K0) (Khead SL tyb tya te)) pjs ty K' tyh g s o c →
      proj_unf E L (POwn m K0) (PjField (length 𝔄lb) :: pjs)
        (tstruct_ty SL (tyb h++ ty +:: (tya h++ +[slice_ty te])))
        (GPField SL true (hmap (λ _ ty, OfTy ty) tyb) K'
          (hmap (λ _ ty, OfTy ty) tya h++ +[OfTy (slice_ty te)])) tyh
        (λ ks x, g ks (pctx_get (Khead SL tyb tya te) x))
        (λ ks x y, pctx_set (Khead SL tyb tya te) x (s ks (pctx_get (Khead SL tyb tya te) x) y))
        (λ ks x, o ks (pctx_get (Khead SL tyb tya te) x))
        (0 + c)
  (* The same at the whole referent of a unique borrow (at any depth). *)
  | pu_hfield_uniq {𝔄 𝔄lb 𝔄h 𝔄la ℭ 𝔅} `{!TCForall Sized (𝔄lb ++ 𝔄h :: 𝔄la)} `{!Sized ℭ} SL
      (K: pctx (tstructₛ SL (𝔄lb ++ 𝔄h :: (𝔄la ++ [sliceₛ ℭ]))) 𝔄) (tyb: typel 𝔄lb) (ty: type 𝔄h)
      (tya: typel 𝔄la) (te: type ℭ) pjs (K': pctx 𝔅 𝔄h) tyh g s o c :
      PctxNoShr K → is_Some (pctx_uend K) →
      lctx_lft_alive E L (pctx_lft K) →
      proj_unf E L (pctx_app K (Khead SL tyb tya te)) pjs ty K' tyh g s o c →
      proj_unf E L K (PjField (length 𝔄lb) :: pjs)
        (tstruct_ty SL (tyb h++ ty +:: (tya h++ +[slice_ty te])))
        (GPField SL true (hmap (λ _ ty, OfTy ty) tyb) K'
          (hmap (λ _ ty, OfTy ty) tya h++ +[OfTy (slice_ty te)])) tyh
        (λ ks x, g ks (pctx_get (Khead SL tyb tya te) x))
        (λ ks x y, pctx_set (Khead SL tyb tya te) x (s ks (pctx_get (Khead SL tyb tya te) x) y))
        (λ ks x, o ks (pctx_get (Khead SL tyb tya te) x))
        (2 + c)
  (* The element [k] from the end of the whole referent of a unique borrow of a slice (the
     from-end elaboration of [PjConstIndex k], as [pj_cindex_slice_end]). *)
  | pu_cindex_uslice_end {𝔄 ℭ 𝔅} `{!Sized ℭ} `{!Inhabited (~~ℭ)} (K: pctx (sliceₛ ℭ) 𝔄) κ
      (ty: type ℭ) k pjs (K': pctx 𝔅 ℭ) tyh g s o c :
      0 < k → PctxNoShr K → pctx_uend K = Some κ →
      lctx_lft_alive E L (pctx_lft K) →
      proj_unf E L (pctx_app K (Kidx ty (EndLength k) inhabitant PHole))
        pjs ty K' tyh g s o c →
      proj_unf E L K (PjConstIndex k :: pjs) (slice_ty ty)
        (Kidx ty (EndLength k) inhabitant K') tyh
        (λ ks xs, g ks (xs !!! (length xs - k)))
        (λ ks xs y, <[length xs - k := s ks (xs !!! (length xs - k)) y]> xs)
        (λ ks xs, k ≤ length xs ∧ o ks (xs !!! (length xs - k)))
        (8 + c)
  (* An element of the slice pointee of a root box ([Box<[T]>]), at a runtime index and at a
     constant index ([proj_index_oslice_unfold]). *)
  | pu_index_oslice {ℭ 𝔅} `{!Sized ℭ} `{!Inhabited (~~ℭ)} m (ty: type ℭ) pi pjs (K': pctx 𝔅 ℭ)
      tyh g s o c :
      proj_unf E L (pctx_app (POwn m PHole) (Kidx ty (VariableLength pi) inhabitant PHole))
        pjs ty K' tyh g s o c →
      proj_unf E L (POwn m PHole) (PjIndex pi :: pjs) (slice_ty ty)
        (Kidx ty (VariableLength pi) inhabitant K') tyh
        (λ ks xs, g (tail ks) (xs !!! hd 0 ks))
        (λ ks xs y, <[hd 0 ks := s (tail ks) (xs !!! hd 0 ks) y]> xs)
        (λ ks xs, hd 0 ks < length xs ∧ o (tail ks) (xs !!! hd 0 ks))
        (6 + c)
  | pu_cindex_oslice {ℭ 𝔅} `{!Sized ℭ} `{!Inhabited (~~ℭ)} m (ty: type ℭ) k pjs (K': pctx 𝔅 ℭ)
      tyh g s o c :
      proj_unf E L (pctx_app (POwn m PHole) (Kidx ty (ConstLength k) inhabitant PHole))
        pjs ty K' tyh g s o c →
      proj_unf E L (POwn m PHole) (PjConstIndex k :: pjs) (slice_ty ty)
        (Kidx ty (ConstLength k) inhabitant K') tyh
        (λ ks xs, g ks (xs !!! k)) (λ ks xs y, <[k := s ks (xs !!! k) y]> xs)
        (λ ks xs, k < length xs ∧ o ks (xs !!! k))
        (6 + c).

  (** The paths of the splits of the unfolded context are the paths of the index projections. *)
  Lemma proj_unf_pclosed E L {𝔄 ℭ} (K: pctx ℭ 𝔄) pjs (T: type ℭ) {𝔅} (K': pctx 𝔅 ℭ) tyh g s o c :
    proj_unf E L K pjs T K' tyh g s o c →
    Forall (λ pi, Closed [] pi) (proj_paths pjs) → pctx_pclosed K'.
  Proof.
    induction 1; cbn [proj_paths pctx_pclosed px_closed]; rewrite ?Forall_cons ?pctx_pclosed_app;
      cbn [pctx_pclosed px_closed]; try naive_solver.
    intros Hc. by eapply proj_ctx_pclosed.
  Qed.
End proj_unf.

Section proj_unf_lemmas.
  Context `{!typeG Σ}.
  Local Arguments px_len : simpl never.

  Lemma pctx_get_kidx_arr {𝔄} n `{!ArrayLen n} (ty: type 𝔄) px (w: ~~𝔄) `{!Inhabited (~~𝔄)} y :
    px_len px n < n →
    pctx_get (PAsSlice n ty (Kidx ty px w PHole)) y = array_to_list y !!! px_len px n.
  Proof.
    intros. cbn [pctx_get]. rewrite length_array_to_list. unfold px_len at 1. rewrite (hd_take1_drop w) //.
    by rewrite length_array_to_list.
  Qed.

  Lemma pctx_get_kidx_slice {𝔄} (ty: type 𝔄) px (w: ~~𝔄) `{!Inhabited (~~𝔄)} ys :
    px_len px (length ys) < length ys → pctx_get (Kidx ty px w PHole) ys = ys !!! px_len px (length ys).
  Proof. intros. cbn [pctx_get]. unfold px_len at 1. by rewrite (hd_take1_drop w). Qed.


  (** Unfolding along [pjs]: the index elements are consumed (the place records their facts),
      the value of the place does not change. *)
  Lemma ghost_proj_unfold {𝔄 ℭ 𝔅} E L p (K: pctx ℭ 𝔄) pjs (T: type ℭ) (K': pctx 𝔅 ℭ)
      ty g s o k :
    proj_unf E L K pjs T K' ty g s o k → PctxVRoot K →
    vplace_ghost E L p (pctx_plug K (OfTy T)) (idx_tctx (proj_paths pjs))
      (pctx_plug (pctx_app K K') (OfTy ty)) +[] k
      (λ post '(x -:: zs), λ mask π, o (idx_vals zs) (pctx_get K x.1) ∧
        (proj_idx_ok (proj_paths pjs) (idx_vals zs) → post -[x] mask π)).
  Proof.
    induction 1; intros HR.
    - rewrite pctx_app_hole_r. eapply vplace_ghost_tr_eq; [apply vplace_ghost_nil|].
      intros post [x []] mask π [_ Hp]. apply Hp. constructor.
    - pose proof (IHproj_unf ltac:(apply _)) as IH. rewrite pctx_app_assoc in IH. cbn [pctx_app] in IH.
      eapply vplace_ghost_tr_eq.
      { eapply vplace_ghost_seq; [|exact IH].
        apply (vplace_ghost_frame _ _ _ _ _ +[] +[] (idx_tctx (proj_paths pjs))).
        by apply proj_field_unfold. }
      intros post [x zs] mask π [Ho Hp]. rewrite /trans_upper /= pctx_get_app. by split.
    - pose proof (IHproj_unf ltac:(apply _)) as IH. rewrite pctx_app_assoc in IH. cbn [pctx_app] in IH.
      eapply vplace_ghost_tr_eq.
      { eapply vplace_ghost_seq; [|exact IH].
        apply (vplace_ghost_frame _ _ _ _ _ +[] +[] (idx_tctx (proj_paths pjs))).
        by apply proj_own_unfold. }
      intros post [x zs] mask π [Ho Hp]. rewrite /trans_upper /= pctx_get_app. by split.
    - pose proof (IHproj_unf ltac:(apply _)) as IH. rewrite pctx_app_assoc in IH. cbn [pctx_app] in IH.
      eapply vplace_ghost_tr_eq.
      { eapply vplace_ghost_seq; [|exact IH].
        apply (vplace_ghost_frame _ _ _ _ _ +[] +[] (idx_tctx (proj_paths pjs))).
        by apply proj_uniq_unfold. }
      intros post [x zs] mask π [Ho Hp]. rewrite /trans_upper /= pctx_get_app. by split.
    - eapply vplace_ghost_tr_eq; [by eapply (proj_shr_unfold E L p K κ ty pjs)|]. done.
    - pose proof (IHproj_unf ltac:(apply _)) as IH. rewrite pctx_app_assoc in IH. cbn [pctx_app] in IH.
      eapply vplace_ghost_tr_eq.
      { eapply vplace_ghost_seq; [|exact IH].
        apply (vplace_ghost_frame _ _ _ _ _ +[_] +[] (idx_tctx (proj_paths pjs))).
        by apply (proj_index_uarr_unfold E L p n K ty pi inhabitant). }
      intros post [x [z zs]] mask π [[Hn Ho] Hp]. rewrite /trans_upper /=.
      split; [done|]. intros Hl. rewrite pctx_get_app pctx_get_kidx_arr; [rewrite (px_len_var _ _ 0) Hl|by rewrite (px_len_var _ _ 0) Hl].
      split; [done|]. intros Hok. apply Hp. by constructor.
    - pose proof (IHproj_unf ltac:(apply _)) as IH. rewrite pctx_app_assoc in IH. cbn [pctx_app] in IH.
      eapply vplace_ghost_tr_eq.
      { eapply vplace_ghost_seq; [|exact IH].
        apply (vplace_ghost_frame _ _ _ _ _ +[] +[] (idx_tctx (proj_paths pjs))).
        by apply (proj_cindex_uarr_unfold E L p n K ty k inhabitant). }
      intros post [x zs] mask π [[Hn Ho] Hp]. rewrite /trans_upper /=.
      split; [done|]. rewrite pctx_get_app pctx_get_kidx_arr //.
    - pose proof (IHproj_unf ltac:(apply _)) as IH. rewrite pctx_app_assoc in IH.
      eapply vplace_ghost_tr_eq.
      { eapply vplace_ghost_seq; [|exact IH].
        apply (vplace_ghost_frame _ _ _ _ _ +[] +[] (idx_tctx (proj_paths pjs))).
        by apply (proj_subslice_uarr_unfold E L p n K ty from k (sub_wit k)). }
      intros post [x zs] mask π [[Hn Ho] Hp]. rewrite /trans_upper /=.
      split; [done|]. by rewrite pctx_get_app.
    - pose proof (IHproj_unf ltac:(apply _)) as IH. rewrite pctx_app_assoc in IH. cbn [pctx_app] in IH.
      eapply vplace_ghost_tr_eq.
      { eapply vplace_ghost_seq; [|exact IH].
        apply (vplace_ghost_frame _ _ _ _ _ +[_] +[] (idx_tctx (proj_paths pjs))).
        by apply (proj_index_uslice_unfold E L p K κ ty pi inhabitant). }
      intros post [x [z zs]] mask π [[Hn Ho] Hp]. rewrite /trans_upper /=.
      split; [done|]. intros Hl. rewrite pctx_get_app pctx_get_kidx_slice; [rewrite (px_len_var _ _ 0) Hl|by rewrite (px_len_var _ _ 0) Hl].
      split; [done|]. intros Hok. apply Hp. by constructor.
    - pose proof (IHproj_unf ltac:(apply _)) as IH. rewrite pctx_app_assoc in IH. cbn [pctx_app] in IH.
      eapply vplace_ghost_tr_eq.
      { eapply vplace_ghost_seq; [|exact IH].
        apply (vplace_ghost_frame _ _ _ _ _ +[] +[] (idx_tctx (proj_paths pjs))).
        by apply (proj_cindex_uslice_unfold E L p K κ ty k inhabitant). }
      intros post [x zs] mask π [[Hn Ho] Hp]. rewrite /trans_upper /=.
      split; [done|]. rewrite pctx_get_app pctx_get_kidx_slice //.
    - pose proof (IHproj_unf ltac:(apply _)) as IH. rewrite pctx_app_assoc in IH. cbn [pctx_app] in IH |- *.
      eapply vplace_ghost_tr_eq.
      { eapply vplace_ghost_seq; [|exact IH].
        apply (vplace_ghost_frame _ _ _ _ _ +[_] +[] (idx_tctx (proj_paths pjs))).
        by apply (proj_tindex_own_unfold E L p m SL K0 tyl ty pi inhabitant). }
      intros post [x [z zs]] mask π [[Hn Ho] Hp]. rewrite /trans_upper /=.
      split; [done|]. intros Hl. rewrite pctx_get_app.
      change (pctx_get (GPField SL true ?lb ?K +[]) ?y) with (pctx_get K (phd (psepr y))).
      rewrite pctx_get_kidx_slice; [rewrite (px_len_var _ _ 0) Hl|rewrite (px_len_var _ _ 0) Hl; exact Hn].
      split; [done|]. intros Hok. apply Hp. by constructor.
    - pose proof (IHproj_unf ltac:(apply _)) as IH. rewrite pctx_app_assoc in IH. cbn [pctx_app] in IH |- *.
      eapply vplace_ghost_tr_eq.
      { eapply vplace_ghost_seq; [|exact IH].
        apply (vplace_ghost_frame _ _ _ _ _ +[_] +[] (idx_tctx (proj_paths pjs))).
        by apply (proj_tindex_uniq_unfold E L p SL K tyl ty pi inhabitant). }
      intros post [x [z zs]] mask π [[Hn Ho] Hp]. rewrite /trans_upper /=.
      split; [done|]. intros Hl. rewrite pctx_get_app.
      change (pctx_get (GPField SL true ?lb ?K +[]) ?y) with (pctx_get K (phd (psepr y))).
      rewrite pctx_get_kidx_slice; [rewrite (px_len_var _ _ 0) Hl|rewrite (px_len_var _ _ 0) Hl; exact Hn].
      split; [done|]. intros Hok. apply Hp. by constructor.
    - pose proof (IHproj_unf ltac:(apply _)) as IH. rewrite pctx_app_assoc in IH. cbn [pctx_app] in IH |- *.
      eapply vplace_ghost_tr_eq.
      { eapply vplace_ghost_seq; [|exact IH].
        apply (vplace_ghost_frame _ _ _ _ _ +[] +[] (idx_tctx (proj_paths pjs))).
        by apply (proj_tcindex_own_unfold E L p m SL K0 tyl ty k inhabitant). }
      intros post [x zs] mask π [[Hn Ho] Hp]. rewrite /trans_upper /=.
      split; [done|]. rewrite pctx_get_app.
      change (pctx_get (GPField SL true ?lb ?K +[]) ?y) with (pctx_get K (phd (psepr y))).
      rewrite pctx_get_kidx_slice //.
    - pose proof (IHproj_unf ltac:(apply _)) as IH. rewrite pctx_app_assoc in IH. cbn [pctx_app] in IH |- *.
      eapply vplace_ghost_tr_eq.
      { eapply vplace_ghost_seq; [|exact IH].
        apply (vplace_ghost_frame _ _ _ _ _ +[] +[] (idx_tctx (proj_paths pjs))).
        by apply (proj_tcindex_uniq_unfold E L p SL K tyl ty k inhabitant). }
      intros post [x zs] mask π [[Hn Ho] Hp]. rewrite /trans_upper /=.
      split; [done|]. rewrite pctx_get_app.
      change (pctx_get (GPField SL true ?lb ?K +[]) ?y) with (pctx_get K (phd (psepr y))).
      rewrite pctx_get_kidx_slice //.
    - pose proof (IHproj_unf ltac:(apply _)) as IH. rewrite pctx_app_assoc in IH. cbn [pctx_app] in IH |- *.
      eapply vplace_ghost_tr_eq.
      { eapply vplace_ghost_seq; [|exact IH].
        apply (vplace_ghost_frame _ _ _ _ _ +[] +[] (idx_tctx (proj_paths pjs))).
        by apply proj_hfield_own_unfold. }
      intros post [x zs] mask π [Ho Hp]. rewrite /trans_upper /= pctx_get_app. by split.
    - pose proof (IHproj_unf ltac:(apply _)) as IH. rewrite pctx_app_assoc in IH. cbn [pctx_app] in IH |- *.
      eapply vplace_ghost_tr_eq.
      { eapply vplace_ghost_seq; [|exact IH].
        apply (vplace_ghost_frame _ _ _ _ _ +[] +[] (idx_tctx (proj_paths pjs))).
        by apply proj_hfield_uniq_unfold. }
      intros post [x zs] mask π [Ho Hp]. rewrite /trans_upper /= pctx_get_app. by split.
    - pose proof (IHproj_unf ltac:(apply _)) as IH. rewrite pctx_app_assoc in IH. cbn [pctx_app] in IH.
      eapply vplace_ghost_tr_eq.
      { eapply vplace_ghost_seq; [|exact IH].
        apply (vplace_ghost_frame _ _ _ _ _ +[] +[] (idx_tctx (proj_paths pjs))).
        by apply (proj_cindex_uslice_end_unfold E L p K κ ty k inhabitant). }
      intros post [x zs] mask π [[Hn Ho] Hp]. rewrite /trans_upper /=.
      split; [done|]. rewrite pctx_get_app pctx_get_kidx_slice; rewrite px_len_end //.
      apply Nat.sub_lt; [exact Hn|lia].
    - pose proof (IHproj_unf ltac:(apply _)) as IH. rewrite pctx_app_assoc in IH. cbn [pctx_app] in IH.
      eapply vplace_ghost_tr_eq.
      { eapply vplace_ghost_seq; [|exact IH].
        apply (vplace_ghost_frame _ _ _ _ _ +[_] +[] (idx_tctx (proj_paths pjs))).
        by apply (proj_index_oslice_unfold E L p m ty pi inhabitant). }
      intros post [x [z zs]] mask π [[Hn Ho] Hp]. rewrite /trans_upper /=.
      split; [done|]. intros Hl. rewrite (px_len_var _ _ 0) Hl. unfold px_len at 1.
      rewrite (hd_take1_drop inhabitant); [|exact Hn].
      split; [done|]. intros Hok. apply Hp. by constructor.
    - pose proof (IHproj_unf ltac:(apply _)) as IH. rewrite pctx_app_assoc in IH. cbn [pctx_app] in IH.
      eapply vplace_ghost_tr_eq.
      { eapply vplace_ghost_seq; [|exact IH].
        apply (vplace_ghost_frame _ _ _ _ _ +[] +[] (idx_tctx (proj_paths pjs))).
        by apply (proj_cindex_oslice_unfold E L p m ty k inhabitant). }
      intros post [x zs] mask π [[Hn Ho] Hp]. rewrite /trans_upper /=.
      split; [done|]. unfold px_len. rewrite (hd_take1_drop inhabitant) //.
  Qed.

  (** The normal forms are correct (as [proj_ctx_get], [proj_ctx_set]). *)
  Lemma proj_unf_get {E L 𝔄 ℭ} {K: pctx ℭ 𝔄} {pjs T 𝔅} {K': pctx 𝔅 ℭ} {ty g s o k} :
    proj_unf E L K pjs T K' ty g s o k → ∀ ks x, proj_idx_ok (proj_paths pjs) ks →
    o ks x → pctx_get K' x = g ks x.
  Proof.
    induction 1; intros ks x Hks Ho; cbn [pctx_get proj_paths] in *; try done;
      try (by apply IHproj_unf); try (by eapply proj_ctx_get);
      try (by destruct Ho as [_ Ho]; rewrite pctx_get_app; apply IHproj_unf).
    all: try (by destruct Ho as [Hn Ho]; change (list (~~ℭ)) in x;
      rewrite px_len_end // (hd_take1_drop inhabitant); [apply IHproj_unf|len_unify; lia]).
    all: try (destruct (proj_idx_ok_cons _ _ _ Hks) as [Hk Hks']; px_len_var0; rewrite Hk);
      destruct Ho as [Hn Ho]; unfold px_len at 1;
      rewrite (hd_take1_drop inhabitant); [by apply IHproj_unf|rewrite ?length_array_to_list; done].
  Qed.

  Lemma proj_unf_set {E L 𝔄 ℭ} {K: pctx ℭ 𝔄} {pjs T 𝔅} {K': pctx 𝔅 ℭ} {ty g s o k} :
    proj_unf E L K pjs T K' ty g s o k → ∀ ks x y, proj_idx_ok (proj_paths pjs) ks →
    o ks x → pctx_set K' x y = s ks x y.
  Proof.
    induction 1; intros ks x y Hks Ho; cbn [pctx_set proj_paths] in *; try done;
      try (by rewrite (IHproj_unf ks)); try (by erewrite proj_ctx_set);
      try (by destruct Ho as [_ Ho]; rewrite pctx_set_app (IHproj_unf ks)).
    all: try (by destruct Ho as [Hn Ho]; change (list (~~ℭ)) in x;
      rewrite px_len_end // (hd_take1_drop inhabitant); [|len_unify; lia];
      rewrite (IHproj_unf ks) //; first [apply set_take1_drop|f_equal; apply set_take1_drop];
      len_unify; lia).
    all: try (by destruct (proj_idx_ok_cons _ _ _ Hks) as [Hk Hks']; px_len_var0; rewrite Hk;
      destruct Ho as [Hn Ho]; unfold px_len; rewrite (hd_take1_drop inhabitant) //;
      rewrite (IHproj_unf (tail ks)) //; do 2 f_equal; apply set_take1_drop).
    all: try (by destruct Ho as [Hn Ho]; unfold px_len; rewrite (hd_take1_drop inhabitant) //;
      rewrite (IHproj_unf ks) //; do 2 f_equal; apply set_take1_drop).
    all: try (destruct (proj_idx_ok_cons _ _ _ Hks) as [Hk Hks']; px_len_var0; rewrite Hk);
      destruct Ho as [Hn Ho]; unfold px_len.
    all: first [have Hl: hd 0 ks < length (array_to_list x) by rewrite length_array_to_list|
                have Hl: k < length (array_to_list x) by rewrite length_array_to_list|idtac].
    all: rewrite (hd_take1_drop inhabitant) //;
      (first [rewrite (IHproj_unf (tail ks)); [|done|done]|rewrite (IHproj_unf ks); [|done|done]]);
      (first [f_equal; apply set_take1_drop|apply set_take1_drop]); rewrite ?length_array_to_list //.
  Qed.
End proj_unf_lemmas.

Section proj_fold.
  Context `{!typeG Σ}.
  Local Arguments px_len : simpl never.

  Ltac meq_norm := cbn [pctx_meq]; rewrite ?pctx_app_assoc; cbn [pctx_app].

  (** Folding back: the index elements are given back (at the models of their paths), the value
      of the place is the same up to the metadata of the unfolded unique borrows. *)
  Lemma ghost_proj_fold {𝔄 ℭ 𝔅} E L p (K: pctx ℭ 𝔄) pjs (T: type ℭ) (K': pctx 𝔅 ℭ)
      ty g s o k :
    proj_unf E L K pjs T K' ty g s o k → PctxVRoot K →
    vplace_ghost E L p (pctx_plug (pctx_app K K') (OfTy ty)) +[]
      (pctx_plug K (OfTy T)) (idx_tctx (proj_paths pjs)) k
      (λ post '-[x], λ mask π, ∀ x1, pctx_meq K' K x.1 x1 →
        post ((x1, x.2) -:: idx_models (proj_paths pjs)) mask π).
  Proof.
    induction 1; intros HR.
    - rewrite pctx_app_hole_r. eapply vplace_ghost_tr_eq; [apply vplace_ghost_nil|].
      intros post [[x ζm] []] mask π Hp. by apply (Hp x).
    - pose proof (IHproj_unf ltac:(apply _)) as IH.
      rewrite pctx_app_assoc in IH. cbn [pctx_app] in IH.
      eapply vplace_ghost_tr_eq.
      { eapply vplace_ghost_seq_r; [exact IH|].
        apply (vplace_ghost_frame _ _ _ _ _ +[] +[] (idx_tctx (proj_paths pjs))).
        by apply proj_field_fold. }
      intros post [x []] mask π Hp x1 Hm. rewrite /trans_upper /=. apply Hp. by revert Hm; meq_norm.
    - pose proof (IHproj_unf ltac:(apply _)) as IH.
      rewrite pctx_app_assoc in IH. cbn [pctx_app] in IH.
      eapply vplace_ghost_tr_eq.
      { eapply vplace_ghost_seq_r; [exact IH|].
        apply (vplace_ghost_frame _ _ _ _ _ +[] +[] (idx_tctx (proj_paths pjs))).
        by apply proj_own_fold. }
      intros post [x []] mask π Hp x1 Hm. rewrite /trans_upper /=. apply Hp. by revert Hm; meq_norm.
    - pose proof (IHproj_unf ltac:(apply _)) as IH.
      rewrite pctx_app_assoc in IH. cbn [pctx_app] in IH.
      eapply vplace_ghost_tr_eq.
      { eapply vplace_ghost_seq_r; [exact IH|].
        apply (vplace_ghost_frame _ _ _ _ _ +[] +[] (idx_tctx (proj_paths pjs))).
        by apply proj_uniq_fold. }
      intros post [x []] mask π Hp x1 Hm d g' idx. rewrite /trans_upper /=. apply Hp.
      exists x1, d, g', idx. split; [by revert Hm; meq_norm|done].
    - eapply vplace_ghost_tr_eq; [by eapply (proj_shr_fold E L p K κ ty pjs)|].
      intros post [[x ζm] []] mask π Hp. by apply (Hp x).
    - pose proof (IHproj_unf ltac:(apply _)) as IH.
      rewrite pctx_app_assoc in IH. cbn [pctx_app] in IH.
      eapply vplace_ghost_tr_eq.
      { eapply vplace_ghost_seq_r; [exact IH|].
        apply (vplace_ghost_frame _ _ _ _ _ +[] +[_] (idx_tctx (proj_paths pjs))).
        by apply (proj_index_uarr_fold E L p n K ty pi inhabitant). }
      intros post [x []] mask π Hp x1 Hm. rewrite /trans_upper /=. apply Hp. by revert Hm; meq_norm.
    - pose proof (IHproj_unf ltac:(apply _)) as IH.
      rewrite pctx_app_assoc in IH. cbn [pctx_app] in IH.
      eapply vplace_ghost_tr_eq.
      { eapply vplace_ghost_seq_r; [exact IH|].
        apply (vplace_ghost_frame _ _ _ _ _ +[] +[] (idx_tctx (proj_paths pjs))).
        by apply (proj_cindex_uarr_fold E L p n K ty k inhabitant). }
      intros post [x []] mask π Hp x1 Hm. rewrite /trans_upper /=. apply Hp. by revert Hm; meq_norm.
    - pose proof (IHproj_unf ltac:(apply _)) as IH.
      rewrite pctx_app_assoc in IH.
      eapply vplace_ghost_tr_eq.
      { eapply vplace_ghost_seq_r; [exact IH|].
        apply (vplace_ghost_frame _ _ _ _ _ +[] +[] (idx_tctx (proj_paths pjs))).
        by apply (proj_subslice_uarr_fold E L p n K ty from k (sub_wit k)). }
      intros post [x []] mask π Hp x1 Hm. rewrite /trans_upper /=. apply Hp. by revert Hm; cbn [pctx_app]; meq_norm.
    - pose proof (IHproj_unf ltac:(apply _)) as IH.
      rewrite pctx_app_assoc in IH. cbn [pctx_app] in IH.
      eapply vplace_ghost_tr_eq.
      { eapply vplace_ghost_seq_r; [exact IH|].
        apply (vplace_ghost_frame _ _ _ _ _ +[] +[_] (idx_tctx (proj_paths pjs))).
        by apply (proj_index_uslice_fold E L p K κ ty pi inhabitant). }
      intros post [x []] mask π Hp x1 Hm. rewrite /trans_upper /=. apply Hp. by revert Hm; meq_norm.
    - pose proof (IHproj_unf ltac:(apply _)) as IH.
      rewrite pctx_app_assoc in IH. cbn [pctx_app] in IH.
      eapply vplace_ghost_tr_eq.
      { eapply vplace_ghost_seq_r; [exact IH|].
        apply (vplace_ghost_frame _ _ _ _ _ +[] +[] (idx_tctx (proj_paths pjs))).
        by apply (proj_cindex_uslice_fold E L p K κ ty k inhabitant). }
      intros post [x []] mask π Hp x1 Hm. rewrite /trans_upper /=. apply Hp. by revert Hm; meq_norm.
    - pose proof (IHproj_unf ltac:(apply _)) as IH.
      rewrite pctx_app_assoc in IH. cbn [pctx_app] in IH |- *.
      eapply vplace_ghost_tr_eq.
      { eapply vplace_ghost_seq_r; [exact IH|].
        apply (vplace_ghost_frame _ _ _ _ _ +[] +[_] (idx_tctx (proj_paths pjs))).
        by apply (proj_tindex_own_fold E L p m SL K0 tyl ty pi inhabitant). }
      intros post [x []] mask π Hp x1 Hm. rewrite /trans_upper /=. apply Hp. by revert Hm; meq_norm.
    - pose proof (IHproj_unf ltac:(apply _)) as IH.
      rewrite pctx_app_assoc in IH. cbn [pctx_app] in IH |- *.
      eapply vplace_ghost_tr_eq.
      { eapply vplace_ghost_seq_r; [exact IH|].
        apply (vplace_ghost_frame _ _ _ _ _ +[] +[_] (idx_tctx (proj_paths pjs))).
        by apply (proj_tindex_uniq_fold E L p SL K tyl ty pi inhabitant). }
      intros post [x []] mask π Hp x1 Hm. rewrite /trans_upper /=. apply Hp. by revert Hm; meq_norm.
    - pose proof (IHproj_unf ltac:(apply _)) as IH.
      rewrite pctx_app_assoc in IH. cbn [pctx_app] in IH |- *.
      eapply vplace_ghost_tr_eq.
      { eapply vplace_ghost_seq_r; [exact IH|].
        apply (vplace_ghost_frame _ _ _ _ _ +[] +[] (idx_tctx (proj_paths pjs))).
        by apply (proj_tcindex_own_fold E L p m SL K0 tyl ty k inhabitant). }
      intros post [x []] mask π Hp x1 Hm. rewrite /trans_upper /=. apply Hp. by revert Hm; meq_norm.
    - pose proof (IHproj_unf ltac:(apply _)) as IH.
      rewrite pctx_app_assoc in IH. cbn [pctx_app] in IH |- *.
      eapply vplace_ghost_tr_eq.
      { eapply vplace_ghost_seq_r; [exact IH|].
        apply (vplace_ghost_frame _ _ _ _ _ +[] +[] (idx_tctx (proj_paths pjs))).
        by apply (proj_tcindex_uniq_fold E L p SL K tyl ty k inhabitant). }
      intros post [x []] mask π Hp x1 Hm. rewrite /trans_upper /=. apply Hp. by revert Hm; meq_norm.
    - pose proof (IHproj_unf ltac:(apply _)) as IH.
      rewrite pctx_app_assoc in IH. cbn [pctx_app] in IH |- *.
      eapply vplace_ghost_tr_eq.
      { eapply vplace_ghost_seq_r; [exact IH|].
        apply (vplace_ghost_frame _ _ _ _ _ +[] +[] (idx_tctx (proj_paths pjs))).
        by apply proj_hfield_own_fold. }
      intros post [x []] mask π Hp x1 Hm. rewrite /trans_upper /=. apply Hp. by revert Hm; meq_norm.
    - pose proof (IHproj_unf ltac:(apply _)) as IH.
      rewrite pctx_app_assoc in IH. cbn [pctx_app] in IH |- *.
      eapply vplace_ghost_tr_eq.
      { eapply vplace_ghost_seq_r; [exact IH|].
        apply (vplace_ghost_frame _ _ _ _ _ +[] +[] (idx_tctx (proj_paths pjs))).
        by apply proj_hfield_uniq_fold. }
      intros post [x []] mask π Hp x1 Hm. rewrite /trans_upper /=. apply Hp. by revert Hm; meq_norm.
    - pose proof (IHproj_unf ltac:(apply _)) as IH.
      rewrite pctx_app_assoc in IH. cbn [pctx_app] in IH.
      eapply vplace_ghost_tr_eq.
      { eapply vplace_ghost_seq_r; [exact IH|].
        apply (vplace_ghost_frame _ _ _ _ _ +[] +[] (idx_tctx (proj_paths pjs))).
        by apply (proj_cindex_uslice_end_fold E L p K κ ty k inhabitant). }
      intros post [x []] mask π Hp x1 Hm. rewrite /trans_upper /=. apply Hp. by revert Hm; meq_norm.
    - pose proof (IHproj_unf ltac:(apply _)) as IH.
      rewrite pctx_app_assoc in IH. cbn [pctx_app] in IH.
      eapply vplace_ghost_tr_eq.
      { eapply vplace_ghost_seq_r; [exact IH|].
        apply (vplace_ghost_frame _ _ _ _ _ +[] +[_] (idx_tctx (proj_paths pjs))).
        by apply (proj_index_oslice_fold E L p m ty pi inhabitant). }
      intros post [x []] mask π Hp x1 Hm. rewrite /trans_upper /=. apply Hp. by revert Hm; meq_norm.
    - pose proof (IHproj_unf ltac:(apply _)) as IH.
      rewrite pctx_app_assoc in IH. cbn [pctx_app] in IH.
      eapply vplace_ghost_tr_eq.
      { eapply vplace_ghost_seq_r; [exact IH|].
        apply (vplace_ghost_frame _ _ _ _ _ +[] +[] (idx_tctx (proj_paths pjs))).
        by apply (proj_cindex_oslice_fold E L p m ty k inhabitant). }
      intros post [x []] mask π Hp x1 Hm. rewrite /trans_upper /=. apply Hp. by revert Hm; meq_norm.
  Qed.
End proj_fold.

