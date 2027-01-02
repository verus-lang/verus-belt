(** * Operations on resolved places, on bytes

  Resolved places ([OfRes], [ResUniqLty],
  see [typing/place_res.v]) are read and shared, not written:
  - the access to a sub-place of a view ([view_pctx_acc]);
  - the readable leaves ([lty_rleaf]; reads below a resolved unique borrow are
    [type_read_place_instr] of [typing/place_read.v]), and a shared borrow of a leaf below
    it ([type_share_place_instr] of [typing/place_fat.v]);
  - compound referents of resolved unique borrows are not folded on bytes (see the end of
    the file);
  - unblocking a blocked leaf ([unblock_tctx_oplace_res]);
  - dropping a resolved place ([type_drop_oplace_res_instr]). *)

From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From lrust.lang Require Import proofmode.
From lrust.lang.lib Require Import new_delete.
From lrust.util Require Import update.
From lrust.typing Require Export type ltype lpath pctx_acc vplace place_own shr_bor.
From lrust.typing Require Import type_context programs lft_contexts uniq_util uniq_bor own bytes_layout value_ctx unit freeable_util sum place_shr place_resolve place_puniq place_sum place_pshr place_res place_res_view place_res_rslv pbrel_nodes pctx_tree bmask_plug pctx_xacc lty_forget slice_ty lty_wf bown_frepr.
From lrust.typing Require Export bytes_comb.
From lrust.util Require Import proph_bor.
From lrust.prophecy Require Import pbrel.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics factoring_props.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅: syn_type.

(** * The access to a sub-place of a view *)

Section view_acc.
  Context `{!typeG Σ}.

  Lemma lty_tokleafb_plug_imp {𝔅 𝔄} κ (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅) :
    pctx_uend (PUniq κ K) = None ∨ (lty_tokleafb lt' → lty_tokleafb lt) →
    lty_tokleafb (pctx_plug K lt') → lty_tokleafb (pctx_plug K lt).
  Proof. destruct K; simpl; try done. by intros [[=]|?]. Qed.

  Lemma pctx_sguards_mono {𝔅 𝔄} (K: pctx 𝔅 𝔄) n k k' G x l :
    k ≤ k' → pctx_sguards K n k G x l ⊢ pctx_sguards K n k' G x l.
  Proof.
    intros ?. induction K in x, l |- *; simpl; [done|auto| |auto| | | | | | |auto|auto|auto| | ];
      try (iIntros "[#G R]"; (iSplit; [iApply (ptr_grd_later_mono with "G"); lia|]);
        by iApply IHK);
      try (iIntros "[(%pm & % & % & #Vp & #G) R]"; (iSplit; [iExists pm; iSplit; [done|];
        iSplit; [done|]; iSplit; [done|]; iApply (ptr_vgrd_later_mono with "G"); lia|]); by iApply IHK);
      iIntros "[$ R]"; by iApply IHK.
  Qed.

  (** The nodes of slice places at the refinements of the slice steps. *)
  Lemma concat_node_pctx_l {𝔅 𝔄} (K: pctx 𝔅 (sliceₛ 𝔄)) (r0: lty (sliceₛ 𝔄)) px lt
      (C1 C2: prfn (sliceₛ 𝔄) → nat → nat → thread_id → thin_ptr → iProp Σ) x ζm q r d g tid l :
    pctx_sstep K → pctx_swf K → lty_pshape r0 →
    concat_node px (lty_rshape (pctx_plug K lt)) (lty_rshape r0) C1 C2
      (pctx_rfn (PConcatL K r0 px) x ζm q r) d g tid l ⊣⊢
    ⌜px_ok px ∧ px_len px (length x) ≤ length x⌝ ∗
    C1 (pctx_rfn K (take (px_len px (length x)) x) ζm (fcode 0 ++ q) r) d g tid l ∗
    C2 (lty_rfn r0 (drop (px_len px (length x)) x) ζm (fcode 1 ++ q)) d g tid
      (l +ₗ (px_len px (length x) * syn_bsize 𝔄)%nat).
  Proof.
    intros Hs Hw Hsh. rewrite /concat_node /= length_app (length_pctx_rfn K) //.
    rewrite length_lty_rfn_pshape // -length_app take_drop.
    destruct (decide (px_len px (length x) ≤ length x)) as [Hk|Hk]; last first.
    { iSplit; [iIntros "[% _]"|iIntros "[% _]"]; naive_solver. }
    rewrite take_app_length' ?drop_app_length';
      [|by rewrite (length_pctx_rfn K) // length_take_le..].
    rewrite slice_join_pctx_rfn // lty_rfn_pshape_join //.
  Qed.

  Lemma concat_node_pctx_r {𝔅 𝔄} (l0: lty (sliceₛ 𝔄)) (K: pctx 𝔅 (sliceₛ 𝔄)) px lt
      (C1 C2: prfn (sliceₛ 𝔄) → nat → nat → thread_id → thin_ptr → iProp Σ) x ζm q r d g tid l :
    pctx_sstep K → pctx_swf K → lty_pshape l0 →
    concat_node px (lty_rshape l0) (lty_rshape (pctx_plug K lt)) C1 C2
      (pctx_rfn (PConcatR l0 K px) x ζm q r) d g tid l ⊣⊢
    ⌜px_ok px ∧ px_len px (length x) ≤ length x⌝ ∗
    C1 (lty_rfn l0 (take (px_len px (length x)) x) ζm (fcode 0 ++ q)) d g tid l ∗
    C2 (pctx_rfn K (drop (px_len px (length x)) x) ζm (fcode 1 ++ q) r) d g tid
      (l +ₗ (px_len px (length x) * syn_bsize 𝔄)%nat).
  Proof.
    intros Hs Hw Hsh. rewrite /concat_node /= length_app (length_pctx_rfn K) //.
    rewrite length_lty_rfn_pshape // -length_app take_drop.
    destruct (decide (px_len px (length x) ≤ length x)) as [Hk|Hk]; last first.
    { iSplit; [iIntros "[% _]"|iIntros "[% _]"]; naive_solver. }
    rewrite take_app_length' ?drop_app_length';
      [|by rewrite length_lty_rfn_pshape // length_take_le..].
    rewrite slice_join_pctx_rfn // lty_rfn_pshape_join //.
  Qed.

  (** The path [K] has a step into a field of an unfolded union. *)
  Fixpoint pctx_unode {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool :=
    match K with
    | PHole | PShr _ _ => false
    | PUnionF _ _ _ _ _ _ => true
    | GPField _ _ _ K _ | GPOwn _ _ K | PSum _ _ _ _ K | PUniq _ K | PResUniq _ K
    | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PAsSlice _ _ K | POpened _ _ _ K
    | PAsArray _ _ _ K | PSliceAt _ _ _ K => pctx_unode K
    end.

  Lemma upat_p_pset_some {F: syn_type → Type} {𝔄l} (rs: plist (λ 𝔅, option (F 𝔅)) 𝔄l) i a b :
    upat_p (pset rs i (Some a)) = upat_p (pset rs i (Some b)).
  Proof.
    apply upat_p_ext=> j. destruct (decide (j = i)) as [->|Hj].
    - rewrite !(pset_lookup (F:=λ 𝔅, option (F 𝔅))). split; intros _; by eexists.
    - by rewrite !(pset_lookup_ne (F:=λ 𝔅, option (F 𝔅))).
  Qed.

  Lemma uvchild_view_depth_mono {𝔅} (olt: option (lty 𝔅)) κ m segs p (or: option (prfn 𝔅))
      d g d' g' tid l :
    d ≤ d' → g ≤ g' →
    uvchild (match olt with Some lt => Some (lty_view lt κ m) | None => None end)
      segs p or d g tid l ⊢
    uvchild (match olt with Some lt => Some (lty_view lt κ m) | None => None end)
      segs p or d' g' tid l.
  Proof. intros. destruct olt, or; cbn [uvchild]; [by apply lty_view_depth_mono|done..]. Qed.

  (** ** Closing a hole with new bytes

      The unblock of a blocked leaf in a view ([unblock_tctx_oplace_res]) closes the hole with
      the bytes it has after the unblock: they are written into the unions of the region of the
      hole ([pctx_bset]), whose views then tie them to their chunks. *)

  (** The conditions on a hole [lt] at [r] of [n] bytes closed as [lt'] at [r'] with the bytes
      [fb]: [lt'] has no exclusive bytes and no prophetic leaves (its mask is [None]), [r] has a
      mask at every byte, the exclusive
      bytes of [lt] are in the hole if its bytes are known, the lifetime at which the bytes are
      shared and whether they are known do not change, and the new bytes are plain if they are
      known and the values of the hole embed no cells ([syn_nocellv]). *)
  Definition hole_bok {𝔅} (lt lt': lty 𝔅) (r r': prfn 𝔅) (n: nat) (fb: list fbyte) : Prop :=
    length fb = n ∧ (∀ m, slty_excl m lt' = []) ∧ (lty_vknown lt → ∀ m j, j ∈ slty_excl m lt → j < n) ∧
    lty_blft lt' = lty_blft lt ∧ lty_vknown lt' = lty_vknown lt ∧
    (∀ n' π, prfn_bmask r' n' π = replicate n' None) ∧ (∀ n' π, Forall is_Some (prfn_bmask r n' π)) ∧
    (lty_vknown lt → syn_nocellv 𝔅 → fbs_plain fb).

  (** The bytes of a fully masked hole [r] of [n] bytes are not constant at any byte (those of a
      prophetic leaf, [PlaceGhostB]): the bytes of the views of the leaves refined by their
      current values, which are constant, are not in the hole ([segs_change]). *)
  Definition hole_nconst {𝔅} (r: prfn 𝔅) (n: nat) : Prop :=
    ∀ k b, k < n → ¬ ∀ π, mjoin (prfn_bmask r n π !! k) = Some b.

  (** The conditions on a hole [lt] at [r] of [n] bytes, closed as [lt'] at [r'] without a byte
      write, with the bytes [fb] in memory (the unblock of a leaf refined by its current value):
      as [hole_bok], but neither [r] nor [r'] has a mask, and the denotation does not change. *)
  Definition hole_iok {𝔅} (lt lt': lty 𝔅) (r r': prfn 𝔅) (n: nat) (fb: list fbyte) : Prop :=
    length fb = n ∧ (∀ m, slty_excl m lt' = []) ∧ (lty_vknown lt → ∀ m j, j ∈ slty_excl m lt → j < n) ∧
    lty_blft lt' = lty_blft lt ∧ lty_vknown lt' = lty_vknown lt ∧
    (∀ n' π, prfn_bmask r' n' π = replicate n' None) ∧ (∀ n' π, prfn_bmask r n' π = replicate n' None) ∧
    (∀ π, prfn_den r' π = prfn_den r π) ∧
    (lty_vknown lt → syn_nocellv 𝔅 → fbs_plain fb).

  Lemma lty_blft_plug_eq {𝔅 𝔄} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅) :
    lty_blft lt' = lty_blft lt → lty_blft (pctx_plug K lt') = lty_blft (pctx_plug K lt).
  Proof.
    intros H. induction K; simpl; rewrite ?hcmap_app ?hcmap_hlist_set /= ?(IHK lt lt' H) //.
  Qed.

  (** (With no split at [EndLength] above the first pointer step: whether the bytes of such a
      split are known depends on the exclusive bytes of its right part.) *)
  Lemma lty_vknown_plug_eq {𝔅 𝔄} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅) :
    pctx_nend K → lty_vknown lt' = lty_vknown lt →
    lty_vknown (pctx_plug K lt') = lty_vknown (pctx_plug K lt).
  Proof.
    intros Hn H. induction K; cbn [pctx_nendm] in Hn; simpl;
      try (match type of Hn with
           | _ = false ∧ _ => destruct Hn as [He Hn]; rewrite He /=
           | ¬ _ ∧ _ => destruct Hn as [_ Hn] end);
      rewrite ?hcmap_app ?hcmap_hlist_set /= ?(IHK lt lt' Hn H) //.
  Qed.

  Local Lemma foldr_andb_true_iff (bs: list bool) :
    foldr andb true bs = true ↔ Forall (λ b, b = true) bs.
  Proof.
    induction bs as [|b bs IH]; simpl; [split; auto|].
    rewrite andb_true_iff Forall_cons IH. done.
  Qed.

  Local Lemma foldr_andb_mid_imp (bs1 bs2: list bool) (b b': bool) :
    (b' → b) → foldr andb true (bs1 ++ b' :: bs2) → foldr andb true (bs1 ++ b :: bs2).
  Proof.
    intros Hb H. apply Is_true_eq_true in H. apply Is_true_eq_left.
    rewrite foldr_andb_true_iff Forall_app Forall_cons in H. destruct H as (? & ? & ?).
    apply foldr_andb_true_iff, Forall_app. split; [done|]. apply Forall_cons. split; [|done].
    apply Is_true_eq_true, Hb, Is_true_eq_left. done.
  Qed.

  Local Lemma foldr_andb_insert_imp (bs: list bool) (i: nat) (b b': bool) :
    (b' → b) → foldr andb true (<[i := b']> bs) → foldr andb true (<[i := b]> bs).
  Proof.
    intros Hb. destruct (decide (i < length bs)) as [Hi|Hi]; last first.
    { rewrite !list_insert_ge //; lia. }
    rewrite !insert_take_drop //. by apply foldr_andb_mid_imp.
  Qed.

  (** The bytes of a plugged place are known only if they are with the old hole, if those of
      the new hole are known only if those of the old hole are. *)
  Lemma lty_vknown_plug_imp {𝔅 𝔄} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅) :
    pctx_nend K → (lty_vknown lt' → lty_vknown lt) →
    lty_vknown (pctx_plug K lt') → lty_vknown (pctx_plug K lt).
  Proof.
    intros Hn H. induction K; cbn [pctx_nendm] in Hn; simpl;
      try (match type of Hn with
           | _ = false ∧ _ => destruct Hn as [He Hn]; rewrite He /=
           | ¬ _ ∧ _ => destruct Hn as [_ Hn] end);
      rewrite ?hcmap_app ?hcmap_hlist_set /=; try done.
    all: try (by apply foldr_andb_insert_imp, (IHK lt lt' Hn H)).
    all: try (by apply (IHK lt lt' Hn H)).
    all: try (intros [? ?]%andb_prop_elim; apply andb_prop_intro;
      split; first [done|by apply (IHK lt lt' Hn H)]).
    all: intros [? Hk]%andb_prop_elim; apply andb_prop_intro; split; [done|].
    all: move: Hk; apply foldr_andb_mid_imp.
    all: intros [? ?]%andb_prop_elim; apply andb_prop_intro; split; [done|]; by apply (IHK lt lt' Hn H).
  Qed.

  Local Lemma concat_zip_mid_sub (offsets: list nat) (L1 L2: list (list nat)) (M M': list nat) :
    M ⊆ M' →
    concat (zip_with (λ o ks, (λ k, o + k)%nat <$> ks) offsets (L1 ++ M :: L2)) ⊆
      concat (zip_with (λ o ks, (λ k, o + k)%nat <$> ks) offsets (L1 ++ M' :: L2)).
  Proof.
    intros HM. rewrite !zip_with_app_r.
    destruct (drop (length L1) offsets) as [|o offsets']; [done|]. rewrite /= !concat_app /=. set_solver.
  Qed.

  Local Lemma concat_imap_insert_sub (f: nat → list nat → list nat) (Xs: list (list nat)) (i: nat)
      (A A': list nat) :
    (∀ j B B', B ⊆ B' → f j B ⊆ f j B') → A ⊆ A' →
    concat (imap f (<[i := A]> Xs)) ⊆ concat (imap f (<[i := A']> Xs)).
  Proof.
    intros Hf HA. induction Xs as [|X Xs IH] in i, f, Hf |- *; [done|].
    destruct i as [|i]; simpl.
    - have := Hf 0%nat A A' HA. set_solver.
    - have := IH (f ∘ S) i (λ j, Hf (S j)). set_solver.
  Qed.

  Local Lemma list_fmap_sub (f: nat → nat) (X Y: list nat) : X ⊆ Y → f <$> X ⊆ f <$> Y.
  Proof. intros H x. rewrite !elem_of_list_fmap. naive_solver. Qed.

  Local Lemma list_filter_sub (P: nat → Prop) `{∀ x, Decision (P x)} (X Y: list nat) :
    X ⊆ Y → filter P X ⊆ filter P Y.
  Proof. intros HX x. rewrite !elem_of_list_filter. naive_solver. Qed.

  Local Lemma list_app_sub (X X' Y Y': list nat) : X ⊆ X' → Y ⊆ Y' → X ++ Y ⊆ X' ++ Y'.
  Proof. intros H1 H2 x. rewrite !elem_of_app. naive_solver. Qed.

  (** The exclusive bytes of a plugged place only grow with those of the hole. *)
  Lemma pctx_sexcl_mono {𝔅 𝔄} mx (K: pctx 𝔅 𝔄) (Xh Xh': option nat → list nat) :
    (∀ m, Xh m ⊆ Xh' m) → pctx_sexcl mx K Xh ⊆ pctx_sexcl mx K Xh'.
  Proof.
    intros H. induction K in mx |- *; cbn [pctx_sexcl]; try done.
    all: try (by apply concat_zip_mid_sub).
    all: try (rewrite /union_excl; apply concat_imap_insert_sub; [|done];
      intros j B B' HB; by apply list_fmap_sub, list_filter_sub).
    all: try destruct mx; simpl; rewrite ?app_nil_r; try apply list_app_sub; try apply list_fmap_sub; done.
  Qed.

  Lemma pctx_excl_mono {𝔅 𝔄} (K: pctx 𝔅 𝔄) (Xh Xh': option nat → list nat) :
    (∀ m, Xh m ⊆ Xh' m) → pctx_excl K Xh ⊆ pctx_excl K Xh'.
  Proof. apply pctx_sexcl_mono. Qed.

  (** The exclusive bytes of a plugged place whose bytes are known only grow with those of the
      hole, if those of the new hole grow where its bytes are known. *)
  Lemma pctx_sexcl_mono_vknown {𝔅 𝔄} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅) :
    pctx_nend K → (lty_vknown lt' → ∀ m, slty_excl m lt ⊆ slty_excl m lt') →
    lty_vknown (pctx_plug K lt') → ∀ mx, pctx_sexcl mx K (lty_xexcl lt) ⊆ pctx_sexcl mx K (lty_xexcl lt').
  Proof.
    intros Hn H. induction K; cbn [pctx_nendm] in Hn; cbn [pctx_plug lty_vknown];
      intros Hk mx; cbn [pctx_sexcl]; try done.
    - by apply H.
    - destruct Hn as [_ Hn]. apply concat_zip_mid_sub, (IHK lt lt' Hn H).
      apply Is_true_eq_true in Hk. apply andb_true_iff in Hk as [_ Hk].
      rewrite hcmap_app foldr_andb_true_iff Forall_app Forall_cons in Hk. destruct Hk as (_ & Hk & _).
      apply andb_true_iff in Hk as [_ Hk]. by rewrite Hk.
    - destruct Hn as [_ Hn]. apply Is_true_eq_true in Hk.
      apply andb_true_iff in Hk as [[_ Hk]%andb_true_iff _].
      destruct mx; simpl; apply list_app_sub; try done; apply (IHK lt lt' Hn H); by rewrite Hk.
    - destruct Hn as [_ Hn]. apply Is_true_eq_true in Hk.
      apply andb_true_iff in Hk as [_ Hk].
      destruct mx; simpl; apply list_app_sub; try done; apply list_fmap_sub, (IHK lt lt' Hn H); by rewrite Hk.
    - apply Is_true_eq_true in Hk. apply andb_true_iff in Hk as [_ Hk].
      simpl. rewrite !app_nil_r. apply list_fmap_sub, (IHK lt lt' Hn H). by rewrite Hk.
    - by apply (IHK lt lt' Hn H).
    - rewrite /union_excl. apply concat_imap_insert_sub;
        [intros j B B' HB; by apply list_fmap_sub, list_filter_sub|].
      apply (IHK lt lt' Hn H). apply Is_true_eq_true in Hk. rewrite hcmap_hlist_set in Hk.
      apply foldr_andb_true_iff in Hk. have Hi : fin_to_nat i < length (hcmap (λ _ ol,
        match ol with Some lt => lty_vknown lt | None => true end) os) by rewrite length_hcmap; apply fin_to_nat_lt.
      rewrite (Forall_lookup_1 _ _ _ _ Hk (list_lookup_insert _ _ _ Hi)). done.
  Qed.

  (** The conditions on a hole [lt] at [r] closed as [lt'] at [r'] that keep the bytes of the
      unfolded unions on the path: the masks and the denotation of the refinement do not change,
      the bytes of [lt'] are known only if those of [lt] are, the exclusive bytes of the hole
      only grow if the bytes of [lt'] are known (the views of the unions bound their exclusive
      bytes only then, [view_union]), the lifetimes at which its bytes are shared ([lty_blft])
      only grow, and the byte facts of the hole ([lty_bfacts]) are kept. *)
  Definition hole_vsame {𝔅} (lt lt': lty 𝔅) (r r': prfn 𝔅) : Prop :=
    (∀ n π, prfn_bmask r' n π = prfn_bmask r n π) ∧ (∀ π, prfn_den r' π = prfn_den r π) ∧
    (lty_vknown lt' → lty_vknown lt) ∧ (lty_vknown lt' → ∀ m, slty_excl m lt ⊆ slty_excl m lt') ∧
    lty_blft lt ⊆ lty_blft lt' ∧
    (∀ fb, lty_bfacts lt r fb ⊢ lty_bfacts lt' r' fb).

  Lemma hole_vsame_refl {𝔅} (lt: lty 𝔅) r : hole_vsame lt lt r r.
  Proof. done. Qed.

  (** A hole shared at no lifetime, closed at the same masks and denotation as a hole whose
      bytes are not known and that has no byte facts. *)
  Lemma hole_vsame_nil {𝔅} (lt lt': lty 𝔅) r r' :
    (∀ n π, prfn_bmask r' n π = prfn_bmask r n π) → (∀ π, prfn_den r' π = prfn_den r π) →
    lty_vknown lt' = false → lty_blft lt = static →
    lty_bfacts lt' = (λ _ _, True%I) → hole_vsame lt lt' r r'.
  Proof.
    intros ?? Hk Hb Hf. split_and!; [done|done| | | |].
    - by rewrite Hk.
    - by rewrite Hk.
    - rewrite Hb. set_solver.
    - intros fb. rewrite Hf. by iIntros.
  Qed.

  (** ** Byte facts of the fields of an unfolded union *)

  (** The byte facts of a field [j] of a union, in [ubfacts]. *)
  Definition ubentry (UL: union_layout) {𝔅l}
      (bfs: hlist (λ 𝔅, option (prfn 𝔅 → list fbyte → iProp Σ)) 𝔅l)
      (rs: plist (λ 𝔅, option (prfn 𝔅)) 𝔅l) (fbs: list fbyte) (j: fin (length 𝔅l)) : iProp Σ :=
    match bfs +!! j, rs -!! j with
    | Some f, Some rj => if syn_nocell (𝔅l !!ₗ j) then True
        else f rj (list_slice (union_offset UL 𝔅l j) (syn_bsize (𝔅l !!ₗ j)) fbs)
    | _, _ => True
    end%I.

  Lemma ubfacts_ubentry UL {𝔅l} bfs (rs: plist (λ 𝔅, option (prfn 𝔅)) 𝔅l) fbs :
    ubfacts UL bfs rs fbs = ([∗ list] j ∈ finite.fin_enum (length 𝔅l), ubentry UL bfs rs fbs j)%I.
  Proof. done. Qed.

  Global Instance ubfacts_lty_persistent UL {𝔅l} (lts: hlist (λ 𝔅, option (lty 𝔅)) 𝔅l) rs fbs :
    Persistent (ubfacts UL (hmap (λ _ ol, match ol with Some lt => Some (lty_bfacts lt)
      | None => None end) lts) rs fbs).
  Proof.
    apply ubfacts_persistent=> j f r fb. rewrite hmap_hlookup.
    destruct (lts +!! j); [|done]. intros [= <-]. apply _.
  Qed.

  Lemma ubfacts_lookup UL {𝔅l} bfs (rs: plist (λ 𝔅, option (prfn 𝔅)) 𝔅l) fbs (j: fin (length 𝔅l)) :
    ubfacts UL bfs rs fbs ⊢ ubentry UL bfs rs fbs j.
  Proof.
    rewrite ubfacts_ubentry. iIntros "B". have Hin := elem_of_fin_enum j.
    apply elem_of_list_lookup in Hin as [k Hk]. by iDestruct (big_sepL_lookup with "B") as "$".
  Qed.

  (** The byte facts of the fields of a union of which the field [i] changes, with the bytes
      of the other fields that may embed cells. *)
  Lemma ubfacts_change UL {𝔅l} bfs bfs' (rs rs': plist (λ 𝔅, option (prfn 𝔅)) 𝔅l)
      (i: fin (length 𝔅l)) fbs fbs' :
    (∀ j, j ≠ i → bfs' +!! j = bfs +!! j ∧ rs' -!! j = rs -!! j) →
    (∀ j, j ≠ i → syn_nocell (𝔅l !!ₗ j) = false → is_Some (rs -!! j) →
      list_slice (union_offset UL 𝔅l j) (syn_bsize (𝔅l !!ₗ j)) fbs' =
      list_slice (union_offset UL 𝔅l j) (syn_bsize (𝔅l !!ₗ j)) fbs) →
    ubfacts UL bfs rs fbs -∗ ubentry UL bfs' rs' fbs' i -∗ ubfacts UL bfs' rs' fbs'.
  Proof.
    iIntros (Heq Hsl) "B Bi". rewrite !ubfacts_ubentry.
    have Hin := elem_of_fin_enum i. apply elem_of_list_lookup in Hin as [k Hk].
    have Hnd : NoDup (finite.fin_enum (length 𝔅l)).
    { change (finite.fin_enum (length 𝔅l)) with (finite.enum (fin (length 𝔅l))).
      apply finite.NoDup_enum. }
    iDestruct (big_sepL_delete with "B") as "[_ B]"; [exact Hk|].
    iApply (big_sepL_delete _ _ k); [exact Hk|]. iFrame "Bi".
    iApply (big_sepL_impl with "B"). iIntros "!>" (k' j Hk') "B". case_decide as Hkk; [done|].
    have Hne : j ≠ i.
    { intros ->. by apply Hkk, (NoDup_lookup _ _ _ _ Hnd Hk' Hk). }
    destruct (Heq j Hne) as [Hb Hr]. rewrite /ubentry Hb Hr.
    destruct (bfs +!! j) as [f|]; [|done]. destruct (rs -!! j) as [rj|] eqn:Ej; [|done].
    destruct (syn_nocell (𝔅l !!ₗ j)) eqn:En; [done|]. rewrite Hsl //; by eexists.
  Qed.


  Local Lemma lft_foldr_mid_sub (κs1 κs2: list lft) (κ κ': lft) :
    κ ⊆ κ' → foldr (⊓) static (κs1 ++ κ :: κs2) ⊆ foldr (⊓) static (κs1 ++ κ' :: κs2).
  Proof.
    intros H. induction κs1 as [|κ0 κs1 IH]; simpl; unfold meet, llft_intersect in *; set_solver.
  Qed.

  Local Lemma lft_foldr_insert_sub (κs: list lft) (i: nat) (κ κ': lft) :
    κ ⊆ κ' → foldr (⊓) static (<[i := κ]> κs) ⊆ foldr (⊓) static (<[i := κ']> κs).
  Proof.
    intros H. destruct (decide (i < length κs)) as [Hi|Hi]; last first.
    { rewrite !list_insert_ge //; lia. }
    rewrite !insert_take_drop //. by apply lft_foldr_mid_sub.
  Qed.

  Lemma lty_blft_plug_sub {𝔅 𝔄} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅) :
    lty_blft lt ⊆ lty_blft lt' → lty_blft (pctx_plug K lt) ⊆ lty_blft (pctx_plug K lt').
  Proof.
    intros H. induction K; simpl; rewrite ?hcmap_app ?hcmap_hlist_set /=; try done.
    all: specialize (IHK lt lt' H).
    all: try (by apply lft_foldr_mid_sub); try (by apply lft_foldr_insert_sub); try done.
    all: unfold meet, llft_intersect in *; set_solver.
  Qed.

  (** The number of elements of a slice value (1 for a value of another type). *)
  Definition syn_vlen {𝔄} : ~~𝔄 → nat :=
    match 𝔄 return ~~𝔄 → nat with sliceₛ _ => λ xs, length xs | _ => λ _, 1%nat end.

  (** A hole below a slice step of a known slice place is at a nonempty slice. *)
  Lemma pctx_sstep_vlen {𝔅 𝔄} (K: pctx 𝔅 𝔄) (lt: lty 𝔅) x :
    pctx_sstep K → lty_vknown (pctx_plug K lt) → pctx_in K x → 0 < syn_vlen x.
  Proof.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l EL tyl i w K IH|𝔅 𝔄' κ K IH|
      𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄s K IH r0 px|𝔅 𝔄s l0 K IH px|𝔅 𝔄s w K IH|𝔅 𝔄s na Hn ty K IH|
      𝔅 𝔄l UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s ltS0 pxS wS K IH] in lt, x |- *;
      intros Hs Hk Hin; simpl in Hs, Hk, Hin |- *; try done.
    - apply andb_prop_elim in Hk as [[_ Hk]%andb_prop_elim _]. destruct Hin as (_ & Hle & Hs' & _ & Hin).
      have := IH lt _ Hs' Hk Hin. rewrite /= length_take. lia.
    - apply andb_prop_elim in Hk as [_ Hk]. destruct Hin as (_ & Hle & _ & Hs' & Hin).
      have := IH lt _ Hs' Hk Hin. rewrite /= length_drop. lia.
    - destruct Hin as [-> _]. lia.
  Qed.

  (** In the region of the root, a known place has a known hole, whose values embed no cells
      if those of the place embed none. *)
  Lemma lty_vknown_plug_region {𝔅 𝔄} (K: pctx 𝔅 𝔄) (lt: lty 𝔅) x :
    pctx_in_region K → pctx_in K x → lty_vknown (pctx_plug K lt) →
    lty_vknown lt ∧ (syn_nocellv 𝔄 → syn_nocellv 𝔅).
  Proof.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l EL tyl i w K IH|𝔅 𝔄' κ K IH|
      𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄s K IH r0 px|𝔅 𝔄s l0 K IH px|𝔅 𝔄s w K IH|𝔅 𝔄s na Hn ty K IH|
      𝔅 𝔄l UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s ltS0 pxS wS K IH] in lt, x |- *;
      intros Hreg Hin Hk; simpl in Hreg, Hin, Hk |- *; try done.
    - apply andb_prop_elim in Hk as [_ Hk]. apply Is_true_eq_true in Hk.
      rewrite hcmap_app /= foldr_andb_true_iff Forall_app Forall_cons in Hk.
      destruct Hk as (_ & Hf & _). apply andb_true_iff in Hf as [_ Hf].
      destruct (IH lt _ Hreg Hin (Is_true_eq_left _ Hf)) as [? Hn]. split; [done|].
      intros Hc. apply Hn, syn_nocellv_of. apply Is_true_eq_true in Hc. apply Is_true_eq_left.
      move: Hc. rewrite /syn_nocellv /= forallb_app /=. by intros [_ [-> _]%andb_prop]%andb_prop.
    - apply andb_prop_elim in Hk as [[_ Hk]%andb_prop_elim _]. destruct Hin as (_ & _ & _ & _ & Hin).
      exact (IH lt _ Hreg Hin Hk).
    - apply andb_prop_elim in Hk as [_ Hk]. destruct Hin as (_ & _ & _ & _ & Hin).
      exact (IH lt _ Hreg Hin Hk).
    - apply andb_prop_elim in Hk as [_ Hk]. destruct Hin as [_ Hin].
      destruct (IH lt _ Hreg Hin Hk) as [? Hn]. split; [done|].
      intros Hc. apply Hn. by apply syn_nocellv_of.
    - destruct Hin as [Hs Hin].
      have Hl := pctx_sstep_vlen K lt _ Hs Hk Hin. rewrite /= length_array_to_list in Hl.
      destruct (IH lt _ Hreg Hin Hk) as [? Hn']. split; [done|].
      intros Hc. apply Hn'. rewrite /syn_nocellv /=. move: Hc. rewrite /syn_nocellv /=.
      clear -Hl. destruct na as [|na]; [lia|]. simpl. by intros [? _]%andb_prop_elim.
    - destruct Hin as [_ Hin]. apply Is_true_eq_true in Hk.
      rewrite hcmap_hlist_set foldr_andb_true_iff in Hk.
      have Hf : lty_vknown (pctx_plug K lt) = true.
      { rewrite Forall_lookup in Hk. apply (Hk (fin_to_nat i)). apply list_lookup_insert.
        rewrite length_hcmap. apply fin_to_nat_lt. }
      destruct (x.2 -!! i) as [y|]; [|done].
      destruct (IH lt y Hreg Hin (Is_true_eq_left _ Hf)) as [? Hn]. split; [done|].
      intros Hc. apply Hn, syn_nocellv_of. apply Is_true_eq_true in Hc. apply Is_true_eq_left.
      move: Hc. rewrite /syn_nocellv /= forallb_forall=> Hc. apply Hc.
      apply elem_of_list_In, elem_of_list_lookup. exists (fin_to_nat i). by rewrite -llookup_lookup.
  Qed.

  (** A guard of the plain bytes of [fbs] outside [X] guards each of them. *)
  Lemma ubytes_out_grd_gfb G F n l X fbs (k: nat) fb :
    fbs !! k = Some fb → k ∉ X → (G &&{F; n}&&> ubytes_out l X fbs) -∗ G &&{F; n}&&> gfb (l +ₗ k) fb.
  Proof.
    iIntros (Hk Hx) "#G". iApply (guards_weaken_rhs_wand with "G"). iIntros "!> B".
    rewrite /ubytes_out. iDestruct (big_sepL_lookup_acc with "B") as "[B Cl]"; [exact Hk|].
    rewrite decide_False //. iFrame "B". iIntros "B". by iApply "Cl".
  Qed.

  Lemma pctx_slft_region {𝔅 𝔄} (K: pctx 𝔅 𝔄) κ : pctx_in_region K → pctx_slft K κ = κ.
  Proof. induction K; simpl; done. Qed.

  (** At each union step of the region, the slot of the hole fits in the field. *)
  Lemma pctx_hfits_ufit {𝔅 𝔄} (K: pctx 𝔅 𝔄) x ζm q pm n :
    pctx_in_region K → pctx_tpmok K → pctx_hfits K x ζm q pm → pctx_ufit K (pctx_hslot K x pm n).
  Proof.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l EL tyl i w K IH|𝔅 𝔄' κ K IH|
      𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄s K IH r0 px|𝔅 𝔄s l0 K IH px|𝔅 𝔄s w K IH|𝔅 𝔄s na Hn ty K IH|
      𝔅 𝔄l UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s ltS0 pxS wS K IH] in x, q, n |- *;
      intros Hreg Htm Hf; simpl in Hreg, Htm, Hf |- *; try done.
    all: try (match goal with |- _ ∧ _ => idtac end; destruct Hf as (Hb & Hf); destruct Htm as [Hnend Htm];
      split; [by erewrite <-(pctx_hole_offset_hoffset K _ Hnend)|by eapply IH]).
    all: repeat match goal with H: _ ∧ _ |- _ => destruct H as [_ H] end; by eapply IH.
  Qed.

  (** The fold of a function over the entries of a union does not depend on the entry [i] if
      the function at the offset of [i] does not. *)
  Local Lemma popt_fold_offset_ext_at {A B} {F: A → Type} (f: ∀ X, nat → F X → B → B) {Xl: list A}
      offsets (xl: plist (λ X, option (F X)) Xl) (i: fin (length Xl)) (a a': F (Xl !!ₗ i)) b :
    (∀ b', f _ (nth (fin_to_nat i) offsets 0%nat) a b' = f _ (nth (fin_to_nat i) offsets 0%nat) a' b') →
    popt_fold_offset f offsets (pset xl i (Some a)) b = popt_fold_offset f offsets (pset xl i (Some a')) b.
  Proof.
    induction Xl as [|X Xl IH] in offsets, xl, i, a, a' |- *; [inv_fin i|]. destruct xl as [ox xl].
    revert a a'. inv_fin i.
    - intros a a' H. simpl. destruct offsets; simpl in *; by rewrite H.
    - intros i a a' H.
      have Hnth : nth (fin_to_nat (FS i)) offsets 0%nat = nth (fin_to_nat i) (tail offsets) 0%nat.
      { destruct offsets; [destruct (fin_to_nat i)|]; done. }
      simpl. rewrite (IH (tail offsets) xl i a a'); [done|].
      intros b'. rewrite -Hnth. apply H.
  Qed.

  Local Lemma union_merge_at_fchunks' chs bs o fb :
    union_merge_at chs (fchunks chs bs) o fb = fchunks chs (list_inserts o fb bs).
  Proof.
    rewrite /union_merge_at /fchunks.
    induction chs as [|[o' n] chs IH]; [done|]. simpl. f_equal; [|done].
    apply list_eq=> j. rewrite list_lookup_imap /list_slice /=.
    destruct (decide (j < n)) as [Hj|Hj]; last first.
    { rewrite !lookup_take_ge; [done|lia|lia]. }
    rewrite !lookup_take // !lookup_drop.
    destruct (decide (o' + j < length bs)) as [Hb|Hb]; last first.
    { have H1 : bs !! (o' + j) = None by apply lookup_ge_None_2; lia.
      have H2 : list_inserts o fb bs !! (o' + j) = None.
      { apply lookup_ge_None_2. rewrite length_inserts. lia. }
      by rewrite H1 H2. }
    destruct (lookup_lt_is_Some_2 bs (o' + j)) as [b Hb']; [done|]. rewrite Hb' /=.
    destruct (decide (o ≤ o' + j < o + length fb)) as [Hin|Hin].
    - rewrite list_lookup_inserts //.
      destruct (lookup_lt_is_Some_2 fb (o' + j - o)) as [b' ->]; [lia|]. done.
    - destruct (decide (o' + j < o)).
      + by rewrite list_lookup_inserts_lt.
      + rewrite list_lookup_inserts_ge; [done|lia].
  Qed.

  Local Lemma union_merge_at_map chs rc o fb :
    length rc = length chs →
    union_merge_at chs rc o fb = chunks_map chs rc (λ p b,
      if decide (o ≤ p < o + length fb)%nat then default b (fb !! (p - o)%nat) else b).
  Proof.
    intros Hl. apply list_eq=> k. rewrite /union_merge_at /chunks_map lookup_zip_with list_lookup_imap.
    destruct (chs !! k) as [ch|] eqn:Ech; destruct (rc !! k) as [c|] eqn:Ec; try done;
      try (apply lookup_lt_Some in Ech; apply lookup_ge_None_1 in Ec; lia);
      try (apply lookup_lt_Some in Ec; apply lookup_ge_None_1 in Ech; lia).
  Qed.

  (** The masks of the fields of a union stay separate if the mask of the field [i] shrinks. *)
  Local Lemma union_msep_shrink UL {𝔄l} (rs: plist (λ 𝔅, option (prfn 𝔅)) 𝔄l) i
      (a a': prfn (𝔄l !!ₗ i)) :
    (∀ π k, mjoin (prfn_bmask a' (syn_bsize (𝔄l !!ₗ i)) π !! k) = None ∨
      prfn_bmask a' (syn_bsize (𝔄l !!ₗ i)) π !! k = prfn_bmask a (syn_bsize (𝔄l !!ₗ i)) π !! k) →
    union_msep UL (pset rs i (Some a)) → union_msep UL (pset rs i (Some a')).
  Proof.
    intros H Hm j1 j2 rj Hne Hs1 Hj2 π k Hk.
    have Hs1' : is_Some (pset rs i (Some a) -!! j1).
    { destruct (decide (j1 = i)) as [->|Hj1].
      - rewrite (pset_lookup (F:=λ 𝔅, option (prfn 𝔅))). by eexists.
      - rewrite (pset_lookup_ne (F:=λ 𝔅, option (prfn 𝔅))) // in Hs1.
        by rewrite (pset_lookup_ne (F:=λ 𝔅, option (prfn 𝔅))). }
    destruct (decide (j2 = i)) as [->|Hj].
    - rewrite (pset_lookup (F:=λ 𝔅, option (prfn 𝔅))) in Hj2. injection Hj2 as <-.
      destruct (H π k) as [Hk'|Hk']; [done|]. rewrite Hk'.
      apply (Hm j1 i a); [done|done| |done]. by rewrite (pset_lookup (F:=λ 𝔅, option (prfn 𝔅))).
    - rewrite (pset_lookup_ne (F:=λ 𝔅, option (prfn 𝔅))) // in Hj2.
      apply (Hm j1 j2 rj); [done|done| |done]. by rewrite (pset_lookup_ne (F:=λ 𝔅, option (prfn 𝔅))).
  Qed.

  (** The pin of the view of a union after the bytes [fb] at the offset [o] (in the field [i],
      whose mask is [None] there and unchanged elsewhere) are written into its chunks. *)
  Lemma union_vpin_bset UL {𝔄l} rc (rs: plist (λ 𝔅, option (prfn 𝔅)) 𝔄l) i
      (a a': prfn (𝔄l !!ₗ i)) X X' fbs bπ o fb :
    let oi := union_offset UL 𝔄l i in let s := syn_bsize (𝔄l !!ₗ i) in
    oi ≤ o → o + length fb ≤ oi + s →
    (∀ π k, ¬ (o - oi ≤ k < o - oi + length fb)%nat →
       prfn_bmask a' s π !! k = prfn_bmask a s π !! k) →
    (∀ π k, (o - oi ≤ k < o - oi + length fb)%nat → mjoin (prfn_bmask a' s π !! k) = None) →
    (∀ k, k ∉ X' → ¬ (o ≤ k < o + length fb)%nat → k ∉ X) → length fbs = union_size UL 𝔄l →
    union_msep UL (pset rs i (Some a)) → union_vpin_at UL rc (pset rs i (Some a)) X fbs bπ →
    union_msep UL (pset rs i (Some a')) ∧
    union_vpin_at UL (union_merge_at (union_chs UL 𝔄l) rc o fb) (pset rs i (Some a')) X'
      (list_inserts o fb fbs) (λ π, list_inserts o fb (bπ π)).
  Proof.
    intros oi s Ho Hos Hout Hin HX Hfl Hm (Hbl & Hbc & Hbx).
    have Hs : ∀ π k, mjoin (prfn_bmask a' s π !! k) = None ∨ prfn_bmask a' s π !! k = prfn_bmask a s π !! k.
    { intros π k. destruct (decide (o - oi ≤ k < o - oi + length fb)%nat); [left; by apply Hin|].
      right. by apply Hout. }
    split; [by eapply union_msep_shrink|].
    split_and!.
    - intros π. by rewrite length_inserts.
    - intros π. rewrite /union_fchunks -union_merge_at_fchunks'. fold (union_fchunks UL 𝔄l (bπ π)).
      rewrite Hbc.
      have [Hlr _] := fchunks_shape _ _ _ _ (eq_trans (Hbc π) (prfn_uchunks_map rc _ π)).
      rewrite !prfn_uchunks_map union_merge_at_map; [|by rewrite /chunks_map length_imap].
      rewrite union_merge_at_map // !chunks_map_compose.
      apply chunks_map_ext=> k ch c j b _ _ _. set p := (ch.1 + j)%nat.
      case_decide as Hp.
      + (* In the range of the new bytes: no mask. *)
        destruct (lookup_lt_is_Some_2 fb (p - o)) as [b0 Hb0]; [lia|]. rewrite Hb0 /=.
        rewrite popt_fold_uf_at_none; [done|]. intros j' a0 Ha0 Hj'.
        destruct (decide (j' = i)) as [->|Hne].
        * rewrite (pset_lookup (F:=λ 𝔅, option (prfn 𝔅))) in Ha0. injection Ha0 as <-.
          rewrite -/(union_offset UL 𝔄l i). apply Hin. rewrite /oi /union_offset in Ho |- *. lia.
        * rewrite (pset_lookup_ne (F:=λ 𝔅, option (prfn 𝔅))) in Ha0; [|done].
          apply (union_msep_shrink UL rs i a a' Hs Hm i j' a0 (λ E, Hne (eq_sym E))).
          { rewrite (pset_lookup (F:=λ 𝔅, option (prfn 𝔅))). by eexists. }
          { by rewrite (pset_lookup_ne (F:=λ 𝔅, option (prfn 𝔅))). }
          rewrite -/(union_offset UL 𝔄l j') in Hj' |- *. rewrite /oi /s in Ho Hos. lia.
      + (* Elsewhere: the masks are those of before. *)
        apply popt_fold_offset_ext_at. intros b'. rewrite /uf_at. case_decide as Hle; [|done].
        rewrite -/(union_offset UL 𝔄l i) in Hle |- *. rewrite Hout //. rewrite /oi. lia.
    - intros π k Hk. destruct (decide (o ≤ k < o + length fb)%nat) as [Hr|Hr].
      + have Hlt : k < union_size UL 𝔄l.
        { have := union_offset_bound UL 𝔄l i. rewrite /oi /s in Hos. lia. }
        rewrite list_lookup_inserts; [|done|by rewrite Hbl].
        rewrite list_lookup_inserts; [done|done|by rewrite Hfl].
      + destruct (decide (k < o)).
        * rewrite !list_lookup_inserts_lt //. by apply Hbx, HX.
        * rewrite !list_lookup_inserts_ge; [|lia|lia]. by apply Hbx, HX.
  Qed.

  (** The chunks of bytes that agree in the chunks. *)
  Lemma union_fchunks_ext UL 𝔄l (T T': list fbyte) :
    (∀ k, in_ranges (union_chs UL 𝔄l) k → T !! k = T' !! k) →
    union_fchunks UL 𝔄l T = union_fchunks UL 𝔄l T'.
  Proof.
    intros H. rewrite /union_fchunks /fchunks. apply list_fmap_ext=> j ch Hj.
    apply list_eq=> k. rewrite /list_slice.
    destruct (decide (k < ch.2)) as [Hk|Hk]; [|by rewrite !lookup_take_ge; [|lia|lia]].
    rewrite !lookup_take // !lookup_drop. apply H.
    apply Exists_exists. exists ch. split; [by eapply elem_of_list_lookup_2|]. rewrite /in_range. lia.
  Qed.

  (** The byte state of the view of a union, in a chunk at a byte where only the field [i] has a
      mask: the byte of the mask. *)
  Lemma union_vpin_at_mask UL {𝔄l} rc (rs: plist (λ 𝔅, option (prfn 𝔅)) 𝔄l) i
      (a: prfn (𝔄l !!ₗ i)) X fbs bπ π (k: nat) b :
    union_vpin_at UL rc (pset rs i (Some a)) X fbs bπ →
    (∀ (j: fin (length 𝔄l)) rj, j ≠ i → rs -!! j = Some rj → union_offset UL 𝔄l j ≤ k →
       mjoin (prfn_bmask rj (syn_bsize (𝔄l !!ₗ j)) π !! (k - union_offset UL 𝔄l j)) = None) →
    in_ranges (union_chs UL 𝔄l) k → k < union_size UL 𝔄l → union_offset UL 𝔄l i ≤ k →
    mjoin (prfn_bmask a (syn_bsize (𝔄l !!ₗ i)) π !! (k - union_offset UL 𝔄l i)) = Some b →
    bπ π !! k = Some b.
  Proof.
    intros (Hl & Hc & _) Hsib Hk Hks Hoi Hb.
    have Hc' := Hc π. rewrite prfn_uchunks_map /union_fchunks in Hc'.
    apply Exists_exists in Hk as (ch & Hch & Hin). apply elem_of_list_lookup in Hch as [kc Hkc].
    destruct (fchunks_shape _ _ _ _ Hc') as [Hlr Hsh].
    destruct (lookup_lt_is_Some_2 rc kc) as [c Hcc]; [rewrite Hlr; by eapply lookup_lt_Some|].
    have Hlc := Hsh kc ch c Hkc Hcc. rewrite /in_range in Hin.
    destruct (lookup_lt_is_Some_2 c (k - ch.1)) as [bc Hbc].
    { rewrite Hlc /list_slice length_take length_drop Hl. lia. }
    have := fchunks_lookup_map _ _ _ _ Hc' kc ch c (k - ch.1) bc Hkc Hcc Hbc.
    rewrite (_: (ch.1 + (k - ch.1))%nat = k); [|lia]. intros ->. f_equal.
    rewrite (popt_fold_offset_only _ _ _ i).
    - rewrite (pset_lookup (F:=λ 𝔅, option (prfn 𝔅))) popt_fold_offset_ponly /uf_at.
      rewrite -/(union_offset UL 𝔄l i) decide_True // Hb //.
    - intros j a0 acc Hne Ha0. rewrite (pset_lookup_ne (F:=λ 𝔅, option (prfn 𝔅))) in Ha0; [|done].
      rewrite /uf_at -/(union_offset UL 𝔄l j). case_decide as Hle; [|done].
      by rewrite (Hsib j a0 Hne Ha0 Hle).
  Qed.

  Lemma lty_view_segs_mono {𝔄} (lt: lty 𝔄) κ m segs segs' p r d g d' g' tid l :
    segs_change segs segs' → d ≤ d' → g ≤ g' →
    lty_view lt κ m segs p r d g tid l ⊢ lty_view lt κ m segs' p r d' g' tid l.
  Proof.
    intros. etrans; [by apply lty_view_segs_change|]. by apply lty_view_depth_mono.
  Qed.

  Lemma uvchild_view_segs_mono {𝔅} (olt: option (lty 𝔅)) κ m segs segs' p (or: option (prfn 𝔅))
      d g d' g' tid l :
    segs_change segs segs' → d ≤ d' → g ≤ g' →
    uvchild (match olt with Some lt => Some (lty_view lt κ m) | None => None end)
      segs p or d g tid l ⊢
    uvchild (match olt with Some lt => Some (lty_view lt κ m) | None => None end)
      segs' p or d' g' tid l.
  Proof. intros. destruct olt, or; cbn [uvchild]; [by apply lty_view_segs_mono|done..]. Qed.

  (** The unions of the path of [K] whose field on the path may embed cells have no union below
      them on the path in their region (the condition of the closing of a hole refined by its
      current value, [view_pctx_acc_gen]: the byte facts of such a field are kept with the
      bytes of the hole in memory). *)
  Fixpoint pctx_uiok {𝔅 𝔄} (K: pctx 𝔅 𝔄) : Prop :=
    match K with
    | PHole | PShr _ _ => True
    | @PUnionF _ _ _ 𝔄l _ _ _ i _ K =>
        (syn_nocell (𝔄l !!ₗ i) ∨ pctx_in_region K = false ∨ pctx_unode K = false) ∧ pctx_uiok K
    | GPField _ _ _ K _ | GPOwn _ _ K | PSum _ _ _ _ K | PUniq _ K | PResUniq _ K
    | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PAsSlice _ _ K | POpened _ _ _ K
    | PAsArray _ _ _ K | PSliceAt _ _ _ K => pctx_uiok K
    end.

  Lemma pctx_uiok_nounion {𝔅 𝔄} (K: pctx 𝔅 𝔄) : pctx_unode K = false → pctx_uiok K.
  Proof. induction K; simpl; try done; by intros ?%IHK. Qed.

  (** At each union step of the path of [K], the masks of the siblings of the field of the hole
      are [None] on the range of the field ([union_msep] in the views of the unions). *)
  (** The focused element of a focused slice node. *)
  Lemma sliceat_node_at {𝔅} px (c cx: prfn 𝔅 → nat → nat → thread_id → thin_ptr → iProp Σ)
      (fx f: nat → ~~𝔅 → prfn 𝔅) xs w d g tid l :
    sliceat_node px c cx (inr (imap (λ j y, if decide (j = px_len px 0) then fx j y else f j y) xs))
      d g tid l ⊢
    ⌜px_ok px ∧ px_len px 0 < length xs⌝ ∗
      cx (fx (px_len px 0) (nth (px_len px 0) xs w)) d g tid (l +ₗ (px_len px 0 * syn_bsize 𝔅)%nat).
  Proof.
    rewrite /sliceat_node /elems_node. iIntros "[[%Hok %Hk] V]". rewrite length_imap in Hk.
    iSplit; [done|].
    iDestruct (big_sepL_lookup _ _ (px_len px 0)
      ((λ j y, if decide (j = px_len px 0) then fx j y else f j y) (px_len px 0) (nth (px_len px 0) xs w))
      with "V") as "V"; [by rewrite list_lookup_imap (nth_lookup_lt _ _ w Hk)|].
    cbn beta. destruct (decide (px_len px 0 = px_len px 0)); [iExact "V"|done].
  Qed.

  (** A big separating conjunction whose element [k] is trivial, with another element at [k]. *)
  Lemma big_sepL_insert_triv {A} (Φ: nat → A → iProp Σ) (xs: list A) k v :
    (∀ x, Φ k x ⊣⊢ emp) → ([∗ list] j ↦ x ∈ <[k := v]> xs, Φ j x) ⊣⊢ [∗ list] j ↦ x ∈ xs, Φ j x.
  Proof.
    induction xs as [|x xs IH] in k, Φ |- *; intros HΦ; [done|].
    destruct k as [|k]; simpl; [by rewrite !HΦ|]. f_equiv. by apply (IH (λ j, Φ (S j)) k).
  Qed.

  (** The focused element of a focused slice node at an [imap] refinement, and the node with
      another focused element (any value [y'] at the index of the focus, a new child and
      refinement there, the other elements weakened by [c ⊢ c']). *)
  Lemma sliceat_node_acc {𝔅 A} px (c cx: prfn 𝔅 → nat → nat → thread_id → thin_ptr → iProp Σ)
      (f fx: nat → A → prfn 𝔅) (xs: list A) w d g tid l :
    sliceat_node px c cx (inr (imap (λ j y, if decide (j = px_len px 0) then fx j y else f j y) xs))
      d g tid l ⊢
    ⌜px_ok px ∧ px_len px 0 < length xs⌝ ∗
    cx (fx (px_len px 0) (nth (px_len px 0) xs w)) d g tid (l +ₗ (px_len px 0 * syn_bsize 𝔅)%nat) ∗
    (∀ (c' cx': prfn 𝔅 → nat → nat → thread_id → thin_ptr → iProp Σ) (fx': nat → A → prfn 𝔅)
        dn gn xs' y', ⌜∀ e tid' l', c e d g tid' l' ⊢ c' e dn gn tid' l'⌝ -∗
      ⌜xs' = <[px_len px 0 := y']> xs⌝ -∗
      cx' (fx' (px_len px 0) y') dn gn tid (l +ₗ (px_len px 0 * syn_bsize 𝔅)%nat) -∗
      sliceat_node px c' cx' (inr (imap (λ j y, if decide (j = px_len px 0) then fx' j y else f j y)
        xs')) dn gn tid l).
  Proof.
    rewrite /sliceat_node /elems_node. iIntros "[[%Hok %Hk] V]". rewrite length_imap in Hk.
    iDestruct (big_sepL_delete _ _ (px_len px 0) (fx (px_len px 0) (nth (px_len px 0) xs w))
      with "V") as "[Vk Vs]".
    { rewrite list_lookup_imap (nth_lookup_lt _ _ w Hk) /=. by case_decide. }
    cbn beta. destruct (decide (px_len px 0 = px_len px 0)) as [_|]; [|done].
    iSplit; [done|]. iFrame "Vk". iIntros (c' cx' fx' dn gn xs' y' Hc ->) "Vk".
    iSplit; [iPureIntro; by rewrite length_imap length_insert|].
    have Hl' : imap (λ j y, if decide (j = px_len px 0) then fx' j y else f j y)
      (<[px_len px 0 := y']> xs) !! px_len px 0 = Some (fx' (px_len px 0) y').
    { rewrite list_lookup_imap list_lookup_insert //=. by case_decide. }
    iEval (rewrite (big_sepL_delete _ _ _ _ Hl')).
    cbn beta. destruct (decide (px_len px 0 = px_len px 0)) as [_|]; [|done]. iFrame "Vk".
    rewrite !big_sepL_imap' big_sepL_insert_triv; last first.
    { intros ?. cbn beta. by destruct (decide (px_len px 0 = px_len px 0)). }
    iApply (big_sepL_mono with "Vs"). intros j y _. cbn beta.
    destruct (decide (j = px_len px 0)); [done|]. apply Hc.
  Qed.

  Lemma view_pctx_umsep_pure {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxSwf K} κ (lt: lty 𝔅) m segs p r
      x ζm q d g tid l :
    prfn_lshape lt r →
    lty_view (pctx_plug K lt) κ m segs (pctx_pat K p) (pctx_rfn K x ζm q r) d g tid l ⊢
    ⌜pctx_umsep K x ζm q⌝.
  Proof.
    rename select (PctxNoShr K) into HK. rewrite /PctxNoShr in HK.
    rename select (PctxSwf K) into HW. destruct HW as [Hsw Htm]. intros Hlsh.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la Lay u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l EL tyl i w K IH|
      𝔅 𝔄' κ' K IH|𝔅 𝔄' κ' K IH| |𝔅 𝔄s K IH r0 px|𝔅 𝔄s l0 K IH px|𝔅 𝔄s w K IH|
      𝔅 𝔄s n Hn ty K IH|𝔅 𝔄l UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s ltS0 pxS wS K IH] in HK, Hsw, Htm, κ, lt, m, segs, p, r, Hlsh, x, q, d, g, l |- *;
      simpl; simpl in HK, Hsw, Htm; try (match type of Htm with pctx_nend _ ∧ _ => destruct Htm as [Hnend Htm] end); try done; iIntros "V"; try by iDestruct "V" as "[]".
    - done.
    - destruct Htm as [Htp Htm].
      have Ho : ∀ pm, struct_goffsets Lay u (𝔄lb ++ 𝔄f :: 𝔄la) pm !! length 𝔄lb =
          Some (struct_goffset Lay u (𝔄lb ++ 𝔄f :: 𝔄la) pm (length 𝔄lb)).
      { intros. apply struct_goffset_lookup. rewrite length_app /=. lia. }
      rewrite /view_struct hmap_app fields_node_field; [|by rewrite length_hcmap|apply Ho].
      iDestruct "V" as "[(_ & V & _) _]". by iApply (IH with "V").
    - done.
    - rewrite /psum_proj_or. destruct (psum_proj i x) as [y|] eqn:Hy; last first.
      { by rewrite /prfn_dummy /view_sum. }
      rewrite /view_sum /prfn_sum psum_proj_pinj.
      iDestruct "V" as "(_ & V)". by iApply (IH with "V").
    - done.
    - destruct Hsw as (Hs & Hsh & Hsw). have Hw := Hsw.
      iDestruct (concat_node_pctx_l K r0 px _ _ _ x ζm q r d g tid l Hs Hw Hsh with "V")
        as "(_ & V & _)". by iApply (IH with "V").
    - destruct Hsw as (Hsh & Hs & Hsw). have Hw := Hsw.
      iDestruct (concat_node_pctx_r l0 K px _ _ _ x ζm q r d g tid l Hs Hw Hsh with "V")
        as "(_ & _ & V)". by iApply (IH with "V").
    - rewrite /array_node /elems_node. destruct x as [|x0 [|x1 xs]]; simpl;
        [by iDestruct "V" as "[% _]"| |by iDestruct "V" as "[% _]"].
      rewrite /pat_nth /= shift_thin_ptr_0_nat. iDestruct "V" as "[_ [V _]]". by iApply (IH with "V").
    - destruct Hsw as (Hs & Hsw). have Hw := Hsw.
      rewrite !parray_to_list_set; [|by rewrite (length_pctx_rfn K) // length_array_to_list..].
      rewrite -!(pctx_rfn_sstep K) //.
      iDestruct "V" as "[V _]". by iApply (IH with "V").
    - case_decide as Hpx; last first.
      { by rewrite /prfn_dummy /view_union. }
      destruct (uf_pat_lookup _ _ _ Hpx) as [y Hy].
      rewrite /union_get Hy.
      have Hpi : ∀ p0, pat_nth (PatStruct (<[fin_to_nat i:=pctx_pat K p0]> (usib_pats os))) i
          = pctx_pat K p0.
      { intros p0. rewrite /pat_nth /= list_lookup_insert //. rewrite /usib_pats length_hcmap.
        apply fin_to_nat_lt. }
      have Hin : i ∈ finite.fin_enum (length 𝔄l).
      { change (finite.fin_enum (length 𝔄l)) with (finite.enum (fin (length 𝔄l))).
        apply finite.elem_of_enum. }
      apply elem_of_list_lookup in Hin as [k Hk].
      rewrite /view_union. iDestruct "V" as (Hpc X fbs bπ (_ & _ & _ & _ & _ & Hms & _)) "(_ & _ & Vs)".
      iDestruct (big_sepL_delete with "Vs") as "[Vi _]"; [exact Hk|].
      iEval (rewrite hmap_hlookup hlookup_hlist_set (pset_lookup (F:=λ 𝔅, option (prfn 𝔅))) /= Hpi)
        in "Vi".
      iDestruct (IH with "Vi") as %H; [done..|]. iPureIntro. split; [|done].
      intros j rj Hne Hj π k' Hk'.
      apply (Hms i j rj (λ E, Hne (eq_sym E))); [|by rewrite (pset_lookup_ne (F:=λ 𝔅, option (prfn 𝔅)))|done].
      rewrite (pset_lookup (F:=λ 𝔅, option (prfn 𝔅))). by eexists.
    - rewrite /asarray_node. destruct (decide (length x = ka)) as [Hl'|Hl']; last first.
      { rewrite /arr_rfn decide_False //. iDestruct "V" as "[[_ %H] _]". iExFalso. iPureIntro. apply Hl'.
        rewrite -(length_fmap (λ y, inl (PlaceIn y) : prfn Aa) x) -H. apply length_arr_split. }
      iDestruct "V" as "[[%Hk0 _] V]".
      rewrite arr_rfn_len // arr_join_split; [|apply lty_rshape_array|by intros|by apply pctx_rfn_lshape]. by iApply (IH with "V").
    - iDestruct (sliceat_node_at _ _ _ _ _ _ wS with "V") as "[_ V]". rewrite /pat_nth /=.
      by iApply (IH with "V").
  Qed.

  Lemma view_pctx_umsep {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxSwf K} κ (lt: lty 𝔅) m segs p r
      x ζm q d g tid l :
    prfn_lshape lt r →
    lty_view (pctx_plug K lt) κ m segs (pctx_pat K p) (pctx_rfn K x ζm q r) d g tid l ⊢
    lty_view (pctx_plug K lt) κ m segs (pctx_pat K p) (pctx_rfn K x ζm q r) d g tid l ∗
    ⌜pctx_umsep K x ζm q⌝.
  Proof. intros. apply bi.persistent_entails_r; [apply _|]. by apply view_pctx_umsep_pure. Qed.

  (** The masks, the denotation and the metadata of a refinement of a place context depend
      only on those of the refinement of its hole. *)
  Lemma pctx_rfn_ext {𝔅 𝔄} (K: pctx 𝔅 𝔄) x ζm q (r r': prfn 𝔅) :
    pctx_swf K → prfn_pmeta r' = prfn_pmeta r →
    (∀ n π, prfn_bmask r' n π = prfn_bmask r n π) → (∀ π, prfn_den r' π = prfn_den r π) →
    (∀ n π, prfn_bmask (pctx_rfn K x ζm q r') n π = prfn_bmask (pctx_rfn K x ζm q r) n π) ∧
    (∀ π, prfn_den (pctx_rfn K x ζm q r') π = prfn_den (pctx_rfn K x ζm q r) π) ∧
    prfn_pmeta (pctx_rfn K x ζm q r') = prfn_pmeta (pctx_rfn K x ζm q r).
  Proof.
    intros Hsw Hpm Hm Hd.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l EL tyl i w K IH|𝔅 𝔄' κ' K IH|
      𝔅 𝔄' κ' K IH|𝔅 𝔄' κ' K IH|𝔅 𝔄s K IH r0 px|𝔅 𝔄s l0 K IH px|𝔅 𝔄s w K IH|𝔅 𝔄s na Hn ty K IH|
      𝔅 𝔄l UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s ltS0 pxS wS K IH] in r, r', Hpm, Hm, Hd, x, q, Hsw |- *;
      simpl in Hsw; cbn [pctx_rfn]; try done.
    - (* a field *)
      destruct (IH (phd (psepr x)) (fcode (length 𝔄lb) ++ q) r r' Hsw Hpm Hm Hd) as (IHa & IHb & IHc).
      have Hs : fslot u (pctx_rfn K (phd (psepr x)) ζm (fcode (length 𝔄lb) ++ q) r') =
        fslot u (pctx_rfn K (phd (psepr x)) ζm (fcode (length 𝔄lb) ++ q) r).
      { rewrite /fslot. destruct u; [|done]. rewrite /syn_vmty. f_equal. f_equal. exact IHc. }
      split_and!.
      + intros n π. cbn [prfn_bmask].
        (* The offsets of the nodes, at the metadata of the refinements: the same. *)
        match goal with |- fill_fields (zip (struct_goffsets _ _ _ (prfn_pmeta ?r1)) _) _ =
            fill_fields (zip (struct_goffsets _ _ _ (prfn_pmeta ?r2)) _) _ =>
          have -> : prfn_pmeta r1 = prfn_pmeta r2
            by rewrite !prfn_pmeta_gstruct !prfns_pmeta_app !prfns_pmeta_cons IHc end.
        rewrite !pmap_app /= !plist_to_list_app_cons.
        rewrite Hs IHa. done.
      + intros π. cbn [prfn_den]. by rewrite !pmap_app /= IHb.
      + rewrite !prfn_pmeta_gstruct !prfns_pmeta_app !prfns_pmeta_cons. by rewrite IHc.
    - (* a box *)
      destruct (IH x.2 (false :: q) r r' Hsw Hpm Hm Hd) as (IHa & IHb & _).
      split_and!; [done| |by rewrite !prfn_pmeta_sized]. intros π. cbn [prfn_den]. by rewrite /prfn_breg IHa IHb.
    - (* an enum *)
      destruct (psum_proj i x) as [y|]; [|done].
      destruct (IH y (false :: q) r r' Hsw Hpm Hm Hd) as (IHa & IHb & _).
      split_and!; intros; by rewrite ?prfn_bmask_sum ?prfn_den_sum ?IHa ?IHb ?prfn_pmeta_sized.
    - (* a unique borrow *)
      destruct (IH (uniq_bor_current x) (false :: q) r r' Hsw Hpm Hm Hd) as (IHa & IHb & _).
      split_and!; [done| |by rewrite !prfn_pmeta_sized].
      intros π. cbn [prfn_den]. f_equal; [apply IHb|apply uniq_prvar_app_irrel].
    - (* a resolved unique borrow *)
      destruct (IH (uniq_bor_current x) (false :: q) r r' Hsw Hpm Hm Hd) as (IHa & IHb & _).
      split_and!; [done| |by rewrite !prfn_pmeta_sized].
      intros π. cbn [prfn_den]. f_equal; [apply IHb|apply uniq_prvar_app_irrel].
    - (* the left part of a split slice *)
      destruct Hsw as (Hs & _ & Hsw).
      destruct (IH (take (px_len px (length x)) x) (fcode 0 ++ q) r r' Hsw Hpm Hm Hd) as (IHa & IHb & _).
      destruct (pctx_rfn_slen K (take (px_len px (length x)) x) ζm (fcode 0 ++ q) r Hs Hsw) as [E1 L1].
      destruct (pctx_rfn_slen K (take (px_len px (length x)) x) ζm (fcode 0 ++ q) r' Hs Hsw) as [E1' L1'].
      rewrite E1 E1' in IHa IHb.
      set es1 := prfn_list (pctx_rfn K (take (px_len px (length x)) x) _ _ r) in IHa IHb L1 |- *.
      set es1' := prfn_list (pctx_rfn K (take (px_len px (length x)) x) _ _ r') in IHa IHb L1' |- *.
      split_and!.
      + intros n π. rewrite !prfn_bmask_slice (smask_app_l es1 es1'); [|by rewrite L1 L1'].
        rewrite -!prfn_bmask_slice IHa prfn_bmask_slice -smask_app_l //.
      + intros π. cbn [prfn_den] in IHb |- *. by rewrite !fmap_app IHb.
      + rewrite !prfn_pmeta_slice !length_app L1 L1'. done.
    - (* the right part of a split slice *)
      destruct Hsw as (_ & Hs & Hsw).
      destruct (IH (drop (px_len px (length x)) x) (fcode 1 ++ q) r r' Hsw Hpm Hm Hd) as (IHa & IHb & _).
      destruct (pctx_rfn_slen K (drop (px_len px (length x)) x) ζm (fcode 1 ++ q) r Hs Hsw) as [E1 L1].
      destruct (pctx_rfn_slen K (drop (px_len px (length x)) x) ζm (fcode 1 ++ q) r' Hs Hsw) as [E1' L1'].
      rewrite E1 E1' in IHa IHb.
      set es2 := prfn_list (pctx_rfn K (drop (px_len px (length x)) x) _ _ r) in IHa IHb L1 |- *.
      set es2' := prfn_list (pctx_rfn K (drop (px_len px (length x)) x) _ _ r') in IHa IHb L1' |- *.
      split_and!.
      + intros n π. rewrite !prfn_bmask_slice (smask_app_r _ es2 es2'); [|by rewrite L1 L1'].
        rewrite -!prfn_bmask_slice IHa prfn_bmask_slice -smask_app_r //.
      + intros π. cbn [prfn_den] in IHb |- *. by rewrite !fmap_app IHb.
      + rewrite !prfn_pmeta_slice !length_app L1 L1'. done.
    - (* an element *)
      destruct x as [|x0 xs]; [done|].
      destruct (IH x0 (fcode 0 ++ q) r r' Hsw Hpm Hm Hd) as (IHa & IHb & _). split_and!.
      + intros n π. rewrite !prfn_bmask_slice.
        rewrite /smask !imap_cons /= /fill_fields /= -!/(fill_fields _ _). by rewrite IHa.
      + intros π. cbn [prfn_den fmap list_fmap]. by rewrite IHb.
      + by rewrite !prfn_pmeta_slice /= !length_fmap.
    - (* the slice place of an array *)
      destruct Hsw as [Hs Hsw].
      destruct (IH (array_to_list x) (fcode 0 ++ q) r r' Hsw Hpm Hm Hd) as (IHa & IHb & _).
      destruct (pctx_rfn_slen K (array_to_list x) ζm (fcode 0 ++ q) r Hs Hsw) as [E1 L1].
      destruct (pctx_rfn_slen K (array_to_list x) ζm (fcode 0 ++ q) r' Hs Hsw) as [E1' L1'].
      rewrite length_array_to_list in L1 L1'. rewrite E1 E1' in IHa IHb.
      split_and!.
      + intros n π. rewrite !prfn_bmask_array //. rewrite -!prfn_bmask_slice. apply IHa.
      + intros π. cbn [prfn_den] in IHb |- *. rewrite !pmap_parray_set //.
        rewrite IHb. done.
      + by rewrite !prfn_pmeta_sized.
    - (* a union field *)
      case_decide; [|done].
      destruct (IH (union_get i x w) (fcode i ++ q) r r' Hsw Hpm Hm Hd) as (IHa & IHb & _). split_and!.
      + intros n π. cbn [prfn_bmask snd]. apply popt_fold_offset_ext_l=> j.
        destruct (decide (j = i)) as [->|Hj].
        * rewrite !(pset_lookup (F:=λ 𝔅, option (prfn 𝔅))). intros o' acc. by rewrite IHa.
        * rewrite !(pset_lookup_ne (F:=λ 𝔅, option (prfn 𝔅))) //.
          destruct (uentries_rfn os ζm q x.2 -!! j); [|done]. done.
      + intros π. cbn [prfn_den]. f_equal; [by apply prfn_uchunks_ext_i|].
        apply plist_eq_lookup=> j. rewrite !plookup_pmap.
        destruct (decide (j = i)) as [->|Hj].
        * rewrite !(pset_lookup (F:=λ 𝔅, option (prfn 𝔅))). by rewrite IHb.
        * by rewrite !(pset_lookup_ne (F:=λ 𝔅, option (prfn 𝔅))).
      + by rewrite !prfn_pmeta_sized.
    - (* an opened node *)
      by apply IH.
    - (* a part seen as an array *)
      destruct (IH (parray_set ka wa x) (fcode 0 ++ q) r r' Hsw Hpm Hm Hd) as (IHa & IHb & _).
      rewrite /arr_rfn. case_decide; [|done]. split_and!.
      + intros n π. rewrite !prfn_bmask_slice.
        set R1 := pctx_rfn K (parray_set _ _ _) _ _ r'. set R0 := pctx_rfn K (parray_set _ _ _) _ _ r.
        rewrite (smask_ext (arr_split R1)) (smask_ext (arr_split R0)) !length_arr_split
          !smask_arr_split /R1 /R0 IHa //.
      + intros π. by rewrite !prfn_den_arr_split IHb.
      + by rewrite !prfn_pmeta_slice !length_arr_split.
    - (* the focused element of a slice *)
      split_and!.
      + intros n π. rewrite !prfn_bmask_slice /smask. f_equal. apply list_eq=> j.
        rewrite !list_lookup_imap. destruct ((x: list (~~𝔄s)) !! j) as [y|]; [|done].
        cbn [fmap option_fmap option_map]. case_decide; [|done].
        destruct (IH y (fcode j ++ q) r r' Hsw Hpm Hm Hd) as (IHa & _ & _). by rewrite IHa.
      + intros π. cbn [prfn_den]. rewrite !fmap_imap. apply imap_ext=> j y _. cbn beta. case_decide; [|done].
        destruct (IH y (fcode j ++ q) r r' Hsw Hpm Hm Hd) as (_ & IHb & _). apply IHb.
      + by rewrite !prfn_pmeta_slice !length_imap.
  Qed.

  (** ** Byte facts through a context *)

  Lemma fields_bfacts_app {𝔄lb 𝔄la} offsets (fb: hlist (λ 𝔅, prfn 𝔅 → list fbyte → iProp Σ) 𝔄lb)
      (fa: hlist (λ 𝔅, prfn 𝔅 → list fbyte → iProp Σ) 𝔄la) rsb rsa F :
    fields_bfacts offsets (fb h++ fa) (papp rsb rsa) F ⊣⊢
      fields_bfacts offsets fb rsb F ∗ fields_bfacts (drop (length 𝔄lb) offsets) fa rsa F.
  Proof.
    revert offsets rsb. induction fb as [|𝔅 𝔅l f fb IH]; intros offsets rsb; simpl.
    - by rewrite left_id.
    - destruct rsb as [r rsb]. simpl. rewrite IH -assoc.
      destruct offsets; [|done]. by rewrite /= !drop_nil.
  Qed.

  (** The byte facts of a box depend only on its location and the metadata of its pointee. *)
  Lemma lbfrepr_box {𝔅} l' bs bs' (r0 r0': prfn 𝔅) F :
    prfn_pmeta r0' = prfn_pmeta r0 →
    lbfrepr (𝔄:=boxₛ 𝔅) (inr (l', bs, r0)) F ⊢ lbfrepr (𝔄:=boxₛ 𝔅) (inr (l', bs', r0')) F.
  Proof.
    intros Hpm. rewrite /lbfrepr /= !syn_vmty_sized //. rewrite /prfn_pmeta in Hpm.
    by rewrite /syn_fval /= Hpm.
  Qed.

  (** The byte facts of the fields of a union. *)
  Definition ufentry (UL: union_layout) {𝔅l}
      (fs: hlist (λ 𝔅, option (prfn 𝔅 → list fbyte → iProp Σ)) 𝔅l)
      (rs: plist (λ 𝔅, option (prfn 𝔅)) 𝔅l) (F: list fbyte) (j: fin (length 𝔅l)) : iProp Σ :=
    match fs +!! j, rs -!! j with
    | Some f, Some rj => if syn_sized (𝔅l !!ₗ j)
        then f rj (list_slice (union_offset UL 𝔅l j) (syn_bsize (𝔅l !!ₗ j)) F) else True
    | _, _ => True
    end%I.

  (** The byte facts of the fields of a union of which the field [i] changes, with the bytes
      of the other valid fields of sized types. *)
  Lemma ufields_bfacts_change UL {𝔅l} fs fs' (rs rs': plist (λ 𝔅, option (prfn 𝔅)) 𝔅l)
      (i: fin (length 𝔅l)) F F' :
    (∀ j, j ≠ i → fs' +!! j = fs +!! j ∧ rs' -!! j = rs -!! j) →
    (∀ j, j ≠ i → syn_sized (𝔅l !!ₗ j) → is_Some (rs -!! j) →
      list_slice (union_offset UL 𝔅l j) (syn_bsize (𝔅l !!ₗ j)) F' =
      list_slice (union_offset UL 𝔅l j) (syn_bsize (𝔅l !!ₗ j)) F) →
    ufields_bfacts UL fs rs F -∗ (ufentry UL fs rs F i -∗ ufentry UL fs' rs' F' i) -∗
    ufields_bfacts UL fs' rs' F'.
  Proof.
    iIntros (Heq Hsl) "B Bi". rewrite /ufields_bfacts.
    have Hin := elem_of_fin_enum i. apply elem_of_list_lookup in Hin as [k Hk].
    have Hnd : NoDup (finite.fin_enum (length 𝔅l)).
    { change (finite.fin_enum (length 𝔅l)) with (finite.enum (fin (length 𝔅l))).
      apply finite.NoDup_enum. }
    iDestruct (big_sepL_delete with "B") as "[B0 B]"; [exact Hk|].
    iApply (big_sepL_delete _ _ k); [exact Hk|]. iSplitL "B0 Bi"; [by iApply "Bi"|].
    iApply (big_sepL_impl with "B"). iIntros "!>" (k' j Hk') "B". case_decide as Hkk; [done|].
    have Hne : j ≠ i.
    { intros ->. by apply Hkk, (NoDup_lookup _ _ _ _ Hnd Hk' Hk). }
    destruct (Heq j Hne) as [Hb Hr]. rewrite Hb Hr.
    destruct (fs +!! j) as [f|]; [|done]. destruct (rs -!! j) as [rj|] eqn:Ej; [|done].
    destruct (syn_sized (𝔅l !!ₗ j)) eqn:Es; [|done]. rewrite Hsl; [done|done|by rewrite Es|by eexists].
  Qed.

  Lemma uunmasked_ext_i UL {𝔄l} (rs: plist (λ 𝔅, option (prfn 𝔅)) 𝔄l) i (a a': prfn (𝔄l !!ₗ i)) π p :
    (union_offset UL 𝔄l i ≤ p → prfn_bmask a' (syn_bsize (𝔄l !!ₗ i)) π !! (p - union_offset UL 𝔄l i)%nat =
      prfn_bmask a (syn_bsize (𝔄l !!ₗ i)) π !! (p - union_offset UL 𝔄l i)%nat) →
    uunmasked UL (pset rs i (Some a')) π p → uunmasked UL (pset rs i (Some a)) π p.
  Proof.
    intros Hm Hu j rj Hj Hp. destruct (decide (j = i)) as [->|Hne].
    - rewrite (pset_lookup (F:=λ 𝔅, option (prfn 𝔅))) in Hj. injection Hj as <-.
      rewrite -Hm //. apply (Hu i a'); [|done]. by rewrite (pset_lookup (F:=λ 𝔅, option (prfn 𝔅))).
    - rewrite (pset_lookup_ne (F:=λ 𝔅, option (prfn 𝔅))) // in Hj. apply (Hu j rj); [|done].
      by rewrite (pset_lookup_ne (F:=λ 𝔅, option (prfn 𝔅))).
  Qed.

  (** The pure facts of a union whose field [i] changes at the same masks. *)
  Lemma ubpure_ext_i UL {𝔄l} rc (rs: plist (λ 𝔅, option (prfn 𝔅)) 𝔄l) i (a a': prfn (𝔄l !!ₗ i)) F :
    (∀ π, prfn_bmask a' (syn_bsize (𝔄l !!ₗ i)) π = prfn_bmask a (syn_bsize (𝔄l !!ₗ i)) π) →
    ubpure UL rc (pset rs i (Some a)) F → ubpure UL rc (pset rs i (Some a')) F.
  Proof.
    intros Hm (H1 & H2 & H3 & H4 & H5 & H6). split_and!; [done|done| | |by apply (union_msep_ext_i UL rs i a a')|].
    - intros k ch c j b ??? Hu. apply (H3 k ch c j b); [done..|]. intros π.
      apply (uunmasked_ext_i UL rs i a a'); [|done]. intros _. by rewrite Hm.
    - intros k fb ? Hf. apply (H4 k fb); [done|]. by rewrite (upat_p_pset_some _ _ _ a').
    - by rewrite (upat_p_pset_some _ _ _ a).
  Qed.

  Lemma concat_bfacts_pctx_l {𝔅 𝔄} (K: pctx 𝔅 (sliceₛ 𝔄)) (r0: lty (sliceₛ 𝔄)) px lt
      (C1 C2: prfn (sliceₛ 𝔄) → list fbyte → iProp Σ) x ζm q r F :
    pctx_sstep K → pctx_swf K → lty_pshape r0 → px_len px (length x) ≤ length x →
    concat_bfacts px (lty_rshape (pctx_plug K lt)) (lty_rshape r0) C1 C2
      (pctx_rfn (PConcatL K r0 px) x ζm q r) F ⊣⊢
    C1 (pctx_rfn K (take (px_len px (length x)) x) ζm (fcode 0 ++ q) r)
      (take (px_len px (length x) * syn_bsize 𝔄) F) ∗
    C2 (lty_rfn r0 (drop (px_len px (length x)) x) ζm (fcode 1 ++ q))
      (drop (px_len px (length x) * syn_bsize 𝔄) F).
  Proof.
    intros Hs Hw Hsh Hk. rewrite /concat_bfacts /= length_app (length_pctx_rfn K) //.
    rewrite length_lty_rfn_pshape // -length_app take_drop.
    rewrite take_app_length' ?drop_app_length';
      [|by rewrite (length_pctx_rfn K) // length_take_le..].
    rewrite slice_join_pctx_rfn // lty_rfn_pshape_join //.
  Qed.

  Lemma concat_bfacts_pctx_r {𝔅 𝔄} (l0: lty (sliceₛ 𝔄)) (K: pctx 𝔅 (sliceₛ 𝔄)) px lt
      (C1 C2: prfn (sliceₛ 𝔄) → list fbyte → iProp Σ) x ζm q r F :
    pctx_sstep K → pctx_swf K → lty_pshape l0 → px_len px (length x) ≤ length x →
    concat_bfacts px (lty_rshape l0) (lty_rshape (pctx_plug K lt)) C1 C2
      (pctx_rfn (PConcatR l0 K px) x ζm q r) F ⊣⊢
    C1 (lty_rfn l0 (take (px_len px (length x)) x) ζm (fcode 0 ++ q))
      (take (px_len px (length x) * syn_bsize 𝔄) F) ∗
    C2 (pctx_rfn K (drop (px_len px (length x)) x) ζm (fcode 1 ++ q) r)
      (drop (px_len px (length x) * syn_bsize 𝔄) F).
  Proof.
    intros Hs Hw Hsh Hk. rewrite /concat_bfacts /= length_app (length_pctx_rfn K) //.
    rewrite length_lty_rfn_pshape // -length_app take_drop.
    rewrite take_app_length' ?drop_app_length';
      [|by rewrite length_lty_rfn_pshape // length_take_le..].
    rewrite slice_join_pctx_rfn // lty_rfn_pshape_join //.
  Qed.

  (** The byte facts of a place [K[lt]] closed as [K[lt']] at the same bytes, at the same
      masks, denotation and metadata of the hole. *)
  Lemma lty_bfacts_plug_same {𝔅 𝔄} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅) x ζm q r r' F :
    pctx_swf K → pctx_in K x → prfn_pmeta r' = prfn_pmeta r →
    (∀ n π, prfn_bmask r' n π = prfn_bmask r n π) → (∀ π, prfn_den r' π = prfn_den r π) →
    (∀ F, lty_bfacts lt r F ⊢ lty_bfacts lt' r' F) →
    lty_bfacts (pctx_plug K lt) (pctx_rfn K x ζm q r) F ⊢
    lty_bfacts (pctx_plug K lt') (pctx_rfn K x ζm q r') F.
  Proof.
    intros Hsw Hin Hpm Hm Hd H.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l EL tyl i w K IH|𝔅 𝔄' κ' K IH|
      𝔅 𝔄' κ' K IH|𝔅 𝔄' κ' K IH|𝔅 𝔄s K IH r0 px|𝔅 𝔄s l0 K IH px|𝔅 𝔄s w K IH|𝔅 𝔄s n Hn ty K IH|
      𝔅 𝔄l UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s ltS0 pxS wS K IH]
      in lt, lt', r, r', Hpm, Hm, Hd, H, x, q, F, Hsw, Hin |- *;
      simpl in Hsw, Hin; cbn [pctx_plug pctx_rfn lty_bfacts]; try (by iIntros); [apply H|..].
    - (* a field *)
      destruct u; [by iIntros|]. rewrite /struct_bfacts. destruct (forallb _ _); [|by iIntros].
      rewrite !hmap_app /= !fields_bfacts_app /=. iIntros "($ & $ & B & $)". by iApply IH.
    - (* a box *)
      apply lbfrepr_box. by destruct (pctx_rfn_ext K x.2 ζm (false :: q) r r' Hsw Hpm Hm Hd) as (_ & _ & ->).
    - (* the left part of a split slice *)
      destruct Hsw as (Hs & Hsh & Hsw). destruct Hin as (_ & Hk & _ & _ & Hin).
      destruct (syn_sized 𝔄s); [|by iIntros]. rewrite !concat_bfacts_pctx_l //.
      iIntros "[B $]". by iApply IH.
    - (* the right part of a split slice *)
      destruct Hsw as (Hsh & Hs & Hsw). destruct Hin as (_ & Hk & _ & _ & Hin).
      destruct (syn_sized 𝔄s); [|by iIntros]. rewrite !concat_bfacts_pctx_r //.
      iIntros "[$ B]". by iApply IH.
    - (* an element *)
      destruct (syn_sized 𝔄s); [|by iIntros]. destruct x as [|x0 [|x1 xs]]; [done| |by destruct Hin].
      destruct Hin as [_ Hin]. cbn. iIntros "[_ [B _]]". iSplit; [done|]. iSplitL; [|done].
      by iApply IH.
    - (* the slice place of an array *)
      destruct Hsw as [Hs Hsw]. destruct Hin as [_ Hin].
      destruct (pctx_rfn_slen K (array_to_list x) ζm (fcode 0 ++ q) r Hs Hsw) as [E1 L1].
      destruct (pctx_rfn_slen K (array_to_list x) ζm (fcode 0 ++ q) r' Hs Hsw) as [E1' L1'].
      rewrite length_array_to_list in L1 L1'.
      rewrite !parray_to_list_set // -E1 -E1'. by iApply IH.
    - (* a field of a union *)
      case_decide as Hpx; [|by iIntros]. cbn [fst snd].
      set rs0 := uentries_rfn os ζm q x.2.
      set a := pctx_rfn K (union_get i x w) ζm (fcode i ++ q) r.
      set a' := pctx_rfn K (union_get i x w) ζm (fcode i ++ q) r'.
      have Hma : ∀ π, prfn_bmask a' (syn_bsize (𝔄l !!ₗ i)) π = prfn_bmask a (syn_bsize (𝔄l !!ₗ i)) π.
      { intros π. by destruct (pctx_rfn_ext K (union_get i x w) ζm (fcode i ++ q) r r' Hsw Hpm Hm Hd)
          as [-> _]. }
      iIntros "[%Hp B]". iSplit; [iPureIntro; by apply (ubpure_ext_i UL x.1 rs0 i a a')|].
      iApply (ufields_bfacts_change _ _ _ _ _ i with "B").
      + intros j Hne. by rewrite !hmap_hlookup !hlookup_hlist_set_ne //
          !(pset_lookup_ne (F:=λ 𝔅, option (prfn 𝔅))).
      + done.
      + rewrite /ufentry !hmap_hlookup !hlookup_hlist_set /= !(pset_lookup (F:=λ 𝔅, option (prfn 𝔅))).
        destruct (syn_sized _); [|by iIntros]. iIntros "B". iApply (IH with "B"); [done| |done..].
        destruct Hin as [_ Hin]. destruct (x.2 -!! i) as [y|] eqn:Hy; [|done].
        by rewrite (union_get_Some _ _ y w Hy).
  Qed.

  Lemma fields_bfacts_ext {𝔅l} offsets (fs: hlist (λ 𝔅, prfn 𝔅 → list fbyte → iProp Σ) 𝔅l) rs F F' :
    length 𝔅l ≤ length offsets →
    (∀ k (o: nat) 𝔅, offsets !! k = Some o → 𝔅l !! k = Some 𝔅 →
      list_slice o (syn_bsize 𝔅) F' = list_slice o (syn_bsize 𝔅) F) →
    fields_bfacts offsets fs rs F ⊢ fields_bfacts offsets fs rs F'.
  Proof.
    revert offsets rs. induction fs as [|𝔅 𝔅l f fs IH]; intros offsets rs Hl H; [done|].
    destruct offsets as [|o offsets]; [simpl in Hl; lia|]. simpl in Hl. simpl. rewrite (H 0%nat o 𝔅) //.
    iIntros "[$ B]". iApply (IH with "B"); [lia|]. intros k. apply (H (S k)).
  Qed.

  (** Two ranges that have no common position are apart. *)
  Lemma ranges_apart (a n b m: nat) :
    (∀ k, a ≤ k < a + n → ¬ (b ≤ k < b + m)) → a + n ≤ b ∨ b + m ≤ a ∨ n = 0 ∨ m = 0.
  Proof.
    intros H. destruct (decide (n = 0)); [naive_solver|]. destruct (decide (m = 0)); [naive_solver|].
    destruct (decide (a + n ≤ b)); [by left|]. destruct (decide (b + m ≤ a)); [by right; left|].
    exfalso. apply (H (max a b)); lia.
  Qed.

  (** The bytes [fb] written at the offset [o] (in the range of the field [i], whose mask
      is [None] there and unchanged elsewhere) into the bytes of a union, in its pure facts. *)
  Lemma ubpure_bset UL {𝔄l} rc (rs: plist (λ 𝔅, option (prfn 𝔅)) 𝔄l) i (a a': prfn (𝔄l !!ₗ i)) F o fb :
    let oi := union_offset UL 𝔄l i in let s := syn_bsize (𝔄l !!ₗ i) in
    oi ≤ o → o + length fb ≤ oi + s → length F = union_size UL 𝔄l →
    (∀ π k, ¬ (o - oi ≤ k < o - oi + length fb)%nat →
       prfn_bmask a' s π !! k = prfn_bmask a s π !! k) →
    (∀ π k, (o - oi ≤ k < o - oi + length fb)%nat → mjoin (prfn_bmask a' s π !! k) = None) →
    ubpure UL rc (pset rs i (Some a)) F →
    ubpure UL (union_merge_at (union_chs UL 𝔄l) rc o fb) (pset rs i (Some a')) (list_inserts o fb F).
  Proof.
    intros oi s Ho Hos HlF Hout Hin (H1 & H2 & H3 & H4 & H5 & H6).
    have Hbi := union_offset_bound UL 𝔄l i.
    have Hs : ∀ π k, mjoin (prfn_bmask a' s π !! k) = None ∨ prfn_bmask a' s π !! k = prfn_bmask a s π !! k.
    { intros π k. destruct (decide (o - oi ≤ k < o - oi + length fb)%nat); [left; by apply Hin|].
      right. by apply Hout. }
    split_and!.
    - by rewrite /union_merge_at length_zip_with H1 Nat.min_id.
    - intros k ch c' Hch Hc'. rewrite /union_merge_at lookup_zip_with Hch /= in Hc'.
      destruct (rc !! k) as [c|] eqn:Hc; [|done]. injection Hc' as <-.
      rewrite length_imap (H2 k ch c Hch Hc) /list_slice !length_take !length_drop length_inserts //.
    - intros k ch c' j b' Hch Hc' Hb' Hu. rewrite /union_merge_at lookup_zip_with Hch /= in Hc'.
      destruct (rc !! k) as [c|] eqn:Hc; [|done]. injection Hc' as <-.
      rewrite list_lookup_imap in Hb'. destruct (c !! j) as [b|] eqn:Hb; [|done]. simpl in Hb'.
      case_decide as Hr.
      + destruct (lookup_lt_is_Some_2 fb (ch.1 + j - o)) as [b0 Hb0]; [lia|].
        rewrite Hb0 /= in Hb'. injection Hb' as <-.
        rewrite list_lookup_inserts; [|lia|rewrite HlF; rewrite /oi /s in Hos; lia].
        done.
      + injection Hb' as <-. rewrite list_lookup_inserts_out; [|lia].
        apply (H3 k ch c j b); [done..|]. intros π. specialize (Hu π).
        apply (uunmasked_ext_i UL rs i a a'); [|done]. intros Hle.
        apply Hout. rewrite /oi in Hr Hle |- *. lia.
    - intros k fb' Hk Hf. rewrite (upat_p_pset_some _ _ _ a) in Hf.
      have Hni : ¬ (o ≤ k < o + length fb)%nat.
      { intros Hk'. apply (Hf i); [|rewrite /oi /s in Ho Hos; lia].
        apply upat_p_lookup_true. rewrite (pset_lookup (F:=λ 𝔅, option (prfn 𝔅))). by eexists. }
      rewrite list_lookup_inserts_out in Hk; [|lia]. apply (H4 k fb'); [done|].
      done.
    - by apply (union_msep_shrink UL rs i a a').
    - by rewrite (upat_p_pset_some _ _ _ a).
  Qed.

  Lemma take_list_inserts {A} n i (k l: list A) :
    i + length k ≤ n → take n (list_inserts i k l) = list_inserts i k (take n l).
  Proof.
    intros Hn. apply list_eq=> j. destruct (decide (j < n)) as [Hj|Hj]; last first.
    { rewrite !lookup_take_ge //; [|lia]. rewrite list_lookup_inserts_ge; [|lia].
      by rewrite lookup_take_ge; [|lia]. }
    rewrite lookup_take //. destruct (decide (j < i)).
    - by rewrite !list_lookup_inserts_lt // lookup_take.
    - destruct (decide (i + length k ≤ j)).
      + by rewrite !list_lookup_inserts_ge // lookup_take.
      + destruct (decide (j < length l)).
        * rewrite !list_lookup_inserts //; rewrite ?length_take; lia.
        * rewrite !lookup_ge_None_2 //; rewrite ?length_inserts ?length_take; lia.
  Qed.

  Lemma drop_list_inserts_le {A} n i (k l: list A) :
    i + length k ≤ n → drop n (list_inserts i k l) = drop n l.
  Proof.
    intros Hn. apply list_eq=> j. rewrite !lookup_drop list_lookup_inserts_ge //. lia.
  Qed.

  Lemma drop_list_inserts_ge {A} n i (k l: list A) :
    n ≤ i → drop n (list_inserts i k l) = list_inserts (i - n) k (drop n l).
  Proof.
    intros Hn. apply list_eq=> j. rewrite lookup_drop. destruct (decide (n + j < i)).
    - rewrite !list_lookup_inserts_lt ?lookup_drop //. lia.
    - destruct (decide (i + length k ≤ n + j)).
      + rewrite !list_lookup_inserts_ge ?lookup_drop //. lia.
      + destruct (decide (n + j < length l)).
        * rewrite !list_lookup_inserts //; [|lia|rewrite length_drop; lia|lia].
          f_equal. lia.
        * rewrite !lookup_ge_None_2 //; rewrite ?length_inserts ?length_drop; lia.
  Qed.

  Lemma take_list_inserts_ge {A} n i (k l: list A) :
    n ≤ i → take n (list_inserts i k l) = take n l.
  Proof.
    intros Hn. apply list_eq=> j. destruct (decide (j < n)).
    - rewrite !lookup_take // list_lookup_inserts_lt //. lia.
    - rewrite !lookup_take_ge //; lia.
  Qed.

  (** The byte facts of a place [K[lt]] closed as [K[lt']] with the new bytes [fb] of the
      hole, written into its bytes [F] (the hole is in the region of the place, its old mask
      has [Some] at every byte and its new one is [None]). *)
  Lemma lty_bfacts_plug_bset {𝔅 𝔄} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅) x ζm q r r' F fb l :
    pctx_in_region K → pctx_in K x → pctx_swf K → pctx_tpmok K → pctx_umsep K x ζm q →
    ptr_valid_range l (syn_vbsize x) → prfn_pmeta r = syn_pmeta (pctx_get K x) →
    prfn_pmeta r' = prfn_pmeta r → length fb = syn_vbsize (pctx_get K x) →
    length F = syn_vbsize x → (∀ n π, prfn_bmask r' n π = replicate n None) →
    (∀ n π, Forall is_Some (prfn_bmask r n π)) →
    lty_bfacts (pctx_plug K lt) (pctx_rfn K x ζm q r) F -∗ lty_bfacts lt' r' fb -∗
    lty_bfacts (pctx_plug K lt') (pctx_rfn K (pctx_bset K x 0 fb) ζm q r')
      (list_inserts (pctx_hole_offset K x) fb F).
  Proof.
    intros Hreg Hin Hsw Htm Hum Hl Hpm0 Hpm Hfb HF Hmk Hms.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l EL tyl i w K IH|𝔅 𝔄' κ' K IH|
      𝔅 𝔄' κ' K IH|𝔅 𝔄' κ' K IH|𝔅 𝔄s K IH r0 px|𝔅 𝔄s l0 K IH px|𝔅 𝔄s w K IH|𝔅 𝔄s n Hn ty K IH|
      𝔅 𝔄l UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s ltS0 pxS wS K IH]
      in lt, lt', r, r', Hpm, Hmk, Hms, x, q, l, F, Hreg, Hin, Hsw, Htm, Hum, Hl, Hpm0, Hfb, HF |- *;
      simpl in Hreg, Hin, Hsw, Htm, Hum, Hpm0, Hfb; try done;
      cbn [pctx_plug pctx_rfn pctx_bset pctx_hole_offset lty_bfacts]; try (by iIntros).
    - (* the hole *)
      simpl in Hfb. rewrite list_inserts_full; [|by rewrite Hfb HF]. by iIntros "_ $".
    - (* a field *)
      destruct u; [by iIntros|]. rewrite /struct_bfacts. destruct (forallb syn_sized _) eqn:Hsz; [|by iIntros].
      destruct Htm as [_ Htm].
      set 𝔄s := 𝔄lb ++ 𝔄f :: 𝔄la. set y := phd (psepr x) in Hin Hum Hpm0 Hfb |- *. set n0 := length 𝔄lb.
      have Hs𝔄 : 𝔄s !! n0 = Some 𝔄f by rewrite /𝔄s lookup_app_r // Nat.sub_diag.
      have Hszf : syn_sized 𝔄f.
      { move: Hsz. rewrite forallb_forall=> Hsz. rewrite (Hsz 𝔄f) //. apply elem_of_list_In. by eapply elem_of_list_lookup_2. }
      have Hlo := length_struct_offsets L 𝔄s.
      have [o Ho] : is_Some (struct_offsets L 𝔄s !! n0).
      { apply lookup_lt_is_Some_2. rewrite Hlo. by eapply lookup_lt_Some. }
      have Hff : struct_fields L 𝔄s !! n0 = Some (o, syn_mty 𝔄f).
      { by rewrite /struct_fields lookup_zip_with Ho list_lookup_fmap Hs𝔄. }
      have Hbf := Forall_lookup_1 _ _ _ _ (struct_fields_bounds L 𝔄s) Hff. simpl in Hbf.
      have Hgo : struct_goffset L false 𝔄s PMThin n0 = o by rewrite /struct_goffset /struct_offset Ho.
      have Hvx : syn_vbsize x = struct_size L 𝔄s by rewrite syn_vbsize_struct.
      have Hvy : syn_vbsize y = syn_bsize 𝔄f by rewrite syn_vbsize_sized.
      have Hly : ptr_valid_range (l +ₗ o) (syn_vbsize y).
      { rewrite Hvy. apply (ptr_valid_range_shift _ _ _ _ Hl). rewrite Hvx. exact Hbf. }
      destruct (pctx_hfits_valid K y ζm (fcode n0 ++ q) (l +ₗ o) Hreg Hin Hsw Htm Hly) as (_ & Hbd & _).
      rewrite Hvy in Hbd. set ho := pctx_hole_offset K y in Hbd |- *.
      rewrite Hgo !hmap_app /= !fields_bfacts_app /= !papp_sepl !papp_sepr.
      have Hhd : default 0%nat (head (drop n0 (struct_goffsets L false 𝔄s PMThin))) = o.
      { rewrite /struct_goffsets head_lookup lookup_drop Nat.add_0_r Ho. done. }
      rewrite Hhd. rewrite (list_slice_inserts_in o (syn_bsize 𝔄f) ho); [|rewrite HF Hvx; exact Hbf|rewrite Hfb; lia].
      have Hout : ∀ k o' 𝔅1, k ≠ n0 → struct_offsets L 𝔄s !! k = Some o' → 𝔄s !! k = Some 𝔅1 →
          list_slice o' (syn_bsize 𝔅1) (list_inserts (o + ho) fb F) = list_slice o' (syn_bsize 𝔅1) F.
      { intros k o' 𝔅1 Hk Ho' H𝔅1. apply list_slice_inserts_out.
        have Hfk : struct_fields L 𝔄s !! k = Some (o', syn_mty 𝔅1).
        { by rewrite /struct_fields lookup_zip_with Ho' list_lookup_fmap H𝔅1. }
        destruct (struct_fields_disjoint L 𝔄s k n0 o' (syn_mty 𝔅1) o (syn_mty 𝔄f) Hk Hfk Hff) as [?|?];
          rewrite /syn_bsize in Hbd |- *; rewrite ?Hfb; first [left; lia|right; lia]. }
      iIntros "[%Hpad (Bb & B & Ba)] Bf". iSplit.
      { iPureIntro. intros k fb' Hk Hn. apply (Hpad k fb'); [|done].
        rewrite list_lookup_inserts_out in Hk; [done|]. intros Hr. apply Hn.
        exists (o, syn_mty 𝔄f). split; [by eapply elem_of_list_lookup_2|]. simpl. rewrite /syn_bsize in Hbd. 
        rewrite Hfb in Hr. lia. }
      have Htl : ∀ (l': list nat) n', tail (drop n' l') = drop (S n') l'.
      { intros l' n'. rewrite (_: tail (drop n' l') = drop 1 (drop n' l')); [|by destruct (drop n' l')].
        rewrite drop_drop. f_equal. lia. }
      iSplitL "Bb"; [|iSplitR "Ba"].
      + iApply (fields_bfacts_ext with "Bb").
        { rewrite /struct_goffsets Hlo /𝔄s length_app /=. lia. }
        intros k o' 𝔅1 Ho' H𝔅1. have Hk := lookup_lt_Some _ _ _ H𝔅1.
        apply (Hout k); [rewrite /n0; lia|done|].
        by rewrite /𝔄s lookup_app_l.
      + iApply (IH with "B Bf"); try done.
        all: try (by rewrite Hvy).
        all: rewrite /list_slice length_take length_drop HF Hvx Hvy /syn_bsize; simpl in Hbf; lia.
      + iApply (fields_bfacts_ext with "Ba").
        { rewrite Htl /struct_goffsets length_drop Hlo /𝔄s length_app /=. rewrite /n0. lia. }
        intros k o' 𝔅1 Ho' H𝔅1. rewrite Htl /struct_goffsets lookup_drop in Ho'.
        apply (Hout (S n0 + k)); [lia|done|]. rewrite /𝔄s lookup_app_r; [|rewrite /n0; lia].
        rewrite (_: S n0 + k - length 𝔄lb = S k) //. rewrite /n0. lia.
    - (* the left part of a split slice *)
      destruct Hsw as (Hs & Hsh & Hsw). destruct Hin as (Hok & Hk & _ & _ & Hin).
      destruct (syn_sized 𝔄s) eqn:Hsz; [|by iIntros]. have Hsz' : syn_sized 𝔄s by rewrite Hsz.
      set k := px_len px (length x) in Hk Hin Hum Hpm0 Hfb |- *.
      have Hk' : (k ≤ @length (~~ 𝔄s) x)%nat := Hk.
      have Hvtable : ptr_valid_range l (syn_vbsize (𝔄:=sliceₛ 𝔄s) (take k x)).
      { apply (ptr_valid_range_le _ _ _ Hl). rewrite /= length_take. apply Nat.mul_le_mono_r. lia. }
      destruct (pctx_hfits_valid K (take k x) ζm (fcode 0 ++ q) l Hreg Hin Hsw Htm Hvtable) as (_ & Hbd & _).
      rewrite /= length_take Nat.min_l in Hbd; [|done].
      have Hl' : length (pctx_bset K (take k x) 0 fb ++ drop k x) = length x.
      { rewrite length_app pctx_bset_length length_take length_drop. lia. }
      rewrite concat_bfacts_pctx_l // concat_bfacts_pctx_l //; [|by rewrite Hl'].
      rewrite Hl' -/k take_app_length' ?drop_app_length'; [|by rewrite pctx_bset_length length_take; lia..].
      rewrite take_list_inserts ?drop_list_inserts_le; [|rewrite Hfb; lia..].
      iIntros "[B $] Bf". iApply (IH with "B Bf"); try done.
      rewrite length_take HF /= length_take. nia.
    - (* the right part of a split slice *)
      destruct Hsw as (Hsh & Hs & Hsw). destruct Hin as (Hok & Hk & _ & _ & Hin).
      destruct (syn_sized 𝔄s) eqn:Hsz; [|by iIntros]. have Hsz' : syn_sized 𝔄s by rewrite Hsz.
      set k := px_len px (length x) in Hk Hin Hum Hpm0 Hfb |- *.
      have Hk' : (k ≤ @length (~~ 𝔄s) x)%nat := Hk.
      have Hvtable : ptr_valid_range (l +ₗ (k * syn_bsize 𝔄s)%nat) (syn_vbsize (𝔄:=sliceₛ 𝔄s) (drop k x)).
      { apply (ptr_valid_range_shift _ _ _ _ Hl). rewrite /= length_drop -Nat.mul_add_distr_r.
        apply Nat.mul_le_mono_r. lia. }
      destruct (pctx_hfits_valid K (drop k x) ζm (fcode 1 ++ q) _ Hreg Hin Hsw Htm Hvtable) as (_ & Hbd & _).
      rewrite /= length_drop in Hbd.
      have Hl' : length (take k x ++ pctx_bset K (drop k x) 0 fb) = length x.
      { rewrite length_app pctx_bset_length length_take length_drop. lia. }
      rewrite concat_bfacts_pctx_r // concat_bfacts_pctx_r //; [|by rewrite Hl'].
      rewrite Hl' -/k take_app_length' ?drop_app_length'; [|by rewrite length_take; lia..].
      rewrite take_list_inserts_ge ?drop_list_inserts_ge; [|lia..].
      rewrite (_: k * syn_bsize 𝔄s + pctx_hole_offset K (drop k x) - k * syn_bsize 𝔄s =
        pctx_hole_offset K (drop k x)); [|lia].
      iIntros "[$ B] Bf". iApply (IH with "B Bf"); try done.
      rewrite length_drop HF /= length_drop. nia.
    - (* an element *)
      destruct (syn_sized 𝔄s) eqn:Hsz; [|by iIntros]. have Hsz' : syn_sized 𝔄s by rewrite Hsz.
      destruct x as [|x0 [|x1 xs]]; [by destruct Hin as [? _]| |by destruct Hin as [? _]].
      destruct Hin as [_ Hin]. cbn [hd] in Hum, Hpm0, Hfb, Hin |- *.
      have Hv0 : ptr_valid_range l (syn_vbsize x0).
      { rewrite syn_vbsize_sized //. apply (ptr_valid_range_le _ _ _ Hl). simpl. lia. }
      destruct (pctx_hfits_valid K x0 ζm (fcode 0 ++ q) l Hreg Hin Hsw Htm Hv0) as (_ & Hbd & _).
      rewrite (syn_vbsize_sized x0) // in Hbd.
      have HF' : length F = syn_bsize 𝔄s by rewrite HF /=; lia.
      cbn. rewrite (list_slice_inserts_in 0 (syn_bsize 𝔄s)); [|lia|rewrite Hfb; lia].
      iIntros "[_ [B _]] Bf". iSplit; [done|]. iSplitL; [|done].
      iApply (IH with "B Bf"); try done.
      all: try by rewrite syn_vbsize_sized.
      all: rewrite /list_slice length_take length_drop HF' syn_vbsize_sized //; lia.
    - (* the slice place of an array *)
      destruct Hsw as [Hs Hsw]. destruct Hin as [_ Hin].
      set L' := pctx_bset K (array_to_list x) 0 fb.
      have HL' : length L' = n by rewrite pctx_bset_length length_array_to_list.
      have Hx' : array_to_list (parray_set n x L') = L'.
      { by rewrite array_to_list_parray parray_to_list_set. }
      destruct (pctx_rfn_slen K (array_to_list x) ζm (fcode 0 ++ q) r Hs Hsw) as [E1 L1].
      destruct (pctx_rfn_slen K L' ζm (fcode 0 ++ q) r' Hs Hsw) as [E1' L1'].
      rewrite length_array_to_list in L1. rewrite HL' in L1'.
      rewrite Hx' !parray_to_list_set // -E1 -E1'. iIntros "B Bf".
      iApply (IH with "B Bf"); try done.
      all: rewrite ?HF /= ?length_array_to_list; try done.
      all: try (by rewrite syn_bsize_array).
      move: Hl. by rewrite syn_vbsize_sized ?syn_bsize_array.
    - (* a field of a union *)
      destruct Htm as [Hnend Htm]. destruct Hum as [Hums Hum].
      destruct Hin as [Hpx Hin]. destruct (x.2 -!! i) as [y|] eqn:Hy; [|done].
      have Hug : union_get i x w = y by apply union_get_Some.
      rewrite Hug in Hpm0 Hfb Hum Hin.
      have Hreg' : pctx_in_region K = true by destruct (pctx_in_region K). rewrite decide_True // Hreg' Hug.
      have Hupx : upat_p (pset x.2 i (Some (pctx_bset K y 0 fb))) = uf_pat os i.
      { rewrite -Hpx. apply upat_p_ext=> j. destruct (decide (j = i)) as [->|Hj].
        - rewrite (pset_lookup (F:=λ 𝔄, option (~~𝔄))) Hy. split; by eexists.
        - by rewrite (pset_lookup_ne (F:=λ 𝔄, option (~~𝔄))). }
      cbn [fst snd]. rewrite decide_True // uentries_rfn_pset.
      rewrite (union_get_Some i (_, pset x.2 i (Some (pctx_bset K y 0 fb))) (pctx_bset K y 0 fb));
        [|by rewrite /= (pset_lookup (F:=λ 𝔄, option (~~𝔄)))].
      set rs0 := uentries_rfn os ζm q x.2.
      set a := pctx_rfn K y ζm (fcode i ++ q) r.
      set a' := pctx_rfn K (pctx_bset K y 0 fb) ζm (fcode i ++ q) r'.
      set oi := union_offset UL 𝔄l i. set s := syn_bsize (𝔄l !!ₗ i).
      have Hvx : syn_vbsize x = union_size UL 𝔄l by rewrite syn_vbsize_union syn_bsize_union.
      have Hbi := union_offset_bound UL 𝔄l i.
      iIntros "[%Hp Fs] Bf".
      destruct (syn_sized (𝔄l !!ₗ i)) eqn:Hsi; last first.
      { exfalso. have Hs : syn_sized (𝔄l !!ₗ i); [|by rewrite Hsi in Hs].
        eapply (ptr_valid_range_sized (l +ₗ oi)), ptr_valid_range_shift; [exact Hl|].
        rewrite Hvx. apply union_offset_bound. }
      have Hvy : syn_vbsize y = s by rewrite syn_vbsize_sized ?Hsi.
      have Hly : ptr_valid_range (l +ₗ oi) (syn_vbsize y).
      { rewrite Hvy. apply (ptr_valid_range_shift _ _ _ _ Hl). rewrite Hvx. exact Hbi. }
      destruct (pctx_hfits_valid K y ζm (fcode i ++ q) (l +ₗ oi) Hreg Hin Hsw Htm Hly) as (Hfit & Hbd & Hsl).
      rewrite -Hpm0 in Hfit Hsl. rewrite Hvy in Hbd.
      set n := syn_vbsize (pctx_get K y) in Hfb Hbd Hsl.
      set ho := pctx_hole_offset K y in Hbd |- *.
      have Hmask : ∀ π, prfn_bmask a' s π = list_inserts ho (replicate n None) (prfn_bmask a s π).
      { intros π. rewrite /a' (proj1 (pctx_rfn_bset K y 0 fb ζm _ r' Hsw)) -Hvy.
        rewrite (prfn_bmask_plug K y ζm (fcode i ++ q) r r') //.
        by rewrite Hsl Hmk. }
      have Hmold : ∀ π k, ho ≤ k < ho + n → is_Some (mjoin (prfn_bmask a s π !! k)).
      { intros π k Hk. rewrite /a -Hvy (prfn_bmask_plug K y ζm (fcode i ++ q) r r) //.
        rewrite Hsl list_lookup_inserts; [|rewrite length_prfn_bmask; lia|
          rewrite length_prfn_bmask Hvy; lia].
        have := Hms n π. rewrite Forall_lookup=> Hf.
        destruct (lookup_lt_is_Some_2 (prfn_bmask r n π) (k - ho)) as [ob Hob];
          [rewrite length_prfn_bmask; lia|].
        rewrite Hob /=. destruct (Hf _ _ Hob) as [b ->]. by eexists. }
      rewrite Nat.add_0_r. iSplit.
      { iPureIntro. apply (ubpure_bset UL x.1 rs0 i a a' F (oi + ho) fb); [lia|rewrite Hfb; lia|by rewrite HF Hvx| | |done].
        - intros π k Hk. rewrite Hmask. destruct (decide (k < ho)).
          + by rewrite list_lookup_inserts_lt.
          + rewrite list_lookup_inserts_ge // length_replicate. lia.
        - intros π k Hk. rewrite Hmask list_lookup_inserts; [|rewrite length_replicate; lia|
            rewrite length_prfn_bmask; lia].
          rewrite lookup_replicate_2 //. lia. }
      iApply (ufields_bfacts_change _ _ _ _ _ i with "Fs").
      + intros j Hne. by rewrite !hmap_hlookup !hlookup_hlist_set_ne //
          !(pset_lookup_ne (F:=λ 𝔅, option (prfn 𝔅))).
      + intros j Hne Hsj [rj Hrj].
        destruct Hp as (_ & _ & _ & _ & Hmsep & _).
        have Hsa : is_Some (pset rs0 i (Some a) -!! j) by exists rj.
        have Hia : pset rs0 i (Some a) -!! i = Some a by rewrite (pset_lookup (F:=λ 𝔅, option (prfn 𝔅))).
        have Hap : ∀ k, oi + ho ≤ k < oi + ho + length fb →
            ¬ (union_offset UL 𝔄l j ≤ k < union_offset UL 𝔄l j + syn_bsize (𝔄l !!ₗ j)).
        { intros k Hk Hkj. destruct (Hmold inhabitant (k - oi)) as [b Hb]; [rewrite Hfb in Hk; lia|].
          rewrite (Hmsep j i a Hne Hsa Hia inhabitant (k - oi)) in Hb; [done|]. rewrite /oi in Hk |- *. lia. }
        destruct (ranges_apart _ _ _ _ Hap) as [H1|[H1|[Hz|Hz]]].
        * apply list_slice_inserts_out. left. rewrite /oi /ho in H1 |- *. lia.
        * apply list_slice_inserts_out. right. rewrite /oi /ho in H1 |- *. lia.
        * by destruct fb.
        * by rewrite Hz /list_slice !take_0.
      + rewrite /ufentry !hmap_hlookup !hlookup_hlist_set /= !(pset_lookup (F:=λ 𝔅, option (prfn 𝔅))) Hsi.
        iIntros "B". rewrite (list_slice_inserts_in oi s ho); [|rewrite HF Hvx; exact Hbi|rewrite Hfb; lia].
        iApply (IH with "B Bf"); try done.
        all: try (by rewrite Hvy).
        all: rewrite /list_slice length_take length_drop HF Hvx Hvy /s /oi; lia.
  Qed.

  (** The byte facts of a place [K[lt]] closed as [K[lt']] with new bytes below a pointer. *)
  Lemma lty_bfacts_plug_noreg {𝔅 𝔄} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅) x ζm q r r' F fb :
    pctx_in_region K = false → pctx_in K x → pctx_swf K → pctx_tpmok K →
    prfn_pmeta r' = prfn_pmeta r →
    lty_bfacts (pctx_plug K lt) (pctx_rfn K x ζm q r) F ⊢
    lty_bfacts (pctx_plug K lt') (pctx_rfn K (pctx_bset K x 0 fb) ζm q r') F.
  Proof.
    intros Hreg Hin Hsw Htm Hpm.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l EL tyl i w K IH|𝔅 𝔄' κ' K IH|
      𝔅 𝔄' κ' K IH|𝔅 𝔄' κ' K IH|𝔅 𝔄s K IH r0 px|𝔅 𝔄s l0 K IH px|𝔅 𝔄s w K IH|𝔅 𝔄s n Hn ty K IH|
      𝔅 𝔄l UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s ltS0 pxS wS K IH]
      in lt, lt', r, r', Hpm, x, q, F, Hreg, Hin, Hsw, Htm |- *;
      simpl in Hreg, Hin, Hsw, Htm; try done;
      cbn [pctx_plug pctx_rfn pctx_bset lty_bfacts]; try (by iIntros).
    - (* a field *)
      destruct u; [by iIntros|]. rewrite /struct_bfacts. destruct (forallb _ _); [|by iIntros].
      rewrite !hmap_app /= !fields_bfacts_app /= !papp_sepl !papp_sepr.
      iIntros "($ & $ & B & $)". destruct Htm as [_ Htm]. by iApply IH.
    - (* a box *)
      apply lbfrepr_box. rewrite (proj2 (pctx_rfn_bset K x.2 0 fb ζm _ r' Hsw)).
      apply pctx_rfn_pmeta_change; [done|done|done].
    - (* the left part of a split slice *)
      destruct Hsw as (Hs & Hsh & Hsw). destruct Hin as (Hok & Hk & _ & _ & Hin).
      destruct (syn_sized 𝔄s); [|by iIntros].
      set k := px_len px (length x).
      have Hl' : length (pctx_bset K (take k x) 0 fb ++ drop k x) = length x.
      { rewrite length_app pctx_bset_length length_take length_drop. lia. }
      rewrite concat_bfacts_pctx_l // concat_bfacts_pctx_l //; [|by rewrite Hl'].
      rewrite Hl' -/k take_app_length' ?drop_app_length'; [|by rewrite pctx_bset_length length_take; lia..].
      iIntros "[B $]". by iApply IH.
    - (* the right part of a split slice *)
      destruct Hsw as (Hsh & Hs & Hsw). destruct Hin as (Hok & Hk & _ & _ & Hin).
      destruct (syn_sized 𝔄s); [|by iIntros].
      set k := px_len px (length x).
      have Hl' : length (take k x ++ pctx_bset K (drop k x) 0 fb) = length x.
      { rewrite length_app pctx_bset_length length_take length_drop. lia. }
      rewrite concat_bfacts_pctx_r // concat_bfacts_pctx_r //; [|by rewrite Hl'].
      rewrite Hl' -/k take_app_length' ?drop_app_length'; [|by rewrite length_take; lia..].
      iIntros "[$ B]". by iApply IH.
    - (* an element *)
      destruct (syn_sized 𝔄s); [|by iIntros]. destruct x as [|x0 [|x1 xs]]; [done| |by destruct Hin].
      destruct Hin as [_ Hin]. cbn. iIntros "[_ [B _]]". iSplit; [done|]. iSplitL; [|done].
      by iApply IH.
    - (* the slice place of an array *)
      destruct Hsw as [Hs Hsw]. destruct Hin as [_ Hin].
      set L' := pctx_bset K (array_to_list x) 0 fb.
      have HL' : length L' = n by rewrite pctx_bset_length length_array_to_list.
      have Hx' : array_to_list (parray_set n x L') = L'.
      { by rewrite array_to_list_parray parray_to_list_set. }
      destruct (pctx_rfn_slen K (array_to_list x) ζm (fcode 0 ++ q) r Hs Hsw) as [E1 L1].
      destruct (pctx_rfn_slen K L' ζm (fcode 0 ++ q) r' Hs Hsw) as [E1' L1'].
      rewrite length_array_to_list in L1. rewrite HL' in L1'.
      rewrite Hx' !parray_to_list_set // -E1 -E1'. by iApply IH.
    - (* a field of a union *)
      destruct Htm as [_ Htm]. destruct Hin as [Hpx Hin]. destruct (x.2 -!! i) as [y|] eqn:Hy; [|done].
      have Hug : union_get i x w = y by apply union_get_Some.
      rewrite decide_True // Hreg Hug.
      have Hupx : upat_p (pset x.2 i (Some (pctx_bset K y 0 fb))) = uf_pat os i.
      { rewrite -Hpx. apply upat_p_ext=> j. destruct (decide (j = i)) as [->|Hj].
        - rewrite (pset_lookup (F:=λ 𝔄, option (~~𝔄))) Hy. split; by eexists.
        - by rewrite (pset_lookup_ne (F:=λ 𝔄, option (~~𝔄))). }
      cbn [fst snd]. rewrite decide_True // uentries_rfn_pset.
      rewrite (union_get_Some i (_, pset x.2 i (Some (pctx_bset K y 0 fb))) (pctx_bset K y 0 fb));
        [|by rewrite /= (pset_lookup (F:=λ 𝔄, option (~~𝔄)))].
      set rs0 := uentries_rfn os ζm q x.2.
      set a := pctx_rfn K y ζm (fcode i ++ q) r.
      set a' := pctx_rfn K (pctx_bset K y 0 fb) ζm (fcode i ++ q) r'.
      have Hma : ∀ π, prfn_bmask a' (syn_bsize (𝔄l !!ₗ i)) π = prfn_bmask a (syn_bsize (𝔄l !!ₗ i)) π.
      { intros π. rewrite /a' (proj1 (pctx_rfn_bset K y 0 fb ζm _ r' Hsw)).
        by apply prfn_bmask_noreg. }
      iIntros "[%Hp B]". iSplit; [iPureIntro; by apply (ubpure_ext_i UL x.1 rs0 i a a')|].
      iApply (ufields_bfacts_change _ _ _ _ _ i with "B").
      + intros j Hne. by rewrite !hmap_hlookup !hlookup_hlist_set_ne //
          !(pset_lookup_ne (F:=λ 𝔅, option (prfn 𝔅))).
      + done.
      + rewrite /ufentry !hmap_hlookup !hlookup_hlist_set /= !(pset_lookup (F:=λ 𝔅, option (prfn 𝔅))).
        destruct (syn_sized _); [|by iIntros]. by iApply IH.
  Qed.

  (** The byte facts of a place [K[lt]] closed as [K[lt']] with the bytes [fb] of the hole
      written into its bytes [F], without a change of the value (the hole is in the region of
      the place and no union is on the path). *)
  Lemma lty_bfacts_plug_iset {𝔅 𝔄} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅) x ζm q r r' F fb l :
    pctx_in_region K → pctx_unode K = false → pctx_in K x → pctx_swf K → pctx_tpmok K →
    ptr_valid_range l (syn_vbsize x) → prfn_pmeta r = syn_pmeta (pctx_get K x) →
    prfn_pmeta r' = prfn_pmeta r → length fb = syn_vbsize (pctx_get K x) →
    length F = syn_vbsize x →
    lty_bfacts (pctx_plug K lt) (pctx_rfn K x ζm q r) F -∗ lty_bfacts lt' r' fb -∗
    lty_bfacts (pctx_plug K lt') (pctx_rfn K x ζm q r')
      (list_inserts (pctx_hole_offset K x) fb F).
  Proof.
    intros Hreg Hun Hin Hsw Htm Hl Hpm0 Hpm Hfb HF.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l EL tyl i w K IH|𝔅 𝔄' κ' K IH|
      𝔅 𝔄' κ' K IH|𝔅 𝔄' κ' K IH|𝔅 𝔄s K IH r0 px|𝔅 𝔄s l0 K IH px|𝔅 𝔄s w K IH|𝔅 𝔄s n Hn ty K IH|
      𝔅 𝔄l UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s ltS0 pxS wS K IH]
      in lt, lt', r, r', Hpm, x, q, l, F, Hreg, Hun, Hin, Hsw, Htm, Hl, Hpm0, Hfb, HF |- *;
      simpl in Hreg, Hun, Hin, Hsw, Htm, Hpm0, Hfb; try done;
      cbn [pctx_plug pctx_rfn pctx_hole_offset lty_bfacts]; try (by iIntros).
    - (* the hole *)
      simpl in Hfb. rewrite list_inserts_full; [|by rewrite Hfb HF]. by iIntros "_ $".
    - (* a field *)
      destruct u; [by iIntros|]. rewrite /struct_bfacts. destruct (forallb syn_sized _) eqn:Hsz; [|by iIntros].
      destruct Htm as [_ Htm].
      set 𝔄s := 𝔄lb ++ 𝔄f :: 𝔄la. set y := phd (psepr x) in Hin Hpm0 Hfb |- *. set n0 := length 𝔄lb.
      have Hs𝔄 : 𝔄s !! n0 = Some 𝔄f by rewrite /𝔄s lookup_app_r // Nat.sub_diag.
      have Hszf : syn_sized 𝔄f.
      { move: Hsz. rewrite forallb_forall=> Hsz. rewrite (Hsz 𝔄f) //. apply elem_of_list_In. by eapply elem_of_list_lookup_2. }
      have Hlo := length_struct_offsets L 𝔄s.
      have [o Ho] : is_Some (struct_offsets L 𝔄s !! n0).
      { apply lookup_lt_is_Some_2. rewrite Hlo. by eapply lookup_lt_Some. }
      have Hff : struct_fields L 𝔄s !! n0 = Some (o, syn_mty 𝔄f).
      { by rewrite /struct_fields lookup_zip_with Ho list_lookup_fmap Hs𝔄. }
      have Hbf := Forall_lookup_1 _ _ _ _ (struct_fields_bounds L 𝔄s) Hff. simpl in Hbf.
      have Hgo : struct_goffset L false 𝔄s PMThin n0 = o by rewrite /struct_goffset /struct_offset Ho.
      have Hvx : syn_vbsize x = struct_size L 𝔄s by rewrite syn_vbsize_struct.
      have Hvy : syn_vbsize y = syn_bsize 𝔄f by rewrite syn_vbsize_sized.
      have Hly : ptr_valid_range (l +ₗ o) (syn_vbsize y).
      { rewrite Hvy. apply (ptr_valid_range_shift _ _ _ _ Hl). rewrite Hvx. exact Hbf. }
      destruct (pctx_hfits_valid K y ζm (fcode n0 ++ q) (l +ₗ o) Hreg Hin Hsw Htm Hly) as (_ & Hbd & _).
      rewrite Hvy in Hbd. set ho := pctx_hole_offset K y in Hbd |- *.
      rewrite Hgo !hmap_app /= !fields_bfacts_app /= ?papp_sepl ?papp_sepr.
      have Hhd : default 0%nat (head (drop n0 (struct_goffsets L false 𝔄s PMThin))) = o.
      { rewrite /struct_goffsets head_lookup lookup_drop Nat.add_0_r Ho. done. }
      rewrite Hhd. rewrite (list_slice_inserts_in o (syn_bsize 𝔄f) ho); [|rewrite HF Hvx; exact Hbf|rewrite Hfb; lia].
      have Hout : ∀ k o' 𝔅1, k ≠ n0 → struct_offsets L 𝔄s !! k = Some o' → 𝔄s !! k = Some 𝔅1 →
          list_slice o' (syn_bsize 𝔅1) (list_inserts (o + ho) fb F) = list_slice o' (syn_bsize 𝔅1) F.
      { intros k o' 𝔅1 Hk Ho' H𝔅1. apply list_slice_inserts_out.
        have Hfk : struct_fields L 𝔄s !! k = Some (o', syn_mty 𝔅1).
        { by rewrite /struct_fields lookup_zip_with Ho' list_lookup_fmap H𝔅1. }
        destruct (struct_fields_disjoint L 𝔄s k n0 o' (syn_mty 𝔅1) o (syn_mty 𝔄f) Hk Hfk Hff) as [?|?];
          rewrite /syn_bsize in Hbd |- *; rewrite ?Hfb; first [left; lia|right; lia]. }
      iIntros "[%Hpad (Bb & B & Ba)] Bf". iSplit.
      { iPureIntro. intros k fb' Hk Hn. apply (Hpad k fb'); [|done].
        rewrite list_lookup_inserts_out in Hk; [done|]. intros Hr. apply Hn.
        exists (o, syn_mty 𝔄f). split; [by eapply elem_of_list_lookup_2|]. simpl. rewrite /syn_bsize in Hbd.
        rewrite Hfb in Hr. lia. }
      have Htl : ∀ (l': list nat) n', tail (drop n' l') = drop (S n') l'.
      { intros l' n'. rewrite (_: tail (drop n' l') = drop 1 (drop n' l')); [|by destruct (drop n' l')].
        rewrite drop_drop. f_equal. lia. }
      iSplitL "Bb"; [|iSplitR "Ba"].
      + iApply (fields_bfacts_ext with "Bb").
        { rewrite /struct_goffsets Hlo /𝔄s length_app /=. lia. }
        intros k o' 𝔅1 Ho' H𝔅1. have Hk := lookup_lt_Some _ _ _ H𝔅1.
        apply (Hout k); [rewrite /n0; lia|done|].
        by rewrite /𝔄s lookup_app_l.
      + iApply (IH with "B Bf"); try done.
        all: try (by rewrite Hvy).
        all: rewrite /list_slice length_take length_drop HF Hvx Hvy /syn_bsize; simpl in Hbf; lia.
      + iApply (fields_bfacts_ext with "Ba").
        { rewrite Htl /struct_goffsets length_drop Hlo /𝔄s length_app /=. rewrite /n0. lia. }
        intros k o' 𝔅1 Ho' H𝔅1. rewrite Htl /struct_goffsets lookup_drop in Ho'.
        apply (Hout (S n0 + k)); [lia|done|]. rewrite /𝔄s lookup_app_r; [|rewrite /n0; lia].
        rewrite (_: S n0 + k - length 𝔄lb = S k) //. rewrite /n0. lia.
    - (* the left part of a split slice *)
      destruct Hsw as (Hs & Hsh & Hsw). destruct Hin as (Hok & Hk & _ & _ & Hin).
      destruct (syn_sized 𝔄s) eqn:Hsz; [|by iIntros]. have Hsz' : syn_sized 𝔄s by rewrite Hsz.
      set k := px_len px (length x) in Hk Hin Hpm0 Hfb |- *.
      have Hk' : (k ≤ @length (~~ 𝔄s) x)%nat := Hk.
      have Hvtable : ptr_valid_range l (syn_vbsize (𝔄:=sliceₛ 𝔄s) (take k x)).
      { apply (ptr_valid_range_le _ _ _ Hl). rewrite /= length_take. apply Nat.mul_le_mono_r. lia. }
      destruct (pctx_hfits_valid K (take k x) ζm (fcode 0 ++ q) l Hreg Hin Hsw Htm Hvtable) as (_ & Hbd & _).
      rewrite /= length_take Nat.min_l in Hbd; [|done].
      rewrite concat_bfacts_pctx_l // concat_bfacts_pctx_l //.
      rewrite take_list_inserts ?drop_list_inserts_le; [|rewrite Hfb; lia..].
      iIntros "[B $] Bf". iApply (IH with "B Bf"); try done.
      rewrite length_take HF /= length_take. nia.
    - (* the right part of a split slice *)
      destruct Hsw as (Hsh & Hs & Hsw). destruct Hin as (Hok & Hk & _ & _ & Hin).
      destruct (syn_sized 𝔄s) eqn:Hsz; [|by iIntros]. have Hsz' : syn_sized 𝔄s by rewrite Hsz.
      set k := px_len px (length x) in Hk Hin Hpm0 Hfb |- *.
      have Hk' : (k ≤ @length (~~ 𝔄s) x)%nat := Hk.
      have Hvtable : ptr_valid_range (l +ₗ (k * syn_bsize 𝔄s)%nat) (syn_vbsize (𝔄:=sliceₛ 𝔄s) (drop k x)).
      { apply (ptr_valid_range_shift _ _ _ _ Hl). rewrite /= length_drop -Nat.mul_add_distr_r.
        apply Nat.mul_le_mono_r. lia. }
      destruct (pctx_hfits_valid K (drop k x) ζm (fcode 1 ++ q) _ Hreg Hin Hsw Htm Hvtable) as (_ & Hbd & _).
      rewrite /= length_drop in Hbd.
      rewrite concat_bfacts_pctx_r // concat_bfacts_pctx_r //.
      rewrite take_list_inserts_ge ?drop_list_inserts_ge; [|lia..].
      rewrite (_: k * syn_bsize 𝔄s + pctx_hole_offset K (drop k x) - k * syn_bsize 𝔄s =
        pctx_hole_offset K (drop k x)); [|lia].
      iIntros "[$ B] Bf". iApply (IH with "B Bf"); try done.
      rewrite length_drop HF /= length_drop. nia.
    - (* an element *)
      destruct (syn_sized 𝔄s) eqn:Hsz; [|by iIntros]. have Hsz' : syn_sized 𝔄s by rewrite Hsz.
      destruct x as [|x0 [|x1 xs]]; [by destruct Hin as [? _]| |by destruct Hin as [? _]].
      destruct Hin as [_ Hin]. cbn [hd] in Hpm0, Hfb, Hin |- *.
      have Hv0 : ptr_valid_range l (syn_vbsize x0).
      { rewrite syn_vbsize_sized //. apply (ptr_valid_range_le _ _ _ Hl). simpl. lia. }
      destruct (pctx_hfits_valid K x0 ζm (fcode 0 ++ q) l Hreg Hin Hsw Htm Hv0) as (_ & Hbd & _).
      rewrite (syn_vbsize_sized x0) // in Hbd.
      have HF' : length F = syn_bsize 𝔄s by rewrite HF /=; lia.
      cbn. rewrite (list_slice_inserts_in 0 (syn_bsize 𝔄s)); [|lia|rewrite Hfb; lia].
      iIntros "[_ [B _]] Bf". iSplit; [done|]. iSplitL; [|done].
      iApply (IH with "B Bf"); try done.
      all: try by rewrite syn_vbsize_sized.
      all: rewrite /list_slice length_take length_drop HF' syn_vbsize_sized //; lia.
    - (* the slice place of an array *)
      destruct Hsw as [Hs Hsw]. destruct Hin as [_ Hin].
      destruct (pctx_rfn_slen K (array_to_list x) ζm (fcode 0 ++ q) r Hs Hsw) as [E1 L1].
      destruct (pctx_rfn_slen K (array_to_list x) ζm (fcode 0 ++ q) r' Hs Hsw) as [E1' L1'].
      rewrite length_array_to_list in L1 L1'.
      rewrite !parray_to_list_set // -E1 -E1'. iIntros "B Bf".
      iApply (IH with "B Bf"); try done.
      all: rewrite ?HF /= ?length_array_to_list; try done.
      all: try (by rewrite syn_bsize_array).
      move: Hl. by rewrite syn_vbsize_sized ?syn_bsize_array.
  Qed.

  (** The byte facts of a place [K[lt]] closed as [K[lt']] below a pointer, without a change of
      the value. *)
  Lemma lty_bfacts_plug_noreg_same {𝔅 𝔄} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅) x ζm q r r' F :
    pctx_in_region K = false → pctx_in K x → pctx_swf K → pctx_tpmok K →
    prfn_pmeta r' = prfn_pmeta r →
    lty_bfacts (pctx_plug K lt) (pctx_rfn K x ζm q r) F ⊢
    lty_bfacts (pctx_plug K lt') (pctx_rfn K x ζm q r') F.
  Proof.
    intros Hreg Hin Hsw Htm Hpm.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l EL tyl i w K IH|𝔅 𝔄' κ' K IH|
      𝔅 𝔄' κ' K IH|𝔅 𝔄' κ' K IH|𝔅 𝔄s K IH r0 px|𝔅 𝔄s l0 K IH px|𝔅 𝔄s w K IH|𝔅 𝔄s n Hn ty K IH|
      𝔅 𝔄l UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s ltS0 pxS wS K IH]
      in lt, lt', r, r', Hpm, x, q, F, Hreg, Hin, Hsw, Htm |- *;
      simpl in Hreg, Hin, Hsw, Htm; try done;
      cbn [pctx_plug pctx_rfn lty_bfacts]; try (by iIntros).
    - (* a field *)
      destruct u; [by iIntros|]. rewrite /struct_bfacts. destruct (forallb _ _); [|by iIntros].
      rewrite !hmap_app /= !fields_bfacts_app /= ?papp_sepl ?papp_sepr.
      iIntros "($ & $ & B & $)". destruct Htm as [_ Htm]. by iApply IH.
    - (* a box *)
      apply lbfrepr_box. apply pctx_rfn_pmeta_change; [done|done|done].
    - (* the left part of a split slice *)
      destruct Hsw as (Hs & Hsh & Hsw). destruct Hin as (Hok & Hk & _ & _ & Hin).
      destruct (syn_sized 𝔄s); [|by iIntros].
      rewrite concat_bfacts_pctx_l // concat_bfacts_pctx_l //.
      iIntros "[B $]". by iApply IH.
    - (* the right part of a split slice *)
      destruct Hsw as (Hsh & Hs & Hsw). destruct Hin as (Hok & Hk & _ & _ & Hin).
      destruct (syn_sized 𝔄s); [|by iIntros].
      rewrite concat_bfacts_pctx_r // concat_bfacts_pctx_r //.
      iIntros "[$ B]". by iApply IH.
    - (* an element *)
      destruct (syn_sized 𝔄s); [|by iIntros]. destruct x as [|x0 [|x1 xs]]; [done| |by destruct Hin].
      destruct Hin as [_ Hin]. cbn. iIntros "[_ [B _]]". iSplit; [done|]. iSplitL; [|done].
      by iApply IH.
    - (* the slice place of an array *)
      destruct Hsw as [Hs Hsw]. destruct Hin as [_ Hin].
      destruct (pctx_rfn_slen K (array_to_list x) ζm (fcode 0 ++ q) r Hs Hsw) as [E1 L1].
      destruct (pctx_rfn_slen K (array_to_list x) ζm (fcode 0 ++ q) r' Hs Hsw) as [E1' L1'].
      rewrite length_array_to_list in L1 L1'.
      rewrite !parray_to_list_set // -E1 -E1'. by iApply IH.
    - (* a field of a union *)
      destruct Htm as [_ Htm]. destruct Hin as [Hpx Hin]. destruct (x.2 -!! i) as [y|] eqn:Hy; [|done].
      have Hug : union_get i x w = y by apply union_get_Some.
      rewrite !decide_True // Hug.
      set rs0 := uentries_rfn os ζm q x.2.
      set a := pctx_rfn K y ζm (fcode i ++ q) r.
      set a' := pctx_rfn K y ζm (fcode i ++ q) r'.
      have Hma : ∀ π, prfn_bmask a' (syn_bsize (𝔄l !!ₗ i)) π = prfn_bmask a (syn_bsize (𝔄l !!ₗ i)) π.
      { intros π. by apply prfn_bmask_noreg. }
      iIntros "[%Hp B]". iSplit; [iPureIntro; by apply (ubpure_ext_i UL x.1 rs0 i a a')|].
      iApply (ufields_bfacts_change _ _ _ _ _ i with "B").
      + intros j Hne. by rewrite !hmap_hlookup !hlookup_hlist_set_ne //
          !(pset_lookup_ne (F:=λ 𝔅, option (prfn 𝔅))).
      + done.
      + rewrite /ufentry !hmap_hlookup !hlookup_hlist_set /= !(pset_lookup (F:=λ 𝔅, option (prfn 𝔅))).
        destruct (syn_sized _); [|by iIntros]. by iApply IH.
  Qed.

  (** The view of a place [K[lt]] (with [K] below no shared reference) gives the view of
      its hole at the lifetime [pctx_slft K κ], below the segments [segsh] of the unions above
      it in its region (which contain those of [K[lt]] if the hole is in the region of [K]), the
      guards of the pointer cells on the path (there is no opened node on the path,
      [pctx_no_opened]), and three closers for a new hole of the same folded type and size.
      - The first, below an unfolded union ([pctx_unode K]), closes the hole at the same bytes
        of the unions ([hole_vsame]: the view of the union ties its bytes to its chunks and to
        the masks of its fields, and to its exclusive bytes if its bytes are known).
      - The second closes a fully masked hole whose bytes are not constant ([hole_nconst]) with
        its new bytes [fb] (guarded at the lifetime of the view of the hole, [hole_bok], with
        the byte facts of the new hole, [lty_bfacts]), which are written into the unions and
        boxes of the region of the hole ([pctx_bset]); the place is then viewed below other
        segments [segs'] that keep the constant bytes of [segs] ([segs_change]).
      - The third closes a hole without a mask whose bytes in memory [fb] are those of the
        segments [segsh] ([hole_iok], [segs_agree]), without a write: the bytes [fb] become
        bytes of the unions of the region outside their exclusive bytes ([pctx_uiok]: the byte
        facts of a field of a union that may embed cells are kept only if no union is below it
        in its region). *)
  Lemma view_pctx_acc_gen {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxSwf K} κ (lt: lty 𝔅) m segs p r x ζm q
      d g tid l (R: iProp Σ) :
    prfn_lshape lt r → prfn_pmeta r = syn_pmeta (pctx_get K x) →
    (R &&{↑NllftG}&&> @[pctx_lft' K κ]) -∗
    lty_view (pctx_plug K lt) κ m segs (pctx_pat K p) (pctx_rfn K x ζm q r) d g tid l -∗
    ∃ dh gh segsh, ⌜dh + pctx_dlev K ≤ d ∧ gh ≤ g ∧ pctx_in K x ∧ pctx_no_opened K ∧
        (pctx_in_region K → ∀ s, s ∈ segs → s ∈ segsh)⌝ ∗
      lty_view lt (pctx_slft K κ) (pctx_hmode K m) segsh p r dh gh tid
        (pctx_thin_ptr K (lty_size lt) x l) ∗
      pctx_sguards K (lty_size lt) (g + 1) R x l ∗
      ((∀ (lt': lty 𝔅) p' r' dh' gh' dn gn,
         ⌜lty_size lt' = lty_size lt⌝ -∗ ⌜lty_fold lt' = lty_fold lt⌝ -∗
         ⌜pctx_uend K = None ∨ (lty_tokleafb lt' → lty_tokleafb lt)⌝ -∗ ⌜prfn_pmeta r' = prfn_pmeta r⌝ -∗ ⌜prfn_lshape lt' r'⌝ -∗
         ⌜d ≤ dn ∧ g ≤ gn ∧ dh' + pctx_dlev K ≤ dn ∧ gh' ≤ gn⌝ -∗
         ⌜pctx_unode K = false ∨ hole_vsame lt lt' r r'⌝ -∗
         lty_view lt' (pctx_slft K κ) (pctx_hmode K m) segsh p' r' dh' gh' tid
           (pctx_thin_ptr K (lty_size lt) x l) -∗
         lty_view (pctx_plug K lt') κ m segs (pctx_pat K p') (pctx_rfn K x ζm q r') dn gn tid l) ∧
       (∀ (lt': lty 𝔅) p' r' dh' gh' dn gn fb segs',
         ⌜segs_change segs segs'⌝ -∗
         ⌜lty_size lt' = lty_size lt⌝ -∗ ⌜lty_fold lt' = lty_fold lt⌝ -∗
         ⌜pctx_uend K = None ∨ (lty_tokleafb lt' → lty_tokleafb lt)⌝ -∗ ⌜prfn_pmeta r' = prfn_pmeta r⌝ -∗ ⌜prfn_lshape lt' r'⌝ -∗
         ⌜d ≤ dn ∧ g ≤ gn ∧ dh' + pctx_dlev K ≤ dn ∧ gh' ≤ gn⌝ -∗
         ⌜hole_bok lt lt' r r' (syn_vbsize (pctx_get K x)) fb⌝ -∗
         ⌜hole_nconst r (length fb)⌝ -∗
         ⌜prfn_pmeta r = syn_pmeta (pctx_get K x)⌝ -∗ ⌜ptr_valid_range l (syn_vbsize x)⌝ -∗
         (@[pctx_slft K κ] &&{↑NllftG; gn+1}&&> gfbytes (pctx_thin_ptr K (lty_size lt) x l) fb) -∗
         (@[pctx_slft K κ] &&{↑NllftG; gn+1}&&> lty_bfacts lt' r' fb) -∗
         (∀ sh, lty_view lt' (pctx_slft K κ) (pctx_hmode K m) sh p' r' dh' gh' tid
           (pctx_thin_ptr K (lty_size lt) x l)) -∗
         lty_view (pctx_plug K lt') κ m segs' (pctx_pat K p') (pctx_rfn K (pctx_bset K x 0 fb) ζm q r')
           dn gn tid l) ∧
       (∀ (lt': lty 𝔅) p' r' dh' gh' dn gn fb,
         ⌜lty_size lt' = lty_size lt⌝ -∗ ⌜lty_fold lt' = lty_fold lt⌝ -∗
         ⌜pctx_uend K = None ∨ (lty_tokleafb lt' → lty_tokleafb lt)⌝ -∗ ⌜prfn_pmeta r' = prfn_pmeta r⌝ -∗ ⌜prfn_lshape lt' r'⌝ -∗
         ⌜d ≤ dn ∧ g ≤ gn ∧ dh' + pctx_dlev K ≤ dn ∧ gh' ≤ gn⌝ -∗
         ⌜hole_iok lt lt' r r' (syn_vbsize (pctx_get K x)) fb⌝ -∗
         ⌜pctx_uiok K⌝ -∗
         ⌜∀ π, segs_agree segsh (pctx_thin_ptr K (lty_size lt) x l) fb π⌝ -∗
         ⌜prfn_pmeta r = syn_pmeta (pctx_get K x)⌝ -∗ ⌜ptr_valid_range l (syn_vbsize x)⌝ -∗
         (@[pctx_slft K κ] &&{↑NllftG; gn+1}&&> gfbytes (pctx_thin_ptr K (lty_size lt) x l) fb) -∗
         (@[pctx_slft K κ] &&{↑NllftG; gn+1}&&> lty_bfacts lt' r' fb) -∗
         lty_view lt' (pctx_slft K κ) (pctx_hmode K m) segsh p' r' dh' gh' tid
           (pctx_thin_ptr K (lty_size lt) x l) -∗
         lty_view (pctx_plug K lt') κ m segs (pctx_pat K p') (pctx_rfn K x ζm q r') dn gn tid l)).
  Proof.
    rename select (PctxNoShr K) into HK. rewrite /PctxNoShr in HK.
    rename select (PctxSwf K) into HW. destruct HW as [Hsw Htm]. intros Hlsh Hpmx.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la Lay u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l EL tyl i w K IH|
      𝔅 𝔄' κ' K IH|𝔅 𝔄' κ' K IH| |𝔅 𝔄s K IH r0 px|𝔅 𝔄s l0 K IH px|𝔅 𝔄s w K IH|
      𝔅 𝔄s n Hn ty K IH|𝔅 𝔄l UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s ltS0 pxS wS K IH] in HK, Hsw, Htm, κ, lt, m, segs, p, r, Hlsh, Hpmx, x, q, d, g, l |- *;
      simpl; simpl in HK, Hsw, Htm, Hpmx; try (match type of Htm with pctx_nend _ ∧ _ => destruct Htm as [Hnend Htm] end); try done; iIntros "#GR V"; try by iDestruct "V" as "[]".
    - iExists d, g, segs. iSplit; [iPureIntro; split_and!; try lia; try done; by intros _|]. iFrame "V". iSplit; [done|]. iSplit; [|iSplit].
      + iIntros (lt' p' r' dh' gh' dn gn ????? (?&?&?&?) _) "V'".
        iApply (lty_view_depth_mono with "V'"); lia.
      + iIntros (lt' p' r' dh' gh' dn gn fb segs' Hsc ????? (?&?&?&?) ????) "_ _ V'".
        iApply (lty_view_segs_mono with "V'"); [done|lia|lia].
      + iIntros (lt' p' r' dh' gh' dn gn fb ????? (?&?&?&?) ?????) "_ _ V'".
        iApply (lty_view_depth_mono with "V'"); lia.
    - destruct Htm as [Htp Htm].
      have Ho : ∀ pm, struct_goffsets Lay u (𝔄lb ++ 𝔄f :: 𝔄la) pm !! length 𝔄lb =
          Some (struct_goffset Lay u (𝔄lb ++ 𝔄f :: 𝔄la) pm (length 𝔄lb)).
      { intros. apply struct_goffset_lookup. rewrite length_app /=. lia. }
      rewrite /view_struct hmap_app fields_node_field; [|by rewrite length_hcmap|apply Ho].
      iDestruct "V" as "[(Vb & V & Va) [%bs #Gpad]]".
      iDestruct (IH with "GR V") as (dh gh segsh) "(% & Vh & Gs & Cl)"; [done..|].
      (* The offset of the hole: at the metadata of the refinement, that of the value. *)
      have Hpmg := pctx_rfn_pmeta_get (GPField Lay u lb K la) x ζm q r Hsw (conj Htp Htm) Hpmx.
      simpl in Hpmg. rewrite Hpmg.
      iExists dh, gh, segsh. iFrame "Vh". iSplit; [done|]. iFrame "Gs". iSplit; [|iSplit].
      + iDestruct "Cl" as "[Cl _]".
        iIntros (lt' p' r' dh' gh' dn gn Hsz Hf Hb Hpm Hlsh' Hle Heq) "V'".
        have Hpm' := pctx_rfn_pmeta_change (GPField Lay u lb K la) x ζm q r r'
          Hsw (conj Htp Htm) Hpm.
        simpl in Hpm'. rewrite Hpm' Hpmg.
        rewrite /view_struct hmap_app fields_node_field; [|by rewrite length_hcmap|done].
        iSplitR "Gpad"; [iSplitL "Vb"; [|iSplitL "Cl V'"]|].
        * iApply (fields_node_hmap_mono with "Vb"). apply HForall_forall=> ??????.
          apply lty_view_depth_mono; lia.
        * iApply ("Cl" with "[//] [//] [//] [//] [//] [//] [//] V'").
        * iApply (fields_node_hmap_mono with "Va"). apply HForall_forall=> ??????.
          apply lty_view_depth_mono; lia.
        * iExists bs. iApply (lguards_weaken_later with "Gpad"). lia.
      + iDestruct "Cl" as "[_ [Cl _]]".
        iIntros (lt' p' r' dh' gh' dn gn fb segs' Hsc Hsz Hf Hb Hpm Hlsh' Hle Hbok Hnc Hpm0 Hval) "#Gfb #GBf V'".
        have Hpm' := pctx_rfn_pmeta_change (GPField Lay u lb K la) x ζm q r r'
          Hsw (conj Htp Htm) Hpm.
        have Hpb := proj2 (pctx_rfn_bset (GPField Lay u lb K la) x 0 fb ζm q r' Hsw).
        simpl in Hpm', Hpb. rewrite papp_sepl papp_sepr /= in Hpb |- *. rewrite Hpb Hpm' Hpmg.
        rewrite /view_struct hmap_app fields_node_field; [|by rewrite length_hcmap|done].
        iSplitR "Gpad"; [iSplitL "Vb"; [|iSplitL "Cl V'"]|].
        * iApply (fields_node_hmap_mono with "Vb"). apply HForall_forall=> ??????.
          apply lty_view_segs_mono; [done|lia|lia].
        * iApply ("Cl" with "[//] [//] [//] [//] [//] [//] [//] [//] [//] [//] [%] Gfb GBf V'").
          by apply struct_field_vbound.
        * iApply (fields_node_hmap_mono with "Va"). apply HForall_forall=> ??????.
          apply lty_view_segs_mono; [done|lia|lia].
        * iExists bs. iApply (lguards_weaken_later with "Gpad"). lia.
      + iDestruct "Cl" as "[_ [_ Cl]]".
        iIntros (lt' p' r' dh' gh' dn gn fb Hsz Hf Hb Hpm Hlsh' Hle Hiok Huk Hag Hpm0 Hval) "#Gfb #GBf V'".
        have Hpm' := pctx_rfn_pmeta_change (GPField Lay u lb K la) x ζm q r r'
          Hsw (conj Htp Htm) Hpm.
        simpl in Hpm'. rewrite Hpm' Hpmg.
        rewrite /view_struct hmap_app fields_node_field; [|by rewrite length_hcmap|done].
        iSplitR "Gpad"; [iSplitL "Vb"; [|iSplitL "Cl V'"]|].
        * iApply (fields_node_hmap_mono with "Vb"). apply HForall_forall=> ??????.
          apply lty_view_depth_mono; lia.
        * iApply ("Cl" with "[//] [//] [//] [//] [//] [//] [//] [//] [//] [//] [%] Gfb GBf V'").
          by apply struct_field_vbound.
        * iApply (fields_node_hmap_mono with "Va"). apply HForall_forall=> ??????.
          apply lty_view_depth_mono; lia.
        * iExists bs. iApply (lguards_weaken_later with "Gpad"). lia.
    - rewrite /view_own. iDestruct "V" as "(#Gp & %Hd & %Hok & #Vp & %Hbl & V)".
      iDestruct (IH with "GR V") as (dh gh segsh) "(% & Vh & Gs & Cl)"; [done..|].
      iExists dh, gh, segsh. iFrame "Vh".
      iSplit; [iPureIntro; destruct_and!; split_and!; try lia; try done; by intros []|].
      iFrame "Gs". iSplit.
      { rewrite /ptr_sgrd. iExists (prfn_pmeta (pctx_rfn K x.2 ζm (false :: q) r)). iSplit.
        { iPureIntro. split; [rewrite /prfn_pmeta; apply syn_kind_pmeta|].
          split; [by apply pctx_rfn_pmeta_get|by eapply oroot_ok_pm_valid]. }
        iSplit; [iPureIntro; rewrite -(pctx_rfn_vbsize K x.2 ζm (false :: q) r) //; exact (proj1 Hok)|].
        iSplit; [iExact "Vp"|].
        iApply (ptr_vgrd_trans_r with "[] Gp").
        iApply (guards_transitive with "GR"). iApply pctx_lft'_incl. naive_solver. }
      have Hsc0 : segs_change [] [] := segs_change_refl [].
      iSplit; [|iSplit].
      + iDestruct "Cl" as "[Cl _]".
        iIntros (lt' p' r' dh' gh' dn gn Hsz Hf Hb Hpm Hlsh' Hle Heq) "V'". rewrite /view_own.
        iSplit.
        { rewrite (pctx_rfn_pmeta_change K x.2 ζm (false :: q) r r' Hsw Htm Hpm).
          iApply (ptr_vgrd_later_mono with "Gp"); lia. }
        iSplit; [iPureIntro; lia|]. iSplit.
        { iPureIntro. move: Hok. apply oroot_ok_pmeta.
          exact (pctx_rfn_pmeta_change K x.2 ζm (false :: q) r r' Hsw Htm Hpm). }
        iSplit.
        { iApply (vptr_ok_pmeta_wand with "Vp").
          exact (eq_sym (pctx_rfn_pmeta_change K x.2 ζm (false :: q) r r' Hsw Htm Hpm)). }
        iSplit.
        { iPureIntro. rewrite Hbl. apply syn_vbsize_pmeta. symmetry.
          exact (pctx_rfn_pmeta_change K x.2 ζm (false :: q) r r' Hsw Htm Hpm). }
        iApply ("Cl" with "[//] [//] [//] [//] [//] [%] [//] V'"). lia.
      + iDestruct "Cl" as "[_ [Cl _]]".
        iIntros (lt' p' r' dh' gh' dn gn fb segs' Hsc Hsz Hf Hb Hpm Hlsh' Hle Hbok Hnc Hpm0 Hval) "#Gfb #GBf V'".
        rewrite /view_own.
        iSplit.
        { rewrite (proj2 (pctx_rfn_bset K x.2 0 fb ζm (false :: q) r' Hsw))
            (pctx_rfn_pmeta_change K x.2 ζm (false :: q) r r' Hsw Htm Hpm).
          iApply (ptr_vgrd_later_mono with "Gp"); lia. }
        iSplit; [iPureIntro; lia|]. iSplit.
        { iPureIntro. move: Hok. apply oroot_ok_pmeta.
          rewrite -/(prfn_pmeta _) (proj2 (pctx_rfn_bset K x.2 0 fb ζm (false :: q) r' Hsw)).
          exact (pctx_rfn_pmeta_change K x.2 ζm (false :: q) r r' Hsw Htm Hpm). }
        iSplit.
        { iApply (vptr_ok_pmeta_wand with "Vp").
          exact (eq_sym (eq_trans (proj2 (pctx_rfn_bset K x.2 0 fb ζm (false :: q) r' Hsw))
            (pctx_rfn_pmeta_change K x.2 ζm (false :: q) r r' Hsw Htm Hpm))). }
        iSplit.
        { iPureIntro. rewrite (_: ∀ b: bool, length (if b then list_inserts (pctx_hole_offset K x.2 + 0) fb x.1.2 else x.1.2) = length x.1.2); [|by intros []; rewrite ?length_inserts].
          rewrite Hbl. apply syn_vbsize_pmeta. symmetry.
          rewrite -/(prfn_pmeta _) (proj2 (pctx_rfn_bset K x.2 0 fb ζm (false :: q) r' Hsw)).
          exact (pctx_rfn_pmeta_change K x.2 ζm (false :: q) r r' Hsw Htm Hpm). }
        have Hpmw : prfn_pmeta (pctx_rfn K x.2 ζm (false :: q) r) = syn_pmeta x.2.
        { rewrite pctx_rfn_rpmeta //. by apply pctx_rpmeta_get. }
        have Hok' := proj1 (oroot_ok_pmeta _ x.2 _ Hpmw) Hok.
        iApply ("Cl" $! _ _ _ _ _ _ _ _ [] with "[//] [//] [//] [//] [//] [//] [%] [//] [//] [//] [%] Gfb GBf V'"); [lia|].
        exact (proj1 Hok').
      + iDestruct "Cl" as "[_ [_ Cl]]".
        iIntros (lt' p' r' dh' gh' dn gn fb Hsz Hf Hb Hpm Hlsh' Hle Hiok Huk Hag Hpm0 Hval) "#Gfb #GBf V'".
        rewrite /view_own.
        iSplit.
        { rewrite (pctx_rfn_pmeta_change K x.2 ζm (false :: q) r r' Hsw Htm Hpm).
          iApply (ptr_vgrd_later_mono with "Gp"); lia. }
        iSplit; [iPureIntro; lia|]. iSplit.
        { iPureIntro. move: Hok. apply oroot_ok_pmeta.
          exact (pctx_rfn_pmeta_change K x.2 ζm (false :: q) r r' Hsw Htm Hpm). }
        iSplit.
        { iApply (vptr_ok_pmeta_wand with "Vp").
          exact (eq_sym (pctx_rfn_pmeta_change K x.2 ζm (false :: q) r r' Hsw Htm Hpm)). }
        iSplit.
        { iPureIntro. rewrite Hbl. apply syn_vbsize_pmeta. symmetry.
          exact (pctx_rfn_pmeta_change K x.2 ζm (false :: q) r r' Hsw Htm Hpm). }
        have Hpmw : prfn_pmeta (pctx_rfn K x.2 ζm (false :: q) r) = syn_pmeta x.2.
        { rewrite pctx_rfn_rpmeta //. by apply pctx_rpmeta_get. }
        have Hok' := proj1 (oroot_ok_pmeta _ x.2 _ Hpmw) Hok.
        iApply ("Cl" with "[//] [//] [//] [//] [//] [%] [//] [//] [//] [//] [%] Gfb GBf V'"); [lia|].
        exact (proj1 Hok').
    - rewrite /psum_proj_or. destruct (psum_proj i x) as [y|] eqn:Hy; last first.
      { by rewrite /prfn_dummy /view_sum. }
      rewrite /psum_proj_or Hy in Hpmx.
      rewrite /view_sum /prfn_sum psum_proj_pinj.
      iDestruct "V" as "(#Gt & V)".
      iDestruct (IH with "GR V") as (dh gh segsh) "(% & Vh & Gs & Cl)"; [done..|].
      iExists dh, gh, segsh. iFrame "Vh". iSplit; [done|]. iFrame "Gs".
      iSplit; [|iSplit].
      + iDestruct "Cl" as "[Cl _]".
        iIntros (lt' p' r' dh' gh' dn gn Hsz Hf Hb Hpm Hlsh' Hle Heq) "V'".
        rewrite /view_sum /prfn_sum psum_proj_pinj.
        iSplit; [iApply (enum_rest_grd_later_mono with "Gt"); lia|].
        iApply ("Cl" with "[//] [//] [//] [//] [//] [%] [//] V'"); lia.
      + iDestruct "Cl" as "[_ [Cl _]]".
        iIntros (lt' p' r' dh' gh' dn gn fb segs' Hsc Hsz Hf Hb Hpm Hlsh' Hle Hbok Hnc Hpm0 Hval) "#Gfb #GBf V'".
        rewrite psum_proj_pinj /view_sum /prfn_sum psum_proj_pinj.
        iSplit; [iApply (enum_rest_grd_later_mono with "Gt"); lia|].
        iApply ("Cl" with "[//] [//] [//] [//] [//] [//] [%] [//] [//] [//] [%] Gfb GBf V'"); [lia|].
        have Hl' : ptr_valid_range (l +ₗ enum_offset EL 𝔄l i) (syn_bsize (𝔄l !!ₗ i)).
        { eapply ptr_valid_range_shift; [done|]. apply enum_offset_bound. }
        rewrite syn_vbsize_sized; [done|]. by eapply ptr_valid_range_sized.
      + iDestruct "Cl" as "[_ [_ Cl]]".
        iIntros (lt' p' r' dh' gh' dn gn fb Hsz Hf Hb Hpm Hlsh' Hle Hiok Huk Hag Hpm0 Hval) "#Gfb #GBf V'".
        rewrite /view_sum /prfn_sum psum_proj_pinj.
        iSplit; [iApply (enum_rest_grd_later_mono with "Gt"); lia|].
        iApply ("Cl" with "[//] [//] [//] [//] [//] [%] [//] [//] [//] [//] [%] Gfb GBf V'"); [lia|].
        have Hl' : ptr_valid_range (l +ₗ enum_offset EL 𝔄l i) (syn_bsize (𝔄l !!ₗ i)).
        { eapply ptr_valid_range_shift; [done|]. apply enum_offset_bound. }
        rewrite syn_vbsize_sized; [done|]. by eapply ptr_valid_range_sized.
    - rewrite /view_uniq.
      iDestruct "V" as "(%Hvv & #Vp & #Gp & #Incl & %d' & %g' & %Hle & V & I)".
      iDestruct (IH with "GR V") as (dh gh segsh) "(% & Vh & Gs & Cl)"; [done..|].
      iExists dh, gh, segsh. iFrame "Vh".
      iSplit; [iPureIntro; destruct_and!; split_and!; try lia; try done; by intros []|].
      have Hvv' := ty_vvalid_vbsize _ _ _ Hvv.
      have Hsc0 : segs_change [] [] := segs_change_refl [].
      iSplit.
      { iSplit.
        - rewrite /ptr_sgrd. iExists (prfn_pmeta (pctx_rfn K (uniq_bor_current x) ζm _ r)). iSplit.
          { iPureIntro. split; [rewrite /prfn_pmeta; apply syn_kind_pmeta|].
            split; [by apply pctx_rfn_pmeta_get|by eapply ty_vvalid_pm_valid]. }
          iSplit; [iPureIntro; by rewrite (pctx_rfn_vbsize K (uniq_bor_current x) ζm _ r) in Hvv'|].
          iSplit; [iExact "Vp"|].
          iApply (ptr_vgrd_trans_r with "[] Gp").
          iApply (guards_transitive with "GR"). iApply llftl_incl_trans; [iApply pctx_lft'_incl; naive_solver|].
          iApply llftl_intersect_incl_l.
        - iApply (pctx_sguards_mono with "Gs"). lia. }
      iSplit; [|iSplit].
      + iDestruct "Cl" as "[Cl _]".
        iIntros (lt' p' r' dh' gh' dn gn Hsz Hf Hb Hpm Hlsh' Hle' Heq) "V'".
        have Hf': lty_fold (pctx_plug K lt') = lty_fold (pctx_plug K lt) by apply lty_fold_plug_eq'.
        rewrite /view_uniq Hf'.
        iSplit.
        { iPureIntro. erewrite ty_vvalid_pmeta; [exact Hvv|].
          exact (pctx_rfn_pmeta_change K _ ζm _ r r' Hsw Htm Hpm). }
        iSplit.
        { iApply (vptr_ok_pmeta_wand with "Vp").
          exact (eq_sym (pctx_rfn_pmeta_change K _ ζm _ r r' Hsw Htm Hpm)). }
        iSplit.
        { rewrite (pctx_rfn_pmeta_change K _ ζm _ r r' Hsw Htm Hpm).
          iApply (ptr_vgrd_later_mono with "Gp"); lia. }
        iFrame "Incl". iExists (pred dn), gn. iSplit; [iPureIntro; lia|].
        iSplitR "I"; [iApply ("Cl" with "[//] [//] [%] [//] [//] [%] [//] V'"); [|lia]|].
        { destruct Hb as [Hb|Hb]; [left; by destruct K|by right]. }
        destruct (lty_tokleafb (pctx_plug K lt')) eqn:Hb'; [|done].
        iEval (rewrite (Is_true_eq_true _ (lty_tokleafb_plug_imp κ' K lt lt' Hb (Is_true_eq_left _ Hb')))) in "I".
        iDestruct "I" as (x0 idx) "[T P]". iExists x0, idx. iSplitL "T".
        { iDestruct "T" as "[T|$]". iLeft. iApply (lguards_weaken_later with "T"). lia. }
        by iEval (rewrite (uniq_pers_component_retarget _ x0 x0 _ _ _ (pred dn) gn)) in "P".
      + iDestruct "Cl" as "[_ [Cl _]]".
        iIntros (lt' p' r' dh' gh' dn gn fb segs' Hsc Hsz Hf Hb Hpm Hlsh' Hle' Hbok Hnc Hpm0 Hval) "#Gfb #GBf V'".
        have Hf': lty_fold (pctx_plug K lt') = lty_fold (pctx_plug K lt) by apply lty_fold_plug_eq'.
        rewrite /view_uniq Hf'.
        rewrite ?uniq_bor_current_set ?uniq_bor_thin_ptr_set ?uniq_bor_ξi_set.
        iSplit.
        { iPureIntro. erewrite ty_vvalid_pmeta; [exact Hvv|].
          rewrite -/(prfn_pmeta _) (proj2 (pctx_rfn_bset K _ 0 fb ζm _ r' Hsw)).
          exact (pctx_rfn_pmeta_change K _ ζm _ r r' Hsw Htm Hpm). }
        iSplit.
        { iApply (vptr_ok_pmeta_wand with "Vp").
          exact (eq_sym (eq_trans (proj2 (pctx_rfn_bset K _ 0 fb ζm _ r' Hsw))
            (pctx_rfn_pmeta_change K _ ζm _ r r' Hsw Htm Hpm))). }
        iSplit.
        { rewrite -/(prfn_pmeta _) (proj2 (pctx_rfn_bset K _ 0 fb ζm _ r' Hsw))
            (pctx_rfn_pmeta_change K _ ζm _ r r' Hsw Htm Hpm).
          iApply (ptr_vgrd_later_mono with "Gp"); lia. }
        iFrame "Incl". iExists (pred dn), gn. iSplit; [iPureIntro; lia|].
        iSplitR "I"; [iApply ("Cl" $! _ _ _ _ _ _ _ _ [] with "[//] [//] [//] [%] [//] [//] [%] [//] [//] [//] [%] Gfb GBf V'"); [|lia|]|].
        { destruct Hb as [Hb|Hb]; [left; by destruct K|by right]. }
        { erewrite syn_vbsize_pmeta; [exact Hvv'|].
          rewrite -/(prfn_pmeta _) pctx_rfn_rpmeta //. symmetry. by apply pctx_rpmeta_get. }
        destruct (lty_tokleafb (pctx_plug K lt')) eqn:Hb'; [|done].
        iEval (rewrite (Is_true_eq_true _ (lty_tokleafb_plug_imp κ' K lt lt' Hb (Is_true_eq_left _ Hb')))) in "I".
        iDestruct "I" as (x0 idx) "[T P]". iExists x0, idx. iSplitL "T".
        { iDestruct "T" as "[T|$]". iLeft. iApply (lguards_weaken_later with "T"). lia. }
        by iEval (rewrite (uniq_pers_component_retarget _ x0 x0 _ _ _ (pred dn) gn)) in "P".
      + iDestruct "Cl" as "[_ [_ Cl]]".
        iIntros (lt' p' r' dh' gh' dn gn fb Hsz Hf Hb Hpm Hlsh' Hle' Hiok Huk Hag Hpm0 Hval) "#Gfb #GBf V'".
        have Hf': lty_fold (pctx_plug K lt') = lty_fold (pctx_plug K lt) by apply lty_fold_plug_eq'.
        rewrite /view_uniq Hf'.
        iSplit.
        { iPureIntro. erewrite ty_vvalid_pmeta; [exact Hvv|].
          exact (pctx_rfn_pmeta_change K _ ζm _ r r' Hsw Htm Hpm). }
        iSplit.
        { iApply (vptr_ok_pmeta_wand with "Vp").
          exact (eq_sym (pctx_rfn_pmeta_change K _ ζm _ r r' Hsw Htm Hpm)). }
        iSplit.
        { rewrite (pctx_rfn_pmeta_change K _ ζm _ r r' Hsw Htm Hpm).
          iApply (ptr_vgrd_later_mono with "Gp"); lia. }
        iFrame "Incl". iExists (pred dn), gn. iSplit; [iPureIntro; lia|].
        iSplitR "I"; [iApply ("Cl" with "[//] [//] [%] [//] [//] [%] [//] [//] [//] [//] [%] Gfb GBf V'"); [|lia|]|].
        { destruct Hb as [Hb|Hb]; [left; by destruct K|by right]. }
        { erewrite syn_vbsize_pmeta; [exact Hvv'|].
          rewrite -/(prfn_pmeta _) pctx_rfn_rpmeta //. symmetry. by apply pctx_rpmeta_get. }
        destruct (lty_tokleafb (pctx_plug K lt')) eqn:Hb'; [|done].
        iEval (rewrite (Is_true_eq_true _ (lty_tokleafb_plug_imp κ' K lt lt' Hb (Is_true_eq_left _ Hb')))) in "I".
        iDestruct "I" as (x0 idx) "[T P]". iExists x0, idx. iSplitL "T".
        { iDestruct "T" as "[T|$]". iLeft. iApply (lguards_weaken_later with "T"). lia. }
        by iEval (rewrite (uniq_pers_component_retarget _ x0 x0 _ _ _ (pred dn) gn)) in "P".
    - (* The left part of a split slice. *)
      destruct Hsw as (Hs & Hsh & Hsw). have Hw := Hsw.
      iDestruct (concat_node_pctx_l K r0 px _ _ _ x ζm q r d g tid l Hs Hw Hsh with "V")
        as "(%Hp & V & Vr)".
      iDestruct (IH with "GR V") as (dh gh segsh) "(% & Vh & Gs & Cl)"; [done..|].
      iExists dh, gh, segsh. iFrame "Vh". iSplit; [iPureIntro; naive_solver|].
      iSplitL "Gs"; [iFrame "Gs"; iPureIntro; naive_solver|]. iSplit; [|iSplit].
      + iDestruct "Cl" as "[Cl _]".
        iIntros (lt' p' r' dh' gh' dn gn Hsz Hf Hb Hpm Hlsh' Hle Heq) "V'".
        iApply (concat_node_pctx_l K r0 px _ _ _ x ζm q r' dn gn tid l Hs Hw Hsh). iSplit; [done|].
        iSplitL "Cl V'"; [iApply ("Cl" with "[//] [//] [//] [//] [//] [%] [//] V'"); lia|].
        iApply (lty_view_depth_mono with "Vr"); lia.
      + iDestruct "Cl" as "[_ [Cl _]]".
        iIntros (lt' p' r' dh' gh' dn gn fb segs' Hsc Hsz Hf Hb Hpm Hlsh' Hle Hbok Hnc Hpm0 Hval) "#Gfb #GBf V'".
        iApply (concat_node_pctx_l K r0 px _ _ _ _ ζm q r' dn gn tid l Hs Hw Hsh).
        px_len_fix; rewrite take_concat_bset drop_concat_bset_l. iSplit.
        { iPureIntro. naive_solver. }
        iSplitL "Cl V'"; [iApply ("Cl" with "[//] [//] [//] [//] [//] [//] [%] [//] [//] [//] [%] Gfb GBf V'"); [lia|]|].
        { eapply ptr_valid_range_le; [exact Hval|]. simpl.
          rewrite length_take_le; [|naive_solver]. apply Nat.mul_le_mono_r. naive_solver. }
        iApply (lty_view_segs_mono with "Vr"); [done|lia|lia].
      + iDestruct "Cl" as "[_ [_ Cl]]".
        iIntros (lt' p' r' dh' gh' dn gn fb Hsz Hf Hb Hpm Hlsh' Hle Hiok Huk Hag Hpm0 Hval) "#Gfb #GBf V'".
        iApply (concat_node_pctx_l K r0 px _ _ _ x ζm q r' dn gn tid l Hs Hw Hsh). iSplit; [done|].
        iSplitL "Cl V'"; [iApply ("Cl" with "[//] [//] [//] [//] [//] [%] [//] [//] [//] [//] [%] Gfb GBf V'"); [lia|]|].
        { eapply ptr_valid_range_le; [exact Hval|]. simpl.
          rewrite length_take_le; [|naive_solver]. apply Nat.mul_le_mono_r. naive_solver. }
        iApply (lty_view_depth_mono with "Vr"); lia.
    - (* The right part of a split slice. *)
      destruct Hsw as (Hsh & Hs & Hsw). have Hw := Hsw.
      iDestruct (concat_node_pctx_r l0 K px _ _ _ x ζm q r d g tid l Hs Hw Hsh with "V")
        as "(%Hp & Vl & V)".
      iDestruct (IH with "GR V") as (dh gh segsh) "(% & Vh & Gs & Cl)"; [done..|].
      iExists dh, gh, segsh. iFrame "Vh". iSplit; [iPureIntro; naive_solver|].
      iSplitL "Gs"; [iFrame "Gs"; iPureIntro; naive_solver|]. iSplit; [|iSplit].
      + iDestruct "Cl" as "[Cl _]".
        iIntros (lt' p' r' dh' gh' dn gn Hsz Hf Hb Hpm Hlsh' Hle Heq) "V'".
        iApply (concat_node_pctx_r l0 K px _ _ _ x ζm q r' dn gn tid l Hs Hw Hsh). iSplit; [done|].
        iSplitL "Vl"; [iApply (lty_view_depth_mono with "Vl"); lia|].
        iApply ("Cl" with "[//] [//] [//] [//] [//] [%] [//] V'"); lia.
      + iDestruct "Cl" as "[_ [Cl _]]".
        iIntros (lt' p' r' dh' gh' dn gn fb segs' Hsc Hsz Hf Hb Hpm Hlsh' Hle Hbok Hnc Hpm0 Hval) "#Gfb #GBf V'".
        iApply (concat_node_pctx_r l0 K px _ _ _ _ ζm q r' dn gn tid l Hs Hw Hsh).
        px_len_fix; rewrite take_concat_bset_r drop_concat_bset. iSplit.
        { iPureIntro. naive_solver. }
        iSplitL "Vl"; [iApply (lty_view_segs_mono with "Vl"); [done|lia|lia]|].
        iApply ("Cl" with "[//] [//] [//] [//] [//] [//] [%] [//] [//] [//] [%] Gfb GBf V'"); [lia|].
        eapply ptr_valid_range_shift; [exact Hval|]. simpl.
        rewrite length_drop -Nat.mul_add_distr_r.
        apply Nat.mul_le_mono_r. rewrite Nat.add_comm Nat.sub_add //. apply Hp.
      + iDestruct "Cl" as "[_ [_ Cl]]".
        iIntros (lt' p' r' dh' gh' dn gn fb Hsz Hf Hb Hpm Hlsh' Hle Hiok Huk Hag Hpm0 Hval) "#Gfb #GBf V'".
        iApply (concat_node_pctx_r l0 K px _ _ _ x ζm q r' dn gn tid l Hs Hw Hsh). iSplit; [done|].
        iSplitL "Vl"; [iApply (lty_view_depth_mono with "Vl"); lia|].
        iApply ("Cl" with "[//] [//] [//] [//] [//] [%] [//] [//] [//] [//] [%] Gfb GBf V'"); [lia|].
        eapply ptr_valid_range_shift; [exact Hval|]. simpl.
        rewrite length_drop -Nat.mul_add_distr_r.
        apply Nat.mul_le_mono_r. rewrite Nat.add_comm Nat.sub_add //. apply Hp.
    - (* The element of a slice of one element. *)
      rewrite /array_node /elems_node. destruct x as [|x0 [|x1 xs]]; simpl;
        [by iDestruct "V" as "[% _]"| |by iDestruct "V" as "[% _]"].
      rewrite /pat_nth /= shift_thin_ptr_0_nat. iDestruct "V" as "[_ [V _]]".
      iDestruct (IH with "GR V") as (dh gh segsh) "(% & Vh & Gs & Cl)"; [done..|].
      iExists dh, gh, segsh. iFrame "Vh". iSplit; [iPureIntro; naive_solver|].
      iSplitL "Gs"; [iFrame "Gs"; iPureIntro; naive_solver|]. iSplit; [|iSplit].
      + iDestruct "Cl" as "[Cl _]".
        iIntros (lt' p' r' dh' gh' dn gn Hsz Hf Hb Hpm Hlsh' Hle Heq) "V'". iSplit; [done|].
        iSplitL; [|done]. iApply ("Cl" with "[//] [//] [//] [//] [//] [%] [//] V'"); lia.
      + iDestruct "Cl" as "[_ [Cl _]]".
        iIntros (lt' p' r' dh' gh' dn gn fb segs' Hsc Hsz Hf Hb Hpm Hlsh' Hle Hbok Hnc Hpm0 Hval) "#Gfb #GBf V'".
        iSplit; [done|]. iSplitL; [|done].
        iApply ("Cl" with "[//] [//] [//] [//] [//] [//] [%] [//] [//] [//] [%] Gfb GBf V'"); [lia|].
        simpl in Hval. rewrite Nat.add_0_r in Hval.
        rewrite syn_vbsize_sized; [done|]. by eapply ptr_valid_range_sized.
      + iDestruct "Cl" as "[_ [_ Cl]]".
        iIntros (lt' p' r' dh' gh' dn gn fb Hsz Hf Hb Hpm Hlsh' Hle Hiok Huk Hag Hpm0 Hval) "#Gfb #GBf V'".
        iSplit; [done|]. iSplitL; [|done].
        iApply ("Cl" with "[//] [//] [//] [//] [//] [%] [//] [//] [//] [//] [%] Gfb GBf V'"); [lia|].
        simpl in Hval. rewrite Nat.add_0_r in Hval.
        rewrite syn_vbsize_sized; [done|]. by eapply ptr_valid_range_sized.
    - (* The slice place of an array. *)
      destruct Hsw as (Hs & Hsw). have Hw := Hsw.
      rewrite !parray_to_list_set; [|by rewrite (length_pctx_rfn K) // length_array_to_list..].
      rewrite -!(pctx_rfn_sstep K) //.
      iDestruct "V" as "[V #Gpad]".
      iDestruct (IH with "GR V") as (dh gh segsh) "(% & Vh & Gs & Cl)"; [done..|].
      iExists dh, gh, segsh. iFrame "Vh". iSplit; [iPureIntro; naive_solver|]. iFrame "Gs". iSplit; [|iSplit].
      + iDestruct "Cl" as "[Cl _]".
        iIntros (lt' p' r' dh' gh' dn gn Hsz Hf Hb Hpm Hlsh' Hle Heq) "V'".
        rewrite parray_to_list_set; [|by rewrite (length_pctx_rfn K) // length_array_to_list].
        rewrite -(pctx_rfn_sstep K) //.
        iSplitL "Cl V'"; [iApply ("Cl" with "[//] [//] [//] [//] [//] [%] [//] V'"); lia|].
        iApply (lguards_weaken_later with "Gpad"). lia.
      + iDestruct "Cl" as "[_ [Cl _]]".
        iIntros (lt' p' r' dh' gh' dn gn fb segs' Hsc Hsz Hf Hb Hpm Hlsh' Hle Hbok Hnc Hpm0 Hval) "#Gfb #GBf V'".
        rewrite (array_to_list_parray (parray_set _ _ _)) parray_to_list_set;
          [|by rewrite pctx_bset_length length_array_to_list].
        rewrite parray_to_list_set; [|by rewrite (length_pctx_rfn K) // pctx_bset_length length_array_to_list].
        rewrite -(pctx_rfn_sstep K) //.
        iSplitL "Cl V'"; [iApply ("Cl" with "[//] [//] [//] [//] [//] [//] [%] [//] [//] [//] [%] Gfb GBf V'"); [lia|]|].
        { simpl. by rewrite length_array_to_list -syn_bsize_array. }
        iApply (lguards_weaken_later with "Gpad"). lia.
      + iDestruct "Cl" as "[_ [_ Cl]]".
        iIntros (lt' p' r' dh' gh' dn gn fb Hsz Hf Hb Hpm Hlsh' Hle Hiok Huk Hag Hpm0 Hval) "#Gfb #GBf V'".
        rewrite parray_to_list_set; [|by rewrite (length_pctx_rfn K) // length_array_to_list].
        rewrite -(pctx_rfn_sstep K) //.
        iSplitL "Cl V'"; [iApply ("Cl" with "[//] [//] [//] [//] [//] [%] [//] [//] [//] [//] [%] Gfb GBf V'"); [lia|]|].
        { simpl. by rewrite length_array_to_list -syn_bsize_array. }
        iApply (lguards_weaken_later with "Gpad"). lia.
    - (* An unfolded union: the view of the field [i] is among the views of its valid fields. *)
      case_decide as Hpx; last first.
      { by rewrite /prfn_dummy /view_union. }
      destruct (uf_pat_lookup _ _ _ Hpx) as [y Hy].
      rewrite /union_get Hy. rewrite /union_get Hy in Hpmx.
      have Hpi : ∀ p0, pat_nth (PatStruct (<[fin_to_nat i:=pctx_pat K p0]> (usib_pats os))) i
          = pctx_pat K p0.
      { intros p0. rewrite /pat_nth /= list_lookup_insert //. rewrite /usib_pats length_hcmap.
        apply fin_to_nat_lt. }
      have Hin : i ∈ finite.fin_enum (length 𝔄l).
      { change (finite.fin_enum (length 𝔄l)) with (finite.enum (fin (length 𝔄l))).
        apply finite.elem_of_enum. }
      apply elem_of_list_lookup in Hin as [k Hk].
      rewrite /view_union.
      iDestruct "V" as (Hpc X fbs bπ Hf) "(#G1 & #GB & Vs)".
      iDestruct (big_sepL_delete with "Vs") as "[Vi Vs]"; [exact Hk|].
      iEval (rewrite hmap_hlookup hlookup_hlist_set (pset_lookup (F:=λ 𝔅, option (prfn 𝔅))) /= Hpi)
        in "Vi".
      iDestruct (view_pctx_umsep with "Vi") as "[Vi %Hums]"; [try split; done..|].
      iDestruct (IH with "GR Vi") as (dh gh segsh) "(%HIH & Vh & Gs & Cl)"; [done..|].
      iExists dh, gh, segsh. iFrame "Vh Gs". iSplit.
      { iPureIntro. destruct HIH as (H1 & H2 & H3 & H4 & Hrg). split_and!; try done; try lia; try (by rewrite Hy).
        intros Hreg s Hs. apply Hrg; [done|]. by apply elem_of_list_further. }
      have Hnd : NoDup (finite.fin_enum (length 𝔄l)).
      { change (finite.fin_enum (length 𝔄l)) with (finite.enum (fin (length 𝔄l))).
        apply finite.NoDup_enum. }
      set chs := union_chs UL 𝔄l.
      (* The views of the fields at other segments: the field [i] by a closer, the others as
         they were. *)
      iAssert (∀ (lt': lty 𝔅) p' r' dn gn s',
        ⌜segs_change ((l, chs, bπ) :: segs) s'⌝ -∗ ⌜d ≤ dn ∧ g ≤ gn⌝ -∗
        lty_view (pctx_plug K lt') κ m s' (pctx_pat K p') r' dn gn tid (l +ₗ union_offset UL 𝔄l i) -∗
        [∗ list] j ∈ finite.fin_enum (length 𝔄l),
          uvchild (hmap (λ _ ol, match ol with Some lt => Some (lty_view lt κ m) | None => None end)
              (hlist_set os i (Some (pctx_plug K lt'))) +!! j)
            s' (pat_nth (PatStruct (<[fin_to_nat i:=pctx_pat K p']> (usib_pats os))) j)
            (pset (uentries_rfn os ζm q x.2) i (Some r') -!! j) dn gn tid (l +ₗ union_offset UL 𝔄l j))%I
        with "[Vs]" as "Vsc".
      { iIntros (lt' p' r' dn gn s' Hs' [Hd Hg]) "C".
        iEval (rewrite (big_sepL_delete _ _ k i Hk)). iSplitL "C".
        { rewrite hmap_hlookup hlookup_hlist_set (pset_lookup (F:=λ 𝔅, option (prfn 𝔅))) /= Hpi.
          iExact "C". }
        iApply (big_sepL_impl with "Vs"). iIntros "!>" (k' j Hk') "V". case_decide as Hkk; [done|].
        have Hne : j ≠ i.
        { intros ->. by apply Hkk, (NoDup_lookup _ _ _ _ Hnd Hk' Hk). }
        iEval (rewrite hmap_hlookup hlookup_hlist_set_ne //) in "V".
        iEval (rewrite pset_lookup_ne //) in "V".
        iEval (rewrite hmap_hlookup hlookup_hlist_set_ne //).
        iEval (rewrite pset_lookup_ne //).
        have Hne' : fin_to_nat i ≠ fin_to_nat j by intros E; apply Hne, fin_to_nat_inj.
        iEval (rewrite /pat_nth /= list_lookup_insert_ne //) in "V".
        rewrite /pat_nth /= list_lookup_insert_ne //.
        iApply (uvchild_view_segs_mono with "V"); [done|lia|lia]. }
      iSplit; [|iSplit].
      + iDestruct "Cl" as "[Cl _]".
        iIntros (lt' p' r' dh' gh' dn gn Hsz Hf' Hb Hpm Hlsh' Hle [Hu|Hvs]) "V'"; [done|].
        have Hvs0 := Hvs. destruct Hvs as (Hvm & Hvd & Hvk & Hvx & Hvb & Hvf).
        destruct Hf as (Hnu & Hlen & Hal & Hpin & Hup & Hmsep & Hap).
        set rs0 := uentries_rfn os ζm q x.2.
        set a := pctx_rfn K y ζm (fcode i ++ q) r.
        set a' := pctx_rfn K y ζm (fcode i ++ q) r'.
        have Hm : ∀ π, prfn_bmask a' (syn_bsize (𝔄l !!ₗ i)) π = prfn_bmask a (syn_bsize (𝔄l !!ₗ i)) π.
        { intros π. by destruct (pctx_rfn_ext K y ζm (fcode i ++ q) r r' Hsw Hpm Hvm Hvd) as [-> _]. }
        have Hpc' : upat_p (pset rs0 i (Some a')) = hcmap (λ _ oc, bool_decide (is_Some oc))
            (hmap (λ _ ol, match ol with Some lt => Some (lty_view lt κ m) | None => None end)
              (hlist_set os i (Some (pctx_plug K lt')))).
        { by rewrite (upat_p_pset_some _ _ _ a) Hpc !hmap_hlist_set !hcmap_hlist_set /=. }
        have Hexo : ∀ X0, union_excl UL 𝔄l (ults_excl (hlist_set os i (Some (pctx_plug K X0)))) =
            pctx_excl (PUnionF UL tyl os i w K) (lty_xexcl X0).
        { intros X0. rewrite -(lty_excl_plug (PUnionF UL tyl os i w K)). done. }
        rewrite /view_union. iSplit; [done|]. iExists X, fbs, bπ. iSplit.
        { iPureIntro. split_and!; [|done|done| |by rewrite (upat_p_pset_some _ _ _ a)| |
            by rewrite (upat_p_pset_some _ _ _ a)].
          - intros Hn k' Hk'. rewrite Hexo. apply (pctx_sexcl_mono_vknown (PUnionF UL tyl os i w K) lt lt' Hnend Hvx Hn None).
            change (k' ∈ pctx_excl (PUnionF UL tyl os i w K) (lty_xexcl lt)). rewrite -Hexo. apply Hnu; [|done].
            exact (lty_vknown_plug_imp (PUnionF UL tyl os i w K) lt lt' Hnend Hvk Hn).
          - destruct Hpin as (Hb1 & Hb2 & Hb3). split_and!; [done| |done].
            intros π. rewrite Hb2. symmetry. by apply prfn_uchunks_ext_i.
          - by apply (union_msep_ext_i UL rs0 i a a'). }
        iSplitR.
        { iApply (guards_transitive_right with "[]"); [|iApply (lguards_weaken_later with "G1"); lia].
          iApply lft_incl_subseteq.
          have := lty_blft_plug_sub (PUnionF UL tyl os i w K) lt lt' Hvb.
          rewrite /meet /llft_intersect /=. set_solver. }
        iSplitR.
        { iApply (lguards_weaken_later _ _ _ (g + 1)); [lia|].
          iApply (guards_pers_trans_wand with "[] GB").
          { iApply lft_incl_subseteq.
            have := lty_blft_plug_sub (PUnionF UL tyl os i w K) lt lt' Hvb.
            rewrite /meet /llft_intersect /=. set_solver. }
          iIntros "!> #B". iDestruct (ubfacts_lookup _ _ _ _ i with "B") as "Bi".
          iApply (ubfacts_change _ _ _ _ _ i with "B [Bi]").
          - intros j Hne. by rewrite !hmap_hlookup !hlookup_hlist_set_ne //
              !(pset_lookup_ne (F:=λ 𝔅, option (prfn 𝔅))).
          - done.
          - rewrite /ubentry !hmap_hlookup !hlookup_hlist_set /=
              !(pset_lookup (F:=λ 𝔅, option (prfn 𝔅))).
            destruct (syn_nocell _); [done|].
            iApply (lty_bfacts_plug_same with "Bi"); [done|by destruct HIH as (_ & _ & ? & _)|done..]. }
        iApply ("Vsc" with "[%] [%] [Cl V']"); [apply segs_change_refl|lia|].
        iApply ("Cl" with "[//] [//] [//] [//] [//] [%] [%] V'"); [lia|by right].
      + iDestruct "Cl" as "[_ [Cl _]]".
        iIntros (lt' p' r' dh' gh' dn gn fb segs' Hsc Hsz Hf' Hb Hpm Hlsh' Hle Hbok Hnc Hpm0 Hval) "#Gfb #GBf V'".
        have Hbok0 := Hbok.
        destruct Hbok as (Hlfb & Hx' & Hxl & Hbl & Hvk & Hmk & Hms & Hpl).
        destruct HIH as (_ & _ & Hiny & _).
        destruct Hf as (Hnu & Hlen & Hal & Hpin & Hup & Hmsep & Hap).
        simpl in Hpm0, Hval.
        have Hupx : upat_p (pset x.2 i (Some (pctx_bset K y 0 fb))) = uf_pat os i.
        { rewrite -Hpx. apply upat_p_ext=> j. destruct (decide (j = i)) as [->|Hj].
          - rewrite (pset_lookup (F:=λ 𝔄, option (~~𝔄))) Hy. split; by eexists.
          - by rewrite (pset_lookup_ne (F:=λ 𝔄, option (~~𝔄))). }
        cbn [fst snd]. rewrite decide_True //.
        rewrite (pset_lookup (F:=λ 𝔄, option (~~𝔄))) /= uentries_rfn_pset.
        set rs0 := uentries_rfn os ζm q x.2.
        set a := pctx_rfn K y ζm (fcode i ++ q) r.
        set a' := pctx_rfn K (pctx_bset K y 0 fb) ζm (fcode i ++ q) r'.
        set oi := union_offset UL 𝔄l i. set s := syn_bsize (𝔄l !!ₗ i).
        have Hs0 : syn_sized (𝔄l !!ₗ i).
        { eapply (ptr_valid_range_sized (l +ₗ oi)), ptr_valid_range_shift; [exact Hval|].
          apply union_offset_bound. }
        have Hyv : ptr_valid_range (l +ₗ oi) (syn_vbsize y).
        { rewrite syn_vbsize_sized //. eapply ptr_valid_range_shift; [exact Hval|].
          apply union_offset_bound. }
        have Hvy : syn_vbsize y = s by rewrite syn_vbsize_sized.
        have Hbl' : ults_blft (hlist_set os i (Some (pctx_plug K lt'))) =
            ults_blft (hlist_set os i (Some (pctx_plug K lt))).
        { exact (lty_blft_plug_eq (PUnionF UL tyl os i w K) lt lt' Hbl). }
        have Hvk' : ults_vknown (hlist_set os i (Some (pctx_plug K lt'))) =
            ults_vknown (hlist_set os i (Some (pctx_plug K lt))).
        { exact (lty_vknown_plug_eq (PUnionF UL tyl os i w K) lt lt' Hnend Hvk). }
        have Hexo : ∀ X0, union_excl UL 𝔄l (ults_excl (hlist_set os i (Some (pctx_plug K X0)))) =
            pctx_excl (PUnionF UL tyl os i w K) (lty_xexcl X0).
        { intros X0. rewrite -(lty_excl_plug (PUnionF UL tyl os i w K)). done. }
        have Hpc' : upat_p (pset rs0 i (Some a')) = hcmap (λ _ oc, bool_decide (is_Some oc))
            (hmap (λ _ ol, match ol with Some lt => Some (lty_view lt κ m) | None => None end)
              (hlist_set os i (Some (pctx_plug K lt')))).
        { by rewrite (upat_p_pset_some _ _ _ a) Hpc !hmap_hlist_set !hcmap_hlist_set /=. }
        have Hvi : upat_p (pset rs0 i (Some a')) !! fin_to_nat i = Some true.
        { by rewrite Hpc' hcmap_lookup hmap_hlookup hlookup_hlist_set /=. }
        rewrite Hbl' Hvk' /view_union. iSplit; [done|].
        destruct (pctx_in_region K) eqn:Hreg0.
        * (* The hole is in the region of the union: its new bytes go into the bytes of the
             union, and out of the bytes outside which they are tied. *)
          have Hreg : pctx_in_region K by rewrite Hreg0.
          destruct (pctx_hfits_valid K y ζm (fcode i ++ q) _ Hreg Hiny Hsw Htm Hyv)
            as (Hfit & Hbd & Hsl).
          rewrite -Hpm0 in Hfit Hsl.
          set n := syn_vbsize (pctx_get K y) in Hlfb Hbd Hsl Hxl.
          set ho := pctx_hole_offset K y in Hbd |- *.
          rewrite Nat.add_0_r.
          set o := (oi + ho)%nat.
          have Hmask : ∀ π, prfn_bmask a' s π =
              list_inserts ho (replicate n None) (prfn_bmask a s π).
          { intros π. rewrite /a' (proj1 (pctx_rfn_bset K y 0 fb ζm _ r' Hsw)) -Hvy.
            rewrite (prfn_bmask_plug K y ζm (fcode i ++ q) r r') //. by rewrite Hsl Hmk. }
          have Hmold : ∀ π k0, ho ≤ k0 < ho + n →
              prfn_bmask a s π !! k0 = prfn_bmask r n π !! (k0 - ho).
          { intros π k0 Hk0. rewrite /a -Hvy (prfn_bmask_plug K y ζm (fcode i ++ q) r r) //.
            rewrite Hsl list_lookup_inserts; [done|rewrite length_prfn_bmask; lia|
              rewrite length_prfn_bmask Hvy; lia]. }
          set X' := filter (λ k0, ¬ (o ≤ k0 < o + length fb)%nat) X ++
            (if ults_vknown (hlist_set os i (Some (pctx_plug K lt))) then [] else seq o (length fb)).
          have HX' : ∀ k0, k0 ∉ X' → ¬ (o ≤ k0 < o + length fb)%nat → k0 ∉ X.
          { intros k0 Hk0 Hr HkX. apply Hk0, elem_of_app. left. by apply elem_of_list_filter. }
          have HXr : ults_vknown (hlist_set os i (Some (pctx_plug K lt))) = false →
              ∀ k0, (o ≤ k0 < o + length fb)%nat → k0 ∈ X'.
          { intros Hn k0 Hk0. apply elem_of_app. right. rewrite Hn. apply elem_of_seq. lia. }
          destruct (union_vpin_bset UL x.1 rs0 i a a' X X' fbs bπ o fb) as [Hmsep' Hpin'];
            [rewrite /o; lia|rewrite /o Hlfb; rewrite Hvy in Hbd; lia| | |exact HX'|done|done|done|].
          { intros π k' Hk'. rewrite Hmask.
            destruct (decide (k' < ho)%nat).
            - by rewrite list_lookup_inserts_lt.
            - rewrite list_lookup_inserts_ge //. rewrite length_replicate. rewrite /o in Hk'. lia. }
          { intros π k' Hk'. rewrite Hmask list_lookup_inserts; [|rewrite length_replicate /o in Hk' |- *; lia|].
            - rewrite lookup_replicate_2 //. rewrite /o in Hk'. lia.
            - rewrite length_prfn_bmask -Hvy. rewrite /o in Hk'. lia. }
          (* The bytes of the hole in the chunks of the union are those of its mask, which are
             not constant: the views below the union do not depend on them. *)
          have Hlb : ∀ π, length (bπ π) = union_size UL 𝔄l by destruct Hpin as (? & _ & _).
          have Hob : (o + length fb ≤ union_size UL 𝔄l)%nat.
          { have := union_offset_bound UL 𝔄l i. rewrite Hvy in Hbd. rewrite /o Hlfb. lia. }
          have Hsc' : segs_change ((l, chs, bπ) :: segs)
              ((l, chs, λ π, list_inserts o fb (bπ π)) :: segs').
          { constructor; [|done]. split; [done|]. cbn [fst snd]. intros k0 b Hr Hc π.
            destruct (decide (o ≤ k0 < o + length fb)%nat) as [Hk0|Hk0]; last first.
            { rewrite list_lookup_inserts_out; [apply Hc|done]. }
            exfalso.
            have Hbyte : ∀ π', bπ π' !! k0 = mjoin (prfn_bmask r n π' !! (k0 - o)).
            { intros π'. have Hms' := Hms n π'. rewrite Forall_lookup in Hms'.
              destruct (lookup_lt_is_Some_2 (prfn_bmask r n π') (k0 - o)) as [ob Hob'];
                [rewrite length_prfn_bmask; lia|].
              destruct (Hms' _ _ Hob') as [b' ->]. rewrite Hob' /=.
              apply (union_vpin_at_mask UL x.1 rs0 i a X fbs bπ π' k0 b'); [done| |done|lia|rewrite /o in Hk0; lia|].
              - intros j rj Hne Hj Hoj.
                apply (Hmsep i j rj (λ E, Hne (eq_sym E))).
                + rewrite (pset_lookup (F:=λ 𝔅, option (prfn 𝔅))). by eexists.
                + by rewrite (pset_lookup_ne (F:=λ 𝔅, option (prfn 𝔅))).
                + rewrite Hvy in Hbd. rewrite /o /oi /s in Hk0 Hbd |- *. lia.
              - rewrite Hmold; [|rewrite /o in Hk0; rewrite -Hlfb; lia].
                rewrite (_: (k0 - oi - ho)%nat = (k0 - o)%nat); [|rewrite /o; lia]. by rewrite Hob'. }
            apply (Hnc (k0 - o) b); [lia|]. intros π'. rewrite Hlfb -Hbyte. apply Hc. }
          iExists X', (list_inserts o fb fbs), (λ π, list_inserts o fb (bπ π)). iSplit.
          { iPureIntro. split_and!; [|by rewrite length_inserts|done|done| |done|
              by rewrite (upat_p_pset_some _ _ _ a)].
            - (* The bytes outside [X'] are not exclusive, if the fields are known. *)
              intros Hn k' Hk'. have Hn1 := Is_true_eq_true _ Hn.
              rewrite /X' Hn1 app_nil_r elem_of_list_filter in Hk'.
              destruct Hk' as [Hr Hk']. have Hk'' := Hnu Hn k' Hk'.
              have Hvf : lty_vknown (pctx_plug K lt) = true.
              { move: Hn1. rewrite /ults_vknown hcmap_hlist_set /=. intros Hn'.
                rewrite foldr_andb_true_iff Forall_lookup in Hn'.
                apply (Hn' (fin_to_nat i)). apply list_lookup_insert. rewrite length_hcmap.
                apply fin_to_nat_lt. }
              destruct (lty_vknown_plug_region K lt y Hreg Hiny (Is_true_eq_left _ Hvf)) as [Hvl _].
              rewrite Hexo in Hk''. rewrite Hexo (lty_xexcl_nil _ Hx').
              have Hxl' := Hxl Hvl.
              have Hfit' : pctx_ufit (PUnionF UL tyl os i w K) n.
              { split.
                - rewrite -(pctx_hole_offset_hoffset K y Hnend) -/ho. rewrite Hvy in Hbd. lia.
                - rewrite -Hsl. by apply (pctx_hfits_ufit K y ζm (fcode i ++ q)). }
              rewrite pctx_excl_hlen in Hk''.
              apply (elem_of_pctx_excl (PUnionF UL tyl os i w K) _ n Hreg Hnend Hfit' (Hxl' _))
                in Hk'' as [?|(j & Hj & Hkj)]; [done|].
              exfalso. apply Hr. rewrite Hkj /o /ho /= (pctx_hole_offset_hoffset _ _ Hnend).
              have := Hxl' _ j Hj. lia.
            - (* The new bytes are plain outside [X'], but in a field with cells. *)
              intros k' fb' Hfb' Hk' Hc. rewrite (upat_p_pset_some rs0 i a a') in Hup.
              destruct (decide (o ≤ k' < o + length fb)%nat) as [Hr|Hr].
              + destruct (ults_vknown (hlist_set os i (Some (pctx_plug K lt)))) eqn:Hn;
                  [|by exfalso; apply Hk', (HXr eq_refl)].
                rewrite list_lookup_inserts in Hfb'; [|done|rewrite Hlen; have := union_offset_bound UL 𝔄l i; rewrite /o /s in Hr |- *; lia].
                have Hvf : lty_vknown (pctx_plug K lt) = true.
                { move: Hn. rewrite /ults_vknown hcmap_hlist_set /=. intros Hn'.
                  rewrite foldr_andb_true_iff Forall_lookup in Hn'.
                  apply (Hn' (fin_to_nat i)). apply list_lookup_insert. rewrite length_hcmap.
                  apply fin_to_nat_lt. }
                destruct (lty_vknown_plug_region K lt y Hreg Hiny (Is_true_eq_left _ Hvf)) as [Hvl Hnc'].
                apply (Hpl Hvl); [|by eapply elem_of_list_lookup_2].
                apply Hnc', syn_nocellv_of. destruct (decide (syn_nocell (𝔄l !!ₗ i))) as [Ec|Ec]; [done|].
                exfalso. apply (Hc i Hvi Ec). rewrite /o /s in Hr |- *. lia.
              + apply (Hup k' fb'); [|by apply HX'|done].
                destruct (decide (k' < o)%nat).
                * by rewrite list_lookup_inserts_lt in Hfb'.
                * rewrite list_lookup_inserts_ge in Hfb'; [done|lia]. }
          iSplitR; [|iSplitR].
          { (* The guard of the bytes outside [X']: the new bytes from [Gfb], the others from
               the guard of the union. *)
            rewrite /ubytes_out. iApply (guards_big_sepL_mfp _ _ _ _ (λ k _ k', k' = l +ₗ k)).
            { intros k' fb' _. case_decide; [apply mfp_pers; apply _|apply mfp_gfb]. }
            { intros i' j ?? k' Hij _ _ -> Heq. apply shift_thin_ptr_inj in Heq. lia. }
            iApply big_sepL_intro. iIntros "!>" (k' fb' Hfb'). case_decide as Hk'; [iApply guards_true|].
            destruct (decide (o ≤ k' < o + length fb)%nat) as [Hr|Hr].
            - rewrite list_lookup_inserts in Hfb'; [|done|rewrite Hlen; have := union_offset_bound UL 𝔄l i; rewrite /o /s in Hr |- *; lia].
              iEval (rewrite pctx_slft_region //) in "Gfb".
              iDestruct (gfbytes_grd_gfb _ _ _ _ _ (k' - o) with "Gfb") as "G"; [done|].
              iEval (rewrite (pctx_thin_ptr_hoffset K _ y (l +ₗ oi) Hreg Hnend) !shift_thin_ptr_assoc_nat
                -(pctx_hole_offset_hoffset K y Hnend) -/ho
                (_: (oi + (ho + (k' - o)))%nat = k'); [|rewrite /o in Hr; lia]) in "G".
              iApply (guards_transitive_right with "[] G"). iApply llftl_intersect_incl_l.
            - have Hfb0 : fbs !! k' = Some fb'.
              { destruct (decide (k' < o)%nat).
                - by rewrite list_lookup_inserts_lt in Hfb'.
                - rewrite list_lookup_inserts_ge in Hfb'; [done|lia]. }
              iApply (lguards_weaken_later _ _ _ (g + 1)); [lia|].
              iApply (ubytes_out_grd_gfb with "G1"); [done|]. by apply HX'. }
          { (* The byte facts of the fields: those of the field [i] with the new bytes of the
               hole ([GBf]), the other fields that may embed cells are apart from it. *)
            iAssert (@[κ ⊓ ults_blft (hlist_set os i (Some (pctx_plug K lt)))] &&{↑NllftG; gn+1}&&>
              lty_bfacts lt' r' fb)%I as "#GBf'".
            { iEval (rewrite pctx_slft_region //) in "GBf".
              iApply (guards_transitive_right with "[] GBf"). iApply llftl_intersect_incl_l. }
            iDestruct (lguards_weaken_later _ _ _ _ (gn + 1) with "GB") as "GB'"; [lia|].
            iApply (guards_pers_and_wand with "GB' GBf'"). iIntros "!> #B #Bf".
            iDestruct (ubfacts_lookup _ _ _ _ i with "B") as "Bi".
            have Hsi : (oi + s ≤ length fbs)%nat.
            { rewrite Hlen. apply union_offset_bound. }
            iApply (ubfacts_change _ _ _ _ _ i with "B [Bi]").
            - intros j Hne. by rewrite !hmap_hlookup !hlookup_hlist_set_ne //
                !(pset_lookup_ne (F:=λ 𝔅, option (prfn 𝔅))).
            - intros j Hne Hnc0 [rj Hrj]. apply list_slice_inserts_out.
              rewrite (pset_lookup_ne (F:=λ 𝔅, option (prfn 𝔅))) // in Hrj.
              have Hvj : upat_p (pset rs0 i (Some a)) !! fin_to_nat j = Some true.
              { apply upat_p_lookup_true. rewrite (pset_lookup_ne (F:=λ 𝔅, option (prfn 𝔅))) //;
                by eexists. }
              have Hvi0 : upat_p (pset rs0 i (Some a)) !! fin_to_nat i = Some true.
              { apply upat_p_lookup_true. rewrite (pset_lookup (F:=λ 𝔅, option (prfn 𝔅))).
                by eexists. }
              have := Hap j i Hne Hvj Hvi0 (Is_true_false_2 _ Hnc0). rewrite Hvy in Hbd.
              rewrite /o /oi /s in Hbd |- *. lia.
            - rewrite /ubentry !hmap_hlookup !hlookup_hlist_set /=
                !(pset_lookup (F:=λ 𝔅, option (prfn 𝔅))).
              destruct (syn_nocell _); [done|].
              rewrite /o list_slice_inserts_in; [|done|rewrite Hlfb; rewrite Hvy in Hbd; lia].
              iApply (lty_bfacts_plug_bset with "Bi Bf"); [done..|by rewrite Hlfb| |done|done].
              rewrite /list_slice length_take length_drop Hvy. rewrite /oi /s in Hsi. lia. }
          iApply ("Vsc" with "[%] [%] [Cl V']"); [exact Hsc'|lia|].
          iApply ("Cl" with "[//] [//] [//] [//] [//] [//] [%] [//] [//] [//] [//] Gfb GBf V'"); lia.
        * (* The hole is below a pointer: the union is as it was. *)
          have Hm : ∀ π, prfn_bmask a' s π = prfn_bmask a s π.
          { intros π. rewrite /a' (proj1 (pctx_rfn_bset K y 0 fb ζm _ r' Hsw)).
            by apply prfn_bmask_noreg. }
          have Hex : ults_excl (hlist_set os i (Some (pctx_plug K lt'))) =
              ults_excl (hlist_set os i (Some (pctx_plug K lt))).
          { rewrite /ults_excl !hcmap_hlist_set /= !lty_excl_plug.
            by rewrite (pctx_excl_noreg K (lty_xexcl lt') (lty_xexcl lt)). }
          have Hsc' := segs_change_cons (l, chs, bπ) _ _ Hsc.
          rewrite Hex. iExists X, fbs, bπ. iSplit.
          { iPureIntro. split_and!; try done.
            - destruct Hpin as (Hb1 & Hb2 & Hb3). split_and!; [done| |done].
              intros π. rewrite Hb2. symmetry. by apply prfn_uchunks_ext_i.
            - by rewrite (upat_p_pset_some _ _ _ a).
            - by apply (union_msep_ext_i UL rs0 i a a').
            - by rewrite (upat_p_pset_some _ _ _ a). }
          iSplitR; [iApply (lguards_weaken_later with "G1"); lia|].
          iSplitR.
          { iApply (lguards_weaken_later _ _ _ (g + 1)); [lia|].
            iApply (guards_pers_wand with "GB"). iIntros "!> #B".
            iDestruct (ubfacts_lookup _ _ _ _ i with "B") as "Bi".
            iApply (ubfacts_change _ _ _ _ _ i with "B [Bi]").
            -- intros j Hne. by rewrite !hmap_hlookup !hlookup_hlist_set_ne //
                 !(pset_lookup_ne (F:=λ 𝔅, option (prfn 𝔅))).
            -- done.
            -- rewrite /ubentry !hmap_hlookup !hlookup_hlist_set /=
                 !(pset_lookup (F:=λ 𝔅, option (prfn 𝔅))).
               destruct (syn_nocell _); [done|]. by iApply lty_bfacts_plug_noreg. }
          iApply ("Vsc" with "[%] [%] [Cl V']"); [exact Hsc'|lia|].
          iApply ("Cl" with "[//] [//] [//] [//] [//] [//] [%] [//] [//] [//] [//] Gfb GBf V'"); lia.
      + iDestruct "Cl" as "[_ [_ Cl]]".
        iIntros (lt' p' r' dh' gh' dn gn fb Hsz Hf' Hb Hpm Hlsh' Hle Hiok Huk Hag Hpm0 Hval) "#Gfb #GBf V'".
        have Hiok0 := Hiok.
        destruct Hiok as (Hlfb & Hx' & Hxl & Hbl & Hvk & Hmk' & Hmk & Hden & Hpl).
        destruct Huk as [Huk0 Huk].
        destruct HIH as (_ & _ & Hiny & _ & Hrg).
        destruct Hf as (Hnu & Hlen & Hal & Hpin & Hup & Hmsep & Hap).
        simpl in Hpm0, Hval.
        set rs0 := uentries_rfn os ζm q x.2.
        set a := pctx_rfn K y ζm (fcode i ++ q) r.
        set a' := pctx_rfn K y ζm (fcode i ++ q) r'.
        set oi := union_offset UL 𝔄l i. set s := syn_bsize (𝔄l !!ₗ i).
        have Hs0 : syn_sized (𝔄l !!ₗ i).
        { eapply (ptr_valid_range_sized (l +ₗ oi)), ptr_valid_range_shift; [exact Hval|].
          apply union_offset_bound. }
        have Hyv : ptr_valid_range (l +ₗ oi) (syn_vbsize y).
        { rewrite syn_vbsize_sized //. eapply ptr_valid_range_shift; [exact Hval|].
          apply union_offset_bound. }
        have Hvy : syn_vbsize y = s by rewrite syn_vbsize_sized.
        have Hmr : ∀ n π, prfn_bmask r' n π = prfn_bmask r n π.
        { intros. by rewrite Hmk' Hmk. }
        destruct (pctx_rfn_ext K y ζm (fcode i ++ q) r r' Hsw Hpm Hmr Hden) as (Hma & Hda & _).
        have Hm : ∀ π, prfn_bmask a' s π = prfn_bmask a s π by intros; apply Hma.
        have Hbl' : ults_blft (hlist_set os i (Some (pctx_plug K lt'))) =
            ults_blft (hlist_set os i (Some (pctx_plug K lt))).
        { exact (lty_blft_plug_eq (PUnionF UL tyl os i w K) lt lt' Hbl). }
        have Hvk' : ults_vknown (hlist_set os i (Some (pctx_plug K lt'))) =
            ults_vknown (hlist_set os i (Some (pctx_plug K lt))).
        { exact (lty_vknown_plug_eq (PUnionF UL tyl os i w K) lt lt' Hnend Hvk). }
        have Hexo : ∀ X0, union_excl UL 𝔄l (ults_excl (hlist_set os i (Some (pctx_plug K X0)))) =
            pctx_excl (PUnionF UL tyl os i w K) (lty_xexcl X0).
        { intros X0. rewrite -(lty_excl_plug (PUnionF UL tyl os i w K)). done. }
        have Hpc' : upat_p (pset rs0 i (Some a')) = hcmap (λ _ oc, bool_decide (is_Some oc))
            (hmap (λ _ ol, match ol with Some lt => Some (lty_view lt κ m) | None => None end)
              (hlist_set os i (Some (pctx_plug K lt')))).
        { by rewrite (upat_p_pset_some _ _ _ a) Hpc !hmap_hlist_set !hcmap_hlist_set /=. }
        have Hvi : upat_p (pset rs0 i (Some a')) !! fin_to_nat i = Some true.
        { by rewrite Hpc' hcmap_lookup hmap_hlookup hlookup_hlist_set /=. }
        rewrite Hbl' Hvk' /view_union. iSplit; [done|].
        destruct (pctx_in_region K) eqn:Hreg0.
        * (* The hole is in the region of the union: its bytes in memory are those of the
             segment of the union in its chunks, they go into the bytes of the union. *)
          have Hreg : pctx_in_region K by rewrite Hreg0.
          destruct (pctx_hfits_valid K y ζm (fcode i ++ q) _ Hreg Hiny Hsw Htm Hyv)
            as (Hfit & Hbd & Hsl).
          rewrite -Hpm0 in Hfit Hsl.
          set n := syn_vbsize (pctx_get K y) in Hlfb Hbd Hsl Hxl.
          set ho := pctx_hole_offset K y in Hbd |- *.
          set o := (oi + ho)%nat.
          have Hlh : pctx_thin_ptr K (lty_size lt) y (l +ₗ oi) = l +ₗ o.
          { rewrite (pctx_thin_ptr_hoffset K _ y (l +ₗ oi) Hreg Hnend) shift_thin_ptr_assoc_nat
              -(pctx_hole_offset_hoffset K y Hnend). done. }
          have Hagu : ∀ π (j: nat) b, fb !! j = Some b → in_ranges chs (o + j) →
              bπ π !! (o + j)%nat = Some b.
          { intros π j b Hbj Hr.
            destruct (Hag π l chs bπ) as (k0 & Hk0 & Hag'); [apply Hrg; [done|]; by apply elem_of_list_here|].
            rewrite Hlh in Hk0. apply shift_thin_ptr_inj_nat in Hk0. subst k0. by apply Hag'. }
          set X' := filter (λ k0, ¬ (o ≤ k0 < o + length fb)%nat) X ++
            (if ults_vknown (hlist_set os i (Some (pctx_plug K lt))) then [] else seq o (length fb)).
          have HX' : ∀ k0, k0 ∉ X' → ¬ (o ≤ k0 < o + length fb)%nat → k0 ∉ X.
          { intros k0 Hk0 Hr HkX. apply Hk0, elem_of_app. left. by apply elem_of_list_filter. }
          have HXr : ults_vknown (hlist_set os i (Some (pctx_plug K lt))) = false →
              ∀ k0, (o ≤ k0 < o + length fb)%nat → k0 ∈ X'.
          { intros Hn k0 Hk0. apply elem_of_app. right. rewrite Hn. apply elem_of_seq. lia. }
          have Hlb : ∀ π, length (bπ π) = union_size UL 𝔄l by destruct Hpin as (? & _ & _).
          have Hob : (o + length fb ≤ union_size UL 𝔄l)%nat.
          { have := union_offset_bound UL 𝔄l i. rewrite Hvy in Hbd. rewrite /o Hlfb. lia. }
          have Hcov : ∀ π k0, in_ranges chs k0 → list_inserts o fb (bπ π) !! k0 = bπ π !! k0.
          { intros π k0 Hr. destruct (decide (o ≤ k0 < o + length fb)%nat) as [Hk0|Hk0];
              [|by rewrite list_lookup_inserts_out].
            have E : k0 = (o + (k0 - o))%nat by lia.
            rewrite list_lookup_inserts; [|lia|rewrite Hlb; lia].
            destruct (lookup_lt_is_Some_2 fb (k0 - o)) as [b Hbb]; [lia|]. rewrite Hbb.
            symmetry. rewrite E. apply Hagu; [done|by rewrite -E]. }
          have Hsc' : segs_change ((l, chs, bπ) :: segs) ((l, chs, λ π, list_inserts o fb (bπ π)) :: segs).
          { constructor; [|apply segs_change_refl]. split; [done|]. cbn [fst snd].
            intros k0 b Hr Hc π. rewrite Hcov //. }
          iExists X', (list_inserts o fb fbs), (λ π, list_inserts o fb (bπ π)). iSplit.
          { iPureIntro. split_and!; [|by rewrite length_inserts|done| | |
              by apply (union_msep_ext_i UL rs0 i a a')|by rewrite (upat_p_pset_some _ _ _ a)].
            - (* The bytes outside [X'] are not exclusive, if the fields are known. *)
              intros Hn k' Hk'. have Hn1 := Is_true_eq_true _ Hn.
              rewrite /X' Hn1 app_nil_r elem_of_list_filter in Hk'.
              destruct Hk' as [Hr Hk']. have Hk'' := Hnu Hn k' Hk'.
              have Hvf : lty_vknown (pctx_plug K lt) = true.
              { move: Hn1. rewrite /ults_vknown hcmap_hlist_set /=. intros Hn'.
                rewrite foldr_andb_true_iff Forall_lookup in Hn'.
                apply (Hn' (fin_to_nat i)). apply list_lookup_insert. rewrite length_hcmap.
                apply fin_to_nat_lt. }
              destruct (lty_vknown_plug_region K lt y Hreg Hiny (Is_true_eq_left _ Hvf)) as [Hvl _].
              rewrite Hexo in Hk''. rewrite Hexo (lty_xexcl_nil _ Hx').
              have Hxl' := Hxl Hvl.
              have Hfit' : pctx_ufit (PUnionF UL tyl os i w K) n.
              { split.
                - rewrite -(pctx_hole_offset_hoffset K y Hnend) -/ho. rewrite Hvy in Hbd. lia.
                - rewrite -Hsl. by apply (pctx_hfits_ufit K y ζm (fcode i ++ q)). }
              rewrite pctx_excl_hlen in Hk''.
              apply (elem_of_pctx_excl (PUnionF UL tyl os i w K) _ n Hreg Hnend Hfit' (Hxl' _))
                in Hk'' as [?|(j & Hj & Hkj)]; [done|].
              exfalso. apply Hr. rewrite Hkj /o /ho /= (pctx_hole_offset_hoffset _ _ Hnend).
              have := Hxl' _ j Hj. lia.
            - (* The pin of the union: the chunks are as they were. *)
              destruct Hpin as (Hb1 & Hb2 & Hb3). split_and!.
              + intros π. by rewrite length_inserts.
              + intros π. rewrite (union_fchunks_ext _ _ _ (bπ π)); [|by intros; apply Hcov].
                rewrite Hb2. symmetry. by apply prfn_uchunks_ext_i.
              + intros π k0 Hk0. destruct (decide (o ≤ k0 < o + length fb)%nat) as [Hr|Hr].
                * rewrite list_lookup_inserts; [|done|rewrite Hlb; lia].
                  rewrite list_lookup_inserts; [done|done|rewrite Hlen; lia].
                * rewrite !list_lookup_inserts_out //. apply Hb3. by apply HX'.
            - (* The new bytes are plain outside [X'], but in a field with cells. *)
              intros k' fb' Hfb' Hk' Hc. rewrite (upat_p_pset_some rs0 i a a') in Hup.
              destruct (decide (o ≤ k' < o + length fb)%nat) as [Hr|Hr].
              + destruct (ults_vknown (hlist_set os i (Some (pctx_plug K lt)))) eqn:Hn;
                  [|by exfalso; apply Hk', (HXr eq_refl)].
                rewrite list_lookup_inserts in Hfb'; [|done|rewrite Hlen; have := union_offset_bound UL 𝔄l i; rewrite /o /s in Hr |- *; lia].
                have Hvf : lty_vknown (pctx_plug K lt) = true.
                { move: Hn. rewrite /ults_vknown hcmap_hlist_set /=. intros Hn'.
                  rewrite foldr_andb_true_iff Forall_lookup in Hn'.
                  apply (Hn' (fin_to_nat i)). apply list_lookup_insert. rewrite length_hcmap.
                  apply fin_to_nat_lt. }
                destruct (lty_vknown_plug_region K lt y Hreg Hiny (Is_true_eq_left _ Hvf)) as [Hvl Hnc'].
                apply (Hpl Hvl); [|by eapply elem_of_list_lookup_2].
                apply Hnc', syn_nocellv_of. destruct (decide (syn_nocell (𝔄l !!ₗ i))) as [Ec|Ec]; [done|].
                exfalso. apply (Hc i Hvi Ec). rewrite /o /s in Hr |- *. lia.
              + apply (Hup k' fb'); [|by apply HX'|done].
                destruct (decide (k' < o)%nat).
                * by rewrite list_lookup_inserts_lt in Hfb'.
                * rewrite list_lookup_inserts_ge in Hfb'; [done|lia]. }
          iSplitR; [|iSplitR].
          { (* The guard of the bytes outside [X']: the bytes of the hole from [Gfb], the
               others from the guard of the union. *)
            rewrite /ubytes_out. iApply (guards_big_sepL_mfp _ _ _ _ (λ k _ k', k' = l +ₗ k)).
            { intros k' fb' _. case_decide; [apply mfp_pers; apply _|apply mfp_gfb]. }
            { intros i' j ?? k' Hij _ _ -> Heq. apply shift_thin_ptr_inj in Heq. lia. }
            iApply big_sepL_intro. iIntros "!>" (k' fb' Hfb'). case_decide as Hk'; [iApply guards_true|].
            destruct (decide (o ≤ k' < o + length fb)%nat) as [Hr|Hr].
            - rewrite list_lookup_inserts in Hfb'; [|done|rewrite Hlen; have := union_offset_bound UL 𝔄l i; rewrite /o /s in Hr |- *; lia].
              iEval (rewrite pctx_slft_region //) in "Gfb".
              iDestruct (gfbytes_grd_gfb _ _ _ _ _ (k' - o) with "Gfb") as "G"; [done|].
              iEval (rewrite (pctx_thin_ptr_hoffset K _ y (l +ₗ oi) Hreg Hnend) !shift_thin_ptr_assoc_nat
                -(pctx_hole_offset_hoffset K y Hnend) -/ho
                (_: (oi + (ho + (k' - o)))%nat = k'); [|rewrite /o in Hr; lia]) in "G".
              iApply (guards_transitive_right with "[] G"). iApply llftl_intersect_incl_l.
            - have Hfb0 : fbs !! k' = Some fb'.
              { destruct (decide (k' < o)%nat).
                - by rewrite list_lookup_inserts_lt in Hfb'.
                - rewrite list_lookup_inserts_ge in Hfb'; [done|lia]. }
              iApply (lguards_weaken_later _ _ _ (g + 1)); [lia|].
              iApply (ubytes_out_grd_gfb with "G1"); [done|]. by apply HX'. }
          { (* The byte facts of the fields: those of the field [i] with the bytes of the hole
               ([GBf]), the other fields that may embed cells are apart from it. *)
            iAssert (@[κ ⊓ ults_blft (hlist_set os i (Some (pctx_plug K lt)))] &&{↑NllftG; gn+1}&&>
              lty_bfacts lt' r' fb)%I as "#GBf'".
            { iEval (rewrite pctx_slft_region //) in "GBf".
              iApply (guards_transitive_right with "[] GBf"). iApply llftl_intersect_incl_l. }
            iDestruct (lguards_weaken_later _ _ _ _ (gn + 1) with "GB") as "GB'"; [lia|].
            iApply (guards_pers_and_wand with "GB' GBf'"). iIntros "!> #B #Bf".
            iDestruct (ubfacts_lookup _ _ _ _ i with "B") as "Bi".
            have Hsi : (oi + s ≤ length fbs)%nat.
            { rewrite Hlen. apply union_offset_bound. }
            iApply (ubfacts_change _ _ _ _ _ i with "B [Bi]").
            - intros j Hne. by rewrite !hmap_hlookup !hlookup_hlist_set_ne //
                !(pset_lookup_ne (F:=λ 𝔅, option (prfn 𝔅))).
            - intros j Hne Hnc0 [rj Hrj]. apply list_slice_inserts_out.
              rewrite (pset_lookup_ne (F:=λ 𝔅, option (prfn 𝔅))) // in Hrj.
              have Hvj : upat_p (pset rs0 i (Some a)) !! fin_to_nat j = Some true.
              { apply upat_p_lookup_true. rewrite (pset_lookup_ne (F:=λ 𝔅, option (prfn 𝔅))) //;
                by eexists. }
              have Hvi0 : upat_p (pset rs0 i (Some a)) !! fin_to_nat i = Some true.
              { apply upat_p_lookup_true. rewrite (pset_lookup (F:=λ 𝔅, option (prfn 𝔅))).
                by eexists. }
              have := Hap j i Hne Hvj Hvi0 (Is_true_false_2 _ Hnc0). rewrite Hvy in Hbd.
              rewrite /o /oi /s in Hbd |- *. lia.
            - rewrite /ubentry !hmap_hlookup !hlookup_hlist_set /=
                !(pset_lookup (F:=λ 𝔅, option (prfn 𝔅))).
              destruct (syn_nocell _) eqn:Hnc0; [done|].
              destruct Huk0 as [Hnc1|[Hr1|Hu1]]; [by destruct Hnc1|discriminate|].
              rewrite /o list_slice_inserts_in; [|done|rewrite Hlfb; rewrite Hvy in Hbd; lia].
              iApply (lty_bfacts_plug_iset with "Bi Bf"); [done..|].
              rewrite /list_slice length_take length_drop Hvy. rewrite /oi /s in Hsi. lia. }
          iApply ("Vsc" with "[%] [%] [Cl V']"); [exact Hsc'|lia|].
          iApply (lty_view_segs_mono _ _ _ ((l, chs, bπ) :: segs) _ _ _ dn gn with "[Cl V']");
            [exact Hsc'|done|done|].
          iApply ("Cl" with "[//] [//] [//] [//] [//] [%] [//] [//] [//] [//] [//] Gfb GBf V'"); lia.
        * (* The hole is below a pointer: the union is as it was. *)
          have Hex : ults_excl (hlist_set os i (Some (pctx_plug K lt'))) =
              ults_excl (hlist_set os i (Some (pctx_plug K lt))).
          { rewrite /ults_excl !hcmap_hlist_set /= !lty_excl_plug.
            by rewrite (pctx_excl_noreg K (lty_xexcl lt') (lty_xexcl lt)). }
          rewrite Hex. iExists X, fbs, bπ. iSplit.
          { iPureIntro. split_and!; try done.
            - destruct Hpin as (Hb1 & Hb2 & Hb3). split_and!; [done| |done].
              intros π. rewrite Hb2. symmetry. by apply prfn_uchunks_ext_i.
            - by rewrite (upat_p_pset_some _ _ _ a).
            - by apply (union_msep_ext_i UL rs0 i a a').
            - by rewrite (upat_p_pset_some _ _ _ a). }
          iSplitR; [iApply (lguards_weaken_later with "G1"); lia|].
          iSplitR.
          { iApply (lguards_weaken_later _ _ _ (g + 1)); [lia|].
            iApply (guards_pers_wand with "GB"). iIntros "!> #B".
            iDestruct (ubfacts_lookup _ _ _ _ i with "B") as "Bi".
            iApply (ubfacts_change _ _ _ _ _ i with "B [Bi]").
            -- intros j Hne. by rewrite !hmap_hlookup !hlookup_hlist_set_ne //
                 !(pset_lookup_ne (F:=λ 𝔅, option (prfn 𝔅))).
            -- done.
            -- rewrite /ubentry !hmap_hlookup !hlookup_hlist_set /=
                 !(pset_lookup (F:=λ 𝔅, option (prfn 𝔅))).
               destruct (syn_nocell _); [done|]. by iApply lty_bfacts_plug_noreg_same. }
          iApply ("Vsc" with "[%] [%] [Cl V']"); [apply segs_change_refl|lia|].
          iApply ("Cl" with "[//] [//] [//] [//] [//] [%] [//] [//] [//] [//] [//] Gfb GBf V'"); lia.
    - (* A part seen as an array: the view of its array. *)
      rewrite /asarray_node. destruct (decide (length x = ka)) as [Hl|Hl]; last first.
      { rewrite /arr_rfn decide_False //. iDestruct "V" as "[[_ %H] _]". iExFalso. iPureIntro. apply Hl.
        rewrite -(length_fmap (λ y, inl (PlaceIn y) : prfn Aa) x) -H. apply length_arr_split. }
      iDestruct "V" as "[[%Hk0 _] V]".
      rewrite arr_rfn_len // arr_join_split; [|apply lty_rshape_array|by intros|by apply pctx_rfn_lshape].
      iDestruct (IH with "GR V") as (dh gh segsh) "(% & Vh & Gs & Cl)"; [done..|].
      iExists dh, gh, segsh. iFrame "Vh". iSplit; [iPureIntro; naive_solver|].
      iSplitL "Gs"; [iFrame "Gs"; iPureIntro; naive_solver|]. iSplit; [|iSplit].
      + iDestruct "Cl" as "[Cl _]".
        iIntros (lt' p' r' dh' gh' dn gn Hsz Hf Hb Hpm Hlsh' Hle Heq) "V'".
        rewrite arr_rfn_len // arr_join_split; [|apply lty_rshape_array|by intros|by apply pctx_rfn_lshape].
        iSplit; [done|]. iApply ("Cl" with "[//] [//] [//] [//] [//] [%] [//] V'"); lia.
      + iDestruct "Cl" as "[_ [Cl _]]".
        iIntros (lt' p' r' dh' gh' dn gn fb segs' Hsc Hsz Hf Hb Hpm Hlsh' Hle Hbok Hnc Hpm0 Hval) "#Gfb #GBf V'".
        have Hl' : length (array_to_list (pctx_bset K (parray_set ka wa x) 0 fb)) = ka.
        { by rewrite length_array_to_list. }
        rewrite arr_rfn_len // parray_set_array_to_list arr_join_split;
          [|apply lty_rshape_array|by intros|by apply pctx_rfn_lshape].
        iSplit; [done|]. iApply ("Cl" with "[//] [//] [//] [//] [//] [//] [%] [//] [//] [//] [%] Gfb GBf V'"); [lia|].
        simpl in Hval |- *. by rewrite syn_bsize_array -Hl.
      + iDestruct "Cl" as "[_ [_ Cl]]".
        iIntros (lt' p' r' dh' gh' dn gn fb Hsz Hf Hb Hpm Hlsh' Hle Hiok Huk Hag Hpm0 Hval) "#Gfb #GBf V'".
        rewrite arr_rfn_len // arr_join_split; [|apply lty_rshape_array|by intros|by apply pctx_rfn_lshape].
        iSplit; [done|]. iApply ("Cl" with "[//] [//] [//] [//] [//] [%] [//] [//] [//] [//] [%] Gfb GBf V'"); [lia|].
        simpl in Hval |- *. by rewrite syn_bsize_array -Hl.
    - (* The focused element of a slice. *)
      iDestruct (sliceat_node_acc _ _ _ _ _ _ wS with "V") as "([%Hok %Hk] & Vk & Clk)".
      iDestruct (IH with "GR Vk") as (dh gh segsh) "(% & Vh & Gs & Cl)"; [done..|].
      iExists dh, gh, segsh. iFrame "Vh". iSplit; [iPureIntro; naive_solver|].
      iSplitL "Gs"; [iFrame "Gs"; iPureIntro; naive_solver|].
      have Hv : ptr_valid_range l (syn_vbsize (𝔄:=sliceₛ 𝔄s) x) →
          ptr_valid_range (l +ₗ (px_len pxS 0 * syn_bsize 𝔄s)%nat) (syn_vbsize (nth (px_len pxS 0) x wS)).
      { intros Hval. simpl in Hval.
        have Hv : ptr_valid_range (l +ₗ (px_len pxS 0 * syn_bsize 𝔄s)%nat) (syn_bsize 𝔄s).
        { eapply ptr_valid_range_shift; [exact Hval|]. nia. }
        rewrite syn_vbsize_sized; [exact Hv|]. exact (ptr_valid_range_sized _ _ Hv). }
      iSplit; [|iSplit].
      + iDestruct "Cl" as "[Cl _]".
        iIntros (lt' p' r' dh' gh' dn gn Hsz Hf Hb Hpm Hlsh' Hle Heq) "V'".
        iApply ("Clk" $! _ _ _ _ _ _ (nth (px_len pxS 0) x wS) with "[%] [%] [Cl V']").
        * intros e tid' l'. apply lty_view_depth_mono; lia.
        * by rewrite list_insert_nth_id.
        * iApply ("Cl" with "[//] [//] [//] [//] [//] [%] [//] V'"); lia.
      + iDestruct "Cl" as "[_ [Cl _]]".
        iIntros (lt' p' r' dh' gh' dn gn fb segs' Hsc Hsz Hf Hb Hpm Hlsh' Hle Hbok Hnc Hpm0 Hval) "#Gfb #GBf V'".
        iApply ("Clk" with "[%] [%] [Cl V']").
        * intros e tid' l'. apply lty_view_segs_mono; [done|lia|lia].
        * done.
        * iApply ("Cl" with "[//] [//] [//] [//] [//] [//] [%] [//] [//] [//] [%] Gfb GBf V'"); [lia|].
          by apply Hv.
      + iDestruct "Cl" as "[_ [_ Cl]]".
        iIntros (lt' p' r' dh' gh' dn gn fb Hsz Hf Hb Hpm Hlsh' Hle Hiok Huk Hag Hpm0 Hval) "#Gfb #GBf V'".
        iApply ("Clk" $! _ _ _ _ _ _ (nth (px_len pxS 0) x wS) with "[%] [%] [Cl V']").
        * intros e tid' l'. apply lty_view_depth_mono; lia.
        * by rewrite list_insert_nth_id.
        * iApply ("Cl" with "[//] [//] [//] [//] [//] [%] [//] [//] [//] [//] [%] Gfb GBf V'"); [lia|].
          by apply Hv.
  Qed.

  (** [view_pctx_acc_gen] with closers at a hole of the same [lty_tokleafb] at the whole
      referent of a unique borrow. *)
  Lemma view_pctx_acc {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxSwf K} κ (lt: lty 𝔅) m segs p r x ζm q
      d g tid l (R: iProp Σ) :
    prfn_lshape lt r → prfn_pmeta r = syn_pmeta (pctx_get K x) →
    (R &&{↑NllftG}&&> @[pctx_lft' K κ]) -∗
    lty_view (pctx_plug K lt) κ m segs (pctx_pat K p) (pctx_rfn K x ζm q r) d g tid l -∗
    ∃ dh gh segsh, ⌜dh + pctx_dlev K ≤ d ∧ gh ≤ g ∧ pctx_in K x ∧
        (pctx_in_region K → ∀ s, s ∈ segs → s ∈ segsh)⌝ ∗
      lty_view lt (pctx_slft K κ) (pctx_hmode K m) segsh p r dh gh tid
        (pctx_thin_ptr K (lty_size lt) x l) ∗
      pctx_sguards K (lty_size lt) (g + 1) R x l ∗
      ((∀ (lt': lty 𝔅) p' r' dh' gh' dn gn,
         ⌜lty_size lt' = lty_size lt⌝ -∗ ⌜lty_fold lt' = lty_fold lt⌝ -∗
         ⌜pctx_uend K = None ∨ lty_tokleafb lt' = lty_tokleafb lt⌝ -∗ ⌜prfn_pmeta r' = prfn_pmeta r⌝ -∗ ⌜prfn_lshape lt' r'⌝ -∗
         ⌜d ≤ dn ∧ g ≤ gn ∧ dh' + pctx_dlev K ≤ dn ∧ gh' ≤ gn⌝ -∗
         ⌜pctx_unode K = false ∨ hole_vsame lt lt' r r'⌝ -∗
         lty_view lt' (pctx_slft K κ) (pctx_hmode K m) segsh p' r' dh' gh' tid
           (pctx_thin_ptr K (lty_size lt) x l) -∗
         lty_view (pctx_plug K lt') κ m segs (pctx_pat K p') (pctx_rfn K x ζm q r') dn gn tid l) ∧
       (∀ (lt': lty 𝔅) p' r' dh' gh' dn gn fb segs',
         ⌜segs_change segs segs'⌝ -∗
         ⌜lty_size lt' = lty_size lt⌝ -∗ ⌜lty_fold lt' = lty_fold lt⌝ -∗
         ⌜pctx_uend K = None ∨ lty_tokleafb lt' = lty_tokleafb lt⌝ -∗ ⌜prfn_pmeta r' = prfn_pmeta r⌝ -∗ ⌜prfn_lshape lt' r'⌝ -∗
         ⌜d ≤ dn ∧ g ≤ gn ∧ dh' + pctx_dlev K ≤ dn ∧ gh' ≤ gn⌝ -∗
         ⌜hole_bok lt lt' r r' (syn_vbsize (pctx_get K x)) fb⌝ -∗
         ⌜hole_nconst r (length fb)⌝ -∗
         ⌜prfn_pmeta r = syn_pmeta (pctx_get K x)⌝ -∗ ⌜ptr_valid_range l (syn_vbsize x)⌝ -∗
         (@[pctx_slft K κ] &&{↑NllftG; gn+1}&&> gfbytes (pctx_thin_ptr K (lty_size lt) x l) fb) -∗
         (@[pctx_slft K κ] &&{↑NllftG; gn+1}&&> lty_bfacts lt' r' fb) -∗
         (∀ sh, lty_view lt' (pctx_slft K κ) (pctx_hmode K m) sh p' r' dh' gh' tid
           (pctx_thin_ptr K (lty_size lt) x l)) -∗
         lty_view (pctx_plug K lt') κ m segs' (pctx_pat K p') (pctx_rfn K (pctx_bset K x 0 fb) ζm q r')
           dn gn tid l) ∧
       (∀ (lt': lty 𝔅) p' r' dh' gh' dn gn fb,
         ⌜lty_size lt' = lty_size lt⌝ -∗ ⌜lty_fold lt' = lty_fold lt⌝ -∗
         ⌜pctx_uend K = None ∨ lty_tokleafb lt' = lty_tokleafb lt⌝ -∗ ⌜prfn_pmeta r' = prfn_pmeta r⌝ -∗ ⌜prfn_lshape lt' r'⌝ -∗
         ⌜d ≤ dn ∧ g ≤ gn ∧ dh' + pctx_dlev K ≤ dn ∧ gh' ≤ gn⌝ -∗
         ⌜hole_iok lt lt' r r' (syn_vbsize (pctx_get K x)) fb⌝ -∗
         ⌜pctx_uiok K⌝ -∗
         ⌜∀ π, segs_agree segsh (pctx_thin_ptr K (lty_size lt) x l) fb π⌝ -∗
         ⌜prfn_pmeta r = syn_pmeta (pctx_get K x)⌝ -∗ ⌜ptr_valid_range l (syn_vbsize x)⌝ -∗
         (@[pctx_slft K κ] &&{↑NllftG; gn+1}&&> gfbytes (pctx_thin_ptr K (lty_size lt) x l) fb) -∗
         (@[pctx_slft K κ] &&{↑NllftG; gn+1}&&> lty_bfacts lt' r' fb) -∗
         lty_view lt' (pctx_slft K κ) (pctx_hmode K m) segsh p' r' dh' gh' tid
           (pctx_thin_ptr K (lty_size lt) x l) -∗
         lty_view (pctx_plug K lt') κ m segs (pctx_pat K p') (pctx_rfn K x ζm q r') dn gn tid l)).
  Proof.
    iIntros (Hlsh Hpmx) "GR V".
    iDestruct (view_pctx_acc_gen with "GR V") as (dh gh segsh) "((% & % & % & _ & %) & Vh & Gs & Cl)"; [done..|].
    iExists dh, gh, segsh. iFrame "Vh Gs". iSplit; [iPureIntro; by split_and!|]. iSplit; [|iSplit].
    - iDestruct "Cl" as "[Cl _]". iIntros (lt' p' r' dh' gh' dn gn Hsz Hf Hb).
      iApply ("Cl" with "[//] [//] [%]"). destruct Hb as [?|Hb]; [by left|right; by rewrite Hb].
    - iDestruct "Cl" as "[_ [Cl _]]". iIntros (lt' p' r' dh' gh' dn gn fb segs' Hsc Hsz Hf Hb).
      iApply ("Cl" with "[//] [//] [//] [%]"). destruct Hb as [?|Hb]; [by left|right; by rewrite Hb].
    - iDestruct "Cl" as "[_ [_ Cl]]". iIntros (lt' p' r' dh' gh' dn gn fb Hsz Hf Hb).
      iApply ("Cl" with "[//] [//] [%]"). destruct Hb as [?|Hb]; [by left|right; by rewrite Hb].
  Qed.

  (** No opened node in a view ([lty_view] of [OpenedLty] is [False]), by an access with the
      lifetime token itself as the guard. *)
  Lemma view_pctx_no_opened {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxSwf K} κ (lt: lty 𝔅) m segs p r
      x ζm q d g tid l :
    prfn_lshape lt r → prfn_pmeta r = syn_pmeta (pctx_get K x) →
    lty_view (pctx_plug K lt) κ m segs (pctx_pat K p) (pctx_rfn K x ζm q r) d g tid l ⊢
    lty_view (pctx_plug K lt) κ m segs (pctx_pat K p) (pctx_rfn K x ζm q r) d g tid l ∗
    ⌜pctx_no_opened K⌝.
  Proof.
    intros Hlsh Hpmx. apply bi.persistent_entails_r; [apply _|]. iIntros "V".
    iDestruct (view_pctx_acc_gen K κ lt m segs p r x ζm q d g tid l (@[pctx_lft' K κ]) with "[] V")
      as (dh gh segsh) "((_ & _ & _ & % & _) & _)"; [done|done|iApply guards_refl|done].
  Qed.

  (** No opened node in the view of a shared reference in a view. *)
  Lemma view_pctx_shr_no_opened {ℭ 𝔅 𝔄} (K1: pctx (at_thin_ptrₛ 𝔅) 𝔄) `{!PctxNoShr K1} `{!PctxSwf K1}
      κ κ' (K2: pctx ℭ 𝔅) (lt: lty ℭ) m segs z ζm q d g tid l :
    lty_view (pctx_plug K1 (ShrLty (pctx_plug K2 lt) κ')) κ m segs (pctx_pat K1 PatLeaf)
      (pctx_rfn K1 z ζm q (inl (PlaceIn (pctx_get K1 z)))) d g tid l ⊢
    lty_view (pctx_plug K1 (ShrLty (pctx_plug K2 lt) κ')) κ m segs (pctx_pat K1 PatLeaf)
      (pctx_rfn K1 z ζm q (inl (PlaceIn (pctx_get K1 z)))) d g tid l ∗
    ⌜pctx_no_opened K1 ∧ pctx_no_opened K2⌝.
  Proof.
    apply bi.persistent_entails_r; [apply _|]. iIntros "V".
    iDestruct (view_pctx_acc_gen K1 κ (ShrLty (pctx_plug K2 lt) κ') m segs PatLeaf
      (inl (PlaceIn (pctx_get K1 z))) z ζm q d g tid l (@[pctx_lft' K1 κ]) with "[] V")
      as (dh gh segsh) "((_ & _ & _ & % & _) & Vh & _)"; [solve_lshape|by rewrite prfn_pmeta_inl|iApply guards_refl|].
    iDestruct "Vh" as "[_ %Hvin]". iPureIntro. split; [done|].
    simpl in Hvin. apply lty_vin_plug in Hvin as (Hvin & _). by eapply pctx_vin_no_opened.
  Qed.

  (** The location of the hole of a view (with [K] below no shared reference) is valid, if
      the root's is: a pointer step gives the validity of its pointee ([view_own]: [oroot_ok];
      [view_uniq]: [ty_vvalid]), and the other steps stay within the range of their node. *)
  Lemma view_pctx_valid_pure {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxSwf K} κ (lt: lty 𝔅) m segs p r
      x ζm q d g tid l :
    syn_sized 𝔅 → prfn_lshape lt r → ptr_valid_range l (syn_vbsize x) →
    lty_view (pctx_plug K lt) κ m segs (pctx_pat K p) (pctx_rfn K x ζm q r) d g tid l ⊢
    ⌜pctx_in K x → ptr_valid_range (pctx_thin_ptr K (syn_bsize 𝔅) x l) (syn_bsize 𝔅)⌝.
  Proof.
    rename select (PctxNoShr K) into HK. rewrite /PctxNoShr in HK.
    rename select (PctxSwf K) into HW. destruct HW as [Hsw Htm]. intros Hsz Hlsh.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la Lay u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l EL tyl i w K IH|
      𝔅 𝔄' κ' K IH|𝔅 𝔄' κ' K IH| |𝔅 𝔄s K IH r0 px|𝔅 𝔄s l0 K IH px|𝔅 𝔄s w K IH|
      𝔅 𝔄s n Hn ty K IH|𝔅 𝔄l UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s ltS0 pxS wS K IH] in HK, Hsw, Htm, Hsz, κ, lt, m, segs, p, r, Hlsh, x, q, d, g, l |- *;
      simpl; simpl in HK, Hsw, Htm; try (match type of Htm with pctx_nend _ ∧ _ => destruct Htm as [Hnend Htm] end); try done; iIntros (Hl) "V"; try by iDestruct "V" as "[]".
    - iPureIntro. intros _. by rewrite syn_vbsize_sized in Hl.
    - destruct Htm as [Htp Htm].
      have Ho : ∀ pm, struct_goffsets Lay u (𝔄lb ++ 𝔄f :: 𝔄la) pm !! length 𝔄lb =
          Some (struct_goffset Lay u (𝔄lb ++ 𝔄f :: 𝔄la) pm (length 𝔄lb)).
      { intros. apply struct_goffset_lookup. rewrite length_app /=. lia. }
      rewrite /view_struct hmap_app fields_node_field; [|by rewrite length_hcmap|apply Ho].
      iDestruct "V" as "[(_ & V & _) _]".
      have Hpmg : prfn_pmeta (pctx_rfn (GPField Lay u lb K la) x ζm q r) = syn_pmeta x.
      { apply pctx_rfn_pmeta_get; [done|by split|]. by rewrite prfn_pmeta_sized // syn_pmeta_sized. }
      simpl in Hpmg. rewrite Hpmg.
      iApply (IH with "V"); [done..|]. by apply struct_field_vbound.
    - rewrite /view_own. iDestruct "V" as "(_ & _ & %Hok & _ & _ & V)".
      have Hpm : prfn_pmeta (pctx_rfn K x.2 ζm (false :: q) r) = syn_pmeta x.2.
      { rewrite pctx_rfn_rpmeta //. apply pctx_rpmeta_get.
        rewrite prfn_pmeta_sized // syn_pmeta_sized //. }
      have Hok' := proj1 (oroot_ok_pmeta _ x.2 _ Hpm) Hok.
      iApply (IH with "V"); [done..|]. exact (proj1 Hok').
    - rewrite /psum_proj_or. destruct (psum_proj i x) as [y|] eqn:Hy; last first.
      { iPureIntro. simpl. by intros []. }
      rewrite /view_sum /prfn_sum psum_proj_pinj.
      iDestruct "V" as "(_ & V)".
      iDestruct (IH with "V") as %H; [done..| |].
      { have Hl' : ptr_valid_range (l +ₗ enum_offset EL 𝔄l i) (syn_bsize (𝔄l !!ₗ i)).
        { eapply ptr_valid_range_shift; [done|]. apply enum_offset_bound. }
        rewrite syn_vbsize_sized; [done|]. by eapply ptr_valid_range_sized. }
      iPureIntro. exact H.
    - rewrite /view_uniq. iDestruct "V" as "(%Hvv & _ & _ & _ & %d' & %g' & _ & V & _)".
      apply ty_vvalid_vbsize in Hvv.
      iApply (IH with "V"); [done..|].
      erewrite syn_vbsize_pmeta; [exact Hvv|].
      rewrite -/(prfn_pmeta _) pctx_rfn_rpmeta //. symmetry. apply pctx_rpmeta_get.
      rewrite prfn_pmeta_sized // syn_pmeta_sized //.
    - destruct Hsw as (Hs & Hsh & Hsw). have Hw := Hsw.
      iDestruct (concat_node_pctx_l K r0 px _ _ _ x ζm q r d g tid l Hs Hw Hsh with "V")
        as "(%Hp & V & _)".
      iIntros (Hin). destruct Hin as (_ & Hk & _ & _ & Hin).
      iDestruct (IH with "V") as %H; [done..| |].
      { eapply ptr_valid_range_le; [exact Hl|]. simpl.
        rewrite length_take_le //. by apply Nat.mul_le_mono_r. }
      iPureIntro. by apply H.
    - destruct Hsw as (Hsh & Hs & Hsw). have Hw := Hsw.
      iDestruct (concat_node_pctx_r l0 K px _ _ _ x ζm q r d g tid l Hs Hw Hsh with "V")
        as "(%Hp & _ & V)".
      iIntros (Hin). destruct Hin as (_ & Hk & _ & _ & Hin).
      iDestruct (IH with "V") as %H; [done..| |].
      { eapply ptr_valid_range_shift; [exact Hl|]. simpl.
        rewrite length_drop -Nat.mul_add_distr_r.
        apply Nat.mul_le_mono_r. apply (le_add_sub_le _ _ Hk). }
      iPureIntro. by apply H.
    - rewrite /array_node /elems_node. destruct x as [|x0 [|x1 xs]]; simpl;
        [by iDestruct "V" as "[% _]"| |by iDestruct "V" as "[% _]"].
      rewrite /pat_nth /= shift_thin_ptr_0_nat. iDestruct "V" as "[_ [V _]]".
      iIntros ([_ Hin]). iDestruct (IH with "V") as %H; [done..| |].
      { simpl in Hl. rewrite Nat.add_0_r in Hl. rewrite syn_vbsize_sized; [done|]. by eapply ptr_valid_range_sized. }
      iPureIntro. by apply H.
    - destruct Hsw as (Hs & Hsw). have Hw := Hsw.
      rewrite !parray_to_list_set; [|by rewrite (length_pctx_rfn K) // length_array_to_list..].
      rewrite -!(pctx_rfn_sstep K) //.
      iDestruct "V" as "[V _]".
      iIntros ([_ Hin]). iDestruct (IH with "V") as %H; [done..| |].
      { simpl. by rewrite length_array_to_list -syn_bsize_array. }
      iPureIntro. by apply H.
    - case_decide as Hpx; last first.
      { by rewrite /prfn_dummy /view_union. }
      destruct (uf_pat_lookup _ _ _ Hpx) as [y Hy].
      rewrite /union_get Hy.
      have Hl' : ptr_valid_range (l +ₗ union_offset UL 𝔄l i) (syn_vbsize y).
      { rewrite syn_vbsize_sized; [|eapply ptr_valid_range_sized].
        all: eapply ptr_valid_range_shift; [done|]; apply union_offset_bound. }
      have Hpi : ∀ p0, pat_nth (PatStruct (<[fin_to_nat i:=pctx_pat K p0]> (usib_pats os))) i
          = pctx_pat K p0.
      { intros p0. rewrite /pat_nth /= list_lookup_insert //. rewrite /usib_pats length_hcmap.
        apply fin_to_nat_lt. }
      have Hin : i ∈ finite.fin_enum (length 𝔄l).
      { change (finite.fin_enum (length 𝔄l)) with (finite.enum (fin (length 𝔄l))).
        apply finite.elem_of_enum. }
      apply elem_of_list_lookup in Hin as [k Hk].
      (* The view of the field [i], among the views of the valid fields. *)
      iAssert (∃ s, lty_view (pctx_plug K lt) κ m s (pctx_pat K p) (pctx_rfn K y ζm (fcode i ++ q) r)
        d g tid (l +ₗ union_offset UL 𝔄l i))%I with "[V]" as (s) "Vi".
      { rewrite /view_union. iDestruct "V" as (Hpc X fbs bπ Hf) "(_ & _ & Vs)".
        iDestruct (big_sepL_delete with "Vs") as "[Vi _]"; [exact Hk|].
        iEval (rewrite hmap_hlookup hlookup_hlist_set (pset_lookup (F:=λ 𝔅, option (prfn 𝔅))) /= Hpi)
          in "Vi". by iExists _. }
      iIntros ([_ Hin]). iDestruct (IH with "Vi") as %H; [done..|]. iPureIntro. by apply H.
    - rewrite /asarray_node. destruct (decide (length x = ka)) as [Hl'|Hl']; last first.
      { rewrite /arr_rfn decide_False //. iDestruct "V" as "[[_ %H] _]". iExFalso. iPureIntro. apply Hl'.
        rewrite -(length_fmap (λ y, inl (PlaceIn y) : prfn Aa) x) -H. apply length_arr_split. }
      iDestruct "V" as "[[%Hk0 _] V]".
      rewrite arr_rfn_len // arr_join_split; [|apply lty_rshape_array|by intros|by apply pctx_rfn_lshape].
      iIntros ([Hk Hin]). iDestruct (IH with "V") as %H; [done..| |].
      { simpl in Hl |- *. by rewrite syn_bsize_array -Hk. }
      iPureIntro. by apply H.
    - iDestruct (sliceat_node_at _ _ _ _ _ _ wS with "V") as "[[%Hok %Hk] V]". rewrite /pat_nth /=.
      iIntros ((_ & _ & Hin)). iDestruct (IH with "V") as %H; [done..| |].
      { have Hv : ptr_valid_range (l +ₗ (px_len pxS 0 * syn_bsize 𝔄s)%nat) (syn_bsize 𝔄s).
        { eapply ptr_valid_range_shift; [exact Hl|]. simpl.
          rewrite -Nat.mul_succ_l. apply Nat.mul_le_mono_r. exact Hk. }
        rewrite syn_vbsize_sized; [exact Hv|]. exact (ptr_valid_range_sized _ _ Hv). }
      iPureIntro. by apply H.
  Qed.

  Lemma view_pctx_valid {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxSwf K} κ (lt: lty 𝔅) m segs p r
      x ζm q d g tid l :
    syn_sized 𝔅 → prfn_lshape lt r → ptr_valid_range l (syn_vbsize x) →
    lty_view (pctx_plug K lt) κ m segs (pctx_pat K p) (pctx_rfn K x ζm q r) d g tid l ⊢
    lty_view (pctx_plug K lt) κ m segs (pctx_pat K p) (pctx_rfn K x ζm q r) d g tid l ∗
    ⌜pctx_in K x → ptr_valid_range (pctx_thin_ptr K (syn_bsize 𝔅) x l) (syn_bsize 𝔅)⌝.
  Proof. intros. apply bi.persistent_entails_r; [apply _|]. by apply view_pctx_valid_pure. Qed.
End view_acc.

(** * Readable leaves *)

(** * The shared view of a struct *)

Section shr_view_struct.
  Context `{!typeG Σ}.

  (** The shared views of the fields of a struct, at the offsets [offsets]. *)
  Fixpoint fields_shr_view (κ: lft) {𝔄l} (tyl: typel 𝔄l) (offsets: list nat) (d g: nat)
      (tid: thread_id) (l: thin_ptr) {struct tyl} : plist (~~) 𝔄l → iProp Σ :=
    match tyl in hlist _ 𝔄l return plist (~~) 𝔄l → iProp Σ with
    | +[] => λ _, True
    | ty +:: tyl' => λ xs,
        match offsets with
        | o :: offsets' => shr_view κ ty (phd xs) d g tid (l +ₗ o) ∗
            fields_shr_view κ tyl' offsets' d g tid l (ptl xs)
        | [] => False
        end
    end%I.

  Global Instance fields_shr_view_persistent κ {𝔄l} (tyl: typel 𝔄l) offsets d g tid l xs :
    Persistent (fields_shr_view κ tyl offsets d g tid l xs).
  Proof. revert offsets xs. induction tyl; intros [|??] ?; apply _. Qed.

  Lemma fields_shr_view_split κ {𝔄l} (tyl: typel 𝔄l) offsets d g tid l xs :
    forallb syn_sized 𝔄l →
    fields_shr_view κ tyl offsets d g tid l xs ⊣⊢
      fields_frz_grd (llft_alive κ) (↑NllftG) (g+1) l offsets tyl xs ∗
      (fields_ty tyl).(ty_shr) κ xs d g tid.
  Proof.
    revert offsets xs. induction tyl as [|𝔄 𝔄l ty tyl IH]; intros offsets xs Hs; simpl.
    { iSplit; [by iIntros|by iIntros]. }
    move: Hs => /andb_True [Hs1 Hs2]. have ? : Sized 𝔄 := Hs1.
    destruct offsets as [|o offsets]; [iSplit; [by iIntros|by iIntros "[[] _]"]|].
    rewrite shr_view_sized IH //. iSplit.
    - iIntros "[(B & S) (Bs & Ss)]". iFrame.
    - iIntros "[[B Bs] [S Ss]]". iFrame.
  Qed.

  (** The shared view of a struct (whose fields are sized) is that of its fields and a guard of
      its padding. *)
  Lemma shr_view_struct κ {𝔄l} L (tyl: typel 𝔄l) xs d g tid l :
    forallb syn_sized 𝔄l →
    shr_view κ (struct_ty L tyl) xs d g tid l ⊣⊢
      fields_shr_view κ tyl (struct_offsets L 𝔄l) d g tid l xs ∗
      ⌜ptr_valid_range l (struct_size L 𝔄l)⌝ ∗
      ∃ bs, @[κ] &&{↑NllftG; g+1}&&> struct_vpad_at L false 𝔄l (syn_pmeta xs) l bs.
  Proof.
    intros Hnz. have ? : Sized (structₛ L 𝔄l) by done.
    rewrite shr_view_sized fields_shr_view_split; [|done].
    rewrite (bytes_grd_struct _ _ _ L _ tyl). simpl. iSplit.
    - iIntros "[(F & V & P) S]". iFrame.
    - iIntros "[(F & S) (V & P)]". iFrame.
  Qed.
  Lemma fields_shr_view_lft_mono κ κ' {𝔄l} (tyl: typel 𝔄l) offsets d g tid l xs :
    κ' ⊑ κ -∗ fields_shr_view κ tyl offsets d g tid l xs -∗ fields_shr_view κ' tyl offsets d g tid l xs.
  Proof.
    iIntros "#Incl". iInduction tyl as [|𝔄 𝔄l ty tyl] "IH" forall (offsets xs); [by iIntros|].
    destruct offsets as [|o offsets]; [by iIntros|]. iIntros "#[V Vs]". iSplit.
    - by iApply (shr_view_lft_mono with "Incl V").
    - by iApply "IH".
  Qed.

  Lemma slice_view_lft_mono κ κ' {𝔄} (ty: type 𝔄) ys d g tid l :
    κ' ⊑ κ -∗ slice_view κ ty ys d g tid l -∗ slice_view κ' ty ys d g tid l.
  Proof.
    iIntros "#Incl V". iApply (big_sepL_impl with "V"). iIntros "!>" (???) "V".
    by iApply (shr_view_lft_mono with "Incl V").
  Qed.

  (** The guards of the rest and of the payload (at the frozen bytes [fp]) of an enum at a
      variant give a guard of its bytes (the converse of [bytes_grd_sum]), at the rest with the
      payload at [fp] ... *)
  Lemma bytes_xgrd_sum_r {EL 𝔄l} G n (ty: type (enumₛ EL 𝔄l)) i (tyi: type (𝔄l !!ₗ i)) y l b1 b2 fp :
    ptr_valid_range l (ty_bsize ty) →
    (G &&{↑NllftG; n}&&> enum_rest_at EL 𝔄l i l b1 b2) -∗
    bytes_xgrd G (↑NllftG) n tyi (l +ₗ enum_offset EL 𝔄l i) y fp -∗
      bytes_xgrd G (↑NllftG) n ty l (pinj i y) ((inr <$> b1) ++ fp ++ (inr <$> b2)).
  Proof.
    iIntros (Hv) "#GR (_ & #GP)".
    set o := enum_offset EL 𝔄l i. set k := syn_bsize (𝔄l !!ₗ i).
    have Hmr : mfp (enum_rest_at EL 𝔄l i l b1 b2)
      (λ a, lrange (l +ₗ 0%nat) o a ∨ lrange (l +ₗ (o + k)%nat) (length b2) a).
    { rewrite /enum_rest_at. eapply mfp_mono; last first.
      { apply mfp_sep; [eapply mfp_proper; [apply gfbytes_bytes|apply mfp_gfbytes]|].
        apply mfp_sep; [eapply mfp_proper; [apply gfbytes_bytes|apply mfp_gfbytes]|].
        apply (mfp_pers _ (λ _, False)). apply _. }
      iIntros "(_ & _ & %Hok & _) !%". destruct Hok as (H1 & _). rewrite !length_fmap.
      intros a [Ha|[Ha|[]]]; [left; by rewrite shift_thin_ptr_0_nat /o -H1|by right]. }
    iDestruct (guards_mfp_sep with "GR GP") as "#G2";
      [exact Hmr|by apply mfp_bytes_frz_syn|..].
    { intros a [Ha|Ha] Ha'.
      - eapply (lrange_disj l 0 o o k); [lia|exact Ha|exact Ha'].
      - eapply (lrange_disj l (o + k) (length b2) o k); [lia|exact Ha|exact Ha']. }
    iSplit; [done|].
    iApply (guards_weaken_rhs_wand with "G2"). iIntros "!> [R P]".
    iDestruct (bytes_frz_length with "P") as %Hlp.
    iDestruct "R" as "(B1 & B2 & %Hok' & %Hal & #Wt)". have Hl1 := proj1 Hok'.
    rewrite bytes_frz_sum_exact. iSplitL. { iExists b1, b2, fp. by iFrame "∗ #". }
    iIntros "(%b1' & %b2' & %fp' & %Heq & (B1 & B2 & %Hok'' & _) & P)".
    iDestruct (bytes_frz_length with "P") as %Hlp'. destruct Hok'' as (Hl1' & _).
    apply app_inj_1 in Heq as [Heq1 Heq]; [|rewrite !length_fmap; lia].
    apply app_inj_1 in Heq as [-> Heq2]; [|lia].
    apply (inj (fmap inr)) in Heq1 as <-. apply (inj (fmap inr)) in Heq2 as <-.
    by iFrame "∗ #".
  Qed.


  (** ... and at some frozen bytes. *)
  Lemma bytes_grd_sum_r {EL 𝔄l} G n (ty: type (enumₛ EL 𝔄l)) i (tyi: type (𝔄l !!ₗ i)) y l :
    ptr_valid_range l (ty_bsize ty) →
    enum_rest_grd G n EL 𝔄l i l -∗ bytes_grd G (↑NllftG) n tyi (l +ₗ enum_offset EL 𝔄l i) y -∗
      bytes_grd G (↑NllftG) n ty l (pinj i y).
  Proof.
    iIntros (Hv) "(%b1 & %b2 & #GR) (% & %fp & #GP)".
    iDestruct (bytes_xgrd_sum_r _ _ ty i tyi y l b1 b2 fp with "GR [GP]") as "X"; [done|by iSplit|].
    iApply (bytes_xgrd_grd with "X").
  Qed.

  (** The shared view of an enum at a variant, from those of its rest and its payload. *)
  Lemma shr_view_sum κ {EL 𝔄l} `{!Sized (enumₛ EL 𝔄l)} (tyl: typel 𝔄l) i (ty: type (𝔄l !!ₗ i))
      y d g tid l :
    syn_sized (𝔄l !!ₗ i) → ptr_valid_range l (syn_bsize (enumₛ EL 𝔄l)) →
    enum_rest_grd (@[κ]) (g+1) EL 𝔄l i l -∗ shr_view κ ty y d g tid (l +ₗ enum_offset EL 𝔄l i) -∗
    shr_view κ (enum_ty EL (hlist_set tyl i ty)) (pinj i y) d g tid l.
  Proof.
    intros Hnz Hv. have ? : Sized (𝔄l !!ₗ i) by done.
    rewrite !shr_view_sized. iIntros "#R #(Pt & Shr)".
    rewrite enum_shr_pinj hlookup_hlist_set. iFrame "Shr".
    iApply (bytes_grd_sum_r with "R Pt"). by rewrite ty_bsize_eq.
  Qed.

End shr_view_struct.

Section read.
  Context `{!typeG Σ}.

  (** A compound node read as a whole: a struct, the slice place of an array, or an unfolded
      union. *)
  Definition lty_compb {𝔄} (lt: lty 𝔄) : bool :=
    match lt with
    | GStructLty _ _ _ | AsSliceLty _ _ _ | UnionLty _ _ _ => true
    (* A shared-blocked compound place is read from its shared view, at its node. *)
    | ShrBlocked lt' _ => negb (lty_ofty lt')
    | _ => false
    end.

  (** A compound place readable as a whole ([lty_rleaf_comp]): structs without a tail, with
      unblocked and shared-blocked leaves of [Copy] types, the
      slice place of an array [AsSliceLty n ty lt] of a [Copy] element type, with the slice
      nodes [slty_crleaf] in [lt] (arrays of elements and split slices whose parts have the
      same folded type), and unfolded unions of [Copy] field types. Its leaves have no cells
      ([lty_crleaf_nocell]), so the guards of the bytes of its fields combine into a guard of
      its bytes ([bytes_grd_struct] of [bytes_comb.v]). *)
  Inductive lty_crleaf : ∀ 𝔄, lty 𝔄 → Prop :=
  | crleaf_ofty {𝔄} (ty: type 𝔄) : Copy ty → lty_crleaf 𝔄 (OfTy ty)
  | crleaf_shrblk {𝔄} (lt: lty 𝔄) β :
      Copy (lty_fold lt) → lty_shrin lt → lty_crleaf 𝔄 (ShrBlocked lt β)
  | crleaf_struct {𝔄l} (Ly: struct_layout) (lts: hlist lty 𝔄l) :
      ltys_crleaf 𝔄l lts → lty_crleaf _ (GStructLty Ly false lts)
  | crleaf_asslice {𝔄} n `{!ArrayLen n} (ty: type 𝔄) (lt: lty (sliceₛ 𝔄)) :
      Copy ty → lty_fold lt = slice_ty ty → slty_crleaf _ lt →
      lty_crleaf _ (AsSliceLty n ty lt)
  | crleaf_union {𝔄l} (UL: union_layout) (tyl: typel 𝔄l) (lts: hlist (λ 𝔅, option (lty 𝔅)) 𝔄l) :
      ListCopy tyl → ultys_crleaf 𝔄l lts → lty_crleaf _ (UnionLty UL tyl lts)
  with ltys_crleaf : ∀ 𝔄l, hlist lty 𝔄l → Prop :=
  | crleafs_nil : ltys_crleaf [] +[]
  | crleafs_cons {𝔄 𝔄l} (lt: lty 𝔄) (lts: hlist lty 𝔄l) :
      lty_crleaf 𝔄 lt → ltys_crleaf 𝔄l lts → ltys_crleaf (𝔄 :: 𝔄l) (lt +:: lts)
  with slty_crleaf : ∀ 𝔄, lty 𝔄 → Prop :=
  | scrleaf_array {𝔄} n (lt: lty 𝔄) : lty_crleaf 𝔄 lt → slty_crleaf _ (ArrayLty n lt)
  | scrleaf_concat {𝔄} (l r: lty (sliceₛ 𝔄)) px :
      lty_fold r = lty_fold l → slty_crleaf _ l → slty_crleaf _ r →
      slty_crleaf _ (ConcatLty l r px)
  with ultys_crleaf : ∀ 𝔄l, hlist (λ 𝔅, option (lty 𝔅)) 𝔄l → Prop :=
  | ucrleafs_nil : ultys_crleaf [] +[]
  | ucrleafs_none {𝔄 𝔄l} (lts: hlist (λ 𝔅, option (lty 𝔅)) 𝔄l) :
      ultys_crleaf 𝔄l lts → ultys_crleaf (𝔄 :: 𝔄l) (None +:: lts)
  | ucrleafs_some {𝔄 𝔄l} (lt: lty 𝔄) (lts: hlist (λ 𝔅, option (lty 𝔅)) 𝔄l) :
      lty_crleaf 𝔄 lt → ultys_crleaf 𝔄l lts →
      ultys_crleaf (𝔄 :: 𝔄l) (Some lt +:: lts).

  Scheme lty_crleaf_mut := Induction for lty_crleaf Sort Prop
  with ltys_crleaf_mut := Induction for ltys_crleaf Sort Prop
  with slty_crleaf_mut := Induction for slty_crleaf Sort Prop
  with ultys_crleaf_mut := Induction for ultys_crleaf Sort Prop.
  Combined Scheme lty_crleaf_comb from lty_crleaf_mut, ltys_crleaf_mut, slty_crleaf_mut,
    ultys_crleaf_mut.

  (** The places of [lty_crleaf] have no cells: their leaves are [Copy] ([copy_nocell]). *)
  Lemma crleaf_nocell_gen :
    (∀ 𝔄 lt, lty_crleaf 𝔄 lt → syn_nocell 𝔄) ∧
    (∀ 𝔄l lts, ltys_crleaf 𝔄l lts → forallb syn_nocell 𝔄l) ∧
    (∀ 𝔄 lt, slty_crleaf 𝔄 lt → ∀ 𝔅, 𝔄 = sliceₛ 𝔅 → syn_nocell 𝔅) ∧
    (∀ 𝔄l lts, ultys_crleaf 𝔄l lts →
      HForall (λ 𝔅 (ol: option (lty 𝔅)), is_Some ol → syn_nocell 𝔅) lts).
  Proof.
    apply lty_crleaf_comb.
    - intros 𝔄 ty Hc. exact (copy_nocell ty).
    - intros 𝔄 lt β Hc _. exact (copy_nocell (lty_fold lt)).
    - by intros 𝔄l Ly lts _ Hk.
    - intros 𝔄 n ? ty lt Hc _ _ _. have Hn : syn_nocell 𝔄 := @copy_nocell _ _ _ ty Hc.
      simpl. clear -Hn. induction n as [|n IH]; simpl; [done|]. apply andb_True. split; [exact Hn|exact IH].
    - intros 𝔄l UL tyl lts Hc _ _. exact (list_copy_nocell tyl Hc).
    - done.
    - intros 𝔄 𝔄l lt lts _ Hk _ Hks. simpl. by apply andb_True.
    - intros 𝔄 n lt _ Hk 𝔅 [= <-]. done.
    - intros 𝔄 l r px _ _ Hk _ _ 𝔅 H. by apply Hk.
    - constructor.
    - intros 𝔄 𝔄l lts _ Hk. constructor; [by intros []|done].
    - intros 𝔄 𝔄l lt lts _ Hk _ Hks. by constructor.
  Qed.

  Lemma lty_crleaf_nocell {𝔄} (lt: lty 𝔄) : lty_crleaf 𝔄 lt → syn_nocell 𝔄.
  Proof. apply crleaf_nocell_gen. Qed.

  Lemma ltys_crleaf_nocell {𝔄l} (lts: hlist lty 𝔄l) : ltys_crleaf 𝔄l lts → forallb syn_nocell 𝔄l.
  Proof. apply crleaf_nocell_gen. Qed.

  (** The lifetime of a compound read: the intersection of the lifetimes of its shared-blocked
      leaves (for a union, those of its valid fields). *)
  Fixpoint lty_rlft {𝔄} (lt: lty 𝔄) : lft :=
    match lt with
    | ShrBlocked _ β => β
    | GStructLty _ _ lts => foldr (λ κ κ', κ ⊓ κ') static (hcmap (λ _ lt, lty_rlft lt) lts)
    | OwnPtrLty _ lt | SumLty _ _ _ lt | SliceLty lt | ArrayLty _ lt | AsSliceLty _ _ lt => lty_rlft lt
    | ConcatLty l r _ => lty_rlft l ⊓ lty_rlft r
    | UnionLty _ _ lts => foldr (λ κ κ', κ ⊓ κ') static
        (hcmap (λ _ ol, match ol with Some lt => lty_rlft lt | None => static end) lts)
    | _ => static
    end.

  (** The readable leaves of a place outside a shared reference (see [type_read_place_instr]
      of [typing/place_read.v]): unblocked leaves, shared-blocked leaves (at [β], while [β] is
      alive) and resolved leaves of a type whose resolved ownership is its ownership
      ([ResOwn]; only in the owned part of a place: below a unique borrow, the
      well-formedness of the place excludes them, and the view of a resolved leaf is empty).
      In a view, unblocked leaves are shared at the lifetime of the view and shared-blocked
      ones at its intersection with their lifetime. A compound place
      ([lty_crleaf]) is read as a whole, at its folded type, while the lifetimes of its
      shared-blocked leaves are alive ([lty_rlft]); in [Owned] mode, and in a view at any
      hole ([vcleaf_view_shared], at the valid location of the hole, [view_pctx_valid]);
      [pctx_rleaf] excludes it at the whole referent of a unique borrow. *)
  Inductive lty_rleaf {ℭ} : lty ℭ → type ℭ → lft → Prop :=
  | lty_rleaf_ofty ty : lty_rleaf (OfTy ty) ty static
  | lty_rleaf_shrblk lt β : lty_shrin lt → lty_rleaf (ShrBlocked lt β) (lty_fold lt) β
  | lty_rleaf_res ty : ResOwn ty → lty_rleaf (OfRes ty) ty static
  | lty_rleaf_comp lt : lty_compb lt = true → lty_crleaf ℭ lt →
      lty_rleaf lt (lty_fold lt) (lty_rlft lt).

  Lemma lty_rleaf_comp_inv {ℭ} (lt: lty ℭ) ty κs :
    lty_rleaf lt ty κs → Copy ty → lty_compb lt = true →
    ty = lty_fold lt ∧ κs = lty_rlft lt ∧ lty_crleaf ℭ lt.
  Proof.
    destruct 1 as [|lt0 β Hs| |]; intros ??; try done; auto.
    split_and!; [done|done|by apply crleaf_shrblk].
  Qed.

  (** A readable shared-blocked leaf that is not a compound place is a leaf. *)
  Lemma lty_compb_shrblk {ℭ} (lt: lty ℭ) β :
    lty_compb (ShrBlocked lt β) = false → ∃ ty, lt = OfTy ty.
  Proof. destruct (lty_ofty_case lt) as [?|Hn]; [done|]. by rewrite /= Hn. Qed.

  (** Not a resolved leaf. *)
  Definition lty_no_res {ℭ} (lt: lty ℭ) : Prop := if lt is OfRes _ then False else True.

  Lemma lty_rleaf_cases {ℭ} (lt: lty ℭ) ty κs :
    lty_rleaf lt ty κs → lty_no_res lt ∨ (lt = OfRes ty ∧ ResOwn ty ∧ κs = static).
  Proof. destruct 1 as [| | |lt0 Hb _]; [by left|by left|by right|left; by destruct lt0]. Qed.

  (** A readable leaf that is not a compound place is refined by its current value. *)
  Lemma lty_rleaf_rfn {ℭ} (lt0: lty ℭ) ty κs x ζm q :
    lty_rleaf lt0 ty κs → lty_compb lt0 = false → lty_rfn lt0 x ζm q = inl (PlaceIn x).
  Proof.
    destruct 1 as [|lt β| |lt0 Hb _]; try done; [|by rewrite Hb].
    intros Hb. by destruct (lty_compb_shrblk lt β Hb) as [? ->].
  Qed.

  Lemma lty_rleaf_shared {ℭ} (lt0: lty ℭ) ty κs κ m segs x d g tid l :
    lty_rleaf lt0 ty κs → lty_compb lt0 = false →
    lty_view lt0 κ m segs (lty_pat lt0) (inl (PlaceIn x)) d g tid l ⊢
    lty_view lt0 κ m segs (lty_pat lt0) (inl (PlaceIn x)) d g tid l ∗
    □ shr_view (κ ⊓ κs) ty x d g tid l.
  Proof.
    destruct 1 as [|lt β| |lt0 Hb _]; simpl; intros Hn;
      [rewrite /view_leaf|destruct (lty_compb_shrblk lt β Hn) as [ty ->]; simpl; rewrite /view_leaf
      |by iIntros "[]"|by rewrite Hb in Hn].
    - iIntros "#V". iFrame "V".
      iDestruct "V" as (x' ->) "(G & Shr)".
      rewrite /shr_view. iModIntro. iSplit.
      + iApply (vbytes_grd_trans_r with "[] G"). iApply llftl_intersect_incl_l.
      + iDestruct (ty_shr_lft_mono _ κ (κ ⊓ static) _ 0 with "[] Shr") as "Shr'";
          [iApply llftl_intersect_incl_l|].
        iApply (ty_shr_depth_mono with "Shr'"); lia.
    - iIntros "(%x' & -> & #G & #Shr)". iSplitL.
      { iExists x. by iFrame "G Shr". }
      rewrite /shr_view. iModIntro. by iFrame "G Shr".
  Qed.
End read.

(** * Shared views of slices and of box pointees *)

Section slice_view.
  Context `{!typeG Σ}.

  (** The guard of the frozen bytes of a slice from those of its elements, at an aligned
      location. *)
  Lemma vbytes_grd_slice_of_elems {𝔅} G F k (ty: type 𝔅) (ys: list (~~𝔅)) l :
    syn_sized 𝔅 → thin_ptr_aligned l (syn_align 𝔅) → ptr_valid_range l (length ys * syn_bsize 𝔅) →
    ArrayLen (length ys) →
    ([∗ list] j ↦ y ∈ ys, bytes_grd G F k ty (l +ₗ (j * syn_bsize 𝔅)%nat) y) -∗
    vbytes_grd G F k (slice_ty ty) l ys.
  Proof.
    intros Hnz Hal Hv ?. have ? : Sized 𝔅 by done.
    have E := vbytes_grd_slice_array G F k (length ys) ty l (list_to_array ys).
    rewrite array_to_list_to_array in E. rewrite E.
    iIntros "#Gs". iApply bytes_grd_array_r; [done|done|]. by rewrite array_to_list_to_array.
  Qed.

  (** The shared view of a slice from the shared views of its elements, at an aligned location. *)
  Lemma shr_view_slice_of_slice_view {𝔅} κ (ty: type 𝔅) (ys: list (~~𝔅)) d g tid l :
    syn_sized 𝔅 → thin_ptr_aligned l (syn_align 𝔅) → ptr_valid_range l (length ys * syn_bsize 𝔅) →
    ArrayLen (length ys) →
    slice_view κ ty ys d g tid l -∗ shr_view κ (slice_ty ty) ys d g tid l.
  Proof.
    intros Hnz Hal Hv ?. have ? : Sized 𝔅 by done.
    iIntros "#V". rewrite /shr_view /slice_view. setoid_rewrite shr_view_sized. iSplit.
    - iApply vbytes_grd_slice_of_elems; [done..|].
      iApply (big_sepL_impl with "V"). iIntros "!>" (???) "($ & _)".
    - iApply (big_sepL_impl with "V"). iIntros "!>" (???) "(_ & $)".
  Qed.

  Lemma lty_sshape_fold_gen {𝔄} (lt: lty 𝔄) : lty_sshape lt →
    match 𝔄 return lty 𝔄 → Prop with
    | sliceₛ 𝔅 => λ lt, ∃ ty: type 𝔅, lty_fold lt = slice_ty ty
    | _ => λ _, False
    end lt.
  Proof.
    induction 𝔄, lt using lty_ind'; simpl; try done.
    - intros _. by eexists.
    - intros _. by eexists.
    - intros [H1 _]. by apply IHlt1.
    - intros _. by eexists.
    - intros _. by eexists.
  Qed.

  (** The folded type of a slice place is a slice. *)
  Lemma lty_sshape_fold {𝔅} (lt: lty (sliceₛ 𝔅)) : lty_sshape lt → ∃ ty, lty_fold lt = slice_ty ty.
  Proof. apply (lty_sshape_fold_gen lt). Qed.

  (** The metadata of the refinement of the pointee of a shareable box, and of its shared
      values, is that of its value. *)
  Lemma lty_box_rfn_pmeta {𝔄} (lt: lty 𝔄) x ζm q :
    syn_sized 𝔄 ∨ lty_sshape lt → prfn_pmeta (lty_rfn lt x ζm q) = syn_pmeta x.
  Proof.
    intros [?|?]; [by apply prfn_pmeta_syn_sized|by apply lty_rfn_pmeta, lty_sshape_pmok].
  Qed.

  Lemma lty_rfn_sval_pmeta {𝔄} (lt: lty 𝔄) x ζm q y :
    syn_sized 𝔄 ∨ lty_sshape lt → prfn_sval (lty_rfn lt x ζm q) y → syn_pmeta y = syn_pmeta x.
  Proof.
    intros [Hz|Hsh] Hy; [by rewrite !syn_pmeta_sized|].
    have := lty_sshape_fold_gen lt Hsh. destruct 𝔄; try done. intros _.
    have Hl := length_lty_rfn_sshape lt x ζm q Hsh.
    rewrite (lty_rfn_sshape lt) // prfn_sval_slice in Hy.
    apply Forall2_length in Hy. simpl. by rewrite -Hy Hl.
  Qed.

  (** The shared view of the pointee of a box from its node view: for a slice place, at the
      alignment and the valid metadata of the facts of the box ([oroot_ok], at a value [x] of the
      same metadata). *)
  Lemma node_view_box_pointee {𝔄} (lt: lty 𝔄) κ y' d g tid l' (x: ~~𝔄) :
    syn_sized 𝔄 ∨ lty_sshape lt ∧ lty_esized lt → oroot_ok l' x → syn_pmeta y' = syn_pmeta x →
    node_view κ (lty_fold lt) y' d g tid l' -∗ shr_view κ (lty_fold lt) y' d g tid l'.
  Proof.
    intros [Hz|[Hsh He]] Hok Hpm.
    { have ? : Sized 𝔄 := Hz. rewrite node_view_sized. by iIntros "$". }
    destruct 𝔄; simpl in He; try done.
    destruct (lty_sshape_fold lt Hsh) as [ty Hf]. rewrite Hf. iIntros "#V".
    have ? : Sized _ := He.
    destruct Hok as [Hv [Hz|(_ & Hpv & Hal & _)]]; [by apply syn_sized_slice in Hz|].
    rewrite -(syn_vbsize_pmeta y' x Hpm) in Hv. rewrite -Hpm in Hpv. apply lm_vmty_aligned in Hal. rewrite syn_align_slice in Hal.
    iApply shr_view_slice_of_slice_view; [done|done|done|by apply array_len_of_range|].
    by iApply "V".
  Qed.
End slice_view.

(** * Compound places in views *)

Section vcleaf.
  Context `{!typeG Σ}.

  (** The move rights of the cells of a value are in its range, and there are none for a type
      without cells. *)
  Lemma mfp_bytes_frz_g_syn {𝔄} (ty: type 𝔄) l x fbs :
    mfp (bytes_frz_g ty l x fbs) (λ k, ¬ syn_nocell 𝔄 ∧ lrange l (syn_bsize 𝔄) k).
  Proof.
    destruct (ty.(ty_fval) x) as [fv|] eqn:Hfv; last first.
    { apply (mfp_proper False%I); [|apply mfp_pers; apply _].
      rewrite /bytes_frz_g. iSplit; [by iIntros "[]"|]. iIntros "[_ (%R & %fv & (_ & _ & %Hf) & _)]".
      by rewrite Hfv in Hf. }
    eapply mfp_proper.
    { symmetry. trans (gcells l (ty_mty ty) fv ∗
        ⌜thin_ptr_aligned l (ty_align ty) ∧ ∃ R, ty_fbytes R ty x fbs ∧ reg_wf R⌝)%I; [|done].
      rewrite /bytes_frz_g. iSplit.
      - iIntros "[%Hal (%R & %fv' & (%Hfb & %HR & %Hfv') & C)]". rewrite Hfv in Hfv'.
        injection Hfv' as <-. iFrame. iPureIntro. split; [done|]. by exists R.
      - iIntros "[C [%Hal (%R & %Hfb & %HR)]]". iSplit; [done|]. iExists R, fv. by iFrame. }
    eapply mfp_mono; [|apply mfp_sep; [apply mfp_gcells|apply (mfp_pers _ (λ _, False)); apply _]].
    iIntros "[_ [%Hal (%R & %Hfb & %HR)]] !%".
    destruct Hfb as [Hlen (fv' & Hfv' & Hrep)]. rewrite Hfv in Hfv'. injection Hfv' as <-.
    have Hb := frepr_mcells_bound _ _ _ _ HR Hrep.
    rewrite -(ty_fval_eq ty) in Hfv.
    intros k [(c & Hc & Hzc & ->)|[]]. split.
    - intros Hn. have Hcs := frepr_mcells_ids _ _ _ _ Hrep.
      rewrite (syn_fval_nocell_cells x fv Hn Hfv) in Hcs.
      apply elem_of_list_lookup in Hc as [i Hi].
      have Hl0 := f_equal length Hcs. rewrite length_fmap /= in Hl0. apply lookup_lt_Some in Hi. lia.
    - exists c.1.1. split; [|done]. rewrite -(ty_bsize_eq ty) -Hlen.
      have Hbc := proj1 (Forall_forall _ _) Hb c Hc. specialize (Hbc Hzc). lia.
  Qed.

  (** A compound place shared or read as a whole in a view (below a resolved unique borrow):
      structs without a tail whose fields are sized and the slice place of an array of sized
      elements (as [lty_crleaf], for any types), unfolded boxes with sized pointees or with
      slice places of sized elements, enums at a variant whose payload is sized and
      unfolded unions whose valid fields have known bytes ([lty_vknown]), with
      unblocked and shared-blocked leaves. Its shared view is at the lifetime of the view and
      those of its shared-blocked leaves ([vcleaf_view_shared]). *)
  Inductive lty_vcleaf : ∀ 𝔄, lty 𝔄 → Prop :=
  | vcleaf_ofty {𝔄} (ty: type 𝔄) : lty_vcleaf 𝔄 (OfTy ty)
  | vcleaf_shrblk {𝔄} (lt: lty 𝔄) β : lty_shrin lt → lty_vcleaf 𝔄 (ShrBlocked lt β)
  | vcleaf_struct {𝔄l} (Ly: struct_layout) (lts: hlist lty 𝔄l) :
      forallb syn_sized 𝔄l → ltys_vcleaf 𝔄l lts → lty_vcleaf _ (GStructLty Ly false lts)
  | vcleaf_asslice {𝔄} n `{!ArrayLen n} (ty: type 𝔄) (lt: lty (sliceₛ 𝔄)) :
      syn_sized 𝔄 → lty_fold lt = slice_ty ty → slty_vcleaf _ lt →
      lty_vcleaf _ (AsSliceLty n ty lt)
  | vcleaf_box {𝔄} n (lt: lty 𝔄) : syn_sized 𝔄 → lty_vcleaf 𝔄 lt → lty_vcleaf _ (OwnPtrLty n lt)
  | vcleaf_sbox {𝔄} n (lt: lty (sliceₛ 𝔄)) :
      syn_sized 𝔄 → slty_vcleaf _ lt → lty_vcleaf _ (OwnPtrLty n lt)
  | vcleaf_sum {𝔄l} (EL: enum_layout) (tyl: typel 𝔄l) (i: fin (length 𝔄l)) (lt: lty (𝔄l !!ₗ i)) :
      syn_sized (𝔄l !!ₗ i) → lty_vcleaf _ lt → lty_vcleaf _ (SumLty EL tyl i lt)
  | vcleaf_union {𝔄l} (UL: union_layout) (tyl: typel 𝔄l) (lts: hlist (λ 𝔅, option (lty 𝔅)) 𝔄l) :
      ultys_vcleaf 𝔄l lts → lty_vcleaf _ (UnionLty UL tyl lts)
  with ltys_vcleaf : ∀ 𝔄l, hlist lty 𝔄l → Prop :=
  | vcleafs_nil : ltys_vcleaf [] +[]
  | vcleafs_cons {𝔄 𝔄l} (lt: lty 𝔄) (lts: hlist lty 𝔄l) :
      lty_vcleaf 𝔄 lt → ltys_vcleaf 𝔄l lts → ltys_vcleaf (𝔄 :: 𝔄l) (lt +:: lts)
  with slty_vcleaf : ∀ 𝔄, lty 𝔄 → Prop :=
  | svcleaf_array {𝔄} n (lt: lty 𝔄) : lty_vcleaf 𝔄 lt → slty_vcleaf _ (ArrayLty n lt)
  | svcleaf_concat {𝔄} (l r: lty (sliceₛ 𝔄)) px :
      lty_fold r = lty_fold l → slty_vcleaf _ l → slty_vcleaf _ r → slty_vcleaf _ (ConcatLty l r px)
  with ultys_vcleaf : ∀ 𝔄l, hlist (λ 𝔅, option (lty 𝔅)) 𝔄l → Prop :=
  | uvcleafs_nil : ultys_vcleaf [] +[]
  | uvcleafs_none {𝔄 𝔄l} (lts: hlist (λ 𝔅, option (lty 𝔅)) 𝔄l) :
      ultys_vcleaf 𝔄l lts → ultys_vcleaf (𝔄 :: 𝔄l) (None +:: lts)
  | uvcleafs_some {𝔄 𝔄l} (lt: lty 𝔄) (lts: hlist (λ 𝔅, option (lty 𝔅)) 𝔄l) :
      lty_vknown lt → lty_vcleaf 𝔄 lt → ultys_vcleaf 𝔄l lts →
      ultys_vcleaf (𝔄 :: 𝔄l) (Some lt +:: lts).

  Scheme lty_vcleaf_mut := Induction for lty_vcleaf Sort Prop
  with ltys_vcleaf_mut := Induction for ltys_vcleaf Sort Prop
  with slty_vcleaf_mut := Induction for slty_vcleaf Sort Prop
  with ultys_vcleaf_mut := Induction for ultys_vcleaf Sort Prop.
  Combined Scheme lty_vcleaf_comb from lty_vcleaf_mut, ltys_vcleaf_mut, slty_vcleaf_mut,
    ultys_vcleaf_mut.

  Lemma union_excl_nil UL 𝔄l (Xs: list (list nat)) :
    Forall (λ ks, ks = []) Xs → union_excl UL 𝔄l Xs = [].
  Proof.
    intros HX. apply elem_of_nil_inv. intros k Hk.
    apply elem_of_list_In, in_concat in Hk as (ys & Hys & Hk).
    apply elem_of_list_In, elem_of_lookup_imap in Hys as (j & ks & -> & Hj).
    apply elem_of_list_In, elem_of_list_fmap in Hk as (k' & _ & Hk').
    apply elem_of_list_filter in Hk' as [_ Hk']. rewrite (Forall_lookup_1 _ _ _ _ HX Hj) in Hk'.
    by apply not_elem_of_nil in Hk'.
  Qed.

  (** The shareable places have no exclusive bytes. *)
  Lemma lty_shrinb_sexcl {𝔄} (lt: lty 𝔄) : ∀ u, lty_shrinb u lt → ∀ m, slty_excl m lt = [].
  Proof.
    induction 𝔄, lt as [𝔄 ty| |𝔄 lt κ IH|𝔄 n lt IH|𝔄l L u' lts IH|𝔄 ltc β IHc|𝔄l EL tyl i lt IH|
      𝔄 lt κ IH|𝔄 ty|𝔄 lt κ IH| |𝔄 ty|𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2|𝔄 n ? ty lt IH|𝔄l UL tyl lts IH|
      𝔄 lto tyo κo κlo IHo| |Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX] using lty_ind';
      intros u Hs mx; simpl in Hs; try done.
    - (* A struct. *)
      destruct Hs as [_ Hs]. rewrite ltys_shrin_fix in Hs. cbn [slty_excl].
      generalize (struct_goffsets L u' 𝔄l PMThin) as offsets.
      induction IH as [|𝔅 𝔅l lt lts Hlt _ IH']; intros offsets; [by destruct offsets|].
      destruct Hs as [Hs1 Hs2]. destruct offsets as [|o offsets]; [done|]. simpl.
      rewrite (Hlt u Hs1) /=. by apply IH'.
    - destruct Hs as [Hs _]. by apply (IHc u).
    - destruct Hs as [_ Hs]. by rewrite /= (IH u Hs).
    - destruct mx as [n|]; [|done]. destruct ty; simpl in Hs; try done. cbn [slty_excl]. by induction (seq 0 n).
    - by rewrite /= (IH false Hs); induction (seq 0 n).
    - destruct Hs as (_ & Hs1 & Hs2). destruct mx; by rewrite /= (IH1 false Hs1) (IH2 false Hs2).
    - destruct Hs as (_ & _ & _ & Hs). by apply (IH false).
    - rewrite foldr_and_hcmap HForall_hlookup_iff in Hs.
      rewrite HForall_hlookup_iff in IH. cbn [slty_excl]. apply union_excl_nil.
      apply Forall_lookup_2. intros k ks Hks. apply hcmap_lookup_inv in Hks as (j & <- & ->).
      have Hsj := Hs j. destruct (lts +!! j) as [lt|] eqn:Ej; [|done].
      destruct Hsj as [_ Hsj]. by apply (IH j lt Ej u).
  Qed.

  Lemma lty_shrinb_excl {𝔄} (lt: lty 𝔄) : ∀ u, lty_shrinb u lt → lty_excl lt = [].
  Proof. intros u Hs. by apply (lty_shrinb_sexcl lt u). Qed.

  (** The places of [lty_crleaf] have no exclusive bytes. *)
  Lemma crleaf_excl_gen :
    (∀ 𝔄 lt, lty_crleaf 𝔄 lt → lty_excl lt = []) ∧
    (∀ 𝔄l lts, ltys_crleaf 𝔄l lts → Forall (λ ks, ks = []) (hcmap (λ _ lt, lty_excl lt) lts)) ∧
    (∀ 𝔄 lt, slty_crleaf 𝔄 lt → ∀ m, slty_excl m lt = []) ∧
    (∀ 𝔄l lts, ultys_crleaf 𝔄l lts → Forall (λ ks, ks = []) (ults_excl lts)).
  Proof.
    apply lty_crleaf_comb.
    - done.
    - intros 𝔄 lt β _ Hs. exact (lty_shrinb_excl lt false Hs).
    - intros 𝔄l Ly lts _ Hk. cbn [slty_excl]. revert Hk.
      generalize (hcmap (λ _ lt, lty_excl lt) lts) (struct_goffsets Ly false 𝔄l PMThin).
      intros kss offsets Hk. induction Hk as [|ks kss0 -> _ IH] in offsets |- *; [by destruct offsets|].
      destruct offsets as [|o offsets]; [done|]. exact (IH offsets).
    - intros 𝔄 n ? ty lt _ _ _ Hk. apply Hk.
    - intros 𝔄l UL tyl lts _ _ Hk. rewrite lty_excl_union. by apply union_excl_nil.
    - constructor.
    - intros 𝔄 𝔄l lt lts _ Hk _ Hks. by constructor.
    - intros 𝔄 n lt _ Hk m. cbn [slty_excl]. rewrite Hk. by induction (seq 0 n).
    - intros 𝔄 l r px _ _ Hk1 _ Hk2 m. destruct m; by rewrite /= Hk1 Hk2.
    - constructor.
    - intros 𝔄 𝔄l lts _ Hk. by constructor.
    - intros 𝔄 𝔄l lt lts _ Hk _ Hks. by constructor.
  Qed.

  (** The bytes of the sized places of [lty_crleaf] are known in their views. *)
  Lemma crleaf_vknown_gen :
    (∀ 𝔄 lt, lty_crleaf 𝔄 lt → syn_sized 𝔄 → lty_vknown lt) ∧
    (∀ 𝔄l lts, ltys_crleaf 𝔄l lts →
      forallb syn_sized 𝔄l → foldr andb true (hcmap (λ 𝔅 lt, syn_sized 𝔅 && lty_vknown lt) lts)) ∧
    (∀ 𝔄 lt, slty_crleaf 𝔄 lt → (∀ 𝔅, 𝔄 = sliceₛ 𝔅 → syn_sized 𝔅) → lty_vknown lt) ∧
    (∀ 𝔄l lts, ultys_crleaf 𝔄l lts → ults_vknown lts).
  Proof.
    apply lty_crleaf_comb.
    - by intros 𝔄 ty _ ?.
    - by intros 𝔄 lt β _ _ ?.
    - intros 𝔄l Ly lts Hl Hk Hs. apply andb_prop_intro. split; [done|].
      apply Hk. by apply forallb_nocell_sized, (ltys_crleaf_nocell lts Hl).
    - intros 𝔄 n ? ty lt Hc _ _ Hk _. apply Hk. intros ? [= <-].
      by apply nocell_sized, (@copy_nocell _ _ _ ty Hc).
    - by intros 𝔄l UL tyl lts _ _ Hk _.
    - done.
    - intros 𝔄 𝔄l lt lts _ Hk1 _ Hk [Hs Hs']%andb_prop_elim. apply andb_prop_intro.
      split; [|by apply Hk]. apply andb_prop_intro. split; [done|by apply Hk1].
    - intros 𝔄 n lt _ Hk Hs. apply andb_prop_intro. split; [by apply Hs|]. by apply Hk, Hs.
    - intros 𝔄 l r px _ _ Hk1 Hr Hk2 Hs. apply andb_prop_intro.
      split; [apply andb_prop_intro; split; [|by apply Hk1]|by apply Hk2].
      by rewrite (proj1 (proj2 (proj2 crleaf_excl_gen)) _ _ Hr) bool_decide_eq_true_2 // orb_true_r.
    - done.
    - by intros 𝔄 𝔄l lts _ Hk.
    - intros 𝔄 𝔄l lt lts Hl Hk1 _ Hk. apply andb_prop_intro. split; [|done].
      apply Hk1. by apply nocell_sized, (lty_crleaf_nocell lt Hl).
  Qed.

  (** The valid fields of a union of [Copy] field types have no cells ([list_copy_nocell]). *)
  Lemma crleaf_vcleaf_gen :
    (∀ 𝔄 lt, lty_crleaf 𝔄 lt → lty_vcleaf 𝔄 lt) ∧ (∀ 𝔄l lts, ltys_crleaf 𝔄l lts → ltys_vcleaf 𝔄l lts) ∧
    (∀ 𝔄 lt, slty_crleaf 𝔄 lt → slty_vcleaf 𝔄 lt) ∧
    (∀ 𝔄l lts, ultys_crleaf 𝔄l lts → forallb syn_nocell 𝔄l → ultys_vcleaf 𝔄l lts).
  Proof.
    apply lty_crleaf_comb; try (intros; by econstructor).
    all: first
      [ intros 𝔄l Ly lts Hl IH; constructor; [|done];
        exact (forallb_nocell_sized _ (ltys_crleaf_nocell lts Hl))
      | intros 𝔄 n ? ty lt Hc Hf Hs IH; constructor; [|done|done];
        exact (nocell_sized _ (@copy_nocell _ _ _ ty Hc))
      | intros 𝔄l UL tyl lts Hc _ IH; constructor; apply IH; exact (list_copy_nocell tyl Hc)
      | intros 𝔄 𝔄l lt lts Hl IH _ IHs [H1 H2]%andb_True; constructor; [|done|by apply IHs];
        apply (proj1 crleaf_vknown_gen _ _ Hl); by apply nocell_sized
      | intros 𝔄 𝔄l lts _ IH [_ H]%andb_True; constructor; by apply IH ].
  Qed.

  Lemma lty_crleaf_vcleaf {𝔄} (lt: lty 𝔄) : lty_crleaf 𝔄 lt → lty_vcleaf 𝔄 lt.
  Proof. apply crleaf_vcleaf_gen. Qed.

  Lemma slty_vcleaf_sshape {𝔄} (lt: lty (sliceₛ 𝔄)) : slty_vcleaf (sliceₛ 𝔄) lt → lty_sshape lt.
  Proof.
    intros H. remember (sliceₛ 𝔄) as 𝔅 eqn:H𝔅.
    induction H as [|𝔅' l r px _ H1 IH1 H2 IH2]; [done|].
    injection H𝔅 as <-. split; [by apply IH1|by apply IH2].
  Qed.

  (** The slices of a slice place of sized elements, at the bytes [F] of the slice. *)
  Definition rfn_sfrepr {𝔄} : prfn 𝔄 → list fbyte → iProp Σ :=
    match 𝔄 return prfn 𝔄 → list fbyte → iProp Σ with
    | sliceₛ 𝔅 => λ r F, ⌜length F = (length (prfn_list r) * syn_bsize 𝔅)%nat⌝ -∗ sfrepr (prfn_list r) F
    | _ => λ _ _, True
    end%I.

  Lemma vcleaf_vknown_sized {𝔄} (lt: lty 𝔄) : lty_vcleaf 𝔄 lt → lty_vknown lt → syn_sized 𝔄.
  Proof. intros Hl. destruct Hl; simpl; try done; by intros [? _]%andb_prop_elim. Qed.

  (** The byte facts of a place of [lty_vcleaf] whose bytes are known represent its value. *)
  Lemma vcleaf_bfacts_gen :
    (∀ 𝔄 lt, lty_vcleaf 𝔄 lt → ∀ y ζm q F, lty_vknown lt → length F = syn_bsize 𝔄 →
      lty_bfacts lt (lty_rfn lt y ζm q) F ⊢ lbfrepr (lty_rfn lt y ζm q) F) ∧
    (∀ 𝔄l lts, ltys_vcleaf 𝔄l lts → ∀ ζm q j ys offsets F, forallb syn_sized 𝔄l →
      foldr andb true (hcmap (λ 𝔅 lt, syn_sized 𝔅 && lty_vknown lt) lts) → length offsets = length 𝔄l →
      (∀ k (o: nat) 𝔅, offsets !! k = Some o → 𝔄l !! k = Some 𝔅 → o + syn_bsize 𝔅 ≤ length F) →
      fields_bfacts offsets (hmap (λ _ lt, lty_bfacts lt) lts) (fields_rfn ζm q lts j ys) F ⊢
      ffrepr_at offsets (fields_rfn ζm q lts j ys) F) ∧
    (∀ 𝔄 lt, slty_vcleaf 𝔄 lt → ∀ y ζm q F, (∀ 𝔅, 𝔄 = sliceₛ 𝔅 → syn_sized 𝔅) → lty_vknown lt →
      lty_bfacts lt (lty_rfn lt y ζm q) F ⊢ rfn_sfrepr (lty_rfn lt y ζm q) F) ∧
    (∀ 𝔄l lts, ultys_vcleaf 𝔄l lts →
      HForall (λ 𝔅 ol, ∀ lt, ol = Some lt → lty_vcleaf 𝔅 lt ∧ ∀ y ζm q F, lty_vknown lt →
        length F = syn_bsize 𝔅 →
        lty_bfacts lt (lty_rfn lt y ζm q) F ⊢ lbfrepr (lty_rfn lt y ζm q) F) lts).
  Proof.
    apply lty_vcleaf_comb.
    - (* An unblocked leaf. *)
      intros 𝔄 ty y ζm q F Hk _. simpl in Hk. by rewrite /= (Is_true_true_1 _ Hk) /pbfrepr.
    - (* A shared-blocked leaf or compound place. *)
      intros 𝔄 lt β _ y ζm q F Hk _. simpl in Hk. rewrite /= (Is_true_true_1 _ Hk).
      destruct (lty_ofty_case lt) as [[ty ->]|Hn]; [by rewrite /pbfrepr|by rewrite Hn].
    - (* A struct without a tail. *)
      intros 𝔄l Ly lts Hs _ IH y ζm q F Hk HF. rewrite lty_rfn_struct /= /struct_bfacts (Is_true_true_1 _ Hs).
      move: Hk; cbn [lty_vknown]; move=> /andb_True [_ Hk].
      iIntros "[%Hpad Fs]". iApply ffrepr_at_struct; [done|done|].
      iApply (IH with "Fs"); [done|done|apply length_struct_offsets|].
      intros k o 𝔅 Ho H𝔅. rewrite HF.
      have Hf : struct_fields Ly 𝔄l !! k = Some (o, syn_mty 𝔅).
      { by rewrite /struct_fields lookup_zip_with Ho list_lookup_fmap H𝔅. }
      exact (Forall_lookup_1 _ _ _ _ (struct_fields_bounds Ly 𝔄l) Hf).
    - (* The slice place of an array. *)
      intros 𝔄 n ? ty lt Hs _ Hsl IH y ζm q F Hk HF. cbn [lty_rfn lty_bfacts lty_vknown] in Hk |- *.
      have Hsh := slty_vcleaf_sshape _ Hsl.
      have Hlen : length (prfn_list (lty_rfn lt (array_to_list y) ζm (fcode 0 ++ q))) = n.
      { by rewrite length_lty_rfn_sshape // length_array_to_list. }
      rewrite parray_to_list_set // -(lty_rfn_sshape lt) //. iIntros "B".
      iDestruct (IH with "B") as "B"; [by intros ? [= <-]|done|].
      cbn [rfn_sfrepr]. iDestruct ("B" with "[%]") as "B".
      { rewrite Hlen HF syn_bsize_array. lia. }
      iApply (sfrepr_array with "[B]"); [done|by rewrite HF syn_bsize_array|].
      by rewrite parray_to_list_set.
    - (* A box with a sized pointee. *)
      intros 𝔄 n lt _ _ _ y ζm q F _ _. done.
    - (* A box with a slice pointee. *)
      intros 𝔄 n lt _ _ _ y ζm q F _ _. done.
    - (* An enum at a variant: its bytes are not known. *)
      intros 𝔄l EL tyl i lt _ _ _ y ζm q F Hk. done.
    - (* An unfolded union. *)
      intros 𝔄l UL tyl lts _ IH y ζm q F Hk HF. rewrite HForall_hlookup_iff in IH.
      rewrite lty_rfn_union. case_decide as Hpx; [|by iIntros "[]"].
      cbn [lty_bfacts fst snd]. set rs := uentries_rfn lts ζm q y.2.
      iIntros "[%Hp Fs]".
      have Hk' : ∀ j lt, lts +!! j = Some lt → lty_vknown lt.
      { intros j lt Hj. have Hk0 := Is_true_eq_true _ Hk. cbn [lty_vknown] in Hk0.
        rewrite foldr_andb_true_iff Forall_lookup in Hk0.
        apply Is_true_eq_left. apply (Hk0 (fin_to_nat j)). by rewrite hcmap_lookup Hj. }
      iAssert ([∗ list] j ∈ finite.fin_enum (length 𝔄l), uentry_lbfrepr UL rs F j)%I with "[Fs]" as "Fs".
      { iApply (big_sepL_impl with "Fs"). iIntros "!>" (k j _) "B".
        rewrite /uentry_lbfrepr hmap_hlookup /rs uentries_rfn_lookup.
        destruct (lts +!! j) as [lt|] eqn:Hj; [|done]. case_match eqn:E1; [|done].
        revert E1. case_match; intros E1; [|done]. injection E1 as <-.
        destruct (IH j lt Hj) as [Hl IHj].
        rewrite (Is_true_true_1 _ (vcleaf_vknown_sized lt Hl (Hk' j lt Hj))).
        iApply (IHj with "B"); [by apply Hk'|].
        rewrite /list_slice length_take length_drop HF syn_bsize_union.
        have := union_offset_bound UL 𝔄l j. lia. }
      iApply (uentry_lbfrepr_union with "Fs"); [by rewrite HF syn_bsize_union|done|].
      intros j rj. rewrite /rs uentries_rfn_lookup.
      destruct (lts +!! j) as [lt|] eqn:Hj; [|done]. case_match; [|done].
      intros [= <-]. destruct (IH j lt Hj) as [Hl _]. exact (vcleaf_vknown_sized lt Hl (Hk' j lt Hj)).
    - (* No field. *)
      intros ζm q j ys offsets F _ _ _ _. iIntros "_". iApply ffrepr_at_nil.
    - (* A field and the next ones. *)
      intros 𝔄 𝔄l lt lts Hl IH Hls IHs ζm q j ys offsets F Hs Hk Hlo Hb.
      move: Hs => /andb_True [Hs1 Hs2]. move: Hk; cbn [lty_vknown]; move=> /andb_True [/andb_True [_ Hk1] Hk2].
      destruct offsets as [|o offsets]; [done|]. simpl in Hlo.
      cbn [fields_bfacts fields_rfn hmap head tail default]. iIntros "[B Bs]".
      iApply lbfrepr_ffrepr_at_cons; [done|]. iSplitL "B".
      + iApply (IH with "B"); [done|]. rewrite /list_slice length_take length_drop.
        have := Hb 0%nat o 𝔄 eq_refl eq_refl. unfold id. lia.
      + iApply (IHs with "Bs"); [done|done|lia|]. intros k. apply (Hb (S k)).
    - (* The elements of an array. *)
      intros 𝔄 n lt Hl IH ys ζm q F Hz Hk. have Hs := Hz 𝔄 eq_refl.
      move: Hk; cbn [lty_vknown]; move=> /andb_True [_ Hk]. cbn [lty_bfacts rfn_sfrepr lty_rfn prfn_list].
      rewrite (Is_true_true_1 _ Hs). iIntros "[%Hn Es] %HF".
      have Hl' : length ys = n.
      { move: Hn. rewrite length_app length_imap length_fmap length_take length_drop.
        unfold indep_interp_of_syn_type. lia. }
      move: HF. rewrite take_ge ?drop_ge /= ?app_nil_r; [|lia..]. intros HF.
      iApply sfrepr_elems; [done|done|].
      iApply (big_sepL_impl with "Es"). iIntros "!>" (j e Hj) "E".
      have Hlt := lookup_lt_Some _ _ _ Hj. rewrite length_imap in Hlt.
      rewrite list_lookup_imap in Hj. apply fmap_Some in Hj as (y & Hy & ->).
      iApply (IH with "E"); [done|]. rewrite /list_slice length_take length_drop HF length_imap.
      unfold indep_interp_of_syn_type in *. rewrite (Nat.min_l (syn_bsize 𝔄)) //.
      rewrite -Nat.mul_sub_distr_r. have : 1 ≤ length ys - j by lia. nia.
    - (* A split slice. *)
      intros 𝔄 l0 r0 px Hlr Hl IH1 Hr IH2 ys ζm q F Hz Hk. have Hs := Hz 𝔄 eq_refl.
      have Hs1 := slty_vcleaf_sshape _ Hl. have Hs2 := slty_vcleaf_sshape _ Hr.
      move: Hk; cbn [lty_vknown]; move=> /andb_True [/andb_True [_ Hk1] Hk2].
      cbn [lty_bfacts rfn_sfrepr lty_rfn]. rewrite (Is_true_true_1 _ Hs) /concat_bfacts /=.
      set k := px_len px (length ys).
      set L1 := prfn_list (lty_rfn l0 (take k ys) ζm (fcode 0 ++ q)).
      set L2 := prfn_list (lty_rfn r0 (drop k ys) ζm (fcode 1 ++ q)).
      have HL1 : length L1 = length (take k ys) by apply length_lty_rfn_sshape.
      have HL2 : length L2 = length (drop k ys) by apply length_lty_rfn_sshape.
      have Hlen : length (L1 ++ L2) = length ys.
      { rewrite length_app HL1 HL2 length_take length_drop. lia. }
      rewrite Hlen -/k.
      have [Ht Hd] : take k (L1 ++ L2) = L1 ∧ drop k (L1 ++ L2) = L2.
      { destruct (decide (k ≤ length ys)).
        - rewrite take_app_length' ?drop_app_length' //; rewrite HL1 length_take; lia.
        - have HL2' : L2 = [] by apply nil_length_inv; rewrite HL2 length_drop; lia.
          rewrite HL2' app_nil_r take_ge ?drop_ge //; rewrite HL1 length_take; lia. }
      rewrite Ht Hd !lty_rfn_pshape_join; [|by apply lty_sshape_pshape..].
      iIntros "[B1 B2] %HF". iEval (rewrite -(take_drop (k * syn_bsize 𝔄) F)).
      iApply sfrepr_app.
      { rewrite length_take HF HL1 length_take. nia. }
      iSplitL "B1".
      + iDestruct (IH1 with "B1") as "B1"; [by intros ? [= <-]|done|]. cbn [rfn_sfrepr].
        iApply "B1". iPureIntro. rewrite length_take HF -/L1 HL1 length_take. nia.
      + iDestruct (IH2 with "B2") as "B2"; [by intros ? [= <-]|done|]. cbn [rfn_sfrepr].
        iApply "B2". iPureIntro. rewrite length_drop HF -/L2 HL2 length_drop. nia.
    - constructor.
    - intros 𝔄 𝔄l lts _ IH. constructor; [by intros ? [=]|done].
    - intros 𝔄 𝔄l lt lts _ Hl IH _ IHs. constructor; [|done]. intros ? [= <-]. by split.
  Qed.

  (** The fancy values of the witnesses of the elements of a slice refinement. *)
  Definition rfn_sfval {𝔄} : prfn 𝔄 → ~~𝔄 → Prop :=
    match 𝔄 return prfn 𝔄 → ~~𝔄 → Prop with
    | sliceₛ 𝔅 => λ r ys, (λ e, syn_fval (prfn_wit e)) <$> prfn_list r = syn_fval <$> ys
    | _ => λ _ _, True
    end.

  Lemma mapM_ext_fmap {A B C} (f: A → option C) (g: B → option C) l1 l2 :
    f <$> l1 = g <$> l2 → mapM f l1 = mapM g l2.
  Proof.
    revert l2. induction l1 as [|a l1 IH]; intros [|b l2]; simpl; try done.
    intros [= Hab Hl]. rewrite Hab (IH l2 Hl). done.
  Qed.

  (** The witness of the refinement of a known sized place of [lty_vcleaf] has the fancy
      value of the value of the place. *)
  Lemma vcleaf_rfn_fval_gen :
    (∀ 𝔄 lt, lty_vcleaf 𝔄 lt → ∀ y ζm q, syn_sized 𝔄 → lty_vknown lt →
      syn_fval (prfn_wit (lty_rfn lt y ζm q)) = syn_fval y) ∧
    (∀ 𝔄l lts, ltys_vcleaf 𝔄l lts → ∀ ζm q j ys, forallb syn_sized 𝔄l →
      foldr andb true (hcmap (λ 𝔅 lt, syn_sized 𝔅 && lty_vknown lt) lts) →
      plist_to_list (pmap (λ _ r, syn_fval (prfn_wit r)) (fields_rfn ζm q lts j ys)) =
      plist_to_list (pmap (λ _ x, syn_fval x) ys)) ∧
    (∀ 𝔄 lt, slty_vcleaf 𝔄 lt → ∀ y ζm q, (∀ 𝔅, 𝔄 = sliceₛ 𝔅 → syn_sized 𝔅) → lty_vknown lt →
      rfn_sfval (lty_rfn lt y ζm q) y) ∧
    (∀ 𝔄l lts, ultys_vcleaf 𝔄l lts →
      HForall (λ 𝔅 ol, ∀ lt, ol = Some lt → lty_vcleaf 𝔅 lt ∧ ∀ y ζm q, syn_sized 𝔅 → lty_vknown lt →
        syn_fval (prfn_wit (lty_rfn lt y ζm q)) = syn_fval y) lts).
  Proof.
    apply lty_vcleaf_comb.
    - intros 𝔄 ty y ζm q _ _. by rewrite /= prfn_wit_inl.
    - intros 𝔄 lt β Hsh y ζm q Hs _. cbn [lty_rfn]. rewrite lty_rfn_wit //; [by left|].
      intros 𝔅 ->. by apply syn_sized_slice in Hs.
    - intros 𝔄l Ly lts Hs _ IH y ζm q _ Hk. move: Hk; cbn [lty_vknown]; move=> /andb_True [_ Hk].
      rewrite lty_rfn_struct.
      change (syn_fval (𝔄:=structₛ Ly 𝔄l) (prfn_wit (𝔄:=structₛ Ly 𝔄l) (inr ?rs))) with
        ((λ fvs, FVTuple (fv_top <$> fvs)) <$>
          mapM id (plist_to_list (pmap (λ _ x0, syn_fval x0) (pmap (λ _ r', prfn_wit r') rs)))).
      rewrite plist_pmap_fval_wit IH //.
    - intros 𝔄 n ? ty lt Hs _ Hsl IH y ζm q _ Hk. cbn [lty_rfn lty_vknown] in Hk |- *.
      have Hsh := slty_vcleaf_sshape _ Hsl.
      have Hlen : length (prfn_list (lty_rfn lt (array_to_list y) ζm (fcode 0 ++ q))) = n.
      { by rewrite length_lty_rfn_sshape // length_array_to_list. }
      have ? : Sized 𝔄 by rewrite /Sized.
      rewrite -!syn_fval_array_to_list.
      change (prfn_wit (𝔄:=arrayₛ n 𝔄) (inr ?rs)) with (pmap (λ _ r', prfn_wit r') rs).
      rewrite array_to_list_parray parray_to_list_pmap parray_to_list_set //.
      have := IH (array_to_list y) ζm (fcode 0 ++ q) ltac:(by intros ? [= <-]) Hk. cbn [rfn_sfval].
      intros H. cbn [syn_fval]. f_equal. apply mapM_ext_fmap. by rewrite -H -list_fmap_compose.
    - intros 𝔄 n lt Hz _ _ y ζm q _ _. destruct y as [[l' bs] y0].
      have H := prfn_pmeta_syn_sized (lty_rfn lt y0 ζm (false :: q)) y0 Hz. rewrite /prfn_pmeta in H.
      cbn [lty_rfn prfn_wit]. rewrite /syn_fval. cbn [syn_val fst snd]. by rewrite H.
    - intros 𝔄 n lt _ Hsl _ y ζm q _ _. destruct y as [[l' bs] y0].
      have Hsh := slty_vcleaf_sshape _ Hsl.
      have H := lty_rfn_pmeta lt y0 ζm (false :: q) (lty_sshape_pmok _ Hsh). rewrite /prfn_pmeta in H.
      cbn [lty_rfn prfn_wit]. rewrite /syn_fval. cbn [syn_val fst snd]. by rewrite H.
    - done.
    - intros 𝔄l UL tyl lts _ IH y ζm q _ Hk. rewrite HForall_hlookup_iff in IH.
      rewrite lty_rfn_union. case_decide as Hpx; [|by rewrite /prfn_dummy prfn_wit_inl].
      cbn [prfn_wit syn_fval fst snd]. f_equal. apply list_eq=> k.
      destruct (decide (k < length 𝔄l)) as [Hk'|Hk']; last first.
      { rewrite !lookup_ge_None_2 // length_plist_to_list; lia. }
      rewrite -(fin_to_nat_to_fin _ _ Hk') !(plist_to_list_pmap_lookup (λ X (o: option _), _)).
      set j := nat_to_fin Hk'. f_equal.
      rewrite plookup_pmap uentries_rfn_lookup.
      have Hs := proj1 (upat_p_eq _ _) Hpx j.
      destruct (lts +!! j) as [lt|] eqn:Hj.
      + unfold indep_interp_of_syn_type in *. destruct (y.2 -!! j) as [yj|] eqn:Ey; simpl; [|done].
        have Hkj : lty_vknown lt.
        { have Hk0 := Is_true_eq_true _ Hk. cbn [lty_vknown] in Hk0.
          rewrite foldr_andb_true_iff Forall_lookup in Hk0.
          apply Is_true_eq_left. apply (Hk0 (fin_to_nat j)). by rewrite hcmap_lookup Hj. }
        destruct (IH j lt Hj) as [Hl IHj]. f_equal. apply IHj; [|done].
        exact (vcleaf_vknown_sized lt Hl Hkj).
      + unfold indep_interp_of_syn_type in *. destruct (y.2 -!! j) as [yj|] eqn:Ey; simpl; [|done].
        exfalso. by destruct (proj1 Hs (mk_is_Some _ _ eq_refl)).
    - done.
    - intros 𝔄 𝔄l lt lts _ IH _ IHs ζm q j ys Hs Hk. move: Hs => /andb_True [Hs1 Hs2].
      move: Hk => /= /andb_True [/andb_True [_ Hk1] Hk2]. cbn.
      rewrite (IH (phd ys)) //. destruct ys as [y ys]. simpl. f_equal. by apply IHs.
    - intros 𝔄 n lt _ IH ys ζm q Hz Hk. have Hs := Hz 𝔄 eq_refl.
      move: Hk; cbn [lty_vknown]; move=> /andb_True [_ Hk]. cbn [lty_rfn prfn_list rfn_sfval].
      rewrite fmap_app -{3}(take_drop n ys) fmap_app. f_equal.
      + apply list_eq=> j. rewrite !list_lookup_fmap list_lookup_imap.
        unfold indep_interp_of_syn_type in *. destruct (take n ys !! j) as [y|]; [|done]. simpl. f_equal. by apply IH.
      + rewrite -list_fmap_compose. apply list_fmap_ext=> j y _ /=. by rewrite prfn_wit_inl.
    - intros 𝔄 l0 r0 px _ Hl IH1 Hr IH2 ys ζm q Hz Hk.
      have Hs1 := slty_vcleaf_sshape _ Hl. have Hs2 := slty_vcleaf_sshape _ Hr.
      move: Hk; cbn [lty_vknown]; move=> /andb_True [/andb_True [_ Hk1] Hk2]. cbn [lty_rfn prfn_list rfn_sfval].
      rewrite (fmap_app (λ e : prfn 𝔄, syn_fval (prfn_wit e))).
      transitivity ((syn_fval <$> take (px_len px (length ys)) ys) ++
        (syn_fval <$> drop (px_len px (length ys)) ys)); [|by rewrite -fmap_app take_drop].
      have H1 := IH1 (take (px_len px (length ys)) ys) ζm (fcode 0 ++ q) Hz Hk1.
      have H2 := IH2 (drop (px_len px (length ys)) ys) ζm (fcode 1 ++ q) Hz Hk2.
      cbn [rfn_sfval] in H1, H2. rewrite (lty_rfn_sshape _ _ _ _ Hs1) in H1.
      rewrite (lty_rfn_sshape _ _ _ _ Hs2) in H2. by rewrite H1 H2.
    - constructor.
    - intros 𝔄 𝔄l lts _ IH. constructor; [by intros ? [=]|done].
    - intros 𝔄 𝔄l lt lts _ Hl IH _ IHs. constructor; [|done]. intros ? [= <-]. by split.
  Qed.

  (** The padding of an array guarded at [G]: its padding at any bytes of its size. *)
  Lemma struct_pad_array_vpad n 𝔄 pm l :
    struct_pad (array_lay n 𝔄) (replicate n 𝔄) l ⊣⊢
      struct_vpad_at (array_lay n 𝔄) false (replicate n 𝔄) pm l
        (replicate (struct_size (array_lay n 𝔄) (replicate n 𝔄)) inhabitant).
  Proof.
    iSplit.
    - iIntros "[_ %Hal]". iApply struct_vpad_at_array. by rewrite syn_align_array in Hal.
    - iIntros "[Pd %Hal]". iSplit; [|done]. iDestruct "Pd" as "[% Pd]". iExists _. by iFrame.
  Qed.

  (** The guards of the elements of an array and a guard of its padding give a guard of its
      bytes. *)
  Lemma bytes_grd_array_pad {𝔄} G F k n `{!ArrayLen n} (ty: type 𝔄) l (xs: ~~(arrayₛ n 𝔄)) :
    ptr_valid_range l (n * syn_bsize 𝔄) →
    (G &&{F; k}&&> struct_pad (array_lay n 𝔄) (replicate n 𝔄) l) -∗
    ([∗ list] j ↦ x ∈ array_to_list xs, bytes_grd G F k ty (l +ₗ (j * syn_bsize 𝔄)%nat) x) -∗
    bytes_grd G F k (array_ty n ty) l xs.
  Proof.
    iIntros (Hv) "#Gp #Gs".
    iApply (bytes_grd_struct_r _ _ _ (array_lay n 𝔄) _ (hreplicate n ty) with "[] [%] []").
    - rewrite struct_offsets_array /array_offsets fields_frz_grd_array. done.
    - by rewrite /struct_size struct_lay_array_syn.
    - iExists (replicate (struct_size (array_lay n 𝔄) (replicate n 𝔄)) inhabitant).
      iApply (guards_weaken_rhs_wand with "Gp"). iIntros "!> P".
      iDestruct (bi.equiv_entails_1_1 _ _ (struct_pad_array_vpad n 𝔄 (syn_pmeta xs) l) with "P") as "$".
      iIntros "Q". by iApply (bi.equiv_entails_1_2 _ _ (struct_pad_array_vpad n 𝔄 (syn_pmeta xs) l)).
  Qed.

  Lemma shr_view_array_of_slice_view_pad {𝔄} κ n `{!ArrayLen n} (ty: type 𝔄) (xs: ~~(arrayₛ n 𝔄))
      d g tid l :
    syn_sized 𝔄 → ptr_valid_range l (n * syn_bsize 𝔄) →
    (@[κ] &&{↑NllftG; g+1}&&> struct_pad (array_lay n 𝔄) (replicate n 𝔄) l) -∗
    slice_view κ ty (array_to_list xs) d g tid l -∗ shr_view κ (array_ty n ty) xs d g tid l.
  Proof.
    intros Hnz Hv. have ? : Sized 𝔄 by done.
    rewrite shr_view_sized array_ty_shr_slice /slice_view.
    setoid_rewrite shr_view_sized. iIntros "#Gp #V". iSplit.
    - iApply (bytes_grd_array_pad with "Gp"); [done..|]. iApply (big_sepL_impl with "V").
      iIntros "!>" (???) "($ & _)".
    - iApply (big_sepL_impl with "V"). iIntros "!>" (???) "(_ & $)".
  Qed.

  (** The sharing predicate of a union from those of its entries. *)
  Lemma union_ty_shr_all {𝔄l} UL (tyl: typel 𝔄l) κ cs (xs: plist (λ 𝔅, option (~~𝔅)) 𝔄l) d g tid :
    ([∗ list] j ∈ finite.fin_enum (length 𝔄l), oprop (λ y, (tyl +!! j).(ty_shr) κ y d g tid) (xs -!! j)) ⊢
      (union_ty UL tyl).(ty_shr) κ (cs, xs) d g tid.
  Proof.
    induction tyl as [|𝔄 𝔄l ty tyl IH] in xs |- *; [by iIntros "_"|].
    destruct xs as [o xs]. rewrite /= big_sepL_fmap /=. iIntros "[A B]".
    iDestruct (IH xs with "B") as "B". iFrame.
  Qed.

  (** A guard of a point proposition [P] and guards of [Q x a] give a guard of [P] and of the
      pure facts that [P] and [Q x a] imply together. *)
  Lemma guards_and_pure_list {A B} G F n (P: iProp Σ) (Q: A → B → iProp Σ) (φ: A → Prop)
      (xs: list A) :
    point_prop P → (∀ x a, x ∈ xs → P ∧ Q x a ⊢ ⌜φ x⌝) →
    (G &&{F; n}&&> P) -∗ ([∗ list] x ∈ xs, ∃ a, G &&{F; n}&&> Q x a) -∗
    G &&{F; n}&&> (P ∗ ⌜Forall φ xs⌝).
  Proof.
    intros HP. induction xs as [|x xs IH]; iIntros (Hφ) "#GP Gs".
    - iApply (guards_weaken_rhs_wand with "GP"). iIntros "!> $". iSplit; [done|]. by iIntros "[$ _]".
    - rewrite big_sepL_cons. iDestruct "Gs" as "[(%a & #Gx) Gs]".
      iDestruct (IH with "GP Gs") as "#G'".
      { intros y b Hy. apply Hφ. by apply elem_of_list_further. }
      iApply (guards_and_point with "G' Gx"); [apply point_prop_sep; [done|apply point_prop_of_pers; apply _]|].
      iIntros "H". iAssert (⌜φ x⌝ ∧ (P ∗ ⌜Forall φ xs⌝))%I with "[H]" as "[%Hx [$ %Hxs]]".
      { iSplit; [|iDestruct "H" as "[$ _]"]. iApply (Hφ x a); [by apply elem_of_list_here|].
        iSplit; [iDestruct "H" as "[[$ _] _]"|iDestruct "H" as "[_ $]"]. }
      iPureIntro. by constructor.
  Qed.

  Local Lemma concat_nil_Forall {A} (ls: list (list A)) : Forall (λ l, l = []) ls → concat ls = [].
  Proof. induction 1 as [|l ls -> _ IH]; [done|]. by rewrite /= IH. Qed.

  Local Lemma lft_incl_inter_mono κ1 κ1' κ2 κ2' :
    (⊢ κ1 ⊑ κ1') → (⊢ κ2 ⊑ κ2') → ⊢ κ1 ⊓ κ2 ⊑ κ1' ⊓ κ2'.
  Proof.
    iIntros (H1 H2). iApply llftl_incl_glb.
    - iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|iApply H1].
    - iApply llftl_incl_trans; [iApply llftl_intersect_incl_r|iApply H2].
  Qed.

  (** The places of [lty_vcleaf] have no exclusive bytes, and the lifetime of their reads is
      in the intersection of the lifetimes at which their bytes are shared; the bytes of the
      valid fields of their unions are known in their views. *)
  Lemma vcleaf_facts_gen :
    (∀ 𝔄 lt, lty_vcleaf 𝔄 lt → lty_excl lt = [] ∧ (⊢ lty_rlft lt ⊑ lty_blft lt)) ∧
    (∀ 𝔄l lts, ltys_vcleaf 𝔄l lts → Forall (λ ks, ks = []) (hcmap (λ _ lt, lty_excl lt) lts) ∧
      (⊢ foldr (λ κ κ', κ ⊓ κ') static (hcmap (λ _ lt, lty_rlft lt) lts) ⊑
          foldr (λ κ κ', κ ⊓ κ') static (hcmap (λ _ lt, lty_blft lt) lts))) ∧
    (∀ 𝔄 lt, slty_vcleaf 𝔄 lt → (∀ m, slty_excl m lt = []) ∧ (⊢ lty_rlft lt ⊑ lty_blft lt)) ∧
    (∀ 𝔄l lts, ultys_vcleaf 𝔄l lts → Forall (λ ks, ks = []) (ults_excl lts) ∧ ults_vknown lts ∧
      (⊢ foldr (λ κ κ', κ ⊓ κ') static
          (hcmap (λ _ ol, match ol with Some lt => lty_rlft lt | None => static end) lts) ⊑
        ults_blft lts)).
  Proof.
    apply lty_vcleaf_comb.
    - intros 𝔄 ty. split; [done|iApply lft_incl_refl].
    - intros 𝔄 lt β Hsh. split; [by apply (lty_shrinb_excl lt false)|iApply lft_incl_refl].
    - intros 𝔄l Ly lts Hnz _ (Hx & Hl). split; [|done].
      apply concat_nil_Forall. apply Forall_lookup=> j ks Hj.
      apply lookup_zip_with_Some in Hj as (o & ks' & -> & _ & Hks').
      by rewrite (Forall_lookup_1 _ _ _ _ Hx Hks').
    - intros 𝔄 n ? ty lt Hnz _ _ (Hx & Hl). split; [apply Hx|done].
    - intros 𝔄 n lt Hz _ (_ & Hl). split; [done|iApply lft_incl_static].
    - intros 𝔄 n lt Hz _ (_ & Hl). split; [done|iApply lft_incl_static].
    - intros 𝔄l EL tyl i lt Hnz _ (Hx & Hl). split; [by rewrite /= Hx|done].
    - intros 𝔄l UL tyl lts _ (Hx & Hk & Hl). split; [|done].
      rewrite lty_excl_union. by apply union_excl_nil.
    - split; [constructor|iApply lft_incl_refl].
    - intros 𝔄 𝔄l lt lts _ (Hx1 & Hl1) _ (Hx & Hl). split; [by constructor|by apply lft_incl_inter_mono].
    - intros 𝔄 n lt _ (Hx & Hl). split; [|done]. intros m.
      cbn [slty_excl]. rewrite Hx. apply concat_nil_Forall, Forall_fmap, Forall_true=> j. done.
    - intros 𝔄 l r px _ _ (Hx1 & Hl1) _ (Hx2 & Hl2).
      split; [intros m; destruct m; by rewrite /= Hx1 Hx2|by apply lft_incl_inter_mono].
    - split_and!; [constructor|done|iApply lft_incl_refl].
    - intros 𝔄 𝔄l lts _ (Hx & Hk & Hl). split_and!; [by constructor|done|].
      apply lft_incl_inter_mono; [iApply lft_incl_refl|done].
    - intros 𝔄 𝔄l lt lts Hvk _ (Hx1 & Hl1) _ (Hx & Hk & Hl). split_and!.
      + rewrite /ults_excl /=. by constructor.
      + by apply andb_prop_intro.
      + by apply lft_incl_inter_mono.
  Qed.

  (** The masks of the entries of a slice refinement are [None]. *)
  Definition rfn_snone {𝔄} : prfn 𝔄 → Prop :=
    match 𝔄 return prfn 𝔄 → Prop with
    | sliceₛ _ => λ r, Forall (λ e, ∀ n π, prfn_bmask e n π = replicate n None) (prfn_list r)
    | _ => λ _, True
    end.

  Lemma smask_none {𝔅} (es: list (prfn 𝔅)) n π :
    Forall (λ e, ∀ n π, prfn_bmask e n π = replicate n None) es → smask es n π = replicate n None.
  Proof.
    intros H. apply fill_fields_none, Forall_lookup=> j [o mk]. rewrite list_lookup_imap.
    destruct (es !! j) as [e|] eqn:He; [|done]. intros [= <- <-]. simpl.
    by rewrite (Forall_lookup_1 _ _ _ _ H He) length_replicate.
  Qed.

  Notation lview κ m segs := (λ 𝔅 (lt: lty 𝔅), lty_view lt κ m segs).

  (** The view of an enum at the refinement of its variant: the guard of the rest of its bytes
      and the view of its payload. *)
  Lemma view_sum_prfn_sum κ EL {𝔅l} (tyl: typel 𝔅l) i child (r: prfn (𝔅l !!ₗ i)) d g tid l :
    view_sum κ EL tyl i child (prfn_sum i r) d g tid l ⊣⊢
      enum_rest_grd (@[κ]) (g+1) EL 𝔅l i l ∗ child r d g tid (l +ₗ enum_offset EL 𝔅l i).
  Proof. by rewrite /view_sum /prfn_sum psum_proj_pinj. Qed.

  (** The view of a compound place gives its shared view, at the lifetime of the view and
      those of its shared-blocked leaves ([lty_rlft]), and its refinement has no mask. *)
  Definition vcleaf_vstmt κ {𝔄} (lt: lty 𝔄) : Prop :=
    ∀ m segs y ζm q d g tid l, syn_sized 𝔄 → ptr_valid_range l (syn_bsize 𝔄) →
      lty_view lt κ m segs (lty_pat lt) (lty_rfn lt y ζm q) d g tid l ⊢
      lty_view lt κ m segs (lty_pat lt) (lty_rfn lt y ζm q) d g tid l ∗
        □ node_view (κ ⊓ lty_rlft lt) (lty_fold lt) y d g tid l ∗
        ⌜∀ n π, prfn_bmask (lty_rfn lt y ζm q) n π = replicate n None⌝.

  Lemma vcleaf_view_gen κ :
    (∀ 𝔄 lt, lty_vcleaf 𝔄 lt → vcleaf_vstmt κ lt) ∧
    (∀ 𝔄l lts, ltys_vcleaf 𝔄l lts → ∀ m segs ζm q j ys offsets d g tid l, forallb syn_sized 𝔄l →
      length offsets = length 𝔄l →
      (∀ k (o: nat) 𝔅, offsets !! k = Some o → 𝔄l !! k = Some 𝔅 → ptr_valid_range (l +ₗ o) (syn_bsize 𝔅)) →
      fields_node offsets (hmap (lview κ m segs) lts) (hcmap (λ _ lt, lty_pat lt) lts)
        (fields_rfn ζm q lts j ys) d g tid l ⊢
      fields_node offsets (hmap (lview κ m segs) lts) (hcmap (λ _ lt, lty_pat lt) lts)
        (fields_rfn ζm q lts j ys) d g tid l ∗
      □ fields_shr_view (κ ⊓ foldr (λ κ κ', κ ⊓ κ') static (hcmap (λ _ lt, lty_rlft lt) lts))
          (hmap (λ _ lt, lty_fold lt) lts) offsets d g tid l ys ∗
      ⌜pforall (λ _ r, ∀ n π, prfn_bmask r n π = replicate n None) (fields_rfn ζm q lts j ys)⌝) ∧
    (∀ 𝔄 lt, slty_vcleaf 𝔄 lt → ∀ m segs y ζm q d g tid l, (∀ 𝔅, 𝔄 = sliceₛ 𝔅 → syn_sized 𝔅) →
      ptr_valid_range l (syn_vbsize y) →
      lty_view lt κ m segs (lty_pat lt) (lty_rfn lt y ζm q) d g tid l ⊢
      lty_view lt κ m segs (lty_pat lt) (lty_rfn lt y ζm q) d g tid l ∗
        □ node_view (κ ⊓ lty_rlft lt) (lty_fold lt) y d g tid l ∗ ⌜rfn_snone (lty_rfn lt y ζm q)⌝) ∧
    (∀ 𝔄l lts, ultys_vcleaf 𝔄l lts →
      HForall (λ 𝔅 ol, ∀ lt, ol = Some lt → lty_vcleaf 𝔅 lt ∧
        vcleaf_vstmt κ lt) lts).
  Proof.
    apply lty_vcleaf_comb.
    - intros 𝔄 ty m segs y ζm q d g tid l Hs _. have ? : Sized 𝔄 := Hs.
      rewrite node_view_sized. iIntros "V".
      iDestruct (lty_rleaf_shared _ ty static κ m segs y d g tid l with "V") as "[$ #S]";
        [constructor|done|]. iSplit; [done|]. iPureIntro. intros n π. by rewrite /= prfn_bmask_inl.
    - intros 𝔄 lt β Hsh m segs y ζm q d g tid l Hs _. have ? : Sized 𝔄 := Hs.
      rewrite node_view_sized. destruct (lty_ofty_case lt) as [[ty ->]|Hn].
      { iIntros "V". iDestruct (lty_rleaf_shared _ ty β κ m segs y d g tid l with "V") as "[$ #S]";
          [by constructor|done|]. iSplit; [done|]. iPureIntro. intros n π. by rewrite /= prfn_bmask_inl. }
      (* A shared-blocked compound place: its view is its shared view. *)
      have He : ∀ 𝔅, 𝔄 = sliceₛ 𝔅 → syn_sized 𝔅 by intros ? ->; apply syn_sized_slice in Hs.
      rewrite /= Hn /=. iIntros "#V". iFrame "V". iDestruct "V" as (y' Hy') "V'".
      have Hm := prfn_sval_bmask _ _ _ _ Hy'.
      rewrite (lty_rfn_sval_exact lt Hsh (or_introl Hs) He _ _ _ _ Hy'). iSplit; [done|].
      iPureIntro. intros n π. exact (prfn_sval_bmask _ _ n π Hy').
    - intros 𝔄l Ly lts Hnz _ IH m segs y ζm q d g tid l _ Hv.
      have Hmk : pforall (λ _ r, ∀ n π, prfn_bmask r n π = replicate n None) (fields_rfn ζm q lts 0 y) →
        ∀ n π, prfn_bmask (lty_rfn (GStructLty Ly false lts) y ζm q) n π = replicate n None.
      { intros H n π. rewrite lty_rfn_struct. by apply struct_bmask_none. }
      rewrite lty_rfn_struct /=. iIntros "[Fs #Pd]".
      have Hb := struct_fields_bounds Ly 𝔄l.
      iDestruct (IH m segs with "Fs") as "[$ [#Vs %Hm]]";
        [done|apply length_struct_offsets| |].
      { intros k o 𝔅 Ho H𝔅. apply (ptr_valid_range_shift _ _ _ _ Hv).
        have Hf : struct_fields Ly 𝔄l !! k = Some (o, syn_mty 𝔅).
        { by rewrite /struct_fields lookup_zip_with Ho list_lookup_fmap H𝔅. }
        exact (Forall_lookup_1 _ _ _ _ Hb Hf). }
      iFrame "Pd". iSplit; [|iPureIntro; exact (Hmk Hm)]. iModIntro.
      have ? : Sized (structₛ Ly 𝔄l) by done.
      rewrite ?node_view_sized shr_view_struct //. iSplit.
      + iApply (fields_shr_view_lft_mono with "[] Vs").
        iApply llftl_incl_glb; [iApply llftl_intersect_incl_l|iApply llftl_intersect_incl_r].
      + iSplit; [done|]. iDestruct "Pd" as (bs) "Pd". iExists bs.
        iApply (guards_transitive_right with "[] Pd"). iApply llftl_intersect_incl_l.
    - intros 𝔄 n ? ty lt Hnz Hfold Hs IH m segs y ζm q d g tid l _ Hv.
      have Hsh := slty_vcleaf_sshape _ Hs. rewrite syn_bsize_array in Hv.
      have Hmk : rfn_snone (lty_rfn lt (array_to_list y) ζm (fcode 0 ++ q)) →
        ∀ n' π, prfn_bmask (lty_rfn (AsSliceLty n ty lt) y ζm q) n' π = replicate n' None.
      { intros H n' π. cbn [lty_rfn]. rewrite prfn_bmask_array;
          [|by rewrite length_lty_rfn_sshape // length_array_to_list].
        by apply smask_none. }
      rewrite /= /view_asslice parray_to_list_set;
        [|by rewrite length_lty_rfn_sshape // length_array_to_list].
      rewrite -(lty_rfn_sshape lt) //. iIntros "[V #Gp]".
      iDestruct (IH m segs with "V") as "[$ [#N %Hm]]"; [by intros ? [= <-]|by rewrite /= length_array_to_list|].
      iFrame "Gp". iSplit; [|iPureIntro; exact (Hmk Hm)]. iModIntro. rewrite /= Hfold.
      iApply (shr_view_array_of_slice_view_pad with "[] [N]"); [done|done| |].
      + iApply (guards_transitive_right with "[] Gp"). iApply llftl_intersect_incl_l.
      + iApply "N"; iPureIntro; [done|done].
    - (* A box: the guard of its pointer cell, the facts of its pointee's location and the
         shared view of its pointee give its shared view. *)
      intros 𝔄 n lt Hz _ IH m segs y ζm q d g tid l _ Hv. have ? : Sized 𝔄 := Hz.
      destruct y as [[l' bs] y0]. cbn [lty_view lty_pat lty_rfn pat_own lty_fold lty_rlft].
      rewrite /view_own. iIntros "(#Gp & %Hd & %Hok & #Vp & %Hbl & V)".
      have Hpm0 : prfn_pmeta (lty_rfn lt y0 ζm (false :: q)) = syn_pmeta y0
        by apply prfn_pmeta_syn_sized.
      have Hok' := proj1 (oroot_ok_pmeta l' y0 _ Hpm0) Hok.
      have Hv' : ptr_valid_range l' (syn_bsize 𝔄) by rewrite -(syn_vbsize_sized y0); [apply Hok'|done].
      iDestruct (IH (m + 1) [] y0 ζm (false :: q) (pred d) g tid l' with "V") as "[V [#N _]]"; [done..|].
      iSplitL "V".
      { by iFrame "Gp Vp V". }
      iSplit; [|done].
      iEval (rewrite Hpm0 (syn_pmeta_sized y0 Hz)) in "Gp". iDestruct "Gp" as (bp) "Gp".
      rewrite !node_view_sized. iDestruct "N" as "(Pt & Shr)".
      iDestruct (vbytes_grd_valid with "Pt") as %Hvv.
      iModIntro. rewrite shr_view_sized. destruct d as [|d']; [done|]. iSplit; [iSplit|].
      + iPureIntro. rewrite -(ty_bsize_eq (own_ty n (lty_fold lt))) in Hv. exact Hv.
      + iExists (inr <$> bp).
        iApply (guards_transitive_right with "[] [Gp]"); [iApply llftl_intersect_incl_l|].
        iApply (guards_weaken_rhs_wand with "Gp"). iIntros "!> C".
        rewrite bytes_frz_box_gen /= (syn_pmeta_sized y0 Hz). iSplitL. { iExists bp. by iFrame. }
        iIntros "(%bs' & %Heq & C)". apply (inj (fmap inr)) in Heq as ->. done.
      + iSplit; [done|]. iSplit; [iApply (vptr_ok_pmeta_wand with "Vp"); exact Hpm0|].
        iNext. by iFrame "Pt Shr".
    - (* A box with a slice pointee: as a box with a sized pointee; the shared view of the
         pointee is that of the slice of its elements, at the facts of the box
         ([node_view_box_pointee]). *)
      intros 𝔄 n lt Hnz Hs IH m segs y ζm q d g tid l _ Hv.
      have Hsh := slty_vcleaf_sshape _ Hs.
      destruct y as [[l' bs] y0]. cbn [lty_view lty_pat lty_rfn pat_own lty_fold lty_rlft].
      rewrite /view_own. iIntros "(#Gp & %Hd & %Hok & #Vp & %Hbl & V)".
      have Hpm0 : prfn_pmeta (lty_rfn lt y0 ζm (false :: q)) = syn_pmeta y0
        by apply lty_rfn_pmeta, lty_sshape_pmok.
      have Hok' : oroot_ok l' y0 := proj1 (oroot_ok_pmeta l' y0 _ Hpm0) Hok.
      iDestruct (IH (m + 1) [] y0 ζm (false :: q) (pred d) g tid l' with "V") as "[V [#N _]]";
        [by intros ? [= <-]|by destruct Hok'|].
      iSplitL "V".
      { by iFrame "Gp Vp V". }
      iSplit; [|done].
      iDestruct (node_view_box_pointee lt _ y0 _ g tid l' y0 with "N") as "#N'";
        [right; by split|done|done|].
      iEval (rewrite Hpm0) in "Gp". iDestruct "Gp" as (bp) "Gp".
      iDestruct "N'" as "(Pt & Shr)". iDestruct (vbytes_grd_valid with "Pt") as %Hvv.
      iModIntro. rewrite node_view_sized shr_view_sized. destruct d as [|d']; [done|].
      iSplit; [iSplit|].
      + iPureIntro. rewrite -(ty_bsize_eq (own_ty n (lty_fold lt))) in Hv. exact Hv.
      + iExists (inr <$> bp).
        iApply (guards_transitive_right with "[] [Gp]"); [iApply llftl_intersect_incl_l|].
        iApply (guards_weaken_rhs_wand with "Gp"). iIntros "!> C".
        rewrite bytes_frz_box_gen /=. iSplitL. { iExists bp. by iFrame. }
        iIntros "(%bs' & %Heq & C)". apply (inj (fmap inr)) in Heq as ->. done.
      + iSplit; [done|]. iSplit; [iApply (vptr_ok_pmeta_wand with "Vp"); exact Hpm0|].
        iNext. by iFrame "Pt Shr".
    - (* An enum at a variant: the guard of the rest of its bytes and the shared view of its
         payload give its shared view. *)
      intros 𝔄l EL tyl i lt Hnz _ IH m segs y ζm q d g tid l Hs Hv.
      have Hzi := Hnz. have ? : Sized (𝔄l !!ₗ i) := Hzi.
      have ? : Sized (enumₛ EL 𝔄l) := Hs.
      cbn [lty_view lty_pat lty_rfn lty_fold lty_rlft pat_sum].
      destruct (psum_proj i y) as [y0|] eqn:Hy; last first.
      { rewrite /prfn_dummy /view_sum. by iIntros "[]". }
      have Hy' := psum_proj_Some _ _ _ Hy. subst y.
      rewrite view_sum_prfn_sum.
      iIntros "[#R V]".
      iDestruct (IH m segs y0 ζm (false :: q) d g tid (l +ₗ enum_offset EL 𝔄l i) with "V") as "[$ [#N %Hm]]";
        [done| |].
      { apply (ptr_valid_range_shift _ _ _ _ Hv). rewrite syn_bsize_enum. apply enum_offset_bound. }
      iSplit; [done|]. iSplit.
      + iModIntro. rewrite !node_view_sized.
        iApply (shr_view_sum with "[] N"); [done|done|].
        iDestruct "R" as (b1 b2) "R". iExists b1, b2.
        iApply (guards_transitive_right with "[] R"). iApply llftl_intersect_incl_l.
      + iPureIntro. intros n π. rewrite prfn_bmask_sum Hm. apply list_inserts_replicate_none.
    - (* An unfolded union whose valid fields are known and have no exclusive bytes: its bytes
         in its view are its chunks (no mask). The bytes of a field without cells are those
         of its own guard (they agree with them, [gfbytes_and_agree]); a field that may have
         cells is a leaf, whose byte facts in the view of the union ([ubfacts]) represent its
         value, and its guard gives the move rights of its cells (apart from the other
         fields). Together they give the guard of the bytes of the union
         ([bytes_frz_g_union_fold_all]). *)
      intros 𝔄l UL tyl lts Hu IH m segs y ζm q d g tid l _ Hv.
      destruct (proj2 (proj2 (proj2 vcleaf_facts_gen)) _ _ Hu) as (Hex & Hkn & Hlb).
      rewrite HForall_hlookup_iff in IH.
      set κu := foldr (λ κ κ', κ ⊓ κ') static
        (hcmap (λ _ ol, match ol with Some lt => lty_rlft lt | None => static end) lts).
      set Tl := uftys tyl (hmap (λ _ ol, match ol with Some lt => Some (lty_fold lt) | None => None end) lts).
      have HT : ∀ j lt, lts +!! j = Some lt → Tl +!! j = lty_fold lt.
      { intros j lt Hj. by rewrite /Tl uftys_hlookup hmap_hlookup Hj. }
      have Hfs : ∀ j: fin (length 𝔄l), ∀ lt, lts +!! j = Some lt →
          lty_vcleaf (𝔄l !!ₗ j) lt ∧ Sized (𝔄l !!ₗ j) ∧
          ptr_valid_range (l +ₗ union_offset UL 𝔄l j) (syn_bsize (𝔄l !!ₗ j)).
      { intros j lt Hj. destruct (IH j lt Hj) as (Hnc & _).
        have Hvj : ptr_valid_range (l +ₗ union_offset UL 𝔄l j) (syn_bsize (𝔄l !!ₗ j)).
        { eapply ptr_valid_range_shift; [exact Hv|]. rewrite syn_bsize_union. apply union_offset_bound. }
        split_and!; [done|by apply (ptr_valid_range_Sized (l +ₗ union_offset UL 𝔄l j))|done]. }
      have Hkn' : ∀ j: fin (length 𝔄l), ∀ lt, lts +!! j = Some lt → lty_vknown lt.
      { intros j lt Hj. have Hk0 := Is_true_eq_true _ Hkn. rewrite /ults_vknown in Hk0.
        rewrite foldr_andb_true_iff Forall_lookup in Hk0.
        apply Is_true_eq_left. apply (Hk0 (fin_to_nat j)). by rewrite hcmap_lookup Hj. }
      destruct y as [rc ys]. rewrite lty_rfn_union. case_decide as Hpx; last first.
      { rewrite /prfn_dummy. cbn [lty_view]. rewrite /view_union. by iIntros "[]". }
      cbn [fst snd]. set rs := uentries_rfn lts ζm q ys.
      have Hsome : ∀ j, is_Some (ys -!! j) ↔ is_Some (lts +!! j).
      { intros j. move: (proj1 (upat_p_eq _ _) Hpx j). done. }
      cbn [lty_view]. rewrite /view_union.
      iIntros "(%Hpc & %X & %fbs & %bπu & %Hf & #Gu & #GB & Vs)".
      (* The views of the valid fields give their shared views. *)
      iAssert ([∗ list] j ∈ finite.fin_enum (length 𝔄l),
          uvchild (hmap (λ _ ol, match ol with Some lt => Some (lty_view lt κ m) | None => None end)
            lts +!! j) ((l, union_chs UL 𝔄l, bπu) :: segs) (pat_nth (pat_sum (lty_pat (UnionLty UL tyl lts))) j) (rs -!! j) d g tid
            (l +ₗ union_offset UL 𝔄l j) ∗
          □ match lts +!! j, ys -!! j with
            | Some lt, Some yj => node_view (κ ⊓ lty_rlft lt) (lty_fold lt) yj d g tid
                (l +ₗ union_offset UL 𝔄l j) ∗
              ⌜∀ n π, prfn_bmask (lty_rfn lt yj ζm (fcode j ++ q)) n π = replicate n None⌝
            | _, _ => True end)%I with "[Vs]" as "Vs".
      { iApply (big_sepL_impl with "Vs"). iIntros "!>" (k j _) "V".
        rewrite /rs uentries_rfn_lookup hmap_hlookup.
        destruct (lts +!! j) as [lt|] eqn:Hj; [|by iFrame].
        destruct (ys -!! j) as [yj|] eqn:Hy; [|by iFrame].
        destruct (IH j lt Hj) as (_ & IHj). destruct (Hfs j lt Hj) as (_ & Hsz & Hvj).
        cbn [uvchild]. rewrite (_: pat_nth _ j = lty_pat lt); [|by rewrite /pat_nth /= hcmap_lookup Hj].
        iDestruct (IHj with "V") as "($ & #N & %Hm)"; [done|done|]. iModIntro. by iFrame "N". }
      iDestruct (big_sepL_sep with "Vs") as "[Vs #Ns]".
      have Hf0 := Hf. destruct Hf as (Hnu & Hlen & Hal & Hpin & Hup & Hms & Hap).
      have HX : ∀ k, k ∉ X.
      { intros k Hk. have := Hnu Hkn k Hk. rewrite union_excl_nil //. set_solver. }
      have Hvalid : ∀ j: fin (length 𝔄l), upat_p rs !! fin_to_nat j = Some true → ∃ lt, lts +!! j = Some lt.
      { intros j Hj. rewrite Hpc hcmap_lookup hmap_hlookup in Hj.
        destruct (lts +!! j) as [lt|]; [by exists lt|].
        by injection Hj. }
      have Hvs : ∀ j: fin (length 𝔄l), is_Some (ys -!! j) → upat_p rs !! fin_to_nat j = Some true.
      { intros j Hj. apply upat_p_lookup_true. rewrite /rs uentries_rfn_lookup.
        destruct (proj1 (Hsome j) Hj) as [lt ->]. destruct Hj as [yj ->]. by eexists. }
      (* The bytes of the union are plain outside the fields that may have cells. *)
      have Hplain : ∀ k fb, fbs !! k = Some fb →
          (∀ j: fin (length 𝔄l), is_Some (ys -!! j) → syn_nocell (𝔄l !!ₗ j) = false →
            ¬ (union_offset UL 𝔄l j ≤ k < union_offset UL 𝔄l j + syn_bsize (𝔄l !!ₗ j))%nat) →
          is_plain fb.
      { intros k fb Hk Hc. apply (Hup k fb Hk (HX k)). intros j Hj Hnc'.
        apply Hc; [|by apply Is_true_false_1]. apply upat_p_lookup_true in Hj.
        by rewrite /rs uentries_rfn_lookup in Hj; destruct (ys -!! j); [eexists|destruct (lts +!! j);
          destruct Hj]. }
      have Hplj : ∀ (j: fin (length 𝔄l)) k fb, is_Some (ys -!! j) → syn_nocell (𝔄l !!ₗ j) →
          (union_offset UL 𝔄l j ≤ k < union_offset UL 𝔄l j + syn_bsize (𝔄l !!ₗ j))%nat →
          fbs !! k = Some fb → is_plain fb.
      { intros j k fb Hj Hn Hr Hk. apply (Hplain k fb Hk). intros i Hi Hni Hri.
        destruct (decide (i = j)) as [->|Hij]; [by rewrite Hni in Hn|].
        have := Hap i j Hij (Hvs i Hi) (Hvs j Hj) (Is_true_false_2 _ Hni). lia. }
      iAssert ⌜∀ j r, rs -!! j = Some r → ∀ n π, prfn_bmask r n π = replicate n None⌝%I as %Hmk.
      { iIntros (j r Hr). have Hin := elem_of_fin_enum j. apply elem_of_list_lookup in Hin as [i Hi].
        iDestruct (big_sepL_lookup with "Ns") as "Nj"; [done|].
        move: Hr. rewrite /rs uentries_rfn_lookup.
        destruct (lts +!! j) as [lt|]; [|done]. destruct (ys -!! j) as [yj|]; [|done].
        iIntros ([= <-]). by iDestruct "Nj" as "[_ %Hm]". }
      destruct Hpin as (_ & Hbc & Hba).
      have Hrc : union_fchunks UL 𝔄l fbs = rc.
      { rewrite (_: fbs = bπu inhabitant); [|apply list_eq=> k; symmetry; by apply Hba, HX].
        rewrite Hbc /prfn_uchunks. apply popt_fold_offset_id.
        intros j a acc Ha. rewrite (Hmk j a Ha). apply uover_none. }
      iSplitL "Vs".
      { iSplit; [done|]. iExists X, fbs, bπu. iSplit; [iPureIntro; exact Hf0|]. by iFrame "Gu GB Vs". }
      iSplit; last first.
      { iPureIntro. intros n π. apply prfn_bmask_union_none. intros j a Ha. by apply (Hmk j a). }
      have Hκu : ⊢ κ ⊓ κu ⊑ κ ⊓ ults_blft lts.
      { iApply lft_incl_inter_mono; [iApply lft_incl_refl|exact Hlb]. }
      (* The guards of the bytes, at the intersection of the lifetimes of the fields. *)
      iAssert (@[κ ⊓ ults_blft lts] &&{↑NllftG; g+1}&&> gfbytes l fbs)%I as "#G0'".
      { iApply (guards_weaken_rhs_wand with "Gu"). iIntros "!> B". rewrite /ubytes_out /gfbytes.
        iSplitL "B".
        - iApply (big_sepL_impl with "B"). iIntros "!>" (k fb _). rewrite decide_False; [|apply HX].
          by iIntros "$".
        - iIntros "B". iApply (big_sepL_impl with "B"). iIntros "!>" (k fb _).
          rewrite decide_False; [|apply HX]. by iIntros "$". }
      iAssert (@[κ ⊓ κu] &&{↑NllftG; g+1}&&> gfbytes l fbs)%I as "#G0".
      { iApply (guards_transitive_right with "[] G0'"). iApply Hκu. }
      set φ := λ j: fin (length 𝔄l), match lts +!! j, ys -!! j with
        | Some lt, Some yj => ∃ fv, syn_fval yj = Some fv ∧ ∃ R,
            frepr R (syn_mty (𝔄l !!ₗ j)) (list_slice (union_offset UL 𝔄l j) (syn_bsize (𝔄l !!ₗ j)) fbs) fv ∧
            reg_wf R
        | _, _ => True end.
      set Q := (λ (j: fin (length 𝔄l)) fbj, match lts +!! j, ys -!! j with
        | Some lt, Some yj => if syn_nocell (𝔄l !!ₗ j)
            then bytes_frz (lty_fold lt) (l +ₗ union_offset UL 𝔄l j) yj fbj
            else lty_bfacts lt (lty_rfn lt yj ζm (fcode j ++ q))
              (list_slice (union_offset UL 𝔄l j) (syn_bsize (𝔄l !!ₗ j)) fbs)
        | _, _ => True end)%I.
      have Hst : ∀ j fbj, j ∈ finite.fin_enum (length 𝔄l) → gfbytes l fbs ∧ Q j fbj ⊢ ⌜φ j⌝.
      { intros j fbj _. rewrite /φ /Q.
        destruct (lts +!! j) as [lt|] eqn:Hj; [|by iIntros]. destruct (ys -!! j) as [yj|] eqn:Hy; [|by iIntros].
        destruct (Hfs j lt Hj) as (Hnc & Hsz & _).
        destruct (syn_nocell (𝔄l !!ₗ j)) eqn:En; last first.
        { (* A field that may have cells: its byte facts. *)
          iIntros "[_ B]". iDestruct (proj1 vcleaf_bfacts_gen _ _ Hnc with "B") as (R fv (HR & Hfv & Hrep & _)) "_".
          { apply (Hkn' j lt Hj). }
          { rewrite /list_slice length_take length_drop Hlen. have := union_offset_bound UL 𝔄l j. lia. }
          rewrite (proj1 vcleaf_rfn_fval_gen _ _ Hnc) in Hfv; [|done|apply (Hkn' j lt Hj)].
          rewrite syn_vmty_sized // in Hrep.
          iPureIntro. exists fv. split; [done|]. by exists R. }
        rewrite bytes_frz_g_split. iIntros "H".
        iAssert ⌜∀ k b b', fbs !! (union_offset UL 𝔄l j + k)%nat = Some (inr b) →
          fbj !! k = Some (inr b') → b = b'⌝%I as %Hag.
        { iApply gfbytes_and_agree. iSplit; [iDestruct "H" as "[$ _]"|iDestruct "H" as "[_ [$ _]]"]. }
        iDestruct "H" as "[_ [_ Hg]]".
        iAssert ⌜Forall is_plain fbj⌝%I as %Hpj.
        { iApply (bytes_frz_g_nocell_plain with "Hg"). by rewrite En. }
        iAssert ⌜length fbj = syn_bsize (𝔄l !!ₗ j)⌝%I as %Hlj.
        { by iApply (bytes_frz_g_length with "Hg"). }
        iDestruct (bytes_frz_g_gcont_g_ex with "Hg") as (fv Hfv _) "(%R & [%Hrep %HR] & _)".
        have Hb := union_offset_bound UL 𝔄l j.
        have Heq : fbj = list_slice (union_offset UL 𝔄l j) (syn_bsize (𝔄l !!ₗ j)) fbs.
        { apply list_eq=> k. rewrite lookup_list_slice. case_decide as Hk.
          - destruct (lookup_lt_is_Some_2 fbj k) as [b' Hb']; [lia|].
            destruct (lookup_lt_is_Some_2 fbs (union_offset UL 𝔄l j + k)) as [b Hb0]; [lia|].
            rewrite Hb' Hb0. destruct (Forall_lookup_1 _ _ _ _ Hpj Hb') as [c' ->].
            destruct (Hplj j (union_offset UL 𝔄l j + k) b (mk_is_Some _ _ Hy) ltac:(by rewrite En)
              ltac:(lia) Hb0) as [c ->].
            by rewrite (Hag k c c' Hb0 Hb').
          - apply lookup_ge_None_2. lia. }
        iPureIntro. exists fv. split; [by rewrite (ty_fval_eq (lty_fold lt))|].
        exists R. rewrite -Heq (ty_mty_eq (lty_fold lt)). done. }
      iAssert ([∗ list] j ∈ finite.fin_enum (length 𝔄l), ∃ fbj, @[κ ⊓ κu] &&{↑NllftG; g+1}&&> Q j fbj)%I
        as "Gs".
      { iApply (big_sepL_impl with "Ns"). iIntros "!>" (k j _) "Nj". rewrite /Q.
        destruct (lts +!! j) as [lt|] eqn:Hj; [|iExists []; iApply guards_true].
        destruct (ys -!! j) as [yj|] eqn:Hy; [|iExists []; iApply guards_true].
        destruct (Hfs j lt Hj) as (_ & Hsz & _).
        destruct (syn_nocell (𝔄l !!ₗ j)) eqn:En.
        - iDestruct "Nj" as "[N _]". rewrite node_view_sized shr_view_sized.
          iDestruct "N" as "[[_ (%fbj & Gj)] _]". iExists fbj.
          iApply (guards_transitive_right with "[] Gj").
          iApply (foldr_inter_incl _ _ (fin_to_nat j)). by rewrite hcmap_lookup Hj.
        - iExists []. iApply (guards_transitive_right with "[] [GB]"); [iApply Hκu|].
          iApply (guards_pers_weaken with "GB"). rewrite (ubfacts_lookup _ _ _ _ j) /ubentry.
          by rewrite hmap_hlookup Hj /rs uentries_rfn_lookup Hj Hy En. }
      iDestruct (guards_and_pure_list _ _ _ _ Q φ _ (mfpk_point _ true (mfpk_gfbytes l fbs)) Hst
        with "G0 Gs") as "#G1".
      (* The guards of the move rights of the cells of the fields that may have cells. *)
      iDestruct (big_sepL_plist_choice (F:=λ _, list fbyte) (λ j fbj,
          @[κ ⊓ κu] &&{↑NllftG; g+1}&&> match lts +!! j, ys -!! j with
            | Some lt, Some yj => if syn_nocell (𝔄l !!ₗ j) then True
                else bytes_frz_g (lty_fold lt) (l +ₗ union_offset UL 𝔄l j) yj fbj
            | _, _ => True end)%I with "[]") as (fbjs) "#GC".
      { iApply (big_sepL_impl with "Ns"). iIntros "!>" (k j _) "Nj".
        destruct (lts +!! j) as [lt|] eqn:Hj; [|iExists []; iApply guards_true].
        destruct (ys -!! j) as [yj|] eqn:Hy; [|iExists []; iApply guards_true].
        destruct (syn_nocell (𝔄l !!ₗ j)); [iExists []; iApply guards_true|].
        destruct (Hfs j lt Hj) as (_ & Hsz & _).
        iDestruct "Nj" as "[N _]". rewrite node_view_sized shr_view_sized.
        iDestruct "N" as "[[_ (%fbj & Gj)] _]". iExists fbj.
        iApply (guards_transitive_right with "[] [Gj]").
        { iApply (foldr_inter_incl _ _ (fin_to_nat j)). by rewrite hcmap_lookup Hj. }
        iEval (rewrite bytes_frz_g_split) in "Gj". iApply (guards_weaken_rhs_sep_r with "Gj"). }
      iDestruct (guards_big_sepL_mfp _ _ _ (λ _ j, match lts +!! j, ys -!! j with
            | Some lt, Some yj => if syn_nocell (𝔄l !!ₗ j) then True
                else bytes_frz_g (lty_fold lt) (l +ₗ union_offset UL 𝔄l j) yj (fbjs -!! j)
            | _, _ => True end%I)
        (λ _ j k, is_Some (ys -!! j) ∧ ¬ syn_nocell (𝔄l !!ₗ j) ∧
          lrange (l +ₗ union_offset UL 𝔄l j) (syn_bsize (𝔄l !!ₗ j)) k) with "GC") as "GC'".
      { intros i j _. destruct (lts +!! j) as [lt|]; [|apply mfp_pers; apply _].
        destruct (ys -!! j) as [yj|] eqn:Ey; [|apply mfp_pers; apply _].
        destruct (syn_nocell (𝔄l !!ₗ j)) eqn:En; [apply mfp_pers; apply _|].
        eapply mfp_mono; [|by apply mfp_bytes_frz_g_syn].
        iIntros "_ !%". intros k [Hn Hk]. split_and!; [by eexists|by intros ?|done]. }
      { intros i i' j j' k Hii Hi Hi' (Hsj & Hnj & Hkj) (Hsj' & _ & Hkj').
        have Hnd : NoDup (finite.fin_enum (length 𝔄l)).
        { change (finite.fin_enum (length 𝔄l)) with (finite.enum (fin (length 𝔄l))).
          apply finite.NoDup_enum. }
        have Hjj : j ≠ j'. { intros ->. apply Hii. by eapply NoDup_lookup. }
        apply (lrange_disj l _ _ _ _ (Hap j j' Hjj (Hvs j Hsj) (Hvs j' Hsj') Hnj) k); [done|done]. }
      iDestruct (guards_mfpk_sep with "G1 GC'") as "G3".
      { apply mfpk_sep; [apply mfpk_gfbytes|apply mfpk_pers; apply _]. }
      { apply mfpk_big_sepL. intros k j _. destruct (lts +!! j); [|apply mfpk_pers; apply _].
        destruct (ys -!! j); [|apply mfpk_pers; apply _].
        destruct (syn_nocell _); [apply mfpk_pers; apply _|apply mfpk_bytes_frz_g]. }
      iModIntro. have ? : Sized (unionₛ UL 𝔄l) by done.
      rewrite node_view_sized shr_view_sized. iSplit; [iSplit|].
      + by rewrite ty_bsize_eq.
      + iExists fbs. iApply (guards_weaken_rhs_point with "G3").
        { rewrite bytes_frz_g_split. apply point_prop_sep; [apply (mfpk_point _ true), mfpk_gfbytes|].
          apply (mfpk_point _ false), mfpk_bytes_frz_g. }
        rewrite bytes_frz_g_split. iIntros "[[$ %Hφ] Gc]". rewrite -Hrc.
        have Hφj : ∀ j yj, ys -!! j = Some yj → ∃ fv, syn_fval yj = Some fv ∧ ∃ R,
            frepr R (syn_mty (𝔄l !!ₗ j)) (list_slice (union_offset UL 𝔄l j) (syn_bsize (𝔄l !!ₗ j)) fbs) fv ∧
            reg_wf R.
        { intros j yj Hy. destruct (proj1 (Hsome j) (mk_is_Some _ _ Hy)) as [lt Hj].
          have Hin := elem_of_fin_enum j. have := proj1 (Forall_forall _ _) Hφ j Hin.
          by rewrite /φ Hj Hy. }
        iApply (bytes_frz_g_union_fold_all with "[Gc]").
        * done.
        * done.
        * intros k fb Hk Hn. apply (Hplain k fb Hk). intros j Hj _. by apply Hn.
        * intros i j Hij Hi Hj Hc. by apply (Hap i j Hij (Hvs i Hi) (Hvs j Hj)).
        * intros j yj Hy. destruct (Hφj j yj Hy) as (fv & Hfv & _). by exists fv.
        * iApply (big_sepL_impl with "Gc"). iIntros "!>" (k j _) "Gj".
          destruct (ys -!! j) as [yj|] eqn:Hy; [|done]. simpl.
          destruct (Hφj j yj Hy) as (fv & Hfv & R & Hrep & HR). rewrite Hfv /=.
          destruct (proj1 (Hsome j) (mk_is_Some _ _ Hy)) as [lt Hj]. rewrite Hj.
          iExists R. iSplit; [done|].
          destruct (syn_nocell (𝔄l !!ₗ j)) eqn:Hnc.
          { rewrite gcells_mcells.
            have Hc := frepr_mcells_ids _ _ _ _ Hrep.
            rewrite (syn_fval_nocell_cells yj fv ltac:(by rewrite Hnc) Hfv) in Hc.
            apply fmap_nil_inv in Hc. by rewrite Hc. }
          rewrite bytes_frz_g_gcont_g_ex. iDestruct "Gj" as (fv' Hfv') "[_ (%R' & _ & Gc)]".
          rewrite -(ty_fval_eq (lty_fold lt)) Hfv in Hfv'. injection Hfv' as <-.
          by rewrite -(ty_mty_eq (lty_fold lt)).
      + rewrite (_: lty_fold (UnionLty UL tyl lts) = union_ty UL Tl); [|done].
        iApply union_ty_shr_all. iApply (big_sepL_impl with "Ns"). iIntros "!>" (k j _) "Nj".
        destruct (lts +!! j) as [lt|] eqn:Hj; destruct (ys -!! j) as [yj|] eqn:Hy; simpl; [|done| |done].
        * rewrite (HT j lt Hj). destruct (Hfs j lt Hj) as (_ & Hsz & _).
          iDestruct "Nj" as "[N _]". rewrite node_view_sized shr_view_sized. iDestruct "N" as "[_ Shr]".
          iDestruct (ty_shr_lft_mono _ _ (κ ⊓ κu) _ 0 with "[] Shr") as "Shr'".
          { iApply (foldr_inter_incl _ _ (fin_to_nat j)). by rewrite hcmap_lookup Hj. }
          iApply (ty_shr_depth_mono with "Shr'"); lia.
        * destruct (proj1 (Hsome j) (mk_is_Some _ _ Hy)) as [? Hc]. by rewrite Hj in Hc.
    - intros m segs ζm q j ys offsets d g tid l _ _ _. iIntros "$". iSplit; [done|]. by iPureIntro.
    - intros 𝔄 𝔄l lt lts Hl IH Hls IHs m segs ζm q j ys offsets d g tid l Hs Hlen Hv.
      move: Hs => /andb_True [Hs1 Hs2]. destruct offsets as [|o offsets]; [done|]. simpl in Hlen.
      have ? : Sized 𝔄 := Hs1.
      iIntros "[F Fs]". iDestruct (IH m segs with "F") as "[$ [#V %Hm1]]"; [done|by apply (Hv 0%nat)|].
      iDestruct (IHs m segs with "Fs") as "[$ [#Vs %Hm2]]"; [done|lia|by intros k; apply (Hv (S k))|].
      iSplit; [|iPureIntro; by split]. iModIntro. rewrite /= node_view_sized. iSplit.
      + iApply (shr_view_lft_mono with "[] V"). iApply llftl_incl_glb; [iApply llftl_intersect_incl_l|].
        iApply llftl_incl_trans; [iApply llftl_intersect_incl_r|iApply llftl_intersect_incl_l].
      + iApply (fields_shr_view_lft_mono with "[] Vs").
        iApply llftl_incl_glb; [iApply llftl_intersect_incl_l|].
        iApply llftl_incl_trans; [iApply llftl_intersect_incl_r|iApply llftl_intersect_incl_r].
    - intros 𝔄 n lt Hl IH m segs ys ζm q d g tid l Hnz Hv.
      have Hz := Hnz 𝔄 eq_refl. have ? : Sized 𝔄 by done.
      cbn [lty_view]. rewrite (array_node_rfn n lt (lty_view lt κ m segs) ys ζm q). iIntros "[%Hn V]".
      iAssert ([∗ list] j ↦ y ∈ ys, lty_view lt κ m segs (lty_pat lt) (lty_rfn lt y ζm (fcode j ++ q)) d g tid
        (l +ₗ (j * syn_bsize 𝔄)%nat) ∗ (□ shr_view (κ ⊓ lty_rlft lt) (lty_fold lt) y d g tid
        (l +ₗ (j * syn_bsize 𝔄)%nat) ∗
        ⌜∀ n π, prfn_bmask (lty_rfn lt y ζm (fcode j ++ q)) n π = replicate n None⌝))%I with "[V]" as "V".
      { iApply (big_sepL_impl with "V"). iIntros "!>" (j y Hj) "V".
        iDestruct (IH m segs with "V") as "[$ [#N %Hm]]"; [done| |rewrite node_view_sized; by iFrame "N"].
        apply (ptr_valid_range_shift _ _ _ _ Hv). have Hlt := lookup_lt_Some _ _ _ Hj.
        etrans; [|exact (Nat.mul_le_mono_r _ _ (syn_bsize 𝔄) Hlt)]. rewrite Nat.mul_succ_l. lia. }
      rewrite big_sepL_sep. iDestruct "V" as "[$ V]". rewrite big_sepL_sep. iDestruct "V" as "[#V %Hm]".
      iSplit; [done|]. iSplit.
      + iIntros "!> !>" (ty Hty _). iApply (big_sepL_impl with "V"). iIntros "!>" (j y _) "#Vy".
        by iApply (shr_view_slice_ty_eq with "Vy").
      + iPureIntro. rewrite /rfn_snone /=. apply Forall_app. split.
        * apply Forall_lookup=> j r. rewrite list_lookup_imap take_ge; [|lia].
          intros (y & Hy & ->)%fmap_Some. by apply (Hm j y Hy).
        * rewrite drop_ge; [|lia]. constructor.
    - intros 𝔄 l0 r0 px Hlr Hl IH1 Hr IH2 m segs ys ζm q d g tid l Hnz Hv.
      have Hz := Hnz 𝔄 eq_refl. have ? : Sized 𝔄 by done.
      have Hs1 := slty_vcleaf_sshape _ Hl. have Hs2 := slty_vcleaf_sshape _ Hr.
      cbn [lty_view]. rewrite (concat_node_rfn l0 r0 px _ _ ys ζm q) //.
      iIntros "(%Hpx & V1 & V2)". destruct Hpx as [Hok Hk]. rewrite /= in Hv.
      iDestruct (IH1 m segs with "V1") as "[$ [#N1 %Hm1]]"; [done| |].
      { apply (ptr_valid_range_le _ _ _ Hv). rewrite /= length_take. apply Nat.mul_le_mono_r. lia. }
      iDestruct (IH2 m segs with "V2") as "[$ [#N2 %Hm2]]"; [done| |].
      { apply (ptr_valid_range_shift _ _ _ _ Hv). rewrite /= length_drop.
        rewrite -Nat.mul_add_distr_r (Nat.add_comm (px_len px (length ys))) Nat.sub_add //. }
      iSplit; [done|]. iSplit.
      + iIntros "!> !>" (ty Hty Hsz). rewrite (slice_view_take_drop _ _ _ (px_len px (length ys))) //.
        iSplit.
        * iApply (slice_view_lft_mono with "[] [N1]"); [|by iApply "N1"].
          iApply llftl_incl_glb; [iApply llftl_intersect_incl_l|].
          iApply llftl_incl_trans; [iApply llftl_intersect_incl_r|iApply llftl_intersect_incl_l].
        * iApply (slice_view_lft_mono with "[] [N2]"); [|iApply "N2"; [|done]; by rewrite Hlr].
          iApply llftl_incl_glb; [iApply llftl_intersect_incl_l|].
          iApply llftl_incl_trans; [iApply llftl_intersect_incl_r|iApply llftl_intersect_incl_r].
      + iPureIntro. rewrite /rfn_snone /=. by apply Forall_app.
    - constructor.
    - intros 𝔄 𝔄l lts _ IH. constructor; [by intros ? [=]|done].
    - intros 𝔄 𝔄l lt lts _ Hl IH _ IHs. constructor; [|done]. intros ? [= <-]. by split_and!.
  Qed.

  Lemma vcleaf_view_shared {𝔄} `{!Sized 𝔄} (lt: lty 𝔄) κ m segs y ζm q d g tid l :
    lty_vcleaf 𝔄 lt → ptr_valid_range l (syn_bsize 𝔄) →
    lty_view lt κ m segs (lty_pat lt) (lty_rfn lt y ζm q) d g tid l ⊢
    lty_view lt κ m segs (lty_pat lt) (lty_rfn lt y ζm q) d g tid l ∗
      □ shr_view (κ ⊓ lty_rlft lt) (lty_fold lt) y d g tid l.
  Proof.
    rename select (Sized 𝔄) into Hs. intros Hl Hv. rewrite -node_view_sized.
    iIntros "V". iDestruct (proj1 (vcleaf_view_gen κ) _ _ Hl with "V") as "($ & $ & _)"; done.
  Qed.
End vcleaf.

(** * Unblocking a leaf of a view *)

(** The bytes [bs] overlaid with a mask [M] that holds [fb] at [h] are those of [bs] with [fb]
    written at [h], overlaid with [M] without [fb]. *)
(** The bytes of the final value of a reborrow are not constant at any byte. *)
Lemma place_ghostb_nconst {𝔄} (w: ~~𝔄) ζi n k b :
  k < n → n = syn_vbsize w →
  ¬ ∀ π, mjoin (place_rfn_bmask (PlaceGhost w ζi) n π !! k) = Some b.
Proof.
  intros Hk -> H.
  set ξ := uniq_prvar w ζi.
  set π0 : proph_asn := inhabitant.
  set b' : fbyte := if decide (b = inr Uninit) then inr (Init 0 None) else inr Uninit.
  set v : ξ.(pv_ty) := ((π0 ξ).1, (replicate (syn_vbsize w) b', (π0 ξ).2.2)).
  set π1 : proph_asn := λ ζ, match decide (ξ = ζ) with
    | left e => eq_rect ξ (λ ζ' : proph_var, (ζ'.(pv_ty) : Type)) v ζ e
    | right _ => π0 ζ end.
  have Hv : π1 ξ = v.
  { rewrite /π1. destruct (decide (ξ = ξ)) as [e|]; [|done].
    by rewrite (Eqdep_dec.UIP_dec proph_var_eq_dec e eq_refl). }
  have := H π1. rewrite /place_rfn_bmask /PlaceGhost /PlaceGhostB -/ξ Hv /=.
  rewrite !fit_length ?length_replicate //.
  rewrite list_lookup_fmap lookup_replicate_2 //=. intros [= Hb].
  rewrite /b' in Hb. case_decide; subst; done.
Qed.

Lemma bover_unblock (h: nat) (fb bs: list fbyte) (M: list (option fbyte)) :
  length M = length bs → list_inserts h (Some <$> fb) M = M →
  bover (list_inserts h (replicate (length fb) None) M) (list_inserts h fb bs) = bover M bs.
Proof.
  intros Hl HM. apply list_eq=> j. rewrite !lookup_bover !lookup_inserts_gen length_replicate.
  destruct (decide (h ≤ j < h + length fb)) as [Hj|Hj]; [|done].
  have HMj : M !! j = list_inserts h (Some <$> fb) M !! j by rewrite HM.
  rewrite lookup_inserts_gen length_fmap decide_True // in HMj.
  rewrite -Hl. destruct (decide (j < length M)) as [Hb|Hb].
  - rewrite lookup_replicate_2; [|lia]. rewrite HMj list_lookup_fmap.
    destruct (lookup_lt_is_Some_2 fb (j - h)) as [f Hf]; [lia|].
    destruct (lookup_lt_is_Some_2 bs j) as [b0 Hb0]; [lia|]. by rewrite Hf Hb0.
  - rewrite (lookup_ge_None_2 bs j); [|lia]. done.
Qed.

(** The chunks of a union whose field [i] held the bytes [fb] at its offset [h] in its mask,
    after [fb] is written into the chunks and the mask of the field no longer holds them. *)
Lemma uchunks_unblock {UL 𝔄l} rc (rs: plist (λ 𝔅, option (prfn 𝔅)) 𝔄l) (i: fin (length 𝔄l))
    (ag ai: prfn (𝔄l !!ₗ i)) h fb π :
  length rc ≤ length (union_chs UL 𝔄l) → h + length fb ≤ syn_bsize (𝔄l !!ₗ i) →
  prfn_bmask ai (syn_bsize (𝔄l !!ₗ i)) π =
    list_inserts h (replicate (length fb) None) (prfn_bmask ag (syn_bsize (𝔄l !!ₗ i)) π) →
  list_inserts h (Some <$> fb) (prfn_bmask ag (syn_bsize (𝔄l !!ₗ i)) π) =
    prfn_bmask ag (syn_bsize (𝔄l !!ₗ i)) π →
  (∀ (j: fin (length 𝔄l)) rj, j ≠ i → rs -!! j = Some rj → ∀ k,
     (union_offset UL 𝔄l i ≤ union_offset UL 𝔄l j + k < union_offset UL 𝔄l i + syn_bsize (𝔄l !!ₗ i))%nat →
     mjoin (prfn_bmask rj (syn_bsize (𝔄l !!ₗ j)) π !! k) = None) →
  prfn_uchunks (UL:=UL) (union_merge_at (union_chs UL 𝔄l) rc (union_offset UL 𝔄l i + h) fb)
    (pset rs i (Some ai)) π = prfn_uchunks (UL:=UL) rc (pset rs i (Some ag)) π.
Proof.
  intros Hlr Hhs Hai Hag Hsib. set oi := union_offset UL 𝔄l i. set s := syn_bsize (𝔄l !!ₗ i).
  have Hlm : length (prfn_bmask ag s π) = s by apply length_prfn_bmask.
  rewrite !prfn_uchunks_map union_merge_at_chunks_map // chunks_map_compose.
  apply chunks_map_ext=> k ch c j b _ _ _. set p := (ch.1 + j)%nat. rewrite /mf_at.
  case_decide as Hp.
  - (* In the range of [fb]: only the field [i] has a mask there. *)
    have Hothers : ∀ (a: prfn (𝔄l !!ₗ i)) (j': fin (length 𝔄l)) a0 acc, j' ≠ i →
        pset rs i (Some a) -!! j' = Some a0 →
        uf_at (nth (fin_to_nat j') (union_offsets UL 𝔄l) 0%nat) (prfn_bmask a0 (syn_bsize (𝔄l !!ₗ j')) π) p acc = acc.
    { intros a j' a0 acc Hne Ha0. rewrite (pset_lookup_ne (F:=λ 𝔅, option (prfn 𝔅))) // in Ha0.
      rewrite /uf_at -/(union_offset UL 𝔄l j'). case_decide as Hle; [|done].
      rewrite (Hsib j' a0 Hne Ha0); [done|]. rewrite /oi /s in Hp Hhs. lia. }
    rewrite (popt_fold_offset_only _ _ _ i); [|by apply Hothers].
    rewrite (popt_fold_offset_only _ _ (pset rs i (Some ag)) i); [|by apply Hothers].
    rewrite !(pset_lookup (F:=λ 𝔅, option (prfn 𝔅))) !popt_fold_offset_ponly.
    rewrite /uf_at -/(union_offset UL 𝔄l i) -/oi -/s !decide_True; [|lia|lia].
    have Hk : h ≤ p - oi < h + length fb by lia.
    rewrite Hai lookup_inserts_gen length_replicate decide_True // decide_True; [|rewrite Hlm; lia].
    rewrite lookup_replicate_2; [|lia]. simpl.
    have HMj : prfn_bmask ag s π !! (p - oi) =
      list_inserts h (Some <$> fb) (prfn_bmask ag s π) !! (p - oi) by rewrite Hag.
    rewrite lookup_inserts_gen length_fmap decide_True // decide_True in HMj; [|lia].
    rewrite HMj list_lookup_fmap. replace (p - oi - h) with (p - (oi + h)) by lia.
    destruct (fb !! (p - (oi + h))) eqn:E; [done|]. apply lookup_ge_None_1 in E; lia.
  - (* Elsewhere: the masks agree. *)
    apply popt_fold_offset_ext_at. intros b'. rewrite /uf_at -/(union_offset UL 𝔄l i) -/oi -/s. case_decide as Hle; [|done].
    rewrite Hai lookup_inserts_gen length_replicate. rewrite decide_False //. lia.
Qed.

Section den.
  Context `{!typeG Σ}.

  (** The facts of the regions on the path of [K] (below its root) that the denotation of a
      write at the hole needs: the pointee of a pointer has a valid range and separate masks
      at the union steps of its region ([pctx_umsep]); a box records bytes of the size of its
      pointee; an unfolded union has at most a chunk per chunk range. *)
  Fixpoint pctx_dfits {𝔅 𝔄} (K: pctx 𝔅 𝔄) : ~~𝔄 → blk_map → lpath → Prop :=
    match K in pctx 𝔅 𝔄 return ~~𝔄 → blk_map → lpath → Prop with
    | PHole => λ _ _ _, True
    | @GPField _ _ _ 𝔄lb _ _ _ _ _ K _ => λ x ζm q,
        pctx_dfits K (phd (psepr x)) ζm (fcode (length 𝔄lb) ++ q)
    | GPOwn _ _ K => λ x ζm q, length x.1.2 = syn_vbsize x.2 ∧
        (∃ l, ptr_valid_range l (syn_vbsize x.2)) ∧ pctx_umsep K x.2 ζm (false :: q) ∧
        pctx_dfits K x.2 ζm (false :: q)
    | PSum _ _ i w K => λ x ζm q, pctx_dfits K (psum_proj_or i x w) ζm (false :: q)
    | @PUnionF _ _ _ 𝔄l UL _ _ i w K => λ x ζm q, length x.1 ≤ length (union_chs UL 𝔄l) ∧
        pctx_dfits K (union_get i x w) ζm (fcode i ++ q)
    | POpened _ _ _ K => pctx_dfits K
    | PUniq _ K | PResUniq _ K => λ x ζm q,
        (∃ l, ptr_valid_range l (syn_vbsize (uniq_bor_current x))) ∧
        pctx_umsep K (uniq_bor_current x) ζm (false :: q) ∧
        pctx_dfits K (uniq_bor_current x) ζm (false :: q)
    | PShr _ _ => λ _ _ _, True
    | PConcatL K _ px => λ xs ζm q, pctx_dfits K (take (px_len px (length xs)) xs) ζm (fcode 0 ++ q)
    | PConcatR _ K px => λ xs ζm q, pctx_dfits K (drop (px_len px (length xs)) xs) ζm (fcode 1 ++ q)
    | PElem w K => λ xs ζm q, pctx_dfits K (hd w xs) ζm (fcode 0 ++ q)
    | PAsSlice _ _ K => λ xs ζm q, pctx_dfits K (array_to_list xs) ζm (fcode 0 ++ q)
    | PAsArray k _ w K => λ xs ζm q, pctx_dfits K (parray_set k w xs) ζm (fcode 0 ++ q)
    | PSliceAt _ px w K => λ xs ζm q,
        pctx_dfits K (nth (px_len px 0) xs w) ζm (fcode (px_len px 0) ++ q)
    end.

  (** The masks of a region when the ghost leaf at the hole is unblocked and its final bytes
      written at the hole: the mask of the ghost leaf (its final bytes) is gone. *)
  Lemma pctx_rfn_bmask_unblock {𝔅 𝔄} (K: pctx 𝔅 𝔄) x ζm q ζi (y: ~~𝔅) n π :
    pctx_in_region K → pctx_in K x → pctx_swf K → pctx_tpmok K →
    syn_pmeta y = syn_pmeta (pctx_get K x) →
    pctx_hfits K x ζm q (syn_pmeta (pctx_get K x)) →
    pctx_hslot K x (syn_pmeta (pctx_get K x)) n = syn_vbsize (pctx_get K x) →
    pctx_umsep K x ζm q →
    prfn_bmask (pctx_rfn K (pctx_bset K x 0 (PlaceGhostB (pctx_get K x) ζi π)) ζm q
        (inl (PlaceIn y))) n π =
      list_inserts (pctx_hole_offset K x)
        (replicate (length (PlaceGhostB (pctx_get K x) ζi π)) None)
        (prfn_bmask (pctx_rfn K x ζm q (inl (PlaceGhost (pctx_get K x) ζi))) n π) ∧
    list_inserts (pctx_hole_offset K x) (Some <$> PlaceGhostB (pctx_get K x) ζi π)
        (prfn_bmask (pctx_rfn K x ζm q (inl (PlaceGhost (pctx_get K x) ζi))) n π) =
      prfn_bmask (pctx_rfn K x ζm q (inl (PlaceGhost (pctx_get K x) ζi))) n π.
  Proof.
    set w := pctx_get K x. intros Hreg Hin Hsw Htp Hpm Hf Hs Hms.
    have Hpg : prfn_pmeta (inl (PlaceGhost w ζi) : prfn 𝔅) = syn_pmeta w by rewrite prfn_pmeta_inl.
    have Hlf : length (PlaceGhostB w ζi π) = syn_vbsize w by apply length_place_ghostb_v.
    split.
    - rewrite (proj1 (pctx_rfn_bset K x 0 _ ζm q _ Hsw)).
      rewrite (prfn_bmask_plug K x ζm q (inl (PlaceGhost w ζi)) (inl (PlaceIn y))) //;
        [|by rewrite Hpg|by rewrite !prfn_pmeta_inl].
      by rewrite Hpg Hs prfn_bmask_inl /= Hlf.
    - have E := prfn_bmask_plug K x ζm q (inl (PlaceGhost w ζi)) (inl (PlaceGhost w ζi)) n π
        Hreg Hin Hsw Htp ltac:(by rewrite Hpg) eq_refl Hpg Hms.
      rewrite Hpg Hs prfn_bmask_inl /= fit_length in E; [|done].
      by rewrite -E.
  Qed.
  (** The denotation of a refinement of a place context when the ghost leaf at its hole (of a
      reborrow of the value [pctx_get K x] of the hole) is unblocked at its final value [y] and
      its final bytes are written at the hole: unchanged. *)
  Lemma pctx_rfn_den_unblock {𝔅 𝔄} (K: pctx 𝔅 𝔄) x ζm q ζi (y: ~~𝔅) π :
    pctx_in K x → pctx_swf K → pctx_tpmok K → syn_pmeta y = syn_pmeta (pctx_get K x) →
    (pctx_in_region K → ∃ n, pctx_hfits K x ζm q (syn_pmeta (pctx_get K x)) ∧
       pctx_hslot K x (syn_pmeta (pctx_get K x)) n = syn_vbsize (pctx_get K x) ∧
       pctx_umsep K x ζm q) →
    pctx_dfits K x ζm q →
    vπ y π = (π (uniq_prvar (pctx_get K x) ζi)).1 →
    prfn_den (pctx_rfn K (pctx_bset K x 0 (PlaceGhostB (pctx_get K x) ζi π)) ζm q
      (inl (PlaceIn y))) π = prfn_den (pctx_rfn K x ζm q (inl (PlaceGhost (pctx_get K x) ζi))) π.
  Proof.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l EL tyl i w K IH|𝔅 𝔄' κ' K IH|
      𝔅 𝔄' κ' K IH|𝔅 𝔄' κ' K IH|𝔅 𝔄s K IH r0 px|𝔅 𝔄s l0 K IH px|𝔅 𝔄s w K IH|𝔅 𝔄s na Hn ty K IH|
      𝔅 𝔄l UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s ltS0 pxS wS K IH] in x, q, y |- *;
      intros Hin Hsw Htp Hpm Hreg Hdf Hv; simpl in Hin, Hsw, Htp, Hdf;
      try (match type of Htp with pctx_nend _ ∧ _ => destruct Htp as [_ Htp] end).
    - (* the hole *)
      rewrite !prfn_den_inl /PlaceGhost /=. exact Hv.
    - (* a field *)
      destruct Htp as [_ Htp]. cbn [pctx_rfn pctx_bset pctx_get] in *.
      rewrite papp_sepl papp_sepr /=. cbn [prfn_den]. rewrite !pmap_app /=.
      rewrite (IH (phd (psepr x))) //.
      intros Hr. destruct (Hreg Hr) as (n & (_ & _ & Hf) & Hs & Hms). by eexists.
    - (* a box *)
      destruct Hdf as (Hlb & [l Hl] & Hms & Hdf). cbn [pctx_rfn pctx_bset pctx_get] in *.
      have Hpg : prfn_pmeta (inl (PlaceGhost (pctx_get K x.2) ζi) : prfn 𝔅) = syn_pmeta (pctx_get K x.2).
      { by rewrite prfn_pmeta_inl. }
      have Hrg : pctx_in_region K → ∃ n, pctx_hfits K x.2 ζm (false :: q) (syn_pmeta (pctx_get K x.2)) ∧
          pctx_hslot K x.2 (syn_pmeta (pctx_get K x.2)) n = syn_vbsize (pctx_get K x.2) ∧
          pctx_umsep K x.2 ζm (false :: q).
      { intros Hr. destruct (pctx_hfits_valid K x.2 ζm (false :: q) l Hr Hin Hsw Htp Hl) as (Hf & _ & Hs).
        by exists (syn_vbsize x.2). }
      cbn [prfn_den]. f_equal; [f_equal|by apply IH].
      rewrite /prfn_breg. destruct (pctx_in_region K) eqn:Hr.
      + rewrite length_inserts Nat.add_0_r.
        destruct (pctx_hfits_valid K x.2 ζm (false :: q) l ltac:(by rewrite Hr) Hin Hsw Htp Hl)
          as (Hf & _ & Hs).
        destruct (pctx_rfn_bmask_unblock K x.2 ζm (false :: q) ζi y (length x.1.2) π) as [E1 E2];
          [by rewrite Hr|done..|by rewrite Hlb|done|].
        rewrite E1. apply bover_unblock; [by rewrite length_prfn_bmask|done].
      + rewrite (proj1 (pctx_rfn_bset K x.2 0 _ ζm _ _ Hsw)).
        rewrite (prfn_bmask_noreg K x.2 ζm _ (inl (PlaceGhost (pctx_get K x.2) ζi)) (inl (PlaceIn y))) //.
        by rewrite Hpg prfn_pmeta_inl.
    - (* an enum *)
      cbn [pctx_rfn pctx_bset pctx_get] in *. rewrite /psum_proj_or in Hreg Hdf Hpm Hv |- *.
      destruct (psum_proj i x) as [y0|] eqn:Hy; [|done]. rewrite psum_proj_pinj !prfn_den_sum.
      f_equal. apply IH; [done..| |done|done].
      intros Hr. destruct (Hreg Hr) as (n & [_ Hf] & Hs & Hms).
      cbn [pctx_hslot] in Hs. cbn [pctx_umsep] in Hms. rewrite /psum_proj_or Hy in Hf Hs Hms. by eexists.
    - (* a unique borrow *)
      destruct Hdf as ([l Hl] & Hms & Hdf). cbn [pctx_rfn pctx_bset pctx_get] in *.
      rewrite uniq_bor_current_set uniq_bor_ξi_set. cbn [prfn_den]. f_equal.
      + apply IH; [done..| |done|done].
        intros Hr. destruct (pctx_hfits_valid K _ ζm (false :: q) l Hr Hin Hsw Htp Hl) as (Hf & _ & Hs).
        by eexists.
      + apply uniq_prvar_app_irrel.
    - (* a shared reference *)
      done.
    - (* a resolved unique borrow *)
      destruct Hdf as ([l Hl] & Hms & Hdf). cbn [pctx_rfn pctx_bset pctx_get] in *.
      rewrite uniq_bor_current_set uniq_bor_ξi_set. cbn [prfn_den]. f_equal.
      + apply IH; [done..| |done|done].
        intros Hr. destruct (pctx_hfits_valid K _ ζm (false :: q) l Hr Hin Hsw Htp Hl) as (Hf & _ & Hs).
        by eexists.
      + apply uniq_prvar_app_irrel.
    - (* the left part of a split slice *)
      destruct Hin as (_ & _ & Hst & _ & Hin). destruct Hsw as (_ & _ & Hsw).
      cbn [pctx_rfn pctx_bset pctx_get] in *. px_len_fix; rewrite take_concat_bset drop_concat_bset_l.
      cbn [prfn_den]. rewrite !fmap_app. f_equal.
      have IH' := IH (take (px_len px (length x)) x) (fcode 0 ++ q) y Hin Hsw Htp Hpm.
      rewrite (pctx_rfn_sstep K (pctx_bset _ _ _ _)) // (pctx_rfn_sstep K (take _ _)) // in IH'.
      apply IH'; [|done|done]. intros Hr. destruct (Hreg Hr) as (n & [_ Hf] & Hs & Hms). by eexists.
    - (* the right part of a split slice *)
      destruct Hin as (_ & _ & _ & Hst & Hin). destruct Hsw as (_ & _ & Hsw).
      cbn [pctx_rfn pctx_bset pctx_get] in *. px_len_fix; rewrite take_concat_bset_r drop_concat_bset.
      cbn [prfn_den]. rewrite !fmap_app. f_equal.
      have IH' := IH (drop (px_len px (length x)) x) (fcode 1 ++ q) y Hin Hsw Htp Hpm.
      rewrite (pctx_rfn_sstep K (pctx_bset _ _ _ _)) // (pctx_rfn_sstep K (drop _ _)) // in IH'.
      apply IH'; [|done|done]. intros Hr. destruct (Hreg Hr) as (n & [_ Hf] & Hs & Hms). by eexists.
    - (* an element *)
      destruct x as [|x0 xs]; [by destruct Hin|]. destruct Hin as [_ Hin].
      cbn [pctx_rfn pctx_bset pctx_get hd] in *. cbn [prfn_den fmap list_fmap]. f_equal.
      apply IH; [done..| |done|done].
      intros Hr. destruct (Hreg Hr) as (n & [_ Hf] & Hs & Hms). by eexists.
    - (* an array viewed as a slice *)
      destruct Hin as [Hst Hin]. destruct Hsw as [_ Hsw]. cbn [pctx_rfn pctx_bset pctx_get] in *.
      have Hl : ∀ xs' r0, length (prfn_list (pctx_rfn K xs' ζm (fcode 0 ++ q) r0)) = length xs'.
      { intros. by rewrite length_pctx_rfn. }
      rewrite (array_to_list_parray (parray_set _ _ _)) parray_to_list_set;
        [|by rewrite pctx_bset_length length_array_to_list].
      rewrite (parray_set_full na
        (pmap (G:=λ 𝔅, prfn 𝔅) (λ _ x0, inl (PlaceIn x0)) (parray_set na x _))
        (pmap (G:=λ 𝔅, prfn 𝔅) (λ _ x0, inl (PlaceIn x0)) x));
        [|by rewrite Hl pctx_bset_length length_array_to_list].
      cbn [prfn_den]. rewrite !pmap_parray_set; [|by rewrite Hl ?pctx_bset_length length_array_to_list..].
      f_equal.
      have IH' := IH (array_to_list x) (fcode 0 ++ q) y Hin Hsw Htp Hpm.
      rewrite (pctx_rfn_sstep K (pctx_bset _ _ _ _)) // (pctx_rfn_sstep K (array_to_list _)) // in IH'.
      apply IH'; [|done|done]. intros Hr. destruct (Hreg Hr) as (n & [_ Hf] & Hs & Hms). by eexists.
    - (* a union field *)
      destruct Hin as [Hp Hin]. destruct Hdf as [Hlr Hdf].
      cbn [pctx_rfn pctx_bset pctx_get] in *.
      destruct (x.2 -!! i) as [y0|] eqn:Hy; [|done].
      rewrite (union_get_Some i x y0 w Hy) in Hreg Hdf Hpm Hv |- *.
      cbn [fst snd]. rewrite (upat_p_union_put i x (pctx_bset K y0 0 _)); [|by rewrite Hy].
      rewrite /union_get (pset_lookup (F:=λ 𝔄, option (~~𝔄))). cbn [default fst snd].
      rewrite !decide_True //. rewrite uentries_rfn_pset. cbn [prfn_den]. f_equal.
      + destruct (pctx_in_region K) eqn:Hr.
        * destruct (Hreg ltac:(by rewrite /= Hr)) as (n & [Hfit Hf] & Hs & [Hsib Hms]). cbn [pctx_hslot] in Hs.
          rewrite /union_get Hy /= in Hfit Hf Hs Hms.
          destruct (pctx_rfn_bmask_unblock K y0 ζm (fcode i ++ q) ζi y (syn_bsize (𝔄l !!ₗ i)) π)
            as [E1 E2]; [by rewrite Hr|done..|].
          rewrite Nat.add_0_r. apply uchunks_unblock; [done| |done|done|].
          { rewrite length_place_ghostb_v -Hs. done. }
          intros j rj Hj Hrj k Hk. by apply (Hsib j rj Hj Hrj π k).
        * apply prfn_uchunks_ext_i.
          rewrite (proj1 (pctx_rfn_bset K y0 0 _ ζm _ _ Hsw)).
          apply prfn_bmask_noreg; [done..|]. by rewrite !prfn_pmeta_inl.
      + apply plist_eq_lookup=> j. rewrite !plookup_pmap.
        destruct (decide (j = i)) as [->|Hj].
        * rewrite !(pset_lookup (F:=λ 𝔅, option (prfn 𝔅))). f_equal. apply IH; [done..| |done|done].
          intros Hr. destruct (Hreg Hr) as (n & [_ Hf] & Hs & [_ Hms]). cbn [pctx_hslot] in Hs.
          rewrite /union_get Hy /= in Hf Hs Hms. by eexists.
        * by rewrite !(pset_lookup_ne (F:=λ 𝔅, option (prfn 𝔅))).
    - (* an opened node *)
      by apply IH.
    - (* a part seen as an array *)
      destruct Hin as [Hl Hin]. cbn [pctx_rfn pctx_bset pctx_get] in *.
      rewrite decide_True // !arr_rfn_len ?length_array_to_list //.
      rewrite parray_set_array_to_list !prfn_den_arr_split. f_equal.
      apply IH; [done..| |done|done].
      intros Hr. destruct (Hreg Hr) as (n & [_ Hf] & Hs & Hms). by eexists.
    - (* the focused element of a slice *)
      destruct Hin as (Hok & Hk & Hin). cbn [pctx_rfn pctx_bset pctx_get] in *.
      cbn [prfn_den]. apply list_eq=> j. rewrite !list_lookup_fmap !list_lookup_imap.
      destruct (decide (j = px_len pxS 0)) as [->|Hj].
      + rewrite list_lookup_insert // (nth_lookup_lt x _ wS Hk). cbn [fmap option_fmap option_map].
        destruct (decide (px_len pxS 0 = px_len pxS 0)) as [_|]; [|done]. f_equal.
        apply IH; [done..| |done|done].
        intros Hr. destruct (Hreg Hr) as (n & [_ Hf] & Hs & Hms). by eexists.
      + by rewrite list_lookup_insert_ne.
  Qed.
End den.

Section unblock.
  Context `{!typeG Σ}.

  (** The facts of the regions on the path of [K] (below no shared reference) that the
      denotation of a write at the hole needs ([pctx_dfits]), from a view: the pointer steps
      give the facts of their pointees ([view_own], [view_uniq]) and the masks of the regions
      below them ([view_pctx_umsep]), the views of the unions the shape of their chunks. *)
  Lemma view_pctx_dfits_pure {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxSwf K} κ (lt: lty 𝔅) m segs p r
      x ζm q d g tid l :
    prfn_lshape lt r → prfn_pmeta r = syn_pmeta (pctx_get K x) →
    lty_view (pctx_plug K lt) κ m segs (pctx_pat K p) (pctx_rfn K x ζm q r) d g tid l ⊢
    ⌜pctx_dfits K x ζm q⌝.
  Proof.
    rename select (PctxNoShr K) into HK. rewrite /PctxNoShr in HK.
    rename select (PctxSwf K) into HW. destruct HW as [Hsw Htm]. intros Hlsh Hpr.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la Lay u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l EL tyl i w K IH|
      𝔅 𝔄' κ' K IH|𝔅 𝔄' κ' K IH| |𝔅 𝔄s K IH r0 px|𝔅 𝔄s l0 K IH px|𝔅 𝔄s w K IH|
      𝔅 𝔄s n Hn ty K IH|𝔅 𝔄l UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s ltS0 pxS wS K IH] in HK, Hsw, Htm, κ, lt, m, segs, p, r, Hlsh, Hpr, x, q, d, g, l |- *;
      simpl; simpl in HK, Hsw, Htm, Hpr; try (match type of Htm with pctx_nend _ ∧ _ => destruct Htm as [Hnend Htm] end); try done; iIntros "V"; try by iDestruct "V" as "[]".
    - done.
    - destruct Htm as [Htp Htm].
      have Ho : ∀ pm, struct_goffsets Lay u (𝔄lb ++ 𝔄f :: 𝔄la) pm !! length 𝔄lb =
          Some (struct_goffset Lay u (𝔄lb ++ 𝔄f :: 𝔄la) pm (length 𝔄lb)).
      { intros. apply struct_goffset_lookup. rewrite length_app /=. lia. }
      rewrite /view_struct hmap_app fields_node_field; [|by rewrite length_hcmap|apply Ho].
      iDestruct "V" as "[(_ & V & _) _]". by iApply (IH with "V").
    - rewrite /view_own. iDestruct "V" as "(_ & _ & %Hok & _ & %Hbl & V)".
      have Hpm : prfn_pmeta (pctx_rfn K x.2 ζm (false :: q) r) = syn_pmeta x.2.
      { rewrite pctx_rfn_rpmeta //. by apply pctx_rpmeta_get. }
      have Hok' := proj1 (oroot_ok_pmeta _ x.2 _ Hpm) Hok.
      have ? : PctxNoShr K := HK. have ? : PctxSwf K := conj Hsw Htm.
      iDestruct (view_pctx_umsep with "V") as "[V %Hms]"; [done|].
      iDestruct (IH with "V") as %Hdf; [done..|].
      iPureIntro. split_and!; [|by exists x.1.1; apply Hok'|done|done].
      rewrite Hbl. by apply syn_vbsize_pmeta.
    - rewrite /psum_proj_or. destruct (psum_proj i x) as [y|] eqn:Hy; last first.
      { by rewrite /prfn_dummy /view_sum. }
      rewrite /psum_proj_or Hy in Hpr.
      rewrite /view_sum /prfn_sum psum_proj_pinj.
      iDestruct "V" as "(_ & V)". by iApply (IH with "V").
    - rewrite /view_uniq. iDestruct "V" as "(%Hvv & _ & _ & _ & %d' & %g' & _ & V & _)".
      apply ty_vvalid_vbsize in Hvv.
      have Hpm : prfn_pmeta (pctx_rfn K (uniq_bor_current x) ζm (false :: q) r) =
        syn_pmeta (uniq_bor_current x).
      { rewrite pctx_rfn_rpmeta //. by apply pctx_rpmeta_get. }
      have ? : PctxNoShr K := HK. have ? : PctxSwf K := conj Hsw Htm.
      iDestruct (view_pctx_umsep with "V") as "[V %Hms]"; [done|].
      iDestruct (IH with "V") as %Hdf; [done..|].
      iPureIntro. split_and!; [|done|done]. exists (uniq_bor_thin_ptr x).
      erewrite syn_vbsize_pmeta; [exact Hvv|]. rewrite -/(prfn_pmeta _). by rewrite Hpm.
    - destruct Hsw as (Hs & Hsh & Hsw). have Hw := Hsw.
      iDestruct (concat_node_pctx_l K r0 px _ _ _ x ζm q r d g tid l Hs Hw Hsh with "V")
        as "(_ & V & _)". by iApply (IH with "V").
    - destruct Hsw as (Hsh & Hs & Hsw). have Hw := Hsw.
      iDestruct (concat_node_pctx_r l0 K px _ _ _ x ζm q r d g tid l Hs Hw Hsh with "V")
        as "(_ & _ & V)". by iApply (IH with "V").
    - rewrite /array_node /elems_node. destruct x as [|x0 [|x1 xs]]; simpl;
        [by iDestruct "V" as "[% _]"| |by iDestruct "V" as "[% _]"].
      rewrite /pat_nth /= shift_thin_ptr_0_nat. iDestruct "V" as "[_ [V _]]". by iApply (IH with "V").
    - destruct Hsw as (Hs & Hsw). have Hw := Hsw.
      rewrite !parray_to_list_set; [|by rewrite (length_pctx_rfn K) // length_array_to_list..].
      rewrite -!(pctx_rfn_sstep K) //.
      iDestruct "V" as "[V _]". by iApply (IH with "V").
    - case_decide as Hpx; last first.
      { by rewrite /prfn_dummy /view_union. }
      destruct (uf_pat_lookup _ _ _ Hpx) as [y Hy].
      rewrite /union_get Hy. rewrite /union_get Hy in Hpr.
      have Hpi : ∀ p0, pat_nth (PatStruct (<[fin_to_nat i:=pctx_pat K p0]> (usib_pats os))) i
          = pctx_pat K p0.
      { intros p0. rewrite /pat_nth /= list_lookup_insert //. rewrite /usib_pats length_hcmap.
        apply fin_to_nat_lt. }
      have Hin : i ∈ finite.fin_enum (length 𝔄l).
      { change (finite.fin_enum (length 𝔄l)) with (finite.enum (fin (length 𝔄l))).
        apply finite.elem_of_enum. }
      apply elem_of_list_lookup in Hin as [k Hk].
      rewrite /view_union. iDestruct "V" as (Hpc X fbs bπ (_ & _ & _ & Hvp & _ & _ & _)) "(_ & _ & Vs)".
      iDestruct (big_sepL_delete with "Vs") as "[Vi _]"; [exact Hk|].
      iEval (rewrite hmap_hlookup hlookup_hlist_set (pset_lookup (F:=λ 𝔅, option (prfn 𝔅))) /= Hpi)
        in "Vi".
      iDestruct (IH with "Vi") as %H; [done..|]. iPureIntro. split; [|done].
      destruct Hvp as (_ & Hbc & _).
      pose proof (Hbc inhabitant) as Hb0. rewrite prfn_uchunks_map in Hb0.
      destruct (fchunks_shape _ _ _ _ Hb0) as [Hl0 _]. rewrite Hl0. done.
    - rewrite /asarray_node. destruct (decide (length x = ka)) as [Hl'|Hl']; last first.
      { rewrite /arr_rfn decide_False //. iDestruct "V" as "[[_ %H] _]". iExFalso. iPureIntro. apply Hl'.
        rewrite -(length_fmap (λ y, inl (PlaceIn y) : prfn Aa) x) -H. apply length_arr_split. }
      iDestruct "V" as "[[%Hk0 _] V]".
      rewrite arr_rfn_len // arr_join_split; [|apply lty_rshape_array|by intros|by apply pctx_rfn_lshape]. by iApply (IH with "V").
    - iDestruct (sliceat_node_at _ _ _ _ _ _ wS with "V") as "[_ V]". rewrite /pat_nth /=.
      by iApply (IH with "V").
  Qed.

  Lemma pctx_nmm_owned {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxOwnedPath K} e mm :
    pctx_nmm K e mm = mm + pctx_mode K 0.
  Proof.
    rename select (PctxOwnedPath K) into HK. rewrite /PctxOwnedPath in HK.
    induction K in HK, e, mm |- *; simpl; simpl in HK; try done; rewrite ?IHK //; try naive_solver;
      rewrite ?(pctx_mode_add K 1); lia.
  Qed.

  (** Once [α] has ended, the blocked leaf at the hole of [K2] in the view of the resolved
      unique borrow at the hole of [K] (it was reborrowed below the borrow, at [α]) is
      unblocked: its inheritance is fired (inside its
      borrow at the lifetime of the view), and it is shared at that lifetime. The value of
      the leaf is the final value of its reborrow. The leaf is not the whole referent of a
      unique borrow in the view ([pctx_uend]): the view of such a borrow keeps no token of its
      prophecy variable ([view_uniq], [lty_tokleafb]), which the view of an unblocked leaf
      referent needs. *)
  Lemma lty_wf_plug_res_leaf {ℭ 𝔅 𝔄} (K: pctx (uniq_borₛ 𝔅) 𝔄) κ (K2: pctx ℭ 𝔅) (lt lt': lty ℭ) :
    lty_leafb lt = true → lty_ileafb lt' = true → lty_fold lt' = lty_fold lt →
    lty_wf (pctx_plug K (ResUniqLty (pctx_plug K2 lt) κ)) →
    lty_wf (pctx_plug K (ResUniqLty (pctx_plug K2 lt') κ)).
  Proof.
    intros ??? H.
    have E : ∀ lt0, pctx_plug K (ResUniqLty (pctx_plug K2 lt0) κ) = pctx_plug (pctx_app K (PResUniq κ K2)) lt0.
    { intros. by rewrite pctx_plug_app. }
    rewrite E. rewrite E in H. by apply (lty_wf_plug_leaf _ lt lt').
  Qed.

  (** The access below a resolved unique borrow: the full conditions from the
      well-formedness of the place. *)
  Lemma pctx_swf_res_of_wf {ℭ 𝔅 𝔄} (K: pctx (uniq_borₛ 𝔅) 𝔄) `{!PctxOwnedPath K} κ
      (K2: pctx ℭ 𝔅) `{!PctxNoShr K2} (lt: lty ℭ) :
    ¬ lty_snode lt → lty_wf (pctx_plug K (ResUniqLty (pctx_plug K2 lt) κ)) → PctxSwf K2.
  Proof.
    intros Hn H. apply lty_wf_plug in H. destruct H as (_ & _ & _ & H).
    have Hv : wp_view (wpos_res (pctx_pos K)) = false.
    { apply pctx_gpos_view; [by apply pctx_owned_noshr|done]. }
    eapply pctx_swf_of_wfg; [exact H|exact Hv|done|]. by eapply pctx_hnsl_nsnode.
  Qed.


  (** Below a resolved unique borrow below no shared reference, a blocked leaf is not the whole
      referent ([lty_ruleaf] is [None]: the node is [False]), or the referent is compound. *)
  Lemma lty_ruleaf_plug_uniq_blocked {ℭ 𝔅} (K2: pctx ℭ 𝔅) `{!PctxNoShr K2} (ty: type ℭ) α :
    lty_ruleaf (pctx_plug K2 (UniqBlocked ty α)) = None ∨
    (lty_ruleaf (pctx_plug K2 (UniqBlocked ty α)) = Some false ∧
     lty_ruleaf (pctx_plug K2 (OfTy ty)) = Some false).
  Proof.
    rename select (PctxNoShr _) into Hn. rewrite /PctxNoShr in Hn.
    destruct K2; simpl in *; auto; done.
  Qed.

  Lemma unblock_tctx_oplace_res {ℭ 𝔅 𝔄 𝔄l 𝔄l'} p n α (K: pctx (uniq_borₛ 𝔅) 𝔄)
      `{!PctxOwnedPath K} κ (K2: pctx ℭ 𝔅) `{!PctxNoShr K2} (ty: type ℭ)
      (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
    pctx_uend K2 = None → pctx_uiok K2 →
    lctx_lft_alive E L (pctx_lft' K2 κ ⊓ ty_lft ty) →
    lctx_lft_incl E L (pctx_slft K2 κ) (ty_lft ty) →
    unblock_tctx E L α T T' f →
    unblock_tctx E L α
      (p ◁ₗown{n} pctx_plug K (ResUniqLty (pctx_plug K2 (UniqBlocked ty (α))) κ)
        +:: T)
      (p ◁ₗown{n} pctx_plug K (ResUniqLty (pctx_plug K2 (OfTy ty)) κ) +:: T')
      (λ π '(x -:: xl), λ '(x' -:: xl'),
        let y := pctx_get K x.1.2 in let y' := pctx_get K x'.1.2 in
        x'.1.1 = x.1.1 ∧ x'.2 = x.2 ∧
        x'.1.2 = pctx_set K x.1.2 (uniq_bor_set_current y
          (match blk_rfn (pctx_get K2 (uniq_bor_current y)) x.2
              (pctx_path K2 (false :: pctx_path K [])) with
           | PlaceIn _ => pctx_set K2 (uniq_bor_current y) (pctx_get K2 (uniq_bor_current y'))
           | PlaceProph _ _ fb =>
               pctx_wset K2 (uniq_bor_current y) (pctx_get K2 (uniq_bor_current y')) (fb π)
           end)) ∧
        vπ (pctx_get K2 (uniq_bor_current y')) π =
          place_rfn_den (blk_rfn (pctx_get K2 (uniq_bor_current y)) x.2
            (pctx_path K2 (false :: pctx_path K []))) π ∧
        f π xl xl').
  Proof.
    iIntros (Hue Huk Alv Incl Un G tid [x xl] ?)
      "#LFT #LCNT #TIME #PROPH #UNIQ #E #L G #†α /=[(%v & %Hp & Own) T]".
    destruct x as [[[l bs0] x₀] ζm].
    iDestruct "Own" as (Hwf D d g) "(#⧖0 & ⧗ & -> & %Hvr & Vp & %Hle & Fr & Own)".
    have ? : PctxSwf K by apply (pctx_swf_of_wf_ns (POwn n K) (ResUniqLty (pctx_plug K2 (UniqBlocked ty α)) κ) (λ H, H) Hwf).
    have ? : PctxSwf K2 by apply (pctx_swf_res_of_wf (POwn n K) κ K2 (UniqBlocked ty α) (λ H, H) Hwf).
    (* The receipts of the leaf. *)
    set e0 := pctx_mode K 0 + 1.
    set e' := pctx_ne K2 e0 0.
    have Hnrc: ∀ X: lty ℭ, lty_num_receipts (pctx_plug K (ResUniqLty (pctx_plug K2 X) κ)) 0 0 =
      pctx_nrc K 0 0 + pctx_nrc K2 e0 0 + lty_num_receipts X e' (pctx_nmm K2 e0 0).
    { intros X. rewrite lty_num_receipts_plug /= lty_num_receipts_plug pctx_ne_owned pctx_nmm_owned.
      rewrite (_: 0 + (0 + pctx_mode K 0) + 1 = e0); [|rewrite /e0; lia].
      rewrite /e'. lia. }
    rewrite Hnrc /=.
    iDestruct (cumulative_time_receipt_sep with "⧗") as "[⧗r ⧗]".
    have He'1: 1 ≤ e'. { unfold e', e0. have := pctx_ne_ge K2 (pctx_mode K 0 + 1) 0. lia. }
    iDestruct (cumulative_time_receipt_mono (1 + (1 + (e' - 1))) with "⧗") as "⧗"; [lia|].
    iDestruct (cumulative_time_receipt_sep with "⧗") as "[⧗a ⧗]".
    iDestruct (cumulative_time_receipt_sep with "⧗") as "[⧗b ⧗e]".
    pose proof (pctx_hmode_ne K2 0 e0 0) as Hhn. set m2 := pctx_hmode K2 0.
    leaf_open "L" with "G" as "[L1 back]"; [set_solver|].
    iDestruct (Alv with "LCNT L1 E") as "#Lα". iDestruct (Incl with "L1 E") as "#Lincl".
    iMod ("back" with "L1") as "G".
    (* Half of [G] for the rest of the context, the other half for the place. *)
    iMod (fractional.frac_split_guard_in_half with "G L") as (γ1) "[GT [GP [#GhT #BackT]]]";
      [solve_ndisj|].
    iMod (Un with "LFT LCNT TIME PROPH UNIQ E GhT GT †α T") as (dT xl') "[#⧖T ToT']".
    iAssert (fractional.half γ1 &&{↑NllftG}&&> @[pctx_lft' K2 κ])%I as "#Hs".
    { iApply (guards_transitive with "GhT"). iApply (guards_transitive with "Lα").
      iApply llftl_intersect_incl_l. }
    iAssert (fractional.half γ1 &&{↑NllftG}&&> @[ty_lft ty])%I as "#Hty".
    { iApply (guards_transitive with "GhT"). iApply (guards_transitive with "Lα").
      iApply llftl_intersect_incl_r. }
    (* The hole of [K]: the resolved unique borrow. *)
    set lt1 := ResUniqLty (pctx_plug K2 (UniqBlocked ty α)) κ.
    rewrite lty_rfn_plug.
    iDestruct (vroot_bown_gplug_open with "Own") as (tπh bkh) "(H & Rest & _)";
      [solve_lshape|by rewrite prfn_pmeta_sized; [|apply sized]; rewrite syn_pmeta_sized; [|apply sized]|by destruct Hvr|].
    iDestruct (vroot_bframe_mode_le with "Rest") as %Hk.
    iDestruct (vroot_bframe_in with "Rest") as %HinK.
    set y := pctx_get K x₀.
    set q0 := pctx_path K [].
    set lr := l.
    destruct y as [[[[[ly z] ξi] d0] g0] idx0] eqn:Hy.
    rewrite /= /res_bnodeb /=. iDestruct "H" as "(Pt & %Hvn & #Vr & N)".
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗a ⧖0") as "[_ £]";
      [solve_ndisj|].
    iDestruct (lc_weaken (pctx_mode K 1 + 1) with "£") as "[£m £1]";
      [rewrite /advance_credits pctx_mode_add; nia|].
    iMod (lc_fupd_elim_laterN with "£m N") as "(#InclK & #Up & %d' & %g' & %Hle' & V)".
    destruct (lty_ruleaf_plug_uniq_blocked K2 ty α) as [Hru|[Hru0 Hru]];
      [by iEval (rewrite Hru /res_upers) in "Up"|].
    rewrite lty_pat_plug lty_rfn_plug.
    set w := pctx_get K2 z. set q2 := pctx_path K2 (false :: q0).
    destruct (blk_rfn_cases w ζm q2) as [Hlr|Hlr]; last first.
    { (* A prophetic leaf: the final bytes of its reborrow are written above it. *)
    set ζi := blk_lookup ζm q2.
    have Hr : lty_rfn (UniqBlocked ty α) w ζm q2 = inl (PlaceGhost w ζi) by rewrite /= Hlr.
    rewrite Hr.
    rewrite lty_rfn_plug (_: lty_rfn (UniqBlocked ty α) (pctx_get K2 z) ζm (pctx_path K2 (false :: q0)) =
      inl (PlaceGhost w ζi)) in Hvn; [|exact Hr].
    (* The facts of the regions of the referent, for its denotation after the unblock. *)
    iDestruct (view_pctx_umsep K2 κ (UniqBlocked ty α) 0 [] (PatUniqBlocked α)
      (inl (PlaceGhost w ζi)) z ζm (false :: q0) with "V") as "[V %Hms2]"; [solve_lshape|].
    have Hlsh2 : prfn_lshape (UniqBlocked ty α) (inl (PlaceGhost w ζi)) by solve_lshape.
    have Hpm2 : prfn_pmeta (inl (PlaceGhost w ζi)) = syn_pmeta (pctx_get K2 z) by rewrite prfn_pmeta_inl.
    iDestruct (bi.persistent_entails_r _ _ (view_pctx_dfits_pure K2 κ (UniqBlocked ty α) 0 []
      (PatUniqBlocked α) (inl (PlaceGhost w ζi)) z ζm (false :: q0) d' g' tid ly
      Hlsh2 Hpm2) with "V") as "[V %Hdf2]".
    iDestruct (view_pctx_no_opened K2 κ (UniqBlocked ty α) with "V") as "[V %Hno]";
      [solve_lshape|by rewrite prfn_pmeta_inl|].
    iAssert (fractional.half γ1 &&{↑NllftG}&&> @[pctx_slft K2 κ])%I as "#Hsl".
    { iApply (guards_transitive with "Hs"). by iApply pctx_lft'_slft. }
    iDestruct (view_pctx_acc K2 κ (UniqBlocked ty α) 0 [] (PatUniqBlocked α)
      (inl (PlaceGhost w ζi)) z ζm (false :: q0) d' g' tid ly (fractional.half γ1) with "Hs V") as (dh gh segsh) "([%Hdh [%Hgh [%Hin _]]] & Vh & #Gs & Cl)";
      [solve_lshape|by rewrite prfn_pmeta_inl|].
    iEval (rewrite /= /view_leaf) in "Vh". iDestruct "Vh" as "[%Hvh [%bπ [_ Bor]]]".
    set κh := pctx_slft K2 κ.
    set lh := pctx_thin_ptr K2 (lty_size (UniqBlocked ty α)) z ly.
    iMod (fractional.frac_split_guard_in_half NllftG (fractional.half γ1) (fractional.half γ1)
      with "GP []") as (γ2) "[H1 [H2 [#Gh2 #Back2]]]"; [solve_ndisj|iApply guards_refl|].
    iAssert (fractional.half γ2 &&{↑NllftG}&&> @[κh])%I as "#H2κ".
    { iApply (guards_transitive with "Gh2 Hsl"). }
    iAssert (fractional.half γ2 &&{↑NllftG}&&> @[ty_lft ty])%I as "#H2ty".
    { iApply (guards_transitive with "Gh2 Hty"). }
    (* Open the borrow of the leaf and fire its inheritance. *)
    iMod (llftl_bor_acc_guarded with "LFT Bor H2κ H1") as "[Inh Close]"; [solve_ndisj|].
    iMod (lc_fupd_elim_later with "£1 Inh") as "(#Ob & %Hbd & %Hlen & %Hpin & #Mo & Inh)".
    iMod (fupd_mask_mono with "(Inh †α)") as (fv fbs) "[B Upd1]"; [rewrite /lazyB; solve_ndisj|].
    iMod (guarded_upd_run with "H2ty H2 Upd1")
      as "(H2 & %d1 & %g1 & #⧖1 & %x' & %Hfv & Eqz & Gho1)"; [rewrite /lazyE; solve_ndisj|].
    rewrite (rfbytes_at_vbytes_frz _ _ _ x'); [|done]. iDestruct "B" as "[%Hpmx Pt1]".
    simpl in Hpmx, Hvh.
    iDestruct "Pt1" as "[%Hal1 (%R1 & %fv1 & Pt1 & %Hfb1 & Ce1)]".
    iAssert (vbytes_frz ty lh x' fbs) with "[Pt1 Ce1]" as "Pt1".
    { iSplit; [done|]. iExists R1, fv1. by iFrame. }
    (* The credits of the second receipt, for the leaf. *)
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗b ⧖1") as "[#⧖1' £]";
      [solve_ndisj|].
    iDestruct (lc_weaken (m2 + (1 + ((d1 + d1*(g1+2) + (0 + (d1+1)*(g1+1)) + 1 + 1) +
      (m2 + d1 + 1)))) with "£") as "[£k [£e [£o £s]]]"; [rewrite /advance_credits; nia|].
    iMod (lc_fupd_elim_laterN with "£k Gho1") as "Gho1".
    iSimpl in "Eqz". iMod (lc_fupd_elim_later with "£e Eqz") as "Eqz".
    iMod (proph_eqz_obs_by_share_b ty with "LFT H2ty H2 £o Eqz Gho1") as "(#Obs1b & H2 & Gho1)".
    (* Close the borrow at the restored contents, at the same byte state. *)
    iMod (fupd_mask_subseteq (↑Nllft)) as "Upd"; [solve_ndisj|].
    iMod ("Close" $! (vbytes_frz ty lh x' fbs ∗ ▷^m2 ty_gho_own ty x' d1 g1 tid)%I
      with "[Pt1 Gho1]") as "[Bor H1]".
    { iSplitR "Pt1 Gho1"; [|iNext; iFrame "Pt1"; by iApply bi.laterN_intro].
      iIntros "!> [Pt Gho] !> !>". iFrame "Ob Mo". iSplit; [done|]. iSplit; [done|]. iSplit; [done|].
      iIntros "_ !>".
      iExists fv, fbs. iSplitL "Pt".
      { rewrite (rfbytes_at_vbytes_frz _ _ _ x'); [|done]. by iFrame "Pt". }
      iApply guarded_upd_intro. iModIntro. iExists d1, g1. iFrame "⧖1".
      iExists x'. iFrame "Gho". iSplit; [done|]. iNext. by iApply proph_eqz_obs. }
    iMod "Upd" as "_".
    iMod (fupd_mask_mono with "(Back2 H1 H2)") as "GP"; [solve_ndisj|].
    (* Share the leaf into the view. *)
    set g2 := g1 `max` gh.
    iMod (leaf_share_vview_at κh m2 [] ty x' fbs d1 g1 g2 tid lh (fractional.half γ1) ⊤
      with "LFT Hsl Lincl GP Bor") as "Upd"; [solve_ndisj|lia|by erewrite ty_vvalid_pmeta|].
    iMod (lc_step_fupdN_elim_later with "£s Upd") as ">(GP & Vh & #Gb)".
    (* The new depths. *)
    iMod (cumulative_persistent_time_receipt with "TIME ⧗e ⧖1'") as "#⧖2"; [solve_ndisj|].
    set dn := (d1 + pctx_dlev K2) `max` d'. set gn := g2 `max` g'.
    iAssert (@[κh] &&{↑NllftG; gn + 1}&&> gfbytes lh fbs)%I as "#Gfb".
    { iApply (lguards_weaken_later _ _ _ 1); [lia|].
      iApply (guards_weaken_rhs_wand with "Gb"). iIntros "!> (%Ha & %R0 & %fv0 & B & %Hf0 & C)".
      iFrame "B". iIntros "B". iSplit; [done|]. iExists R0, fv0. by iFrame. }
    iAssert (@[κh] &&{↑NllftG; gn + 1}&&> lty_bfacts (OfTy ty) (inl (PlaceIn x')) fbs)%I as "#GBf".
    { iApply (lguards_weaken_later _ _ _ 1); [lia|].
      iApply (guards_pers_weaken with "Gb"). cbn [lty_bfacts].
      destruct (syn_sized ℭ) eqn:Hsz; [|by iIntros].
      rewrite /pbfrepr. iIntros "(_ & %R0 & %fv0 & _ & %Hf0 & C)".
      destruct Hf0 as ((_ & fv' & Hfv' & Hrep) & HR0 & Hfv0). rewrite Hfv0 in Hfv'.
      injection Hfv' as <-.
      have Htop := ty_fval_top ty x' fv0 ltac:(by rewrite syn_kind_sized ?Hsz) Hfv0.
      rewrite Htop in Hrep. rewrite Htop.
      iDestruct (gcells_greg with "C") as "#G"; [exact Hrep|].
      iExists R0, fv0. iFrame "G". iPureIntro. rewrite prfn_wit_inl.
      split_and!; [done|by rewrite (ty_fval_eq ty)|by rewrite (ty_vmty_eq ty)|].
      intros n' π. by rewrite prfn_bmask_inl. }
    (* The hole is closed with its new bytes, which are written into the unions above it. *)
    have Hzv : ptr_valid_range ly (syn_vbsize z).
    { have Hv := ty_vvalid_vbsize _ _ _ Hvn. erewrite syn_vbsize_pmeta; [exact Hv|].
      rewrite -/(prfn_pmeta _) ?lty_rfn_plug pctx_rfn_rpmeta; try (by apply pctx_swf_c); try solve_tpmok.
      symmetry. apply pctx_rpmeta_get. by rewrite /= /prfn_pmeta prfn_wit_inl ?blk_rfn_wit. }
    have Hbok : hole_bok (UniqBlocked ty α) (OfTy ty) (inl (PlaceGhost w ζi)) (inl (PlaceIn x'))
        (syn_vbsize w) fbs.
    { destruct Hfb1 as [[Hlfb Hfv1] [HR1 _]]. split_and!; try done.
      all: try (intros n' π; rewrite prfn_bmask_inl /PlaceGhost /= Forall_fmap;
        apply Forall_forall; intros ??; by eexists).
      - destruct Hfv1 as (fv' & _ & Hrep). rewrite -ty_vmty_eq in Hrep.
        rewrite Hlfb /ty_vsize -ty_vmty_eq -(syn_vbsize_vmty R1 x' fbs (fv_top fv')) //.
        apply syn_vbsize_pmeta. by rewrite Hpmx.
      - intros Hs ? j Hj. apply elem_of_seq in Hj. rewrite syn_vbsize_sized //. lia.
      - intros n' π. by rewrite prfn_bmask_inl.
      - intros Hs Hn. rewrite syn_nocellv_sized // in Hn. destruct Hfv1 as (fv' & Hfv' & Hrep).
        rewrite -ty_fval_eq syn_fval_nocell // in Hfv'.
        apply fmap_Some_1 in Hfv' as (v & _ & ->). rewrite fv_top_lift in Hrep.
        destruct (frepr_lift _ _ _ _ Hrep) as (bs & -> & _).
        apply fbs_plain_fmap. }
    iDestruct "Cl" as "[_ [Cl _]]".
    iDestruct ("Cl" $! (OfTy ty) PatLeaf (inl (PlaceIn x')) d1 g2 dn gn fbs []
      with "[%] [//] [//] [%] [%] [//] [%] [//] [%] [%] [//] Gfb GBf [Vh]") as "V'";
      [apply segs_change_refl|by left|by rewrite /prfn_pmeta !prfn_wit_inl|lia|
       intros k0 b0 Hk0 Hall; apply (place_ghostb_nconst w ζi (length fbs) k0 b0 Hk0 (proj1 Hbok));
         intros π; rewrite -prfn_bmask_inl; apply Hall|
       by rewrite /prfn_pmeta prfn_wit_inl|iIntros (sh); iApply (view_leaf_pat_segs with "Vh"); by intros|].
    set dr := d `max` (S dn + pctx_mode K 0). set gr := g `max` gn.
    have Hinb : pctx_in K2 (pctx_bset K2 z 0 fbs) by apply pctx_in_bset.
    set y' : ~~ (uniq_borₛ 𝔅) :=
      uniq_bor_set_current (ly, z, ξi, d0, g0, idx0) (pctx_set K2 (pctx_bset K2 z 0 fbs) x').
    iModIntro. iExists dT, ((((l, bs0), pctx_set K x₀ y'), ζm) -:: xl').
    iSplitR; [done|].
    iMod "ToT'". iModIntro. iNext. iMod "ToT'". iModIntro.
    iApply (step_fupdN_wand with "ToT'"). iIntros ">(GT & T' & #Obs')".
    iMod (fupd_mask_mono with "(BackT GT GP)") as "$"; [solve_ndisj|].
    iModIntro. iSplitR "Obs'".
    { iFrame "T'". rewrite /tctx_elt_interp. iExists _. iSplit; [done|].
      iSplit; [iPureIntro; by apply (lty_wf_plug_res_leaf (POwn n K) κ K2 (UniqBlocked ty α))|].
      iExists (D `max` (e' - 1 + ((m2 + S d1) `max` g1 + 1))), dr, gr.
      iCombine "⧖0 ⧖2" as "⧖D". iFrame "⧖D".
      have Hpm : syn_pmeta (pctx_set K x₀ y') = syn_pmeta x₀ by apply pctx_set_pmeta.
      rewrite (oroot_fr_pmeta _ x₀ (pctx_set K x₀ y')) // (oroot_ok_pmeta _ x₀ (pctx_set K x₀ y')) //
        (vptr_ok_pmeta _ (pctx_set K x₀ y') x₀) // Hpm.
      iFrame "Fr Vp". rewrite Hnrc /=. rewrite Nat.add_0_r. iFrame "⧗r".
      iSplit; [done|]. iSplit; [done|]. iSplit.
      { iPureIntro. have Hhn': m2 + e' = pctx_dlev K2 + e0.
        { rewrite /m2 /e' Hhn. by destruct (pctx_ulfts K2). }
        have := pctx_depth_sub K d. rewrite /dr /dn /gr /gn /g2 /e0 in Hhn' |- *. clear -Hhn' Hle Hle' Hdh Hgh Hk He'1. lia. }
      rewrite lty_rfn_plug pctx_get_set // pctx_rfn_set //.
      iDestruct (vroot_bframe_change K _ _ _ _ _ (lty_rfn (ResUniqLty (pctx_plug K2 (OfTy ty)) κ) y' ζm q0)
        _ tπh _ _ _ _ _ _ _ None with "Rest") as "Rest";
        [done|by rewrite !prfn_pmeta_sized; [|apply sized..]|by apply hole_cond_nomask|
         by right; split; [|split]|].
      rewrite vroot_xbytes_none.
      iApply (vroot_bown_gplug_close with "[-Rest] [Rest]"); [solve_lshape|..]; last first.
      { rewrite !prfn_pmeta_sized; [|apply sized..].
        iApply (vroot_bframe_depth_mono with "Rest"); lia. }
      rewrite /= /res_bnodeb /= (lty_fold_plug_eq' K2 (OfTy ty) (UniqBlocked ty α)) //.
      rewrite lty_rfn_plug pctx_get_set // pctx_rfn_set //.
      have Hpmc : prfn_pmeta (pctx_rfn K2 (pctx_bset K2 z 0 fbs) ζm (false :: pctx_path K []) (inl (PlaceIn x'))) =
        prfn_pmeta (pctx_rfn K2 z ζm (false :: q0)
          (inl (PlaceGhost w (blk_lookup ζm (pctx_path K2 (false :: q0)))))).
      { rewrite (proj2 (pctx_rfn_bset K2 z 0 fbs ζm _ _ (pctx_swf_c _ _))).
        apply pctx_rfn_pmeta_change; [by apply pctx_swf_c|solve_tpmok|].
        by rewrite /prfn_pmeta !prfn_wit_inl. }
      iEval (rewrite -Hpmc) in "Pt". iFrame "Pt".
      iSplit; [iPureIntro; erewrite ty_vvalid_pmeta; [exact Hvn|]; rewrite ?lty_rfn_plug; exact Hpmc|].
      iSplit; [iApply (vptr_ok_pmeta_wand with "Vr"); rewrite ?lty_rfn_plug; exact (eq_sym Hpmc)|].
      iApply bi.laterN_intro.
      iFrame "InclK". iSplitR.
      { (* The observation of the resolution, at the denotation of the referent after [α]: the
           final bytes of the leaf are written above it. *)
        rewrite Hru /res_upers. iEval (rewrite Hru0 /res_upers) in "Up".
        have HK2s : pctx_swf K2 by apply pctx_swf_c.
        have HK2t : pctx_tpmok K2 by apply pctx_tpmok_c.
        iCombine "Up Obs1b" as "O". iApply (proph_obs_impl with "O")=> π [H1 H2].
        injection H2 as H2 H3.
        trans ((π (uniq_prvar (prfn_wit (pctx_rfn K2 z ζm (false :: q0) (inl (PlaceGhost w ζi)))) ξi)).1);
          [apply uniq_prvar_app_irrel|].
        rewrite H1. symmetry.
        have -> : fbs = PlaceGhostB w ζi π by rewrite -H3; exact (Hpin π).
        apply (pctx_rfn_den_unblock K2 z ζm (false :: q0) ζi x' π); [done|done|done|done| |done|].
        - intros Hrg. destruct (pctx_hfits_valid K2 z ζm (false :: q0) ly Hrg Hin HK2s HK2t Hzv)
            as (Hf & _ & Hs). by eexists.
        - by rewrite H2. }
      iExists dn, gn. iSplit.
      { iPureIntro. rewrite pctx_depth_sub. lia. }
      by rewrite lty_pat_plug. }
    iCombine "Obs1b Obs'" as "Obs". iApply (proph_obs_impl with "Obs")=> π [Heq Hf].
    injection Heq as Heq Hkb.
    rewrite /= pctx_get_set // /y' uniq_bor_current_set pctx_get_set; [|done].
    rewrite -/w -/q2 Hlr /=.
    have Hfbπ : fbs = PlaceGhostB (pctx_get K2 z) ζi π by rewrite -Hkb; exact (Hpin π).
    split; [done|]. split; [done|]. split; [by rewrite /pctx_wset -Hfbπ pctx_bset_set|].
    split; [|done]. symmetry. exact Heq.
    }
    (* A leaf refined by its current value (nothing was lent from it): its value and its bytes
       do not change, they are those of the segments of the unions above it. *)
    have Hr : lty_rfn (UniqBlocked ty α) w ζm q2 = inl (PlaceIn w) by rewrite /= Hlr.
    rewrite Hr Hlr.
    rewrite lty_rfn_plug (_: lty_rfn (UniqBlocked ty α) (pctx_get K2 z) ζm (pctx_path K2 (false :: q0)) =
      inl (PlaceIn w)) in Hvn; [|exact Hr].
    iDestruct (view_pctx_no_opened K2 κ (UniqBlocked ty α) with "V") as "[V %Hno]";
      [solve_lshape|by rewrite prfn_pmeta_inl|].
    iAssert (fractional.half γ1 &&{↑NllftG}&&> @[pctx_slft K2 κ])%I as "#Hsl".
    { iApply (guards_transitive with "Hs"). by iApply pctx_lft'_slft. }
    iDestruct (view_pctx_acc K2 κ (UniqBlocked ty α) 0 [] (PatUniqBlocked α)
      (inl (PlaceIn w)) z ζm (false :: q0) d' g' tid ly (fractional.half γ1) with "Hs V")
      as (dh gh segsh) "([%Hdh [%Hgh [%Hin _]]] & Vh & #Gs & Cl)";
      [solve_lshape|by rewrite prfn_pmeta_inl|].
    iEval (rewrite /= /view_leaf) in "Vh". iDestruct "Vh" as "[%Hvh [%bπ [%Hsp Bor]]]".
    destruct Hsp as [Hbc Hsag].
    set κh := pctx_slft K2 κ.
    set lh := pctx_thin_ptr K2 (lty_size (UniqBlocked ty α)) z ly.
    iMod (fractional.frac_split_guard_in_half NllftG (fractional.half γ1) (fractional.half γ1)
      with "GP []") as (γ2) "[H1 [H2 [#Gh2 #Back2]]]"; [solve_ndisj|iApply guards_refl|].
    iAssert (fractional.half γ2 &&{↑NllftG}&&> @[κh])%I as "#H2κ".
    { iApply (guards_transitive with "Gh2 Hsl"). }
    iAssert (fractional.half γ2 &&{↑NllftG}&&> @[ty_lft ty])%I as "#H2ty".
    { iApply (guards_transitive with "Gh2 Hty"). }
    (* Open the borrow of the leaf and fire its inheritance. *)
    iMod (llftl_bor_acc_guarded with "LFT Bor H2κ H1") as "[Inh Close]"; [solve_ndisj|].
    iMod (lc_fupd_elim_later with "£1 Inh") as "(#Ob & %Hbd & %Hlen & %Hpin & #Mo & Inh)".
    iMod (fupd_mask_mono with "(Inh †α)") as (fv fbs) "[B Upd1]"; [rewrite /lazyB; solve_ndisj|].
    iMod (guarded_upd_run with "H2ty H2 Upd1")
      as "(H2 & %d1 & %g1 & #⧖1 & %x' & %Hfv & Eqz & Gho1)"; [rewrite /lazyE; solve_ndisj|].
    rewrite (rfbytes_at_vbytes_frz _ _ _ x'); [|done]. iDestruct "B" as "[%Hpmx Pt1]".
    simpl in Hpmx, Hvh.
    iDestruct "Pt1" as "[%Hal1 (%R1 & %fv1 & Pt1 & %Hfb1 & Ce1)]".
    iAssert (vbytes_frz ty lh x' fbs) with "[Pt1 Ce1]" as "Pt1".
    { iSplit; [done|]. iExists R1, fv1. by iFrame. }
    (* The credits of the second receipt, for the leaf. *)
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗b ⧖1") as "[#⧖1' £]";
      [solve_ndisj|].
    iDestruct (lc_weaken (m2 + (1 + (m2 + d1 + 1))) with "£") as "[£k [£e £s]]";
      [rewrite /advance_credits; nia|].
    iMod (lc_fupd_elim_laterN with "£k Gho1") as "Gho1".
    iSimpl in "Eqz". iDestruct "Eqz" as "[%Hx' Eqz]". subst x'.
    iMod (lc_fupd_elim_later with "£e Eqz") as "Eqz".
    (* The byte state of the leaf is constant: the bytes in memory are those of the segments. *)
    iMod (proph_eqz_const_obs with "Eqz") as "#Obsb"; [solve_ndisj|].
    iMod (proph_obs_sat with "PROPH Obsb") as %[π0 Hπ0]; [solve_ndisj|].
    have Hfbs : ∀ π, bπ π = fbs by intros π; rewrite (Hbc π π0).
    (* Close the borrow at the restored contents, at the same byte state. *)
    iMod (fupd_mask_subseteq (↑Nllft)) as "Upd"; [solve_ndisj|].
    iMod ("Close" $! (vbytes_frz ty lh w fbs ∗ ▷^m2 ty_gho_own ty w d1 g1 tid)%I
      with "[Pt1 Gho1]") as "[Bor H1]".
    { iSplitR "Pt1 Gho1"; [|iNext; iFrame "Pt1"; by iApply bi.laterN_intro].
      iIntros "!> [Pt Gho] !> !>". iFrame "Ob Mo". repeat (iSplit; [done|]).
      iIntros "_ !>".
      iExists fv, fbs. iSplitL "Pt".
      { rewrite (rfbytes_at_vbytes_frz _ _ _ w); [|done]. by iFrame "Pt". }
      iApply guarded_upd_intro. iModIntro. iExists d1, g1. iFrame "⧖1".
      iExists w. iFrame "Gho". iSplit; [done|]. iSplit; [done|]. iNext. by iApply proph_eqz_obs. }
    iMod "Upd" as "_".
    iMod (fupd_mask_mono with "(Back2 H1 H2)") as "GP"; [solve_ndisj|].
    (* Share the leaf into the view. *)
    set g2 := g1 `max` gh.
    iMod (leaf_share_vview_at κh m2 segsh ty w fbs d1 g1 g2 tid lh (fractional.half γ1) ⊤
      with "LFT Hsl Lincl GP Bor") as "Upd"; [solve_ndisj|lia|by erewrite ty_vvalid_pmeta|].
    iMod (lc_step_fupdN_elim_later with "£s Upd") as ">(GP & Vh & #Gb)".
    (* The new depths. *)
    iMod (cumulative_persistent_time_receipt with "TIME ⧗e ⧖1'") as "#⧖2"; [solve_ndisj|].
    set dn := (d1 + pctx_dlev K2) `max` d'. set gn := g2 `max` g'.
    iAssert (@[κh] &&{↑NllftG; gn + 1}&&> gfbytes lh fbs)%I as "#Gfb".
    { iApply (lguards_weaken_later _ _ _ 1); [lia|].
      iApply (guards_weaken_rhs_wand with "Gb"). iIntros "!> (%Ha & %R0 & %fv0 & B & %Hf0 & C)".
      iFrame "B". iIntros "B". iSplit; [done|]. iExists R0, fv0. by iFrame. }
    iAssert (@[κh] &&{↑NllftG; gn + 1}&&> lty_bfacts (OfTy ty) (inl (PlaceIn w)) fbs)%I as "#GBf".
    { iApply (lguards_weaken_later _ _ _ 1); [lia|].
      iApply (guards_pers_weaken with "Gb"). cbn [lty_bfacts].
      destruct (syn_sized ℭ) eqn:Hsz; [|by iIntros].
      rewrite /pbfrepr. iIntros "(_ & %R0 & %fv0 & _ & %Hf0 & C)".
      destruct Hf0 as ((_ & fv' & Hfv' & Hrep) & HR0 & Hfv0). rewrite Hfv0 in Hfv'.
      injection Hfv' as <-.
      have Htop := ty_fval_top ty w fv0 ltac:(by rewrite syn_kind_sized ?Hsz) Hfv0.
      rewrite Htop in Hrep. rewrite Htop.
      iDestruct (gcells_greg with "C") as "#G"; [exact Hrep|].
      iExists R0, fv0. iFrame "G". iPureIntro. rewrite prfn_wit_inl.
      split_and!; [done|by rewrite (ty_fval_eq ty)|by rewrite (ty_vmty_eq ty)|].
      intros n' π. by rewrite prfn_bmask_inl. }
    (* The hole is closed without a write: its bytes are those of the unions above it. *)
    have Hzv : ptr_valid_range ly (syn_vbsize z).
    { have Hv := ty_vvalid_vbsize _ _ _ Hvn. erewrite syn_vbsize_pmeta; [exact Hv|].
      rewrite -/(prfn_pmeta _) ?lty_rfn_plug pctx_rfn_rpmeta; try (by apply pctx_swf_c); try solve_tpmok.
      symmetry. apply pctx_rpmeta_get. by rewrite /= /prfn_pmeta prfn_wit_inl ?blk_rfn_wit. }
    have Hiok : hole_iok (UniqBlocked ty α) (OfTy ty) (inl (PlaceIn w)) (inl (PlaceIn w))
        (syn_vbsize w) fbs.
    { destruct Hfb1 as [[Hlfb Hfv1] [HR1 _]]. split_and!; try done;
        try (intros n' π; by rewrite prfn_bmask_inl).
      all: try (intros Hs ? j Hj; apply elem_of_seq in Hj; rewrite syn_vbsize_sized //; lia).
      all: try (intros Hs Hn; rewrite syn_nocellv_sized // in Hn; destruct Hfv1 as (fv' & Hfv' & Hrep);
        rewrite -ty_fval_eq syn_fval_nocell // in Hfv';
        apply fmap_Some_1 in Hfv' as (v & _ & ->); rewrite fv_top_lift in Hrep;
        destruct (frepr_lift _ _ _ _ Hrep) as (bs & -> & _); by apply fbs_plain_fmap).
      all: destruct Hfv1 as (fv' & _ & Hrep); rewrite -ty_vmty_eq in Hrep;
        rewrite Hlfb /ty_vsize -ty_vmty_eq -(syn_vbsize_vmty R1 w fbs (fv_top fv')) //;
        apply syn_vbsize_pmeta; by rewrite Hpmx. }
    iDestruct "Cl" as "[_ [_ Cl]]".
    iDestruct ("Cl" $! (OfTy ty) PatLeaf (inl (PlaceIn w)) d1 g2 dn gn fbs
      with "[//] [//] [%] [%] [//] [%] [//] [//] [%] [%] [//] Gfb GBf Vh") as "V'";
      [by left|by rewrite /prfn_pmeta !prfn_wit_inl|lia|
       intros π; rewrite -(Hfbs π); apply Hsag|by rewrite /prfn_pmeta prfn_wit_inl|].
    set dr := d `max` (S dn + pctx_mode K 0). set gr := g `max` gn.
    have Hzs : pctx_set K2 z w = z by apply pctx_set_get.
    set y' : ~~ (uniq_borₛ 𝔅) := uniq_bor_set_current (ly, z, ξi, d0, g0, idx0) (pctx_set K2 z w).
    iModIntro. iExists dT, ((((l, bs0), pctx_set K x₀ y'), ζm) -:: xl').
    iSplitR; [done|].
    iMod "ToT'". iModIntro. iNext. iMod "ToT'". iModIntro.
    iApply (step_fupdN_wand with "ToT'"). iIntros ">(GT & T' & #Obs')".
    iMod (fupd_mask_mono with "(BackT GT GP)") as "$"; [solve_ndisj|].
    iModIntro. iSplitR "Obs'".
    { iFrame "T'". rewrite /tctx_elt_interp. iExists _. iSplit; [done|].
      iSplit; [iPureIntro; by apply (lty_wf_plug_res_leaf (POwn n K) κ K2 (UniqBlocked ty α))|].
      iExists (D `max` (e' - 1 + ((m2 + S d1) `max` g1 + 1))), dr, gr.
      iCombine "⧖0 ⧖2" as "⧖D". iFrame "⧖D".
      have Hpm : syn_pmeta (pctx_set K x₀ y') = syn_pmeta x₀ by apply pctx_set_pmeta.
      rewrite (oroot_fr_pmeta _ x₀ (pctx_set K x₀ y')) // (oroot_ok_pmeta _ x₀ (pctx_set K x₀ y')) //
        (vptr_ok_pmeta _ (pctx_set K x₀ y') x₀) // Hpm.
      iFrame "Fr Vp". rewrite Hnrc /=. rewrite Nat.add_0_r. iFrame "⧗r".
      iSplit; [done|]. iSplit; [done|]. iSplit.
      { iPureIntro. have Hhn': m2 + e' = pctx_dlev K2 + e0.
        { rewrite /m2 /e' Hhn. by destruct (pctx_ulfts K2). }
        have := pctx_depth_sub K d. rewrite /dr /dn /gr /gn /g2 /e0 in Hhn' |- *. clear -Hhn' Hle Hle' Hdh Hgh Hk He'1. lia. }
      rewrite lty_rfn_plug pctx_get_set // pctx_rfn_set //.
      iDestruct (vroot_bframe_change K _ _ _ _ _ (lty_rfn (ResUniqLty (pctx_plug K2 (OfTy ty)) κ) y' ζm q0)
        _ tπh _ _ _ _ _ _ _ None with "Rest") as "Rest";
        [done|by rewrite !prfn_pmeta_sized; [|apply sized..]|by apply hole_cond_nomask|
         by right; split; [|split]|].
      rewrite vroot_xbytes_none.
      iApply (vroot_bown_gplug_close with "[-Rest] [Rest]"); [solve_lshape|..]; last first.
      { rewrite !prfn_pmeta_sized; [|apply sized..].
        iApply (vroot_bframe_depth_mono with "Rest"); lia. }
      rewrite /= /res_bnodeb /= (lty_fold_plug_eq' K2 (OfTy ty) (UniqBlocked ty α)) //.
      rewrite lty_rfn_plug pctx_get_set // pctx_rfn_set // ?Hzs.
      iFrame "Pt".
      iSplit; [iPureIntro; exact Hvn|].
      iSplit; [iExact "Vr"|].
      iApply bi.laterN_intro.
      iFrame "InclK". iSplitR.
      { (* The observation of the resolution: the referent is as it was. *)
        rewrite Hru /res_upers. iEval (rewrite Hru0 /res_upers) in "Up". iExact "Up". }
      iExists dn, gn. iSplit.
      { iPureIntro. rewrite pctx_depth_sub. lia. }
      by rewrite lty_pat_plug. }
    iApply (proph_obs_impl with "Obs'")=> π Hf.
    rewrite /= pctx_get_set // /y' uniq_bor_current_set pctx_get_set; [|done].
    split_and!; done.
  Qed.

End unblock.

(** * Dropping a resolved place *)

Section drop.
  Context `{!typeG Σ}.

  (** A resolved place (or any place) is dropped without further resolution: the boxes of
      its owned part are freed ([drop_boxes]), the resolved and shared leaves are forgotten
      (the views of the resolved unique borrows go with them, their referents stay with
      their lenders), then the memory of the place is freed. *)
  Lemma type_drop_oplace_res_instr {𝔄} E L I p n (nz: Z) {az: Z} (lt: lty 𝔄) :
    lty_freeb lt = true → n = lty_size lt → nz = Z.of_nat n → az = Z.of_nat (lty_align lt) →
    typed_instr E L I +[p ◁ₗown{n} lt] (drop_boxes lt p #☠;; new_delete.delete [ #nz; #az; p])%E
      (λ _, +[]) (λ post '-[x], post -[]).
  Proof.
    intros Hf Hn Hnz Haz. eapply typed_instr_tr_impl;
      [|apply (type_drop_oplace_deep_instr _ _ _ _ _ _ lt (λ _ _ _ _, True)); [done..|]].
    - intros post [x []] mask π Hp _. done.
    - apply (lty_rslv_of _ _ _ (λ _ _, True)), lty_resolve_just.
  Qed.

End drop.

(** * Folding a resolved unique borrow *)

Section share_fold.
  Context `{!typeG Σ}.

  (* A resolved unique borrow with a compound referent is not folded to a shared reference:
     on bytes, the guards of the bytes of the components ([cbytes], existential bytes)
     cannot be combined into a guard of the bytes of the whole ([guards_and_point] needs a
     point property); see [design_docs/minirust-memory-model.md]. *)
End share_fold.
