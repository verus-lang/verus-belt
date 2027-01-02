(** * Slice places: the conversions of sub-slices

  The conversions of [design_docs/layout-meta-and-slices.md], §8.5, on the ownership of slice
  place types, at byte trees (the tree does not change): a slice place is split at the length
  of a prefix ([slice_split_bconv]: at the value of a path [p ◁ᵥ int_ty usize], the
  specification learns [px_len (VariableLength p) 0 = Z.to_nat i], or at a constant) and joined
  back ([slice_join_bconv]); a slice of folded elements is an array of known length
  ([slice_to_array_bconv], and back). The sub-slice that is converted is at the hole of a
  context [Ks] of parts of split slices ([pctx_concats], [concats_bconv]); in the slice place of
  an array, [asslice_concats_bconv]. The value of the place does not change: only the place
  type does.

  The rules are [type_vplace_asslice_*_instr] (the slice place of an array) and
  [type_vplace_slice_*_instr] (at a slice-typed hole: the referent of a unique borrow of a
  slice, the pointee of a box of a slice, the tail of a struct) of [place_proj_cases.v], at
  any hole below no shared reference, and the rules below a shared reference at the end of
  this file. *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export type ltype lpath vplace place_own place_pshr slice_ty int.
From lrust.typing Require Import type_context programs lft_contexts uniq_util own bytes_layout value_ctx.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅: syn_type.

(** * Contexts of parts of split slices *)

Section concats.
  Context `{!typeG Σ}.

  (** The context is a path through parts of split slices, whose other parts are slice place
      types. *)
  Fixpoint pctx_concats {𝔅 𝔄} (Ks: pctx 𝔅 𝔄) : Prop :=
    match Ks with
    | PHole => True
    | PConcatL Ks r _ => lty_sshape r ∧ pctx_concats Ks
    | PConcatR l Ks _ => lty_sshape l ∧ pctx_concats Ks
    | _ => False
    end.

  Lemma lty_sshape_concats {𝔅 𝔄} (Ks: pctx 𝔅 𝔄) lt :
    pctx_concats Ks → lty_sshape lt → lty_sshape (pctx_plug Ks lt).
  Proof. induction Ks; simpl; naive_solver. Qed.

  Lemma lty_num_receipts_concats {𝔅 𝔄} (Ks: pctx 𝔅 𝔄) (lt lt': lty 𝔅) :
    lty_num_receipts lt' = lty_num_receipts lt → lty_num_receipts (pctx_plug Ks lt') = lty_num_receipts (pctx_plug Ks lt).
  Proof. apply lty_num_receipts_plug_eq. Qed.

  (** ** Conversions of sub-slices *)

  Lemma big_sepL_take_drop_stride {A} (Φ: A → thin_ptr → iProp Σ) (xs: list A) k sz l :
    k ≤ length xs →
    ([∗ list] j ↦ x ∈ xs, Φ x (l +ₗ (j * sz)%nat)) ⊣⊢
    ([∗ list] j ↦ x ∈ take k xs, Φ x (l +ₗ (j * sz)%nat)) ∗
    ([∗ list] j ↦ x ∈ drop k xs, Φ x ((l +ₗ (k * sz)%nat) +ₗ (j * sz)%nat)).
  Proof.
    intros Hk. rewrite -{1}(take_drop k xs) big_sepL_app length_take_le //.
    by setoid_rewrite shift_thin_ptr_stride.
  Qed.

  Lemma lty_sshape_fatb {𝔄} (lt: lty 𝔄) : lty_sshape lt → lty_fatb lt = false.
  Proof. induction 𝔄, lt using lty_ind'; simpl; try done; auto. Qed.

  (** ** The conversions of sub-slices at byte trees: the tree does not change *)

  Lemma ltype_obown_concat_sshape {iv: bool} {o bk 𝔄} (lt1 lt2: lty (sliceₛ 𝔄)) px m p1 p2 xs ζm q tπ d g tid l :
    lty_sshape lt1 → lty_sshape lt2 →
    ltype_obownb bk o false false iv (ConcatLty lt1 lt2 px) m (PatStruct [p1; p2])
      (lty_rfn (ConcatLty lt1 lt2 px) xs ζm q) tπ d g tid l ⊣⊢
    ⌜px_ok px ∧ px_len px (length xs) ≤ length xs⌝ ∗ ∃ tπ1 tπ2, ⌜∀ π, tπ π = bt_app (tπ1 π) (tπ2 π)⌝ ∗
    ltype_obownb bk o false false iv lt1 m p1 (lty_rfn lt1 (take (px_len px (length xs)) xs) ζm (fcode 0 ++ q))
      tπ1 d g tid l ∗
    ltype_obownb bk o false false iv lt2 m p2 (lty_rfn lt2 (drop (px_len px (length xs)) xs) ζm (fcode 1 ++ q))
      tπ2 d g tid (l +ₗ (px_len px (length xs) * syn_bsize 𝔄)%nat).
  Proof.
    intros H1 H2. rewrite /= /concat_bnode length_app !length_lty_rfn_sshape //.
    rewrite -length_app take_drop.
    destruct (decide (px_len px (length xs) ≤ length xs)) as [Hk|Hk]; last first.
    { iSplit; [iIntros "[% _]"|iIntros "[% _]"]; naive_solver. }
    rewrite take_app_length' ?drop_app_length'; [|by rewrite length_lty_rfn_sshape // length_take_le..].
    rewrite !lty_rfn_pshape_join; [|by apply lty_sshape_pshape..].
    by rewrite !(ltype_bown_nonleaf false); [|by apply lty_sshape_fatb..].
  Qed.

  Lemma ltype_obown_asslice_sshape {iv: bool} {bk 𝔄} n `{!ArrayLen n} (ty: type 𝔄) (lt: lty (sliceₛ 𝔄)) m
      (y: ~~(arrayₛ n 𝔄)) ζm q tπ d g tid l :
    lty_sshape lt →
    ltype_obownb bk false false false iv (AsSliceLty n ty lt) m (lty_pat (AsSliceLty n ty lt))
      (lty_rfn (AsSliceLty n ty lt) y ζm q) tπ d g tid l ⊣⊢
    ltype_obownb bk false false false iv lt m (lty_pat lt) (lty_rfn lt (array_to_list y) ζm (fcode 0 ++ q))
      tπ d g tid l ∗ struct_pad (array_lay n 𝔄) (replicate n 𝔄) l.
  Proof.
    intros Hs. rewrite /= /asslice_bnode parray_to_list_set;
      [|by rewrite length_lty_rfn_sshape // length_array_to_list].
    by rewrite -(lty_rfn_sshape lt).
  Qed.

  (** A conversion of the sub-slice at the hole of [Ks] at byte trees, keeping the tree. *)
  Lemma concats_bconv {iv: bool} {bk 𝔅 𝔄} (Ks: pctx 𝔅 𝔄) (lt lt': lty 𝔅) (P: ~~𝔅 → Prop) (R: Prop) m E ζm :
    pctx_concats Ks → lty_sshape lt → lty_sshape lt' →
    (∀ ys q tπ d g tid l, P ys →
      ltype_obownb bk false false false iv lt m (lty_pat lt) (lty_rfn lt ys ζm q) tπ d g tid l ={E}=∗
      ⌜R⌝ ∗ ltype_obownb bk false false false iv lt' m (lty_pat lt') (lty_rfn lt' ys ζm q) tπ d g tid l) →
    ∀ xs q tπ d g tid l, P (pctx_get Ks xs) →
      ltype_obownb bk false false false iv (pctx_plug Ks lt) m (lty_pat (pctx_plug Ks lt))
        (lty_rfn (pctx_plug Ks lt) xs ζm q) tπ d g tid l ={E}=∗
      ⌜R⌝ ∗ ltype_obownb bk false false false iv (pctx_plug Ks lt') m (lty_pat (pctx_plug Ks lt'))
        (lty_rfn (pctx_plug Ks lt') xs ζm q) tπ d g tid l.
  Proof.
    intros HS Hs Hs' Hc. induction Ks; simpl in HS; try done; intros xs q tπ d g tid lc HP;
      try by apply Hc.
    - destruct HS as [Hr HS]. cbn [pctx_plug lty_pat].
      rewrite !ltype_obown_concat_sshape //; try by apply lty_sshape_concats.
      iIntros "($ & %tπ1 & %tπ2 & %Ht & A & B)".
      iMod (IHKs lt lt' P HS Hs Hs' Hc with "A") as "[$ A]"; [done|].
      iModIntro. iExists tπ1, tπ2. by iFrame.
    - destruct HS as [Hl HS]. cbn [pctx_plug lty_pat].
      rewrite !ltype_obown_concat_sshape //; try by apply lty_sshape_concats.
      iIntros "($ & %tπ1 & %tπ2 & %Ht & B & A)".
      iMod (IHKs lt lt' P HS Hs Hs' Hc with "A") as "[$ A]"; [done|].
      iModIntro. iExists tπ1, tπ2. by iFrame.
  Qed.

  Lemma ltype_obown_slice {iv: bool} {o bk 𝔄} (ty: type 𝔄) m xs ζm q tπ d g tid l :
    ltype_obownb bk o false false iv (SliceLty (OfTy ty)) m (lty_pat (SliceLty (OfTy ty)))
      (lty_rfn (SliceLty (OfTy ty)) xs ζm q) tπ d g tid l ⊣⊢
    ∃ tπs, ⌜∀ π, tπ π = elems_tree tπs π⌝ ∗
      [∗ list] j ↦ x; tπ' ∈ xs; tπs, bleaf (leaf_bownb bk false m ty PatLeaf) (inl (PlaceIn x)) tπ' d g tid
        (l +ₗ (j * syn_bsize 𝔄)%nat).
  Proof. rewrite lty_rfn_slice_ofty /= /slice_bnode /elems_bnode. by setoid_rewrite big_sepL2_fmap_l. Qed.

  Lemma big_sepL2_take_drop_stride {A B} (Φ: A → B → thin_ptr → iProp Σ) (xs: list A) (ys: list B)
      k sz l :
    k ≤ length xs → length xs = length ys →
    ([∗ list] j ↦ x; y ∈ xs; ys, Φ x y (l +ₗ (j * sz)%nat)) ⊣⊢
    ([∗ list] j ↦ x; y ∈ take k xs; take k ys, Φ x y (l +ₗ (j * sz)%nat)) ∗
    ([∗ list] j ↦ x; y ∈ drop k xs; drop k ys, Φ x y ((l +ₗ (k * sz)%nat) +ₗ (j * sz)%nat)).
  Proof.
    intros Hk Hl. rewrite -{1}(take_drop k xs) -{1}(take_drop k ys).
    rewrite big_sepL2_app_same_length; [|left; rewrite !length_take; lia].
    rewrite length_take_le //. by setoid_rewrite shift_thin_ptr_stride.
  Qed.

  Lemma slice_split_bconv {iv: bool} {bk 𝔄} (ty: type 𝔄) px m E ζm ys q tπ d g tid l :
    px_ok px ∧ px_len px (length ys) ≤ length ys →
    ltype_obownb bk false false false iv (SliceLty (OfTy ty)) m (lty_pat (SliceLty (OfTy ty)))
      (lty_rfn (SliceLty (OfTy ty)) ys ζm q) tπ d g tid l ={E}=∗
    ⌜True⌝ ∗ ltype_obownb bk false false false iv (ConcatLty (SliceLty (OfTy ty)) (SliceLty (OfTy ty)) px) m
      (lty_pat (ConcatLty (SliceLty (OfTy ty)) (SliceLty (OfTy ty)) px))
      (lty_rfn (ConcatLty (SliceLty (OfTy ty)) (SliceLty (OfTy ty)) px) ys ζm q) tπ d g tid l.
  Proof.
    intros [? Hk]. rewrite ltype_obown_concat_sshape // !ltype_obown_slice.
    iIntros "(%tπs & %Ht & B)". iDestruct (big_sepL2_length with "B") as %Hl.
    rewrite (big_sepL2_take_drop_stride (λ x tπ' l', bleaf (leaf_bownb bk false m ty PatLeaf)
      (inl (PlaceIn x)) tπ' d g tid l') ys tπs (px_len px (length ys))) //.
    iDestruct "B" as "[A B]". iModIntro. iSplit; [done|]. iSplit; [done|].
    iExists (elems_tree (take (px_len px (length ys)) tπs)), (elems_tree (drop (px_len px (length ys)) tπs)).
    iSplit; [iPureIntro; intros π; by rewrite Ht /elems_tree -bt_concat_app -fmap_app take_drop|].
    iSplitL "A"; iApply ltype_obown_slice; iExists _; by iFrame.
  Qed.

  Lemma slice_join_bconv {iv: bool} {bk 𝔄} (ty: type 𝔄) px m E ζm ys q tπ d g tid l :
    ltype_obownb bk false false false iv (ConcatLty (SliceLty (OfTy ty)) (SliceLty (OfTy ty)) px) m
      (lty_pat (ConcatLty (SliceLty (OfTy ty)) (SliceLty (OfTy ty)) px))
      (lty_rfn (ConcatLty (SliceLty (OfTy ty)) (SliceLty (OfTy ty)) px) ys ζm q) tπ d g tid l ={E}=∗
    ⌜px_ok px⌝ ∗ ltype_obownb bk false false false iv (SliceLty (OfTy ty)) m (lty_pat (SliceLty (OfTy ty)))
      (lty_rfn (SliceLty (OfTy ty)) ys ζm q) tπ d g tid l.
  Proof.
    rewrite ltype_obown_concat_sshape // ltype_obown_slice.
    iIntros "([% %Hk] & %tπ1 & %tπ2 & %Ht & A & B) !>".
    iDestruct (ltype_obown_slice with "A") as (tπs1 Ht1) "A".
    iDestruct (ltype_obown_slice with "B") as (tπs2 Ht2) "B".
    iSplit; [done|].
    iDestruct (big_sepL2_length with "A") as %Hl1. iDestruct (big_sepL2_length with "B") as %Hl2.
    have Hk' : px_len px (length ys) ≤ length ys := Hk.
    rewrite length_take_le // in Hl1. rewrite length_drop in Hl2.
    have {}Hl2 : length ys - px_len px (length ys) = length tπs2 := Hl2.
    iExists (tπs1 ++ tπs2). iSplit.
    { iPureIntro. intros π. by rewrite Ht Ht1 Ht2 /elems_tree fmap_app bt_concat_app. }
    rewrite (big_sepL2_take_drop_stride (λ x tπ' l', bleaf (leaf_bownb bk false m ty PatLeaf)
      (inl (PlaceIn x)) tπ' d g tid l') ys (tπs1 ++ tπs2) (px_len px (length ys))); [|exact Hk'|rewrite length_app -Hl1 -Hl2; by apply Nat.le_add_sub].
    rewrite take_app_length' // drop_app_length' //. iFrame.
  Qed.

  (** An array of [n] elements of a uniform slice place ([lty_colok]) and the slice of them: the
      elements of the array are at the [o] of its node, those of the slice at [o = true]. *)
  Lemma ltype_obown_array_slice {iv: bool} {bk 𝔄} o o' b n (lt: lty 𝔄) m (xs: list (~~𝔄)) ζm q
      tπ d g tid l :
    lty_colok b lt = true → length xs = n →
    ltype_obownb bk o false false iv (ArrayLty n lt) m (lty_pat (ArrayLty n lt))
      (lty_rfn (ArrayLty n lt) xs ζm q) tπ d g tid l ⊣⊢
    ltype_obownb bk o' false false iv (SliceLty lt) m (lty_pat (SliceLty lt))
      (lty_rfn (SliceLty lt) xs ζm q) tπ d g tid l.
  Proof.
    intros Hc Hn. cbn [ltype_obownb lty_rfn lty_pat]. rewrite /array_bnode /slice_bnode /elems_bnode.
    rewrite take_ge ?drop_ge ?Hn // app_nil_r length_imap Hn (bi.pure_True (n = n)) // left_id.
    do 3 f_equiv. apply big_sepL2_proper=> j x tπ' Hj _.
    have Hjn : (j < n)%nat. { apply lookup_lt_Some in Hj. rewrite length_imap in Hj. lia. }
    have -> : pat_nth (PatStruct (replicate n (lty_pat lt))) j = lty_pat lt.
    { by rewrite /pat_nth /= lookup_replicate_2. }
    rewrite /pat_nth /=. by rewrite !(ltype_obownb_colok_o _ _ _ b).
  Qed.

  Lemma slice_to_array_bconv {iv: bool} {bk 𝔄} b (lt: lty 𝔄) n m E ζm (ys: list (~~𝔄)) q tπ d g
      tid l :
    lty_colok b lt = true → length ys = n →
    ltype_obownb bk false false false iv (SliceLty lt) m (lty_pat (SliceLty lt))
      (lty_rfn (SliceLty lt) ys ζm q) tπ d g tid l ={E}=∗
    ⌜True⌝ ∗ ltype_obownb bk false false false iv (ArrayLty n lt) m (lty_pat (ArrayLty n lt))
      (lty_rfn (ArrayLty n lt) ys ζm q) tπ d g tid l.
  Proof. intros Hc Hn. rewrite (ltype_obown_array_slice false false b) //. by iIntros "$ !>". Qed.

  Lemma array_to_slice_bconv {iv: bool} {bk 𝔄} b (lt: lty 𝔄) n m E ζm (ys: list (~~𝔄)) q tπ d g
      tid l :
    lty_colok b lt = true →
    ltype_obownb bk false false false iv (ArrayLty n lt) m (lty_pat (ArrayLty n lt))
      (lty_rfn (ArrayLty n lt) ys ζm q) tπ d g tid l ={E}=∗
    ⌜True⌝ ∗ ltype_obownb bk false false false iv (SliceLty lt) m (lty_pat (SliceLty lt))
      (lty_rfn (SliceLty lt) ys ζm q) tπ d g tid l.
  Proof.
    iIntros (Hc) "H". iAssert ⌜length ys = n⌝%I as %Hn.
    { cbn [ltype_obownb lty_rfn]. rewrite /array_bnode. iDestruct "H" as "[%Hl _]". iPureIntro.
      move: Hl. rewrite length_app length_imap length_fmap -length_app take_drop //. }
    rewrite (ltype_obown_array_slice false false b) //. by iFrame.
  Qed.

  Lemma asslice_concats_bconv {iv: bool} {bk 𝔄} n `{!ArrayLen n} (ty: type 𝔄) (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄))
      (lt lt': lty (sliceₛ 𝔄)) (P: list (~~𝔄) → Prop) (R: Prop) m E :
    pctx_concats Ks → lty_sshape lt → lty_sshape lt' →
    (∀ ζm ys q tπ d g tid l, P ys →
      ltype_obownb bk false false false iv lt m (lty_pat lt) (lty_rfn lt ys ζm q) tπ d g tid l ={E}=∗
      ⌜R⌝ ∗ ltype_obownb bk false false false iv lt' m (lty_pat lt') (lty_rfn lt' ys ζm q) tπ d g tid l) →
    ∀ y ζm q tπ d g tid l, P (pctx_get Ks (array_to_list y)) →
      ltype_obownb bk false false false iv (AsSliceLty n ty (pctx_plug Ks lt)) m
        (lty_pat (AsSliceLty n ty (pctx_plug Ks lt)))
        (lty_rfn (AsSliceLty n ty (pctx_plug Ks lt)) y ζm q) tπ d g tid l ={E}=∗
      ⌜R⌝ ∗ ltype_obownb bk false false false iv (AsSliceLty n ty (pctx_plug Ks lt')) m
        (lty_pat (AsSliceLty n ty (pctx_plug Ks lt')))
        (lty_rfn (AsSliceLty n ty (pctx_plug Ks lt')) y ζm q) tπ d g tid l.
  Proof.
    intros HS Hs Hs' Hc y ζm q tπ d g tid l HP.
    rewrite !ltype_obown_asslice_sshape; try by apply lty_sshape_concats.
    iIntros "[A $]". by iApply (concats_bconv Ks lt lt' P R m E ζm HS Hs Hs' (Hc ζm) with "A").
  Qed.

  (** A sub-slice of [k > 0] elements seen as the array of its elements, and back (the
      alignment of the array is that of its first element). *)
  Lemma lty_rfn_asarray_slice {𝔄} k `{!ArrayLen k} (ty: type 𝔄) w ys ζm q :
    lty_rfn (AsArrayLty k ty w (AsSliceLty k ty (SliceLty (OfTy ty)))) ys ζm q = lty_rfn (SliceLty (OfTy ty)) ys ζm q.
  Proof.
    rewrite /= ?imap_place_in /arr_rfn. case_decide as Hl; [|done]. f_equal. cbn [arr_split].
    rewrite parray_to_list_set; [|by rewrite length_fmap length_array_to_list].
    by rewrite array_to_list_parray parray_to_list_set.
  Qed.

  Lemma slice_to_asarray_bconv {iv: bool} {bk 𝔄} k `{!ArrayLen k} (ty: type 𝔄) w m E ζm ys q tπ d g tid l :
    0 < k ∧ length ys = k →
    ltype_obownb bk false false false iv (SliceLty (OfTy ty)) m (lty_pat (SliceLty (OfTy ty)))
      (lty_rfn (SliceLty (OfTy ty)) ys ζm q) tπ d g tid l ={E}=∗
    ⌜True⌝ ∗ ltype_obownb bk false false false iv (AsArrayLty k ty w (AsSliceLty k ty (SliceLty (OfTy ty)))) m
      (lty_pat (AsArrayLty k ty w (AsSliceLty k ty (SliceLty (OfTy ty)))))
      (lty_rfn (AsArrayLty k ty w (AsSliceLty k ty (SliceLty (OfTy ty)))) ys ζm q) tπ d g tid l.
  Proof.
    intros [Hk Hl]. cbn [lty_pat]. rewrite (ltype_obownb_asarray bk false false) //.
    rewrite ltype_obown_asslice_sshape //.
    rewrite array_to_list_parray parray_to_list_set //.
    iIntros "H". iAssert ⌜thin_ptr_aligned l (syn_align 𝔄)⌝%I as %Hal.
    { rewrite ltype_obown_slice. iDestruct "H" as (tπs Ht) "B".
      destruct ys as [|y ys]; [simpl in Hl; lia|]. destruct tπs as [|tπ0 tπs]; [done|].
      rewrite big_sepL2_cons. iDestruct "B" as "[B _]". rewrite /= ?Nat.mul_0_l shift_thin_ptr_0_nat.
      iDestruct "B" as (bπ _) "B". iDestruct "B" as (x fbs _ _) "[Pt _]".
      iDestruct (bkfrz_aligned with "Pt") as %Ha. by rewrite ty_align_eq in Ha. }
    iModIntro. iSplit; [done|]. iSplit; [done|]. iFrame "H". by iApply struct_pad_array.
  Qed.

  Lemma asarray_to_slice_bconv {iv: bool} {bk 𝔄} k `{!ArrayLen k} (ty: type 𝔄) w m E ζm ys q tπ d g tid l :
    ltype_obownb bk false false false iv (AsArrayLty k ty w (AsSliceLty k ty (SliceLty (OfTy ty)))) m
      (lty_pat (AsArrayLty k ty w (AsSliceLty k ty (SliceLty (OfTy ty)))))
      (lty_rfn (AsArrayLty k ty w (AsSliceLty k ty (SliceLty (OfTy ty)))) ys ζm q) tπ d g tid l ={E}=∗
    ⌜True⌝ ∗ ltype_obownb bk false false false iv (SliceLty (OfTy ty)) m (lty_pat (SliceLty (OfTy ty)))
      (lty_rfn (SliceLty (OfTy ty)) ys ζm q) tπ d g tid l.
  Proof.
    iIntros "H". iDestruct (ltype_obownb_asarray_pos with "H") as %Hk. iRevert "H".
    cbn [lty_pat]. rewrite (ltype_obownb_asarray bk false false) //.
    rewrite ltype_obown_asslice_sshape //.
    iIntros "(%Hl & H & _) !>". rewrite array_to_list_parray parray_to_list_set //. by iFrame.
  Qed.


End concats.

(** * The rules *)

Section rules.
  Context `{!typeG Σ}.

  (** ** Well-formedness of the slice conversions, at any position *)

  Lemma lty_wfg_slice_split s {𝔄} (ty: type 𝔄) px :
    px_end px = false → px_closed px →
    lty_wfg s (SliceLty (OfTy ty)) → lty_wfg s (ConcatLty (SliceLty (OfTy ty)) (SliceLty (OfTy ty)) px).
  Proof.
    intros He Hc. destruct s as [r v pt rs k op mt]; destruct v, pt, rs, k; simpl; rewrite He;
      naive_solver.
  Qed.
  (** A split at [EndLength] needs the metadata of the slice ([wp_meta]). *)
  Lemma lty_wfg_slice_split_end s {𝔄} (ty: type 𝔄) k :
    wp_meta s = true →
    lty_wfg s (SliceLty (OfTy ty)) → lty_wfg s (ConcatLty (SliceLty (OfTy ty)) (SliceLty (OfTy ty)) (EndLength k)).
  Proof.
    intros Hm. destruct s as [r v pt rs k' op mt]; destruct v, pt, rs, k'; simpl in *; subst;
      naive_solver.
  Qed.
  Lemma pctx_concats_meta {𝔅 𝔄} (Ks: pctx 𝔅 𝔄) s :
    pctx_concats Ks → wp_meta (pctx_gpos Ks s) = wp_meta s.
  Proof. induction Ks in s |- *; simpl; try done; intros [_ H]; by rewrite IHKs. Qed.
  Lemma lty_wfg_slice_join s {𝔄} (ty: type 𝔄) px :
    lty_wfg s (ConcatLty (SliceLty (OfTy ty)) (SliceLty (OfTy ty)) px) → lty_wfg s (SliceLty (OfTy ty)).
  Proof. destruct s as [r v pt rs k]; destruct v, pt, rs, k; simpl; naive_solver. Qed.
  Lemma lty_wfg_slice_to_array s {𝔄} (ty: type 𝔄) k :
    lty_wfg s (SliceLty (OfTy ty)) → lty_wfg s (ArrayLty k (OfTy ty)).
  Proof. destruct s as [r v pt rs kd op mt]; destruct v, pt, rs, kd, op; simpl; naive_solver. Qed.
  Lemma lty_wfg_array_to_slice s {𝔄} (ty: type 𝔄) k :
    lty_wfg s (ArrayLty k (OfTy ty)) → lty_wfg s (SliceLty (OfTy ty)).
  Proof. destruct s as [r v pt rs kd op mt]; destruct v, pt, rs, kd, op; simpl; naive_solver. Qed.

  (** The receipts of a place are at most those of the column ([lty_ncol]). *)
  Lemma lty_num_receipts_le_ncol {𝔄} (lt: lty 𝔄) e mm : lty_num_receipts lt e mm ≤ lty_ncol lt e mm.
  Proof.
    revert e mm.
    induction 𝔄, lt as [𝔄 ty|𝔄 ty κ|𝔄 lt κ IH|𝔄 n lt IH|𝔄l L u lts IH|𝔄 lt κ IH|𝔄l EL tyl i lt IH|
      𝔄 lt κ IH|𝔄 ty|𝔄 lt κ IH|𝔄 ty|𝔄 lte IHe|𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2|𝔄 n ? ty lt IH|
      𝔄l UL tyl lts IH|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|
      𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX] using lty_ind'; intros e mm; simpl; try done.
    - induction IH as [|𝔅 𝔅l lt lts Hlt _ IHl]; [done|]. simpl. specialize (Hlt e mm). lia.
    - specialize (IH e mm). lia.
    - specialize (IH e mm). nia.
    - specialize (IH1 e mm). specialize (IH2 e mm). lia.
    - clear tyl. induction IH as [|𝔅 𝔅l ol lts Hlt _ IHl]; [done|]. simpl.
      destruct ol as [lt|]; [specialize (Hlt lt eq_refl e mm)|]; simpl in *; lia.
    - induction IHs as [|𝔅 𝔅l lt lts Hlt _ IHl]; [done|]. simpl. specialize (Hlt e mm). lia.
    - specialize (IHX e mm). lia.
  Qed.

  Local Lemma concat_nil_all {A} (xss: list (list A)) : Forall (λ xs, xs = []) xss → concat xss = [].
  Proof. induction 1; by subst. Qed.

  (** A uniform slice element without blocked leaves has no exclusive bytes. *)
  Lemma lty_colok_sexcl b {𝔄} (lt: lty 𝔄) :
    lty_colok b lt = true → pat_blk_lfts (lty_pat lt) = [] → ∀ m, slty_excl m lt = [].
  Proof.
    revert b.
    induction 𝔄, lt as [𝔄 ty|𝔄 ty κ|𝔄 lt κ IH|𝔄 n lt IH|𝔄l L u lts IH|𝔄 lt κ IH|𝔄l EL tyl i lt IH|
      𝔄 lt κ IH|𝔄 ty|𝔄 lt κ IH|𝔄 ty|𝔄 lte IHe|𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2|𝔄 n ? ty lt IH|
      𝔄l UL tyl lts IH|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|
      𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX] using lty_ind'; intros b Hc Hp mx; simpl in Hc; cbn [slty_excl]; try done.
    - rewrite pat_blk_lfts_struct in Hp. apply andb_true_iff in Hc as [_ Hc].
      generalize (struct_goffsets L u 𝔄l PMThin). clear L u.
      induction IH as [|𝔅 𝔅l lt lts Hlt _ IHl]; intros os; [by destruct os|].
      simpl in Hc, Hp. apply andb_true_iff in Hc as [Hc1 Hc2]. apply app_eq_nil in Hp as [Hp1 Hp2].
      destruct os as [|o os]; [done|]. simpl. rewrite (Hlt b) //. by apply IHl.
    - destruct mx as [n|]; [|done]. apply andb_true_iff in Hc as [_ Hc].
      rewrite pat_blk_lfts_struct /= in Hp. apply app_eq_nil in Hp as [Hp _].
      rewrite (IHe false) //. apply concat_nil_all, Forall_fmap, Forall_forall=> j _ //.
    - destruct n as [|n]; [done|]. apply andb_true_iff in Hc as [_ Hc].
      rewrite pat_blk_lfts_struct /= in Hp. apply app_eq_nil in Hp as [Hp _].
      rewrite (IH false) //. apply concat_nil_all, Forall_fmap, Forall_forall=> j _ //.
    - apply andb_true_iff in Hc as [[_ Hc1]%andb_true_iff Hc2].
      rewrite pat_blk_lfts_struct /= app_nil_r in Hp. apply app_eq_nil in Hp as [Hp1 Hp2].
      destruct mx; by rewrite (IH1 true) // (IH2 true).
    - apply andb_true_iff in Hc as [_ Hc]. rewrite pat_blk_lfts_struct /= app_nil_r in Hp.
      by apply (IH true).
    - rewrite /union_excl. cbn [lty_pat] in Hp. change (pat_blk_lfts (PatSum ?p)) with (pat_blk_lfts p) in Hp.
      rewrite pat_blk_lfts_struct in Hp.
      have Hall : Forall (λ ks, ks = [])
        (hcmap (λ _ ol, match ol with Some lt => lty_excl lt | None => [] end) lts).
      { clear tyl. induction IH as [|𝔅 𝔅l ol lts Hlt _ IHl]; [constructor|].
        simpl in Hc, Hp. apply andb_true_iff in Hc as [Hc1 Hc2]. apply app_eq_nil in Hp as [Hp1 Hp2].
        constructor; [|by apply IHl]. destruct ol as [lt|]; [|done]. by apply (Hlt lt eq_refl false). }
      apply concat_nil_all, Forall_forall=> ? /elem_of_lookup_imap [j [ks [-> Hks]]].
      by rewrite (Forall_lookup_1 _ _ _ _ Hall Hks).
    - apply andb_true_iff in Hc as [_ Hc]. rewrite pat_blk_lfts_struct /= app_nil_r in Hp.
      by apply (IHa true).
    - cbn [lty_pat] in Hp. change (pat_blk_lfts (PatSum ?p)) with (pat_blk_lfts p) in Hp.
      rewrite pat_blk_lfts_struct in Hp. apply andb_true_iff in Hc as [Hc _].
      have Hall : Forall (λ ks, ks = []) (hcmap (λ _ lt, slty_excl None lt) ltss).
      { clear ELs. induction IHs as [|𝔅 𝔅l lt lts Hlt _ IHl]; [constructor|].
        simpl in Hc, Hp. apply andb_true_iff in Hc as [Hc1 Hc2]. apply app_eq_nil in Hp as [Hp1 Hp2].
        constructor; [by apply (Hlt false)|by apply IHl]. }
      apply concat_nil_all, Forall_forall=> ? /elem_of_lookup_imap [j [ks [-> Hks]]].
      by rewrite (Forall_lookup_1 _ _ _ _ Hall Hks).
  Qed.

  Lemma lty_colok_excl b {𝔄} (lt: lty 𝔄) :
    lty_colok b lt = true → pat_blk_lfts (lty_pat lt) = [] → lty_excl lt = [].
  Proof. intros Hc Hp. by apply (lty_colok_sexcl b). Qed.

  Lemma lty_xexcl_slice_elem {𝔄} (lt: lty 𝔄) :
    lty_colok false lt = true → pat_blk_lfts (lty_pat lt) = [] → lty_xexcl (SliceLty lt) = λ _, [].
  Proof.
    intros Hc Hp. apply lty_xexcl_nil=> m. apply (lty_colok_sexcl true); [by rewrite /= Hc|].
    cbn [lty_pat]. by rewrite pat_blk_lfts_struct /= Hp.
  Qed.

  Lemma lty_xexcl_slice_eq {𝔄} (lt lt': lty 𝔄) :
    lty_xexcl lt' = lty_xexcl lt → lty_xexcl (SliceLty lt') = lty_xexcl (SliceLty lt).
  Proof.
    intros H. have H' : lty_excl lt' = lty_excl lt := f_equal (λ f, f None) H.
    apply lty_xexcl_ext=> [[n|]]; cbn [slty_excl]; [by rewrite H'|done].
  Qed.

  Lemma lty_wfg_slice_to_array_elem s {𝔄} (lt: lty 𝔄) k :
    lty_wfg s (SliceLty lt) → lty_wfg s (ArrayLty k lt).
  Proof. destruct s as [r v pt rs kd op mt]; destruct v, pt, rs, kd, op; simpl; naive_solver. Qed.
  Lemma lty_wfg_array_to_slice_elem s {𝔄} (lt: lty 𝔄) k :
    lty_colok false lt = true → lty_wfg s (ArrayLty k lt) → lty_wfg s (SliceLty lt).
  Proof. destruct s as [r v pt rs kd op mt]; destruct v, pt, rs, kd, op; simpl; naive_solver. Qed.
  Lemma pat_blk_array_elem {𝔄} (lt: lty 𝔄) k :
    pat_blk_lfts (lty_pat lt) = [] → pat_blk_lfts (lty_pat (ArrayLty k lt)) = [].
  Proof. intros Hp. cbn [lty_pat]. rewrite pat_blk_lfts_struct fmap_replicate Hp. by induction k. Qed.
  Lemma pat_blk_slice_elem {𝔄} (lt: lty 𝔄) :
    pat_blk_lfts (lty_pat lt) = [] → pat_blk_lfts (lty_pat (SliceLty lt)) = [].
  Proof. intros Hp. cbn [lty_pat]. by rewrite pat_blk_lfts_struct /= Hp. Qed.
  (** The refinement of a place without blocked leaves does not depend on its path. *)
  Lemma lty_rfn_path_irrel {𝔄} (lt: lty 𝔄) x ζm q q' :
    pat_blk_lfts (lty_pat lt) = [] → lty_rfn lt x ζm q = lty_rfn lt x ζm q'.
  Proof.
    revert x q q'.
    induction 𝔄, lt as [𝔄 ty|𝔄 ty κ|𝔄 lt κ IH|𝔄 n lt IH|𝔄l L u lts IH|𝔄 lt κ IH|𝔄l EL tyl i lt IH|
      𝔄 lt κ IH|𝔄 ty|𝔄 lt κ IH|𝔄 ty|𝔄 lte IHe|𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2|𝔄 n ? ty lt IH|
      𝔄l UL tyl lts IH|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|
      𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX] using lty_ind'; intros x q q' Hp; cbn [lty_pat] in Hp; simpl; try done.
    - by rewrite (IH _ _ (false :: q')).
    - by rewrite (IH _ _ (false :: q')).
    - rewrite pat_blk_lfts_struct in Hp. f_equal. change (plist (~~) 𝔄l) in x. clear L. generalize 0%nat.
      induction IH as [|𝔅 𝔅l lt lts Hlt _ IH'] in x, Hp |- *; intros j; [done|].
      simpl in Hp. apply app_eq_nil in Hp as [Hp1 Hp2]. simpl.
      rewrite (Hlt _ _ (fcode j ++ q')) //. f_equal. by apply IH'.
    - destruct (psum_proj i x); [|done]. by rewrite (IH _ _ (false :: q')).
    - by rewrite (IH _ _ (false :: q')).
    - rewrite pat_blk_lfts_struct /= app_nil_r in Hp. f_equal. apply imap_ext=> j y _. by apply IHe.
    - destruct n as [|n]; [done|]. rewrite pat_blk_lfts_struct /= in Hp. apply app_eq_nil in Hp as [Hp _].
      do 2 f_equal. apply imap_ext=> j y _. by apply IH.
    - rewrite pat_blk_lfts_struct /= app_nil_r in Hp. apply app_eq_nil in Hp as [Hp1 Hp2].
      by rewrite (IH1 _ _ (fcode 0 ++ q')) // (IH2 _ _ (fcode 1 ++ q')).
    - rewrite pat_blk_lfts_struct /= app_nil_r in Hp. by rewrite (IH _ _ (fcode 0 ++ q')).
    - change (pat_blk_lfts (PatSum ?p)) with (pat_blk_lfts p) in Hp. rewrite pat_blk_lfts_struct in Hp.
      case_decide; [|done]. do 2 f_equal. destruct x as [c xs]. simpl. clear tyl H. generalize 0%nat.
      induction IH as [|𝔅 𝔅l ol lts Hlt _ IH'] in xs, Hp |- *; intros j; [done|].
      simpl in Hp. apply app_eq_nil in Hp as [Hp1 Hp2]. simpl. f_equal; [|by apply IH'].
      destruct ol as [lt|]; [|done]. destruct (phd xs); [|done]. by rewrite (Hlt lt eq_refl _ _ (fcode j ++ q')).
    - rewrite pat_blk_lfts_struct /= app_nil_r in Hp. by rewrite (IHa _ _ (fcode 0 ++ q')).
    - change (pat_blk_lfts (PatSum ?p)) with (pat_blk_lfts p) in Hp. rewrite pat_blk_lfts_struct in Hp.
      have Hall : HForall (λ _ lt, ∀ x q q', lty_rfn lt x ζm q = lty_rfn lt x ζm q') ltss.
      { clear x. induction IHs as [|𝔅 𝔅l lt lts Hlt _ IH'] in Hp |- *; [constructor|].
        simpl in Hp. apply app_eq_nil in Hp as [Hp1 Hp2].
        constructor; [intros; by apply Hlt|by apply IH']. }
      destruct (to_xsum x) as [j y]. rewrite !hmap_hlookup. f_equal. by apply (HForall_hlookup _ _ j Hall).
    - rewrite pat_blk_lfts_struct /= app_nil_r in Hp. apply app_eq_nil in Hp as [Hp1 Hp2].
      f_equal. apply imap_ext=> j y _. case_decide; [by apply IHX|by apply IHS].
  Qed.

  Lemma imap_rfn_irrel {𝔄} (lt: lty 𝔄) (xs: list (~~𝔄)) ζm q :
    pat_blk_lfts (lty_pat lt) = [] →
    imap (λ j x, lty_rfn lt x ζm (fcode j ++ q)) xs = (λ x, lty_rfn lt x ζm []) <$> xs.
  Proof. intros Hp. rewrite -imap_const. apply imap_ext=> j x _. by apply lty_rfn_path_irrel. Qed.
  Lemma lty_rfn_slice_irrel {𝔄} (lt: lty 𝔄) xs ζm q :
    pat_blk_lfts (lty_pat lt) = [] →
    lty_rfn (SliceLty lt) xs ζm q = inr ((λ x, lty_rfn lt x ζm []) <$> xs).
  Proof. intros Hp. by rewrite /= imap_rfn_irrel. Qed.

  Lemma lty_rfn_concat_slice_elem {𝔄} (lt: lty 𝔄) px ys ζm q :
    pat_blk_lfts (lty_pat lt) = [] →
    lty_rfn (ConcatLty (SliceLty lt) (SliceLty lt) px) ys ζm q = lty_rfn (SliceLty lt) ys ζm q.
  Proof. intros Hp. rewrite /= !imap_rfn_irrel // -fmap_app take_drop //. Qed.

  (** A slice place of elements without blocked leaves: the elements, at a refinement that does
      not depend on their paths. *)
  Lemma ltype_obown_slice_elem {iv: bool} {o bk 𝔄} (lt: lty 𝔄) m xs ζm q tπ d g tid l :
    pat_blk_lfts (lty_pat lt) = [] →
    ltype_obownb bk o false false iv (SliceLty lt) m (lty_pat (SliceLty lt))
      (lty_rfn (SliceLty lt) xs ζm q) tπ d g tid l ⊣⊢
    ∃ tπs, ⌜∀ π, tπ π = elems_tree tπs π⌝ ∗
      [∗ list] j ↦ x; tπ' ∈ xs; tπs, ltype_obownb bk true false false iv lt m (lty_pat lt)
        (lty_rfn lt x ζm []) tπ' d g tid (l +ₗ (j * syn_bsize 𝔄)%nat).
  Proof.
    intros Hp. rewrite lty_rfn_slice_irrel //. cbn [ltype_obownb lty_pat].
    rewrite /slice_bnode /elems_bnode /pat_nth /=. by setoid_rewrite big_sepL2_fmap_l.
  Qed.

  Lemma slice_split_elem_bconv {iv: bool} {bk 𝔄} (lt: lty 𝔄) px m E ζm ys q tπ d g tid l :
    pat_blk_lfts (lty_pat lt) = [] → px_ok px ∧ px_len px (length ys) ≤ length ys →
    ltype_obownb bk false false false iv (SliceLty lt) m (lty_pat (SliceLty lt))
      (lty_rfn (SliceLty lt) ys ζm q) tπ d g tid l ={E}=∗
    ⌜True⌝ ∗ ltype_obownb bk false false false iv (ConcatLty (SliceLty lt) (SliceLty lt) px) m
      (lty_pat (ConcatLty (SliceLty lt) (SliceLty lt) px))
      (lty_rfn (ConcatLty (SliceLty lt) (SliceLty lt) px) ys ζm q) tπ d g tid l.
  Proof.
    intros Hp [? Hk]. rewrite ltype_obown_concat_sshape // !ltype_obown_slice_elem //.
    iIntros "(%tπs & %Ht & B)". iDestruct (big_sepL2_length with "B") as %Hl.
    rewrite (big_sepL2_take_drop_stride (λ x tπ' l', ltype_obownb bk true false false iv lt m
      (lty_pat lt) (lty_rfn lt x ζm []) tπ' d g tid l') ys tπs (px_len px (length ys))) //.
    iDestruct "B" as "[A B]". iModIntro. iSplit; [done|]. iSplit; [done|].
    iExists (elems_tree (take (px_len px (length ys)) tπs)), (elems_tree (drop (px_len px (length ys)) tπs)).
    iSplit; [iPureIntro; intros π; by rewrite Ht /elems_tree -bt_concat_app -fmap_app take_drop|].
    iSplitL "A"; iApply ltype_obown_slice_elem; [done| |done|]; iExists _; by iFrame.
  Qed.

  Lemma slice_join_elem_bconv {iv: bool} {bk 𝔄} (lt: lty 𝔄) px m E ζm ys q tπ d g tid l :
    pat_blk_lfts (lty_pat lt) = [] →
    ltype_obownb bk false false false iv (ConcatLty (SliceLty lt) (SliceLty lt) px) m
      (lty_pat (ConcatLty (SliceLty lt) (SliceLty lt) px))
      (lty_rfn (ConcatLty (SliceLty lt) (SliceLty lt) px) ys ζm q) tπ d g tid l ={E}=∗
    ⌜px_ok px⌝ ∗ ltype_obownb bk false false false iv (SliceLty lt) m (lty_pat (SliceLty lt))
      (lty_rfn (SliceLty lt) ys ζm q) tπ d g tid l.
  Proof.
    intros Hp. rewrite ltype_obown_concat_sshape // ltype_obown_slice_elem //.
    iIntros "([% %Hk] & %tπ1 & %tπ2 & %Ht & A & B) !>".
    iDestruct (ltype_obown_slice_elem with "A") as (tπs1 Ht1) "A"; [done|].
    iDestruct (ltype_obown_slice_elem with "B") as (tπs2 Ht2) "B"; [done|].
    iSplit; [done|].
    iDestruct (big_sepL2_length with "A") as %Hl1. iDestruct (big_sepL2_length with "B") as %Hl2.
    have Hk' : px_len px (length ys) ≤ length ys := Hk.
    rewrite length_take_le // in Hl1. rewrite length_drop in Hl2.
    have {}Hl2 : length ys - px_len px (length ys) = length tπs2 := Hl2.
    iExists (tπs1 ++ tπs2). iSplit.
    { iPureIntro. intros π. by rewrite Ht Ht1 Ht2 /elems_tree fmap_app bt_concat_app. }
    rewrite (big_sepL2_take_drop_stride (λ x tπ' l', ltype_obownb bk true false false iv lt m
      (lty_pat lt) (lty_rfn lt x ζm []) tπ' d g tid l') ys (tπs1 ++ tπs2) (px_len px (length ys)));
      [|exact Hk'|rewrite length_app -Hl1 -Hl2; by apply Nat.le_add_sub].
    rewrite take_app_length' // drop_app_length' //. iFrame.
  Qed.

  Lemma pat_blk_concat_slice_elem {𝔄} (lt: lty 𝔄) px :
    pat_blk_lfts (lty_pat lt) = [] →
    pat_blk_lfts (lty_pat (ConcatLty (SliceLty lt) (SliceLty lt) px)) = [].
  Proof. intros Hp. cbn [lty_pat]. rewrite pat_blk_lfts_struct /= Hp. done. Qed.

  Lemma lty_vin_slice_concat_elem {𝔄} (lt: lty 𝔄) px ys :
    px_ok px → px_len px (length ys) ≤ length ys → lty_vin (SliceLty lt) ys →
    lty_vin (ConcatLty (SliceLty lt) (SliceLty lt) px) ys.
  Proof. intros ?? H. split_and!; [done|done|done|by apply Forall_take|by apply Forall_drop]. Qed.

  Lemma lty_vin_concat_slice_elem {𝔄} (lt: lty 𝔄) px ys :
    lty_vin (ConcatLty (SliceLty lt) (SliceLty lt) px) ys → lty_vin (SliceLty lt) ys.
  Proof.
    intros (_ & _ & _ & H1 & H2). rewrite -(take_drop (px_len px (length ys)) ys).
    by apply Forall_app.
  Qed.

  Lemma lty_wfg_slice_split_elem s {𝔄} (lt: lty 𝔄) px :
    px_end px = false → px_closed px →
    lty_wfg s (SliceLty lt) → lty_wfg s (ConcatLty (SliceLty lt) (SliceLty lt) px).
  Proof.
    intros He Hc. destruct s as [r v pt rs k op mt]; destruct v, pt, rs, k; simpl; rewrite He;
      naive_solver.
  Qed.
  Lemma lty_wfg_slice_split_end_elem s {𝔄} (lt: lty 𝔄) k :
    wp_meta s = true →
    lty_wfg s (SliceLty lt) → lty_wfg s (ConcatLty (SliceLty lt) (SliceLty lt) (EndLength k)).
  Proof.
    intros Hm. destruct s as [r v pt rs k' op mt]; destruct v, pt, rs, k'; simpl in *; subst;
      naive_solver.
  Qed.
  Lemma lty_wfg_slice_join_elem s {𝔄} (lt: lty 𝔄) px :
    lty_wfg s (ConcatLty (SliceLty lt) (SliceLty lt) px) → lty_wfg s (SliceLty lt).
  Proof. destruct s as [r v pt rs k]; destruct v, pt, rs, k; simpl; naive_solver. Qed.
  (** The refinements of the array place and the slice place of the same elements agree at the
      length of the array. *)
  Lemma lty_rfn_array_slice_elem {𝔄} (lt: lty 𝔄) k ys ζm q :
    length ys = k → lty_rfn (ArrayLty k lt) ys ζm q = lty_rfn (SliceLty lt) ys ζm q.
  Proof. intros <-. by rewrite /= take_ge // drop_ge // app_nil_r. Qed.
  (** The exclusive bytes of the array place of such elements. *)
  Lemma lty_excl_array_elem {𝔄} (lt: lty 𝔄) k :
    lty_colok false lt = true → pat_blk_lfts (lty_pat lt) = [] → lty_excl (ArrayLty k lt) = [].
  Proof.
    intros Hc Hp. cbn [slty_excl]. rewrite (lty_colok_excl false lt) //. by induction (seq 0 k).
  Qed.

  Lemma lty_xexcl_array_elem {𝔄} (lt: lty 𝔄) k :
    lty_colok false lt = true → pat_blk_lfts (lty_pat lt) = [] → lty_xexcl (ArrayLty k lt) = λ _, [].
  Proof. intros Hc Hp. apply functional_extensionality=> m. exact (lty_excl_array_elem lt k Hc Hp). Qed.
  (** The receipts of the array place and the slice place of elements without receipts. *)
  Lemma lty_num_receipts_array_slice_elem {𝔄} (lt: lty 𝔄) k :
    (∀ e mm, lty_ncol lt e mm = 0) → lty_num_receipts (ArrayLty k lt) = lty_num_receipts (SliceLty lt).
  Proof.
    intros Hn. fun_ext=> e. fun_ext=> mm. cbn [lty_num_receipts].
    have := lty_num_receipts_le_ncol lt e mm. rewrite Hn. lia.
  Qed.

  Lemma lty_wfg_ofty_asslice s {𝔄} `{!Sized 𝔄} n `{!ArrayLen n} (ty: type 𝔄) (T: type (arrayₛ n 𝔄)) :
    lty_wfg s (OfTy T) → lty_wfg s (AsSliceLty n ty (SliceLty (OfTy ty))).
  Proof.
    intros (Hp & Hr & Hu & _). split_and!; [by destruct (wp_part s)| |by try unfold lty_wknode in *; destruct (wp_uk s)|done|].
    - destruct (wp_res s); [|done]. left. exact I.
    - destruct s as [r v pt rs kd op mt]; destruct v, kd, op; simpl; naive_solver.
  Qed.
  Lemma lty_wfg_asslice_ofty s {𝔄} n `{!ArrayLen n} (ty: type 𝔄) (T: type (arrayₛ n 𝔄)) :
    lty_wfg s (AsSliceLty n ty (SliceLty (OfTy ty))) → lty_wfg s (OfTy T).
  Proof.
    intros H. apply (lty_wfg_fold_ofty s (AsSliceLty n ty (SliceLty (OfTy ty)))); [cbn; tauto|done|exact H].
  Qed.

  Lemma int_ty_val_inv it (z: Z) w : (int_ty it).(ty_val) z = Some w → w = VInt z ∧ int_in_range it z.
  Proof. rewrite -ty_val_eq /=. case_decide; naive_solver. Qed.

  Lemma lty_num_receipts_asslice_concats {𝔄} n `{!ArrayLen n} (ty: type 𝔄)
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (lt lt': lty (sliceₛ 𝔄)) :
    (∀ e mm, lty_num_receipts lt' e mm = lty_num_receipts lt e mm) →
    lty_num_receipts (AsSliceLty n ty (pctx_plug Ks lt')) = lty_num_receipts (AsSliceLty n ty (pctx_plug Ks lt)).
  Proof. intros H. fun_ext=> e. fun_ext=> mm. by rewrite /= !lty_num_receipts_plug H. Qed.

End rules.

(** ** The rules below a shared reference

Below a shared reference ([p ◁ₗ ShrLty (K[lt]) κ], the root form), nothing is owned: the
place types of the referent are a view, which only records the variants and the facts of the
slice places ([lty_vin]: the split points are in bounds and, for a path, have the value of
a [usize]; the fold equations). So the rules are pure changes of the view, at any hole of
[K] ([tctx_vplace_shr_change_gen]); the split at a path consumes [pi ◁ᵥ int_ty usize]
(whose ownership is the fact [px_ok]), and the join gives it back. *)
Section shr_rules.
  Context `{!typeG Σ}.

  (** Changing the view of the hole of [K], consuming [T] (which gives [Q]) and producing
      [T'] (from the pure fact [R] learnt from the view); the change is well-formed under [Q]
      (e.g. a split at a path, closed by [px_ok]); the view gives the variants of the value
      ([pctx_vin]). *)
  Lemma tctx_vplace_shr_change_vin {ℭ 𝔅 𝔇l 𝔇l'} E L p κ (K: pctx ℭ 𝔅) (lt lt': lty ℭ)
      (T: tctx 𝔇l) (T': tctx 𝔇l') (f: plist (~~) 𝔇l') (Q: plist (~~) 𝔇l → Prop)
      (P: ~~ℭ → plist (~~) 𝔇l → Prop) (R: Prop) :
    lty_fold lt' = lty_fold lt → (∀ e mm, lty_num_receipts lt' e mm ≤ lty_num_receipts lt e mm) →
    (∀ xl, Q xl → lty_wf_to (pctx_pos (PShr κ K)) lt lt') →
    (∀ tid xl, tctx_interp tid T xl -∗ ⌜Q xl⌝) →
    (∀ xl y, Q xl → P y xl → lty_vin lt y → R ∧ lty_vin lt' y) →
    (R → ∀ tid D, ⧖D -∗ tctx_interp tid T' f) →
    tctx_incl E L (p ◁ₗ ShrLty (pctx_plug K lt) κ +:: T)
      (p ◁ₗ ShrLty (pctx_plug K lt') κ +:: T')
      (λ post '(x -:: xl), λ mask π, P (pctx_get K x.1.2) xl ∧
        (Q xl → pctx_vin K x.1.2 → post (x -:: f) mask π)).
  Proof.
    intros Hf Hn Ht HQ Hv HT'.
    have Hf': lty_fold (pctx_plug K lt') = lty_fold (pctx_plug K lt) by apply lty_fold_plug_eq'.
    have Hn' := lty_num_receipts_plug_le K lt lt' Hn.
    split. { intros post post' Hpost [x xl] mask π. simpl. by rewrite Hpost. }
    iIntros (G tid [[x ζm] xl] mask post ?) "_ _ PROPH _ _ _ $ [T TT] #Obs".
    iDestruct (HQ with "TT") as %Hq. have {}Ht := Ht xl Hq.
    iMod (proph_obs_sat with "PROPH Obs") as %[π0 [HP _]]; [solve_ndisj|]. simpl in HP.
    iDestruct "T" as (v Hp Hwf D) "(#⧖ & ⧗ & %d & %g & %Hle & Leaf & %Hvin)".
    simpl in Hvin. apply lty_vin_plug in Hvin as (Hvk & Hvh & Hfe).
    destruct (Hv xl _ Hq HP Hvh) as [HR Hvh'].
    iModIntro. iExists ((x, ζm) -:: f). iSplitR "Obs"; last first.
    { iApply (proph_obs_impl with "Obs"). naive_solver. }
    iSplitR "⧖"; last first. { by iApply HT'. }
    iExists v. iSplit; [done|]. iSplit; [iPureIntro; by apply (lty_wfg_shr_change _ κ K lt lt')|].
    iExists D. iFrame "⧖". rewrite /lty_vnrc /=.
    iSplitL "⧗"; [iApply (cumulative_time_receipt_mono with "⧗"); apply Hn'|].
    iExists d, g. iSplit; [done|]. rewrite Hf'. iFrame "Leaf". iPureIntro.
    simpl. apply lty_vin_plug. split_and!; [done|done|]. by apply (pctx_feq_fold K lt' lt).
  Qed.

  (** The same without the variants. *)
  Lemma tctx_vplace_shr_change_q {ℭ 𝔅 𝔇l 𝔇l'} E L p κ (K: pctx ℭ 𝔅) (lt lt': lty ℭ)
      (T: tctx 𝔇l) (T': tctx 𝔇l') (f: plist (~~) 𝔇l') (Q: plist (~~) 𝔇l → Prop)
      (P: ~~ℭ → plist (~~) 𝔇l → Prop) (R: Prop) :
    lty_fold lt' = lty_fold lt → (∀ e mm, lty_num_receipts lt' e mm ≤ lty_num_receipts lt e mm) →
    (∀ xl, Q xl → lty_wf_to (pctx_pos (PShr κ K)) lt lt') →
    (∀ tid xl, tctx_interp tid T xl -∗ ⌜Q xl⌝) →
    (∀ xl y, Q xl → P y xl → lty_vin lt y → R ∧ lty_vin lt' y) →
    (R → ∀ tid D, ⧖D -∗ tctx_interp tid T' f) →
    tctx_incl E L (p ◁ₗ ShrLty (pctx_plug K lt) κ +:: T)
      (p ◁ₗ ShrLty (pctx_plug K lt') κ +:: T')
      (λ post '(x -:: xl), λ mask π, P (pctx_get K x.1.2) xl ∧ (Q xl → post (x -:: f) mask π)).
  Proof.
    intros. eapply tctx_incl_impl; [by apply (tctx_vplace_shr_change_vin E L p κ K lt lt' T T' f Q P R)|..].
    - intros post [x xl] mask π [HP Hpost]. split; [done|]. intros Hq _. by apply Hpost.
    - intros post post' Hpost [x xl] mask π. simpl. by rewrite Hpost.
  Qed.

  (** The same with a change that is well-formed in any case. *)
  Lemma tctx_vplace_shr_change_gen {ℭ 𝔅 𝔇l 𝔇l'} E L p κ (K: pctx ℭ 𝔅) (lt lt': lty ℭ)
      (T: tctx 𝔇l) (T': tctx 𝔇l') (f: plist (~~) 𝔇l') (Q: plist (~~) 𝔇l → Prop)
      (P: ~~ℭ → plist (~~) 𝔇l → Prop) (R: Prop) :
    lty_fold lt' = lty_fold lt → (∀ e mm, lty_num_receipts lt' e mm ≤ lty_num_receipts lt e mm) → lty_wf_to (pctx_pos (PShr κ K)) lt lt' →
    (∀ tid xl, tctx_interp tid T xl -∗ ⌜Q xl⌝) →
    (∀ xl y, Q xl → P y xl → lty_vin lt y → R ∧ lty_vin lt' y) →
    (R → ∀ tid D, ⧖D -∗ tctx_interp tid T' f) →
    tctx_incl E L (p ◁ₗ ShrLty (pctx_plug K lt) κ +:: T)
      (p ◁ₗ ShrLty (pctx_plug K lt') κ +:: T')
      (λ post '(x -:: xl), λ mask π, P (pctx_get K x.1.2) xl ∧ (Q xl → post (x -:: f) mask π)).
  Proof.
    intros Hf Hn Ht HQ Hv HT'.
    exact (tctx_vplace_shr_change_q E L p κ K lt lt' T T' f Q P R Hf Hn (λ _ _, Ht) HQ Hv HT').
  Qed.

  (** *** Rule 1: an array is the slice place of its elements *)

  (** *** Rule 2: splitting a slice at the value of a path *)

  Lemma tctx_vplace_shr_split_path {𝔄 𝔅} E L p κ (K: pctx (sliceₛ 𝔄) 𝔅) (ty: type 𝔄) pi :
    tctx_incl E L +[p ◁ₗ ShrLty (pctx_plug K (SliceLty (OfTy ty))) κ; pi ◁ᵥ int_ty usize]
      +[p ◁ₗ ShrLty (pctx_plug K (ConcatLty (SliceLty (OfTy ty)) (SliceLty (OfTy ty)) (VariableLength pi))) κ]
      (λ post '-[a; i], λ mask π, Z.to_nat i ≤ length (pctx_get K a.1.2) ∧
        (px_len (VariableLength pi) 0 = Z.to_nat i → post -[a] mask π)).
  Proof.
    eapply tctx_incl_impl.
    { apply (tctx_vplace_shr_change_q E L p κ K _ _ +[pi ◁ᵥ int_ty usize] +[] -[]
        (λ xl, px_ok (VariableLength pi) ∧ px_len (VariableLength pi) 0 = Z.to_nat (phd xl))
        (λ y xl, Z.to_nat (phd xl) ≤ length y) True).
      - done.
      - apply lty_num_receipts_le_of_eq; fun_ext=> e. by fun_ext=> mm.
      - intros xl [Hok _]. apply lty_wf_to_all=> s.
        apply lty_wfg_slice_split; [done|exact (px_ok_closed _ Hok)].
      - iIntros (tid [i []]) "[Ti _]". iDestruct (tctx_val_elim with "Ti") as (v Hp w d [-> Hw]) "_".
        apply int_ty_val_inv in Hw as [-> Hr]. iPureIntro. split; [by exists i|].
        by rewrite /px_len Hp.
      - intros xl y [Hok Hl] Hy _. split; [done|]. cbn [lty_vin]. split_and!; [done|by rewrite (px_len_var _ _ 0) Hl|done..].
      - by iIntros. }
    - intros post [a [i []]] mask π [Hi Hpost]. split; [done|]. intros [_ Hl]. by apply Hpost.
    - intros post post' Hpost [a [i []]] mask π. simpl. by rewrite Hpost.
  Qed.

  (** *** Rule 3: splitting a slice at a constant *)

  Lemma tctx_vplace_shr_split_const {𝔄 𝔅} E L p κ (K: pctx (sliceₛ 𝔄) 𝔅) (ty: type 𝔄) k :
    tctx_incl E L +[p ◁ₗ ShrLty (pctx_plug K (SliceLty (OfTy ty))) κ]
      +[p ◁ₗ ShrLty (pctx_plug K (ConcatLty (SliceLty (OfTy ty)) (SliceLty (OfTy ty)) (ConstLength k))) κ]
      (λ post '-[a], λ mask π, k ≤ length (pctx_get K a.1.2) ∧ post -[a] mask π).
  Proof.
    eapply tctx_incl_impl.
    { apply (tctx_vplace_shr_change_q E L p κ K _ _ +[] +[] -[] (λ _, True)
        (λ y _, k ≤ length y) True).
      - done.
      - apply lty_num_receipts_le_of_eq; fun_ext=> e. by fun_ext=> mm.
      - intros ? ?. apply lty_wf_to_all=> s. by apply lty_wfg_slice_split.
      - by iIntros.
      - intros xl y _ Hy _. split; [done|]. by simpl.
      - by iIntros. }
    - intros post [a []] mask π [Hk Hpost]. split; [done|]. by intros _.
    - intros post post' Hpost [a []] mask π. simpl. by rewrite Hpost.
  Qed.

  (** *** Rule 3': splitting a slice before its last [k] elements ([EndLength k]), at a chain
      of parts [K] of the root of the view (whose metadata the program has) *)

  Lemma tctx_vplace_shr_split_end {𝔄} E L p κ (K: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) k :
    pctx_concats K →
    tctx_incl E L +[p ◁ₗ ShrLty (pctx_plug K (SliceLty (OfTy ty))) κ]
      +[p ◁ₗ ShrLty (pctx_plug K (ConcatLty (SliceLty (OfTy ty)) (SliceLty (OfTy ty)) (EndLength k))) κ]
      (λ post '-[a], λ mask π, k ≤ length (pctx_get K a.1.2) ∧ post -[a] mask π).
  Proof.
    intros HK. eapply tctx_incl_impl.
    { apply (tctx_vplace_shr_change_q E L p κ K _ _ +[] +[] -[] (λ _, True)
        (λ y _, k ≤ length y) True).
      - done.
      - apply lty_num_receipts_le_of_eq; fun_ext=> e. by fun_ext=> mm.
      - intros ? ?. intros Hw. apply lty_wfg_slice_split_end; [|done].
        rewrite /pctx_pos /= pctx_concats_meta //.
      - by iIntros.
      - intros xl y _ Hy Hv. split; [done|]. cbn [lty_vin] in *. rewrite px_len_end //.
        split_and!; try done; lia.
      - by iIntros. }
    - intros post [a []] mask π [Hk Hpost]. split; [done|]. by intros _.
    - intros post post' Hpost [a []] mask π. simpl. by rewrite Hpost.
  Qed.

  (** *** Rule 4: joining a split slice *)

  Lemma tctx_vplace_shr_join_path {𝔄 𝔅} E L p κ (K: pctx (sliceₛ 𝔄) 𝔅) (ty: type 𝔄) pi :
    tctx_incl E L
      +[p ◁ₗ ShrLty (pctx_plug K (ConcatLty (SliceLty (OfTy ty)) (SliceLty (OfTy ty)) (VariableLength pi))) κ]
      +[p ◁ₗ ShrLty (pctx_plug K (SliceLty (OfTy ty))) κ; pi ◁ᵥ int_ty usize]
      (λ post '-[a], post -[a; Z.of_nat (px_len (VariableLength pi) 0)]).
  Proof.
    eapply tctx_incl_impl.
    { apply (tctx_vplace_shr_change_q E L p κ K _ _ +[] +[pi ◁ᵥ int_ty usize]
        -[Z.of_nat (px_len (VariableLength pi) 0)] (λ _, True) (λ _ _, True)
        (px_ok (VariableLength pi))).
      - done.
      - apply lty_num_receipts_le_of_eq; fun_ext=> e. by fun_ext=> mm.
      - intros ? ?. apply lty_wf_to_all=> s. apply lty_wfg_slice_join.
      - by iIntros.
      - intros xl y _ _ (Hok & _). by split.
      - intros (z & Hp & Hr) tid D. iIntros "⧖". iSplit; [|done].
        rewrite /px_len Hp Z2Nat.id; [|by destruct Hr].
        iApply (tctx_val_intro with "⧖ []"); [done|by apply int_ty_val|done]. }
    - intros post [a []] mask π Hpost. split; [done|]. by intros _.
    - intros post post' Hpost [a []] mask π. simpl. by rewrite Hpost.
  Qed.

  Lemma tctx_vplace_shr_join_const {𝔄 𝔅} E L p κ (K: pctx (sliceₛ 𝔄) 𝔅) (ty: type 𝔄) k :
    tctx_incl E L
      +[p ◁ₗ ShrLty (pctx_plug K (ConcatLty (SliceLty (OfTy ty)) (SliceLty (OfTy ty)) (ConstLength k))) κ]
      +[p ◁ₗ ShrLty (pctx_plug K (SliceLty (OfTy ty))) κ]
      (λ post '-[a], post -[a]).
  Proof.
    apply tctx_change_vplace_shr; [done| |by intros|apply lty_wf_to_all=> s; apply lty_wfg_slice_join].
    apply lty_num_receipts_le_of_eq; fun_ext=> e. by fun_ext=> mm.
  Qed.

  Lemma tctx_vplace_shr_join_end {𝔄 𝔅} E L p κ (K: pctx (sliceₛ 𝔄) 𝔅) (ty: type 𝔄) k :
    tctx_incl E L
      +[p ◁ₗ ShrLty (pctx_plug K (ConcatLty (SliceLty (OfTy ty)) (SliceLty (OfTy ty)) (EndLength k))) κ]
      +[p ◁ₗ ShrLty (pctx_plug K (SliceLty (OfTy ty))) κ]
      (λ post '-[a], post -[a]).
  Proof.
    apply tctx_change_vplace_shr; [done| |by intros|apply lty_wf_to_all=> s; apply lty_wfg_slice_join].
    apply lty_num_receipts_le_of_eq; fun_ext=> e. by fun_ext=> mm.
  Qed.

  (** *** Rule 5: a slice of folded elements is an array of its length *)

  Lemma tctx_vplace_shr_subslice_to_array {𝔄 𝔅} E L p κ (K: pctx (sliceₛ 𝔄) 𝔅) (ty: type 𝔄) k :
    tctx_incl E L +[p ◁ₗ ShrLty (pctx_plug K (SliceLty (OfTy ty))) κ]
      +[p ◁ₗ ShrLty (pctx_plug K (ArrayLty k (OfTy ty))) κ]
      (λ post '-[a], λ mask π, length (pctx_get K a.1.2) = k ∧ post -[a] mask π).
  Proof.
    eapply tctx_incl_impl.
    { apply (tctx_vplace_shr_change_q E L p κ K _ _ +[] +[] -[] (λ _, True)
        (λ y _, length y = k) True).
      - done.
      - apply lty_num_receipts_le_of_eq; fun_ext=> e. fun_ext=> mm. by rewrite /= Nat.mul_0_r.
      - intros ? ?. apply lty_wf_to_all=> s. apply lty_wfg_slice_to_array.
      - by iIntros.
      - intros xl y _ Hy _. split; [done|]. split; [done|]. by apply Forall_true.
      - by iIntros. }
    - intros post [a []] mask π [Hk Hpost]. split; [done|]. by intros _.
    - intros post post' Hpost [a []] mask π. simpl. by rewrite Hpost.
  Qed.

  Lemma tctx_vplace_shr_array_to_subslice {𝔄 𝔅} E L p κ (K: pctx (sliceₛ 𝔄) 𝔅) (ty: type 𝔄) k :
    tctx_incl E L +[p ◁ₗ ShrLty (pctx_plug K (ArrayLty k (OfTy ty))) κ]
      +[p ◁ₗ ShrLty (pctx_plug K (SliceLty (OfTy ty))) κ]
      (λ post '-[a], post -[a]).
  Proof.
    apply tctx_change_vplace_shr; [done| |by intros|apply lty_wf_to_all=> s; apply lty_wfg_array_to_slice].
    apply lty_num_receipts_le_of_eq; fun_ext=> e. fun_ext=> mm. by rewrite /= Nat.mul_0_r.
  Qed.

  (** *** Rule 6: a viewed slice of folded elements is a leaf of the slice type

      At any slice-typed hole of the view, in particular a part of a split slice (a leaf part,
      [design_docs/subslice.md] §7.3). In a view no position is a part of a slice place
      ([wp_part]) and none is below a unique borrow ([wp_uk]). *)
  Lemma pctx_gpos_view_nopart {ℭ 𝔅} (K: pctx ℭ 𝔅) s :
    wp_view s = true → wp_part s = false → wp_uk s = UNone →
    wp_view (pctx_gpos K s) = true ∧ wp_part (pctx_gpos K s) = false ∧ wp_uk (pctx_gpos K s) = UNone.
  Proof.
    induction K in s |- *; intros Hv Hp Hk; simpl; try done; apply IHK;
      rewrite /wpos_field /wpos_own /wpos_child /wpos_slice /wpos_uniq /wpos_res /wpos_open /= ?Hv ?Hk //.
  Qed.

  Lemma tctx_vplace_shr_slice_to_ofty {𝔄 𝔅} E L p κ (K: pctx (sliceₛ 𝔄) 𝔅) (ty: type 𝔄) :
    tctx_incl E L +[p ◁ₗ ShrLty (pctx_plug K (SliceLty (OfTy ty))) κ]
      +[p ◁ₗ ShrLty (pctx_plug K (OfTy (slice_ty ty))) κ]
      (λ post '-[a], post -[a]).
  Proof.
    apply tctx_change_vplace_shr; [done|by apply lty_num_receipts_le_of_eq; fun_ext=> e; fun_ext=> mm|by intros|].
    rewrite /lty_wf_to /lty_wf_at /pctx_pos /=.
    destruct (pctx_gpos_view_nopart K wpos_shr) as (_ & Hp & Hk); [done..|].
    intros (_ & _ & _ & _). split_and!; [by rewrite Hp|by destruct (wp_res _); [right|]|by rewrite /lty_wknode Hk|done].
  Qed.

  Lemma tctx_vplace_shr_ofty_to_slice {𝔄 𝔅} `{!Sized 𝔄} E L p κ (K: pctx (sliceₛ 𝔄) 𝔅) (ty: type 𝔄) :
    wp_res (pctx_pos (PShr κ K)) = false →
    tctx_incl E L +[p ◁ₗ ShrLty (pctx_plug K (OfTy (slice_ty ty))) κ]
      +[p ◁ₗ ShrLty (pctx_plug K (SliceLty (OfTy ty))) κ]
      (λ post '-[a], post -[a]).
  Proof.
    intros Hr. apply tctx_change_vplace_shr; [done|by apply lty_num_receipts_le_of_eq; fun_ext=> e; fun_ext=> mm|by intros|].
    move: Hr. rewrite /lty_wf_to /lty_wf_at /pctx_pos /=.
    destruct (pctx_gpos_view_nopart K wpos_shr) as (_ & Hp & Hk); [done..|]. intros Hr _.
    split_and!; [by rewrite Hp|by rewrite Hr|by rewrite /lty_wknode Hk|done|slice_ofty_wf..].
  Qed.
End shr_rules.
