(** * Views of the referents of resolved unique borrows, on bytes

  The unblocked leaves of a view are guards of their bytes ([cbytes]).

  The referent of a resolved unique borrow [ResUniqLty lt κ] is a _view_ at [κ]
  ([lty_view] of [typing/ltype.v]): its unblocked leaves are shared at [κ], its blocked
  leaves keep their inheritances in borrows at [κ], nested unique borrows at [κ'] are
  views at [κ ⊓ κ']. This file: laws of views (depth monotonicity, the guards of the
  prophecy tokens of the values of the unblocked leaves), and the sharing of a place in a
  borrow at [κ] into its view ([lty_share_view]), which is how a unique borrow is
  resolved ([typing/place_res_rslv.v]). See [design_docs/verus-belt-phase3-design.md], section
  "Resolve to a readable state". *)

From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export type ltype lpath pctx_acc vplace place_own shr_bor.
From lrust.typing Require Import type_context programs lft_contexts uniq_util uniq_bor own bytes_layout value_ctx unit freeable_util sum place_shr place_resolve place_puniq place_sum place_pshr place_res bytes_comb pctx_tree bown_frepr pbrel_nodes.
From lrust.util Require Import proph_bor.
From lrust.prophecy Require Import pbrel.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics factoring_props.
From Coq Require Import Eqdep_dec.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅: syn_type.

Section view_laws.
  Context `{!typeG Σ}.

  (** ** The nodes of slice places at the refinements of their place types *)

  Lemma big_sepL_imap' {A B} (f: nat → A → B) (Φ: nat → B → iProp Σ) (xs: list A) :
    ([∗ list] j ↦ e ∈ imap f xs, Φ j e) ⊣⊢ [∗ list] j ↦ x ∈ xs, Φ j (f j x).
  Proof.
    induction xs as [|x xs IH] in f, Φ |- *; [done|].
    simpl. f_equiv. apply (IH (λ n, f (S n)) (λ n, Φ (S n))).
  Qed.

  Lemma slice_node_rfn {𝔄} (lt: lty 𝔄)
      (C: lpat → prfn 𝔄 → nat → nat → thread_id → thin_ptr → iProp Σ) xs ζm q d g tid l :
    slice_node (λ _, C (pat_nth (lty_pat (SliceLty lt)) 0)) (lty_rfn (SliceLty lt) xs ζm q)
      d g tid l ⊣⊢
    [∗ list] j ↦ x ∈ xs, C (lty_pat lt) (lty_rfn lt x ζm (fcode j ++ q)) d g tid
      (l +ₗ (j * syn_bsize 𝔄)%nat).
  Proof. by rewrite /slice_node /elems_node /= big_sepL_imap'. Qed.

  Lemma array_node_rfn {𝔄} n (lt: lty 𝔄)
      (C: lpat → prfn 𝔄 → nat → nat → thread_id → thin_ptr → iProp Σ) xs ζm q d g tid l :
    array_node n (λ j, C (pat_nth (lty_pat (ArrayLty n lt)) j)) (lty_rfn (ArrayLty n lt) xs ζm q)
      d g tid l ⊣⊢
    ⌜length xs = n⌝ ∗
    [∗ list] j ↦ x ∈ xs, C (lty_pat lt) (lty_rfn lt x ζm (fcode j ++ q)) d g tid
      (l +ₗ (j * syn_bsize 𝔄)%nat).
  Proof.
    rewrite /array_node /elems_node /= length_app length_imap length_fmap -length_app take_drop.
    destruct (decide (length xs = n)) as [<-|Hn]; last first.
    { iSplit; iIntros "[% _]"; done. }
    rewrite take_ge // drop_ge // /= app_nil_r big_sepL_imap'.
    f_equiv; [done|]. apply big_sepL_proper=> j x Hj.
    rewrite /pat_nth /= lookup_replicate_2 //. by eapply lookup_lt_Some.
  Qed.

  Lemma concat_node_rfn {𝔄} (lt1 lt2: lty (sliceₛ 𝔄)) px
      (C1 C2: prfn (sliceₛ 𝔄) → nat → nat → thread_id → thin_ptr → iProp Σ) xs ζm q d g tid l :
    lty_sshape lt1 → lty_sshape lt2 →
    concat_node px (lty_rshape lt1) (lty_rshape lt2) C1 C2 (lty_rfn (ConcatLty lt1 lt2 px) xs ζm q) d g tid l ⊣⊢
    ⌜px_ok px ∧ px_len px (length xs) ≤ length xs⌝ ∗
    C1 (lty_rfn lt1 (take (px_len px (length xs)) xs) ζm (fcode 0 ++ q)) d g tid l ∗
    C2 (lty_rfn lt2 (drop (px_len px (length xs)) xs) ζm (fcode 1 ++ q)) d g tid
      (l +ₗ (px_len px (length xs) * syn_bsize 𝔄)%nat).
  Proof.
    intros H1 H2. rewrite /concat_node /= length_app !length_lty_rfn_sshape //.
    rewrite -length_app take_drop.
    destruct (decide (px_len px (length xs) ≤ length xs)) as [Hk|Hk]; last first.
    { iSplit; [iIntros "[% _]"|iIntros "[% _]"]; naive_solver. }
    rewrite take_app_length' ?drop_app_length';
      [|by rewrite length_lty_rfn_sshape // length_take_le..].
    rewrite !lty_rfn_pshape_join //; by apply lty_sshape_pshape.
  Qed.

  (** The same for the byte-indexed nodes. *)
  Lemma big_sepL2_imap_l' {A B C} (f: nat → A → B) (Φ: nat → B → C → iProp Σ) (xs: list A)
      (ys: list C) :
    ([∗ list] j ↦ e; y ∈ imap f xs; ys, Φ j e y) ⊣⊢ [∗ list] j ↦ x; y ∈ xs; ys, Φ j (f j x) y.
  Proof.
    induction xs as [|x xs IH] in f, Φ, ys |- *; [done|]. destruct ys as [|y ys]; [done|].
    simpl. f_equiv. apply (IH (λ n, f (S n)) (λ n, Φ (S n))).
  Qed.

  Lemma slice_bnode_rfn {𝔄} (lt: lty 𝔄)
      (C: lpat → prfn 𝔄 → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ)
      xs ζm q bπ d g tid l :
    slice_bnode (λ _, C (pat_nth (lty_pat (SliceLty lt)) 0)) (lty_rfn (SliceLty lt) xs ζm q)
      bπ d g tid l ⊣⊢
    ∃ bπs, ⌜∀ π, bπ π = elems_tree bπs π⌝ ∗
    [∗ list] j ↦ x; bπ' ∈ xs; bπs, C (lty_pat lt) (lty_rfn lt x ζm (fcode j ++ q)) bπ' d g tid
      (l +ₗ (j * syn_bsize 𝔄)%nat).
  Proof. rewrite /slice_bnode /elems_bnode /=. f_equiv=> bπs. f_equiv. by rewrite big_sepL2_imap_l'. Qed.

  (** The same for a focused slice place: the focused element at [lt_x]. *)
  Lemma sliceat_node_rfn {𝔄} (lt lt_x: lty 𝔄) px
      (C Cx: prfn 𝔄 → nat → nat → thread_id → thin_ptr → iProp Σ) xs ζm q d g tid l :
    sliceat_node px C Cx (lty_rfn (SliceAtLty lt px lt_x) xs ζm q) d g tid l ⊣⊢
    ⌜px_ok px ∧ px_len px 0 < length xs⌝ ∗
    [∗ list] j ↦ x ∈ xs, if decide (j = px_len px 0)
      then Cx (lty_rfn lt_x x ζm (fcode j ++ q)) d g tid (l +ₗ (j * syn_bsize 𝔄)%nat)
      else C (lty_rfn lt x ζm (fcode j ++ q)) d g tid (l +ₗ (j * syn_bsize 𝔄)%nat).
  Proof.
    rewrite /sliceat_node /elems_node /= length_imap big_sepL_imap'. apply bi.sep_proper; [done|].
    apply big_sepL_proper=> j x _. by case_decide.
  Qed.

  Lemma sliceat_bnode_rfn {𝔄} (lt lt_x: lty 𝔄) px
      (C Cx: prfn 𝔄 → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ)
      xs ζm q bπ d g tid l :
    sliceat_bnode px C Cx (lty_rfn (SliceAtLty lt px lt_x) xs ζm q) bπ d g tid l ⊣⊢
    ⌜px_ok px ∧ px_len px 0 < length xs⌝ ∗
    ∃ bπs, ⌜∀ π, bπ π = elems_tree bπs π⌝ ∗
    [∗ list] j ↦ x; bπ' ∈ xs; bπs, if decide (j = px_len px 0)
      then Cx (lty_rfn lt_x x ζm (fcode j ++ q)) bπ' d g tid (l +ₗ (j * syn_bsize 𝔄)%nat)
      else C (lty_rfn lt x ζm (fcode j ++ q)) bπ' d g tid (l +ₗ (j * syn_bsize 𝔄)%nat).
  Proof.
    rewrite /sliceat_bnode /elems_bnode /= length_imap. apply bi.sep_proper; [done|].
    f_equiv=> bπs. apply bi.sep_proper; [done|]. rewrite big_sepL2_imap_l'. apply big_sepL2_proper=> j x bπ' _ _. by case_decide.
  Qed.

  Lemma array_bnode_rfn {𝔄} n (lt: lty 𝔄)
      (C: lpat → prfn 𝔄 → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ)
      xs ζm q bπ d g tid l :
    array_bnode n (λ j, C (pat_nth (lty_pat (ArrayLty n lt)) j)) (lty_rfn (ArrayLty n lt) xs ζm q)
      bπ d g tid l ⊣⊢
    ⌜length xs = n⌝ ∗ ∃ bπs, ⌜∀ π, bπ π = elems_tree bπs π⌝ ∗
    [∗ list] j ↦ x; bπ' ∈ xs; bπs, C (lty_pat lt) (lty_rfn lt x ζm (fcode j ++ q)) bπ' d g tid
      (l +ₗ (j * syn_bsize 𝔄)%nat).
  Proof.
    rewrite /array_bnode /elems_bnode /= length_app length_imap length_fmap -length_app take_drop.
    destruct (decide (length xs = n)) as [<-|Hn]; last first.
    { iSplit; iIntros "[% _]"; done. }
    rewrite take_ge // drop_ge // /= app_nil_r.
    f_equiv; [done|]. f_equiv=> bπs. f_equiv. rewrite big_sepL2_imap_l'.
    apply big_sepL2_proper=> j x bπ' Hj _.
    rewrite /pat_nth /= lookup_replicate_2 //. by eapply lookup_lt_Some.
  Qed.

  Lemma concat_bnode_rfn {𝔄} (lt1 lt2: lty (sliceₛ 𝔄)) px
      (C1 C2: prfn (sliceₛ 𝔄) → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ)
      xs ζm q bπ d g tid l :
    lty_sshape lt1 → lty_sshape lt2 →
    concat_bnode px (lty_rshape lt1) (lty_rshape lt2) C1 C2 (lty_rfn (ConcatLty lt1 lt2 px) xs ζm q) bπ d g tid l ⊣⊢
    ⌜px_ok px ∧ px_len px (length xs) ≤ length xs⌝ ∗ ∃ bπ1 bπ2, ⌜∀ π, bπ π = bt_app (bπ1 π) (bπ2 π)⌝ ∗
    C1 (lty_rfn lt1 (take (px_len px (length xs)) xs) ζm (fcode 0 ++ q)) bπ1 d g tid l ∗
    C2 (lty_rfn lt2 (drop (px_len px (length xs)) xs) ζm (fcode 1 ++ q)) bπ2 d g tid
      (l +ₗ (px_len px (length xs) * syn_bsize 𝔄)%nat).
  Proof.
    intros H1 H2. rewrite /concat_bnode /= length_app !length_lty_rfn_sshape //.
    rewrite -length_app take_drop.
    destruct (decide (px_len px (length xs) ≤ length xs)) as [Hk|Hk]; last first.
    { iSplit; [iIntros "[% _]"|iIntros "[% _]"]; naive_solver. }
    rewrite take_app_length' ?drop_app_length';
      [|by rewrite length_lty_rfn_sshape // length_take_le..].
    rewrite !lty_rfn_pshape_join //; by apply lty_sshape_pshape.
  Qed.

  Lemma view_asslice_rfn {𝔄} κ n `{!ArrayLen n} (ty: type 𝔄) (lt: lty (sliceₛ 𝔄))
      (C: prfn (sliceₛ 𝔄) → nat → nat → thread_id → thin_ptr → iProp Σ) y ζm q d g tid l :
    lty_sshape lt →
    view_asslice κ n C (lty_rfn (AsSliceLty n ty lt) y ζm q) d g tid l ⊣⊢
    C (lty_rfn lt (array_to_list y) ζm (fcode 0 ++ q)) d g tid l ∗
    (@[κ] &&{↑NllftG; g+1}&&> struct_pad (array_lay n 𝔄) (replicate n 𝔄) l).
  Proof.
    intros Hs. rewrite /view_asslice /= parray_to_list_set;
      [|by rewrite length_lty_rfn_sshape // length_array_to_list].
    by rewrite -(lty_rfn_sshape lt).
  Qed.

  Lemma view_asarray_rfn {𝔄} k `{!ArrayLen k} (ty: type 𝔄) w (lt: lty (arrayₛ k 𝔄)) κ m segs p ys
      ζm q d g tid l :
    0 < k →
    lty_view (AsArrayLty k ty w lt) κ m segs (PatStruct [p]) (lty_rfn (AsArrayLty k ty w lt) ys ζm q)
      d g tid l ⊣⊢
    ⌜length ys = k⌝ ∗ lty_view lt κ m segs p (lty_rfn lt (parray_set k w ys) ζm (fcode 0 ++ q)) d g tid l.
  Proof.
    intros Hk. cbn [lty_view lty_rfn]. rewrite /asarray_node /pat_nth /=.
    destruct (decide (length ys = k)) as [Hl|Hl].
    - rewrite arr_rfn_len // arr_join_split; [|apply lty_rshape_array|by intros|apply lty_rfn_lshape].
      rewrite !(bi.pure_True (_ ∧ _)) // !(bi.pure_True (_ = _)) //.
    - rewrite /arr_rfn decide_False // (bi.pure_False (length ys = k)) // left_absorb.
      iSplit; [|by iIntros "[]"]. iIntros "[[_ %H] _]". exfalso. apply Hl.
      rewrite -(length_fmap (λ x, inl (PlaceIn x) : prfn 𝔄) ys) -H. apply length_arr_split.
  Qed.

  (** ** The positions inside the referents of unique borrows

      The views of the nodes of the referent of a unique borrow outside the views of shared
      references ([lty_wfg] at a position [s] with [wpos_in s]) can be produced
      ([lty_share_view]), if they have no opened node ([lty_no_opened]).
      Well-formedness gives the facts the views need: the slice place types at the parts of
      slice places ([lty_sshape]) and their fold equations, the slice places of arrays of the
      slice type of their element, the sized elements of slice places
      ([design_docs/rule-simplification.md]). *)
  Definition wpos_in (s: wpos) : Prop := wp_view s = false ∧ wp_uk s ≠ UNone ∧ wp_op s = false.

  (** The referent of a unique borrow outside a view. *)
  Definition wpos_uref : wpos := WPos false false false false URoot false true.

  Lemma wpos_in_uref : wpos_in wpos_uref.
  Proof. done. Qed.

  (** A part seen as an array inside a referent is a part of a slice place, of the fold
      equation of its array. *)
  Lemma lty_wfg_in_asarray s {𝔄} k `{!ArrayLen k} (ty: type 𝔄) w (lt: lty (arrayₛ k 𝔄)) :
    wpos_in s → lty_wfg s (AsArrayLty k ty w lt) →
    0 < k ∧ lty_fold lt = array_ty k ty ∧ syn_sized 𝔄 ∧ lty_wfg (wpos_child s (uk_in (wp_uk s))) lt.
  Proof.
    intros (_ & Hk & _) (_ & _ & Hu & Hk0 & Hz & Hw). split_and!; [exact Hk0| |exact Hz|exact Hw].
    move: Hu Hk. rewrite /lty_wknode /lty_uknode. destruct (wp_uk s); naive_solver.
  Qed.

  Lemma uk_in_ne k : k ≠ UNone → uk_in k ≠ UNone.
  Proof. by destruct k. Qed.
  Lemma uk_field_ne k u b : k ≠ UNone → uk_field k u b ≠ UNone.
  Proof. destruct k; try done; simpl; by destruct (u && b). Qed.
  Lemma uk_slice_ne k : k ≠ UNone → uk_slice k ≠ UNone.
  Proof. by destruct k. Qed.

  Lemma wpos_in_in s : wpos_in s → wpos_in (wpos_child s (uk_in (wp_uk s))).
  Proof. intros (?&?&?). split_and!; [done|by apply uk_in_ne|done]. Qed.
  Lemma wpos_in_own s : wpos_in s → wpos_in (wpos_own s).
  Proof. intros (? & Hk & ?). rewrite /wpos_in /=. split_and!; [done| |done]. by destruct (wp_uk s). Qed.
  Lemma wpos_in_field s u b : wpos_in s → wpos_in (wpos_field s u b).
  Proof. intros (?&?&?). rewrite /wpos_in /=. split_and!; [done|by apply uk_field_ne|done]. Qed.
  Lemma wpos_in_slice s : wpos_in s → wpos_in (wpos_slice s) ∧ wp_part (wpos_slice s) = true.
  Proof. intros (Hv & ? & ?). rewrite /wpos_slice /= Hv. split; [split_and!; [done|by apply uk_slice_ne|done]|done]. Qed.
  (** The referent of a unique borrow outside a view is well-formed at [wpos_uref]. *)
  Lemma wpos_uniq_wfg_uref s {𝔄} (lt: lty 𝔄) :
    wp_view s = false → lty_wfg (wpos_uniq s) lt → lty_wfg wpos_uref lt.
  Proof.
    intros Hv H. by rewrite /wpos_uniq Hv in H.
  Qed.
  Lemma wpos_in_wfg_uniq s {𝔄} (lt: lty 𝔄) :
    wpos_in s → lty_wfg (wpos_uniq s) lt → lty_wfg wpos_uref lt.
  Proof. intros [Hv _]. by apply wpos_uniq_wfg_uref. Qed.

  (** The facts of the slice places inside a referent. *)
  Lemma lty_wfg_in_concat {𝔄} s (lt1 lt2: lty (sliceₛ 𝔄)) px :
    wpos_in s → lty_wfg s (ConcatLty lt1 lt2 px) →
    lty_sshape lt1 ∧ lty_sshape lt2 ∧ lty_fold lt1 = lty_fold lt2 ∧
      lty_wfg (wpos_slice s) lt1 ∧ lty_wfg (wpos_slice s) lt2.
  Proof.
    intros Hs (_ & _ & Hu & _ & H1 & H2). destruct (wpos_in_slice s Hs) as [[Hv' _] Hp].
    split_and!; [by eapply lty_wfg_sshape|by eapply lty_wfg_sshape| |done|done].
    destruct Hs as [_ Hk]. try unfold lty_wknode in *; destruct (wp_uk s); simpl in Hu; naive_solver.
  Qed.

  Lemma lty_wfg_in_asslice {𝔄} s n `{!ArrayLen n} (ty: type 𝔄) (lt: lty (sliceₛ 𝔄)) :
    wpos_in s → lty_wfg s (AsSliceLty n ty lt) →
    lty_sshape lt ∧ lty_fold lt = slice_ty ty ∧ lty_wfg (wpos_slice s) lt.
  Proof.
    intros Hs (_ & _ & Hu & _ & H). destruct (wpos_in_slice s Hs) as [[Hv' _] Hp].
    split_and!; [by eapply lty_wfg_sshape| |done].
    destruct Hs as [_ Hk]. try unfold lty_wknode in *; destruct (wp_uk s); simpl in Hu; naive_solver.
  Qed.

  Lemma lty_wfg_in_sliceat {𝔄} s (lt lt_x: lty 𝔄) px :
    wpos_in s → lty_wfg s (SliceAtLty lt px lt_x) →
    lty_fold lt_x = lty_fold lt ∧ lty_wfg (wpos_child s (uk_in (wp_uk s))) lt ∧
      lty_wfg (wpos_child s (uk_in (wp_uk s))) lt_x.
  Proof.
    intros (_ & Hk & _) (_ & _ & Hu & _ & Hw & _ & Hwx). split_and!; [|exact Hw|exact Hwx].
    move: Hu Hk. rewrite /lty_wknode /lty_uknode. destruct (wp_uk s); simpl; naive_solver.
  Qed.

  (** A slice place type at an empty value: its refinement is the empty slice. *)
  Lemma lty_rfn_sshape_nil {𝔄} (lt: lty (sliceₛ 𝔄)) ζm q :
    lty_sshape lt → lty_rfn lt [] ζm q = inr [].
  Proof.
    intros Hs. rewrite (lty_rfn_sshape lt) //. have Hl := length_lty_rfn_sshape lt [] ζm q Hs.
    destruct (prfn_list _); [done|done].
  Qed.

  (** ** Depth monotonicity *)

  Lemma view_leaf_depth_mono {𝔄} κ m segs (ty: type 𝔄) p r d g d' g' tid l :
    d ≤ d' → g ≤ g' → view_leaf κ m segs ty p r d g tid l ⊢ view_leaf κ m segs ty p r d' g' tid l.
  Proof.
    intros ??. destruct r as [lr|]; [|done]. rewrite /view_leaf.
    destruct p; try done;
      (iIntros "(%x & Rel & #G & #Shr)"; iExists x; iFrame "Rel";
        (iSplit; [iApply (vbytes_grd_later_mono with "G"); lia|]);
        by iApply (ty_shr_depth_mono with "Shr")).
  Qed.

  Lemma lty_view_depth_mono {𝔄} (lt: lty 𝔄) κ m segs p r d g d' g' tid l :
    d ≤ d' → g ≤ g' → lty_view lt κ m segs p r d g tid l ⊢ lty_view lt κ m segs p r d' g' tid l.
  Proof.
    revert κ m segs p r d g d' g' tid l.
    induction 𝔄, lt as [𝔄 ty|𝔄 ty α|𝔄 lt κ' IH|𝔄 n lt IH|𝔄l Lay u lts IH|𝔄 ty α|
      𝔄l EL tyl i lt IH|𝔄 lt κ' IH|𝔄 ty|𝔄 lt κ' IH|𝔄 ty|𝔄 lte IHe|𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2|𝔄 n Hn ty0 lt IH|𝔄l UL tyl lts IH|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX] using lty_ind';
      intros κ m segs p r d g d' g' tid l Hd Hg; simpl;
      try (shrblk_case; [by apply view_leaf_depth_mono|]; rewrite /view_shrblk; destruct p; try done;
        iIntros "H"; by iApply (shr_sview_depth_mono with "H"));
      try by apply view_leaf_depth_mono.
    - destruct r as [?|[[l' r'] ξi]]; [done|]. rewrite /view_uniq.
      iIntros "($ & $ & #G & $ & %d1 & %g1 & %Hle & C & I)". iSplitR.
      { iApply (ptr_vgrd_later_mono with "G"). lia. }
      iExists d1, g1. iFrame "C". iSplit; [iPureIntro; lia|].
      destruct (lty_tokleafb lt); [|done].
      iDestruct "I" as (x0 idx) "[#T P]". iExists x0, idx. iFrame "P".
      iDestruct "T" as "[T|$]". iLeft. iApply (lguards_weaken_later with "T"). lia.
    - destruct r as [?|[[l' bs] r']]; [done|]. rewrite /view_own.
      iIntros "(#G & % & % & $ & % & C)".
      iSplitR; [iApply (ptr_vgrd_later_mono with "G"); lia|].
      iSplit; [iPureIntro; lia|]. iSplit; [done|]. iSplit; [done|]. iApply (IH with "C"); lia.
    - destruct r as [?|rs]; [done|]. rewrite /view_struct.
      iIntros "[F [%bs #G]]". iSplitL "F"; [|iExists bs; iApply (lguards_weaken_later with "G"); lia].
      iApply (fields_node_hmap_mono with "F"). eapply HForall_impl; [|exact IH].
      intros ?? H' p' r' tid' l'. by apply H'.
    - destruct r as [?|s]; [done|]. rewrite /view_sum.
      case_match; [|done]. iIntros "(#G1 & C)".
      iSplitR; [iApply (enum_rest_grd_later_mono with "G1"); lia|]. iApply (IH with "C"); lia.
    - iIntros "[V $]". by iApply (view_leaf_depth_mono with "V").
    - done.
    - done.
    - done.
    - apply slice_node_mono=> j e tid' l'. by apply IHe.
    - apply array_node_mono=> j e tid' l'. by apply IH.
    - apply concat_node_mono=> r' tid' l'; [by apply IH1|by apply IH2].
    - destruct r as [|rs]; [done|]. rewrite /view_asslice.
      iIntros "[C #G]". iSplitL "C"; [by iApply (IH with "C")|].
      iApply (lguards_weaken_later with "G"). lia.
    - destruct r as [?|[rc rs]]; [done|]. rewrite /view_union.
      iIntros "[%Hp (%X & %fbs & %bπ & %Hf & #G1 & #GB & Vs)]". iSplit; [done|]. iExists X, fbs, bπ.
      iSplit; [done|]. iSplitR; [iApply (lguards_weaken_later with "G1"); lia|].
      iSplitR; [iApply (lguards_weaken_later with "GB"); lia|].
      iApply (big_sepL_impl with "Vs"). iIntros "!>" (k j _) "V". rewrite hmap_hlookup.
      destruct (lts +!! j) as [lt|] eqn:Hj; cbn [uvchild]; [|done].
      case_match; [|done]. iApply (HForall_hlookup _ _ j IH lt Hj with "V"); lia.
    - done.
    - done.
    - destruct r as [|es]; [done|]. rewrite /asarray_node.
      iIntros "[$ C]". iApply (IHa with "C"); lia.
    - destruct r as [?|s]; [done|]. rewrite /view_sum_any.
      destruct (to_xsum s) as [j r']. rewrite hmap_hlookup. iIntros "(#G1 & C)".
      iSplitR; [iApply (enum_rest_grd_later_mono with "G1"); lia|].
      iApply (HForall_hlookup _ _ j IHs with "C"); lia.
    - by iIntros "[]".
    - destruct r as [|es]; [done|]. rewrite /sliceat_node. iIntros "[$ V]".
      iApply (elems_node_mono with "V"). intros j e tid' l'.
      case_decide; [by apply IHX|by apply IHS].
  Qed.

  (** ** Recorded bytes above a view

      The segments [segs] of the views of the unfolded unions above a place agree with its byte
      state ([segs_tree]), when its view is made from it. A view does not depend on the bytes
      of its segments where they are not constant ([segs_change]): the byte states of the
      blocked leaves refined by their current values are constant. *)
  Definition segs_tree (segs: byte_segments) (l: thin_ptr) (bπ: proph btree) : Prop :=
    ∀ π, segs_agree segs l (bt_bytes (bπ π)) π.

  Definition segs_change (segs segs': byte_segments) : Prop :=
    Forall2 (λ s s', s.1 = s'.1 ∧
      ∀ k b, in_ranges s.1.2 k → (∀ π, s.2 π !! k = Some b) → ∀ π, s'.2 π !! k = Some b) segs segs'.

  Lemma segs_change_refl segs : segs_change segs segs.
  Proof. induction segs; constructor; naive_solver. Qed.

  Lemma segs_change_cons s segs segs' :
    segs_change segs segs' → segs_change (s :: segs) (s :: segs').
  Proof. intros. constructor; [naive_solver|done]. Qed.

  Lemma shift_thin_ptr_inj_nat (l: thin_ptr) (k k': nat) : l +ₗ k = l +ₗ k' → k = k'.
  Proof. intros H. apply (inj (shift_thin_ptr l)) in H. lia. Qed.

  Lemma segs_tree_nil l bπ : segs_tree [] l bπ.
  Proof. intros π ls chs F Hin. by apply elem_of_nil in Hin. Qed.

  (** The segments over a place are over its parts at their offsets. *)
  Lemma segs_tree_slice segs l bπ (o: nat) (tπ: proph btree) :
    segs_tree segs l bπ → (∀ π, ∃ n, bt_bytes (tπ π) = list_slice o n (bt_bytes (bπ π))) →
    segs_tree segs (l +ₗ o) tπ.
  Proof.
    intros Hs Ht π ls chs F Hin. destruct (Hs π ls chs F Hin) as (k & -> & Hag).
    exists (k + o)%nat. split; [by rewrite shift_thin_ptr_assoc_nat|].
    intros i b Hb Hc. destruct (Ht π) as [n Hn].
    rewrite Hn /list_slice lookup_take_Some lookup_drop in Hb.
    destruct Hb as [Hb _]. rewrite -Nat.add_assoc. apply Hag; [done|]. by rewrite Nat.add_assoc.
  Qed.

  (** The segment of a union, over a part at an offset of its bytes. *)
  Lemma segs_tree_cons segs l chs (F: proph (list fbyte)) (o: nat) (tπ: proph btree) :
    segs_tree segs (l +ₗ o) tπ → (∀ π, ∃ n, bt_bytes (tπ π) = list_slice o n (F π)) →
    segs_tree ((l, chs, F) :: segs) (l +ₗ o) tπ.
  Proof.
    intros Hs Ht π ls chs' F' Hin. apply elem_of_cons in Hin as [[= -> -> ->]|Hin]; [|by apply Hs].
    exists o. split; [done|]. intros i b Hb _. destruct (Ht π) as [n Hn].
    rewrite Hn /list_slice lookup_take_Some lookup_drop in Hb. by destruct Hb as [Hb _].
  Qed.

  Lemma segs_tree_mid segs l bπ (b1 b2: list abyte) (tπ: proph btree) :
    segs_tree segs l bπ → (∀ π, bπ π = bt_mid (inr <$> b1) (tπ π) (inr <$> b2)) →
    segs_tree segs (l +ₗ length b1) tπ.
  Proof.
    intros Hs Ht. apply (segs_tree_slice _ _ _ _ _ Hs). intros π. exists (length (bt_bytes (tπ π))).
    rewrite Ht /bt_mid /= /list_slice.
    rewrite (_: length b1 = length (inr <$> b1 : list fbyte)); [|by rewrite length_fmap].
    by rewrite drop_app_length take_app_length.
  Qed.

  (** The elements of a slice place, at their offsets in its byte state. *)
  Lemma segs_tree_elem segs l bπ (tπs: list (proph btree)) j tπj (n: nat) :
    segs_tree segs l bπ → (∀ π, bπ π = elems_tree tπs π) → tπs !! j = Some tπj →
    (∀ π k tπk, tπs !! k = Some tπk → length (bt_bytes (tπk π)) = n) →
    segs_tree segs (l +ₗ (j * n)%nat) tπj.
  Proof.
    intros Hs Ht Hj Hl. apply (segs_tree_slice _ _ _ _ _ Hs). intros π.
    exists (length (bt_bytes (tπj π))).
    rewrite Ht (elems_tree_at _ _ _ _ Hj) -(elems_tree_prefix_len tπs j tπj n π) //; [|naive_solver].
    rewrite /list_slice. change (bt_bytes (bt_app ?a ?b)) with (bt_bytes a ++ bt_bytes b).
    rewrite drop_app_length. change (bt_bytes (bt_app ?a ?b)) with (bt_bytes a ++ bt_bytes b).
    by rewrite take_app_length.
  Qed.

  (** The parts of a split slice place. *)
  Lemma segs_tree_app_l segs l bπ (tπ1 tπ2: proph btree) :
    segs_tree segs l bπ → (∀ π, bπ π = bt_app (tπ1 π) (tπ2 π)) → segs_tree segs l tπ1.
  Proof.
    intros Hs Ht π ls chs F Hin. destruct (Hs π ls chs F Hin) as (k & -> & Hag).
    exists k. split; [done|]. intros i b Hb. apply Hag. rewrite Ht /bt_app /=.
    by apply lookup_app_l_Some.
  Qed.

  Lemma segs_tree_app_r segs l bπ (tπ1 tπ2: proph btree) (n: nat) :
    segs_tree segs l bπ → (∀ π, bπ π = bt_app (tπ1 π) (tπ2 π)) →
    (∀ π, length (bt_bytes (tπ1 π)) = n) → segs_tree segs (l +ₗ n) tπ2.
  Proof.
    intros Hs Ht Hl. apply (segs_tree_slice _ _ _ _ _ Hs). intros π.
    exists (length (bt_bytes (tπ2 π))). rewrite Ht /list_slice -(Hl π).
    change (bt_bytes (bt_app ?a ?b)) with (bt_bytes a ++ bt_bytes b).
    by rewrite drop_app_length take_ge.
  Qed.

  (** The byte states of elements of a sized type have its size. *)
  Lemma elems_trees_len {𝔄 A} (Φ: nat → A → proph btree → iProp Σ) (xs: list A) tπs :
    (syn_sized 𝔄 → ∀ j x tπ, xs !! j = Some x →
      Φ j x tπ ⊢ ⌜∀ π, length (bt_bytes (tπ π)) = syn_bsize 𝔄⌝) →
    ([∗ list] j ↦ x; tπ ∈ xs; tπs, Φ j x tπ) ⊢
    ⌜syn_sized 𝔄 → ∀ π j tπ, tπs !! j = Some tπ → length (bt_bytes (tπ π)) = syn_bsize 𝔄⌝.
  Proof.
    intros HΦ. destruct (decide (syn_sized 𝔄)) as [Hs|Hs]; last first.
    { iIntros "_". iPureIntro. by intros ?. }
    iIntros "H". iDestruct (big_sepL2_length with "H") as %Hlen.
    iDestruct (big_sepL2_impl _ (λ j x tπ, ⌜∀ π, length (bt_bytes (tπ π)) = syn_bsize 𝔄⌝)%I
      with "H []") as "H".
    { iIntros "!>" (j x tπ Hx _) "P". by iApply (HΦ with "P"). }
    iDestruct (big_sepL2_pure_1 with "H") as %Hp. iPureIntro. intros _ π j tπ Hj.
    destruct (lookup_lt_is_Some_2 xs j) as [x Hx]; [rewrite Hlen; by eapply lookup_lt_Some|].
    by apply (Hp j x tπ).
  Qed.

  (** A pure fact of the contents of a borrow, from a guard of its lifetime. *)
  Lemma bor_pure_get E κ G `{!Timeless G} (P: iProp Σ) (φ: Prop) :
    ↑Nllft ⊆ E → (P ⊢ ⌜φ⌝) →
    llft_ctx -∗ (G &&{↑NllftG}&&> @[κ]) -∗ G -∗ &{κ} P ={E}=∗ G ∗ &{κ} P ∗ ⌜φ⌝.
  Proof.
    iIntros (? HP) "#LFT #Gκ G Bor".
    iDestruct (llftl_bor_iff _ _ (P ∗ ⌜φ⌝)%I with "[] Bor") as "Bor".
    { iIntros "!> !>". iSplit; [|by iIntros "[$ _]"]. iIntros "P".
      iDestruct (bi.persistent_entails_r _ _ HP with "P") as "[$ %]". done. }
    iMod (llftl_sep_split with "LFT Bor") as "[$ Bφ]"; [done|].
    iMod (llftl_bor_guarded_pers with "LFT Gκ G Bφ") as "[$ >%Hφ]"; [done|].
    iModIntro. by iPureIntro.
  Qed.

  Lemma segs_pin_change {𝔄} segs segs' (lr: place_rfn 𝔄) bπ l :
    segs_change segs segs' → segs_pin segs lr bπ l → segs_pin segs' lr bπ l.
  Proof.
    intros Hc. destruct lr as [x|]; [|done]. intros [Hk Ha]. split; [done|].
    intros π ls' chs' F' Hin.
    apply elem_of_list_lookup in Hin as [j Hj].
    destruct (Forall2_lookup_r _ _ _ _ _ Hc Hj) as ([[ls chs] F] & Hj0 & Hls & HF).
    simpl in Hls, HF. injection Hls as <- <-.
    destruct (Ha π ls chs F) as (k & Hl & _); [by eapply elem_of_list_lookup_2|].
    exists k. split; [done|]. intros i b Hb Hr.
    apply (HF (k + i)%nat b Hr). intros π'.
    destruct (Ha π' ls chs F) as (k' & Hl' & Hag); [by eapply elem_of_list_lookup_2|].
    rewrite Hl in Hl'. apply shift_thin_ptr_inj_nat in Hl' as <-.
    apply Hag; [|done]. by rewrite (Hk π' π).
  Qed.

  Lemma view_leaf_segs_change {𝔄} κ m segs segs' (ty: type 𝔄) p r d g tid l :
    segs_change segs segs' →
    view_leaf κ m segs ty p r d g tid l ⊢ view_leaf κ m segs' ty p r d g tid l.
  Proof.
    intros Hc. destruct r as [lr|]; [|done]. rewrite /view_leaf.
    destruct p; try (by iIntros "$").
    iIntros "[$ (%bπ & %Hp & B)]". iExists bπ. iFrame "B". iPureIntro. by eapply segs_pin_change.
  Qed.

  (** The view of a leaf that is not blocked does not depend on the segments. *)
  Lemma view_leaf_pat_segs {𝔄} κ m segs segs' (ty: type 𝔄) p r d g tid l :
    (∀ α, p ≠ PatUniqBlocked α) →
    view_leaf κ m segs ty p r d g tid l ⊢ view_leaf κ m segs' ty p r d g tid l.
  Proof.
    intros Hp. destruct r as [lr|]; [|done]. rewrite /view_leaf.
    destruct p; try done. exfalso. by eapply Hp.
  Qed.

  Lemma lty_view_segs_change {𝔄} (lt: lty 𝔄) κ m segs segs' p r d g tid l :
    segs_change segs segs' →
    lty_view lt κ m segs p r d g tid l ⊢ lty_view lt κ m segs' p r d g tid l.
  Proof.
    revert κ m segs segs' p r d g tid l.
    induction 𝔄, lt as [𝔄 ty|𝔄 ty α|𝔄 lt κ' IH|𝔄 n lt IH|𝔄l Lay u lts IH|𝔄 ty α|
      𝔄l EL tyl i lt IH|𝔄 lt κ' IH|𝔄 ty|𝔄 lt κ' IH|𝔄 ty|𝔄 lte IHe|𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2|𝔄 n Hn ty0 lt IH|𝔄l UL tyl lts IH|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX] using lty_ind';
      intros κ m segs segs' p r d g tid l Hc; simpl;
      try (shrblk_case; [by apply view_leaf_segs_change|]; by iIntros "$");
      try by apply view_leaf_segs_change.
    - by iIntros "$".
    - by iIntros "$".
    - destruct r as [?|rs]; [done|]. rewrite /view_struct.
      iIntros "[F $]". iApply (fields_node_hmap_mono with "F"). eapply HForall_impl; [|exact IH].
      intros ?? H' p' r' tid' l'. by apply H'.
    - destruct r as [?|s]; [done|]. rewrite /view_sum.
      case_match; [|done]. iIntros "($ & C)". by iApply (IH with "C").
    - iIntros "[V $]". by iApply (view_leaf_segs_change with "V").
    - done.
    - done.
    - done.
    - apply slice_node_mono=> j e tid' l'. by apply IHe.
    - apply array_node_mono=> j e tid' l'. by apply IH.
    - apply concat_node_mono=> r' tid' l'; [by apply IH1|by apply IH2].
    - destruct r as [|rs]; [done|]. rewrite /view_asslice.
      iIntros "[C $]". by iApply (IH with "C").
    - destruct r as [?|[rc rs]]; [done|]. rewrite /view_union.
      iIntros "[%Hp (%X & %fbs & %bπ & %Hf & #G1 & #GB & Vs)]". iSplit; [done|].
      iExists X, fbs, bπ. iSplit; [done|]. iFrame "G1 GB".
      iApply (big_sepL_impl with "Vs"). iIntros "!>" (k j _) "V". rewrite hmap_hlookup.
      destruct (lts +!! j) as [lt|] eqn:Hj; cbn [uvchild]; [|done].
      case_match; [|done]. iApply (HForall_hlookup _ _ j IH lt Hj with "V").
      by apply segs_change_cons.
    - done.
    - done.
    - destruct r as [|es]; [done|]. rewrite /asarray_node.
      iIntros "[$ C]". by iApply (IHa with "C").
    - destruct r as [?|s]; [done|]. rewrite /view_sum_any.
      destruct (to_xsum s) as [j r']. rewrite !hmap_hlookup. iIntros "($ & C)".
      by iApply (HForall_hlookup _ _ j IHs with "C").
    - by iIntros "[]".
    - destruct r as [|es]; [done|]. rewrite /sliceat_node. iIntros "[$ V]".
      iApply (elems_node_mono with "V"). intros j e tid' l'.
      case_decide; [by apply IHX|by apply IHS].
  Qed.

  (** ** The guarded prophecy of a view

      The denotation of the refinement of a view is, as an observation, a function of the
      variables of a reservation for it and of variables whose tokens are guarded by anything
      that guards [κ] (from the sharing predicates of the values of its unblocked leaves,
      [ty_shr_guard_proph]). [ρ] is the condition on the reserved variables. *)

  Definition view_pgrd {A} (κ: lft) (ρ: list proph_var → Prop) (vπ: proph A) (d g: nat)
      : iProp Σ :=
    ▷^(d * (g + 2)) □ (∀ R, (R &&{↑NllftG}&&> @[κ]) -∗
      ∃ wπ ηl, ⌜∀ ζl, ρ ζl → wπ ./ ζl ++ ηl⌝ ∗ ⟨π, vπ π = wπ π⟩ ∗
        [∗ list] η ∈ ηl, R &&{↑NllftG; (d + 1) * (g + 1)}&&> 1:[η]).

  Global Instance view_pgrd_persistent {A} κ ρ (vπ: proph A) d g :
    Persistent (view_pgrd κ ρ vπ d g).
  Proof. apply _. Qed.

  Lemma view_pgrd_dep {A} κ (ρ: list proph_var → Prop) (vπ: proph A) d g :
    (∀ ζl, ρ ζl → vπ ./ ζl) → ⊢ view_pgrd κ ρ vπ d g.
  Proof.
    iIntros (Hd). iApply bi.laterN_intro. iIntros "!>" (R) "_". iExists vπ, [].
    iSplit; [iPureIntro; intros ζl Hr; rewrite app_nil_r; by apply Hd|].
    iSplit; [by iApply proph_obs_true|done].
  Qed.

  Lemma view_pgrd_mono {A} κ κ' ρ (vπ: proph A) d g d' g' :
    d ≤ d' → g ≤ g' → (@[κ'] &&{↑NllftG}&&> @[κ]) -∗
    view_pgrd κ ρ vπ d g -∗ view_pgrd κ' ρ vπ d' g'.
  Proof.
    iIntros (??) "#Incl #T". iApply (bi.laterN_le (d * (g + 2))); [nia|]. iNext.
    iDestruct "T" as "#T". iIntros "!>" (R) "#R".
    iDestruct ("T" with "[]") as (wπ ηl Hd) "[O Gs]"; [iApply (guards_transitive with "R Incl")|].
    iExists wπ, ηl. iSplit; [done|]. iFrame "O". iApply (big_sepL_impl with "Gs").
    iIntros "!>" (???) "#G". iApply (lguards_weaken_later _ _ _ ((d + 1) * (g + 1))); [nia|done].
  Qed.

  Lemma view_pgrd_map {A B} κ (ρ ρ': list proph_var → Prop) (f: A → B) (vπ: proph A)
      (vπ': proph B) d g :
    (∀ ζl, ρ' ζl → ρ ζl) → (∀ π, vπ' π = f (vπ π)) →
    view_pgrd κ ρ vπ d g -∗ view_pgrd κ ρ' vπ' d g.
  Proof.
    iIntros (Hρ Hf) "#T". iNext. iDestruct "T" as "#T". iIntros "!>" (R) "#R".
    iDestruct ("T" with "R") as (wπ ηl Hd) "[O Gs]". iExists (f ∘ wπ), ηl. iFrame "Gs".
    iSplit; [iPureIntro; intros ζl Hr; apply proph_dep_constr; by apply Hd, Hρ|].
    iApply (proph_obs_impl with "O")=> π /= <-. apply Hf.
  Qed.

  Lemma view_pgrd_pair {A B C} κ (ρ1 ρ2 ρ: list proph_var → Prop) (f: A → B → C)
      (vπ1: proph A) (vπ2: proph B) (vπ: proph C) d g :
    (∀ ζl, ρ ζl → ρ1 ζl ∧ ρ2 ζl) → (∀ π, vπ π = f (vπ1 π) (vπ2 π)) →
    view_pgrd κ ρ1 vπ1 d g -∗ view_pgrd κ ρ2 vπ2 d g -∗ view_pgrd κ ρ vπ d g.
  Proof.
    iIntros (Hρ Hf) "#T1 #T2". iNext. iDestruct "T1" as "#T1". iDestruct "T2" as "#T2".
    iIntros "!>" (R) "#R".
    iDestruct ("T1" with "R") as (wπ1 ηl1 Hd1) "[O1 Gs1]".
    iDestruct ("T2" with "R") as (wπ2 ηl2 Hd2) "[O2 Gs2]".
    iExists (λ π, f (wπ1 π) (wπ2 π)), (ηl1 ++ ηl2). iFrame "Gs1 Gs2". iSplit.
    - iPureIntro. intros ζl Hr. destruct (Hρ ζl Hr) as [Hr1 Hr2].
      apply (proph_dep_weaken _ ((ζl ++ ηl1) ++ (ζl ++ ηl2))); [set_solver|].
      apply (proph_dep_constr2 f); [by apply Hd1|by apply Hd2].
    - iCombine "O1 O2" as "O". iApply (proph_obs_impl with "O")=> π [<- <-]. apply Hf.
  Qed.

  Global Instance view_leaf_in_persistent {𝔄} κ m segs (ty: type 𝔄) x d g tid l :
    Persistent (view_leaf κ m segs ty PatLeaf (inl (PlaceIn x)) d g tid l).
  Proof. rewrite /view_leaf. apply _. Qed.

  (** The guarded prophecy of a value from its sharing predicate. *)
  Lemma shr_view_pgrd {𝔄} κ (ty: type 𝔄) x d g tid :
    llft_ctx -∗ κ ⊑ ty_lft ty -∗ ty.(ty_shr) κ x d g tid -∗
    view_pgrd κ (λ _, True%type) (vπ x) d g.
  Proof.
    iIntros "#LFT #Incl #Shr".
    rewrite /view_pgrd. iApply bi.laterN_intuitionistically_2. iModIntro.
    rewrite bi.laterN_forall. iIntros (R).
    iDestruct (ty_shr_guard_proph ty κ x 0 d g tid R with "LFT Incl Shr") as "G".
    iNext. iIntros "#Rκ". iDestruct ("G" with "Rκ") as (wπ ηl Hd) "[O Gs]".
    iExists wπ, ηl. iFrame "O Gs". iPureIntro. intros ζl _.
    eapply proph_dep_weaken; [|exact Hd]. set_solver.
  Qed.

  Lemma view_leaf_unblocked_pgrd {𝔄} κ m segs (ty: type 𝔄) x d g tid l :
    llft_ctx -∗ κ ⊑ ty_lft ty -∗ view_leaf κ m segs ty PatLeaf (inl (PlaceIn x)) d g tid l -∗
    view_pgrd κ (λ _, True%type) (vπ x) d g.
  Proof.
    iIntros "#LFT #Incl (%x' & -> & _ & #Shr)".
    iApply (shr_view_pgrd with "LFT Incl Shr").
  Qed.

  (** A shared-blocked leaf (at [α]) is shared at [κ ⊓ α]. *)
  Lemma view_leaf_shrblk_pgrd {𝔄} κ m segs (ty: type 𝔄) α x d g tid l :
    llft_ctx -∗ κ ⊑ ty_lft ty -∗
    view_leaf κ m segs ty (PatShrBlocked α PatLeaf) (inl (PlaceIn x)) d g tid l -∗
    view_leaf κ m segs ty (PatShrBlocked α PatLeaf) (inl (PlaceIn x)) d g tid l ∗
    view_pgrd (κ ⊓ α) (λ _, True%type) (vπ x) d g.
  Proof.
    iIntros "#LFT #Incl (%x' & -> & #G & #Shr)".
    iSplitR. { iExists x. by iFrame "G Shr". }
    iAssert (κ ⊓ α ⊑ ty_lft ty)%I as "#Incl'".
    { iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|done]. }
    iApply (shr_view_pgrd with "LFT Incl' Shr").
  Qed.
  (** The intersection of the lifetimes of the shared-blocked leaves of a place (below the
      nested unique borrows too); [static] if there are none. *)
  Fixpoint lty_sbl {𝔄} (lt: lty 𝔄) : lft :=
    match lt with
    | ShrBlocked _ α => α
    | UniqLty lt' _ | OwnPtrLty _ lt' | SumLty _ _ _ lt' => lty_sbl lt'
    | GStructLty _ _ lts | SumAnyLty _ lts => lft_intersect_list (hcmap (λ _ lt, lty_sbl lt) lts)
    | UnionLty _ _ lts => lft_intersect_list (hcmap (λ _ ol,
        match ol with Some lt => lty_sbl lt | None => static end) lts)
    | SliceLty lt' | ArrayLty _ lt' | AsSliceLty _ _ lt' | AsArrayLty _ _ _ lt' => lty_sbl lt'
    | ConcatLty lt1 lt2 _ | SliceAtLty lt1 _ lt2 => lty_sbl lt1 ⊓ lty_sbl lt2
    | _ => static
    end.

  (** [κ ⊓ (κ1 ⊓ κ2) ⊑ κ ⊓ κ1] and [⊑ κ ⊓ κ2]. *)
  Lemma lft_incl_inter_mono_l κ κ1 κ2 : ⊢ κ ⊓ (κ1 ⊓ κ2) ⊑ κ ⊓ κ1.
  Proof.
    iApply llftl_incl_glb; [iApply llftl_intersect_incl_l|].
    iApply llftl_incl_trans; [iApply llftl_intersect_incl_r|iApply llftl_intersect_incl_l].
  Qed.
  Lemma lft_incl_inter_mono_r κ κ1 κ2 : ⊢ κ ⊓ (κ1 ⊓ κ2) ⊑ κ ⊓ κ2.
  Proof.
    iApply llftl_incl_glb; [iApply llftl_intersect_incl_l|].
    iApply llftl_incl_trans; [iApply llftl_intersect_incl_r|iApply llftl_intersect_incl_r].
  Qed.

  (** The valid field [j] of an unfolded union: its lifetime includes that of the folded union,
      and its shared-blocked leaves are among those of the union. *)
  Lemma lty_lft_union {𝔄l} UL (tyl: typel 𝔄l) (lts: hlist (λ 𝔅, option (lty 𝔅)) 𝔄l) j lt :
    lts +!! j = Some lt → ⊢ ty_lft (lty_fold (UnionLty UL tyl lts)) ⊑ ty_lft (lty_fold lt).
  Proof.
    intros Hj. cbn [lty_fold]. rewrite union_ty_lfts.
    iPoseProof (lft_intersect_tyl_lfts_lookup_incl
      (uftys tyl (hmap (λ _ ol, match ol with Some lt => Some (lty_fold lt) | None => None end) lts)) j) as "H".
    by rewrite uftys_hlookup hmap_hlookup Hj.
  Qed.

  Lemma lty_sbl_sumany {𝔄l} EL (lts: hlist lty 𝔄l) κ j :
    ⊢ κ ⊓ lty_sbl (SumAnyLty EL lts) ⊑ κ ⊓ lty_sbl (lts +!! j).
  Proof.
    iApply llftl_incl_glb; [iApply llftl_intersect_incl_l|].
    iApply llftl_incl_trans; [iApply llftl_intersect_incl_r|]. cbn [lty_sbl].
    iApply lft_intersect_list_elem_of_incl. apply elem_of_list_lookup_2 with (fin_to_nat j).
    by rewrite hcmap_lookup.
  Qed.

  Lemma lty_sbl_union {𝔄l} UL (tyl: typel 𝔄l) (lts: hlist (λ 𝔅, option (lty 𝔅)) 𝔄l) κ j lt :
    lts +!! j = Some lt → ⊢ κ ⊓ lty_sbl (UnionLty UL tyl lts) ⊑ κ ⊓ lty_sbl lt.
  Proof.
    intros Hj. iApply llftl_incl_glb; [iApply llftl_intersect_incl_l|].
    iApply llftl_incl_trans; [iApply llftl_intersect_incl_r|]. cbn [lty_sbl].
    iApply lft_intersect_list_elem_of_incl. apply elem_of_list_lookup_2 with (fin_to_nat j).
    by rewrite hcmap_lookup Hj.
  Qed.

  (** The guarded prophecy of the entries of an unfolded union, from those of its valid
      entries. *)
  Lemma view_pgrd_uentries {𝔄l} κ (rs: plist (λ 𝔅, option (prfn 𝔅)) 𝔄l) d g :
    □ (∀ j r, ⌜rs -!! j = Some r⌝ -∗ view_pgrd κ (prfn_rsv r) (prfn_den r) d g) -∗
    view_pgrd κ (λ ζl, ∀ j r, rs -!! j = Some r → prfn_rsv r ζl)%type
      (λ π, pmap (λ _ o, match o with Some r' => Some (prfn_den r' π) | None => None end) rs) d g.
  Proof.
    induction 𝔄l as [|𝔄 𝔄l IH]; iIntros "#H".
    { iApply view_pgrd_dep. by intros ????. }
    destruct rs as [o rs]. cbn [pmap].
    iApply (view_pgrd_pair (C:=plist (λ 𝔅, option (proph_interp_of_syn_type 𝔅)) (𝔄 :: 𝔄l))
      _ (λ ζl, ∀ r, o = Some r → prfn_rsv r ζl)
      (λ ζl, ∀ j r, rs -!! j = Some r → prfn_rsv r ζl) _
      (λ (a: option (proph_interp_of_syn_type 𝔄)) b, a -:: b)
      (λ π, match o with Some r' => Some (prfn_den r' π) | None => None end)
      (λ π, pmap (λ _ o, match o with Some r' => Some (prfn_den r' π) | None => None end) rs)
      with "[] []").
    - intros ζl Hr. split; [intros r ?; by apply (Hr 0%fin)|intros j r ?; by apply (Hr (FS j))].
    - done.
    - destruct o as [r|]; [|iApply view_pgrd_dep; by intros ????].
      iPoseProof ("H" $! 0%fin r with "[//]") as "T".
      iApply (view_pgrd_map _ (prfn_rsv r) _ Some (prfn_den r) with "T"); [|done].
      intros ζl Hr. by apply Hr.
    - iApply IH. iIntros "!>" (j r Hr). by iApply ("H" $! (FS j)).
  Qed.

  (** The guarded prophecy of an unfolded union, from those of its valid entries (its chunks
      depend on the masks of the entries only). *)
  Lemma view_pgrd_union {UL 𝔄l} κ rc (rs: plist (λ 𝔅, option (prfn 𝔅)) 𝔄l) d g :
    □ (∀ j r, ⌜rs -!! j = Some r⌝ -∗ view_pgrd κ (prfn_rsv r) (prfn_den r) d g) -∗
    view_pgrd κ (prfn_rsv (𝔄:=unionₛ UL 𝔄l) (inr (rc, rs)))
      (prfn_den (𝔄:=unionₛ UL 𝔄l) (inr (rc, rs))) d g.
  Proof.
    iIntros "#H". iDestruct (view_pgrd_uentries with "H") as "T".
    iApply (view_pgrd_pair _ (λ ζl, ∀ j r, rs -!! j = Some r → prfn_rsv r ζl) _ _ pair
      (prfn_uchunks (UL:=UL) rc rs) with "[] T").
    - intros ζl Hr. have Hr' := proj1 (prfn_rsv_union_all (UL:=UL) rc rs ζl) Hr. by split.
    - done.
    - iApply view_pgrd_dep. intros ζl Hr π π' Hπ. rewrite /prfn_uchunks.
      apply popt_fold_offset_ext=> j r Hj o b. f_equal. apply (prfn_bmask_dep r _ _ (Hr j r Hj) π π' Hπ).
  Qed.

  (** The chunks of an unfolded union whose valid entries are values: no mask overlays them. *)
  Lemma prfn_uchunks_uin {UL 𝔅l} rc (xs: plist (λ 𝔅, option (~~𝔅)) 𝔅l) π :
    prfn_uchunks (UL:=UL) rc (uin_entries xs) π = rc.
  Proof.
    rewrite /prfn_uchunks. apply (popt_fold_offset_fin_ind' (λ acc, acc = rc)); [done|].
    intros j a b' Ha ->. rewrite uin_entries_lookup in Ha.
    destruct (xs -!! j); [|discriminate Ha]. injection Ha as <-. rewrite prfn_bmask_inl /=.
    apply uover_none.
  Qed.

  (** The denotation of an unfolded union whose valid entries are values. *)
  Lemma prfn_den_union_uin {UL 𝔄l} rc (xs: plist (λ 𝔅, option (~~𝔅)) 𝔄l) :
    prfn_den (𝔄:=unionₛ UL 𝔄l) (inr (rc, uin_entries xs)) = vπ (𝔄:=unionₛ UL 𝔄l) (rc, xs).
  Proof.
    fun_ext=> π. cbn [prfn_den]. rewrite prfn_uchunks_uin /=. f_equal. rewrite /uin_entries.
    clear rc. induction 𝔄l as [|𝔄 𝔄l IH]; [done|]. destruct xs as [[x|] xs]; cbn;
      [rewrite prfn_den_in|]; by rewrite IH.
  Qed.

  Local Lemma fields_view_guard_proph {𝔄l} (lts: hlist lty 𝔄l) s u κ m segs ζm q j xs offsets d g tid l :
    HForall (λ 𝔄 lt, ∀ s κ m segs x q d g tid l, wpos_in s → lty_wfg s lt →
      ⊢ llft_ctx -∗ κ ⊑ ty_lft (lty_fold lt) -∗
      lty_view lt κ m segs (lty_pat lt) (lty_rfn lt x ζm q) d g tid l -∗
      lty_view lt κ m segs (lty_pat lt) (lty_rfn lt x ζm q) d g tid l ∗
      view_pgrd (κ ⊓ lty_sbl lt) (prfn_rsv (lty_rfn lt x ζm q))
        (prfn_den (lty_rfn lt x ζm q)) d g) lts →
    wpos_in s → ltys_wfg s u lts →
    ⊢ llft_ctx -∗ κ ⊑ lft_intersect_list (tyl_lfts (hmap (λ _ lt, lty_fold lt) lts)) -∗
      fields_node offsets (hmap (λ _ lt, lty_view lt κ m segs) lts) (hcmap (λ _ lt, lty_pat lt) lts)
        (fields_rfn ζm q lts j xs) d g tid l -∗
      fields_node offsets (hmap (λ _ lt, lty_view lt κ m segs) lts) (hcmap (λ _ lt, lty_pat lt) lts)
        (fields_rfn ζm q lts j xs) d g tid l ∗
      view_pgrd (κ ⊓ lft_intersect_list (hcmap (λ _ lt, lty_sbl lt) lts))
        (λ ζl, pforall (λ _ r, prfn_rsv r ζl) (fields_rfn ζm q lts j xs))
        (λ π, pmap (G:=proph_interp_of_syn_type) (λ 𝔅 (r: prfn 𝔅), prfn_den r π)
          (fields_rfn ζm q lts j xs)) d g.
  Proof.
    intros Hall Hs Hvs. induction Hall as [|𝔅 𝔅l lt lts Hlt _ IH] in offsets, xs, j, Hvs |- *.
    - iIntros "_ _ F". iFrame "F". iApply view_pgrd_dep. intros ζl _ π π' _. done.
    - destruct Hvs as [Hv1 Hvs].
      destruct offsets as [|o offsets]; [by iIntros "_ _ []"|]. destruct xs as [x xs].
      iIntros "#LFT #Incl [V1 V2]".
      iAssert (κ ⊑ ty_lft (lty_fold lt))%I as "#Incl1".
      { iApply (llftl_incl_trans with "Incl"). rewrite /= lft_intersect_list_app.
        iApply llftl_intersect_incl_l. }
      iAssert (κ ⊑ lft_intersect_list (tyl_lfts (hmap (λ _ lt, lty_fold lt) lts)))%I
        as "#Incl2".
      { iApply (llftl_incl_trans with "Incl"). rewrite /= lft_intersect_list_app.
        iApply llftl_intersect_incl_r. }
      iDestruct (Hlt with "LFT Incl1 V1") as "[V1 #T1]"; [by apply wpos_in_field|exact Hv1|].
      iDestruct (IH with "LFT Incl2 V2") as "[V2 #T2]"; [done|].
      iFrame "V1 V2".
      iApply (view_pgrd_pair _ (prfn_rsv (lty_rfn lt x ζm (fcode j ++ q)))
        (λ ζl, pforall (λ _ r, prfn_rsv r ζl) (fields_rfn ζm q lts (S j) xs)) _ cons_pair
        (prfn_den (lty_rfn lt x ζm (fcode j ++ q)))
        (λ π, pmap (G:=proph_interp_of_syn_type) (λ 𝔅 (r: prfn 𝔅), prfn_den r π)
          (fields_rfn ζm q lts (S j) xs)) with "[] []"); [done|done| |].
      + iApply (view_pgrd_mono with "[] T1"); [lia|lia|]. iApply lft_incl_inter_mono_l.
      + iApply (view_pgrd_mono with "[] T2"); [lia|lia|]. iApply lft_incl_inter_mono_r.
  Qed.

  Lemma view_pgrd_list {A B} κ (ρ: A → list proph_var → Prop) (vπ: A → proph B)
      (xs: list A) d g :
    ([∗ list] x ∈ xs, view_pgrd κ (ρ x) (vπ x) d g) -∗
    view_pgrd κ (λ ζl, Forall (λ x, ρ x ζl) xs) (λ π, (λ x, vπ x π) <$> xs) d g.
  Proof.
    iIntros "Ts". iInduction xs as [|x xs] "IH".
    - iApply view_pgrd_dep. intros ζl _ π π' _. done.
    - iDestruct "Ts" as "[T Ts]". iDestruct ("IH" with "Ts") as "Ts".
      iApply (view_pgrd_pair _ _ _ _ cons with "T Ts"); [|done].
      intros ζl Hr. by apply Forall_cons in Hr.
  Qed.

  (** The elements of a slice place. *)
  Local Lemma elems_view_guard_proph {A 𝔅} (xs: list A) (f: nat → A → prfn 𝔅)
      (V: nat → A → iProp Σ) κ' d g :
    □ (∀ j x, ⌜xs !! j = Some x⌝ -∗ V j x -∗ V j x ∗
        view_pgrd κ' (prfn_rsv (f j x)) (prfn_den (f j x)) d g) -∗
    ([∗ list] j ↦ x ∈ xs, V j x) -∗ ([∗ list] j ↦ x ∈ xs, V j x) ∗
    view_pgrd κ' (λ ζl, Forall (λ e, prfn_rsv e ζl) (imap f xs))
      (λ π, (λ e, prfn_den e π) <$> imap f xs) d g.
  Proof.
    iIntros "#H Vs". iAssert (([∗ list] j ↦ x ∈ xs, V j x) ∗
      [∗ list] e ∈ imap f xs, view_pgrd κ' (prfn_rsv e) (prfn_den e) d g)%I with "[Vs]"
      as "[$ Ts]"; [|by iApply view_pgrd_list].
    iInduction xs as [|x xs] "IH" forall (f V); [by iFrame|].
    rewrite !big_sepL_cons. iDestruct "Vs" as "[V Vs]".
    iDestruct ("H" $! 0 x with "[//] V") as "[$ T]". iFrame "T".
    iApply ("IH" $! (λ n, f (S n)) (λ n, V (S n)) with "[] Vs").
    iIntros "!>" (j y Hj) "V". iApply ("H" $! (S j) y with "[//] V").
  Qed.

  (** The parts of a split slice. *)
  Local Lemma view_pgrd_part {𝔄} κ (r: prfn (sliceₛ 𝔄)) d g :
    view_pgrd κ (prfn_rsv r) (prfn_den r) d g -∗
    view_pgrd κ (λ ζl, Forall (λ e, prfn_rsv e ζl) (prfn_list r))
      (λ π, (λ e, prfn_den e π) <$> prfn_list r) d g.
  Proof.
    iIntros "T". destruct r as [[xs|x₀ f fb]|es]; simpl.
    - iApply (view_pgrd_map _ _ _ id with "T").
      + by intros.
      + intros π. rewrite -list_fmap_compose. apply list_fmap_ext=> ? x _ /=.
        by rewrite prfn_den_in.
    - iApply view_pgrd_dep. intros ζl _ π π' _. done.
    - iApply (view_pgrd_map _ _ _ id with "T"); done.
  Qed.

  (** The denotation of the refinement of a view is, as an observation, a function of the
      reserved variables and of variables guarded by anything that guards [κ ⊓ lty_sbl lt]. *)
  Lemma lty_view_guard_proph {𝔄} (lt: lty 𝔄) s κ m segs x ζm q d g tid l :
    wpos_in s → lty_wfg s lt →
    llft_ctx -∗ κ ⊑ ty_lft (lty_fold lt) -∗
    lty_view lt κ m segs (lty_pat lt) (lty_rfn lt x ζm q) d g tid l -∗
    lty_view lt κ m segs (lty_pat lt) (lty_rfn lt x ζm q) d g tid l ∗
    view_pgrd (κ ⊓ lty_sbl lt) (prfn_rsv (lty_rfn lt x ζm q)) (prfn_den (lty_rfn lt x ζm q))
      d g.
  Proof.
    revert s κ m segs x q d g tid l.
    induction 𝔄, lt as [𝔄 ty|𝔄 ty α|𝔄 lt κ' IH|𝔄 n lt IH|𝔄l Lay u lts IH|𝔄 ty α|
      𝔄l EL tyl i lt IH|𝔄 lt κ' IH|𝔄 ty|𝔄 lt κ' IH|𝔄 ty|𝔄 lte IHe|𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2|𝔄 n Hn ty0 lt IH|𝔄l UL tyl lts IH|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX] using lty_ind';
      intros s κ m segs x q d g tid l Hs Hv; iIntros "#LFT #Incl V".
    - simpl. iDestruct "V" as "#V".
      iDestruct (view_leaf_unblocked_pgrd κ m segs ty x d g tid l with "LFT Incl V") as "#T".
      iFrame "V". iApply (view_pgrd_mono _ _ _ _ d g d g with "[] [T]"); [lia|lia|iApply llftl_intersect_incl_l|].
      iApply (view_pgrd_map _ _ _ id with "T"); [done|]. intros π. by rewrite prfn_den_in.
    - simpl. iFrame "V". iApply view_pgrd_dep.
      intros ζl. rewrite prfn_rsv_inl prfn_den_inl. apply blk_rfn_dep.
    - simpl. rewrite /view_uniq. iDestruct "V" as "(%Hvv & #Vp & #G & #Incl' & %d1 & %g1 & %Hle & V & I)".
      iAssert (κ ⊓ κ' ⊑ ty_lft (lty_fold lt))%I as "#Incl2".
      { iApply llftl_incl_trans; [iApply llftl_intersect_incl_r|done]. }
      destruct Hv as (_ & _ & _ & Hv). apply wpos_in_wfg_uniq in Hv; [|done].
      iDestruct (IH with "LFT Incl2 V") as "[V #T]"; [apply wpos_in_uref|exact Hv|].
      iSplitL "V I". { iFrame "G Incl' Vp". iSplit; [done|]. iExists d1, g1. by iFrame. }
      iApply (view_pgrd_pair _ (prfn_rsv (lty_rfn lt (uniq_bor_current x) ζm (false :: q)))
        (λ ζl, (λ π, (π (uniq_prvar (prfn_wit (lty_rfn lt (uniq_bor_current x) ζm (false :: q)))
          (uniq_bor_ξi x))).1) ./ ζl) _ pair
        (prfn_den (lty_rfn lt (uniq_bor_current x) ζm (false :: q)))
        (λ π, (π (uniq_prvar (prfn_wit (lty_rfn lt (uniq_bor_current x) ζm (false :: q)))
          (uniq_bor_ξi x))).1) with "[] []"); [by intros ? []|done| |].
      + iApply (view_pgrd_mono with "[] T"); [lia|lia|].
        iApply llftl_incl_glb; [|iApply llftl_intersect_incl_r].
        iApply llftl_incl_glb; [iApply llftl_intersect_incl_l|].
        iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|].
        iApply llftl_incl_trans; [iApply "Incl"|]. iApply llftl_intersect_incl_l.
      + iApply view_pgrd_dep. by intros ζl ?.
    - simpl. destruct x as [[l' bs] x]. rewrite /view_own. iDestruct "V" as "(#G & %Hd & %Hok & #Vp & %Hbl & V)".
      destruct Hv as (_ & _ & _ & Hv).
      iDestruct (IH with "LFT Incl V") as "[V #T]"; [by apply wpos_in_own|exact Hv|].
      iSplitL "V". { by iFrame "G V Vp". }
      iApply (view_pgrd_mono _ _ _ _ (pred d) g d g with "[] [T]"); [lia|lia|iApply guards_refl|].
      iApply (view_pgrd_pair _ _ _ _ (λ mk v, ((l', bover mk bs), v))
        (λ π, prfn_bmask (lty_rfn lt x ζm (false :: q)) (length bs) π) with "[] T");
        [by intros|done|].
      iApply view_pgrd_dep. intros ζl. apply prfn_bmask_dep.
    - simpl. rewrite /view_struct. iDestruct "V" as "[F #Gp]".
      iEval (rewrite fields_ty_lfts) in "Incl".
      rewrite lty_wfg_struct in Hv. destruct Hv as (_ & _ & _ & _ & _ & Hv).
      iDestruct (fields_view_guard_proph with "LFT Incl F") as "[F #T]";
        [done|exact Hs|exact Hv|].
      iFrame "F Gp". iApply (view_pgrd_map _ _ _ id with "T"); [|done].
      intros ζl Hr. apply (prfn_rsv_struct Lay u) in Hr. exact Hr.
    - destruct Hv as (_ & _ & _ & (Hs' & Hz) & Hv).
      destruct (lty_ofty_case ty) as [[ty' ->]|Hn].
      { simpl. iDestruct (view_leaf_shrblk_pgrd κ m segs ty' α x d g tid l with "LFT Incl V") as "[V #T]".
        iFrame "V". iApply (view_pgrd_map _ _ _ id with "T"); [done|]. intros π. by rewrite prfn_den_in. }
      (* A shared-blocked compound place: from the shared view of its folded type. *)
      iEval (cbn [lty_view]; rewrite Hn /=) in "V". iDestruct "V" as "#V".
      iSplit; [by cbn [lty_view]; rewrite Hn /=|].
      iDestruct "V" as (y' Hy') "(_ & Shr)".
      iAssert (κ ⊓ α ⊑ ty_lft (lty_fold ty))%I as "#Incl'".
      { iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|done]. }
      iDestruct (shr_view_pgrd with "LFT Incl' Shr") as "T".
      iApply (view_pgrd_map _ _ _ id with "T"); [done|]. intros π.
      by rewrite (prfn_sval_den _ _ Hy').
    - simpl. destruct (psum_proj i x) as [y|] eqn:Hy; last first.
      { by rewrite /prfn_dummy /view_sum /=. }
      iEval (rewrite /view_sum /prfn_sum psum_proj_pinj) in "V".
      iDestruct "V" as "(#G1 & V)".
      iAssert (κ ⊑ ty_lft (lty_fold lt))%I as "#Incl'".
      { iApply (llftl_incl_trans with "Incl"). iApply lty_lft_sum. }
      destruct Hv as (_ & _ & _ & _ & Hv).
      iDestruct (IH with "LFT Incl' V") as "[V #T]"; [by apply wpos_in_in|exact Hv|].
      iSplitL "V". { rewrite /view_sum /prfn_sum psum_proj_pinj. by iFrame "G1 V". }
      iApply (view_pgrd_map _ _ (prfn_rsv (prfn_sum (EL:=EL) i (lty_rfn lt y ζm (false :: q))))
        (pinj i) _ (prfn_den (prfn_sum (EL:=EL) i (lty_rfn lt y ζm (false :: q)))) with "T").
      + intros ζl. by rewrite prfn_rsv_sum.
      + intros π. by rewrite prfn_den_sum.
    - simpl. iDestruct "V" as "[#V %Hvin]".
      iDestruct (view_leaf_unblocked_pgrd κ m segs (shr_ty κ' (lty_fold lt)) x d g tid l
        with "LFT Incl V") as "#T".
      iFrame "V". iSplit; [done|].
      iApply (view_pgrd_mono _ _ _ _ d g d g with "[] [T]"); [lia|lia|iApply llftl_intersect_incl_l|].
      iApply (view_pgrd_map _ _ _ id with "T"); done.
    - done.
    - done.
    - done.
    - (* The elements of a slice place. *)
      destruct Hv as (_ & _ & _ & _ & Hv & _). cbn [lty_view].
      rewrite (slice_node_rfn lte (lty_view lte κ m segs) x ζm q).
      iEval (rewrite slice_ty_lfts) in "Incl".
      iDestruct (elems_view_guard_proph x (λ j y, lty_rfn lte y ζm (fcode j ++ q))
        (λ j y, lty_view lte κ m segs (lty_pat lte) (lty_rfn lte y ζm (fcode j ++ q)) d g tid
          (l +ₗ (j * syn_bsize 𝔄)%nat))
        (κ ⊓ lty_sbl lte) d g with "[] V") as "[V #T]".
      { iIntros "!>" (j y _) "V". iApply (IHe with "LFT Incl V"); [by apply wpos_in_in|exact Hv]. }
      iSplitL "V"; [by iFrame|].
      cbn [lty_rfn prfn_rsv prfn_den].
      iApply (view_pgrd_map _ _ _ id with "T"); done.
    - (* The elements of an array. *)
      destruct Hv as (_ & _ & _ & _ & Hv). cbn [lty_view]. rewrite (array_node_rfn n lt _ x ζm q).
      iDestruct "V" as "[%Hn V]". subst n.
      iEval (rewrite slice_ty_lfts) in "Incl".
      iDestruct (elems_view_guard_proph x (λ j y, lty_rfn lt y ζm (fcode j ++ q))
        (λ j y, lty_view lt κ m segs (lty_pat lt) (lty_rfn lt y ζm (fcode j ++ q)) d g tid
          (l +ₗ (j * syn_bsize 𝔄)%nat))
        (κ ⊓ lty_sbl lt) d g with "[] V") as "[V #T]".
      { iIntros "!>" (j y _) "V". iApply (IH with "LFT Incl V"); [by apply wpos_in_in|exact Hv]. }
      iSplitL "V"; [by iFrame|].
      cbn [lty_rfn prfn_rsv prfn_den]. rewrite take_ge // drop_ge // /= app_nil_r.
      iApply (view_pgrd_map _ _ _ id with "T"); done.
    - (* A split slice. *)
      destruct (lty_wfg_in_concat s lt1 lt2 px Hs Hv) as (Hs1 & Hs2 & Hf & Hv1 & Hv2).
      have Hs' := proj1 (wpos_in_slice s Hs).
      cbn [lty_view]. rewrite (concat_node_rfn lt1 lt2 px _ _ x ζm q) //.
      iDestruct "V" as "(%Hp & V1 & V2)".
      iAssert (κ ⊑ ty_lft (lty_fold lt2))%I as "#Incl2"; [by rewrite -Hf|].
      iDestruct (IH1 with "LFT Incl V1") as "[V1 #T1]"; [exact Hs'|exact Hv1|].
      iDestruct (IH2 with "LFT Incl2 V2") as "[V2 #T2]"; [exact Hs'|exact Hv2|].
      iSplitL "V1 V2"; [by iFrame|].
      iDestruct (view_pgrd_part with "T1") as "T1'". iDestruct (view_pgrd_part with "T2") as "T2'".
      cbn [lty_rfn prfn_rsv prfn_den].
      set r1 := lty_rfn lt1 (take (px_len px (length x)) x) ζm (fcode 0 ++ q).
      set r2 := lty_rfn lt2 (drop (px_len px (length x)) x) ζm (fcode 1 ++ q).
      iApply (view_pgrd_pair _ (λ ζl, Forall (λ e, prfn_rsv e ζl) (prfn_list r1))
        (λ ζl, Forall (λ e, prfn_rsv e ζl) (prfn_list r2)) _ app
        (λ π, (λ e, prfn_den e π) <$> prfn_list r1) (λ π, (λ e, prfn_den e π) <$> prfn_list r2)
        with "[] []").
      + intros ζl Hr. by apply Forall_app in Hr.
      + intros π. by rewrite fmap_app.
      + iApply (view_pgrd_mono with "[] T1'"); [lia|lia|]. iApply lft_incl_inter_mono_l.
      + iApply (view_pgrd_mono with "[] T2'"); [lia|lia|]. iApply lft_incl_inter_mono_r.
    - (* The slice place of an array. *)
      destruct (lty_wfg_in_asslice s n ty0 lt Hs Hv) as (Hsh & Hf & Hv').
      have Hsl := proj1 (wpos_in_slice s Hs). clear Hs. rename Hsh into Hs.
      cbn [lty_view]. rewrite (view_asslice_rfn κ n ty0 lt _ x ζm q) //.
      iDestruct "V" as "[V #G]".
      iAssert (lty_view lt κ m segs (lty_pat lt) (lty_rfn lt (array_to_list x) ζm (fcode 0 ++ q)) d g tid l ∗
        view_pgrd (κ ⊓ lty_sbl lt) (prfn_rsv (lty_rfn lt (array_to_list x) ζm (fcode 0 ++ q)))
          (prfn_den (lty_rfn lt (array_to_list x) ζm (fcode 0 ++ q))) d g)%I
        with "[V]" as "[V #T]".
      { destruct (decide (n = 0)) as [->|Hn0].
        - (* An empty array: its slice place is empty, its refinement does not depend on any
             prophecy. *)
          iSplitL "V"; [iExact "V"|]. iApply view_pgrd_dep. intros ζl _.
          have Hl : array_to_list x = [] by apply nil_length_inv; rewrite length_array_to_list.
          rewrite Hl lty_rfn_sshape_nil //.
        - iAssert (κ ⊑ ty_lft (lty_fold lt))%I as "#Incl'".
          { rewrite Hf slice_ty_lfts. iApply (llftl_incl_trans with "Incl").
            by iApply array_ty_lft_incl. }
          iApply (IH with "LFT Incl' V"); [exact Hsl|exact Hv']. }
      iSplitL "V"; [by iFrame|].
      have Hs' := lty_rfn_sshape lt (array_to_list x) ζm (fcode 0 ++ q) Hs.
      have Hl := length_lty_rfn_sshape lt (array_to_list x) ζm (fcode 0 ++ q) Hs.
      rewrite length_array_to_list in Hl. cbn [lty_rfn].
      revert Hs' Hl. destruct (lty_rfn lt (array_to_list x) ζm (fcode 0 ++ q)) as [lr|es];
        [done|]. intros _ Hl. cbn [prfn_list] in Hl |- *.
      iApply (view_pgrd_map _ _ _ (λ l', parray_set n
        (pmap (λ 𝔅 (r: prfn 𝔅), prfn_den r inhabitant)
          (pmap (G:=λ 𝔅, prfn 𝔅) (λ _ x, inl (PlaceIn x)) x)) l') with "T").
      + intros ζl Hr. by apply prfn_rsv_asslice in Hr.
      + intros π. cbn. rewrite (pmap_parray_set (λ 𝔅 (r: prfn 𝔅), prfn_den r π)) //.
        apply parray_set_full. by rewrite length_fmap.
    - (* An unfolded union: the views of its valid fields. *)
      destruct Hv as (_ & _ & _ & Hv). rewrite foldr_and_hcmap HForall_hlookup_iff in Hv.
      rewrite lty_rfn_union. case_decide as Hpx; last first.
      { by rewrite /prfn_dummy /view_union /=. }
      cbn [lty_view]. rewrite /view_union.
      set rs := uentries_rfn lts ζm q x.2.
      iDestruct "V" as (Hpc X fbs bπu Hf) "(#G1 & #GB & Vs)".
      iAssert ([∗ list] j ∈ finite.fin_enum (length 𝔄l),
        uvchild (hmap (λ _ ol, match ol with
            Some lt => Some (lty_view lt κ m) | None => None end) lts +!! j) ((l, union_chs UL 𝔄l, bπu) :: segs)
          (pat_nth (pat_sum (lty_pat (UnionLty UL tyl lts))) j) (rs -!! j) d g tid
          (l +ₗ union_offset UL 𝔄l j) ∗
        □ (∀ r, ⌜rs -!! j = Some r⌝ -∗
          view_pgrd (κ ⊓ lty_sbl (UnionLty UL tyl lts)) (prfn_rsv r) (prfn_den r) d g))%I
        with "[Vs]" as "Vs".
      { iApply (big_sepL_impl with "Vs"). iIntros "!>" (k j _) "V".
        rewrite hmap_hlookup /rs uentries_rfn_lookup.
        destruct (lts +!! j) as [lt|] eqn:Hj; cbn [uvchild];
          [|iSplit; [done|]; by iIntros "!>" (r [=])].
        destruct (x.2 -!! j) as [y|] eqn:Hyj; rewrite Hyj; cbn [uvchild];
          [|iSplit; [done|]; by iIntros "!>" (r [=])].
        have Hpj : pat_nth (pat_sum (lty_pat (UnionLty UL tyl lts))) j = lty_pat lt.
        { by rewrite /pat_nth /= hcmap_lookup Hj. }
        rewrite Hpj. have IHj := HForall_hlookup _ _ j IH lt Hj.
        have Hvj := Hv j. rewrite Hj in Hvj. destruct Hvj as [_ Hvj].
        iAssert (κ ⊑ ty_lft (lty_fold lt))%I as "#Inclj".
        { iApply (llftl_incl_trans with "Incl"). by iApply lty_lft_union. }
        iDestruct (IHj with "LFT Inclj V") as "[$ #T]"; [by apply wpos_in_in|exact Hvj|].
        iIntros "!>" (r [= <-]). iApply (view_pgrd_mono with "[] T"); [lia|lia|].
        by iApply lty_sbl_union. }
      iDestruct (big_sepL_sep with "Vs") as "[Vs #Ts]".
      iSplitL "Vs". { iSplit; [done|]. iExists X, fbs, bπu. iSplit; [done|]. iFrame "G1 GB Vs". }
      iApply view_pgrd_union. iIntros "!>" (j r Hr).
      iDestruct (big_sepL_elem_of _ _ j with "Ts") as "#T".
      { change (finite.fin_enum (length 𝔄l)) with (finite.enum (fin (length 𝔄l))). apply finite.elem_of_enum. }
      by iApply "T".
    - by iDestruct "V" as "[]".
    - by iDestruct "V" as "[]".
    - (* A part seen as an array: the element refinements of the array refinement. *)
      destruct (lty_wfg_in_asarray s ka tya wa lta Hs Hv) as (Hk0 & Hf & _ & Hv').
      cbn [lty_pat]. rewrite view_asarray_rfn //. iDestruct "V" as "[%Hl V]".
      iAssert (κ ⊑ ty_lft (lty_fold lta))%I as "#Incl'".
      { rewrite Hf array_ty_lfts. iApply (llftl_incl_trans with "Incl").
        iApply (tyl_lft_hreplicate_incl tya ka). }
      iDestruct (IHa with "LFT Incl' V") as "[V #T]"; [by apply wpos_in_in|exact Hv'|].
      iSplitL "V"; [by iFrame|].
      cbn [lty_rfn]. rewrite arr_rfn_len //.
      iApply (view_pgrd_map _ _ _ parray_to_list with "T").
      + intros ζl Hr. apply arr_split_rsv_r; [eapply rshape_ok_fit, lty_rfn_lshape|exact Hr].
      + intros π. by rewrite prfn_den_arr_split.
    - (* SumAnyLty: the view of the variant of the value *)
      destruct (to_xsum x) as [j y] eqn:Hx.
      have -> : x = pinj j y by rewrite -(semi_iso' to_xsum of_xsum x) Hx.
      have Hrf : lty_rfn (SumAnyLty ELs ltss) (pinj j y) ζm q =
        prfn_sum (EL:=ELs) j (lty_rfn (ltss +!! j) y ζm (false :: q)).
      { by rewrite /= to_xsum_pinj hmap_hlookup. }
      have Hview : ∀ r' d g, lty_view (SumAnyLty ELs ltss) κ m segs (lty_pat (SumAnyLty ELs ltss))
          (prfn_sum (EL:=ELs) j r') d g tid l ⊣⊢
        enum_rest_grd (@[κ]) (g+1) ELs 𝔄s j l ∗
          lty_view (ltss +!! j) κ m segs (lty_pat (ltss +!! j)) r' d g tid (l +ₗ enum_offset ELs 𝔄s j).
      { intros. rewrite -(pat_nth_sumany (EL:=ELs)). cbn [lty_view]. rewrite /view_sum_any /prfn_sum.
        cbv iota beta. rewrite to_xsum_pinj hmap_hlookup. done. }
      rewrite Hrf Hview. iDestruct "V" as "(#G1 & V)".
      iAssert (κ ⊑ ty_lft (lty_fold (ltss +!! j)))%I as "#Incl'".
      { iApply (llftl_incl_trans with "Incl").
        iPoseProof (lty_lft_sum (hmap (λ _ lt, lty_fold lt) ltss) j (ltss +!! j)) as "H".
        have Hs' : hlist_set (hmap (λ _ lt, lty_fold lt) ltss) j (lty_fold (ltss +!! j)) =
          hmap (λ _ lt, lty_fold lt) ltss by rewrite -hmap_hlookup hlist_set_hlookup.
        iEval (rewrite Hs') in "H". iApply "H". }
      destruct Hv as (_ & _ & _ & _ & Hv). rewrite foldr_and_hcmap HForall_hlookup_iff in Hv.
      destruct (Hv j) as (_ & Hvj & _).
      iDestruct (HForall_hlookup _ _ j IHs with "LFT Incl' V") as "[V #T]";
        [by apply wpos_in_in|exact Hvj|].
      iFrame "G1 V".
      iApply (view_pgrd_map _ _ (prfn_rsv (prfn_sum (EL:=ELs) j (lty_rfn (ltss +!! j) y ζm (false :: q))))
        (pinj j) _ (prfn_den (prfn_sum (EL:=ELs) j (lty_rfn (ltss +!! j) y ζm (false :: q)))) with "[]").
      + intros ζl. by rewrite prfn_rsv_sum.
      + intros π. by rewrite prfn_den_sum.
      + iApply (view_pgrd_mono with "[] T"); [lia|lia|]. iApply lty_sbl_sumany.
    - (* MaybeMoved: not in a view *)
      exfalso. destruct Hs as (_ & Hk & _). destruct Hv as (_ & _ & Hn & _). simpl in Hn.
      by destruct (wp_uk s).
    - (* A focused slice place: the elements, the focused one at its place type. *)
      destruct (lty_wfg_in_sliceat s ltS ltX pxS Hs Hv) as (Hf & HvS & HvX).
      cbn [lty_view]. rewrite (sliceat_node_rfn ltS ltX pxS).
      iDestruct "V" as "[%Hk V]".
      iEval (rewrite slice_ty_lfts) in "Incl".
      iAssert (κ ⊑ ty_lft (lty_fold ltX))%I as "#InclX"; [by rewrite Hf|].
      iDestruct (elems_view_guard_proph x
        (λ j y, if decide (j = px_len pxS 0) then lty_rfn ltX y ζm (fcode j ++ q)
          else lty_rfn ltS y ζm (fcode j ++ q))
        (λ j y, if decide (j = px_len pxS 0)
          then lty_view ltX κ m segs (lty_pat ltX) (lty_rfn ltX y ζm (fcode j ++ q)) d g tid
            (l +ₗ (j * syn_bsize 𝔄)%nat)
          else lty_view ltS κ m segs (lty_pat ltS) (lty_rfn ltS y ζm (fcode j ++ q)) d g tid
            (l +ₗ (j * syn_bsize 𝔄)%nat))
        (κ ⊓ (lty_sbl ltS ⊓ lty_sbl ltX)) d g with "[] V") as "[V #T]".
      { iIntros "!>" (j y _) "V". case_decide.
        - iDestruct (IHX with "LFT InclX V") as "[$ T]"; [by apply wpos_in_in|exact HvX|].
          iApply (view_pgrd_mono with "[] T"); [lia|lia|]. iApply lft_incl_inter_mono_r.
        - iDestruct (IHS with "LFT Incl V") as "[$ T]"; [by apply wpos_in_in|exact HvS|].
          iApply (view_pgrd_mono with "[] T"); [lia|lia|]. iApply lft_incl_inter_mono_l. }
      iSplitL "V"; [by iFrame|].
      cbn [lty_rfn prfn_rsv prfn_den].
      iApply (view_pgrd_map _ _ _ id with "T"); done.
  Qed.
End view_laws.

(** * Sharing a place into its view *)

Section share_view.
  Context `{!typeG Σ}.

  (** Changing the contents of a borrow by an equivalence. *)
  Lemma llftl_bor_equiv κ (P Q: iProp Σ) : (P ⊣⊢ Q) → &{κ} P -∗ &{κ} Q.
  Proof.
    iIntros (HPQ) "B". iApply (llftl_bor_iff with "[] B"). iIntros "!> !>".
    rewrite HPQ. iSplit; by iIntros "$".
  Qed.

  (** Taking [m] steps to remove [m] laters in front of the contents of a borrow. *)
  Lemma llftl_bor_laterN_step E κ G P m :
    Timeless G → ↑Nllft ⊆ E →
    llft_ctx -∗ (G &&{↑NllftG}&&> @[κ]) -∗ G -∗ &{κ} (▷^m P) ={E}=∗
      |={E}▷=>^m |={E}=> G ∗ &{κ} P.
  Proof.
    iIntros (??) "#LFT #Gκ G Bor". iInduction m as [|m IH] forall "G Bor"; simpl.
    - by iFrame.
    - iMod (llftl_bor_later_step with "LFT Gκ G Bor") as "Upd"; [done..|].
      iModIntro. iModIntro. iNext. iMod "Upd" as "[G Bor]". by iApply ("IH" with "G Bor").
  Qed.

  (** The guard of a pointer cell at a backend, from a borrow of the pointer cell of a node
      ([ptr_bcellb]). *)
  Lemma ptr_bcell_view E κ bk (l: thin_ptr) (l': thin_ptr) pm tπ :
    ↑Nllft ⊆ E →
    llft_ctx -∗ &{κ} (ptr_bcellb bk l l' pm tπ) ={E}=∗
      ∃ bs, @[κ] &&{↑NllftG; 1}&&> ptr_vcell_atb bk l l' pm bs.
  Proof.
    iIntros (?) "#LFT Pt". rewrite /ptr_bcellb.
    iMod (llftl_bor_freeze with "LFT Pt") as (bs) "Pt"; [done|].
    iMod (llftl_sep_split with "LFT Pt") as "[_ Pt]"; [done|].
    iMod (llftl_bor_guard with "LFT Pt") as "#Pt"; [done|]. by iExists bs.
  Qed.

  (** Sharing an unblocked leaf, from its exact root bytes ([vbytes_frz]: the value-dependent
      bytes, a leaf of an unsized type at a fat position), at a valid pointer for its value. *)
  Lemma leaf_share_vview_at {𝔄} κ m segs (ty: type 𝔄) x fbs d g g' tid l G E :
    Timeless G → lazyE ⊆ E → g ≤ g' → ty_vvalid ty l x →
    llft_ctx -∗ (G &&{↑NllftG}&&> @[κ]) -∗ κ ⊑ ty_lft ty -∗
    G -∗
    &{κ} (vbytes_frz ty l x fbs ∗ ▷^m ty.(ty_gho_own) x d g tid) ={E}=∗
      |={E}▷=>^(m + d + 1) |={E}=> G ∗ view_leaf κ m segs ty PatLeaf (inl (PlaceIn x)) d g' tid l ∗
        (@[κ] &&{↑NllftG; 1}&&> vbytes_frz ty l x fbs).
  Proof.
    iIntros (??? Hv) "#LFT #Gκ #Incl G Bor".
    have ?: ↑Nllft ⊆ E by (trans lazyE; [rewrite /lazyE; solve_ndisj|done]).
    iMod (llftl_sep_split with "LFT Bor") as "[Pt Bor]"; [done|].
    iMod (llftl_bor_guard with "LFT Pt") as "#Gpt"; [done|].
    iAssert (vbytes_grd (@[κ]) (↑NllftG) 1 ty l x) as "#Pt".
    { iSplit; [done|]. by iExists fbs. }
    iMod (llftl_bor_laterN_step with "LFT Gκ G Bor") as "Upd"; [done..|].
    rewrite -Nat.add_assoc. iApply step_fupdN_add. iModIntro.
    iApply (step_fupdN_wand with "Upd"). iIntros "Upd". rewrite (Nat.add_1_r d) /=.
    iMod "Upd" as "[G Bor]".
    iMod (llftl_bor_guarded_extract _ _ _ _ (ty.(ty_gho_pers) x d g tid) with "LFT Gκ G Bor []")
      as "(G & Bor & Pers)"; [done| |].
    { iIntros "!> Gho". iApply (ty_gho_pers_impl with "Gho"). }
    iModIntro. iNext. iDestruct "Pers" as "#Pers".
    iMod (ty_share with "LFT Incl Pers Gκ G Bor") as "Shr"; [rewrite /lazyE in H0; solve_ndisj|].
    iModIntro. iApply (step_fupdN_wand with "Shr"). iIntros ">[$ #Shr] !>".
    iFrame "Gpt". rewrite /view_leaf. iExists x. iSplit; [done|]. iSplit.
    - iApply (vbytes_grd_later_mono with "Pt"). lia.
    - by iApply (ty_shr_depth_mono with "Shr").
  Qed.


  (** Framing a resource that is available one step later into the steps. *)
  Lemma step_fupdN_later_frame E n (R P: iProp Σ) :
    0 < n → ▷ R -∗ (|={E}▷=>^n P) -∗ |={E}▷=>^n (R ∗ P).
  Proof.
    destruct n as [|n]; [lia|]. iIntros (_) "R H". simpl. iMod "H". iModIntro. iNext.
    iMod "H". iModIntro. iApply (step_fupdN_wand with "H"). iIntros "$". done.
  Qed.

  Lemma step_fupdN_later_wand E n (R P: iProp Σ) :
    0 < n → ▷ R -∗ (|={E}▷=>^n (R -∗ P)) -∗ |={E}▷=>^n P.
  Proof.
    iIntros (?) "R H". iDestruct (step_fupdN_later_frame with "R H") as "H"; [done|].
    iApply (step_fupdN_wand with "H"). iIntros "[R W]". by iApply "W".
  Qed.

  (** A guard of the frozen bytes of a sized value at a backend gives the shared bytes. *)
  Lemma bkfrz_grd_shr {𝔄} κ bk (ty: type 𝔄) l x fbs :
    ptr_valid_range l (ty_bsize ty) →
    bk_wf bk -∗ (@[κ] &&{↑NllftG; 1}&&> bkfrz bk ty l x fbs) -∗ vbytes_grd (@[κ]) (↑NllftG) 1 ty l x.
  Proof.
    iIntros (Hl) "#W #G".
    have ? : Sized 𝔄 by apply (ptr_valid_range_Sized l); rewrite -(ty_bsize_eq ty).
    rewrite bkfrz_b. iDestruct (guards_bytes_frz_b with "W G") as "G'"; [solve_ndisj|].
    iSplit; [by rewrite ty_vvalid_sized|]. iExists fbs. by rewrite vbytes_frz_sized.
  Qed.

  (** Sharing an unblocked leaf of a sized type, from its exact bytes at a backend (whose
      well-formedness is known one step later). *)
  Lemma leaf_share_view_atb {𝔄} bk κ m segs (ty: type 𝔄) x fbs d g g' tid l G E :
    Timeless G → lazyE ⊆ E → g ≤ g' → ptr_valid_range l (ty_bsize ty) →
    llft_ctx -∗ ▷ bk_wf bk -∗ (G &&{↑NllftG}&&> @[κ]) -∗ κ ⊑ ty_lft ty -∗
    G -∗
    &{κ} (bkfrz bk ty l x fbs ∗ ▷^m ty.(ty_gho_own) x d g tid) ={E}=∗
      |={E}▷=>^(m + d + 1) |={E}=> G ∗ view_leaf κ m segs ty PatLeaf (inl (PlaceIn x)) d g' tid l ∗
        (@[κ] &&{↑NllftG; 1}&&> bytes_frz ty l x fbs).
  Proof.
    iIntros (??? Hl) "#LFT W #Gκ #Incl G Bor".
    have ?: ↑Nllft ⊆ E by (trans lazyE; [rewrite /lazyE; solve_ndisj|done]).
    iMod (llftl_sep_split with "LFT Bor") as "[Pt Bor]"; [done|].
    iMod (llftl_bor_guard with "LFT Pt") as "#Pt"; [done|].
    iMod (llftl_bor_laterN_step with "LFT Gκ G Bor") as "Upd"; [done..|].
    iModIntro. iApply (step_fupdN_later_wand with "W"); [lia|].
    rewrite -Nat.add_assoc. iApply step_fupdN_add.
    iApply (step_fupdN_wand with "Upd"). iIntros "Upd". rewrite (Nat.add_1_r d) /=.
    iMod "Upd" as "[G Bor]".
    iMod (llftl_bor_guarded_extract _ _ _ _ (ty.(ty_gho_pers) x d g tid) with "LFT Gκ G Bor []")
      as "(G & Bor & Pers)"; [done| |].
    { iIntros "!> Gho". iApply (ty_gho_pers_impl with "Gho"). }
    iModIntro. iNext. iDestruct "Pers" as "#Pers".
    iMod (ty_share with "LFT Incl Pers Gκ G Bor") as "Shr"; [rewrite /lazyE in H0; solve_ndisj|].
    iModIntro. iApply (step_fupdN_wand with "Shr"). iIntros ">[$ #Shr] #W !>".
    iDestruct (bkfrz_grd_shr with "W Pt") as "Pt'"; [done|].
    iSplit; [|rewrite bkfrz_b; iApply (guards_bytes_frz_b with "W Pt"); solve_ndisj].
    rewrite /view_leaf. iExists x. iSplit; [done|]. iSplit.
    - iApply (vbytes_grd_later_mono with "Pt'"). lia.
    - by iApply (ty_shr_depth_mono with "Shr").
  Qed.

  (** A guard of the slots of a region guards the plain bytes of a range of stored bytes. *)
  Lemma bkslots_grd_gfbytes G F n γ bk l fbs f (o k: nat) :
    ↑bkN ⊆ F → (o + k ≤ length fbs)%nat → (∀ i, o ≤ i < o + k → is_Some (f i)) →
    bk_wf (γ :: bk) -∗ (G &&{F; n}&&> bkslots γ l fbs f) -∗
      G &&{F; n}&&> gfbytes (l +ₗ o) (list_slice o k fbs).
  Proof.
    iIntros (HF Hle Hs) "#W #Gd". rewrite (bkslots_issue γ bk l fbs f o k) //.
    iDestruct (guards_weaken_rhs_sep_r with "Gd") as "Gd'".
    iApply (guards_transitive_left with "Gd'"). by iApply bkfbytes_guard.
  Qed.

  (** Guards of elements at pairwise disjoint locations combine. *)
  Lemma guards_big_sepL_mfp {A} G F n (Φ: nat → A → iProp Σ) (D: nat → A → thin_ptr → Prop)
      (xs: list A) :
    (∀ i x, xs !! i = Some x → mfp (Φ i x) (D i x)) →
    (∀ i j x y k, i ≠ j → xs !! i = Some x → xs !! j = Some y → D i x k → D j y k → False) →
    ([∗ list] i ↦ x ∈ xs, G &&{F; n}&&> Φ i x) ⊢ G &&{F; n}&&> [∗ list] i ↦ x ∈ xs, Φ i x.
  Proof.
    revert Φ D. induction xs as [|x xs IH]; intros Φ D HΦ Hd.
    { iIntros "_". iApply guards_true. }
    rewrite !big_sepL_cons. iIntros "[#G Gs0]".
    iDestruct (IH (λ i, Φ (S i)) (λ i, D (S i)) with "Gs0") as "#Gs".
    { intros i y Hy. by apply (HΦ (S i)). }
    { intros i j y z k Hij Hy Hz. apply (Hd (S i) (S j) y z k); [lia|done|done]. }
    iApply (guards_mfp_sep with "G Gs"); [by apply (HΦ 0%nat)| |].
    { apply (mfp_big_sepL (λ i, Φ (S i)) (λ i, D (S i))). intros i y Hy. by apply (HΦ (S i)). }
    intros k Hk (i & y & Hy & Hk'). by apply (Hd 0%nat (S i) x y k).
  Qed.

  Lemma mfp_gfb l fb : mfp (gfb l fb) (λ k, k = l).
  Proof. destruct fb as [g|b]; [by apply mfp_pers; apply _|]. apply mfp_mapsto1. Qed.

  (** A guard of [A ∗ R] ([R] persistent) and a guard of a point proposition [A'] give a guard
      of [A' ∗ R]. *)
  Lemma guards_pers_transfer G F n A A' R :
    Persistent R → point_prop A' → (G &&{F; n}&&> A ∗ R) -∗ (G &&{F; n}&&> A') -∗ G &&{F; n}&&> A' ∗ R.
  Proof.
    iIntros (? Hp) "#G1 #G2". iApply (guards_and_point _ A' (A ∗ R)%I with "G2 G1").
    - apply point_prop_sep; [done|by apply point_prop_of_pers; apply _].
    - iIntros "H". iSplit; [by iDestruct "H" as "[$ _]"|by iDestruct "H" as "[_ [_ $]]"].
  Qed.

  (** A guard of a pointer cell at a backend is one of the pointer cell in memory. *)
  Lemma ptr_vcell_atb_grd G F n bk l l' pm bs :
    ↑bkN ⊆ F → bk_wf bk -∗ (G &&{F; n}&&> ptr_vcell_atb bk l l' pm bs) -∗
      G &&{F; n}&&> ptr_vcell_at l l' pm bs.
  Proof.
    iIntros (HF) "#W #G". rewrite ptr_vcell_atb_eq /ptr_vcell_at.
    iApply (guards_pers_transfer with "G").
    { apply (mfpk_point _ true). eapply mfpk_proper; [|apply (mfpk_gfbytes l (inr <$> bs))].
      by rewrite gfbytes_bytes. }
    iDestruct (guards_weaken_rhs_sep_l with "G") as "G'". rewrite bkmt_b.
    iDestruct (bkfbytes_guard F bk l (inr <$> bs) HF with "W") as "B".
    rewrite gfbytes_bytes. by iApply (guards_transitive_left with "G' B").
  Qed.

  (** Guards of the bytes at a backend give guards of the bytes in memory. *)
  Lemma bkmt_grd G F n bk l bs :
    ↑bkN ⊆ F → bk_wf bk -∗ (G &&{F; n}&&> bkmt bk l bs) -∗ G &&{F; n}&&> l ↦b bs.
  Proof.
    iIntros (HF) "#W #G". rewrite bkmt_b /bkbytes -gfbytes_bytes.
    iApply (guards_transitive_left with "G"). by iApply bkfbytes_guard.
  Qed.

  Local Definition padb bk fs l (j: nat) (b: abyte) : iProp Σ :=
    if decide (in_field fs j) then emp%I else bkmt bk (l +ₗ j) [b].

  Local Lemma pad_grd_gen G F n bk l fs bs (s: nat) :
    ↑bkN ⊆ F → bk_wf bk -∗
    (G &&{F; n}&&> [∗ list] i ↦ b ∈ bs, padb bk fs l (s + i) b) -∗
    G &&{F; n}&&> [∗ list] i ↦ b ∈ bs, padb [] fs l (s + i) b.
  Proof.
    iIntros (HF) "#W". iInduction bs as [|b bs] "IH" forall (s); iIntros "#G".
    { iApply guards_true. }
    rewrite !big_sepL_cons. iDestruct (guards_weaken_rhs_sep_l with "G") as "G0".
    iDestruct (guards_weaken_rhs_sep_r with "G") as "G1".
    have Hs : ∀ bk', ([∗ list] i ↦ b ∈ bs, padb bk' fs l (s + S i) b) ⊣⊢
        [∗ list] i ↦ b ∈ bs, padb bk' fs l (S s + i) b.
    { intros bk'. apply big_sepL_proper=> i b' _. by rewrite Nat.add_succ_r. }
    rewrite !Hs. iDestruct ("IH" $! (S s) with "G1") as "G1'".
    iApply (guards_mfp_sep _ _ _ _ _ (λ k, k = l +ₗ (s + 0)%nat) (λ k, ∃ i, k = l +ₗ (S s + i)%nat)
      with "[G0] G1'").
    - rewrite /padb. case_decide; [apply mfp_pers; apply _|apply mfp_mapsto1].
    - eapply mfp_mono; [|apply (mfp_big_sepL _ (λ i _ k, k = l +ₗ (S s + i)%nat))].
      + iIntros "_ !%". intros k (i & b' & Hi & ->). by exists i.
      + intros i b' _. rewrite /padb. case_decide; [apply mfp_pers; apply _|apply mfp_mapsto1].
    - intros k -> [i Heq]. apply shift_thin_ptr_inj in Heq. lia.
    - rewrite /padb. case_decide; [iApply guards_true|]. by iApply (bkmt_grd with "W G0").
  Qed.

  Local Lemma pad_own_atb_grd G F n bk l fs sz bs (R: iProp Σ) :
    Persistent R → ↑bkN ⊆ F → bk_wf bk -∗ (G &&{F; n}&&> pad_own_atb bk l fs sz bs ∗ R) -∗
      G &&{F; n}&&> pad_own_at l fs sz bs ∗ R.
  Proof.
    iIntros (? HF) "#W #G".
    have E : ∀ bk', pad_own_atb bk' l fs sz bs ∗ R ⊣⊢
        ([∗ list] i ↦ b ∈ bs, padb bk' fs l (0 + i) b) ∗ (⌜length bs = sz⌝ ∗ R).
    { intros bk'. rewrite /pad_own_atb /padb /=. iSplit; [iIntros "[[$ $] $]"|iIntros "[$ [$ $]]"]. }
    rewrite (E bk) (_: pad_own_at l fs sz bs ∗ R ⊣⊢ pad_own_atb [] l fs sz bs ∗ R); [|done].
    rewrite (E []). iApply (guards_pers_transfer with "G").
    { eapply mfp_point, (mfp_big_sepL _ (λ i _ k, k = l +ₗ (0 + i)%nat)). intros i b _. rewrite /padb.
      case_decide; [apply mfp_pers; apply _|apply mfp_mapsto1]. }
    iApply (pad_grd_gen with "W"); [done|]. by iApply guards_weaken_rhs_sep_l.
  Qed.

  (** A guard of the padding of a struct at a backend is one of the padding in memory. *)
  Lemma struct_vpad_atb_grd G F n bk L u 𝔄l pm l bs :
    ↑bkN ⊆ F → bk_wf bk -∗ (G &&{F; n}&&> struct_vpad_atb bk L u 𝔄l pm l bs) -∗
      G &&{F; n}&&> struct_vpad_at L u 𝔄l pm l bs.
  Proof.
    iIntros (HF) "#W #G". destruct bk as [|γ bk']; [done|].
    rewrite /struct_vpad_atb /struct_vpad_at.
    destruct u; by iApply (pad_own_atb_grd with "W G").
  Qed.

  Local Lemma mfp_mapsto_bytes l bs : mfp (l ↦b bs) (lrange l (length bs)).
  Proof.
    eapply mfp_proper; [apply gfbytes_bytes|]. rewrite -(length_fmap (inr: abyte → fbyte) bs). apply mfp_gfbytes.
  Qed.

  (** A guard of the plain bytes of two apart ranges at a backend is one of the bytes in
      memory. *)
  Lemma bkbytes2_grd G F n bk l1 b1 l2 b2 (R: iProp Σ) :
    Persistent R → ↑bkN ⊆ F →
    (∀ k, lrange l1 (length b1) k → lrange l2 (length b2) k → False) →
    bk_wf bk -∗ (G &&{F; n}&&> bkbytes bk l1 b1 ∗ bkbytes bk l2 b2 ∗ R) -∗
      G &&{F; n}&&> l1 ↦b b1 ∗ l2 ↦b b2 ∗ R.
  Proof.
    iIntros (? HF Hd) "#W #G". rewrite !bi.sep_assoc.
    iApply (guards_pers_transfer with "G").
    { apply (mfp_point _ _ (mfp_sep _ _ _ _ (mfp_mapsto_bytes l1 b1) (mfp_mapsto_bytes l2 b2))). }
    iDestruct (guards_weaken_rhs_sep_l with "G") as "G'".
    iApply (guards_mfp_sep with "[] []"); [apply mfp_mapsto_bytes|apply mfp_mapsto_bytes|done| |].
    - iApply (bkmt_grd with "W"); [done|]. rewrite bkmt_b. by iApply guards_weaken_rhs_sep_l.
    - iApply (bkmt_grd with "W"); [done|]. rewrite bkmt_b. by iApply guards_weaken_rhs_sep_r.
  Qed.

  (** A guard of the rest of an enum at a backend is one of the rest in memory. *)
  Lemma enum_rest_atb_grd (G: iProp Σ) F n bk EL 𝔅l (i: fin (length 𝔅l)) l b1 b2 :
    ↑bkN ⊆ F → length b1 = enum_offset EL 𝔅l i →
    bk_wf bk -∗ (G &&{F; n}&&> enum_rest_atb bk EL 𝔅l i l b1 b2) -∗
      G &&{F; n}&&> enum_rest_at EL 𝔅l i l b1 b2.
  Proof.
    iIntros (HF Hb1) "#W #G". destruct bk as [|γ bk']; [done|].
    rewrite /enum_rest_atb /enum_rest_at. iApply (bkbytes2_grd with "W G"); [done|].
    intros k H1 H2. apply (lrange_disj l 0 (length b1) (enum_offset EL 𝔅l i + syn_bsize (𝔅l !!ₗ i))
      (length b2) ltac:(lia) k); [by rewrite shift_thin_ptr_0|done].
  Qed.

  (** A guard of the rest of a union at a backend, from the slots of its storage. *)

  (** The view of a pointer cell, from the guard of the pointer cell at a backend. *)
  Lemma ptr_vcell_grd_view bk κ l l' pm bs k :
    bk_wf bk -∗ (@[κ] &&{↑NllftG; 1}&&> ptr_vcell_atb bk l l' pm bs) -∗
      ptr_vgrd (@[κ]) (k+1) l l' pm.
  Proof.
    iIntros "#W #G". iExists bs. iApply (lguards_weaken_later _ _ _ 1); [lia|].
    iApply (ptr_vcell_atb_grd with "W G"). solve_ndisj.
  Qed.
End share_view.

(** * Unnesting a reserved prophetic borrow *)

Section unnest.
  Context `{!typeG Σ}.

  (** As [proph_bor_tok_share_gen], for the token of the owner of a compound body
      ([cpd_rtok]: reserved, or unreserved for no variable): the body of the inner borrow,
      pinned by [Ex], is unnested (there is no token guard: the prophecy variable may be
      reserved). The unnested part [P0 wπ] may depend on the controller prophecy [wπ] (e.g.
      the byte state of the contents of a compound body), which is frozen. *)
  Lemma cpd_rtok_unnest E κ κ' ξ x idx ζl (P: pv_val ξ → pv_proph ξ → iProp Σ)
      (Ex: iProp Σ) (P0 Φ: pv_proph ξ → iProp Σ) :
    ↑Nllft ⊆ E →
    llft_ctx -∗ proph_idx_bor_gen κ ξ idx P -∗
    ▷ □ (∀ wπ, (Ex ∗ P x wπ) ↔ (Φ wπ ∗ P0 wπ)) -∗
    &{κ'} (cpd_rtok ξ x idx ζl ∗ Ex) ={E}=∗ ∃ wπ, &{κ' ⊓ κ} (P0 wπ).
  Proof.
    iIntros (?) "#LFT #IBor #Iff Bor". rewrite /cpd_rtok proph_idx_bor_gen_unfold.
    iDestruct (llftl_bor_iff _ _ (((.VOR[ξ;ζl] x ∨ ⌜ζl = []⌝ ∗ .VO[ξ] x) ∗ Ex) ∗ idx_bor_tok idx)
      with "[] Bor") as "Bor".
    { iIntros "!> !>". rewrite proph_bor_tok_rsv_unfold proph_bor_tok_unfold. iSplit.
      - iIntros "[[[Vo T]|[%Hz [Vo T]]] Ex]"; iFrame; try (iRight; by iFrame).
      - iIntros "[[[Vo|[%Hz Vo]] $] T]"; [iLeft; iFrame|iRight; iSplit; [done|]; iFrame]. }
    iMod (llftl_sep_split with "LFT Bor") as "[VoBor TokBor]"; [done|].
    iMod (llftl_idx_bor_unnest with "LFT IBor TokBor") as "Body"; [done|].
    iDestruct (llftl_bor_shorten _ (κ' ⊓ κ) with "[] Body") as "Body".
    { iApply llftl_incl_glb; [iApply llftl_intersect_incl_r|iApply llftl_intersect_incl_l]. }
    iDestruct (llftl_bor_shorten _ (κ' ⊓ κ) with "[] VoBor") as "VoBor".
    { iApply llftl_intersect_incl_l. }
    iMod (llftl_sep_join with "LFT VoBor Body") as "Bor"; [done|].
    iDestruct (llftl_bor_iff _ _ ((.VOR[ξ;ζl] x ∨ ⌜ζl = []⌝ ∗ .VO[ξ] x) ∗
      ∃ wπ, (.PC[ξ] x wπ ∗ Φ wπ) ∗ P0 wπ) with "[] Bor") as "Bor".
    { iIntros "!> !>". iSplit.
      - iIntros "[[Vo Ex] Body]". iDestruct "Body" as (x' wπ) "[Pc P]".
        iAssert ⌜x' = x⌝%I as %->.
        { iDestruct "Vo" as "[Vo|[_ Vo]]";
            [by iDestruct (uniq_rsv_agree with "Vo Pc") as %<-|
             by iDestruct (uniq_agree with "Vo Pc") as %<-]. }
        iDestruct ("Iff" $! wπ) as "[I1 _]".
        iDestruct ("I1" with "[$Ex $P]") as "[Φ P0]". iFrame "Vo". iExists wπ. iFrame.
      - iIntros "[Vo (%wπ & [Pc Φ] & P0)]".
        iDestruct ("Iff" $! wπ) as "[_ I2]".
        iDestruct ("I2" with "[$Φ $P0]") as "[Ex P]".
        iFrame "Vo Ex". iExists x, wπ. iFrame. }
    iMod (llftl_sep_split with "LFT Bor") as "[_ Bor]"; [done|].
    have ?: Inhabited (pv_proph ξ) := populate (vπ x).
    iMod (llftl_bor_freeze with "LFT Bor") as (wπ) "Bor"; [done|].
    iMod (llftl_sep_split with "LFT Bor") as "[_ Bor]"; [done|].
    iModIntro. by iExists wπ.
  Qed.

  (** The body of a compound place in [Uniq] mode, pinned by the ghost variable of the
      state and the token of the owner of the compound place; the contents are at a byte
      tree whose bytes are those of the controller prophecy. *)
  Lemma cpd_gbody_pin {𝔄} κp γ γf (ty: type 𝔄) pm
      (node: lpat → prfn 𝔄 → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ)
      p r tπ x₀ d g tid l :
    ⊢ □ (∀ wπ, ((ghost_var γ (1/2) (lstate_t p r tπ) ∗ cpd_tok γf) ∗
        cpd_gbody κp γf ty pm node tid l (uniq_cell x₀ d g γ) wπ) ↔
      ((ghost_var γ (1/2) (lstate_t p r tπ) ∗ cpd_tok γf) ∗
        (⌜∀ π, bt_bytes (tπ π) = (wπ π).2.1⌝ ∗ ⌜∀ π, (wπ π).1 = prfn_den r π⌝ ∗
          ⌜prfn_bok r tπ⌝ ∗ pat_ok κp p ∗ ghost_var γ (1/2) (lstate_t p r tπ) ∗
          cpd_contents κp ty pm node p r tπ d g tid l))).
  Proof.
    iIntros "!>" (wπ). iSplit.
    - iIntros "([Gh Tf] & [Body|[Tf' _]])"; [|by iDestruct (cpd_tok_excl with "Tf Tf'") as "[]"].
      rewrite cpd_body_cell. iDestruct "Body" as (p1 r1 tπ1) "(Ok & % & % & % & Gh' & Upd)".
      iDestruct (ghost_var_agree with "Gh Gh'") as %(<- & <- & <-)%lstate_t_inj.
      iFrame "Gh Tf". by iFrame.
    - iIntros "[(Gh & Tf) (% & % & % & Ok & Gh' & Upd)]". iFrame "Gh Tf". iLeft.
      rewrite cpd_body_cell. iExists p, r, tπ. by iFrame.
  Qed.

  (** Running the lazy view of the contents of a compound body inside a borrow at [κ], given a
      guard for [κ] and a later credit; the borrow is closed with the eager node (at a tree
      that agrees with the body's, [cpd_contents]), from which the leaf view is rebuilt (with
      [Leaf]), using a persistent fact [R] of the node (the [pbrel] observation of its byte
      tree, [ltype_bown_obs_keep]), obtained once the node is out. *)
  Lemma llftl_bor_cpd_contents {𝔄} E κ κp (ty: type 𝔄) pm node p r tπ d g tid l G
      (R: proph btree → iProp Σ) :
    (∀ tπ', Persistent (R tπ')) → Timeless G → ↑Nllft ⊆ E → lazyE ⊆ E →
    llft_ctx -∗ (G &&{↑NllftG}&&> @[κ]) -∗ (@[κ] &&{↑NllftG}&&> @[ty_lft ty]) -∗
    (∀ tπ', node p r tπ' d g tid l -∗ ◇ (R tπ' ∗ node p r tπ' d g tid l)) -∗
    □ (∀ tπ', ⌜bt_agree tπ tπ'⌝ -∗ R tπ' -∗ pat_ok κp p -∗ ⧖(S d `max` g) ∗
       node p r tπ' d g tid l -∗
       leaf_contents κp ty pm p r (prfn_den r) (λ π, bt_bytes (tπ π)) d g tid l) -∗
    G -∗ £1 -∗ &{κ} (pat_ok κp p ∗ cpd_contents κp ty pm node p r tπ d g tid l) ={E}=∗
      ∃ tπ', ⌜bt_agree tπ tπ'⌝ ∗ &{κ} (pat_ok κp p ∗ ⧖(S d `max` g) ∗ node p r tπ' d g tid l) ∗ G.
  Proof.
    iIntros (????) "#LFT #Gk #κP Obs #Leaf G £ Bor".
    iMod (fractional.frac_split_guard_in_half with "G Gk") as (γ) "[H1 [H2 [#Gh #Back]]]";
      [solve_ndisj|].
    iMod (llftl_bor_acc_guarded with "LFT Bor Gh H1") as "[C Close]"; [done|].
    iMod (lc_fupd_elim_later with "£ C") as "[#Ok C]".
    iDestruct (cpd_contents_guarded with "C") as "Upd".
    iMod (guarded_upd_run with "[] H2 Upd") as "[H2 [#⧖ (%tπ' & %Hag & N)]]"; [done| |].
    { iApply (guards_transitive with "Gh κP"). }
    iMod ("Obs" with "N") as "[#R N]".
    iDestruct ("Close" $! (pat_ok κp p ∗ ⧖(S d `max` g) ∗ node p r tπ' d g tid l)%I with "[N]")
      as "Close".
    { iSplitR; [|by iNext; iFrame "Ok ⧖ N"]. iIntros "!> [#Ok' Q] !> !>". iFrame "Ok'". iSplit.
      - iApply guarded_upd_intro. iModIntro. iDestruct "Q" as "[$ N]". iExists tπ'. by iFrame.
      - by iApply ("Leaf" with "[//] R Ok'"). }
    iMod (fupd_mask_mono with "Close") as "[Bor H1]"; [done|].
    iMod (fupd_mask_mono with "(Back H1 H2)") as "G"; [solve_ndisj|].
    iModIntro. iExists tπ'. by iFrame.
  Qed.

  (** As [llftl_bor_cpd_contents], taking a step instead of a later credit. *)
  Lemma llftl_bor_cpd_contents_step {𝔄} E κ κp (ty: type 𝔄) pm node p r tπ d g tid l G
      (R: proph btree → iProp Σ) :
    (∀ tπ', Persistent (R tπ')) → Timeless G → ↑Nllft ⊆ E → lazyE ⊆ E →
    llft_ctx -∗ (G &&{↑NllftG}&&> @[κ]) -∗ (@[κ] &&{↑NllftG}&&> @[ty_lft ty]) -∗
    (∀ tπ', node p r tπ' d g tid l -∗ ◇ (R tπ' ∗ node p r tπ' d g tid l)) -∗
    □ (∀ tπ', ⌜bt_agree tπ tπ'⌝ -∗ R tπ' -∗ pat_ok κp p -∗ ⧖(S d `max` g) ∗
       node p r tπ' d g tid l -∗
       leaf_contents κp ty pm p r (prfn_den r) (λ π, bt_bytes (tπ π)) d g tid l) -∗
    G -∗ &{κ} (pat_ok κp p ∗ cpd_contents κp ty pm node p r tπ d g tid l) ={E}=∗ ▷ |={E}=>
      ∃ tπ', ⌜bt_agree tπ tπ'⌝ ∗ &{κ} (pat_ok κp p ∗ ⧖(S d `max` g) ∗ node p r tπ' d g tid l) ∗ G.
  Proof.
    iIntros (????) "#LFT #Gk #κP Obs #Leaf G Bor".
    iMod (fractional.frac_split_guard_in_half with "G Gk") as (γ) "[H1 [H2 [#Gh #Back]]]";
      [solve_ndisj|].
    iMod (llftl_bor_acc_guarded with "LFT Bor Gh H1") as "[C Close]"; [done|].
    iModIntro. iNext. iDestruct "C" as "[#Ok C]".
    iDestruct (cpd_contents_guarded with "C") as "Upd".
    iMod (guarded_upd_run with "[] H2 Upd") as "[H2 [#⧖ (%tπ' & %Hag & N)]]"; [done| |].
    { iApply (guards_transitive with "Gh κP"). }
    iMod ("Obs" with "N") as "[#R N]".
    iDestruct ("Close" $! (pat_ok κp p ∗ ⧖(S d `max` g) ∗ node p r tπ' d g tid l)%I with "[N]")
      as "Close".
    { iSplitR; [|by iNext; iFrame "Ok ⧖ N"]. iIntros "!> [#Ok' Q] !> !>". iFrame "Ok'". iSplit.
      - iApply guarded_upd_intro. iModIntro. iDestruct "Q" as "[$ N]". iExists tπ'. by iFrame.
      - by iApply ("Leaf" with "[//] R Ok'"). }
    iMod (fupd_mask_mono with "Close") as "[Bor H1]"; [done|].
    iMod (fupd_mask_mono with "(Back H1 H2)") as "G"; [solve_ndisj|].
    iModIntro. iExists tπ'. by iFrame.
  Qed.
End unnest.

(** * The sharing of a place into its view *)

Section lty_share_view.
  Context `{!typeG Σ}.

  (** The size of a place at the value [x]: its static size, but for a slice place, whose size
      is that of its elements ([syn_vbsize]). (The same for a sized place, [lty_vsize_sized].) *)
  Definition lty_vsize {𝔄} (lt: lty 𝔄) (x: ~~𝔄) : nat :=
    match lt with
    | SliceLty _ | ArrayLty _ _ | ConcatLty _ _ _ | GStructLty _ true _ | OpenedLty _ _ _ _
    | AsArrayLty _ _ _ _ | SliceAtLty _ _ _ => syn_vbsize x
    | ShrBlocked lt' _ => if lty_ofty lt' then lty_size lt else syn_vbsize x
    | _ => lty_size lt
    end.

  Lemma lty_vsize_sized {𝔄} (lt: lty 𝔄) x : syn_sized 𝔄 → lty_vsize lt x = lty_size lt.
  Proof.
    intros Hs. destruct lt; try done; try (exfalso; by eapply syn_sized_slice).
    all: rewrite /lty_vsize; try (destruct u; [|done]); try (destruct (lty_ofty _); [done|]);
      by apply syn_vbsize_sized.
  Qed.

  Lemma lty_vsize_sshape {𝔄} (lt: lty 𝔄) x : lty_sshape lt → lty_vsize lt x = syn_vbsize x.
  Proof. by destruct lt. Qed.

  (** The size of a compound place at its value is that of its value. *)
  Lemma lty_vsize_cpd {𝔄} (lt: lty 𝔄) x : lty_is_cpd lt → lty_vsize lt x = syn_vbsize x.
  Proof. destruct lt; try done; [by destruct u|]. simpl. by intros ->. Qed.

  (** A place at a location valid for its static size (a sized place). *)
  Lemma ptr_valid_range_vsize {𝔄} (lt: lty 𝔄) l x :
    ptr_valid_range l (lty_size lt) → ptr_valid_range l (lty_vsize lt x).
  Proof.
    intros Hl. have ? := ptr_valid_range_Sized l Hl. by rewrite lty_vsize_sized.
  Qed.

  (** Whether the values of a type embed no cells; for a slice, whether its elements embed
      none. *)
  Definition syn_nocellv (𝔄: syn_type) : bool :=
    match 𝔄 with sliceₛ 𝔅 => syn_nocell 𝔅 | _ => syn_nocell 𝔄 end.

  Lemma syn_nocellv_of 𝔄 : syn_nocell 𝔄 → syn_nocellv 𝔄.
  Proof. by destruct 𝔄. Qed.

  Lemma syn_nocellv_sized 𝔄 : syn_sized 𝔄 → syn_nocellv 𝔄 = syn_nocell 𝔄.
  Proof. destruct 𝔄; try done. intros H. by apply syn_sized_slice in H. Qed.

  (** ** The bytes of a place in its view

      [sv_bytes_at κ X nc bπ n g l]: the bytes [bπ] of a place of size [n] at [l] are constant
      outside the bytes [X], plain there if [nc], and each of them is guarded at [κ].
      [sv_bytes κ Xe nu nc bπ n g l]: the same at some [X] that is in the exclusive bytes [Xe]
      if [nu] ([lty_vknown]). The view of an unfolded union gets the bytes of its fields
      from them ([share_view_bstmt]). *)
  Definition sv_bytes_at (κ: lft) (X: list nat) (nc: bool) (bπ: proph (list fbyte)) (n g: nat)
      (l: thin_ptr) : iProp Σ :=
    ⌜(∀ π k, k < n → k ∉ X → bπ π !! k = bπ inhabitant !! k) ∧
      (nc → ∀ k fb, k < n → k ∉ X → bπ inhabitant !! k = Some fb → is_plain fb)⌝ ∗
    □ ∀ k fb, ⌜k < n⌝ -∗ ⌜k ∉ X⌝ -∗ ⌜bπ inhabitant !! k = Some fb⌝ -∗
      @[κ] &&{↑NllftG; g}&&> gfb (l +ₗ k) fb.

  Global Instance sv_bytes_at_persistent κ X nc bπ n g l :
    Persistent (sv_bytes_at κ X nc bπ n g l).
  Proof. apply _. Qed.

  Definition sv_bytes (κ: lft) (Xe: list nat) (nu nc: bool) (bπ: proph (list fbyte)) (n g: nat)
      (l: thin_ptr) : iProp Σ :=
    ∃ X, ⌜nu → ∀ k, k ∈ X → k < n → k ∈ Xe⌝ ∗ sv_bytes_at κ X nc bπ n g l.

  Global Instance sv_bytes_persistent κ Xe nu nc bπ n g l :
    Persistent (sv_bytes κ Xe nu nc bπ n g l).
  Proof. apply _. Qed.

  (** No byte outside [X]. *)
  Lemma sv_bytes_at_all κ X nc bπ n g l : (∀ k, k < n → k ∈ X) → ⊢ sv_bytes_at κ X nc bπ n g l.
  Proof.
    intros HX. iSplit.
    - iPureIntro. split; [intros π k Hk Hx|intros _ k fb Hk Hx]; exfalso; by apply Hx, HX.
    - iIntros "!>" (k fb Hk Hx). exfalso. by apply Hx, HX.
  Qed.

  (** A place whose bytes are all exclusive, or whose bytes are not known. *)
  Lemma sv_bytes_excl κ Xe nu nc bπ n g l :
    (∀ k, k < n → k ∈ Xe) → ⊢ sv_bytes κ Xe nu nc bπ n g l.
  Proof.
    intros HX. iExists Xe. iSplit; [iPureIntro; by intros _ k ??|]. by iApply sv_bytes_at_all.
  Qed.

  Lemma sv_bytes_unknown κ Xe nc bπ n g l : ⊢ sv_bytes κ Xe false nc bπ n g l.
  Proof.
    iExists (seq 0 n). iSplit; [done|]. iApply sv_bytes_at_all. intros k ?. apply elem_of_seq. lia.
  Qed.

  Lemma sv_bytes_at_mono κ κ' X nc bπ n g g' l :
    g ≤ g' → κ' ⊑ κ -∗ sv_bytes_at κ X nc bπ n g l -∗ sv_bytes_at κ' X nc bπ n g' l.
  Proof.
    iIntros (?) "#I [% #G]". iSplit; [done|].
    iIntros "!>" (k fb ???). iApply (lguards_weaken_later _ _ _ g); [done|].
    iApply (guards_transitive_right with "I"). by iApply "G".
  Qed.

  Lemma sv_bytes_mono κ κ' Xe nu nc bπ n g g' l :
    g ≤ g' → κ' ⊑ κ -∗ sv_bytes κ Xe nu nc bπ n g l -∗ sv_bytes κ' Xe nu nc bπ n g' l.
  Proof.
    iIntros (?) "#I (%X & % & #S)". iExists X. iSplit; [done|].
    by iApply (sv_bytes_at_mono with "I S").
  Qed.

  (** A guard of the plain bytes [fbs] at [l] guards each of them. *)
  Lemma gfbytes_grd_gfb G F n l fbs (k: nat) fb :
    fbs !! k = Some fb → (G &&{F; n}&&> gfbytes l fbs) -∗ G &&{F; n}&&> gfb (l +ₗ k) fb.
  Proof.
    iIntros (Hk) "#G". iApply (guards_weaken_rhs_wand with "G"). iIntros "!> B".
    rewrite /gfbytes. by iDestruct (big_sepL_lookup_acc with "B") as "[$ B]"; [exact Hk|].
  Qed.

  Lemma bytes_frz_grd_gfb {𝔄} G F n (ty: type 𝔄) l x fbs (k: nat) fb :
    fbs !! k = Some fb → (G &&{F; n}&&> bytes_frz ty l x fbs) -∗ G &&{F; n}&&> gfb (l +ₗ k) fb.
  Proof.
    iIntros (Hk) "#G". iApply gfbytes_grd_gfb; [exact Hk|].
    rewrite bytes_frz_g_split. by iApply guards_weaken_rhs_sep_l.
  Qed.

  (** The bytes of a leaf, from a guard of its frozen bytes. *)
  Lemma bytes_frz_sv {𝔄} κ (ty: type 𝔄) Xe nu l x fbs (bπ: proph (list fbyte)) n g :
    (∀ π, bπ π = fbs) → (syn_nocell 𝔄 → fbs_plain fbs) →
    (@[κ] &&{↑NllftG; g}&&> bytes_frz ty l x fbs) -∗ sv_bytes κ Xe nu (syn_nocell 𝔄) bπ n g l.
  Proof.
    iIntros (Hb Hp) "#G". iExists []. iSplit; [iPureIntro; intros _ k Hk; set_solver|]. iSplit.
    - iPureIntro. split; [intros π k _ _; by rewrite !Hb|].
      intros Hn k fb _ _ Hk. rewrite Hb in Hk. apply (Hp Hn). by eapply elem_of_list_lookup_2.
    - iIntros "!>" (k fb _ _ Hk). rewrite Hb in Hk. by iApply (bytes_frz_grd_gfb with "G").
  Qed.

  (** The bytes [bf] of a field of size [m] at the offset [o], inserted into the bytes [ba] of
      size [n]. *)
  Definition xins (o m: nat) (Xa Xf: list nat) : list nat :=
    filter (λ k, ¬ (o ≤ k < o + m)%nat) Xa ++ ((λ k, o + k)%nat <$> filter (λ k, k < m)%nat Xf).

  Lemma sv_bytes_at_insert κ κa κf Xa Xf nca ncf (ba bf: proph (list fbyte)) n m o g l :
    (o + m ≤ n)%nat → (∀ π, length (ba π) = n) → (∀ π, length (bf π) = m) →
    κ ⊑ κa -∗ κ ⊑ κf -∗
    sv_bytes_at κa Xa nca ba n g l -∗ sv_bytes_at κf Xf ncf bf m g (l +ₗ o) -∗
    sv_bytes_at κ (xins o m Xa Xf) (ncf && nca) (λ π, list_inserts o (bf π) (ba π)) n g l.
  Proof.
    iIntros (Hon Hla Hlf) "#Ia #If [[%Ha1 %Ha2] #Ga] [[%Hf1 %Hf2] #Gf]".
    have Hin : ∀ k π, (o ≤ k < o + m)%nat → list_inserts o (bf π) (ba π) !! k = bf π !! (k - o)%nat.
    { intros k π ?. rewrite list_lookup_inserts //; [rewrite Hlf; lia|rewrite Hla; lia]. }
    have Hout : ∀ k π, ¬ (o ≤ k < o + m)%nat → list_inserts o (bf π) (ba π) !! k = ba π !! k.
    { intros k π Hk. destruct (decide (k < o)%nat).
      - by rewrite list_lookup_inserts_lt.
      - rewrite list_lookup_inserts_ge //. rewrite Hlf. lia. }
    have HX : ∀ k, k ∉ xins o m Xa Xf → (o ≤ k < o + m)%nat → (k - o)%nat ∉ Xf.
    { intros k Hk Hr Hf'. apply Hk, elem_of_app. right. apply elem_of_list_fmap.
      exists (k - o)%nat. split; [lia|]. apply elem_of_list_filter. split; [lia|done]. }
    have HXa : ∀ k, k ∉ xins o m Xa Xf → ¬ (o ≤ k < o + m)%nat → k ∉ Xa.
    { intros k Hk Hr Ha'. apply Hk, elem_of_app. left. by apply elem_of_list_filter. }
    iSplit.
    - iPureIntro. split.
      + intros π k Hk Hx. destruct (decide (o ≤ k < o + m)%nat) as [Hr|Hr].
        * rewrite !Hin //. apply Hf1; [lia|by apply HX].
        * rewrite !Hout //. by apply Ha1, HXa.
      + intros Hnc k fb Hk Hx. apply andb_True in Hnc as [Hnf Hna].
        destruct (decide (o ≤ k < o + m)%nat) as [Hr|Hr].
        * rewrite Hin //. intros Hfb. apply (Hf2 Hnf (k - o)%nat fb); [lia|by apply HX|done].
        * rewrite Hout //. intros Hfb. apply (Ha2 Hna k fb); [done|by apply HXa|done].
    - iIntros "!>" (k fb Hk Hx). destruct (decide (o ≤ k < o + m)%nat) as [Hr|Hr].
      + rewrite Hin //. iIntros (Hfb).
        iDestruct ("Gf" $! (k - o)%nat fb with "[%] [%] [//]") as "G"; [lia|by apply HX|].
        rewrite shift_thin_ptr_assoc_nat (_: (o + (k - o))%nat = k); [|lia].
        iApply (guards_transitive_right with "If G").
      + rewrite Hout //. iIntros (Hfb). iApply (guards_transitive_right with "Ia").
        iApply ("Ga" with "[//] [%] [//]"). by apply HXa.
  Qed.

  (** The bytes of a place [lt] at the value [x] and the byte tree [bπ] in its view (plain where
      they are known if the values of the place embed no cells, [syn_nocellv]), and the length
      of its byte state (for a sized or known place). *)
  Definition lty_sv {𝔅} (κ: lft) (g: nat) (lt: lty 𝔅) (x: ~~𝔅) (bπ: proph btree) (l: thin_ptr)
      : iProp Σ :=
    sv_bytes (κ ⊓ lty_blft lt) (lty_excl lt) (lty_vknown lt) (syn_nocellv 𝔅)
      (λ π, bt_bytes (bπ π)) (lty_vsize lt x) g l ∗
    ⌜syn_sized 𝔅 ∨ lty_vknown lt → ∀ π, length (bt_bytes (bπ π)) = lty_vsize lt x⌝.

  Global Instance lty_sv_persistent {𝔅} κ g (lt: lty 𝔅) x bπ l : Persistent (lty_sv κ g lt x bπ l).
  Proof. apply _. Qed.

  (** A place in a borrow at [κ] (in [Owned m] mode, at any byte state: the referent of a unique
      borrow is at the byte state of its controller, which its lender reads, so its bytes are
      exact, [ltype_bown]) is shared into its view at [κ], in
      [m + 2*d + 3] steps (a level of nesting of unique borrows takes two steps, and
      decreases the depth). The view may be at a larger depth [g']. The place is at a valid
      location for its size at its value ([lty_vsize]). Its bytes are at a backend [bk], whose
      well-formedness is known one step later (the storage of an enclosing unfolded union is
      in the borrow). *)
  Definition share_view_stmt {𝔄} (lt: lty 𝔄) : Prop :=
    ∀ bk iv κ m segs x ζm q bπ d g g' tid l G E, Timeless G → lazyE ⊆ E → g ≤ g' →
    ptr_valid_range l (lty_vsize lt x) → segs_tree segs l bπ →
    ⊢ llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ ▷ bk_wf bk -∗ (G &&{↑NllftG}&&> @[κ]) -∗
      κ ⊑ ty_lft (lty_fold lt) -∗ G -∗
      &{κ} (ltype_obownb bk true false false iv lt m (lty_pat lt) (lty_rfn lt x ζm q) bπ d g tid l) ={E}=∗
        |={E}▷=>^(m + 2 * d + 3) |={E}=>
          G ∗ lty_view lt κ m segs (lty_pat lt) (lty_rfn lt x ζm q) d g' tid l.

  (** The same at a fat position (a leaf there holds root bytes, [rleaf_bown]), at a valid
      pointer for the value of the place ([ty_vvalid]), in memory: the referent of a pointer (and
      the tail of a struct there), whose view has no segments. *)
  Definition share_view_fstmt {𝔄} (lt: lty 𝔄) : Prop :=
    ∀ iv κ m x ζm q bπ d g g' tid l G E, Timeless G → lazyE ⊆ E → g ≤ g' →
    ty_vvalid (lty_fold lt) l x →
    ⊢ llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[κ]) -∗
      κ ⊑ ty_lft (lty_fold lt) -∗ G -∗
      &{κ} (ltype_obown true false true iv lt m (lty_pat lt) (lty_rfn lt x ζm q) bπ d g tid l) ={E}=∗
        |={E}▷=>^(m + 2 * d + 3) |={E}=>
          G ∗ lty_view lt κ m [] (lty_pat lt) (lty_rfn lt x ζm q) d g' tid l.

  (** The same at any segments over the place: a leaf, at a fat position or not. *)
  Definition share_view_fsstmt {𝔄} (lt: lty 𝔄) : Prop :=
    ∀ iv κ m segs x ζm q bπ d g g' tid l G E, Timeless G → lazyE ⊆ E → g ≤ g' →
    ty_vvalid (lty_fold lt) l x → segs_tree segs l bπ →
    ⊢ llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[κ]) -∗
      κ ⊑ ty_lft (lty_fold lt) -∗ G -∗
      &{κ} (ltype_obown true false true iv lt m (lty_pat lt) (lty_rfn lt x ζm q) bπ d g tid l) ={E}=∗
        |={E}▷=>^(m + 2 * d + 3) |={E}=>
          G ∗ lty_view lt κ m segs (lty_pat lt) (lty_rfn lt x ζm q) d g' tid l.

  (** The same, with the bytes of the place ([sv_bytes], at the intersection of [κ] with the
      lifetimes at which its bytes are shared, [lty_blft]) and, for a sized place, the length
      of its byte state. *)
  Definition share_view_bstmt0 {𝔄} (lt: lty 𝔄) : Prop :=
    ∀ bk iv κ m segs x ζm q bπ d g g' tid l G E, Timeless G → lazyE ⊆ E → g ≤ g' →
    ptr_valid_range l (lty_vsize lt x) → segs_tree segs l bπ →
    (syn_sized 𝔄 → ∀ π, length (bt_bytes (bπ π)) = lty_vsize lt x) →
    ⊢ llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ ▷ bk_wf bk -∗ (G &&{↑NllftG}&&> @[κ]) -∗
      κ ⊑ ty_lft (lty_fold lt) -∗ G -∗
      &{κ} (ltype_obownb bk true false false iv lt m (lty_pat lt) (lty_rfn lt x ζm q) bπ d g tid l) ={E}=∗
        |={E}▷=>^(m + 2 * d + 3) |={E}=>
          G ∗ lty_view lt κ m segs (lty_pat lt) (lty_rfn lt x ζm q) d g' tid l ∗
          sv_bytes (κ ⊓ lty_blft lt) (lty_excl lt) (lty_vknown lt) (syn_nocell 𝔄)
            (λ π, bt_bytes (bπ π)) (lty_vsize lt x) (g' + 1) l.

  Definition share_view_bstmt {𝔄} (lt: lty 𝔄) : Prop :=
    ∀ bk iv κ m segs x ζm q bπ d g g' tid l G E, Timeless G → lazyE ⊆ E → g ≤ g' →
    ptr_valid_range l (lty_vsize lt x) → segs_tree segs l bπ →
    ⊢ llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ ▷ bk_wf bk -∗ (G &&{↑NllftG}&&> @[κ]) -∗
      κ ⊑ ty_lft (lty_fold lt) -∗ G -∗
      &{κ} (ltype_obownb bk true false false iv lt m (lty_pat lt) (lty_rfn lt x ζm q) bπ d g tid l) ={E}=∗
        |={E}▷=>^(m + 2 * d + 3) |={E}=>
          G ∗ lty_view lt κ m segs (lty_pat lt) (lty_rfn lt x ζm q) d g' tid l ∗
          lty_sv κ (g' + 1) lt x bπ l.

  Lemma share_view_bstmt_len {𝔄} (lt: lty 𝔄) :
    (lty_vknown lt → syn_sized 𝔄) → share_view_bstmt0 lt → share_view_bstmt lt.
  Proof.
    intros Hks.
    iIntros (IH bk iv κ m segs x ζm q bπ d g g' tid l G E ??? Hl Hsg) "#LFT #PROPH #UNIQ W #Gκ #Incl G Bor".
    have ?: ↑Nllft ⊆ E by (trans lazyE; [rewrite /lazyE; solve_ndisj|done]).
    iDestruct (llftl_bor_iff _ _ (ltype_obownb bk true false false iv lt m (lty_pat lt)
      (lty_rfn lt x ζm q) bπ d g tid l ∗
      ⌜syn_sized 𝔄 → ∀ π, length (bt_bytes (bπ π)) = lty_vsize lt x⌝) with "[] Bor") as "Bor".
    { iIntros "!> !>". iSplit; [|by iIntros "[$ _]"]. iIntros "B".
      destruct (syn_sized 𝔄) eqn:Hs; last first.
      { iFrame "B". iPureIntro. by intros []. }
      have Hs' : syn_sized 𝔄 by rewrite Hs.
      iDestruct (ltype_bown_len with "B") as %Hlen.
      { rewrite syn_vbsize_sized //. move: Hl. by rewrite lty_vsize_sized. }
      iFrame "B". iPureIntro. intros _ π. rewrite Hlen syn_vbsize_sized // lty_vsize_sized //. }
    iMod (llftl_sep_split with "LFT Bor") as "[Bor Bl]"; [done|].
    iMod (llftl_bor_guarded_pers with "LFT Gκ G Bl") as "[G >%Hlen]"; [done|].
    iMod (IH with "LFT PROPH UNIQ W Gκ Incl G Bor") as "Upd"; [done..|].
    iModIntro. iApply (step_fupdN_wand with "Upd"). iIntros ">($ & $ & #S) !>". rewrite /lty_sv.
    destruct (syn_sized 𝔄) eqn:Hs; last first.
    { have Hk : lty_vknown lt = false.
      { destruct (lty_vknown lt) eqn:Hk; [|done]. exfalso. by apply Hks. }
      iSplit; [rewrite Hk; iApply sv_bytes_unknown|]. iPureIntro. rewrite Hk. by intros [?|?]. }
    rewrite syn_nocellv_sized; [|by rewrite Hs]. iFrame "S".
    iPureIntro. intros _. by apply Hlen.
  Qed.

  Lemma share_view_bstmt_stmt {𝔄} (lt: lty 𝔄) : share_view_bstmt lt → share_view_stmt lt.
  Proof.
    iIntros (IH bk iv κ m segs x ζm q bπ d g g' tid l G E ???? Hsg) "#LFT #PROPH #UNIQ W #Gκ #Incl G Bor".
    iMod (IH with "LFT PROPH UNIQ W Gκ Incl G Bor") as "Upd"; [done..|].
    iModIntro. iApply (step_fupdN_wand with "Upd"). iIntros ">($ & $ & _) !>". done.
  Qed.

  (** A place whose bytes are not known in its view, or are all exclusive. *)
  Lemma share_view_stmt_bstmt {𝔄} (lt: lty 𝔄) :
    (lty_vknown lt = false ∨ (lty_vknown lt → syn_sized 𝔄) ∧ ∀ x k, k < lty_vsize lt x → k ∈ lty_excl lt) →
    share_view_stmt lt → share_view_bstmt lt.
  Proof.
    intros Hu IH. apply share_view_bstmt_len.
    { destruct Hu as [->|[? _]]; [done|done]. }
    iIntros (bk iv κ m segs x ζm q bπ d g g' tid l G E ???? Hsg ?) "#LFT #PROPH #UNIQ W #Gκ #Incl G Bor".
    iMod (IH with "LFT PROPH UNIQ W Gκ Incl G Bor") as "Upd"; [done..|].
    iModIntro. iApply (step_fupdN_wand with "Upd"). iIntros ">[$ $] !>".
    destruct Hu as [Hu|[_ Hx]]; [rewrite Hu; iApply sv_bytes_unknown|iApply sv_bytes_excl; apply Hx].
  Qed.

  (** A place that is not a slice place is at a valid range of its static size, hence sized:
      there the two interpretations agree when the place does not depend on the backend (an
      exclusive leaf). *)
  Lemma share_view_fstmt_sized {𝔄} (lt: lty 𝔄) :
    (∀ x, lty_vsize lt x = lty_size lt) →
    (syn_sized 𝔄 → ∀ bk iv m r bπ d g tid l,
      ltype_obown true false true iv lt m (lty_pat lt) r bπ d g tid l ⊣⊢
      ltype_obownb bk true false false iv lt m (lty_pat lt) r bπ d g tid l) →
    share_view_fsstmt lt → share_view_stmt lt.
  Proof.
    iIntros (Hz Heq IH bk iv κ m segs x ζm q bπ d g g' tid l G E ??? Hl Hsg) "#LFT #PROPH #UNIQ _ #Gκ #Incl G Bor".
    rewrite Hz in Hl. have ? : Sized 𝔄 := ptr_valid_range_Sized l Hl.
    iDestruct (llftl_bor_iff _ _
      (ltype_obown true false true iv lt m (lty_pat lt) (lty_rfn lt x ζm q) bπ d g tid l)
      with "[] Bor") as "Bor".
    { iIntros "!> !>". rewrite (Heq sized bk). iSplit; by iIntros "$". }
    iApply (IH with "LFT PROPH UNIQ Gκ Incl G Bor"); [done..| |done].
    rewrite ty_vvalid_sized_syn. exact Hl.
  Qed.

  (** A compound place that does not depend on the flag of a fat position ([lty_fatb]). *)
  Lemma share_view_fstmt_nonleaf {𝔄} (lt: lty 𝔄) :
    lty_is_cpd lt → lty_fatb lt = false → share_view_stmt lt → share_view_fstmt lt.
  Proof.
    iIntros (Hc Hf IH iv κ m x ζm q bπ d g g' tid l G E ??? Hv) "#LFT #PROPH #UNIQ #Gκ #Incl G Bor".
    rewrite (ltype_bown_nonleaf false lt Hf).
    iApply (IH [] with "LFT PROPH UNIQ [] Gκ Incl G Bor"); [done..| |apply segs_tree_nil|by iNext].
    rewrite lty_vsize_cpd //. by eapply ty_vvalid_vbsize.
  Qed.

  (** Leaves at a fat position. *)
  Lemma share_view_fofty {𝔄} (ty: type 𝔄) : share_view_fstmt (OfTy ty).
  Proof.
    iIntros (iv κ m x ζm q bπ d g g' tid l G E ??? Hv) "#LFT _ _ #Gκ #Incl G Bor".
    have ?: ↑Nllft ⊆ E by (trans lazyE; [rewrite /lazyE; solve_ndisj|done]).
    iDestruct (llftl_bor_iff _ _ (∃ fbs, ⌜∀ π, bπ π = bt_leaf fbs⌝ ∗
      (vbytes_frz ty l x fbs ∗ ▷^m ty.(ty_gho_own) x d g tid)) with "[] Bor") as "Bor".
    { iIntros "!> !>". rewrite /= /bleaf /rofty_rel_b /rofty_owned_at. iSplit.
      - iIntros "(%bπl & %Ht & %x' & %fbs & -> & _ & %Hb & B)". iExists fbs. iFrame.
        iPureIntro. intros π. by rewrite Ht Hb.
      - iIntros "(%fbs & % & B)". iExists (λ _, fbs). iSplit; [done|]. iExists x, fbs. by iFrame. }
    iMod (llftl_bor_freeze with "LFT Bor") as (fbs) "Bor"; [done|].
    iMod (llftl_sep_split with "LFT Bor") as "[_ Bor]"; [done|].
    iMod (leaf_share_vview_at κ m [] with "LFT Gκ Incl G Bor") as "Upd"; [done..|].
    iModIntro. iApply (step_fupdN_nmono (m + d + 1)); [lia|].
    iApply (step_fupdN_wand with "Upd"). by iIntros ">($ & $ & _)".
  Qed.

  Lemma share_view_funiq_blocked {𝔄} (ty: type 𝔄) α : share_view_fsstmt (UniqBlocked ty α).
  Proof.
    iIntros (iv κ m segs x ζm q bπ d g g' tid l G E ??? Hv Hsg) "#LFT _ _ #Gκ _ G Bor".
    have ?: ↑Nllft ⊆ E by (trans lazyE; [rewrite /lazyE; solve_ndisj|done]).
    have ?: Inhabited (proph (list fbyte)) := populate (λ _, []).
    iMod (llftl_bor_freeze with "LFT Bor") as (bπl) "Bor"; [done|].
    iMod (llftl_sep_split with "LFT Bor") as "[Ht Bor]"; [done|].
    iMod (llftl_bor_guarded_pers with "LFT Gκ G Ht") as "[G >%Ht]"; [done|].
    (* The byte state of a leaf refined by its current value is constant. *)
    iDestruct (llftl_bor_iff _ _ (⌜place_rfn_bdep (blk_rfn x ζm q) bπl⌝ ∗
      uniq_blocked_fat_owned_b m ty α (blk_rfn x ζm q) bπl tid l)%I with "[] Bor") as "Bor".
    { iIntros "!> !>". iSplit; [|by iIntros "[_ $]"]. iIntros "B". simpl.
      iDestruct "B" as "(O & %Hd & R)". iFrame "O R". iSplit; iPureIntro; done. }
    iMod (llftl_sep_split with "LFT Bor") as "[Hd Bor]"; [done|].
    iMod (llftl_bor_guarded_pers with "LFT Gκ G Hd") as "[G >%Hd]"; [done|].
    iModIntro. iApply step_fupdN_intro; [done|]. iApply bi.laterN_intro. iModIntro.
    iFrame "G". rewrite /= /view_leaf. iSplit; [by rewrite ?blk_rfn_wit|]. iExists bπl.
    iFrame "Bor". iPureIntro. destruct (blk_rfn x ζm q) as [x'|] eqn:Elr; [|done]. split.
    - intros π π'. apply (Hd [] I). intros ξ Hin. by apply elem_of_nil in Hin.
    - intros π. move: (Hsg π). by rewrite Ht.
  Qed.

  Lemma share_view_funiq_blocked' {𝔄} (ty: type 𝔄) α : share_view_fstmt (UniqBlocked ty α).
  Proof.
    intros iv κ m x ζm q bπ d g g' tid l G E ????.
    apply (share_view_funiq_blocked ty α iv κ m [] x ζm q bπ d g g' tid l G E); [done..|].
    apply segs_tree_nil.
  Qed.

  (** A shared-blocked leaf (at [α]): its sharing at [α] is taken out of the borrow and
      viewed at [κ ⊓ α]; its inheritance is not kept. *)
  Lemma share_view_fshrblk {𝔄} (ty: type 𝔄) α : share_view_fstmt (ShrBlocked (OfTy ty) α).
  Proof.
    iIntros (iv κ m x ζm q bπ d g g' tid l G E ????) "#LFT _ _ #Gκ #Incl G Bor".
    have ?: ↑Nllft ⊆ E by (trans lazyE; [rewrite /lazyE; solve_ndisj|done]).
    iDestruct (llftl_bor_iff _ _ (∃ fbs,
      ((⌜(∀ π, bπ π = bt_leaf fbs) ∧ length fbs = syn_vbsize x⌝ ∗ ⟨π, pbrel (vπ x π) fbs⟩) ∗
        (vbytes_xgrd (llft_alive α) (↑NllftG) 1 ty l x fbs ∗ ty.(ty_shr) α x d g tid)) ∗
      ([†α] ={lazyB}=∗ rofty_owned_at m ty x fbs d g tid l))%I
      with "[] Bor") as "Bor".
    { iIntros "!> !>". rewrite /= /bleaf /rshr_blocked_owned_b. iSplit.
      - iIntros "(%bπl & %Ht & %x' & %fbs & -> & _ & %Hb & [%Hl Ob] & A & B & D)". iExists fbs.
        iFrame. iPureIntro. split; [|done]. intros π. by rewrite Ht Hb.
      - iIntros "(%fbs & (([% %] & Ob) & A & B) & D)". iExists (λ _, fbs). iSplit; [done|].
        iExists x, fbs. iFrame. iPureIntro. split_and!; done. }
    iMod (llftl_bor_freeze with "LFT Bor") as (fbs) "Bor"; [done|].
    iMod (llftl_sep_split with "LFT Bor") as "[S _]"; [done|].
    iMod (llftl_sep_split with "LFT S") as "[_ S]"; [done|].
    iMod (llftl_bor_guarded_pers with "LFT Gκ G S") as "[G S]"; [done|].
    iModIntro. iApply step_fupdN_intro; [done|].
    rewrite (_: m + 2 * d + 3 = S (m + 2 * d + 2)); [|lia]. simpl. iNext.
    iDestruct "S" as "#(Gpt & Shr)". iApply bi.laterN_intro. iModIntro. iFrame "G".
    rewrite /view_leaf. iExists x. iSplit; [done|]. iSplit.
    { iApply (vbytes_grd_trans_r with "[] [Gpt]"); [iApply llftl_intersect_incl_r|].
      iApply (vbytes_xgrd_grd_mono with "Gpt"). lia. }
    iDestruct (ty_shr_lft_mono _ α (κ ⊓ α) _ 0 with "[] Shr") as "Shr'";
      [iApply llftl_intersect_incl_r|].
    iApply (ty_shr_depth_mono with "Shr'"); lia.
  Qed.

  Lemma share_view_leaf_sized {𝔄} (lt: lty 𝔄) :
    lty_leafb lt = true → syn_sized 𝔄 → ∀ iv m p r bπ d g tid l,
      ltype_obown true false true iv lt m p r bπ d g tid l ⊣⊢ ltype_obown true false false iv lt m p r bπ d g tid l.
  Proof.
    intros Hl Hs. have ?: Sized 𝔄 := Hs.
    destruct lt; try done; intros; simpl; try (shrblk_case; [|by apply shrblk_bnode_sized_b]);
      rewrite /bleaf; by setoid_rewrite rleaf_bown_sized.
  Qed.

  (** The same at a fat position (a shared-blocked place of [lty_ushapeb]). *)
  Lemma share_view_shrblk_fcpd {𝔄} (lt: lty 𝔄) α :
    lty_ofty lt = false → share_view_fstmt (ShrBlocked lt α).
  Proof.
    iIntros (Hn iv κ m x ζm q bπ d g g' tid l G E ????) "#LFT _ _ #Gκ #Incl G Bor".
    have ?: ↑Nllft ⊆ E by (trans lazyE; [rewrite /lazyE; solve_ndisj|done]).
    set r := lty_rfn (ShrBlocked lt α) x ζm q.
    iDestruct (llftl_bor_iff _ _ (shr_zsview α (lty_fold lt) r bπ d g tid l ∗
      (shrblk_facts (lty_ushapeb lt) r bπ ∗ ([†α] ={lazyB}=∗ ∃ d' g'', ⌜d' ≤ d ∧ g'' ≤ g⌝ ∗
        ltype_obown true false false iv lt m (lty_pat lt) r bπ d' g'' tid l)))%I with "[] Bor") as "Bor".
    { iIntros "!> !>". rewrite /= Hn /=. iSplit; iIntros "(A & B & C)"; iFrame. }
    iMod (llftl_sep_split with "LFT Bor") as "[S _]"; [done|].
    iMod (llftl_bor_guarded_pers with "LFT Gκ G S") as "[G S]"; [done|].
    iModIntro. iApply step_fupdN_intro; [done|].
    rewrite (_: m + 2 * d + 3 = S (m + 2 * d + 2)); [|lia]. simpl. iNext.
    iDestruct "S" as "#S". iApply bi.laterN_intro. iModIntro. iFrame "G".
    rewrite /= Hn /=. iApply (shr_sview_lft_mono with "[] [S]"); [iApply llftl_intersect_incl_r|].
    iApply (shr_sview_depth_mono with "[S]"); [done|done|]. by iApply shr_zsview_sview.
  Qed.

  Lemma share_view_ofty {𝔄} (ty: type 𝔄) : share_view_bstmt (OfTy ty).
  Proof.
    apply share_view_bstmt_len; [by intros ?|].
    iIntros (bk iv κ m segs x ζm q bπ d g g' tid l G E ??? Hl Hsg _) "#LFT _ _ W #Gκ #Incl G Bor".
    have ?: ↑Nllft ⊆ E by (trans lazyE; [rewrite /lazyE; solve_ndisj|done]).
    iDestruct (llftl_bor_iff _ _ (∃ fbs, (⌜∀ π, bπ π = bt_leaf fbs⌝ ∗
      ⌜syn_nocell 𝔄 → fbs_plain fbs⌝) ∗ (bkfrz bk ty l x fbs ∗ ▷^m ty.(ty_gho_own) x d g tid))
      with "[] Bor") as "Bor".
    { iIntros "!> !>". rewrite /= /bleaf /leaf_bownb /ofty_rel_bb /ofty_owned_atb. iSplit.
      - iIntros "(%bπl & %Ht & %x' & %fbs & -> & %Hb & B & Gh)". iExists fbs.
        iAssert ⌜syn_nocell 𝔄 → fbs_plain fbs⌝%I as %Hp.
        { iIntros (Hn). rewrite bkfrz_b bytes_frz_b_g. iDestruct "B" as "[_ Bg]".
          iDestruct (bytes_frz_g_nocell_plain with "Bg") as %Hp; [done|].
          iPureIntro. intros fb Hfb. by eapply Forall_forall. }
        iFrame. iPureIntro. split; [|done]. intros π. by rewrite Ht Hb.
      - iIntros "(%fbs & [% _] & B)". iExists (λ _, fbs). iSplit; [done|].
        iExists x, fbs. by iFrame. }
    iMod (llftl_bor_freeze with "LFT Bor") as (fbs) "Bor"; [done|].
    iMod (llftl_sep_split with "LFT Bor") as "[P Bor]"; [done|].
    iMod (llftl_bor_guarded_pers with "LFT Gκ G P") as "[G >[%Hb %Hp]]"; [done|].
    iMod (leaf_share_view_atb _ κ m segs with "LFT W Gκ Incl G Bor") as "Upd"; [done..|by rewrite ty_bsize_eq|].
    iModIntro. iApply (step_fupdN_nmono (m + d + 1)); [lia|].
    iApply (step_fupdN_wand with "Upd"). iIntros ">($ & $ & #Pb) !>".
    iApply (sv_bytes_mono κ _ _ _ _ _ _ 1 with "[] [Pb]"); [lia|iApply llftl_intersect_incl_l|].
    iApply (bytes_frz_sv with "Pb"); [intros π; by rewrite /= Hb|done].
  Qed.

  (** An exclusive leaf does not depend on the backend. *)
  Lemma share_view_uniq_blocked {𝔄} (ty: type 𝔄) α : share_view_bstmt (UniqBlocked ty α).
  Proof.
    apply share_view_stmt_bstmt; [right; split; [done|intros x k Hk; apply elem_of_seq; rewrite /lty_vsize /lty_size in Hk; simpl; lia]|].
    apply share_view_fstmt_sized; [done| |apply share_view_funiq_blocked].
    intros Hs. have ?: Sized 𝔄 := Hs. intros. simpl. rewrite /bleaf. by setoid_rewrite rleaf_bown_sized.
  Qed.

  (** A shared-blocked leaf at a backend: as [share_view_fshrblk] (its guard is that of its bytes
      in memory). *)
  Lemma share_view_shrblk {𝔄} (ty: type 𝔄) α : share_view_bstmt (ShrBlocked (OfTy ty) α).
  Proof.
    apply share_view_bstmt_len; [by intros ?|].
    iIntros (bk iv κ m segs x ζm q bπ d g g' tid l G E ??? Hl Hsg _) "#LFT #PROPH _ _ #Gκ #Incl G Bor".
    have ?: ↑Nllft ⊆ E by (trans lazyE; [rewrite /lazyE; solve_ndisj|done]).
    have ? : Sized 𝔄 by apply (ptr_valid_range_Sized l Hl).
    iDestruct (llftl_bor_iff _ _ (∃ fbs,
      ((⌜(∀ π, bπ π = bt_leaf fbs) ∧ (syn_sized 𝔄 ∧ length fbs = syn_bsize 𝔄)⌝ ∗
          ⟨π, pbrel (vπ x π) fbs⟩) ∗
        (bytes_xgrd (llft_alive α) (↑NllftG) 1 ty l x fbs ∗ ty.(ty_shr) α x d g tid)) ∗
      ([†α] ={lazyB}=∗ ofty_owned_atb bk m ty x fbs d g tid l))%I
      with "[] Bor") as "Bor".
    { iIntros "!> !>". rewrite /= /bleaf /leaf_bownb /shr_blocked_owned_bb. iSplit.
      - iIntros "(%bπl & %Ht & %x' & %fbs & -> & %Hb & [%Hl' Ob] & A & B & D)". iExists fbs.
        iFrame. iPureIntro. split; [|done]. intros π. by rewrite Ht Hb.
      - iIntros "(%fbs & (([% %] & Ob) & A & B) & D)". iExists (λ _, fbs). iSplit; [done|].
        iExists x, fbs. iFrame. rewrite /place_rfn_rel. iPureIntro. naive_solver. }
    iMod (llftl_bor_freeze with "LFT Bor") as (fbs) "Bor"; [done|].
    iMod (llftl_sep_split with "LFT Bor") as "[S _]"; [done|].
    iMod (llftl_sep_split with "LFT S") as "[P S]"; [done|].
    iMod (llftl_bor_guarded_pers with "LFT Gκ G P") as "[G >[%Hb #Obs]]"; [done|].
    iMod (proph_obs_sat with "PROPH Obs") as %[π0 Hπ0]; [solve_ndisj|].
    iMod (llftl_bor_guarded_pers with "LFT Gκ G S") as "[G S]"; [done|].
    iModIntro. iApply step_fupdN_intro; [done|].
    rewrite (_: m + 2 * d + 3 = S (m + 2 * d + 2)); [|lia]. simpl. iNext.
    iDestruct "S" as "#(Gpt & Shr)". iApply bi.laterN_intro. iModIntro. iFrame "G". iSplit.
    - rewrite /view_leaf. iExists x. iSplit; [done|]. iSplit.
      { iApply (vbytes_grd_trans_r with "[] [Gpt]"); [iApply llftl_intersect_incl_r|].
        rewrite -vbytes_xgrd_sized. iApply (vbytes_xgrd_grd_mono with "Gpt"). lia. }
      iDestruct (ty_shr_lft_mono _ α (κ ⊓ α) _ 0 with "[] Shr") as "Shr'";
        [iApply llftl_intersect_incl_r|].
      iApply (ty_shr_depth_mono with "Shr'"); lia.
    - iDestruct "Gpt" as "[_ Gpt]".
      iApply (sv_bytes_mono α _ _ _ _ _ _ 1 with "[] [Gpt]"); [lia|iApply llftl_intersect_incl_r|].
      iApply (bytes_frz_sv with "Gpt"); [intros π; by rewrite /= (proj1 Hb)|].
      intros Hn. by apply (pbrel_nocell_plain (vπ x π0)).
  Qed.

  (** A shared-blocked compound place: the shared view of its folded type at [α] (which its
      node keeps) is shared at [κ ⊓ α]; for a sized place, the guard of its bytes (those of its
      byte tree) gives its bytes. *)
  Lemma share_view_shrblk_cpd {𝔄} (lt: lty 𝔄) α :
    lty_ofty lt = false → share_view_bstmt (ShrBlocked lt α).
  Proof.
    intros Hn. apply share_view_bstmt_len; [by intros ?|].
    iIntros (bk iv κ m segs x ζm q bπ d g g' tid l G E ???? Hsg ?) "#LFT #PROPH _ _ #Gκ #Incl G Bor".
    have ?: ↑Nllft ⊆ E by (trans lazyE; [rewrite /lazyE; solve_ndisj|done]).
    set r := lty_rfn (ShrBlocked lt α) x ζm q.
    iDestruct (llftl_bor_iff _ _ (shr_zsview α (lty_fold lt) r bπ d g tid l ∗
      (shrblk_facts false r bπ ∗ ([†α] ={lazyB}=∗ ∃ d' g'', ⌜d' ≤ d ∧ g'' ≤ g⌝ ∗
        ltype_obownb bk true false false iv lt m (lty_pat lt) r bπ d' g'' tid l)))%I with "[] Bor") as "Bor".
    { iIntros "!> !>". rewrite /= Hn /=. iSplit; iIntros "(A & B & C)"; iFrame. }
    iMod (llftl_sep_split with "LFT Bor") as "[S Bf]"; [done|].
    iMod (llftl_sep_split with "LFT Bf") as "[Bf _]"; [done|].
    iMod (llftl_bor_guarded_pers with "LFT Gκ G Bf") as "[G >#(_ & _ & _ & Obs)]"; [done|].
    iMod (proph_obs_sat with "PROPH Obs") as %[π0 Hπ0]; [solve_ndisj|].
    iMod (llftl_bor_guarded_pers with "LFT Gκ G S") as "[G S]"; [done|].
    iModIntro. iApply step_fupdN_intro; [done|].
    rewrite (_: m + 2 * d + 3 = S (m + 2 * d + 2)); [|lia]. simpl. iNext.
    iDestruct "S" as "#S". iApply bi.laterN_intro. iModIntro. iFrame "G". iSplit.
    { rewrite /= Hn /=. iApply (shr_sview_lft_mono with "[] [S]"); [iApply llftl_intersect_incl_r|].
      iApply (shr_sview_depth_mono with "[S]"); [done|done|]. by iApply shr_zsview_sview. }
    destruct (syn_sized 𝔄) eqn:Hs; last first.
    { iApply sv_bytes_unknown. }
    have ? : Sized 𝔄 by rewrite /Sized Hs.
    iDestruct "S" as (y fbs Hy Hfb) "[_ Gx]". rewrite vbytes_xgrd_sized. iDestruct "Gx" as "[_ Gx]".
    iApply (sv_bytes_mono α _ _ _ _ _ _ 1 with "[] [Gx]"); [lia|iApply llftl_intersect_incl_r|].
    iApply (bytes_frz_sv with "Gx"); [intros π; by rewrite /= Hfb|].
    intros Hnc. apply (pbrel_nocell_plain (prfn_den r π0)); [done|]. by rewrite -(Hfb ltac:(done) π0).
  Qed.

  Lemma share_view_shr {𝔄} (lt: lty 𝔄) κ' : share_view_stmt (ShrLty lt κ').
  Proof.
    iIntros (bk iv κ m segs x ζm q bπ d g g' tid l G E ??? Hl Hsg) "#LFT _ _ W #Gκ #Incl G Bor".
    have ?: ↑Nllft ⊆ E by (trans lazyE; [rewrite /lazyE; solve_ndisj|done]).
    set ty := shr_ty κ' (lty_fold lt).
    iDestruct (llftl_bor_iff _ _ ((∃ fbs, ⌜∀ π, bπ π = bt_leaf fbs⌝ ∗
      (bkfrz bk ty l x fbs ∗ ▷^m ty.(ty_gho_own) x d g tid)) ∗
      ⌜lty_vin lt x.2⌝) with "[] Bor") as "Bor".
    { iIntros "!> !>". rewrite /= /bleaf /leaf_bownb /ofty_rel_bb /ofty_owned_atb. iSplit.
      - iIntros "[(%bπl & %Ht & %x' & %fbs & -> & %Hb & B) $]". iExists fbs. iFrame.
        iPureIntro. intros π. by rewrite Ht Hb.
      - iIntros "[(%fbs & % & B) $]". iExists (λ _, fbs). iSplit; [done|].
        iExists x, fbs. by iFrame. }
    iMod (llftl_sep_split with "LFT Bor") as "[Bor Bv]"; [done|].
    iMod (llftl_bor_guarded_pers with "LFT Gκ G Bv") as "[G >%Hv]"; [done|].
    iMod (llftl_bor_freeze with "LFT Bor") as (fbs) "Bor"; [done|].
    iMod (llftl_sep_split with "LFT Bor") as "[_ Bor]"; [done|].
    iMod (leaf_share_view_atb bk κ m segs ty with "LFT W Gκ Incl G Bor") as "Upd"; [done..|].
    iModIntro. iApply (step_fupdN_nmono (m + d + 1)); [lia|].
    iApply (step_fupdN_wand with "Upd"). iIntros ">($ & V & _) !>". by iFrame.
  Qed.

  (** A shared reference at a fat position (its node does not depend on the flag). *)
  Lemma share_view_fshr {𝔄} (lt: lty 𝔄) κ' : share_view_fstmt (ShrLty lt κ').
  Proof.
    iIntros (iv κ m x ζm q bπ d g g' tid l G E ??? Hv) "#LFT #PROPH #UNIQ #Gκ #Incl G Bor".
    rewrite (ltype_bown_nonleaf false (ShrLty lt κ')) //.
    iApply (share_view_shr lt κ' [] with "LFT PROPH UNIQ [] Gκ Incl G Bor");
      [done..| |apply segs_tree_nil|by iNext].
    rewrite lty_vsize_sized //; by eapply (ty_vvalid_vbsize (lty_fold (ShrLty lt κ'))).
  Qed.

End lty_share_view.

Section lty_share_view2.
  Context `{!typeG Σ}.

  (** The guard of the padding of a struct gives its plain bytes outside the fields. *)
  Lemma pad_sv κ l fs n bs (R: iProp Σ) g :
    (@[κ] &&{↑NllftG; g}&&> pad_own_at l fs n bs ∗ R) -∗
    sv_bytes_at κ (filter (λ k, in_field fs k) (seq 0 n)) true (λ _, inr <$> bs) n g l.
  Proof.
    iIntros "#G". iSplit.
    - iPureIntro. split; [done|]. intros _ k fb _ _ Hk. simpl in Hk.
      apply list_lookup_fmap_Some in Hk as (b & _ & ->). by eexists.
    - iIntros "!>" (k fb Hk Hx Hfb). simpl in Hfb.
      apply list_lookup_fmap_Some in Hfb as (b & Hb & ->).
      have Hnf : ¬ in_field fs k.
      { intros Hf. apply Hx, elem_of_list_filter. split; [done|]. apply elem_of_seq. lia. }
      iDestruct (guards_weaken_rhs_sep_l with "G") as "G'".
      iApply (guards_weaken_rhs_wand with "G'"). iIntros "!> [% P]".
      iDestruct (big_sepL_lookup_acc with "P") as "[B P]"; [exact Hb|].
      rewrite decide_False //. iFrame "B". iIntros "B". iSplit; [done|]. by iApply "P".
  Qed.

  Lemma sv_bytes_at_proph κ X nc (bπ bπ': proph (list fbyte)) n g l :
    (∀ π, bπ' π = bπ π) → sv_bytes_at κ X nc bπ n g l -∗ sv_bytes_at κ X nc bπ' n g l.
  Proof.
    iIntros (Hb) "[[%H1 %H2] #G]". rewrite /sv_bytes_at (Hb inhabitant). iSplit.
    - iPureIntro. split; [intros π k ??; rewrite !Hb; by apply H1|done].
    - done.
  Qed.

  Local Lemma forallb_nocell_lookup (𝔄l: syn_typel) (j: fin (length 𝔄l)) :
    forallb syn_nocell 𝔄l → syn_nocell (𝔄l !!ₗ j).
  Proof.
    intros H. apply Is_true_eq_true in H. apply Is_true_eq_left.
    apply (proj1 (forallb_forall _ _) H). apply elem_of_list_In.
    apply (elem_of_list_lookup_2 _ (fin_to_nat j)). apply llookup_lookup.
  Qed.

  Lemma foldr_inter_incl κ (κs: list lft) i κ' :
    κs !! i = Some κ' → ⊢ κ ⊓ foldr (λ κ κ', κ ⊓ κ') static κs ⊑ κ ⊓ κ'.
  Proof.
    revert i. induction κs as [|κ0 κs IH]; intros [|i] Hi; simpl in Hi; try done.
    - injection Hi as <-. iApply lft_incl_inter_mono_l.
    - iApply llftl_incl_trans; [iApply lft_incl_inter_mono_r|]. by iApply IH.
  Qed.

  Lemma ults_blft_incl {𝔄l} κ (lts: hlist (λ 𝔅, option (lty 𝔅)) 𝔄l) j lt :
    lts +!! j = Some lt → ⊢ κ ⊓ ults_blft lts ⊑ κ ⊓ lty_blft lt.
  Proof.
    intros Hj. rewrite /ults_blft. iApply (foldr_inter_incl _ _ (fin_to_nat j)).
    by rewrite hcmap_lookup Hj.
  Qed.

  (** The bytes of the fields [lts] of a struct at the offsets [offsets] ([sv_bytes] and the
      length of the byte state of each field). *)
  Fixpoint fields_sv {𝔄l} (κ: lft) (g: nat) (offsets: list nat) (lts: hlist lty 𝔄l) {struct lts} :
      plist (~~) 𝔄l → list (proph btree) → thin_ptr → iProp Σ :=
    match lts in hlist _ 𝔄l return plist (~~) 𝔄l → list (proph btree) → thin_ptr → iProp Σ with
    | +[] => λ _ bπs _, ⌜bπs = []⌝
    | lt +:: lts' => λ xs bπs l,
        match offsets, bπs with
        | o :: offsets', bπ :: bπs' => lty_sv κ g lt (phd xs) bπ (l +ₗ o) ∗
            fields_sv κ g offsets' lts' (ptl xs) bπs' l
        | _, _ => False
        end
    end%I.

  Global Instance fields_sv_persistent {𝔄l} κ g offsets (lts: hlist lty 𝔄l) xs bπs l :
    Persistent (fields_sv κ g offsets lts xs bπs l).
  Proof.
    induction lts as [|𝔅 𝔅l lt lts IH] in offsets, xs, bπs |- *; [apply _|].
    destruct offsets, bπs; apply _.
  Qed.

  (** The bytes of a struct: its fields inserted into its padding [base] (whose bytes are
      known outside [Xb]). *)
  Lemma fields_sv_fill {𝔄l} κ g (lts: hlist lty 𝔄l) offsets xs bπs l n Xb (base: list fbyte) :
    length base = n → Forall (λ f, f.1 + mty_size f.2 ≤ n)%nat (zip offsets (syn_mty <$> 𝔄l)) →
    foldr andb true (hcmap (λ 𝔅 lt, syn_sized 𝔅 && lty_vknown lt) lts) →
    sv_bytes_at κ Xb true (λ _, base) n g l -∗ fields_sv κ g offsets lts xs bπs l -∗
    ∃ X, ⌜∀ k, k ∈ X → k < n →
        (k ∈ Xb ∧ ∀ j o m, offsets !! j = Some o → (syn_mty <$> 𝔄l) !! j = Some m →
          ¬ (o ≤ k < o + mty_size m)%nat) ∨
        k ∈ concat (zip_with (λ o ks, (λ k, o + k)%nat <$> ks) offsets
          (hcmap (λ _ lt, lty_excl lt) lts))⌝ ∗
      sv_bytes_at (κ ⊓ foldr (λ κ κ', κ ⊓ κ') static (hcmap (λ _ lt, lty_blft lt) lts)) X
        (forallb syn_nocell 𝔄l)
        (λ π, fill_fields (zip offsets (bt_bytes <$> ((λ tπ, tπ π) <$> bπs))) base) n g l.
  Proof.
    intros Hb. induction lts as [|𝔅 𝔅l lt lts IH] in offsets, xs, bπs |- *; intros Hfit Hv.
    - iIntros "#B ->". iExists Xb. iSplit.
      { iPureIntro. intros k Hk _. left. split; [done|]. intros j o m _ Hm. by rewrite lookup_nil in Hm. }
      iApply (sv_bytes_at_proph _ _ _ (λ _, base)); [intros π; by rewrite /= zip_with_nil_r|].
      iApply (sv_bytes_at_mono with "[] B"); [done|]. iApply llftl_intersect_incl_l.
    - destruct offsets as [|o offsets], bπs as [|bπ bπs]; [by iIntros "_ []"..|].
      iIntros "#B [[(%Xf & %Hnu & #Sf) %Hlf] #Fs]". simpl in Hfit, Hv.
      apply Forall_cons in Hfit as [Ho Hfit]. apply andb_prop_elim in Hv as [Hv1 Hv].
      apply andb_prop_elim in Hv1 as [Hs Hv1]. iEval (rewrite syn_nocellv_sized //) in "Sf".
      iDestruct (IH with "B Fs") as (Xa HXa) "#Sa"; [done|done|].
      have Hm : lty_vsize lt (phd xs) = syn_bsize 𝔅 by rewrite lty_vsize_sized.
      rewrite Hm in Hlf Hnu. specialize (Hlf (or_introl Hs)). specialize (Hnu Hv1). iEval (rewrite Hm) in "Sf".
      iExists (xins o (syn_bsize 𝔅) Xa Xf). iSplit.
      + iPureIntro. intros k Hk Hn. apply elem_of_app in Hk as [Hk|Hk].
        * apply elem_of_list_filter in Hk as [Hr Hk].
          destruct (HXa k Hk Hn) as [[Hb' Hj]|Hv']; [left|right].
          -- split; [done|]. intros [|j] o' m' Ho' Hm'; simpl in Ho', Hm'.
             ++ injection Ho' as <-. injection Hm' as <-. done.
             ++ by apply (Hj j o' m').
          -- simpl. apply elem_of_app. by right.
        * apply elem_of_list_fmap in Hk as (k' & -> & Hk'). apply elem_of_list_filter in Hk' as [Hk' Hx].
          right. simpl. apply elem_of_app. left. apply elem_of_list_fmap. exists k'.
          split; [done|]. by apply Hnu.
      + iApply (sv_bytes_at_insert _ (κ ⊓ foldr (λ κ κ', κ ⊓ κ') static (hcmap (λ _ lt, lty_blft lt) lts))
          (κ ⊓ lty_blft lt) with "[] [] Sa Sf").
        * done.
        * intros π. by rewrite length_fill_fields.
        * done.
        * iApply lft_incl_inter_mono_r.
        * iApply lft_incl_inter_mono_l.
  Qed.

  (** A pure fact of the contents of a borrow, as a borrow of its own. *)
  Lemma bor_pure_extract κ P (φ: Prop) E : ↑Nllft ⊆ E → (P ⊢ ⌜φ⌝) →
    llft_ctx -∗ &{κ} P ={E}=∗ &{κ} P ∗ &{κ} ⌜φ⌝.
  Proof.
    iIntros (? HP) "#LFT Bor".
    iDestruct (llftl_bor_iff _ _ (P ∗ ⌜φ⌝) with "[] Bor") as "Bor".
    { iIntros "!> !>". iSplit; [|by iIntros "[$ _]"]. iIntros "P".
      iDestruct (bi.persistent_entails_r _ _ HP with "P") as "[$ %]". done. }
    by iApply (llftl_sep_split with "LFT Bor").
  Qed.

  Lemma share_view_own {𝔄} n (lt: lty 𝔄) :
    lty_pmok lt → share_view_fstmt lt → share_view_bstmt (OwnPtrLty n lt).
  Proof.
    intros Hpmok IH. apply share_view_bstmt_len; [by intros ?|].
    iIntros (bk iv κ m segs x ζm q bπ d g g' tid l G E ???? Hsg _) "#LFT #PROPH #UNIQ W #Gκ #Incl G Bor".
    have ?: ↑Nllft ⊆ E by (trans lazyE; [rewrite /lazyE; solve_ndisj|done]).
    destruct x as [[l' bs] x]. rewrite /= /own_bnodeb.
    iMod (llftl_bor_freeze with "LFT Bor") as (tπ') "Bor"; [done|].
    iMod (llftl_sep_split with "LFT Bor") as "[Pt Bor]"; [done|].
    rewrite /ptr_bcellb.
    iMod (llftl_bor_freeze with "LFT Pt") as (bsp) "Pt"; [done|].
    iMod (llftl_sep_split with "LFT Pt") as "[Pp Pt]"; [done|].
    iMod (llftl_bor_guarded_pers with "LFT Gκ G Pp") as "[G >%Hbp]"; [done|].
    iMod (llftl_bor_guard with "LFT Pt") as "#Gp"; [done|].
    iMod (llftl_sep_split with "LFT Bor") as "[Bv Bor]"; [done|].
    iMod (llftl_bor_guarded_pers with "LFT Gκ G Bv") as "[G >%Hv']"; [done|].
    iMod (llftl_sep_split with "LFT Bor") as "[Bvp Bor]"; [done|].
    iMod (llftl_bor_guarded_pers with "LFT Gκ G Bvp") as "[G >#Vp]"; [done|].
    iMod (llftl_sep_split with "LFT Bor") as "[Bd Bor]"; [done|].
    iMod (llftl_bor_guarded_pers with "LFT Gκ G Bd") as "[G >%Hd]"; [done|].
    iMod (llftl_sep_split with "LFT Bor") as "[_ Bor]"; [done|].
    iMod (llftl_sep_split with "LFT Bor") as "[Bb Bor]"; [done|].
    iMod (llftl_bor_guarded_pers with "LFT Gκ G Bb") as "[G >%Hbb]"; [done|].
    iMod (llftl_sep_split with "LFT Bor") as "[_ Bor]"; [done|].
    have Hpm : syn_pmeta (prfn_wit (lty_rfn lt x ζm (false :: q))) = syn_pmeta x.
    { change (prfn_pmeta (lty_rfn lt x ζm (false :: q)) = syn_pmeta x). by apply lty_rfn_pmeta. }
    (* The bytes recorded in the box have the size of the pointee (those of its byte tree). *)
    iMod (bor_pure_extract _ _ (∀ π, length (bt_bytes (tπ' π)) = syn_vbsize x) with "LFT Bor")
      as "[Bor Bl]"; [done| |].
    { iIntros "B". iDestruct (ltype_bown_len with "B") as %Hl; [exact (proj1 Hv')|].
      iPureIntro. intros π. rewrite Hl. by apply syn_vbsize_pmeta, Hpm. }
    iMod (llftl_bor_guarded_pers with "LFT Gκ G Bl") as "[G >%Hlt]"; [done|].
    have Hbl : length bs = syn_vbsize x.
    { by rewrite -(Hlt inhabitant) Hbb prfn_breg_length. }
    rewrite (oroot_ok_pmeta l' x) // in Hv'.
    iMod (IH false κ (m + 1) x ζm (false :: q) tπ' (pred d) g g' tid l' G E _ H0 H1
      (oroot_ok_ty_vvalid _ _ _ Hv') with "LFT PROPH UNIQ Gκ Incl G Bor") as "Upd".
    iModIntro. iApply (step_fupdN_nmono ((m + 1) + 2 * pred d + 3)); [lia|].
    iApply (step_fupdN_later_wand with "W"); [lia|].
    iApply (step_fupdN_wand with "Upd"). iIntros ">[$ V] #W !>". iSplitL "V".
    { iFrame "V Vp". iSplit; [|iPureIntro; split_and!; [done|by rewrite (oroot_ok_pmeta l' x _ Hpm)|]].
      { by iApply (ptr_vcell_grd_view with "W Gp"). }
      by rewrite Hbl -(syn_vbsize_pmeta _ _ Hpm). }
    (* The bytes of the pointer. *)
    iDestruct (ptr_vcell_atb_grd with "W Gp") as "Gp'"; [solve_ndisj|].
    iApply (sv_bytes_mono κ _ _ _ _ _ _ 1 with "[] [Gp']"); [lia|iApply llftl_intersect_incl_l|].
    iExists []. iSplit; [iPureIntro; intros _ k Hk; set_solver|]. iSplit.
    - iPureIntro. split; [intros π k _ _; by rewrite /= !Hbp|].
      intros _ k fb _ _. rewrite /= Hbp /=. intros Hk.
      apply list_lookup_fmap_Some in Hk as (b & _ & ->). by eexists.
    - iIntros "!>" (k fb _ _ Hk). rewrite /= Hbp /= in Hk.
      iApply gfbytes_grd_gfb; [exact Hk|]. rewrite gfbytes_bytes /ptr_vcell_at.
      by iApply guards_weaken_rhs_sep_l.
  Qed.

  (** The fields at the offsets [offsets] are at valid locations. *)
  Fixpoint fields_valid {𝔄l} (offsets: list nat) (lts: hlist lty 𝔄l) (l: thin_ptr) {struct lts} : Prop :=
    match lts with
    | +[] => True
    | lt +:: lts' =>
        match offsets with
        | o :: offsets' => ptr_valid_range (l +ₗ o) (lty_size lt) ∧ fields_valid offsets' lts' l
        | [] => True
        end
    end.

  Lemma fields_valid_bounds {𝔄l} (lts: hlist lty 𝔄l) offsets l n :
    ptr_valid_range l n →
    Forall (λ f, f.1 + mty_size f.2 ≤ n)%nat (zip offsets (syn_mty <$> 𝔄l)) →
    fields_valid offsets lts l.
  Proof.
    intros Hl. revert offsets. induction lts as [|𝔅 𝔅l lt lts IH]; intros offsets Hb; [done|].
    destruct offsets as [|o offsets]; simpl; [done|]. simpl in Hb. apply Forall_cons in Hb as [Ho Hb].
    split; [|by apply IH]. by eapply ptr_valid_range_shift.
  Qed.

  Lemma struct_fields_valid {𝔄l} L (lts: hlist lty 𝔄l) l :
    ptr_valid_range l (struct_size L 𝔄l) → fields_valid (struct_offsets L 𝔄l) lts l.
  Proof. intros. eapply fields_valid_bounds; [done|]. apply struct_fields_bounds. Qed.

  (** The fields at the offsets [offsets] are at valid locations for their sizes at their values
      ([lty_vsize]: the tail of a struct with an unsized tail at its length). *)
  Fixpoint fields_vvalid {𝔄l} (offsets: list nat) (lts: hlist lty 𝔄l) {struct lts} :
      plist (~~) 𝔄l → thin_ptr → Prop :=
    match lts in hlist _ 𝔄l return plist (~~) 𝔄l → thin_ptr → Prop with
    | +[] => λ _ _, True
    | lt +:: lts' => λ xs l,
        match offsets with
        | o :: offsets' => ptr_valid_range (l +ₗ o) (lty_vsize lt (phd xs)) ∧
            fields_vvalid offsets' lts' (ptl xs) l
        | [] => True
        end
    end.

  Lemma fields_valid_vvalid {𝔄l} (lts: hlist lty 𝔄l) offsets xs l :
    fields_valid offsets lts l → fields_vvalid offsets lts xs l.
  Proof.
    induction lts as [|𝔅 𝔅l lt lts IH] in offsets, xs |- *; [done|].
    destruct offsets as [|o offsets]; [done|]. intros [Ho Hv]. split; [by apply ptr_valid_range_vsize|].
    by apply IH.
  Qed.

  (** The segments over the fields of a struct, at their offsets. *)
  Definition fields_segs (segs: byte_segments) (offsets: list nat) (bπs: list (proph btree))
      (l: thin_ptr) : Prop :=
    ∀ j (o: nat) tπ, offsets !! j = Some o → bπs !! j = Some tπ → segs_tree segs (l +ₗ o) tπ.

  Lemma segs_tree_struct segs l bπ Lay 𝔄l (tπs: list (proph btree)) (bs: list abyte) :
    segs_tree segs l bπ → (∀ π, bπ π = struct_tree (struct_offsets Lay 𝔄l) tπs bs π) →
    length bs = struct_size Lay 𝔄l →
    (∀ π, Forall2 (λ 𝔄 tπ, length (bt_bytes (tπ π)) = syn_bsize 𝔄) 𝔄l tπs) →
    fields_segs segs (struct_offsets Lay 𝔄l) tπs l.
  Proof.
    intros Hs Ht Hbs Hl j o tπ Ho Hj. apply (segs_tree_slice _ _ _ _ _ Hs). intros π.
    destruct (Forall2_lookup_r _ _ _ _ _ (Hl π) Hj) as (𝔅 & H𝔅 & _).
    exists (syn_bsize 𝔅).
    have Hl' : Forall2 (λ 𝔄 t, length (bt_bytes t) = syn_bsize 𝔄) 𝔄l ((λ tπ, tπ π) <$> tπs).
    { apply Forall2_fmap_r. apply (Forall2_impl _ _ _ _ (Hl π)). naive_solver. }
    have E := tslice_struct_fill Lay 𝔄l ((λ tπ, tπ π) <$> tπs) bs j 𝔅 o (tπ π) Hbs Hl' H𝔅 Ho
      ltac:(by rewrite list_lookup_fmap Hj).
    move: (f_equal bt_bytes E). rewrite /tslice /bt_slice /bt_norm /=. intros E'.
    by rewrite Ht /struct_tree E'.
  Qed.

  (** The byte states of the fields of a struct of sized fields have their sizes. *)
  Lemma fields_bnode_trees_len {iv: bool} {𝔄l} bk (lts: hlist lty 𝔄l) m offsets ζm q j xs bπs
      d g tid l :
    fields_valid offsets lts l →
    fields_bnode offsets (hmap (λ _ lt, ltype_obownb bk true false false iv lt m) lts)
      (hcmap (λ _ lt, lty_pat lt) lts) (fields_rfn ζm q lts j xs) bπs d g tid l ⊢
    ⌜∀ π, Forall2 (λ 𝔄 tπ, length (bt_bytes (tπ π)) = syn_bsize 𝔄) 𝔄l bπs⌝.
  Proof.
    revert offsets j xs bπs. induction lts as [|𝔅 𝔅l lt lts IH]; intros offsets j xs bπs Hv; simpl.
    - iIntros (->). iPureIntro. intros π. constructor.
    - destruct offsets as [|o offsets], bπs as [|bπ bπs]; [by iIntros "[]"..|].
      destruct xs as [x xs]. destruct Hv as [Hv1 Hv2].
      have Hs1 : syn_sized 𝔅 by apply (ptr_valid_range_Sized (l +ₗ o)).
      iIntros "[B Bs]". iDestruct (ltype_bown_len with "B") as %H1.
      { by rewrite syn_vbsize_sized. }
      iDestruct (IH with "Bs") as %H2; [done..|]. iPureIntro. intros π. constructor; [|done].
      by rewrite H1 syn_vbsize_sized.
  Qed.

  Local Lemma fields_share_view {iv: bool} {𝔄l} bk (lts: hlist lty 𝔄l) κ m segs xs ζm q j offsets bπs d g g' tid l G E :
    HForall (λ _ lt, share_view_stmt lt) lts → Timeless G → lazyE ⊆ E → g ≤ g' →
    fields_vvalid offsets lts xs l → fields_segs segs offsets bπs l →
    ⊢ llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ ▷ bk_wf bk -∗ (G &&{↑NllftG}&&> @[κ]) -∗
      κ ⊑ lft_intersect_list (tyl_lfts (hmap (λ _ lt, lty_fold lt) lts)) -∗ G -∗
      &{κ} (fields_bnode offsets (hmap (λ _ lt, ltype_obownb bk true false false iv lt m) lts)
        (hcmap (λ _ lt, lty_pat lt) lts) (fields_rfn ζm q lts j xs) bπs d g tid l) ={E}=∗
        |={E}▷=>^(m + 2 * d + 3) |={E}=>
          G ∗ fields_node offsets (hmap (λ _ lt, lty_view lt κ m segs) lts)
            (hcmap (λ _ lt, lty_pat lt) lts) (fields_rfn ζm q lts j xs) d g' tid l.
  Proof.
    intros Hall. induction Hall as [|𝔅 𝔅l lt lts Hlt _ IH] in G, offsets, xs, j, bπs |- *;
      intros ???? Hfs.
    - iIntros "_ _ _ _ _ _ G _". iModIntro. iApply step_fupdN_intro; [done|].
      iApply bi.laterN_intro. iModIntro. by iFrame.
    - have ?: ↑Nllft ⊆ E by (trans lazyE; [rewrite /lazyE; solve_ndisj|done]).
      destruct offsets as [|o offsets], bπs as [|bπ bπs];
        try (iIntros "#LFT _ _ _ #Gκ _ G Bor";
             iMod (llftl_bor_acc_guarded with "LFT Bor Gκ G") as "[>[] _]"; done).
      destruct xs as [x xs]. match goal with H : fields_vvalid _ _ _ _ |- _ => destruct H end.
      iIntros "#LFT #PROPH #UNIQ #W #Gκ #Incl G Bor".
      iMod (llftl_sep_split with "LFT Bor") as "[B1 B2]"; [done|].
      iAssert (κ ⊑ ty_lft (lty_fold lt))%I as "#Incl1".
      { iApply (llftl_incl_trans with "Incl"). rewrite /= lft_intersect_list_app.
        iApply llftl_intersect_incl_l. }
      iAssert (κ ⊑ lft_intersect_list (tyl_lfts (hmap (λ _ lt, lty_fold lt) lts)))%I
        as "#Incl2".
      { iApply (llftl_incl_trans with "Incl"). rewrite /= lft_intersect_list_app.
        iApply llftl_intersect_incl_r. }
      iMod (share_par E κ G (m + 2 * d + 3) with "Gκ G [B1] [B2]") as "Upd";
        [trans lazyE; [apply lazyE_NllftG|done]|..].
      { iIntros (Hh ?) "#Hκ Hh".
        iApply (Hlt with "LFT PROPH UNIQ W Hκ Incl1 Hh B1"); [done..|]. by apply (Hfs 0%nat). }
      { iIntros (Hh ?) "#Hκ Hh". iApply (IH with "LFT PROPH UNIQ W Hκ Incl2 Hh B2"); [done..|].
        intros j' o' tπ' ??. by apply (Hfs (S j')). }
      iModIntro. iApply (step_fupdN_wand with "Upd"). iIntros ">[$ [V1 V2]] !>". iFrame.
  Qed.

  Local Lemma fields_bshare_view {iv: bool} {𝔄l} bk (lts: hlist lty 𝔄l) κ m segs xs ζm q j offsets bπs d g g' tid l G E :
    HForall (λ _ lt, share_view_bstmt lt) lts → Timeless G → lazyE ⊆ E → g ≤ g' →
    fields_vvalid offsets lts xs l → fields_segs segs offsets bπs l →
    ⊢ llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ ▷ bk_wf bk -∗ (G &&{↑NllftG}&&> @[κ]) -∗
      κ ⊑ lft_intersect_list (tyl_lfts (hmap (λ _ lt, lty_fold lt) lts)) -∗ G -∗
      &{κ} (fields_bnode offsets (hmap (λ _ lt, ltype_obownb bk true false false iv lt m) lts)
        (hcmap (λ _ lt, lty_pat lt) lts) (fields_rfn ζm q lts j xs) bπs d g tid l) ={E}=∗
        |={E}▷=>^(m + 2 * d + 3) |={E}=>
          G ∗ fields_node offsets (hmap (λ _ lt, lty_view lt κ m segs) lts)
            (hcmap (λ _ lt, lty_pat lt) lts) (fields_rfn ζm q lts j xs) d g' tid l ∗
          fields_sv κ (g' + 1) offsets lts xs bπs l.
  Proof.
    intros Hall. induction Hall as [|𝔅 𝔅l lt lts Hlt _ IH] in G, offsets, xs, j, bπs |- *;
      intros ???? Hfs.
    - iIntros "#LFT _ _ _ #Gκ _ G Bor".
      have ?: ↑Nllft ⊆ E by (trans lazyE; [rewrite /lazyE; solve_ndisj|done]).
      iMod (llftl_bor_guarded_pers with "LFT Gκ G Bor") as "[G >%Hb]"; [done|].
      iModIntro. iApply step_fupdN_intro; [done|].
      iApply bi.laterN_intro. iModIntro. by iFrame.
    - have ?: ↑Nllft ⊆ E by (trans lazyE; [rewrite /lazyE; solve_ndisj|done]).
      destruct offsets as [|o offsets], bπs as [|bπ bπs];
        try (iIntros "#LFT _ _ _ #Gκ _ G Bor";
             iMod (llftl_bor_acc_guarded with "LFT Bor Gκ G") as "[>[] _]"; done).
      destruct xs as [x xs]. match goal with H : fields_vvalid _ _ _ _ |- _ => destruct H end.
      iIntros "#LFT #PROPH #UNIQ #W #Gκ #Incl G Bor".
      iMod (llftl_sep_split with "LFT Bor") as "[B1 B2]"; [done|].
      iAssert (κ ⊑ ty_lft (lty_fold lt))%I as "#Incl1".
      { iApply (llftl_incl_trans with "Incl"). rewrite /= lft_intersect_list_app.
        iApply llftl_intersect_incl_l. }
      iAssert (κ ⊑ lft_intersect_list (tyl_lfts (hmap (λ _ lt, lty_fold lt) lts)))%I
        as "#Incl2".
      { iApply (llftl_incl_trans with "Incl"). rewrite /= lft_intersect_list_app.
        iApply llftl_intersect_incl_r. }
      iMod (share_par E κ G (m + 2 * d + 3) with "Gκ G [B1] [B2]") as "Upd";
        [trans lazyE; [apply lazyE_NllftG|done]|..].
      { iIntros (Hh ?) "#Hκ Hh".
        iApply (Hlt with "LFT PROPH UNIQ W Hκ Incl1 Hh B1"); [done..|]. by apply (Hfs 0%nat). }
      { iIntros (Hh ?) "#Hκ Hh". iApply (IH with "LFT PROPH UNIQ W Hκ Incl2 Hh B2"); [done..|].
        intros j' o' tπ' ??. by apply (Hfs (S j')). }
      iModIntro. iApply (step_fupdN_wand with "Upd"). iIntros ">[$ [[V1 #S1] [V2 #S2]]] !>". iFrame "V1 V2 S1 S2".
  Qed.

  Lemma share_view_struct {𝔄l} Lay (lts: hlist lty 𝔄l) :
    HForall (λ _ lt, share_view_bstmt lt) lts → share_view_bstmt (StructLty Lay lts).
  Proof.
    intros Hall. apply share_view_bstmt_len; [by intros ?|].
    iIntros (bk iv κ m segs x ζm q bπ d g g' tid l G E ??? Hl Hsg Hlen) "#LFT #PROPH #UNIQ #W #Gκ #Incl G Bor".
    have ?: ↑Nllft ⊆ E by (trans lazyE; [rewrite /lazyE; solve_ndisj|done]).
    have Hsz : Sized (structₛ Lay 𝔄l) by apply (ptr_valid_range_Sized l Hl).
    rewrite lty_rfn_struct /= /struct_bnodeb
      (hmap_lastb_const (λ _ lt, ltype_obownb bk true false false iv lt m)).
    iMod (llftl_bor_freeze with "LFT Bor") as (bπs) "Bor"; [done|].
    iMod (llftl_bor_freeze with "LFT Bor") as (bs) "Bor"; [done|].
    iMod (llftl_sep_split with "LFT Bor") as "[Hb Bor]"; [done|].
    iMod (llftl_bor_guarded_pers with "LFT Gκ G Hb") as "[G >%Hb]"; [done|].
    iMod (llftl_sep_split with "LFT Bor") as "[Bor Pad]"; [done|].
    iMod (llftl_bor_guard with "LFT Pad") as "#Pad"; [done|].
    iMod (bor_pure_get _ _ _ _ (∀ π, Forall2 (λ 𝔄 tπ, length (bt_bytes (tπ π)) = syn_bsize 𝔄) 𝔄l bπs)
      with "LFT Gκ G Bor") as "(G & Bor & #Hfl)";
      [done|by apply fields_bnode_trees_len, struct_fields_valid|].
    iDestruct "Hfl" as %Hfl.
    have Hbs0 : length bs = struct_size Lay 𝔄l.
    { have Hl0 := Hlen Hsz (@inhabitant proph_asn proph_asn_inhabited).
      rewrite (Hb (@inhabitant proph_asn proph_asn_inhabited)) /struct_tree /bt_fill /= in Hl0.
      rewrite length_fill_fields length_fmap in Hl0. rewrite Hl0. simpl.
      by rewrite /lty_size syn_bsize_struct. }
    iEval (rewrite fields_ty_lfts) in "Incl".
    iMod (fields_bshare_view with "LFT PROPH UNIQ W Gκ Incl G Bor") as "Upd";
      [done..|by apply fields_valid_vvalid, struct_fields_valid|by eapply segs_tree_struct|].
    iModIntro. iApply (step_fupdN_later_wand with "W"); [lia|].
    iApply (step_fupdN_wand with "Upd"). iIntros ">($ & V & #Fs) #W' !>".
    iDestruct (struct_vpad_atb_grd with "W' Pad") as "#Pad'"; [solve_ndisj|].
    iSplitL "V".
    { rewrite /view_struct. iFrame "V". iExists bs. by iApply (lguards_weaken_later _ _ _ 1); [lia|]. }
    destruct (foldr andb true ((λ 𝔅 lt, syn_sized 𝔅 && lty_vknown lt) +c<$> lts)) eqn:Hv; last first.
    { iApply sv_bytes_unknown. }
    have Hn : lty_size (StructLty Lay lts) = struct_size Lay 𝔄l by rewrite /lty_size syn_bsize_struct.
    rewrite Hn. set n := struct_size Lay 𝔄l.
    have Hbs : length bs = n.
    { have Hl0 := Hlen Hsz (@inhabitant proph_asn proph_asn_inhabited).
      rewrite (Hb (@inhabitant proph_asn proph_asn_inhabited)) /struct_tree /bt_fill /= in Hl0.
      rewrite length_fill_fields length_fmap in Hl0. rewrite Hl0. simpl. by rewrite Hn. }
    iDestruct (pad_sv _ _ _ _ _ _ (g' + 1) with "[Pad']") as "Sb".
    { iApply (lguards_weaken_later _ _ _ 1); [lia|]. rewrite /struct_vpad_at. iApply "Pad'". }
    iDestruct (fields_sv_fill with "Sb Fs") as (X HX) "Sx";
      [by rewrite length_fmap Hbs|apply struct_fields_bounds|by rewrite Hv|].
    iExists X. iSplit.
    - iPureIntro. intros _ k Hk1 Hk2. destruct (HX k Hk1 Hk2) as [[Hf Hj]|?]; [|done].
      exfalso. apply elem_of_list_filter in Hf as [(f & Hf & Hr) _].
      apply elem_of_list_lookup in Hf as [j Hf]. rewrite /struct_fields in Hf.
      apply lookup_zip_with_Some in Hf as (o & mt & -> & Ho & Hmt). by apply (Hj j o mt).
    - iApply (sv_bytes_at_proph with "Sx"). intros π. by rewrite Hb.
  Qed.

  (** The head fields of a struct with a slice tail are at valid locations for their sizes. *)
  Lemma tstruct_head_vvalid {𝔄lb 𝔅} Lay (lb: hlist lty 𝔄lb)
      (x: ~~(gstructₛ Lay true (𝔄lb ++ [sliceₛ 𝔅]))) l :
    ptr_valid_range l (syn_vbsize x) →
    fields_vvalid (take (length 𝔄lb) (struct_goffsets Lay true (𝔄lb ++ [sliceₛ 𝔅]) PMThin)) lb (psepl x) l.
  Proof.
    intros Hl. have Hb := tstruct_fields_vbound Lay 𝔄lb (sliceₛ 𝔅) x.
    have Hlen : length (struct_hlay Lay (syn_mty <$> 𝔄lb)).(sl_offsets) = length 𝔄lb.
    { destruct (struct_hlay_wf Lay (syn_mty <$> 𝔄lb) (syn_mty_wf_list _)) as [Hl' _].
      by rewrite Hl' length_fmap. }
    change (struct_goffsets Lay true (𝔄lb ++ [sliceₛ 𝔅]) PMThin) with (tstruct_goffsets Lay (𝔄lb ++ [sliceₛ 𝔅]) PMThin).
    rewrite tstruct_goffsets_snoc ?tail_align_slice in Hb. rewrite tstruct_goffsets_snoc ?tail_align_slice.
    rewrite take_app_length' //. apply fields_valid_vvalid.
    eapply fields_valid_bounds; [exact Hl|].
    move: Hb. rewrite zip_with_app; [|by rewrite length_fmap]. rewrite Forall_app. by intros [? _].
  Qed.

  Lemma tstruct_tail_goffsets {𝔄lb 𝔅} Lay pm :
    drop (length 𝔄lb) (struct_goffsets Lay true (𝔄lb ++ [sliceₛ 𝔅]) pm) =
      [struct_goffset Lay true (𝔄lb ++ [sliceₛ 𝔅]) pm (length 𝔄lb)].
  Proof.
    have Hlen : length (struct_hlay Lay (syn_mty <$> 𝔄lb)).(sl_offsets) = length 𝔄lb.
    { destruct (struct_hlay_wf Lay (syn_mty <$> 𝔄lb) (syn_mty_wf_list _)) as [Hl' _].
      by rewrite Hl' length_fmap. }
    rewrite /struct_goffset.
    change (struct_goffsets Lay true (𝔄lb ++ [sliceₛ 𝔅]) pm) with (tstruct_goffsets Lay (𝔄lb ++ [sliceₛ 𝔅]) pm).
    rewrite tstruct_goffsets_snoc ?tail_align_slice drop_app_length' // lookup_app_r Hlen ?Nat.sub_diag //.
  Qed.

  (** A struct with a slice tail at a fat position: the head fields as for a struct,
      the tail at a fat position (a leaf there holds the root bytes of the tail), at a valid
      pointer for its length. *)
  Lemma share_view_ftstruct {𝔄lb 𝔅} Lay (lb: hlist lty 𝔄lb) (lt: lty (sliceₛ 𝔅)) :
    HForall (λ _ lt, share_view_stmt lt) lb → syn_sized 𝔅 → share_view_fstmt lt →
    share_view_fstmt (GStructLty Lay true (lb h++ +[lt])).
  Proof.
    iIntros (Hall H𝔅 IH iv κ m x ζm q bπ d g g' tid l G E ??? Hv) "#LFT #PROPH #UNIQ #Gκ #Incl G Bor".
    have ?: ↑Nllft ⊆ E by (trans lazyE; [rewrite /lazyE; solve_ndisj|done]).
    have Hlen : length (hcmap (λ _ lt, lty_pat lt) lb) = length 𝔄lb by rewrite length_hcmap.
    have Hl := ty_vvalid_vbsize _ _ _ Hv.
    have Hvtable : ty_vvalid (lty_fold lt) (l +ₗ struct_goffset Lay true (𝔄lb ++ [sliceₛ 𝔅]) PMThin (length 𝔄lb))
      (plast x).
    { apply ty_vvalid_intro_vbsize;
        [done|rewrite (struct_goffset_slice _ _ _ _ PMThin (syn_pmeta x)); by apply tstruct_tail_vbound|].
      rewrite -(syn_pmeta_tstruct x). by eapply ty_vvalid_pm_valid. }
    rewrite lty_rfn_struct /= /struct_bnodeb.
    iMod (llftl_bor_freeze with "LFT Bor") as (bπs) "Bor"; [done|].
    iMod (llftl_bor_freeze with "LFT Bor") as (bs) "Bor"; [done|].
    iMod (llftl_sep_split with "LFT Bor") as "[_ Bor]"; [done|].
    iMod (llftl_sep_split with "LFT Bor") as "[Bor Pad]"; [done|].
    iMod (llftl_bor_guard with "LFT Pad") as "#Pad"; [done|].
    rewrite hmap_lastb_app_last hcmap_app fields_rfn_app.
    iDestruct (llftl_bor_equiv _ _ _ (fields_bnode_app_gen _ _ _ _ _ _ _ _ _ _ _) with "Bor")
      as "Bor".
    iMod (llftl_sep_split with "LFT Bor") as "[B1 B2]"; [done|].
    rewrite take_app_length' // drop_app_length' // tstruct_tail_goffsets.
    destruct (drop (length 𝔄lb) bπs) as [|bπt bπs'].
    { iMod (llftl_bor_acc_guarded with "LFT B2 Gκ G") as "[>[] _]"; done. }
    iMod (llftl_sep_split with "LFT B2") as "[B2 _]"; [done|].
    iEval (rewrite /= fields_ty_lfts hmap_app /tyl_lfts hcmap_app concat_app
      lft_intersect_list_app) in "Incl".
    iAssert (κ ⊑ lft_intersect_list (tyl_lfts (hmap (λ _ lt, lty_fold lt) lb)))%I as "#Incl1".
    { iApply (llftl_incl_trans with "Incl"). iApply llftl_intersect_incl_l. }
    iAssert (κ ⊑ ty_lft (lty_fold lt))%I as "#Incl2".
    { iApply (llftl_incl_trans with "Incl"). iApply llftl_incl_trans; [iApply llftl_intersect_incl_r|].
      rewrite /= app_nil_r. iApply guards_refl. }
    iMod (share_par E κ G (m + 2 * d + 3) with "Gκ G [B1] [B2]") as "Upd";
      [trans lazyE; [apply lazyE_NllftG|done]|..].
    { iIntros (Hh ?) "#Hκ Hh".
      iApply (fields_share_view [] with "LFT PROPH UNIQ [] Hκ Incl1 Hh B1");
        [done..| |intros ?????; apply segs_tree_nil|by iNext].
      change (tstruct_goffsets Lay (𝔄lb ++ [sliceₛ 𝔅]) ?pm) with (struct_goffsets Lay true (𝔄lb ++ [sliceₛ 𝔅]) pm).
      rewrite (struct_goffsets_slice _ _ _ _ _ PMThin). by apply tstruct_head_vvalid. }
    { iIntros (Hh ?) "#Hκ Hh". iApply (IH with "LFT PROPH UNIQ Hκ Incl2 Hh B2"); [done..|].
      by rewrite (struct_goffset_slice _ _ _ _ _ PMThin). }
    iModIntro. iApply (step_fupdN_wand with "Upd"). iIntros ">[$ [V1 V2]] !>".
    rewrite /= /view_struct.
    iSplitL; [|iExists bs; iApply (lguards_weaken_later with "Pad"); lia].
    rewrite hmap_app fields_node_app // tstruct_tail_goffsets /=.
    rewrite /plast /struct_goffset /= in Hvtable |- *. by iFrame.
  Qed.

  Lemma share_view_sum {EL 𝔄l} (tyl: typel 𝔄l) i (lt: lty (𝔄l !!ₗ i)) :
    share_view_stmt lt → share_view_stmt (SumLty EL tyl i lt).
  Proof.
    iIntros (IH bk iv κ m segs x ζm q bπ d g g' tid l G E ??? Hl Hsg) "#LFT #PROPH #UNIQ #W #Gκ #Incl G Bor".
    have ?: ↑Nllft ⊆ E by (trans lazyE; [rewrite /lazyE; solve_ndisj|done]).
    rewrite lty_rfn_sum. destruct (psum_proj i x) as [y|] eqn:Hy; last first.
    { rewrite /= /prfn_dummy /sum_bnodeb /=.
      iMod (llftl_bor_acc_guarded with "LFT Bor Gκ G") as "[>[] _]"; done. }
    cbn [ltype_obownb]. rewrite sum_bnodeb_sum.
    iMod (llftl_bor_freeze with "LFT Bor") as (b1) "Bor"; [done|].
    iMod (llftl_bor_freeze with "LFT Bor") as (b2) "Bor"; [done|].
    iMod (llftl_bor_freeze with "LFT Bor") as (bπ') "Bor"; [done|].
    iMod (llftl_sep_split with "LFT Bor") as "[Ht Bor]"; [done|].
    iMod (llftl_bor_guarded_pers with "LFT Gκ G Ht") as "[G >%Ht]"; [done|].
    iMod (llftl_sep_split with "LFT Bor") as "[ERest Bor]"; [done|].
    iDestruct (llftl_bor_iff _ _ (enum_rest_atb bk EL 𝔄l i l b1 b2 ∗ ⌜enum_rest_ok EL 𝔄l i b1 b2⌝)
      with "[] ERest") as "ERest".
    { iIntros "!> !>". iSplit; [|by iIntros "[$ _]"]. iIntros "E".
      iAssert ⌜enum_rest_ok EL 𝔄l i b1 b2⌝%I as %Hok.
      { destruct bk; iDestruct "E" as "(_ & _ & % & _)"; done. }
      by iFrame. }
    iMod (llftl_sep_split with "LFT ERest") as "[ERest Hok]"; [done|].
    iMod (llftl_bor_guarded_pers with "LFT Gκ G Hok") as "[G >%Hok]"; [done|].
    iMod (llftl_bor_guard with "LFT ERest") as "#ERest"; [done|].
    iAssert (κ ⊑ ty_lft (lty_fold lt))%I as "#Incl'".
    { iApply (llftl_incl_trans with "Incl"). iApply lty_lft_sum. }
    iMod (IH bk true κ m segs y ζm (false :: q) bπ' d g g' tid
      (l +ₗ enum_offset EL 𝔄l i) G E
      with "LFT PROPH UNIQ W Gκ Incl' G Bor") as "Upd";
      [done..|apply ptr_valid_range_vsize; eapply ptr_valid_range_shift; [done|apply enum_offset_bound]|
       rewrite -(proj1 Hok); by eapply segs_tree_mid|].
    iModIntro. iApply (step_fupdN_later_wand with "W"); [lia|].
    iApply (step_fupdN_wand with "Upd"). iIntros ">[$ V] #W' !>".
    cbn [lty_view]. rewrite /view_sum /prfn_sum psum_proj_pinj. iFrame "V".
    iExists b1, b2. iApply (lguards_weaken_later _ _ _ 1); [lia|].
    iApply (enum_rest_atb_grd with "W' ERest"); [solve_ndisj|by destruct Hok].
  Qed.
  (** An enum at any variant: the share of the sum place at the variant of the value. *)
  Lemma share_view_sumany {EL 𝔄l} (lts: hlist lty 𝔄l) :
    (∀ j, share_view_stmt (lts +!! j)) → share_view_stmt (SumAnyLty EL lts).
  Proof.
    iIntros (IH bk iv κ m segs x ζm q bπ d g g' tid l G E ??? Hl Hsg) "#LFT #PROPH #UNIQ #W #Gκ #Incl G Bor".
    have ?: ↑Nllft ⊆ E by (trans lazyE; [rewrite /lazyE; solve_ndisj|done]).
    destruct (to_xsum x) as [j y] eqn:Hx.
    have Ex : x = pinj j y by rewrite -(semi_iso' to_xsum of_xsum x) Hx.
    subst x.
    have Hrf : lty_rfn (SumAnyLty EL lts) (pinj j y) ζm q =
      prfn_sum (EL:=EL) j (lty_rfn (lts +!! j) y ζm (false :: q)).
    { by rewrite /= to_xsum_pinj hmap_hlookup. }
    have Hrf' : lty_rfn (SumLty EL (hmap (λ _ lt, lty_fold lt) lts) j (lts +!! j)) (pinj j y) ζm q =
      prfn_sum (EL:=EL) j (lty_rfn (lts +!! j) y ζm (false :: q)).
    { by rewrite lty_rfn_sum psum_proj_pinj. }
    have Hf : lty_fold (SumLty EL (hmap (λ _ lt, lty_fold lt) lts) j (lts +!! j)) =
      lty_fold (SumAnyLty EL lts).
    { cbn [lty_fold]. by rewrite -hmap_hlookup hlist_set_hlookup. }
    rewrite Hrf.
    iDestruct (llftl_bor_iff _ _ (⌜lty_otoks (lts +!! j) (lty_pat (lts +!! j)) = []⌝ ∗
      ltype_obownb bk true false false iv (SumLty EL (hmap (λ _ lt, lty_fold lt) lts) j (lts +!! j)) m
        (lty_pat (SumLty EL (hmap (λ _ lt, lty_fold lt) lts) j (lts +!! j)))
        (lty_rfn (SumLty EL (hmap (λ _ lt, lty_fold lt) lts) j (lts +!! j)) (pinj j y) ζm q)
        bπ d g tid l) with "[] Bor") as "Bor".
    { iIntros "!> !>". rewrite Hrf' (sumany_sum_obown _ _ _ _ lts (hmap (λ _ lt, lty_fold lt) lts))
        (pat_nth_sumany (EL:=EL)). cbn [lty_pat]. iSplit; iIntros "H"; iExact "H". }
    iMod (llftl_sep_split with "LFT Bor") as "[_ Bor]"; [done|].
    iMod (share_view_sum (EL:=EL) (hmap (λ _ lt, lty_fold lt) lts) j (lts +!! j) (IH j)
      bk iv κ m segs (pinj j y) ζm q bπ d g g' tid l G E with "LFT PROPH UNIQ W Gκ [] G Bor") as "Upd";
      [done..| |done|by rewrite Hf|].
    { revert Hl. by rewrite /lty_vsize /lty_size. }
    iModIntro. iApply (step_fupdN_wand with "Upd"). iIntros ">[$ V] !>".
    rewrite Hrf'. cbn [lty_view]. rewrite /view_sum /view_sum_any /prfn_sum psum_proj_pinj.
    cbv iota beta. rewrite to_xsum_pinj hmap_hlookup (pat_nth_sumany (EL:=EL)).
    iDestruct "V" as "[$ V]". iExact "V".
  Qed.

  Lemma foldr_andb_hcmap_true {F: syn_type → Type} (f: ∀ X, F X → bool) {Xl} (xl: hlist F Xl) :
    foldr andb true (hcmap f xl) = true ↔ ∀ i, f _ (xl +!! i) = true.
  Proof.
    rewrite -(HForall_hlookup_iff (λ X x, f X x = true)).
    induction xl as [|X Xl x xl IH]; simpl; [split; [constructor|done]|].
    rewrite andb_true_iff IH. split; [intros [??]; by constructor|by intros [??]%HForall_cons_inv].
  Qed.

  (** The exclusive bytes of a union lie in the fields of their places. *)
  Local Lemma elem_of_union_excl UL 𝔄l (Xs: list (list nat)) k :
    k ∈ union_excl UL 𝔄l Xs → ∃ (j: nat) ks k', Xs !! j = Some ks ∧ k' ∈ ks ∧
      k' < default 0%nat ((syn_bsize <$> 𝔄l) !! j) ∧ k = (union_offset UL 𝔄l j + k')%nat.
  Proof.
    rewrite /union_excl elem_of_concat_lookup. intros (ys & (j & Hj) & Hk).
    rewrite list_lookup_imap in Hj. apply fmap_Some_1 in Hj as (ks & Hks & ->).
    apply elem_of_list_fmap in Hk as (k' & -> & Hk'). apply elem_of_list_filter in Hk' as [Hlt Hk'].
    by exists j, ks, k'.
  Qed.

  (** Borrows of the elements of a list, shared in parallel ([share_par]). *)
  Local Lemma bor_big_sepL_share {A} E κ G n (Φ Ψ: nat → A → iProp Σ) (xs: list A) :
    Timeless G → ↑NllftG ⊆ E → ↑Nllft ⊆ E →
    ⊢ llft_ctx -∗
      □ (∀ j x H, ⌜xs !! j = Some x⌝ -∗ ⌜Timeless H⌝ -∗
        (H &&{↑NllftG}&&> @[κ]) -∗ H -∗ &{κ} (Φ j x) ={E}=∗ |={E}▷=>^n |={E}=> H ∗ Ψ j x) -∗
      (G &&{↑NllftG}&&> @[κ]) -∗ G -∗ &{κ} ([∗ list] j ↦ x ∈ xs, Φ j x) ={E}=∗
      |={E}▷=>^n |={E}=> G ∗ [∗ list] j ↦ x ∈ xs, Ψ j x.
  Proof.
    revert Φ Ψ G. induction xs as [|x xs IH]; intros Φ Ψ G HG HE HE';
      iIntros "#LFT #Hsh #Gκ G Bor".
    - iModIntro. iApply step_fupdN_intro; [done|]. iApply bi.laterN_intro. iModIntro. by iFrame.
    - rewrite big_sepL_cons. iMod (llftl_sep_split with "LFT Bor") as "[B1 B2]"; [done|].
      iMod (share_par E κ G n with "Gκ G [B1] [B2]") as "Upd"; [done|..].
      { iIntros (Hh ?) "#Hκ Hh". iApply ("Hsh" $! 0 x with "[//] [//] Hκ Hh B1"). }
      { iIntros (Hh ?) "#Hκ Hh".
        iApply (IH (λ j, Φ (S j)) (λ j, Ψ (S j)) Hh with "LFT [] Hκ Hh B2"); [done..|].
        iIntros "!>" (j x' H' Hj ?). iApply ("Hsh" $! (S j) x' H' with "[//] [//]"). }
      iModIntro. iApply (step_fupdN_wand with "Upd"). iIntros ">[$ [V1 V2]] !>".
      rewrite big_sepL_cons. iFrame.
  Qed.

  (** The bytes of the fields of a union at their offsets ([Xf j]: the bytes of field [j]
      outside which they are known). *)
  Definition union_vx UL 𝔄l (Xf: fin (length 𝔄l) → list nat) : list nat :=
    concat ((λ j: fin (length 𝔄l), (λ k, union_offset UL 𝔄l j + k)%nat <$>
      filter (λ k, k < syn_bsize (𝔄l !!ₗ j))%nat (Xf j)) <$> finite.fin_enum (length 𝔄l)).

  Local Lemma elem_of_union_vx UL 𝔄l Xf k :
    k ∈ union_vx UL 𝔄l Xf ↔ ∃ (j: fin (length 𝔄l)) k', k' ∈ Xf j ∧
      k' < syn_bsize (𝔄l !!ₗ j) ∧ k = (union_offset UL 𝔄l j + k')%nat.
  Proof.
    rewrite /union_vx elem_of_list_In in_concat. setoid_rewrite <-elem_of_list_In.
    split.
    - intros (ks & Hks & Hk). apply elem_of_list_fmap in Hks as (j & -> & _).
      apply elem_of_list_fmap in Hk as (k' & -> & Hk'). apply elem_of_list_filter in Hk' as [? ?].
      by exists j, k'.
    - intros (j & k' & Hk' & Hlt & ->). eexists. split.
      + apply elem_of_list_fmap. exists j. split; [done|apply elem_of_fin_enum].
      + apply elem_of_list_fmap. exists k'. split; [done|]. by apply elem_of_list_filter.
  Qed.

  (** An exclusive byte of a field of a union is an exclusive byte of the union. *)
  Local Lemma elem_of_union_excl_2 UL 𝔄l (Xs: list (list nat)) (j: fin (length 𝔄l)) ks k' :
    Xs !! fin_to_nat j = Some ks → k' ∈ ks → k' < syn_bsize (𝔄l !!ₗ j) →
    (union_offset UL 𝔄l j + k')%nat ∈ union_excl UL 𝔄l Xs.
  Proof.
    intros Hj Hk Hlt. rewrite /union_excl elem_of_list_In in_concat.
    setoid_rewrite <-elem_of_list_In. eexists. split.
    - apply elem_of_list_lookup. exists (fin_to_nat j). by rewrite list_lookup_imap Hj.
    - apply elem_of_list_fmap. exists k'. split; [done|]. apply elem_of_list_filter.
      by rewrite list_lookup_fmap llookup_lookup.
  Qed.

  (** An unfolded union. Its node is lent. The guard of the slots of its storage guards its
      bytes outside its fields, and its valid fields are shared into their views at the backend
      of the storage, in parallel; the bytes of the union outside the bytes of its fields that
      are not known are the bytes of the slots or of the first valid field that covers them. *)
  Lemma share_view_union {UL 𝔄l} (tyl: typel 𝔄l) (lts: hlist (λ 𝔅, option (lty 𝔅)) 𝔄l) :
    HForall (λ _ ol, ∀ lt, ol = Some lt → share_view_bstmt lt) lts →
    share_view_bstmt (UnionLty UL tyl lts).
  Proof.
    intros IH. apply share_view_bstmt_len; [by intros ?|].
    iIntros (bk iv κ m segs x ζm q bπ d g g' tid l G E ??? Hl Hsg Hlb) "#LFT #PROPH #UNIQ #W #Gκ #Incl G Bor".
    have ?: ↑Nllft ⊆ E by (trans lazyE; [rewrite /lazyE; solve_ndisj|done]).
    rewrite lty_rfn_union. case_decide as Hpx; last first.
    { iMod (llftl_bor_acc_guarded with "LFT Bor Gκ G") as "[>[] _]"; done. }
    set rs := uentries_rfn lts ζm q x.2.
    set p := pat_sum (lty_pat (UnionLty UL tyl lts)).
    have Hp : ∀ j lt, lts +!! j = Some lt → pat_nth p j = lty_pat lt.
    { intros j lt Hj. by rewrite /p /pat_nth /= hcmap_lookup Hj. }
    have Hsome : ∀ j, is_Some (x.2 -!! j) ↔ is_Some (lts +!! j).
    { intros j. move: (proj1 (upat_p_eq _ _) Hpx j). done. }
    set cs := hmap (G:=λ 𝔅, option (ucfun 𝔅)) (λ _ ol, match ol with
      | Some lt => Some (λ bk', ltype_obownb bk' true false false false lt m) | None => None end) lts.
    set csv := hmap (λ _ ol, match ol with
      | Some lt => Some (lty_view lt κ m) | None => None end) lts.
    have Hpcv : upat_p rs = hcmap (λ _ oc, bool_decide (is_Some oc)) csv.
    { apply upat_p_eq=> j. rewrite /rs /csv uentries_rfn_lookup hmap_hlookup.
      have Hs := Hsome j. destruct (lts +!! j) as [lt|]; [case_match eqn:Ej|by split; intros [? ?]].
      - split; intros; by eexists.
      - destruct (proj2 Hs (mk_is_Some _ _ eq_refl)) as [? E']. exfalso.
        by move: (eq_trans (eq_sym Ej) E'). }
    set vm := hcmap (λ _ oc, bool_decide (is_Some oc)) cs.
    have Hvm : ∀ j: fin (length 𝔄l), vm !! fin_to_nat j = Some true ↔ is_Some (x.2 -!! j).
    { intros j. rewrite hcmap_lookup /cs hmap_hlookup Hsome.
      destruct (lts +!! j); simpl; split; intros Hs'; try done; by [eexists|destruct Hs']. }
    cbn [ltype_obownb lty_view]. fold cs csv p. rewrite /union_cnode. fold vm.
    iMod (llftl_sep_split with "LFT Bor") as "[_ Bor]"; [done|].
    iMod (llftl_sep_split with "LFT Bor") as "[Hap Bor]"; [done|].
    iMod (llftl_bor_guarded_pers with "LFT Gκ G Hap") as "[G >%Hap]"; [done|].
    have ? : Inhabited (fin (length 𝔄l) → proph btree) := populate (λ _ _, bt_leaf []).
    iMod (llftl_bor_freeze with "LFT Bor") as (γ) "Bor"; [done|].
    iMod (llftl_bor_freeze with "LFT Bor") as (fbs) "Bor"; [done|].
    iMod (llftl_bor_freeze with "LFT Bor") as (tπs) "Bor"; [done|].
    iMod (llftl_sep_split with "LFT Bor") as "[Hf Bor]"; [done|].
    iMod (llftl_bor_guarded_pers with "LFT Gκ G Hf") as "[G >%Hf]"; [done|].
    destruct Hf as (Hlen & Hal & Htp & Hfr & Hcp & _ & Hms & _).
    iMod (llftl_sep_split with "LFT Bor") as "[Hγ Bor]"; [done|].
    iMod (llftl_bor_guarded_pers with "LFT Gκ G Hγ") as "[G >%Hγ]"; [done|].
    iMod (llftl_sep_split with "LFT Bor") as "[S Bor]"; [done|].
    iMod (llftl_bor_guarded_pers with "LFT Gκ G S") as "[G #S]"; [done|].
    iAssert (▷ bk_wf (γ :: bk))%I as "#W'". { iNext. iSplit; [done|]. iFrame "S W". }
    iMod (llftl_sep_split with "LFT Bor") as "[Sl Bor]"; [done|].
    iMod (llftl_bor_guard with "LFT Sl") as "#Sl"; [done|].
    (* The byte facts of the valid fields, from their owned predicates. *)
    iMod (llftl_bor_acc_guarded with "LFT Bor Gκ G") as "[Fs CloseF]"; [done|].
    iAssert (▷ [∗ list] j ∈ finite.fin_enum (length 𝔄l),
        uchild (cs +!! j) (γ :: bk) (pat_nth p j) (rs -!! j) (tπs j) d g tid (l +ₗ union_offset UL 𝔄l j) ∗
        ∀ lt y, ⌜lts +!! j = Some lt⌝ -∗ ⌜x.2 -!! j = Some y⌝ -∗
          @[lty_blft lt] &&{↑NllftG; 1}&&>
            lty_bfacts lt (lty_rfn lt y ζm (fcode j ++ q)) (bt_bytes (tπs j inhabitant)))%I
      with "[Fs]" as "Fs".
    { iNext. iApply (big_sepL_impl with "Fs"). iIntros "!>" (k j _) "U".
      rewrite /cs hmap_hlookup.
      destruct (lts +!! j) as [lt|] eqn:Hj; last first.
      { iFrame "U". by iIntros (lt' y' [=]). }
      have Hs := Hsome j. rewrite Hj in Hs.
      destruct (x.2 -!! j) as [y|] eqn:Hy; [|by destruct (proj2 Hs (mk_is_Some _ _ eq_refl))].
      have Hri : rs -!! j = Some (lty_rfn lt y ζm (fcode j ++ q)).
      { by rewrite /rs uentries_rfn_lookup Hj Hy. }
      have Hvj : ptr_valid_range (l +ₗ union_offset UL 𝔄l j) (syn_bsize (𝔄l !!ₗ j)).
      { eapply ptr_valid_range_shift; [done|apply union_offset_bound]. }
      have Hsj : syn_sized (𝔄l !!ₗ j) by apply (ptr_valid_range_Sized (l +ₗ union_offset UL 𝔄l j)).
      rewrite Hri /uchild (Hp _ _ Hj).
      iDestruct (bi.persistent_entails_r _ _ (ltype_bown_bfacts lt _ _ _ _ _ _ _ _ _ _ _ _ Hsj Hvj)
        with "U") as "[$ #B]".
      iIntros (lt' y' [= <-] [= <-]). iExact "B". }
    iEval (rewrite big_sepL_sep) in "Fs". iDestruct "Fs" as "[Fs #BF]".
    iMod (fupd_mask_subseteq (↑Nllft)) as "Upd"; [done|].
    iMod ("CloseF" with "[Fs]") as "[Bor G]".
    { iSplitR; last iExact "Fs". iIntros "!> Fs !>". iExact "Fs". }
    iMod "Upd" as "_".
    (* The valid fields, shared in parallel. *)
    iMod (bor_big_sepL_share E κ G (m + 2 * d + 3)
      (λ _ j, uchild (cs +!! j) (γ :: bk) (pat_nth p j) (rs -!! j) (tπs j) d g tid
        (l +ₗ union_offset UL 𝔄l j))
      (λ _ j, uvchild (csv +!! j) ((l, union_chs UL 𝔄l, λ π, bt_bytes (bπ π)) :: segs) (pat_nth p j) (rs -!! j) d g' tid
        (l +ₗ union_offset UL 𝔄l j) ∗
        match lts +!! j, x.2 -!! j with
        | Some lt, Some y => lty_sv κ (g' + 1) lt y (tπs j) (l +ₗ union_offset UL 𝔄l j)
        | _, _ => True end)%I
      (finite.fin_enum (length 𝔄l)) with "LFT [] Gκ G Bor") as "Upd";
      [trans lazyE; [apply lazyE_NllftG|done]|done| |].
    { iIntros "!>" (k j Hh Hk ?) "#Hκ H B".
      rewrite /cs /csv !hmap_hlookup.
      have Hs := Hsome j. destruct (lts +!! j) as [lt|] eqn:Hj; last first.
      { have Hr : rs -!! j = None by rewrite /rs uentries_rfn_lookup Hj.
        rewrite Hr. destruct (x.2 -!! j); [by destruct (proj1 Hs (mk_is_Some _ _ eq_refl))|].
        iModIntro. iApply step_fupdN_intro; [done|]. iApply bi.laterN_intro. iModIntro.
        by iFrame "H". }
      destruct (x.2 -!! j) as [y|] eqn:Hy; [|by destruct (proj2 Hs (mk_is_Some _ _ eq_refl))].
      have Hri : rs -!! j = Some (lty_rfn lt y ζm (fcode j ++ q)).
      { by rewrite /rs uentries_rfn_lookup Hj Hy. }
      rewrite Hri /uchild (Hp _ _ Hj). cbn [uvchild].
      iAssert (κ ⊑ ty_lft (lty_fold lt))%I as "#Inclj".
      { iApply (llftl_incl_trans with "Incl"). by iApply lty_lft_union. }
      iApply (HForall_hlookup _ _ j IH lt Hj (γ :: bk) false κ m ((l, union_chs UL 𝔄l, λ π, bt_bytes (bπ π)) :: segs)
        y ζm (fcode j ++ q) (tπs j) d g g' tid (l +ₗ union_offset UL 𝔄l j) Hh E
        with "LFT PROPH UNIQ W' Hκ Inclj H B"); [done..| |].
      { apply ptr_valid_range_vsize; eapply ptr_valid_range_shift; [done|apply union_offset_bound]. }
      (* The segment of the union over its valid field. *)
      have Hvj : vm !! fin_to_nat j = Some true by apply Hvm; rewrite Hy; eexists.
      have Hsl : ∀ π, ∃ n, bt_bytes (tπs j π) = list_slice (union_offset UL 𝔄l j) n (bt_bytes (bπ π)).
      { intros π. exists (syn_bsize (𝔄l !!ₗ j)). symmetry. exact (proj1 (proj2 (Htp π)) j Hvj). }
      apply segs_tree_cons; [|done]. by apply (segs_tree_slice _ _ _ _ _ Hsg). }
    iModIntro. iApply (step_fupdN_later_wand _ _ (bk_wf (γ :: bk) ∗
      [∗ list] j ∈ finite.fin_enum (length 𝔄l), ∀ lt y, ⌜lts +!! j = Some lt⌝ -∗ ⌜x.2 -!! j = Some y⌝ -∗
        @[lty_blft lt] &&{↑NllftG; 1}&&>
          lty_bfacts lt (lty_rfn lt y ζm (fcode j ++ q)) (bt_bytes (tπs j inhabitant)))
      with "[W' BF]"); [lia| |].
    { iNext. iSplit; [iExact "W'"|iExact "BF"]. }
    iApply (step_fupdN_wand with "Upd"). iIntros ">[$ Vs] [#W2 #BF2] !>".
    iDestruct (big_sepL_sep with "Vs") as "[Vs #Ss]".
    (* The bytes of the fields: the bytes outside which they are known. *)
    iDestruct (big_sepL_plist_choice (F:=λ _, list nat) (λ j Xj,
        (□ ∀ lt y, ⌜lts +!! j = Some lt⌝ -∗ ⌜x.2 -!! j = Some y⌝ -∗
          ⌜lty_vknown lt → ∀ k, k ∈ Xj → k < lty_vsize lt y → k ∈ lty_excl lt⌝ ∗
          sv_bytes_at (κ ⊓ lty_blft lt) Xj (syn_nocell (𝔄l !!ₗ j)) (λ π, bt_bytes (tπs j π))
            (lty_vsize lt y) (g' + 1) (l +ₗ union_offset UL 𝔄l j) ∗
          ⌜∀ π, length (bt_bytes (tπs j π)) = lty_vsize lt y⌝) ∗
        ⌜lts +!! j = None → Xj = []⌝)%I with "[]") as (Xp) "#Sx".
    { iApply (big_sepL_impl with "Ss"). iIntros "!>" (k j _) "#Sj".
      destruct (lts +!! j) as [lt|] eqn:Hj; last first.
      { iExists []. iSplit; [by iIntros "!>" (lt' y' [=])|done]. }
      destruct (x.2 -!! j) as [y|] eqn:Hy; last first.
      { iExists []. iSplit; [by iIntros "!>" (lt' y' _ [=])|done]. }
      iDestruct "Sj" as "[(%Xj & %Hnu & #Sj) %Hlj]".
      have Hsj : syn_sized (𝔄l !!ₗ j).
      { apply (ptr_valid_range_Sized (l +ₗ union_offset UL 𝔄l j)).
        eapply ptr_valid_range_shift; [done|apply union_offset_bound]. }
      iEval (rewrite syn_nocellv_sized //) in "Sj".
      iExists Xj. iSplit; [|by iIntros "%"].
      iIntros "!>" (lt' y' [= <-] [= <-]). iSplit; [done|]. iFrame "Sj". iPureIntro. apply Hlj.
      by left. }
    set Xf := λ j, Xp -!! j.
    set X := union_vx UL 𝔄l Xf.
    set FB := bt_bytes (bπ inhabitant).
    have HlFB : length FB = union_size UL 𝔄l.
    { destruct (Htp inhabitant) as (HlT & _ & _). by rewrite /FB HlT Hlen. }
    have Hsl : ∀ (j: fin (length 𝔄l)) k π, vm !! fin_to_nat j = Some true →
        (union_offset UL 𝔄l j ≤ k < union_offset UL 𝔄l j + syn_bsize (𝔄l !!ₗ j))%nat →
        bt_bytes (bπ π) !! k = bt_bytes (tπs j π) !! (k - union_offset UL 𝔄l j)%nat.
    { intros j k π Hj Hr. destruct (Htp π) as (_ & Hs & _).
      pose proof (f_equal (λ bs: list fbyte, bs !! (k - union_offset UL 𝔄l j)%nat) (Hs j Hj)) as E1.
      simpl in E1. rewrite /fslice lookup_list_slice decide_True in E1; [|lia].
      by rewrite (_: (union_offset UL 𝔄l j + (k - union_offset UL 𝔄l j) = k)%nat) in E1; [|lia]. }
    (* The pure facts of the bytes of the fields. *)
    iAssert ⌜∀ (j: fin (length 𝔄l)) lt y, lts +!! j = Some lt → x.2 -!! j = Some y →
        (lty_vknown lt → ∀ k, k ∈ Xf j → k < syn_bsize (𝔄l !!ₗ j) → k ∈ lty_excl lt) ∧
        (∀ π k, k < syn_bsize (𝔄l !!ₗ j) → k ∉ Xf j →
          bt_bytes (tπs j π) !! k = bt_bytes (tπs j inhabitant) !! k) ∧
        (syn_nocell (𝔄l !!ₗ j) → ∀ k fb, k < syn_bsize (𝔄l !!ₗ j) → k ∉ Xf j →
          bt_bytes (tπs j inhabitant) !! k = Some fb → is_plain fb)⌝%I as %Hfx.
    { iIntros (j lt y Hj Hy). have Hin' := elem_of_fin_enum j. apply elem_of_list_lookup in Hin' as [i Hi].
      iDestruct (big_sepL_lookup with "Sx") as "[Sj _]"; [done|]. rewrite /Xf.
      iDestruct ("Sj" $! lt y with "[//] [//]") as "(%Hnu & [[%Ha1 %Ha2] _] & %Hlj)".
      have Hm : lty_vsize lt y = syn_bsize (𝔄l !!ₗ j).
      { rewrite -(Hlj inhabitant). destruct (Htp inhabitant) as (HlT & Hs & _).
        rewrite -(Hs j); [|apply Hvm; by rewrite Hy]. rewrite /fslice /list_slice length_take length_drop HlT Hlen.
        have := union_offset_bound UL 𝔄l j. rewrite ?syn_bsize_union. lia. }
      rewrite Hm in Hnu Ha1 Ha2. iPureIntro. done. }
    iAssert ⌜∀ j: fin (length 𝔄l), lts +!! j = None → Xf j = []⌝%I as %HXnone.
    { iIntros (j Hj). have Hin' := elem_of_fin_enum j. apply elem_of_list_lookup in Hin' as [i Hi].
      iDestruct (big_sepL_lookup with "Sx") as "[_ %Hn]"; [done|]. iPureIntro. by apply Hn. }
    have Hin : ∀ (j: fin (length 𝔄l)) k,
        (union_offset UL 𝔄l j ≤ k < union_offset UL 𝔄l j + syn_bsize (𝔄l !!ₗ j))%nat →
        k ∉ X → (k - union_offset UL 𝔄l j)%nat ∉ Xf j.
    { intros j k Hr Hk Hx. apply Hk, elem_of_union_vx. exists j, (k - union_offset UL 𝔄l j)%nat.
      split; [done|]. split; lia. }
    have Hvalid : ∀ j: fin (length 𝔄l), vm !! fin_to_nat j = Some true →
        ∃ lt y, lts +!! j = Some lt ∧ x.2 -!! j = Some y.
    { intros j Hj. destruct (proj1 (Hvm j) Hj) as [y Hy].
      destruct (proj1 (Hsome j) (mk_is_Some _ _ Hy)) as [lt Hlt]. by exists lt, y. }
    have Hcov : ∀ (j: fin (length 𝔄l)) k, vm !! fin_to_nat j = Some true →
        (union_offset UL 𝔄l j ≤ k < union_offset UL 𝔄l j + syn_bsize (𝔄l !!ₗ j))%nat → k ∉ X →
        (∀ π, bt_bytes (bπ π) !! k = FB !! k) ∧
        (syn_nocell (𝔄l !!ₗ j) → ∀ fb, FB !! k = Some fb → is_plain fb).
    { intros j k Hj Hr Hk. have Hx := Hin j k Hr Hk.
      destruct (Hvalid j Hj) as (lt & y & Hlt & Hy). destruct (Hfx j lt y Hlt Hy) as (_ & Hb1 & Hb2). split.
      - intros π. rewrite /FB !(Hsl j k _ Hj Hr). apply Hb1; [lia|done].
      - intros Hn fb Hfb. rewrite /FB (Hsl j k _ Hj Hr) in Hfb. apply (Hb2 Hn (k - union_offset UL 𝔄l j)%nat fb); [lia|done|done]. }
    iAssert (□ ∀ (j: fin (length 𝔄l)) k fb, ⌜vm !! fin_to_nat j = Some true⌝ -∗
        ⌜(union_offset UL 𝔄l j ≤ k < union_offset UL 𝔄l j + syn_bsize (𝔄l !!ₗ j))%nat⌝ -∗ ⌜k ∉ X⌝ -∗
        ⌜FB !! k = Some fb⌝ -∗ @[κ ⊓ ults_blft lts] &&{↑NllftG; g' + 1}&&> gfb (l +ₗ k) fb)%I
      as "#Gcov".
    { iIntros "!>" (j k fb Hj Hr Hk Hfb). have Hx := Hin j k Hr Hk.
      destruct (Hvalid j Hj) as (lt & y & Hlt & Hy).
      have Hin' := elem_of_fin_enum j. apply elem_of_list_lookup in Hin' as [i Hi].
      iDestruct (big_sepL_lookup with "Sx") as "[Sj _]"; [done|].
      iDestruct ("Sj" $! lt y with "[//] [//]") as "(_ & [_ #Gj] & %Hlj)".
      have Hm : lty_vsize lt y = syn_bsize (𝔄l !!ₗ j).
      { rewrite -(Hlj inhabitant). destruct (Htp inhabitant) as (HlT & Hs & _).
        rewrite -(Hs j Hj). rewrite /fslice /list_slice length_take length_drop HlT Hlen.
        have := union_offset_bound UL 𝔄l j. rewrite ?syn_bsize_union. lia. }
      rewrite /FB (Hsl j k _ Hj Hr) in Hfb.
      iDestruct ("Gj" $! (k - union_offset UL 𝔄l j)%nat fb with "[%] [//] [//]") as "Gk";
        [rewrite Hm; lia|].
      rewrite shift_thin_ptr_assoc_nat (_: (union_offset UL 𝔄l j + (k - union_offset UL 𝔄l j) = k)%nat); [|lia].
      iApply (guards_transitive_right with "[] Gk"). by iApply ults_blft_incl. }
    (* The bytes that no valid field covers: the bytes of the slots. *)
    have Hfree_eq : ∀ k π, ufree UL 𝔄l vm k → bt_bytes (bπ π) !! k = FB !! k.
    { intros k π Hk. destruct (Htp π) as (_ & _ & Hf1). destruct (Htp inhabitant) as (_ & _ & Hf2).
      by rewrite /FB Hf1 // Hf2. }
    iAssert (□ ∀ (k: nat) fb, ⌜ufree UL 𝔄l vm k⌝ -∗ ⌜FB !! k = Some fb⌝ -∗
        @[κ ⊓ ults_blft lts] &&{↑NllftG; g' + 1}&&> gfb (l +ₗ k) fb)%I as "#Gfree".
    { iIntros "!>" (k fb Hk Hfb).
      have Hk1 : (k + 1 ≤ length fbs)%nat.
      { apply lookup_lt_Some in Hfb. rewrite HlFB -Hlen in Hfb. lia. }
      iDestruct (bkslots_grd_gfbytes _ _ _ γ bk l fbs _ k 1 with "W2 Sl") as "G1";
        [solve_ndisj|done| |].
      { intros k' Hk'. rewrite /uslots decide_False; [by eexists|].
        intros (j & ks & k'' & Hks & Hk'' & Hlt & Heq)%elem_of_union_excl.
        rewrite /ults_excl in Hks. apply hcmap_lookup_inv in Hks as (j' & <- & ->).
        rewrite list_lookup_fmap llookup_lookup /= in Hlt.
        destruct (lts +!! j') as [lt|] eqn:Hj'; [|set_solver].
        apply (Hk j'); [|lia]. apply Hvm, Hsome. by rewrite Hj'. }
      destruct (Htp inhabitant) as (_ & _ & Hfk).
      have Hfb' : fbs !! k = Some fb by rewrite -(Hfk k Hk).
      rewrite /list_slice (drop_S _ _ _ Hfb') /= take_0 /gfbytes big_sepL_singleton ?Nat.add_0_r ?shift_thin_ptr_0.
      iApply (lguards_weaken_later _ _ _ 1); [lia|].
      iApply (guards_transitive_right with "[] G1"). iApply llftl_intersect_incl_l. }
    iAssert (□ ∀ (k: nat) fb, ⌜k ∉ X⌝ -∗ ⌜FB !! k = Some fb⌝ -∗
        @[κ ⊓ ults_blft lts] &&{↑NllftG; g' + 1}&&> gfb (l +ₗ k) fb)%I as "#GB".
    { iIntros "!>" (k fb Hk Hfb). destruct (ufirst UL 𝔄l vm k) as [j|] eqn:Ej.
      - destruct (ufirst_Some _ _ _ _ _ Ej) as [Hj Hr]. by iApply "Gcov".
      - iApply "Gfree"; [|done]. iPureIntro. by apply ufirst_None. }
    have Hnc : ∀ k fb, k ∉ X → FB !! k = Some fb →
        (∀ j: fin (length 𝔄l), vm !! fin_to_nat j = Some true → ¬ syn_nocell (𝔄l !!ₗ j) →
          ¬ (union_offset UL 𝔄l j ≤ k < union_offset UL 𝔄l j + syn_bsize (𝔄l !!ₗ j))%nat) → is_plain fb.
    { intros k fb Hk Hfb Hc. destruct (ufirst UL 𝔄l vm k) as [j|] eqn:Ej.
      - destruct (ufirst_Some _ _ _ _ _ Ej) as [Hj Hr].
        destruct (Hcov j k Hj Hr Hk) as (_ & Hp'). apply Hp'; [|done].
        destruct (syn_nocell (𝔄l !!ₗ j)) eqn:En; [done|]. exfalso. apply (Hc j Hj); [rewrite En; by intros ?|done].
      - have Hf := ufirst_None _ _ _ _ Ej. apply (proj1 Hfr k fb); [|done].
        destruct (Htp inhabitant) as (_ & _ & Hfk). by rewrite -(Hfk k Hf). }
    have Hag : ∀ π k, k ∉ X → bt_bytes (bπ π) !! k = FB !! k.
    { intros π k Hk. destruct (ufirst UL 𝔄l vm k) as [j|] eqn:Ej.
      - destruct (ufirst_Some _ _ _ _ _ Ej) as [Hj Hr]. by destruct (Hcov j k Hj Hr Hk) as (? & _).
      - by apply Hfree_eq, ufirst_None. }
    have HXe : ults_vknown lts → ∀ k, k ∈ X → k ∈ union_excl UL 𝔄l (ults_excl lts).
    { intros Hv k (j & k' & Hk' & Hlt & ->)%elem_of_union_vx.
      move: (proj1 (foldr_andb_hcmap_true _ _) (Is_true_eq_true _ Hv) j).
      destruct (lts +!! j) as [lt|] eqn:Hj; last first.
      { rewrite (HXnone j Hj) in Hk'. set_solver. }
      destruct (proj2 (Hsome j) (mk_is_Some _ _ Hj)) as [y Hy].
      intros Hvj. destruct (Hfx j lt y Hj Hy) as (Hnu & _ & _).
      apply (elem_of_union_excl_2 _ _ _ j (lty_excl lt)); [|apply Hnu; [by rewrite Hvj|done|done]|done].
      by rewrite /ults_excl hcmap_lookup Hj. }
    have Hvm' : ∀ j: fin (length 𝔄l), upat_p rs !! fin_to_nat j = Some true ↔ vm !! fin_to_nat j = Some true.
    { intros j. rewrite Hpcv hcmap_lookup /csv hmap_hlookup Hvm Hsome.
      destruct (lts +!! j); simpl; split; intros Hs'; try done; by [eexists|destruct Hs']. }
    iSplitL "Vs".
    - rewrite /view_union. iSplit; [done|]. iExists X, FB, (λ π, bt_bytes (bπ π)). iSplit.
      { iPureIntro. split_and!; [exact HXe|done|done| | |done|].
        - split_and!; [|apply Hcp|].
          + intros π. by rewrite Hlb.
          + intros π k Hk. by apply Hag.
        - intros k fb Hfb Hk Hc. apply (Hnc k fb Hk Hfb). intros j Hj. apply Hc. by apply Hvm'.
        - intros i j Hij Hi Hj. apply Hap; [done|by apply Hvm'|by apply Hvm']. }
      iSplitR; last iSplitR; [| |done].
      2:{ (* The byte facts of the valid fields, at their slices of [FB]. *)
        rewrite /ubfacts. iApply guards_pers_list.
        { intros k j. rewrite hmap_hlookup. destruct (lts +!! j); [|apply _].
          destruct (rs -!! j); [|apply _]. destruct (syn_nocell _); apply _. }
        iApply big_sepL_intro. iIntros "!>" (k j Hk). rewrite hmap_hlookup /rs uentries_rfn_lookup.
        destruct (lts +!! j) as [lt|] eqn:Hj; [|simpl; iApply guards_pers_intro; by iPureIntro].
        destruct (x.2 -!! j) as [y|] eqn:Hy; rewrite ?Hy /=; [| iApply guards_pers_intro; by iPureIntro].
        simpl. destruct (syn_nocell _); [iApply guards_pers_intro; by iPureIntro|].
        have Hvj : vm !! fin_to_nat j = Some true by apply Hvm; rewrite Hy.
        iDestruct (big_sepL_lookup with "BF2") as "B0"; [exact Hk|].
        iDestruct ("B0" $! lt y with "[//] [//]") as "B1".
        destruct (Htp inhabitant) as (_ & Hsj & _). rewrite -(Hsj j Hvj) /fslice.
        iApply (lguards_weaken_later _ _ _ 1); [lia|].
        iApply (guards_transitive_right with "[] B1").
        iApply llftl_incl_trans; [by iApply ults_blft_incl|iApply llftl_intersect_incl_r]. }
      rewrite /ubytes_out. iApply (guards_big_sepL_mfp _ _ _ _ (λ k _ k', k' = l +ₗ k)).
      { intros k fb _. case_decide; [apply mfp_pers; apply _|apply mfp_gfb]. }
      { intros i j ?? k' Hij _ _ -> Heq. apply shift_thin_ptr_inj in Heq. lia. }
      iApply big_sepL_intro. iIntros "!>" (k fb Hfb). case_decide as Hk; [iApply guards_true|].
      by iApply "GB".
    - iExists X. iSplit; [iPureIntro; intros Hv k Hk _; by apply HXe|]. iSplit.
      + iPureIntro. split; [intros π k _ Hk; by apply Hag|].
        intros Hn k fb _ Hk Hfb. apply (Hnc k fb Hk Hfb). intros j _ Hjn.
        exfalso. apply Hjn. by apply forallb_nocell_lookup.
      + iIntros "!>" (k fb _ Hk Hfb). by iApply "GB".
  Qed.

End lty_share_view2.

Section lty_share_view3.
  Context `{!typeG Σ}.

  (** A nested unique borrow whose referent is a leaf: shared as [&uniq{κ'} ty] at [κ]
      (its sharing predicate gives the view of the referent at [κ ⊓ κ']). *)
  Lemma share_view_uniq_leaf {𝔄} (ty: type 𝔄) κ' : share_view_stmt (UniqLty (OfTy ty) κ').
  Proof.
    iIntros (bk iv κ m segs x ζm q bπ d g g' tid l G E ???? Hsg) "#LFT #PROPH #UNIQ #W #Gκ #Incl G Bor".
    have ?: ↑Nllft ⊆ E by (trans lazyE; [rewrite /lazyE; solve_ndisj|done]).
    destruct x as [[[[[l' x0] ξi] d0] g0] idx0].
    rewrite /= /uniq_bnodeb /=.
    iMod (llftl_bor_freeze with "LFT Bor") as (tπ') "Bor"; [done|].
    iMod (llftl_sep_split with "LFT Bor") as "[Pt Bor]"; [done|].
    iMod (ptr_bcell_view with "LFT Pt") as (bsp) "#Gp"; [done|].
    iMod (llftl_sep_split with "LFT Bor") as "[Bv Bor]"; [done|].
    iMod (llftl_bor_guarded_pers with "LFT Gκ G Bv") as "[G >%Hv']"; [done|].
    iMod (llftl_sep_split with "LFT Bor") as "[Bvp Bor]"; [done|].
    iMod (llftl_bor_guarded_pers with "LFT Gκ G Bvp") as "[G >#Vp]"; [done|].
    iMod (llftl_sep_split with "LFT Bor") as "[_ Bor]"; [done|].
    iMod (llftl_sep_split with "LFT Bor") as "[_ Bor]"; [done|].
    iMod (llftl_sep_split with "LFT Bor") as "[_ Bor]"; [done|].
    iMod (llftl_bor_laterN_step with "LFT Gκ G Bor") as "Upd"; [done..|].
    rewrite -!Nat.add_assoc. iApply step_fupdN_add. iModIntro.
    iApply (step_fupdN_wand with "Upd"). iIntros "Upd".
    iApply (step_fupdN_nmono (S (S (S (d + d))))); [lia|]. simpl.
    iMod "Upd" as "[G Bor]".
    iMod (llftl_bor_guarded_extract _ _ _ _
      (κ' ⊑ ty_lft ty)%I
      with "LFT Gκ G Bor []") as "(G & Bor & #I')"; [done| |].
    { iIntros "!> ($ & _)". }
    iMod (llftl_sep_split with "LFT Bor") as "[_ Bor]"; [done|].
    iMod (llftl_bor_freeze with "LFT Bor") as (d1) "Bor"; [done|].
    iMod (llftl_bor_freeze with "LFT Bor") as (g1) "Bor"; [done|].
    iMod (llftl_sep_split with "LFT Bor") as "[Bp Bor]"; [done|].
    iMod (llftl_bor_guarded_pers with "LFT Gκ G Bp") as "[G >[%Hd1 %Hg1]]"; [done|].
    have ?: Inhabited Idx := populate idx_dummy.
    iDestruct (llftl_bor_iff _ _ ((∃ idx, uniq_body ty x0 ξi d1 g1 idx κ' tid l') ∗
      ⌜∀ π, tπ' π = bt_leaf []⌝) with "[] Bor") as "Bor".
    { iIntros "!> !>". rewrite /uown_t /= /leaf_uniq /ofty_uniq. iSplit.
      - iIntros "[(%x' & %idx & -> & _ & B) $]". by iExists idx.
      - iIntros "[(%idx & B) $]". iExists x0, idx. iFrame. iPureIntro. split; [done|]. split; [done|].
        eapply ty_vvalid_pm_valid. rewrite prfn_wit_in in Hv'. exact Hv'. }
    iMod (llftl_sep_split with "LFT Bor") as "[Bor _]"; [done|].
    iMod (llftl_bor_freeze with "LFT Bor") as (idx) "Bor"; [done|].
    set y : ~~ (uniq_borₛ 𝔄) := (l', x0, ξi, d1, g1, idx).
    iDestruct (llftl_bor_iff _ _ ((&uniq{κ'} ty)%T.(ty_gho_own) y d g tid) with "[] Bor")
      as "Bor".
    { iIntros "!> !>". iSplit.
      - iIntros "B". iFrame "I' B". rewrite prfn_wit_in. iFrame "Vp". iPureIntro.
        split; [by rewrite prfn_wit_in in Hv'|lia].
      - by iIntros "(_ & _ & _ & _ & $)". }
    iMod (llftl_bor_guarded_extract _ _ _ _ ((&uniq{κ'} ty)%T.(ty_gho_pers) y d g tid)
      with "LFT Gκ G Bor []") as "(G & Bor & Pers)"; [done| |].
    { iIntros "!> Gho". iApply (ty_gho_pers_impl with "Gho"). }
    iModIntro. iNext. iDestruct "Pers" as "#Pers".
    iMod (ty_share (&uniq{κ'} ty)%T with "LFT Incl Pers Gκ G Bor") as "Shr";
      [rewrite /lazyE in H0; solve_ndisj|].
    iModIntro. iApply (step_fupdN_nmono (d + 2) (S (S (d + d)))); [lia|].
    iApply step_fupdN_add. iApply (step_fupdN_wand with "Shr"). iIntros "Upd".
    iApply (step_fupdN_nmono 2); [done|]. simpl. iMod "Upd" as "[G #Shr]".
    iDestruct "Shr" as "(_ & _ & _ & #Gpt & #Tok & Shr)". simpl.
    iModIntro. iNext. iModIntro. iModIntro. iNext. iModIntro. iModIntro.
    iFrame "G". rewrite /view_uniq. iFrame "I'".
    iSplitR; [done|]. iSplitR; [iExact "Vp"|].
    iSplitR; [by iApply (ptr_vcell_grd_view with "W Gp")|]. iExists d1, g'.
    iSplit; [iPureIntro; lia|]. iSplitL.
    { rewrite /view_leaf. iExists x0. iSplit; [done|].
      iSplit; [iApply (vbytes_grd_later_mono with "Gpt"); lia|].
      by iApply (ty_shr_depth_mono with "Shr"). }
    iExists x0, idx.
    iSplit; [iDestruct "Tok" as "[Tok|$]"; iLeft; iApply (lguards_weaken_later with "Tok"); lia|].
    iDestruct "Pers" as "(_ & _ & _ & P)".
    by rewrite (uniq_pers_component_retarget _ x0 x0 _ d1 g' d1 g1).
  Qed.
  Lemma uniq_bnode_sep_pure {𝔅} bk m κ' (ty: type 𝔅) (T: iProp Σ)
      (C: positive → prfn 𝔅 → nat → nat → thread_id → thin_ptr → iProp Σ) (P: prfn 𝔅 → Prop)
      (Q: proph btree → Prop) l' r' ξi bπ d g tid l :
    uniq_bnodeb bk m κ' ty T (λ ξi r' tπ' d' g' tid l', (C ξi r' d' g' tid l' ∗ ⌜P r'⌝) ∗ ⌜Q tπ'⌝)%I
      (inr (l', r', ξi)) bπ d g tid l ⊣⊢
    uniq_bnodeb bk m κ' ty T (λ ξi r' tπ' d' g' tid l', C ξi r' d' g' tid l' ∗ ⌜Q tπ'⌝)%I
      (inr (l', r', ξi)) bπ d g tid l ∗ ▷^m ⌜P r'⌝.
  Proof.
    rewrite /uniq_bnodeb. iSplit.
    - iIntros "(%tπ' & B & V & Vp & Tm & Tc & Tk & H)".
      iAssert (▷^m (κ' ⊑ ty_lft ty ∗ ∃ d' g', ⌜S d' ≤ d ∧ g' ≤ g⌝ ∗ C ξi r' d' g' tid l' ∗ ⌜Q tπ'⌝) ∗
        ▷^m ⌜P r'⌝)%I with "[H]" as "[H P]".
      { rewrite -bi.laterN_sep. iNext.
        iDestruct "H" as "($ & %d' & %g' & ? & [C %] & %)". iSplitL; [|done]. iExists d', g'. iFrame.
        by iPureIntro. }
      iFrame "P". iExists tπ'. by iFrame.
    - iIntros "[(%tπ' & B & V & Vp & Tm & Tc & Tk & H) P]". iExists tπ'. iFrame "B V Vp Tm Tc Tk".
      iNext. iDestruct "P" as %?.
      iDestruct "H" as "($ & %d' & %g' & ? & C & %)". iExists d', g'. by iFrame.
  Qed.

  (** A nested unique borrow whose referent is a shared reference viewed as [lt]: a leaf of
      [shr_ty κ'' (lty_fold lt)] with the variants of its referent ([prfn_vin]): shared as in
      [share_view_uniq_leaf] (in parallel with the variants, taken out of the borrow); the view
      keeps no token ([lty_leafb] is [false]). *)
  Lemma share_view_uniq_shr {𝔄} (lt: lty 𝔄) κ'' κ' : share_view_stmt (UniqLty (ShrLty lt κ'') κ').
  Proof.
    iIntros (bk iv κ m segs x ζm q bπ d g g' tid l G E ??? Hl Hsg) "#LFT #PROPH #UNIQ #W #Gκ #Incl G Bor".
    have ?: ↑Nllft ⊆ E by (trans lazyE; [rewrite /lazyE; solve_ndisj|done]).
    destruct x as [[[[[l' x0] ξi] d0] g0] idx0].
    iDestruct (llftl_bor_iff _ _ (ltype_obownb bk true false false iv (UniqLty (OfTy (shr_ty κ'' (lty_fold lt))) κ') m
        (lty_pat (UniqLty (OfTy (shr_ty κ'' (lty_fold lt))) κ'))
        (lty_rfn (UniqLty (OfTy (shr_ty κ'' (lty_fold lt))) κ') (l', x0, ξi, d0, g0, idx0) ζm q)
        bπ d g tid l ∗ ▷^m ⌜lty_vin lt x0.2⌝) with "[] Bor") as "Bor".
    { iIntros "!> !>". cbn [ltype_obownb lty_rfn lty_fold lty_pat].
      cbn [uown_t lty_cpdb]. rewrite uniq_bnode_sep_pure. cbn [prfn_vin uniq_bor_current]. iSplit; iIntros "[$ $]". }
    iMod (llftl_sep_split with "LFT Bor") as "[Bu Bp]"; [done|].
    iMod (share_par E κ G (m + 2 * d + 3) _ ⌜lty_vin lt x0.2⌝%I with "Gκ G [Bu] [Bp]") as "Upd";
      [trans lazyE; [apply lazyE_NllftG|done]|..].
    { iIntros (Hh ?) "#Hκ Hh".
      iApply (share_view_uniq_leaf (shr_ty κ'' (lty_fold lt)) κ' with "LFT PROPH UNIQ W Hκ Incl Hh Bu");
        done. }
    { iIntros (Hh ?) "#Hκ Hh".
      iMod (llftl_bor_laterN_step with "LFT Hκ Hh Bp") as "Upd"; [done..|].
      iModIntro. iApply (step_fupdN_nmono m); [lia|]. iApply (step_fupdN_wand with "Upd").
      iIntros ">[Hh Bp]". iMod (llftl_bor_guarded_pers with "LFT Hκ Hh Bp") as "[$ >%Hp]"; [done|].
      by iModIntro. }
    iModIntro. iApply (step_fupdN_wand with "Upd"). iIntros ">[$ [V %Hvin]] !>".
    cbn [lty_view lty_fold lty_leafb lty_rfn lty_pat]. rewrite /view_uniq.
    iDestruct "V" as "($ & $ & $ & $ & %d1 & %g1 & % & V & _)". iExists d1, g1. iFrame "V". by iSplit.
  Qed.
End lty_share_view3.

Section lty_share_view4.
  Context `{!typeG Σ}.

  (** A nested unique borrow whose referent is compound: its body is unnested (pinned by
      the state of the compound place), its lazy contents are run, and the referent is
      shared into its view at [κ ⊓ κ'] (two steps per level). *)
  Lemma share_view_uniq_cpd {𝔄} (lt: lty 𝔄) κ' :
    lty_is_cpd lt → lty_uok URoot lt → lty_pmok lt → share_view_fstmt lt →
    share_view_stmt (UniqLty lt κ').
  Proof.
    iIntros (Hc Hs Hpm IH bk iv κ m segs x ζm q bπ d g g' tid l G E ???? Hsg) "#LFT #PROPH #UNIQ #W #Gκ #Incl G Bor".
    have ?: ↑Nllft ⊆ E by (trans lazyE; [rewrite /lazyE; solve_ndisj|done]).
    destruct x as [[[[[l' x0] ξi] d0] g0] idx0].
    rewrite /= /uniq_bnodeb /= /uown_t lty_cpdb_is_cpd; [|done].
    set r' := lty_rfn lt x0 ζm (false :: q).
    iMod (llftl_bor_freeze with "LFT Bor") as (tπ) "Bor"; [done|].
    iMod (llftl_sep_split with "LFT Bor") as "[Pt Bor]"; [done|].
    iMod (ptr_bcell_view with "LFT Pt") as (bsp) "#Gp"; [done|].
    iMod (llftl_sep_split with "LFT Bor") as "[Bv Bor]"; [done|].
    iMod (llftl_bor_guarded_pers with "LFT Gκ G Bv") as "[G >%Hv']"; [done|].
    iMod (llftl_sep_split with "LFT Bor") as "[Bvp Bor]"; [done|].
    iMod (llftl_bor_guarded_pers with "LFT Gκ G Bvp") as "[G >#Vp]"; [done|].
    have Hvx : ty_vvalid (lty_fold lt) l' x0.
    { erewrite ty_vvalid_pmeta; [exact Hv'|]. by rewrite -/(prfn_pmeta _) lty_rfn_pmeta. }
    have Hvb : ptr_valid_range l' (syn_vbsize (prfn_wit r')).
    { rewrite (syn_vbsize_pmeta (prfn_wit r') x0); [by eapply ty_vvalid_vbsize|].
      by rewrite -/(prfn_pmeta _) lty_rfn_pmeta. }
    iMod (llftl_sep_split with "LFT Bor") as "[_ Bor]"; [done|].
    iMod (llftl_sep_split with "LFT Bor") as "[_ Bor]"; [done|].
    iMod (llftl_sep_split with "LFT Bor") as "[_ Bor]"; [done|].
    iMod (llftl_bor_laterN_step with "LFT Gκ G Bor") as "Upd"; [done..|].
    rewrite -!Nat.add_assoc. iApply step_fupdN_add. iModIntro.
    iApply (step_fupdN_wand with "Upd"). iIntros "Upd".
    iApply (step_fupdN_nmono (S (2 * d + 2))); [lia|]. cbn [Nat.iter].
    iMod "Upd" as "[G Bor]".
    iMod (llftl_bor_guarded_extract _ _ _ _
      (κ' ⊑ ty_lft (lty_fold lt))%I
      with "LFT Gκ G Bor []") as "(G & Bor & #I')"; [done| |].
    { iIntros "!> ($ & _)". }
    iMod (llftl_sep_split with "LFT Bor") as "[_ Bor]"; [done|].
    iMod (llftl_bor_freeze with "LFT Bor") as (d1) "Bor"; [done|].
    iMod (llftl_bor_freeze with "LFT Bor") as (g1) "Bor"; [done|].
    iMod (llftl_sep_split with "LFT Bor") as "[Bp Bor]"; [done|].
    iMod (llftl_bor_guarded_pers with "LFT Gκ G Bp") as "[G >[%Hd1 %Hg1]]"; [done|].
    iMod (llftl_sep_split with "LFT Bor") as "[_ Bor]"; [done|].
    have ?: Inhabited (~~𝔄) := populate x0. have ?: Inhabited Idx := populate idx_dummy.
    rewrite /cpd_own_t /cpd_state.
    iMod (llftl_bor_freeze with "LFT Bor") as (x₀) "Bor"; [done|].
    iMod (llftl_bor_freeze with "LFT Bor") as (κp) "Bor"; [done|].
    iMod (llftl_bor_freeze with "LFT Bor") as (γ) "Bor"; [done|].
    iMod (llftl_bor_freeze with "LFT Bor") as (γf) "Bor"; [done|].
    iMod (llftl_bor_freeze with "LFT Bor") as (idx) "Bor"; [done|].
    iMod (llftl_bor_freeze with "LFT Bor") as (ζl) "Bor"; [done|].
    set node := ltype_obown true false true false lt 0.
    set P := cpd_gbody κp γf (lty_fold lt) (syn_pmeta x₀) node tid l'.
    set c := uniq_cell x₀ d1 g1 γ.
    iMod (llftl_bor_guarded_extract _ _ _ _ ⌜cpd_meta (lty_fold lt) r' x₀ l'⌝%I
      with "LFT Gκ G Bor []") as "(G & Bor & >%Hcm)"; [done| |].
    { iIntros "!> (_ & _ & $ & _)". }
    iMod (llftl_bor_guarded_extract _ _ _ _ (prfn_mobs r')
      with "LFT Gκ G Bor []") as "(G & Bor & #Mo)"; [done| |].
    { iIntros "!> (_ & _ & _ & $ & _)". }
    iMod (llftl_bor_guarded_extract _ _ _ _
      (proph_idx_bor_gen κ' (uniq_prvar x₀ ξi) idx P)%I
      with "LFT Gκ G Bor []") as "(G & Bor & #IBor)"; [done| |].
    { iIntros "!> (_ & _ & _ & _ & _ & _ & _ & _ & $)". }
    iDestruct (llftl_bor_iff _ _ ((cpd_rtok (uniq_prvar x₀ ξi) c idx ζl ∗
      (ghost_var γ (1/2) (lstate_t (lty_pat lt) r' tπ) ∗ cpd_tok γf)) ∗
      (uniq_pat_lft κ' κp ∗ ⌜prfn_rsv r' ζl⌝ ∗ ⌜cpd_meta (lty_fold lt) r' x₀ l'⌝ ∗ prfn_mobs r' ∗
        ⌜prfn_bdep r' tπ⌝ ∗ ⧗1 ∗
        proph_idx_bor_gen κ' (uniq_prvar x₀ ξi) idx P)) with "[] Bor") as "Bor".
    { iIntros "!> !>". iSplit.
      - iIntros "($ & $ & $ & $ & $ & ($ & $) & $ & $ & $)".
      - iIntros "[($ & $ & $) ($ & $ & $ & $ & $ & $ & $)]". }
    iMod (llftl_sep_split with "LFT Bor") as "[Bor _]"; [done|].
    iModIntro. iNext. iDestruct "IBor" as "#IBor". iDestruct "Mo" as "#Mo".
    iMod (cpd_rtok_unnest E κ' κ (uniq_prvar x₀ ξi) c idx ζl P _
      (λ wπ, ⌜∀ π, bt_bytes (tπ π) = (wπ π).2.1⌝ ∗ ⌜∀ π, (wπ π).1 = prfn_den r' π⌝ ∗
        ⌜prfn_bok r' tπ⌝ ∗ pat_ok κp (lty_pat lt) ∗ ghost_var γ (1/2) (lstate_t (lty_pat lt) r' tπ) ∗
        cpd_contents κp (lty_fold lt) (syn_pmeta x₀) node (lty_pat lt) r' tπ d1 g1 tid l')%I
      (λ wπ, ghost_var γ (1/2) (lstate_t (lty_pat lt) r' tπ) ∗ cpd_tok γf)%I
      with "LFT IBor [] Bor") as (wπ) "Bor"; [done| |].
    { iNext. iApply cpd_gbody_pin. }
    iDestruct (llftl_bor_iff _ _ ((⌜∀ π, bt_bytes (tπ π) = (wπ π).2.1⌝ ∗
      ⌜∀ π, (wπ π).1 = prfn_den r' π⌝ ∗ ⌜prfn_bok r' tπ⌝ ∗
      ghost_var γ (1/2) (lstate_t (lty_pat lt) r' tπ)) ∗
      (pat_ok κp (lty_pat lt) ∗
       cpd_contents κp (lty_fold lt) (syn_pmeta x₀) node (lty_pat lt) r' tπ d1 g1 tid l'))
      with "[] Bor") as "Bor".
    { iIntros "!> !>". iSplit; [iIntros "(A & B & C & D & E & F)"|iIntros "((A & B & C & E) & D & F)"];
        iFrame. }
    iMod (llftl_sep_split with "LFT Bor") as "[_ Bor]"; [done|].
    iAssert (G &&{↑NllftG}&&> @[κ ⊓ κ'])%I as "#Gκκ".
    { iApply (guards_transitive with "Gκ"). iApply llftl_incl_glb; [iApply guards_refl|].
      iApply llftl_incl_trans; [iApply "Incl"|]. iApply llftl_intersect_incl_l. }
    iAssert (@[κ ⊓ κ'] &&{↑NllftG}&&> @[ty_lft (lty_fold lt)])%I as "#Gty".
    { iApply llftl_incl_trans; [iApply llftl_intersect_incl_r|]. iApply "I'". }
    iMod (llftl_bor_cpd_contents_step E (κ ⊓ κ') κp (lty_fold lt) (syn_pmeta x₀) node
      (lty_pat lt) r' tπ d1 g1 tid l' G
      (λ tπ', ⟨π, pbrel (prfn_den r' π) (bt_bytes (tπ' π))⟩%I) _ _
      ltac:(solve_ndisj) H0 with "LFT Gκκ Gty [] [] G Bor") as "Upd".
    { iIntros (tπ') "N". iMod (ltype_bown_obs_keep lt URoot true with "Mo N") as "(#O & _ & N)";
        [done|by apply lty_uok_bok|apply lty_rok_rfn|]. iModIntro. by iFrame "O N". }
    { iIntros "!>" (tπ' Hag) "#O #Ok [⧖ N]".
      iDestruct (cpd_contents_eager_fat with "LFT PROPH UNIQ Ok ⧖ O N") as "[_ C]";
        [done|by right|].
      iApply (leaf_contents_ext with "C"); [done|]. intros π. by rewrite Hag. }
    iModIntro. iApply (step_fupdN_nmono (S (2 * d1 + 3))); [lia|]. cbn [Nat.iter].
    iModIntro. iNext. iMod "Upd" as "(%tπ' & _ & Bor & G)".
    iMod (llftl_sep_split with "LFT Bor") as "[_ Bor]"; [done|].
    iMod (llftl_sep_split with "LFT Bor") as "[_ Bor]"; [done|].
    iAssert (κ ⊓ κ' ⊑ ty_lft (lty_fold lt))%I as "#Incl2".
    { iApply "Gty". }
    iMod (IH false (κ ⊓ κ') 0 x0 ζm (false :: q) tπ' d1 g1 g' tid l' G E _ H0 ltac:(lia) Hvx
      with "LFT PROPH UNIQ Gκκ Incl2 G Bor") as "Upd".
    iModIntro. iApply (step_fupdN_wand with "Upd"). iIntros ">[$ V] !>".
    rewrite /view_uniq. iFrame "I'".
    iSplitR; [iPureIntro; first [done|exact Hvx|exact Hv']|]. iSplitR; [iExact "Vp"|].
    iSplitR; [by iApply (ptr_vcell_grd_view with "W Gp")|]. iExists d1, g'. iSplit; [iPureIntro; lia|].
    iFrame "V". by destruct lt.
  Qed.

  (** A nested unique borrow whose referent is a blocked leaf ([UniqBlocked], [ShrBlocked]): as
      [share_view_uniq_cpd], its body (a compound body of one node, [uniq_blocked_uniq],
      [shr_blocked_uniq]) is unnested, its lazy contents are run, and its blocked node is viewed at
      [κ ⊓ κ'] ([share_view_funiq_blocked], [share_view_fshrblk]). One proof for the two. *)
  Local Lemma share_view_uniq_leaf_gen {𝔄} (ty: type 𝔄) α κ' :
    share_view_stmt (UniqLty (UniqBlocked ty α) κ') ∧
    share_view_stmt (UniqLty (ShrBlocked (OfTy ty) α) κ').
  Proof.
    split_and!;
    lazymatch goal with |- share_view_stmt (UniqLty ?lt _) =>
    let pat := lazymatch lt with
      | ShrBlocked _ _ => constr:(PatShrBlocked α PatLeaf) | _ => constr:(PatUniqBlocked α) end in
      iIntros (bk iv κ m segs x ζm q bπ d g g' tid l G E ???? Hsg) "#LFT #PROPH #UNIQ #W #Gκ #Incl G Bor";
      have ?: ↑Nllft ⊆ E; [trans lazyE; [rewrite /lazyE; solve_ndisj|done]|];
      destruct x as [[[[[l' x0] ξi] d0] g0] idx0];
      rewrite /= /uniq_bnodeb /= /uown_t /=;
      set r' := lty_rfn lt x0 ζm (false :: q);
      iMod (llftl_bor_freeze with "LFT Bor") as (tπo) "Bor"; [done|];
      iMod (llftl_sep_split with "LFT Bor") as "[Pt Bor]"; [done|];
      iMod (ptr_bcell_view with "LFT Pt") as (bsp) "#Gp"; [done|];
      iMod (llftl_sep_split with "LFT Bor") as "[Bv Bor]"; [done|];
      iMod (llftl_bor_guarded_pers with "LFT Gκ G Bv") as "[G >%Hv']"; [done|];
      iMod (llftl_sep_split with "LFT Bor") as "[Bvp Bor]"; [done|];
      iMod (llftl_bor_guarded_pers with "LFT Gκ G Bvp") as "[G >#Vp]"; [done|];
      have Hvx : ty_vvalid ty l' x0; [erewrite ty_vvalid_pmeta; [exact Hv'|]; by rewrite /r' /= prfn_wit_inl ?blk_rfn_wit|];
      have Hvb : ptr_valid_range l' (syn_vbsize (prfn_wit r'));
        [rewrite (syn_vbsize_pmeta (prfn_wit r') x0); [by eapply ty_vvalid_vbsize|];
            by rewrite /r' /= prfn_wit_inl ?blk_rfn_wit|];
      iMod (llftl_sep_split with "LFT Bor") as "[_ Bor]"; [done|];
      iMod (llftl_sep_split with "LFT Bor") as "[_ Bor]"; [done|];
      iMod (llftl_sep_split with "LFT Bor") as "[_ Bor]"; [done|];
      iMod (llftl_bor_laterN_step with "LFT Gκ G Bor") as "Upd"; [done..|];
      rewrite -!Nat.add_assoc; iApply step_fupdN_add; iModIntro;
      iApply (step_fupdN_wand with "Upd"); iIntros "Upd";
      iApply (step_fupdN_nmono (S (2 * d + 2))); [lia|]; cbn [Nat.iter];
      iMod "Upd" as "[G Bor]";
      iMod (llftl_bor_guarded_extract _ _ _ _ (κ' ⊑ ty_lft ty)%I
        with "LFT Gκ G Bor []") as "(G & Bor & #I')"; [done|iIntros "!> ($ & _)"|];
      iMod (llftl_sep_split with "LFT Bor") as "[_ Bor]"; [done|];
      iMod (llftl_bor_freeze with "LFT Bor") as (d1) "Bor"; [done|];
      iMod (llftl_bor_freeze with "LFT Bor") as (g1) "Bor"; [done|];
      iMod (llftl_sep_split with "LFT Bor") as "[Bp Bor]"; [done|];
      iMod (llftl_bor_guarded_pers with "LFT Gκ G Bp") as "[G >[%Hd1 %Hg1]]"; [done|];
      iMod (llftl_sep_split with "LFT Bor") as "[Bor _]"; [done|];
      lazymatch lt with
      | ShrBlocked _ _ => iMod (llftl_sep_split with "LFT Bor") as "[_ Bor]"; [done|]
      | _ => idtac
      end;
      have ?: Inhabited (~~𝔄) := populate x0; have ?: Inhabited Idx := populate idx_dummy;
      have ?: Inhabited (proph btree) := populate (λ _, bt_leaf []);
      lazymatch lt with
      | ShrBlocked _ _ =>
        iDestruct (llftl_bor_iff _ _ (∃ tπ, cpd_own_t κ' ξi ty pat (leaf_cnode ty) r' tπ
          d1 g1 tid l') with "[] Bor") as "Bor";
          [iIntros "!> !>"; rewrite /= /shr_blocked_uniq /= cpd_own_ex; by (iSplit; iIntros "$")|]
      | _ =>
        iDestruct (llftl_bor_iff _ _ (∃ tπ, cpd_own_t κ' ξi ty pat (leaf_cnode ty) r' tπ
          d1 g1 tid l') with "[] Bor") as "Bor";
          [iIntros "!> !>"; rewrite /= /uniq_blocked_uniq /= cpd_own_ex; by (iSplit; iIntros "$")|]
      end;
      iMod (llftl_bor_freeze with "LFT Bor") as (tπ) "Bor"; [done|];
      rewrite /cpd_own_t /cpd_state;
      iMod (llftl_bor_freeze with "LFT Bor") as (x₀) "Bor"; [done|];
      iMod (llftl_bor_freeze with "LFT Bor") as (κp) "Bor"; [done|];
      iMod (llftl_bor_freeze with "LFT Bor") as (γ) "Bor"; [done|];
      iMod (llftl_bor_freeze with "LFT Bor") as (γf) "Bor"; [done|];
      iMod (llftl_bor_freeze with "LFT Bor") as (idx) "Bor"; [done|];
      iMod (llftl_bor_freeze with "LFT Bor") as (ζl) "Bor"; [done|];
      set node := leaf_cnode ty;
      set P := cpd_gbody κp γf ty (syn_pmeta x₀) node tid l';
      set c := uniq_cell x₀ d1 g1 γ;
      iMod (llftl_bor_guarded_extract _ _ _ _ ⌜cpd_meta ty r' x₀ l'⌝%I
        with "LFT Gκ G Bor []") as "(G & Bor & >%Hcm)"; [done|iIntros "!> (_ & _ & $ & _)"|];
      iMod (llftl_bor_guarded_extract _ _ _ _ (prfn_mobs r')
        with "LFT Gκ G Bor []") as "(G & Bor & #Mo)"; [done|iIntros "!> (_ & _ & _ & $ & _)"|];
      iMod (llftl_bor_guarded_extract _ _ _ _
        (proph_idx_bor_gen κ' (uniq_prvar x₀ ξi) idx P)%I
        with "LFT Gκ G Bor []") as "(G & Bor & #IBor)";
        [done|iIntros "!> (_ & _ & _ & _ & _ & _ & _ & _ & $)"|];
      iDestruct (llftl_bor_iff _ _ ((cpd_rtok (uniq_prvar x₀ ξi) c idx ζl ∗
        (ghost_var γ (1/2) (lstate_t pat r' tπ) ∗ cpd_tok γf)) ∗
        (uniq_pat_lft κ' κp ∗ ⌜prfn_rsv r' ζl⌝ ∗ ⌜cpd_meta ty r' x₀ l'⌝ ∗ prfn_mobs r' ∗
          ⌜prfn_bdep r' tπ⌝ ∗ ⧗1 ∗
          proph_idx_bor_gen κ' (uniq_prvar x₀ ξi) idx P)) with "[] Bor") as "Bor";
        [iIntros "!> !>"; iSplit;
          [iIntros "($ & $ & $ & $ & $ & ($ & $) & $ & $ & $)"
          |iIntros "[($ & $ & $) ($ & $ & $ & $ & $ & $ & $)]"]|];
      iMod (llftl_sep_split with "LFT Bor") as "[Bor _]"; [done|];
      iModIntro; iNext; iDestruct "IBor" as "#IBor"; iDestruct "Mo" as "#Mo";
      iMod (cpd_rtok_unnest E κ' κ (uniq_prvar x₀ ξi) c idx ζl P _
        (λ wπ, ⌜∀ π, bt_bytes (tπ π) = (wπ π).2.1⌝ ∗ ⌜∀ π, (wπ π).1 = prfn_den r' π⌝ ∗
          ⌜prfn_bok r' tπ⌝ ∗ pat_ok κp pat ∗ ghost_var γ (1/2) (lstate_t pat r' tπ) ∗
          cpd_contents κp ty (syn_pmeta x₀) node pat r' tπ d1 g1 tid l')%I
        (λ wπ, ghost_var γ (1/2) (lstate_t pat r' tπ) ∗ cpd_tok γf)%I
        with "LFT IBor [] Bor") as (wπ) "Bor"; [done|iNext; iApply cpd_gbody_pin|];
      iDestruct (llftl_bor_iff _ _ ((⌜∀ π, bt_bytes (tπ π) = (wπ π).2.1⌝ ∗
        ⌜∀ π, (wπ π).1 = prfn_den r' π⌝ ∗ ⌜prfn_bok r' tπ⌝ ∗
        ghost_var γ (1/2) (lstate_t pat r' tπ)) ∗
        (pat_ok κp pat ∗
         cpd_contents κp ty (syn_pmeta x₀) node pat r' tπ d1 g1 tid l'))
        with "[] Bor") as "Bor";
        [iIntros "!> !>"; iSplit; [iIntros "(A & B & C & D & E & F)"|iIntros "((A & B & C & E) & D & F)"];
          iFrame|];
      iMod (llftl_sep_split with "LFT Bor") as "[_ Bor]"; [done|];
      iAssert (G &&{↑NllftG}&&> @[κ ⊓ κ'])%I as "#Gκκ";
        [iApply (guards_transitive with "Gκ"); iApply llftl_incl_glb; [iApply guards_refl|];
         iApply llftl_incl_trans; [iApply "Incl"|]; iApply llftl_intersect_incl_l|];
      iAssert (@[κ ⊓ κ'] &&{↑NllftG}&&> @[ty_lft ty])%I as "#Gty";
        [iApply llftl_incl_trans; [iApply llftl_intersect_incl_r|]; iApply "I'"|];
      iMod (llftl_bor_cpd_contents_step E (κ ⊓ κ') κp ty (syn_pmeta x₀) node
        pat r' tπ d1 g1 tid l' G
        (λ tπ', ⟨π, pbrel (prfn_den r' π) (bt_bytes (tπ' π))⟩%I) _ _
        ltac:(solve_ndisj) H0 with "LFT Gκκ Gty [] [] G Bor") as "Upd";
        [iIntros (tπ') "N"; iMod (ltype_bown_obs_keep (iv:=false) (o:=true) lt URoot true with "Mo N") as "(#O & _ & N)";
           [done|done|apply (lty_rok_rfn lt)|]; iModIntro; by iFrame "O N"
        |iIntros "!>" (tπ' Hag) "#O #Ok [⧖ N]";
         destruct Hcm as (Hm0 & _ & _); rewrite /r' /= prfn_pmeta_inl /= in Hm0; rewrite -Hm0;
         lazymatch lt with
         | ShrBlocked _ _ => iDestruct (cpd_contents_shrblk_leaf with "⧖ N") as "[_ C]"
         | _ => iDestruct (cpd_contents_blk_leaf with "⧖ N") as "[_ C]"
         end;
         iApply (leaf_contents_ext with "C"); [done|]; intros π; by rewrite Hag
        |];
      iModIntro; iApply (step_fupdN_nmono (S (2 * d1 + 3))); [lia|]; cbn [Nat.iter];
      iModIntro; iNext; iMod "Upd" as "(%tπ' & _ & Bor & G)";
      iMod (llftl_sep_split with "LFT Bor") as "[_ Bor]"; [done|];
      iMod (llftl_sep_split with "LFT Bor") as "[_ Bor]"; [done|];
      iAssert (κ ⊓ κ' ⊑ ty_lft ty)%I as "#Incl2"; [iApply "Gty"|];
      let fatl := lazymatch lt with
        | ShrBlocked _ _ => constr:(share_view_fshrblk ty α) | _ => constr:(share_view_funiq_blocked' ty α)
        end in
      iMod (fatl false (κ ⊓ κ') 0 x0 ζm (false :: q) tπ' d1 g1 g' tid l' G E _ H0 ltac:(lia) Hvx
        with "LFT PROPH UNIQ Gκκ Incl2 G Bor") as "Upd";
      iModIntro; iApply (step_fupdN_wand with "Upd"); iIntros ">[$ V] !>";
      rewrite /view_uniq; iFrame "I'";
      iSplitR; [iPureIntro; first [done|exact Hvx|exact Hv']|]; iSplitR; [iExact "Vp"|];
      iSplitR; [by iApply (ptr_vcell_grd_view with "W Gp")|]; iExists d1, g'; iSplit; [iPureIntro; lia|];
      by iFrame "V"
    end.
  Qed.

  Lemma share_view_uniq_blk {𝔄} (ty: type 𝔄) α κ' : share_view_stmt (UniqLty (UniqBlocked ty α) κ').
  Proof. exact (proj1 (share_view_uniq_leaf_gen ty α κ')). Qed.

  Lemma share_view_uniq_shrblk {𝔄} (ty: type 𝔄) β κ' : share_view_stmt (UniqLty (ShrBlocked (OfTy ty) β) κ').
  Proof. exact (proj2 (share_view_uniq_leaf_gen ty β κ')). Qed.


  (** ** Slice places: their elements are shared in parallel ([share_par]). *)

  (** The bytes of two places side by side. *)
  Lemma sv_bytes_at_app κ κ1 κ2 X1 X2 (nc1 nc2: bool) (b1 b2: proph (list fbyte)) (n1 n2 g: nat) l :
    (∀ π, length (b1 π) = n1) →
    κ ⊑ κ1 -∗ κ ⊑ κ2 -∗
    sv_bytes_at κ1 X1 nc1 b1 n1 g l -∗ sv_bytes_at κ2 X2 nc2 b2 n2 g (l +ₗ n1) -∗
    sv_bytes_at κ (filter (λ k, k < n1)%nat X1 ++ ((λ k, n1 + k)%nat <$> X2)) (nc1 && nc2)
      (λ π, b1 π ++ b2 π) (n1 + n2) g l.
  Proof.
    iIntros (Hl1) "#I1 #I2 [[%Ha1 %Ha2] #G1] [[%Hb1 %Hb2] #G2]".
    set X := filter (λ k, k < n1)%nat X1 ++ ((λ k, n1 + k)%nat <$> X2).
    have HX1 : ∀ k, (k < n1)%nat → k ∉ X → k ∉ X1.
    { intros k Hk Hx Hx1. apply Hx, elem_of_app. left. by apply elem_of_list_filter. }
    have HX2 : ∀ k, (n1 ≤ k)%nat → k ∉ X → (k - n1)%nat ∉ X2.
    { intros k Hk Hx Hx2. apply Hx, elem_of_app. right. apply elem_of_list_fmap.
      exists (k - n1)%nat. split; [lia|done]. }
    iSplit.
    - iPureIntro. cbn beta. split.
      + intros π k Hk Hx. destruct (decide (k < n1)%nat) as [Hlt|Hge].
        * rewrite !lookup_app_l ?Hl1 //. by apply Ha1, HX1.
        * rewrite !lookup_app_r ?Hl1; [|lia|lia]. apply Hb1; [lia|]. apply HX2; [lia|done].
      + intros Hnc k fb Hk Hx. apply andb_True in Hnc as [Hn1 Hn2].
        destruct (decide (k < n1)%nat) as [Hlt|Hge].
        * rewrite lookup_app_l ?Hl1 //. apply (Ha2 Hn1 k fb Hlt). by apply HX1.
        * rewrite lookup_app_r ?Hl1; [|lia]. apply (Hb2 Hn2 (k - n1)%nat fb); [lia|].
          apply HX2; [lia|done].
    - iIntros "!>" (k fb Hk Hx). cbn beta. destruct (decide (k < n1)%nat) as [Hlt|Hge].
      + rewrite lookup_app_l ?Hl1 //. iIntros (Hfb).
        iApply (guards_transitive_right with "I1"). iApply ("G1" with "[//] [%] [//]"). by apply HX1.
      + rewrite lookup_app_r ?Hl1; [|lia]. iIntros (Hfb).
        iDestruct ("G2" $! (k - n1)%nat fb with "[%] [%] [//]") as "G"; [lia|apply HX2; [lia|done]|].
        rewrite shift_thin_ptr_assoc_nat (_: (n1 + (k - n1))%nat = k); [|lia].
        iApply (guards_transitive_right with "I2 G").
  Qed.

  Lemma sv_bytes_app κ κ1 κ2 Xe1 Xe2 (nu1 nu2 nc1 nc2: bool) (b1 b2: proph (list fbyte)) (n1 n2 g: nat) l :
    (∀ π, length (b1 π) = n1) →
    κ ⊑ κ1 -∗ κ ⊑ κ2 -∗
    sv_bytes κ1 Xe1 nu1 nc1 b1 n1 g l -∗ sv_bytes κ2 Xe2 nu2 nc2 b2 n2 g (l +ₗ n1) -∗
    sv_bytes κ (Xe1 ++ ((λ k, n1 + k)%nat <$> Xe2)) (nu1 && nu2) (nc1 && nc2)
      (λ π, b1 π ++ b2 π) (n1 + n2) g l.
  Proof.
    iIntros (Hl1) "#I1 #I2 (%X1 & %H1 & #S1) (%X2 & %H2 & #S2)".
    iExists _. iSplit; [|iApply (sv_bytes_at_app with "I1 I2 S1 S2"); done].
    iPureIntro. intros Hnu k Hk Hn. apply andb_True in Hnu as [Hu1 Hu2].
    apply elem_of_app in Hk as [Hk|Hk].
    - apply elem_of_list_filter in Hk as [Hlt Hk]. apply elem_of_app. left. by apply H1.
    - apply elem_of_list_fmap in Hk as (k' & -> & Hk'). apply elem_of_app. right.
      apply elem_of_list_fmap. exists k'. split; [done|]. apply H2; [done|done|lia].
  Qed.

  Lemma sv_bytes_excl_mono κ Xe Xe' (nu nc: bool) (bπ: proph (list fbyte)) (n g: nat) l :
    (∀ k, k ∈ Xe → k < n → k ∈ Xe') → sv_bytes κ Xe nu nc bπ n g l -∗ sv_bytes κ Xe' nu nc bπ n g l.
  Proof.
    iIntros (HX) "(%X & %H & S)". iExists X. iFrame "S". iPureIntro.
    intros Hu k Hk Hn. apply HX; [by apply H|done].
  Qed.

  Lemma sv_bytes_nc_mono κ Xe (nu nc nc': bool) (bπ: proph (list fbyte)) (n g: nat) l :
    (nc' → nc) → sv_bytes κ Xe nu nc bπ n g l -∗ sv_bytes κ Xe nu nc' bπ n g l.
  Proof.
    iIntros (Hc) "(%X & %H & [[%H1 %H2] G])". iExists X. iSplit; [done|]. iFrame "G". iPureIntro.
    split; [done|]. intros Hn'. by apply H2, Hc.
  Qed.

  Lemma sv_bytes_proph κ Xe (nu nc: bool) (bπ bπ': proph (list fbyte)) (n g: nat) l :
    (∀ π, bπ' π = bπ π) → sv_bytes κ Xe nu nc bπ n g l -∗ sv_bytes κ Xe nu nc bπ' n g l.
  Proof.
    iIntros (Hb) "(%X & %H & S)". iExists X. iSplit; [done|]. by iApply (sv_bytes_at_proph with "S").
  Qed.

  Local Lemma elem_of_arr_excl (Xe: list nat) sz n k :
    k ∈ concat ((λ j, (λ k, j * sz + k)%nat <$> Xe) <$> seq 0 n) ↔
    ∃ j k', (j < n)%nat ∧ k' ∈ Xe ∧ k = (j * sz + k')%nat.
  Proof.
    rewrite elem_of_concat_lookup. split.
    - intros (ys & (j & Hj) & Hk). rewrite list_lookup_fmap in Hj.
      destruct (seq 0 n !! j) as [j'|] eqn:Hs; [|done]. injection Hj as <-.
      apply lookup_seq in Hs as [-> Hj]. apply elem_of_list_fmap in Hk as (k' & -> & Hk').
      by exists j, k'.
    - intros (j & k' & Hj & Hk' & ->). exists ((λ k, j * sz + k)%nat <$> Xe). split.
      + exists j. by rewrite list_lookup_fmap lookup_seq_lt.
      + apply elem_of_list_fmap. by exists k'.
  Qed.

  (** The bytes of the elements of an array, of [sz] bytes each. *)
  Lemma sv_bytes_elems κ κe Xe (nc: bool) (bπs: list (proph (list fbyte))) (sz g: nat) l :
    (∀ j bπ', bπs !! j = Some bπ' → ∀ π, length (bπ' π) = sz) →
    κ ⊑ κe -∗
    ([∗ list] j ↦ bπ' ∈ bπs, sv_bytes κe Xe true nc bπ' sz g (l +ₗ (j * sz)%nat)) -∗
    sv_bytes κ (concat ((λ j, (λ k, j * sz + k)%nat <$> Xe) <$> seq 0 (length bπs))) true nc
      (λ π, concat ((λ bπ', bπ' π) <$> bπs)) (length bπs * sz) g l.
  Proof.
    iIntros (Hlen) "#I Ss". iInduction bπs as [|bπ bπs] "IH" forall (l Hlen).
    - iExists []. iSplit; [iPureIntro; set_solver|]. iApply sv_bytes_at_all. intros k Hk. simpl in Hk. lia.
    - rewrite big_sepL_cons. iDestruct "Ss" as "[S0 Ss]".
      iDestruct ("IH" $! (l +ₗ sz) with "[%] [Ss]") as "Sr".
      { intros j bπ' Hj. by apply (Hlen (S j)). }
      { iApply (big_sepL_impl with "Ss"). iIntros "!>" (j bπ' _) "S".
        rewrite shift_thin_ptr_assoc_nat (_: (sz + j * sz = S j * sz)%nat); [done|lia]. }
      rewrite Nat.mul_0_l shift_thin_ptr_0_nat.
      iDestruct (sv_bytes_app _ κe κ with "I [] S0 Sr") as "S"; [by apply (Hlen 0)|iApply lft_incl_refl|].
      iApply (sv_bytes_nc_mono _ _ _ (nc && nc)); [by intros ?; apply andb_True|].
      iApply (sv_bytes_proph with "[S]"); [|iApply (sv_bytes_excl_mono with "S")].
      { intros π. done. }
      intros k Hk _. apply elem_of_arr_excl. apply elem_of_app in Hk as [Hk|Hk].
      + exists 0%nat, k. split_and!; [simpl; lia|done|lia].
      + apply elem_of_list_fmap in Hk as (k' & -> & Hk').
        apply elem_of_arr_excl in Hk' as (j & k'' & Hj & Hk'' & ->).
        exists (S j), k''. split_and!; [simpl; lia|done|simpl; lia].
  Qed.

  Local Lemma bor_big_sepL2_share {A B} E κ G n (Φ Ψ: nat → A → B → iProp Σ)
      (xs: list A) (ys: list B) :
    Timeless G → ↑NllftG ⊆ E → ↑Nllft ⊆ E →
    ⊢ llft_ctx -∗
      □ (∀ j x y H, ⌜xs !! j = Some x⌝ -∗ ⌜ys !! j = Some y⌝ -∗ ⌜Timeless H⌝ -∗
        (H &&{↑NllftG}&&> @[κ]) -∗ H -∗ &{κ} (Φ j x y) ={E}=∗ |={E}▷=>^n |={E}=> H ∗ Ψ j x y) -∗
      (G &&{↑NllftG}&&> @[κ]) -∗ G -∗ &{κ} ([∗ list] j ↦ x; y ∈ xs; ys, Φ j x y) ={E}=∗
      |={E}▷=>^n |={E}=> G ∗ [∗ list] j ↦ x; y ∈ xs; ys, Ψ j x y.
  Proof.
    revert Φ Ψ G ys. induction xs as [|x xs IH]; intros Φ Ψ G ys HG HE HE';
      iIntros "#LFT #Hsh #Gκ G Bor".
    - destruct ys as [|y ys].
      { iModIntro. iApply step_fupdN_intro; [done|]. iApply bi.laterN_intro. iModIntro. by iFrame. }
      simpl. iMod (llftl_bor_acc_guarded with "LFT Bor Gκ G") as "[>[] _]"; done.
    - destruct ys as [|y ys].
      { simpl.
        iMod (llftl_bor_acc_guarded with "LFT Bor Gκ G") as "[>[] _]"; done. }
      rewrite big_sepL2_cons. iMod (llftl_sep_split with "LFT Bor") as "[B1 B2]"; [done|].
      iMod (share_par E κ G n with "Gκ G [B1] [B2]") as "Upd"; [done|..].
      { iIntros (Hh ?) "#Hκ Hh". iApply ("Hsh" $! 0 x y with "[//] [//] [//] Hκ Hh B1"). }
      { iIntros (Hh ?) "#Hκ Hh".
        iApply (IH (λ j, Φ (S j)) (λ j, Ψ (S j)) Hh ys with "LFT [] Hκ Hh B2"); [done..|].
        iIntros "!>" (j x' y' H' Hj Hj' ?). iApply ("Hsh" $! (S j) x' y' H' with "[//] [//] [//]"). }
      iModIntro. iApply (step_fupdN_wand with "Upd"). iIntros ">[$ [V1 V2]] !>".
      rewrite big_sepL2_cons. iFrame.
  Qed.

  Local Lemma ptr_valid_range_elem l n sz j :
    j < n → ptr_valid_range l (n * sz) → ptr_valid_range (l +ₗ (j * sz)%nat) sz.
  Proof. intros ??. eapply ptr_valid_range_shift; [done|nia]. Qed.

  Lemma share_view_slice {𝔄} (lt: lty 𝔄) : share_view_bstmt lt → share_view_stmt (SliceLty lt).
  Proof.
    iIntros (IH bk iv κ m segs xs ζm q bπ d g g' tid l G E ??? Hl Hsg) "#LFT #PROPH #UNIQ #W #Gκ #Incl G Bor".
    have ?: ↑Nllft ⊆ E by (trans lazyE; [rewrite /lazyE; solve_ndisj|done]).
    cbn [ltype_obownb].
    iDestruct (llftl_bor_equiv _ _ _
      (slice_bnode_rfn lt (λ p, ltype_obownb bk true false false iv lt m p) xs ζm q bπ d g tid l)
      with "Bor") as "Bor".
    iMod (llftl_bor_freeze with "LFT Bor") as (bπs) "Bor"; [done|].
    iMod (llftl_sep_split with "LFT Bor") as "[Hb Bor]"; [done|].
    iMod (llftl_bor_guarded_pers with "LFT Gκ G Hb") as "[G >%Hbt]"; [done|].
    iMod (bor_pure_get _ _ _ _ (syn_sized 𝔄 → ∀ π j tπ, bπs !! j = Some tπ →
      length (bt_bytes (tπ π)) = syn_bsize 𝔄) with "LFT Gκ G Bor") as "(G & Bor & #Hlens)"; [done| |].
    { apply elems_trees_len. intros Hsz j x tπ Hx. iIntros "B".
      iDestruct (ltype_bown_len with "B") as %Hb'.
      { rewrite syn_vbsize_sized //. apply (ptr_valid_range_elem _ (length xs)); [|done].
        by eapply lookup_lt_Some. }
      iPureIntro. intros π. by rewrite Hb' syn_vbsize_sized. }
    iDestruct "Hlens" as %Hlens.
    iEval (rewrite slice_ty_lfts) in "Incl".
    cbn [lty_view]. rewrite (slice_node_rfn lt (lty_view lt κ m segs) xs ζm q).
    iMod (bor_big_sepL2_share E κ G (m + 2 * d + 3)
      (λ j x bπ', ltype_obownb bk true false false iv lt m (lty_pat lt) (lty_rfn lt x ζm (fcode j ++ q)) bπ' d g tid
        (l +ₗ (j * syn_bsize 𝔄)%nat))
      (λ j x bπ', lty_view lt κ m segs (lty_pat lt) (lty_rfn lt x ζm (fcode j ++ q)) d g' tid
        (l +ₗ (j * syn_bsize 𝔄)%nat) ∗ lty_sv κ (g' + 1) lt x bπ' (l +ₗ (j * syn_bsize 𝔄)%nat))%I
      with "LFT [] Gκ G Bor") as "Upd";
      [trans lazyE; [apply lazyE_NllftG|done]|done| |].
    { iIntros "!>" (j x bπ' Hh Hj Hj' ?) "#Hκ H B".
      have Hv : ptr_valid_range (l +ₗ (j * syn_bsize 𝔄)%nat) (syn_bsize 𝔄).
      { apply (ptr_valid_range_elem _ (length xs)); [|done]. by eapply lookup_lt_Some. }
      have Hsz : syn_sized 𝔄 by apply (ptr_valid_range_Sized (l +ₗ (j * syn_bsize 𝔄)%nat)).
      iApply (IH with "LFT PROPH UNIQ W Hκ Incl H B"); [done..| |].
      - by apply ptr_valid_range_vsize.
      - apply (segs_tree_elem _ _ bπ bπs j bπ' (syn_bsize 𝔄)); [done..|]. intros π k tπk Hkk. by apply (Hlens Hsz π k). }
    iModIntro. iApply (step_fupdN_wand with "Upd"). iIntros ">[$ V] !>".
    rewrite big_sepL2_sep. iDestruct "V" as "[V _]".
    by iDestruct (big_sepL2_const_sepL_l with "V") as "[_ $]".
  Qed.

  Lemma share_view_sliceat {𝔄} (lt lt_x: lty 𝔄) px :
    lty_fold lt_x = lty_fold lt → share_view_bstmt lt → share_view_bstmt lt_x →
    share_view_stmt (SliceAtLty lt px lt_x).
  Proof.
    iIntros (Hf IH IHx bk iv κ m segs xs ζm q bπ d g g' tid l G E ??? Hl Hsg)
      "#LFT #PROPH #UNIQ #W #Gκ #Incl G Bor".
    have ?: ↑Nllft ⊆ E by (trans lazyE; [rewrite /lazyE; solve_ndisj|done]).
    cbn [ltype_obownb].
    iDestruct (llftl_bor_equiv _ _ _
      (sliceat_bnode_rfn lt lt_x px (ltype_obownb bk true false false iv lt m (lty_pat lt))
        (ltype_obownb bk true false false iv lt_x m (lty_pat lt_x)) xs ζm q bπ d g tid l)
      with "Bor") as "Bor".
    iMod (llftl_sep_split with "LFT Bor") as "[Bk Bor]"; [done|].
    iMod (llftl_bor_guarded_pers with "LFT Gκ G Bk") as "[G >%Hk]"; [done|].
    iMod (llftl_bor_freeze with "LFT Bor") as (bπs) "Bor"; [done|].
    iMod (llftl_sep_split with "LFT Bor") as "[Hb Bor]"; [done|].
    iMod (llftl_bor_guarded_pers with "LFT Gκ G Hb") as "[G >%Hbt]"; [done|].
    iMod (bor_pure_get _ _ _ _ (syn_sized 𝔄 → ∀ π j tπ, bπs !! j = Some tπ →
      length (bt_bytes (tπ π)) = syn_bsize 𝔄) with "LFT Gκ G Bor") as "(G & Bor & #Hlens)"; [done| |].
    { apply elems_trees_len. intros Hsz j x tπ Hx. iIntros "B".
      have Hvj : ptr_valid_range (l +ₗ (j * syn_bsize 𝔄)%nat) (syn_bsize 𝔄).
      { apply (ptr_valid_range_elem _ (length xs)); [|done]. by eapply lookup_lt_Some. }
      case_decide; (iDestruct (ltype_bown_len with "B") as %Hb'; [by rewrite syn_vbsize_sized|]);
        iPureIntro; intros π; by rewrite Hb' syn_vbsize_sized. }
    iDestruct "Hlens" as %Hlens.
    iEval (rewrite slice_ty_lfts) in "Incl".
    iAssert (κ ⊑ ty_lft (lty_fold lt_x))%I as "#InclX"; [by rewrite Hf|].
    cbn [lty_view].
    rewrite (sliceat_node_rfn lt lt_x px (lty_view lt κ m segs (lty_pat lt)) (lty_view lt_x κ m segs (lty_pat lt_x))
      xs ζm q).
    iMod (bor_big_sepL2_share E κ G (m + 2 * d + 3)
      (λ j x bπ', if decide (j = px_len px 0)
        then ltype_obownb bk true false false iv lt_x m (lty_pat lt_x) (lty_rfn lt_x x ζm (fcode j ++ q))
          bπ' d g tid (l +ₗ (j * syn_bsize 𝔄)%nat)
        else ltype_obownb bk true false false iv lt m (lty_pat lt) (lty_rfn lt x ζm (fcode j ++ q))
          bπ' d g tid (l +ₗ (j * syn_bsize 𝔄)%nat))
      (λ j x bπ', if decide (j = px_len px 0)
        then lty_view lt_x κ m segs (lty_pat lt_x) (lty_rfn lt_x x ζm (fcode j ++ q)) d g' tid
          (l +ₗ (j * syn_bsize 𝔄)%nat) ∗ lty_sv κ (g' + 1) lt_x x bπ' (l +ₗ (j * syn_bsize 𝔄)%nat)
        else lty_view lt κ m segs (lty_pat lt) (lty_rfn lt x ζm (fcode j ++ q)) d g' tid
          (l +ₗ (j * syn_bsize 𝔄)%nat) ∗ lty_sv κ (g' + 1) lt x bπ' (l +ₗ (j * syn_bsize 𝔄)%nat))%I
      with "LFT [] Gκ G Bor") as "Upd";
      [trans lazyE; [apply lazyE_NllftG|done]|done| |].
    { iIntros "!>" (j x bπ' Hh Hj Hj' ?) "#Hκ H B".
      have Hv : ptr_valid_range (l +ₗ (j * syn_bsize 𝔄)%nat) (syn_bsize 𝔄).
      { apply (ptr_valid_range_elem _ (length xs)); [|done]. by eapply lookup_lt_Some. }
      have Hsz : syn_sized 𝔄 by apply (ptr_valid_range_Sized (l +ₗ (j * syn_bsize 𝔄)%nat)).
      have Hsj : segs_tree segs (l +ₗ (j * syn_bsize 𝔄)%nat) bπ'.
      { apply (segs_tree_elem _ _ bπ bπs j bπ' (syn_bsize 𝔄)); [done..|]. intros π k tπk Hkk. by apply (Hlens Hsz π k). }
      case_decide.
      - iApply (IHx with "LFT PROPH UNIQ W Hκ InclX H B"); [done..| |done].
        by apply ptr_valid_range_vsize.
      - iApply (IH with "LFT PROPH UNIQ W Hκ Incl H B"); [done..| |done].
        by apply ptr_valid_range_vsize. }
    iModIntro. iApply (step_fupdN_wand with "Upd"). iIntros ">[$ V] !>". iSplit; [done|].
    iAssert ([∗ list] j ↦ x; bπ' ∈ xs; bπs, if decide (j = px_len px 0)
      then lty_view lt_x κ m segs (lty_pat lt_x) (lty_rfn lt_x x ζm (fcode j ++ q)) d g' tid
        (l +ₗ (j * syn_bsize 𝔄)%nat)
      else lty_view lt κ m segs (lty_pat lt) (lty_rfn lt x ζm (fcode j ++ q)) d g' tid
        (l +ₗ (j * syn_bsize 𝔄)%nat))%I with "[V]" as "V".
    { iApply (big_sepL2_mono with "V"). intros j x bπ' _ _. case_decide; by iIntros "[$ _]". }
    by iDestruct (big_sepL2_const_sepL_l with "V") as "[_ $]".
  Qed.

  Lemma share_view_array {𝔄} n (lt: lty 𝔄) : share_view_bstmt lt → share_view_bstmt (ArrayLty n lt).
  Proof.
    iIntros (IH bk iv κ m segs xs ζm q bπ d g g' tid l G E ??? Hl Hsg) "#LFT #PROPH #UNIQ #W #Gκ #Incl G Bor".
    have ?: ↑Nllft ⊆ E by (trans lazyE; [rewrite /lazyE; solve_ndisj|done]).
    cbn [ltype_obownb].
    iDestruct (llftl_bor_equiv _ _ _
      (array_bnode_rfn n lt (λ p, ltype_obownb bk true false false iv lt m p) xs ζm q bπ d g tid l) with "Bor")
      as "Bor".
    iMod (llftl_sep_split with "LFT Bor") as "[Bn Bor]"; [done|].
    iMod (llftl_bor_guarded_pers with "LFT Gκ G Bn") as "[G >%Hn]"; [done|].
    iMod (llftl_bor_freeze with "LFT Bor") as (bπs) "Bor"; [done|].
    iMod (llftl_sep_split with "LFT Bor") as "[Hb Bor]"; [done|].
    iMod (llftl_bor_guarded_pers with "LFT Gκ G Hb") as "[G >%Hbt]"; [done|].
    iMod (bor_pure_get _ _ _ _ (syn_sized 𝔄 → ∀ π j tπ, bπs !! j = Some tπ →
      length (bt_bytes (tπ π)) = syn_bsize 𝔄) with "LFT Gκ G Bor") as "(G & Bor & #Hlens)"; [done| |].
    { apply elems_trees_len. intros Hsz j x tπ Hx. iIntros "B".
      iDestruct (ltype_bown_len with "B") as %Hb'.
      { rewrite syn_vbsize_sized //. apply (ptr_valid_range_elem _ (length xs)); [|done].
        by eapply lookup_lt_Some. }
      iPureIntro. intros π. by rewrite Hb' syn_vbsize_sized. }
    iDestruct "Hlens" as %Hlens.
    iEval (rewrite slice_ty_lfts) in "Incl".
    cbn [lty_view]. rewrite (array_node_rfn n lt (lty_view lt κ m segs) xs ζm q).
    iMod (bor_big_sepL2_share E κ G (m + 2 * d + 3)
      (λ j x bπ', ltype_obownb bk true false false iv lt m (lty_pat lt) (lty_rfn lt x ζm (fcode j ++ q)) bπ' d g tid
        (l +ₗ (j * syn_bsize 𝔄)%nat))
      (λ j x bπ', lty_view lt κ m segs (lty_pat lt) (lty_rfn lt x ζm (fcode j ++ q)) d g' tid
        (l +ₗ (j * syn_bsize 𝔄)%nat) ∗ lty_sv κ (g' + 1) lt x bπ' (l +ₗ (j * syn_bsize 𝔄)%nat))%I
      with "LFT [] Gκ G Bor") as "Upd";
      [trans lazyE; [apply lazyE_NllftG|done]|done| |].
    { iIntros "!>" (j x bπ' Hh Hj Hj' ?) "#Hκ H B".
      have Hv : ptr_valid_range (l +ₗ (j * syn_bsize 𝔄)%nat) (syn_bsize 𝔄).
      { apply (ptr_valid_range_elem _ (length xs)); [|done]. by eapply lookup_lt_Some. }
      have Hsz : syn_sized 𝔄 by apply (ptr_valid_range_Sized (l +ₗ (j * syn_bsize 𝔄)%nat)).
      iApply (IH with "LFT PROPH UNIQ W Hκ Incl H B"); [done..| |].
      - by apply ptr_valid_range_vsize.
      - apply (segs_tree_elem _ _ bπ bπs j bπ' (syn_bsize 𝔄)); [done..|]. intros π k tπk Hkk. by apply (Hlens Hsz π k). }
    iModIntro. iApply (step_fupdN_wand with "Upd"). iIntros ">[$ V] !>".
    rewrite big_sepL2_sep. iDestruct "V" as "[V #Ss]".
    iDestruct (big_sepL2_const_sepL_l with "V") as "[%Hlb V]". iSplitL "V"; [by iFrame|].
    (* The bytes of the array: those of its elements, side by side. *)
    rewrite /lty_sv (lty_vsize_sshape (ArrayLty n lt)) //. cbn [lty_vknown lty_blft slty_excl syn_nocellv].
    destruct (syn_sized 𝔄 && lty_vknown lt) eqn:Hk; last first.
    { iSplit; [iApply sv_bytes_unknown|]. iPureIntro. intros [Hs|Hs]; [by apply syn_sized_slice in Hs|done]. }
    apply andb_true_iff in Hk as [Hs Hk]. have ? : Sized 𝔄 by rewrite /Sized Hs.
    set sz := syn_bsize 𝔄.
    iAssert ([∗ list] j ↦ bπ' ∈ bπs, sv_bytes (κ ⊓ lty_blft lt) (lty_excl lt) true (syn_nocell 𝔄)
      (λ π, bt_bytes (bπ' π)) sz (g' + 1) (l +ₗ (j * sz)%nat) ∗
      ⌜∀ π, length (bt_bytes (bπ' π)) = sz⌝)%I as "#Ss'".
    { iDestruct (big_sepL2_impl _ (λ j _ bπ', sv_bytes (κ ⊓ lty_blft lt) (lty_excl lt) true
        (syn_nocell 𝔄) (λ π, bt_bytes (bπ' π)) sz (g' + 1) (l +ₗ (j * sz)%nat) ∗
        ⌜∀ π, length (bt_bytes (bπ' π)) = sz⌝)%I with "Ss []") as "Ss2".
      { iIntros "!>" (j x bπ' _ _) "[S %Hl']". rewrite lty_vsize_sized // Hk syn_nocellv_sized //.
        iFrame "S". iPureIntro. intros π. rewrite Hl'; [|by left; rewrite Hs]. by rewrite lty_vsize_sized. }
      by iDestruct (big_sepL2_const_sepL_r with "Ss2") as "[_ $]". }
    iDestruct (big_sepL_sep with "Ss'") as "[Sv %Hls]".
    have Hlen' : ∀ j bπ', ((λ bπ' π, bt_bytes (bπ' π)) <$> bπs) !! j = Some bπ' → ∀ π, length (bπ' π) = sz.
    { intros j bπ' Hj π. rewrite list_lookup_fmap in Hj. destruct (bπs !! j) as [b|] eqn:Eb; [|done].
      injection Hj as <-. by apply (Hls j b). }
    iDestruct (sv_bytes_elems (κ ⊓ lty_blft lt) _ _ _ ((λ bπ' π, bt_bytes (bπ' π)) <$> bπs) sz with "[] [Sv]")
      as "S"; [exact Hlen'|iApply lft_incl_refl|by rewrite big_sepL_fmap|].
    have Hbb : ∀ π, bt_bytes (bπ π) = concat ((λ bπ', bπ' π) <$> ((λ bπ' π, bt_bytes (bπ' π)) <$> bπs)).
    { intros π. rewrite Hbt /elems_tree /bt_concat /= -!list_fmap_compose. done. }
    rewrite length_fmap -Hlb Hn. rewrite (_: syn_vbsize xs = (n * sz)%nat); [|by rewrite /= Hn]. iSplit.
    - iApply (sv_bytes_proph with "S"). intros π. by rewrite Hbb.
    - iPureIntro. intros _ π. rewrite Hbb (length_concat_const sz).
      + by rewrite !length_fmap -Hlb Hn.
      + apply Forall_lookup=> j b Hj. rewrite list_lookup_fmap in Hj.
        destruct (((λ bπ' π, bt_bytes (bπ' π)) <$> bπs) !! j) as [bπ'|] eqn:Ej; [|done].
        injection Hj as <-. by apply (Hlen' j).
  Qed.

  Lemma share_view_concat {𝔄} (lt1 lt2: lty (sliceₛ 𝔄)) px :
    lty_sshape lt1 → lty_sshape lt2 → lty_fold lt1 = lty_fold lt2 →
    share_view_bstmt lt1 → share_view_bstmt lt2 → share_view_bstmt (ConcatLty lt1 lt2 px).
  Proof.
    iIntros (Hs1 Hs2 Hf IH1 IH2 bk iv κ m segs xs ζm q bπ d g g' tid l G E ??? Hl Hsg)
      "#LFT #PROPH #UNIQ #W #Gκ #Incl G Bor".
    have ?: ↑Nllft ⊆ E by (trans lazyE; [rewrite /lazyE; solve_ndisj|done]).
    cbn [ltype_obownb].
    iDestruct (llftl_bor_equiv _ _ _ (concat_bnode_rfn lt1 lt2 px _ _ xs ζm q bπ d g tid l Hs1 Hs2)
      with "Bor") as "Bor".
    rewrite (ltype_bown_nonleaf false lt1); [|by apply lty_sshapeb_fatb, lty_sshapeb_sshape].
    rewrite (ltype_bown_nonleaf false lt2); [|by apply lty_sshapeb_fatb, lty_sshapeb_sshape].
    iMod (llftl_sep_split with "LFT Bor") as "[Bk Bor]"; [done|].
    iMod (llftl_bor_guarded_pers with "LFT Gκ G Bk") as "[G >[%Hpx %Hk]]"; [done|].
    iMod (llftl_bor_freeze with "LFT Bor") as (bπ1) "Bor"; [done|].
    iMod (llftl_bor_freeze with "LFT Bor") as (bπ2) "Bor"; [done|].
    iMod (llftl_sep_split with "LFT Bor") as "[Hb Bor]"; [done|].
    iMod (llftl_bor_guarded_pers with "LFT Gκ G Hb") as "[G >%Hbt]"; [done|].
    iMod (llftl_sep_split with "LFT Bor") as "[B1 B2]"; [done|].
    iAssert (κ ⊑ ty_lft (lty_fold lt2))%I as "#Incl2"; [by rewrite -Hf|].
    change (ptr_valid_range l (length xs * syn_bsize 𝔄)%nat) in Hl.
    (* The byte state of the left part has its size, the offset of the right part. *)
    iMod (bor_pure_get _ _ _ _ (∀ π, length (bt_bytes (bπ1 π)) =
      syn_vbsize (prfn_wit (lty_rfn lt1 (take (px_len px (length xs)) xs) ζm (fcode 0 ++ q))))
      with "LFT Gκ G B1") as "(G & B1 & %Hl1t)"; [done| |].
    { iIntros "B". iDestruct (ltype_bown_len with "B") as %Hb'; [|iPureIntro; exact Hb'].
      rewrite (lty_rfn_sshape lt1) // vbsize_wit_slice length_lty_rfn_sshape // length_take_le;
        [|exact Hk].
      eapply ptr_valid_range_le; [done|]. nia. }
    have Hv1 : syn_vbsize (prfn_wit (lty_rfn lt1 (take (px_len px (length xs)) xs) ζm (fcode 0 ++ q))) =
      (px_len px (length xs) * syn_bsize 𝔄)%nat.
    { rewrite (lty_rfn_sshape lt1) // vbsize_wit_slice length_lty_rfn_sshape // length_take_le //. }
    iMod (share_par E κ G (m + 2 * d + 3) with "Gκ G [B1] [B2]") as "Upd";
      [trans lazyE; [apply lazyE_NllftG|done]|..].
    { iIntros (Hh ?) "#Hκ Hh". iApply (IH1 with "LFT PROPH UNIQ W Hκ Incl Hh B1");
        [done..| |by eapply segs_tree_app_l].
      rewrite lty_vsize_sshape // /= length_take_le; [|exact Hk].
      eapply ptr_valid_range_le; [done|]. nia. }
    { iIntros (Hh ?) "#Hκ Hh". iApply (IH2 with "LFT PROPH UNIQ W Hκ Incl2 Hh B2");
        [done..| |apply (segs_tree_app_r _ _ bπ bπ1); [done|done|]; intros π; by rewrite Hl1t Hv1].
      rewrite lty_vsize_sshape // /= length_drop.
      eapply ptr_valid_range_shift; [done|]. rewrite -Nat.mul_add_distr_r. apply Nat.mul_le_mono_r. rewrite Nat.add_comm Nat.sub_add //. }
    iModIntro. iApply (step_fupdN_wand with "Upd"). iIntros ">[$ [[V1 [#S1 %Hl1]] [V2 [#S2 %Hl2]]]] !>".
    cbn [lty_view]. rewrite (concat_node_rfn lt1 lt2 px _ _ xs ζm q) //. iSplitL "V1 V2"; [by iFrame|].
    (* The bytes of the split slice: those of its parts, side by side. *)
    rewrite /lty_sv (lty_vsize_sshape (ConcatLty lt1 lt2 px)); [|by simpl; split]. cbn [lty_vknown lty_blft slty_excl].
    iEval (rewrite (lty_vsize_sshape lt1) //) in "S1". iEval (rewrite (lty_vsize_sshape lt2) //) in "S2".
    rewrite (lty_vsize_sshape lt1) // in Hl1. rewrite (lty_vsize_sshape lt2) // in Hl2.
    destruct ((negb (px_end px) || bool_decide (lty_excl lt2 = [])) && lty_vknown lt1 && lty_vknown lt2)
      eqn:Hkn; last first.
    { iSplit; [iApply sv_bytes_unknown|]. iPureIntro. intros [Hs|Hs]; [by apply syn_sized_slice in Hs|done]. }
    apply andb_true_iff in Hkn as [[Hne Hk1]%andb_true_iff Hk2].
    (* The offsets of the exclusive bytes of the right part: static unless it has none. *)
    have Hx : ((λ k, px_len px 0 * syn_bsize 𝔄 + k)%nat <$> lty_excl lt2) =
      ((λ k, px_len px (length xs) * syn_bsize 𝔄 + k)%nat <$> lty_excl lt2).
    { apply orb_true_iff in Hne as [Hne%negb_true_iff|Hne%bool_decide_eq_true_1].
      - by rewrite (px_len_nend px 0 (length xs) Hne).
      - by rewrite Hne. }
    iEval (rewrite Hk1) in "S1". iEval (rewrite Hk2) in "S2".
    have Hn1 : syn_vbsize (𝔄:=sliceₛ 𝔄) (take (px_len px (length xs)) xs) = (px_len px (length xs) * syn_bsize 𝔄)%nat.
    { rewrite /= length_take_le //. }
    have Hn12 : (px_len px (length xs) * syn_bsize 𝔄 + syn_vbsize (𝔄:=sliceₛ 𝔄) (drop (px_len px (length xs)) xs) =
      syn_vbsize (𝔄:=sliceₛ 𝔄) xs)%nat.
    { rewrite /= length_drop -Nat.mul_add_distr_r (Nat.add_comm (px_len px (length xs))) Nat.sub_add //. }
    have Hl1' : ∀ π, length (bt_bytes (bπ1 π)) = (px_len px (length xs) * syn_bsize 𝔄)%nat.
    { intros π. rewrite -Hn1. apply Hl1. right. by rewrite Hk1. }
    have Hl2' : ∀ π, length (bt_bytes (bπ2 π)) = syn_vbsize (𝔄:=sliceₛ 𝔄) (drop (px_len px (length xs)) xs).
    { intros π. apply Hl2. right. by rewrite Hk2. }
    iEval (rewrite Hn1) in "S1".
    iDestruct (sv_bytes_app _ _ _ _ _ true true with "[] [] S1 S2") as "S";
      [exact Hl1'|iApply lft_incl_inter_mono_l|iApply lft_incl_inter_mono_r|].
    rewrite -Hn12 Hx. iSplit.
    - iApply (sv_bytes_nc_mono _ _ _ (syn_nocellv (sliceₛ 𝔄) && syn_nocellv (sliceₛ 𝔄)));
        [by intros ?; apply andb_True|].
      iApply (sv_bytes_proph with "S"). intros π. by rewrite Hbt.
    - iPureIntro. intros _ π. rewrite Hbt /= length_app Hl1' Hl2'. done.
  Qed.

  (** A slice place type at the empty value (the slice place of an empty array): its view
      needs no step and no lifetime inclusion (it has no element). *)
  Local Lemma share_view_sshape_nil_gen {iv: bool} {𝔄} bk (lt: lty 𝔄) :
    match 𝔄 return lty 𝔄 → Prop with
    | sliceₛ _ => λ lt, lty_sshape lt → ∀ xs κ m segs ζm q bπ d g g' tid l G E, length xs = 0 →
        Timeless G → ↑Nllft ⊆ E →
        ⊢ llft_ctx -∗ (G &&{↑NllftG}&&> @[κ]) -∗ G -∗
          &{κ} (ltype_obownb bk true false false iv lt m (lty_pat lt) (lty_rfn lt xs ζm q) bπ d g tid l) ={E}=∗
            G ∗ lty_view lt κ m segs (lty_pat lt) (lty_rfn lt xs ζm q) d g' tid l
    | _ => λ _, True
    end lt.
  Proof.
    induction 𝔄, lt as [| | | | | | | | | | |𝔄 lte IHe|𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2| |𝔄l UL tyl i lt IH|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX]
      using lty_ind'; try done; try (destruct 𝔄; (done || (intros H; exfalso; exact H))).
    - intros _ xs κ m segs ζm q bπ d g g' tid l G E Hxs ??. iIntros "_ _ G _". iFrame "G". iModIntro.
      cbn [lty_view]. rewrite (slice_node_rfn lte (lty_view lte κ m segs) xs ζm q). by destruct xs.
    - intros _ xs κ m segs ζm q bπ d g g' tid l G E Hxs ??. iIntros "#LFT #Gκ G Bor".
      cbn [ltype_obownb].
      iDestruct (llftl_bor_equiv _ _ _
        (array_bnode_rfn n lt (λ p, ltype_obownb bk true false false iv lt m p) xs ζm q bπ d g tid l) with "Bor")
        as "Bor".
      iMod (llftl_sep_split with "LFT Bor") as "[Bor _]"; [done|].
      iMod (llftl_bor_guarded_pers with "LFT Gκ G Bor") as "[$ >%Hn]"; [done|].
      iModIntro. cbn [lty_view]. rewrite (array_node_rfn n lt (lty_view lt κ m segs) xs ζm q).
      destruct xs; [|done]. by iSplit.
    - intros [H1 H2] xs κ m segs ζm q bπ d g g' tid l G E Hxs ??.
      iIntros "#LFT #Gκ G Bor". cbn [ltype_obownb].
      iDestruct (llftl_bor_equiv _ _ _ (concat_bnode_rfn lt1 lt2 px _ _ xs ζm q bπ d g tid l H1 H2)
        with "Bor") as "Bor".
    rewrite (ltype_bown_nonleaf false lt1); [|by apply lty_sshapeb_fatb, lty_sshapeb_sshape].
    rewrite (ltype_bown_nonleaf false lt2); [|by apply lty_sshapeb_fatb, lty_sshapeb_sshape].
      iMod (llftl_sep_split with "LFT Bor") as "[Bk Bor]"; [done|].
      iMod (llftl_bor_guarded_pers with "LFT Gκ G Bk") as "[G >%Hpx]"; [done|].
      iMod (llftl_bor_freeze with "LFT Bor") as (bπ1) "Bor"; [done|].
      iMod (llftl_bor_freeze with "LFT Bor") as (bπ2) "Bor"; [done|].
      iMod (llftl_sep_split with "LFT Bor") as "[_ Bor]"; [done|].
      iMod (llftl_sep_split with "LFT Bor") as "[B1 B2]"; [done|].
      iMod (IH1 H1 with "LFT Gκ G B1") as "[G V1]";
        [rewrite length_take; lia|done..|].
      iMod (IH2 H2 with "LFT Gκ G B2") as "[$ V2]"; [rewrite length_drop; lia|done..|].
      iModIntro. cbn [lty_view]. rewrite (concat_node_rfn lt1 lt2 px _ _ xs ζm q) //.
      by iFrame.
    - (* A nonempty part seen as an array: not at the empty value. *)
      intros Hk xs κ m segs ζm q bπ d g g' tid l G E Hxs ??. iIntros "#LFT #Gκ G Bor".
      iDestruct (llftl_bor_iff _ _ (⌜length xs = ka⌝ ∗ ltype_obownb bk true false false iv lta m (lty_pat lta)
        (lty_rfn lta (parray_set ka wa xs) ζm (fcode 0 ++ q)) bπ d g tid l) with "[] Bor") as "Bor".
      { iIntros "!> !>". cbn [lty_pat]. rewrite (ltype_obownb_asarray bk false false) //. iSplit; by iIntros "H". }
      iMod (llftl_sep_split with "LFT Bor") as "[Bl _]"; [done|].
      iMod (llftl_bor_guarded_pers with "LFT Gκ G Bl") as "[G >%Hl]"; [done|]. iExFalso. iPureIntro. simpl in Hk. lia.
    - (* A focused slice place: not at the empty value. *)
      intros _ xs κ m segs ζm q bπ d g g' tid l G E Hxs ??. iIntros "#LFT #Gκ G Bor".
      cbn [ltype_obownb].
      iDestruct (llftl_bor_equiv _ _ _
        (sliceat_bnode_rfn ltS ltX pxS (ltype_obownb bk true false false iv ltS m (lty_pat ltS))
          (ltype_obownb bk true false false iv ltX m (lty_pat ltX)) xs ζm q bπ d g tid l) with "Bor")
        as "Bor".
      iMod (llftl_sep_split with "LFT Bor") as "[Bk _]"; [done|].
      iMod (llftl_bor_guarded_pers with "LFT Gκ G Bk") as "[G >[_ %Hk]]"; [done|].
      iExFalso. iPureIntro. lia.
  Qed.

  Lemma share_view_sshape_nil {iv: bool} {𝔄} bk (lt: lty (sliceₛ 𝔄)) κ m segs ζm q bπ d g g' tid l G E :
    lty_sshape lt → Timeless G → ↑Nllft ⊆ E →
    ⊢ llft_ctx -∗ (G &&{↑NllftG}&&> @[κ]) -∗ G -∗
      &{κ} (ltype_obownb bk true false false iv lt m (lty_pat lt) (lty_rfn lt [] ζm q) bπ d g tid l) ={E}=∗
        G ∗ lty_view lt κ m segs (lty_pat lt) (lty_rfn lt [] ζm q) d g' tid l.
  Proof.
    intros Hs. exact (share_view_sshape_nil_gen bk lt Hs [] κ m segs ζm q bπ d g g' tid l G E eq_refl).
  Qed.

  (** The exclusive bytes of a place whose size is known from its type, at an unknown length,
      are among those at any length. *)
  Lemma slty_excl_vknown_incl {𝔄} (lt: lty 𝔄) n :
    lty_vknown lt → ∀ k, k ∈ lty_excl lt → k ∈ slty_excl (Some n) lt.
  Proof.
    revert n. induction lt; intros n0 Hv x Hin; cbn [slty_excl lty_vknown] in *; try done.
    - by rewrite slty_excl_sized.
    - apply andb_prop_elim in Hv as [[Hp Hl]%andb_prop_elim Hr].
      apply elem_of_app in Hin as [Hin|Hin]; apply elem_of_app; [left; by apply IHlt1|right].
      apply elem_of_list_fmap in Hin as (x' & -> & Hx'). apply elem_of_list_fmap. exists x'.
      destruct (px_end px) eqn:He.
      + simpl in Hp. apply bool_decide_unpack in Hp. rewrite Hp in Hx'. by apply not_elem_of_nil in Hx'.
      + rewrite (px_len_nend px n0 0 He). split; [done|]. by apply IHlt2.
  Qed.

  Lemma sv_bytes_slty_excl κ {𝔄} (lt: lty 𝔄) n nc bπ sz g l :
    sv_bytes κ (lty_excl lt) (lty_vknown lt) nc bπ sz g l -∗
    sv_bytes κ (slty_excl (Some n) lt) (lty_vknown lt) nc bπ sz g l.
  Proof.
    iIntros "(%X & %HX & S)". iExists X. iFrame "S". iPureIntro.
    intros Hu k Hk Hn. apply slty_excl_vknown_incl; [done|]. by apply HX.
  Qed.

  Lemma share_view_asslice {𝔄} n `{!ArrayLen n} (ty: type 𝔄) (lt: lty (sliceₛ 𝔄)) :
    lty_sshape lt → lty_fold lt = slice_ty ty →
    share_view_bstmt lt → share_view_bstmt (AsSliceLty n ty lt).
  Proof.
    intros Hs Hf IH. apply share_view_bstmt_len; [by intros ?|].
    iIntros (bk iv κ m segs y ζm q bπ d g g' tid l G E ??? Hl Hsg _) "#LFT #PROPH #UNIQ #W #Gκ #Incl G Bor".
    have ?: ↑Nllft ⊆ E by (trans lazyE; [rewrite /lazyE; solve_ndisj|done]).
    iDestruct (llftl_bor_iff _ _ (
      ltype_obownb bk true false false iv lt m (lty_pat lt) (lty_rfn lt (array_to_list y) ζm (fcode 0 ++ q)) bπ d g tid l ∗
      struct_pad (array_lay n 𝔄) (replicate n 𝔄) l) with "[] Bor") as "Bor".
    { iIntros "!> !>". rewrite /= /asslice_bnode parray_to_list_set;
        [|by rewrite length_lty_rfn_sshape // length_array_to_list].
      rewrite -(lty_rfn_sshape lt) //. iSplit; by iIntros "H". }
    iMod (llftl_sep_split with "LFT Bor") as "[Bor Pad]"; [done|].
    iMod (llftl_bor_guard with "LFT Pad") as "#Pad"; [done|].
    have Hsz : lty_vsize (AsSliceLty n ty lt) y = (n * syn_bsize 𝔄)%nat.
    { by rewrite /lty_vsize /lty_size syn_bsize_array. }
    iAssert (|={E}=> |={E}▷=>^(m + 2 * d + 3) |={E}=> G ∗
      lty_view lt κ m segs (lty_pat lt) (lty_rfn lt (array_to_list y) ζm (fcode 0 ++ q)) d g' tid l ∗
      sv_bytes (κ ⊓ lty_blft lt) (lty_excl lt) (lty_vknown lt) (syn_nocell (arrayₛ n 𝔄))
        (λ π, bt_bytes (bπ π)) (n * syn_bsize 𝔄) (g' + 1) l)%I
      with "[G Bor]" as ">Upd".
    { destruct (decide (n = 0)) as [->|Hn0].
      - (* An empty array: no element to share, and no byte. *)
        have Hy : array_to_list y = [] by apply nil_length_inv; rewrite length_array_to_list.
        rewrite Hy. iMod (share_view_sshape_nil with "LFT Gκ G Bor") as "[G V]"; [done..|].
        iModIntro. iApply step_fupdN_intro; [done|]. iApply bi.laterN_intro. iModIntro. iFrame.
        iApply sv_bytes_excl. intros k Hk. simpl in Hk. lia.
      - iAssert (κ ⊑ ty_lft (lty_fold lt))%I as "#Incl'".
        { rewrite Hf slice_ty_lfts. iApply (llftl_incl_trans with "Incl").
          by iApply array_ty_lft_incl. }
        iMod (IH with "LFT PROPH UNIQ W Gκ Incl' G Bor") as "Upd"; [done..| |done|].
        { rewrite lty_vsize_sshape // /= length_array_to_list -syn_bsize_array. done. }
        have Hv : syn_vbsize (𝔄:=sliceₛ 𝔄) (array_to_list y) = (n * syn_bsize 𝔄)%nat by rewrite /= length_array_to_list.
        have Hnc : syn_nocell (arrayₛ n 𝔄) → syn_nocell 𝔄.
        { clear -Hn0. destruct n as [|n']; [done|]. simpl. by intros [? _]%andb_prop_elim. }
        iModIntro. iApply (step_fupdN_wand with "Upd"). iIntros ">($ & $ & [S _]) !>".
        iEval (rewrite lty_vsize_sshape //) in "S". rewrite -Hv.
        by iApply (sv_bytes_nc_mono with "S"). }
    iModIntro. iApply (step_fupdN_wand with "Upd"). iIntros ">($ & V & S) !>".
    iDestruct (sv_bytes_slty_excl _ _ n with "S") as "S".
    cbn [lty_view]. rewrite (view_asslice_rfn κ n ty lt _ y ζm q) // Hsz. iFrame "V S".
    iApply (lguards_weaken_later with "Pad"). lia.
  Qed.

  Lemma share_view_asarray {𝔄} k `{!ArrayLen k} (ty: type 𝔄) w (lt: lty (arrayₛ k 𝔄)) :
    0 < k → syn_sized 𝔄 → lty_fold lt = array_ty k ty →
    share_view_stmt lt → share_view_stmt (AsArrayLty k ty w lt).
  Proof.
    iIntros (Hk0 Hz Hf IH bk iv κ m segs y ζm q bπ d g g' tid l G E ??? Hl Hsg) "#LFT #PROPH #UNIQ #W #Gκ #Incl G Bor".
    have ?: ↑Nllft ⊆ E by (trans lazyE; [rewrite /lazyE; solve_ndisj|done]).
    iDestruct (llftl_bor_iff _ _ (⌜length y = k⌝ ∗
      ltype_obownb bk true false false iv lt m (lty_pat lt) (lty_rfn lt (parray_set k w y) ζm (fcode 0 ++ q))
        bπ d g tid l) with "[] Bor") as "Bor".
    { iIntros "!> !>". cbn [lty_pat]. rewrite (ltype_obownb_asarray bk false false) //. iSplit; by iIntros "H". }
    iMod (llftl_sep_split with "LFT Bor") as "[Bl Bor]"; [done|].
    iMod (llftl_bor_guarded_pers with "LFT Gκ G Bl") as "[G >%Hy]"; [done|].
    iAssert (κ ⊑ ty_lft (lty_fold lt))%I as "#Incl'".
    { rewrite Hf array_ty_lfts. iApply (llftl_incl_trans with "Incl").
      iApply (tyl_lft_hreplicate_incl ty k). }
    iMod (IH bk iv κ m segs (parray_set k w y) ζm (fcode 0 ++ q) bπ d g g' tid l G E
      with "LFT PROPH UNIQ W Gκ Incl' G Bor") as "Upd"; [done|done| |done|].
    { have ? : Sized 𝔄 := Hz. rewrite lty_vsize_sized; [|apply (_: Sized (arrayₛ k 𝔄))]. rewrite /lty_size syn_bsize_array -Hy.
      exact Hl. }
    iModIntro. iApply (step_fupdN_wand with "Upd"). iIntros ">[$ V] !>".
    cbn [lty_pat]. rewrite view_asarray_rfn //. by iFrame "V".
  Qed.

  (** ** The views of the referents of unique borrows

      Every place well-formed inside a referent ([wpos_in]; but at the root of a referent,
      where only the fat interpretation is used) has a view, if it has no opened node
      ([lty_no_opened]); a compound place well-formed at the root of a
      referent ([wpos_uref]) has a view at the fat position. *)
  Lemma no_opened_fields {𝔄l} (lts: hlist lty 𝔄l) :
    foldr andb true (hcmap (λ _ lt, lty_no_opened lt) lts) = true →
    HForall (λ _ lt, lty_no_opened lt = true) lts.
  Proof.
    induction lts as [|𝔄 𝔄l lt lts IH]; [constructor|]. simpl.
    intros [??]%andb_true_iff. constructor; [done|by apply IH].
  Qed.

  (** A tail at a fat position that does not depend on the flag is compound (a slice place). *)
  Lemma lty_uknode_utail_cpd {𝔄} (lt: lty 𝔄) :
    lty_uknode UTail lt → lty_fatb lt = false → lty_is_cpd lt.
  Proof. destruct lt; try done. intros _ H. by apply orb_false_iff in H as [H _]. Qed.

  Lemma share_view_fleaf {𝔄} (lt: lty 𝔄) : lty_ileafb lt = true → share_view_fstmt lt.
  Proof.
    destruct lt; try done; intros Hl;
      [apply share_view_fofty|apply share_view_funiq_blocked'|].
    destruct (lty_ofty_case lt) as [[? ->]|Hn]; [apply share_view_fshrblk|by rewrite /= Hn in Hl].
  Qed.

  Lemma hlist_snoc_inv {𝔄l} (lts: hlist lty 𝔄l) :
    hnilb lts = false →
    ∃ 𝔄lb 𝔗 (lb: hlist lty 𝔄lb) (lt: lty 𝔗), existT 𝔄l lts = existT (𝔄lb ++ [𝔗]) (lb h++ +[lt]).
  Proof.
    induction lts as [|𝔄 𝔄l lt lts IH]; [done|]. intros _. destruct lts as [|lt' lts'].
    - by exists [], _, +[], lt.
    - destruct (IH eq_refl) as (𝔄lb & 𝔗 & lb & lt0 & Heq).
      exists (𝔄 :: 𝔄lb), 𝔗, (lt +:: lb), lt0.
      by apply (f_equal (λ s, existT (𝔄 :: projT1 s) (lt +:: projT2 s))) in Heq.
  Qed.

  Local Lemma share_view_ftstruct_gen {𝔄l} Lay (lts: hlist lty 𝔄l) :
    HForall (λ _ lt, ∀ s, wpos_in s → wp_uk s ≠ URoot → lty_wfg s lt → lty_no_opened lt = true →
      share_view_stmt lt) lts →
    lty_wfg wpos_uref (GStructLty Lay true lts) →
    lty_no_opened (GStructLty Lay true lts) = true →
    share_view_fstmt (GStructLty Lay true lts).
  Proof.
    intros Hall Hw Hn. rewrite lty_wfg_struct in Hw. destruct Hw as (_ & _ & Hu & _ & _ & Hf).
    cbn in Hu. apply no_opened_fields in Hn.
    destruct (hlist_snoc_inv lts Hu) as (𝔄lb & 𝔗 & lb & lt & Heq).
    have E := f_equal (@projT1 _ _) Heq. simpl in E. subst.
    apply inj_pair2_eq_dec in Heq; [|intros ??; apply (decide (_ = _))]. subst.
    apply ltys_wfg_app in Hf as (Hb & Ht & _).
    change (lty_wfg (wpos_field wpos_uref true true) lt) in Ht.
    change (HForall (λ _ lt, lty_wfg (wpos_field wpos_uref true false) lt) lb) in Hb.
    apply HForall_app in Hall as [Hallb Hallt]. apply HForall_cons_inv in Hallt as [Hallt _].
    apply HForall_app in Hn as [Hnb Hnt]. apply HForall_cons_inv in Hnt as [Hnt _].
    have Hut : lty_uknode UTail lt by destruct lt; destruct Ht as (_ & _ & Hn0 & _); first [exact Hn0|exact (proj1 Hn0)].
    have Hz : lty_esized lt by destruct lt; try done; cbn in Hut; naive_solver.
    destruct 𝔗; try done.
    apply share_view_ftstruct; [|done|].
    - clear -Hallb Hb Hnb. induction Hallb as [|𝔅 𝔅l lt' lts' Hlt _ IH]; [constructor|].
      apply HForall_cons_inv in Hb as [Hb1 Hb2]. apply HForall_cons_inv in Hnb as [Hn1 Hn2].
      constructor; [|by apply IH]. apply (Hlt (wpos_field wpos_uref true false)); done.
    - destruct (lty_fatb lt) eqn:Hft.
      + destruct (lty_ileafb lt) eqn:Hil; [by apply share_view_fleaf|].
        (* A shared-blocked slice place. *)
        destruct lt; simpl in Hil, Hut; try done. by apply share_view_shrblk_fcpd.
      + apply share_view_fstmt_nonleaf; [by apply lty_uknode_utail_cpd|done|].
        apply (Hallt (wpos_field wpos_uref true true)); done.
  Qed.

  (** The children of a node inside a referent are inside it, not at the root of a referent. *)
  Lemma wpos_in_in_nroot s : wpos_in s →
    wpos_in (wpos_child s (uk_in (wp_uk s))) ∧ wp_uk (wpos_child s (uk_in (wp_uk s))) ≠ URoot.
  Proof. intros (? & Hk & ?). split; [split_and!; [done|by apply uk_in_ne|done]|]. simpl. try unfold lty_wknode in *; by destruct (wp_uk s). Qed.
  Lemma wpos_in_field_nroot s b : wpos_in s →
    wpos_in (wpos_field s false b) ∧
    wp_uk (wpos_field s false b) ≠ URoot.
  Proof. intros (? & Hk & ?). split; [split_and!; [done|by apply uk_field_ne|done]|]. simpl. try unfold lty_wknode in *; by destruct (wp_uk s). Qed.
  Lemma wpos_in_slice_nroot s : wpos_in s →
    wpos_in (wpos_slice s) ∧ wp_uk (wpos_slice s) ≠ URoot.
  Proof. intros Hs. split; [apply wpos_in_slice, Hs|]. simpl. destruct Hs as (_ & Hk & _). by destruct (wp_uk s). Qed.

  Lemma lty_share_view_gen {𝔄} (lt: lty 𝔄) :
    (∀ s, wpos_in s → wp_uk s ≠ URoot → lty_wfg s lt → lty_no_opened lt = true → share_view_bstmt lt) ∧
    (lty_is_cpd lt → lty_wfg wpos_uref lt → lty_no_opened lt = true → share_view_fstmt lt).
  Proof.
    induction 𝔄, lt as [𝔄 ty|𝔄 ty α|𝔄 lt κ' IH|𝔄 n lt IH|𝔄l Lay u lts IH|𝔄 ty α|
      𝔄l EL tyl i lt IH|𝔄 lt κ' IH|𝔄 ty|𝔄 lt κ' IH|𝔄 ty|𝔄 lte IHe|𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2|𝔄 n Hn ty0 lt IH|𝔄l UL tyl lts IH|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX] using lty_ind'.
    - split; [intros; apply share_view_ofty|done].
    - split; [intros; apply share_view_uniq_blocked|done].
    - (* A nested unique borrow. *)
      have Hst : ∀ s, wpos_in s → lty_wfg s (UniqLty lt κ') → lty_no_opened (UniqLty lt κ') = true →
        share_view_stmt (UniqLty lt κ').
      { intros s Hs Hw Hn. destruct Hw as (_ & _ & _ & Hw). apply wpos_in_wfg_uniq in Hw; [|done].
        simpl in Hn.
        have Hu := lty_wfg_uok lt wpos_uref eq_refl eq_refl Hw.
        have Hcpd : lty_is_cpd lt → share_view_stmt (UniqLty lt κ').
        { intros Hc. apply share_view_uniq_cpd; [done|done|exact (lty_wfg_pmok lt wpos_uref eq_refl Hw)|by apply (proj2 IH)]. }
        destruct lt as [ty|ty α|lt' κ''|n lt'|L u lts|ty α|EL tyl i lt'|lt' κ''|ty|lt' κ''|ty|ty|
          n lt'|lt1 lt2 px|n ty lt'| |𝔄o lto tyo κo κlo| |Aa ka Hka tya wa lta|𝔅s ELs ltss| |].
        - apply share_view_uniq_leaf.
        - apply share_view_uniq_blk.
        - by apply Hcpd.
        - by apply Hcpd.
        - by apply Hcpd.
        - match goal with |- share_view_stmt (UniqLty (ShrBlocked ?lt0 _) _) =>
            destruct (lty_ofty_case lt0) as [[ty' ->]|Hn']; [apply share_view_uniq_shrblk|by apply Hcpd] end.
        - by apply Hcpd.
        - apply share_view_uniq_shr.
        - by destruct Hu as [[] _].
        - by destruct Hu as [[] _].
        - by destruct Hu as [[] _].
        - by apply Hcpd.
        - by apply Hcpd.
        - by apply Hcpd.
        - by apply Hcpd.
        - by apply Hcpd.
        - done.
        - by destruct Hu as [[] _].
        - by apply Hcpd.
        - by apply Hcpd.
        - by destruct Hu as [[] _].
        - by apply Hcpd. }
      split; [intros s Hs _ ? ?; apply share_view_stmt_bstmt; [by left|by apply (Hst s)]|].
      intros Hc Hw Hn. apply share_view_fstmt_nonleaf; [done|done|]. by apply (Hst wpos_uref).
    - (* An owned pointer. *)
      have Hst : ∀ s, wpos_in s → lty_wfg s (OwnPtrLty n lt) → lty_no_opened (OwnPtrLty n lt) = true →
        share_view_bstmt (OwnPtrLty n lt).
      { intros s Hs (_ & _ & _ & Hw) Hn. apply share_view_own.
        { eapply lty_wfg_pmok; [|exact Hw]. by destruct Hs. }
        have {}Hw : lty_wfg wpos_uref lt.
        { destruct Hs as (Hv & Hk & Ho). revert Hw. rewrite /wpos_own /wpos_child /= Hv Ho.
          by destruct (wp_uk s). }
        destruct (lty_ileafb lt) eqn:Hl; [by apply share_view_fleaf|].
        destruct lt; try done; try (by apply (proj2 IH)); try apply share_view_fshr;
          destruct Hw as (_ & _ & [] & _). }
      split; [intros s Hs _; by apply Hst|].
      intros Hc Hw Hn. apply share_view_fstmt_nonleaf; [done|done|].
      by apply share_view_bstmt_stmt, (Hst wpos_uref).
    - (* A struct. *)
      destruct u; last first.
      { have Hst : ∀ s, wpos_in s → lty_wfg s (StructLty Lay lts) →
          lty_no_opened (StructLty Lay lts) = true → share_view_bstmt (StructLty Lay lts).
        { intros s Hs Hw Hn. rewrite lty_wfg_struct in Hw. destruct Hw as (_ & _ & _ & _ & _ & Hw).
          apply no_opened_fields in Hn. apply share_view_struct. clear Lay.
          induction IH as [|𝔅 𝔅l lt lts Hlt _ IH']; [constructor|].
          destruct Hw as [Hw1 Hw2]. apply HForall_cons_inv in Hn as [Hn1 Hn2].
          destruct (wpos_in_field_nroot s (hnilb lts) Hs).
          constructor; [|by apply IH']. by apply (proj1 Hlt (wpos_field s false (hnilb lts))). }
        split; [intros s Hs _; by apply Hst|].
        intros Hc Hw Hn. apply share_view_fstmt_nonleaf; [done|done|].
        by apply share_view_bstmt_stmt, (Hst wpos_uref). }
      split.
      + (* Not at the root of a referent: no struct with an unsized tail there. *)
        intros s (_ & Hk & Ho) Hr Hw _. rewrite lty_wfg_struct in Hw. destruct Hw as (_ & _ & Hu & _).
        try unfold lty_wknode in *; rewrite ?Ho in Hu; by destruct (wp_uk s).
      + intros _ Hw Hn. apply share_view_ftstruct_gen; [|done|done].
        eapply HForall_impl; [|exact IH]. intros ?? [H _] s' ? ? ? ?.
        apply share_view_bstmt_stmt. by apply (H s').
    - destruct (lty_ofty_case ty) as [[? ->]|Hn].
      { split; [intros; apply share_view_shrblk|intros Hc; by simpl in Hc]. }
      split; [intros; by apply share_view_shrblk_cpd|]. intros _ _ _. by apply share_view_shrblk_fcpd.
    - (* A sum. *)
      have Hst : ∀ s, wpos_in s → lty_wfg s (SumLty EL tyl i lt) →
        lty_no_opened (SumLty EL tyl i lt) = true → share_view_stmt (SumLty EL tyl i lt).
      { intros s Hs (_ & _ & _ & _ & Hw) Hn. destruct (wpos_in_in_nroot s Hs).
        apply share_view_sum, share_view_bstmt_stmt, (proj1 IH (wpos_child s (uk_in (wp_uk s)))); done. }
      split; [intros s Hs _ ? ?; apply share_view_stmt_bstmt; [by left|by apply (Hst s)]|].
      intros Hc Hw Hn. apply share_view_fstmt_nonleaf; [done|done|]. by apply (Hst wpos_uref).
    - split; [intros; apply share_view_stmt_bstmt; [by left|apply share_view_shr]|done].
    - (* Resolved and moved-out nodes: not inside a referent. *)
      split; [|done]. intros s (_ & Hk & Ho) Hr (_ & _ & Hu & _) _. try unfold lty_wknode in *; rewrite ?Ho in Hu; by destruct (wp_uk s).
    - split; [|done]. intros s (_ & Hk & Ho) Hr (_ & _ & Hu & _) _. try unfold lty_wknode in *; rewrite ?Ho in Hu; by destruct (wp_uk s).
    - split; [|done]. intros s (_ & Hk & Ho) Hr (_ & _ & Hu & _) _. try unfold lty_wknode in *; rewrite ?Ho in Hu; by destruct (wp_uk s).
    - (* The elements of a slice. *)
      have Hst : ∀ s, wpos_in s → lty_wfg s (SliceLty lte) → lty_no_opened (SliceLty lte) = true →
        share_view_stmt (SliceLty lte).
      { intros s Hs (_ & _ & _ & _ & Hw & _) Hn. destruct (wpos_in_in_nroot s Hs).
        apply share_view_slice, (proj1 IHe (wpos_child s (uk_in (wp_uk s)))); done. }
      split; [intros s Hs _ ? ?; apply share_view_stmt_bstmt; [by left|by apply (Hst s)]|].
      intros Hc Hw Hn. apply share_view_fstmt_nonleaf; [done|done|]. by apply (Hst wpos_uref).
    - (* The elements of an array. *)
      have Hst : ∀ s, wpos_in s → lty_wfg s (ArrayLty n lt) → lty_no_opened (ArrayLty n lt) = true →
        share_view_bstmt (ArrayLty n lt).
      { intros s Hs (_ & _ & _ & _ & Hw) Hn. destruct (wpos_in_in_nroot s Hs).
        apply share_view_array, (proj1 IH (wpos_child s (uk_in (wp_uk s)))); done. }
      split; [intros s Hs _ ? ?; by apply (Hst s)|].
      intros Hc Hw Hn. apply share_view_fstmt_nonleaf; [done|done|].
      by apply share_view_bstmt_stmt, (Hst wpos_uref).
    - (* A split slice. *)
      have Hst : ∀ s, wpos_in s → lty_wfg s (ConcatLty lt1 lt2 px) →
        lty_no_opened (ConcatLty lt1 lt2 px) = true → share_view_bstmt (ConcatLty lt1 lt2 px).
      { intros s Hs Hw Hn. destruct (lty_wfg_in_concat s lt1 lt2 px Hs Hw) as (? & ? & ? & Hw1 & Hw2).
        simpl in Hn. apply andb_true_iff in Hn as [Hn1 Hn2]. destruct (wpos_in_slice_nroot s Hs).
        apply share_view_concat; [done..|by apply (proj1 IH1 (wpos_slice s))|
          by apply (proj1 IH2 (wpos_slice s))]. }
      split; [intros s Hs _ ? ?; by apply (Hst s)|].
      intros Hc Hw Hn. apply share_view_fstmt_nonleaf; [done|done|].
      by apply share_view_bstmt_stmt, (Hst wpos_uref).
    - (* The slice place of an array. *)
      have Hst : ∀ s, wpos_in s → lty_wfg s (AsSliceLty n ty0 lt) →
        lty_no_opened (AsSliceLty n ty0 lt) = true → share_view_bstmt (AsSliceLty n ty0 lt).
      { intros s Hs Hw Hnb. destruct (lty_wfg_in_asslice s n ty0 lt Hs Hw) as (? & ? & Hw').
        destruct (wpos_in_slice_nroot s Hs).
        apply share_view_asslice; [done..|by apply (proj1 IH (wpos_slice s))]. }
      split; [intros s Hs _ ? ?; by apply (Hst s)|].
      intros Hc Hw Hnb. apply share_view_fstmt_nonleaf; [done|done|].
      by apply share_view_bstmt_stmt, (Hst wpos_uref).
    - (* A union. *)
      have Hst : ∀ s, wpos_in s → lty_wfg s (UnionLty UL tyl lts) →
        lty_no_opened (UnionLty UL tyl lts) = true → share_view_bstmt (UnionLty UL tyl lts).
      { intros s Hs (_ & _ & Hk & Hw) Hn.
        destruct (wpos_in_in_nroot s Hs).
        cbn [lty_no_opened] in Hn.
        apply share_view_union. rewrite foldr_and_hcmap HForall_hlookup_iff in Hw.
        apply HForall_hlookup_iff=> j lt Hj.
        move: (Hw j) (proj1 (foldr_andb_hcmap_true _ _) Hn j). rewrite Hj. intros [_ Hwj] Hnj.
        by apply (proj1 (HForall_hlookup _ _ j IH lt Hj) (wpos_child s (uk_in (wp_uk s)))). }
      split; [intros s Hs _; by apply Hst|].
      intros Hc Hw Hn. apply share_view_fstmt_nonleaf; [done|done|].
      by apply share_view_bstmt_stmt, (Hst wpos_uref).
    - split; [intros ? ? ? ? Hn|intros ? ? Hn]; done.
    - split; [|done]. intros s (_ & Hk & Ho) Hr (_ & _ & Hu & _) _. try unfold lty_wknode in *; rewrite ?Ho in Hu; by destruct (wp_uk s).
    - (* A part seen as an array. *)
      have Hst : ∀ s, wpos_in s → lty_wfg s (AsArrayLty ka tya wa lta) →
        lty_no_opened (AsArrayLty ka tya wa lta) = true → share_view_stmt (AsArrayLty ka tya wa lta).
      { intros s Hs Hw Hnb. destruct (lty_wfg_in_asarray s ka tya wa lta Hs Hw) as (Hk0 & Hf & Hz & Hw').
        destruct (wpos_in_in_nroot s Hs).
        apply share_view_asarray; [done|done|done|apply share_view_bstmt_stmt; by apply (proj1 IHa (wpos_child s (uk_in (wp_uk s))))]. }
      split; [intros s Hs _ ? ?; apply share_view_stmt_bstmt; [by left|by apply (Hst s)]|].
      intros Hc Hw Hnb. apply share_view_fstmt_nonleaf; [done|done|]. by apply (Hst wpos_uref).
    - (* SumAnyLty: the views of the components *)
      have Hst : ∀ s, wpos_in s → lty_wfg s (SumAnyLty ELs ltss) →
        lty_no_opened (SumAnyLty ELs ltss) = true → share_view_stmt (SumAnyLty ELs ltss).
      { intros s Hs (_ & _ & _ & _ & Hw) Hn. destruct (wpos_in_in_nroot s Hs).
        apply share_view_sumany=> j.
        rewrite foldr_and_hcmap HForall_hlookup_iff in Hw. destruct (Hw j) as (_ & Hwj & _).
        have Hnj : lty_no_opened (ltss +!! j) = true.
        { revert Hn. cbn [lty_no_opened]. rewrite foldr_andb_hcmap_true. intros Hn. apply Hn. }
        apply share_view_bstmt_stmt, (proj1 (HForall_hlookup _ _ j IHs) (wpos_child s (uk_in (wp_uk s)))); done. }
      split; [intros s Hs _ ? ?; apply share_view_stmt_bstmt; [by left|by apply (Hst s)]|].
      intros Hc Hw Hn. apply share_view_fstmt_nonleaf; [done|done|]. by apply (Hst wpos_uref).
    - (* MaybeMoved: not in a view *)
      split; [|by intros []]. intros s Hs _ Hv _. exfalso. destruct Hs as (_ & Hk & _). destruct Hv as (_ & _ & Hn & _). simpl in Hn.
      by destruct (wp_uk s).
    - (* A focused slice place. *)
      have Hst : ∀ s, wpos_in s → lty_wfg s (SliceAtLty ltS pxS ltX) →
          lty_no_opened (SliceAtLty ltS pxS ltX) = true → share_view_stmt (SliceAtLty ltS pxS ltX).
      { intros s Hs Hw Hn. destruct (lty_wfg_in_sliceat s ltS ltX pxS Hs Hw) as (Hf & HwS & HwX).
        simpl in Hn. apply andb_true_iff in Hn as [HnS HnX]. destruct (wpos_in_in_nroot s Hs).
        apply share_view_sliceat; [done|by apply (proj1 IHS (wpos_child s (uk_in (wp_uk s))))|
          by apply (proj1 IHX (wpos_child s (uk_in (wp_uk s))))]. }
      split; [intros s Hs _ ? ?; apply share_view_stmt_bstmt; [by left|by apply (Hst s)]|].
      intros Hc Hw Hn. apply share_view_fstmt_nonleaf; [done|done|]. by apply (Hst wpos_uref).
  Qed.

  (** The view of the referent [lt] of a unique borrow ([lty_wfg wpos_uref lt], from the
      well-formedness of the place, [lty_wf (UniqLty lt κ)]), at the fat position of the
      referent; [lt] is compound, with no opened node. *)
  Lemma lty_share_view {𝔄} (lt: lty 𝔄) :
    lty_is_cpd lt → lty_wfg wpos_uref lt → lty_no_opened lt = true → share_view_fstmt lt.
  Proof. apply lty_share_view_gen. Qed.
End lty_share_view4.
