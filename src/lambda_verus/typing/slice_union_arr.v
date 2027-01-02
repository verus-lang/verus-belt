(** * The slice place of an array below union fields

The slice place of an array ([AsSliceLty n ty Z]) at a position [Ka] of the referent of a unique
borrow (or of the pointee of a box along the tail path) through struct fields and the fields of
unfolded unions without valid siblings ([pctx_ucpos Ka], [PctxUExcl Ka]). The frame of [Ka] sees
the exclusive bytes of [Z] at the length [n] ([pctx_hlen]):

- the absorb of a borrowed column ([ghost_vplace_asslice_absorb_union]): the column of the other
  elements leaves the storage of the unions of [Ka], element by element (the partial exchange
  [pctx_obgownb_xexchp]), and the exclusive bytes of the hole grow from those of the focused
  element to those of the column of every element;
- the focus and unfocus at a slice place with blocked columns
  ([ghost_vplace_asslice_focus_blk_union_path], [ghost_vplace_asslice_unfocus_blk_union]): the
  exclusive bytes of the hole are permuted ([asslice_ucpos_bconv]).

A focused element is well formed only where the program has the metadata of the slice
([lty_wknode], [wp_meta]), which is not the case below a union field ([wpos_child]): the places
of these rules are not reached by the focus rules there. *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export slice_union_absorb.
From lrust.typing Require Import type_context programs lft_contexts uniq_util own value_ctx bmask_plug pctx_tree
  place_own place_view place_slice slice_uniq_place slice_elem_place place_union_node pctx_xacc
  slice_enum_place lty_forget.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

Section slice_union_arr.
  Context `{!typeG Σ}.

  (** A pass over the elements of a node that threads a resource [I] through the steps. *)
  Lemma big_sepL2_fold_upd {A B} E (I: nat → iProp Σ) (Φ Ψ: nat → A → B → iProp Σ) (l1: list A)
      (l2: list B) :
    □ (∀ k a b, ⌜l1 !! k = Some a⌝ → ⌜l2 !! k = Some b⌝ → I k -∗ Φ k a b ={E}=∗ I (S k) ∗ Ψ k a b) -∗
    I 0 -∗ ([∗ list] k ↦ a; b ∈ l1; l2, Φ k a b) ={E}=∗
    I (length l1) ∗ [∗ list] k ↦ a; b ∈ l1; l2, Ψ k a b.
  Proof.
    iIntros "#St I L". iInduction l1 as [|a l1] "IH" forall (l2 I Φ Ψ);
      destruct l2 as [|b l2]; iDestruct (big_sepL2_length with "L") as %Hl; try done.
    { by iFrame. }
    rewrite !big_sepL2_cons. iDestruct "L" as "[H L]".
    iMod ("St" $! 0 a b with "[//] [//] I H") as "[I $]".
    iApply ("IH" $! l2 (λ k, I (S k)) (λ k, Φ (S k)) (λ k, Ψ (S k)) with "[] I L").
    iIntros "!>" (k a' b' Ha Hb) "I H". by iApply ("St" $! (S k) with "[%] [%] I H").
  Qed.

  (** An element whose position [Ke] (through unions) is a leaf, at the backend [bk0]: the bytes
      of the leaf at [bk0], and the element with the blocked leaf at [Ke] from these bytes in
      memory. *)
  Lemma obown_ucpos_phantom_bk {iv: bool} {𝔇 𝔄} `{!Sized 𝔇} `{!Sized 𝔄} (Ke: pctx 𝔇 𝔄) `{!PctxSwf Ke}
      `{!PctxUExcl Ke} bk0 m (ty: type 𝔇) α x ζm q tπ d g tid l E :
    pctx_ucpos Ke → ↑bkN ⊆ E → ptr_valid_range l (syn_vbsize x) →
    bk_wf bk0 -∗ ⧖((m + S d) `max` g) -∗
    ltype_obownb bk0 true false false iv (pctx_plug Ke (OfTy ty)) m (pctx_pat Ke (lty_pat (OfTy ty)))
      (pctx_rfn Ke x ζm q (inl (PlaceIn (pctx_get Ke x)))) tπ d g tid l ={E}=∗
    ⌜pctx_in Ke x ∧ pctx_ufit Ke (syn_bsize 𝔇) ∧ (pctx_hoffset Ke + syn_bsize 𝔇 ≤ syn_bsize 𝔄)%nat⌝ ∗
    ∃ fbs, ⌜length fbs = syn_bsize 𝔇⌝ ∗ bkfbytes bk0 (l +ₗ pctx_hoffset Ke) fbs ∗
      (bkfbytes [] (l +ₗ pctx_hoffset Ke) fbs -∗
        ltype_obownb bk0 true false false iv (pctx_plug Ke (UniqBlocked ty α)) m
          (pctx_pat Ke (lty_pat (UniqBlocked ty α))) (pctx_rfn Ke x ζm q (inl (PlaceIn (pctx_get Ke x))))
          tπ d g tid l).
  Proof.
    iIntros (HK HE Hvl) "#BK #⧖ H".
    have ? : PctxNoRef Ke by apply pctx_in_region_noref, pctx_ucpos_region.
    have Hreg := pctx_ucpos_region Ke HK. have Hne := pctx_ucpos_nend Ke HK.
    have Hpm : prfn_pmeta (𝔄:=𝔇) (inl (PlaceIn (pctx_get Ke x))) = syn_pmeta (pctx_get Ke x).
    { by apply prfn_pmeta_syn_sized. }
    iDestruct (ltype_obown_gplug_open Ke bk0 false (OfTy ty) m (lty_pat (OfTy ty))
      (inl (PlaceIn (pctx_get Ke x))) x ζm q tπ d g tid l with "H") as (tπh bkh) "(Hh & Fr & %Hlen)";
      [done|done|done|].
    iDestruct (pctx_obgownb_in with "Fr") as %Hin.
    rewrite (ltype_obownb_unfat bkh); [|by rewrite pctx_ucpos_hfat].
    iDestruct (ofty_leaf_rebk bkh [] with "Hh") as (fbs Hfb) "[Bs Cl]".
    have Hlf : ∀ π, length (bt_bytes (tπh π)) = length fbs. { intros π. by rewrite Hfb. }
    iMod (pctx_obgownb_xexch Ke E bk0 (lty_size (OfTy ty)) (prfn_pmeta (𝔄:=𝔇) (inl (PlaceIn (pctx_get Ke x))))
      with "BK Fr Bs") as (Hxf) "[Fr Bs]";
      [done|done|by apply pctx_tpmok_c|done|done|].
    have Hfl : length fbs = syn_bsize 𝔇.
    { rewrite -(Hlf inhabitant) (Hlen inhabitant). by apply syn_vbsize_sized, sized. }
    have [_ [Hb _]] := pctx_hfits_valid Ke x ζm q l Hreg Hin (pctx_swf_c Ke _) (pctx_tpmok_c Ke _) Hvl.
    rewrite (pctx_hole_offset_hoffset Ke x Hne) !syn_vbsize_sized in Hb; [|apply sized..].
    rewrite (pctx_thin_ptr_hoffset Ke _ x l Hreg Hne).
    iModIntro. iSplit; [iPureIntro; split_and!; [done|by eapply pctx_xfree_ufit; [|rewrite -Hfl]|done]|].
    iExists fbs. iSplit; [done|]. iFrame "Bs". iIntros "Bs".
    rewrite -(pctx_thin_ptr_hoffset Ke (lty_size (OfTy ty)) x l Hreg Hne).
    iDestruct ("Cl" with "Bs") as "Hh".
    rewrite (pctx_ucpos_mode Ke m HK) (pctx_ucpos_depth Ke d HK).
    iDestruct (ofty_phantom_bown _ ty α with "⧖ Hh") as "Hh".
    iApply (ltype_obown_gplug_close Ke bk0 false (UniqBlocked ty α) m (lty_pat (UniqBlocked ty α))
      (inl (PlaceIn (pctx_get Ke x))) x ζm q tπh bkh tπ d g tid l with "[Hh Fr]"); [done|done|].
    rewrite (pctx_ucpos_mode Ke m HK) (pctx_ucpos_depth Ke d HK).
    rewrite (ltype_obownb_unfat bkh); [|by rewrite pctx_ucpos_hfat]. rewrite /lty_vxexcl. cbn [slty_vexcl lty_size].
    rewrite -Hfl. iFrame.
  Qed.

  (** ** The exclusive bytes of the column *)

  Lemma concat_perm_pw {A} (F G H: nat → list A) (l: list nat) :
    (∀ i, i ∈ l → F i ≡ₚ G i ++ H i) → concat (F <$> l) ≡ₚ concat (G <$> l) ++ concat (H <$> l).
  Proof.
    induction l as [|i l IH]; intros Hf; [done|]. cbn [fmap list_fmap concat].
    rewrite Hf; [|set_solver]. rewrite IH; [|set_solver].
    rewrite -!app_assoc. apply Permutation_app_head. rewrite !app_assoc. apply Permutation_app_tail.
    apply Permutation_app_comm.
  Qed.

  Lemma concat_single {A} (Z: list A) j n :
    j < n → concat ((λ i, if decide (i = j) then Z else []) <$> seq 0 n) = Z.
  Proof.
    intros Hj. enough (H : ∀ s, concat ((λ i, if decide (i = j) then Z else []) <$> seq s n) =
      if decide (s ≤ j < s + n) then Z else []).
    { rewrite H decide_True //. lia. }
    clear Hj. induction n as [|n IH]; intros s.
    - rewrite decide_False //. lia.
    - cbn [seq fmap list_fmap concat]. rewrite IH.
      repeat case_decide; try lia; simpl; by rewrite ?app_nil_r.
  Qed.

  Lemma lty_rfn_asslice {𝔄} n `{!ArrayLen n} (ty: type 𝔄) (W: lty (sliceₛ 𝔄)) y ζm q :
    lty_rfn (AsSliceLty n ty W) y ζm q =
      inr (parray_set n (pmap (G:=λ 𝔅, prfn 𝔅) (λ _ x, inl (PlaceIn x)) y)
        (prfn_list (lty_rfn W (array_to_list y) ζm (fcode 0 ++ q)))).
  Proof. done. Qed.

  (** The exclusive bytes of the element [i] of a slice place of elements [lt] at the refinements
      [es], at the offset of the element; and those of the elements of a slice place whose
      elements before [j] and at [k] are [lt'] and the others [lt]. *)
  Local Definition col_vexcl {𝔄} (lt: lty 𝔄) (es: list (prfn 𝔄)) (i: nat) : list nat :=
    (λ e, i * syn_bsize 𝔄 + e)%nat <$>
      match es !! i with Some e => slty_vexcl None lt e | None => slty_excl None lt end.

  Local Definition col_mix {𝔄} (lt lt': lty 𝔄) (k: nat) (es: list (prfn 𝔄)) (n j: nat) : list nat :=
    concat ((λ i, if decide (i < j ∨ i = k) then col_vexcl lt' es i else col_vexcl lt es i) <$> seq 0 n).

  (** ** The conversion: the slice place of an array below unions, focused to uniform

      The place [pctx_plug Ka (AsSliceLty n tya Z)] at the backend [[]]: the frame of [Ka] sees
      the exclusive bytes of the slice place [Z] at the length [n]. The column of the other
      elements leaves the storage of the unions of [Ka] element by element (the partial
      exchange [pctx_obgownb_xexchp]): the exclusive bytes of the hole go from those of the
      focused element ([O]) to those of the column of every element ([N]). *)
  Lemma asslice_absorb_union_bconv {iv: bool} {ℭ 𝔄 𝔇} `{!Sized 𝔄} `{!Sized 𝔇} n `{!ArrayLen n}
      (tya: type 𝔄) (Ka: pctx (arrayₛ n 𝔄) ℭ) `{!PctxUExcl Ka} (Ke: pctx 𝔇 𝔄) `{!PctxUExcl Ke}
      (ty: type 𝔇) α px m ζm x q tπ d g tid l E :
    let lt := pctx_plug Ke (OfTy ty) in
    let lt' := pctx_plug Ke (UniqBlocked ty α) in
    let X := pctx_plug Ka (AsSliceLty n tya (SliceAtLty lt px lt')) in
    let X' := pctx_plug Ka (AsSliceLty n tya (SliceLty lt')) in
    pctx_ucpos Ka → pctx_ucpos Ke → syn_pindep 𝔇 = true → lty_colok false lt' = true → ↑bkN ⊆ E →
    ptr_valid_range l (syn_vbsize x) →
    (∀ p, col_path (pctx_path Ke []) (fcode 0 ++ pctx_path Ka q) (Some (px_len px 0)) p →
      blk_lookup_opt ζm p = None) →
    ⧖((m + S d) `max` g) -∗
    ltype_obownb [] false false false iv X m (lty_pat X) (lty_rfn X x ζm q) tπ d g tid l ={E}=∗
    ltype_obownb [] false false false iv X' m (lty_pat X') (lty_rfn X' x ζm q) tπ d g tid l.
  Proof.
    intros lt lt' X X' HKa HKe Hi Hc HE Hvl Hn.
    have ? := pctx_ucpos_swf Ka HKa. have ? := pctx_ucpos_swf Ke HKe.
    have ? : PctxNoRef Ka by apply pctx_in_region_noref, pctx_ucpos_region.
    have Hreg := pctx_ucpos_region Ka HKa. have Hne := pctx_ucpos_nend Ka HKa.
    set Z0 := AsSliceLty n tya (SliceAtLty lt px lt'). set Z1 := AsSliceLty n tya (SliceLty lt').
    set y := pctx_get Ka x. set q' := pctx_path Ka q.
    have Hr : lty_rfn Z1 y ζm q' = lty_rfn Z0 y ζm q'.
    { rewrite /Z0 /Z1 !lty_rfn_asslice. by rewrite (lty_rfn_absorb Ke ty α px _ ζm _ Hi Hn). }
    subst X X'. rewrite !lty_rfn_plug !lty_pat_plug -/y -/q' Hr.
    set r := lty_rfn Z0 y ζm q'.
    iIntros "#⧖ H".
    have Hpm : prfn_pmeta r = syn_pmeta (pctx_get Ka x) by apply prfn_pmeta_syn_sized, sized.
    iDestruct (ltype_obown_gplug_open Ka [] false Z0 m (lty_pat Z0) r x ζm q tπ d g tid l with "H")
      as (tπh bkh) "(Hh & Fr & %Hlen)"; [apply lty_rfn_lshape|done|done|].
    iDestruct (pctx_obgownb_in with "Fr") as %HinKa.
    iDestruct (pctx_obgownb_bkwf with "Fr") as "#BKh'".
    iDestruct ("BKh'" with "[]") as "#BKh"; [iApply bk_wf_nil|]. iClear "BKh'".
    rewrite (pctx_ucpos_mode Ka m HKa) (pctx_ucpos_depth Ka d HKa) (pctx_ucpos_hfat Ka HKa).
    set lh := pctx_thin_ptr Ka (lty_size Z0) x l.
    set iv' := pctx_hinv Ka iv.
    set ys := array_to_list y.
    have Hys : length ys = n by apply length_array_to_list.
    set k := px_len px 0.
    have [_ [Hb _]] := pctx_hfits_valid Ka x ζm q l Hreg HinKa (pctx_swf_c Ka _) (pctx_tpmok_c Ka _) Hvl.
    have Hvh : ptr_valid_range lh (n * syn_bsize 𝔄).
    { rewrite /lh (pctx_thin_ptr_hoffset Ka _ x l Hreg Hne).
      rewrite (pctx_hole_offset_hoffset Ka x Hne) in Hb.
      apply (ptr_valid_range_shift _ (syn_vbsize x)); [done|]. rewrite -/y in Hb.
      rewrite syn_vbsize_sized in Hb; [|apply sized]. rewrite -syn_bsize_array. lia. }
    rewrite /Z0 ltype_obown_asslice_sshape; [|done]. iDestruct "Hh" as "[Hh Pad]".
    cbn [ltype_obownb lty_pat lty_rfn]. rewrite /sliceat_bnode /elems_bnode /pat_nth /=.
    iDestruct "Hh" as "(%Hpx & %tπs & %Ht & B)".
    pose es := prfn_list (lty_rfn (SliceAtLty lt px lt') ys ζm (fcode 0 ++ q')).
    have Hes : length es = n. { rewrite /es /= length_imap //. }
    have Hk : k < n. { rewrite -Hes. exact (proj2 Hpx). }
    have Hlh : ∀ π, length (bt_bytes (tπh π)) = (n * syn_bsize 𝔄)%nat.
    { intros π. rewrite Hlen -/y syn_vbsize_sized; [|apply sized]. by rewrite -syn_bsize_array. }
    (* The frame at the exclusive bytes of the focused element, then at [Yc 0]. *)
    have HX0 : pctx_xseen Ka → lty_vxexcl Z0 r (pctx_hlen Ka) =
        slty_vexcl (Some n) (SliceAtLty lt px lt') (inr es).
    { intros _. rewrite /lty_vxexcl /Z0 /r lty_rfn_asslice. cbn [slty_vexcl].
      rewrite parray_to_list_set //. }
    rewrite (pctx_obgownb_xh_hlen Ka _ (λ _, slty_vexcl (Some n) (SliceAtLty lt px lt') (inr es)) HX0).
    iMod (pctx_obgownb_xexchp Ka E [] _ _ m x ζm q r tπh bkh tπ d g tid l (lty_size Z0) (n * syn_bsize 𝔄)
      _ (col_mix lt lt' k es n 0) 0 [] with "[] Fr []") as "(_ & Fr & _)";
      [done|done|by apply pctx_tpmok_c|done|done|simpl; lia| |iApply bk_wf_nil|by rewrite /bkfbytes|].
    { rewrite app_nil_r /col_mix.
      rewrite (concat_perm_pw _ (λ i, if decide (i = k) then col_vexcl lt' es k else [])
        (λ i, if decide (i = k) then [] else col_vexcl lt es i)).
      - rewrite concat_single //.
      - intros i _. case_decide as Hik; case_decide as Hik'; try lia; [by rewrite Hik' app_nil_r|done]. }
    (* The column of each other element leaves the storage of the unions of [Ka]. *)
    iMod (big_sepL2_fold_upd E (λ j, pctx_obgownb [] false false iv Ka (lty_size Z0) (prfn_pmeta r) m x ζm q r
        tπh (λ _, col_mix lt lt' k es n j) bkh tπ d g tid l) _
      (λ j e tπ', ltype_obownb bkh true false false iv' lt' m (lty_pat lt') e tπ' d g tid
        (lh +ₗ (j * syn_bsize 𝔄)%nat)) with "[] Fr B") as "[Fr B]".
    { iIntros "!>" (j e tπ' He Htj) "I H".
      have He' := He. rewrite list_lookup_imap in He'. apply fmap_Some in He' as (yj & Hyj & ->).
      have Hjn : j < n. { rewrite -Hys. by eapply lookup_lt_Some. }
      destruct (decide (j = k)) as [->|Hjk].
      - rewrite decide_True //.
        have -> : col_mix lt lt' k es n (S k) = col_mix lt lt' k es n k.
        { rewrite /col_mix. f_equal. apply list_fmap_ext=> i i' _.
          destruct (decide (i' < S k ∨ i' = k)), (decide (i' < k ∨ i' = k)); try done; exfalso; lia. }
        iModIntro. iFrame "I". by rewrite (ltype_obownb_colok_o bkh false false false).
      - rewrite !decide_False //.
        have He2 : es !! j = Some (lty_rfn lt yj ζm (fcode j ++ fcode 0 ++ q')).
        { rewrite /es /= list_lookup_imap Hyj /= decide_False //. }
        rewrite /lt /lt' !lty_rfn_plug !lty_pat_plug. cbn [lty_rfn lty_pat].
        iMod (obown_ucpos_phantom_bk Ke bkh m ty α yj ζm _ tπ' d g tid (lh +ₗ (j * syn_bsize 𝔄)%nat) E
          with "BKh ⧖ H") as "(%Hf & %fbs & %Hfl & Bs & Cl)"; [done|done| |].
        { rewrite syn_vbsize_sized; [|apply sized]. apply (ptr_valid_range_shift _ (n * syn_bsize 𝔄)); [done|]. nia. }
        destruct Hf as (HinKe & Hfit & Hhb).
        iEval (rewrite shift_thin_ptr_assoc_nat) in "Bs".
        iMod (pctx_obgownb_xexchp Ka E [] _ _ m x ζm q r tπh bkh tπ d g tid l (lty_size Z0) (n * syn_bsize 𝔄)
          _ (col_mix lt lt' k es n (S j)) (j * syn_bsize 𝔄 + pctx_hoffset Ke) fbs with "[] I Bs")
          as "(_ & I & Bs)"; [done|done|by apply pctx_tpmok_c|done|done|rewrite Hfl; nia| |iApply bk_wf_nil|].
        { rewrite -(concat_single (seq (j * syn_bsize 𝔄 + pctx_hoffset Ke) (length fbs)) j n) // /col_mix.
          apply concat_perm_pw. intros i _. destruct (decide (i = j)) as [->|Hij].
          - rewrite decide_True; [|lia]. rewrite decide_False; [|lia].
            rewrite /col_vexcl He2 /lt /lt' !lty_rfn_plug. cbn [lty_rfn].
            rewrite !slty_vexcl_plug //; [|by apply pctx_swf_c|by apply pctx_swf_c].
            rewrite /lty_vxexcl. cbn [slty_vexcl].
            rewrite (pctx_svexcl_perm None Ke yj ζm _ (seq 0 (syn_bsize 𝔇)) (syn_bsize 𝔇));
              [|by apply pctx_ucpos_region|by apply pctx_ucpos_nend|done|intros ? ?%elem_of_seq; lia|done].
            rewrite fmap_app. apply Permutation_app_head. rewrite Hfl -list_fmap_compose.
            rewrite (list_fmap_ext _ (Nat.add (j * syn_bsize 𝔄 + pctx_hoffset Ke)) (seq 0 (syn_bsize 𝔇)));
              [by rewrite fmap_add_seq Nat.add_0_r|]. intros ? ? _. simpl. lia.
          - destruct (decide (i < S j ∨ i = k)), (decide (i < j ∨ i = k)); try (by rewrite app_nil_r);
              exfalso; lia. }
        iEval (rewrite -shift_thin_ptr_assoc_nat) in "Bs". iModIntro. iFrame "I". by iApply "Cl". }
    rewrite (_ : length (prfn_list (lty_rfn (SliceAtLty lt px lt') ys ζm (fcode 0 ++ q'))) = n); [|done].
    (* The frame at the exclusive bytes of the column of every element. *)
    have HX1 : pctx_xseen Ka → (λ _: option nat, col_mix lt lt' k es n n) (pctx_hlen Ka) = lty_vxexcl Z1 r (pctx_hlen Ka).
    { intros _. rewrite /lty_vxexcl /r -Hr /Z1 lty_rfn_asslice. cbn [slty_vexcl].
      rewrite parray_to_list_set; [|by rewrite (lty_rfn_absorb Ke ty α px _ ζm _ Hi Hn)].
      rewrite (lty_rfn_absorb Ke ty α px _ ζm _ Hi Hn) /col_mix. f_equal.
      apply list_fmap_ext=> i i' Hi'. apply elem_of_list_lookup_2, elem_of_seq in Hi'.
      rewrite decide_True //. lia. }
    rewrite (pctx_obgownb_xh_hlen Ka _ _ HX1).
    iAssert (ltype_obownb bkh false false false iv' Z1 m (lty_pat Z1) (lty_rfn Z1 y ζm q') tπh d g tid lh)
      with "[B Pad]" as "Hh".
    { rewrite /Z1 ltype_obown_asslice_sshape; [|done]. iFrame "Pad".
      rewrite (lty_rfn_absorb Ke ty α px _ ζm _ Hi Hn).
      cbn [ltype_obownb lty_pat lty_rfn]. rewrite /slice_bnode /elems_bnode /pat_nth /=.
      iExists tπs. iSplit; [done|]. iExact "B". }
    iEval (rewrite Hr) in "Hh". iModIntro.
    iApply (ltype_obown_gplug_close Ka [] false Z1 m (lty_pat Z1) r x ζm q tπh bkh tπ d g tid l with "[Hh Fr]");
      [rewrite /r -Hr; apply lty_rfn_lshape|done|].
    rewrite (pctx_ucpos_mode Ka m HKa) (pctx_ucpos_depth Ka d HKa) (pctx_ucpos_hfat Ka HKa). iFrame.
  Qed.

  (** ** Facts of the absorb *)

  Lemma pctx_ucpos_ne {𝔅 𝔄} (Ka: pctx 𝔅 𝔄) e mm :
    pctx_ucpos Ka → pctx_ne Ka e mm = e ∧ pctx_nmm Ka e mm = mm.
  Proof.
    induction Ka in e, mm |- *; simpl; try done; intros H; try (apply andb_True in H as [_ H]); by apply IHKa.
  Qed.

  Lemma lty_is_cpd_plug_ucpos {𝔅 𝔄} (Ka: pctx 𝔅 𝔄) (X: lty 𝔅) :
    pctx_ucpos Ka → lty_is_cpd X → lty_is_cpd (pctx_plug Ka X).
  Proof. destruct Ka; simpl; done. Qed.

  Lemma lty_fatb_plug_ucpos {𝔅 𝔄} (Ka: pctx 𝔅 𝔄) (X: lty 𝔅) :
    pctx_ucpos Ka → lty_fatb X = false → lty_fatb (pctx_plug Ka X) = false.
  Proof.
    destruct Ka; simpl; try done. intros HK _. apply andb_True in HK as [Hu _]. by destruct u.
  Qed.

  Lemma pctx_no_shr_app_ucpos {ℭ 𝔅 𝔄} (Ka: pctx 𝔅 𝔄) (K2: pctx ℭ 𝔅) :
    pctx_ucpos Ka → pctx_no_shr K2 → pctx_no_shr (pctx_app Ka K2).
  Proof.
    induction Ka; simpl; try done; intros H H2; try (apply andb_True in H as [_ H]); by apply IHKa.
  Qed.

  Global Instance pctx_vroot_app {ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) `{!PctxVRoot K1} (K2: pctx ℭ 𝔅) :
    PctxVRoot (pctx_app K1 K2).
  Proof. rename select (PctxVRoot K1) into H. by destruct K1. Qed.

  Lemma pctx_vpath_app {ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) `{!PctxVRoot K1} (K2: pctx ℭ 𝔅) :
    pctx_vpath (pctx_app K1 K2) = pctx_path K2 (pctx_vpath K1).
  Proof. rename select (PctxVRoot K1) into H. destruct K1; try done; simpl; by rewrite pctx_path_app_ctx. Qed.

  (** ** The rule

      At the whole referent of a unique borrow (in [Uniq] mode), or in [Owned] mode along the tail
      path of the root ([pctx_ltail K]); the slice place of the array is at the position [Ka]
      through struct fields and the fields of unfolded unions without valid siblings. *)
  Lemma ghost_vplace_asslice_absorb_union {𝔄 𝔅 ℭ 𝔇} `{!Sized 𝔄} `{!Sized 𝔇} E L p
      (K: pctx ℭ 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} n `{!ArrayLen n} (tya: type 𝔄)
      (Ka: pctx (arrayₛ n 𝔄) ℭ) `{!PctxUExcl Ka} (Ke: pctx 𝔇 𝔄) `{!PctxUExcl Ke} (ty: type 𝔇) κ px :
    let lt := pctx_plug Ke (OfTy ty) in
    let lt' := pctx_plug Ke (UniqBlocked ty κ) in
    pctx_ucpos Ka → pctx_ucpos Ke → syn_pindep 𝔇 = true → lty_colok false lt' = true →
    pctx_hnsl K → is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K (pctx_plug Ka (AsSliceLty n tya (SliceAtLty lt px lt')))) +[]
      (pctx_plug K (pctx_plug Ka (AsSliceLty n tya (SliceLty lt')))) +[] 2
      (λ post '-[a], post -[(a.1, blk_col_filter (pctx_path Ke []) (fcode 0 ++ pctx_path Ka (pctx_vpath K))
        (Some (px_len px 0)) a.2)]).
  Proof.
    intros lt lt' HKa HKe Hi Hc' Hh Hfat Alv. have ? := pctx_ucpos_swf Ke HKe.
    set rc := pctx_path Ke []. set k := px_len px 0.
    set X := pctx_plug Ka (AsSliceLty n tya (SliceAtLty lt px lt')).
    set X' := pctx_plug Ka (AsSliceLty n tya (SliceLty lt')).
    set Ks := pctx_app Ka (PAsSlice n tya PHole).
    have HX : X = pctx_plug Ks (SliceAtLty lt px lt') by rewrite /Ks pctx_plug_app.
    have HX' : X' = pctx_plug Ks (SliceLty lt') by rewrite /Ks pctx_plug_app.
    have Hr : ∀ y ζm q, (∀ p, col_path rc (fcode 0 ++ pctx_path Ka q) (Some k) p → blk_lookup_opt ζm p = None) →
        lty_rfn X' y ζm q = lty_rfn X y ζm q.
    { intros y ζm q Hn. rewrite /X /X' !lty_rfn_plug !lty_rfn_asslice.
      by rewrite (lty_rfn_absorb Ke ty κ px _ ζm _ Hi Hn). }
    have Hcpd : ∀ W: lty (sliceₛ 𝔄), lty_is_cpd (pctx_plug Ka (AsSliceLty n tya W)).
    { intros W. by apply lty_is_cpd_plug_ucpos. }
    have Hfb : ∀ W: lty (sliceₛ 𝔄), lty_fatb (pctx_plug Ka (AsSliceLty n tya W)) = false.
    { intros W. by apply lty_fatb_plug_ucpos. }
    have Hfold : lty_fold X' = lty_fold X by apply lty_fold_plug_eq'.
    eapply vplace_ghost_tr; [|eapply (vplace_ghost_seq E L p _ (pctx_plug K X) _
      +[] +[] +[] 0 2);
      [apply (vplace_ghost_blk_map _ _ _ _ _ (blk_col_filter rc (fcode 0 ++ pctx_path Ka (pctx_vpath K)) (Some k)))|
       apply (vplace_ghost_change_hole_rfnm E L p K X X' +[] +[] -[]
         (λ _, True) (λ _ ζm q _, ∀ p, col_path rc (fcode 0 ++ pctx_path Ka q) (Some k) p →
           blk_lookup_opt ζm p = None) True 0)]].
    - intros post [a []] mask π Hpost. simpl. split; [|by intros _].
      intros p' Hp'. by apply blk_lookup_opt_col_filter_out.
    - intros y ζm. rewrite HX -pctx_plug_app.
      have -> : fcode 0 ++ pctx_path Ka (pctx_vpath K) = pctx_vpath (pctx_app K Ks).
      { by rewrite pctx_vpath_app /Ks pctx_path_app_ctx. }
      exact (lty_vrfn_absorb_filter (pctx_app K Ks) Ke ty κ px y ζm).
    - exact Alv.
    - exact Hfold.
    - rewrite Nat.add_0_r. apply lty_num_receipts_plug_le=> e mm.
      cbn [lty_num_receipts]. by apply (lty_num_receipts_absorb_ucpos Ke ty κ px).
    - rewrite HX HX'. apply lty_blk_ok_plug_sub.
      + by apply pctx_no_shr_app_ucpos.
      + apply pat_blk_absorb.
      + cbn [lty_pat]. rewrite !pat_okeys_struct /= !app_nil_r. set_solver.
    - done.
    - intros _ _. apply lty_wf_to_all=> s. rewrite HX HX'. intros Hw.
      apply (lty_wfg_plug_change Ks s (SliceAtLty lt px lt')); [|done|].
      + cbn [lty_fold]. f_equal. by apply lty_fold_plug_eq'.
      + apply (lty_wfg_slice_absorb _ lt lt' px); [done|]. by apply lty_wfg_plug.
    - intros xl y ζm q _ Hn. apply rfn_conv_eq. by apply Hr.
    - by iIntros.
    - split.
      + intros κ' Hu. apply uniq_hole_convmFI_sub.
        { rewrite HX HX' !lty_pat_plug. apply pat_blk_lfts_plug_mono, pat_blk_absorb. }
        apply (uniq_hole_conv_cpd_rfnmFI κ' X X' (λ _ _ ζm, ζm)); [apply Hcpd|apply Hcpd|apply Hfb|apply Hfb|done| |].
        * intros xl y ζm q _ Hn. apply rfn_conv_eq. by apply Hr.
        * iIntros (xl _ E' ζm y q tπ d g tid l HE' Hvl Hn) "#⧖ H".
          iMod (asslice_absorb_union_bconv n tya Ka Ke ty κ px 0 with "⧖ H") as "H";
            [done|done|done|done|trans lazyE; [apply bkN_lazyE|done]|done|done|].
          by iFrame.
      + intros Hu.
        have Hv : pctx_vfat K = true.
        { destruct Hfat as [[κ' Hκ]|Ht]; [by rewrite Hu in Hκ|by apply pctx_ltail_vfat]. }
        have Hx : pctx_xseen K = false.
        { rename select (PctxVRoot K) into HR. destruct (pctx_xseen K) eqn:Hs; [|done]. exfalso.
          destruct K; try (exfalso; exact HR); simpl in Hv, Hs; try done.
          all: try destruct (pctx_holeb _); try done.
          all: have := pctx_xseen_hfat_gen _ true (Is_true_eq_left _ Hs); congruence. }
        split_and!; [apply Hfb|apply Hfb|by apply hole_xok_unseen|].
        iIntros (xl _ bk E' m ζm y q tπ d g tid l Hbk Hn HE' Hvl) "#⧖ H".
        have -> : bk = [] by apply Hbk; rewrite Hv.
        iMod (asslice_absorb_union_bconv n tya Ka Ke ty κ px m with "⧖ H") as "H";
          [done|done|done|done|trans lazyE; [apply bkN_lazyE|done]|done|done|].
        by iFrame.
    - by iIntros.
  Qed.

  Lemma type_vplace_asslice_absorb_union_instr {𝔄 𝔅 ℭ 𝔇} `{!Sized 𝔄} `{!Sized 𝔇} E L I p
      (K: pctx ℭ 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} n `{!ArrayLen n} (tya: type 𝔄)
      (Ka: pctx (arrayₛ n 𝔄) ℭ) `{!PctxUExcl Ka} (Ke: pctx 𝔇 𝔄) `{!PctxUExcl Ke} (ty: type 𝔇) κ px :
    let lt := pctx_plug Ke (OfTy ty) in
    let lt' := pctx_plug Ke (UniqBlocked ty κ) in
    pctx_ucpos Ka → pctx_ucpos Ke → syn_pindep 𝔇 = true → lty_colok false lt' = true →
    pctx_hnsl K → is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (pctx_plug Ka (AsSliceLty n tya (SliceAtLty lt px lt')))] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (pctx_plug Ka (AsSliceLty n tya (SliceLty lt')))])
      (λ post '-[a], post -[(a.1, blk_col_filter (pctx_path Ke []) (fcode 0 ++ pctx_path Ka (pctx_vpath K))
        (Some (px_len px 0)) a.2)]).
  Proof. intros. apply typed_instr_of_ghost2. by apply ghost_vplace_asslice_absorb_union. Qed.


  (** ** Conversions of the slice place of an array below unions *)

  (** The exclusive bytes of a slice place of known length with one element focused are those of
      the uniform one, in another order. *)
  Lemma slty_vexcl_sliceat_perm {𝔄} (lte: lty 𝔄) px n es :
    px_len px 0 < n →
    slty_vexcl (Some n) (SliceAtLty lte px lte) (inr es) ≡ₚ slty_vexcl (Some n) (SliceLty lte) (inr es).
  Proof.
    intros Hk. cbn [slty_vexcl prfn_list]. symmetry.
    rewrite (concat_perm_pw _ (λ i, if decide (i = px_len px 0) then col_vexcl lte es (px_len px 0) else [])
      (λ i, if decide (i = px_len px 0) then [] else col_vexcl lte es i)).
    - rewrite concat_single //.
    - intros i _. rewrite /col_vexcl. case_decide as Hi; [by rewrite Hi app_nil_r|done].
  Qed.

  (** A conversion of the slice place of an array at the position [Ka] (through struct fields
      and the fields of unfolded unions), at the same refinement, whose exclusive bytes are a
      permutation of the old ones. *)
  Lemma asslice_ucpos_bconv {iv: bool} {ℭ 𝔄} `{!Sized 𝔄} n `{!ArrayLen n} (tya: type 𝔄)
      (Ka: pctx (arrayₛ n 𝔄) ℭ) `{!PctxUExcl Ka} (X X': lty (sliceₛ 𝔄)) (R: Prop) m ζm x q tπ d g tid l E :
    let ys := array_to_list (pctx_get Ka x) in
    let q' := fcode 0 ++ pctx_path Ka q in
    pctx_ucpos Ka → lty_sshape X → lty_sshape X' → ↑bkN ⊆ E → ptr_valid_range l (syn_vbsize x) →
    lty_rfn X' ys ζm q' = lty_rfn X ys ζm q' →
    (R → slty_vexcl (Some n) X' (inr (prfn_list (lty_rfn X ys ζm q'))) ≡ₚ
      slty_vexcl (Some n) X (inr (prfn_list (lty_rfn X ys ζm q')))) →
    (∀ bk (iv': bool) tπ' l', ltype_obownb bk false false false iv' X m (lty_pat X) (lty_rfn X ys ζm q') tπ' d g tid l' ={E}=∗
      ⌜R⌝ ∗ ltype_obownb bk false false false iv' X' m (lty_pat X') (lty_rfn X ys ζm q') tπ' d g tid l') →
    ltype_obownb [] false false false iv (pctx_plug Ka (AsSliceLty n tya X)) m
      (lty_pat (pctx_plug Ka (AsSliceLty n tya X))) (lty_rfn (pctx_plug Ka (AsSliceLty n tya X)) x ζm q)
      tπ d g tid l ={E}=∗
    ⌜R⌝ ∗ ltype_obownb [] false false false iv (pctx_plug Ka (AsSliceLty n tya X')) m
      (lty_pat (pctx_plug Ka (AsSliceLty n tya X'))) (lty_rfn (pctx_plug Ka (AsSliceLty n tya X')) x ζm q)
      tπ d g tid l.
  Proof.
    intros ys q' HKa HX HX' HE Hvl Hr Hx Hc.
    have ? := pctx_ucpos_swf Ka HKa.
    have ? : PctxNoRef Ka by apply pctx_in_region_noref, pctx_ucpos_region.
    set Z0 := AsSliceLty n tya X. set Z1 := AsSliceLty n tya X'.
    set y := pctx_get Ka x.
    have Hrz : lty_rfn Z1 y ζm (pctx_path Ka q) = lty_rfn Z0 y ζm (pctx_path Ka q).
    { by rewrite /Z0 /Z1 !lty_rfn_asslice Hr. }
    rewrite !lty_rfn_plug !lty_pat_plug -/y Hrz. set r := lty_rfn Z0 y ζm (pctx_path Ka q).
    iIntros "H".
    have Hpm : prfn_pmeta r = syn_pmeta (pctx_get Ka x) by apply prfn_pmeta_syn_sized, sized.
    iDestruct (ltype_obown_gplug_open Ka [] false Z0 m (lty_pat Z0) r x ζm q tπ d g tid l with "H")
      as (tπh bkh) "(Hh & Fr & %Hlen)"; [apply lty_rfn_lshape|done|done|].
    rewrite (pctx_ucpos_mode Ka m HKa) (pctx_ucpos_depth Ka d HKa) (pctx_ucpos_hfat Ka HKa).
    have Hys : length (prfn_list (lty_rfn X ys ζm q')) = n.
    { rewrite length_lty_rfn_pshape; [apply length_array_to_list|by apply lty_sshape_pshape]. }
    rewrite /Z0 ltype_obown_asslice_sshape; [|done]. iDestruct "Hh" as "[Hh Pad]".
    iMod (Hc with "Hh") as "[%HR Hh]".
    have HX0 : pctx_xseen Ka → lty_vxexcl Z0 r (pctx_hlen Ka) =
        slty_vexcl (Some n) X (inr (prfn_list (lty_rfn X ys ζm q'))).
    { intros _. rewrite /lty_vxexcl /Z0 /r lty_rfn_asslice. cbn [slty_vexcl]. rewrite parray_to_list_set //. }
    rewrite (pctx_obgownb_xh_hlen Ka _ (λ _, slty_vexcl (Some n) X (inr (prfn_list (lty_rfn X ys ζm q')))) HX0).
    iMod (pctx_obgownb_xexchp Ka E [] _ _ m x ζm q r tπh bkh tπ d g tid l (lty_size Z0) _
      _ (slty_vexcl (Some n) X' (inr (prfn_list (lty_rfn X ys ζm q')))) 0 [] with "[] Fr []") as "(_ & Fr & _)";
      [done|by apply pctx_ucpos_region|by apply pctx_tpmok_c|done|done|simpl; lia|by rewrite app_nil_r Hx|iApply bk_wf_nil|by rewrite /bkfbytes|].
    have HX1 : pctx_xseen Ka → (λ _: option nat, slty_vexcl (Some n) X' (inr (prfn_list (lty_rfn X ys ζm q'))))
        (pctx_hlen Ka) = lty_vxexcl Z1 r (pctx_hlen Ka).
    { intros _. rewrite /lty_vxexcl /r -Hrz /Z1 lty_rfn_asslice. cbn [slty_vexcl].
      rewrite parray_to_list_set; [by rewrite Hr|by rewrite Hr]. }
    rewrite (pctx_obgownb_xh_hlen Ka _ _ HX1).
    iAssert (ltype_obownb bkh false false false (pctx_hinv Ka iv) Z1 m (lty_pat Z1) (lty_rfn Z1 y ζm (pctx_path Ka q))
      tπh d g tid (pctx_thin_ptr Ka (lty_size Z0) x l)) with "[Hh Pad]" as "Hh".
    { rewrite /Z1 ltype_obown_asslice_sshape; [|done]. iFrame "Pad". by rewrite Hr. }
    iEval (rewrite Hrz) in "Hh". iModIntro. iSplit; [done|].
    iApply (ltype_obown_gplug_close Ka [] false Z1 m (lty_pat Z1) r x ζm q tπh bkh tπ d g tid l with "[Hh Fr]");
      [rewrite /r -Hrz; apply lty_rfn_lshape|done|].
    rewrite (pctx_ucpos_mode Ka m HKa) (pctx_ucpos_depth Ka d HKa) (pctx_ucpos_hfat Ka HKa). iFrame.
  Qed.


  Lemma ltype_obownb_sliceat_len {iv: bool} {𝔄} bk o c v (lt: lty 𝔄) px m p ys ζm q tπ d g tid l :
    ltype_obownb bk o c v iv (SliceAtLty lt px lt) m p (lty_rfn (SliceAtLty lt px lt) ys ζm q) tπ d g tid l ⊢
      ⌜px_len px 0 < length ys⌝.
  Proof.
    cbn [ltype_obownb lty_rfn]. rewrite /sliceat_bnode. iIntros "[%H _]". iPureIntro.
    destruct H as [_ H]. by rewrite length_imap in H.
  Qed.

  (** A conversion at the slice place of an array below union fields ([pctx_ucpos Ka]) at the
      whole referent of a unique borrow or in [Owned] mode along the tail path of the root, at
      the same refinement, whose exclusive bytes are a permutation of the old ones. *)
  Lemma vhole_conv_asslice_ucpos_rfnI {𝔅 ℭ 𝔄 ℭl} `{!Sized 𝔄} n `{!ArrayLen n} (K: pctx ℭ 𝔅) `{!PctxVRoot K}
      (Ka: pctx (arrayₛ n 𝔄) ℭ) `{!PctxUExcl Ka} (aty: type 𝔄) (X X': lty (sliceₛ 𝔄))
      (Q: plist (~~) ℭl → Prop) (P: list (~~𝔄) → plist (~~) ℭl → Prop) (R: Prop) :
    pctx_ucpos Ka → lty_sshape X → lty_sshape X' →
    is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    (∀ xl ys ζm q, Q xl → P ys xl → length ys = n → lty_rfn X' ys ζm q = lty_rfn X ys ζm q ∧
      (R → slty_vexcl (Some n) X' (inr (prfn_list (lty_rfn X ys ζm q))) ≡ₚ
        slty_vexcl (Some n) X (inr (prfn_list (lty_rfn X ys ζm q))))) →
    (∀ xl, Q xl → ∀ (iv: bool) bk E m ζm ys q tπ d g tid l, P ys xl →
      ltype_obownb bk false false false iv X m (lty_pat X) (lty_rfn X ys ζm q) tπ d g tid l ={E}=∗
      ⌜R⌝ ∗ ltype_obownb bk false false false iv X' m (lty_pat X') (lty_rfn X' ys ζm q) tπ d g tid l) →
    vhole_convmFI K (pctx_plug Ka (AsSliceLty n aty X)) (pctx_plug Ka (AsSliceLty n aty X')) (λ _ _ ζm, ζm)
      Q (λ y _ _ xl, P (array_to_list (pctx_get Ka y)) xl) R.
  Proof.
    intros HKa HX HX' Hfat Hr Hc.
    have Hcv : ∀ xl, Q xl → ∀ (iv: bool) E m ζm y q tπ d g tid l, ↑bkN ⊆ E → ptr_valid_range l (syn_vbsize y) →
        P (array_to_list (pctx_get Ka y)) xl →
        ltype_obownb [] false false false iv (pctx_plug Ka (AsSliceLty n aty X)) m
          (lty_pat (pctx_plug Ka (AsSliceLty n aty X))) (lty_rfn (pctx_plug Ka (AsSliceLty n aty X)) y ζm q)
          tπ d g tid l ={E}=∗
        ⌜R⌝ ∗ ltype_obownb [] false false false iv (pctx_plug Ka (AsSliceLty n aty X')) m
          (lty_pat (pctx_plug Ka (AsSliceLty n aty X'))) (lty_rfn (pctx_plug Ka (AsSliceLty n aty X')) y ζm q)
          tπ d g tid l.
    { intros xl HQ iv E m ζm y q tπ d g tid l HE Hvl HP.
      destruct (Hr xl _ ζm (fcode 0 ++ pctx_path Ka q) HQ HP (length_array_to_list _)) as [Hr1 Hr2].
      iIntros "H". iApply (asslice_ucpos_bconv n aty Ka X X' R m ζm y q tπ d g tid l E with "H");
        [done..|]. iIntros (bk iv' tπ' l') "H". rewrite -{2}Hr1. by iApply (Hc with "H"). }
    split.
    - intros κ _. apply (uniq_hole_conv_cpd_rfnmFI κ _ _ (λ _ _ ζm, ζm));
        [by apply lty_is_cpd_plug_ucpos|by apply lty_is_cpd_plug_ucpos|by apply lty_fatb_plug_ucpos|
         by apply lty_fatb_plug_ucpos|by apply lty_fold_plug_eq'| |].
      + intros xl y ζm q HQ HP. apply rfn_conv_eq. rewrite !lty_rfn_plug !lty_rfn_asslice.
        by rewrite (proj1 (Hr _ _ _ _ HQ HP (length_array_to_list _))).
      + iIntros (xl HQ E ζm y q tπ d g tid l HE Hvl HP) "_ H".
        iApply (Hcv with "H"); [done|trans lazyE; [apply bkN_lazyE|done]|done|done].
    - intros Hu.
      have Hv : pctx_vfat K = true.
      { destruct Hfat as [[κ' Hκ]|Ht]; [by rewrite Hu in Hκ|by apply pctx_ltail_vfat]. }
      have Hx : pctx_xseen K = false.
      { rename select (PctxVRoot K) into HR. destruct (pctx_xseen K) eqn:Hs; [|done]. exfalso.
        destruct K; try (exfalso; exact HR); simpl in Hv, Hs; try done.
        all: try destruct (pctx_holeb _); try done.
        all: have := pctx_xseen_hfat_gen _ true (Is_true_eq_left _ Hs); congruence. }
      split_and!; [by apply lty_fatb_plug_ucpos|by apply lty_fatb_plug_ucpos|by intros Hs; rewrite Hx in Hs|].
      iIntros (xl HQ bk E m ζm y q tπ d g tid l Hbk HP HE Hvl) "_ H".
      have -> : bk = [] by apply Hbk; rewrite Hv.
      iApply (Hcv with "H"); [done|trans lazyE; [apply bkN_lazyE|done]|done|done].
  Qed.


  (** The focus on an element of the slice place of an array below union fields whose elements
      have blocked leaves or receipts, as [ghost_vplace_asslice_focus_blk_path]. *)
  Lemma ghost_vplace_asslice_focus_blk_union_path {𝔄 𝔅 ℭ} `{!Sized 𝔄} E L p n `{!ArrayLen n}
      (K: pctx ℭ 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Ka: pctx (arrayₛ n 𝔄) ℭ) `{!PctxUExcl Ka}
      (aty: type 𝔄) (lte: lty 𝔄) pi :
    let lt := pctx_plug Ka (AsSliceLty n aty (SliceLty lte)) in
    let lt' := pctx_plug Ka (AsSliceLty n aty (SliceAtLty lte (VariableLength pi) lte)) in
    pctx_ucpos Ka → lty_colok false lte = true → pctx_hnsl K →
    is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    wp_meta (pctx_pos (pctx_app K Ka)) = true → lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[pi ◁ᵥ int_ty usize] (pctx_plug K lt') +[]
      (lty_num_receipts lte (pctx_vne K) (pctx_vnmm K) + 2)
      (λ post '-[a; i], λ mask π,
        (Z.to_nat i < n)%nat ∧ (px_len (VariableLength pi) 0 = Z.to_nat i → post -[a] mask π)).
  Proof.
    intros lt lt' HKa Hc Hh Hfat Hmt Alv.
    set Ks := pctx_app Ka (PAsSlice n aty PHole).
    have HX : lt = pctx_plug Ks (SliceLty lte) by rewrite /Ks pctx_plug_app.
    have HX' : lt' = pctx_plug Ks (SliceAtLty lte (VariableLength pi) lte) by rewrite /Ks pctx_plug_app.
    eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole_rfnmI E L p K lt lt' +[pi ◁ᵥ int_ty usize] +[] -[]
      (λ xl, px_ok (VariableLength pi) ∧ px_len (VariableLength pi) 0 = Z.to_nat (phd xl))
      (λ y _ _ xl, Z.to_nat (phd xl) < length (array_to_list (pctx_get Ka y))) True
      (lty_num_receipts lte (pctx_vne K) (pctx_vnmm K)))].
    - intros post [a [i []]] mask π [Hi Hpost]. split; [by rewrite length_array_to_list|].
      intros [_ Hl]. by apply Hpost.
    - done.
    - by apply lty_fold_plug_eq'.
    - rewrite /lt /lt' !lty_num_receipts_plug.
      destruct (pctx_ucpos_ne Ka (pctx_vne K) (pctx_vnmm K) HKa) as [-> ->]. cbn [lty_num_receipts]. lia.
    - rewrite HX HX'. destruct (pat_sliceat_elem_sub lte (VariableLength pi)).
      apply (lty_blk_ok_plug_sub E L K Ks); [by apply pctx_no_shr_app_ucpos|done|done].
    - done.
    - intros xl [Hok _]. rewrite /lty_wf_to /lty_wf_at HX HX'=> Hw.
      eapply (lty_wfg_plug_change Ks _ (SliceLty lte)); [done|exact Hw|].
      apply lty_wfg_slice_focus; [done|exact (px_ok_closed _ Hok)| |exact (lty_wfg_plug Ks _ _ Hw)].
      rewrite /Ks pctx_gpos_app /=. by rewrite /pctx_pos pctx_gpos_app in Hmt.
    - intros. apply rfn_conv_eq. by rewrite /lt /lt' !lty_rfn_plug !lty_rfn_asslice lty_rfn_sliceat_same.
    - iIntros (tid [i []]) "[Ti _]". iDestruct (tctx_val_elim with "Ti") as (v Hpv w d [-> Hw]) "_".
      apply int_ty_val_inv in Hw as [-> Hr]. iPureIntro. split; [by exists i|].
      by rewrite /px_len Hpv.
    - apply (vhole_conv_asslice_ucpos_rfnI n K Ka aty _ _ _
        (λ ys (xl: plist (~~) [intₛ usize]), Z.to_nat (phd xl) < length ys));
        [done|done|done|done| |].
      + intros xl ys ζm q [Hok Hl] Hy Hn. split; [apply lty_rfn_sliceat_same|]. intros _.
        apply slty_vexcl_sliceat_perm. by rewrite Hl -Hn.
      + intros xl [Hok Hl] ? ? E' ? ζm ys q tπ d g tid l Hy. apply (slice_focus_bconv _ false); [done|].
        split; [done|]. by rewrite Hl.
    - by iIntros.
  Qed.

  Lemma type_vplace_asslice_focus_blk_union_path_instr {𝔄 𝔅 ℭ} `{!Sized 𝔄} E L I p n `{!ArrayLen n}
      (K: pctx ℭ 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Ka: pctx (arrayₛ n 𝔄) ℭ) `{!PctxUExcl Ka}
      (aty: type 𝔄) (lte: lty 𝔄) pi :
    let lt := pctx_plug Ka (AsSliceLty n aty (SliceLty lte)) in
    let lt' := pctx_plug Ka (AsSliceLty n aty (SliceAtLty lte (VariableLength pi) lte)) in
    pctx_ucpos Ka → lty_colok false lte = true → pctx_hnsl K →
    is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    wp_meta (pctx_pos (pctx_app K Ka)) = true → lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt; pi ◁ᵥ int_ty usize]
      (skips (lty_num_receipts lte (pctx_vne K) (pctx_vnmm K)) (Seq Skip Skip))
      (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[a; i], λ mask π,
        (Z.to_nat i < n)%nat ∧ (px_len (VariableLength pi) 0 = Z.to_nat i → post -[a] mask π)).
  Proof. intros. apply typed_instr_of_ghost_skips. by eapply ghost_vplace_asslice_focus_blk_union_path. Qed.

  (** The unfocus. *)
  Lemma ghost_vplace_asslice_unfocus_blk_union {𝔄 𝔅 ℭ} `{!Sized 𝔄} E L p n `{!ArrayLen n}
      (K: pctx ℭ 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Ka: pctx (arrayₛ n 𝔄) ℭ) `{!PctxUExcl Ka}
      (aty: type 𝔄) (lte: lty 𝔄) px :
    let lt := pctx_plug Ka (AsSliceLty n aty (SliceAtLty lte px lte)) in
    let lt' := pctx_plug Ka (AsSliceLty n aty (SliceLty lte)) in
    pctx_ucpos Ka → lty_colok false lte = true → pctx_hnsl K →
    is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[] (pctx_plug K lt') +[] 2 (λ post '-[a], post -[a]).
  Proof.
    intros lt lt' HKa Hc Hh Hfat Alv.
    set Ks := pctx_app Ka (PAsSlice n aty PHole).
    have HX : lt = pctx_plug Ks (SliceAtLty lte px lte) by rewrite /Ks pctx_plug_app.
    have HX' : lt' = pctx_plug Ks (SliceLty lte) by rewrite /Ks pctx_plug_app.
    eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole_rfnmI E L p K lt lt' +[] +[] -[] (λ _, True)
        (λ y _ _ _, length (array_to_list (pctx_get Ka y)) = n) (px_len px 0 < n) 0)].
    - intros post [a []] mask π Hpost. split; [apply length_array_to_list|]. by intros _.
    - done.
    - by apply lty_fold_plug_eq'.
    - rewrite Nat.add_0_r HX HX'. apply lty_num_receipts_plug_le=> e mm /=. lia.
    - rewrite HX HX'. destruct (pat_slice_elem_sub lte px).
      apply (lty_blk_ok_plug_sub E L K Ks); [by apply pctx_no_shr_app_ucpos|done|done].
    - done.
    - intros ? ?. apply lty_wf_to_all=> s. rewrite HX HX'. intros Hw.
      eapply (lty_wfg_plug_change Ks _ (SliceAtLty lte px lte)); [done|exact Hw|].
      apply (lty_wfg_slice_unfocus _ _ px). exact (lty_wfg_plug Ks _ _ Hw).
    - intros. apply rfn_conv_eq. by rewrite /lt /lt' !lty_rfn_plug !lty_rfn_asslice lty_rfn_sliceat_same.
    - by iIntros.
    - apply (vhole_conv_asslice_ucpos_rfnI n K Ka aty _ _ _ (λ ys (_: plist (~~) []), length ys = n));
        [done|done|done|done| |].
      + intros xl ys ζm q _ _ Hn. split; [symmetry; apply lty_rfn_sliceat_same|]. intros Hk.
        symmetry. by apply slty_vexcl_sliceat_perm.
      + intros xl _ iv bk E' m ζm ys q tπ d g tid l Hn. iIntros "H".
        iDestruct (ltype_obownb_sliceat_len with "H") as %Hk.
        iMod (slice_unfocus_bconv _ false with "H") as "[_ H]"; [done|]. iModIntro. iSplit; [|done].
        iPureIntro. by rewrite -Hn.
    - by iIntros.
  Qed.

  Lemma type_vplace_asslice_unfocus_blk_union_instr {𝔄 𝔅 ℭ} `{!Sized 𝔄} E L I p n `{!ArrayLen n}
      (K: pctx ℭ 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Ka: pctx (arrayₛ n 𝔄) ℭ) `{!PctxUExcl Ka}
      (aty: type 𝔄) (lte: lty 𝔄) px :
    let lt := pctx_plug Ka (AsSliceLty n aty (SliceAtLty lte px lte)) in
    let lt' := pctx_plug Ka (AsSliceLty n aty (SliceLty lte)) in
    pctx_ucpos Ka → lty_colok false lte = true → pctx_hnsl K →
    is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt] (Seq Skip Skip) (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[a], post -[a]).
  Proof. intros. apply typed_instr_of_ghost2. by eapply ghost_vplace_asslice_unfocus_blk_union. Qed.
End slice_union_arr.
