(** * Column unblock in [Owned] mode

The column unblock of [slice_unblock_place.v] for a uniform slice place that is the whole
pointee of a box, the unsized tail of a struct there, or a part of a split slice place there
([pctx_box_tail]), at any context above the box. The leaves of the column become unblocked
leaves at the bytes their inheritances give back; the masks of the real lenders' leaves shrink
(a prophetic leaf becomes an unblocked one), so the access is closed with written bytes: the
bytes recorded for the slice in the box, with the final bytes of the column written at the
column of every element ([vplace_col_finb]). The bytes of the slice before the
unblock are the recorded bytes overlaid with its mask ([hole_breg]), so the new bytes are the
new recorded bytes overlaid with the new mask, also at the other (still blocked) columns.

At the end, [unblock_tctx_vplace_slice_col_tail]: the column unblock at a slice reached from the
whole referent of a unique borrow by the tail fields of structs (the slice is in [Owned] mode
there, below no box, and nothing is recorded for it): the referent is accessed in [Uniq] mode
and the tail fields are opened and closed around the unblock of the slice node. *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From guarding Require Import guard tactics.
From lrust.typing Require Export slice_absorb_dep_own.
From lrust.typing Require Import type_context programs lft_contexts uniq_util own value_ctx bmask_plug pctx_tree
  pctx_retype uniq_cmra bown_obs bytes_layout place_read place_puniq pbrel_nodes.
From lrust.lifetime Require Import lifetime_full.
Set Default Proof Using "Type".

Section slice_unblock_own.
  Context `{!typeG Σ}.

  (** The hole is reached by the tail fields of structs and the parts of split slice places
      (concatenation steps): [pctx_fat] with the concatenation steps. *)
  Fixpoint pctx_cfat {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool :=
    match K with
    | PHole => true
    | GPField _ u _ K la => u && hnilb la && pctx_cfat K
    | POpened _ _ _ K | PConcatL K _ _ | PConcatR _ K _ => pctx_cfat K
    | _ => false
    end.

  (** The hole is the whole pointee of a box, the unsized tail of a struct there, or a part of a
      split slice place there, below any steps: the nearest pointer step above the hole is a box
      ([GPOwn]) whose pointee reaches the hole by tail fields and concatenation steps
      ([pctx_cfat]). *)
  Fixpoint pctx_box_tail {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool :=
    match K with
    | GPOwn _ _ K => pctx_cfat K || pctx_box_tail K
    | GPField _ _ _ K _ | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | POpened _ _ _ K | PUniq _ K
    | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PAsSlice _ _ K | PAsArray _ _ _ K
    | PSliceAt _ _ _ K => pctx_box_tail K
    | _ => false
    end.

  (** The final bytes of a slice place in a box whose column [Ke] is unblocked: the bytes recorded
      for it in the box ([pctx_bget]), with the final bytes of the blocked leaf of every element
      written at its column (those of its borrow; nothing is written for an element from which
      nothing was lent, whose bytes do not change). *)
  Definition vplace_col_finb {𝔄 𝔅 𝔇} (K: pctx (sliceₛ 𝔄) 𝔅) (Ke: pctx 𝔇 𝔄) (x: ~~ (vplaceₛ 𝔅))
      : proph (list fbyte) := λ π,
    let fb := default [] (pctx_bget K (length (pctx_get K x.1) * syn_bsize 𝔄) x.1) in
    concat (imap (λ j y,
      let c := list_slice (j * syn_bsize 𝔄) (syn_bsize 𝔄) fb in
      match blk_rfn (pctx_get Ke y) x.2 (pctx_path Ke (fcode j ++ pctx_vpath K)) with
      | PlaceIn _ => c
      | PlaceProph _ _ fbp => list_inserts (pctx_hole_offset Ke y) (fbp π) c
      end) (pctx_get K x.1)).


  (** ** Contexts *)

  Lemma pctx_cfat_region {𝔅 𝔄} (K: pctx 𝔅 𝔄) : pctx_cfat K = true → pctx_in_region K = true.
  Proof.
    induction K; simpl; intros H; try discriminate; try done; try by apply IHK.
    apply andb_prop in H as [_ H]. by apply IHK.
  Qed.

  Lemma pctx_cfat_rmk {𝔅 𝔄} (K: pctx 𝔅 𝔄) mk : pctx_cfat K = true → pctx_rmk K mk = mk.
  Proof.
    induction K; simpl; intros H; try discriminate; try done; try by apply IHK.
    apply andb_prop in H as [_ H]. by apply IHK.
  Qed.

  Lemma pctx_cfat_xseen {𝔅 𝔄} (K: pctx 𝔅 𝔄) : pctx_cfat K = true → pctx_xseen K = false.
  Proof.
    induction K; simpl; intros H; try discriminate; try done; try by apply IHK.
    apply andb_prop in H as [_ H]. by apply IHK.
  Qed.

  Lemma pctx_cfat_uexcl {𝔅 𝔄} (K: pctx 𝔅 𝔄) : pctx_cfat K = true → pctx_uexcl K = true.
  Proof.
    induction K; simpl; intros H; try discriminate; try done; try by apply IHK.
    apply andb_prop in H as [_ H]. by apply IHK.
  Qed.

  Lemma pctx_cfat_uend {𝔅 𝔄} (K: pctx 𝔅 𝔄) : pctx_cfat K = true → pctx_uend K = None.
  Proof.
    induction K; simpl; intros H; try discriminate; try done; try by apply IHK.
    apply andb_prop in H as [_ H]. by apply IHK.
  Qed.

  Lemma pctx_box_tail_region {𝔅 𝔄} (K: pctx 𝔅 𝔄) : pctx_box_tail K = true → pctx_in_region K = false.
  Proof. induction K; simpl; intros H; try discriminate; try done; by apply IHK. Qed.

  Lemma pctx_box_tail_hasptr {𝔅 𝔄} (K: pctx 𝔅 𝔄) : pctx_box_tail K = true → pctx_hasptr K = true.
  Proof. induction K; simpl; intros H; try discriminate; try done; by apply IHK. Qed.

  Lemma pctx_box_tail_uend {𝔅 𝔄} (K: pctx 𝔅 𝔄) : pctx_box_tail K = true → pctx_uend K = None.
  Proof.
    induction K; simpl; intros H; try discriminate; try by apply IHK.
    - apply orb_true_iff in H as [H|H]; [by apply pctx_cfat_uend|by apply IHK].
    - destruct K; try discriminate; by apply IHK.
  Qed.

  Lemma pctx_box_tail_xseen {𝔅 𝔄} (K: pctx 𝔅 𝔄) : pctx_box_tail K = true → pctx_xseen K = false.
  Proof.
    induction K; simpl; intros H; try discriminate; try by apply IHK.
    - apply orb_true_iff in H as [H|H]; [by apply pctx_cfat_xseen|by apply IHK].
    - by rewrite (pctx_box_tail_region K H) IHK.
  Qed.

  Lemma pctx_box_tail_uexcl {𝔅 𝔄} (K: pctx 𝔅 𝔄) : pctx_box_tail K = true → PctxUExcl K.
  Proof.
    rewrite /PctxUExcl. induction K; simpl; intros H; try discriminate; try by apply IHK.
    - apply orb_true_iff in H as [H|H]; [by rewrite pctx_cfat_uexcl|by apply IHK].
    - rewrite (pctx_box_tail_hasptr K H) /=. by apply IHK.
  Qed.

  Lemma pctx_box_tail_bget {𝔅 𝔄} (K: pctx 𝔅 𝔄) n x : pctx_box_tail K = true → is_Some (pctx_bget K n x).
  Proof.
    induction K in x |- *; simpl; intros H; try discriminate; try by apply IHK.
    apply orb_true_iff in H as [H|H].
    - rewrite (pctx_cfat_region K H). by eexists.
    - rewrite (pctx_box_tail_region K H). by apply IHK.
  Qed.

  Lemma pctx_box_tail_bmk {𝔅 𝔄} (K: pctx 𝔅 𝔄) mk : pctx_box_tail K = true → pctx_bmk K mk = mk.
  Proof.
    induction K; simpl; intros H; try discriminate; try by apply IHK.
    apply orb_true_iff in H as [H|H].
    - rewrite (pctx_cfat_region K H). by apply pctx_cfat_rmk.
    - rewrite (pctx_box_tail_region K H). by apply IHK.
  Qed.

  (** ** Bytes *)

  Lemma bover_inserts_col o (L: list fbyte) (Lm M0: list (option fbyte)) (F: list fbyte) :
    length M0 = length F → length Lm = length L →
    list_inserts o L (bover (list_inserts o Lm M0) F) =
      bover (list_inserts o (replicate (length L) None) M0) (list_inserts o L F).
  Proof.
    intros HM HLm. apply list_eq=> p.
    rewrite lookup_inserts_gen length_bover !lookup_bover !lookup_inserts_gen length_replicate HLm HM.
    destruct (decide (o ≤ p < o + length L)) as [Hin|Hin].
    - destruct (decide (p < length F)) as [Hp|Hp]; [|done].
      rewrite lookup_replicate_2; [|lia].
      destruct (L !! (p - o)); done.
    - done.
  Qed.

  Lemma bmark_ok_inserts_col o (L: list fbyte) (Km: list (option fbyte)) F :
    length Km = length F → bmark_ok Km F →
    bmark_ok (list_inserts o (replicate (length L) None) Km) (list_inserts o L F).
  Proof.
    rewrite /bmark_ok. intros HK HF. apply list_eq=> p.
    have Hp : bover Km F !! p = F !! p by rewrite HF. rewrite lookup_bover in Hp.
    rewrite lookup_bover !lookup_inserts_gen length_replicate.
    destruct (decide (o ≤ p < o + length L)) as [Hin|Hin].
    - destruct (decide (p < length F)) as [Hl|Hl]; [|done].
      rewrite decide_True; [|lia]. rewrite lookup_replicate_2; [|lia].
      destruct (L !! (p - o)); done.
    - done.
  Qed.

  (** An insertion that does not change the bytes of a region at positions where its mask has
      no byte prophecy does not change its recorded bytes. *)
  Lemma inserts_self_none o (L: list fbyte) (M0: list (option fbyte)) (F: list fbyte) :
    length M0 = length F →
    list_inserts o L (bover (list_inserts o (replicate (length L) None) M0) F) =
      bover (list_inserts o (replicate (length L) None) M0) F →
    list_inserts o L F = F.
  Proof.
    intros HM H. rewrite (bover_inserts_col o L (replicate (length L) None) M0 F HM) in H;
      [|by rewrite length_replicate].
    apply list_eq=> p.
    have Hp : bover (list_inserts o (replicate (length L) None) M0) (list_inserts o L F) !! p =
      bover (list_inserts o (replicate (length L) None) M0) F !! p by rewrite H.
    rewrite !lookup_bover !lookup_inserts_gen length_replicate HM in Hp.
    rewrite lookup_inserts_gen.
    destruct (decide (o ≤ p < o + length L)) as [Hin|Hin]; [|done].
    destruct (decide (p < length F)) as [Hl|Hl]; [|rewrite lookup_ge_None_2; [done|lia]].
    rewrite lookup_replicate_2 in Hp; [|lia]. simpl in Hp.
    destruct (L !! (p - o)), (F !! p); simpl in Hp; congruence.
  Qed.

  Lemma concat_imap_chunks {A B} sz (ys: list B) (F: list A) :
    length F = length ys * sz → concat (imap (λ j _, list_slice (j * sz) sz F) ys) = F.
  Proof.
    revert F. induction ys as [|y ys IH]; intros F Hl.
    { destruct F; [done|]. simpl in Hl. lia. }
    rewrite imap_cons /=.
    rewrite (imap_ext _ (λ j _, list_slice (j * sz) sz (drop sz F))); last first.
    { intros j ? _. rewrite /list_slice drop_drop; repeat f_equal; try lia. }
    rewrite IH; [|rewrite length_drop; simpl in Hl; lia].
    rewrite /list_slice drop_0. apply take_drop.
  Qed.

  (** The change of the trees of the elements, writing the bytes: the old bytes [B] are the
      recorded bytes [F] overlaid with the mask [M], and the marks [K] agree with [F]; then the
      new bytes [B'] are the new recorded bytes [F'] overlaid with the new mask [M'], and the new
      marks [K'] agree with [F']. *)
  Definition cwrel (M M': list (option fbyte)) (B B' F F': list fbyte) (K K': list (option fbyte))
      : Prop :=
    B = bover M F → bmark_ok K F → B' = bover M' F' ∧ bmark_ok K' F'.

  Lemma cwrel_app M1 M1' B1 B1' F1 F1' K1 K1' M2 M2' B2 B2' F2 F2' K2 K2' :
    length M1 = length F1 → length M1' = length F1' → length K1 = length F1 → length K1' = length F1' →
    length B1 = length F1 →
    cwrel M1 M1' B1 B1' F1 F1' K1 K1' → cwrel M2 M2' B2 B2' F2 F2' K2 K2' →
    cwrel (M1 ++ M2) (M1' ++ M2') (B1 ++ B2) (B1' ++ B2') (F1 ++ F2) (F1' ++ F2') (K1 ++ K2) (K1' ++ K2').
  Proof.
    intros HM HM' HK HK' HB H1 H2 Hb Hk. rewrite /bmark_ok in Hk |- *.
    rewrite bover_app // in Hb. rewrite bover_app // in Hk.
    apply app_inj_1 in Hb as [Hb1 Hb2]; [|by rewrite length_bover].
    apply app_inj_1 in Hk as [Hk1 Hk2]; [|by rewrite length_bover].
    destruct (H1 Hb1 Hk1) as [-> Hk1']. destruct (H2 Hb2 Hk2) as [-> Hk2'].
    rewrite bover_app // bover_app //. rewrite /bmark_ok in Hk1' Hk2'. by rewrite Hk1' Hk2'.
  Qed.

  Lemma cwrel_concat (Ms Ms' Ks Ks': list (list (option fbyte))) (Bs Bs' Fs Fs': list (list fbyte)) :
    length Ms = length Fs → length Ms' = length Fs → length Ks = length Fs → length Ks' = length Fs →
    length Bs = length Fs → length Bs' = length Fs → length Fs' = length Fs →
    (∀ j F, Fs !! j = Some F →
      length (Ms !!! j) = length F ∧ length (Ms' !!! j) = length (Fs' !!! j) ∧
      length (Ks !!! j) = length F ∧ length (Ks' !!! j) = length (Fs' !!! j) ∧
      length (Bs !!! j) = length F ∧
      cwrel (Ms !!! j) (Ms' !!! j) (Bs !!! j) (Bs' !!! j) F (Fs' !!! j) (Ks !!! j) (Ks' !!! j)) →
    cwrel (concat Ms) (concat Ms') (concat Bs) (concat Bs') (concat Fs) (concat Fs') (concat Ks) (concat Ks').
  Proof.
    revert Ms Ms' Ks Ks' Bs Bs' Fs'. induction Fs as [|F Fs IH];
      intros Ms Ms' Ks Ks' Bs Bs' Fs' H1 H2 H3 H4 H5 H6 H7 H.
    { destruct Ms, Ms', Ks, Ks', Bs, Bs', Fs'; simpl in *; try lia. by intros. }
    destruct Ms as [|M Ms], Ms' as [|M' Ms'], Ks as [|K Ks], Ks' as [|K' Ks'], Bs as [|B Bs],
      Bs' as [|B' Bs'], Fs' as [|F' Fs']; simpl in *; try lia.
    destruct (H 0 F eq_refl) as (H1' & H2' & H3' & H4' & H5' & Hc). cbn in H1', H2', H3', H4', H5', Hc.
    apply cwrel_app; [done..|]. apply IH; [lia..|]. intros j F0 Hj. exact (H (S j) F0 Hj).
  Qed.

  Lemma cwrel_col o (L: list fbyte) (Lm M0: list (option fbyte)) B F K n :
    length L = n → length Lm = n → length M0 = length F → length K = length F →
    cwrel (list_inserts o Lm M0) (list_inserts o (replicate n None) M0) B
      (list_inserts o L B) F (list_inserts o L F) K (list_inserts o (replicate n None) K).
  Proof.
    intros <- HL HM HK -> Hk. split; [by apply bover_inserts_col|by apply bmark_ok_inserts_col].
  Qed.

  (** ** One element *)

  Lemma pctx_fields_bset {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) x o fb : pctx_fields Ke → pctx_bset Ke x o fb = x.
  Proof.
    intros HK. induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la| | | | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH]
      in x, HK |- *; simpl in HK |- *; try done.
    apply andb_True in HK as [_ HK]. rewrite IH //.
    have -> : phd (psepr x) -:: ptl (psepr x) = psepr x by destruct (psepr x).
    apply psep_app.
  Qed.

  (** The inheritance of the blocked leaf at the position [Ke] of an element gives back its bytes
      [fbs] and, at the lifetime of [ty], the leaf at a value [x']; the tree of the element
      changes at the leaf only, to [fbs]. The old bytes of the leaf are [bπ] (pinned by a
      prophetic refinement), and the denotation of the refinement and [bπ] are those of [x'] and
      [fbs] (a [▷] equalizer). *)
  Lemma elem_col_unblock_own {iv: bool} {𝔇 𝔄} `{!Sized 𝔇} `{!Sized 𝔄} (Ke: pctx 𝔇 𝔄) m (ty: type 𝔇) κ
      y ζm q lr tπ d g tid l :
    pctx_fields Ke → ptr_valid_range l (syn_bsize 𝔄) → prfn_lshape (UniqBlocked ty κ) (inl lr) →
    [†κ] -∗
    ltype_obownb [] true false false iv (pctx_plug Ke (UniqBlocked ty κ)) m
      (pctx_pat Ke (lty_pat (UniqBlocked ty κ))) (pctx_rfn Ke y ζm q (inl lr)) tπ d g tid l ={lazyB}=∗
    ∃ (bπ: proph (list fbyte)) (fbs: list fbyte), ⌜place_rfn_bpin lr bπ⌝ ∗
      ⌜∀ π, list_inserts (pctx_hole_offset Ke y) (bπ π) (bt_bytes (tπ π)) = bt_bytes (tπ π) ∧
        length (bπ π) = syn_bsize 𝔇 ∧ length (bt_bytes (tπ π)) = syn_bsize 𝔄⌝ ∗
      guarded_upd lazyE @[ty_lft ty] (∃ x' d1 g1 tπ', ⧖((m + S d1) `max` g1) ∗
        ▷ ((λ π, (place_rfn_den lr π, bπ π)) :== (λ π, (vπ x' π, fbs))) ∗
        ⌜length fbs = syn_bsize 𝔇 ∧ ∀ π,
          bt_bytes (tπ' π) = list_inserts (pctx_hole_offset Ke y) fbs (bt_bytes (tπ π)) ∧
          bt_marks (tπ' π) = list_inserts (pctx_hole_offset Ke y) (replicate (syn_bsize 𝔇) None)
            (bt_marks (tπ π))⌝ ∗
        ltype_obownb [] true false false iv (pctx_plug Ke (OfTy ty)) m
          (pctx_pat Ke (lty_pat (OfTy ty))) (pctx_rfn Ke y ζm q (inl (PlaceIn x'))) tπ' (d `max` d1) (g `max` g1)
          tid l).
  Proof.
    intros HK Hl Hsh. have ? := pctx_fields_noref Ke HK. have ? := pctx_fields_swf_c Ke HK.
    iIntros "#† N".
    have Hlv : ptr_valid_range l (syn_vbsize (prfn_wit (pctx_rfn Ke y ζm q (inl lr)))).
    { rewrite syn_vbsize_sized //; try apply sized. }
    iDestruct (bi.persistent_entails_r _ _ (ltype_bown_len (iv:=iv) (o:=true) (bk:=[]) false false
      (pctx_plug Ke (UniqBlocked ty κ)) m _ (pctx_rfn Ke y ζm q (inl lr)) tπ d g tid l Hlv) with "N")
      as "[N %Hlen0]".
    have Hpmx : prfn_pmeta (inl lr) = syn_pmeta (pctx_get Ke y).
    { apply prfn_pmeta_syn_sized. apply sized. }
    have Hly : ptr_valid_range l (syn_vbsize y) by rewrite syn_vbsize_sized; [done|apply sized].
    iDestruct (ltype_obown_gplug_open Ke [] false (UniqBlocked ty κ) m (lty_pat (UniqBlocked ty κ)) (inl lr)
      y ζm q tπ d g tid l Hsh Hpmx Hly with "N") as (tπh bkh) "(H & Fr & %Hlh)".
    iDestruct (bi.persistent_entails_r _ _ (pctx_fields_frame_bk Ke _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HK)
      with "Fr") as "[Fr ->]".
    iDestruct (pctx_obgown_self Ke with "[%] Fr") as %Hself; [exact Hpmx|].
    iEval (rewrite (pctx_fields_hfat Ke HK) (pctx_fields_hinv Ke iv HK) (pctx_fields_mode Ke m HK)
      (pctx_fields_depth Ke d HK)) in "H".
    iEval (cbn [ltype_obownb lty_pat]; rewrite /bleaf /leaf_bownb) in "H".
    iDestruct "H" as (bπ Htπh) "(_ & _ & %Hbl & %Hpin & Inh)".
    iMod (fupd_mask_mono with "(Inh †)") as (fv fbs) "[B U]"; [done|].
    have Hreg : pctx_in_region Ke by rewrite pctx_fields_region.
    iModIntro. iExists bπ, fbs. iSplit; [done|]. iSplit.
    { iPureIntro. intros π. destruct (Hself Hreg π) as [_ Hs]. rewrite Htπh /= in Hs. split_and!; [done|done|].
      rewrite Hlen0 syn_vbsize_sized //; try apply sized. }
    iApply (guarded_upd_mono with "[B Fr] U").
    iIntros "(%d' & %g' & #⧖' & %x' & %Hfv & Eqz & Gho) !>".
    iDestruct (fbytes_at_rfbytes_at ty x' with "B") as "B".
    rewrite (rfbytes_at_vbytes_frz _ _ _ x') //. iDestruct "B" as "[%Hpm1 Pt1]".
    iDestruct (vbytes_frz_length with "Pt1") as %Hlfb.
    iDestruct (vbytes_frz_vsize with "Pt1") as %Hvs.
    have Hlf : length fbs = syn_bsize 𝔇.
    { rewrite Hlfb Hvs syn_vbsize_sized //; try apply sized. }
    iDestruct (pctx_obgown_depth_mono Ke _ _ _ _ _ _ _ _ _ _ _ _ d g (d `max` d') (g `max` g')
      with "Fr") as "Fr"; [lia|lia|].
    have Hpm' : prfn_pmeta (inl (PlaceIn x')) = prfn_pmeta (inl lr).
    { apply prfn_pmeta_eq_sized. apply sized. }
    iDestruct (pctx_obgown_change Ke [] _ (prfn_pmeta (inl lr)) m y ζm q
      (inl lr) (inl (PlaceIn x')) tπh (λ _, bt_leaf fbs) _ [] tπ _ _ tid l (Some fbs)
      eq_refl Hpm' Hpmx with "Fr") as (tπ') "(Fr & %Hb & %Hmk)".
    { split; [|apply hole_rpin_leaf]. left. intros π. rewrite /= prfn_breg_in. split; [done|].
      rewrite Hlh syn_vbsize_sized //; try apply sized. }
    { left. by apply pctx_fields_uexcl. }
    rewrite /pctx_xset pctx_fields_bset //.
    iExists x', d', g', tπ'. iFrame "⧖'".
    iSplitL "Eqz"; [by iApply place_rfn_brel_eqz|].
    iSplit.
    { iPureIntro. split; [done|]. intros π. rewrite (Hb π) (Hmk π) (pctx_fields_region Ke HK) (pctx_fields_rmk Ke _ HK).
      by rewrite bt_marks_leaf Hlf. }
    iDestruct (pctx_fields_frame_xh Ke _ _ _ _ _ _ _ _ _ _ _ _ _ (lty_xexcl (OfTy ty)) with "Fr") as "Fr"; [done|].
    have Hsh' : prfn_lshape (OfTy ty) (inl (PlaceIn x')) by solve_lshape.
    iApply (ltype_obown_gplug_close Ke [] false (OfTy ty) m (lty_pat (OfTy ty))
      (inl (PlaceIn x')) y ζm q (λ _, bt_leaf fbs) [] tπ' _ _ tid l Hsh' (eq_trans Hpm' Hpmx)).
    rewrite (pctx_fields_hfat Ke HK) (pctx_fields_hinv Ke iv HK) (pctx_fields_mode Ke m HK)
      (pctx_fields_depth Ke _ HK) Hpm'. iSplitR "Fr"; [|iExact "Fr"].
    cbn [ltype_obownb lty_pat]. rewrite /bleaf /leaf_bownb /ofty_rel_bb /ofty_owned_atb /bkfrz.
    iExists (λ _, fbs). iSplit; [done|]. iExists x', fbs. iSplit; [done|]. iSplit; [done|].
    rewrite vbytes_frz_sized. iFrame "Pt1".
    iApply (bi.laterN_mono with "Gho"). iIntros "G".
    iDestruct (ty_gho_own_depth_mono _ _ _ (d `max` d') (g `max` g') with "G") as "[$ _]"; lia.
  Qed.

  (** ** The elements *)

  Local Notation brfn Ke y ζm q j := (blk_rfn (pctx_get Ke y) ζm (pctx_path Ke (fcode j ++ q))).

  (** The elements at the offsets [k + j]; [cs !!! j] are the old bytes of the leaf of the
      element [j] and the bytes its inheritance gave back. *)
  Lemma elems_col_unblock_own {iv: bool} {𝔇 𝔄} `{!Sized 𝔇} `{!Sized 𝔄} (Ke: pctx 𝔇 𝔄) m (ty: type 𝔇) κ
      ζm q k (ys: list (~~𝔄)) tπs d g R tid l :
    pctx_fields Ke →
    (∀ j, j < length ys → ptr_valid_range (l +ₗ ((k + j) * syn_bsize 𝔄)%nat) (syn_bsize 𝔄)) →
    [†κ] -∗ ⧖R -∗
    ([∗ list] j ↦ y; tπ ∈ ys; tπs, ltype_obownb [] true false false iv (pctx_plug Ke (UniqBlocked ty κ)) m
      (pctx_pat Ke (lty_pat (UniqBlocked ty κ)))
      (pctx_rfn Ke y ζm (fcode (k + j) ++ q) (inl (brfn Ke y ζm q (k + j))))
      tπ d g tid (l +ₗ ((k + j) * syn_bsize 𝔄)%nat)) ={lazyB}=∗
    ∃ cs: list (proph (list fbyte) * list fbyte), ⌜length cs = length ys⌝ ∗
      ⌜∀ j y tπ c, ys !! j = Some y → tπs !! j = Some tπ → cs !! j = Some c →
        place_rfn_bpin (brfn Ke y ζm q (k + j)) c.1 ∧
        ∀ π, list_inserts (pctx_hole_offset Ke y) (c.1 π) (bt_bytes (tπ π)) = bt_bytes (tπ π) ∧
          length (c.1 π) = syn_bsize 𝔇 ∧ length (bt_bytes (tπ π)) = syn_bsize 𝔄⌝ ∗
      guarded_upd lazyE @[ty_lft ty] (∃ xs d' g' tπs' R',
        ⌜length xs = length ys ∧ length tπs' = length ys ∧ d ≤ d' ∧ g ≤ g' ∧ R ≤ R' ∧
          (d' ≤ d ∨ m + S d' ≤ R') ∧ g' ≤ g `max` R'⌝ ∗ ⧖R' ∗
        ▷ ([∗ list] j ↦ y; x ∈ ys; xs,
          (λ π, (place_rfn_den (brfn Ke y ζm q (k + j)) π, (cs !!! j).1 π)) :==
          (λ π, (vπ x π, (cs !!! j).2))) ∗
        ⌜∀ j y tπ tπ', ys !! j = Some y → tπs !! j = Some tπ → tπs' !! j = Some tπ' →
          length (cs !!! j).2 = syn_bsize 𝔇 ∧ ∀ π,
          bt_bytes (tπ' π) = list_inserts (pctx_hole_offset Ke y) (cs !!! j).2 (bt_bytes (tπ π)) ∧
          bt_marks (tπ' π) = list_inserts (pctx_hole_offset Ke y) (replicate (syn_bsize 𝔇) None)
            (bt_marks (tπ π))⌝ ∗
        [∗ list] j ↦ y; tπ ∈ zip_with (pctx_set Ke) ys xs; tπs',
          ltype_obownb [] true false false iv (pctx_plug Ke (OfTy ty)) m
          (pctx_pat Ke (lty_pat (OfTy ty)))
          (pctx_rfn Ke y ζm (fcode (k + j) ++ q) (inl (PlaceIn (pctx_get Ke y))))
          tπ d' g' tid (l +ₗ ((k + j) * syn_bsize 𝔄)%nat)).
  Proof.
    intros HK. have ? := pctx_fields_noshr Ke HK.
    revert k tπs. induction ys as [|y ys IH]; intros k tπs Hv; iIntros "#† #⧖ H".
    - iDestruct (big_sepL2_nil_inv_l with "H") as %->. iModIntro. iExists []. iSplit; [done|].
      iSplit; [iPureIntro; by intros ????|].
      iApply guarded_upd_intro. iModIntro. iExists [], d, g, [], R. iFrame "⧖".
      iSplit; [iPureIntro; simpl; lia|]. iSplit; [by iIntros "!>"|]. iSplit; [iPureIntro; by intros ?????|done].
    - iDestruct (big_sepL2_cons_inv_l with "H") as (tπ tπs0 ->) "[H1 H]".
      rewrite Nat.add_0_r.
      iMod (elem_col_unblock_own with "† H1") as (bπ fbs Hpin Hs) "U1";
        [done|by move: (Hv 0 ltac:(simpl; lia)); rewrite Nat.add_0_r|exact (lty_rfn_lshape (UniqBlocked _ _) _ _ _)|].
      iMod (IH (S k) with "† ⧖ [H]") as (cs Hcl Hcs) "U2".
      { intros j Hj. replace (S k + j) with (k + S j) by lia. apply Hv. simpl. lia. }
      { iApply (big_sepL2_mono with "H"). intros j y' tπ' _ _. by rewrite Nat.add_succ_r. }
      iModIntro. iExists ((bπ, fbs) :: cs). iSplit; [iPureIntro; simpl; lia|]. iSplit.
      { iPureIntro. intros [|j] y' tπ' c Hy Htπ Hc; simpl in Hy, Htπ, Hc.
        - injection Hy as <-. injection Htπ as <-. injection Hc as <-. rewrite Nat.add_0_r. by split.
        - replace (k + S j) with (S k + j) by lia. by apply (Hcs j y' tπ' c). }
      iDestruct (guarded_upd_sep with "U1 U2") as "U".
      iApply (guarded_upd_mono with "[] U").
      iIntros "[(%x1 & %d1 & %g1 & %tπ1 & #⧖1 & Eqz1 & %Ht1 & H1)
        (%xs & %d2 & %g2 & %tπs2 & %R2 & %Hd2 & #⧖2 & Eqz2 & %Ht2 & H2)] !>".
      iExists (x1 :: xs), ((d `max` d1) `max` d2), ((g `max` g1) `max` g2), (tπ1 :: tπs2),
        (((m + S d1) `max` g1) `max` R2).
      iSplit; [iPureIntro; simpl; lia|]. iCombine "⧖1 ⧖2" as "$".
      iSplitL "Eqz1 Eqz2".
      { iNext. rewrite big_sepL2_cons Nat.add_0_r. iFrame "Eqz1".
        iApply (big_sepL2_mono with "Eqz2"). intros j y' x' _ _. by rewrite Nat.add_succ_r. }
      iSplit.
      { iPureIntro. intros [|j] y' tπ' tπ'' Hy Htπ Htπ'; simpl in Hy, Htπ, Htπ'.
        - injection Hy as <-. injection Htπ as <-. injection Htπ' as <-. exact Ht1.
        - exact (Ht2 j y' tπ' tπ'' Hy Htπ Htπ'). }
      cbn [zip_with]. rewrite big_sepL2_cons Nat.add_0_r. iSplitL "H1".
      + rewrite pctx_get_set; [|by apply pctx_fields_in]. rewrite pctx_rfn_set; [|by apply pctx_fields_in].
        iApply (ltype_bown_owned_depth_mono with "H1"); lia.
      + iApply (big_sepL2_mono with "H2"). iIntros (j y' tπ' _ _) "H". rewrite Nat.add_succ_r.
        iApply (ltype_bown_owned_depth_mono with "H"); lia.
  Qed.

  (** The node: the old trees of the elements [tπs] and the new ones [tπs']. *)
  Lemma slice_col_unblock_own {iv: bool} {o v} {𝔇 𝔄} `{!Sized 𝔇} `{!Sized 𝔄} (Ke: pctx 𝔇 𝔄) m (ty: type 𝔇) κ ζm
      (ys: list (~~𝔄)) q tπ d g R tid l :
    pctx_fields Ke → ptr_valid_range l (length ys * syn_bsize 𝔄) →
    [†κ] -∗ ⧖R -∗
    ltype_obownb [] o false v iv (SliceLty (pctx_plug Ke (UniqBlocked ty κ))) m
      (lty_pat (SliceLty (pctx_plug Ke (UniqBlocked ty κ))))
      (lty_rfn (SliceLty (pctx_plug Ke (UniqBlocked ty κ))) ys ζm q) tπ d g tid l ={lazyB}=∗
    ∃ (cs: list (proph (list fbyte) * list fbyte)) tπs, ⌜length cs = length ys ∧ length tπs = length ys⌝ ∗
      ⌜∀ π, tπ π = elems_tree tπs π⌝ ∗
      ⌜∀ j y tπj c, ys !! j = Some y → tπs !! j = Some tπj → cs !! j = Some c →
        place_rfn_bpin (brfn Ke y ζm q j) c.1 ∧
        ∀ π, list_inserts (pctx_hole_offset Ke y) (c.1 π) (bt_bytes (tπj π)) = bt_bytes (tπj π) ∧
          length (c.1 π) = syn_bsize 𝔇 ∧ length (bt_bytes (tπj π)) = syn_bsize 𝔄⌝ ∗
      guarded_upd lazyE @[ty_lft ty] (∃ xs d' g' tπs' R',
        ⌜length xs = length ys ∧ length tπs' = length ys ∧ d ≤ d' ∧ g ≤ g' ∧ R ≤ R' ∧
          (d' ≤ d ∨ m + S d' ≤ R') ∧ g' ≤ g `max` R'⌝ ∗ ⧖R' ∗
        ▷ ([∗ list] j ↦ y; x ∈ ys; xs,
          (λ π, (place_rfn_den (brfn Ke y ζm q j) π, (cs !!! j).1 π)) :==
          (λ π, (vπ x π, (cs !!! j).2))) ∗
        ⌜∀ j y tπj tπj', ys !! j = Some y → tπs !! j = Some tπj → tπs' !! j = Some tπj' →
          length (cs !!! j).2 = syn_bsize 𝔇 ∧ ∀ π,
          bt_bytes (tπj' π) = list_inserts (pctx_hole_offset Ke y) (cs !!! j).2 (bt_bytes (tπj π)) ∧
          bt_marks (tπj' π) = list_inserts (pctx_hole_offset Ke y) (replicate (syn_bsize 𝔇) None)
            (bt_marks (tπj π))⌝ ∗
        ltype_obownb [] o false v iv (SliceLty (pctx_plug Ke (OfTy ty))) m
          (lty_pat (SliceLty (pctx_plug Ke (OfTy ty))))
          (lty_rfn (SliceLty (pctx_plug Ke (OfTy ty))) (zip_with (pctx_set Ke) ys xs) ζm q)
          (elems_tree tπs') d' g' tid l).
  Proof.
    iIntros (HK Hl) "#† #⧖ H". cbn [ltype_obownb lty_pat lty_rfn].
    rewrite /slice_bnode /elems_bnode /pat_nth /=.
    iDestruct "H" as (tπs Ht) "H". rewrite big_sepL2_imap_l'.
    iDestruct (big_sepL2_length with "H") as %Hlt.
    have Hv : ∀ j, j < length ys → ptr_valid_range (l +ₗ ((0 + j) * syn_bsize 𝔄)%nat) (syn_bsize 𝔄).
    { intros j Hj. apply (ptr_valid_range_shift _ _ _ _ Hl). simpl. nia. }
    iMod (elems_col_unblock_own Ke m ty κ ζm q 0 ys tπs with "† ⧖ [H]") as (cs Hcl Hcs) "U"; [done|exact Hv|..].
    { iApply (big_sepL2_mono with "H"). iIntros (j y tπ' _ _) "H".
      rewrite lty_rfn_plug lty_pat_plug. iExact "H". }
    iModIntro. iExists cs, tπs. iSplit; [done|]. iSplit; [done|]. iSplit; [done|].
    iApply (guarded_upd_mono with "[] U").
    iIntros "(%xs & %d' & %g' & %tπs' & %R' & %Hl' & ⧖' & Eqz & %Hts & H) !>".
    iExists xs, d', g', tπs', R'. iFrame "⧖' Eqz". iSplit; [done|]. iSplit; [done|].
    iExists tπs'. iSplit; [done|]. rewrite big_sepL2_imap_l'.
    iApply (big_sepL2_mono with "H"). iIntros (j y tπ' _ _) "H".
    rewrite lty_rfn_plug lty_pat_plug. iExact "H".
  Qed.

  (** ** Masks *)

  (** The mask of an element whose leaf at [Ke] has the refinement [lr]: the mask of [lr] at its
      offset in the mask of the element with an unblocked leaf. *)
  Lemma elem_bmask_leaf {𝔄 𝔇} `{!Sized 𝔄} `{!Sized 𝔇} (Ke: pctx 𝔇 𝔄) y ζm q (lr: place_rfn 𝔇) l π :
    pctx_fields Ke → ptr_valid_range l (syn_bsize 𝔄) →
    prfn_bmask (pctx_rfn Ke y ζm q (inl lr)) (syn_bsize 𝔄) π =
      list_inserts (pctx_hole_offset Ke y) (place_rfn_bmask lr (syn_bsize 𝔇) π)
        (prfn_bmask (pctx_rfn Ke y ζm q (inl (PlaceIn (pctx_get Ke y)))) (syn_bsize 𝔄) π) ∧
    pctx_hole_offset Ke y + syn_bsize 𝔇 ≤ syn_bsize 𝔄.
  Proof.
    intros HK Hl.
    have Hl' : ptr_valid_range l (syn_vbsize y) by rewrite syn_vbsize_sized; [done|apply sized].
    have Hreg : pctx_in_region Ke by rewrite pctx_fields_region.
    have [Hsw Htp] := pctx_fields_swf_c Ke HK.
    destruct (pctx_hfits_valid Ke y ζm q l Hreg (pctx_fields_in Ke y HK) Hsw Htp Hl') as (Hf & Hb & Hs).
    have Hpm : prfn_pmeta (inl (PlaceIn (pctx_get Ke y))) = syn_pmeta (pctx_get Ke y).
    { apply (prfn_pmeta_inl (PlaceIn (pctx_get Ke y))). }
    have Hpm' : prfn_pmeta (inl lr) = prfn_pmeta (inl (PlaceIn (pctx_get Ke y))).
    { apply prfn_pmeta_eq_sized. apply sized. }
    rewrite -Hpm in Hf Hs.
    rewrite (prfn_bmask_plug Ke y ζm q _ _ (syn_bsize 𝔄) π Hreg (pctx_fields_in Ke y HK) Hsw Htp Hf Hpm' Hpm
      (pctx_fields_umsep Ke y ζm q HK)).
    rewrite (syn_vbsize_sized y) in Hs Hb; [|apply sized..].
    rewrite (syn_vbsize_sized (pctx_get Ke y)) in Hs Hb; [|apply sized..].
    rewrite Hs prfn_bmask_inl. done.
  Qed.

  (** ** Observations from the equalizers of a column, with an index on the right *)

  Lemma proph_eqzs_list_i {X Y A} (ys: list X) (xs: list Y) (F: nat → X → proph A)
      (V: nat → Y → proph A) :
    ([∗ list] j ↦ y; x ∈ ys; xs, F j y :== V j x) -∗
    (λ π, imap (λ j y, F j y π) ys) :== (λ π, imap (λ j x, V j x π) xs).
  Proof.
    iInduction ys as [|y ys] "IH" forall (F V xs); iIntros "H".
    - iDestruct (big_sepL2_nil_inv_l with "H") as %->. iApply proph_eqz_refl.
    - iDestruct (big_sepL2_cons_inv_l with "H") as (x xs' ->) "[E1 H]".
      iDestruct ("IH" $! (λ j, F (S j)) (λ j, V (S j)) with "H") as "E2".
      iApply (proph_eqz_combine2 _ _ _ _ _ _ (λ l, hd (V 0 x inhabitant) l) tail with "E1 E2");
        [by intros π; rewrite imap_cons|by intros π; rewrite imap_cons|].
      intros π H1 H2. rewrite !imap_cons H1. f_equal. exact H2.
  Qed.

  Lemma proph_obs_dep_list_i {Y A} (xs: list Y) (V: nat → Y → proph A) ζl :
    ([∗ list] j ↦ x ∈ xs, ∃ wπ, ⌜wπ ./ ζl⌝ ∗ ⟨π, V j x π = wπ π⟩) -∗
    ∃ wπ: proph (list A), ⌜wπ ./ ζl⌝ ∗ ⟨π, imap (λ j x, V j x π) xs = wπ π⟩.
  Proof.
    iInduction xs as [|x xs] "IH" forall (V); iIntros "L".
    - iExists (λ _, []). iSplit; [iPureIntro; by intros ???|]. by iApply proph_obs_true.
    - iDestruct "L" as "[(%wπ & %Hd & O1) L]". iDestruct ("IH" $! (λ j, V (S j)) with "L") as (wπl Hdl) "O2".
      iExists (λ π, wπ π :: wπl π). iSplit.
      + iPureIntro. intros π π' Heq. simpl. by rewrite (Hd π π' Heq) (Hdl π π' Heq).
      + iCombine "O1 O2" as "O". iApply (proph_obs_impl with "O")=> π [H1 H2]. by rewrite imap_cons H1 H2.
  Qed.

  Lemma proph_eqzs_use_guarded_i {X Y A} E Fm n G (ys: list X) (xs: list Y)
      (F: nat → X → proph A) (V: nat → Y → proph A) ζl q :
    ↑prophN ⊆ Fm → Fm ⊆ E →
    (G &&{Fm; n}&&> q:+[ζl]) -∗ £ n -∗
    ([∗ list] j ↦ y; x ∈ ys; xs, F j y :== V j x) -∗
    ([∗ list] j ↦ x ∈ xs, ∃ wπ, ⌜wπ ./ ζl⌝ ∗ ⟨π, V j x π = wπ π⟩) -∗
    G ={E}=∗ ⟨π, ∀ j y x, ys !! j = Some y → xs !! j = Some x → F j y π = V j x π⟩ ∗ G.
  Proof.
    iIntros (??) "#Gt £ H W G".
    iDestruct (proph_eqzs_list_i with "H") as "Eqz".
    iDestruct (proph_obs_dep_list_i with "W") as (wπ Hd) "Ow".
    iMod (proph_eqz_use_guarded_obs with "Ow Gt £ Eqz G") as "[O $]"; [done..|].
    iModIntro. iApply (proph_obs_impl with "O")=> π Hπ j y x Hy Hx.
    have Hj : imap (λ j y, F j y π) ys !! j = imap (λ j x, V j x π) xs !! j by rewrite Hπ.
    rewrite !list_lookup_imap Hy Hx in Hj. by injection Hj.
  Qed.

  (** ** The bytes of the new tree *)

  Lemma length_list_slice_le {A} o n (l: list A) : o + n ≤ length l → length (list_slice o n l) = n.
  Proof. intros. rewrite /list_slice length_take length_drop. lia. Qed.

  Lemma bt_bytes_elems_tree tπs π : bt_bytes (elems_tree tπs π) = concat ((λ tπ, bt_bytes (tπ π)) <$> tπs).
  Proof. rewrite /elems_tree /=. by rewrite -list_fmap_compose. Qed.

  Lemma bt_marks_elems_tree tπs π : bt_marks (elems_tree tπs π) = concat ((λ tπ, bt_marks (tπ π)) <$> tπs).
  Proof. rewrite /elems_tree bt_marks_concat. by rewrite -list_fmap_compose. Qed.

  Lemma chunk_bover sz (Bs: list (list fbyte)) (Ms: list (list (option fbyte))) F j B M :
    Forall (λ l, length l = sz) Bs → Forall (λ l, length l = sz) Ms →
    concat Bs = bover (concat Ms) F → Bs !! j = Some B → Ms !! j = Some M →
    B = bover M (list_slice (j * sz) sz F).
  Proof.
    intros HB HM H HBj HMj.
    rewrite -(list_slice_concat_uniform sz Bs j B HB HBj) H list_slice_bover.
    by rewrite (list_slice_concat_uniform sz Ms j M HM HMj).
  Qed.

  (** The new bytes of a slice place whose elements change at some bytes: the bytes of the tree
      of the element [j] change at the offset [off j y] to [Fb j], its marks there to [None]; its
      old mask is [Lo j y] at that offset in [M0 j y], its new mask is [None] there. The new
      recorded bytes are the bytes [F] recorded for the old place with [Fb j] written at the
      offset of every element, overlaid with the new mask. *)
  Lemma col_unblock_bytes_at {𝔄} `{!Sized 𝔄} (lt lt': lty 𝔄) ζm q (ys ys': list (~~𝔄))
      (off: nat → ~~𝔄 → nat) (Fb: nat → list fbyte) (Lo M0: nat → ~~𝔄 → list (option fbyte))
      tπs tπs' tπh (F: list fbyte) π :
    length tπs = length ys → length tπs' = length ys → length ys' = length ys →
    (∀ π, tπh π = elems_tree tπs π) →
    (∀ j tπj, tπs !! j = Some tπj → ∀ π, length (bt_bytes (tπj π)) = syn_bsize 𝔄) →
    (∀ j y tπj tπj', ys !! j = Some y → tπs !! j = Some tπj → tπs' !! j = Some tπj' →
      length (Fb j) = length (Lo j y) ∧ ∀ π,
      bt_bytes (tπj' π) = list_inserts (off j y) (Fb j) (bt_bytes (tπj π)) ∧
      bt_marks (tπj' π) = list_inserts (off j y) (replicate (length (Fb j)) None) (bt_marks (tπj π))) →
    (∀ j y, ys !! j = Some y → length (M0 j y) = syn_bsize 𝔄 ∧
      prfn_bmask (lty_rfn lt y ζm (fcode j ++ q)) (syn_bsize 𝔄) π = list_inserts (off j y) (Lo j y) (M0 j y)) →
    (∀ j y y', ys !! j = Some y → ys' !! j = Some y' →
      prfn_bmask (lty_rfn lt' y' ζm (fcode j ++ q)) (syn_bsize 𝔄) π =
        list_inserts (off j y) (replicate (length (Fb j)) None) (M0 j y)) →
    bt_bytes (tπh π) = prfn_breg (lty_rfn (SliceLty lt) ys ζm q) F π →
    bmark_ok (bt_marks (tπh π)) F →
    let fb := concat (imap (λ j y, list_inserts (off j y) (Fb j)
      (list_slice (j * syn_bsize 𝔄) (syn_bsize 𝔄) F)) ys) in
    bt_bytes (elems_tree tπs' π) = prfn_breg (lty_rfn (SliceLty lt') ys' ζm q) fb π ∧
    length fb = length (bt_bytes (tπh π)) ∧ bmark_ok (bt_marks (elems_tree tπs' π)) fb ∧
    ∀ j y tπj, ys !! j = Some y → tπs !! j = Some tπj →
      bt_bytes (tπj π) = bover (prfn_bmask (lty_rfn lt y ζm (fcode j ++ q)) (syn_bsize 𝔄) π)
        (list_slice (j * syn_bsize 𝔄) (syn_bsize 𝔄) F).
  Proof.
    intros Hlt Hlt' Hlx Ht Hlen Hts HMo HMn Hb Hk fb. set sz := syn_bsize 𝔄.
    have Hn : length (bt_bytes (tπh π)) = length ys * sz.
    { rewrite Ht bt_bytes_elems_tree (length_concat_const sz); [by rewrite length_fmap Hlt|].
      apply Forall_lookup=> j B. rewrite list_lookup_fmap. destruct (tπs !! j) as [tπj|] eqn:Htj; [|done].
      intros [= <-]. by apply (Hlen j tπj). }
    have HF : length F = length ys * sz by rewrite -Hn Hb prfn_breg_length.
    set f := λ (j: nat) (x: ~~𝔄), lty_rfn lt x ζm (fcode j ++ q).
    set f' := λ (j: nat) (x: ~~𝔄), lty_rfn lt' x ζm (fcode j ++ q).
    set Fs := imap (λ j (_: ~~𝔄), list_slice (j * sz) sz F) ys.
    set Fs' := imap (λ j y, list_inserts (off j y) (Fb j) (list_slice (j * sz) sz F)) ys.
    set Ms := (λ e, prfn_bmask e sz π) <$> imap f ys.
    set Ms' := (λ e, prfn_bmask e sz π) <$> imap f' ys'.
    set Bs := (λ tπ, bt_bytes (tπ π)) <$> tπs. set Bs' := (λ tπ, bt_bytes (tπ π)) <$> tπs'.
    set Ks := (λ tπ, bt_marks (tπ π)) <$> tπs. set Ks' := (λ tπ, bt_marks (tπ π)) <$> tπs'.
    have HM : prfn_bmask (lty_rfn (SliceLty lt) ys ζm q) (length ys * sz) π = concat Ms.
    { cbn [lty_rfn]. rewrite prfn_bmask_slice -{1}(length_imap f ys) smask_concat //. }
    have HM' : prfn_bmask (lty_rfn (SliceLty lt') ys' ζm q) (length ys * sz) π = concat Ms'.
    { cbn [lty_rfn]. rewrite prfn_bmask_slice -{1}Hlx -{1}(length_imap f' ys').
      rewrite smask_concat //. }
    have Hfb : concat Fs' = fb by done.
    have Hcat : concat Bs = bover (concat Ms) F.
    { have Hc0 : bt_bytes (tπh π) = concat Bs by rewrite Ht bt_bytes_elems_tree.
      rewrite -Hc0 Hb -HM /prfn_breg HF. done. }
    have Hlen' : ∀ j, j < length ys → length (Fs' !!! j) = sz ∧ length (Fs !!! j) = sz.
    { intros j Hj. have [y Hy] : is_Some (ys !! j) by apply lookup_lt_is_Some_2.
      have E1 : Fs' !! j = Some (list_inserts (off j y) (Fb j) (list_slice (j * sz) sz F)).
      { by rewrite /Fs' list_lookup_imap Hy. }
      have E2 : Fs !! j = Some (list_slice (j * sz) sz F) by rewrite /Fs list_lookup_imap Hy.
      rewrite (list_lookup_total_correct _ _ _ E1) (list_lookup_total_correct _ _ _ E2).
      have Hsl : length (list_slice (j * sz) sz F) = sz.
      { apply length_list_slice_le. rewrite HF. nia. }
      split; [|done]. rewrite length_inserts. done. }
    have [Hb' Hk'] : concat Bs' = bover (concat Ms') (concat Fs') ∧ bmark_ok (concat Ks') (concat Fs').
    { have Hc := cwrel_concat Ms Ms' Ks Ks' Bs Bs' Fs Fs'. rewrite /cwrel in Hc.
      have HFs : concat Fs = F by apply concat_imap_chunks.
      rewrite HFs in Hc. apply Hc.
    - by rewrite /Ms /Fs length_fmap !length_imap.
    - by rewrite /Ms' /Fs length_fmap !length_imap.
    - by rewrite /Ks /Fs length_fmap length_imap.
    - by rewrite /Ks' /Fs length_fmap length_imap.
    - by rewrite /Bs /Fs length_fmap length_imap.
    - by rewrite /Bs' /Fs length_fmap length_imap.
    - by rewrite /Fs /Fs' !length_imap.
    - intros j Fj HFj. rewrite /Fs list_lookup_imap in HFj.
      destruct (ys !! j) as [y|] eqn:Hy; [|done]. injection HFj as <-.
      have Hj : j < length ys by eapply lookup_lt_Some.
      have [tπj Htj] : is_Some (tπs !! j) by apply lookup_lt_is_Some_2; lia.
      have [tπj' Htj'] : is_Some (tπs' !! j) by apply lookup_lt_is_Some_2; lia.
      have [y' Hy'] : is_Some (ys' !! j) by apply lookup_lt_is_Some_2; lia.
      destruct (Hts j y tπj tπj' Hy Htj Htj') as [HL Htr]. destruct (Htr π) as [Htb Htm].
      destruct (HMo j y Hy) as [HM0 HMoj].
      have Hsl : length (list_slice (j * sz) sz F) = sz.
      { apply length_list_slice_le. rewrite HF. nia. }
      have E3 : Ms !! j = Some (prfn_bmask (f j y) sz π) by rewrite /Ms list_lookup_fmap list_lookup_imap Hy.
      have E4 : Ms' !! j = Some (prfn_bmask (f' j y') sz π).
      { by rewrite /Ms' list_lookup_fmap list_lookup_imap Hy'. }
      have E5 : Bs !! j = Some (bt_bytes (tπj π)) by rewrite /Bs list_lookup_fmap Htj.
      have E6 : Bs' !! j = Some (bt_bytes (tπj' π)) by rewrite /Bs' list_lookup_fmap Htj'.
      have E7 : Ks !! j = Some (bt_marks (tπj π)) by rewrite /Ks list_lookup_fmap Htj.
      have E8 : Ks' !! j = Some (bt_marks (tπj' π)) by rewrite /Ks' list_lookup_fmap Htj'.
      rewrite (list_lookup_total_correct _ _ _ E3) (list_lookup_total_correct _ _ _ E4)
        (list_lookup_total_correct _ _ _ E5) (list_lookup_total_correct _ _ _ E6)
        (list_lookup_total_correct _ _ _ E7) (list_lookup_total_correct _ _ _ E8).
      have E1 : Fs' !! j = Some (list_inserts (off j y) (Fb j) (list_slice (j * sz) sz F)).
      { by rewrite /Fs' list_lookup_imap Hy. }
      rewrite (list_lookup_total_correct _ _ _ E1).
      rewrite /f /f' HMoj (HMn j y y' Hy Hy') Htb Htm.
      split_and!.
      + by rewrite length_inserts HM0 Hsl.
      + by rewrite !length_inserts HM0 Hsl.
      + by rewrite length_bt_marks (Hlen j tπj Htj π) Hsl.
      + by rewrite !length_inserts length_bt_marks (Hlen j tπj Htj π) Hsl.
      + by rewrite (Hlen j tπj Htj π) Hsl.
      + refine (cwrel_col _ _ _ _ _ _ _ (length (Fb j)) eq_refl (eq_sym HL) _ _).
        * by rewrite HM0 Hsl.
        * by rewrite length_bt_marks (Hlen j tπj Htj π) Hsl.
    - exact Hcat.
    - have Hk0 : bt_marks (tπh π) = concat Ks by rewrite Ht bt_marks_elems_tree.
      by rewrite -Hk0. }
    split_and!.
    + rewrite bt_bytes_elems_tree -/Bs' Hb' /prfn_breg -Hfb.
      have -> : length (concat Fs') = length ys * sz.
      { rewrite (length_concat_const sz); [by rewrite /Fs' length_imap|].
        apply Forall_lookup=> j B HB. have Hj : j < length ys by rewrite /Fs' in HB; apply lookup_lt_Some in HB; rewrite length_imap in HB.
        destruct (Hlen' j Hj) as [H1 _]. by rewrite -(list_lookup_total_correct _ _ _ HB). }
      by rewrite HM'.
    + rewrite Hn -Hfb (length_concat_const sz); [by rewrite /Fs' length_imap|].
      apply Forall_lookup=> j B HB. have Hj : j < length ys by rewrite /Fs' in HB; apply lookup_lt_Some in HB; rewrite length_imap in HB.
      destruct (Hlen' j Hj) as [H1 _]. by rewrite -(list_lookup_total_correct _ _ _ HB).
    + by rewrite bt_marks_elems_tree -/Ks' -Hfb.
    + intros j y tπj Hy Htj.
      have HBs : Forall (λ l, length l = sz) Bs.
      { apply Forall_lookup=> j' B. rewrite /Bs list_lookup_fmap.
        destruct (tπs !! j') as [t|] eqn:Ht'; [|done]. intros [= <-]. by apply (Hlen j' t). }
      have HMs : Forall (λ l, length l = sz) Ms.
      { apply Forall_lookup=> j' M. rewrite /Ms list_lookup_fmap.
        destruct (imap f ys !! j'); [|done]. intros [= <-]. apply length_prfn_bmask. }
      rewrite (chunk_bover sz Bs Ms F j (bt_bytes (tπj π)) (prfn_bmask (f j y) sz π) HBs HMs Hcat);
        [|by rewrite /Bs list_lookup_fmap Htj|by rewrite /Ms list_lookup_fmap list_lookup_imap Hy].
      done.
  Qed.

  (** The new bytes of the slice place with the column [Ke] unblocked: the bytes [F] recorded
      for the old one, with the bytes [Fb j] given back by the inheritances written at the
      column of every element, overlaid with the new mask; the new elements [ys'] have the masks
      of the old ones with an unblocked leaf. *)
  Lemma col_unblock_bytes_gen {𝔄 𝔇} `{!Sized 𝔄} `{!Sized 𝔇} (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) κ ζm q
      (ys ys': list (~~𝔄)) (Fb: nat → list fbyte) tπs tπs' tπh (F: list fbyte) π :
    length tπs = length ys → length tπs' = length ys → length ys' = length ys →
    (∀ π, tπh π = elems_tree tπs π) →
    (∀ j tπj, tπs !! j = Some tπj → ∀ π, length (bt_bytes (tπj π)) = syn_bsize 𝔄) →
    (∀ j y tπj tπj', ys !! j = Some y → tπs !! j = Some tπj → tπs' !! j = Some tπj' →
      length (Fb j) = syn_bsize 𝔇 ∧ ∀ π,
      bt_bytes (tπj' π) = list_inserts (pctx_hole_offset Ke y) (Fb j) (bt_bytes (tπj π)) ∧
      bt_marks (tπj' π) = list_inserts (pctx_hole_offset Ke y) (replicate (syn_bsize 𝔇) None)
        (bt_marks (tπj π))) →
    (∀ j y, ys !! j = Some y →
      prfn_bmask (pctx_rfn Ke y ζm (fcode j ++ q) (inl (brfn Ke y ζm q j))) (syn_bsize 𝔄) π =
        list_inserts (pctx_hole_offset Ke y) (place_rfn_bmask (brfn Ke y ζm q j) (syn_bsize 𝔇) π)
          (prfn_bmask (pctx_rfn Ke y ζm (fcode j ++ q) (inl (PlaceIn (pctx_get Ke y)))) (syn_bsize 𝔄) π)) →
    (∀ j y y', ys !! j = Some y → ys' !! j = Some y' →
      prfn_bmask (pctx_rfn Ke y' ζm (fcode j ++ q) (inl (PlaceIn (pctx_get Ke y')))) (syn_bsize 𝔄) π =
        list_inserts (pctx_hole_offset Ke y) (replicate (syn_bsize 𝔇) None)
          (prfn_bmask (pctx_rfn Ke y ζm (fcode j ++ q) (inl (PlaceIn (pctx_get Ke y)))) (syn_bsize 𝔄) π)) →
    bt_bytes (tπh π) = prfn_breg (lty_rfn (SliceLty (pctx_plug Ke (UniqBlocked ty κ))) ys ζm q) F π →
    bmark_ok (bt_marks (tπh π)) F →
    let fb := concat (imap (λ j y, list_inserts (pctx_hole_offset Ke y) (Fb j)
      (list_slice (j * syn_bsize 𝔄) (syn_bsize 𝔄) F)) ys) in
    bt_bytes (elems_tree tπs' π) =
      prfn_breg (lty_rfn (SliceLty (pctx_plug Ke (OfTy ty))) ys' ζm q) fb π ∧
    length fb = length (bt_bytes (tπh π)) ∧ bmark_ok (bt_marks (elems_tree tπs' π)) fb ∧
    ∀ j y tπj, ys !! j = Some y → tπs !! j = Some tπj →
      bt_bytes (tπj π) = bover (prfn_bmask (pctx_rfn Ke y ζm (fcode j ++ q)
        (inl (blk_rfn (pctx_get Ke y) ζm (pctx_path Ke (fcode j ++ q))))) (syn_bsize 𝔄) π)
        (list_slice (j * syn_bsize 𝔄) (syn_bsize 𝔄) F).
  Proof.
    intros Hlt Hlt' Hlx Ht Hlen Hts HMo HMn Hb Hk.
    have E : ∀ X j y, lty_rfn (pctx_plug Ke X) y ζm (fcode j ++ q) =
      pctx_rfn Ke y ζm (fcode j ++ q) (lty_rfn X (pctx_get Ke y) ζm (pctx_path Ke (fcode j ++ q))).
    { intros X j y. apply lty_rfn_plug. }
    have HFb : ∀ j y, ys !! j = Some y → length (Fb j) = syn_bsize 𝔇.
    { intros j y Hy. have Hj : j < length ys by eapply lookup_lt_Some.
      destruct (lookup_lt_is_Some_2 tπs j) as [tπj Htj]; [by rewrite Hlt|].
      destruct (lookup_lt_is_Some_2 tπs' j) as [tπj' Htj']; [by rewrite Hlt'|].
      exact (proj1 (Hts j y tπj tπj' Hy Htj Htj')). }
    have Hts' : ∀ j y tπj tπj', ys !! j = Some y → tπs !! j = Some tπj → tπs' !! j = Some tπj' →
      length (Fb j) = length (place_rfn_bmask (brfn Ke y ζm q j) (syn_bsize 𝔇) π) ∧ ∀ π,
      bt_bytes (tπj' π) = list_inserts (pctx_hole_offset Ke y) (Fb j) (bt_bytes (tπj π)) ∧
      bt_marks (tπj' π) = list_inserts (pctx_hole_offset Ke y) (replicate (length (Fb j)) None)
        (bt_marks (tπj π)).
    { intros j y tπj tπj' Hy Htj Htj'. destruct (Hts j y tπj tπj' Hy Htj Htj') as [HL Htr].
      rewrite HL length_place_rfn_bmask. split; [done|exact Htr]. }
    have HMo' : ∀ j y, ys !! j = Some y →
      length (prfn_bmask (pctx_rfn Ke y ζm (fcode j ++ q) (inl (PlaceIn (pctx_get Ke y)))) (syn_bsize 𝔄) π) =
        syn_bsize 𝔄 ∧
      prfn_bmask (lty_rfn (pctx_plug Ke (UniqBlocked ty κ)) y ζm (fcode j ++ q)) (syn_bsize 𝔄) π =
        list_inserts (pctx_hole_offset Ke y) (place_rfn_bmask (brfn Ke y ζm q j) (syn_bsize 𝔇) π)
          (prfn_bmask (pctx_rfn Ke y ζm (fcode j ++ q) (inl (PlaceIn (pctx_get Ke y)))) (syn_bsize 𝔄) π).
    { intros j y Hy. rewrite E. split; [apply length_prfn_bmask|exact (HMo j y Hy)]. }
    have HMn' : ∀ j y y', ys !! j = Some y → ys' !! j = Some y' →
      prfn_bmask (lty_rfn (pctx_plug Ke (OfTy ty)) y' ζm (fcode j ++ q)) (syn_bsize 𝔄) π =
        list_inserts (pctx_hole_offset Ke y) (replicate (length (Fb j)) None)
          (prfn_bmask (pctx_rfn Ke y ζm (fcode j ++ q) (inl (PlaceIn (pctx_get Ke y)))) (syn_bsize 𝔄) π).
    { intros j y y' Hy Hy'. rewrite E (HFb j y Hy). exact (HMn j y y' Hy Hy'). }
    destruct (col_unblock_bytes_at (pctx_plug Ke (UniqBlocked ty κ)) (pctx_plug Ke (OfTy ty)) ζm q
      ys ys' (λ _ y, pctx_hole_offset Ke y) Fb (λ j y, place_rfn_bmask (brfn Ke y ζm q j) (syn_bsize 𝔇) π)
      (λ j y, prfn_bmask (pctx_rfn Ke y ζm (fcode j ++ q) (inl (PlaceIn (pctx_get Ke y)))) (syn_bsize 𝔄) π)
      tπs tπs' tπh F π Hlt Hlt' Hlx Ht Hlen Hts' HMo' HMn' Hb Hk) as (H1 & H2 & H3 & H4).
    split_and!; [exact H1|exact H2|exact H3|]. intros j y tπj Hy Htj. rewrite (H4 j y tπj Hy Htj) E. done.
  Qed.

  (** The column unblock at the fields of structs: [col_unblock_bytes_gen] with the new elements
      [zip_with (pctx_set Ke) ys xs] and the bytes [(cs !!! j).2]. *)
  Lemma col_unblock_bytes {𝔄 𝔇} `{!Sized 𝔄} `{!Sized 𝔇} (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) κ ζm q
      (ys: list (~~𝔄)) (xs: list (~~𝔇)) (cs: list (proph (list fbyte) * list fbyte)) tπs tπs' tπh
      (F: list fbyte) l π :
    pctx_fields Ke → ptr_valid_range l (length ys * syn_bsize 𝔄) →
    length tπs = length ys → length tπs' = length ys → length xs = length ys →
    (∀ π, tπh π = elems_tree tπs π) →
    (∀ j tπj, tπs !! j = Some tπj → ∀ π, length (bt_bytes (tπj π)) = syn_bsize 𝔄) →
    (∀ j y tπj tπj', ys !! j = Some y → tπs !! j = Some tπj → tπs' !! j = Some tπj' →
      length (cs !!! j).2 = syn_bsize 𝔇 ∧ ∀ π,
      bt_bytes (tπj' π) = list_inserts (pctx_hole_offset Ke y) (cs !!! j).2 (bt_bytes (tπj π)) ∧
      bt_marks (tπj' π) = list_inserts (pctx_hole_offset Ke y) (replicate (syn_bsize 𝔇) None)
        (bt_marks (tπj π))) →
    bt_bytes (tπh π) = prfn_breg (lty_rfn (SliceLty (pctx_plug Ke (UniqBlocked ty κ))) ys ζm q) F π →
    bmark_ok (bt_marks (tπh π)) F →
    let fb := concat (imap (λ j y, list_inserts (pctx_hole_offset Ke y) (cs !!! j).2
      (list_slice (j * syn_bsize 𝔄) (syn_bsize 𝔄) F)) ys) in
    bt_bytes (elems_tree tπs' π) =
      prfn_breg (lty_rfn (SliceLty (pctx_plug Ke (OfTy ty))) (zip_with (pctx_set Ke) ys xs) ζm q) fb π ∧
    length fb = length (bt_bytes (tπh π)) ∧ bmark_ok (bt_marks (elems_tree tπs' π)) fb ∧
    ∀ j y tπj, ys !! j = Some y → tπs !! j = Some tπj →
      bt_bytes (tπj π) = bover (prfn_bmask (pctx_rfn Ke y ζm (fcode j ++ q)
        (inl (blk_rfn (pctx_get Ke y) ζm (pctx_path Ke (fcode j ++ q))))) (syn_bsize 𝔄) π)
        (list_slice (j * syn_bsize 𝔄) (syn_bsize 𝔄) F).
  Proof.
    intros HK Hl Hlt Hlt' Hlx Ht Hlen Hts Hb Hk fb. have ? := pctx_fields_noshr Ke HK.
    have Hlz : length (zip_with (pctx_set Ke) ys xs) = length ys by rewrite length_zip_with Hlx Nat.min_id.
    have Hlj : ∀ j, j < length ys → ptr_valid_range (l +ₗ (j * syn_bsize 𝔄)%nat) (syn_bsize 𝔄).
    { intros j Hj. apply (ptr_valid_range_shift _ _ _ _ Hl). nia. }
    refine (col_unblock_bytes_gen Ke ty κ ζm q ys (zip_with (pctx_set Ke) ys xs) (λ j, (cs !!! j).2)
      tπs tπs' tπh F π Hlt Hlt' Hlz Ht Hlen Hts _ _ Hb Hk).
    - intros j y Hy. exact (proj1 (elem_bmask_leaf Ke y ζm (fcode j ++ q) _ _ π HK (Hlj j (lookup_lt_Some _ _ _ Hy)))).
    - intros j y y' Hy Hy'. rewrite lookup_zip_with Hy /= in Hy'.
      destruct (xs !! j) as [x|] eqn:Hx; [|done]. injection Hy' as <-.
      rewrite pctx_get_set; [|by apply pctx_fields_in]. rewrite pctx_rfn_set; [|by apply pctx_fields_in].
      exact (proj1 (elem_bmask_leaf Ke y ζm (fcode j ++ q) (PlaceIn x) _ π HK (Hlj j (lookup_lt_Some _ _ _ Hy)))).
  Qed.

  (** ** The rule *)

  (** The column unblock at the whole pointee of a box, the unsized tail of a struct there, or a
      part of a split slice place there ([pctx_box_tail], below any steps): after [κ], the column
      [Ke] of every element is given back, as in [unblock_tctx_vplace_slice_col], and the bytes
      recorded for the slice in the box get the final bytes of the column ([vplace_col_finb]). *)
  Lemma unblock_tctx_vplace_slice_col_own {𝔄 𝔅 𝔇 𝔄l 𝔄l'} `{!Sized 𝔄} `{!Sized 𝔇} p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) κ
      (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
    pctx_fields Ke → pctx_hnsl K → pctx_box_tail K = true →
    lctx_lft_alive E L (pctx_lft K ⊓ ty_lft ty) → unblock_tctx E L κ T T' f →
    unblock_tctx E L κ (p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (UniqBlocked ty κ))) +:: T)
      (p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (OfTy ty))) +:: T')
      (λ π '(x -:: xl), λ '(x' -:: xl'), x'.2 = x.2 ∧
        (∃ xs, length xs = length (pctx_get K x.1) ∧
          x'.1 = pctx_set K (pctx_bset K x.1 0 (vplace_col_finb K Ke x π))
            (zip_with (pctx_set Ke) (pctx_get K x.1) xs) ∧
          ∀ j y z, pctx_get K x.1 !! j = Some y → xs !! j = Some z →
            vπ z π = place_rfn_den (blk_rfn (pctx_get Ke y) x.2 (pctx_path Ke (fcode j ++ pctx_vpath K))) π) ∧
        f π xl xl').
  Proof.
    iIntros (HKe Hh Hbw Alv Un G tid [x xl] ?) "#LFT #LCNT #TIME #PROPH #UNIQ #E #L G #†κ /=[(%v & %Hp & Own) T]".
    destruct x as [x₀ ζm].
    have Hu := pctx_box_tail_uend K Hbw.
    set lt := SliceLty (pctx_plug Ke (UniqBlocked ty κ)). set lt' := SliceLty (pctx_plug Ke (OfTy ty)).
    have ? := pctx_fields_noshr Ke HKe.
    iEval (rewrite vplace_own_open) in "Own". iDestruct "Own" as (Hwf D) "(#⧖0 & ⧗ & Own)".
    have Hfold : lty_fold lt' = lty_fold lt.
    { subst lt lt'. cbn [lty_fold]. f_equal. by apply lty_fold_plug_eq'. }
    have Hwf' : lty_wf (pctx_plug K lt').
    { eapply lty_wf_plug_change; [exact Hwf| |exact Hfold].
      apply (lty_wfg_slice_col_unblock _ Ke ty κ); [done|]. exact (lty_wf_plug K lt Hwf). }
    have Hnr : lty_vnrc (pctx_plug K lt) = lty_vnrc (pctx_plug K lt') + S (pctx_vne K).
    { rewrite !lty_vnrc_plug. cbn [lty_num_receipts].
      have := lty_ncol_plug_fields_eq Ke (UniqBlocked ty κ) (OfTy ty) (pctx_vne K) (pctx_vnmm K) HKe.
      simpl. lia. }
    rewrite Hnr. iDestruct (cumulative_time_receipt_sep with "⧗") as "[⧗r ⧗]".
    have Hhn: pctx_hmode K 0 + pctx_vne K ≤ pctx_dlev K by apply pctx_vhmode_ne_le.
    have Hhn': pctx_dlev K ≤ pctx_hmode K 0 + pctx_vne K + 1 by apply pctx_vhmode_ne_ge.
    have Hdl: 1 ≤ pctx_dlev K by apply pctx_vroot_dlev.
    set mh := pctx_hmode K 0. set ne := pctx_vne K.
    leaf_open "L" with "G" as "[L1 back]"; [set_solver|].
    iDestruct (Alv with "LCNT L1 E") as "#Lα". iMod ("back" with "L1") as "G".
    iMod (fractional.frac_split_guard_in_half with "G L") as (γ1) "[GT [GP [#GhT #BackT]]]";
      [solve_ndisj|].
    iMod (Un with "LFT LCNT TIME PROPH UNIQ E GhT GT †κ T") as (dT xl') "[#⧖T ToT']".
    iMod (fractional.frac_split_guard_in_half NllftG (fractional.half γ1) (fractional.half γ1)
      with "GP []") as (γ2) "[H1 [H2 [#Gh2 #Back2]]]"; [solve_ndisj|iApply guards_refl|].
    iAssert (fractional.half γ2 &&{↑NllftG}&&> @[pctx_lft K])%I as "#Hu".
    { iApply (guards_transitive with "Gh2"). iApply (guards_transitive with "GhT").
      iApply (guards_transitive with "Lα"). iApply llftl_intersect_incl_l. }
    iAssert (fractional.half γ2 &&{↑NllftG}&&> @[ty_lft ty])%I as "#Hty".
    { iApply (guards_transitive with "Gh2"). iApply (guards_transitive with "GhT").
      iApply (guards_transitive with "Lα"). iApply llftl_intersect_incl_r. }
    (* The credits for the access: none below no unique borrow, otherwise from one receipt. *)
    iAssert (|={⊤}=> £(pctx_vacc_cred K D) ∗ ⧗1 ∗ ⧗(ne - 1))%I with "[⧗]" as ">(£a & ⧗b & ⧗e)".
    { destruct ne as [|ne'] eqn:Hne.
      - rewrite /pctx_vacc_cred (pctx_vne_ulfts K Hne). iMod lc_zero as "$". iFrame "⧗".
        iMod cumulative_time_receipt_0 as "$". done.
      - iDestruct (cumulative_time_receipt_sep 1 (S ne') with "⧗") as "[⧗a ⧗]".
        iDestruct (cumulative_time_receipt_sep 1 ne' with "⧗") as "[$ ⧗e]".
        iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗a ⧖0") as "[_ £]";
          [solve_ndisj|].
        iModIntro. iSplitL "£".
        + iApply (lc_weaken with "£"). have := pctx_vacc_cred_le K D.
          rewrite /advance_credits. nia.
        + iApply (cumulative_time_receipt_mono with "⧗e"). lia. }
    have Hpm : prfn_pmeta (lty_rfn lt (pctx_get K x₀) ζm (pctx_vpath K)) = syn_pmeta (pctx_get K x₀).
    { by apply lty_rfn_pmeta, (lty_pmok_of_wf K lt Hwf). }
    iMod (vroot_xbacc_gen K lt with "LFT PROPH UNIQ Hu H1 £a Own")
      as (G' dh gh tπh bkh bss) "(% & G' & #G'G & -> & %Hdh & %Hagr & #(_ & %Hbk & _) & Hb & P & #UI & Cl)";
      [done|done|solve_ndisj|exact Hpm|solve_lshape|..].
    { intros _ Hx. by rewrite (pctx_box_tail_xseen K Hbw) in Hx. }
    have -> : bkh = [] by apply Hbk.
    destruct Hdh as (Hdh & Hgh & Hin).
    iEval (rewrite (pctx_kind_owned K) //) in "Hb".
    iEval (rewrite /pctx_vbcloser /pctx_vbcloser_gen (pctx_kind_owned K) //) in "Cl".
    iDestruct (pctx_vbptrs_hvalid with "P") as %Hvl.
    set ys := pctx_get K x₀. set q := pctx_vpath K.
    have Hvl' : ptr_valid_range (pctx_vloc K (lty_size lt) x₀) (length ys * syn_bsize 𝔄) by exact Hvl.
    have Hmd : mh ≤ pctx_dlev K by have := pctx_hmode_le K 0; lia.
    iEval (cbn [hole_bown]) in "Hb".
    iDestruct (slice_col_unblock_own Ke mh ty κ ζm ys q tπh dh gh D tid _ HKe Hvl' with "†κ ⧖0 Hb") as "U".
    iMod (fupd_mask_mono with "U") as (cs tπs [Hcl Hlt] Ht Hcs) "U"; [solve_ndisj|].
    iMod (guarded_upd_run with "Hty H2 U")
      as "(H2 & %xs & %d' & %g' & %tπs' & %R' & (%Hl & %Hlt' & %Hd' & %Hg' & %HR & %Hdd & %Hgg) & #⧖1 & Eqz & %Hts & Hb)";
      [rewrite /lazyE; solve_ndisj|].
    (* One receipt for the credits of the laters and of the share, the others for the depth. *)
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗b ⧖1") as "[#⧖1' £]"; [solve_ndisj|].
    iDestruct (lc_weaken (mh + 1 + (d' + d' * (g' + 2) + (0 + (d' + 1) * (g' + 1)) + 1 + 1)) with "£")
      as "[[£m £e] £s]"; [rewrite /advance_credits; nia|].
    iMod (lc_fupd_elim_later with "£e Eqz") as "Eqz".
    set ys' := zip_with (pctx_set Ke) ys xs.
    iDestruct (slice_ofty_gho_split Ke mh ty ζm ys' with "Hb") as "[Gs Hb]"; [done|].
    iEval (rewrite -big_sepL_laterN) in "Gs". iMod (lc_fupd_elim_laterN with "£m Gs") as "Gs".
    set Fj := λ (j: nat) (y: ~~𝔄) (π: proph_asn),
      (place_rfn_den (blk_rfn (pctx_get Ke y) ζm (pctx_path Ke (fcode j ++ q))) π, (cs !!! j).1 π).
    set Vj := λ (j: nat) (z: ~~𝔇) (π: proph_asn), (vπ z π, (cs !!! j).2).
    iMod (share_guarded_list_c ty ⊤ ys' (pctx_get Ke) d' g' tid (fractional.half γ2)
      (⟨π, ∀ j y z, ys !! j = Some y → xs !! j = Some z → Fj j y π = Vj j z π⟩)%I
      with "LFT Hty H2 £s Gs [Eqz]") as "(H2 & #Obs1 & Gs)"; [solve_ndisj| |].
    { iIntros (G0 n ζL) "#Gt £ Ws G0".
      iApply (proph_eqzs_use_guarded_i ⊤ (↑NllftG) n G0 ys xs Fj Vj with "Gt £ Eqz [Ws] G0");
        [apply prophN_sub_NllftG|solve_ndisj|].
      rewrite /ys' -(big_sepL_fmap (pctx_get Ke) (λ _ z, ∃ wπ, ⌜wπ ./ ζL⌝ ∗ ⟨π, vπ z π = wπ π⟩)%I).
      rewrite fmap_get_zip_set //. iApply (big_sepL_impl with "Ws").
      iIntros "!>" (j z _) "(%wπ & %Hd & Ow)". iExists (λ π, (wπ π, (cs !!! j).2)). iSplit.
      - iPureIntro. intros π π' Heq. simpl. by rewrite (Hd π π' Heq).
      - iApply (proph_obs_impl with "Ow")=> π Hπ. by rewrite /Vj Hπ. }
    iDestruct ("Hb" with "[Gs]") as "Hb".
    { iApply (big_sepL_impl with "Gs"). iIntros "!>" (j z _) "G". by iApply bi.laterN_intro. }
    iMod (cumulative_persistent_time_receipt with "TIME ⧗e ⧖1'") as "#⧖2"; [solve_ndisj|].
    set Dn := D `max` (ne - 1 + S R').
    iCombine "⧖0 ⧖2" as "⧖D".
    (* The bytes recorded for the slice in the box, and the new ones. *)
    destruct (pctx_box_tail_bget K (length ys * syn_bsize 𝔄) x₀ Hbw) as [F HF].
    have Hlen : ∀ j tπj, tπs !! j = Some tπj → ∀ π, length (bt_bytes (tπj π)) = syn_bsize 𝔄.
    { intros j tπj Htj π. have [y Hy] : is_Some (ys !! j) by apply lookup_lt_is_Some_2; rewrite -Hlt; eapply lookup_lt_Some.
      have [c Hc] : is_Some (cs !! j) by apply lookup_lt_is_Some_2; rewrite Hcl; eapply lookup_lt_Some.
      by destruct (Hcs j y tπj c Hy Htj Hc) as [_ Hc']; destruct (Hc' π) as (_ & _ & ?). }
    have Hnt : ∀ π, length (bt_bytes (tπh π)) = length ys * syn_bsize 𝔄.
    { intros π. rewrite Ht bt_bytes_elems_tree (length_concat_const (syn_bsize 𝔄)); [by rewrite length_fmap Hlt|].
      apply Forall_lookup=> j B. rewrite list_lookup_fmap. destruct (tπs !! j) as [tπj|] eqn:Htj; [|done].
      intros [= <-]. by apply (Hlen j tπj). }
    have Hbr : ∀ π, bt_bytes (tπh π) = prfn_breg (lty_rfn lt ys ζm q) F π ∧ bmark_ok (bt_marks (tπh π)) F.
    { intros π. destruct (proj2 Hagr _ F π (Hnt π) HF) as [H1 H2]. split; [done|].
      by rewrite (pctx_box_tail_bmk K _ Hbw) in H2. }
    set fb := concat (imap (λ j y, list_inserts (pctx_hole_offset Ke y) (cs !!! j).2
      (list_slice (j * syn_bsize 𝔄) (syn_bsize 𝔄) F)) ys).
    have Hnew : ∀ π, bt_bytes (elems_tree tπs' π) = prfn_breg (lty_rfn lt' ys' ζm q) fb π ∧
        length fb = length (bt_bytes (tπh π)) ∧ bmark_ok (bt_marks (elems_tree tπs' π)) fb ∧
        ∀ j y tπj, ys !! j = Some y → tπs !! j = Some tπj →
          bt_bytes (tπj π) = bover (prfn_bmask (pctx_rfn Ke y ζm (fcode j ++ q)
            (inl (blk_rfn (pctx_get Ke y) ζm (pctx_path Ke (fcode j ++ q))))) (syn_bsize 𝔄) π)
            (list_slice (j * syn_bsize 𝔄) (syn_bsize 𝔄) F).
    { intros π. exact (col_unblock_bytes Ke ty κ ζm q ys xs cs tπs tπs' tπh F _ π HKe Hvl' Hlt Hlt' Hl Ht
        Hlen Hts (proj1 (Hbr π)) (proj2 (Hbr π))). }
    iMod ("Cl" $! lt' (lty_rfn lt' ys' ζm q) d' g' Dn [] 1%Qp True%I (Some fb) (elems_tree tπs')
      with "[%] [%] [//] [%] [%] [%] [%] [%] [%] [%] [] [] [⧖D] G' P [] [Hb]") as "(Own & H1 & _)".
    { apply lty_hok_hole_of_wf; [apply _|]. by apply lty_wf_plug. }
    { exact Hfold. }
    { intros ζl. subst lt lt'. cbn [lty_rfn prfn_rsv]. rewrite !Forall_lookup. intros Hr0 j r' Hj.
      rewrite list_lookup_imap in Hj. apply fmap_Some in Hj as (y' & Hy' & ->).
      rewrite /ys' lookup_zip_with in Hy'. apply bind_Some in Hy' as (y & Hy & Hy').
      apply bind_Some in Hy' as (z & Hz & [= <-]).
      have Hr := Hr0 j (lty_rfn (pctx_plug Ke (UniqBlocked ty κ)) y ζm (fcode j ++ pctx_vpath K)).
      rewrite list_lookup_imap Hy in Hr. specialize (Hr eq_refl).
      rewrite !lty_rfn_plug in Hr |- *. cbn [lty_rfn] in Hr |- *.
      rewrite pctx_get_set; [|by apply pctx_fields_in]. rewrite pctx_rfn_set; [|by apply pctx_fields_in].
      revert Hr. apply pctx_rfn_rsv_mono.
      - by apply slice_unblock_place.pctx_fields_swf.
      - exact (rshape_ok_fit _ _ (lty_rfn_lshape (UniqBlocked ty κ) (pctx_get Ke y) ζm
          (pctx_path Ke (fcode j ++ q)))).
      - intros ζ Hζ. set_solver.
      - intros _. apply prfn_rsv_in. }
    { rewrite !lty_rfn_pmeta //. rewrite /ys' /= length_zip_with Hl Nat.min_id //. }
    { apply lty_rok_rfn. }
    { apply lty_rfn_lshape. }
    { rewrite /Dn. lia. }
    { split; [|left; by apply pctx_box_tail_uexcl]. split.
      - left. intros π. destruct (Hnew π) as (H1 & H2 & _). by split.
      - intros π. by destruct (Hnew π) as (_ & _ & H3 & _). }
    { intros Hx. by rewrite (pctx_box_tail_xseen K Hbw) in Hx. }
    { iApply proph_obs_true=> π. rewrite !lty_rfn_sem_sshape //. rewrite /ys' length_zip_with Hl Nat.min_id //. }
    { iLeft. iPureIntro. subst lt lt'. cbn [lty_pat]. rewrite !pat_blk_lfts_struct !pat_okeys_struct /= !app_nil_r !lty_pat_plug.
      split; [apply pat_blk_lfts_plug_mono; set_solver|].
      rewrite (pat_okeys_plug Ke (lty_pat (OfTy ty))) // (pat_okeys_plug Ke (lty_pat (UniqBlocked ty κ))) //; set_solver. }
    { iApply (persistent_time_receipt_mono with "⧖D"). rewrite /Dn. lia. }
    { done. }
    { iIntros "_ !>". iSplit; [|done]. cbn [hole_bown]. iExact "Hb". }
    have Hin' := pctx_in_bset K x₀ 0 fb Hin.
    iMod (fupd_mask_mono with "(Back2 H1 H2)") as "GP"; [solve_ndisj|].
    iModIntro. iExists dT, ((pctx_set K (pctx_xset K x₀ (Some fb)) ys', ζm) -:: xl').
    iSplitR; [done|].
    iMod "ToT'". iModIntro. iNext. iMod "ToT'". iModIntro.
    iApply (step_fupdN_wand with "ToT'"). iIntros ">(GT & T' & #Obs')".
    iMod (fupd_mask_mono with "(BackT GT GP)") as "$"; [solve_ndisj|].
    iModIntro. iSplitR "Obs'".
    { iFrame "T'". iExists _. iSplit; [done|].
      iApply (vplace_own_close K _ _ _ Dn with "[] [⧗r]"); [done|..].
      { iApply (persistent_time_receipt_mono with "⧖D"). rewrite /Dn. lia. }
      { iApply (cumulative_time_receipt_mono with "⧗r"). lia. }
      rewrite pctx_get_set // pctx_vrfn_set //. }
    iCombine "Obs1 Obs'" as "Obs". iApply (proph_obs_impl with "Obs")=> π [Ho Hf] /=.
    split; [done|]. split; [|done]. exists xs. split; [done|]. split.
    - f_equal. rewrite /pctx_xset. f_equal. rewrite /vplace_col_finb /= -/ys HF /=. rewrite /fb.
      f_equal. apply imap_ext=> j y Hy.
      change (false :: replicate j true ++ pctx_vpath K) with (fcode j ++ q).
      have Hj : j < length ys by eapply lookup_lt_Some.
      have [z Hz] : is_Some (xs !! j) by apply lookup_lt_is_Some_2; rewrite Hl; exact Hj.
      have [tπj Htj] : is_Some (tπs !! j) by apply lookup_lt_is_Some_2; rewrite Hlt; exact Hj.
      have [c Hc] : is_Some (cs !! j) by apply lookup_lt_is_Some_2; rewrite Hcl; exact Hj.
      rewrite (list_lookup_total_correct _ _ _ Hc).
      destruct (Hcs j y tπj c Hy Htj Hc) as [Hpin Hc'].
      have Hoj := Ho j y z Hy Hz. rewrite /Fj /Vj (list_lookup_total_correct _ _ _ Hc) in Hoj.
      injection Hoj as Hoj1 Hoj2.
      destruct (Hc' π) as (Hself & Hlc & Hlt0).
      destruct (blk_rfn (pctx_get Ke y) ζm (pctx_path Ke (fcode j ++ q))) as [y0|x0 f0 fb0] eqn:Hr.
      + (* Nothing was lent from the leaf: its bytes do not change. *)
        rewrite -Hoj2.
        have Hlj : ptr_valid_range (pctx_vloc K (lty_size lt) x₀ +ₗ (j * syn_bsize 𝔄)%nat) (syn_bsize 𝔄).
        { apply (ptr_valid_range_shift _ _ _ _ Hvl'). nia. }
        destruct (elem_bmask_leaf Ke y ζm (fcode j ++ q) (PlaceIn y0) _ π HKe Hlj) as [Hm _].
        destruct (Hnew π) as (_ & _ & _ & Hsl). specialize (Hsl j y tπj Hy Htj). rewrite Hr Hm /= in Hsl.
        rewrite Hsl in Hself.
        have Hlf : j * syn_bsize 𝔄 + syn_bsize 𝔄 ≤ length F.
        { destruct (Hbr π) as [Hb1 _]. rewrite -(prfn_breg_length (lty_rfn lt ys ζm q) F π) -Hb1 Hnt. nia. }
        have Hid : list_inserts (pctx_hole_offset Ke y) (c.1 π) (list_slice (j * syn_bsize 𝔄) (syn_bsize 𝔄) F) =
          list_slice (j * syn_bsize 𝔄) (syn_bsize 𝔄) F.
        { apply (inserts_self_none _ _ (prfn_bmask (pctx_rfn Ke y ζm (fcode j ++ q) (inl (PlaceIn (pctx_get Ke y))))
            (syn_bsize 𝔄) π)).
          { by rewrite length_prfn_bmask length_list_slice_le. }
          rewrite Hlc. exact Hself. }
        by rewrite Hid.
      + try rewrite Hr in Hpin. by rewrite -Hoj2 (Hpin π).
    - intros j y z Hy Hz. have Hoj := Ho j y z Hy Hz. rewrite /Fj /Vj in Hoj. by injection Hoj as ? _.
  Qed.

  (** ** Frames of tail fields

  The frame of the tail fields of structs ([pctx_fat]) keeps the mode, the depth, the receipts
  and the backend, and constrains only the length of the tree of the hole. *)

  Lemma pctx_fat_mode {𝔅 𝔄} (K: pctx 𝔅 𝔄) m : pctx_fat K true = true → pctx_mode K m = m.
  Proof.
    induction K; simpl; intros H; try discriminate; try done; try by apply IHK.
    apply andb_prop in H as [_ H]. by apply IHK.
  Qed.

  Lemma pctx_fat_xseen {𝔅 𝔄} (K: pctx 𝔅 𝔄) : pctx_fat K true = true → pctx_xseen K = false.
  Proof.
    induction K; simpl; intros H; try discriminate; try done; try by apply IHK.
    apply andb_prop in H as [_ H]. by apply IHK.
  Qed.

  Lemma pctx_fat_depth {𝔅 𝔄} (K: pctx 𝔅 𝔄) d : pctx_fat K true = true → pctx_depth K d = d.
  Proof.
    induction K; simpl; intros H; try discriminate; try done; try by apply IHK.
    apply andb_prop in H as [_ H]. by apply IHK.
  Qed.

  Lemma pctx_fat_ne {𝔅 𝔄} (K: pctx 𝔅 𝔄) e mm :
    pctx_fat K true = true → pctx_ne K e mm = e ∧ pctx_nmm K e mm = mm.
  Proof.
    induction K; simpl; intros H; try discriminate; try done; try by apply IHK.
    apply andb_prop in H as [_ H]. by apply IHK.
  Qed.

  Lemma pctx_fat_obgown_bk {iv: bool} {o v: bool} {𝔅 𝔄} (K: pctx 𝔅 𝔄) bk n pm m x ζm q r tπh Xh bkh
      tπ d g tid l :
    pctx_fat K true = true →
    pctx_obgownb bk o v iv K n pm m x ζm q r tπh Xh bkh tπ d g tid l ⊢ ⌜bkh = bk⌝.
  Proof.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l EL tyl i w K IH|𝔅 𝔄' κ K IH|
      𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄s K IH r0 px|𝔅 𝔄s l0 K IH px|𝔅 𝔄s w K IH|𝔅 𝔄s na Hn ty K IH|
      𝔅 𝔄l UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s lt0 px w K IH]
      in bk, iv, v, m, x, q, r, tπh, d, l, tπ |- *; cbn [pctx_fat]; intros Hf; try discriminate.
    - by iIntros ([_ ->]).
    - apply andb_prop in Hf as [_ Hf]. cbn [pctx_obgownb].
      iIntros "(%tπsb & %tπk & %tπsa & %bs & _ & _ & _ & Kf & _)". by iApply (IH with "Kf").
    - cbn [pctx_obgownb]. iIntros "[_ Kf]". by iApply (IH with "Kf").
  Qed.

  (** A frame of tail fields holds at any new hole with a tree of the same length. *)
  Lemma pctx_obgown_change_fat {iv: bool} {o v: bool} {𝔅 𝔄} (K: pctx 𝔅 𝔄) bk n pm m x ζm q
      (r r': prfn 𝔅) tπh tπh' Xh bkh tπ d g tid l :
    pctx_fat K true = true → (∀ π, length (bt_bytes (tπh' π)) = length (bt_bytes (tπh π))) →
    pctx_obgownb bk o v iv K n pm m x ζm q r tπh Xh bkh tπ d g tid l ⊢
    ∃ tπ', pctx_obgownb bk o v iv K n pm m x ζm q r' tπh' Xh bkh tπ' d g tid l ∗
      ⌜∀ π, length (bt_bytes (tπ' π)) = length (bt_bytes (tπ π))⌝.
  Proof.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l EL tyl i w K IH|𝔅 𝔄' κ K IH|
      𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄s K IH r0 px|𝔅 𝔄s l0 K IH px|𝔅 𝔄s w K IH|𝔅 𝔄s na Hn ty K IH|
      𝔅 𝔄l UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s lt0 px w K IH]
      in bk, iv, v, m, x, q, r, r', tπh, tπh', d, l, tπ |- *; cbn [pctx_fat]; intros Hf Hl; try discriminate.
    - iIntros ([-> ->]). iExists tπh'. by iSplit.
    - apply andb_prop in Hf as [_ Hf]. cbn [pctx_obgownb].
      iIntros "(%tπsb & %tπk & %tπsa & %bs & %Htπ & %Hk & Fb & Kf & Fa & P)".
      iDestruct (IH with "Kf") as (tπk') "[Kf %Hk']"; [done|done|].
      iExists (struct_tree (struct_goffsets L u (𝔄lb ++ 𝔄f :: 𝔄la) (pctx_rpmeta (GPField L u lb K la) x pm))
        (tπsb ++ tπk' :: tπsa) bs).
      iSplitL.
      { iExists tπsb, tπk', tπsa, bs. iFrame. iPureIntro. split; [done|]. intros π.
        destruct (Hk π) as [Hk1 Hd]. rewrite Hk'. split; [done|].
        intros j o' t Hj Hoj Ht. rewrite Hk'. by apply (Hd j o' t). }
      iPureIntro. intros π. by rewrite Htπ /struct_tree /bt_fill /= !length_fill_fields.
    - cbn [pctx_obgownb]. iIntros "[O Kf]".
      iDestruct (IH with "Kf") as (tπ') "[Kf %Ht']"; [done|done|]. iExists tπ'. by iFrame.
  Qed.

  Lemma pctx_fat_noref {𝔅 𝔄} (K: pctx 𝔅 𝔄) : pctx_fat K true = true → PctxNoRef K.
  Proof.
    rewrite /PctxNoRef. induction K; simpl; try done; intros H;
      try (apply andb_prop in H as [_ H]); by apply IHK.
  Qed.

  Lemma pctx_fat_noshr {𝔅 𝔄} (K: pctx 𝔅 𝔄) : pctx_fat K true = true → PctxNoShr K.
  Proof.
    rewrite /PctxNoShr. induction K; simpl; try done; intros H;
      try (apply andb_prop in H as [_ H]); by apply IHK.
  Qed.

  Lemma pctx_fat_in {𝔅 𝔄} (K: pctx 𝔅 𝔄) x : pctx_fat K true = true → pctx_in K x.
  Proof.
    induction K in x |- *; simpl; try done; intros H;
      try (apply andb_prop in H as [_ H]); by apply IHK.
  Qed.

  Lemma pctx_rpmeta_set_fat {𝔅 𝔄} (K: pctx 𝔅 𝔄) x y pm :
    pctx_fat K true = true → pctx_rpmeta K (pctx_set K x y) pm = pctx_rpmeta K x pm.
  Proof.
    induction K in x, y |- *; simpl; try done; intros H; [|by apply IHK].
    apply andb_prop in H as [_ H]. destruct u; [|done]. by rewrite papp_sepr /= IHK.
  Qed.

  (** The metadata of the denotation of a refinement at a tail path is that of its hole. *)
  Lemma pctx_rfn_sem_pmeta_fat {𝔅 𝔄} (K: pctx 𝔅 𝔄) x ζm q (r r': prfn 𝔅) π :
    pctx_fat K true = true → sem_pmeta (prfn_den r' π) = sem_pmeta (prfn_den r π) →
    sem_pmeta (prfn_den (pctx_rfn K x ζm q r') π) = sem_pmeta (prfn_den (pctx_rfn K x ζm q r) π).
  Proof.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l EL tyl i w K IH|𝔅 𝔄' κ K IH|
      𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄s K IH r0 px|𝔅 𝔄s l0 K IH px|𝔅 𝔄s w K IH|𝔅 𝔄s na Hn ty K IH|
      𝔅 𝔄l UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s lt0 px w K IH]
      in x, q, r, r' |- *; cbn [pctx_fat]; intros Hf Heq; try discriminate; [done| |by apply IH].
    destruct u; [|done]. destruct la; [|done]. cbn [andb hnilb] in Hf.
    cbn [pctx_rfn fields_rfn].
    change (prfn_den (𝔄:=gstructₛ L true (𝔄lb ++ [𝔄f])) (inr ?rs) π) with (pmap (λ _ r0, prfn_den r0 π) rs).
    rewrite !sem_pmeta_tstruct !plast_pmap.
    rewrite -!/(psnoc (fields_rfn ζm q lb 0 (psepl x)) _) !plast_psnoc. by apply IH.
  Qed.

  Lemma lty_is_cpd_plug_fat {𝔅 𝔄} (K: pctx 𝔅 𝔄) lt :
    pctx_fat K true = true → lty_is_cpd lt → lty_is_cpd (pctx_plug K lt).
  Proof. destruct K; simpl; done. Qed.
  (** ** The column unblock at the unsized tail of the referent of a unique borrow *)

  (** The column unblock of [unblock_tctx_vplace_slice_col] for a uniform slice place reached
      from the whole referent of a unique borrow by the tail fields of structs ([pctx_fat Kt
      true]), e.g. the tail [t] of [struct S { a: u64, t: [T] }] behind [&mut S]. The referent is
      accessed in [Uniq] mode, the tail fields are opened, the slice node is unblocked as in
      [unblock_tctx_vplace_slice_col], and the fields are closed again: they constrain only the
      length of the tree of the tail ([pctx_obgown_change_fat]). *)
  Lemma unblock_tctx_vplace_slice_col_tail {𝔄 𝔉 𝔅 𝔇 𝔄l 𝔄l'} `{!Sized 𝔄} `{!Sized 𝔇} p
      (K: pctx 𝔉 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Kt: pctx (sliceₛ 𝔄) 𝔉) (Ke: pctx 𝔇 𝔄)
      (ty: type 𝔇) κ (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
    pctx_fields Ke → pctx_fat Kt true = true → pctx_hnsl K → is_Some (pctx_uend K) →
    lctx_lft_alive E L (pctx_lft K ⊓ ty_lft ty) → unblock_tctx E L κ T T' f →
    unblock_tctx E L κ (p ◁ₗ pctx_plug K (pctx_plug Kt (SliceLty (pctx_plug Ke (UniqBlocked ty κ)))) +:: T)
      (p ◁ₗ pctx_plug K (pctx_plug Kt (SliceLty (pctx_plug Ke (OfTy ty)))) +:: T')
      (λ π '(x -:: xl), λ '(x' -:: xl'), x'.2 = x.2 ∧
        (∃ xs, length xs = length (pctx_get Kt (pctx_get K x.1)) ∧
          x'.1 = pctx_set K x.1 (pctx_set Kt (pctx_get K x.1)
            (zip_with (pctx_set Ke) (pctx_get Kt (pctx_get K x.1)) xs)) ∧
          ∀ j y z, pctx_get Kt (pctx_get K x.1) !! j = Some y → xs !! j = Some z →
            vπ z π = place_rfn_den (blk_rfn (pctx_get Ke y) x.2
              (pctx_path Ke (fcode j ++ pctx_path Kt (pctx_vpath K)))) π) ∧
        f π xl xl').
  Proof.
    iIntros (HKe Hft Hh [κu Hu] Alv Un G tid [x xl] ?) "#LFT #LCNT #TIME #PROPH #UNIQ #E #L G #†κ /=[(%v & %Hp & Own) T]".
    destruct x as [x₀ ζm].
    set Sl := SliceLty (pctx_plug Ke (UniqBlocked ty κ)). set Sl' := SliceLty (pctx_plug Ke (OfTy ty)).
    set lt := pctx_plug Kt Sl. set lt' := pctx_plug Kt Sl'.
    have ? := pctx_fields_noshr Ke HKe. have HtS := pctx_fat_noshr Kt Hft.
    have ? := pctx_fat_noref Kt Hft. have HtW := pctx_fat_swf Kt Hft.
    iEval (rewrite vplace_own_open) in "Own". iDestruct "Own" as (Hwf D) "(#⧖0 & ⧗ & Own)".
    have HfoldS : lty_fold Sl' = lty_fold Sl.
    { subst Sl Sl'. cbn [lty_fold]. f_equal. by apply lty_fold_plug_eq'. }
    have Hfold : lty_fold lt' = lty_fold lt by apply lty_fold_plug_eq'.
    have Hwf' : lty_wf (pctx_plug K lt').
    { eapply lty_wf_plug_change; [exact Hwf| |exact Hfold].
      have Hw := lty_wf_plug K lt Hwf.
      eapply (lty_wfg_plug_change Kt); [exact HfoldS|exact Hw|].
      apply (lty_wfg_slice_col_unblock _ Ke ty κ); [done|]. exact (lty_wfg_plug Kt _ Sl Hw). }
    have Hnr : lty_vnrc (pctx_plug K lt) = lty_vnrc (pctx_plug K lt') + S (pctx_vne K).
    { subst lt lt'. rewrite !lty_vnrc_plug !(lty_num_receipts_plug Kt).
      destruct (pctx_fat_ne Kt (pctx_vne K) (pctx_vnmm K) Hft) as [-> ->]. subst Sl Sl'. cbn [lty_num_receipts].
      have := lty_ncol_plug_fields_eq Ke (UniqBlocked ty κ) (OfTy ty) (pctx_vne K) (pctx_vnmm K) HKe.
      simpl. lia. }
    rewrite Hnr. iDestruct (cumulative_time_receipt_sep with "⧗") as "[⧗r ⧗]".
    iDestruct (cumulative_time_receipt_sep 1 (pctx_vne K) with "⧗") as "[⧗1 ⧗e]".
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗1 ⧖0") as "[_ £]"; [solve_ndisj|].
    iDestruct (lc_weaken (pctx_vacc_cred K D + 1 + 1) with "£") as "[£a £e]";
      [have := pctx_vacc_cred_le K D; rewrite /advance_credits; nia|].
    have Hdl: pctx_dlev K ≤ pctx_hmode K 0 + pctx_vne K + 1 by apply pctx_vhmode_ne_ge.
    have Hhm : pctx_hmode K 0 = 0 by apply (pctx_hmode_uend K κu).
    have Hdl1 : 1 ≤ pctx_dlev K by apply pctx_vroot_dlev.
    leaf_open "L" with "G" as "[L1 back]"; [set_solver|].
    iDestruct (Alv with "LCNT L1 E") as "#Lα". iMod ("back" with "L1") as "G".
    iMod (fractional.frac_split_guard_in_half with "G L") as (γ1) "[GT [GP [#GhT #BackT]]]";
      [solve_ndisj|].
    iMod (Un with "LFT LCNT TIME PROPH UNIQ E GhT GT †κ T") as (dT xl') "[#⧖T ToT']".
    iMod (fractional.frac_split_guard_in_half NllftG (fractional.half γ1) (fractional.half γ1)
      with "GP []") as (γ2) "[H1 [H2 [#Gh2 #Back2]]]"; [solve_ndisj|iApply guards_refl|].
    iAssert (fractional.half γ2 &&{↑NllftG}&&> @[pctx_lft K])%I as "#Hu".
    { iApply (guards_transitive with "Gh2"). iApply (guards_transitive with "GhT").
      iApply (guards_transitive with "Lα"). iApply llftl_intersect_incl_l. }
    iAssert (fractional.half γ2 &&{↑NllftG}&&> @[ty_lft ty])%I as "#Hty".
    { iApply (guards_transitive with "Gh2"). iApply (guards_transitive with "GhT").
      iApply (guards_transitive with "Lα"). iApply llftl_intersect_incl_r. }
    have Hpm : prfn_pmeta (lty_rfn lt (pctx_get K x₀) ζm (pctx_vpath K)) = syn_pmeta (pctx_get K x₀).
    { by apply lty_rfn_pmeta, (lty_pmok_of_wf K lt Hwf). }
    iMod (vroot_bacc_cpd_fat K lt with "LFT PROPH UNIQ Hu H1 £a Own")
      as (G' dh gh tπ bkh bss) "(% & G' & #G'G & -> & %Hdh & _ & (%Hvf & _ & _) & Hb & P & #UI & Cl)";
      [by apply lty_is_cpd_plug_fat|done|done|solve_ndisj|done|solve_lshape|].
    destruct Hdh as (Hdh & Hgh & Hin).
    have -> : bkh = [] by apply Hvf; rewrite /pctx_uvfat Hu.
    have Hcm : pctx_cmode K x₀ = 0 by rewrite /pctx_cmode (pctx_kind_uniq K κu 0 x₀ Hu).
    rewrite Hcm.
    set v0 := pctx_get K x₀. set q := pctx_vpath K. set ys := pctx_get Kt v0. set qt := pctx_path Kt q.
    iDestruct (pctx_vbptrs_hvalid with "P") as %Hvl.
    iEval (rewrite /lt lty_rfn_plug lty_pat_plug) in "Hb".
    iDestruct (ltype_obown_gplug_open Kt with "Hb") as (tπh bkh') "(Hh & F & %Hlh)".
    { apply lty_rfn_lshape. } { apply lty_rfn_pmeta. by apply lty_sshape_pmok. } { exact Hvl. }
    iDestruct (pctx_fat_obgown_bk with "F") as %->; [done|].
    iEval (rewrite (pctx_fat_mode Kt 0 Hft) (pctx_fat_depth Kt dh Hft)) in "Hh".
    have Hvh := pctx_fat_valid Kt true (lty_size Sl) v0 _ Hft Hvl.
    iDestruct (slice_col_unblock_bown Ke 0 ty κ ζm ys qt _ dh gh tid _ HKe
      with "†κ [] Hh") as "U".
    { iApply (persistent_time_receipt_mono with "⧖0"). lia. }
    iMod (fupd_mask_mono with "U") as "U"; [solve_ndisj|].
    iMod (guarded_upd_run with "Hty H2 U") as "(H2 & %xs & %d' & %g' & %tπ' & (%Hl & %Hd' & %Hg') & #⧖1 & Eqz & Hb)";
      [rewrite /lazyE; solve_ndisj|].
    iMod (lc_fupd_elim_later with "£e Eqz") as "Eqz".
    (* One receipt of the batch for the credits of the share, the others for the depth. *)
    have Hne : 1 ≤ pctx_vne K.
    { destruct (decide (pctx_vne K = 0)) as [Hz|Hz]; [|lia]. exfalso.
      by apply (pctx_uend_ulfts_ne K κu Hu), pctx_vne_ulfts. }
    iDestruct (cumulative_time_receipt_mono (1 + (pctx_vne K - 1)) with "⧗e") as "⧗e"; [lia|].
    iDestruct (cumulative_time_receipt_sep with "⧗e") as "[⧗c ⧗e]".
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗c ⧖1") as "[#⧖1' £s]";
      [solve_ndisj|].
    set ys' := zip_with (pctx_set Ke) ys xs.
    iDestruct (slice_ofty_gho_split Ke 0 ty ζm ys' with "Hb") as "[Gs Hb]"; [done|].
    iMod (share_guarded_list ty ⊤ ys' (pctx_get Ke) d' g' tid (fractional.half γ2) ((0 + S d') `max` g')
      (⟨π, ∀ j y z, ys !! j = Some y → xs !! j = Some z →
        place_rfn_den (blk_rfn (pctx_get Ke y) ζm (pctx_path Ke (fcode j ++ qt))) π = vπ z π⟩)%I
      with "LFT Hty H2 £s Gs [Eqz]") as "(H2 & #Obs1 & Gs)"; [solve_ndisj|lia|lia| |].
    { iIntros (G0 n ζL) "#Gt £ Ws G0".
      iApply (proph_eqzs_use_guarded ⊤ (↑NllftG) n G0 ys xs
        (λ j y π, place_rfn_den (blk_rfn (pctx_get Ke y) ζm (pctx_path Ke (fcode j ++ qt))) π)
        (λ z π, vπ z π) with "Gt £ Eqz [Ws] G0"); [apply prophN_sub_NllftG|solve_ndisj|].
      rewrite /ys' -(big_sepL_fmap (pctx_get Ke) (λ _ z, ∃ wπ, ⌜wπ ./ ζL⌝ ∗ ⟨π, vπ z π = wπ π⟩)%I).
      by rewrite fmap_get_zip_set. }
    iDestruct ("Hb" with "Gs") as "Hb".
    (* The tail fields closed again, at the new tree of the slice. *)
    have Hpmr : prfn_pmeta (lty_rfn Sl' ys' ζm qt) = prfn_pmeta (lty_rfn Sl ys ζm qt).
    { rewrite !lty_rfn_pmeta; [|by apply lty_sshape_pmok..]. rewrite /ys' /= length_zip_with Hl Nat.min_id //. }
    iDestruct (ltype_bown_len with "Hb") as %Hl1.
    { cbn [lty_rfn]. rewrite vbsize_wit_slice length_imap /ys' length_zip_with Hl Nat.min_id. exact Hvh. }
    iDestruct (pctx_obgown_change_fat Kt _ _ _ _ _ _ _ (lty_rfn Sl ys ζm qt) (lty_rfn Sl' ys' ζm qt)
      tπh tπ' with "F") as (tπr) "[F %Hlr]"; [done| |].
    { intros π. rewrite Hl1 Hlh. cbn [lty_rfn].
      rewrite vbsize_wit_slice length_imap /ys' length_zip_with Hl Nat.min_id. reflexivity. }
    iDestruct (pctx_obgown_depth_mono Kt _ _ _ _ _ _ _ _ _ _ _ _ _ _ d' g' with "F") as "F"; [lia|lia|].
    iEval (rewrite -Hpmr) in "F".
    iDestruct (ltype_obown_gplug_close Kt _ _ Sl' 0 _ (lty_rfn Sl' ys' ζm qt) v0 ζm q tπ' [] tπr d' g'
      with "[Hb F]") as "Hb".
    { apply lty_rfn_lshape. }
    { rewrite lty_rfn_pmeta; [|by apply lty_sshape_pmok]. rewrite /ys' /= length_zip_with Hl Nat.min_id //. }
    { rewrite (pctx_fat_mode Kt 0 Hft) (pctx_fat_depth Kt d' Hft). iFrame "Hb".
      rewrite (pctx_obgownb_xh Kt _ _ _ _ _ _ _ _ _ (lty_vxexcl Sl' (lty_rfn Sl' ys' ζm qt))
        (lty_vxexcl Sl (lty_rfn Sl (pctx_get Kt v0) ζm (pctx_path Kt q)))); [iFrame|].
      by apply pctx_fat_xseen. }
    set v0' := pctx_set Kt v0 ys'.
    have Hr' : lty_rfn lt' v0' ζm q = pctx_rfn Kt v0 ζm q (lty_rfn Sl' ys' ζm qt).
    { rewrite /lt' lty_rfn_plug /v0' pctx_get_set; [|by apply pctx_fat_in]. by rewrite pctx_rfn_set; [|apply pctx_fat_in]. }
    iMod (cumulative_persistent_time_receipt with "TIME ⧗e ⧖1'") as "#⧖2"; [solve_ndisj|].
    set Dn := D `max` (pctx_vne K + (0 + S d') `max` g').
    iCombine "⧖0 ⧖2" as "⧖D".
    iMod ("Cl" $! lt' (lty_rfn lt' v0' ζm q) d' g' Dn tπr
      with "[%] [%] [%] [//] [%] [%] [%] [%] [%] [%] [%] [] [] [⧖D] G' P [Hb]") as "(Own & H1)".
    { apply lty_hok_hole_of_wf; [apply _|]. by apply lty_wf_plug. }
    { by apply lty_is_cpd_plug_fat. }
    { exact Hfold. }
    { intros ζl. rewrite Hr' /lt lty_rfn_plug -/v0 -/ys -/qt.
      apply pctx_rfn_rsv_mono; [by apply pctx_swf_c|exact (rshape_ok_fit _ _ (lty_rfn_lshape Sl ys ζm qt))|done|].
      subst Sl Sl'. cbn [lty_rfn prfn_rsv]. rewrite !Forall_lookup. intros Hr0 j r' Hj.
      rewrite list_lookup_imap in Hj. apply fmap_Some in Hj as (y' & Hy' & ->).
      rewrite /ys' lookup_zip_with in Hy'. apply bind_Some in Hy' as (y & Hy & Hy').
      apply bind_Some in Hy' as (z & Hz & [= <-]).
      have Hr := Hr0 j (lty_rfn (pctx_plug Ke (UniqBlocked ty κ)) y ζm (fcode j ++ qt)).
      rewrite list_lookup_imap Hy in Hr. specialize (Hr eq_refl).
      rewrite !lty_rfn_plug in Hr |- *. cbn [lty_rfn] in Hr |- *.
      rewrite pctx_get_set; [|by apply pctx_fields_in]. rewrite pctx_rfn_set; [|by apply pctx_fields_in].
      revert Hr. apply pctx_rfn_rsv_mono; [by apply pctx_fields_swf| |done|intros _; apply prfn_rsv_in].
      exact (rshape_ok_fit _ _ (lty_rfn_lshape (UniqBlocked ty κ) (pctx_get Ke y) ζm
        (pctx_path Ke (fcode j ++ qt)))). }
    { rewrite !lty_rfn_pmeta; [|by apply (lty_pmok_of_wf K lt Hwf)|by apply (lty_pmok_of_wf K lt' Hwf')].
      rewrite -(pctx_rpmeta_get Kt v0 (syn_pmeta ys)) //.
      rewrite -(pctx_rpmeta_get Kt v0' (syn_pmeta ys)); [by rewrite pctx_rpmeta_set_fat|].
      rewrite /v0' pctx_get_set; [|by apply pctx_fat_in]. rewrite /ys' /= length_zip_with Hl Nat.min_id //. }
    { apply lty_rok_rfn. }
    { apply lty_rfn_lshape. }
    { rewrite /Dn. lia. }
    { by rewrite /hole_ok (pctx_kind_uniq K κu 0 x₀ Hu). }
    { rewrite /hole_rxok (proj2 (pctx_uend_xseen K κu Hu)). by intros []. }
    { iApply proph_obs_true=> π. rewrite Hr' /lt lty_rfn_plug -/v0 -/ys -/qt.
      apply pctx_rfn_sem_pmeta_fat; [done|]. rewrite !lty_rfn_sem_sshape //.
      rewrite /ys' length_zip_with Hl Nat.min_id //. }
    { iLeft. iPureIntro.
      have Hbl : pat_blk_lfts (lty_pat Sl') ⊆ pat_blk_lfts (lty_pat Sl).
      { subst Sl Sl'. cbn [lty_pat]. rewrite !pat_blk_lfts_struct /= !app_nil_r !lty_pat_plug.
        apply pat_blk_lfts_plug_mono; set_solver. }
      have Hok : pat_okeys (lty_pat Sl') ⊆ pat_okeys (lty_pat Sl).
      { subst Sl Sl'. cbn [lty_pat]. rewrite !pat_okeys_struct /= !app_nil_r !lty_pat_plug.
        rewrite (pat_okeys_plug Ke (lty_pat (OfTy ty))) // (pat_okeys_plug Ke (lty_pat (UniqBlocked ty κ))) //; set_solver. }
      rewrite /lt /lt' !lty_pat_plug. split; [by apply pat_blk_lfts_plug_mono|].
      rewrite (pat_okeys_plug Kt (lty_pat Sl')) // (pat_okeys_plug Kt (lty_pat Sl)) //. set_solver. }
    { iApply (persistent_time_receipt_mono with "⧖D"). rewrite /Dn. lia. }
    { rewrite Hr' /lt' lty_pat_plug Hcm. iExact "Hb". }
    iMod (fupd_mask_mono with "(Back2 H1 H2)") as "GP"; [solve_ndisj|].
    iModIntro. iExists dT, ((pctx_set K x₀ v0', ζm) -:: xl').
    iSplitR; [done|].
    iMod "ToT'". iModIntro. iNext. iMod "ToT'". iModIntro.
    iApply (step_fupdN_wand with "ToT'"). iIntros ">(GT & T' & #Obs')".
    iMod (fupd_mask_mono with "(BackT GT GP)") as "$"; [solve_ndisj|].
    iModIntro. iSplitR "Obs'".
    { iFrame "T'". iExists _. iSplit; [done|].
      iApply (vplace_own_close K _ _ _ Dn with "[] [⧗r]"); [done|..].
      { iApply (persistent_time_receipt_mono with "⧖D"). rewrite /Dn. lia. }
      { iApply (cumulative_time_receipt_mono with "⧗r"). lia. }
      rewrite pctx_get_set // pctx_vrfn_set //. }
    iCombine "Obs1 Obs'" as "Obs". iApply (proph_obs_impl with "Obs")=> π [Ho Hf] /=.
    split; [done|]. split; [|done]. exists xs. split; [done|]. split; [done|].
    intros j y z Hy Hz. symmetry. by apply (Ho j y z).
  Qed.
End slice_unblock_own.
