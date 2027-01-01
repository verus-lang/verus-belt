(** * Folding and unfolding under [ShrBlocked] ([design_docs/shrblocked-lty.md] §4.2)

  A place shared as a whole, [ShrBlocked lt α], keeps its contents [lt] inside. In [Owned]
  mode, below no unique borrow, its contents can be converted for contents of the same folded
  type: the shared view (of the folded type) does not change, and the conversion is done
  lazily, under the inheritance [[†α] ={lazyB}=∗ …], when [α] has ended. Below a unique
  borrow this is not possible: the body of the borrow is pinned to the place type below it, so
  a change of the contents needs the borrow opened, which an inheritance cannot do.

  A shared-blocked leaf [ShrBlocked (OfTy ty) α] and a shared-blocked compound place have
  different interpretations: the leaf has frozen bytes at its byte state (given back by its
  inheritance) and a guard of them; the compound place has the shared view of its value, a
  guard of the bytes of its byte tree and the facts of its node at that tree. A compound place whose
  leaves are unblocked [OfTy] leaves (a struct of its fields, the slice place of an array) has
  a refinement that reserves no prophecy variable, so its byte tree is constant, and it is a
  leaf of the bytes of the place. So the shared-blocked compound place is folded into the
  shared-blocked leaf of its folded type ([shrblk_leaf_fold]), and unfolded back
  ([shrblk_leaf_unfold]).

  The rules are conversions of the hole ([type_change_vplace_ctx_instr]) below no unique
  borrow ([pctx_uend K = None]): [type_shrblk_unfold_struct_instr],
  [type_shrblk_fold_struct_instr], [type_shrblk_unfold_array_instr],
  [type_shrblk_fold_array_instr].

  A shared reference [p ◁ᵥ &shr{α} (lty_fold lt')], e.g. the new reference of a share of a
  place as a whole, is viewed by the structure of [lt'] ([tctx_shr_to_view]): as
  [p ◁ₗ ShrLty lt' α], given that its referent is of the variants and slice facts of [lt']
  ([lty_vin], a precondition); the place steps below the shared reference ([place_pshr.v])
  then go into the enum variants and the parts of split slices of [lt']. *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export type ltype lpath pctx_acc vplace place_own place_puniq place_opened.
From lrust.typing Require Import type_context programs lft_contexts uniq_util own bytes_layout
  bytes_exact bytes_comb lty_wf struct slice_ty shr_bor value_ctx place_slice place_slice_uniq.
From lrust.lifetime Require Import lifetime_full.
From lrust.prophecy Require Import pbrel.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅: syn_type.

Section shrblk_conv.
  Context `{!typeG Σ}.

  (** A byte tree that depends on no prophecy variable is constant. *)
  Lemma proph_dep_nil_const {A} (vπ: proph A) π π' : vπ ./ [] → vπ π = vπ π'.
  Proof. intros Hd. apply Hd. intros ξ Hξ. by apply elem_of_nil in Hξ. Qed.

  Lemma prfn_blen_of_sized {𝔄} (r: prfn 𝔄) bs :
    syn_sized 𝔄 → length bs = syn_bsize 𝔄 → prfn_blen r bs.
  Proof.
    intros Hs Hl. destruct 𝔄; try (by intros _); [|by apply syn_sized_slice in Hs].
    destruct r; [by intros _|]. rewrite prfn_blen_struct syn_vbsize_sized //.
  Qed.

  Lemma prfn_sval_fields_in {𝔄l} L (xs ys: plist (~~) 𝔄l) :
    prfn_sval (prfn_fields_in L xs) ys ↔ ys = xs.
  Proof.
    rewrite /prfn_fields_in prfn_sval_struct. induction 𝔄l as [|𝔄 𝔄l IH]; [by destruct xs, ys|].
    destruct xs as [x xs], ys as [y ys]. rewrite /= prfn_sval_in IH.
    split; [by intros [-> ->]|by intros [= -> ->]].
  Qed.

  (** ** A compound place of unblocked leaves, and the leaf of its folded type *)

  (** The conditions on the refinement [r] of the compound place at the value [x]: a node
      ([inr]) that reserves no prophecy variable, pins nothing, has no prophetic bytes, whose
      denotation at any byte tree is that of [x], and whose only shared value is [x]. *)
  Definition prfn_lconv {𝔄} (r: prfn 𝔄) (x: ~~𝔄) : Prop :=
    prfn_inr r ∧ (∀ ζl, prfn_rsv r ζl) ∧ (∀ t π, prfn_bpins_t r t π) ∧
    (∀ π, prfn_den r π = vπ x π) ∧ (∀ y, prfn_sval r y ↔ y = x) ∧
    (∀ n π, prfn_bmask r n π = replicate n None).

  Lemma prfn_lconv_fields_in {𝔄l} L (xs: plist (~~) 𝔄l) :
    prfn_lconv (prfn_fields_in L xs) (𝔄:=structₛ L 𝔄l) xs.
  Proof.
    split_and!; [done|apply prfn_rsv_fields_in|intros; apply prfn_bpins_t_fields_in|
      intros; by rewrite prfn_den_fields_in|intros; apply prfn_sval_fields_in|
      intros; apply prfn_bmask_fields_in].
  Qed.

  (** The shared-blocked leaf of the folded type of [lt] as [ShrBlocked lt α] (at byte trees:
      the leaf of its bytes), given the conversion of the frozen bytes of the leaf into the node
      at the byte tree of a leaf: the facts of the node at that tree come from the facts of the
      leaf. *)
  Lemma shrblk_leaf_unfold {iv: bool} {bk} m {𝔄} `{!Sized 𝔄} (lt: lty 𝔄) α x r tπ d g tid l :
    lty_ofty lt = false → prfn_lconv r x →
    (∀ fbs d' g', bkfrz bk (lty_fold lt) l x fbs ∗ ▷^m ty_gho_own (lty_fold lt) x d' g' tid ⊢
       ltype_obownb bk true false false iv lt m (lty_pat lt) r (λ _, bt_leaf fbs) d' g' tid l) →
    ltype_obownb bk false false false iv (ShrBlocked (OfTy (lty_fold lt)) α) m
      (PatShrBlocked α PatLeaf) (inl (PlaceIn x)) tπ d g tid l ⊢
    ∃ fbs, ⌜∀ π, tπ π = bt_leaf fbs⌝ ∗
      ltype_obownb bk false false false iv (ShrBlocked lt α) m (PatShrBlocked α (lty_pat lt)) r
        (λ _, bt_leaf fbs) d g tid l.
  Proof.
    intros Hn (Hi & _ & Hp & Hd & Hs & _) Hc. rewrite /= Hn /bleaf /shr_blocked_owned_bb.
    iDestruct 1 as (bπ Ht x' fbs ->) "(%Hb & [%Hlen #Ob] & #Pt & #Shr & Inh)".
    iExists fbs. iSplit; [iPureIntro; intros π; by rewrite Ht Hb|].
    rewrite /shrblk_bown /shrblk_facts.
    iSplit; [iSplit; [iPureIntro; split; [left; apply sized|done]|]|].
    { iSplit; [iPureIntro; by eapply prfn_bdep_const|].
      iSplit; [iPureIntro; intros π; split; [|apply Hp]|].
      { apply prfn_blen_of_sized; [apply sized|]. exact (proj2 Hlen). }
      iApply (proph_obs_impl with "Ob")=> π. by rewrite Hd. }
    iSplit.
    { iExists x, fbs. iSplit; [iPureIntro; by apply Hs|]. iSplit; [by iPureIntro|].
      rewrite /shr_view vbytes_grd_sized vbytes_xgrd_sized.
      iSplit; [|iApply (bytes_xgrd_later_mono with "Pt"); lia].
      iSplit; [iApply (bytes_xgrd_grd_mono with "Pt"); lia|]. by iFrame "Shr". }
    iIntros "†". iMod ("Inh" with "†") as "[Pt' Gho]". iModIntro. iExists d, g.
    iSplit; [done|]. iApply Hc. iFrame.
  Qed.

  (** And back: the frozen bytes of the leaf are the bytes of the (constant) byte tree of the
      node, and its guard that of the shared view. *)
  Lemma shrblk_leaf_fold {iv: bool} {bk} m {𝔄} `{!Sized 𝔄} (lt: lty 𝔄) α x r tπ d g tid l :
    lty_ofty lt = false → prfn_lconv r x →
    (∀ tπ d' g', ltype_obownb bk true false false iv lt m (lty_pat lt) r tπ d' g' tid l ⊢
       ∃ fbs, ⌜∀ π, tπ π = bt_leaf fbs⌝ ∗ bkfrz bk (lty_fold lt) l x fbs ∗
         ▷^m ty_gho_own (lty_fold lt) x d' g' tid) →
    ltype_obownb bk false false false iv (ShrBlocked lt α) m (PatShrBlocked α (lty_pat lt)) r tπ d g tid l ⊢
    ∃ fbs, ⌜∀ π, bt_bytes (tπ π) = fbs⌝ ∗
      ltype_obownb bk false false false iv (ShrBlocked (OfTy (lty_fold lt)) α) m
        (PatShrBlocked α PatLeaf) (inl (PlaceIn x)) (λ _, bt_leaf fbs) d g tid l.
  Proof.
    intros Hn (_ & Hr & _ & Hd & Hs & _) Hc.
    rewrite /= Hn /bleaf /shr_blocked_owned_bb /shrblk_bown /shrblk_facts.
    iIntros "((_ & %Hdep & %Hlp & #Ob) & #Z & Inh)".
    have Htc : ∀ π, tπ π = tπ inhabitant.
    { intros π. apply proph_dep_nil_const, Hdep, Hr. }
    set fbs := bt_bytes (tπ inhabitant).
    iDestruct "Z" as (y fbs0 Hy Hfb0) "((_ & Shr) & Pt)". apply Hs in Hy as ->.
    have Hf0 : fbs0 = fbs by rewrite /fbs (Hfb0 sized). subst fbs0.
    iExists fbs. iSplit; [iPureIntro; intros π; by rewrite /fbs Htc|].
    iExists (λ _, fbs). iSplit; [done|]. iExists x, fbs. iSplit; [done|]. iSplit; [done|].
    iSplit.
    { iSplit.
      - iPureIntro. split; [apply sized|]. destruct (Hlp inhabitant) as [Hl _].
        apply prfn_blen_sized in Hl; [done|apply sized].
      - iApply (proph_obs_impl with "Ob")=> π. by rewrite Hd Htc. }
    iSplit; [by rewrite -vbytes_xgrd_sized|]. iFrame "Shr".
    iIntros "†". iMod ("Inh" with "†") as (d' g' [??]) "N". iModIntro.
    iDestruct (Hc with "N") as (fbs' Ht') "[Pt' Gho]".
    rewrite (_: fbs = fbs'); [|by rewrite /fbs Ht'].
    iFrame "Pt'". iNext. iDestruct (ty_gho_own_depth_mono _ d' g' d g with "Gho") as "[$ _]"; lia.
  Qed.

  (** The conversions of the hole below no unique borrow. *)
  Lemma vplace_conv_shrblk_unfold {𝔅 𝔄} `{!Sized 𝔅} (K: pctx 𝔅 𝔄) (lt: lty 𝔅) α :
    pctx_uend K = None → lty_ofty lt = false → lty_excl lt = [] →
    (∀ x ζm q, prfn_lconv (lty_rfn lt x ζm q) x) →
    (∀ bk iv m x ζm q fbs d g tid l, bkfrz bk (lty_fold lt) l x fbs ∗
       ▷^m ty_gho_own (lty_fold lt) x d g tid ⊢
       ltype_obownb bk true false false iv lt m (lty_pat lt) (lty_rfn lt x ζm q) (λ _, bt_leaf fbs) d g tid l) →
    vplace_conv_r K (ShrBlocked (OfTy (lty_fold lt)) α) (ShrBlocked lt α) (=) True True.
  Proof.
    intros Hu Hn Hx Hr Hc. split; [apply hole_xok_of_nil=> m; cbn [slty_excl]; first [done|by rewrite slty_excl_sized; [|apply sized]]|].
    iIntros (x ζm dh gh D tid lh tπh bkh G E ? HE ?? Hvf ?) "_ _ _ _ _ _ G _ _ _ _ H".
    rewrite (pctx_kind_owned K) //. cbn [hole_bown]. rewrite ltype_obownb_unfat //.
    iDestruct (shrblk_leaf_unfold with "H") as (fbs Ht) "H"; [done|apply Hr|intros; apply Hc|].
    iModIntro. iExists (pctx_get K x), [], 1%Qp, (λ _, bt_leaf fbs). iSplit; [done|].
    iSplit; [iApply prfn_sem_sized; apply sized|].
    iSplit; [iPureIntro; intros ζl _; apply Hr|].
    iSplit.
    { iPureIntro. apply hole_keep_ok, hole_keep_bytes; [intros π; by rewrite Ht| |apply hole_rpin_leaf].
      intros n' π. destruct (Hr (pctx_get K x) ζm (pctx_vpath K)) as (_ & _ & _ & _ & _ & Hm).
      cbn [lty_rfn]. by rewrite Hm prfn_bmask_inl. }
    iSplitR; [done|]. iIntros "_ !>". iFrame "G". by rewrite ltype_obownb_unfat.
  Qed.

  Lemma vplace_conv_shrblk_fold {𝔅 𝔄} `{!Sized 𝔅} (K: pctx 𝔅 𝔄) (lt: lty 𝔅) α :
    pctx_uend K = None → lty_ofty lt = false → lty_excl lt = [] →
    (∀ x ζm q, prfn_lconv (lty_rfn lt x ζm q) x) →
    (∀ bk iv m x ζm q tπ d g tid l,
       ltype_obownb bk true false false iv lt m (lty_pat lt) (lty_rfn lt x ζm q) tπ d g tid l ⊢
       ∃ fbs, ⌜∀ π, tπ π = bt_leaf fbs⌝ ∗ bkfrz bk (lty_fold lt) l x fbs ∗
         ▷^m ty_gho_own (lty_fold lt) x d g tid) →
    vplace_conv_r K (ShrBlocked lt α) (ShrBlocked (OfTy (lty_fold lt)) α) (=) True True.
  Proof.
    intros Hu Hn Hx Hr Hc. split; [apply hole_xok_of_nil=> m; cbn [slty_excl]; first [done|by rewrite slty_excl_sized; [|apply sized]]|].
    iIntros (x ζm dh gh D tid lh tπh bkh G E ? HE ?? Hvf ?) "_ _ _ _ _ _ G _ _ _ _ H".
    rewrite (pctx_kind_owned K) //. cbn [hole_bown]. rewrite ltype_obownb_unfat //.
    iDestruct (shrblk_leaf_fold with "H") as (fbs Ht) "H"; [done|apply Hr|intros; apply Hc|].
    iModIntro. iExists (pctx_get K x), [], 1%Qp, (λ _, bt_leaf fbs). iSplit; [done|].
    iSplit; [iApply prfn_sem_sized; apply sized|].
    iSplit; [iPureIntro; intros ζl _; apply prfn_rsv_in|].
    iSplit.
    { iPureIntro. apply hole_keep_ok, hole_keep_bytes; [intros π; by rewrite Ht| |apply hole_rpin_leaf].
      intros n' π. destruct (Hr (pctx_get K x) ζm (pctx_vpath K)) as (_ & _ & _ & _ & _ & Hm).
      cbn [lty_rfn]. by rewrite Hm prfn_bmask_inl. }
    iSplitR; [done|]. iIntros "_ !>". iFrame "G". by rewrite ltype_obownb_unfat.
  Qed.

  (** ** Structs *)

  Lemma lty_num_receipts_shrblk_struct {𝔄l} L (tyl: typel 𝔄l) α :
    lty_num_receipts (ShrBlocked (StructLty L (hmap (λ _ ty, OfTy ty) tyl)) α) =
      lty_num_receipts (ShrBlocked (OfTy (struct_ty L tyl)) α).
  Proof.
    fun_ext=> e. fun_ext=> mm.
    change (shr_num_receipts e + lty_num_receipts (StructLty L (hmap (λ _ ty, OfTy ty) tyl)) e mm =
      shr_num_receipts e + lty_num_receipts (OfTy (struct_ty L tyl)) e mm).
    by rewrite (lty_num_receipts_struct_ofty L tyl).
  Qed.

  (** The well-formedness of a shared-blocked leaf is that of the leaf. *)
  Lemma lty_wfg_shrblk_ofty s {𝔄} (ty: type 𝔄) α :
    lty_wfg s (ShrBlocked (OfTy ty) α) → lty_wfg s (OfTy ty).
  Proof.
    intros (Hp & Hr & Hu & _). by split_and!.
  Qed.

  Lemma lty_num_receipts_shrblk_asslice {𝔄} n `{!ArrayLen n} (ty: type 𝔄) α :
    lty_num_receipts (ShrBlocked (AsSliceLty n ty (SliceLty (OfTy ty))) α) =
      lty_num_receipts (ShrBlocked (OfTy (array_ty n ty)) α).
  Proof.
    fun_ext=> e. fun_ext=> mm.
    change (shr_num_receipts e + lty_num_receipts (AsSliceLty n ty (SliceLty (OfTy ty))) e mm =
      shr_num_receipts e + lty_num_receipts (OfTy (array_ty n ty)) e mm).
    by rewrite (lty_num_receipts_asslice_slice n ty).
  Qed.

  (** ** The rules *)

  Lemma lty_wfg_ofty_shrblk s {𝔄} (ty: type 𝔄) α :
    lty_wfg s (OfTy ty) → lty_wfg s (ShrBlocked (OfTy ty) α).
  Proof.
    intros (Hp & Hr & Hu & _). split_and!; try done.
    apply lty_wfg_leaf_any; [done|done|done|]. rewrite /= /uk_in. destruct (wp_uk s); auto.
  Qed.

  Lemma type_shrblk_unfold_struct_instr {𝔄l 𝔄} E L I p Lay (K: pctx (structₛ Lay 𝔄l) 𝔄)
      `{!PctxNoShr K} `{!PctxVRoot K} (tyl: typel 𝔄l) α :
    pctx_uend K = None → forallb syn_sized 𝔄l →
    lctx_lft_alive E L (pctx_lft K) →
    typed_ctx_instr E L I +[p ◁ₗ pctx_plug K (ShrBlocked (OfTy (struct_ty Lay tyl)) α)] (Seq Skip Skip)
      L I (const +[p ◁ₗ pctx_plug K (ShrBlocked (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl)) α)])
      (λ post '-[x], post -[x]).
  Proof.
    intros Hu Hnz Alv. have ? : Sized (structₛ Lay 𝔄l) by done.
    have Hf : lty_fold (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl)) = struct_ty Lay tyl.
    { by rewrite /= lty_fold_ofty_fields. }
    eapply typed_ctx_instr_tr_impl; [|eapply (type_change_vplace_ctx_instr E L L L I p K _ _ (=) True%I True%I);
      [iIntros "_ _ $"|by iIntros "$ _"|exact Alv|..]].
    - intros post [[x₀ ζm] []] mask π Hπ [x₀' ζm'] Hζ Hin (y' & <- & Hx). simpl in *. subst.
      by rewrite pctx_set_get.
    - done.
    - done.
    - apply lty_num_receipts_le_of_eq, lty_num_receipts_shrblk_struct.
    - rewrite /lty_blk_ok (_: pat_blk_lfts (lty_pat (ShrBlocked (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl)) α))
        = [α]); [constructor; [left; simpl; set_solver|constructor]|].
      exact (f_equal (cons α) (pat_blk_lfts_ofty_fields tyl)).
    - by apply pctx_hnsl_nslice.
    - apply lty_wf_to_all=> s Hs. apply lty_wfg_shrblk_intro; [|done|done|done|].
      + cbn [lty_shrinb]. rewrite ltys_shrin_fix. split; [done|].
        clear. induction tyl; [done|by split].
      + apply (lty_wfg_unfold_struct s Lay (struct_ty Lay tyl));
          [by apply Forall_sized_forallb|apply lty_ileafb_hmap_ofty|].
        by eapply lty_wfg_shrblk_ofty.
    - by intros ?? ->.
    - rewrite -{1}Hf. apply vplace_conv_shrblk_unfold; [done|done|apply lty_excl_struct_ofty| |].
      + intros. rewrite lty_rfn_struct_ofty. apply prfn_lconv_fields_in.
      + intros. rewrite lty_rfn_struct_ofty Hf. apply struct_ofty_frz_bown.
  Qed.

  Lemma type_shrblk_fold_struct_instr {𝔄l 𝔄} E L I p Lay (K: pctx (structₛ Lay 𝔄l) 𝔄)
      `{!PctxNoShr K} `{!PctxVRoot K} (tyl: typel 𝔄l) α :
    pctx_uend K = None →
    lctx_lft_alive E L (pctx_lft K) →
    typed_ctx_instr E L I +[p ◁ₗ pctx_plug K (ShrBlocked (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl)) α)]
      (Seq Skip Skip) L I (const +[p ◁ₗ pctx_plug K (ShrBlocked (OfTy (struct_ty Lay tyl)) α)])
      (λ post '-[x], post -[x]).
  Proof.
    intros Hu Alv. have ? : Sized (structₛ Lay 𝔄l) by done.
    have Hf : lty_fold (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl)) = struct_ty Lay tyl.
    { by rewrite /= lty_fold_ofty_fields. }
    eapply typed_ctx_instr_tr_impl; [|eapply (type_change_vplace_ctx_instr E L L L I p K _ _ (=) True%I True%I);
      [iIntros "_ _ $"|by iIntros "$ _"|..]].
    - intros post [[x₀ ζm] []] mask π Hπ [x₀' ζm'] Hζ Hin (y' & <- & Hx). simpl in *. subst.
      by rewrite pctx_set_get.
    - exact Alv.
    - exact (eq_sym Hf).
    - done.
    - by rewrite lty_num_receipts_shrblk_struct.
    - rewrite /lty_blk_ok /=. constructor; [left; set_solver|constructor].
    - by apply pctx_hnsl_nslice.
    - apply lty_wf_to_all=> s Hs. apply lty_wfg_ofty_shrblk.
      have Hs' := lty_wfg_shrblk_elim s (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl)) α eq_refl Hs.
      by apply (lty_wfg_fold_ofty s (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl))); [intros []| |].
    - by intros ?? ->.
    - rewrite -Hf. apply vplace_conv_shrblk_fold; [done|done|apply lty_excl_struct_ofty| |].
      + intros. rewrite lty_rfn_struct_ofty. apply prfn_lconv_fields_in.
      + intros. rewrite lty_rfn_struct_ofty Hf. apply struct_bown_ofty_frz.
  Qed.


  Lemma type_shrblk_unfold_array_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (ty: type 𝔄) α :
    pctx_uend K = None →
    lctx_lft_alive E L (pctx_lft K) →
    typed_ctx_instr E L I +[p ◁ₗ pctx_plug K (ShrBlocked (OfTy (array_ty n ty)) α)] (Seq Skip Skip)
      L I (const +[p ◁ₗ pctx_plug K (ShrBlocked (AsSliceLty n ty (SliceLty (OfTy ty))) α)])
      (λ post '-[x], post -[x]).
  Proof.
    intros Hu Alv. have ? : Sized (arrayₛ n 𝔄) by apply _.
    eapply typed_ctx_instr_tr_impl; [|eapply (type_change_vplace_ctx_instr E L L L I p K _ _ (=) True%I True%I);
      [iIntros "_ _ $"|by iIntros "$ _"|exact Alv|..]].
    - intros post [[x₀ ζm] []] mask π Hπ [x₀' ζm'] Hζ Hin (y' & <- & Hx). simpl in *. subst.
      by rewrite pctx_set_get.
    - done.
    - done.
    - apply lty_num_receipts_le_of_eq, lty_num_receipts_shrblk_asslice.
    - rewrite /lty_blk_ok (_: pat_blk_lfts (lty_pat (ShrBlocked (AsSliceLty n ty (SliceLty (OfTy ty))) α)) = [α]);
        [constructor; [left; simpl; set_solver|constructor]|done].
    - by apply pctx_hnsl_nslice.
    - apply lty_wf_to_all=> s Hs. apply lty_wfg_shrblk_intro; [|done|done|done|].
      + cbn [lty_shrinb]. split_and!; done.
      + apply (lty_wfg_ofty_asslice s n ty (array_ty n ty)). by eapply lty_wfg_shrblk_ofty.
    - by intros ?? ->.
    - apply (vplace_conv_shrblk_unfold K (AsSliceLty n ty (SliceLty (OfTy ty))) α); [done|done|xexcl_solve| |].
      + intros. rewrite lty_rfn_asslice_slice. apply prfn_lconv_fields_in.
      + intros. rewrite lty_rfn_asslice_slice. apply ofty_array_frz_bown.
  Qed.

  Lemma type_shrblk_fold_array_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (ty: type 𝔄) α :
    pctx_uend K = None →
    lctx_lft_alive E L (pctx_lft K) →
    typed_ctx_instr E L I +[p ◁ₗ pctx_plug K (ShrBlocked (AsSliceLty n ty (SliceLty (OfTy ty))) α)]
      (Seq Skip Skip) L I (const +[p ◁ₗ pctx_plug K (ShrBlocked (OfTy (array_ty n ty)) α)])
      (λ post '-[x], post -[x]).
  Proof.
    intros Hu Alv. have ? : Sized (arrayₛ n 𝔄) by apply _.
    eapply typed_ctx_instr_tr_impl; [|eapply (type_change_vplace_ctx_instr E L L L I p K _ _ (=) True%I True%I);
      [iIntros "_ _ $"|by iIntros "$ _"|exact Alv|..]].
    - intros post [[x₀ ζm] []] mask π Hπ [x₀' ζm'] Hζ Hin (y' & <- & Hx). simpl in *. subst.
      by rewrite pctx_set_get.
    - done.
    - done.
    - by rewrite lty_num_receipts_shrblk_asslice.
    - rewrite /lty_blk_ok /=. constructor; [left; set_solver|constructor].
    - by apply pctx_hnsl_nslice.
    - apply lty_wf_to_all=> s Hs. apply lty_wfg_ofty_shrblk.
      have Hs' := lty_wfg_shrblk_elim s (AsSliceLty n ty (SliceLty (OfTy ty))) α eq_refl Hs.
      by apply (lty_wfg_fold_ofty s (AsSliceLty n ty (SliceLty (OfTy ty)))); [intros []| |].
    - by intros ?? ->.
    - apply (vplace_conv_shrblk_fold K (AsSliceLty n ty (SliceLty (OfTy ty))) α); [done|done|xexcl_solve| |].
      + intros. rewrite lty_rfn_asslice_slice. apply prfn_lconv_fields_in.
      + intros. rewrite lty_rfn_asslice_slice. apply asslice_bown_ofty_array_frz.
  Qed.

  (** ** A structured view of a shared reference

      A shared reference [&shr{α} (lty_fold lt)] whose referent is of the variants and slice
      facts of [lt] ([lty_vin], a precondition) is viewed as [ShrLty lt α]: the place steps
      below the shared reference ([place_pshr.v]) then go into the enum variants and the
      parts of split slices of [lt]. Used after a share of a place as a whole
      ([type_share_place_instr]), whose new reference is at the value of the place. *)
  Lemma tctx_shr_to_view {𝔄} E L p α (lt: lty 𝔄) :
    (∀ e mm, lty_num_receipts lt e mm ≤ lty_num_receipts (OfTy (lty_fold lt)) e mm) →
    lty_wf_to (pctx_pos (PShr α (PHole (𝔅:=𝔄)))) (OfTy (lty_fold lt)) lt →
    tctx_incl E L +[p ◁ᵥ shr_ty α (lty_fold lt)] +[p ◁ₗ ShrLty lt α]
      (λ post '-[x], λ mask π, lty_vin lt x.2 ∧ post -[(x, [])] mask π).
  Proof.
    intros Hn Hw. eapply tctx_incl_ext.
    { eapply tctx_incl_trans; [apply tctx_ty_to_vplace|].
      eapply tctx_incl_trans; [apply tctx_vplace_unfold_shr|].
      apply (tctx_vplace_shr_change_q E L p α PHole (OfTy (lty_fold lt)) lt +[] +[] -[]
        (λ _, True) (λ y _, lty_vin lt y) True); [done|done|intros ??; done|by iIntros|
        intros ?????; by split|by iIntros]. }
    intros post [x []] mask π. simpl. naive_solver.
  Qed.

End shrblk_conv.
