(** * Shared columns of a uniform slice place: the share-absorb

A shared borrow of a position [Ke] of the focused element [k] of a uniform slice place (the
generic share rule at the hole [PSliceAt lt px w (pctx_plug Ke PHole)]) makes its leaf
shared-blocked at [α]. The share-absorb turns the focused slice place back into a uniform one,
whose elements all have a shared-blocked leaf at [Ke]: the leaves of the other elements are
shared at [α] too ([design_docs/slice-unfold-design.md], §3.4 rule 4, decision D7 (a)). For a
[Copy] leaf type the shares of the other elements are done in parallel, within one batch of
credits independent of the length of the slice: its ghost ownership is persistent, so the
inheritance of a shared leaf needs only the bytes back, which are timeless, and no credit per
element. For a leaf of any type each other element's leaf is shared with the credits of one
package, and its inheritance keeps one credit for the later of the lifetime logic; the packages
are minted by the [Skip]s of the rule, [max_usize] of them, as a slice has at most [max_usize]
elements. The refinement, the byte tree and the blocking map of the
place do not change. *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From guarding Require Import guard tactics.
From lrust.typing Require Export slice_unblock_own.
From lrust.typing Require Import type_context programs lft_contexts uniq_util own value_ctx bmask_plug pctx_tree
  bytes_comb place_ghost place_slice_uniq place_share.
Set Default Proof Using "Type".

Section share_absorb.
  Context `{!typeG Σ}.

  (** ** One leaf and the fields of an element *)

  (** An unblocked leaf at the backend [bk] gives its bytes and its ghost ownership, and becomes a
      shared-blocked leaf at the same tree once its shared-blocked interpretation is given back. *)
  Lemma ofty_share_split {iv: bool} {𝔅} bk m (ty: type 𝔅) α x tπ d g tid l :
    ltype_obownb bk true false false iv (OfTy ty) m (lty_pat (OfTy ty)) (inl (PlaceIn x)) tπ d g tid l -∗
    ∃ fbs, (bkfrz bk ty l x fbs ∗ ▷^m ty.(ty_gho_own) x d g tid) ∗
      (shr_blocked_owned_bb bk m ty α (PlaceIn x) (λ _, fbs) d g tid l -∗
        ltype_obownb bk true false false iv (ShrBlocked (OfTy ty) α) m (lty_pat (ShrBlocked (OfTy ty) α))
          (inl (PlaceIn x)) tπ d g tid l).
  Proof.
    cbn [ltype_obownb lty_pat]. rewrite /bleaf /leaf_bownb /ofty_rel_bb /ofty_owned_atb.
    iIntros "(%bπ & %Ht & %x' & %fbs & %Hx & %Hb & B & G)". simpl in Hx. subst x'.
    iExists fbs. iFrame "B G". iIntros "S". iExists bπ. iSplit; [done|].
    rewrite (_: bπ = λ _, fbs); [done|]. by fun_ext.
  Qed.

  (** A change of a leaf at a column position (below struct fields and boxes) that keeps the tree,
      with a part [A t] given out and a part [B t] given back, at the mode and depth of the leaf.
      The leaf is at a valid range if the place is, and the mode of the boxes above it is at most
      the depth. *)
  Lemma obown_plug_cposs_split_same {iv: bool} {𝔅 𝔄 T} (Ke: pctx 𝔅 𝔄) m (X X': lty 𝔅) p p' r
      x ζm q tπ d g tid l (A B: T → iProp Σ) :
    pctx_cposs Ke → ptr_valid_range l (syn_bsize 𝔄) →
    (∀ (iv: bool) tπ l, ⌜ptr_valid_range l (syn_bsize 𝔅)⌝ -∗
      ltype_obownb [] true false false iv X (pctx_mode Ke m) p r tπ (pctx_depth Ke d) g tid l -∗
      ∃ t, A t ∗ (B t -∗ ltype_obownb [] true false false iv X' (pctx_mode Ke m) p' r tπ (pctx_depth Ke d) g tid l)) -∗
    ltype_obownb [] true false false iv (pctx_plug Ke X) m (pctx_pat Ke p) (pctx_rfn Ke x ζm q r)
      tπ d g tid l -∗
    ⌜pctx_mode Ke 0 ≤ d⌝ ∗ ∃ t, A t ∗ (B t -∗ ltype_obownb [] true false false iv (pctx_plug Ke X') m
      (pctx_pat Ke p') (pctx_rfn Ke x ζm q r) tπ d g tid l).
  Proof.
    intros HK Hl. induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' b n K IH|𝔅 𝔄l EL tyl i w K IH| | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH]
      in iv, m, d, X, X', p, p', r, x, q, tπ, l, HK, Hl |- *; simpl in HK; try done.
    - iIntros "HX H". iSplit; [iPureIntro; simpl; lia|]. iApply ("HX" with "[%//] H").
    - apply andb_True in HK as [Hu HK]. destruct u; [done|].
      cbn [pctx_plug pctx_pat pctx_rfn pctx_mode pctx_depth]. rewrite !(ltype_obown_gstruct_field []).
      iIntros "HX (%tπsb & %tπk & %tπsa & %bs & %Ht & Bf & K & Af & P)".
      have Hl' : ∀ pm, ptr_valid_range (l +ₗ struct_goffset L false (𝔄lb ++ 𝔄f :: 𝔄la) pm (length 𝔄lb))
        (syn_bsize 𝔄f).
      { intros pm. apply (ptr_valid_range_shift _ _ _ _ Hl). rewrite /struct_goffset.
        have := struct_offset_bound L 𝔄lb 𝔄f 𝔄la. rewrite -syn_bsize_struct. done. }
      iDestruct (IH with "HX K") as "[$ (%t & A & HB)]"; [done|apply Hl'|]. iExists t. iFrame "A".
      iIntros "Bt". iDestruct ("HB" with "Bt") as "K".
      rewrite (ltype_obown_gstruct_field []). iExists tπsb, tπk, tπsa, bs. iSplit; [done|]. iFrame.
    - apply andb_True in HK as [Hb HK]. apply andb_True in Hb as [Hb Hs]. destruct b; [done|].
      have HS : Sized 𝔄' := Hs.
      cbn [pctx_plug pctx_pat pctx_rfn ltype_obownb pctx_mode pctx_depth]. rewrite /own_bnodeb.
      iIntros "HX (%tπ' & Pt & %Ok & Vp & %Hd & Fr & %Hbr & %Hm & K)".
      rewrite (ltype_obownb_unfat (𝔄:=𝔄') [] _ true); [|done].
      iDestruct (IH with "HX K") as "[%Hk (%t & A & HB)]"; [done| |].
      { destruct Ok as [Hv _]. rewrite syn_vbsize_sized in Hv; [exact Hv|exact Hs]. }
      iSplit. { iPureIntro. rewrite (pctx_mode_add K (0 + 1)). lia. }
      iExists t. iFrame "A". iIntros "Bt". iDestruct ("HB" with "Bt") as "K".
      iExists tπ'. iFrame "Pt Vp Fr". iSplit; [done|]. iSplit; [done|]. iSplit; [done|]. iSplit; [done|].
      rewrite (ltype_obownb_unfat (𝔄:=𝔄') [] _ true); [|done]. iExact "K".
    - cbn [pctx_plug pctx_pat pctx_rfn pctx_mode pctx_depth].
      destruct (psum_proj i x) as [y|]; last first.
      { cbn [ltype_obownb]. rewrite /sum_bnodeb /prfn_dummy. by iIntros "_ []". }
      rewrite !ltype_obown_sum_pinj. iIntros "HX (%b1 & %b2 & %tπ' & %Ht & R & K)".
      iDestruct (IH with "HX K") as "[$ (%t & A & HB)]"; [done| |].
      { apply (ptr_valid_range_shift _ _ _ _ Hl). rewrite syn_bsize_enum. apply enum_offset_bound. }
      iExists t. iFrame "A". iIntros "Bt". iDestruct ("HB" with "Bt") as "K".
      rewrite ltype_obown_sum_pinj. iExists b1, b2, tπ'. iSplit; [done|]. iFrame.
  Qed.

  Lemma obown_plug_cpos_split_same {iv: bool} {𝔅 𝔄 T} (Ke: pctx 𝔅 𝔄) m (X X': lty 𝔅) p p' r
      x ζm q tπ d g tid l (A B: T → iProp Σ) :
    pctx_cpos Ke → ptr_valid_range l (syn_bsize 𝔄) →
    (∀ (iv: bool) tπ l, ⌜ptr_valid_range l (syn_bsize 𝔅)⌝ -∗
      ltype_obownb [] true false false iv X (pctx_mode Ke m) p r tπ (pctx_depth Ke d) g tid l -∗
      ∃ t, A t ∗ (B t -∗ ltype_obownb [] true false false iv X' (pctx_mode Ke m) p' r tπ (pctx_depth Ke d) g tid l)) -∗
    ltype_obownb [] true false false iv (pctx_plug Ke X) m (pctx_pat Ke p) (pctx_rfn Ke x ζm q r)
      tπ d g tid l -∗
    ⌜pctx_mode Ke 0 ≤ d⌝ ∗ ∃ t, A t ∗ (B t -∗ ltype_obownb [] true false false iv (pctx_plug Ke X') m
      (pctx_pat Ke p') (pctx_rfn Ke x ζm q r) tπ d g tid l).
  Proof. intros HK. apply obown_plug_cposs_split_same, pctx_cpos_cposs, HK. Qed.

  (** ** The node *)

  (** The focused slice place, whose element [k] has a shared-blocked leaf at [Ke], gives the
      bytes and the ghost ownership of that position in the other elements (at the mode and depth
      of the leaves), and becomes the uniform slice place at the same tree once their
      shared-blocked leaves are given back. *)
  Lemma slice_share_absorb_split {iv: bool} {𝔄 𝔅} (Ke: pctx 𝔅 𝔄) (ty: type 𝔅) α px b m
      ζm ys q tπ d g tid l :
    let lt := pctx_plug Ke (OfTy ty) in
    let lt' := pctx_plug Ke (ShrBlocked (OfTy ty) α) in
    pctx_cpos Ke → lty_colok b lt' = true → ptr_valid_range l (length ys * syn_bsize 𝔄) →
    ltype_obownb [] false false false iv (SliceAtLty lt px lt') m (lty_pat (SliceAtLty lt px lt'))
      (lty_rfn (SliceAtLty lt px lt') ys ζm q) tπ d g tid l -∗
    ⌜pctx_mode Ke 0 ≤ d⌝ ∗ ∃ ts: list (thin_ptr * list fbyte),
      ([∗ list] j ↦ y ∈ ys, if decide (j = px_len px 0) then emp else
        (⌜ptr_valid_range (ts !!! j).1 (ty_bsize ty)⌝ ∗ bkfrz [] ty (ts !!! j).1 (pctx_get Ke y) (ts !!! j).2) ∗
        ▷^(pctx_mode Ke m) ty.(ty_gho_own) (pctx_get Ke y) (pctx_depth Ke d) g tid) ∗
      (([∗ list] j ↦ y ∈ ys, if decide (j = px_len px 0) then emp else
        shr_blocked_owned_bb [] (pctx_mode Ke m) ty α (PlaceIn (pctx_get Ke y)) (λ _, (ts !!! j).2)
          (pctx_depth Ke d) g tid (ts !!! j).1) -∗
        ltype_obownb [] false false false iv (SliceLty lt') m (lty_pat (SliceLty lt'))
          (lty_rfn (SliceLty lt') ys ζm q) tπ d g tid l).
  Proof.
    intros lt lt' HK Hc Hvl. subst lt lt'. cbn [ltype_obownb lty_pat lty_rfn].
    rewrite /slice_bnode /sliceat_bnode /elems_bnode /pat_nth /=.
    iIntros "([_ %Hk] & %tπs & %Ht & B)".
    rewrite length_imap in Hk.
    rewrite !big_sepL2_imap_l'.
    set M := pctx_mode Ke m. set Dd := pctx_depth Ke d.
    iAssert ([∗ list] j ↦ y; tπj ∈ ys; tπs, ⌜pctx_mode Ke 0 ≤ d⌝ ∗ ∃ t: thin_ptr * list fbyte,
      (if decide (j = px_len px 0) then emp else
        (⌜ptr_valid_range t.1 (ty_bsize ty)⌝ ∗ bkfrz [] ty t.1 (pctx_get Ke y) t.2) ∗
        ▷^M ty.(ty_gho_own) (pctx_get Ke y) Dd g tid) ∗
      ((if decide (j = px_len px 0) then emp else
        shr_blocked_owned_bb [] M ty α (PlaceIn (pctx_get Ke y)) (λ _, t.2) Dd g tid t.1) -∗
        ltype_obownb [] true false false iv (pctx_plug Ke (ShrBlocked (OfTy ty) α)) m
          (lty_pat (pctx_plug Ke (ShrBlocked (OfTy ty) α)))
          (lty_rfn (pctx_plug Ke (ShrBlocked (OfTy ty) α)) y ζm (fcode j ++ q))
          tπj d g tid (l +ₗ (j * syn_bsize 𝔄)%nat)))%I with "[B]" as "B".
    { iApply (big_sepL2_impl with "B"). iIntros "!>" (j y tπj Hy _) "H".
      have Hlj : ptr_valid_range (l +ₗ (j * syn_bsize 𝔄)%nat) (syn_bsize 𝔄).
      { apply (ptr_valid_range_shift _ _ _ _ Hvl). apply lookup_lt_Some in Hy.
        rewrite -Nat.mul_succ_l. apply Nat.mul_le_mono_r. exact Hy. }
      destruct (decide (j = px_len px 0)) as [->|Hj].
      - rewrite (ltype_obownb_colok_o [] false false b) //.
        rewrite !lty_rfn_plug !lty_pat_plug. cbn [lty_rfn].
        iDestruct (obown_plug_cpos_split_same Ke m (ShrBlocked (OfTy ty) α) (ShrBlocked (OfTy ty) α) _ _ _
          y ζm (fcode (px_len px 0) ++ q) tπj d g tid _ (λ _: unit, True)%I (λ _: unit, True)%I
          with "[] H") as "[$ (%u & _ & Cl)]"; [done|exact Hlj| |].
        { iIntros (iv' tπ' l' _) "H". iExists (). iSplit; [done|]. by iIntros "_". }
        iExists inhabitant. iSplit; [done|]. iIntros "_". by iApply "Cl".
      - rewrite !lty_rfn_plug !lty_pat_plug. cbn [lty_rfn].
        iApply (obown_plug_cpos_split_same Ke m (OfTy ty) (ShrBlocked (OfTy ty) α) _ _ _
          y ζm (fcode j ++ q) tπj d g tid _
          (λ t, (⌜ptr_valid_range t.1 (ty_bsize ty)⌝ ∗ bkfrz [] ty t.1 (pctx_get Ke y) t.2) ∗
            ▷^M ty.(ty_gho_own) (pctx_get Ke y) Dd g tid)%I
          (λ t, shr_blocked_owned_bb [] M ty α (PlaceIn (pctx_get Ke y)) (λ _, t.2) Dd g tid t.1)
          with "[] H"); [done|exact Hlj|].
        iIntros (iv' tπ' l' Hl') "H". iDestruct (ofty_share_split with "H") as (fbs) "[[B G] Cl]".
        iExists (l', fbs). iFrame "B G Cl". iPureIntro. by rewrite ty_bsize_eq. }
    iDestruct (big_sepL2_sep with "B") as "[Pk B]".
    iDestruct (big_sepL2_length with "B") as %Hlts.
    destruct (lookup_lt_is_Some_2 ys (px_len px 0) Hk) as [y0 Hy0].
    destruct (lookup_lt_is_Some_2 tπs (px_len px 0)) as [t0 Ht0]; [lia|].
    iDestruct (big_sepL2_lookup with "Pk") as %Hk0; [exact Hy0|exact Ht0|].
    iSplit; [done|].
    iDestruct (big_sepL2_exist_l with "B") as (ts Htl) "B".
    iDestruct (big_sepL2_sep with "B") as "[As Cls]".
    iEval (rewrite big_sepL2_const_sepL_l) in "As". iDestruct "As" as "[%Hlt As]".
    iExists ts. iFrame "As". iIntros "Bs". iExists tπs. iSplit; [done|].
    rewrite big_sepL2_imap_l'.
    iAssert ([∗ list] j ↦ y; tπj ∈ ys; tπs, if decide (j = px_len px 0) then emp else
      shr_blocked_owned_bb [] M ty α (PlaceIn (pctx_get Ke y)) (λ _, (ts !!! j).2) Dd g tid (ts !!! j).1)%I
      with "[Bs]" as "Bs".
    { rewrite big_sepL2_const_sepL_l. by iFrame. }
    iDestruct (big_sepL2_sep with "[$Bs $Cls]") as "B".
    iApply (big_sepL2_impl with "B"). iIntros "!>" (j y tπj _ _) "[S Cl]". by iApply "Cl".
  Qed.

  (** ** The parallel share of the other elements *)

  (** The leaves of a list, of a [Copy] type, at the backends [bv w], are shared at [α]: the
      bytes of each are borrowed at [α] (for their guard); the ghost ownership, persistent, is
      kept for the inheritances and a copy of it is shared once for all the leaves, in parallel
      ([big_sepL_share]). *)
  Lemma copy_share_list_bk {𝔇 W} (ty: type 𝔇) `{!Copy ty} E α (ws: list W) (xv: W → ~~𝔇)
      (lv: W → thin_ptr) (fb: W → list fbyte) (bv: W → bkend) m d g tid G :
    lazyE ⊆ E → Timeless G → syn_sized 𝔇 →
    llft_ctx -∗ α ⊑ ty_lft ty -∗ (G &&{↑NllftG}&&> @[α]) -∗ G -∗ £ (m + d) -∗
    ([∗ list] w ∈ ws, (⌜ptr_valid_range (lv w) (ty_bsize ty)⌝ ∗ bk_wf (bv w) ∗
      bkfrz (bv w) ty (lv w) (xv w) (fb w)) ∗ ▷^m ty.(ty_gho_own) (xv w) d g tid) ={E}=∗
      G ∗ [∗ list] w ∈ ws, shr_blocked_owned_bb (bv w) m ty α (PlaceIn (xv w)) (λ _, fb w) d g tid (lv w).
  Proof.
    iIntros (HE ? Hsz) "#LFT #Incl #Gα G £ L".
    have ?: ↑Nllft ⊆ E. { trans lazyE; [rewrite /lazyE; solve_ndisj|done]. }
    have ?: ↑Nllft ∪ ↑prophN ∪ ↑uniqN ∪ ↑gmbN ⊆ E. { trans lazyE; [rewrite /lazyE; solve_ndisj|done]. }
    iDestruct (big_sepL_sep with "L") as "[Bs #Gs]".
    iDestruct (lc_split with "£") as "[£m £d]".
    iAssert (▷^m [∗ list] w ∈ ws, ty.(ty_gho_own) (xv w) d g tid)%I as "Gl".
    { rewrite big_sepL_laterN. iExact "Gs". }
    iMod (lc_fupd_elim_laterN with "£m Gl") as "#Gl'".
    iAssert ([∗ list] x ∈ xv <$> ws, ty.(ty_gho_pers) x d g tid)%I as "#Pers".
    { rewrite big_sepL_fmap. iApply (big_sepL_impl with "Gl'"). iIntros "!>" (j w _) "H".
      by iApply ty_gho_pers_impl. }
    iMod (llftl_borrow _ α ([∗ list] w ∈ ws, ty.(ty_gho_own) (xv w) d g tid) with "LFT [Gl']")
      as "[Bor _]"; [solve_ndisj|by iNext|].
    iEval (rewrite -(big_sepL_fmap xv (λ _ x, ty.(ty_gho_own) x d g tid))) in "Bor".
    iMod (big_sepL_share ty E α (xv <$> ws) d g tid G with "LFT Incl Pers Gα G Bor") as "Upd"; [done|].
    iMod (lc_step_fupdN_elim_later with "£d Upd") as ">[$ #Shr]".
    rewrite big_sepL_fmap. iApply big_sepL_fupd.
    iAssert ([∗ list] w ∈ ws, ((⌜ptr_valid_range (lv w) (ty_bsize ty)⌝ ∗ bk_wf (bv w) ∗
      bkfrz (bv w) ty (lv w) (xv w) (fb w)) ∗ ▷^m ty.(ty_gho_own) (xv w) d g tid) ∗
      ty.(ty_shr) α (xv w) d g tid)%I with "[Bs]" as "L".
    { iApply big_sepL_sep. iSplitL "Bs"; [|by rewrite big_sepL_fmap].
      iApply big_sepL_sep. by iFrame "Bs Gs". }
    iApply (big_sepL_impl with "L"). iIntros "!>" (j w _) "[[[%Hv [#Wf Pt]] #Gw] #S]".
    iDestruct (bkfrz_pbrel with "Pt") as %Hpb.
    iEval (rewrite bkfrz_b) in "Pt". iDestruct (bytes_frz_b_length with "Pt") as %Hlen.
    iMod (llftl_borrow _ α (bytes_frz_b (bv w) ty (lv w) (xv w) (fb w)) with "LFT [Pt]") as "[BorPt Inh]";
      [done|by iNext|].
    iMod (llftl_bor_guard with "LFT BorPt") as "#GPt"; [done|].
    iDestruct (guards_bytes_frz_b with "Wf GPt") as "#GPt'"; [solve_ndisj|].
    iModIntro. rewrite /shr_blocked_owned_bb.
    iExists (xv w), (fb w). iSplitR; [done|]. iSplitR; [done|].
    iSplitR; [iSplit; [iPureIntro; by split|by iApply proph_obs_true]|].
    iSplitR; [by iSplit|].
    iFrame "S". iIntros "#†α".
    iMod (fupd_mask_mono with "(Inh †α)") as ">Pt"; [rewrite /lazyE; solve_ndisj|].
    iModIntro. rewrite /ofty_owned_atb bkfrz_b. by iFrame "Pt Gw".
  Qed.

  (** The leaves of a list, of any type, at the backends [bv w], shared at [α] one by one
      ([ofty_owned_share_atb]), with the credits [£(m + (d + 1))] of each: [m] for the laters of
      its ghost ownership, the rest for its share and the later of its inheritance. *)
  Lemma gen_share_list_bk {𝔇 W} (ty: type 𝔇) E α (ws: list W) (xv: W → ~~𝔇)
      (lv: W → thin_ptr) (fb: W → list fbyte) (bv: W → bkend) m d g tid G :
    lazyE ⊆ E → Timeless G → syn_sized 𝔇 →
    llft_ctx -∗ α ⊑ ty_lft ty -∗ (G &&{↑NllftG}&&> @[α]) -∗ G -∗ ([∗ list] w ∈ ws, £ (m + (d + 1))) -∗
    ([∗ list] w ∈ ws, (⌜ptr_valid_range (lv w) (ty_bsize ty)⌝ ∗ bk_wf (bv w) ∗
      bkfrz (bv w) ty (lv w) (xv w) (fb w)) ∗ ▷^m ty.(ty_gho_own) (xv w) d g tid) ={E}=∗
      G ∗ [∗ list] w ∈ ws, shr_blocked_owned_bb (bv w) m ty α (PlaceIn (xv w)) (λ _, fb w) d g tid (lv w).
  Proof.
    iIntros (HE ? Hsz) "#LFT #Incl #Gα G Cs L".
    iInduction ws as [|w ws IH]; [by iFrame|]. cbn [big_opL].
    iDestruct "Cs" as "[£ Cs]". iDestruct "L" as "[[[%Hv [#Wf Pt]] Gho] L]".
    iDestruct (lc_split with "£") as "[£m £d]".
    iMod (lc_fupd_elim_laterN with "£m Gho") as "Gho".
    iMod (ofty_owned_share_atb E m (bv w) ty α (xv w) (fb w) d g tid (lv w) G with "LFT Wf Incl Gα G £d Pt Gho")
      as "(G & _ & $)"; [done|done|exact Hv|].
    iApply ("IH" with "G Cs L").
  Qed.

  (** The leaves of a list, at the backends [bv w], shared at [α]: of a [Copy] type within one
      batch of credits ([copy_share_list_bk]), or of any type with one package of the [c']
      packages per leaf ([gen_share_list_bk]). *)
  Lemma share_list_pkg_bk {𝔇 W} (ty: type 𝔇) E α (ws: list W) (xv: W → ~~𝔇)
      (lv: W → thin_ptr) (fb: W → list fbyte) (bv: W → bkend) m d g tid G D c' :
    lazyE ∪ ↑timeN ⊆ E → Timeless G → syn_sized 𝔇 →
    inhabited (Copy ty) ∨ length ws ≤ c' → m + d ≤ 2 * D + 1 →
    llft_ctx -∗ time_ctx -∗ ⧖D -∗ α ⊑ ty_lft ty -∗ (G &&{↑NllftG}&&> @[α]) -∗ G -∗ £ (m + d) -∗
    ⧗(c' * (2 + D)) -∗
    ([∗ list] w ∈ ws, (⌜ptr_valid_range (lv w) (ty_bsize ty)⌝ ∗ bk_wf (bv w) ∗
      bkfrz (bv w) ty (lv w) (xv w) (fb w)) ∗ ▷^m ty.(ty_gho_own) (xv w) d g tid) ={E}=∗
      G ∗ [∗ list] w ∈ ws, shr_blocked_owned_bb (bv w) m ty α (PlaceIn (xv w)) (λ _, fb w) d g tid (lv w).
  Proof.
    iIntros (HE ? Hsz Hc Hmd) "#LFT #TIME #⧖ #Incl #Gα G £ ⧗ L".
    destruct Hc as [[Hcp]|Hl].
    - iApply (copy_share_list_bk with "LFT Incl Gα G £ L"); [set_solver|done].
    - iDestruct (pkg_split_list ws c' (2 + D) Hl with "⧗") as "Ps".
      iAssert (|={E}=> [∗ list] w ∈ ws, £(m + (d + 1)))%I with "[Ps]" as ">Cs".
      { iApply big_sepL_fupd. iApply (big_sepL_impl with "Ps"). iIntros "!>" (j w _) "P".
        iMod (pkg_credits with "TIME P ⧖") as "[£ _]"; [set_solver|]. iModIntro.
        iApply (lc_weaken with "£"). rewrite /advance_credits. nia. }
      iApply (gen_share_list_bk with "LFT Incl Gα G Cs L"); [set_solver|done].
  Qed.

  (** [share_list_pkg_bk] at the backend [[]]. *)
  Lemma share_list_pkg {𝔇 W} (ty: type 𝔇) E α (ws: list W) (xv: W → ~~𝔇)
      (lv: W → thin_ptr) (fb: W → list fbyte) m d g tid G D c' :
    lazyE ∪ ↑timeN ⊆ E → Timeless G → syn_sized 𝔇 →
    inhabited (Copy ty) ∨ length ws ≤ c' → m + d ≤ 2 * D + 1 →
    llft_ctx -∗ time_ctx -∗ ⧖D -∗ α ⊑ ty_lft ty -∗ (G &&{↑NllftG}&&> @[α]) -∗ G -∗ £ (m + d) -∗
    ⧗(c' * (2 + D)) -∗
    ([∗ list] w ∈ ws, (⌜ptr_valid_range (lv w) (ty_bsize ty)⌝ ∗ bkfrz [] ty (lv w) (xv w) (fb w)) ∗
      ▷^m ty.(ty_gho_own) (xv w) d g tid) ={E}=∗
      G ∗ [∗ list] w ∈ ws, shr_blocked_owned_bb [] m ty α (PlaceIn (xv w)) (λ _, fb w) d g tid (lv w).
  Proof.
    iIntros (HE ? Hsz Hc Hmd) "#LFT #TIME #⧖ #Incl #Gα G £ ⧗ L".
    iApply (share_list_pkg_bk ty E α ws xv lv fb (λ _, []) with "LFT TIME ⧖ Incl Gα G £ ⧗ [L]"); [done..|].
    iApply (big_sepL_impl with "L"). by iIntros "!>" (j w _) "[[$ $] $]".
  Qed.

  Lemma length_omap_imap_le {A B} (f: nat → A → option B) (l: list A) :
    length (omap id (imap f l)) ≤ length l.
  Proof.
    rewrite -(length_imap f l). generalize (imap f l). clear. intros l.
    induction l as [|a l IH]; [done|]. cbn. destruct a; cbn; lia.
  Qed.

  (** The shares of the other elements are paid: the type is [Copy], or there are at most
      [max_usize] of them ([max_usize_slice_len]). *)
  Lemma share_absorb_case {𝔄 𝔇 A} (ty: type 𝔇) c' (ws: list A) (ys: list (~~𝔄)) :
    length ws ≤ length ys → pm_valid (@syn_pmeta (sliceₛ 𝔄) ys) →
    inhabited (Copy ty) ∨ max_usize ≤ c' → inhabited (Copy ty) ∨ length ws ≤ c'.
  Proof.
    intros Hw Hv [?|Hm]; [by left|right].
    have := max_usize_slice_len ys Hv. lia.
  Qed.

  (** ** The refinement and the receipts *)

  Lemma lty_rfn_share_absorb {𝔄 𝔅} (Ke: pctx 𝔅 𝔄) (ty: type 𝔅) α px xs ζm q :
    lty_rfn (SliceLty (pctx_plug Ke (ShrBlocked (OfTy ty) α))) xs ζm q =
    lty_rfn (SliceAtLty (pctx_plug Ke (OfTy ty)) px (pctx_plug Ke (ShrBlocked (OfTy ty) α))) xs ζm q.
  Proof.
    cbn [lty_rfn]. f_equal. apply imap_ext=> j x _. case_decide; [done|].
    rewrite !lty_rfn_plug. by cbn [lty_rfn].
  Qed.

  Lemma lty_num_receipts_share_absorb {𝔄 𝔇} (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) α px e mm :
    pctx_cpos Ke →
    lty_num_receipts (SliceLty (pctx_plug Ke (ShrBlocked (OfTy ty) α))) e mm ≤
    lty_num_receipts (SliceAtLty (pctx_plug Ke (OfTy ty)) px (pctx_plug Ke (ShrBlocked (OfTy ty) α))) e mm.
  Proof.
    intros HK. cbn [lty_num_receipts].
    have H1 := lty_ncol_plug_cpos_eq Ke (ShrBlocked (OfTy ty) α) (OfTy ty) e mm HK.
    have H2 := lty_num_receipts_plug_cpos_ge Ke (ShrBlocked (OfTy ty) α) e mm HK.
    simpl in H1, H2. lia.
  Qed.

  (** ** The conversions *)

  (** At the whole referent of a unique borrow: the node in the compound body of the borrow. *)
  Lemma vplace_conv_slice_share_absorb_uniq {𝔄 𝔅 𝔇} `{!Sized 𝔄} `{!Sized 𝔇} (K: pctx (sliceₛ 𝔄) 𝔅) κ
      (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) α px c' :
    let lt := pctx_plug Ke (OfTy ty) in
    let lt' := pctx_plug Ke (ShrBlocked (OfTy ty) α) in
    pctx_uend K = Some κ → pctx_cpos Ke → lty_colok false lt' = true →
    inhabited (Copy ty) ∨ max_usize ≤ c' →
    vplace_conv_genmWIPX K (SliceAtLty lt px lt') (SliceLty lt')
      (λ _: unit, λ _ ζm, ζm) (λ _ _ _, True) (λ _ _ _ _, True)
      (λ _: plist (~~) [], True) (λ _ _ _, True) True α (α ⊑ ty_lft ty) c'.
  Proof.
    intros lt lt' Hu HK Hc Hcp. subst lt lt'.
    split; [first [apply hole_xokm_unseen|intros ?; apply hole_xokm_unseen|apply hole_xok_unseen]; exact (proj2 (pctx_uend_xseen K κ Hu))|].
    iIntros (Huk xl x ζm dh gh D tid lh tπh bkh G E _ _ ? HE ? Hdh ? Hvl Hpmv)
      "#LFT #PROPH #UNIQ _ #Incl #TIME _ #Gk G #⧖D £ ⧗ ⧗x H".
    have Huok := lty_hok_uend K κ _ Hu Huk.
    set ys := pctx_get K x. set q := pctx_vpath K.
    set X := SliceAtLty (pctx_plug Ke (OfTy ty)) px (pctx_plug Ke (ShrBlocked (OfTy ty) α)).
    set X' := SliceLty (pctx_plug Ke (ShrBlocked (OfTy ty) α)).
    have Hf : lty_fold X' = lty_fold X.
    { rewrite /X /X'. cbn [lty_fold]. f_equal. by apply lty_fold_plug_eq'. }
    have Hr : lty_rfn X' ys ζm q = lty_rfn X ys ζm q by apply lty_rfn_share_absorb.
    cbv beta.
    rewrite (pctx_kind_uniq K κ) // (pctx_uend_hinv K κ false Hu). cbn [hole_bown hole_ok].
    rewrite !ltype_own_gcp_uniq.
    have Hc1 : lty_is_cpd X by done. have Hn1 : lty_fatb X = false by done.
    rewrite ltype_own_cp_uniq_cpd //. iDestruct "H" as "[[_ C] U]".
    iAssert (G &&{↑NllftG}&&> @[κ ⊓ ty_lft (lty_fold X)])%I as "#Gk'".
    { iApply (guards_transitive with "Gk").
      iApply llftl_incl_glb; (iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|]);
        [by iApply pctx_ulft_uend|by iApply pctx_ulft_uend_fold]. }
    have ?: ↑NllftG ⊆ E. { trans lazyE; [apply lazyE_NllftG|set_solver]. }
    have ?: ↑Nllft ∪ ↑prophN ⊆ E. { trans lazyE; [rewrite /lazyE; solve_ndisj|set_solver]. }
    iMod (fractional.frac_split_guard_in_half NllftG G G with "G []")
      as (γh) "[H1 [H2 [#Gh #Back]]]"; [done|iApply guards_refl|].
    iAssert (fractional.half γh &&{↑NllftG}&&> @[κ])%I as "#Hκ".
    { iApply (guards_transitive with "Gh"). iApply (guards_transitive with "Gk'").
      iApply llftl_intersect_incl_l. }
    iAssert (fractional.half γh &&{↑NllftG}&&> @[ty_lft (lty_fold X)])%I as "#Hty".
    { iApply (guards_transitive with "Gh"). iApply (guards_transitive with "Gk'").
      iApply llftl_intersect_incl_r. }
    iAssert (fractional.half γh &&{↑NllftG}&&> @[α])%I as "#Hα".
    { iApply (guards_transitive with "Gh"). iApply (guards_transitive with "Gk").
      iApply llftl_intersect_incl_r. }
    iMod (cpd_rebody_gen κ (pctx_hξi K x) (lty_fold X) (lty_pat X) (ltype_obown true false false false X 0)
      (lty_rfn X ys ζm q) dh gh tid lh E (fractional.half γh) with "LFT PROPH UNIQ Hκ H1 C")
      as (κp x₀p bπ) "(%Hcm & #Mo & #Inclp & #Ok & Upd & Close)"; [done|].
    iDestruct (lc_split with "£") as "[£D £1]".
    iMod (lc_fupd_elim_later with "£1 Upd") as "Upd".
    iMod (guarded_upd_run with "Hty H2 Upd") as "(H2 & #⧖' & %tπ0 & _ & N)"; [set_solver|].
    rewrite utok_false. iCombine "N U" as "N". iEval (rewrite -ltype_obown_split) in "N".
    iDestruct (slice_share_absorb_split Ke ty α px false 0 ζm ys q tπ0 dh gh tid lh with "N")
      as "[%Hk0 (%ts & As & Cl)]"; [done|done|exact Hvl|].
    set f := λ (j: nat) (y: ~~𝔄), if decide (j = px_len px 0) then None else Some (j, y).
    iAssert ([∗ list] w ∈ omap id (imap f ys), (⌜ptr_valid_range (ts !!! w.1).1 (ty_bsize ty)⌝ ∗ bkfrz [] ty (ts !!! w.1).1 (pctx_get Ke w.2) (ts !!! w.1).2) ∗
      ▷^(pctx_mode Ke 0) ty.(ty_gho_own) (pctx_get Ke w.2) (pctx_depth Ke dh) gh tid)%I with "[As]" as "As".
    { iApply (big_sepL_omap_sel f (λ j y, if decide (j = px_len px 0) then emp else
        (⌜ptr_valid_range (ts !!! j).1 (ty_bsize ty)⌝ ∗ bkfrz [] ty (ts !!! j).1 (pctx_get Ke y) (ts !!! j).2) ∗ ▷^(pctx_mode Ke 0) ty.(ty_gho_own) (pctx_get Ke y) (pctx_depth Ke dh) gh tid)%I
        (λ w, (⌜ptr_valid_range (ts !!! w.1).1 (ty_bsize ty)⌝ ∗ bkfrz [] ty (ts !!! w.1).1 (pctx_get Ke w.2) (ts !!! w.1).2) ∗
          ▷^(pctx_mode Ke 0) ty.(ty_gho_own) (pctx_get Ke w.2) (pctx_depth Ke dh) gh tid)%I); [|iExact "As"].
      intros j y. rewrite /f. by case_decide. }
    iMod (share_list_pkg ty E α (omap id (imap f ys)) (λ w, pctx_get Ke w.2) (λ w, (ts !!! w.1).1)
      (λ w, (ts !!! w.1).2) (pctx_mode Ke 0) (pctx_depth Ke dh) gh tid (fractional.half γh) D c'
      with "LFT TIME ⧖D Incl Hα H2 [£D] ⧗x As") as "[H2 Ss]";
      [done|exact sized|exact (share_absorb_case ty c' _ ys (length_omap_imap_le f ys) (Hpmv (or_introl (mk_is_Some _ _ Hu))) Hcp)|
       rewrite (pctx_depth_sub Ke); lia| |].
    { iApply (lc_weaken with "£D"). rewrite (pctx_depth_sub Ke). lia. }
    iAssert ([∗ list] j ↦ y ∈ ys, if decide (j = px_len px 0) then emp else
      shr_blocked_owned_bb [] (pctx_mode Ke 0) ty α (PlaceIn (pctx_get Ke y)) (λ _, (ts !!! j).2) (pctx_depth Ke dh) gh tid (ts !!! j).1)%I
      with "[Ss]" as "Ss".
    { iApply (big_sepL_omap_sel f (λ j y, if decide (j = px_len px 0) then emp else
        shr_blocked_owned_bb [] (pctx_mode Ke 0) ty α (PlaceIn (pctx_get Ke y)) (λ _, (ts !!! j).2) (pctx_depth Ke dh) gh tid (ts !!! j).1)%I
        (λ w, shr_blocked_owned_bb [] (pctx_mode Ke 0) ty α (PlaceIn (pctx_get Ke w.2)) (λ _, (ts !!! w.1).2) (pctx_depth Ke dh) gh tid
          (ts !!! w.1).1)%I); [|iExact "Ss"].
      intros j y. rewrite /f. by case_decide. }
    iDestruct ("Cl" with "Ss") as "N".
    iDestruct (ltype_obown_split with "N") as "[N U]".
    iAssert (prfn_mobs (lty_rfn X' ys ζm q)) as "#Mo'"; [by rewrite Hr|].
    iMod (ltype_bown_obs_keep X' URoot false with "Mo' N") as "(#Ob & %Hbd & N)";
      [done|by apply lty_uok_bok|apply lty_rok_rfn|].
    iAssert (▷ pat_ok κp (lty_pat X'))%I as "#Ok'".
    { iNext. rewrite /pat_ok. iApply big_sepL_intro. iIntros "!>" (i β Hi).
      apply elem_of_list_lookup_2 in Hi.
      have Hs : pat_blk_lfts (lty_pat X') ⊆ pat_blk_lfts (lty_pat X) by apply pat_blk_absorb.
      apply Hs, elem_of_list_lookup in Hi as [i' Hi']. by iApply (big_sepL_lookup with "Ok"). }
    iMod ("Close" $! (ltype_obown true false false false X' 0) (lty_pat X') (lty_rfn X' ys ζm q) dh gh []
      1%Qp (utok false X' (lty_pat X'))%I with "[%] [%] [] [] [N U]") as "(C' & H1 & U)".
    { intros ζl Hrs. by rewrite app_nil_r Hr. }
    { by rewrite !lty_rfn_pmeta. }
    { iApply proph_obs_true=> π. by rewrite Hr. }
    { done. }
    { iIntros "_ !>". iExists tπ0. iSplitR; [iExact "Ob"|]. iSplit; [done|]. iSplitR; [iExact "Ok'"|].
      iSplitL "N"; [|iExact "U"]. iNext.
      iEval (rewrite -Hf). iApply (cpd_contents_eager with "LFT PROPH UNIQ Ok' ⧖' Ob N"); [done|].
      right. split_and!; [exact Huok|done|]. rewrite Hf. destruct Hcm as (Hcm1 & Hcm2).
      split; [by rewrite -Hcm1 !lty_rfn_pmeta|done]. }
    iMod (fupd_mask_mono with "(Back H1 H2)") as "G"; [done|].
    iModIntro. iSplit; [done|]. iExists (), [], 1%Qp, tπh. iSplit; [done|].
    iSplitR; [iApply proph_obs_true=> π; by rewrite Hr|].
    iSplit; [iPureIntro; intros ζl Hrs; by rewrite app_nil_r Hr|].
    iSplit; [done|]. iSplitR; [done|]. iIntros "_ !>". iFrame "G".
    iSplitL; [|by iApply proph_obs_true].
    rewrite ltype_own_cp_uniq_cpd //. iEval (rewrite -Hf) in "C'". iFrame "C' U".
    iPureIntro. by apply lty_feq_ufeq, (lty_uok_feq _ URoot).
  Qed.

  (** In [Owned] mode at the end of the allocation ([pctx_ltail K]): the node at the hole. *)
  Lemma vplace_conv_slice_share_absorb_own {𝔄 𝔅 𝔇} `{!Sized 𝔄} `{!Sized 𝔇} (K: pctx (sliceₛ 𝔄) 𝔅)
      `{!PctxVRoot K} (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) α px c' :
    let lt := pctx_plug Ke (OfTy ty) in
    let lt' := pctx_plug Ke (ShrBlocked (OfTy ty) α) in
    pctx_ltail K = true → pctx_cpos Ke → lty_colok false lt' = true →
    inhabited (Copy ty) ∨ max_usize ≤ c' →
    vplace_conv_genmWIPX K (SliceAtLty lt px lt') (SliceLty lt')
      (λ _: unit, λ _ ζm, ζm) (λ _ _ _, True) (λ _ _ _ _, True)
      (λ _: plist (~~) [], True) (λ _ _ _, True) True α (α ⊑ ty_lft ty) c'.
  Proof.
    intros lt lt' Htl HK Hc Hcp. subst lt lt'.
    split; [first [apply hole_xokm_unseen|intros ?; apply hole_xokm_unseen|apply hole_xok_unseen]; exact (pctx_ltail_xseen K Htl)|].
    iIntros (Huk xl x ζm dh gh D tid lh tπh bkh G E _ _ ? HE Hdl [Hdh Hgh] Hvf Hvl Hpmv)
      "#LFT #PROPH #UNIQ _ #Incl #TIME _ #Gk G #⧖D £ ⧗ ⧗x H".
    have Hu := pctx_ltail_uend K Htl.
    have Hvt : pctx_vfat K = true by apply pctx_ltail_vfat.
    set ys := pctx_get K x. set q := pctx_vpath K.
    set X := SliceAtLty (pctx_plug Ke (OfTy ty)) px (pctx_plug Ke (ShrBlocked (OfTy ty) α)).
    set X' := SliceLty (pctx_plug Ke (ShrBlocked (OfTy ty) α)).
    set m := pctx_hmode K 0.
    have Hm : m ≤ D by have := pctx_hmode_le K 0; lia.
    have Hr : lty_rfn X' ys ζm q = lty_rfn X ys ζm q by apply lty_rfn_share_absorb.
    cbv beta.
    rewrite (pctx_kind_owned K) //. cbn [hole_bown hole_ok]. rewrite Hvt. rewrite Hvt in Hvf.
    rewrite (Hvf I).
    rewrite (ltype_bown_nonleaf false X) // (ltype_bown_nonleaf false X') //.
    iDestruct (slice_share_absorb_split Ke ty α px false m ζm ys q tπh dh gh tid lh with "H")
      as "[%Hk0 (%ts & As & Cl)]"; [done|done|exact Hvl|].
    iAssert (G &&{↑NllftG}&&> @[α])%I as "#Gα".
    { iApply (guards_transitive with "Gk"). iApply llftl_intersect_incl_r. }
    (* The credits: [m] for the laters of the ghost ownership, a batch for the share. *)
    iDestruct (lc_weaken m with "£") as "£m"; [lia|].
    iDestruct (cumulative_time_receipt_mono 1 with "⧗") as "⧗"; [lia|].
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗ ⧖D") as "[_ £a]"; [solve_ndisj|].
    iDestruct (lc_weaken dh with "£a") as "£d"; [rewrite /advance_credits; nia|].
    set f := λ (j: nat) (y: ~~𝔄), if decide (j = px_len px 0) then None else Some (j, y).
    iAssert ([∗ list] w ∈ omap id (imap f ys), (⌜ptr_valid_range (ts !!! w.1).1 (ty_bsize ty)⌝ ∗ bkfrz [] ty (ts !!! w.1).1 (pctx_get Ke w.2) (ts !!! w.1).2) ∗
      ▷^(pctx_mode Ke m) ty.(ty_gho_own) (pctx_get Ke w.2) (pctx_depth Ke dh) gh tid)%I with "[As]" as "As".
    { iApply (big_sepL_omap_sel f (λ j y, if decide (j = px_len px 0) then emp else
        (⌜ptr_valid_range (ts !!! j).1 (ty_bsize ty)⌝ ∗ bkfrz [] ty (ts !!! j).1 (pctx_get Ke y) (ts !!! j).2) ∗ ▷^(pctx_mode Ke m) ty.(ty_gho_own) (pctx_get Ke y) (pctx_depth Ke dh) gh tid)%I
        (λ w, (⌜ptr_valid_range (ts !!! w.1).1 (ty_bsize ty)⌝ ∗ bkfrz [] ty (ts !!! w.1).1 (pctx_get Ke w.2) (ts !!! w.1).2) ∗
          ▷^(pctx_mode Ke m) ty.(ty_gho_own) (pctx_get Ke w.2) (pctx_depth Ke dh) gh tid)%I); [|iExact "As"].
      intros j y. rewrite /f. by case_decide. }
    iMod (share_list_pkg ty E α (omap id (imap f ys)) (λ w, pctx_get Ke w.2) (λ w, (ts !!! w.1).1)
      (λ w, (ts !!! w.1).2) (pctx_mode Ke m) (pctx_depth Ke dh) gh tid G D c'
      with "LFT TIME ⧖D Incl Gα G [£m £d] ⧗x As") as "[G Ss]";
      [done|exact sized|exact (share_absorb_case ty c' _ ys (length_omap_imap_le f ys) (Hpmv (or_intror Htl)) Hcp)|
       rewrite (pctx_mode_add Ke m) (pctx_depth_sub Ke); lia| |].
    { iAssert (£(m + dh))%I with "[£m £d]" as "£md"; [iApply lc_split; iFrame|].
      iApply (lc_weaken with "£md"). rewrite (pctx_mode_add Ke m) (pctx_depth_sub Ke). lia. }
    iAssert ([∗ list] j ↦ y ∈ ys, if decide (j = px_len px 0) then emp else
      shr_blocked_owned_bb [] (pctx_mode Ke m) ty α (PlaceIn (pctx_get Ke y)) (λ _, (ts !!! j).2) (pctx_depth Ke dh) gh tid (ts !!! j).1)%I
      with "[Ss]" as "Ss".
    { iApply (big_sepL_omap_sel f (λ j y, if decide (j = px_len px 0) then emp else
        shr_blocked_owned_bb [] (pctx_mode Ke m) ty α (PlaceIn (pctx_get Ke y)) (λ _, (ts !!! j).2) (pctx_depth Ke dh) gh tid (ts !!! j).1)%I
        (λ w, shr_blocked_owned_bb [] (pctx_mode Ke m) ty α (PlaceIn (pctx_get Ke w.2)) (λ _, (ts !!! w.1).2) (pctx_depth Ke dh) gh tid
          (ts !!! w.1).1)%I); [|iExact "Ss"].
      intros j y. rewrite /f. by case_decide. }
    iDestruct ("Cl" with "Ss") as "N".
    iModIntro. iSplit; [done|]. iExists (), [], 1%Qp, tπh. iSplit; [done|].
    iSplitR; [iApply proph_obs_true=> π; by rewrite Hr|].
    iSplit; [iPureIntro; intros ζl Hrs; by rewrite app_nil_r Hr|].
    iSplit; [iPureIntro; rewrite Hr; split; [apply hole_cond_same|left; by apply pctx_ltail_uexcl]|].
    iSplitR; [done|]. iIntros "_ !>". iFrame "G N". by iApply proph_obs_true.
  Qed.

  (** ** The rule *)

  (** The share-absorb with [c'] packages for the shares of the other elements: none for a [Copy]
      leaf type, one per element otherwise ([max_usize] of them). *)
  Lemma ghost_vplace_slice_share_absorb_pkg {𝔄 𝔅 𝔇} `{!Sized 𝔄} `{!Sized 𝔇} E L p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Ke: pctx 𝔇 𝔄) (ty: type 𝔇)
      κ px c' :
    let lt := pctx_plug Ke (OfTy ty) in
    let lt' := pctx_plug Ke (ShrBlocked (OfTy ty) κ) in
    pctx_cpos Ke → lty_colok false lt = true → pctx_hnsl K →
    is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    elctx_sat E L (ty_outlives_E ty κ) → lctx_lft_alive E L (pctx_lft K) → lctx_lft_alive E L κ →
    inhabited (Copy ty) ∨ max_usize ≤ c' →
    vplace_ghost E L p (pctx_plug K (SliceAtLty lt px lt')) +[] (pctx_plug K (SliceLty lt')) +[] (0 + c' + 2)
      (λ post '-[a], post -[a]).
  Proof.
    intros lt lt' HK Hc Hh Hfat Out Alv Alvκ Hcp.
    have Hc' : lty_colok false lt' = true by eapply lty_colok_plug_cpos.
    eapply vplace_ghost_tr; [|apply (vplace_ghost_change_genmWIPX E L p K (SliceAtLty lt px lt')
      (SliceLty lt') +[] +[] -[] (λ _: unit, λ _ ζm, ζm) (λ _ _ _, True) (λ _ _ _ _, True)
      (λ _, True) (λ _ _ _, True) True 0 κ (κ ⊑ ty_lft ty)%I c')].
    - intros post [a []] mask π Hpost. split; [done|]. intros _ [] _ _. by destruct a.
    - iIntros "L E". iDestruct (Out with "L E") as "#Out". iModIntro.
      by iApply elctx_interp_ty_outlives_E.
    - exact Alv.
    - exact Alvκ.
    - cbn [lty_fold]. f_equal. by apply lty_fold_plug_eq'.
    - done.
    - rewrite Nat.add_0_r. by apply lty_num_receipts_share_absorb.
    - apply lty_blk_ok_absorb.
    - done.
    - intros _ _. apply lty_wf_to_all=> s. by apply lty_wfg_slice_absorb.
    - done.
    - by iIntros.
    - destruct Hfat as [[κ0 Hu]|Ht].
      + by apply (vplace_conv_slice_share_absorb_uniq K κ0).
      + by apply vplace_conv_slice_share_absorb_own.
    - by iIntros.
  Qed.

  (** The share-absorb: the focused element [k] has a leaf shared at [κ] at the position [Ke];
      the same leaf of every other element is shared at [κ] too, so the place becomes the uniform
      slice place of the shared-blocked elements. The value, the refinement and the blocking map
      do not change. At the whole referent of a unique borrow or at the end of the allocation (an
      unsized hole is always at such a position); the leaf type is [Copy], included in [κ] (as for
      the share of a leaf), and [κ] is alive. *)
  Lemma ghost_vplace_slice_share_absorb {𝔄 𝔅 𝔇} `{!Sized 𝔄} `{!Sized 𝔇} E L p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) `{!Copy ty}
      κ px :
    let lt := pctx_plug Ke (OfTy ty) in
    let lt' := pctx_plug Ke (ShrBlocked (OfTy ty) κ) in
    pctx_cpos Ke → lty_colok false lt = true → pctx_hnsl K →
    is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    elctx_sat E L (ty_outlives_E ty κ) → lctx_lft_alive E L (pctx_lft K) → lctx_lft_alive E L κ →
    vplace_ghost E L p (pctx_plug K (SliceAtLty lt px lt')) +[] (pctx_plug K (SliceLty lt')) +[] 2
      (λ post '-[a], post -[a]).
  Proof.
    intros. apply (ghost_vplace_slice_share_absorb_pkg E L p K Ke ty κ px 0); try done.
    left. by constructor.
  Qed.

  Lemma type_vplace_slice_share_absorb_instr {𝔄 𝔅 𝔇} `{!Sized 𝔄} `{!Sized 𝔇} E L I p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) `{!Copy ty}
      κ px :
    let lt := pctx_plug Ke (OfTy ty) in
    let lt' := pctx_plug Ke (ShrBlocked (OfTy ty) κ) in
    pctx_cpos Ke → lty_colok false lt = true → pctx_hnsl K →
    is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    elctx_sat E L (ty_outlives_E ty κ) → lctx_lft_alive E L (pctx_lft K) → lctx_lft_alive E L κ →
    typed_instr E L I +[p ◁ₗ pctx_plug K (SliceAtLty lt px lt')] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (SliceLty lt')]) (λ post '-[a], post -[a]).
  Proof. intros. apply typed_instr_of_ghost2. by apply ghost_vplace_slice_share_absorb. Qed.

  (** The share-absorb of a leaf of any type: the leaf of each other element is shared with the
      credits of one package, minted by the [Skip]s of the rule: [max_usize] of them, as a slice
      has at most [max_usize] elements. *)
  Lemma type_vplace_slice_share_absorb_gen_instr {𝔄 𝔅 𝔇} `{!Sized 𝔄} `{!Sized 𝔇} E L I p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) κ px :
    let lt := pctx_plug Ke (OfTy ty) in
    let lt' := pctx_plug Ke (ShrBlocked (OfTy ty) κ) in
    pctx_cpos Ke → lty_colok false lt = true → pctx_hnsl K →
    is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    elctx_sat E L (ty_outlives_E ty κ) → lctx_lft_alive E L (pctx_lft K) → lctx_lft_alive E L κ →
    typed_instr E L I +[p ◁ₗ pctx_plug K (SliceAtLty lt px lt')] (skips max_usize (Seq Skip Skip))
      (const +[p ◁ₗ pctx_plug K (SliceLty lt')]) (λ post '-[a], post -[a]).
  Proof.
    intros. apply typed_instr_of_ghost_skips.
    apply (ghost_vplace_slice_share_absorb_pkg E L p K Ke ty κ px max_usize); try done. by right.
  Qed.

End share_absorb.
