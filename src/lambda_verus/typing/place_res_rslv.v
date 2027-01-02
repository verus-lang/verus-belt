(** * Resolving an owned place to a readable state

  [lty_res E L lt lt' k Φ]: the [Owned m] interpretation of [lt] is resolved, with [k]
  batches of later credits (one per program step, [ctask]), to the readable place type
  [lt'] (at the same value and blocking map), learning [Φ]. Instances per constructor
  (the mappings [R] and [S_κ] of the design):
  - [lty_res_ofty]: a leaf [OfTy ty] becomes [OfRes ty], with [Φ] from [resolve_keep]
    (for any type, with nothing learnt, by [resolve_keep_just]);
  - [lty_res_struct]: structural;
  - [lty_res_uniq_leaf], [lty_res_uniq_shr], [lty_res_uniq_cpd]: an unfolded unique borrow
    [UniqLty lt κ] (whose referent is a leaf, a shared reference [ShrLty], resolved as the
    leaf of its folded type, or compound) becomes [ResUniqLty lt κ]: its prophecy variable
    is resolved to the denotation of its referent (the final values of the reborrows at the
    blocked leaves, through the reservation; the current values at the unblocked leaves,
    whose prophecy tokens are guarded by their sharing at [κ]), and the referent is shared
    at [κ] into its view ([lty_share_view]).

  The root of a place rooted at a value is resolved by [vroot_res] (a unique borrow value),
  with the rule [type_resolve_vroot_instr]. The rule [type_resolve_place_instr] resolves the
  sub-place at the hole of any context whose path is owned, or which is in the contents of an
  opened node below the innermost unique borrow ([PctxMovable]), in [S k] program steps
  ([skipn (S k)]). See [design_docs/verus-belt-phase3-design.md], section "Resolve to a
  readable state". *)

From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From lrust.lang Require Import proofmode.
From lrust.util Require Import update.
From lrust.typing Require Export type ltype lpath pctx_acc vplace place_own shr_bor.
From lrust.typing Require Import type_context programs lft_contexts uniq_util uniq_bor own bytes_layout value_ctx unit freeable_util sum place_shr place_resolve place_puniq place_sum place_pshr place_res place_res_view pctx_tree.
From lrust.util Require Import proph_bor.
From lrust.prophecy Require Import pbrel.
From lrust.lifetime Require Import lifetime_full guarded_bor.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅: syn_type.

(** * Resolving a reserved prophetic borrow by sharing its contents *)

Section resolve_share_rsv.
  Context `{!typeG Σ}.

  (** As [proph_idx_bor_gen_resolve_share], for a reserved observer: the prophecy
      variable is resolved to a prophecy [uπ] chosen when the body is opened ([Pin]; e.g. the
      denotation of a compound place with the byte state of its contents), with a property
      [Ψ]; [uπ] may depend on the reserved [ζl] and on [ηl], whose tokens are guarded by the
      sharing of the contents ([Share]). *)
  Lemma proph_idx_bor_gen_resolve_share_rsv E κ κs ξ x idx ζl
      (P: pv_val ξ → pv_proph ξ → iProp Σ) (Ψ: pv_proph ξ → Prop) (P0: pv_proph ξ → iProp Σ)
      (S: iProp Σ) G n :
    Timeless G → ↑Nllft ∪ ↑prophN ∪ ↑uniqN ∪ ↑gmbN ⊆ E →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[κ ⊓ κs]) -∗
    (∀ wπ, ⟨π, pc_cstr x (wπ π)⟩ -∗ ▷ P x wπ -∗
       ◇ ∃ uπ, ⌜Ψ uπ⌝ ∗ ⟨π, pc_cstr x (uπ π)⟩ ∗ ▷ P0 uπ ∗ ▷ (P0 uπ -∗ P x uπ)) -∗
    (∀ uπ (H: iProp Σ), ⌜Ψ uπ⌝ -∗ ⌜Timeless H⌝ -∗ (H &&{↑NllftG}&&> @[κ ⊓ κs]) -∗ H -∗
       &{κ} (P0 uπ) ={E}=∗
       H ∗ S ∗ £ n ∗ ∃ wπ ηl, ⌜wπ ./ ζl ++ ηl⌝ ∗ ⟨π, uπ π = wπ π⟩ ∗
         (∀ η, ⌜η ∈ ηl⌝ -∗ (H &&{↑NllftG; n}&&> 1:[η]))) -∗
    G -∗ proph_bor_tok_rsv ξ x idx ζl -∗ proph_idx_bor_gen κ ξ idx P ={E}=∗
      ∃ uπ, ⌜Ψ uπ⌝ ∗ ⟨π, π ξ = uπ π⟩ ∗ G ∗ S.
  Proof.
    iIntros (Ti ?) "#LFT #PROPH #UNIQ #Gks Pin Share G Tok #IBor".
    iAssert (G &&{↑NllftG}&&> @[κ])%I as "#Gk".
    { iApply (guards_transitive with "Gks"). iApply llftl_intersect_incl_l. }
    rewrite proph_bor_tok_rsv_unfold. iDestruct "Tok" as "[Vo Tok]".
    iDestruct (llftl_bor_idx_to_full with "IBor Tok") as "Bor".
    iMod (llftl_bor_acc_guarded with "LFT Bor Gk G") as "[Body Back]"; [solve_ndisj|].
    iMod (bi.later_exist_except_0 with "Body") as (x') "Body".
    iMod (bi.later_exist_except_0 with "Body") as (wπ) "(Pc & P)".
    iMod (uniq_rsv_strip_later with "Vo Pc") as "(<- & Vo & Pc)".
    iDestruct (proph_ctrl_cstr with "Pc") as "(Pc & _ & #Ow)".
    iMod ("Pin" with "Ow P") as (uπ HΨ) "(#Ou & P0 & Inv)".
    iMod (uniq_rsv_update ξ ζl x uπ with "UNIQ [] Vo Pc") as "[Vo Pc]";
      [pose proof (nclose_subseteq Nllft 0); solve_ndisj|by iApply (pc_upd_obs with "Ou")|].
    iMod (fupd_mask_subseteq (↑Nllft)) as "Upd"; [solve_ndisj|].
    iMod ("Back" $! (.PC[ξ] x uπ ∗ P0 uπ)%I with "[Pc P0 Inv]") as "[Bor G]".
    { iSplitR "Pc P0"; [|iNext; iFrame]. iNext. iIntros "[Pc P0]". iModIntro. iNext.
      iExists x, uπ. iFrame. by iApply "Inv". }
    iMod "Upd" as "_".
    iMod (llftl_sep_split with "LFT Bor") as "[PcBor PBor]"; [solve_ndisj|].
    iMod (fractional.frac_split_guard_in_half with "G Gks") as (γ) "[H1 [H2 [#Ghs #Halfback]]]".
    { solve_ndisj. }
    iAssert (fractional.half γ &&{↑NllftG}&&> @[κ])%I as "#Gh".
    { iApply (guards_transitive with "Ghs"). iApply llftl_intersect_incl_l. }
    iMod ("Share" $! uπ with "[//] [%] Ghs H1 PBor") as "(H1 & $ & £ & %wπ' & %ηl & %Hdep & #Ow' & #Deps)";
      [apply _|].
    iMod (llftl_bor_acc_guarded with "LFT PcBor Gh H2") as "[Pc Back]"; [solve_ndisj|].
    iMod (uniq_rsv_strip_later with "Vo Pc") as "(_ & Vo & Pc)".
    iMod (uniq_resolve_reserved_guarded with "Ow' Deps UNIQ PROPH Vo Pc H1") as "X";
      [pose proof (nclose_subseteq Nllft 0); solve_ndisj|done|].
    iMod (lc_fupd_elim_laterN with "£ X") as "X". iMod "X" as "(Obs & Pc & H1)".
    iMod (fupd_mask_subseteq (↑Nllft)) as "Upd"; [solve_ndisj|].
    iMod ("Back" $! (.PC[ξ] x uπ)%I with "[Pc]") as "[_ H2]".
    { iSplitR "Pc"; [|by iNext]. iIntros "!> Pc". by iModIntro. }
    iMod "Upd" as "_".
    iMod (fupd_mask_mono with "(Halfback H1 H2)") as "$"; [solve_ndisj|].
    iModIntro. iExists uπ. by iFrame "Obs".
  Qed.
End resolve_share_rsv.

(** * The resolution judgement *)

(* A record (not a conjunction), so that unification never unfolds it: e.g. applying
   [lty_res_struct] (of [k1 + k2] steps) to a goal of [2] steps fails at once. *)
Record lty_res `{!typeG Σ} {𝔄} (E: elctx) (L: llctx) (lt lt': lty 𝔄) (k: nat)
    (Φ: ~~𝔄 → blk_map → lpath → proph_asn → Prop) : Prop := LtyRes {
  (* The new place has the folded type, the refinement, and (at most) the blocked lifetimes
     and the lifetimes kept alive by opened nodes of the old one. *)
  lty_res_fold : lty_fold lt' = lty_fold lt;
  lty_res_rfn : ∀ x ζm q, lty_rfn lt' x ζm q = lty_rfn lt x ζm q;
  lty_res_pat : pat_blk_lfts (lty_pat lt') ⊆ pat_blk_lfts (lty_pat lt) ∧
    pat_okeys (lty_pat lt') ⊆ pat_okeys (lty_pat lt);
  lty_res_nrc : lty_num_receipts lt' = lty_num_receipts lt;
  (* The exclusive bytes are kept, at every value (the frame of the hole may see them,
     [hole_xok]). *)
  lty_res_excl : lty_vxeq lt lt';
  (* At a fat position ([v], then at the backend [[]]) or not, at a byte tree and at any
     backend [bk]; the new place is at a byte tree with the same bytes and marks, at [bk]. *)
  (* The place is well-formed at a position outside the views of shared references. *)
  lty_res_upd : ∀ bk (v iv: bool) G m x ζm q tπ d g D tid l s, (v → bk = []) →
    wp_view s = false → lty_wfg s lt → Timeless G → m + d ≤ D → g ≤ D →
    ⊢ llft_ctx -∗ lcnt_ctx -∗ proph_ctx -∗ uniq_ctx -∗ time_ctx -∗ elctx_interp E -∗
      (G &&{↑NllftG}&&> llctx_interp L) -∗ G -∗ ⧖D -∗
      ltype_obownb bk false false v iv lt m (lty_pat lt) (lty_rfn lt x ζm q) tπ d g tid l -∗
      ctask (advance_credits D) k
        (⟨π, Φ x ζm q π⟩ ∗ G ∗ ∃ tπ', ⌜∀ π, bt_bytes (tπ' π) = bt_bytes (tπ π)⌝ ∗
          ⌜∀ π, bt_marks (tπ' π) = bt_marks (tπ π)⌝ ∗
          ltype_obownb bk false false v iv lt' m (lty_pat lt') (lty_rfn lt' x ζm q) tπ' d g tid l)
}.

Section lty_res.
  Context `{!typeG Σ}.

  Lemma lty_res_impl {𝔄} E L (lt lt': lty 𝔄) k Φ Φ' :
    lty_res E L lt lt' k Φ → (∀ x ζm q π, Φ x ζm q π → Φ' x ζm q π) →
    lty_res E L lt lt' k Φ'.
  Proof.
    intros [Hf Hr Hp Hn Hx Rslv] Himp. split; [done..|].
    iIntros (bk v iv G m x ζm q tπ d g D tid l s ??????) "LFT LCNT PROPH UNIQ TIME E L G ⧖ Own".
    iDestruct (Rslv with "LFT LCNT PROPH UNIQ TIME E L G ⧖ Own") as "T"; [done..|].
    iApply (ctask_mono with "[] T"). iIntros "(Obs & $ & $) !>".
    iApply (proph_obs_impl with "Obs"). apply Himp.
  Qed.

  (** A leaf is resolved by [resolve_keep] of its type. *)
  Lemma lty_res_ofty {𝔄} `{!Sized 𝔄} E L (ty: type 𝔄) Φ :
    resolve_keep E L ty Φ → lty_res E L (OfTy ty) (OfRes ty) 1 (λ x _ _, Φ x).
  Proof.
    intros Rslv. split; [done|done|done|done|vxeq_solve|].
    iIntros (bk v iv G m x ζm q tπ d g D tid l s Hvb _ _ ? Hd Hg) "LFT LCNT PROPH UNIQ TIME E L G _ Own".
    rewrite ltype_obownb_unfat; [|done]. cbn [ltype_obownb lty_rfn lty_pat bleaf leaf_bownb ofty_rel_bb].
    iDestruct "Own" as (bπ Hbπ x' fbs ->) "(%Hfbs & Pt & Gho)". iModIntro. iIntros "£".
    iDestruct (lc_weaken (m + d * (g + 1)) with "£") as "[£m £r]";
      [rewrite /advance_credits; nia|].
    iMod (lc_fupd_elim_laterN with "£m Gho") as "Gho".
    iMod (Rslv _ ⊤ with "LFT LCNT PROPH UNIQ TIME E L G Gho") as "Upd"; [solve_ndisj|].
    iMod (lc_step_fupdN_elim_later with "£r Upd") as ">(Obs & $ & Res)".
    iModIntro. iFrame "Obs". iExists tπ. iSplit; [done|]. iSplit; [done|].
    cbn [ltype_obownb res_bleafb]. iExists x, fbs. iSplit; [done|].
    iSplit; [iPureIntro; intros π; by rewrite Hbπ Hfbs|]. iFrame "Pt".
    iApply bi.laterN_intro. iExists d, g. by iFrame.
  Qed.

  (** The resolution of the fields of a struct, field by field. *)
  Inductive fields_res (E: elctx) (L: llctx) : ∀ {𝔄l}, hlist lty 𝔄l → hlist lty 𝔄l → nat →
      hlist (λ 𝔄, ~~𝔄 → blk_map → lpath → proph_asn → Prop) 𝔄l → Prop :=
  | fields_res_nil : fields_res E L +[] +[] 0 +[]
  | fields_res_cons {𝔄 𝔄l} (lt lt': lty 𝔄) (lts lts': hlist lty 𝔄l) k ks Φ Φl :
      lty_res E L lt lt' k Φ → fields_res E L lts lts' ks Φl →
      fields_res E L (lt +:: lts) (lt' +:: lts') (k + ks) (Φ +:: Φl).

  (** The property of the fields (field [j] at the path [fcode j ++ q]). *)
  Fixpoint fields_res_pred {𝔄l} (Φl: hlist (λ 𝔄, ~~𝔄 → blk_map → lpath → proph_asn → Prop) 𝔄l) :
      plist (~~) 𝔄l → blk_map → lpath → nat → proph_asn → Prop :=
    match Φl with
    | +[] => λ _ _ _ _ _, True
    | Φ +:: Φl' => λ xs ζm q j π, Φ (phd xs) ζm (fcode j ++ q) π ∧ fields_res_pred Φl' (ptl xs) ζm q (S j) π
    end.

  Local Lemma fields_res_nrc E L {𝔄l} (lts lts': hlist lty 𝔄l) k Φl e mm :
    fields_res E L lts lts' k Φl →
    hsum (λ _ lt, lty_num_receipts lt e mm) lts' = hsum (λ _ lt, lty_num_receipts lt e mm) lts.
  Proof. induction 1 as [|?????????? [_ _ _ Hn _ _] _ IH]; [done|]. by rewrite /= Hn IH. Qed.

  Local Lemma fields_res_fold E L {𝔄l} (lts lts': hlist lty 𝔄l) k Φl :
    fields_res E L lts lts' k Φl →
    hmap (λ _ lt, lty_fold lt) lts' = hmap (λ _ lt, lty_fold lt) lts.
  Proof. induction 1 as [|?????????? [Hf _ _ _ _ _] _ IH]; [done|]. by rewrite /= Hf IH. Qed.

  Local Lemma fields_res_rfn E L {𝔄l} (lts lts': hlist lty 𝔄l) k Φl ζm q j xs :
    fields_res E L lts lts' k Φl → fields_rfn ζm q lts' j xs = fields_rfn ζm q lts j xs.
  Proof.
    intros Hall. induction Hall as [|𝔄 𝔄l lt lt' lts lts' k ks Φ Φl [_ Hr _ _ _ _] _ IH] in j, xs |- *;
      [done|].
    destruct xs as [x xs]. by rewrite !fields_rfn_cons Hr IH.
  Qed.

  Local Lemma fields_res_pat E L {𝔄l} (lts lts': hlist lty 𝔄l) k Φl :
    fields_res E L lts lts' k Φl →
    pat_blk_lfts (PatStruct (hcmap (λ _ lt, lty_pat lt) lts')) ⊆
      pat_blk_lfts (PatStruct (hcmap (λ _ lt, lty_pat lt) lts)) ∧
    pat_okeys (PatStruct (hcmap (λ _ lt, lty_pat lt) lts')) ⊆
      pat_okeys (PatStruct (hcmap (λ _ lt, lty_pat lt) lts)).
  Proof.
    rewrite !pat_blk_lfts_struct !pat_okeys_struct.
    induction 1 as [|?????????? [_ _ [Hp1 Hp2] _ _ _] _ [IH1 IH2]]; [done|]. simpl.
    split; set_solver.
  Qed.

  Local Lemma fields_res_excl E L {𝔄l} (lts lts': hlist lty 𝔄l) k Φl :
    fields_res E L lts lts' k Φl →
    hcmap (λ _ lt, lty_excl lt) lts' = hcmap (λ _ lt, lty_excl lt) lts.
  Proof.
    induction 1 as [|?????????? [_ _ _ _ [Hx _] _] _ IH]; [done|].
    have Hx0 := equal_f Hx None. rewrite /lty_xexcl in Hx0. by rewrite /= Hx0 IH.
  Qed.

  Local Lemma fields_res_vexcl E L {𝔄l} (lts lts': hlist lty 𝔄l) k Φl s u ζm q j x :
    fields_res E L lts lts' k Φl → ltys_wfg s u lts →
    hvexcl lts' (fields_rfn ζm q lts' j x) = hvexcl lts (fields_rfn ζm q lts j x).
  Proof.
    intros H. revert j x. induction H as [|?????????? [_ _ _ _ [_ Hx] _] _ IH]; intros j x Hw; [done|].
    destruct Hw as [Hw1 Hw]. rewrite !fields_rfn_cons !hvexcl_cons.
    f_equal; [apply Hx; by eexists|by apply IH].
  Qed.

  Local Lemma fields_res_upd {iv: bool} E L {𝔄l} (lts lts': hlist lty 𝔄l) k Φl bk G m xs ζm q j offsets tπs
      d g D tid l s u :
    fields_res E L lts lts' k Φl → wp_view s = false → ltys_wfg s u lts →
    Timeless G → m + d ≤ D → g ≤ D →
    ⊢ llft_ctx -∗ lcnt_ctx -∗ proph_ctx -∗ uniq_ctx -∗ time_ctx -∗ elctx_interp E -∗
      (G &&{↑NllftG}&&> llctx_interp L) -∗ G -∗ ⧖D -∗
      fields_bnode offsets (hmap (λ _ lt, ltype_obownb bk false false false iv lt m) lts)
        (hcmap (λ _ lt, lty_pat lt) lts) (fields_rfn ζm q lts j xs) tπs d g tid l -∗
      ctask (advance_credits D) k
        (⟨π, fields_res_pred Φl xs ζm q j π⟩ ∗ G ∗ ∃ tπs',
         ⌜∀ π, bt_bytes <$> ((λ t, t π) <$> tπs') = bt_bytes <$> ((λ t, t π) <$> tπs)⌝ ∗
         ⌜∀ π, bt_marks <$> ((λ t, t π) <$> tπs') = bt_marks <$> ((λ t, t π) <$> tπs)⌝ ∗
         fields_bnode offsets (hmap (λ _ lt, ltype_obownb bk false false false iv lt m) lts')
           (hcmap (λ _ lt, lty_pat lt) lts') (fields_rfn ζm q lts' j xs) tπs' d g tid l).
  Proof.
    intros Hall Hv. induction Hall as [|𝔄 𝔄l lt lt' lts lts' k ks Φ Φl [_ _ _ Hn _ Rslv] _ IH]
      in iv, G, xs, j, offsets, tπs |- *; intros Hw ???.
    - iIntros "_ _ _ _ _ _ _ $ _ %Ht /=". iModIntro. iSplit; [by iApply proph_obs_true|].
      iExists []. subst. by iPureIntro.
    - destruct offsets as [|o offsets]; [by iIntros "_ _ _ _ _ _ _ _ _ []"|].
      destruct tπs as [|tπ tπs]; [by iIntros "_ _ _ _ _ _ _ _ _ []"|]. destruct xs as [x xs].
      iIntros "#LFT #LCNT #PROPH #UNIQ #TIME #E #L G #⧖ [Own1 Own2]".
      iApply ctask_fupd.
      iMod (fractional.frac_split_guard_in_half with "G L") as (γ) "[H1 [H2 [#Gh #Back]]]";
        [solve_ndisj|].
      destruct Hw as [Hw1 Hw2].
      iDestruct (Rslv bk false iv _ m x ζm (fcode j ++ q) tπ d g D tid _ (wpos_field s u (hnilb lts)) ltac:(done) Hv Hw1
        with "LFT LCNT PROPH UNIQ TIME E Gh H1 ⧖ Own1") as "T1"; [done..|].
      iDestruct (IH with "LFT LCNT PROPH UNIQ TIME E Gh H2 ⧖ Own2") as "T2"; [done..|].
      iModIntro. iDestruct (ctask_sep with "T1 T2") as "T".
      iApply (ctask_mono with "[] T").
      iIntros "[(#Obs1 & H1 & %tπ' & %Hb1 & %Hm1 & Own1) (#Obs2 & H2 & %tπs' & %Hb2 & %Hm2 & Own2)]".
      iMod (fupd_mask_mono with "(Back H1 H2)") as "$"; [solve_ndisj|].
      iModIntro. iSplit.
      + iCombine "Obs1 Obs2" as "Obs". iApply (proph_obs_impl with "Obs")=> π [??]. done.
      + iExists (tπ' :: tπs'). iFrame "Own1 Own2". iPureIntro.
        split=> π /=; f_equal; [apply Hb1|apply Hb2|apply Hm1|apply Hm2].
  Qed.

  Lemma lty_res_struct {𝔄l} E L Lay (lts lts': hlist lty 𝔄l) k Φl :
    fields_res E L lts lts' k Φl →
    lty_res E L (StructLty Lay lts) (StructLty Lay lts') k
      (λ x ζm q π, fields_res_pred Φl x ζm q 0 π).
  Proof.
    intros Hall. split.
    { cbn [lty_fold]. by rewrite (fields_res_fold E L lts lts' k Φl). }
    { intros x ζm q. rewrite !lty_rfn_struct. by rewrite (fields_res_rfn E L lts lts' k Φl). }
    { by apply (fields_res_pat E L lts lts' k Φl). }
    { by fun_ext=> e; fun_ext=> mm; apply (fields_res_nrc E L _ _ k Φl). }
    { split; [apply lty_xexcl_ext=> ?; cbn [slty_excl]; by rewrite (fields_res_excl E L lts lts' k Φl)|].
      intros [s Hw] m y ζm q. rewrite !lty_rfn_struct !slty_vexcl_struct.
      rewrite lty_wfg_struct in Hw. destruct Hw as (_ & _ & _ & _ & _ & Hw).
      by rewrite (fields_res_vexcl E L lts lts' k Φl s false). }
    iIntros (bk v iv G m x ζm q tπ d g D tid l s _ Hv Hw ? Hd Hg) "#LFT #LCNT #PROPH #UNIQ #TIME #E #L G #⧖ Own".
    rewrite lty_wfg_struct in Hw. destruct Hw as (_ & _ & _ & _ & _ & Hw).
    cbn [ltype_obownb lty_pat]. rewrite !lty_rfn_struct /struct_bnodeb.
    have -> : (λ (X: syn_type) (b: bool) (lt: lty X), ltype_obownb bk false false (v && (false && b)) iv lt m)
      = (λ X _ lt, ltype_obownb bk false false false iv lt m).
    { fun_ext_dep=> X. fun_ext=> b. fun_ext=> lt0. by destruct v. }
    rewrite !hmap_lastb_const.
    have -> : prfn_pmeta (inr (fields_rfn ζm q lts' 0 x) : prfn (structₛ Lay 𝔄l)) =
      prfn_pmeta (inr (fields_rfn ζm q lts 0 x) : prfn (structₛ Lay 𝔄l)).
    { by rewrite /prfn_pmeta /=. }
    iDestruct "Own" as (tπs bs Htπ) "[Own Pad]".
    iDestruct (fields_res_upd with "LFT LCNT PROPH UNIQ TIME E L G ⧖ Own") as "T"; [done..|].
    iApply (ctask_mono with "[Pad] T"). iIntros "($ & $ & %tπs' & %Hb & %Hm & Own) !>".
    iExists (struct_tree (struct_goffsets Lay false 𝔄l PMThin) tπs' bs).
    iSplit; [iPureIntro; intros π; rewrite Htπ /struct_tree /bt_fill; cbn [bt_bytes]; by rewrite Hb|].
    iSplit; [iPureIntro; intros π; by rewrite Htπ /struct_tree !bt_marks_fill Hm|].
    iExists tπs', bs. iFrame "Own Pad". done.
  Qed.

End lty_res.

Section lty_res_uniq.
  Context `{!typeG Σ}.

  (** The referent of a unique borrow outside a view is at the root of a referent. *)
  (** An unfolded unique borrow (with [m] laters, at [l'] valid for its current value [x0])
      whose referent is a leaf (of any type): resolved by [resolve_uniq_body]; its referent
      is viewed at [κ]. *)
  Lemma uniq_res_leaf {𝔄} E L κ (ty: type 𝔄) G m l' x0 ξi d g D tid :
    lctx_lft_alive E L κ → Timeless G → m + d ≤ D → g ≤ D → ty_vvalid ty l' x0 →
    ⊢ llft_ctx -∗ lcnt_ctx -∗ proph_ctx -∗ uniq_ctx -∗ time_ctx -∗ elctx_interp E -∗
      (G &&{↑NllftG}&&> llctx_interp L) -∗ G -∗ ⧖D -∗
      ▷^m (κ ⊑ ty_lft ty ∗ ∃ d' g', ⌜S d' ≤ d ∧ g' ≤ g⌝ ∗
        leaf_uniq false κ ξi ty PatLeaf (inl (PlaceIn x0)) d' g' tid l') -∗
      ctask (advance_credits D) 1
        (⟨π, (π (uniq_prvar x0 ξi)).1 = vπ x0 π⟩ ∗ G ∗
         ▷^m (κ ⊑ ty_lft ty ∗ res_upers (Some true) κ ty (inl (PlaceIn x0)) ξi d g tid l' ∗
           ∃ d' g', ⌜S d' ≤ d ∧ g' ≤ g⌝ ∗
           view_leaf κ 0 [] ty PatLeaf (inl (PlaceIn x0)) d' g' tid l')).
  Proof.
    iIntros (Alv ? Hd Hg Hv0) "#LFT #LCNT #PROPH #UNIQ #TIME #E #GL G #⧖ N".
    iModIntro. iIntros "£".
    iDestruct (lc_weaken m with "£") as "£"; [rewrite /advance_credits; nia|].
    iMod (lc_fupd_elim_laterN with "£ N") as "(#Incl & %d' & %g' & %Hle & C)".
    rewrite /leaf_uniq /ofty_uniq. iDestruct "C" as (x idx -> _) "Body".
    iDestruct (uniq_body_pers_component_impl with "Body") as "#BP".
    iAssert (⧖(S d' `max` g'))%I as "#⧖'".
    { iApply (persistent_time_receipt_mono with "⧖"). lia. }
    iMod (resolve_uniq_body ty x0 ξi d' g' idx κ tid l' E L G ⊤
      with "LFT LCNT PROPH UNIQ TIME Incl E GL G ⧖' Body") as "(#Obs & G & #Shr & #Pt' & #Pers)";
      [done|solve_ndisj|done|].
    iModIntro. iFrame "G Obs". iApply bi.laterN_intro. iFrame "Incl".
    iSplitR. { iExists d', g', idx. rewrite prfn_wit_in. iSplit; [done|]. by iFrame "Pt' Shr Obs BP". }
    iExists d', g. iSplit; [iPureIntro; lia|]. rewrite /view_leaf.
    iExists x0. iSplit; [done|]. iSplit.
    - iApply (vbytes_grd_later_mono with "Pt'"). lia.
    - iApply (ty_shr_depth_mono with "Shr"); lia.
  Qed.

  (** The [nval] of an unfolded unique borrow whose referent is a leaf. *)
  Lemma uniq_nval_res_leaf {𝔄} E L κ (ty: type 𝔄) {T: iProp Σ} G m x d g D tid :
    lctx_lft_alive E L κ → Timeless G → m + d ≤ D → g ≤ D →
    ⊢ llft_ctx -∗ lcnt_ctx -∗ proph_ctx -∗ uniq_ctx -∗ time_ctx -∗ elctx_interp E -∗
      (G &&{↑NllftG}&&> llctx_interp L) -∗ G -∗ ⧖D -∗
      uniq_nval m κ ty T (λ ξi r' _ d' g' tid l', ltype_own (Uniq κ ξi) (OfTy ty) r' d' g' tid l')
        (inr (uniq_bor_thin_ptr x, inl (PlaceIn (uniq_bor_current x)), uniq_bor_ξi x)) d g tid -∗
      ctask (advance_credits D) 1
        (⟨π, (π (uniq_prvar (uniq_bor_current x) (uniq_bor_ξi x))).1 =
          vπ (uniq_bor_current x) π⟩ ∗ G ∗
         res_nval m κ ty (lty_ruleaf (OfTy ty)) (lty_view (OfTy ty) κ 0 [] (lty_pat (OfTy ty)))
           (inr (uniq_bor_thin_ptr x, inl (PlaceIn (uniq_bor_current x)), uniq_bor_ξi x)) d g tid).
  Proof.
    iIntros (Alv ? Hd Hg) "#LFT #LCNT #PROPH #UNIQ #TIME #E #GL G #⧖ N".
    destruct x as [[[[[l' x0] ξi] d0] g0] idx0].
    rewrite /uniq_nval /=. iDestruct "N" as "(%tπ' & _ & %Hv0 & #Vp & _ & _ & _ & N)".
    rewrite prfn_wit_in /= in Hv0.
    iDestruct (uniq_res_leaf E L κ ty G m l' x0 ξi d g D tid with "LFT LCNT PROPH UNIQ TIME E GL G ⧖ N")
      as "T"; [done..|].
    iApply (ctask_mono with "[] T"). iIntros "($ & $ & N) !>".
    rewrite /res_nval. iSplit; [iPureIntro; by rewrite prfn_wit_in|]. iSplit; [iExact "Vp"|]. iExact "N".
  Qed.

  (** The [nval] of an unfolded unique borrow whose referent is a shared reference viewed as
      [lt] ([ShrLty lt κ']): as a leaf of type [&shr{κ'} (lty_fold lt)]
      ([uniq_nval_res_leaf]), keeping the variants of the view of the referent. *)
  Lemma uniq_nval_res_shr {𝔄} E L κ κ' (lt: lty 𝔄) {T: iProp Σ} G m x d g D tid :
    lctx_lft_alive E L κ → Timeless G → m + d ≤ D → g ≤ D →
    ⊢ llft_ctx -∗ lcnt_ctx -∗ proph_ctx -∗ uniq_ctx -∗ time_ctx -∗ elctx_interp E -∗
      (G &&{↑NllftG}&&> llctx_interp L) -∗ G -∗ ⧖D -∗
      uniq_nval m κ (shr_ty κ' (lty_fold lt)) T
        (λ ξi r' _ d' g' tid l', ltype_own (Uniq κ ξi) (ShrLty lt κ') r' d' g' tid l')
        (inr (uniq_bor_thin_ptr x, inl (PlaceIn (uniq_bor_current x)), uniq_bor_ξi x)) d g tid -∗
      ctask (advance_credits D) 1
        (⟨π, (π (uniq_prvar (uniq_bor_current x) (uniq_bor_ξi x))).1 =
          vπ (uniq_bor_current x) π⟩ ∗ G ∗
         res_nval m κ (shr_ty κ' (lty_fold lt)) (lty_ruleaf (ShrLty lt κ')) (lty_view (ShrLty lt κ') κ 0 [] PatLeaf)
           (inr (uniq_bor_thin_ptr x, inl (PlaceIn (uniq_bor_current x)), uniq_bor_ξi x)) d g tid).
  Proof.
    iIntros (Alv ? Hd Hg) "#LFT #LCNT #PROPH #UNIQ #TIME #E #GL G #⧖ N".
    destruct x as [[[[[l' x0] ξi] d0] g0] idx0].
    rewrite /uniq_nval /=. iDestruct "N" as "(%tπ' & _ & %Hv0 & #Vp & _ & _ & _ & N)".
    rewrite /= in Hv0.
    iAssert (▷^m (κ ⊑ ty_lft (shr_ty κ' (lty_fold lt)) ∗ ∃ d' g', ⌜S d' ≤ d ∧ g' ≤ g⌝ ∗
        leaf_uniq false κ ξi (shr_ty κ' (lty_fold lt)) PatLeaf (inl (PlaceIn x0)) d' g' tid l') ∗
      ▷^m ⌜prfn_vin (λ x: ~~ (at_thin_ptrₛ _), lty_vin lt x.2) (inl (PlaceIn x0))⌝)%I
      with "[N]" as "[N Vin]".
    { rewrite -bi.laterN_sep. iNext. rewrite /ltype_own /=.
      iDestruct "N" as "($ & %d' & %g' & % & L & $)". iExists d', g'. by iFrame. }
    iDestruct (uniq_res_leaf E L κ (shr_ty κ' (lty_fold lt)) G m l' x0 ξi d g D tid
      with "LFT LCNT PROPH UNIQ TIME E GL G ⧖ N") as "T"; [done..|].
    iApply (ctask_mono with "[Vin] T"). iIntros "($ & $ & N) !>".
    rewrite /res_nval. iSplit; [done|]. iSplit; [iExact "Vp"|].
    iNext. iDestruct "N" as "($ & $ & %d' & %g' & % & V)". iExists d', g'. by iFrame.
  Qed.

  (** An unfolded unique borrow whose referent is a shared-blocked leaf at [β]
      ([shr_blocked_uniq], a compound body of one node next to its shared view): its prophecy
      variable is resolved, through the reservation of its observer, to the current value of
      the referent, whose prophecy variables are guarded by its sharing at [β]
      ([ty_shr_guard_proph]). *)
  Lemma uniq_res_shrblk {𝔄} E L κ (ty: type 𝔄) β G m l' x0 ξi d g D tid :
    lctx_lft_alive E L κ → lctx_lft_alive E L β → Timeless G → m + d ≤ D → g ≤ D →
    ⊢ llft_ctx -∗ lcnt_ctx -∗ proph_ctx -∗ uniq_ctx -∗ time_ctx -∗ elctx_interp E -∗
      (G &&{↑NllftG}&&> llctx_interp L) -∗ G -∗ ⧖D -∗
      ▷^m (κ ⊑ ty_lft ty ∗ ∃ d' g', ⌜S d' ≤ d ∧ g' ≤ g⌝ ∗
        shr_blocked_uniq κ ξi ty β (PlaceIn x0) d' g' tid l') -∗
      ctask (advance_credits D) 1 (⟨π, (π (uniq_prvar x0 ξi)).1 = vπ x0 π⟩ ∗ G).
  Proof.
    iIntros (Alv Alvβ ? Hd Hg) "#LFT #LCNT #PROPH #UNIQ #TIME #E #GL G #⧖ N".
    iModIntro. iIntros "£".
    iDestruct (lc_weaken (m + (advance_credits D - m)) with "£") as "[£m £]";
      [rewrite /advance_credits; nia|].
    iMod (lc_fupd_elim_laterN with "£m N") as "(#Incl & %d' & %g' & %Hle & [#[_ Shr] C])".
    leaf_open "GL" with "G" as "[L back]"; [solve_ndisj|].
    iDestruct (Alv with "LCNT L E") as "#Lκ". iDestruct (Alvβ with "LCNT L E") as "#Lβ".
    iMod ("back" with "L") as "G".
    iDestruct (guards_transitive with "GL Lκ") as "#Gκ".
    iAssert (G &&{↑NllftG}&&> @[κ ⊓ β])%I as "#Gκβ".
    { iApply guards_llft_glb; [iApply "Gκ"|iApply (guards_transitive with "GL Lβ")]. }
    iDestruct "C" as (x₀ κp γ γf idx ζl)
      "(#Inclp & %Hr & %Hcm & #Mo & Tok & [%tπ0 [Gh _]] & Tf & _ & #Bor)".
    iMod (cpd_rtok_rsv with "LFT PROPH UNIQ Gκ G Tok Bor") as "[Tok G]"; [solve_ndisj|].
    set r' : prfn 𝔄 := inl (PlaceIn x0).
    set p := PatShrBlocked β PatLeaf.
    set node := leaf_cnode ty.
    set P := cpd_gbody κp γf ty (syn_pmeta x₀) node tid l'.
    set c := uniq_cell x₀ d' g' γ.
    set n := (d' + 1) * (g' + 1).
    iDestruct (lc_weaken (d' * (g' + 2) + n) with "£") as "[£t £n]";
      [rewrite /advance_credits /n; nia|].
    iAssert (ty.(ty_shr) (κ ⊓ β) x0 d' g' tid)%I as "#Shr'".
    { iApply (ty_shr_lft_mono0 with "[] Shr"). iApply llftl_intersect_incl_r. }
    iAssert (κ ⊓ β ⊑ ty_lft ty)%I as "#Inclκβ".
    { iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|iApply "Incl"]. }
    iMod (proph_idx_bor_gen_resolve_share_rsv ⊤ κ β (uniq_prvar x₀ ξi) c idx ζl P
      (λ uπ, (∀ π, (uπ π).1 = prfn_den r' π) ∧ (λ π, (uπ π).2) ./ ζl)
      (λ uπ, ∃ tπ, ⌜∀ π, bt_bytes (tπ π) = (uπ π).2.1⌝ ∗ ⌜∀ π, (uπ π).1 = prfn_den r' π⌝ ∗
        ⌜prfn_bok r' tπ⌝ ∗ pat_ok κp p ∗ ghost_var γ (1/2) (lstate_t p r' tπ) ∗
        cpd_contents κp ty (syn_pmeta x₀) node p r' tπ d' g' tid l')%I
      True%I G n
      with "LFT PROPH UNIQ Gκβ [Gh Tf] [£n £t] G Tok Bor") as (uπ [Hu1 _]) "(#Obs & G & _)";
      [solve_ndisj| | |].
    { iIntros (wπ) "#Ow Body".
      iPoseProof (cpd_gbody_pin κp γ γf ty (syn_pmeta x₀) node p r' tπ0 x₀ d' g' tid l') as "#Iff".
      iAssert (▷ ((ghost_var γ (1/2) (lstate_t p r' tπ0) ∗ cpd_tok γf) ∗
        (⌜∀ π, bt_bytes (tπ0 π) = (wπ π).2.1⌝ ∗ ⌜∀ π, (wπ π).1 = prfn_den r' π⌝ ∗
          ⌜prfn_bok r' tπ0⌝ ∗ pat_ok κp p ∗ ghost_var γ (1/2) (lstate_t p r' tπ0) ∗
          cpd_contents κp ty (syn_pmeta x₀) node p r' tπ0 d' g' tid l')))%I
        with "[Gh Tf Body]" as "H".
      { iNext. iApply ("Iff" $! wπ). iFrame. }
      iDestruct "H" as "[(Gh & Tf) P0]".
      iDestruct "P0" as "(>%Hb1 & >%Hwπ & >%Hbd & P0)". iModIntro.
      iExists (λ π, (prfn_den r' π, (bt_bytes (tπ0 π), c.2.2))). iSplit.
      { iPureIntro. split; [done|].
        exact (proph_dep_constr (λ t, (bt_bytes t, c.2.2)) tπ0 ζl ((proj1 Hbd) ζl Hr)). }
      iSplitR.
      { iApply (proph_obs_impl with "Ow")=> π Hcs. eapply pc_cstr_uniq_ext; [| |exact Hcs];
          first [done|by rewrite /= Hwπ|by rewrite /= Hb1]. }
      iSplitL "P0"; [iNext; iExists tπ0; by iFrame "P0"|]. iNext.
      iIntros "(%t2 & %Hb2 & %Hw2 & %Hbd2 & Ok2 & Gh2 & Cn)".
      iDestruct (ghost_var_agree with "Gh Gh2") as %(_ & _ & <-)%lstate_t_inj.
      iDestruct ("Iff" $! (λ π, (prfn_den r' π, (bt_bytes (tπ0 π), c.2.2)))) as "[_ I2]".
      iDestruct ("I2" with "[Gh Tf Ok2 Gh2 Cn]") as "[_ $]". iFrame "∗%". }
    { iIntros (uπ Hh [Hu1 Hu2] HTh) "#Hκs Hh _".
      iDestruct (ty_shr_guard_proph _ _ _ 0 _ _ _ Hh with "LFT Inclκβ Shr'") as "GpS".
      iMod (lc_fupd_elim_laterN with "£t GpS") as "GpS'".
      iDestruct ("GpS'" with "Hκs") as (wv ηl Hdep) "[#Ow #Gs]".
      iModIntro. iFrame "Hh £n".
      iExists (λ π, (wv π, (uπ π).2)), ηl. iSplit; [|iSplit].
      - iPureIntro. apply (proph_dep_weaken _ (ηl ++ ζl)); [set_solver|].
        by apply (proph_dep_constr2 pair).
      - iApply (proph_obs_impl with "Ow")=> π /= Hπ. rewrite -Hπ.
        destruct (uπ π) as [u1 u2] eqn:Eu. f_equal.
        rewrite -(prfn_den_in x0). by rewrite -(Hu1 π) Eu.
      - iIntros (η Hη). iApply (big_sepL_elem_of with "Gs"). done. }
    iModIntro. iFrame "G".
    iApply (proph_obs_impl with "Obs")=> π /= Heq.
    rewrite (uniq_prvar_app_irrel x0 x₀) Heq (Hu1 π). by rewrite prfn_den_in.
  Qed.

  (** An unfolded unique borrow (with [m] laters, at [l'] valid for its current value [x0])
      whose referent [lt] is compound (refined at the path [q]), well-formed at the root of a
      referent, with no opened node: its prophecy variable
      is resolved to the denotation of the referent (the blocked leaves through the
      reservation, the unblocked leaves by their sharing at [κ]), and the referent is shared
      into its view at [κ] ([lty_share_view]). The referent may be a slice place (the root of a
      slice borrow), or a struct with a slice tail (whose tail may be a leaf). *)
  Lemma uniq_res_cpd {o 𝔄} E L κ (lt: lty 𝔄) G m l' x0 ξi ζm q d g D tid :
    lctx_lft_alive E L κ → lctx_lft_alive E L (lty_sbl lt) → lty_is_cpd lt →
    lty_wfg wpos_uref lt → lty_no_opened lt = true →
    Timeless G → m + d ≤ D → g ≤ D → ty_vvalid (lty_fold lt) l' x0 →
    ⊢ llft_ctx -∗ lcnt_ctx -∗ proph_ctx -∗ uniq_ctx -∗ time_ctx -∗ elctx_interp E -∗
      (G &&{↑NllftG}&&> llctx_interp L) -∗ G -∗ ⧖D -∗
      ▷^m (κ ⊑ ty_lft (lty_fold lt) ∗ ∃ d' g', ⌜S d' ≤ d ∧ g' ≤ g⌝ ∗
        ltype_own_ogcp o false false false lt (Uniq κ ξi) (lty_pat lt) (lty_rfn lt x0 ζm q) d' g' tid l') -∗
      ctask (advance_credits D) 1
        (⟨π, (π (uniq_prvar x0 ξi)).1 = prfn_den (lty_rfn lt x0 ζm q) π⟩ ∗ G ∗
         ▷^m (κ ⊑ ty_lft (lty_fold lt) ∗ ∃ d' g', ⌜S d' ≤ d ∧ g' ≤ g⌝ ∗
           lty_view lt κ 0 [] (lty_pat lt) (lty_rfn lt x0 ζm q) d' g' tid l')).
  Proof.
    iIntros (Alv Alvs Hc Hw Hn ? Hd Hg Hvv) "#LFT #LCNT #PROPH #UNIQ #TIME #E #GL G #⧖ N".
    have Hu := lty_wfg_uok lt wpos_uref eq_refl eq_refl Hw.
    have Hpm := lty_wfg_pmok lt wpos_uref eq_refl Hw.
    set r' := lty_rfn lt x0 ζm q.
    iModIntro. iIntros "£".
    iDestruct (lc_weaken (m + (advance_credits D - m)) with "£") as "[£m £]";
      [rewrite /advance_credits; nia|].
    iMod (lc_fupd_elim_laterN with "£m N") as "(#Incl & %d' & %g' & %Hle & C)".
    iDestruct (ltype_own_uniq_cpd with "C") as "[[_ C] _]"; [done|].
    leaf_open "GL" with "G" as "[L back]"; [solve_ndisj|].
    iDestruct (Alv with "LCNT L E") as "#Lκ". iDestruct (Alvs with "LCNT L E") as "#Lκs".
    iMod ("back" with "L") as "G".
    iDestruct (guards_transitive with "GL Lκ") as "#Gκ".
    iAssert (G &&{↑NllftG}&&> @[κ ⊓ lty_sbl lt])%I as "#Gκs".
    { iApply guards_llft_glb; [iApply "Gκ"|iApply (guards_transitive with "GL Lκs")]. }
    rewrite /cpd_own.
    iDestruct "C" as (x₀ κp γ γf idx ζl) "(#Inclp & %Hr & %Hcm & #Mo & Tok & [%tπ0 [Gh _]] & Tf & _ & #Bor)".
    iMod (cpd_rtok_rsv with "LFT PROPH UNIQ Gκ G Tok Bor") as "[Tok G]"; [solve_ndisj|].
    set node := ltype_obown true false true false lt 0.
    set P := cpd_gbody κp γf (lty_fold lt) (syn_pmeta x₀) node tid l'.
    set c := uniq_cell x₀ d' g' γ.
    set n := (d' + 1) * (g + 1).
    iDestruct (lc_weaken (1 + (0 + 2 * d' + 3) + d' * (g + 2) + n) with "£") as
      "[[[£1 £s] £t] £n]"; [rewrite /advance_credits /n; nia|].
    iMod (proph_idx_bor_gen_resolve_share_rsv ⊤ κ (lty_sbl lt) (uniq_prvar x₀ ξi) c idx ζl P
      (λ uπ, (∀ π, (uπ π).1 = prfn_den r' π) ∧ (λ π, (uπ π).2) ./ ζl)
      (λ uπ, ∃ tπ, ⌜∀ π, bt_bytes (tπ π) = (uπ π).2.1⌝ ∗ ⌜∀ π, (uπ π).1 = prfn_den r' π⌝ ∗
        ⌜prfn_bok r' tπ⌝ ∗ pat_ok κp (lty_pat lt) ∗ ghost_var γ (1/2) (lstate_t (lty_pat lt) r' tπ) ∗
        cpd_contents κp (lty_fold lt) (syn_pmeta x₀) node (lty_pat lt) r' tπ d' g' tid l')%I
      (lty_view lt κ 0 [] (lty_pat lt) r' d' g tid l') G n
      with "LFT PROPH UNIQ Gκs [Gh Tf] [£1 £s £t £n] G Tok Bor") as (uπ [Hu1 _]) "(#Obs & G & V)";
      [solve_ndisj| | |].
    { iIntros (wπ) "#Ow Body".
      iPoseProof (cpd_gbody_pin κp γ γf (lty_fold lt) (syn_pmeta x₀) node (lty_pat lt) r' tπ0 x₀ d' g' tid l')
        as "#Iff".
      iAssert (▷ ((ghost_var γ (1/2) (lstate_t (lty_pat lt) r' tπ0) ∗ cpd_tok γf) ∗
        (⌜∀ π, bt_bytes (tπ0 π) = (wπ π).2.1⌝ ∗ ⌜∀ π, (wπ π).1 = prfn_den r' π⌝ ∗
          ⌜prfn_bok r' tπ0⌝ ∗ pat_ok κp (lty_pat lt) ∗ ghost_var γ (1/2) (lstate_t (lty_pat lt) r' tπ0) ∗
          cpd_contents κp (lty_fold lt) (syn_pmeta x₀) node (lty_pat lt) r' tπ0 d' g' tid l')))%I
        with "[Gh Tf Body]" as "H".
      { iNext. iApply ("Iff" $! wπ). iFrame. }
      iDestruct "H" as "[(Gh & Tf) P0]".
      iDestruct "P0" as "(>%Hb1 & >%Hwπ & >%Hbd & P0)". iModIntro.
      (* The controller of the resolution: the denotation at the tree of the contents, which
         depends only on the reserved variables and is pinned ([cpd_body], [prfn_bok]). *)
      iExists (λ π, (prfn_den r' π, (bt_bytes (tπ0 π), c.2.2))). iSplit.
      { iPureIntro. split; [done|].
        exact (proph_dep_constr (λ t, (bt_bytes t, c.2.2)) tπ0 ζl ((proj1 Hbd) ζl Hr)). }
      iSplitR.
      { iApply (proph_obs_impl with "Ow")=> π Hcs. eapply pc_cstr_uniq_ext; [| |exact Hcs];
          first [done|by rewrite /= Hwπ|by rewrite /= Hb1]. }
      iSplitL "P0"; [iNext; iExists tπ0; by iFrame "P0"|]. iNext.
      iIntros "(%t2 & %Hb2 & %Hw2 & %Hbd2 & Ok2 & Gh2 & Cn)".
      iDestruct (ghost_var_agree with "Gh Gh2") as %(_ & _ & <-)%lstate_t_inj.
      iDestruct ("Iff" $! (λ π, (prfn_den r' π, (bt_bytes (tπ0 π), c.2.2)))) as "[_ I2]".
      iDestruct ("I2" with "[Gh Tf Ok2 Gh2 Cn]") as "[_ $]". iFrame "∗%". }
    { iIntros (uπ Hh [Hu1 Hu2] HTh) "#Hκs Hh Bb".
      iAssert (Hh &&{↑NllftG}&&> @[κ])%I as "#Hκ".
      { iApply (guards_transitive with "Hκs"). iApply llftl_intersect_incl_l. }
      iMod (llftl_bor_freeze with "LFT Bb") as (tπ) "Bb"; [solve_ndisj|].
      iDestruct (llftl_bor_iff _ _ ((⌜∀ π, bt_bytes (tπ π) = (uπ π).2.1⌝ ∗
        ⌜∀ π, (uπ π).1 = prfn_den r' π⌝ ∗ ⌜prfn_bok r' tπ⌝ ∗
        ghost_var γ (1/2) (lstate_t (lty_pat lt) r' tπ)) ∗
        (pat_ok κp (lty_pat lt) ∗
         cpd_contents κp (lty_fold lt) (syn_pmeta x₀) node (lty_pat lt) r' tπ d' g' tid l'))
        with "[] Bb") as "Bb".
      { iIntros "!> !>". iSplit; [iIntros "(Q1 & Q2 & Q3 & Q4 & Q5 & Q6)"|iIntros "((Q1 & Q2 & Q3 & Q5) & Q4 & Q6)"];
          iFrame. }
      iMod (llftl_sep_split with "LFT Bb") as "[_ Bb]"; [solve_ndisj|].
      iMod (llftl_bor_cpd_contents ⊤ κ κp (lty_fold lt) (syn_pmeta x₀) node (lty_pat lt) r'
        tπ d' g' tid l' Hh (λ tπ', ⟨π, pbrel (prfn_den r' π) (bt_bytes (tπ' π))⟩%I) _ _
        ltac:(solve_ndisj) ltac:(rewrite /lazyE; solve_ndisj)
        with "LFT Hκ Incl [] [] Hh £1 Bb") as (tπ') "(_ & Bb & Hh)".
      { iIntros (tπ') "N". iMod (ltype_bown_obs_keep lt URoot true with "Mo N") as "(#O & _ & N)";
          [done|by apply lty_uok_bok|apply lty_rok_rfn|]. iModIntro. by iFrame "O N". }
      { iIntros "!>" (tπ' Hag) "#O #Ok [⧖' N]".
        iDestruct (cpd_contents_eager_fat with "LFT PROPH UNIQ Ok ⧖' O N") as "[_ C]";
          [done|by right|].
        iApply (leaf_contents_ext with "C"); [done|]. intros π. by rewrite Hag. }
      iMod (llftl_sep_split with "LFT Bb") as "[_ Bb]"; [solve_ndisj|].
      iMod (llftl_sep_split with "LFT Bb") as "[_ Bb]"; [solve_ndisj|].
      iMod (lty_share_view lt Hc Hw Hn false κ 0 x0 ζm q tπ' d' g' g tid l' Hh ⊤ HTh
        ltac:(solve_ndisj) ltac:(lia) Hvv with "LFT PROPH UNIQ Hκ Incl Hh Bb") as "Upd".
      iMod (lc_step_fupdN_elim_later with "£s Upd") as ">[Hh V]".
      iDestruct (lty_view_guard_proph with "LFT Incl V") as "[V T]";
        [apply wpos_in_uref|exact Hw|].
      iMod (lc_fupd_elim_laterN with "£t T") as "#T".
      iDestruct ("T" $! Hh with "Hκs") as (wπ ηl Hdep) "[#Ow #Gs]".
      iModIntro. iFrame "Hh V £n".
      iExists (λ π, (wπ π, (uπ π).2)), ηl. iSplit; [|iSplit].
      - iPureIntro. apply (proph_dep_weaken _ ((ζl ++ ηl) ++ (ζl ++ ηl))); [set_solver|].
        apply (proph_dep_constr2 pair); [by apply Hdep|].
        eapply proph_dep_weaken; [|exact Hu2]; set_solver.
      - iApply (proph_obs_impl with "Ow")=> π /= Hπ.
        rewrite -Hπ. destruct (uπ π) as [u1 u2] eqn:Eu. f_equal.
        by rewrite -(Hu1 π) Eu.
      - iIntros (η Hη). by iApply (big_sepL_elem_of with "Gs"). }
    iModIntro. iFrame "G". iSplitR.
    { iApply (proph_obs_impl with "Obs")=> π /= Heq.
      by rewrite (uniq_prvar_app_irrel x0 x₀) Heq (Hu1 π). }
    iApply bi.laterN_intro. iFrame "Incl".
    iExists d', g. iSplit; [iPureIntro; lia|]. iExact "V".
  Qed.

  (** The [nval] of an unfolded unique borrow whose referent [lt] is compound: as
      [uniq_res_cpd]. *)
  Lemma uniq_nval_res_cpd {o 𝔄} E L κ (lt: lty 𝔄) {T: iProp Σ} G m x ζm q d g D tid :
    lctx_lft_alive E L κ → lctx_lft_alive E L (lty_sbl lt) → lty_is_cpd lt →
    lty_wfg wpos_uref lt → lty_no_opened lt = true →
    Timeless G → m + d ≤ D → g ≤ D →
    ⊢ llft_ctx -∗ lcnt_ctx -∗ proph_ctx -∗ uniq_ctx -∗ time_ctx -∗ elctx_interp E -∗
      (G &&{↑NllftG}&&> llctx_interp L) -∗ G -∗ ⧖D -∗
      uniq_nval m κ (lty_fold lt) T
        (λ ξi r' _ d' g' tid l', ltype_own_ogcp o false false false lt (Uniq κ ξi) (lty_pat lt) r' d' g' tid l')
        (inr (uniq_bor_thin_ptr x, lty_rfn lt (uniq_bor_current x) ζm q, uniq_bor_ξi x)) d g tid -∗
      ctask (advance_credits D) 1
        (⟨π, (π (uniq_prvar (uniq_bor_current x) (uniq_bor_ξi x))).1 =
          prfn_den (lty_rfn lt (uniq_bor_current x) ζm q) π⟩ ∗ G ∗
         res_nval m κ (lty_fold lt) (lty_ruleaf lt) (lty_view lt κ 0 [] (lty_pat lt))
           (inr (uniq_bor_thin_ptr x, lty_rfn lt (uniq_bor_current x) ζm q, uniq_bor_ξi x)) d g tid).
  Proof.
    iIntros (Alv Alvs Hc Hw Hn ? Hd Hg) "#LFT #LCNT #PROPH #UNIQ #TIME #E #GL G #⧖ N".
    destruct x as [[[[[l' x0] ξi] d0] g0] idx0].
    rewrite /uniq_nval /=. iDestruct "N" as "(%tπ' & _ & %Hv0 & #Vp & _ & _ & _ & N)".
    iDestruct (uniq_res_cpd E L κ lt G m l' x0 ξi ζm q d g D tid
      with "LFT LCNT PROPH UNIQ TIME E GL G ⧖ N") as "T";
      [done..|erewrite ty_vvalid_pmeta; [exact Hv0|];
        by rewrite -/(prfn_pmeta _) lty_rfn_pmeta; [|exact (lty_wfg_pmok lt wpos_uref eq_refl Hw)]|].
    iApply (ctask_mono with "[] T"). iIntros "(#Obs & $ & N) !>". iFrame "Obs".
    rewrite /res_nval (lty_ruleaf_cpd lt Hc). iSplit; [done|]. iSplit; [iExact "Vp"|].
    iNext. iDestruct "N" as "[$ N]". iFrame "N".
    iApply (proph_obs_impl with "Obs")=> π Heq.
    by rewrite (uniq_prvar_app_irrel _ x0) Heq.
  Qed.

  (** An unfolded unique borrow whose referent is a leaf: [uniq_nval_res_leaf]. *)
  Lemma lty_res_uniq_leaf {𝔄} E L κ (ty: type 𝔄) :
    lctx_lft_alive E L κ →
    lty_res E L (UniqLty (OfTy ty) κ) (ResUniqLty (OfTy ty) κ) 1 (λ x _ _ π,
      (π (uniq_prvar (uniq_bor_current x) (uniq_bor_ξi x))).1 = vπ (uniq_bor_current x) π).
  Proof.
    intros Alv. split; [done|done|done|done|vxeq_solve|].
    iIntros (bk v iv G m x ζm q tπ d g D tid l s _ _ _ ? Hd Hg) "LFT LCNT PROPH UNIQ TIME E GL G ⧖ Own".
    destruct x as [[[[[l' x0] ξi] d0] g0] idx0].
    cbn [ltype_obownb lty_rfn uniq_bnodeb].
    iDestruct "Own" as (tπ') "(Pt & N)".
    iAssert (uniq_nval m κ (lty_fold (OfTy ty)) _ (λ ξi r' _ d' g' tid l', ltype_own (Uniq κ ξi) (OfTy ty) r' d' g' tid l')
      (inr (l', lty_rfn (OfTy ty) x0 ζm (false :: q), ξi)) d g tid) with "[N]" as "N".
    { rewrite /uniq_nval. iDestruct "N" as "(V & Vp & T & Tm & Tk & H)". iExists (λ _, bt_leaf []).
      iFrame "V Vp T Tm". iSplit; [iPureIntro; by eapply prfn_bdep_const|]. iSplitL "Tk"; [iExact "Tk"|]. iNext. iDestruct "H" as "($ & %d' & %g' & ? & C)".
      iDestruct (uown_t_own with "C") as "C". iExists d', g'. by iFrame. }
    iDestruct (uniq_nval_res_leaf E L κ ty G m (l', x0, ξi, d0, g0, idx0) d g D tid
      with "LFT LCNT PROPH UNIQ TIME E GL G ⧖ N") as "T"; [done..|].
    iApply (ctask_mono with "[Pt] T"). iIntros "($ & $ & N) !>".
    iExists tπ. iSplit; [done|]. iSplit; [done|].
    cbn [ltype_obownb res_bnodeb]. iFrame "Pt N".
  Qed.

  (** An unfolded unique borrow whose referent is a shared reference viewed as [lt]:
      [uniq_nval_res_shr]. *)
  Lemma lty_res_uniq_shr {𝔄} E L κ κ' (lt: lty 𝔄) :
    lctx_lft_alive E L κ →
    lty_res E L (UniqLty (ShrLty lt κ') κ) (ResUniqLty (ShrLty lt κ') κ) 1 (λ x _ _ π,
      (π (uniq_prvar (uniq_bor_current x) (uniq_bor_ξi x))).1 = vπ (uniq_bor_current x) π).
  Proof.
    intros Alv. split; [done|done|done|done|vxeq_solve|].
    iIntros (bk v iv G m x ζm q tπ d g D tid l s _ _ _ ? Hd Hg) "LFT LCNT PROPH UNIQ TIME E GL G ⧖ Own".
    destruct x as [[[[[l' x0] ξi] d0] g0] idx0].
    cbn [ltype_obownb lty_rfn uniq_bnodeb].
    iDestruct "Own" as (tπ') "(Pt & N)".
    iAssert (uniq_nval m κ (lty_fold (ShrLty lt κ')) _ (λ ξi r' _ d' g' tid l', ltype_own (Uniq κ ξi) (ShrLty lt κ') r' d' g' tid l')
      (inr (l', lty_rfn (ShrLty lt κ') x0 ζm (false :: q), ξi)) d g tid) with "[N]" as "N".
    { rewrite /uniq_nval. iDestruct "N" as "(V & Vp & T & Tm & Tk & H)". iExists (λ _, bt_leaf []).
      iFrame "V Vp T Tm". iSplit; [iPureIntro; by eapply prfn_bdep_const|]. iSplitL "Tk"; [iExact "Tk"|]. iNext. iDestruct "H" as "($ & %d' & %g' & ? & C)".
      iDestruct (uown_t_own with "C") as "C". iExists d', g'. by iFrame. }
    iDestruct (uniq_nval_res_shr E L κ κ' lt G m (l', x0, ξi, d0, g0, idx0) d g D tid
      with "LFT LCNT PROPH UNIQ TIME E GL G ⧖ N") as "T"; [done..|].
    iApply (ctask_mono with "[Pt] T"). iIntros "($ & $ & N) !>".
    iExists tπ. iSplit; [done|]. iSplit; [done|].
    cbn [ltype_obownb res_bnodeb]. iFrame "Pt N".
  Qed.

  (** An unfolded unique borrow whose referent is compound: [uniq_nval_res_cpd]. The final
      value is the denotation of the refinement of the referent. *)
  Lemma lty_res_uniq_cpd {𝔄} E L κ (lt: lty 𝔄) :
    lctx_lft_alive E L κ → lctx_lft_alive E L (lty_sbl lt) → lty_is_cpd lt →
    lty_no_opened lt = true →
    lty_res E L (UniqLty lt κ) (ResUniqLty lt κ) 1 (λ x ζm q π,
      (π (uniq_prvar (uniq_bor_current x) (uniq_bor_ξi x))).1 =
        prfn_den (lty_rfn lt (uniq_bor_current x) ζm (false :: q)) π).
  Proof.
    intros Alv Alvs Hc Hn. split; [done|done|done|done|vxeq_solve|].
    iIntros (bk v iv G m x ζm q tπ d g D tid l s _ Hv Hw ? Hd Hg) "LFT LCNT PROPH UNIQ TIME E GL G ⧖ Own".
    destruct Hw as (_ & _ & _ & Hw). apply wpos_uniq_wfg_uref in Hw; [|done].
    destruct x as [[[[[l' x0] ξi] d0] g0] idx0].
    cbn [ltype_obownb lty_rfn uniq_bnodeb].
    iDestruct "Own" as (tπ') "(Pt & N)".
    iAssert (uniq_nval m κ (lty_fold lt) (oincl κ (lty_pat lt) ∗ utok false lt (lty_pat lt))
      (λ ξi r' _ d' g' tid l', ltype_own_ogcp true false false false lt (Uniq κ ξi) (lty_pat lt) r' d' g' tid l')
      (inr (l', lty_rfn lt x0 ζm (false :: q), ξi)) d g tid) with "[N]" as "N".
    { rewrite /uniq_nval. iDestruct "N" as "(V & Vp & T & Tm & Tk & H)". iExists (λ _, bt_leaf []).
      iFrame "V Vp T Tm". iSplit; [iPureIntro; by eapply prfn_bdep_const|]. iSplitL "Tk"; [iExact "Tk"|]. iNext. iDestruct "H" as "($ & %d' & %g' & ? & C)".
      iDestruct (uown_t_own with "C") as "C". iExists d', g'. by iFrame. }
    iDestruct (uniq_nval_res_cpd E L κ lt G m (l', x0, ξi, d0, g0, idx0) ζm (false :: q)
      d g D tid with "LFT LCNT PROPH UNIQ TIME E GL G ⧖ N") as "T"; [done..|].
    iApply (ctask_mono with "[Pt] T"). iIntros "($ & $ & N) !>".
    iExists tπ. iSplit; [done|]. iSplit; [done|].
    cbn [ltype_obownb res_bnodeb]. iFrame "Pt N".
  Qed.

End lty_res_uniq.

(** * Resolving the root of a place rooted at a value

  [vroot_res E L lt lt' k Φ]: as [lty_res], for the root of a place rooted at a value
  ([vroot_own], [pctx_acc.v]): a unique borrow value [UniqLty lt κ] becomes a resolved one
  [ResUniqLty lt κ] ([vroot_res_uniq_leaf], [vroot_res_uniq_shr], [vroot_res_uniq_cpd],
  from the [nval]s of [uniq_nval_res_leaf], [uniq_nval_res_shr], [uniq_nval_res_cpd]). (An owned pointer at the root is the hole of
  [POwn n PHole], resolved by [lty_res].) *)
Record vroot_res `{!typeG Σ} {𝔄} (E: elctx) (L: llctx) (lt lt': lty 𝔄) (k: nat)
    (Φ: ~~𝔄 → blk_map → proph_asn → Prop) : Prop := VrootRes {
  vroot_res_vnrc : lty_vnrc lt' = lty_vnrc lt;
  (* The place is well-formed ([lty_wf], carried by [p ◁ₗ lt]). *)
  vroot_res_upd : ∀ G x ζm D tid v, lty_wf lt → Timeless G →
    ⊢ llft_ctx -∗ lcnt_ctx -∗ proph_ctx -∗ uniq_ctx -∗ time_ctx -∗ elctx_interp E -∗
      (G &&{↑NllftG}&&> llctx_interp L) -∗ G -∗ ⧖D -∗
      vroot_own lt (lty_vrfn lt x ζm) D tid v -∗
      ctask (advance_credits D) k
        (⟨π, Φ x ζm π⟩ ∗ G ∗ vroot_own lt' (lty_vrfn lt' x ζm) D tid v)
}.

Section vroot_res.
  Context `{!typeG Σ}.

  (** The root [nval] of a unique borrow of a sized referent is a thin pointer. *)
  Lemma uniq_rnval_nval {𝔄} `{!Sized 𝔄} κ (ty: type 𝔄) T child r d g tid v :
    uniq_rnval κ ty T child r d g tid v ⊢
    (match r with inr (l', _, _) => ⌜v = MLitV (VPtr l')⌝ | inl _ => False end) ∗
      uniq_nval 0 κ ty T (λ ξi r' _ d' g' tid l', child ξi r' d' g' tid l') r d g tid.
  Proof.
    destruct r as [|[[l' r'] ξi]]; [by iIntros "[]"|]. rewrite /uniq_rnval /uniq_nval.
    iIntros "(-> & %Hv & $ & $ & H)". rewrite (prfn_pmeta_sized (𝔄:=𝔄) r' sized).
    iSplit; [done|]. iExists (λ _, bt_leaf []). iSplit; [iPureIntro; by eapply prfn_bdep_const|].
    iSplit; [done|]. done.
  Qed.

  Lemma vroot_res_uniq_leaf {𝔄} `{!Sized 𝔄} E L κ (ty: type 𝔄) :
    lctx_lft_alive E L κ →
    vroot_res E L (UniqLty (OfTy ty) κ) (ResUniqLty (OfTy ty) κ) 1 (λ x _ π,
      (π (uniq_prvar (uniq_bor_current x) (uniq_bor_ξi x))).1 = vπ (uniq_bor_current x) π).
  Proof.
    intros Alv. split; [done|].
    iIntros (G x ζm D tid v _ ?) "LFT LCNT PROPH UNIQ TIME E GL G ⧖ Own".
    iDestruct "Own" as (d g [Hd Hg]) "Own". iDestruct (uniq_rnval_nval with "Own") as "[Hv N]".
    iDestruct (uniq_nval_res_leaf E L κ ty G 0 x d g D tid
      with "LFT LCNT PROPH UNIQ TIME E GL G ⧖ N") as "T"; [done|lia|lia|].
    iApply (ctask_mono with "[Hv] T"). iIntros "($ & $ & N) !>".
    iExists d, g. iSplit; [done|]. iFrame.
  Qed.

  Lemma vroot_res_uniq_shr {𝔄} E L κ κ' (lt: lty 𝔄) :
    lctx_lft_alive E L κ →
    vroot_res E L (UniqLty (ShrLty lt κ') κ) (ResUniqLty (ShrLty lt κ') κ) 1 (λ x _ π,
      (π (uniq_prvar (uniq_bor_current x) (uniq_bor_ξi x))).1 = vπ (uniq_bor_current x) π).
  Proof.
    intros Alv. split; [done|].
    iIntros (G x ζm D tid v _ ?) "LFT LCNT PROPH UNIQ TIME E GL G ⧖ Own".
    iDestruct "Own" as (d g [Hd Hg]) "Own". iDestruct (uniq_rnval_nval with "Own") as "[Hv N]".
    iDestruct (uniq_nval_res_shr E L κ κ' lt G 0 x d g D tid
      with "LFT LCNT PROPH UNIQ TIME E GL G ⧖ N") as "T"; [done|lia|lia|].
    iApply (ctask_mono with "[Hv] T"). iIntros "($ & $ & N) !>".
    iExists d, g. iSplit; [done|]. iFrame.
  Qed.

  Lemma vroot_res_uniq_cpd {𝔄} `{!Sized 𝔄} E L κ (lt: lty 𝔄) :
    lctx_lft_alive E L κ → lctx_lft_alive E L (lty_sbl lt) → lty_is_cpd lt →
    lty_no_opened lt = true →
    vroot_res E L (UniqLty lt κ) (ResUniqLty lt κ) 1 (λ x ζm π,
      (π (uniq_prvar (uniq_bor_current x) (uniq_bor_ξi x))).1 =
        prfn_den (lty_rfn lt (uniq_bor_current x) ζm []) π).
  Proof.
    intros Alv Alvs Hc Hn. split; [done|].
    iIntros (G x ζm D tid v Hwf ?) "LFT LCNT PROPH UNIQ TIME E GL G ⧖ Own".
    have Hw : lty_wfg wpos_uref lt by destruct Hwf as (_ & _ & _ & Hw).
    iDestruct "Own" as (d g [Hd Hg]) "Own". iDestruct (uniq_rnval_nval with "Own") as "[Hv N]".
    iDestruct (uniq_nval_res_cpd E L κ lt G 0 x ζm [] d g D tid
      with "LFT LCNT PROPH UNIQ TIME E GL G ⧖ N") as "T"; [done..|lia|lia|].
    iApply (ctask_mono with "[Hv] T"). iIntros "($ & $ & N) !>".
    iExists d, g. iSplit; [done|]. iFrame.
  Qed.

End vroot_res.

(** * The rules

  [type_resolve_vroot_instr] resolves the root of a place rooted at a value ([vroot_res]).
  [type_resolve_place_instr] resolves the sub-place at the hole of a context whose first step
  is the root pointer ([PctxVRoot]), at any position a leaf can be moved out of
  ([PctxMovable]: an owned path, or the contents of an opened node below the innermost unique
  borrow), by [lty_res] at the hole. The hole is reached by the access [vroot_bacc_gen_olft]
  (in [Owned] mode, with no alive lifetime, [pctx_olft_movable_guard]), whose later credits
  come from one more program step. Below a shared reference or a resolved unique borrow there
  is nothing to resolve. *)

Section typing.
  Context `{!typeG Σ}.

  (** Resolving the root of a place rooted at a value ([vroot_res]: a unique borrow value) to
      a readable state, in [k] program steps ([skipn k]): the place is kept, at the same
      value, with [lt'] at the root, and [Φ] is learnt. The instruction [e] is any expression
      equal to [skipn k], so that [k] is given by the derivation of [vroot_res] (solve that
      premise first; the equation is then [done]). *)
  Lemma type_resolve_vroot_instr {𝔅} E L I p (lt lt': lty 𝔅) k Φ e :
    vroot_res E L lt lt' k Φ → lty_wf_to wpos_top lt lt' →
    place_resolve.skipn k = e →
    typed_instr E L I +[p ◁ₗ lt] e (const +[p ◁ₗ lt'])
      (λ post '-[x], λ mask π, Φ x.1 x.2 π → post -[x] mask π).
  Proof.
    intros [Hn Rslv] Hto <-.
    iIntros (tid post mask iκs [x []])
      "#LFT #LCNT #TIME #PROPH #UNIQ #E L I [(%v & %Hp & Own) _] Obs".
    destruct x as [x₀ ζm]. rewrite vplace_own_eq.
    iDestruct "Own" as (Hwf D) "(#⧖ & ⧗r & Own)".
    iMod (llctx_interp_make_guarded with "L") as (γ) "[H1 [H2 [#Ghalf #Halfback]]]";
      [solve_ndisj|].
    iDestruct (Rslv _ x₀ ζm D tid v Hwf with "LFT LCNT PROPH UNIQ TIME E Ghalf H1 ⧖ Own")
      as "T".
    iDestruct (ctask_mono with "[H2] T") as "T".
    { iIntros "(#Obs' & H1 & Own)".
      iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
      iModIntro. iCombine "Obs' L Own" as "R". iExact "R". }
    iApply (wp_skipn_ctask _ (advance_credits D) D with "TIME ⧖ T"); [done|].
    iIntros "(#Obs' & L & Own)".
    iExists -[(x₀, ζm)]. iFrame "L I". iSplitL "⧗r Own".
    - iSplit; [|done]. iExists v. iSplit; [done|]. rewrite vplace_own_eq.
      iSplit; [iPureIntro; by apply Hto|].
      iExists D. rewrite Hn. by iFrame "⧖ ⧗r Own".
    - iCombine "Obs Obs'" as "Obs". iApply (proph_obs_impl with "Obs")=>/= ?[Imp ?].
      by apply Imp.
  Qed.

  (** Resolving the sub-place at the hole of [K] (at a position a leaf can be moved out of,
      [PctxMovable K]: on an owned path, or in the contents of an opened node below the
      innermost unique borrow) to a readable state ([lty_res]), in [S k] program steps
      ([skipn (S k)]; no memory access, no new lifetime, no new borrow, no alive lifetime):
      the place is kept, at the same value, with [lt'] (resolved leaves [OfRes], resolved
      unique borrows [ResUniqLty], …) at the hole, and [Φ] is learnt. The first step gives the
      later credits of the access to the hole. Forgetting the place afterwards
      ([tctx_incl_resolve_head]) gives up it, e.g. a unique borrow at the end of its use.
      The instruction [e] is any expression equal to [skipn (S k)], so that [k] is given by
      the derivation of [lty_res] (solve that premise first; the equation is then [done]):
      unification cannot infer [k] from the program. *)
  Lemma type_resolve_place_instr {𝔅 𝔄} E L I p (K: pctx 𝔅 𝔄) `{!PctxVRoot K} `{!PctxMovable K}
      (lt lt': lty 𝔅) k Φ e :
    lty_res E L lt lt' k Φ → (lty_snode lt → pctx_hnsl K) → lty_wf_to (pctx_pos K) lt lt' →
    place_resolve.skipn (S k) = e →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt] e
      (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[x], λ mask π, Φ (pctx_get K x.1) x.2 (pctx_vpath K) π → post -[x] mask π).
  Proof.
    rename select (PctxMovable K) into HM.
    intros [Hf Hrfn [Hp Hpo] Hn Hx Rslv] Hh Hto <-.
    have HnK : PctxNoShr K by apply (pctx_gmovable_noshr K true).
    have Hu : pctx_uend K = None by apply (pctx_gmovable_uend K true).
    iIntros (tid post mask iκs [x []])
      "#LFT #LCNT #TIME #PROPH #UNIQ #E L I [(%v & %Hpv & Own) _] Obs".
    destruct x as [x₀ ζm]. iEval (rewrite vplace_own_open) in "Own".
    iDestruct "Own" as (Hwf D) "(#⧖ & ⧗p & Own)".
    have Hhk : pctx_hnsl K.
    { have [Hsn|Hsn] : lty_snode lt ∨ ¬ lty_snode lt by destruct lt; simpl; tauto.
      - by apply Hh.
      - by eapply pctx_hnsl_of_wf. }
    have Hok : lty_hok K lt' by apply lty_hok_hole_of_wf, Hto, lty_wf_plug.
    have Hpm : lty_pmok lt by apply (lty_pmok_of_wf K lt Hwf).
    iMod (llctx_interp_make_guarded with "L") as (γh) "[H1 [H2 [#Ghalf #Halfback]]]";
      [solve_ndisj|].
    iAssert (fractional.half γh &&{↑NllftG}&&> @[pctx_olft K false])%I as "#Hu".
    { by iApply pctx_olft_movable_guard. }
    (* The first step gives the later credits of the access. *)
    cbn [place_resolve.skipn]. wp_bind Skip.
    iApply (wp_persistent_time_receipt with "TIME ⧖"); [solve_ndisj|].
    iIntros "£ #⧖S". wp_let. wp_let.
    iDestruct (lc_weaken (pctx_vacc_cred K D) with "£") as "£";
      [have := pctx_vacc_cred_le K D; rewrite /advance_credits; nia|].
    iMod (vroot_bacc_gen_olft K lt with "LFT PROPH UNIQ Hu H1 £ Own")
      as (G' dh gh tπh bkh bss) "(% & G' & #G'G & -> & %Hdh & %Hagr & (%Hvf & _ & _) & H & P & #UI & Cl)";
      [done|done|solve_ndisj|by apply lty_rfn_pmeta|solve_lshape|].
    destruct Hdh as (Hdh & Hgh & Hin).
    iEval (rewrite /hole_bown (pctx_kind_owned K) //) in "H".
    iEval (rewrite /pctx_vbcloser_gen (pctx_kind_owned K) //) in "Cl".
    have Hm := pctx_hmode_le K 0.
    iAssert (G' &&{↑NllftG}&&> llctx_interp L)%I as "#G'L".
    { iApply (guards_transitive with "G'G Ghalf"). }
    have Hv : wp_view (pctx_pos K) = false by apply pctx_gpos_view.
    iDestruct (Rslv bkh (pctx_vfat K) (pctx_hinv K false) G' (pctx_hmode K 0) (pctx_get K x₀) ζm (pctx_vpath K) tπh dh gh
      (S D) tid _ (pctx_pos K) Hvf Hv (lty_wf_plug K lt Hwf)
      with "LFT LCNT PROPH UNIQ TIME E G'L G' ⧖S H") as "T"; [lia|lia|].
    iDestruct (ctask_mono with "[Cl P H2] T") as "T".
    { iIntros "(#Obs' & G' & %tπh' & %Hbt & %Hmt & H)".
      iMod ("Cl" $! lt' (lty_rfn lt' (pctx_get K x₀) ζm (pctx_vpath K)) dh gh (S D) [] 1%Qp
        True%I None tπh' with "[//] [//] [//] [%] [%] [%] [//] [%] [%] [%] [] [] ⧖S G' P [] [H]")
        as "(Own & H1 & _)".
      { intros ζl. by rewrite Hrfn app_nil_r. }
      { by rewrite Hrfn. }
      { apply lty_rok_rfn. }
      { lia. }
      { apply hole_keep_ok, hole_keep_bytes; [done|by intros; rewrite Hrfn|by apply hole_rpin_same_marks]. }
      { intros _. apply (proj2 Hx). exists (pctx_pos K). exact (lty_wf_plug K lt Hwf). }
      { iApply proph_obs_true=> π. by rewrite Hrfn. }
      { by iLeft. }
      { done. }
      { iIntros "_ !>". by iFrame. }
      iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
      iModIntro. iCombine "Obs' L Own" as "R". iExact "R". }
    iApply (wp_skipn_ctask _ (advance_credits (S D)) (S D) with "TIME ⧖S T"); [done|].
    iIntros "(#Obs' & L & Own)".
    iExists -[(x₀, ζm)]. iFrame "L I". iSplitL "⧗p Own".
    - iSplit; [|done]. iExists _. iSplit; [done|].
      iApply (vplace_own_close K lt' with "⧖S [⧗p] Own").
      { by apply (lty_wf_plug_to K lt lt'). }
      { by rewrite (lty_vnrc_plug_eq K lt lt' Hn). }
    - iCombine "Obs Obs'" as "Obs". iApply (proph_obs_impl with "Obs")=>/= ?[Imp ?].
      by apply Imp.
  Qed.

  (** Giving up a place [p ◁ₗ UniqLty lt κ] rooted at a unique borrow value (at its depth
      [D], as a task of one batch of credits, [ctask]), whatever its unblocked leaves (a partial resolution): its prophecy is resolved to the
      denotation of the place: the blocked leaves at the final values of their reborrows, the
      unblocked leaves at (the denotations of) their current values. A compound referent is
      shared into its view ([uniq_res_cpd]), a leaf referent (of any type, also a shared
      reference viewed as a place) is resolved by [resolve_uniq_body] ([uniq_res_leaf]). The
      unblocked leaves are not resolved: they go back to the lender, which may still use them
      (e.g. an unblocked [&uniq] leaf keeps its own prophecy). The referent may be a slice place
      (a slice borrow [&uniq [T]] with some elements borrowed), or a struct with a slice tail
      (whose tail may be a leaf): the resolved place is forgotten. A blocked whole referent (a
      compound body of one node, [uniq_blocked_uniq]) is pre-resolved to the final value of its
      reborrow ([cpd_leaf_preresolve]); a shared-blocked one is resolved to its current value
      ([uniq_res_shrblk]). The only condition on the place is that it has no opened node
      ([lty_no_opened]). Without a step, for blocked and
      prophecy-independent leaves: [tctx_drop_vplace_uniq]. *)
  Lemma giveup_vplace_uniq_ctask {𝔄} E L κ (lt: lty 𝔄) x D tid v :
    lctx_lft_alive E L κ → lctx_lft_alive E L (lty_sbl lt) → lty_no_opened lt = true →
    llft_ctx -∗ lcnt_ctx -∗ time_ctx -∗ proph_ctx -∗ uniq_ctx -∗ elctx_interp E -∗
    llctx_interp L -∗ vplace_at (UniqLty lt κ) x D tid v -∗
    ctask (advance_credits D) 1
      (⟨π, uniq_bor_future x.1 π = prfn_den (lty_rfn lt (uniq_bor_current x.1) x.2 []) π⟩ ∗
       llctx_interp L).
  Proof.
    intros Alv Alvs Hnb.
    iIntros "#LFT #LCNT #TIME #PROPH #UNIQ #E L Own".
    destruct x as [x₀ ζm].
    iDestruct "Own" as (Hwf) "(#⧖ & _ & Own)".
    have Hw : lty_wfg wpos_uref lt by destruct Hwf as (_ & _ & _ & Hw).
    have Hn := Hnb.
    destruct x₀ as [[[[[l' x0] ξi] d0] g0] idx0].
    iDestruct "Own" as (d g [Hd Hg]) "Own".
    rewrite /= /uniq_rnval. iDestruct "Own" as "(_ & %Hvv & _ & _ & _ & _ & N)".
    iMod (llctx_interp_make_guarded with "L") as (γ) "[H1 [H2 [#Ghalf #Halfback]]]";
      [solve_ndisj|].
    iAssert (ctask (advance_credits D) 1
      (⟨π, (π (uniq_prvar x0 ξi)).1 = prfn_den (lty_rfn lt x0 ζm []) π⟩ ∗
        fractional.half γ))%I with "[N H1]" as "T".
    { have [Hnc|Hc] : ¬ lty_is_cpd lt ∨ lty_is_cpd lt by (destruct (lty_is_cpd_dec lt); tauto).
      - (* A leaf referent, or a shared reference viewed as a place. *)
        destruct lt as [𝔅 ty| | | | | | |𝔅 lt' κ''| | | | | | | | |𝔄o lto tyo κo κlo| |Aa ka Hka tya wa lta|𝔅s ELs ltss| |];
          try (exfalso; apply Hnc; exact I); try done; try (by destruct Hw as (_ & _ & [] & _));
        try (match goal with Hn: ¬ lty_is_cpd (ShrBlocked ?lt' _) |- _ =>
          destruct (lty_ofty_case lt') as [[? ->]|Ho]; [|by exfalso; apply Hn] end).
        (* A shared-blocked referent: resolved to its current value. *)
        3: (iDestruct (uniq_res_shrblk E L κ _ _ _ 0 l' x0 ξi d g D tid
            with "LFT LCNT PROPH UNIQ TIME E Ghalf H1 ⧖ N") as "T"; [done|done|lia|lia|];
          iApply (ctask_mono with "[] T"); iIntros "(#Obs' & H1) !>"; iFrame "H1";
          iApply (proph_obs_impl with "Obs'")=> π /= ->; by rewrite /= prfn_den_inl).
        (* A blocked referent: pre-resolved through its reservation. *)
        2: (iEval (rewrite /= /uniq_blocked_uniq /=) in "N"; iDestruct "N" as "(_ & %d' & %g' & _ & C)").
        2: (iApply ctask_fupd;
          leaf_open "Ghalf" with "H1" as "[L back]"; [solve_ndisj|];
          iDestruct (Alv with "LCNT L E") as "#Lκ"; iMod ("back" with "L") as "H1";
          iDestruct (guards_transitive with "Ghalf Lκ") as "#Gκ";
          iMod (cpd_leaf_preresolve _ _ _ _ _ _ _ _ _ _ x0 with "LFT PROPH UNIQ Gκ H1 C")
            as "[#Obs' H1]"; [intros ??; by apply blk_rfn_dep|];
          rewrite /=; iModIntro; iModIntro; iIntros "_ !>"; iFrame "H1";
          iApply (proph_obs_impl with "Obs'")=> π ->; by rewrite /= prfn_den_inl).
        + iDestruct (uniq_res_leaf E L κ ty _ 0 l' x0 ξi d g D tid
            with "LFT LCNT PROPH UNIQ TIME E Ghalf H1 ⧖ N") as "T"; [done|lia|lia|by rewrite /= prfn_wit_in in Hvv|].
          iApply (ctask_mono with "[] T"). iIntros "(#Obs' & H1 & _) !>". iFrame "H1".
          iApply (proph_obs_impl with "Obs'")=> π /= ->. by rewrite /= prfn_den_inl.
        + iDestruct "N" as "(Incl & %d' & %g' & Hle & C & _)".
          iDestruct (uniq_res_leaf E L κ (shr_ty κ'' (lty_fold lt')) _ 0 l' x0 ξi d g D tid
            with "LFT LCNT PROPH UNIQ TIME E Ghalf H1 ⧖ [Incl Hle C]") as "T"; [done|lia|lia|by simpl in Hvv| |].
          { iFrame "Incl". iExists d', g'. iFrame. }
          iApply (ctask_mono with "[] T"). iIntros "(#Obs' & H1 & _) !>". iFrame "H1".
          iApply (proph_obs_impl with "Obs'")=> π /= ->. done.
      - rewrite (ty_vvalid_pmeta _ _ _ x0) in Hvv;
          [|by rewrite -/(prfn_pmeta _) lty_rfn_pmeta; [|exact (lty_wfg_pmok lt wpos_uref eq_refl Hw)]].
        iDestruct (uniq_res_cpd E L κ lt _ 0 l' x0 ξi ζm [] d g D tid
          with "LFT LCNT PROPH UNIQ TIME E Ghalf H1 ⧖ N") as "T"; [done..|lia|lia|done|].
        iApply (ctask_mono with "[] T"). iIntros "($ & $ & _) !>". done. }
    iApply (ctask_mono with "[H2] T").
    iIntros "(#Obs' & H1)".
    iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
    iModIntro. iFrame "L". iApply (proph_obs_impl with "Obs'")=>/= π Heq.
    rewrite uniq_bor_future_eq. exact Heq.
  Qed.

  (** The rule: the give-up in a step. *)
  Lemma type_giveup_vplace_uniq_instr {𝔄} E L I p κ (lt: lty 𝔄) :
    lctx_lft_alive E L κ → lctx_lft_alive E L (lty_sbl lt) → lty_no_opened lt = true →
    typed_instr E L I +[p ◁ₗ UniqLty lt κ] (Skip;; #☠)%E (λ _, +[])
      (λ post '-[x], λ mask π,
        uniq_bor_future x.1 π = prfn_den (lty_rfn lt (uniq_bor_current x.1) x.2 []) π →
        post -[] mask π).
  Proof.
    intros Alv Alvs Hnb.
    iIntros (tid post mask iκs [x []]) "#LFT #LCNT #TIME #PROPH #UNIQ #E L I [P _] Obs".
    iDestruct (tctx_elt_vplace_at with "P") as (v D Hp) "P".
    iAssert (⧖D)%I as "#⧖". { by iDestruct "P" as "(_ & $ & _)". }
    iDestruct (giveup_vplace_uniq_ctask with "LFT LCNT TIME PROPH UNIQ E L P") as "T"; [done..|].
    iApply (wp_skipn_ctask 1 (advance_credits D) D with "TIME ⧖ T"); [done|].
    iIntros "(#Obs' & L)". iExists -[]. iFrame "L I". iSplit; [done|].
    iCombine "Obs Obs'" as "Obs". iApply (proph_obs_impl with "Obs")=>/= π [Imp Heq].
    exact (Imp Heq).
  Qed.

  (** The give-up as a ghost change, paid with a package [⧗(S (S D))] at the depth [D] of the
      place. *)
  Lemma ghost_giveup_vplace_uniq {𝔄} E L κ (lt: lty 𝔄) x D tid v :
    lctx_lft_alive E L κ → lctx_lft_alive E L (lty_sbl lt) → lty_no_opened lt = true →
    llft_ctx -∗ lcnt_ctx -∗ time_ctx -∗ proph_ctx -∗ uniq_ctx -∗ elctx_interp E -∗
    llctx_interp L -∗ ⧗(S (S D)) -∗ vplace_at (UniqLty lt κ) x D tid v ={⊤}=∗
    llctx_interp L ∗
    ⟨π, uniq_bor_future x.1 π = prfn_den (lty_rfn lt (uniq_bor_current x.1) x.2 []) π⟩.
  Proof.
    intros Alv Alvs Hnb.
    iIntros "#LFT #LCNT #TIME #PROPH #UNIQ #E L ⧗ P".
    iAssert (⧖D)%I as "#⧖". { by iDestruct "P" as "(_ & $ & _)". }
    iDestruct (giveup_vplace_uniq_ctask with "LFT LCNT TIME PROPH UNIQ E L P") as "T"; [done..|].
    iMod (pkg_credits with "TIME ⧗ ⧖") as "[£ _]"; [solve_ndisj|].
    rewrite /ctask. iMod "T". iMod ("T" with "£") as "[$ $]". done.
  Qed.

End typing.
