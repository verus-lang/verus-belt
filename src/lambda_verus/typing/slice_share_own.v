(** * The compound unblock of a slice node of a place rooted at an owned location

The compound unblock of [unblock_tctx_vplace_slice_comp] ([place_share_comp.v]) on an owned path
([PctxOwnedPath K], e.g. a [Box<[T]>] value): after [α], the parts shared-blocked at [α] of the
slice node at the hole ([slty_cunblk]: a uniform slice whose column is shared, its split parts,
arrays) are given back. No receipt is needed on an owned path. *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export place_share_comp.
From lrust.typing Require Import type_context programs lft_contexts uniq_util own value_ctx place_own
  place_puniq lty_wf pctx_tree.
Set Default Proof Using "Type".

Section slice_share_own.
  Context `{!typeG Σ}.

  Lemma unblock_tctx_oplace_slice_comp {𝔅 𝔄 𝔄l 𝔄l'} p n α (K: pctx (sliceₛ 𝔅) 𝔄) `{!PctxOwnedPath K}
      (lt lt': lty (sliceₛ 𝔅)) (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
    slty_cunblk α _ lt lt' → pctx_hnsl K → unblock_tctx E L α T T' f →
    unblock_tctx E L α (p ◁ₗown{n} pctx_plug K lt +:: T) (p ◁ₗown{n} pctx_plug K lt' +:: T')
      (λ π '(x -:: xl), λ '(x' -:: xl'), x' = x ∧ f π xl xl').
  Proof.
    iIntros (Hu Hh Un G tid [x xl] ?) "#LFT #LCNT #TIME #PROPH #UNIQ #E #L G #†α /=[(%v & %Hp & Own) T]".
    have Hx : lty_xcunblk α lt lt' by right.
    destruct x as [[[l bs0] x₀] ζm].
    iDestruct "Own" as (Hwf D d g) "(#⧖0 & ⧗ & -> & %Hvr & Vp & %Hle & Fr & Own)".
    have ? : PctxSwf K by apply (pctx_swf_of_wf (POwn n K) lt).
    iMod (Un with "LFT LCNT TIME PROPH UNIQ E L G †α T") as (dT xl') "[#⧖T ToT']".
    rewrite lty_rfn_plug.
    iDestruct (vroot_bown_gplug_pmeta with "Own") as %Hpm.
    iDestruct (vroot_bown_gplug_open_rfn with "Own") as (tπh bkh) "(L1 & Rest & _)"; [by destruct Hvr|].
    iDestruct (bi.persistent_entails_r _ _ (vroot_bframe_hole_bk K _ _ _ _ _ _ _ _ _ _ _ _ _)
      with "Rest") as "[Rest [%Hhf _]]".
    iEval (rewrite -(xcunblk_vxexcl _ _ _ Hx)) in "Rest".
    iDestruct (xcunblk_bown with "†α L1") as "L1"; [done|done|].
    iMod (fupd_mask_mono with "L1") as "L1"; [rewrite /lazyE; solve_ndisj|].
    iModIntro. iExists dT, ((((l, bs0), x₀), ζm) -:: xl'). iSplitR; [done|].
    iApply (step_fupd_wand with "ToT'"). iIntros "ToT'".
    iApply (step_fupdN_wand with "ToT'"). iIntros ">(G & T' & #Obs')".
    iModIntro. iFrame "G T'". iSplitR "Obs'".
    { rewrite /tctx_elt_interp. iExists _. iSplit; [done|].
      iSplit; [iPureIntro; eapply (lty_wf_plug_change (POwn n K) lt lt'); [exact Hwf| |];
        [eapply xcunblk_wfg; [done|]; by apply (lty_wf_plug (POwn n K) lt Hwf)|
         by apply (xcunblk_fold α)]|].
      iExists D, d, g.
      iFrame "⧖0".
      rewrite (_ : lty_num_receipts (pctx_plug K lt') 0 0 = lty_num_receipts (pctx_plug K lt) 0 0);
        last first.
      { rewrite !lty_num_receipts_plug /= pctx_ne_owned (proj2 (proj2 (cunblk_nrc_gen α)) _ _ _ Hu). done. }
      iFrame "⧗ Fr Vp". iSplit; [done|]. iSplit; [done|]. iSplit; [done|].
      rewrite lty_rfn_plug (xcunblk_rfn _ _ _ Hx).
      iApply (vroot_bown_gplug_close with "L1 [Rest]");
        [rewrite -(xcunblk_rfn _ _ _ Hx); apply lty_rfn_lshape|..]. by rewrite Hpm. }
    iApply (proph_obs_impl with "Obs'")=> π Hf. by split.
  Qed.
End slice_share_own.
