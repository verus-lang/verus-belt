(** * Ghost changes of a place, paid in advance

  A place element [p ◁ₗ lt] is interpreted at some depth [D] ([vplace_own_eq]). The changes of
  the place type that keep the depth (the unfoldings and foldings of [place_puniq.v],
  [place_slice_uniq.v] and their instances) need, at that depth, later credits and cumulative
  time receipts. [vplace_ghost] states such a change as a fancy update of the place at its
  depth [D] ([vplace_at]), paid with [k] packages [⧗(S (S D))] (the cumulative receipt of a
  program step at [⧖D], [wp_cumulative_time_receipt_linear]). The packages can be collected by
  leading [Skip]s ([wp_skips_pkg]), so that a change can be done after an access, with no
  program step left (the projection rules of [place_proj_rules.v]). The typed instruction of a
  change takes its packages from its own program ([typed_instr_of_ghost2], [typed_instr_ghost_pre]). *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export type ltype lpath lty_wf pctx_acc vplace.
From lrust.typing Require Import type_context programs lft_contexts.
From guarding Require Import guard.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅: syn_type.

(** The largest value of [usize]. A slice of elements of a nonzero size has at most [max_usize]
    elements ([max_usize_len]: its bytes are at a valid range), so a rule with a cost per element
    of a slice pays it with the packages of [skips (c * max_usize)] for a static cost [c] per
    element. [max_usize] is not computed by tactics ([PTR_SIZE] is sealed). *)
Definition max_usize : nat := Z.to_nat (int_modulus usize - 1).
Global Arguments max_usize : simpl never.

Lemma max_usize_len l n sz : (0 < sz)%nat → ptr_valid_range l (n * sz) → (n ≤ max_usize)%nat.
Proof.
  rewrite /ptr_valid_range /max_usize. intros Hs [H0 H1].
  have : (n ≤ n * sz)%nat by nia. lia.
Qed.

Section ghost.
  Context `{!typeG Σ}.

  Global Instance skips_closed k e : Closed [] e → Closed [] (skips k e).
  Proof. intros ?. induction k; simpl; [done|]. by apply _. Qed.

  (** Each of the [k] steps of [skips k e] gives a time receipt and a later credit. *)
  Lemma wp_skips E k e Φ D :
    ↑advN ∪ ↑timeN ⊆ E → Closed [] e →
    time_ctx -∗ ⧖D -∗ (⧗k -∗ £k -∗ WP e @ E {{ Φ }}) -∗ WP skips k e @ E {{ Φ }}.
  Proof.
    iIntros (? ?) "#TIME #⧖ HW". iInduction k as [|k IH].
    - iMod cumulative_time_receipt_0 as "⧗". iMod lc_zero as "£". iApply ("HW" with "⧗ £").
    - cbn [skips]. wp_bind Skip.
      iApply (wp_cumulative_time_receipt_linear with "TIME ⧖"); [done|]. iIntros "⧗".
      iDestruct (cumulative_time_receipt_sep 1 (S D) with "⧗") as "[⧗c ⧗1]".
      iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗c ⧖") as "[_ £]";
        [solve_ndisj|].
      iDestruct (cumulative_time_receipt_mono 1 with "⧗1") as "⧗1"; [lia|].
      iDestruct (lc_weaken 1 with "£") as "£1"; [rewrite /advance_credits; lia|].
      wp_let. wp_let. iApply "IH". iIntros "⧗k £k". iApply ("HW" with "[⧗1 ⧗k] [£1 £k]").
      + iApply (cumulative_time_receipt_sep 1 k). iFrame.
      + iApply (lc_split 1 k). iFrame.
  Qed.

  (** Each of the [k] steps of [skips k e] gives a package [⧗(S (S D))] at [⧖D]. *)
  Lemma wp_skips_pkg E k e Φ D :
    ↑advN ∪ ↑timeN ⊆ E → Closed [] e →
    time_ctx -∗ ⧖D -∗ (⧗(k * S (S D)) -∗ WP e @ E {{ Φ }}) -∗ WP skips k e @ E {{ Φ }}.
  Proof.
    iIntros (? ?) "#TIME #⧖ HW". iInduction k as [|k IH].
    - iMod cumulative_time_receipt_0 as "⧗". iApply ("HW" with "⧗").
    - cbn [skips]. wp_bind Skip.
      iApply (wp_cumulative_time_receipt_linear with "TIME ⧖"); [done|]. iIntros "⧗1".
      wp_let. wp_let. iApply "IH". iIntros "⧗k". iApply "HW".
      iApply (cumulative_time_receipt_sep (S (S D)) (k * S (S D))). iFrame.
  Qed.

  (** The credits and the persistent receipt of a package. *)
  Lemma pkg_credits E D :
    ↑timeN ⊆ E → time_ctx -∗ ⧗(S (S D)) -∗ ⧖D ={E}=∗ £(advance_credits D) ∗ ⧖(S D).
  Proof.
    iIntros (?) "#TIME ⧗ #⧖". iDestruct (cumulative_time_receipt_sep 1 (S D) with "⧗") as "[⧗ _]".
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗ ⧖") as "[⧖S $]"; [done|].
    by rewrite Nat.add_1_r.
  Qed.

  (** Two packages from the same receipts. *)
  Lemma pkg_credits2 E D :
    ↑timeN ⊆ E → time_ctx -∗ ⧗(S (S D)) -∗ ⧖D ={E}=∗
      £(advance_credits D) ∗ £(advance_credits D) ∗ ⧖(S D).
  Proof.
    iIntros (?) "#TIME ⧗ #⧖". iDestruct (cumulative_time_receipt_sep 1 (S D) with "⧗") as "[⧗ ⧗']".
    iDestruct (cumulative_time_receipt_sep 1 D with "⧗'") as "[⧗' _]".
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗ ⧖") as "[⧖S $]"; [done|].
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗' ⧖") as "[_ $]"; [done|].
    by rewrite Nat.add_1_r.
  Qed.

  (** Packages at a depth are packages at any smaller depth. *)
  Lemma pkg_mono k k' D D' : k' * S (S D') ≤ k * S (S D) → ⧗(k * S (S D)) ⊢ ⧗(k' * S (S D')).
  Proof. intros. by apply cumulative_time_receipt_mono. Qed.

  Lemma pkg_split k k' D : ⧗((k + k') * S (S D)) ⊣⊢ ⧗(k * S (S D)) ∗ ⧗(k' * S (S D)).
  Proof. by rewrite Nat.mul_add_distr_r cumulative_time_receipt_sep. Qed.

  (** [k] batches [⧗c] pay [⧗c] for each element of a list of at most [k] elements. *)
  Lemma pkg_split_list {A} (xs: list A) k c :
    length xs ≤ k → ⧗(k * c) -∗ [∗ list] _ ∈ xs, ⧗c.
  Proof.
    iIntros (Hk) "⧗". iDestruct (cumulative_time_receipt_mono (length xs * c) with "⧗") as "⧗"; [nia|].
    clear Hk. iInduction xs as [|x xs IH]; [done|]. cbn [length big_opL].
    iDestruct (cumulative_time_receipt_sep c (length xs * c) with "⧗") as "[$ ⧗]".
    iApply ("IH" with "⧗").
  Qed.

  (** ** A place at its depth *)

  Definition vplace_at {𝔄} (lt: lty 𝔄) (x: ~~ (vplaceₛ 𝔄)) (D: nat) (tid: thread_id) (v: val)
      : iProp Σ :=
    ⌜lty_wf lt⌝ ∗ ⧖D ∗ ⧗(lty_vnrc lt) ∗ vroot_own lt (lty_vrfn lt x.1 x.2) D tid v.

  Lemma vplace_own_at {𝔄} (lt: lty 𝔄) x tid v : vplace_own lt x tid v ⊣⊢ ∃ D, vplace_at lt x D tid v.
  Proof.
    rewrite vplace_own_eq /vplace_at. iSplit.
    - iIntros "[% (%D & ? & ? & ?)]". iExists D. by iFrame.
    - iIntros "(%D & % & ? & ? & ?)". iSplit; [done|]. iExists D. iFrame.
  Qed.

  Lemma vplace_at_plug {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxVRoot K} (lt: lty 𝔅) x ζm D tid v :
    vplace_at (pctx_plug K lt) (x, ζm) D tid v ⊣⊢
      ⌜lty_wf (pctx_plug K lt)⌝ ∗ ⧖D ∗ ⧗(lty_vnrc (pctx_plug K lt)) ∗
      vroot_own (pctx_plug K lt) (pctx_vrfn K x ζm (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K)))
        D tid v.
  Proof. by rewrite /vplace_at /= lty_vrfn_plug. Qed.

  Lemma vplace_at_own_intro {𝔄} (lt: lty 𝔄) x D tid v : vplace_at lt x D tid v ⊢ vplace_own lt x tid v.
  Proof. rewrite vplace_own_at. iIntros "H". by iExists D. Qed.

  Lemma vplace_at_close {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxVRoot K} (lt: lty 𝔅) x ζm D tid v :
    lty_wf (pctx_plug K lt) →
    ⧖D -∗ ⧗(lty_vnrc (pctx_plug K lt)) -∗
    vroot_own (pctx_plug K lt) (pctx_vrfn K x ζm (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K)))
      D tid v -∗
    vplace_at (pctx_plug K lt) (x, ζm) D tid v.
  Proof. rewrite vplace_at_plug. iIntros (?) "⧖ ⧗ R". by iFrame. Qed.

  Lemma tctx_elt_vplace_at {𝔄} tid p (lt: lty 𝔄) x :
    tctx_elt_interp tid (p ◁ₗ lt) x ⊣⊢ ∃ v D, ⌜eval_path p = Some v⌝ ∗ vplace_at lt x D tid v.
  Proof.
    rewrite /tctx_elt_interp. setoid_rewrite vplace_own_at. iSplit.
    - iIntros "(%v & % & %D & H)". iExists v, D. by iFrame.
    - iIntros "(%v & %D & % & H)". iExists v. iSplit; [done|]. iExists D. iFrame.
  Qed.

  (** A place rooted at an owned location, at its depth. *)
  Lemma vplace_at_own {𝔄} n (lt: lty 𝔄) l bs x₀ ζm D tid v :
    vplace_at (OwnPtrLty n lt) (((l, bs), x₀), ζm) D tid v ⊣⊢
      ⌜lty_wf (OwnPtrLty n lt)⌝ ∗ ∃ d g, ⧖D ∗ ⧗(lty_num_receipts lt 0 0) ∗
        ⌜v = MLitV (ptr_value l (syn_pmeta x₀))⌝ ∗ ⌜oroot_ok l x₀⌝ ∗ vptr_ok l x₀ ∗ ⌜S d ≤ D ∧ g ≤ D⌝ ∗
        oroot_fr n x₀ l ∗ vroot_bown lt (lty_rfn lt x₀ ζm []) bs d g tid l.
  Proof.
    rewrite /vplace_at. iSplit.
    - iIntros "($ & ⧖ & ⧗ & %d & %g & -> & %Hvr & Vp & %Hle & Fr & Own)".
      iDestruct (vroot_bown_grfn_pmeta with "Own") as %Hpm. rewrite /prfn_pmeta in Hpm.
      rewrite (oroot_ok_pmeta l x₀ (prfn_wit (lty_rfn lt x₀ ζm []))) // in Hvr.
      iEval (rewrite (oroot_fr_pmeta n x₀ (prfn_wit (lty_rfn lt x₀ ζm []))) //) in "Fr".
      iEval (rewrite (vptr_ok_pmeta l (prfn_wit (lty_rfn lt x₀ ζm [])) x₀) //) in "Vp".
      iExists d, g. iFrame. iPureIntro. by rewrite /prfn_pmeta Hpm.
    - iIntros "($ & %d & %g & ⧖ & ⧗ & -> & %Hvr & Vp & %Hle & Fr & Own)".
      iDestruct (vroot_bown_grfn_pmeta with "Own") as %Hpm. rewrite /prfn_pmeta in Hpm.
      rewrite -(oroot_ok_pmeta l x₀ (prfn_wit (lty_rfn lt x₀ ζm []))) // in Hvr.
      iEval (rewrite -(oroot_fr_pmeta n x₀ (prfn_wit (lty_rfn lt x₀ ζm []))) //) in "Fr".
      iEval (rewrite (vptr_ok_pmeta l x₀ (prfn_wit (lty_rfn lt x₀ ζm []))) //) in "Vp".
      iFrame "⧖ ⧗". iExists d, g. iFrame. iPureIntro. by rewrite /prfn_pmeta Hpm.
  Qed.

  (** ** Ghost changes *)

  (** [vplace_ghost E L p lt T lt' T' k tr]: the place [p ◁ₗ lt] at its depth [D] and the
      context [T] become [p ◁ₗ lt'] at the same depth and [T'] by a fancy update, paid with [k]
      packages [⧗(S (S D))]. *)
  Definition vplace_ghost {𝔄 𝔄' 𝔄l 𝔄l'} (E: elctx) (L: llctx) (p: path) (lt: lty 𝔄)
      (T: tctx 𝔄l) (lt': lty 𝔄') (T': tctx 𝔄l') (k: nat)
      (tr: predl_trans (vplaceₛ 𝔄 :: 𝔄l) (vplaceₛ 𝔄' :: 𝔄l')) : Prop :=
    ∀ tid post mask x xl D v, eval_path p = Some v →
      llft_ctx -∗ lcnt_ctx -∗ time_ctx -∗ proph_ctx -∗ uniq_ctx -∗ elctx_interp E -∗
      llctx_interp L -∗ ⧗(k * S (S D)) -∗ vplace_at lt x D tid v -∗ tctx_interp tid T xl -∗
      ⟨π, tr post (x -:: xl) mask π⟩ ={⊤}=∗ ∃ x' xl', llctx_interp L ∗
        vplace_at lt' x' D tid v ∗ tctx_interp tid T' xl' ∗ ⟨π, post (x' -:: xl') mask π⟩.

  Lemma vplace_ghost_nil {𝔄 𝔄l} E L p (lt: lty 𝔄) (T: tctx 𝔄l) :
    vplace_ghost E L p lt T lt T 0 (λ post, post).
  Proof. iIntros (????????) "_ _ _ _ _ _ L _ P T Obs !>". iExists _, _. iFrame. Qed.

  Lemma vplace_ghost_seq {𝔄 𝔄1 𝔄2 𝔄l 𝔄l1 𝔄l2} E L p (lt: lty 𝔄) (lt1: lty 𝔄1) (lt2: lty 𝔄2)
      (T: tctx 𝔄l) (T1: tctx 𝔄l1) (T2: tctx 𝔄l2) k1 k2 tr1 tr2 :
    vplace_ghost E L p lt T lt1 T1 k1 tr1 → vplace_ghost E L p lt1 T1 lt2 T2 k2 tr2 →
    vplace_ghost E L p lt T lt2 T2 (k1 + k2) (λ post, tr1 (tr2 post)).
  Proof.
    iIntros (H1 H2 tid post mask x xl D v Hp) "#LFT #LCNT #TIME #PROPH #UNIQ #E L ⧗ P T Obs".
    iDestruct (pkg_split with "⧗") as "[⧗1 ⧗2]".
    iMod (H1 with "LFT LCNT TIME PROPH UNIQ E L ⧗1 P T Obs") as (x1 xl1) "(L & P & T & Obs)"; [done|].
    iApply (H2 with "LFT LCNT TIME PROPH UNIQ E L ⧗2 P T Obs"). done.
  Qed.

  Lemma vplace_ghost_seq_r {𝔄 𝔄1 𝔄2 𝔄l 𝔄l1 𝔄l2} E L p (lt: lty 𝔄) (lt1: lty 𝔄1) (lt2: lty 𝔄2)
      (T: tctx 𝔄l) (T1: tctx 𝔄l1) (T2: tctx 𝔄l2) k1 k2 tr1 tr2 :
    vplace_ghost E L p lt T lt1 T1 k1 tr1 → vplace_ghost E L p lt1 T1 lt2 T2 k2 tr2 →
    vplace_ghost E L p lt T lt2 T2 (k2 + k1) (λ post, tr1 (tr2 post)).
  Proof.
    iIntros (H1 H2 tid post mask x xl D v Hp) "LFT LCNT TIME PROPH UNIQ E L ⧗ P T Obs".
    iApply (vplace_ghost_seq _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 with "LFT LCNT TIME PROPH UNIQ E L [⧗] P T Obs");
      [done|]. by rewrite Nat.add_comm.
  Qed.

  Lemma vplace_ghost_mono {𝔄 𝔄' 𝔄l 𝔄l'} E L p (lt: lty 𝔄) (lt': lty 𝔄') (T: tctx 𝔄l)
      (T': tctx 𝔄l') k k' tr tr' :
    k ≤ k' → (∀ post xl mask π, tr' post xl mask π → tr post xl mask π) →
    vplace_ghost E L p lt T lt' T' k tr → vplace_ghost E L p lt T lt' T' k' tr'.
  Proof.
    iIntros (Hk Himp H tid post mask x xl D v Hp) "LFT LCNT TIME PROPH UNIQ E L ⧗ P T Obs".
    iApply (H with "LFT LCNT TIME PROPH UNIQ E L [⧗] P T [Obs]"); [done| |].
    - iApply (pkg_mono with "⧗"). nia.
    - iApply (proph_obs_impl with "Obs"). intros π. apply Himp.
  Qed.

  Lemma vplace_ghost_tr {𝔄 𝔄' 𝔄l 𝔄l'} E L p (lt: lty 𝔄) (lt': lty 𝔄') (T: tctx 𝔄l)
      (T': tctx 𝔄l') k tr tr' :
    (∀ post xl mask π, tr' post xl mask π → tr post xl mask π) →
    vplace_ghost E L p lt T lt' T' k tr → vplace_ghost E L p lt T lt' T' k tr'.
  Proof. intros. by eapply vplace_ghost_mono. Qed.

  Lemma vplace_ghost_tr_eq {𝔄 𝔄' 𝔄l 𝔄l'} E L p (lt: lty 𝔄) (lt': lty 𝔄') (T: tctx 𝔄l)
      (T': tctx 𝔄l') k tr tr' :
    vplace_ghost E L p lt T lt' T' k tr →
    (∀ post xl mask π, tr' post xl mask π → tr post xl mask π) →
    vplace_ghost E L p lt T lt' T' k tr'.
  Proof. intros. by eapply vplace_ghost_mono. Qed.

  Lemma vplace_ghost_wf {𝔄 𝔄' 𝔄l 𝔄l'} E L p (lt: lty 𝔄) (lt': lty 𝔄') (T: tctx 𝔄l)
      (T': tctx 𝔄l') k tr :
    (lty_wf lt → vplace_ghost E L p lt T lt' T' k tr) → vplace_ghost E L p lt T lt' T' k tr.
  Proof.
    iIntros (H tid post mask x xl D v Hp) "LFT LCNT TIME PROPH UNIQ E L ⧗ P T Obs".
    iDestruct "P" as "[% P]". iApply (H with "LFT LCNT TIME PROPH UNIQ E L ⧗ [$P //] T Obs"); done.
  Qed.

  Lemma vplace_ghost_frame {𝔄 𝔄' 𝔄l 𝔄l' ℭl} E L p (lt: lty 𝔄) (lt': lty 𝔄') (T: tctx 𝔄l)
      (T': tctx 𝔄l') (Tf: tctx ℭl) k tr :
    vplace_ghost E L p lt T lt' T' k tr →
    vplace_ghost E L p lt (T h++ Tf) lt' (T' h++ Tf) k (trans_upper tr).
  Proof.
    iIntros (H tid post mask x xl D v Hp) "LFT LCNT TIME PROPH UNIQ E L ⧗ P T Obs".
    move: (papp_ex xl)=> [al [cl ->]]. iDestruct "T" as "[T Tf]".
    iMod (H with "LFT LCNT TIME PROPH UNIQ E L ⧗ P T [Obs]") as (x' bl) "(L & P & T & Obs)"; [done| |].
    { iApply proph_obs_eq; [|done]=> ?. by rewrite /trans_upper /= papp_sepl papp_sepr. }
    iModIntro. iExists x', (bl -++ cl). iFrame.
  Qed.

  (** ** Typed instructions of ghost changes *)

  (** A ghost change before an instruction, its packages from [k] leading [Skip]s. *)
  Lemma typed_instr_ghost_pre {𝔄 𝔄' 𝔄l 𝔄l' 𝔅l} E L I p (lt: lty 𝔄) (lt': lty 𝔄') (T: tctx 𝔄l)
      (T': tctx 𝔄l') (T2: val → tctx 𝔅l) k tr e tr2 :
    Closed [] e → vplace_ghost E L p lt T lt' T' k tr →
    typed_instr E L I (p ◁ₗ lt' +:: T') e T2 tr2 →
    typed_instr E L I (p ◁ₗ lt +:: T) (skips k e) T2 (λ post, tr (tr2 post)).
  Proof.
    iIntros (Hc Hg H2 tid post mask iκs [x xl]) "#LFT #LCNT #TIME #PROPH #UNIQ #E L I [P T] Obs".
    iDestruct (tctx_elt_vplace_at with "P") as (v D Hp) "P".
    iDestruct "P" as "(% & #⧖ & P)".
    iApply (wp_skips_pkg _ _ _ _ _ ltac:(solve_ndisj) Hc with "TIME ⧖"). iIntros "⧗".
    iApply fupd_wp.
    iMod (Hg with "LFT LCNT TIME PROPH UNIQ E L ⧗ [P] T Obs") as (x' xl') "(L & P & T & Obs)";
      [done|by iFrame "∗#%"|].
    iModIntro. iApply (H2 with "LFT LCNT TIME PROPH UNIQ E L I [P T] Obs"). iFrame "T".
    iApply tctx_elt_vplace_at. iExists v, D. by iFrame.
  Qed.

  (** A ghost change of two packages as the instruction [Seq Skip Skip]. *)
  Lemma typed_instr_of_ghost2 {𝔄 𝔄' 𝔄l 𝔄l'} E L I p (lt: lty 𝔄) (lt': lty 𝔄') (T: tctx 𝔄l)
      (T': tctx 𝔄l') tr :
    vplace_ghost E L p lt T lt' T' 2 tr →
    typed_instr E L I (p ◁ₗ lt +:: T) (Seq Skip Skip) (const (p ◁ₗ lt' +:: T')) tr.
  Proof.
    iIntros (H tid post mask iκs [x xl]) "#LFT #LCNT #TIME #PROPH #UNIQ #E L I [P T] Obs".
    iDestruct (tctx_elt_vplace_at with "P") as (v D Hp) "P".
    iDestruct "P" as "(% & #⧖ & P)".
    rewrite (_: Seq Skip Skip = skips 1 Skip); [|done].
    iApply (wp_skips_pkg _ 1 Skip _ _ ltac:(solve_ndisj) ltac:(apply _) with "TIME ⧖"). iIntros "⧗1".
    iApply wp_fupd.
    iApply (wp_cumulative_time_receipt_linear with "TIME ⧖"); [solve_ndisj|]. iIntros "⧗2".
    wp_let.
    iMod (H with "LFT LCNT TIME PROPH UNIQ E L [⧗1 ⧗2] [P] T Obs") as (x' xl') "(L & P & T & Obs)";
      [done|iApply (pkg_split 1 1); iFrame "⧗1"; rewrite Nat.mul_1_l; iExact "⧗2"|by iFrame "∗#%"|].
    iExists (x' -:: xl'). iFrame "L I T Obs".
    iApply tctx_elt_vplace_at. iExists v, D. by iFrame.
  Qed.

  (** A ghost change of [k + 2] packages as the instruction [skips k (Seq Skip Skip)]. *)
  Lemma typed_instr_of_ghost_skips {𝔄 𝔄' 𝔄l 𝔄l'} E L I p (lt: lty 𝔄) (lt': lty 𝔄') (T: tctx 𝔄l)
      (T': tctx 𝔄l') k tr :
    vplace_ghost E L p lt T lt' T' (k + 2) tr →
    typed_instr E L I (p ◁ₗ lt +:: T) (skips k (Seq Skip Skip)) (const (p ◁ₗ lt' +:: T')) tr.
  Proof.
    iIntros (H tid post mask iκs [x xl]) "#LFT #LCNT #TIME #PROPH #UNIQ #E L I [P T] Obs".
    iDestruct (tctx_elt_vplace_at with "P") as (v D Hp) "P".
    iDestruct "P" as "(% & #⧖ & P)".
    rewrite (_: Seq Skip Skip = skips 1 Skip); [|done].
    iApply (wp_skips_pkg _ k (skips 1 Skip) _ _ ltac:(solve_ndisj) ltac:(apply _) with "TIME ⧖").
    iIntros "⧗k".
    iApply (wp_skips_pkg _ 1 Skip _ _ ltac:(solve_ndisj) ltac:(apply _) with "TIME ⧖"). iIntros "⧗1".
    iApply wp_fupd.
    iApply (wp_cumulative_time_receipt_linear with "TIME ⧖"); [solve_ndisj|]. iIntros "⧗2".
    wp_let.
    iMod (H with "LFT LCNT TIME PROPH UNIQ E L [⧗1 ⧗2 ⧗k] [P] T Obs") as (x' xl') "(L & P & T & Obs)";
      [done| |by iFrame "∗#%"|].
    { iApply (pkg_split k 2). iFrame "⧗k". iApply (pkg_split 1 1). iFrame "⧗1".
      rewrite Nat.mul_1_l. iExact "⧗2". }
    iExists (x' -:: xl'). iFrame "L I T Obs".
    iApply tctx_elt_vplace_at. iExists v, D. by iFrame.
  Qed.
End ghost.
