(** * Writing a place

  One rule, [type_write_place_instr], writes a value [pb ◁ᵥ ty'] into the place [lt] at the
  hole of any writable place rooted at a value ([p ◁ₗ pctx_plug K lt], [vplace.v]), with
  the instruction [pctx_vexpr K p <-{ty_mty ty'} pb] ([write], a typed [Store]). The
  context [K] may mix fields, sums, owned pointers and unique borrows in any order and
  nesting (no shared reference and no resolved unique borrow on the path, [PctxNoShr]); its
  root step is an owned pointer (a place rooted at an owned location, [p ◁ₗown{n} …]) or a
  unique borrow ([PctxVRoot]). The old value of a leaf [OfTy ty] is resolved
  ([lty_wres E L lt Φ]: [resolve E L ty Φ]; nothing for any other place); the lifetimes
  needed to access the hole must be alive ([pctx_lft], [pctx_acc.v]: the enclosing unique
  borrows, [static] if there is none).

  - The place and the new type ([pctx_wty K lt ty' K' f]): any place that owns its bytes
    ([lty_forget]: no blocked or shared-blocked leaf outside the pointees
    of its pointers; compound places included) is overwritten by a leaf of its folded type
    ([pctx_wty_keep]: the new context is [K] and the new value of the place
    [pctx_set K x b]), or, if the path is owned (no unique borrow, [PctxOwnedPath], so the
    root is an owned pointer) and has no sum ([pctx_no_sum]: the payload of a sum place has
    the type of its variant), by a leaf of any type of the same layout (a strong update,
    [pctx_wty_retype]: the context is retyped, [pctx_retype], the value [pctx_reset K x b]),
    e.g. to initialize an uninitialized leaf [↯ n]. What the old place holds behind its
    pointers is leaked; the open tokens of its opened nodes are lost. The leaf cases
    [pctx_wty_same], [pctx_wty_strong], [pctx_wty_moved] and [pctx_wty_res] are
    instances.
  - No [Skip]: the first program step (of the address) gives the credits to open the
    enclosing borrows and the cumulative time receipts to raise the depths of the place to
    the depth of the new value.

  The access to the hole is [wp_vplace_wacc]: from the place, the old contents of the hole
  ([lty_wold]) and a closer for a new value of the new type ([vplace_wcloser]); by the
  position of the hole: a leaf [OfTy] ([wp_vplace_wacc_same]), a hole in [Owned] mode
  ([wp_vplace_wacc_owned]), the whole referent of a unique borrow
  ([wp_vplace_wacc_uniq]), and a strong update on an owned path ([wp_vplace_wacc_own]). It
  is used by the byte copies too ([place_memcpy.v]). *)

From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export type ltype lpath pctx_acc vplace place_own lty_forget.
From lrust.typing Require Import pctx_tree pctx_retype bmask_plug.
From lrust.util Require Import proph_bor.
From lrust.typing Require Import type_context programs lft_contexts uniq_util uniq_bor own shr_bor bytes_layout value_ctx unit uninit freeable_util place_puniq place_deep.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅: syn_type.


(** * The new type of a written leaf *)

Section pctx_wty.
  Context `{!typeG Σ}.

  (** Writing a value of type [ty'] into the place [lt] at the hole of [K] gives the
      context [K'] and the value [f x b] of the place (from its value [x] and the new
      value [b] of the hole). The place must own its bytes ([lty_forget]: no blocked or
      shared-blocked leaf outside the pointees of its pointers); it is
      overwritten by a leaf, of its folded type ([pctx_wty_keep], where the unions of the byte
      region of the hole have no valid sibling of its field, [PctxUExcl K]), or, on an owned
      path without sums, of any type of the same layout ([pctx_wty_retype], retyping the
      context).
      What the place holds behind its pointers is leaked, and the open tokens of its opened
      nodes are lost (their lifetimes can no longer be ended). *)
  Inductive pctx_wty {𝔅 𝔄} (K: pctx 𝔅 𝔄) :
      ∀ {𝔅' 𝔄'}, lty 𝔅 → type 𝔅' → pctx 𝔅' 𝔄' → (~~𝔄 → ~~𝔅' → ~~𝔄') → Prop :=
  | pctx_wty_keep (lt: lty 𝔅) : PctxUExcl K → lty_forget lt → pctx_wty K lt (lty_fold lt) K (pctx_set K)
  | pctx_wty_retype (lt: lty 𝔅) {𝔅'} (ty': type 𝔅') :
      lty_forget lt → pctx_owned K → pctx_no_sum K →
      ty_bsize ty' = lty_size lt → ty_align ty' = syn_align 𝔅 → syn_kind 𝔅' = syn_kind 𝔅 →
      pctx_wty K lt ty' (pctx_retype K 𝔅') (pctx_reset K).

  (** The leaves: a leaf [OfTy ty] keeps its type, or, on an owned path without sums, gets
      any type of the same size; a moved-out leaf [Moved ty] is re-initialized likewise; a
      resolved leaf [OfRes ty] gets a value of [ty]. *)
  Lemma pctx_wty_same {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxUExcl K} (ty: type 𝔅) : pctx_wty K (OfTy ty) ty K (pctx_set K).
  Proof. by apply (pctx_wty_keep K (OfTy ty)). Qed.

  Lemma pctx_wty_strong {𝔅 𝔄} (K: pctx 𝔅 𝔄) (ty: type 𝔅) {𝔅'} (ty': type 𝔅') :
    pctx_owned K → pctx_no_sum K → ty_bsize ty' = ty_bsize ty → ty_align ty' = ty_align ty →
    syn_kind 𝔅' = syn_kind 𝔅 →
    pctx_wty K (OfTy ty) ty' (pctx_retype K 𝔅') (pctx_reset K).
  Proof.
    intros ?? Hs Ha ?. apply pctx_wty_retype; [done..| |by rewrite Ha ty_align_eq|done].
    by rewrite Hs (lty_size_ty _ ty).
  Qed.

  Lemma pctx_wty_moved {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxUExcl K} (ty: type 𝔅) : pctx_wty K (Moved ty) ty K (pctx_set K).
  Proof. by apply (pctx_wty_keep K (Moved ty)). Qed.

  Lemma pctx_wty_res {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxUExcl K} (ty: type 𝔅) : pctx_wty K (OfRes ty) ty K (pctx_set K).
  Proof. by apply (pctx_wty_keep K (OfRes ty)). Qed.

  Lemma pctx_wty_bsize {𝔅 𝔄 𝔅' 𝔄'} (K: pctx 𝔅 𝔄) lt (ty': type 𝔅') (K': pctx 𝔅' 𝔄') f :
    pctx_wty K lt ty' K' f → ty_bsize ty' = lty_size lt.
  Proof. destruct 1 as [lt ??|lt ?? ??? Hsz]; [by rewrite (lty_size_ty _ (lty_fold lt))|done]. Qed.

  (** The alignment of the new type is that of the place. *)
  Lemma pctx_wty_align {𝔅 𝔄 𝔅' 𝔄'} (K: pctx 𝔅 𝔄) lt (ty': type 𝔅') (K': pctx 𝔅' 𝔄') f :
    pctx_wty K lt ty' K' f → ty_align ty' = syn_align 𝔅.
  Proof. destruct 1 as [lt ??|lt ?? ???? Ha]; [by rewrite ty_align_eq|done]. Qed.

  (** The old contents of a place that is overwritten and owns its bytes ([lty_forget]): its
      interpretation in [Owned] mode, at an unblocked refinement. *)
  Definition lty_wold_fg {𝔅} (lt: lty 𝔅) (dh gh: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    ∃ o iv m r, ⌜lty_forget lt ∧ lty_rok lt (lty_pat lt) r⌝ ∗
      ltype_own_ogcp o false false iv lt (Owned m) (lty_pat lt) r dh gh tid l.

  (** The old contents of a written place: the bytes and the ownership of the value of a leaf
      [OfTy ty], without laters; [lty_wold_fg] for any other place. *)
  Definition lty_wold {𝔅} (lt: lty 𝔅) : ~~𝔅 → nat → nat → thread_id → thin_ptr → iProp Σ :=
    match lt in lty 𝔅 return ~~𝔅 → nat → nat → thread_id → thin_ptr → iProp Σ with
    | OfTy ty => λ y dh gh tid l, cbytes ty y l ∗ ty_gho_own ty y dh gh tid
    | lt => λ _ dh gh tid l, lty_wold_fg lt dh gh tid l
    end%I.

  Lemma lty_wold_nofty {𝔅} (lt: lty 𝔅) y dh gh tid l :
    lty_ofty lt = false → lty_wold lt y dh gh tid l = lty_wold_fg lt dh gh tid l.
  Proof. by destruct lt. Qed.

  (** The resolution of the old value of a written place: [resolve] for a leaf [OfTy ty],
      nothing for any other place (e.g. [lty_wres_moved], [lty_wres_res]); to learn about the
      old value of a compound place, resolve it first ([type_resolve_place_instr]). *)
  Definition lty_wres {𝔅} (E: elctx) (L: llctx) (lt: lty 𝔅) (Φ: ~~𝔅 → proph_asn → Prop) :
      Prop :=
    match lt in lty 𝔅 return (~~𝔅 → proph_asn → Prop) → Prop with
    | OfTy ty => λ Φ, resolve E L ty Φ
    | _ => λ Φ, ∀ x π, Φ x π
    end Φ.

  Lemma lty_wres_nofty {𝔅} E L (lt: lty 𝔅) Φ :
    lty_ofty lt = false → lty_wres E L lt Φ → ∀ x π, Φ x π.
  Proof. by destruct lt. Qed.

  Lemma lty_wres_moved {𝔅} E L (ty: type 𝔅) : lty_wres E L (Moved ty) (λ _ _, True).
  Proof. done. Qed.
  Lemma lty_wres_res {𝔅} E L (ty: type 𝔅) : lty_wres E L (OfRes ty) (λ _ _, True).
  Proof. done. Qed.
  (** Resolving the old contents of a written place, which gives its bytes (the cells in
      the bytes are dropped, [mem_cell_forget]). *)
  Lemma lty_wold_resolve {𝔅} E L (lt: lty 𝔅) Φ y dh gh D tid l G F :
    lty_wres E L lt Φ → Timeless G → dh ≤ D → gh ≤ D →
    ↑Nllft ∪ ↑prophN ∪ ↑uniqN ∪ ↑gmbN ∪ lazyE ∪ ↑gcellsN ⊆ F →
    llft_ctx -∗ lcnt_ctx -∗ proph_ctx -∗ uniq_ctx -∗ time_ctx -∗ elctx_interp E -∗
    (G &&{↑NllftG}&&> llctx_interp L) -∗ G -∗ gcells_ctx -∗
    £(1 + (1 + D * (D + 1)) + 1) -∗ lty_wold lt y dh gh tid l ={F}=∗
      ⟨π, Φ y π⟩ ∗ G ∗ ∃ bs, l ↦b bs ∗ ⌜length bs = lty_size lt⌝ ∗ ⌜thin_ptr_aligned l (syn_align 𝔅)⌝.
  Proof.
    iIntros (Rslv ? Hdh Hgh HF) "#LFT #LCNT #PROPH #UNIQ #TIME #E #L G #GC [[£r £s] £f] Old".
    destruct (lty_ofty_case lt) as [[ty ->]|Hn].
    - simpl in Rslv. iDestruct "Old" as "[Pt Gho]". iDestruct (bytes_own_aligned with "Pt") as %Hal.
      iDestruct (Rslv _ F with "LFT LCNT PROPH UNIQ TIME E L G Gho") as "ToObs"; [set_solver|].
      iMod (lc_fupd_elim_later with "£r ToObs") as "ToObs".
      iMod "ToObs".
      iDestruct (lc_step_fupdN_elim_later with "[£s] ToObs") as "ToObs".
      { iApply (lc_weaken with "£s"). nia. }
      iMod "ToObs" as ">[$ $]".
      iMod (bytes_own_forget with "GC £f Pt") as (bs) "[Hbs %Hlen]"; [set_solver|].
      iModIntro. iExists bs. iFrame. rewrite ty_align_eq in Hal. by rewrite Hlen (lty_size_ty _ ty).
    - rewrite lty_wold_nofty //. iDestruct "Old" as (o iv m r [Hfg Hrok]) "Old". iFrame "G".
      iMod (ltype_own_fg with "GC £f Old") as "((%bs & Hbs & %Hlen & _) & %Hal & _)";
        [set_solver|done|done|].
      iModIntro. iSplitR; [iApply proph_obs_true=> π; by apply (lty_wres_nofty E L lt)|].
      iExists bs. by iFrame.
  Qed.
End pctx_wty.

(** * The access to a written leaf *)

Section write_acc.
  Context `{!typeG Σ}.

  (** The closer of the access: a new value [y'] of the new type at its frozen bytes [fb],
      with its cells and its ownership, at new depths; the bytes [fb] are written into the
      records above the hole ([pctx_bset]). *)
  Definition vplace_wcloser {𝔅 𝔄 𝔅' 𝔄'} (K: pctx 𝔅 𝔄) (ty': type 𝔅') (K': pctx 𝔅' 𝔄')
      (f: ~~𝔄 → ~~𝔅' → ~~𝔄') (x₀: ~~𝔄) (ζm: blk_map) (D: nat) (tid: thread_id) (v: val)
      (l: thin_ptr) (E: coPset) (G: iProp Σ) : iProp Σ :=
    ∀ y' fb dh' gh' D', ⌜D ≤ D' ∧ dh' + pctx_dlev K ≤ D' ∧ gh' ≤ D'⌝ -∗ ⧖D' -∗
      bytes_frz ty' l y' fb -∗ ty_gho_own ty' y' dh' gh' tid ={E}=∗
      vplace_at (pctx_plug K' (OfTy ty')) (pctx_bset K' (f x₀ y') 0 fb, ζm) D' tid v ∗ G.

  (** The type is kept: the access of [vplace_leaf_acc] ([place_deep.v]), below any number
      of unique borrows, in both modes of the hole. *)
  Lemma wp_vplace_wacc_same {𝔅 𝔄} `{!Sized 𝔅} E (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxVRoot K}
      `{!PctxUExcl K} (ty: type 𝔅) x₀ ζm D tid p v (G: iProp Σ) Φ :
    Timeless G → lazyE ⊆ E → eval_path p = Some v → lty_wf (pctx_plug K (OfTy ty)) →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[pctx_lft K]) -∗ G -∗
    £(3 * D + 5) -∗ ⧖D -∗ ⧗(lty_vnrc (pctx_plug K (OfTy ty))) -∗
    vroot_own (pctx_plug K (OfTy ty)) (pctx_vrfn K x₀ ζm (inl (PlaceIn (pctx_get K x₀)))) D
      tid v -∗
    (∀ (l: thin_ptr) dh gh, ⌜dh + pctx_dlev K ≤ D ∧ gh ≤ D⌝ -∗
      (∃ B, ⌜pctx_in K x₀ ∧ pctx_bagree K x₀ B⌝ ∗ bytes_frz ty l (pctx_get K x₀) B) -∗
      ty_gho_own ty (pctx_get K x₀) dh gh tid -∗
      vplace_wcloser K ty K (pctx_set K) x₀ ζm D tid v l E G -∗ Φ #l) -∗
    WP pctx_vexpr K p @ E {{ Φ }}.
  Proof.
    iIntros (? HE Hp Hwf) "#LFT #PROPH #UNIQ #Gu G £ #⧖ ⧗p Own HΦ".
    iMod (vplace_leaf_acc K ty x₀ ζm D tid v E G with "LFT PROPH UNIQ Gu G £ Own")
      as (G' dh gh bss) "(% & G' & -> & %Hdh & #G'u & Pt1 & Gho1 & P & Cl)"; [done|done|].
    destruct Hdh as (Hdh & Hgh & Hin).
    iApply (wp_wand with "[P G']").
    { iApply (wp_pctx_vbptrs E K (lty_size (OfTy ty)) G' x₀ bss p True%I with "[G'] P");
        [etrans; [|exact HE]; apply lazyE_NllftG|by eapply pctx_mok_of_wf|].
      iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->". by iFrame. }
    iIntros (w) "(-> & _ & G' & P)".
    iApply ("HΦ" with "[%] [Pt1] Gho1"); [done| |].
    { iDestruct "Pt1" as (B HB) "Pt1". iExists B. by iFrame "Pt1". }
    rewrite /vplace_wcloser.
    iIntros (y' fb dh' gh' D' HD) "#⧖' Pt Gho".
    iMod ("Cl" $! y' fb dh' gh' D' with "[//] ⧖' G' P Pt Gho") as "[Own $]".
    iModIntro. iApply (vplace_at_close K _ _ _ D' with "⧖' ⧗p"); [done|].
    rewrite pctx_get_bset pctx_get_set //. rewrite pctx_bset_set //; [|by rewrite !syn_pmeta_sized].
    rewrite pctx_vrfn_set //. by apply pctx_in_bset.
  Qed.

  (** A place that owns its bytes is well-formed where the leaf of its folded type is. *)
  Lemma lty_wfg_forget_ofty s {𝔅} (lt: lty 𝔅) (ty: type 𝔅) :
    lty_forget lt → lty_wfg s lt → lty_wfg s (OfTy ty).
  Proof.
    intros Hfg. destruct (lty_ofty_case lt) as [[ty0 ->]|Hn]; [done|].
    apply lty_wfg_fold_ofty; [by apply lty_forget_nsnode|by destruct lt].
  Qed.

  (** The access to a place that owns its bytes ([lty_forget]) at a hole in [Owned] mode
      ([pctx_uend K = None]: not the whole referent of a unique borrow): its interpretation
      ([lty_wold_fg]); the closer puts a leaf of its folded type. *)
  Lemma wp_vplace_wacc_owned {𝔅 𝔄} `{!Sized 𝔅} E (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxVRoot K}
      `{!PctxUExcl K} (lt: lty 𝔅) x₀ ζm D tid p v (G: iProp Σ) Φ :
    lty_forget lt → Timeless G → lazyE ⊆ E → eval_path p = Some v → lty_wf (pctx_plug K lt) →
    pctx_uend K = None →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[pctx_lft K]) -∗ G -∗
    £(3 * D + 5) -∗ ⧖D -∗ ⧗(lty_vnrc (pctx_plug K lt)) -∗
    vroot_own (pctx_plug K lt)
      (pctx_vrfn K x₀ ζm (lty_rfn lt (pctx_get K x₀) ζm (pctx_vpath K))) D tid v -∗
    (∀ (l: thin_ptr) dh gh, ⌜dh + pctx_dlev K ≤ D ∧ gh ≤ D⌝ -∗
      lty_wold_fg lt dh gh tid l -∗
      vplace_wcloser K (lty_fold lt) K (pctx_set K) x₀ ζm D tid v l E G -∗ Φ #l) -∗
    WP pctx_vexpr K p @ E {{ Φ }}.
  Proof.
    iIntros (Hfg ? HE Hp Hwf Hu) "#LFT #PROPH #UNIQ #Gu G £ #⧖ ⧗p Own HΦ".
    have Hwf' : lty_wf (pctx_plug K (OfTy (lty_fold lt))).
    { eapply lty_wf_plug_change; [exact Hwf| |done].
      apply (lty_wfg_forget_ofty _ _ _ Hfg), (lty_wf_plug K _ Hwf). }
    have Hok : lty_hok K (OfTy (lty_fold lt)) by apply lty_hok_hole_of_wf, (lty_wf_plug K _ Hwf').
    have Hdl: 1 ≤ pctx_dlev K by apply pctx_vroot_dlev.
    iDestruct (lc_weaken (pctx_vacc_cred K D) with "£") as "£a"; [have := pctx_vacc_cred_le K D; nia|].
    iMod (vroot_xbacc K lt with "LFT PROPH UNIQ Gu G £a Own")
      as (G' dh gh tπh bkh bss) "(% & G' & #G'G & -> & %Hdh & %Hagr & #(_ & %Hbk & _) & H & P & #UI & Cl)";
      [done|done|apply lty_rfn_pmeta, (lty_pmok_of_wf K lt Hwf)|solve_lshape| |].
    { intros _ _. split; [done|]. left. split_and!; [by apply sized|done|by apply lty_pat_tok]. }
    have -> : bkh = [] by apply Hbk.
    destruct Hdh as (Hdh & Hgh & Hin).
    iDestruct (pctx_vbptrs_valid K _ with "P") as %HlK; [apply sized|].
    iEval (rewrite (pctx_kind_owned K) //) in "H". iEval (rewrite /hole_bown) in "H".
    iEval (rewrite /pctx_vbcloser_gen (pctx_kind_owned K) //) in "Cl". iEval (rewrite /hole_bown) in "Cl".
    iDestruct (ltype_bown_len with "H") as %Hlh; [by rewrite syn_vbsize_sized|].
    rewrite syn_vbsize_sized in Hlh; [|apply sized].
    iAssert (lty_wold_fg lt dh gh tid (pctx_vloc K (lty_size lt) x₀))%I with "[H]" as "W".
    { iExists false, _, (pctx_hmode K 0), _. iSplit; [iPureIntro; split; [done|apply lty_rok_rfn]|].
      by iApply ltype_bown_own. }
    iApply (wp_wand with "[P G']").
    { iApply (wp_pctx_vbptrs E K (lty_size lt) G' x₀ bss p True%I with "[G'] P");
        [etrans; [|exact HE]; apply lazyE_NllftG|by eapply pctx_mok_of_wf|].
      iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->". by iFrame. }
    iIntros (w) "(-> & _ & G' & P)".
    iApply ("HΦ" with "[%] W"); [done|]. rewrite /vplace_wcloser.
    iIntros (y' fb dh' gh' D' (? & ? & ?)) "#⧖' Pt Gho".
    iDestruct (bytes_frz_length with "Pt") as %Hl1.
    iMod ("Cl" $! (OfTy (lty_fold lt)) (inl (PlaceIn y')) dh' gh' D' [] 1%Qp True%I (Some fb)
      (λ _, bt_leaf fb)
      with "[%] [%] [%] [%] [%] [%] [//] [%] [%] [%] [] [] ⧖' G' P [] [Pt Gho]") as "(Own & G & _)".
    { done. }
    { done. }
    { done. }
    { intros ??. apply prfn_rsv_in. }
    { by apply prfn_pmeta_eq_sized. }
    { apply lty_rok_in. }
    { lia. }
    { split; [|by left]. split; [|apply hole_rpin_leaf]. left. intros π. rewrite prfn_breg_in /=.
      split; [done|]. by rewrite Hl1 Hlh. }
    { intros _. left. done. }
    { iApply prfn_sem_sized. apply sized. }
    { iLeft. iPureIntro. split; apply list_subseteq_nil. }
    { done. }
    { iIntros "_ !>". iSplit; [|done]. iExists (λ _, fb). iSplit; [done|]. iExists y', fb.
      iSplit; [done|]. iSplit; [done|]. iFrame "Pt". by iApply bi.laterN_intro. }
    iModIntro. iFrame "G". iApply (vplace_at_close K _ _ _ D' with "⧖' [⧗p]"); [done| |].
    - iApply (cumulative_time_receipt_mono with "⧗p"). rewrite !lty_vnrc_plug /=. lia.
    - have Hin' := pctx_in_bset K x₀ 0 fb Hin.
      rewrite pctx_get_bset pctx_get_set //. rewrite pctx_bset_set //; [|by rewrite !syn_pmeta_sized].
      rewrite pctx_vrfn_set //.
  Qed.

  (** The access to a place that owns its bytes ([lty_forget]) and is not a leaf [OfTy], at
      the whole referent of a unique borrow ([pctx_uend K = Some κ]: the hole in [Uniq]
      mode): a shared reference [ShrLty] (the leaf of its folded type), whose body is opened
      as in [vplace_leaf_acc], or a compound place, whose body is opened (its contents in
      [Owned 0] mode, as in [cpd_fold_uniq_gen]); the closer switches the body to the leaf
      body of the folded type at the new value (the prophecy of the borrow is unreserved, the
      outer tokens of the opened nodes of the place are dropped). *)
  Lemma wp_vplace_wacc_uniq {𝔅 𝔄} `{!Sized 𝔅} E (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxVRoot K}
      (lt: lty 𝔅) κ x₀ ζm D tid p v (G: iProp Σ) Φ :
    lty_forget lt → lty_ofty lt = false → Timeless G → lazyE ⊆ E → eval_path p = Some v →
    lty_wf (pctx_plug K lt) → pctx_uend K = Some κ →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[pctx_lft K]) -∗ G -∗
    £(3 * D + 5) -∗ ⧖D -∗ ⧗(lty_vnrc (pctx_plug K lt)) -∗
    vroot_own (pctx_plug K lt)
      (pctx_vrfn K x₀ ζm (lty_rfn lt (pctx_get K x₀) ζm (pctx_vpath K))) D tid v -∗
    (∀ (l: thin_ptr) dh gh, ⌜dh + pctx_dlev K ≤ D ∧ gh ≤ D⌝ -∗
      lty_wold_fg lt dh gh tid l -∗
      vplace_wcloser K (lty_fold lt) K (pctx_set K) x₀ ζm D tid v l E G -∗ Φ #l) -∗
    WP pctx_vexpr K p @ E {{ Φ }}.
  Proof.
    iIntros (Hfg Hn ? HE Hp Hwf Hu) "#LFT #PROPH #UNIQ #Gu G £ #⧖ ⧗p Own HΦ".
    have ?: ↑NllftG ⊆ E. { trans lazyE; [apply lazyE_NllftG|done]. }
    have ?: ↑Nllft ⊆ E. { trans lazyE; [rewrite /lazyE; solve_ndisj|done]. }
    have ?: ↑Nllft ∪ ↑prophN ⊆ E. { trans lazyE; [rewrite /lazyE; solve_ndisj|done]. }
    have Hwf' : lty_wf (pctx_plug K (OfTy (lty_fold lt))).
    { eapply lty_wf_plug_change; [exact Hwf| |done].
      apply (lty_wfg_forget_ofty _ _ _ Hfg), (lty_wf_plug K _ Hwf). }
    have Hok : lty_hok K (OfTy (lty_fold lt)) by apply lty_hok_hole_of_wf, (lty_wf_plug K _ Hwf').
    have Hdl: 1 ≤ pctx_dlev K by apply pctx_vroot_dlev.
    iDestruct (lc_weaken (pctx_vacc_cred K D + 1) with "£") as "[£a £1]";
      [have := pctx_vacc_cred_le K D; nia|].
    iMod (vroot_bacc K lt with "LFT PROPH UNIQ Gu G £a Own")
      as (G' dh gh tπh bkh bss) "(% & G' & #G'G & -> & %Hdh & %Hag & _ & H & P & #UI & Cl)";
      [done|done|apply lty_rfn_pmeta, (lty_pmok_of_wf K lt Hwf)|solve_lshape|].
    destruct Hdh as (Hdh & Hgh & Hin).
    iAssert (G' &&{↑NllftG}&&> @[pctx_lft K])%I as "#G'u".
    { iApply (guards_transitive with "G'G Gu"). }
    iEval (rewrite (pctx_kind_uniq K κ) //) in "H". iEval (rewrite /hole_bown) in "H".
    iEval (rewrite /pctx_vbcloser_gen (pctx_kind_uniq K κ) //) in "Cl". iEval (rewrite /hole_bown) in "Cl".
    iMod (fractional.frac_split_guard_in_half NllftG G' G' with "G' []")
      as (γ2) "[A [B [#Gh2 #Back2]]]"; [done|iApply guards_refl|].
    iAssert (fractional.half γ2 &&{↑NllftG}&&> @[κ])%I as "#Aκ".
    { iApply (guards_transitive with "Gh2"). iApply (guards_transitive with "G'u").
      by iApply pctx_lft_uend. }
    iAssert (fractional.half γ2 &&{↑NllftG}&&> @[ty_lft (lty_fold lt)])%I as "#Aty".
    { iApply (guards_transitive with "Gh2"). iApply (guards_transitive with "G'u").
      by iApply (pctx_lft_uincl_fold K _ lt with "UI"). }
    set ξi := pctx_hξi K x₀.
    set l := pctx_vloc K (lty_size lt) x₀.
    (* The old contents, and the switch of the body to the leaf at a new value. *)
    iAssert (|={E}=> lty_wold_fg lt dh gh tid l ∗ fractional.half γ2 ∗
      ∀ y' fb dh' gh', ⧖(S dh' `max` gh') -∗ bytes_frz (lty_fold lt) l y' fb -∗
        ty_gho_own (lty_fold lt) y' dh' gh' tid ={E}=∗
        ltype_own_ogcp false false false false (OfTy (lty_fold lt)) (Uniq κ ξi) PatLeaf
          (inl (PlaceIn y')) dh' gh' tid l ∗ fractional.half γ2)%I
      with "[H A B £1]" as ">(W & B & CB)".
    { destruct (lty_is_cpd_dec lt) as [Hc|Hnc].
      - (* A compound place: its body. *)
        rewrite ltype_own_uniq_iv (ltype_own_uniq_cpd lt) //.
        iDestruct "H" as "[[_ H] _]".
        iDestruct "H" as (x0 κp γ γf idx ζl)
          "(#Incl & _ & %Hm & _ & Tok & [%tπ0 [Gh %Hdep0]] & Tf & ⧗1 & #Bor)".
        iMod (cpd_rtok_unreserve with "LFT PROPH UNIQ Aκ A Tok Bor") as "[Tok A]";
          [solve_ndisj|].
        have ?: Inhabited (~~𝔅) := populate x0.
        iMod (proph_idx_bor_gen_acc_rebody_guarded E κ (uniq_prvar x0 ξi) (uniq_cell x0 dh gh γ) idx
          _ (uniq_gbody κp (lty_fold lt) (syn_pmeta x0) tid l)
          with "LFT UNIQ Aκ Tok Bor A") as (wπ) "[Body Close]"; [solve_ndisj|].
        iDestruct (bi.later_or with "Body") as "[Body|[>Tf' _]]"; last first.
        { iDestruct (cpd_tok_excl with "Tf Tf'") as "[]". }
        rewrite cpd_body_cell.
        iMod (bi.later_exist_except_0 with "Body") as (pt) "Body".
        iMod (bi.later_exist_except_0 with "Body") as (r1) "Body".
        iMod (bi.later_exist_except_0 with "Body") as (t1) "(_ & _ & _ & _ & >Gh' & C)".
        iDestruct (ghost_var_agree with "Gh Gh'") as %(<- & <- & <-)%lstate_t_inj.
        iMod (lc_fupd_elim_later with "£1 C") as "C".
        iDestruct (cpd_contents_guarded with "C") as "C".
        iMod (guarded_upd_run with "Aty B C") as "(B & _ & (%t1' & _ & N))"; [done|].
        iModIntro. iSplitL "N".
        { iExists true, false, 0, _. iSplit; [iPureIntro; split; [done|apply lty_rok_rfn]|].
          iDestruct (ltype_bown_own with "N") as "N". by rewrite ltype_own_gcp_sized. }
        iFrame "B". iIntros (y' fb dh' gh') "#⧖' Pt Gho".
        iDestruct (bytes_frz_pbrel with "Pt") as %Hpb.
        have Hpm : syn_pmeta y' = syn_pmeta x0 by apply syn_pmeta_eq_sized.
        iMod (ghost_var_update_halves (lstate_triv y') with "Gh Gh'") as "[Gh Gh']".
        iSpecialize ("Close" $! (uniq_cell y' dh' gh' γ) (uniq_cellπ y' fb dh' gh' γ)).
        iMod (fupd_mask_mono with "(Close [] [Gh' Gho Pt] [Tf])") as (idx') "(Tok & #Bor' & A)";
          [solve_ndisj|by iApply uniq_pc_upd_cellπ| | |].
        { rewrite -Hpm. iApply (uniq_gbody_triv_close _ _ _ _ _ _ fb with "Gh'");
            [by intros|by intros|]. iNext. rewrite /uniq_payload_at vbytes_frz_sized. iFrame "Pt".
          iApply guarded_upd_intro. by iFrame. }
        { iIntros "!>" (c2 w2) "Q". iModIntro. iNext. iRight. iFrame. }
        iModIntro. iFrame "A". iExists y', idx'. iSplit; [done|].
        iSplit; [iPureIntro; split; [done|]; rewrite Hpm; by destruct Hm as (_ & ? & _)|].
        iApply (uniq_body_from_parts with "Incl [Gh Tok] ⧗1 [Bor']").
        + rewrite /uniq_tokγ (uniq_bor_tok_retarget _ x0). iFrame.
        + by rewrite /uniq_persγ Hpm (uniq_idx_bor_gen_retarget _ _ x0).
      - (* A leaf: a shared reference, the leaf of its folded type ([Moved], [OfRes] and
           [ResUniqLty] are not in [Uniq] mode; a union in pool mode is not forgettable). *)
        destruct lt as [| | | | | | |𝔅' lt' κ'| | | | | | | | | | |Aa ka Hka tya wa lta|𝔅s ELs ltss| |]; try done;
          try (exfalso; by apply Hnc); try (by iDestruct "H" as "[]");
          try (exfalso; apply Hnc; exact (proj1 (proj1 (lty_forget_union _ _ _ _) Hfg))).
        iDestruct "H" as "[(%x & %idx & %Hx & %Hm & Body) %Hvin]". simpl in Hx. subst x.
        iMod (uniq_body_acc with "LFT UNIQ Aκ Body A") as "(Pl & ⧗1 & CloseB)"; [done|].
        iMod (lc_fupd_elim_later with "£1 Pl") as "Pl".
        iMod (uniq_payload_run with "Aty B Pl") as "(B & _ & Gho1 & Pt1)"; [done|].
        rewrite rbytes_sized. iModIntro. iFrame "B". iSplitL "Gho1 Pt1".
        { iExists false, false, 0, _. iSplit; [iPureIntro; split; [done|apply lty_rok_rfn]|].
          iSplit; [|done]. iExists _. by iFrame. }
        iIntros (y' fb dh' gh') "#⧖' Pt Gho".
        iDestruct (bytes_frz_own with "Pt") as "Pt".
        iSpecialize ("CloseB" $! y' dh' gh' with "[%] [Pt Gho] ⧗1"); [apply syn_pmeta_eq_sized| |].
        { iNext. rewrite rbytes_sized. by iFrame "Gho Pt ⧖'". }
        iMod (fupd_mask_mono with "CloseB") as "[Body $]"; [done|].
        iModIntro. iExists y', idx. iFrame. iPureIntro. split; [done|]. by rewrite syn_pmeta_sized. }
    iApply (wp_wand with "[P B]").
    { iApply (wp_pctx_vbptrs E K (lty_size lt) (fractional.half γ2) x₀ bss p True%I with "[B] P");
        [etrans; [|exact HE]; apply lazyE_NllftG|by eapply pctx_mok_of_wf|].
      iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->". by iFrame. }
    iIntros (w) "(-> & _ & B & P)".
    iApply ("HΦ" with "[%] W"); [done|]. rewrite /vplace_wcloser.
    iIntros (y' fb dh' gh' D' (? & ? & ?)) "#⧖' Pt Gho".
    iMod ("CB" $! y' fb dh' gh' with "[] Pt Gho") as "[Hh A]".
    { iApply (persistent_time_receipt_mono with "⧖'"). lia. }
    iMod (fupd_mask_mono with "(Back2 A B)") as "G'"; [done|].
    iMod ("Cl" $! (OfTy (lty_fold lt)) (inl (PlaceIn y')) dh' gh' D' [] 1%Qp True%I (Some fb) tπh
      with "[//] [//] [//] [%] [%] [%] [//] [%] [//] [%] [] [] ⧖' G' P [] [Hh]") as "(Own & G & _)".
    { intros ??. apply prfn_rsv_in. }
    { by apply prfn_pmeta_eq_sized. }
    { apply lty_rok_in. }
    { lia. }
    { intros Hx. by rewrite (proj2 (pctx_uend_xseen K κ Hu)) in Hx. }
    { iApply prfn_sem_sized. apply sized. }
    { iRight. iApply pat_mix_of_ok. iApply pat_ok_ulfts_leaf. }
    { done. }
    { iIntros "_ !>". by iFrame. }
    iModIntro. iFrame "G". iApply (vplace_at_close K _ _ _ D' with "⧖' [⧗p]"); [done| |].
    - iApply (cumulative_time_receipt_mono with "⧗p"). rewrite !lty_vnrc_plug /=. lia.
    - have Hin' := pctx_in_bset K x₀ 0 fb Hin.
      rewrite pctx_get_bset pctx_get_set //. rewrite pctx_bset_set //; [|by rewrite !syn_pmeta_sized].
      rewrite pctx_vrfn_set //.
  Qed.

  (** A frame without sums or union fields keeps the backend of its region or starts one at
      [[]] (below a box). *)
  Lemma pctx_obgownb_nosum_bk {iv: bool} {o v: bool} {𝔅 𝔄} (K: pctx 𝔅 𝔄) bk n pm m x ζm q r tπh
      Xh bkh tπ d g tid l :
    pctx_no_sum K →
    pctx_obgownb bk o v iv K n pm m x ζm q r tπh Xh bkh tπ d g tid l ⊢ ⌜bkh = bk ∨ bkh = []⌝.
  Proof.
    induction K in bk, iv, v, m, x, q, r, tπh, tπ, d, l |- *; cbn [pctx_obgownb pctx_no_sum];
      intros Hns; try done; try (by iIntros "[]").
    - iIntros ([_ ->]). by iLeft.
    - destruct u; [done|]. iIntros "(% & % & % & % & _ & _ & _ & A & _)". by iApply IHK.
    - iIntros "(% & _ & _ & _ & _ & _ & _ & _ & _ & A)".
      iDestruct (IHK with "A") as %[-> | ->]; [done|by iRight|by iRight].
  Qed.

  (** The write access to any place [lt] that owns its bytes ([lty_forget]) on an owned
      path without sums, for a value of any type [ty'] of the same layout: the ownership of
      the place splits; the closer puts a leaf [OfTy ty'] in the retyped context. *)
  Lemma wp_vplace_wacc_own {𝔅 𝔄 𝔅'} `{!Sized 𝔅'} E (b: bool) n (K: pctx 𝔅 𝔄) `{!PctxOwnedPath K} (lt: lty 𝔅)
      (ty': type 𝔅') x₀ ζm D tid p v (G: iProp Σ) Φ :
    pctx_no_sum K → syn_layout 𝔅' = syn_layout 𝔅 → syn_kind 𝔅' = syn_kind 𝔅 →
    lty_forget lt → ↑naN ⊆ E → eval_path p = Some v → lty_wf (pctx_plug (GPOwn b n K) lt) →
    G -∗ ⧖D -∗ ⧗(lty_vnrc (pctx_plug (GPOwn b n K) lt)) -∗
    vroot_own (pctx_plug (GPOwn b n K) lt)
      (pctx_vrfn (GPOwn b n K) x₀ ζm (lty_rfn lt (pctx_get (GPOwn b n K) x₀) ζm (pctx_vpath (GPOwn b n K))))
      D tid v -∗
    (∀ (l: thin_ptr) dh gh, ⌜dh + pctx_dlev (GPOwn b n K) ≤ D ∧ gh ≤ D⌝ -∗
      ltype_own (Owned (pctx_mode K 1)) lt
        (lty_rfn lt (pctx_get (GPOwn b n K) x₀) ζm (pctx_vpath (GPOwn b n K))) dh gh tid l -∗
      vplace_wcloser (GPOwn b n K) ty' (pctx_retype (GPOwn b n K) 𝔅') (pctx_reset (GPOwn b n K)) x₀ ζm D
        tid v l E G ={E}=∗ Φ #l) -∗
    WP pctx_vexpr (GPOwn b n K) p @ E {{ Φ }}.
  Proof.
    iIntros (Hns Hsz Hkd Hfg HE Hp Hwf) "G #⧖ ⧗p Own HΦ".
    have ? : PctxSwf K by apply (pctx_swf_of_wf_ns (GPOwn b n K) lt (lty_forget_nsnode _ Hfg) Hwf).
    have HKw : pctx_swf K by apply pctx_swf_c.
    have Hpmh : prfn_pmeta (lty_rfn lt (pctx_get (GPOwn b n K) x₀) ζm (pctx_vpath (GPOwn b n K))) =
      syn_pmeta (pctx_get (GPOwn b n K) x₀).
    { apply lty_rfn_pmeta, (lty_pmok_of_wf (GPOwn b n K) lt Hwf). }
    have Hpm0 : prfn_pmeta (pctx_rfn K x₀.2 ζm []
        (lty_rfn lt (pctx_get (GPOwn b n K) x₀) ζm (pctx_vpath (GPOwn b n K)))) = syn_pmeta x₀.2.
    { apply pctx_rfn_pmeta_get; [done|solve_tpmok|exact Hpmh]. }
    iEval (rewrite (vroot_own_own_eq _ _ _ _ _ x₀.2) //) in "Own".
    destruct x₀ as [[l bs0] x₀]. simpl.
    iDestruct "Own" as (d g -> Hvr) "(#Vp & %Hle & Fr & Own)".
    iDestruct (vroot_bown_gplug_open with "Own") as (tπh bkh) "(L1 & Rest & %Hlh)";
      [solve_lshape|exact Hpmh|by destruct Hvr|].
    iAssert ⌜bkh = []⌝%I as %->.
    { iDestruct "Rest" as (?) "(_ & _ & _ & _ & Fr0)".
      by iDestruct (pctx_obgownb_nosum_bk with "Fr0") as %[-> | ->]. }
    iDestruct (ltype_bown_own with "L1") as "L1".
    iDestruct (ltype_own_forget_sized with "L1") as %Hs𝔅; [done|].
    iDestruct (vroot_bframe_hfat_kind with "Rest") as %Hhk.
    have {}Hs𝔅 : syn_sized 𝔅.
    { destruct Hs𝔅 as [?|Hv]; [done|]. destruct (pctx_fat K true) eqn:Hf.
      - destruct (pctx_fat_true K _ Hf) as [Hk Hs].
        destruct Hvr as [_ [Hr|[Hlen _]]]; [by rewrite Hs|].
        rewrite -Hk -Hkd (syn_kind_sized 𝔅') in Hlen; [done|apply sized].
      - destruct (Hhk eq_refl Hv) as [?|Hlen]; [done|].
        rewrite -Hkd (syn_kind_sized 𝔅') in Hlen; [done|apply sized]. }
    have ?: Sized 𝔅 := Hs𝔅. iEval (rewrite ltype_own_gcp_sized) in "L1".
    iDestruct (vroot_bframe_mode_le with "Rest") as %Hk.
    iDestruct (vroot_bframe_in with "Rest") as %Hin.
    have Hdl: pctx_dlev K = pctx_mode K 0 by apply pctx_dlev_mode.
    have Hsz' : lty_size (OfTy ty') = lty_size lt.
    { rewrite /lty_size. by apply syn_layout_eq in Hsz as [-> _]. }
    (* The address of the hole: the root is sized. *)
    have Hs𝔄 : syn_sized 𝔄 := pctx_root_sized K Hs𝔅 (pctx_no_sum_sstep K Hns) (pctx_no_sum_ntail K Hns).
    rewrite /pctx_vexpr. cbn [pctx_place].
    iApply wp_fupd. iApply (wp_wand with "[Rest]").
    { iApply (wp_vroot_bframe_gptr b E K (lty_size lt) _ x₀ ζm _ tπh _ [] bs0 d g tid l _
        True True with "Vp [] Rest");
        [done|exact (pctx_mok_of_wf (GPOwn b n K) lt false Hwf)|by eapply oroot_ok_pm_valid|exact (proj1 Hvr)|
         by eapply syn_vbsize_tvalid, (proj1 Hvr)|].
      iApply wp_wand; [by iApply wp_eval_path|].
      iIntros (?) "->". iFrame; by iPureIntro. }
    iIntros (w) "(-> & _ & _ & Rest)". iDestruct (ltype_own_iv_false with "L1") as "L1".
    iApply ("HΦ" with "[%] L1").
    { rewrite /= pctx_depth_sub. lia. }
    rewrite /vplace_wcloser.
    iIntros (y' fb dh' gh' D' (HD & Hdh' & Hgh')) "#⧖' Pt Gho". simpl in Hdh'.
    iDestruct (bytes_frz_sized with "Pt") as %Hs𝔅'.
    iDestruct (bytes_frz_length with "Pt") as %Hlfb.
    iModIntro. iFrame "G".
    have Hgho: ty_gho_own ty' y' dh' gh' tid -∗
      ▷^(pctx_mode K 1) ty_gho_own ty' y' (pctx_depth K (pred D')) D' tid.
    { iIntros "Gho". iApply bi.laterN_intro.
      iDestruct (ty_gho_own_depth_mono _ dh' gh' (pctx_depth K (pred D')) D' with "Gho")
        as "[$ _]"; [rewrite pctx_depth_sub; lia|lia]. }
    have Hlfb' : ∀ π, length fb = length (bt_bytes (tπh π)).
    { intros π. rewrite Hlh Hlfb syn_vbsize_sized //. }
    iAssert (ltype_obown false false (pctx_hfat K true) (pctx_hinv K false) (OfTy ty') (pctx_mode K 1)
      (lty_pat (OfTy ty')) (inl (PlaceIn y')) (λ _, bt_leaf fb) (pctx_depth K (pred D')) D' tid
      (pctx_thin_ptr K (lty_size (OfTy ty')) x₀ l)) with "[Pt Gho]" as "H".
    { rewrite Hsz' ltype_obown_sized /=. iExists (λ _, fb). iSplit; [done|]. iExists y', fb.
      iSplit; [done|]. iSplit; [done|]. iFrame "Pt". by iApply Hgho. }
    iDestruct (vroot_bframe_depth_mono _ _ _ _ _ _ _ _ _ _ _ _ (pred D') D' with "Rest") as "Rest"; [lia|lia|].
    have Hin' := pctx_in_bset K x₀ 0 fb Hin.
    iApply (vplace_at_close (GPOwn b n (pctx_retype K 𝔅')) _ _ _ D' with "⧖' [⧗p]").
    { by apply (lty_wf_plug_retype (GPOwn b n K) lt). }
    { rewrite /= (lty_num_receipts_plug_retype K (OfTy (lty_fold lt)) (OfTy ty')) //.
      iApply (cumulative_time_receipt_mono with "⧗p"). rewrite !lty_num_receipts_plug /=. lia. }
    have ? : Sized 𝔄 := pctx_root_sized K Hs𝔅 (pctx_no_sum_sstep K Hns) (pctx_no_sum_ntail K Hns).
    have ? : Sized (pctx_root K 𝔅') :=
      pctx_root_sized (pctx_retype K 𝔅') Hs𝔅' (pctx_retype_nsstep K 𝔅' Hns)
        (pctx_retype_ntail K 𝔅' Hns).
    have Hsr := lty_size_plug_retype K lt (OfTy ty') Hns Hsz Hkd.
    rewrite /lty_size in Hsr.
    rewrite oroot_ok_sized in Hvr. iEval (rewrite oroot_fr_sized) in "Fr".
    rewrite oroot_val_sized /=.
    rewrite -(oroot_val_sized (pctx_bset (pctx_retype K 𝔅') (pctx_reset K x₀ y') 0 fb) l).
    rewrite pctx_in_region_retype // pctx_hole_offset_reset // Nat.add_0_r -(vroot_xbytes_some K x₀ fb bs0).
    iApply (vroot_own_own_intro _ _ _ _ _ _ D' (pred D') D' with "[%] [Vp] [Fr]"); [|lia|lia|..].
    { apply pctx_rfn_pmeta_get; [by apply pctx_swf_retype|by apply pctx_retype_tpmok|].
      by rewrite prfn_pmeta_inl pctx_get_bset pctx_get_reset. }
    { by rewrite oroot_ok_sized Hsr. }
    { have [_ Hal] := proj1 (syn_layout_eq _ _) (pctx_root_layout K _ Hns Hsz Hkd).
      iEval (rewrite vptr_ok_Sized) in "Vp". iDestruct "Vp" as %Ha. rewrite -Hal in Ha.
      rewrite vptr_ok_Sized. iPureIntro. exact Ha. }
    { have [_ Hal] := proj1 (syn_layout_eq _ _) (pctx_root_layout K _ Hns Hsz Hkd).
      by rewrite oroot_fr_sized Hsr Hal. }
    have ? : PctxSwf (pctx_retype K 𝔅') := pctx_swf_c_retype K 𝔅' Hns.
    rewrite pctx_get_bset pctx_get_reset.
    iEval (rewrite -Hsz') in "Rest".
    change (pctx_bset (pctx_retype K 𝔅') (pctx_reset K x₀ y') 0 fb) with
      (pctx_xset (pctx_retype K 𝔅') (pctx_reset K x₀ y') (Some fb)).
    iApply (vroot_bown_gplug_close_retype _ _ _ _ _ _ _ _ (λ _, bt_leaf fb) with "[H] Rest"); [done|done|done| |solve_lshape| | | | | | |].
    { by apply oroot_okm_retype_sized. }
    { by rewrite !prfn_pmeta_sized. }
    { by rewrite prfn_pmeta_sized // syn_pmeta_sized. }
    { first [by rewrite !prfn_pmeta_sized // syn_pmeta_sized|by rewrite prfn_pmeta_inl|done]. }
    { by rewrite oroot_ok_sized. }
    { intros π. by rewrite Hlh. }
    { split; [|apply hole_rpin_leaf]. intros π. rewrite prfn_breg_in. split; [done|]. apply Hlfb'. }
    { iExact "H". }
  Qed.

  (** The access to the place [lt] at the hole of a writable context [K], for a write of a
      value of type [ty'] ([pctx_wty]): from the place, a CPS around the address of the
      hole ([pctx_vexpr K p]), which gives the old contents of the place ([lty_wold]: the
      bytes and the ownership of the old value of a leaf [OfTy ty], without laters; the
      interpretation of any other place), and a closer for a new value of type [ty']. The
      enclosing borrows are opened with the later credits [£(3 * D + 5)]. *)
  Lemma wp_vplace_wacc {𝔅 𝔄 𝔅' 𝔄'} `{!Sized 𝔅'} E (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxVRoot K}
      (lt: lty 𝔅) (ty': type 𝔅') (K': pctx 𝔅' 𝔄') f x₀ ζm D tid p v (G: iProp Σ) Φ :
    pctx_wty K lt ty' K' f → Timeless G → lazyE ⊆ E → eval_path p = Some v →
    lty_wf (pctx_plug K lt) →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[pctx_lft K]) -∗ G -∗
    £(3 * D + 5) -∗ ⧖D -∗ ⧗(lty_vnrc (pctx_plug K lt)) -∗
    vroot_own (pctx_plug K lt)
      (pctx_vrfn K x₀ ζm (lty_rfn lt (pctx_get K x₀) ζm (pctx_vpath K))) D tid v -∗
    (∀ (l: thin_ptr) dh gh, ⌜dh + pctx_dlev K ≤ D ∧ gh ≤ D⌝ -∗
      lty_wold lt (pctx_get K x₀) dh gh tid l -∗
      vplace_wcloser K ty' K' f x₀ ζm D tid v l E G -∗ Φ #l) -∗
    WP pctx_vexpr K p @ E {{ Φ }}.
  Proof.
    intros Hw. destruct Hw as [lt HU Hfg|lt 𝔅'' ty'' Hfg Hnu Hns Hsz Hal Hkd].
    - intros ?? Hp Hwf. destruct (lty_ofty_case lt) as [[ty ->]|Hn].
      + (* A leaf of the same type: [vplace_leaf_acc], in both modes of the hole. *)
        iIntros "LFT PROPH UNIQ Gu G £ ⧖ ⧗p Own HΦ".
        iApply (wp_vplace_wacc_same with "LFT PROPH UNIQ Gu G £ ⧖ ⧗p Own"); [done..|].
        iIntros (l dh gh ?) "(%B & _ & Pt) Gho". iApply ("HΦ" with "[//] [Pt $Gho]").
        rewrite /cbytes. by iApply bytes_frz_own.
      + iIntros "LFT PROPH UNIQ Gu G £ ⧖ ⧗p Own HΦ".
        destruct (pctx_uend K) as [κ|] eqn:Hu.
        * (* The whole referent of a unique borrow. *)
          iApply (wp_vplace_wacc_uniq _ K lt κ with "LFT PROPH UNIQ Gu G £ ⧖ ⧗p Own");
            [done..|].
          iIntros (l dh gh ?) "W Cl". rewrite -(lty_wold_nofty lt (pctx_get K x₀)) //.
          iApply ("HΦ" with "[//] W Cl").
        * (* A hole in [Owned] mode. *)
          iApply (wp_vplace_wacc_owned with "LFT PROPH UNIQ Gu G £ ⧖ ⧗p Own"); [done..|].
          iIntros (l dh gh ?) "W Cl". rewrite -(lty_wold_nofty lt (pctx_get K x₀)) //.
          iApply ("HΦ" with "[//] W Cl").
    - (* A strong update, on an owned path. *)
      rename select (PctxVRoot K) into HR.
      destruct K as [| |? 𝔄'' ? n K| | | | | | | | | |? ? tyo κo κlo K|Ba Aa ka Hka tya wa Ka|]; try done; try (exfalso; exact Hnu).
      have HnuK : PctxOwnedPath K by exact Hnu. intros _ HlE Hp Hwf.
      have ? : ↑naN ⊆ E by etrans; [apply lazyE_NllftG|exact HlE].
      iIntros "_ _ _ _ G £ ⧖ ⧗p Own HΦ".
      iApply (wp_vplace_wacc_own _ _ n K lt ty'' with "G ⧖ ⧗p Own");
        [done|apply syn_layout_eq; split; [rewrite -(ty_bsize_eq ty''); exact Hsz|rewrite -(ty_align_eq ty''); exact Hal]|done..|].
      iIntros (l dh gh [Hdh Hgh]) "L1 Cl".
      destruct (lty_ofty_case lt) as [[ty ->]|Hn].
      + iSimpl in "L1". iDestruct "L1" as (? ->) "[Pt Gho]".
        have Hdl: pctx_dlev K = pctx_mode K 0 by apply pctx_dlev_mode.
        iDestruct (lc_weaken (pctx_mode K 1) with "£") as "£";
          [simpl in Hdh; rewrite pctx_mode_add; lia|].
        iMod (lc_fupd_elim_laterN with "£ Gho") as "Gho".
        iModIntro. iApply ("HΦ" with "[//] [$Pt $Gho] Cl").
      + iModIntro. iApply ("HΦ" with "[//] [L1] Cl"). rewrite lty_wold_nofty //.
        iExists false, _, _. iFrame "L1". iPureIntro. split; [done|apply lty_rok_rfn].
  Qed.
End write_acc.

(** * The rule *)

Section write.
  Context `{!typeG Σ}.

  (** A value element at the depth [d] of its value. *)
  Definition val_own_at {𝔄} (ty: type 𝔄) (x: ~~𝔄) (d: nat) (tid: thread_id) (v: val) : iProp Σ :=
    ∃ w fv, ⌜v = MLitV w ∧ ty.(ty_fval) x = Some fv⌝ ∗ val_cells (ty_mty ty) fv w ∗
      ⧖d ∗ ty.(ty_gho_own) x d d tid.

  Lemma tctx_elt_val_own_at {𝔄} tid p (ty: type 𝔄) x :
    tctx_elt_interp tid (p ◁ᵥ ty) x ⊣⊢ ∃ v d, ⌜eval_path p = Some v⌝ ∗ val_own_at ty x d tid v.
  Proof.
    rewrite /tctx_elt_interp /val_own /val_own_at. iSplit.
    - iIntros "(%v & % & %w & %d & %fv & ? & ? & ? & ?)". iExists v, d. iSplit; [done|].
      iExists w, fv. iFrame.
    - iIntros "(%v & %d & % & %w & %fv & ? & ? & ? & ?)". iExists v. iSplit; [done|].
      iExists w, d, fv. iFrame.
  Qed.

  (** The write at the depth [D] of the place, its credits and receipts from a package; the
      place is closed at the depth of the new value below its root. *)
  Lemma wp_write_place {𝔅 𝔄 𝔅' 𝔄'} E L I p pb (K: pctx 𝔅 𝔄) `{!PctxNoShr K}
      `{!PctxVRoot K} (lt: lty 𝔅) (ty': type 𝔅') (K': pctx 𝔅' 𝔄') f Φ tid mask iκs x₀ ζm b D db v vb :
    pctx_wty K lt ty' K' f → lty_wres E L lt Φ → lctx_lft_alive E L (pctx_lft K) →
    eval_path p = Some v → eval_path pb = Some vb →
    llft_ctx -∗ lcnt_ctx -∗ time_ctx -∗ proph_ctx -∗ uniq_ctx -∗ elctx_interp E -∗
    llctx_interp L -∗ invctx_interp tid mask iκs I -∗ ⧗(S (S D)) -∗
    vplace_at (pctx_plug K lt) (x₀, ζm) D tid v -∗ val_own_at ty' b db tid vb -∗
    WP (pctx_vexpr K p <-{(ty_mty ty')} pb)%E @ ⊤ ∖ ↑advN {{ _, llctx_interp L ∗
      invctx_interp tid mask iκs I ∗ ⟨π, Φ (pctx_get K x₀) π⟩ ∗ ∃ fb, ⌜syn_sbytes b fb⌝ ∗
      vplace_at (pctx_plug K' (OfTy ty')) (pctx_bset K' (f x₀ b) 0 fb, ζm)
        (D `max` (pctx_dlev K + db)) tid v }}.
  Proof.
    iIntros (Hw Rslv Alv Hp Hpb) "#LFT #LCNT #TIME #PROPH #UNIQ #E L I ⧗ Tp Tb". rewrite /write.
    iDestruct (vplace_at_plug with "Tp") as (Hwfp) "(#⧖ & ⧗p & Own)".
    iDestruct "Tb" as (wb fvb [-> Hfvb]) "(Hcb & #⧖b & Gb)".
    iDestruct (val_cells_wf with "Hcb") as %Hwf.
    have ?: Sized 𝔅' by apply (val_wf_sized wb); rewrite (ty_mty_eq ty').
    have ?: Closed [] pb by eapply eval_path_closed.
    iDestruct (Alv with "LCNT L E") as "#Alv".
    iApply fupd_wp.
    iDestruct (cumulative_time_receipt_sep 1 (S D) with "⧗") as "[⧗c ⧗k]".
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗c ⧖") as "[_ £]";
      [solve_ndisj|].
    iMod (llctx_interp_make_guarded_lft with "Alv L") as (γh)
      "(H1 & H2 & #Ghalf & #Hu & #Halfback)"; [solve_ndisj|].
    iDestruct (lc_weaken ((3 * D + 5) + (1 + (1 + D * (D + 1))) + 1) with "£")
      as "[[£a [£r £s]] £f]"; [rewrite /advance_credits; nia|].
    iDestruct (invctx_interp_gcells with "I") as "[#GC I]".
    iModIntro.
    (* The access to the leaf, and its address. *)
    wp_bind (pctx_vexpr K p).
    iApply (wp_vplace_wacc _ K lt ty' K' f with "LFT PROPH UNIQ Hu H1 £a ⧖ ⧗p Own");
      [done|solve_ndisj|done|done|].
    iIntros (lK dh gh [Hdh Hgh]) "Old Cl".
    wp_bind pb. iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->".
    (* Resolve the old value; its bytes. *)
    iCombine "£r £s £f" as "£r".
    iDestruct (lc_weaken (1 + (1 + D * (D + 1)) + 1) with "£r") as "£r"; [lia|].
    iMod (lty_wold_resolve E L lt Φ _ dh gh D with "LFT LCNT PROPH UNIQ TIME E Ghalf H2 GC £r Old")
      as "(Obs' & H2 & %bs & Hbs & %Hlen & %Hal)"; [done|lia|lia|solve_lazyE|].
    (* Write. *)
    iApply wp_fupd.
    iApply (wp_val_cells_store_frz with "[$Hbs $Hcb]");
      [solve_lazyE|by rewrite (pctx_wty_align _ _ _ _ _ Hw)|done|
       by rewrite Hlen (pctx_wty_bsize _ _ _ _ _ Hw)|].
    iIntros (fb) "!> [Hbs %Hc]".
    iEval (rewrite -vbytes_frz_sized) in "Hbs".
    iDestruct (vbytes_frz_vfbytes_ok with "Hbs") as %Hok.
    iEval (rewrite vbytes_frz_sized) in "Hbs".
    have Hsb : syn_sbytes b fb.
    { split; [done|]. intros fv Hfv. rewrite (ty_fval_eq ty') Hfvb in Hfv. by injection Hfv as <-. }
    (* Close the place at the new value. *)
    iDestruct (cumulative_time_receipt_mono (pctx_dlev K) with "⧗k") as "⧗k"; [lia|].
    iMod (cumulative_persistent_time_receipt with "TIME ⧗k ⧖b") as "#⧖k"; [solve_ndisj|].
    set Dn := D `max` (pctx_dlev K + db).
    iCombine "⧖ ⧖k" as "⧖D".
    rewrite /vplace_wcloser.
    iMod ("Cl" $! b fb db db Dn with "[%] [] Hbs Gb") as "[Own H1]"; [rewrite /Dn; lia| |].
    { iApply (persistent_time_receipt_mono with "⧖D"). rewrite /Dn. lia. }
    iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
    iModIntro. iFrame "L I Obs'". iExists fb. by iFrame "Own".
  Qed.

  (** Writing a value of type [ty'] into the place [lt] at the hole of [K] ([pctx_wty]: any
      place that owns its bytes, compound places included, overwritten by a leaf of its
      folded type or, along an owned path without sums, of any type of the same layout): a
      typed [Store] ([<-{ty_mty ty'}]) at the address of the hole. The old value of an [OfTy]
      leaf is resolved ([lty_wres]); what the old place holds behind its pointers is leaked,
      and the open tokens of its opened nodes are lost (their lifetimes can no longer be
      ended). The bytes [fb] written by the store ([syn_sbytes]: the canonical ones
      [syn_cfbytes b] if the value has no cells) are written into the records of the box and
      the unions above the hole, up to the nearest pointer ([pctx_bset]). *)
  Lemma type_write_place_instr {𝔅 𝔄 𝔅' 𝔄'} E L I p pb (K: pctx 𝔅 𝔄) `{!PctxNoShr K}
      `{!PctxVRoot K} (lt: lty 𝔅) (ty': type 𝔅') (K': pctx 𝔅' 𝔄') f Φ :
    pctx_wty K lt ty' K' f → lty_wres E L lt Φ → lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt; pb ◁ᵥ ty']
      (pctx_vexpr K p <-{(ty_mty ty')} pb)
      (λ _, +[p ◁ₗ pctx_plug K' (OfTy ty')])
      (λ post '-[x; b], λ mask π, Φ (pctx_get K x.1) π → ∀ fb, syn_sbytes b fb →
        post -[(pctx_bset K' (f x.1 b) 0 fb, x.2)] mask π).
  Proof.
    iIntros (Hw Rslv Alv tid post mask iκs [[x₀ ζm] [b []]])
      "#LFT #LCNT #TIME #PROPH #UNIQ #E L I (Tp & Tb & _) Obs".
    iDestruct (tctx_elt_vplace_at with "Tp") as (v D Hp) "Tp".
    iDestruct (tctx_elt_val_own_at with "Tb") as (vb db Hpb) "Tb".
    iDestruct "Tp" as "(% & #⧖ & Tp)". rewrite /write.
    iApply (wp_cumulative_time_receipt_linear with "TIME ⧖"); [solve_ndisj|]. iIntros "⧗".
    iApply (wp_wand with "[L I ⧗ Tp Tb]").
    { iApply (wp_write_place with "LFT LCNT TIME PROPH UNIQ E L I ⧗ [Tp] Tb"); [done..|by iFrame "∗#%"]. }
    iIntros (w) "(L & I & Obs' & %fb & %Hsb & P)". iExists -[(pctx_bset K' (f x₀ b) 0 fb, ζm)].
    iFrame "L I".
    iSplitR "Obs Obs'". { iSplit; [|done]. iApply tctx_elt_vplace_at. iExists v, _. by iFrame. }
    iCombine "Obs Obs'" as "Obs". iApply (proph_obs_impl with "Obs")=> π [Hπ HΦ].
    by apply Hπ.
  Qed.

  (** The same for a value type without cells: the bytes are the canonical ones. *)
  Lemma type_write_place_nocell_instr {𝔅 𝔄 𝔅' 𝔄'} `{!NoCell 𝔅'} E L I p pb (K: pctx 𝔅 𝔄)
      `{!PctxNoShr K} `{!PctxVRoot K} (lt: lty 𝔅) (ty': type 𝔅') (K': pctx 𝔅' 𝔄') f Φ :
    pctx_wty K lt ty' K' f → lty_wres E L lt Φ → lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt; pb ◁ᵥ ty']
      (pctx_vexpr K p <-{(ty_mty ty')} pb)
      (λ _, +[p ◁ₗ pctx_plug K' (OfTy ty')])
      (λ post '-[x; b], λ mask π, Φ (pctx_get K x.1) π →
        post -[(pctx_bset K' (f x.1 b) 0 (syn_cfbytes b), x.2)] mask π).
  Proof.
    intros Hw Rslv Alv. iIntros (tid post mask iκs xl) "LFT LCNT TIME PROPH UNIQ E L I T Obs".
    iApply (type_write_place_instr with "LFT LCNT TIME PROPH UNIQ E L I T"); [done..|].
    iApply (proph_obs_impl with "Obs"). intros π. destruct xl as [x [b []]].
    intros Hπ HΦ fb Hfb. rewrite (syn_sbytes_nocell b fb Hfb). by apply Hπ.
  Qed.
End write.
