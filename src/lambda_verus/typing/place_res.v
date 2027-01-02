(** * Resolving owned places to a readable state, on bytes

  Resolving a place ([p ◁ₗown{n} lt],
  [place_own.v]) gives up the unique borrows of its owned part (the part below no unique
  borrow: fields, sums, owned pointers) and learns the observations of its leaves, but
  keeps the place readable: the result is a place that can be read (and shared) but not
  written. See [design_docs/verus-belt-phase3-design.md], section "Resolve to a readable
  state", and [design_docs/minirust-memory-model.md].

  ** Resolved place types ([typing/ltype.v])

  - [OfRes ty]: a leaf whose value has been resolved ([resolve_keep] of [type.v]); it
    holds the bytes and the resolved ownership [ty_gho_res] of the value ([res_leaf]). For
    a type without unique borrows ([ResOwn]) this is the ownership, so [OfRes ty] is
    converted back to [OfTy ty]; [OfRes (&uniq{κ} ty)] is re-read as [ShrLty (OfTy ty) κ]
    (the referent shared at [κ], retyping the leaf; an instruction, since a borrow resolved
    by the generic [resolve_keep_just] is only resolved then, with κ alive); owned pointers
    and products are unfolded structurally, sums by case analysis.
  - [ResUniqLty lt κ]: an unfolded unique borrow whose prophecy variable has been
    (pre-)resolved: its referent is a _view_ at [κ] ([lty_view]): the unblocked leaves are
    shared at [κ] (guards of their bytes), the blocked leaves keep their inheritances (in
    borrows at [κ]) and are shared at [κ] once they are unblocked; nested unique borrows at
    [κ'] are views at [κ ⊓ κ'] (they are not resolved: their lenders keep them).

  This file: (a) the conversions of resolved leaves; (b) case analysis on resolved sums
  ([GetDiscr] of the rest of their bytes) and folding them back. *)

From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export type ltype lpath pctx_acc vplace place_own shr_bor.
From lrust.typing Require Import type_context programs lft_contexts uniq_util uniq_bor own bytes_layout value_ctx unit freeable_util sum place_shr place_resolve place_puniq place_sum place_pshr pctx_tree pctx_retype bmask_plug bytes_exact.
From lrust.util Require Import proph_bor.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅: syn_type.

(** * Resolved leaves *)

Section res_leaf.
  Context `{!typeG Σ}.

  (** The same at byte trees: the shared reference has the bytes of the unique borrow (the same
      pointer), at the same tree. *)
  Lemma res_bleaf_uniq_to_shr {iv: bool} bk m {𝔄} `{!Sized 𝔄} κ (ty: type 𝔄) (y: ~~ (uniq_borₛ 𝔄)) tπ d g D tid l
      E L G :
    Timeless G → lctx_lft_alive E L κ → m ≤ D → d ≤ D → g ≤ D →
    llft_ctx -∗ lcnt_ctx -∗ proph_ctx -∗ uniq_ctx -∗ time_ctx -∗ elctx_interp E -∗
    (G &&{↑NllftG}&&> llctx_interp L) -∗ G -∗ ⧖D -∗ £(advance_credits D) -∗
    ltype_obownb bk false false false iv (OfRes (&uniq{κ} ty)) m (lty_pat (OfRes (&uniq{κ} ty)))
      (inl (PlaceIn y)) tπ d g tid l ={⊤}=∗
    G ∗ ltype_obownb bk false false false iv (ShrLty (OfTy ty) κ) m (lty_pat (ShrLty (OfTy ty) κ))
      (inl (PlaceIn (𝔄:=at_thin_ptrₛ 𝔄) (uniq_bor_thin_ptr y, uniq_bor_current y))) tπ d g tid l.
  Proof.
    iIntros (? Alv Hm Hd Hg) "#LFT #LCNT #PROPH #UNIQ #TIME #E #GL G #⧖ £".
    rewrite /= /res_bleafb.
    iIntros "(%x & %fbs & -> & %Ht & Pt & Gho)". destruct y as [[[[[l0 x0] ξi] d0] g0] idx].
    iDestruct (lc_weaken m with "£") as "£"; [rewrite /advance_credits; nia|].
    iMod (lc_fupd_elim_laterN with "£ Gho") as (d' g' [??]) "(#In & %Hvr & #Vp & %Hle & Gho)". have Hvr0 := Hvr. rewrite ty_vvalid_sized in Hvr0.
    iAssert (|={⊤}=> G ∗ vbytes_shr κ 1 ty l0 x0 ∗ ty.(ty_shr) κ x0 d0 g0 tid)%I
      with "[G Gho]" as ">(G & #Gp & #Shr)".
    { iDestruct "Gho" as "[Body|($ & $ & _)]"; [|done].
      iAssert (⧖(S d0 `max` g0))%I as "#⧖'".
      { iApply (persistent_time_receipt_mono with "⧖"). lia. }
      iMod (resolve_uniq_body ty x0 ξi d0 g0 idx κ tid l0 E L G ⊤
        with "LFT LCNT PROPH UNIQ TIME In E GL G ⧖' Body") as "(_ & $ & $ & $ & _)";
        [done|solve_ndisj|done|]. done. }
    iEval (rewrite vbytes_grd_sized) in "Gp".
    iModIntro. iFrame "G".
    iSplit; [|done]. iExists (λ _, fbs). iSplit; [done|]. iExists (l0, x0), fbs.
    iSplit; [done|]. iSplit; [done|]. rewrite /ofty_owned_atb.
    rewrite bkfrz_uniq_bor_gen bkfrz_at_thin_ptr_gen /=. iFrame "Pt".
    iApply bi.laterN_intro. destruct d as [|d]; [lia|]. simpl.
    rewrite ty_vvalid_sized shr_ty_own_sized. iSplit; [done|]. iSplit; [done|]. iSplit.
    - iApply (bytes_grd_later_mono with "Gp"). lia.
    - iApply (ty_shr_depth_mono with "Shr"); lia.
  Qed.
End res_leaf.

(** * (a) Conversions of resolved leaves (in the owned part of a place) *)

Section res_conv.
  Context `{!typeG Σ}.

  (** The positions of resolved leaves: the owned part of a place, and the contents of an
      opened node below unique borrows at a position that is not fat ([lty_bknode]). *)
  Definition wp_resok (s: wpos) : Prop :=
    wp_uk s = UNone ∨ wp_op s = true ∧ (wp_uk s = UIn ∨ wp_uk s = URoot).

  Lemma lty_wfg_ofres_inv s {𝔄} (T: type 𝔄) :
    lty_wfg s (OfRes T) → wp_part s = false ∧ (wp_res s = true → Sized 𝔄) ∧ wp_resok s.
  Proof.
    intros (Hp & Hr & Hu & _). simpl in Hu. split_and!; [by destruct (wp_part s)| |].
    - intros H. rewrite H in Hr. by destruct Hr.
    - rewrite /wp_resok. destruct (wp_op s), (wp_uk s); simpl in Hu; naive_solver.
  Qed.

  Lemma lty_wfg_ofres_intro s {𝔄} (T: type 𝔄) :
    wp_part s = false → (wp_res s = true → Sized 𝔄) → wp_resok s → lty_wfg s (OfRes T).
  Proof.
    intros Hp Hr Hk. split_and!; [by rewrite Hp|destruct (wp_res s); [left; by apply Hr|done]| |done].
    simpl. destruct Hk as [Hk|[Ho [Hk|Hk]]]; rewrite Hk; [by destruct (wp_op s)|by rewrite Ho..].
  Qed.

  (** The children of a node at such a position are at such positions. *)
  Lemma wp_resok_child s k : wp_resok s → (k = UNone ↔ wp_uk s = UNone) → k ≠ UTail → k ≠ UESl →
    wp_resok (wpos_child s k).
  Proof. rewrite /wp_resok /=. intros Hk Hn ??. destruct k; naive_solver. Qed.

  Lemma lty_wfg_ofres_ofty s {𝔄} (T: type 𝔄) : lty_wfg s (OfRes T) → lty_wfg s (OfTy T).
  Proof.
    intros H. destruct (lty_wfg_ofres_inv _ _ H) as (Hp & Hr & Hk).
    split_and!; [by rewrite Hp|destruct (wp_res s); [by right|done]| |done].
    simpl. by destruct Hk as [->|[_ [-> | ->]]].
  Qed.

  Lemma lty_wfg_ofres_sum_unfold s {EL 𝔄l} (T: type (enumₛ EL 𝔄l)) (tyl: typel 𝔄l) i :
    Sized (𝔄l !!ₗ i) → lty_wfg s (OfRes T) → lty_wfg s (SumLty EL tyl i (OfRes (tyl +!! i))).
  Proof.
    intros Hz H. destruct (lty_wfg_ofres_inv _ _ H) as (Hp & Hr & Hk).
    split_and!; [by rewrite Hp|destruct (wp_res s); [by left|done]|simpl; by destruct Hk as [->|[_ [-> | ->]]]|done|].
    apply lty_wfg_ofres_intro; [done|done|]. apply wp_resok_child; [done| |by destruct (wp_uk s)|by destruct (wp_uk s)].
    rewrite /uk_in. by destruct (wp_uk s).
  Qed.

  (** A strong change of the hole (retyping) into a place that is well-formed in the owned
      part. *)
  Lemma lty_wfg_plug_retype_gen {𝔅 𝔄 𝔅'} (K: pctx 𝔅 𝔄) s (lt: lty 𝔅) (lt': lty 𝔅') :
    pctx_no_sum K → pctx_owned K → wp_uk s = UNone → wp_res s = false → wp_part s = false →
    syn_sized 𝔅' → (∀ s', wp_uk s' = UNone → wp_res s' = false → wp_part s' = false → lty_wfg s' lt') →
    lty_wfg s (pctx_plug K lt) → lty_wfg s (pctx_plug (pctx_retype K 𝔅') lt').
  Proof.
    intros Hns Hnu Hk Hr Hp Hs Hlt'. revert Hns Hnu.
    induction K in s, lt, Hk, Hr, Hp |- *; cbn [pctx_plug pctx_retype pctx_no_sum pctx_owned];
      try done; intros Hns Hnu.
    - intros _. by apply Hlt'.
    - destruct u; [done|]. rewrite !lty_wfg_struct !ltys_wfg_app.
      intros (? & _ & _ & Hz & _ & Hb & H & ?). split_and!; [done|by rewrite Hr|by rewrite /= Hk| |intros _; exact I|done| |done].
      + revert Hz. rewrite /= !Forall_app !Forall_cons. intros (? & _ & ?). split_and!; [done| |done].
        by apply (pctx_root_retype_sized K).
      + eapply IHK; [| | |done|done|exact H]; by rewrite /= ?Hk.
    - intros (? & _ & _ & H). split_and!; [done|by rewrite Hr|by rewrite /= Hk|].
      eapply IHK; [| | |done|done|exact H]; by rewrite /= ?Hk.
  Qed.

  Lemma lty_wf_plug_retype_shr {𝔅 𝔄 𝔅'} `{!Sized 𝔅'} (K: pctx 𝔅 𝔄) `{!PctxOwnedPath K} (lt: lty 𝔅)
      (ty: type 𝔅') κ :
    pctx_no_sum K → lty_wf (pctx_plug K lt) →
    lty_wf (pctx_plug (pctx_retype K (at_thin_ptrₛ 𝔅')) (ShrLty (OfTy ty) κ)).
  Proof.
    intros ? H. eapply lty_wfg_plug_retype_gen; [done|done|done|done|done|exact I| |exact H].
    intros s' Hk Hr Hp. split_and!; [by rewrite Hp|by rewrite Hr|by rewrite /= Hk|done].
  Qed.

  (** A resolved leaf back to a leaf of its type, at byte trees: the leaf keeps its bytes (they are static, so the type
      is sized). *)
  Lemma res_bleaf_to_ofty {iv: bool} bk (v: bool) m {𝔄} (ty: type 𝔄) `{!ResOwn ty} lr tπ d g tid l :
    (v → bk = []) →
    ltype_obownb bk false false v iv (OfRes ty) m (lty_pat (OfRes ty)) (inl lr) tπ d g tid l ⊢
    ltype_obownb bk false false v iv (OfTy ty) m (lty_pat (OfTy ty)) (inl lr) tπ d g tid l.
  Proof.
    intros Hv. iIntros "(%x & %fbs & Rel & %Ht & B & Gho)".
    iDestruct (bkfrz_sized with "B") as %Hs. have ? : Sized 𝔄 := Hs.
    rewrite ltype_obownb_unfat //. iExists (λ _, fbs). iSplit; [done|]. iExists x, fbs.
    iFrame "Rel B". iSplit; [done|].
    iNext. iDestruct "Gho" as (d' g' [??]) "Gho". rewrite res_own.
    iDestruct (ty_gho_own_depth_mono _ d' g' d g with "Gho") as "[$ _]"; lia.
  Qed.

  (** A resolved leaf of a type without unique borrows ([ResOwn]) is an unresolved leaf
      (e.g. [&shr{κ} ty], [own_ty n int], products of such types). *)
  Lemma tctx_oplace_res_to_ofty {𝔅 𝔄} E L p n (K: pctx 𝔅 𝔄) `{!PctxOwnedPath K}
      (ty: type 𝔅) `{!ResOwn ty} :
    tctx_incl E L +[p ◁ₗown{n} pctx_plug K (OfRes ty)] +[p ◁ₗown{n} pctx_plug K (OfTy ty)]
      (λ post '-[x], post -[x]).
  Proof.
    apply (tctx_oplace_change_bhole _ _ _ _ K);
      [by intros []|apply lty_wf_to_all=> s; apply lty_wfg_ofres_ofty|done|done|done|hole_xok_solve|].
    iIntros (bk iv y ζm q tπ d g tid l Hv) "_ H !>". iExists y, tπ. iSplit; [done|].
    iSplit; [iPureIntro; apply hole_keep_bytes; [done|done|apply hole_rpin_same]|]. by iApply res_bleaf_to_ofty.
  Qed.

End res_conv.

Section res_conv_uniq.
  Context `{!typeG Σ}.

  (** A shared reference and a unique borrow of the same referent type have the same
      layout. *)
  Lemma syn_layout_at_thin_ptr_uniq_bor 𝔅 : syn_layout (at_thin_ptrₛ 𝔅) = syn_layout (uniq_borₛ 𝔅).
  Proof. by rewrite /syn_layout syn_bsize_uniq_bor syn_bsize_at_thin_ptr syn_align_uniq_bor syn_align_at_thin_ptr. Qed.

  (** A resolved unique borrow is re-read as a shared reference at its lifetime, whose
      referent is its current referent: [OfRes (&uniq{κ} ty)] becomes
      [ShrLty (OfTy ty) κ] (retyping the leaf, below no sum). This is an instruction (one
      program step, for the credits): if the borrow was resolved without κ alive
      ([resolve_keep_just]), it is resolved now, at the (alive) κ. *)
  Lemma type_oplace_res_uniq_to_shr_instr {𝔅 𝔄} `{!Sized 𝔅} E L I p n (K: pctx (uniq_borₛ 𝔅) 𝔄)
      `{!PctxOwnedPath K} κ (ty: type 𝔅) :
    pctx_no_sum K → lctx_lft_alive E L κ →
    typed_instr E L I +[p ◁ₗown{n} pctx_plug K (OfRes (&uniq{κ} ty))] (place_resolve.skipn 1)
      (const +[p ◁ₗown{n} pctx_plug (pctx_retype K (at_thin_ptrₛ 𝔅)) (ShrLty (OfTy ty) κ)])
      (λ post '-[x], post -[((x.1.1, pctx_reset K x.1.2
        ((uniq_bor_thin_ptr (pctx_get K x.1.2), uniq_bor_current (pctx_get K x.1.2))
          : ~~ (at_thin_ptrₛ 𝔅))), x.2)]).
  Proof.
    iIntros (Hns Alv tid post mask iκs [x []])
      "#LFT #LCNT #TIME #PROPH #UNIQ #E L I [(%v & %Hp & Own) _] Obs".
    destruct x as [[[l bs0] x₀] ζm].
    iDestruct "Own" as (Hwf D d g) "(#⧖ & ⧗ & -> & %Hvr & Vp & %Hle & Fr & Own)".
    have HwK : PctxSwf K by apply (pctx_swf_of_wf_ns (POwn n K) (OfRes _) (λ H, H) Hwf).
    have ? : Sized 𝔄 := pctx_root_sized K ltac:(done) (pctx_no_sum_sstep K Hns) (pctx_no_sum_ntail K Hns).
    have Hsz := lty_size_plug_retype K (OfRes (&uniq{κ} ty)) (ShrLty (OfTy ty) κ) Hns
      ltac:(by rewrite syn_layout_at_thin_ptr_uniq_bor) ltac:(done).
    rewrite /lty_size in Hsz.
    have Hvr0 := Hvr.
    rewrite oroot_val_sized in Hp. rewrite oroot_ok_sized -Hsz in Hvr.
    have [_ Hal] := proj1 (syn_layout_eq _ _)
      (pctx_root_layout K (at_thin_ptrₛ 𝔅) Hns (syn_layout_at_thin_ptr_uniq_bor 𝔅) ltac:(done)).
    iEval (rewrite oroot_fr_sized -Hsz -Hal) in "Fr".
    have ? := ptr_valid_range_Sized _ Hvr.
    rewrite !lty_rfn_plug.
    iDestruct (vroot_bown_gplug_open with "Own") as (tπh bkh) "(H & Rest & %Hlh)";
      [solve_lshape|by rewrite !prfn_pmeta_sized|by rewrite syn_vbsize_sized // -Hsz|].
    iDestruct (vroot_bframe_mode_le with "Rest") as %Hk.
    iDestruct (vroot_bframe_hole_bk with "Rest") as "[%Hbv #_]".
    iEval (rewrite ltype_obownb_unfat //) in "H".
    have ?: pctx_depth K d ≤ d by (rewrite pctx_depth_sub; lia).
    have ?: pctx_mode K 1 ≤ D by (rewrite pctx_mode_add; lia).
    iMod (llctx_interp_make_guarded with "L") as (γ) "[H1 [H2 [#Ghalf #Halfback]]]";
      [solve_ndisj|].
    set y := pctx_get K x₀.
    set y' := ((uniq_bor_thin_ptr y, uniq_bor_current y) : ~~ (at_thin_ptrₛ 𝔅)).
    iApply (wp_skipn_ctask 1 (advance_credits D) D with "TIME ⧖ [H H1 H2]"); [done| |].
    { iIntros "!> £".
      iMod (res_bleaf_uniq_to_shr with "LFT LCNT PROPH UNIQ TIME E Ghalf H1 ⧖ £ H") as "[H1 H]";
        [done|lia..|].
      iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
      iModIntro. iCombine "L H" as "R". iExact "R". }
    iIntros "[L H]".
    iExists -[(((l, bs0), pctx_reset K x₀ y'), ζm)]. iFrame "L I Obs". iSplit; [|done].
    rewrite /tctx_elt_interp. iExists (MLitV (VPtr l)). iSplit; [done|].
    iSplit; [iPureIntro; by apply (lty_wf_plug_retype_shr (POwn n K) (OfRes (&uniq{κ} ty)))|].
    iExists D, d, g.
    rewrite (lty_num_receipts_plug_retype K (OfRes (&uniq{κ} ty)) (ShrLty (OfTy ty) κ)) //.
    rewrite oroot_val_sized oroot_ok_sized oroot_fr_sized.
    iFrame "⧖ ⧗ Fr". iSplit; [done|]. iSplit; [done|].
    iSplit. { iEval (rewrite vptr_ok_Sized -Hal) in "Vp". rewrite vptr_ok_Sized. iExact "Vp". }
    iSplit; [done|].
    have ? : PctxSwf (pctx_retype K (at_thin_ptrₛ 𝔅)) := pctx_swf_c_retype K _ Hns.
    rewrite lty_rfn_plug pctx_get_reset.
    rewrite (_: lty_size (OfRes (&uniq{κ} ty)) = lty_size (ShrLty (OfTy ty) κ));
      [|by rewrite /lty_size syn_bsize_uniq_bor syn_bsize_at_thin_ptr].
    iEval (rewrite -(ltype_obownb_unfat bkh _ (pctx_hfat K true)); [|exact Hbv]) in "H".
    iDestruct (vroot_bown_gplug_close_retype _ _ _ _ _ _ _ tπh tπh _ _ _ _ _ _ _ None with "H Rest")
      as "H"; [done|apply syn_layout_at_thin_ptr_uniq_bor|done| |solve_lshape| | | | | | |].
    { by apply oroot_okm_retype_sized; [apply syn_layout_at_thin_ptr_uniq_bor|..]. }
    { by rewrite !prfn_pmeta_sized. }
    { by rewrite prfn_pmeta_sized // syn_pmeta_sized. }
    { first [by rewrite !prfn_pmeta_sized // syn_pmeta_sized|by rewrite prfn_pmeta_inl|done]. }
    { exact Hvr0. }
    { exact Hlh. }
    { split; [|apply hole_rpin_same]. intros π. split.
      - by rewrite /= bover_none.
      - rewrite !prfn_bmask_inl. apply bmask_incl_refl. }
    rewrite vroot_xbytes_none. iExact "H".
  Qed.
End res_conv_uniq.

(** * (b) Sums: case analysis on a resolved sum, and folding back *)

Section res_sum.
  Context `{!typeG Σ}.

  Lemma enum_gho_res_pinj {EL 𝔄l} i (tyl: typel 𝔄l) x0 d g tid :
    ty_gho_res (enum_ty EL tyl) (pinj i x0) d g tid ⊣⊢ ty_gho_res (tyl +!! i) x0 d g tid.
  Proof. rewrite [ty_gho_res (enum_ty EL tyl)]/ty_gho_res /enum_ty /=. by rewrite to_xsum_pinj. Qed.

  (** The same at byte trees: the resolved leaf of a sum at its frozen bytes is the sum place,
      at a tree with the same bytes. *)
  Lemma res_sum_bown {iv: bool} bk m {EL 𝔄l} (tyl: typel 𝔄l) i (a: ~~ (𝔄l !!ₗ i)) fbs d g tid l :
    bkfrz bk (enum_ty EL tyl) l (pinj i a) fbs ∗
      ▷^m (∃ d' g', ⌜d' ≤ d ∧ g' ≤ g⌝ ∗ ty_gho_res (enum_ty EL tyl) (pinj i a) d' g' tid) ⊢
    ∃ tπ, ⌜∀ π, bt_bytes (tπ π) = fbs⌝ ∗
      ⌜∀ π, bt_marks (tπ π) = replicate (length (bt_bytes (tπ π))) None⌝ ∗
      ltype_obownb bk false false false iv (SumLty EL tyl i (OfRes (tyl +!! i))) m
        (lty_pat (SumLty EL tyl i (OfRes (tyl +!! i)))) (prfn_sum (EL:=EL) i (inl (PlaceIn a))) tπ d g tid l.
  Proof.
    rewrite /= /sum_bnodeb /prfn_sum psum_proj_pinj.
    rewrite (bkfrz_sum _ _ i (tyl +!! i)).
    iIntros "[(%b1 & %b2 & %fp & -> & Rest & B) Gho]".
    iExists (λ _, bt_mid (inr <$> b1) (bt_leaf fp) (inr <$> b2)). iSplit; [done|].
    iSplit; [iPureIntro; intros π; by rewrite bt_marks_mid bt_marks_leaf /= !length_app -!replicate_add|].
    iExists b1, b2, (λ _, bt_leaf fp). iSplit; [done|]. iFrame "Rest".
    iExists a, fp. iSplit; [done|]. iSplit; [done|]. iFrame "B".
    iEval (setoid_rewrite enum_gho_res_pinj) in "Gho". done.
  Qed.

  (** Case analysis on a resolved sum at the hole of [K] (in the owned part of a place):
      the discriminant is read from the bytes of the resolved leaf ([GetDiscr]), the leaf is
      unfolded into a sum place at the variant [i] of its value, with a resolved payload,
      and the program continues with branch [i]. *)
  Lemma type_case_oplace_res {EL 𝔄l 𝔄 𝔅l 𝔇} `{!Sized 𝔄, !TCForall Sized 𝔄l} E L I (C: cctx 𝔇) p n (K: pctx (enumₛ EL 𝔄l) 𝔄)
      `{!PctxOwnedPath K} (tyl: typel 𝔄l) (T: tctx 𝔅l) el el' trl :
    IntoPlistc el el' →
    ([∗ nat] i < length 𝔄l, typed_body E L I C
      (p ◁ₗown{n} pctx_plug K (SumLty EL tyl i (OfRes (tyl +!! i))) +:: T) (el' -!! i) (trl -!! i)) -∗
    typed_body E L I C (p ◁ₗown{n} pctx_plug K (OfRes (enum_ty EL tyl)) +:: T)
      (case: (GetDiscr (syn_mty (enumₛ EL 𝔄l)) (pctx_expr K p)) of el)
      (λ post '(x -:: cl), let 'xinj i _ := to_xsum (pctx_get K x.1.2) in
        (trl -!! i) post (x -:: cl))%type.
  Proof.
    move=> ->. iIntros "el".
    iIntros (tid [x xl] mask post iκs) "#LFT #LCNT #TIME #PROPH #UNIQ #E L I C /=[Tp T] #Obs".
    destruct x as [[[l bs0] x₀] ζm].
    rewrite /tctx_elt_interp.
    iDestruct "Tp" as (v Hp Hwf D d g) "(#⧖ & ⧗p & -> & %Hvr & Vp & %Hle & Fr & Own)".
    have HwK : PctxSwf K by apply (pctx_swf_of_wf_ns (POwn n K) (OfRes _) (λ H, H) Hwf).
    rewrite oroot_val_sized in Hp.
    have ?: Closed [] (pctx_expr K p).
    { apply pctx_expr_closed; [exact (pctx_pclosed_of_wf (POwn n K) _ Hwf)|].
      have ?: Closed [] p by eapply eval_path_closed. apply _. }
    rewrite lty_rfn_plug.
    iDestruct (vroot_bown_gplug_open_rfn with "Own") as (tπh bkh) "(L1 & Rest & _)"; [by destruct Hvr|].
    iDestruct (vroot_bframe_hole_bk with "Rest") as "[%Hbv #BK]".
    iEval (rewrite ltype_obownb_unfat // /=) in "L1".
    iDestruct "L1" as (xh fbs -> Ht) "[Pt1 Gho1]".
    destruct (to_xsum (pctx_get K x₀)) as [j a] eqn:Hj.
    have Hy: pinj j a = pctx_get K x₀.
    { by rewrite -(semi_iso' to_xsum of_xsum (pctx_get K x₀)) Hj. }
    try rewrite -Hy.
    set lr := l.
    set lK := pctx_thin_ptr K (lty_size (OfRes (enum_ty EL tyl))) x₀ lr.
    (* The address of the hole. *)
    wp_bind (pctx_expr K p).
    iApply (wp_wand with "[Rest]").
    { iApply (wp_vroot_bframe_expr _ K (lty_size (OfRes (enum_ty EL tyl))) _ x₀ ζm _ tπh _ _ bs0 d g tid lr p True True with "[] Rest");
        [done|apply (pctx_mok_sized _ true); [exact sized|exact (pctx_mok_of_wf (POwn n K) _ false Hwf)]|].
      - wp_bind p. iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->".
        iFrame; by iPureIntro. }
    iIntros (w) "(-> & _ & _ & Rest)".
    (* Read the discriminant ([GetDiscr] reads the bytes of the enum). *)
    wp_bind (GetDiscr _ _).
    iApply (wp_get_discr_frz with "BK Pt1"); [done|]. iIntros "Pt1".
    wp_case. { split; [lia|]. by rewrite Nat2Z.id -vlookup_lookup plistc_to_vec_lookup. }
    iDestruct (big_sepN_lookup _ _ j with "el") as "el".
    iApply ("el" $! _ ((((l, bs0), x₀), ζm) -:: xl)
      with "LFT LCNT TIME PROPH UNIQ E L I C [-] []"); last first.
    { iApply proph_obs_impl; [|done]=>/= ?. by rewrite -?Hy to_xsum_pinj. }
    iFrame "T". iExists (MLitV (VPtr l)). iSplit; [done|].
    iSplit; [iPureIntro; apply (lty_wf_plug_change_owned (POwn n K) (OfRes (enum_ty EL tyl))); [done|];
      apply (lty_wfg_ofres_sum_unfold _ (enum_ty EL tyl)); [apply _|apply (lty_wf_plug (POwn n K)), Hwf]|].
    iExists D, d, g. iFrame "⧖".
    rewrite oroot_val_sized.
    rewrite (lty_num_receipts_plug_eq K (OfRes (enum_ty EL tyl)) (SumLty EL tyl j (OfRes (tyl +!! j)))) //.
    iFrame "⧗p Fr Vp". iSplit; [done|]. iSplit; [done|]. iSplit; [done|].
    rewrite lty_rfn_plug -Hy lty_rfn_sum_in.
    iDestruct (res_sum_bown (iv:=pctx_hinv K false) bkh (pctx_mode K 1) tyl j a with "[$Pt1 $Gho1]")
      as (tπh' Hb' Hm') "H".
    iEval (rewrite -(ltype_obownb_unfat bkh _ (pctx_hfat K true)); [|exact Hbv]) in "H".
    iDestruct (vroot_bframe_change K _ _ _ _ _ (prfn_sum (EL:=EL) j (inl (PlaceIn a))) _ tπh'
      _ _ _ _ _ _ _ None with "Rest") as "Rest"; [by rewrite Hy prfn_pmeta_sized|by rewrite prfn_pmeta_sized|..].
    1,2: (apply hole_keep_cond || apply hole_keep_ucond);
      apply hole_keep_bytes; [intros π; by rewrite Hb' Ht| |by apply pctx_tree.hole_rpin_nomarks];
      intros n' π; rewrite prfn_bmask_inl /prfn_sum; cbn [prfn_bmask];
      by rewrite psum_at_offset_pinj /bmask_at prfn_bmask_inl list_inserts_replicate_none.
    rewrite vroot_xbytes_none.
    have Hxe : ∀ r, lty_vxexcl (OfRes (enum_ty EL tyl)) r =
      lty_vxexcl (SumLty EL tyl j (OfRes (tyl +!! j))) (prfn_sum j (inl (PlaceIn a))).
    { intros r. apply functional_extensionality=> m. by rewrite /lty_vxexcl /prfn_sum /= psum_proj_pinj. }
    iEval (rewrite Hxe) in "Rest".
    iApply (vroot_bown_gplug_close with "[H] [Rest]"); [solve_lshape| |by rewrite prfn_pmeta_sized].
    iExact "H".
  Qed.
End res_sum.
