From iris.proofmode Require Import proofmode.
From iris.algebra Require Import dfrac_agree.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export type uninit uninit_lm.
From lrust.typing Require Import type_context programs lft_contexts value_ctx own uniq_util
  bytes_layout gcont gmb_cells pbrel_nodes ltype lpath lty_wf pctx_acc vplace place_ghost place_own
  place_resolve place_res_rslv place_forget_gen.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

(** * Droppable unique borrows

[&uniq_droppable{κ} ty] is a unique borrow at [κ] whose lender only gets back the memory of
the referent ([mem_cellv]: its bytes, which may embed cells, valid at the reads of [ty]), and
not the ownership of [ty]: the
borrower may move the referent out ([type_udrop_move_instr]), e.g. to free a box it contains.
Its value is the address of the referent and the current value of the referent (as for a
shared reference; its syntactic type is [uniq_dropₛ 𝔄], whose MiniRust type is that of a mutable
reference); it has no final value.

The borrow is a full borrow of the lifetime logic, of a one-shot body ([udrop_body]): the
exact contents of the referent ([cbytes]), or, once the referent has been moved out, its
memory (the bytes left by the move) with the token of the borrower ([udrop_tok]), which excludes that case for the
borrower. The ownership of the value is outside the borrow (as in a box) and is never given
back. The lender is a drop-blocked leaf ([DropBlocked ty κ], [type_borrow_droppable_place_instr]):
it gets back the memory of the referent in either case. *)

Implicit Type 𝔄 𝔅: syn_type.

(** A box of the pointee type [ty] whose block has the size of [ty] (for an unsized pointee
    the block has the size of the value, [own_blk]). *)
Notation box_ty ty := (own_ty (ty_bsize ty) ty).

Section uniq_drop.
  Context `{!typeG Σ}.

  (** The token of the borrower of a droppable borrow (exclusive). *)
  Definition udrop_tok (γ: gname) : iProp Σ :=
    own γ (to_dfrac_agree (DfracOwn 1) (0%nat : leibnizO nat)).

  Lemma udrop_tok_excl γ : udrop_tok γ -∗ udrop_tok γ -∗ False.
  Proof.
    iIntros "A B". iDestruct (own_valid_2 with "A B") as %Hv.
    apply dfrac_agree_op_valid in Hv as [Hv _]. by apply dfrac_valid_own_r in Hv.
  Qed.

  (** The body: the exact contents of the referent [x] at [l], or, once the referent has been
      moved out, its memory with the token [γ] of the borrower: the bytes left by the move, valid
      at the reads of [ty] ([pb_reads_ok]). *)
  Definition udrop_body {𝔄} (ty: type 𝔄) (γ: gname) (l: thin_ptr) (x: ~~𝔄) : iProp Σ :=
    (udrop_tok γ ∗ ∃ bs, l ↦b bs ∗ ⌜length bs = ty_bsize ty ∧ pb_reads_ok (syn_pbytes 𝔄) bs⌝) ∨
    cbytes ty x l.

  (** The memory of the exact contents of a value: contents at the MiniRust type of [𝔄]
      ([mem_cellv]). *)
  Lemma cbytes_mem_cellv {𝔄} (ty: type 𝔄) x l : cbytes ty x l ⊢ mem_cellv 𝔄 l.
  Proof.
    iIntros "B". iDestruct (bytes_own_fval with "B") as %[fv Hfv].
    iDestruct (bytes_own_aligned with "B") as %Hal. iLeft. iExists fv.
    rewrite /cbytes (bytes_own_gcont _ _ _ fv) // (ty_mty_eq ty) //.
  Qed.

  (** The memory of a body, once given back. *)
  Lemma udrop_body_mem_cellv {𝔄} (ty: type 𝔄) γ l x : udrop_body ty γ l x ⊢ mem_cellv 𝔄 l.
  Proof.
    iIntros "[[_ (%bs & Hbs & [%Hl %Hr])]|C]"; [|by iApply cbytes_mem_cellv].
    iRight. iExists bs. iFrame. iPureIntro. by rewrite -(ty_bsize_eq ty).
  Qed.

  (** Thin boxes of pointees of the same kind have the same memory. *)
  Lemma mem_cellv_box_kind {𝔅 𝔅'} l : syn_kind 𝔅' = syn_kind 𝔅 →
    mem_cellv (boxₛ 𝔅') l ⊢ mem_cellv (boxₛ 𝔅) l.
  Proof.
    intros Hk. rewrite /mem_cellv !syn_bsize_box !syn_pbytes_box Hk.
    iIntros "[[%fv C]|B]"; [iLeft; iExists fv|by iRight].
    rewrite -(gcont_erase l (syn_mty (boxₛ 𝔅)) fv) -(gcont_erase l (syn_mty (boxₛ 𝔅')) fv)
      !syn_mty_box Hk. done.
  Qed.

  (** The ownership of the borrow of the referent [x] at [l], outside the ownership of [x]. *)
  Definition udrop_own {𝔄} (κ: lft) (ty: type 𝔄) (l: thin_ptr) (x: ~~𝔄) : iProp Σ :=
    ∃ γ, udrop_tok γ ∗ &{κ} (udrop_body ty γ l x).

  Program Definition uniq_drop_ty {𝔄} (κ: lft) (ty: type 𝔄) : type (uniq_dropₛ 𝔄) := {|
    ty_lfts := κ :: ty.(ty_lfts);
    ty_E := ty.(ty_E) ++ ty_outlives_E ty κ;
    ty_gho_own x d g tid := [S(d') := d]
      (⌜ty_vvalid ty x.1 x.2⌝ ∗ vptr_ok x.1 x.2) ∗ udrop_own κ ty x.1 x.2 ∗
        ▷ ty.(ty_gho_own) x.2 d' g tid;
    ty_gho_res x d g tid := [S(d') := d]
      (⌜ty_vvalid ty x.1 x.2⌝ ∗ vptr_ok x.1 x.2) ∗ udrop_own κ ty x.1 x.2 ∗
        ▷ ty.(ty_gho_own) x.2 d' g tid;
    ty_gho_pers x d g tid := [S(d') := d]
      ⌜ty_vvalid ty x.1 x.2⌝ ∗ ▷ ty.(ty_gho_pers) x.2 d' g tid;
    ty_meta := syn_meta _; ty_val := syn_val; ty_meta_eq := eq_refl; ty_val_eq _ := eq_refl;
    ty_fval := syn_fval; ty_fval_eq _ := eq_refl;
    ty_shr κ0 x d g tid :=
      ⌜ty_vvalid ty x.1 x.2⌝ ∗ [S(d') := d] ▷ ty.(ty_shr) κ0 x.2 d' g tid;
  |}%I.
  Next Obligation.
    move=> 𝔄 κ ty [|d] g d' g' x tid ??; iIntros "H" => //=.
    iDestruct "H" as "(Hv & Hu & Hgho)". destruct d'; first lia => /=.
    iDestruct (ty.(ty_gho_own_depth_mono) with "Hgho") as "[$ Hwand]" => //; first lia.
    iFrame. iIntros "($ & $ & Hgho)". by iApply "Hwand".
  Qed.
  Next Obligation.
    move=> 𝔄 κ ty [|d] g d' g' x tid ??; iIntros "H" => //=.
    destruct d'; first lia => /=. iDestruct "H" as "[$ H]".
    iDestruct (ty.(ty_gho_pers_depth_mono) with "H") as "$" => //; first lia.
  Qed.
  Next Obligation.
    intros 𝔄 κ ty x [|d] g tid; [by iIntros|]. iIntros "([$ _] & _ & G)". iNext.
    by iApply ty_gho_pers_impl.
  Qed.
  Next Obligation.
    intros 𝔄 κ ty κ0 κ1 x m d g tid. iIntros "#Incl [$ Shr]".
    destruct d as [|d']; [done|]. iNext. iApply (ty_shr_lft_mono with "Incl Shr").
  Qed.
  Next Obligation.
    intros 𝔄 κ ty κ0 d g d' g' x tid ??. iIntros "[$ Shr]".
    destruct d as [|d0]; [done|]. destruct d' as [|d0']; [lia|]. iNext.
    iApply (ty_shr_depth_mono with "Shr"); lia.
  Qed.
  Next Obligation.
    intros 𝔄 κ ty E κ0 x d g tid G ??. iIntros "#LFT #Incl #Pers #Gκ G Bor".
    destruct d as [|d']; [done|]. simpl. iDestruct "Pers" as "[%Hvp Pers]".
    iAssert (κ0 ⊑ ty_lft ty)%I as "#Incl'".
    { iApply (llftl_incl_trans with "Incl"). iApply llftl_intersect_incl_r. }
    iMod (llftl_sep_split with "LFT Bor") as "[_ Bor]"; [solve_ndisj|].
    iMod (llftl_sep_split with "LFT Bor") as "[_ Bor]"; [solve_ndisj|].
    iMod (llftl_bor_later_step with "LFT Gκ G Bor") as "Upd"; [first [apply _ | solve_ndisj]..|].
    iModIntro. iModIntro. iNext. iMod "Upd" as "[G Bor]".
    iMod (ty_share with "LFT Incl' Pers Gκ G Bor") as "Shr"; [done..|].
    iModIntro. iApply (step_fupdN_wand with "Shr"). iIntros ">[$ Shr] !>".
    iSplit; [done|]. by iNext.
  Qed.
  Next Obligation.
    intros 𝔄 κ ty κ0 x n0 d g tid R.
    iIntros "#LFT #Incl #Shr".
    destruct d as [|d']; [by iDestruct "Shr" as "[_ []]"|]. simpl.
    iAssert (κ0 ⊑ ty_lft ty)%I as "#Incl'".
    { iApply (llftl_incl_trans with "Incl"). iApply llftl_intersect_incl_r. }
    iApply (bi.laterN_le (S (d' * (g + 2)))). { lia. }
    iDestruct "Shr" as "[_ Shr]".
    iNext.
    iDestruct (ty_shr_guard_proph ty κ0 x.2 n0 d' g tid R with "LFT Incl' Shr")
      as "GP".
    iDestruct (proph_grd_laterN_map _ _ _ _ (λ a, (x.1, a)) _ (vπ x) with "GP") as "GP2";
      [done|].
    iApply (proph_grd_laterN_mono with "GP2"); lia.
  Qed.
  Next Obligation. by iIntros. Qed.
  Next Obligation.
    intros 𝔄 κ ty x [|d] g tid; [by iIntros|]. iIntros "([$ _] & _ & G)". iNext.
    by iApply ty_gho_pers_impl.
  Qed.
  Next Obligation.
    intros 𝔄 κ ty E κ0 x d g tid G ??. iIntros "#LFT #Incl #Gκ G R".
    destruct d as [|d']; [done|]. simpl. iDestruct "R" as "([%Hvp #Vp] & U & Own)".
    iAssert (κ0 ⊑ ty_lft ty)%I as "#Incl'".
    { iApply (llftl_incl_trans with "Incl"). iApply llftl_intersect_incl_r. }
    iModIntro. iModIntro. iNext.
    iDestruct (ty_gho_pers_impl with "Own") as "#Pers".
    iMod (llftl_borrow _ κ0 with "LFT [Own]") as "[Bor Inh]"; [solve_ndisj|iNext; iExact "Own"|].
    iMod (ty_share with "LFT Incl' Pers Gκ G Bor") as "Shr"; [done..|].
    iModIntro. iApply (step_fupdN_wand with "Shr"). iIntros ">[$ Shr] !>".
    iSplitL "Shr"; [iSplit; [done|]; by iNext|].
    iIntros "#†". iMod ("Inh" with "†") as "Own". iModIntro. iNext.
    iSplitR; [by iSplit|]. by iFrame.
  Qed.
  Next Obligation. solve_vtable_nil. Qed.
  (* The check of a mutable reference does not read its referent ([check_ptr]). *)
  Next Obligation.
    intros 𝔄 κ ty E [l x] [|d] g tid G σ fv v' ? Hfv Hag; iIntros "_ _ $ σ Own";
      [by iDestruct "Own" as "[]"|].
    destruct (syn_fval_agree_nocell _ _ _ Hfv Hag ltac:(done)) as (v & Hv & Hcv).
    iAssert ⌜check_value σ (syn_mty (uniq_dropₛ 𝔄)) v⌝%I as %?;
      [|iFrame; iApply laterN_except_0_pure_intro; by apply Hcv].
    iDestruct "Own" as "([%Hvv Vp] & _ & _)".
    apply syn_val_uniq_drop_gen in Hv as (-> & _ & _). cbn [fst snd] in *.
    change (syn_mty (uniq_dropₛ 𝔄)) with (MPtr (PTRef Mutable (syn_pointee (syn_meta 𝔄) (syn_inhabited 𝔄) (syn_freeze 𝔄)))).
    rewrite check_value_ptr_value /=.
    iDestruct (check_safe_ptr_intro ty σ false with "σ Vp") as %?; [done|by intros ?|done].
  Qed.
End uniq_drop.

Notation "&uniq_droppable{ κ } ty" := (uniq_drop_ty κ ty)
  (at level 20, format "&uniq_droppable{ κ }  ty", right associativity) : lrust_type_scope.

Section uniq_drop_rules.
  Context `{!typeG Σ}.

  Lemma uniq_drop_resolve {𝔄} E L κ (ty: type 𝔄) :
    resolve E L (&uniq_droppable{κ} ty) (const (const True)).
  Proof. apply resolve_just. Qed.

  (** Moving the referent out of a droppable borrow ([Load] at the type of the referent): the
      value may contain cells, which are moved with it ([val_cells]); the borrow is consumed,
      its body is left with the memory of the referent (plain bytes). *)
  Lemma type_udrop_move_instr {𝔄} `{!Sized 𝔄} E L I κ (ty: type 𝔄) p :
    lctx_lft_alive E L κ → mty_nsafe (ty_mty ty) = 0 ∨ lctx_lft_alive E L (ty_lft ty) →
    typed_instr E L I +[p ◁ᵥ &uniq_droppable{κ} ty] (Load Na1Ord (ty_mty ty) p)
      (λ w, +[w ◁ᵥ ty]) (λ post '-[a], post -[a.2]).
  Proof.
    iIntros (Alv Alvty tid post mask iκs [[l x] []]) "#LFT #LCNT #TIME #PROPH #UNIQ #E L I [p _] Obs".
    wp_bind p. iApply (wp_val with "p"). iIntros (w d Hp Hw) "#⧖ Own".
    rewrite -ty_val_eq in Hw. apply syn_val_uniq_drop_gen in Hw as (-> & Hl & Hpm).
    cbn [fst snd] in *. rewrite (syn_pmeta_sized x sized) /=.
    destruct d as [|d]; [done|]. iDestruct "Own" as "([%Hv _] & (%γ & Tok & Bor) & Gho)".
    iDestruct (Alv with "LCNT L E") as "#Alv".
    iAssert ((⌜mty_nsafe (ty_mty ty) ≠ 0⌝ → llctx_interp L &&{↑NllftG}&&> @[ty_lft ty]) ∗
      llctx_interp L)%I with "[L]" as "[#AlvL L]".
    { destruct Alvty as [Hns|Alvty]; [iFrame "L"; iIntros (?); lia|].
      iDestruct (Alvty with "LCNT L E") as "#A". iFrame "L". by iIntros (_). }
    iMod (llctx_interp_make_guarded_lft with "Alv L") as (γh)
      "(H1 & H2 & #Ghalf & #Gk & #Halfback)"; [solve_ndisj|].
    iMod (llftl_bor_acc_guarded with "LFT Bor Gk H1") as "[Body Close]"; [solve_ndisj|].
    iDestruct "Body" as "[>[Tok' _]|>B]".
    { by iDestruct (udrop_tok_excl with "Tok Tok'") as %[]. }
    iDestruct (invctx_interp_gcells with "I") as "[#GC I]".
    iApply wp_fupd.
    iApply (wp_persistent_time_receipt with "TIME ⧖"); [solve_ndisj|]. iIntros "£ _".
    iDestruct (lc_weaken (1 + S (S d) + 1) with "£") as "[[£ £c] £l]";
      [rewrite /advance_credits; nia|].
    iMod (lc_fupd_elim_later with "£l Gho") as "Gho".
    iApply (wp_bytes_own_move _ ty _ _ (fractional.half γh ∗ ty.(ty_gho_own) x d (S d) tid)%I
      with "[$GC $£ $B H2 Gho £c]"); [solve_ndisj| |].
    { iIntros (fv' w' Hfv' Hag').
      iApply (ty_check_upd with "LFT [] H2 £c Gho"); [solve_ndisj|done|done|].
      iIntros (Hn). iDestruct ("AlvL" $! Hn) as "#A". iApply (guards_transitive with "Ghalf A"). }
    iIntros "!>" (vw fv bs) "(%Hfv & Hc & Hbs & %Hlen & %Hrd & H2 & Gho)".
    iMod (fupd_mask_mono with "(Close [Tok Hbs])") as "[_ H1]"; [solve_ndisj| |].
    { iSplitR; [iIntros "!> H !>"; by iLeft|]. iNext. iFrame "Tok". iExists bs. by iFrame. }
    iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
    iModIntro. iExists -[x]. iFrame "L I". iSplitR "Obs"; [|done].
    iSplit; [|done]. iExists _. iSplit; [by rewrite eval_path_of_val|].
    iExists vw, (S d), fv. iSplit; [done|]. iFrame "Hc ⧖".
    iDestruct (ty_gho_own_depth_mono _ d (S d) (S d) (S d) with "Gho") as "[$ _]"; lia.
  Qed.
End uniq_drop_rules.

Section uniq_drop_borrow.
  Context `{!typeG Σ}.

  (** At an owned path, the leaf [OfTy ty] may become [DropBlocked ty α]. *)
  Lemma lty_wf_plug_drop_blocked {𝔅 𝔄} `{!Sized 𝔅} (K: pctx 𝔅 𝔄) `{!PctxOwnedPath K} (b: bool) n
      (ty: type 𝔅) α :
    lty_wf (pctx_plug (GPOwn b n K) (OfTy ty)) → lty_wf (pctx_plug (GPOwn b n K) (DropBlocked ty α)).
  Proof.
    apply (lty_wf_plug_to (GPOwn b n K) (OfTy ty)); [|done].
    have [_ Hto] := pctx_movable_wf_to (GPOwn b n K) ty (pctx_owned_movable (GPOwn b n K) _).
    intros Hs. exact (Hto Hs).
  Qed.

  (** The droppable borrow of the leaf [OfTy ty] at the hole of an owned path [K] (sums
      allowed), at a lifetime [α] that need not be alive: the new borrow
      [&uniq_droppable{α} ty] points to the hole, whose exact contents (cells included) are the
      body of the borrow; the hole becomes [DropBlocked ty α], at the same value and byte state
      (the place keeps its type). Its lender gets back the memory of the hole; it keeps the
      registry of the cells and a later credit, to drop the cells that may be left there
      ([unblock_tctx_oplace_drop]). The unions of the path have no valid sibling of the hole's
      field ([PctxUExcl K]): the hole is reached by the exclusive access
      ([vroot_bacc_olft_m]), its bytes are in memory. *)
  Lemma type_borrow_droppable_place_instr {𝔅 𝔄} `{!Sized 𝔅} E L I p (b: bool) n (K: pctx 𝔅 𝔄)
      `{!PctxOwnedPath K} `{!PctxUExcl K} α (ty: type 𝔅) :
    typed_instr E L I +[p ◁ₗown{n} pctx_plug K (OfTy ty)] (&ᵘ (pctx_vptr (GPOwn b n K) p))
      (λ w, +[w ◁ᵥ &uniq_droppable{α} ty; p ◁ₗown{n} pctx_plug K (DropBlocked ty α)])
      (λ post '-[x], λ mask π, ∀ l, post -[(l, pctx_get K x.1.2); x] mask π).
  Proof.
    iIntros (tid post mask iκs [[x₀ ζm] []]) "#LFT #LCNT #TIME #PROPH #UNIQ #E L I [Tp _] Obs".
    iDestruct "Tp" as (v Hp) "Own".
    iDestruct (vplace_own_open (GPOwn b n K) (OfTy ty) x₀ ζm with "Own") as (Hwf D) "(#⧖ & ⧗p & Own)".
    have ? : PctxNoShr K by apply pctx_owned_noshr.
    have HUx : PctxUExcl (GPOwn b n K) by exact PctxUExcl0.
    have HM : PctxMovable (GPOwn b n K) by apply pctx_owned_movable; apply _.
    have Hu : pctx_uend (GPOwn b n K) = None by apply (pctx_gmovable_uend (GPOwn b n K) true), HM.
    have ? : PctxSwf K by apply (pctx_swf_of_wf_ns (GPOwn b n K) (OfTy ty) (λ H, H) Hwf).
    have Hwf' : lty_wf (pctx_plug (GPOwn b n K) (DropBlocked ty α)).
    { by apply lty_wf_plug_drop_blocked. }
    have ? : Closed [] (pctx_vptr (GPOwn b n K) p).
    { apply pctx_vptr_closed; [exact (pctx_pclosed_of_wf _ _ Hwf)|by eapply eval_path_closed]. }
    have Hdl : 1 ≤ pctx_dlev (GPOwn b n K) by apply pctx_vroot_dlev.
    iDestruct (invctx_interp_gcells with "I") as "[#GC I]".
    rewrite /borrow_uniq. wp_bind (Seq Skip Skip). wp_bind Skip.
    iApply (wp_persistent_time_receipt with "TIME ⧖"); [solve_ndisj|]. iIntros "£ _".
    wp_let. wp_let. wp_let. wp_let.
    (* The exclusive access to the leaf. *)
    iMod lc_zero as "£0".
    iAssert (£(pctx_vacc_cred (GPOwn b n K) D))%I with "[£0]" as "£a"; [by rewrite /pctx_vacc_cred /= pctx_ulfts_owned|].
    iMod (vroot_bacc_olft_m true (GPOwn b n K) (OfTy ty) _ x₀ ζm D tid v ⊤ True%I
      with "LFT PROPH UNIQ [] [//] £a Own")
      as (G' dh gh tπh bkh bss) "(% & G' & #G'G & -> & %Hdh & %Hagr & #(_ & %Hbk & _) & H & P & #UI & Cl)";
      [exact hole_xhook_excl|done|solve_ndisj|by rewrite prfn_pmeta_inl|solve_lshape| |
       by iApply pctx_olft_movable_guard|].
    { intros _ _. split; [done|]. left. split; [by apply sized|done]. }
    have -> : bkh = [] by apply Hbk.
    destruct Hdh as (Hdh & Hgh & Hin).
    have Hm := pctx_hmode_le (GPOwn b n K) 0.
    iEval (rewrite (pctx_kind_owned (GPOwn b n K)) //) in "H".
    iEval (rewrite /pctx_vbcloser_gen (pctx_kind_owned (GPOwn b n K)) //) in "Cl".
    set mh := pctx_hmode (GPOwn b n K) 0.
    set y := pctx_get (GPOwn b n K) x₀.
    set lK := pctx_vloc (GPOwn b n K) (lty_size (OfTy ty)) x₀.
    iDestruct (pctx_vbptrs_valid (GPOwn b n K) _ with "P") as %HlK; [apply sized|].
    have HlK' : ty_vvalid ty lK y by rewrite ty_vvalid_sized ty_bsize_eq.
    iEval (cbn [hole_bown ltype_obowncb lty_pat lty_rfn]) in "H".
    iDestruct "H" as (bπ Ht y' fbs -> Hb) "[Pt1 Gho1]".
    (* The address of the hole. *)
    iApply wp_fupd. iApply (wp_wand with "[P G']").
    { iApply (wp_pctx_vbptrs_prog ⊤ (GPOwn b n K) (lty_size (OfTy ty)) G' x₀ bss p True%I false true with "[G'] P");
        [solve_ndisj|by eapply pctx_mok_of_wf|].
      iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->". by iFrame. }
    iIntros (w) "(-> & _ & G' & P)".
    (* The ownership of the value, at the depth of the borrow. *)
    iDestruct (lc_weaken (mh + 1) with "£") as "[£ £1]"; [rewrite /advance_credits; nia|].
    iMod (lc_fupd_elim_laterN with "£ Gho1") as "Gho1".
    iDestruct (ty_gho_own_depth_mono _ _ _ (pred D) D with "Gho1") as "[Gho1 _]"; [lia|lia|].
    (* The facts of the bytes, kept by the drop-blocked leaf. *)
    iDestruct (bytes_frz_pbrel with "Pt1") as %Hwit.
    iDestruct (bytes_frz_aligned with "Pt1") as %Hal.
    iDestruct (bytes_frz_own with "Pt1") as "Pt1".
    (* The borrow of the exact contents. *)
    iMod (own_alloc (to_dfrac_agree (DfracOwn 1) (0%nat : leibnizO nat))) as (γ) "Tok";
      [done|].
    iMod (llftl_borrow _ α (udrop_body ty γ lK y) with "LFT [Pt1]") as "[Bor Inh]";
      [solve_ndisj|by iRight|].
    (* The drop-blocked leaf. *)
    iMod ("Cl" $! (DropBlocked ty α) (lty_rfn (DropBlocked ty α) y ζm (pctx_vpath (GPOwn b n K)))
      dh gh D [] 1%Qp True%I None tπh
      with "[%] [%] [%] [%] [%] [%] [%] [%] [%] [%] [] [] ⧖ G' P [] [£1 Inh]") as "(Own & _ & _)".
    { by apply lty_hok_hole_of_wf, (lty_wf_plug (GPOwn b n K) _ Hwf'). }
    { done. }
    { done. }
    { intros ??. by rewrite app_nil_r. }
    { done. }
    { apply lty_rok_in. }
    { solve_lshape. }
    { lia. }
    { apply hole_ok_same. }
    { intros _. by right. }
    { by iApply proph_obs_true. }
    { iLeft. iPureIntro. split; apply list_subseteq_nil. }
    { done. }
    { iIntros "_ !>". iSplit; [|done]. cbn [hole_bown ltype_obowncb lty_pat lty_rfn].
      iExists fbs. iSplit; [iPureIntro; intros π; by rewrite Ht Hb|]. iSplit; [done|].
      iSplitR "".
      { iFrame "GC £1". iIntros "†". iMod ("Inh" with "†") as "B". iModIntro. iNext.
        by iApply udrop_body_mem_cellv. }
      iPureIntro. split; [done|apply sized]. }
    iModIntro. iExists -[(lK, y); (x₀, ζm)].
    iFrame "L I". iSplitR "Obs"; last first.
    { iApply (proph_obs_impl with "Obs")=> π Hπ. by apply Hπ. }
    iSplitL "Tok Bor Gho1".
    { have ? : NoCell (uniq_dropₛ 𝔅) := Logic.I. rewrite tctx_val_val. iExists D. iFrame "⧖".
      iSplit.
      { iPureIntro. rewrite -ty_val_eq /=. have := ptr_val_vvalid ty lK y HlK'.
        by rewrite (syn_pmeta_sized y). }
      destruct D as [|D']; [lia|].
      iSplit; [iSplit; [done|]; iEval (cbn [fst snd]; rewrite vptr_ok_Sized -(ty_align_eq ty));
        by iPureIntro|].
      iSplitR "Gho1"; [|by iNext].
      iExists γ. iFrame. }
    iSplit; [|done]. rewrite /tctx_elt_interp. iExists _. iSplit; [done|].
    iApply (vplace_own_close (GPOwn b n K) (DropBlocked ty α) with "⧖ [⧗p]"); [done| |done].
    by rewrite (lty_vnrc_plug_eq (GPOwn b n K) (OfTy ty) (DropBlocked ty α)).
  Qed.

  (** The droppable borrow of the box at the hole of an owned path [K] (sums allowed) whose
      pointee has been dropped ([OwnPtrLty m (Moved t)]), at a lifetime [α] that need not be
      alive: the borrower gets the box as a box of uninitialized memory of the layout of its
      pointee ([box_ty (uninit (syn_ulm 𝔅))]: the plain bytes of the pointee and the right to
      free it); the hole becomes [DropBlocked (own_ty m t) α], at the same value (the place
      keeps its type). The unions of the path have no valid sibling of the hole's field
      ([PctxUExcl K]): the hole is reached by the exclusive access ([vroot_bacc_olft_m]), its
      pointer bytes are in memory. *)
  Lemma type_borrow_droppable_box_instr {𝔅 𝔄} `{!Sized 𝔅} E L I p (b: bool) n (K: pctx (boxₛ 𝔅) 𝔄)
      `{!PctxOwnedPath K} `{!PctxUExcl K} α m (t: type 𝔅) :
    m = syn_bsize 𝔅 →
    typed_instr E L I +[p ◁ₗown{n} pctx_plug K (OwnPtrLty m (Moved t))]
      (&ᵘ (pctx_vptr (GPOwn b n K) p))
      (λ w, +[w ◁ᵥ &uniq_droppable{α} (box_ty (uninit (syn_ulm 𝔅)));
              p ◁ₗown{n} pctx_plug K (DropBlocked (own_ty m t) α)])
      (λ post '-[x], λ mask π, ∀ y, post -[y; x] mask π).
  Proof.
    intros ->. set lm := syn_ulm 𝔅. set 𝔅' := uninit_lmₛ lm.
    have ? : Sized 𝔅'.
    { have Hm' : syn_meta 𝔅' = uninit_meta (syn_meta 𝔅) := eq_refl.
      rewrite /Sized /syn_sized Hm' lm_sized_uninit_meta. apply sized. }
    iIntros (tid post mask iκs [[x₀ ζm] []]) "#LFT #LCNT #TIME #PROPH #UNIQ #E L I [Tp _] Obs".
    iDestruct "Tp" as (v Hp) "Own".
    iDestruct (vplace_own_open (GPOwn b n K) (OwnPtrLty (syn_bsize 𝔅) (Moved t)) x₀ ζm with "Own")
      as (Hwf D) "(#⧖ & ⧗p & Own)".
    have ? : PctxNoShr K by apply pctx_owned_noshr.
    have HUx : PctxUExcl (GPOwn b n K) by exact PctxUExcl0.
    have HM : PctxMovable (GPOwn b n K) by apply pctx_owned_movable; apply _.
    have Hu : pctx_uend (GPOwn b n K) = None by apply (pctx_gmovable_uend (GPOwn b n K) true), HM.
    have ? : PctxSwf K by apply (pctx_swf_of_wf_ns (GPOwn b n K) (OwnPtrLty (syn_bsize 𝔅) (Moved t))
      (λ H, H) Hwf).
    have Hwf0 : lty_wf (pctx_plug (GPOwn b n K) (OfTy (own_ty (syn_bsize 𝔅) t))).
    { apply (lty_wf_plug_to (GPOwn b n K) (OwnPtrLty (syn_bsize 𝔅) (Moved t))); [|done|done].
      apply lty_wf_to_all=> s. apply lty_wfg_fold_ofty; [by intros []|done]. }
    have Hwf' : lty_wf (pctx_plug (GPOwn b n K) (DropBlocked (own_ty (syn_bsize 𝔅) t) α)).
    { by apply lty_wf_plug_drop_blocked. }
    have ? : Closed [] (pctx_vptr (GPOwn b n K) p).
    { apply pctx_vptr_closed; [exact (pctx_pclosed_of_wf _ _ Hwf)|by eapply eval_path_closed]. }
    have Hdl : 1 ≤ pctx_dlev (GPOwn b n K) by apply pctx_vroot_dlev.
    iDestruct (invctx_interp_gcells with "I") as "[#GC I]".
    rewrite /borrow_uniq. wp_bind (Seq Skip Skip). wp_bind Skip.
    iApply (wp_persistent_time_receipt with "TIME ⧖"); [solve_ndisj|]. iIntros "£ #⧖S".
    wp_let. wp_let. wp_let. wp_let.
    (* The exclusive access to the box. *)
    iMod lc_zero as "£0".
    iAssert (£(pctx_vacc_cred (GPOwn b n K) D))%I with "[£0]" as "£a"; [by rewrite /pctx_vacc_cred /= pctx_ulfts_owned|].
    iMod (vroot_bacc_olft_m true (GPOwn b n K) (OwnPtrLty (syn_bsize 𝔅) (Moved t)) _ x₀ ζm D tid v ⊤
      True%I with "LFT PROPH UNIQ [] [//] £a Own")
      as (G' dh gh tπh bkh bss) "(% & G' & #G'G & -> & %Hdh & %Hagr & #(_ & %Hbk & _) & H & P & #UI & Cl)";
      [exact hole_xhook_excl|done|solve_ndisj|done|solve_lshape| |
       by iApply pctx_olft_movable_guard|].
    { intros _ _. split; [done|]. left. split; [apply sized|done]. }
    have -> : bkh = [] by apply Hbk.
    destruct Hdh as (Hdh & Hgh & Hin).
    have Hm := pctx_hmode_le (GPOwn b n K) 0.
    iEval (rewrite (pctx_kind_owned (GPOwn b n K)) //) in "H".
    iEval (rewrite /pctx_vbcloser_gen (pctx_kind_owned (GPOwn b n K)) //) in "Cl".
    set mh := pctx_hmode (GPOwn b n K) 0.
    set y := pctx_get K x₀.2.
    set lK := pctx_vloc (GPOwn b n K) (lty_size (OwnPtrLty (syn_bsize 𝔅) (Moved t))) x₀.
    iDestruct (pctx_vbptrs_valid (GPOwn b n K) _ with "P") as %HlK0; [apply sized|].
    destruct y as [[l' bsy] y2] eqn:Hy.
    iEval (cbn [hole_bown ltype_obowncb lty_pat lty_rfn fst snd own_bnodeb]) in "H".
    iDestruct "H" as (tπ') "((%bp & %Htπ & Pt & %Hpv & %Halp) & %Hok & #Vp & %Hd0 & Fr' & %Hbt & _ & L2)".
    rewrite /moved_bleafb. iDestruct "L2" as (bs fbs' Htπ' Hw') "([Hbs %Hlbs] & %Hal' & _)". cbn [bkmt] in *.
    (* The address of the hole. *)
    iApply wp_fupd. iApply (wp_wand with "[P G']").
    { iApply (wp_pctx_vbptrs_prog ⊤ (GPOwn b n K) (lty_size (OwnPtrLty (syn_bsize 𝔅) (Moved t))) G' x₀ bss
        p True%I false true with "[G'] P"); [solve_ndisj|by eapply pctx_mok_of_wf|].
      iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->". by iFrame. }
    iIntros (w) "(-> & _ & G' & P)".
    (* The freeable token of the pointee. *)
    iDestruct (lc_weaken (mh + 1) with "£") as "[£ £1]"; [rewrite /advance_credits; nia|].
    iMod (lc_fupd_elim_laterN with "£ Fr'") as "Fr'".
    (* The box of uninitialized memory: the plain bytes of the pointee. *)
    set u := uninit_of y2.
    have Hval : lm_valid (`lm).
    { rewrite /lm syn_ulm_meta lm_valid_uninit_meta //. have Hs : syn_sized 𝔅 by apply sized.
      rewrite /syn_sized in Hs. by destruct (syn_meta 𝔅). }
    have Hal_eq : lm_align (`lm) = ty_align t.
    { by rewrite /lm syn_ulm_meta lm_align_uninit_meta lm_align_mty ty_align_eq. }
    have Hlen : length bs = mty_size (lm_vmty (`lm) (syn_pmeta u)).
    { rewrite -ty_vmty_uninit. change (mty_size (ty_vmty (uninit lm) u)) with (ty_vsize (uninit lm) u).
      by rewrite /u (ty_vsize_uninit_of t) ty_vsize_sized. }
    have Hnd : lm_hasdyn (`lm) = false.
    { rewrite /lm syn_ulm_meta lm_hasdyn_uninit_meta. apply syn_sized_nodyn. by apply sized. }
    iDestruct (vbytes_own_uninit_intro lm l' u bs with "Hbs") as "Bu";
      [done|done|by rewrite lm_vmty_align // Hal_eq|].
    iDestruct (vbytes_own_frz with "Bu") as (fbu) "Bu".
    set yb : ~~ (boxₛ 𝔅') := ((l', fbu), u).
    have Hpmu : syn_pmeta u = syn_pmeta y2 by apply syn_pmeta_uninit_of.
    (* The facts of the drop-blocked leaf: the pointer bytes are a byte witness of the box. *)
    have Hwit : moved_wit (PlaceIn (𝔄:=boxₛ 𝔅) ((l', bsy), y2)) (inr <$> bp).
    { intros π. apply pbrel_box_ptr. simpl. rewrite sem_pmeta_vπ.
      by rewrite /prfn_pmeta prfn_wit_inl in Hpv. }
    have Halb : thin_ptr_aligned lK (ty_align (own_ty (syn_bsize 𝔅) t)) by rewrite ty_align_box.
    (* The pointer bytes are the exact contents of the box. *)
    iAssert (cbytes (box_ty (uninit lm)) yb lK) with "[Pt]" as "Pt".
    { rewrite /cbytes bytes_own_frz. iExists (inr <$> bp). rewrite bytes_frz_box_gen.
      iExists bp. iSplit; [done|]. rewrite /ptr_vcell_at /yb. cbn [fst snd]. rewrite Hpmu.
      rewrite /prfn_pmeta prfn_wit_inl in Hpv. by iFrame. }
    (* The borrow of the exact contents. *)
    iMod (own_alloc (to_dfrac_agree (DfracOwn 1) (0%nat : leibnizO nat))) as (γ) "Tok";
      [done|].
    iMod (llftl_borrow _ α (udrop_body (box_ty (uninit lm)) γ lK yb) with "LFT [Pt]")
      as "[Bor Inh]"; [solve_ndisj|by iRight|].
    have Hsz : ty_bsize (uninit lm) = syn_bsize 𝔅.
    { rewrite /ty_bsize -ty_mty_eq. apply (proj1 (proj1 (syn_layout_eq _ _) (syn_layout_ulm 𝔅))). }
    have Hb : syn_bsize (boxₛ 𝔅') = syn_bsize (boxₛ 𝔅).
    { by rewrite !syn_bsize_box !syn_kind_meta /= lm_kind_uninit_meta. }
    (* The drop-blocked leaf, at the tree of the pointer bytes. *)
    iMod ("Cl" $! (DropBlocked (own_ty (syn_bsize 𝔅) t) α)
      (lty_rfn (DropBlocked (own_ty (syn_bsize 𝔅) t) α) ((l', bsy), y2) ζm (pctx_vpath (GPOwn b n K)))
      dh gh D [] 1%Qp True%I None (λ _, bt_leaf (inr <$> bp))
      with "[%] [%] [%] [%] [%] [%] [%] [%] [%] [%] [] [] ⧖ G' P [] [£1 Inh]") as "(Own & _ & _)".
    { by apply lty_hok_hole_of_wf, (lty_wf_plug (GPOwn b n K) _ Hwf'). }
    { done. }
    { done. }
    { intros ζl _. apply prfn_rsv_in. }
    { solve_pmeta. }
    { apply lty_rok_in. }
    { solve_lshape. }
    { lia. }
    { split.
      - apply hole_cond_same_bytes; [intros π; by rewrite Htπ| |apply hole_rpin_leaf].
        intros n'' π. done.
      - apply hole_keep_ucond, hole_keep_bytes; [intros π; by rewrite Htπ| |apply hole_rpin_leaf].
        intros n'' π. done. }
    { intros _. by right. }
    { by iApply prfn_sem_sized. }
    { iLeft. iPureIntro. split; apply list_subseteq_nil. }
    { done. }
    { iIntros "_ !>". iSplit; [|done]. cbn [hole_bown ltype_obowncb lty_pat lty_rfn].
      iExists (inr <$> bp). iSplit; [done|]. iSplit; [done|].
      iSplitR "".
      { iFrame "GC £1". iIntros "†". iMod ("Inh" with "†") as "B". iModIntro. iNext.
        iApply mem_cellv_box_kind; [|by iApply udrop_body_mem_cellv].
        rewrite /𝔅' /lm syn_kind_meta /= lm_kind_uninit_meta. by rewrite syn_kind_meta. }
      iPureIntro. split; [done|apply sized]. }
    iModIntro. iExists -[(lK, yb); (x₀, ζm)].
    iFrame "L I". iSplitR "Obs"; last first.
    { iApply (proph_obs_impl with "Obs")=> π Hπ. by apply Hπ. }
    iSplitL "Tok Bor Fr' Bu".
    { have ? : NoCell (uniq_dropₛ (boxₛ 𝔅')) := Logic.I. rewrite tctx_val_val. iExists (S D).
      iFrame "⧖S".
      have HlK : ty_vvalid (box_ty (uninit lm)) lK yb.
      { rewrite ty_vvalid_sized ty_bsize_eq Hb. exact HlK0. }
      iSplit.
      { iPureIntro. rewrite -ty_val_eq /=. have := ptr_val_vvalid (box_ty (uninit lm)) lK yb HlK.
        by rewrite (syn_pmeta_sized yb). }
      iSplit.
      { iSplit; [done|]. iEval (cbn [fst snd]; rewrite vptr_ok_Sized). iPureIntro.
        rewrite ty_align_box in Halb.
        rewrite /syn_align /=. exact Halb. }
      iSplitR "Fr' Bu"; [iExists γ; by iFrame|].
      iNext. destruct D as [|D']; [lia|]. simpl. iFrame "Bu".
      have Hu' : ty_vsize (uninit lm) u = syn_bsize 𝔅.
      { by rewrite (ty_vsize_uninit_of t) ty_vsize_sized ty_bsize_eq. }
      iSplitL "Fr'"; [|iNext; rewrite uninit_vtable_own_nodyn // /lm syn_ulm_kind syn_kind_sized //; apply sized]. rewrite Hu'. iSplitL "Fr'".
      - rewrite /prfn_wit oroot_fr_sized.
        rewrite own_blk_sized own_al_sized.
        rewrite (_: mty_size (lm_mty (uninit_meta (syn_meta 𝔅))) = syn_bsize 𝔅);
          [|by rewrite /syn_bsize lm_mty_size_uninit_meta].
        rewrite (_: ty_align (uninit lm) = syn_align 𝔅); [iFrame "Fr'"|].
        by rewrite ty_align_eq /syn_align /syn_mty /𝔅' /lm /= lm_mty_align_uninit_meta.
      - iSplit.
        { iPureIntro. rewrite ty_vvalid_sized ty_bsize_eq.
          destruct Hok as [Hok _]. rewrite /prfn_wit syn_vbsize_sized in Hok.
          rewrite (_: syn_bsize 𝔅' = syn_bsize 𝔅); [done|].
          by rewrite /syn_bsize /syn_mty /= lm_mty_size_uninit_meta. apply sized. }
        iDestruct (vptr_ok_salign with "Vp") as %Ha.
        rewrite (vptr_ok_sized l' u); [|apply sized]. iPureIntro.
        rewrite (_: syn_align _ = syn_align 𝔅); [done|].
        by rewrite /syn_align /syn_mty /𝔅' /lm /= lm_mty_align_uninit_meta. }
    iSplit; [|done]. rewrite /tctx_elt_interp. iExists _. iSplit; [done|].
    iApply (vplace_own_close (GPOwn b n K) (DropBlocked (own_ty (syn_bsize 𝔅) t) α) with "⧖ [⧗p]");
      [done| |].
    { by rewrite (lty_vnrc_plug_eq (GPOwn b n K) (OwnPtrLty (syn_bsize 𝔅) (Moved t))
      (DropBlocked (own_ty (syn_bsize 𝔅) t) α)). }
    rewrite (_: pctx_get (GPOwn b n K) x₀ = (l', bsy, y2)); [done|exact Hy].
  Qed.
End uniq_drop_borrow.
