(** * Forgetting a place

  A (possibly compound) place at a position a leaf can be moved out of ([PctxMovable]) is
  forgotten: its ghost ownership is dropped (leaked) and its bytes are kept, as plain bytes.
  - [type_forget_place_instr]: [p ◁ₗ pctx_plug K lt] becomes [p ◁ₗ pctx_plug K (Moved (lty_fold lt))];
  - [type_forget_oplace_uninit_instr]: on an owned path without sums, it becomes an
    uninitialized leaf [OfTy (↯{a} n)] at the size and alignment of the place (the context is
    retyped, [pctx_retype]).

  Nothing is resolved: the prophecy variables of the unique borrows of the place are never
  resolved, the pointees of its boxes and the referents of its borrows are leaked, and the
  open tokens of its opened nodes are lost (their lifetimes cannot be ended any more). The
  place must own its bytes ([lty_forget]): no blocked or shared-blocked leaf
  outside the pointees of its pointers. The cells in its bytes are dropped
  ([mem_cell_forget]), which needs the registry of cells ([gcells_ctx]) and a later credit, so
  the rules are instructions ([Seq Skip Skip]).

  The new moved-out leaf needs a byte witness ([moved_wit]): some fancy bytes related to its
  value. The value of a moved-out leaf is irrelevant, so the rule chooses it
  ([ltype_own_fg]: a value related to the current bytes of the place). *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.prophecy Require Import pbrel.
From lrust.typing Require Export type ltype lpath lty_wf lty_forget pctx_acc vplace place_own place_ghost.
From lrust.typing Require Import pctx_tree pctx_retype.
From lrust.typing Require Import type_context programs lft_contexts uniq_util own bytes_layout bytes_exact pbrel_nodes bown_obs uninit gmb_cells place_resolve place_puniq place_proj_base place_res_rslv bmask_plug place_write.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅: syn_type.

Section forget.
  Context `{!typeG Σ}.

  (** * The rules *)

  (** At a position a leaf can be moved out of, any sized place may become a moved-out
      leaf: a well-formed place there is not at a struct tail or a whole slice part. *)
  Lemma pctx_movable_wf_to_moved {𝔅 𝔄} `{!Sized 𝔅} (K: pctx 𝔅 𝔄) (lt: lty 𝔅) (ty: type 𝔅) :
    PctxMovable K → PctxNoShr K ∧ lty_wf_to (pctx_pos K) lt (Moved ty).
  Proof.
    intros Hm. have Hn := pctx_gmovable_noshr K true Hm. split; [done|].
    have Hp : wp_op (pctx_pos K) = true ∨ wp_uk (pctx_pos K) = UNone.
    { apply (pctx_gmovable_gpos K true wpos_top); [done|done|naive_solver|]. by apply Is_true_true. }
    rewrite /lty_wf_to /lty_wf_at. revert Hp. generalize (pctx_pos K) => s Hp Hw.
    destruct (lty_wfg_node _ _ Hw) as (Hpt & Hr & Hk).
    rename select (Sized 𝔅) into Hs.
    destruct s as [rt vw pt rs uk op mt]; simpl in *.
    split_and!; [destruct pt; [exfalso|done]|destruct rs; [by left|done]| |done].
    - clear -Hs Hpt. destruct lt; simpl in Hpt; try done; by apply syn_sized_slice in Hs.
    - destruct Hp as [-> | ->]; [|by destruct op]. destruct uk; simpl; try done; exfalso;
        clear -Hs Hk; destruct lt; simpl in Hk; try done;
        try (by apply syn_sized_slice in Hs);
        rewrite /lty_esized in Hk; try (destruct Hk as [Hk _]);
        match goal with |- False => idtac end;
        repeat match goal with
        | H : match ?𝔄 with _ => _ end |- _ => destruct 𝔄; try done
        end; by apply syn_sized_slice in Hs.
  Qed.

  (** Forgetting the place [lt] at the hole of [K], at a position a leaf can be moved out of
      ([PctxMovable]: below no shared reference or resolved unique borrow, and every unique
      borrow on the path followed by an opened node before the hole): it becomes a moved-out
      leaf of its folded type, at a new value (irrelevant: the value of a moved-out leaf
      cannot be used). The place must own its bytes ([lty_forget]); its ghost ownership is leaked,
      nothing is resolved. Below an unfolded union whose field has the hole in its region and
      has a valid sibling, the bytes of the hole are shared with the storage of the union, and
      only a place without cells is forgotten ([PctxMoveOk K]: [PctxMoveNoCell K] or
      [PctxUExcl K]; a place with cells is forgotten with the whole union). *)
  Lemma type_forget_place_instr {𝔅 𝔄} `{!Sized 𝔅} E L I p (K: pctx 𝔅 𝔄) `{!PctxVRoot K}
      `{!PctxMovable K} `{!PctxMoveOk K} (lt: lty 𝔅) :
    lty_forget lt →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (Moved (lty_fold lt))])
      (λ post '-[x], λ mask π, ∀ y, post -[(pctx_set K x.1 y, x.2)] mask π).
  Proof.
    rename select (PctxMovable K) into HM. intros Hfg.
    have [? Hto] := pctx_movable_wf_to_moved K lt (lty_fold lt) HM.
    have Hu : pctx_uend K = None by apply (pctx_gmovable_uend K true), HM.
    iIntros (tid post mask iκs [[x₀ ζm] []]) "#LFT #LCNT #TIME #PROPH #UNIQ #E L I [P _] Obs".
    iDestruct (tctx_elt_vplace_at with "P") as (v D Hp) "P".
    iDestruct (vplace_at_plug with "P") as (Hwf) "(#⧖ & ⧗p & Own)".
    have Hwf' : lty_wf (pctx_plug K (Moved (lty_fold lt))) by apply (lty_wf_plug_to K lt).
    have Hok : lty_hok K (Moved (lty_fold lt)) by apply lty_hok_hole_of_wf, Hto, lty_wf_plug.
    iDestruct (invctx_interp_gcells with "I") as "[#GC I]".
    iApply (wp_persistent_time_receipt with "TIME ⧖"); [solve_ndisj|]. iIntros "£ _".
    iDestruct (lc_weaken (pctx_vacc_cred K D + 1) with "£") as "[£a £1]";
      [have := pctx_vacc_cred_le K D; rewrite /advance_credits; nia|].
    iAssert (True &&{↑NllftG}&&> @[pctx_olft K false])%I as "#Gu".
    { by iApply pctx_olft_movable_guard. }
    (* The access is exclusive unless the frame sees the bytes of the hole as shared with a
       valid sibling. *)
    set xb := negb (pctx_xseen K) || pctx_uexcl K.
    iMod (vroot_bacc_olft_m xb K lt _ _ _ _ _ _ _ True%I with "LFT PROPH UNIQ Gu [//] £a Own")
      as (G' dh gh tπh bkh bss) "(% & G' & #G'G & -> & %Hdh & %Hagr & #(_ & %Hbk & Wf) & H & P & #UI & Cl)";
      [rewrite /xb; destruct (negb (pctx_xseen K) || pctx_uexcl K);
         [exact hole_xhook_excl|exact hole_xhook_shared]|
       done|solve_ndisj|apply lty_rfn_pmeta, (lty_pmok_of_wf K lt Hwf)|solve_lshape|
       rewrite /hole_xpre /PctxUExcl /xb; destruct (pctx_xseen K), (pctx_uexcl K); simpl; try done;
         intros _ _; split; [done|left; split_and!; [apply sized|done|by apply lty_pat_tok]]|].
    destruct Hdh as (Hdh & Hgh & Hin).
    iEval (rewrite (pctx_kind_owned K) //) in "H". iEval (rewrite /hole_bown) in "H".
    iEval (rewrite /pctx_vbcloser_gen (pctx_kind_owned K) //) in "Cl".
    (* The bytes of the tree of the place are a byte witness of a value. *)
    iDestruct (bi.persistent_entails_r _ _ (ltype_obown_fgw lt bkh _ _ _ _ _ _ _ _ _ Hfg (lty_rok_rfn _ _ _ _))
      with "H") as "[H %Hw]".
    destruct Hw as (y & fbs & Hb & Hy & Hm).
    (* Plain bytes of the place: at [[]] with its cells dropped, at a backend (a place without
       cells) from the references of the storages. *)
    iAssert (|={⊤ ∖ ↑advN}=> ∃ bs, bkmt bkh (pctx_vloc K (lty_size lt) x₀) bs ∗
      ⌜length bs = syn_bsize 𝔅 ∧ moved_rd (pctx_hinv K false) 𝔅 bs ∧
        thin_ptr_aligned (pctx_vloc K (lty_size lt) x₀) (syn_align 𝔅)⌝)%I with "[H £1]"
      as ">(%bs & Hbs & %Hl & %Hrd & %Hal)".
    { destruct bkh as [|γ bk].
      - iDestruct (ltype_bown_own with "H") as "H".
        iMod (ltype_own_fg with "GC £1 H") as "((%bs & Hbs & %Hl & %Hrd) & %Hal & _)";
          [solve_ndisj|done|apply lty_rok_rfn|].
        iModIntro. iExists bs. by iFrame.
      - have Hnc : syn_nocell 𝔅.
        { apply (pctx_move_ok_nocell K); rewrite /xb in Hbk;
            destruct (pctx_xseen K), (pctx_uexcl K); simpl in Hbk;
            try discriminate (Hbk Logic.I); by [|intros ?]. }
        iMod (ltype_obownb_nb with "Wf H") as (bs Hbs) "Hbs";
          [solve_ndisj|done|done|by apply lty_pat_tok|].
        iModIntro. iExists bs. by iFrame. }
    iMod ("Cl" $! (Moved (lty_fold lt)) (inl (PlaceIn y)) dh gh D [] 1%Qp True%I None (λ _, bt_leaf fbs)
      with "[//] [//] [//] [%] [%] [%] [//] [%] [%] [%] [] [] ⧖ G' P [] [Hbs]") as "(Own & _ & _)".
    { intros ??. rewrite app_nil_r. apply prfn_rsv_in. }
    { apply prfn_pmeta_eq_sized, sized. }
    { by eexists. }
    { lia. }
    { apply hole_keep_ok, hole_keep_bytes;
        [intros π; by rewrite /= (Hb π)|intros n π; by rewrite Hm prfn_bmask_inl|apply hole_rpin_leaf]. }
    { rewrite /hole_xcond /xb. destruct (pctx_xseen K), (pctx_uexcl K); simpl;
        first [by intros _; left; split|by intros _; rewrite (slty_excl_forget lt Hfg)|by intros _; rewrite (slty_vexcl_forget lt _ _ Hfg)|done]. }
    { iApply prfn_sem_sized. apply sized. }
    { iLeft. iPureIntro. split; apply list_subseteq_nil. }
    { done. }
    { iIntros "_ !>". iSplit; [|done]. rewrite /hole_bown. cbn [ltype_obownb].
      rewrite /moved_bleafb ty_bsize_eq ty_align_eq.
      iExists bs, fbs. iFrame "Hbs". iPureIntro.
      split_and!; [done|exact Hy|done|done|apply sized|done]. }
    wp_seq. wp_seq. wp_seq.
    iExists -[(pctx_set K x₀ y, ζm)]. iFrame "L I". iSplitR "Obs".
    { iSplit; [|done]. iApply tctx_elt_vplace_at. iExists _, D. iSplit; [done|].
      iApply vplace_at_plug. iSplit; [done|]. iFrame "⧖". iSplitL "⧗p".
      { iApply (cumulative_time_receipt_mono with "⧗p"). rewrite !lty_vnrc_plug /=. lia. }
      by rewrite pctx_get_set // pctx_vrfn_set. }
    iApply (proph_obs_impl with "Obs")=> π Hπ. apply Hπ.
  Qed.

  (** ** Forgetting a place into an uninitialized leaf, on an owned path *)

  Lemma pctx_reset_set {𝔅 𝔄 𝔅'} (K: pctx 𝔅 𝔄) x y (z: ~~𝔅') :
    pctx_owned K → pctx_no_sum K → pctx_reset K (pctx_set K x y) z = pctx_reset K x z.
  Proof.
    induction K in x, y |- *; simpl; intros Ho Hns; try done.
    - destruct u; [done|]. by rewrite papp_sepl papp_sepr /= IHK.
    - by rewrite IHK.
  Qed.

  (** The uninitialized type at the size and the alignment of [𝔅] has its layout. *)
  Lemma syn_layout_uninit 𝔅 :
    syn_layout (uninitₛ (syn_bsize 𝔅) (syn_align 𝔅)) = syn_layout 𝔅.
  Proof.
    rewrite /syn_layout. f_equal. rewrite /syn_align /= /uninit_align.
    have Hp := mty_align_pow2 _ (syn_mty_wf 𝔅). have Hd := mty_align_divide _ (syn_mty_wf 𝔅).
    apply is_pow2b_spec in Hp. rewrite /syn_bsize in Hd |- *. rewrite /syn_align in Hp |- *.
    rewrite Hp /=. apply Nat.Lcm0.mod_divide in Hd.
    by rewrite Hd.
  Qed.

  (** A moved-out leaf at the hole of an owned path without sums is an uninitialized leaf of
      its size and alignment (retyping the context); the boxes above the hole record the plain
      bytes [bs] of its memory. *)
  Lemma tctx_oplace_moved_uninit {𝔅 𝔄} `{!Sized 𝔅} E L p n (K: pctx 𝔅 𝔄) `{!PctxOwnedPath K}
      (ty: type 𝔅) :
    pctx_no_sum K →
    tctx_incl E L +[p ◁ₗown{n} pctx_plug K (Moved ty)]
      +[p ◁ₗown{n} pctx_plug (pctx_retype K (uninitₛ (syn_bsize 𝔅) (syn_align 𝔅)))
          (OfTy (↯{syn_align 𝔅} (syn_bsize 𝔅)))]
      (λ post '-[x], λ mask π, ∀ bs, length bs = syn_bsize 𝔅 →
        post -[(pctx_bset (POwn n (pctx_retype K (uninitₛ (syn_bsize 𝔅) (syn_align 𝔅))))
          (x.1.1, pctx_reset K x.1.2 (() : ~~ (uninitₛ (syn_bsize 𝔅) (syn_align 𝔅)))) 0 (inr <$> bs),
          x.2)] mask π).
  Proof.
    intros Hns. split; [intros ?? Heq [? []] ??; simpl; by setoid_rewrite Heq|].
    iIntros (G tid [[[[l bs0] x₀] ζm] []] mask post ?) "_ _ _ _ _ _ $ [(%v & %Hp & Own) _] Obs".
    iDestruct "Own" as (Hwf D d g) "(#⧖ & ⧗ & -> & %Hvr & Vp & %Hle & Fr & Own)".
    set 𝔅' := uninitₛ (syn_bsize 𝔅) (syn_align 𝔅).
    have HwK : PctxSwf K by apply (pctx_swf_of_wf_ns (POwn n K) (Moved ty) (λ H, H) Hwf).
    have ? : Sized 𝔄 := pctx_root_sized K ltac:(done) (pctx_no_sum_sstep K Hns) (pctx_no_sum_ntail K Hns).
    have Hs' : Sized 𝔅' by done.
    have ? : Sized (pctx_root K 𝔅') :=
      pctx_root_sized (pctx_retype K 𝔅') Hs' (pctx_retype_nsstep K 𝔅' Hns) (pctx_retype_ntail K 𝔅' Hns).
    have Hlay := syn_layout_uninit 𝔅. have Hkd : syn_kind 𝔅' = syn_kind 𝔅.
    { by rewrite !syn_kind_sized. }
    have Hsz := lty_size_plug_retype K (Moved ty) (OfTy (↯{syn_align 𝔅} (syn_bsize 𝔅))) Hns Hlay Hkd.
    rewrite /lty_size in Hsz.
    have Hvr0 := Hvr.
    rewrite oroot_val_sized in Hp. rewrite oroot_ok_sized -Hsz in Hvr.
    have [_ Hrl] := proj1 (syn_layout_eq _ _) (pctx_root_layout K 𝔅' Hns Hlay Hkd).
    iEval (rewrite oroot_fr_sized -Hsz -Hrl) in "Fr".
    rewrite !lty_rfn_plug.
    iDestruct (vroot_bown_gplug_open with "Own") as (tπh bkh) "(H & Rest & %Hlh)";
      [solve_lshape|by rewrite prfn_pmeta_inl|by rewrite syn_vbsize_sized // -Hsz|].
    iAssert ⌜bkh = []⌝%I as %->.
    { iDestruct "Rest" as (?) "(_ & _ & _ & _ & Fr0)".
      by iDestruct (pctx_obgownb_nosum_bk with "Fr0") as %[-> | ->]. }
    iDestruct (ltype_bown_own with "H") as "H".
    have Hsz1 : lty_size (OfTy (↯{syn_align 𝔅} (syn_bsize 𝔅))) = lty_size (Moved ty)
      by rewrite /lty_size (proj1 (proj1 (syn_layout_eq _ _) Hlay)).
    (* The new leaf, at the memory of the old one. *)
    iAssert (ltype_own_ogcp false false (pctx_hfat K true) (pctx_hinv K false) (OfTy (↯{syn_align 𝔅} (syn_bsize 𝔅)))
      (Owned (pctx_mode K 1)) PatLeaf (inl (PlaceIn (() : ~~ 𝔅'))) (pctx_depth K d) g tid
      (pctx_thin_ptr K (lty_size (OfTy (↯{syn_align 𝔅} (syn_bsize 𝔅)))) x₀ l))%I with "[H]" as "H".
    { rewrite Hsz1 (ltype_own_gcp_sized (𝔄:=𝔅')). cbn [ltype_own_ogcp lty_pat lty_rfn].
      rewrite /moved_leaf /leaf_own /leaf_owned_s /leaf_owned /ofty_owned.
      iDestruct "H" as "((%bs & Pt & %Hlen & _) & %Hal & _)". iExists (). iSplit; [done|].
      iSplitL; [|iApply bi.laterN_intro; by rewrite /= /syn_vtable_own /=].
      iApply (bytes_own_of_bytes with "Pt").
      { rewrite /ty_align /= /uninit_align. destruct (_ && _); [|apply thin_ptr_aligned_1].
        by rewrite -(ty_align_eq ty). }
      exists (VTuple []). split; [done|].
      rewrite decode_value_tuple decide_True //. rewrite Hlen. apply ty_bsize_eq. }
    rewrite ltype_own_bown. iDestruct "H" as (tπh') "H".
    iDestruct (ltype_obown_ofty_plain with "H") as %(bs & Hbs & Hlbs); [by intros []; eexists|].
    iDestruct (ltype_obown_ofty_nomarks with "H") as %Hnm.
    have Hlbs' : length bs = syn_bsize 𝔅.
    { rewrite Hlbs. destruct (pctx_hfat K true); [by rewrite ty_vsize_sized ty_bsize_eq|by rewrite ty_bsize_eq]. }
    iModIntro.
    iExists -[(pctx_bset (POwn n (pctx_retype K 𝔅')) ((l, bs0), pctx_reset K x₀ (() : ~~ 𝔅')) 0
      (inr <$> bs), ζm)].
    iSplitR "Obs"; last first.
    { iApply (proph_obs_impl with "Obs")=> π Hπ. by apply Hπ. }
    iSplit; [|done]. cbn [pctx_bset fst snd].
    rewrite pctx_in_region_retype // pctx_hole_offset_reset // Nat.add_0_r -(vroot_xbytes_some K x₀).
    rewrite /tctx_elt_interp. iExists (MLitV (VPtr l)). iSplit; [done|].
    iSplit; [iPureIntro; by apply (lty_wf_plug_retype (POwn n K) (Moved ty))|].
    iExists D, d, g.
    rewrite (lty_num_receipts_plug_retype K (Moved ty) (OfTy (↯{syn_align 𝔅} (syn_bsize 𝔅)))) //.
    rewrite oroot_val_sized oroot_ok_sized oroot_fr_sized.
    iFrame "⧖ ⧗ Fr". iSplit; [done|]. iSplit; [done|].
    iSplitL "Vp"; [rewrite !vptr_ok_Sized Hrl; iExact "Vp"|]. iSplit; [done|].
    have ? : PctxSwf (pctx_retype K 𝔅') := pctx_swf_c_retype K _ Hns.
    rewrite lty_rfn_plug pctx_get_bset pctx_get_reset.
    iEval (rewrite -Hsz1) in "Rest".
    iApply (vroot_bown_gplug_close_retype K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Some (inr <$> bs))
      with "H Rest"); [done|done|done| |solve_lshape| | | | | |].
    { by apply oroot_okm_retype_sized. }
    { by rewrite !prfn_pmeta_sized. }
    { by rewrite prfn_pmeta_inl. }
    { first [by rewrite !prfn_pmeta_sized // syn_pmeta_sized|by rewrite prfn_pmeta_inl|done]. }
    { exact Hvr0. }
    { exact Hlh. }
    { split; [|by apply hole_rpin_nomarks]. intros π. rewrite Hbs prfn_breg_in length_fmap Hlh Hlbs' syn_vbsize_sized //. }
  Qed.

  (** A path without sums has no union step. *)
  Lemma pctx_no_sum_xseen {𝔅 𝔄} (K: pctx 𝔅 𝔄) : pctx_no_sum K → pctx_xseen K = false.
  Proof. induction K; simpl; try done; [destruct u; [done|]|..]; by apply IHK. Qed.

  (** Forgetting the place [lt] at the hole of an owned path without sums: it becomes an
      uninitialized leaf of its size and alignment ([type_forget_place_instr], then
      [tctx_oplace_moved_uninit]); the root and the boxes above the hole record the plain bytes
      [bs] of its memory (its old bytes when it has no cells). *)
  Lemma type_forget_oplace_uninit_instr {𝔅 𝔄} `{!Sized 𝔅} E L I p n (K: pctx 𝔅 𝔄)
      `{!PctxOwnedPath K} (lt: lty 𝔅) :
    pctx_no_sum K → lty_forget lt →
    typed_instr E L I +[p ◁ₗown{n} pctx_plug K lt] (Seq Skip Skip)
      (const +[p ◁ₗown{n} pctx_plug (pctx_retype K (uninitₛ (syn_bsize 𝔅) (syn_align 𝔅)))
          (OfTy (↯{syn_align 𝔅} (syn_bsize 𝔅)))])
      (λ post '-[x], λ mask π, ∀ bs, length bs = syn_bsize 𝔅 →
        post -[(pctx_bset (POwn n (pctx_retype K (uninitₛ (syn_bsize 𝔅) (syn_align 𝔅))))
          (x.1.1, pctx_reset K x.1.2 (() : ~~ (uninitₛ (syn_bsize 𝔅) (syn_align 𝔅)))) 0 (inr <$> bs),
          x.2)] mask π).
  Proof.
    intros Hns Hfg. have ? : PctxMovable (POwn n K) by apply pctx_owned_movable.
    have ? : PctxMoveNoCell (POwn n K) by rewrite /PctxMoveNoCell /= (pctx_no_sum_xseen K Hns).
    eapply typed_instr_tr_impl; last first.
    { eapply typed_instr_incl_r; [apply (type_forget_place_instr _ _ _ p (POwn n K) lt Hfg)|].
      intros ?. by apply tctx_oplace_moved_uninit. }
    intros post [x []] mask π Hπ y bs Hbs. simpl. rewrite pctx_reset_set //. by apply Hπ.
  Qed.
End forget.

(** [lty_forget] for a concrete place type. *)
Ltac solve_lty_forget := cbn [lty_forget]; split_and!; try done.
