(** * Deep projections: further unfolding cases ([design_docs/deep-projection-rules.md])

- The slice place of an array at any hole (below any number of unique borrows, at any depth,
  [type_vplace_asslice_*_instr]; below a shared reference, a change of the view): in [Uniq κ] mode if it is
  the whole referent of a unique borrow ([pctx_uend K = Some κ]), in [Owned] mode otherwise
  ([vhole_conv]); the same at a slice-typed hole ([type_vplace_slice_*_instr]: the referent of
  a unique borrow of a slice, the pointee of a box of a slice, the tail of a struct).
- An owned pointer that is the whole referent of a unique borrow ([&mut Box<T>]), unfolded
  and folded in [Uniq κ] mode: [vplace_conv_own_unfold_uniq], [vplace_conv_own_fold_uniq]
  (the instructions at any hole: [type_unfold_vplace_own_any_instr],
  [type_fold_vplace_own_any_instr]). *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export slice_uniq_place place_slice_uniq place_puniq place_pshr place_view.
From lrust.typing Require Import type_context programs lft_contexts uniq_util uniq_bor own
  bytes_layout value_ctx int.
From lrust.typing Require Import pctx_tree.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

Section proj_cases.
  Context `{!typeG Σ}.

  (** ** The slice place of an array at the referent of a nested unique borrow *)

  (** As [uniq_hole_conv_slice_rfn], for the slice place [AsSliceLty n ty (Ks[X])] of an
      array. *)
  Lemma uniq_hole_conv_asslice_rfn {𝔄 ℭl} κ n `{!ArrayLen n} (ty: type 𝔄)
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (X X': lty (sliceₛ 𝔄))
      (Q: plist (~~) ℭl → Prop) (P: list (~~𝔄) → plist (~~) ℭl → Prop) (R: Prop) :
    pctx_concats Ks → lty_sshape X → lty_sshape X' →
    lty_fold X' = lty_fold X → pat_blk_lfts (lty_pat X') = [] →
    (∀ xl y ζm q, Q xl → P (pctx_get Ks (array_to_list y)) xl →
      rfn_conv (lty_rfn (AsSliceLty n ty (pctx_plug Ks X)) y ζm q)
        (lty_rfn (AsSliceLty n ty (pctx_plug Ks X')) y ζm q)) →
    (∀ xl, Q xl → ∀ E ζm ys q tπ d g tid l, lazyE ⊆ E → P ys xl →
      ltype_obown false false false false X 0 (lty_pat X) (lty_rfn X ys ζm q) tπ d g tid l ={E}=∗
      ⌜R⌝ ∗ ltype_obown false false false false X' 0 (lty_pat X') (lty_rfn X' ys ζm q) tπ d g tid l) →
    uniq_hole_conv κ (AsSliceLty n ty (pctx_plug Ks X)) (AsSliceLty n ty (pctx_plug Ks X'))
      Q (λ y xl, P (pctx_get Ks (array_to_list y)) xl) R.
  Proof.
    intros HKs HX HX' Hf Hp Hr Hc.
    set lt := AsSliceLty n ty (pctx_plug Ks X). set lt' := AsSliceLty n ty (pctx_plug Ks X').
    iIntros (Huok xl x ζm q0 ξi d g tid l G E HQ HP ? HE Hvl) "#LFT #PROPH #UNIQ #Gk G £ H".
    destruct (Hr xl x ζm q0 HQ HP) as (Hpm & Hden & Hrsv & _).
    have ?: ↑NllftG ⊆ E. { trans lazyE; [apply lazyE_NllftG|done]. }
    have ?: ↑Nllft ∪ ↑prophN ⊆ E. { trans lazyE; [rewrite /lazyE; solve_ndisj|done]. }
    rewrite ltype_own_cp_uniq_cpd //. iDestruct "H" as "[[%Hfeq C] U]".
    iMod (fractional.frac_split_guard_in_half NllftG G G with "G []")
      as (γh) "[H1 [H2 [#Gh #Back]]]"; [done|iApply guards_refl|].
    iAssert (fractional.half γh &&{↑NllftG}&&> @[κ])%I as "#Hκ".
    { iApply (guards_transitive with "Gh"). iApply (guards_transitive with "Gk").
      iApply llftl_intersect_incl_l. }
    iAssert (fractional.half γh &&{↑NllftG}&&> @[ty_lft (array_ty n ty)])%I as "#Hty".
    { iApply (guards_transitive with "Gh"). iApply (guards_transitive with "Gk").
      iApply llftl_intersect_incl_r. }
    iMod (cpd_rebody κ _ (array_ty n ty) (lty_pat lt) _ (ltype_obown true false false false lt' 0)
      with "LFT PROPH UNIQ Hκ H1 C") as (κp x₀p bπ) "(_ & #Mo & #Inclp & #Ok & Upd & Close)";
      [done|].
    iMod (lc_fupd_elim_later with "£ Upd") as "Upd".
    iMod (guarded_upd_run with "Hty H2 Upd") as "(H2 & #⧖' & %tπ0 & _ & N)"; [set_solver|].
    (* The contents with the outer tokens of their opened nodes, at [o = false]. *)
    rewrite utok_false. iCombine "N U" as "N". iEval (rewrite -ltype_obown_split) in "N".
    iMod (asslice_concats_bconv n ty Ks X X' (λ ys, P ys xl) R 0 E HKs HX HX'
        (λ ζm' ys q tπ d g tid l HPy, Hc xl HQ E ζm' ys q tπ d g tid l HE HPy) with "N") as "[%HR N]";
      [done|].
    (* The new contents, at the same byte tree, related to the new refinement. *)
    set bπ' := tπ0.
    iDestruct (ltype_obown_split with "N") as "[N U]".
    iAssert (⟨π, sem_pmeta (prfn_den (lty_rfn lt' x ζm q0) π) =
      sem_pmeta (prfn_den (lty_rfn lt x ζm q0) π)⟩)%I as "#Hsem".
    { iApply prfn_sem_den=> π. by rewrite Hden. }
    iDestruct (prfn_mobs_change with "Hsem Mo") as "#Mo'"; [done|].
    iMod (ltype_bown_obs_keep lt' UIn false with "Mo' N") as "(#Ob & %Hbd & N)";
      [done|by apply lty_uok_bok|apply lty_rok_rfn|].
    iMod ("Close" $! (lty_pat lt') (lty_rfn lt' x ζm q0) bπ' d g with "[%] [%] Hsem Ob [//] [] [N]")
      as "[C' H1]".
    { exact Hrsv. }
    { exact Hpm. }
    { iNext. rewrite /lt /lt' (lty_pat_plug (PAsSlice n ty Ks) X')
        (lty_pat_plug (PAsSlice n ty Ks) X).
      iApply (pat_ok_plug with "Ok"). by rewrite /pat_ok Hp. }
    { iNext. iApply (cpd_contents_eager with "LFT PROPH UNIQ [] ⧖' Ob N"); [done|left; exact Huok|].
      rewrite /lt /lt' (lty_pat_plug (PAsSlice n ty Ks) X') (lty_pat_plug (PAsSlice n ty Ks) X).
      iApply (pat_ok_plug with "Ok"). by rewrite /pat_ok Hp. }
    iMod (fupd_mask_mono with "(Back H1 H2)") as "G"; [done|].
    iModIntro. iSplit; [done|]. iFrame "G". iEval (rewrite ltype_own_cp_uniq_cpd // utok_false).
    iFrame "C' U". iPureIntro. by apply lty_feq_ufeq, (lty_uok_feq _ URoot).
  Qed.

  (** The same for a slice place of the same refinement. *)
  Lemma uniq_hole_conv_asslice {𝔄 ℭl} κ n `{!ArrayLen n} (ty: type 𝔄)
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (X X': lty (sliceₛ 𝔄))
      (Q: plist (~~) ℭl → Prop) (P: list (~~𝔄) → plist (~~) ℭl → Prop) (R: Prop) :
    pctx_concats Ks → lty_sshape X → lty_sshape X' →
    lty_fold X' = lty_fold X → pat_blk_lfts (lty_pat X') = [] →
    (∀ xl ys ζm q, Q xl → P ys xl → lty_rfn X' ys ζm q = lty_rfn X ys ζm q) →
    (∀ xl, Q xl → ∀ E ζm ys q tπ d g tid l, P ys xl →
      ltype_obown false false false false X 0 (lty_pat X) (lty_rfn X ys ζm q) tπ d g tid l ={E}=∗
      ⌜R⌝ ∗ ltype_obown false false false false X' 0 (lty_pat X') (lty_rfn X' ys ζm q) tπ d g tid l) →
    uniq_hole_conv κ (AsSliceLty n ty (pctx_plug Ks X)) (AsSliceLty n ty (pctx_plug Ks X'))
      Q (λ y xl, P (pctx_get Ks (array_to_list y)) xl) R.
  Proof.
    intros HKs HX HX' Hf Hp Hr Hc. apply uniq_hole_conv_asslice_rfn; [done..| |].
    2:{ intros xl HQ E ζm ys q tπ d g tid l _. by apply Hc. }
    intros xl y ζm q HQ HP. apply rfn_conv_eq.
    change (AsSliceLty n ty (pctx_plug Ks X')) with (pctx_plug (PAsSlice n ty Ks) X').
    change (AsSliceLty n ty (pctx_plug Ks X)) with (pctx_plug (PAsSlice n ty Ks) X).
    by rewrite !lty_rfn_plug (Hr xl _ _ _ HQ HP).
  Qed.

  (** As [uniq_hole_conv_slice_rfnmFI], for the slice place [AsSliceLty n ty Z] of an array: a
      precondition that sees the blocking map and the path, a new blocking map [F], new blocked
      lifetimes included in [κ]; the contents [Z] are converted in [Owned 0] mode at the path
      [fcode 0 ++ q] of the slice place, with the receipt of their depths. *)
  Lemma uniq_hole_conv_asslice_rfnmFI {𝔄 ℭl} κ n `{!ArrayLen n} (ty: type 𝔄)
      (Z Z': lty (sliceₛ 𝔄)) (F: ~~(arrayₛ n 𝔄) → lpath → blk_map → blk_map)
      (Q: plist (~~) ℭl → Prop) (P: ~~(arrayₛ n 𝔄) → blk_map → lpath → plist (~~) ℭl → Prop) (R: Prop) :
    lty_sshape Z → lty_sshape Z' → lty_fold Z' = lty_fold Z →
    (∀ xl y ζm q, Q xl → P y ζm q xl →
      rfn_conv (lty_rfn (AsSliceLty n ty Z) y ζm q) (lty_rfn (AsSliceLty n ty Z') y (F y q ζm) q)) →
    (∀ xl, Q xl → ∀ E ζm y q tπ d g tid l, P y ζm q xl → ⧖(S d `max` g) -∗
      ltype_obown false false false false Z 0 (lty_pat Z) (lty_rfn Z (array_to_list y) ζm (fcode 0 ++ q))
        tπ d g tid l ={E}=∗
      ⌜R⌝ ∗ ltype_obown false false false false Z' 0 (lty_pat Z')
        (lty_rfn Z' (array_to_list y) (F y q ζm) (fcode 0 ++ q)) tπ d g tid l) →
    uniq_hole_convmFI κ (AsSliceLty n ty Z) (AsSliceLty n ty Z') F Q P R.
  Proof.
    intros HZ HZ' Hf Hr Hc.
    set lt := AsSliceLty n ty Z. set lt' := AsSliceLty n ty Z'.
    iIntros (Huok xl x ζm q0 ξi d g tid l G E HQ HP ? HE Hvl) "#LFT #PROPH #UNIQ #Mx #Gk G £ H".
    destruct (Hr xl x ζm q0 HQ HP) as (Hpm & Hden & Hrsv & _).
    have ?: ↑NllftG ⊆ E. { trans lazyE; [apply lazyE_NllftG|done]. }
    have ?: ↑Nllft ∪ ↑prophN ⊆ E. { trans lazyE; [rewrite /lazyE; solve_ndisj|done]. }
    rewrite ltype_own_cp_uniq_cpd //. iDestruct "H" as "[[%Hfeq C] U]".
    iMod (fractional.frac_split_guard_in_half NllftG G G with "G []")
      as (γh) "[H1 [H2 [#Gh #Back]]]"; [done|iApply guards_refl|].
    iAssert (fractional.half γh &&{↑NllftG}&&> @[κ])%I as "#Hκ".
    { iApply (guards_transitive with "Gh"). iApply (guards_transitive with "Gk").
      iApply llftl_intersect_incl_l. }
    iAssert (fractional.half γh &&{↑NllftG}&&> @[ty_lft (array_ty n ty)])%I as "#Hty".
    { iApply (guards_transitive with "Gh"). iApply (guards_transitive with "Gk").
      iApply llftl_intersect_incl_r. }
    iMod (cpd_rebody κ _ (array_ty n ty) (lty_pat lt) _ (ltype_obown true false false false lt' 0)
      with "LFT PROPH UNIQ Hκ H1 C") as (κp x₀p bπ) "(_ & #Mo & #Inclp & #Ok & Upd & Close)";
      [done|].
    iMod (lc_fupd_elim_later with "£ Upd") as "Upd".
    iMod (guarded_upd_run with "Hty H2 Upd") as "(H2 & #⧖' & %tπ0 & _ & N)"; [set_solver|].
    (* The contents with the outer tokens of their opened nodes, at [o = false]. *)
    rewrite utok_false. iCombine "N U" as "N". iEval (rewrite -ltype_obown_split) in "N".
    iEval (rewrite /lt ltype_obown_asslice_sshape //) in "N". iDestruct "N" as "[N Pad]".
    iMod (Hc xl HQ E ζm x q0 tπ0 d g tid l HP with "⧖' N") as "[%HR N]".
    iCombine "N Pad" as "N". iEval (rewrite -(ltype_obown_asslice_sshape n ty Z') //) in "N".
    (* The new contents, at the same byte tree, related to the new refinement. *)
    iDestruct (ltype_obown_split with "N") as "[N U]".
    iAssert (⟨π, sem_pmeta (prfn_den (lty_rfn lt' x (F x q0 ζm) q0) π) =
      sem_pmeta (prfn_den (lty_rfn lt x ζm q0) π)⟩)%I as "#Hsem".
    { iApply prfn_sem_den=> π. by rewrite Hden. }
    iDestruct (prfn_mobs_change with "Hsem Mo") as "#Mo'"; [done|].
    iMod (ltype_bown_obs_keep lt' UIn false with "Mo' N") as "(#Ob & %Hbd & N)";
      [done|by apply lty_uok_bok|apply lty_rok_rfn|].
    iAssert (▷ pat_ok κp (lty_pat lt'))%I as "#Ok'".
    { iNext. rewrite /pat_ok. iApply big_sepL_intro. iIntros "!>" (i α Hi).
      iDestruct (big_sepL_lookup with "Mx") as "[%Hα|Hακ]"; [done| |].
      - by iApply (big_sepL_elem_of with "Ok").
      - by iApply (llftl_incl_trans with "Hακ Inclp"). }
    iMod ("Close" $! (lty_pat lt') (lty_rfn lt' x (F x q0 ζm) q0) tπ0 d g with "[%] [%] Hsem Ob [//] [] [N]")
      as "[C' H1]".
    { exact Hrsv. }
    { exact Hpm. }
    { iExact "Ok'". }
    { iNext. iApply (cpd_contents_eager with "LFT PROPH UNIQ Ok' ⧖' Ob N"); [done|left; exact Huok]. }
    iMod (fupd_mask_mono with "(Back H1 H2)") as "G"; [done|].
    iModIntro. iSplit; [done|]. iFrame "G". iEval (rewrite ltype_own_cp_uniq_cpd // utok_false).
    iFrame "C' U". iPureIntro. by apply lty_feq_ufeq, (lty_uok_feq _ URoot).
  Qed.

  (** ** A conversion at any hole below no shared reference

      The hole of [K] is changed for a place of the same value: in [Uniq κ] mode if it is the
      whole referent of a unique borrow ([pctx_uend K = Some κ], [uniq_hole_conv]), in [Owned]
      mode otherwise (through the accesses: the enclosing unique borrows fold the new place
      back for their lenders, [lty_uok]). *)
  Definition vhole_conv {𝔅 𝔄 ℭl} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅) (Q: plist (~~) ℭl → Prop)
      (P: ~~𝔅 → plist (~~) ℭl → Prop) (R: Prop) : Prop :=
    (∀ κ, pctx_uend K = Some κ → uniq_hole_conv κ lt lt' Q P R) ∧
    (pctx_uend K = None → lty_fatb lt = false ∧ lty_fatb lt' = false ∧ lty_vxeq lt lt' ∧
      ∀ xl, Q xl → ∀ bk E m ζm y q tπ d g tid l, P y xl →
      ltype_obownb bk false false false (pctx_hinv K false) lt m (lty_pat lt) (lty_rfn lt y ζm q) tπ d g tid l ={E}=∗
      ⌜R⌝ ∗ ltype_obownb bk false false false (pctx_hinv K false) lt' m (lty_pat lt') (lty_rfn lt' y ζm q) tπ d g tid l).

  (** As [vhole_conv], with a precondition [P] that also sees the blocking map and the path of
      the hole; in [Owned m] mode the conversion gets the receipt of the depths of the hole
      ([⧖((m + S d) `max` g)]), a mask containing [lazyE] and the valid range of the hole, and
      the exclusive bytes may change where no union above the hole sees them ([hole_xok]). *)
  Definition vhole_convm {𝔅 𝔄 ℭl} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅) (Q: plist (~~) ℭl → Prop)
      (P: ~~𝔅 → blk_map → lpath → plist (~~) ℭl → Prop) (R: Prop) : Prop :=
    (∀ κ, pctx_uend K = Some κ → uniq_hole_convm κ lt lt' Q P R) ∧
    (pctx_uend K = None → lty_fatb lt = false ∧ lty_fatb lt' = false ∧ hole_xok K lt lt' (λ y y', y' = y) ∧
      ∀ xl, Q xl → ∀ bk E m ζm y q tπ d g tid l, (pctx_vfat K → bk = []) → P y ζm q xl →
      lazyE ⊆ E → ptr_valid_range l (syn_vbsize y) →
      ⧖((m + S d) `max` g) -∗
      ltype_obownb bk false false false (pctx_hinv K false) lt m (lty_pat lt) (lty_rfn lt y ζm q) tπ d g tid l ={E}=∗
      ⌜R⌝ ∗ ltype_obownb bk false false false (pctx_hinv K false) lt' m (lty_pat lt') (lty_rfn lt' y ζm q) tπ d g tid l).

  (** The same with a new blocking map [F y q ζm] for the new place. *)
  Definition vhole_convmF {𝔅 𝔄 ℭl} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅) (F: ~~𝔅 → lpath → blk_map → blk_map)
      (Q: plist (~~) ℭl → Prop)
      (P: ~~𝔅 → blk_map → lpath → plist (~~) ℭl → Prop) (R: Prop) : Prop :=
    (∀ κ, pctx_uend K = Some κ → uniq_hole_convmF κ lt lt' F Q P R) ∧
    (pctx_uend K = None → lty_fatb lt = false ∧ lty_fatb lt' = false ∧
      hole_xokm K lt lt' (λ y ζm, F y (pctx_vpath K) ζm) ∧
      ∀ xl, Q xl → ∀ bk E m ζm y q tπ d g tid l, (pctx_vfat K → bk = []) → P y ζm q xl →
      lazyE ⊆ E → ptr_valid_range l (syn_vbsize y) →
      ⧖((m + S d) `max` g) -∗
      ltype_obownb bk false false false (pctx_hinv K false) lt m (lty_pat lt) (lty_rfn lt y ζm q) tπ d g tid l ={E}=∗
      ⌜R⌝ ∗ ltype_obownb bk false false false (pctx_hinv K false) lt' m (lty_pat lt') (lty_rfn lt' y (F y q ζm) q) tπ d g tid l).

  (** The same, where at the whole referent of a unique borrow at [κ] the new place may block
      new lifetimes included in [κ] ([uniq_hole_convmFI]). *)
  Definition vhole_convmFI {𝔅 𝔄 ℭl} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅) (F: ~~𝔅 → lpath → blk_map → blk_map)
      (Q: plist (~~) ℭl → Prop)
      (P: ~~𝔅 → blk_map → lpath → plist (~~) ℭl → Prop) (R: Prop) : Prop :=
    (∀ κ, pctx_uend K = Some κ → uniq_hole_convmFI κ lt lt' F Q P R) ∧
    (pctx_uend K = None → lty_fatb lt = false ∧ lty_fatb lt' = false ∧
      hole_xokm K lt lt' (λ y ζm, F y (pctx_vpath K) ζm) ∧
      ∀ xl, Q xl → ∀ bk E m ζm y q tπ d g tid l, (pctx_vfat K → bk = []) → P y ζm q xl →
      lazyE ⊆ E → ptr_valid_range l (syn_vbsize y) →
      ⧖((m + S d) `max` g) -∗
      ltype_obownb bk false false false (pctx_hinv K false) lt m (lty_pat lt) (lty_rfn lt y ζm q) tπ d g tid l ={E}=∗
      ⌜R⌝ ∗ ltype_obownb bk false false false (pctx_hinv K false) lt' m (lty_pat lt') (lty_rfn lt' y (F y q ζm) q) tπ d g tid l).

  Lemma vhole_conv_m {𝔅 𝔄 ℭl} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅) (Q: plist (~~) ℭl → Prop)
      (P: ~~𝔅 → plist (~~) ℭl → Prop) (R: Prop) :
    vhole_conv K lt lt' Q P R → vhole_convm K lt lt' Q (λ y _ _ xl, P y xl) R.
  Proof.
    intros [Hu Ho]. split; [done|]. intros Hn. destruct (Ho Hn) as (? & ? & Hx & Hc).
    split_and!; [done|done|by apply hole_xok_of_vxeq|]. iIntros (xl HQ bk E m ζm y q tπ d g tid l _ HP _ _) "_ H".
    by iApply (Hc with "H").
  Qed.

  Lemma vplace_conv_gen_hole_rfnmF {𝔅 𝔄 ℭl} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅)
      (F: ~~𝔅 → lpath → blk_map → blk_map)
      (Q: plist (~~) ℭl → Prop) (P: ~~𝔅 → blk_map → lpath → plist (~~) ℭl → Prop) (R: Prop) :
    (∀ xl y ζm q, Q xl → P y ζm q xl → rfn_conv (lty_rfn lt y ζm q) (lty_rfn lt' y (F y q ζm) q)) →
    vhole_convmF K lt lt' F Q P R →
    vplace_conv_genmF K lt lt' (λ y ζm, F y (pctx_vpath K) ζm) Q (λ y ζm xl, P y ζm (pctx_vpath K) xl) R.
  Proof.
    intros Hr [Hcu Hco]. destruct (pctx_uend K) as [κ|] eqn:Hu.
    { by apply (vplace_conv_gen_uniq_hole_rfnmF K κ), Hcu. }
    destruct (Hco eq_refl) as (Hn & Hn' & Hx & Hc). split; [done|].
    iIntros (_ xl x ζm dh gh D tid lh tπh bkh G E HQ HP ? HE Hdl [Hdh Hgh] Hvf Hvl)
      "_ _ _ #TIME _ _ G #⧖ _ ⧗ H".
    have HE' : lazyE ⊆ E by set_solver.
    destruct (Hr xl _ ζm (pctx_vpath K) HQ HP) as (_ & Hden & Hrsv & Hmk).
    iMod (cumulative_persistent_time_receipt with "TIME ⧗ ⧖") as "#⧖'"; [set_solver|].
    have Hm := pctx_hmode_le K 0.
    iAssert (⧖((pctx_hmode K 0 + S dh) `max` gh))%I as "#⧖h".
    { iApply (persistent_time_receipt_mono with "⧖'"). lia. }
    have Hk : hole_keep (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K))
      (lty_rfn lt' (pctx_get K x) (F (pctx_get K x) (pctx_vpath K) ζm) (pctx_vpath K)) tπh tπh.
    { apply hole_keep_bytes; [done| |apply hole_rpin_same]. intros n π. apply Hmk. }
    rewrite (pctx_kind_owned K) //. cbn [hole_bown hole_ok].
    destruct (pctx_vfat K); rewrite ?(ltype_bown_nonleaf false lt Hn) ?(ltype_bown_nonleaf false lt' Hn');
    (iMod (Hc xl HQ bkh E _ ζm (pctx_get K x) (pctx_vpath K) tπh dh gh tid lh Hvf HP HE' Hvl with "⧖h H") as "[$ H]";
     iModIntro; iExists [], 1%Qp, tπh;
     iSplitR; [iApply prfn_sem_den; intros π; by rewrite Hden|];
     iSplit; [iPureIntro; intros ζl; rewrite app_nil_r; apply Hrsv|];
     iSplit; [iPureIntro; split; [by apply hole_keep_cond|by apply hole_keep_ucond]|];
     iSplitR; [done|]; iIntros "_ !>"; by iFrame).
  Qed.

  Lemma vplace_conv_gen_hole_rfnmFI {𝔅 𝔄 ℭl} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅)
      (F: ~~𝔅 → lpath → blk_map → blk_map)
      (Q: plist (~~) ℭl → Prop) (P: ~~𝔅 → blk_map → lpath → plist (~~) ℭl → Prop) (R: Prop) :
    (∀ xl y ζm q, Q xl → P y ζm q xl → rfn_conv (lty_rfn lt y ζm q) (lty_rfn lt' y (F y q ζm) q)) →
    vhole_convmFI K lt lt' F Q P R →
    vplace_conv_genmFI K lt lt' (λ y ζm, F y (pctx_vpath K) ζm) Q (λ y ζm xl, P y ζm (pctx_vpath K) xl) R.
  Proof.
    intros Hr [Hcu Hco]. destruct (pctx_uend K) as [κ|] eqn:Hu.
    { by apply (vplace_conv_gen_uniq_hole_rfnmFI K κ), Hcu. }
    apply vplace_conv_genmF_FI, (vplace_conv_gen_hole_rfnmF K lt lt' F Q P R Hr).
    split; [|intros _; by apply Hco].
    intros κ Hκ. congruence.
  Qed.

  Lemma vplace_conv_gen_hole_rfnm {𝔅 𝔄 ℭl} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅)
      (Q: plist (~~) ℭl → Prop) (P: ~~𝔅 → blk_map → lpath → plist (~~) ℭl → Prop) (R: Prop) :
    (∀ xl y ζm q, Q xl → P y ζm q xl → rfn_conv (lty_rfn lt y ζm q) (lty_rfn lt' y ζm q)) →
    vhole_convm K lt lt' Q P R → vplace_conv_genm K lt lt' Q (λ y ζm xl, P y ζm (pctx_vpath K) xl) R.
  Proof.
    intros Hr Hc.
    exact (vplace_conv_gen_hole_rfnmF K lt lt' (λ _ _ ζm, ζm) Q P R Hr Hc).
  Qed.

  Lemma vplace_conv_gen_hole_rfn {𝔅 𝔄 ℭl} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅)
      (Q: plist (~~) ℭl → Prop) (P: ~~𝔅 → plist (~~) ℭl → Prop) (R: Prop) :
    (∀ xl y ζm q, Q xl → P y xl → rfn_conv (lty_rfn lt y ζm q) (lty_rfn lt' y ζm q)) →
    vhole_conv K lt lt' Q P R → vplace_conv_gen K lt lt' Q P R.
  Proof.
    intros Hr Hc. exact (vplace_conv_gen_hole_rfnm K lt lt' Q (λ y _ _ xl, P y xl) R Hr (vhole_conv_m K lt lt' Q P R Hc)).
  Qed.

  Lemma vplace_conv_gen_hole {𝔅 𝔄 ℭl} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅)
      (Q: plist (~~) ℭl → Prop) (P: ~~𝔅 → plist (~~) ℭl → Prop) (R: Prop) :
    (∀ xl y ζm q, Q xl → P y xl → lty_rfn lt' y ζm q = lty_rfn lt y ζm q) →
    vhole_conv K lt lt' Q P R → vplace_conv_gen K lt lt' Q P R.
  Proof. intros Hr. apply vplace_conv_gen_hole_rfn. intros. apply rfn_conv_eq. eauto. Qed.

  (** The rule: a change of the place at the hole of [K], whose refinement can replace the old
      one ([rfn_conv]), with a precondition that also sees the blocking map; the new place may
      have [c] more receipts, minted from [c] more packages. *)
  Lemma vplace_ghost_change_hole_rfnmF {𝔅 𝔄 ℭl ℭl'} E L p (K: pctx 𝔅 𝔄) `{!PctxNoShr K}
      `{!PctxVRoot K} (lt lt': lty 𝔅) (T: tctx ℭl) (T': tctx ℭl') (f: plist (~~) ℭl')
      (F: ~~𝔅 → lpath → blk_map → blk_map)
      (Q: plist (~~) ℭl → Prop) (P: ~~𝔅 → blk_map → lpath → plist (~~) ℭl → Prop) (R: Prop) (c: nat) :
    lctx_lft_alive E L (pctx_lft K) →
    lty_fold lt' = lty_fold lt →
    lty_num_receipts lt' (pctx_vne K) (pctx_vnmm K) ≤ lty_num_receipts lt (pctx_vne K) (pctx_vnmm K) + c →
    lty_blk_ok E L K lt lt' → pctx_hnsl K → (∀ xl, Q xl → lty_wf_to (pctx_pos K) lt lt') →
    (∀ xl y ζm q, Q xl → P y ζm q xl → rfn_conv (lty_rfn lt y ζm q) (lty_rfn lt' y (F y q ζm) q)) →
    (∀ y ζm t, (∀ s, t ≠ s ++ pctx_vpath K) → blk_lookup_opt (F y (pctx_vpath K) ζm) t = blk_lookup_opt ζm t) →
    (∀ tid xl, tctx_interp tid T xl -∗ ⌜Q xl⌝) →
    vhole_convmF K lt lt' F Q P R →
    (R → ∀ tid D, ⧖D -∗ tctx_interp tid T' f) →
    vplace_ghost E L p (pctx_plug K lt) T (pctx_plug K lt') T' (c + 2)
      (λ post '(x -:: xl), λ mask π,
        P (pctx_get K x.1) x.2 (pctx_vpath K) xl ∧
        (Q xl → post ((x.1, F (pctx_get K x.1) (pctx_vpath K) x.2) -:: f) mask π)).
  Proof.
    intros Alv Hf Hnrc Hp Hh Hto Hr HF HQ Hc HT'.
    apply (vplace_ghost_change_genmF E L p K lt lt' T T' f (λ y ζm, F y (pctx_vpath K) ζm) Q
      (λ y ζm xl, P y ζm (pctx_vpath K) xl) R c Alv Hf eq_refl Hnrc Hp Hh Hto HF HQ
      (vplace_conv_gen_hole_rfnmF K lt lt' F Q P R Hr Hc) HT').
  Qed.

  (** The same, where the new place may block new lifetimes included in those of the enclosing
      borrows ([lty_blk_ok], [vhole_convmFI]). *)
  Lemma vplace_ghost_change_hole_rfnmFI {𝔅 𝔄 ℭl ℭl'} E L p (K: pctx 𝔅 𝔄) `{!PctxNoShr K}
      `{!PctxVRoot K} (lt lt': lty 𝔅) (T: tctx ℭl) (T': tctx ℭl') (f: plist (~~) ℭl')
      (F: ~~𝔅 → lpath → blk_map → blk_map)
      (Q: plist (~~) ℭl → Prop) (P: ~~𝔅 → blk_map → lpath → plist (~~) ℭl → Prop) (R: Prop) (c: nat) :
    lctx_lft_alive E L (pctx_lft K) →
    lty_fold lt' = lty_fold lt →
    lty_num_receipts lt' (pctx_vne K) (pctx_vnmm K) ≤ lty_num_receipts lt (pctx_vne K) (pctx_vnmm K) + c →
    lty_blk_ok E L K lt lt' → pctx_hnsl K → (∀ xl, Q xl → lty_wf_to (pctx_pos K) lt lt') →
    (∀ xl y ζm q, Q xl → P y ζm q xl → rfn_conv (lty_rfn lt y ζm q) (lty_rfn lt' y (F y q ζm) q)) →
    (∀ y ζm t, (∀ s, t ≠ s ++ pctx_vpath K) → blk_lookup_opt (F y (pctx_vpath K) ζm) t = blk_lookup_opt ζm t) →
    (∀ tid xl, tctx_interp tid T xl -∗ ⌜Q xl⌝) →
    vhole_convmFI K lt lt' F Q P R →
    (R → ∀ tid D, ⧖D -∗ tctx_interp tid T' f) →
    vplace_ghost E L p (pctx_plug K lt) T (pctx_plug K lt') T' (c + 2)
      (λ post '(x -:: xl), λ mask π,
        P (pctx_get K x.1) x.2 (pctx_vpath K) xl ∧
        (Q xl → post ((x.1, F (pctx_get K x.1) (pctx_vpath K) x.2) -:: f) mask π)).
  Proof.
    intros Alv Hf Hnrc Hp Hh Hto Hr HF HQ Hc HT'.
    apply (vplace_ghost_change_genmFI E L p K lt lt' T T' f (λ y ζm, F y (pctx_vpath K) ζm) Q
      (λ y ζm xl, P y ζm (pctx_vpath K) xl) R c Alv Hf eq_refl Hnrc Hp Hh Hto HF HQ
      (vplace_conv_gen_hole_rfnmFI K lt lt' F Q P R Hr Hc) HT').
  Qed.

  Lemma vplace_ghost_change_hole_rfnmI {𝔅 𝔄 ℭl ℭl'} E L p (K: pctx 𝔅 𝔄) `{!PctxNoShr K}
      `{!PctxVRoot K} (lt lt': lty 𝔅) (T: tctx ℭl) (T': tctx ℭl') (f: plist (~~) ℭl')
      (Q: plist (~~) ℭl → Prop) (P: ~~𝔅 → blk_map → lpath → plist (~~) ℭl → Prop) (R: Prop) (c: nat) :
    lctx_lft_alive E L (pctx_lft K) →
    lty_fold lt' = lty_fold lt →
    lty_num_receipts lt' (pctx_vne K) (pctx_vnmm K) ≤ lty_num_receipts lt (pctx_vne K) (pctx_vnmm K) + c →
    lty_blk_ok E L K lt lt' → pctx_hnsl K → (∀ xl, Q xl → lty_wf_to (pctx_pos K) lt lt') →
    (∀ xl y ζm q, Q xl → P y ζm q xl → rfn_conv (lty_rfn lt y ζm q) (lty_rfn lt' y ζm q)) →
    (∀ tid xl, tctx_interp tid T xl -∗ ⌜Q xl⌝) →
    vhole_convmFI K lt lt' (λ _ _ ζm, ζm) Q P R →
    (R → ∀ tid D, ⧖D -∗ tctx_interp tid T' f) →
    vplace_ghost E L p (pctx_plug K lt) T (pctx_plug K lt') T' (c + 2)
      (λ post '(x -:: xl), λ mask π,
        P (pctx_get K x.1) x.2 (pctx_vpath K) xl ∧ (Q xl → post (x -:: f) mask π)).
  Proof.
    intros Alv Hf Hnrc Hp Hh Hto Hr HQ Hc HT'.
    eapply vplace_ghost_tr; [|exact (vplace_ghost_change_hole_rfnmFI E L p K lt lt' T T' f (λ _ _ ζm, ζm) Q P R c
      Alv Hf Hnrc Hp Hh Hto Hr (λ _ _ _ _, eq_refl) HQ Hc HT')].
    intros post [[x₀ ζm] xl] mask π [HP Hpost]. split; [done|]. intros Hq. by apply Hpost.
  Qed.

  Lemma vplace_ghost_change_hole_rfnm {𝔅 𝔄 ℭl ℭl'} E L p (K: pctx 𝔅 𝔄) `{!PctxNoShr K}
      `{!PctxVRoot K} (lt lt': lty 𝔅) (T: tctx ℭl) (T': tctx ℭl') (f: plist (~~) ℭl')
      (Q: plist (~~) ℭl → Prop) (P: ~~𝔅 → blk_map → lpath → plist (~~) ℭl → Prop) (R: Prop) (c: nat) :
    lctx_lft_alive E L (pctx_lft K) →
    lty_fold lt' = lty_fold lt →
    lty_num_receipts lt' (pctx_vne K) (pctx_vnmm K) ≤ lty_num_receipts lt (pctx_vne K) (pctx_vnmm K) + c →
    lty_blk_ok E L K lt lt' → pctx_hnsl K → (∀ xl, Q xl → lty_wf_to (pctx_pos K) lt lt') →
    (∀ xl y ζm q, Q xl → P y ζm q xl → rfn_conv (lty_rfn lt y ζm q) (lty_rfn lt' y ζm q)) →
    (∀ tid xl, tctx_interp tid T xl -∗ ⌜Q xl⌝) →
    vhole_convm K lt lt' Q P R →
    (R → ∀ tid D, ⧖D -∗ tctx_interp tid T' f) →
    vplace_ghost E L p (pctx_plug K lt) T (pctx_plug K lt') T' (c + 2)
      (λ post '(x -:: xl), λ mask π,
        P (pctx_get K x.1) x.2 (pctx_vpath K) xl ∧ (Q xl → post (x -:: f) mask π)).
  Proof.
    intros Alv Hf Hnrc Hp Hh Hto Hr HQ Hc HT'.
    eapply vplace_ghost_tr; [|exact (vplace_ghost_change_hole_rfnmF E L p K lt lt' T T' f (λ _ _ ζm, ζm) Q P R c
      Alv Hf Hnrc Hp Hh Hto Hr (λ _ _ _ _, eq_refl) HQ Hc HT')].
    intros post [[x₀ ζm] xl] mask π [HP Hpost]. split; [done|]. intros Hq. by apply Hpost.
  Qed.

  (** The rule: a change of the place at the hole of [K], whose refinement can replace the old
      one ([rfn_conv]). *)
  Lemma vplace_ghost_change_hole_rfn {𝔅 𝔄 ℭl ℭl'} E L p (K: pctx 𝔅 𝔄) `{!PctxNoShr K}
      `{!PctxVRoot K} (lt lt': lty 𝔅) (T: tctx ℭl) (T': tctx ℭl') (f: plist (~~) ℭl')
      (Q: plist (~~) ℭl → Prop) (P: ~~𝔅 → plist (~~) ℭl → Prop) (R: Prop) :
    lctx_lft_alive E L (pctx_lft K) →
    lty_fold lt' = lty_fold lt → (∀ e mm, lty_num_receipts lt' e mm ≤ lty_num_receipts lt e mm) →
    lty_blk_ok E L K lt lt' → pctx_hnsl K → (∀ xl, Q xl → lty_wf_to (pctx_pos K) lt lt') →
    (∀ xl y ζm q, Q xl → P y xl → rfn_conv (lty_rfn lt y ζm q) (lty_rfn lt' y ζm q)) →
    (∀ tid xl, tctx_interp tid T xl -∗ ⌜Q xl⌝) →
    vhole_conv K lt lt' Q P R →
    (R → ∀ tid D, ⧖D -∗ tctx_interp tid T' f) →
    vplace_ghost E L p (pctx_plug K lt) T (pctx_plug K lt') T' 2
      (λ post '(x -:: xl), λ mask π, P (pctx_get K x.1) xl ∧ (Q xl → post (x -:: f) mask π)).
  Proof.
    intros Alv Hf Hnrc Hp Hh Hto Hr HQ Hc HT'.
    apply (vplace_ghost_change_gen E L p K lt lt' T T' f Q P R Alv Hf eq_refl Hnrc Hp
      Hh Hto HQ (vplace_conv_gen_hole_rfn K lt lt' Q P R Hr Hc) HT').
  Qed.

  Lemma vplace_ghost_change_hole {𝔅 𝔄 ℭl ℭl'} E L p (K: pctx 𝔅 𝔄) `{!PctxNoShr K}
      `{!PctxVRoot K} (lt lt': lty 𝔅) (T: tctx ℭl) (T': tctx ℭl') (f: plist (~~) ℭl')
      (Q: plist (~~) ℭl → Prop) (P: ~~𝔅 → plist (~~) ℭl → Prop) (R: Prop) :
    lctx_lft_alive E L (pctx_lft K) →
    lty_fold lt' = lty_fold lt → (∀ e mm, lty_num_receipts lt' e mm ≤ lty_num_receipts lt e mm) →
    lty_blk_ok E L K lt lt' → pctx_hnsl K → (∀ xl, Q xl → lty_wf_to (pctx_pos K) lt lt') →
    (∀ xl y ζm q, Q xl → P y xl → lty_rfn lt' y ζm q = lty_rfn lt y ζm q) →
    (∀ tid xl, tctx_interp tid T xl -∗ ⌜Q xl⌝) →
    vhole_conv K lt lt' Q P R →
    (R → ∀ tid D, ⧖D -∗ tctx_interp tid T' f) →
    vplace_ghost E L p (pctx_plug K lt) T (pctx_plug K lt') T' 2
      (λ post '(x -:: xl), λ mask π, P (pctx_get K x.1) xl ∧ (Q xl → post (x -:: f) mask π)).
  Proof.
    intros Alv Hf Hnrc Hp Hh Hto Hr. apply vplace_ghost_change_hole_rfn; [done..|].
    intros. apply rfn_conv_eq. eauto.
  Qed.

  (** The exclusive bytes of a part of a split slice are those of its hole. *)
  Lemma lty_vxeq_plug_concats {𝔄 𝔅} (Ks: pctx (sliceₛ 𝔄) 𝔅) (X X': lty (sliceₛ 𝔄)) :
    pctx_concats Ks → lty_sshape X → lty_sshape X' → lty_vxeq X X' → lty_vxeq (pctx_plug Ks X) (pctx_plug Ks X').
  Proof.
    intros HKs HX HX' [Hx Hv]. split; [by rewrite !lty_xexcl_plug Hx|].
    induction Ks; cbn [pctx_concats] in HKs; try done; destruct HKs as [Hr HKs]; intros m y ζm q;
      cbn [pctx_plug].
    - rewrite !slty_vexcl_concat_rfn;
        [|first [by apply lty_sshape_rpshape|by apply lty_sshape_rpshape, lty_sshape_concats]..].
      destruct m; by rewrite IHKs.
    - rewrite !slty_vexcl_concat_rfn;
        [|first [by apply lty_sshape_rpshape|by apply lty_sshape_rpshape, lty_sshape_concats]..].
      destruct m; by rewrite IHKs.
  Qed.

  Lemma lty_vxeq_asslice {𝔄} n `{!ArrayLen n} (ty: type 𝔄) (lt lt': lty (sliceₛ 𝔄)) :
    lty_rpshape lt → lty_rpshape lt' → lty_vxeq lt lt' → lty_vxeq (AsSliceLty n ty lt) (AsSliceLty n ty lt').
  Proof.
    intros Hs Hs' [Hx Hv]. split; [by apply lty_xexcl_asslice_eq|]. intros m y ζm q.
    cbn [slty_vexcl lty_rfn].
    rewrite !parray_to_list_set; [|by rewrite length_lty_rfn_rpshape // length_array_to_list..].
    by rewrite !slty_vexcl_prfn_list Hv.
  Qed.

  Lemma lty_vxeq_sym {𝔅} (lt lt': lty 𝔅) : lty_vxeq lt lt' → lty_vxeq lt' lt.
  Proof. intros [Hx Hv]. split; [done|]. intros. by rewrite Hv. Qed.

  (** A split of a uniform slice place at a length that does not depend on the length of the
      slice has the exclusive bytes of the whole at every element list. *)
  Lemma slty_vexcl_concat_slice_inr {𝔄} (lte: lty 𝔄) px m (es: list (prfn 𝔄)) :
    (∀ a b, px_len px a = px_len px b) →
    slty_vexcl m (ConcatLty (SliceLty lte) (SliceLty lte) px) (inr es) = slty_vexcl m (SliceLty lte) (inr es).
  Proof.
    intros Hpx. destruct m as [n|]; cbn [slty_vexcl prfn_list slice_join lty_rshape]; [|done].
    rewrite (Hpx (length es) n). set k := px_len px n.
    set F := λ j, (λ x, j * syn_bsize 𝔄 + x)%nat <$>
      match es !! j with Some e => slty_vexcl None lte e | None => lty_excl lte end.
    have Hl : (λ j, (λ x, j * syn_bsize 𝔄 + x)%nat <$> match take k es !! j with
        Some e => slty_vexcl None lte e | None => lty_excl lte end) <$> seq 0 (k `min` n) =
        F <$> seq 0 (k `min` n).
    { apply list_fmap_ext=> i j /lookup_seq [-> Hi]. rewrite /F lookup_take //. lia. }
    have Hr : ∀ b c, (λ x, k * syn_bsize 𝔄 + x)%nat <$> concat ((λ j, (λ x, j * syn_bsize 𝔄 + x)%nat <$>
        match drop k es !! j with Some e => slty_vexcl None lte e | None => lty_excl lte end) <$> seq b c) =
        concat (F <$> seq (k + b) c).
    { intros b c. induction c as [|c IH] in b |- *; [done|].
      rewrite /= fmap_app IH -Nat.add_succ_r. f_equal.
      rewrite /F lookup_drop -list_fmap_compose. apply list_fmap_ext=> ???. simpl. lia. }
    rewrite Hl (Hr 0 (n - k)) Nat.add_0_r -concat_app -fmap_app. f_equal. f_equal.
    destruct (decide (k ≤ n)) as [Hk|Hk].
    - rewrite Nat.min_l // (_: seq 0 n = seq 0 (k + (n - k))); [by rewrite seq_app|f_equal; lia].
    - rewrite Nat.min_r; [|lia]. rewrite (_: n - k = 0); [|lia]. by rewrite /= app_nil_r.
  Qed.

  Lemma lty_vxeq_concat_slice {𝔄} (lte: lty 𝔄) px :
    pat_blk_lfts (lty_pat lte) = [] → (∀ a b, px_len px a = px_len px b) →
    lty_vxeq (SliceLty lte) (ConcatLty (SliceLty lte) (SliceLty lte) px).
  Proof.
    intros Hb Hpx. split; [apply lty_xexcl_concat_slice|]. intros m y ζm q.
    rewrite lty_rfn_concat_slice_elem // lty_rfn_slice_irrel //. by apply slty_vexcl_concat_slice_inr.
  Qed.

  Lemma lty_excl_array_ofty {𝔄} k (ty: type 𝔄) : lty_excl (ArrayLty k (OfTy ty)) = [].
  Proof. cbn. by induction (seq 0 k). Qed.

  Lemma lty_xexcl_array_ofty {𝔄} k (ty: type 𝔄) : lty_xexcl (ArrayLty k (OfTy ty)) = λ _, [].
  Proof. apply functional_extensionality=> m. exact (lty_excl_array_ofty k ty). Qed.

  (** The slice place of an array: as [uniq_hole_conv_asslice] in [Uniq] mode, as
      [asslice_concats_bconv] in [Owned] mode. *)
  Lemma vhole_conv_asslice_rfn {𝔅 𝔄 ℭl} n `{!ArrayLen n} (K: pctx (arrayₛ n 𝔄) 𝔅) (ty: type 𝔄)
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (X X': lty (sliceₛ 𝔄))
      (Q: plist (~~) ℭl → Prop) (P: list (~~𝔄) → plist (~~) ℭl → Prop) (R: Prop) :
    pctx_concats Ks → lty_sshape X → lty_sshape X' →
    lty_fold X' = lty_fold X → pat_blk_lfts (lty_pat X') = [] → lty_vxeq X X' →
    (∀ xl y ζm q, Q xl → P (pctx_get Ks (array_to_list y)) xl →
      rfn_conv (lty_rfn (AsSliceLty n ty (pctx_plug Ks X)) y ζm q)
        (lty_rfn (AsSliceLty n ty (pctx_plug Ks X')) y ζm q)) →
    (∀ xl, Q xl → ∀ bk iv E m ζm ys q tπ d g tid l, P ys xl →
      ltype_obownb bk false false false iv X m (lty_pat X) (lty_rfn X ys ζm q) tπ d g tid l ={E}=∗
      ⌜R⌝ ∗ ltype_obownb bk false false false iv X' m (lty_pat X') (lty_rfn X' ys ζm q) tπ d g tid l) →
    vhole_conv K (AsSliceLty n ty (pctx_plug Ks X)) (AsSliceLty n ty (pctx_plug Ks X'))
      Q (λ y xl, P (pctx_get Ks (array_to_list y)) xl) R.
  Proof.
    intros HKs HX HX' Hf Hp Hx Hr Hc. split.
    - intros κ _. apply (uniq_hole_conv_asslice_rfn κ n ty Ks X X'); [done..|].
      intros xl Hq E ζm ys q tπ d g tid l _ Hy. by apply (Hc xl Hq [] false E 0).
    - intros _. split_and!; [done|done|apply lty_vxeq_asslice; [by apply lty_sshape_rpshape, lty_sshape_concats..|
      by apply (lty_vxeq_plug_concats Ks X X')]|]. intros xl Hq bk E m ζm y q tπ d g tid l Hy.
      exact (asslice_concats_bconv n ty Ks X X' (λ ys, P ys xl) R m E HKs HX HX'
        (λ ζm' ys q tπ d g tid l HPy, Hc xl Hq bk _ E m ζm' ys q tπ d g tid l HPy) y ζm q tπ d g tid l Hy).
  Qed.

  Lemma vhole_conv_asslice {𝔅 𝔄 ℭl} n `{!ArrayLen n} (K: pctx (arrayₛ n 𝔄) 𝔅) (ty: type 𝔄)
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (X X': lty (sliceₛ 𝔄))
      (Q: plist (~~) ℭl → Prop) (P: list (~~𝔄) → plist (~~) ℭl → Prop) (R: Prop) :
    pctx_concats Ks → lty_sshape X → lty_sshape X' →
    lty_fold X' = lty_fold X → pat_blk_lfts (lty_pat X') = [] → lty_vxeq X X' →
    (∀ xl ys ζm q, Q xl → P ys xl → lty_rfn X' ys ζm q = lty_rfn X ys ζm q) →
    (∀ xl, Q xl → ∀ bk iv E m ζm ys q tπ d g tid l, P ys xl →
      ltype_obownb bk false false false iv X m (lty_pat X) (lty_rfn X ys ζm q) tπ d g tid l ={E}=∗
      ⌜R⌝ ∗ ltype_obownb bk false false false iv X' m (lty_pat X') (lty_rfn X' ys ζm q) tπ d g tid l) →
    vhole_conv K (AsSliceLty n ty (pctx_plug Ks X)) (AsSliceLty n ty (pctx_plug Ks X'))
      Q (λ y xl, P (pctx_get Ks (array_to_list y)) xl) R.
  Proof.
    intros HKs HX HX' Hf Hp Hx Hr. apply vhole_conv_asslice_rfn; [done..|].
    intros xl y ζm q HQ HP. apply rfn_conv_eq.
    change (AsSliceLty n ty (pctx_plug Ks X')) with (pctx_plug (PAsSlice n ty Ks) X').
    change (AsSliceLty n ty (pctx_plug Ks X)) with (pctx_plug (PAsSlice n ty Ks) X).
    by rewrite !lty_rfn_plug (Hr xl _ _ _ HQ HP).
  Qed.

  Lemma pctx_concats_noshr {𝔅 𝔄} (Ks: pctx 𝔅 𝔄) : pctx_concats Ks → pctx_no_shr Ks.
  Proof. induction Ks; simpl; naive_solver. Qed.

  (** Rules 2–5 at the hole of any context [K] below no shared reference, at the slice place
      of an array, of any element place type [lte] without blocked leaves (and, for the
      splits, without receipts), as for the rules at a slice-typed hole below. *)
  Lemma ghost_vplace_asslice_split_path_elem {𝔄 𝔅} E L p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) (lte: lty 𝔄) pi :
    let lt := AsSliceLty n ty (pctx_plug Ks (SliceLty lte)) in
    let lt' := AsSliceLty n ty (pctx_plug Ks (ConcatLty (SliceLty lte) (SliceLty lte) (VariableLength pi))) in
    pat_blk_lfts (lty_pat lte) = [] → (∀ e mm, lty_ncol lte e mm = 0) →
    pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[pi ◁ᵥ int_ty usize] (pctx_plug K lt') +[] 2
      (λ post '-[a; i], λ mask π,
        Z.to_nat i ≤ length (pctx_get Ks (array_to_list (pctx_get K a.1))) ∧
        (px_len (VariableLength pi) 0 = Z.to_nat i → post -[a] mask π)).
  Proof.
    intros lt lt' Hb Hn HKs Alv. eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole E L p K lt lt' +[pi ◁ᵥ int_ty usize] +[] -[]
      (λ xl, px_ok (VariableLength pi) ∧ px_len (VariableLength pi) 0 = Z.to_nat (phd xl))
      (λ y xl, Z.to_nat (phd xl) ≤ length (pctx_get Ks (array_to_list y))) True)].
    - intros post [a [i []]] mask π [Hi Hpost]. split; [done|]. intros [_ Hl]. by apply Hpost.
    - done.
    - done.
    - apply lty_num_receipts_le_of_eq, lty_num_receipts_asslice_concats. intros e mm. by rewrite /= Hn.
    - apply (lty_blk_ok_plug_nil _ _ _ (PAsSlice n ty Ks)); [by apply (pctx_concats_noshr Ks)|by apply pat_blk_concat_slice_elem].
    - by apply pctx_hnsl_nslice.
    - intros xl [Hok _]. apply lty_wf_to_all=> s. apply (lty_wfg_concats_conv (PAsSlice n ty Ks)); [done|]. intros s'. apply lty_wfg_slice_split_elem; [done|exact (px_ok_closed _ Hok)].
    - intros. by rewrite /lt /lt' !(lty_rfn_plug (PAsSlice n ty Ks)) lty_rfn_concat_slice_elem.
    - iIntros (tid [i []]) "[Ti _]". iDestruct (tctx_val_elim with "Ti") as (v Hpv w d [-> Hw]) "_".
      apply int_ty_val_inv in Hw as [-> Hr]. iPureIntro. split; [by exists i|].
      by rewrite /px_len Hpv.
    - apply (vhole_conv_asslice n K ty Ks _ _ _
        (λ ys (xl: plist (~~) [intₛ usize]), Z.to_nat (phd xl) ≤ length ys));
        [done|done|done|done|by apply pat_blk_concat_slice_elem|first [vxeq_solve | (apply lty_vxeq_concat_slice; [done|by intros]) | (apply lty_vxeq_sym, lty_vxeq_concat_slice; [done|by intros])]| |].
      + intros. by apply lty_rfn_concat_slice_elem.
      + intros xl [Hok Hl] ? ? E' ? ζm ys q tπ d g tid l Hy. apply slice_split_elem_bconv; [done|]. split; [done|].
        by rewrite (px_len_var _ _ 0) Hl.
    - by iIntros.
  Qed.

  Lemma type_vplace_asslice_split_path_elem_instr {𝔄 𝔅} E L I p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoRes K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) (lte: lty 𝔄) pi :
    let lt := AsSliceLty n ty (pctx_plug Ks (SliceLty lte)) in
    let lt' := AsSliceLty n ty (pctx_plug Ks (ConcatLty (SliceLty lte) (SliceLty lte) (VariableLength pi))) in
    pat_blk_lfts (lty_pat lte) = [] → (∀ e mm, lty_ncol lte e mm = 0) →
    pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt; pi ◁ᵥ int_ty usize] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[a; i], λ mask π,
        Z.to_nat i ≤ length (pctx_get Ks (array_to_list (pctx_get K a.1))) ∧
        (px_len (VariableLength pi) 0 = Z.to_nat i → post -[a] mask π)).
  Proof.
    intros lt lt' Hb Hn HKs Alv. apply (type_change_vplace_view_ctx _ _ _ _ K lt lt' +[pi ◁ᵥ int_ty usize] +[] -[] (λ xl, px_ok (VariableLength pi) ∧ px_len (VariableLength pi) 0 = Z.to_nat (phd xl)) (λ y xl, Z.to_nat (phd xl) ≤ length (pctx_get Ks (array_to_list y))) True).
    - intros ?. apply typed_instr_of_ghost2. by eapply ghost_vplace_asslice_split_path_elem.
    - intros _. split_and!.
      + exact Alv.
      + { done. }
      + { apply lty_num_receipts_le_of_eq, lty_num_receipts_asslice_concats. intros e mm. by rewrite /= Hn. }
      + { intros xl [Hok _]. apply lty_wf_to_all=> s. apply (lty_wfg_concats_conv (PAsSlice n ty Ks)); [done|]. intros s'. apply lty_wfg_slice_split_elem; [done|exact (px_ok_closed _ Hok)]. }
      + { iIntros (tid [i []]) "[Ti _]". iDestruct (tctx_val_elim with "Ti") as (v Hpv w d [-> Hw]) "_".
        apply int_ty_val_inv in Hw as [-> Hr]. iPureIntro. split; [by exists i|].
        by rewrite /px_len Hpv. }
      + intros xl y Hq HP Hy. subst lt lt'. apply (lty_vin_plug (PAsSlice n ty Ks)) in Hy as (Hk & Hvh & Hfe).
        split; [done|]. apply (lty_vin_plug (PAsSlice n ty Ks)). split_and!; [done| |erewrite (pctx_feq_fold (PAsSlice n ty Ks)); [exact Hfe|done]].
        destruct Hq as [Hok Hl]; apply lty_vin_slice_concat_elem; [done|by rewrite (px_len_var _ _ 0) Hl|done].
      + { by iIntros. }
      + { intros post [a [i []]] mask π [Hi Hpost]. split; [done|]. intros [_ Hl]. by apply Hpost. }
  Qed.

  Lemma ghost_vplace_asslice_split_const_elem {𝔄 𝔅} E L p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) (lte: lty 𝔄) k :
    let lt := AsSliceLty n ty (pctx_plug Ks (SliceLty lte)) in
    let lt' := AsSliceLty n ty (pctx_plug Ks (ConcatLty (SliceLty lte) (SliceLty lte) (ConstLength k))) in
    pat_blk_lfts (lty_pat lte) = [] → (∀ e mm, lty_ncol lte e mm = 0) →
    pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[] (pctx_plug K lt') +[] 2
      (λ post '-[a], λ mask π,
        k ≤ length (pctx_get Ks (array_to_list (pctx_get K a.1))) ∧ post -[a] mask π).
  Proof.
    intros lt lt' Hb Hn HKs Alv. eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole E L p K lt lt' +[] +[] -[] (λ _, True)
      (λ y _, k ≤ length (pctx_get Ks (array_to_list y))) True)].
    - intros post [a []] mask π [Hk Hpost]. split; [done|]. by intros _.
    - done.
    - done.
    - apply lty_num_receipts_le_of_eq, lty_num_receipts_asslice_concats. intros e mm. by rewrite /= Hn.
    - apply (lty_blk_ok_plug_nil _ _ _ (PAsSlice n ty Ks)); [by apply (pctx_concats_noshr Ks)|by apply pat_blk_concat_slice_elem].
    - by apply pctx_hnsl_nslice.
    - intros ? ?. apply lty_wf_to_all=> s. apply (lty_wfg_concats_conv (PAsSlice n ty Ks)); [done|]. intros s'. by apply lty_wfg_slice_split_elem.
    - intros. by rewrite /lt /lt' !(lty_rfn_plug (PAsSlice n ty Ks)) lty_rfn_concat_slice_elem.
    - by iIntros.
    - apply (vhole_conv_asslice n K ty Ks _ _ _ (λ ys (_: plist (~~) []), k ≤ length ys));
        [done|done|done|done|by apply pat_blk_concat_slice_elem|first [vxeq_solve | (apply lty_vxeq_concat_slice; [done|by intros]) | (apply lty_vxeq_sym, lty_vxeq_concat_slice; [done|by intros])]| |].
      + intros. by apply lty_rfn_concat_slice_elem.
      + intros xl _ ? ? E' ? ζm ys q tπ d g tid l Hy. by apply slice_split_elem_bconv.
    - by iIntros.
  Qed.

  Lemma type_vplace_asslice_split_const_elem_instr {𝔄 𝔅} E L I p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoRes K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) (lte: lty 𝔄) k :
    let lt := AsSliceLty n ty (pctx_plug Ks (SliceLty lte)) in
    let lt' := AsSliceLty n ty (pctx_plug Ks (ConcatLty (SliceLty lte) (SliceLty lte) (ConstLength k))) in
    pat_blk_lfts (lty_pat lte) = [] → (∀ e mm, lty_ncol lte e mm = 0) →
    pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt] (Seq Skip Skip) (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[a], λ mask π,
        k ≤ length (pctx_get Ks (array_to_list (pctx_get K a.1))) ∧ post -[a] mask π).
  Proof.
    intros lt lt' Hb Hn HKs Alv. apply (type_change_vplace_view_ctx _ _ _ _ K lt lt' +[] +[] -[] (λ _, True) (λ y _, k ≤ length (pctx_get Ks (array_to_list y))) True).
    - intros ?. apply typed_instr_of_ghost2. by eapply ghost_vplace_asslice_split_const_elem.
    - intros _. split_and!.
      + exact Alv.
      + { done. }
      + { apply lty_num_receipts_le_of_eq, lty_num_receipts_asslice_concats. intros e mm. by rewrite /= Hn. }
      + { intros ? ?. apply lty_wf_to_all=> s. apply (lty_wfg_concats_conv (PAsSlice n ty Ks)); [done|]. intros s'. by apply lty_wfg_slice_split_elem. }
      + { by iIntros. }
      + intros xl y Hq HP Hy. subst lt lt'. apply (lty_vin_plug (PAsSlice n ty Ks)) in Hy as (Hk & Hvh & Hfe).
        split; [done|]. apply (lty_vin_plug (PAsSlice n ty Ks)). split_and!; [done| |erewrite (pctx_feq_fold (PAsSlice n ty Ks)); [exact Hfe|done]].
        apply lty_vin_slice_concat_elem; simpl; done.
      + { by iIntros. }
      + { intros post [a []] mask π [Hk Hpost]. split; [done|]. by intros _. }
  Qed.

  Lemma ghost_vplace_asslice_join_path_elem {𝔄 𝔅} E L p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) (lte: lty 𝔄) pi :
    let lt := AsSliceLty n ty (pctx_plug Ks (ConcatLty (SliceLty lte) (SliceLty lte) (VariableLength pi))) in
    let lt' := AsSliceLty n ty (pctx_plug Ks (SliceLty lte)) in
    pat_blk_lfts (lty_pat lte) = [] →
    pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[] (pctx_plug K lt') +[pi ◁ᵥ int_ty usize] 2
      (λ post '-[a], post -[a; Z.of_nat (px_len (VariableLength pi) 0)]).
  Proof.
    intros lt lt' Hb HKs Alv. eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole E L p K lt lt' +[] +[pi ◁ᵥ int_ty usize]
      -[Z.of_nat (px_len (VariableLength pi) 0)] (λ _, True) (λ _ _, True) (px_ok (VariableLength pi)))].
    - intros post [a []] mask π Hpost. split; [done|]. by intros _.
    - done.
    - done.
    - apply (lty_num_receipts_plug_le (PAsSlice n ty Ks))=> e mm /=. lia.
    - apply (lty_blk_ok_plug_nil _ _ _ (PAsSlice n ty Ks)); [by apply (pctx_concats_noshr Ks)|by apply pat_blk_slice_elem].
    - by apply pctx_hnsl_nslice.
    - intros ? ?. apply lty_wf_to_all=> s. apply (lty_wfg_concats_conv (PAsSlice n ty Ks)); [done|]. intros s'. apply lty_wfg_slice_join_elem.
    - intros. by rewrite /lt /lt' !(lty_rfn_plug (PAsSlice n ty Ks)) lty_rfn_concat_slice_elem.
    - by iIntros.
    - apply (vhole_conv_asslice n K ty Ks _ _ _ (λ _ (_: plist (~~) []), True));
        [done|done|done|done|by apply pat_blk_slice_elem|first [vxeq_solve | (apply lty_vxeq_concat_slice; [done|by intros]) | (apply lty_vxeq_sym, lty_vxeq_concat_slice; [done|by intros])]| |].
      + intros. symmetry. by apply lty_rfn_concat_slice_elem.
      + intros xl _ ? ? E' ? ζm ys q tπ d g tid l _. by apply slice_join_elem_bconv.
    - intros (z & Hpz & Hr) tid D. iIntros "⧖". iSplit; [|done].
      rewrite /px_len Hpz Z2Nat.id; [|by destruct Hr].
      iApply (tctx_val_intro with "⧖ []"); [done|by apply int_ty_val|done].
  Qed.

  Lemma type_vplace_asslice_join_path_elem_instr {𝔄 𝔅} E L I p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoRes K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) (lte: lty 𝔄) pi :
    let lt := AsSliceLty n ty (pctx_plug Ks (ConcatLty (SliceLty lte) (SliceLty lte) (VariableLength pi))) in
    let lt' := AsSliceLty n ty (pctx_plug Ks (SliceLty lte)) in
    pat_blk_lfts (lty_pat lte) = [] →
    pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K lt'; pi ◁ᵥ int_ty usize])
      (λ post '-[a], post -[a; Z.of_nat (px_len (VariableLength pi) 0)]).
  Proof.
    intros lt lt' Hb HKs Alv. apply (type_change_vplace_view_ctx _ _ _ _ K lt lt' +[] +[pi ◁ᵥ int_ty usize] -[Z.of_nat (px_len (VariableLength pi) 0)] (λ _, True) (λ _ _, True) (px_ok (VariableLength pi))).
    - intros ?. apply typed_instr_of_ghost2. by eapply ghost_vplace_asslice_join_path_elem.
    - intros _. split_and!.
      + exact Alv.
      + { done. }
      + { apply (lty_num_receipts_plug_le (PAsSlice n ty Ks))=> e mm /=. lia. }
      + { intros ? ?. apply lty_wf_to_all=> s. apply (lty_wfg_concats_conv (PAsSlice n ty Ks)); [done|]. intros s'. apply lty_wfg_slice_join_elem. }
      + { by iIntros. }
      + intros xl y Hq HP Hy. subst lt lt'. apply (lty_vin_plug (PAsSlice n ty Ks)) in Hy as (Hk & Hvh & Hfe).
        split; [by destruct Hvh as (? & _)|]. apply (lty_vin_plug (PAsSlice n ty Ks)). split_and!; [done| |erewrite (pctx_feq_fold (PAsSlice n ty Ks)); [exact Hfe|done]].
        by eapply lty_vin_concat_slice_elem.
      + { intros (z & Hpz & Hr) tid D. iIntros "⧖". iSplit; [|done].
        rewrite /px_len Hpz Z2Nat.id; [|by destruct Hr].
        iApply (tctx_val_intro with "⧖ []"); [done|by apply int_ty_val|done]. }
      + { intros post [a []] mask π Hpost. split; [done|]. by intros _. }
  Qed.

  Lemma ghost_vplace_asslice_join_const_elem {𝔄 𝔅} E L p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) (lte: lty 𝔄) k :
    let lt := AsSliceLty n ty (pctx_plug Ks (ConcatLty (SliceLty lte) (SliceLty lte) (ConstLength k))) in
    let lt' := AsSliceLty n ty (pctx_plug Ks (SliceLty lte)) in
    pat_blk_lfts (lty_pat lte) = [] →
    pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[] (pctx_plug K lt') +[] 2
      (λ post '-[a], post -[a]).
  Proof.
    intros lt lt' Hb HKs Alv. eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole E L p K lt lt' +[] +[] -[] (λ _, True)
      (λ _ _, True) True)].
    - intros post [a []] mask π Hpost. split; [done|]. by intros _.
    - done.
    - done.
    - apply (lty_num_receipts_plug_le (PAsSlice n ty Ks))=> e mm /=. lia.
    - apply (lty_blk_ok_plug_nil _ _ _ (PAsSlice n ty Ks)); [by apply (pctx_concats_noshr Ks)|by apply pat_blk_slice_elem].
    - by apply pctx_hnsl_nslice.
    - intros ? ?. apply lty_wf_to_all=> s. apply (lty_wfg_concats_conv (PAsSlice n ty Ks)); [done|]. intros s'. apply lty_wfg_slice_join_elem.
    - intros. by rewrite /lt /lt' !(lty_rfn_plug (PAsSlice n ty Ks)) lty_rfn_concat_slice_elem.
    - by iIntros.
    - apply (vhole_conv_asslice n K ty Ks _ _ _ (λ _ (_: plist (~~) []), True));
        [done|done|done|done|by apply pat_blk_slice_elem|first [vxeq_solve | (apply lty_vxeq_concat_slice; [done|by intros]) | (apply lty_vxeq_sym, lty_vxeq_concat_slice; [done|by intros])]| |].
      + intros. symmetry. by apply lty_rfn_concat_slice_elem.
      + intros xl _ ? ? E' ? ζm ys q tπ d g tid l _. iIntros "H".
        iMod (slice_join_elem_bconv with "H") as "[_ $]"; [done|]. done.
    - by iIntros.
  Qed.

  Lemma type_vplace_asslice_join_const_elem_instr {𝔄 𝔅} E L I p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoRes K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) (lte: lty 𝔄) k :
    let lt := AsSliceLty n ty (pctx_plug Ks (ConcatLty (SliceLty lte) (SliceLty lte) (ConstLength k))) in
    let lt' := AsSliceLty n ty (pctx_plug Ks (SliceLty lte)) in
    pat_blk_lfts (lty_pat lte) = [] →
    pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt] (Seq Skip Skip) (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[a], post -[a]).
  Proof.
    intros lt lt' Hb HKs Alv. apply (type_change_vplace_view_ctx _ _ _ _ K lt lt' +[] +[] -[] (λ _, True) (λ _ _, True) True).
    - intros ?. apply typed_instr_of_ghost2. by eapply ghost_vplace_asslice_join_const_elem.
    - intros _. split_and!.
      + exact Alv.
      + { done. }
      + { apply (lty_num_receipts_plug_le (PAsSlice n ty Ks))=> e mm /=. lia. }
      + { intros ? ?. apply lty_wf_to_all=> s. apply (lty_wfg_concats_conv (PAsSlice n ty Ks)); [done|]. intros s'. apply lty_wfg_slice_join_elem. }
      + { by iIntros. }
      + intros xl y Hq HP Hy. subst lt lt'. apply (lty_vin_plug (PAsSlice n ty Ks)) in Hy as (Hk & Hvh & Hfe).
        split; [done|]. apply (lty_vin_plug (PAsSlice n ty Ks)). split_and!; [done| |erewrite (pctx_feq_fold (PAsSlice n ty Ks)); [exact Hfe|done]].
        by eapply lty_vin_concat_slice_elem.
      + { by iIntros. }
      + { intros post [a []] mask π Hpost. split; [done|]. by intros _. }
  Qed.

  (** The same at folded elements ([lte = OfTy ty]). *)
  Lemma ghost_vplace_asslice_split_path {𝔄 𝔅} E L p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) pi :
    let lt := AsSliceLty n ty (pctx_plug Ks (SliceLty (OfTy ty))) in
    let lt' := AsSliceLty n ty (pctx_plug Ks (ConcatLty (SliceLty (OfTy ty)) (SliceLty (OfTy ty)) (VariableLength pi))) in
    pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[pi ◁ᵥ int_ty usize] (pctx_plug K lt') +[] 2
      (λ post '-[a; i], λ mask π,
        Z.to_nat i ≤ length (pctx_get Ks (array_to_list (pctx_get K a.1))) ∧
        (px_len (VariableLength pi) 0 = Z.to_nat i → post -[a] mask π)).
  Proof. intros. apply (ghost_vplace_asslice_split_path_elem E L p n K Ks ty (OfTy ty) pi); by try intros. Qed.

  Lemma type_vplace_asslice_split_path_instr {𝔄 𝔅} E L I p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoRes K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) pi :
    let lt := AsSliceLty n ty (pctx_plug Ks (SliceLty (OfTy ty))) in
    let lt' := AsSliceLty n ty (pctx_plug Ks (ConcatLty (SliceLty (OfTy ty)) (SliceLty (OfTy ty)) (VariableLength pi))) in
    pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt; pi ◁ᵥ int_ty usize] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[a; i], λ mask π,
        Z.to_nat i ≤ length (pctx_get Ks (array_to_list (pctx_get K a.1))) ∧
        (px_len (VariableLength pi) 0 = Z.to_nat i → post -[a] mask π)).
  Proof. intros. apply (type_vplace_asslice_split_path_elem_instr E L I p n K Ks ty (OfTy ty) pi); by try intros. Qed.

  Lemma ghost_vplace_asslice_split_const {𝔄 𝔅} E L p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) k :
    let lt := AsSliceLty n ty (pctx_plug Ks (SliceLty (OfTy ty))) in
    let lt' := AsSliceLty n ty (pctx_plug Ks (ConcatLty (SliceLty (OfTy ty)) (SliceLty (OfTy ty)) (ConstLength k))) in
    pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[] (pctx_plug K lt') +[] 2
      (λ post '-[a], λ mask π,
        k ≤ length (pctx_get Ks (array_to_list (pctx_get K a.1))) ∧ post -[a] mask π).
  Proof. intros. apply (ghost_vplace_asslice_split_const_elem E L p n K Ks ty (OfTy ty) k); by try intros. Qed.

  Lemma type_vplace_asslice_split_const_instr {𝔄 𝔅} E L I p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoRes K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) k :
    let lt := AsSliceLty n ty (pctx_plug Ks (SliceLty (OfTy ty))) in
    let lt' := AsSliceLty n ty (pctx_plug Ks (ConcatLty (SliceLty (OfTy ty)) (SliceLty (OfTy ty)) (ConstLength k))) in
    pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt] (Seq Skip Skip) (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[a], λ mask π,
        k ≤ length (pctx_get Ks (array_to_list (pctx_get K a.1))) ∧ post -[a] mask π).
  Proof. intros. apply (type_vplace_asslice_split_const_elem_instr E L I p n K Ks ty (OfTy ty) k); by try intros. Qed.

  Lemma ghost_vplace_asslice_join_path {𝔄 𝔅} E L p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) pi :
    let lt := AsSliceLty n ty (pctx_plug Ks (ConcatLty (SliceLty (OfTy ty)) (SliceLty (OfTy ty)) (VariableLength pi))) in
    let lt' := AsSliceLty n ty (pctx_plug Ks (SliceLty (OfTy ty))) in
    pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[] (pctx_plug K lt') +[pi ◁ᵥ int_ty usize] 2
      (λ post '-[a], post -[a; Z.of_nat (px_len (VariableLength pi) 0)]).
  Proof. intros. apply (ghost_vplace_asslice_join_path_elem E L p n K Ks ty (OfTy ty) pi); by try intros. Qed.

  Lemma type_vplace_asslice_join_path_instr {𝔄 𝔅} E L I p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoRes K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) pi :
    let lt := AsSliceLty n ty (pctx_plug Ks (ConcatLty (SliceLty (OfTy ty)) (SliceLty (OfTy ty)) (VariableLength pi))) in
    let lt' := AsSliceLty n ty (pctx_plug Ks (SliceLty (OfTy ty))) in
    pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K lt'; pi ◁ᵥ int_ty usize])
      (λ post '-[a], post -[a; Z.of_nat (px_len (VariableLength pi) 0)]).
  Proof. intros. apply (type_vplace_asslice_join_path_elem_instr E L I p n K Ks ty (OfTy ty) pi); by try intros. Qed.

  Lemma ghost_vplace_asslice_join_const {𝔄 𝔅} E L p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) k :
    let lt := AsSliceLty n ty (pctx_plug Ks (ConcatLty (SliceLty (OfTy ty)) (SliceLty (OfTy ty)) (ConstLength k))) in
    let lt' := AsSliceLty n ty (pctx_plug Ks (SliceLty (OfTy ty))) in
    pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[] (pctx_plug K lt') +[] 2
      (λ post '-[a], post -[a]).
  Proof. intros. apply (ghost_vplace_asslice_join_const_elem E L p n K Ks ty (OfTy ty) k); by try intros. Qed.

  Lemma type_vplace_asslice_join_const_instr {𝔄 𝔅} E L I p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoRes K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) k :
    let lt := AsSliceLty n ty (pctx_plug Ks (ConcatLty (SliceLty (OfTy ty)) (SliceLty (OfTy ty)) (ConstLength k))) in
    let lt' := AsSliceLty n ty (pctx_plug Ks (SliceLty (OfTy ty))) in
    pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt] (Seq Skip Skip) (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[a], post -[a]).
  Proof. intros. apply (type_vplace_asslice_join_const_elem_instr E L I p n K Ks ty (OfTy ty) k); by try intros. Qed.

  Lemma ghost_vplace_asslice_subslice_to_array {𝔄 𝔅} E L p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) k :
    let lt := AsSliceLty n ty (pctx_plug Ks (SliceLty (OfTy ty))) in
    let lt' := AsSliceLty n ty (pctx_plug Ks (ArrayLty k (OfTy ty))) in
    pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[] (pctx_plug K lt') +[] 2
      (λ post '-[a], λ mask π,
        length (pctx_get Ks (array_to_list (pctx_get K a.1))) = k ∧ post -[a] mask π).
  Proof.
    intros lt lt' HKs Alv. eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole E L p K lt lt' +[] +[] -[] (λ _, True)
      (λ y _, length (pctx_get Ks (array_to_list y)) = k) True)].
    - intros post [a []] mask π [Hk Hpost]. split; [done|]. by intros _.
    - done.
    - done.
    - apply lty_num_receipts_le_of_eq, lty_num_receipts_asslice_concats. intros. by rewrite /= Nat.mul_0_r.
    - apply (lty_blk_ok_plug_nil _ _ _ (PAsSlice n ty Ks)); [by apply (pctx_concats_noshr Ks)|by induction k].
    - by apply pctx_hnsl_nslice.
    - intros ? ?. apply lty_wf_to_all=> s. apply (lty_wfg_concats_conv (PAsSlice n ty Ks)); [done|]. intros s'. apply lty_wfg_slice_to_array.
    - intros. by rewrite /lt /lt' !(lty_rfn_plug (PAsSlice n ty Ks)) lty_rfn_array_ofty.
    - by iIntros.
    - apply (vhole_conv_asslice n K ty Ks _ _ _ (λ ys (_: plist (~~) []), length ys = k));
        [done|done|done|done|apply pat_blk_array_ofty|first [vxeq_solve | (apply lty_vxeq_concat_slice; [done|by intros]) | (apply lty_vxeq_sym, lty_vxeq_concat_slice; [done|by intros])]| |].
      + intros. apply lty_rfn_array_ofty.
      + intros xl _ ? ? E' ? ζm ys q tπ d g tid l Hy. by apply (slice_to_array_bconv false).
    - by iIntros.
  Qed.

  Lemma type_vplace_asslice_subslice_to_array_instr {𝔄 𝔅} E L I p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoRes K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) k :
    let lt := AsSliceLty n ty (pctx_plug Ks (SliceLty (OfTy ty))) in
    let lt' := AsSliceLty n ty (pctx_plug Ks (ArrayLty k (OfTy ty))) in
    pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt] (Seq Skip Skip) (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[a], λ mask π,
        length (pctx_get Ks (array_to_list (pctx_get K a.1))) = k ∧ post -[a] mask π).
  Proof.
    intros lt lt' HKs Alv. apply (type_change_vplace_view_ctx _ _ _ _ K lt lt' +[] +[] -[] (λ _, True) (λ y _, length (pctx_get Ks (array_to_list y)) = k) True).
    - intros ?. apply typed_instr_of_ghost2. by eapply ghost_vplace_asslice_subslice_to_array.
    - intros _. split_and!.
      + exact Alv.
      + { done. }
      + { apply lty_num_receipts_le_of_eq, lty_num_receipts_asslice_concats. intros. by rewrite /= Nat.mul_0_r. }
      + { intros ? ?. apply lty_wf_to_all=> s. apply (lty_wfg_concats_conv (PAsSlice n ty Ks)); [done|]. intros s'. apply lty_wfg_slice_to_array. }
      + { by iIntros. }
      + intros xl y Hq HP Hy. subst lt lt'. apply (lty_vin_plug (PAsSlice n ty Ks)) in Hy as (Hk & Hvh & Hfe).
        split; [done|]. apply (lty_vin_plug (PAsSlice n ty Ks)). split_and!; [done| |erewrite (pctx_feq_fold (PAsSlice n ty Ks)); [exact Hfe|done]].
        split; [done|]; by apply Forall_true.
      + { by iIntros. }
      + { intros post [a []] mask π [Hk Hpost]. split; [done|]. by intros _. }
  Qed.

  Lemma ghost_vplace_asslice_array_to_subslice {𝔄 𝔅} E L p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) k :
    let lt := AsSliceLty n ty (pctx_plug Ks (ArrayLty k (OfTy ty))) in
    let lt' := AsSliceLty n ty (pctx_plug Ks (SliceLty (OfTy ty))) in
    pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[] (pctx_plug K lt') +[] 2
      (λ post '-[a], post -[a]).
  Proof.
    intros lt lt' HKs Alv. eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole E L p K lt lt' +[] +[] -[] (λ _, True)
      (λ _ _, True) True)].
    - intros post [a []] mask π Hpost. split; [done|]. by intros _.
    - done.
    - done.
    - apply lty_num_receipts_le_of_eq, lty_num_receipts_asslice_concats. intros. by rewrite /= Nat.mul_0_r.
    - apply (lty_blk_ok_plug_nil _ _ _ (PAsSlice n ty Ks)); [by apply (pctx_concats_noshr Ks)|done].
    - by apply pctx_hnsl_nslice.
    - intros ? ?. apply lty_wf_to_all=> s. apply (lty_wfg_concats_conv (PAsSlice n ty Ks)); [done|]. intros s'. apply lty_wfg_array_to_slice.
    - intros. by rewrite /lt /lt' !(lty_rfn_plug (PAsSlice n ty Ks)) lty_rfn_array_ofty.
    - by iIntros.
    - apply (vhole_conv_asslice n K ty Ks _ _ _ (λ _ (_: plist (~~) []), True));
        [done|done|done|done|done|first [vxeq_solve | (apply lty_vxeq_concat_slice; [done|by intros]) | (apply lty_vxeq_sym, lty_vxeq_concat_slice; [done|by intros])]| |].
      + intros. symmetry. apply lty_rfn_array_ofty.
      + intros xl _ ? ? E' ? ζm ys q tπ d g tid l _. by apply (array_to_slice_bconv false).
    - by iIntros.
  Qed.

  Lemma type_vplace_asslice_array_to_subslice_instr {𝔄 𝔅} E L I p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoRes K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) k :
    let lt := AsSliceLty n ty (pctx_plug Ks (ArrayLty k (OfTy ty))) in
    let lt' := AsSliceLty n ty (pctx_plug Ks (SliceLty (OfTy ty))) in
    pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt] (Seq Skip Skip) (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[a], post -[a]).
  Proof.
    intros lt lt' HKs Alv. apply (type_change_vplace_view_ctx _ _ _ _ K lt lt' +[] +[] -[] (λ _, True) (λ _ _, True) True).
    - intros ?. apply typed_instr_of_ghost2. by eapply ghost_vplace_asslice_array_to_subslice.
    - intros _. split_and!.
      + exact Alv.
      + { done. }
      + { apply lty_num_receipts_le_of_eq, lty_num_receipts_asslice_concats. intros. by rewrite /= Nat.mul_0_r. }
      + { intros ? ?. apply lty_wf_to_all=> s. apply (lty_wfg_concats_conv (PAsSlice n ty Ks)); [done|]. intros s'. apply lty_wfg_array_to_slice. }
      + { by iIntros. }
      + intros xl y Hq HP Hy. subst lt lt'. apply (lty_vin_plug (PAsSlice n ty Ks)) in Hy as (Hk & Hvh & Hfe).
        split; [done|]. apply (lty_vin_plug (PAsSlice n ty Ks)). split_and!; [done| |erewrite (pctx_feq_fold (PAsSlice n ty Ks)); [exact Hfe|done]].
        done.
      + { by iIntros. }
      + { intros post [a []] mask π Hpost. split; [done|]. by intros _. }
  Qed.

  (** The same at any element place type of a uniform slice ([lty_colok]) without blocked
      leaves and receipts: the refinements agree at the length of the array, which both
      directions require. *)
  Lemma ghost_vplace_asslice_subslice_to_array_elem {𝔄 𝔅} E L p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) (lte: lty 𝔄) k :
    let lt := AsSliceLty n ty (pctx_plug Ks (SliceLty lte)) in
    let lt' := AsSliceLty n ty (pctx_plug Ks (ArrayLty k lte)) in
    lty_colok false lte = true → (∀ e mm, lty_ncol lte e mm = 0) →
    pat_blk_lfts (lty_pat lte) = [] →
    pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[] (pctx_plug K lt') +[] 2
      (λ post '-[a], λ mask π,
        length (pctx_get Ks (array_to_list (pctx_get K a.1))) = k ∧ post -[a] mask π).
  Proof.
    intros lt lt' Hc Hn Hb HKs Alv. eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole E L p K lt lt' +[] +[] -[] (λ _, True)
      (λ y _, length (pctx_get Ks (array_to_list y)) = k) True)].
    - intros post [a []] mask π [Hk Hpost]. split; [done|]. by intros _.
    - done.
    - done.
    - apply lty_num_receipts_le_of_eq, lty_num_receipts_asslice_concats. intros e mm. by rewrite (lty_num_receipts_array_slice_elem lte k Hn).
    - apply (lty_blk_ok_plug_nil _ _ _ (PAsSlice n ty Ks)); [by apply (pctx_concats_noshr Ks)|by apply pat_blk_array_elem].
    - by apply pctx_hnsl_nslice.
    - intros ? ?. apply lty_wf_to_all=> s. apply (lty_wfg_concats_conv (PAsSlice n ty Ks)); [done|]. intros s'. apply lty_wfg_slice_to_array_elem.
    - intros xl y ζm q _ Hy. by rewrite /lt /lt' !(lty_rfn_plug (PAsSlice n ty Ks)) lty_rfn_array_slice_elem.
    - by iIntros.
    - apply (vhole_conv_asslice n K ty Ks _ _ _ (λ ys (_: plist (~~) []), length ys = k));
        [done|done|done|done|by apply pat_blk_array_elem|apply lty_vxeq_of_xnil; by rewrite ?lty_xexcl_array_elem ?lty_xexcl_slice_elem| |].
      + intros _ ys ζm q _ Hy. by apply lty_rfn_array_slice_elem.
      + intros xl _ ? ? E' ? ζm ys q tπ d g tid l Hy. by apply (slice_to_array_bconv false).
    - by iIntros.
  Qed.

  Lemma type_vplace_asslice_subslice_to_array_elem_instr {𝔄 𝔅} E L I p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoRes K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) (lte: lty 𝔄) k :
    let lt := AsSliceLty n ty (pctx_plug Ks (SliceLty lte)) in
    let lt' := AsSliceLty n ty (pctx_plug Ks (ArrayLty k lte)) in
    lty_colok false lte = true → (∀ e mm, lty_ncol lte e mm = 0) →
    pat_blk_lfts (lty_pat lte) = [] →
    pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt] (Seq Skip Skip) (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[a], λ mask π,
        length (pctx_get Ks (array_to_list (pctx_get K a.1))) = k ∧ post -[a] mask π).
  Proof.
    intros lt lt' Hc Hn Hb HKs Alv. apply (type_change_vplace_view_ctx _ _ _ _ K lt lt' +[] +[] -[] (λ _, True) (λ y _, length (pctx_get Ks (array_to_list y)) = k) True).
    - intros ?. apply typed_instr_of_ghost2. by eapply ghost_vplace_asslice_subslice_to_array_elem.
    - intros _. split_and!.
      + exact Alv.
      + { done. }
      + { apply lty_num_receipts_le_of_eq, lty_num_receipts_asslice_concats. intros e mm. by rewrite (lty_num_receipts_array_slice_elem lte k Hn). }
      + { intros ? ?. apply lty_wf_to_all=> s. apply (lty_wfg_concats_conv (PAsSlice n ty Ks)); [done|]. intros s'. apply lty_wfg_slice_to_array_elem. }
      + { by iIntros. }
      + intros xl y Hq HP Hy. subst lt lt'. apply (lty_vin_plug (PAsSlice n ty Ks)) in Hy as (Hk & Hvh & Hfe).
        split; [done|]. apply (lty_vin_plug (PAsSlice n ty Ks)). split_and!; [done| |erewrite (pctx_feq_fold (PAsSlice n ty Ks)); [exact Hfe|done]].
        by split.
      + { by iIntros. }
      + { intros post [a []] mask π [Hk Hpost]. split; [done|]. by intros _. }
  Qed.

  Lemma ghost_vplace_asslice_array_to_subslice_elem {𝔄 𝔅} E L p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) (lte: lty 𝔄) k :
    let lt := AsSliceLty n ty (pctx_plug Ks (ArrayLty k lte)) in
    let lt' := AsSliceLty n ty (pctx_plug Ks (SliceLty lte)) in
    lty_colok false lte = true → (∀ e mm, lty_ncol lte e mm = 0) →
    pat_blk_lfts (lty_pat lte) = [] →
    pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[] (pctx_plug K lt') +[] 2
      (λ post '-[a], λ mask π,
        length (pctx_get Ks (array_to_list (pctx_get K a.1))) = k ∧ post -[a] mask π).
  Proof.
    intros lt lt' Hc Hn Hb HKs Alv. eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole E L p K lt lt' +[] +[] -[] (λ _, True)
      (λ y _, length (pctx_get Ks (array_to_list y)) = k) True)].
    - intros post [a []] mask π [Hk Hpost]. split; [done|]. by intros _.
    - done.
    - done.
    - apply lty_num_receipts_le_of_eq, lty_num_receipts_asslice_concats. intros e mm. by rewrite (lty_num_receipts_array_slice_elem lte k Hn).
    - apply (lty_blk_ok_plug_nil _ _ _ (PAsSlice n ty Ks)); [by apply (pctx_concats_noshr Ks)|by apply pat_blk_slice_elem].
    - by apply pctx_hnsl_nslice.
    - intros ? ?. apply lty_wf_to_all=> s. apply (lty_wfg_concats_conv (PAsSlice n ty Ks)); [done|]. intros s'. by apply lty_wfg_array_to_slice_elem.
    - intros xl y ζm q _ Hy. by rewrite /lt /lt' !(lty_rfn_plug (PAsSlice n ty Ks)) lty_rfn_array_slice_elem.
    - by iIntros.
    - apply (vhole_conv_asslice n K ty Ks _ _ _ (λ ys (_: plist (~~) []), length ys = k));
        [done|done|done|done|by apply pat_blk_slice_elem|apply lty_vxeq_of_xnil; by rewrite ?lty_xexcl_array_elem ?lty_xexcl_slice_elem| |].
      + intros _ ys ζm q _ Hy. symmetry. by apply lty_rfn_array_slice_elem.
      + intros xl _ ? ? E' ? ζm ys q tπ d g tid l _. by apply (array_to_slice_bconv false).
    - by iIntros.
  Qed.

  Lemma type_vplace_asslice_array_to_subslice_elem_instr {𝔄 𝔅} E L I p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoRes K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) (lte: lty 𝔄) k :
    let lt := AsSliceLty n ty (pctx_plug Ks (ArrayLty k lte)) in
    let lt' := AsSliceLty n ty (pctx_plug Ks (SliceLty lte)) in
    lty_colok false lte = true → (∀ e mm, lty_ncol lte e mm = 0) →
    pat_blk_lfts (lty_pat lte) = [] →
    pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt] (Seq Skip Skip) (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[a], λ mask π,
        length (pctx_get Ks (array_to_list (pctx_get K a.1))) = k ∧ post -[a] mask π).
  Proof.
    intros lt lt' Hc Hn Hb HKs Alv. apply (type_change_vplace_view_ctx _ _ _ _ K lt lt' +[] +[] -[] (λ _, True) (λ y _, length (pctx_get Ks (array_to_list y)) = k) True).
    - intros ?. apply typed_instr_of_ghost2. by eapply ghost_vplace_asslice_array_to_subslice_elem.
    - intros _. split_and!.
      + exact Alv.
      + { done. }
      + { apply lty_num_receipts_le_of_eq, lty_num_receipts_asslice_concats. intros e mm. by rewrite (lty_num_receipts_array_slice_elem lte k Hn). }
      + { intros ? ?. apply lty_wf_to_all=> s. apply (lty_wfg_concats_conv (PAsSlice n ty Ks)); [done|]. intros s'. by apply lty_wfg_array_to_slice_elem. }
      + { by iIntros. }
      + intros xl y Hq HP Hy. subst lt lt'. apply (lty_vin_plug (PAsSlice n ty Ks)) in Hy as (Hk & Hvh & Hfe).
        split; [done|]. apply (lty_vin_plug (PAsSlice n ty Ks)). split_and!; [done| |erewrite (pctx_feq_fold (PAsSlice n ty Ks)); [exact Hfe|done]].
        exact (proj2 Hvh).
      + { by iIntros. }
      + { intros post [a []] mask π [Hk Hpost]. split; [done|]. by intros _. }
  Qed.

  (** ** A nonempty sub-slice seen as an array

      The sub-slice at the hole of [Ks] ([SliceLty (OfTy ty)], of [k > 0] elements) is seen as the
      array of its elements ([AsArrayLty k ty w (AsSliceLty k ty (SliceLty (OfTy ty)))], whose array
      place folds into [OfTy (array_ty k ty)], [type_fold_vplace_asslice_instr]), and back, in
      the slice place of an array. *)
  Lemma pctx_concats_gpos_uk {𝔅 𝔄} (Ks: pctx 𝔅 𝔄) s :
    pctx_concats Ks → wp_uk s = UNone ∨ wp_uk s = UESl →
    wp_uk (pctx_gpos Ks s) = UNone ∨ wp_uk (pctx_gpos Ks s) = UESl.
  Proof.
    induction Ks in s |- *; simpl; try done; intros [_ HKs] Hk; apply IHKs; [done| |done|];
      simpl; destruct Hk as [-> | ->]; auto.
  Qed.

  Lemma lty_wfg_slice_asarray s {𝔄} k `{!ArrayLen k} (ty: type 𝔄) w :
    wp_view s = false → (wp_uk s = UNone ∨ wp_uk s = UESl) → 0 < k →
    lty_wfg s (SliceLty (OfTy ty)) → lty_wfg s (AsArrayLty k ty w (AsSliceLty k ty (SliceLty (OfTy ty)))).
  Proof.
    destruct s as [r v pt rs kd op mt]; simpl. intros -> Hk Hk0.
    destruct Hk as [->| ->]; destruct pt, rs, op; simpl; naive_solver.
  Qed.
  Lemma lty_wfg_asarray_slice s {𝔄} k `{!ArrayLen k} (ty: type 𝔄) w :
    lty_wfg s (AsArrayLty k ty w (AsSliceLty k ty (SliceLty (OfTy ty)))) → lty_wfg s (SliceLty (OfTy ty)).
  Proof. destruct s as [r v pt rs kd op mt]; destruct v, pt, rs, kd, op; simpl; naive_solver. Qed.

  Lemma lty_wfg_slice_asarray_view s {𝔄} k `{!ArrayLen k} (ty: type 𝔄) w :
    wp_view s = true → 0 < k →
    lty_wfg s (SliceLty (OfTy ty)) → lty_wfg s (AsArrayLty k ty w (AsSliceLty k ty (SliceLty (OfTy ty)))).
  Proof.
    destruct s as [r v pt rs kd op mt]; simpl. intros -> Hk0.
    destruct pt, rs, op, kd; simpl; naive_solver.
  Qed.

  Lemma pctx_gpos_view_true {𝔅 𝔄} (K: pctx 𝔅 𝔄) s :
    wp_view s = true → wp_view (pctx_gpos K s) = true.
  Proof. induction K in s |- *; simpl; try done; intros Hv; apply IHK; by rewrite /= ?Hv. Qed.

  (** Below a shared reference (the first view step), the hole is in a view. *)
  Lemma pctx_pos_view {𝔅 𝔄} (K: pctx 𝔅 𝔄) :
    pctx_no_shr K = false → pctx_no_res K → wp_view (pctx_pos K) = true.
  Proof.
    rewrite /pctx_pos. generalize wpos_top.
    induction K; simpl; intros s Hs Hr; try discriminate; try done; try by apply IHK.
    by apply pctx_gpos_view_true.
  Qed.

  Lemma ghost_vplace_asslice_subslice_to_asarray {𝔄 𝔅} E L p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) k `{!ArrayLen k} (w: ~~(arrayₛ k 𝔄)) :
    let lt := AsSliceLty n ty (pctx_plug Ks (SliceLty (OfTy ty))) in
    let lt' := AsSliceLty n ty (pctx_plug Ks (AsArrayLty k ty w (AsSliceLty k ty (SliceLty (OfTy ty))))) in
    0 < k → pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[] (pctx_plug K lt') +[] 2
      (λ post '-[a], λ mask π,
        length (pctx_get Ks (array_to_list (pctx_get K a.1))) = k ∧ post -[a] mask π).
  Proof.
    intros lt lt' Hk HKs Alv. eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole E L p K lt lt' +[] +[] -[] (λ _, True)
      (λ y _, length (pctx_get Ks (array_to_list y)) = k) True)].
    - intros post [a []] mask π [Hk' Hpost]. split; [done|]. by intros _.
    - done.
    - done.
    - apply lty_num_receipts_le_of_eq, lty_num_receipts_asslice_concats. by intros.
    - apply (lty_blk_ok_plug_nil _ _ _ (PAsSlice n ty Ks)); [by apply (pctx_concats_noshr Ks)|done].
    - by apply pctx_hnsl_nslice.
    - intros ? ? Hw. eapply (lty_wfg_plug_change (PAsSlice n ty Ks) _ (SliceLty (OfTy ty))); [done|exact Hw|].
      apply lty_wfg_slice_asarray; [| |done|exact (lty_wfg_plug (PAsSlice n ty Ks) _ _ Hw)].
      + apply pctx_gpos_view; [simpl; by apply pctx_concats_noshr|by apply pctx_gpos_view].
      + apply (pctx_concats_gpos_uk Ks (wpos_slice (pctx_pos K))); [done|]. simpl. destruct (wp_uk _); auto.
    - intros. by rewrite /lt /lt' !(lty_rfn_plug (PAsSlice n ty Ks)) lty_rfn_asarray_slice.
    - by iIntros.
    - apply (vhole_conv_asslice n K ty Ks _ _ _ (λ ys (_: plist (~~) []), length ys = k));
        [done|done|exact Hk|done|done|first [vxeq_solve | (apply lty_vxeq_concat_slice; [done|by intros]) | (apply lty_vxeq_sym, lty_vxeq_concat_slice; [done|by intros])]| |].
      + intros. apply lty_rfn_asarray_slice.
      + intros xl _ ? ? E' ? ζm ys q tπ d g tid l Hy. by apply slice_to_asarray_bconv.
    - by iIntros.
  Qed.

  Lemma type_vplace_asslice_subslice_to_asarray_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoRes K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) k `{!ArrayLen k} (w: ~~(arrayₛ k 𝔄)) :
    let lt := AsSliceLty n ty (pctx_plug Ks (SliceLty (OfTy ty))) in
    let lt' := AsSliceLty n ty (pctx_plug Ks (AsArrayLty k ty w (AsSliceLty k ty (SliceLty (OfTy ty))))) in
    0 < k → pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt] (Seq Skip Skip) (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[a], λ mask π,
        length (pctx_get Ks (array_to_list (pctx_get K a.1))) = k ∧ post -[a] mask π).
  Proof.
    intros lt lt' Hk HKs Alv.
    apply (type_change_vplace_view_ctx _ _ _ _ K lt lt' +[] +[] -[] (λ _, True)
      (λ y _, length (pctx_get Ks (array_to_list y)) = k) True).
    - intros ?. apply typed_instr_of_ghost2. by eapply ghost_vplace_asslice_subslice_to_asarray.
    - intros Hns. split_and!.
      + exact Alv.
      + done.
      + apply lty_num_receipts_le_of_eq, lty_num_receipts_asslice_concats. by intros.
      + intros _ _ Hw. eapply (lty_wfg_plug_change (PAsSlice n ty Ks) _ (SliceLty (OfTy ty))); [done|exact Hw|].
        apply lty_wfg_slice_asarray_view; [|done|exact (lty_wfg_plug (PAsSlice n ty Ks) _ _ Hw)].
        apply pctx_gpos_view_true. exact (pctx_pos_view K Hns pctx_no_res_holds).
      + by iIntros.
      + intros xl y Hq HP Hy. subst lt lt'. apply (lty_vin_plug (PAsSlice n ty Ks)) in Hy as (Hvk & Hvh & Hfe).
        split; [done|]. apply (lty_vin_plug (PAsSlice n ty Ks)).
        split_and!; [done| |erewrite (pctx_feq_fold (PAsSlice n ty Ks)); [exact Hfe|done]].
        cbn [lty_vin]. split_and!; [done|by apply sized|done..].
      + by iIntros.
      + intros post [a []] mask π [Hk' Hpost]. split; [done|]. by intros _.
  Qed.

  Lemma ghost_vplace_asslice_asarray_to_subslice {𝔄 𝔅} E L p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) k `{!ArrayLen k} (w: ~~(arrayₛ k 𝔄)) :
    let lt := AsSliceLty n ty (pctx_plug Ks (AsArrayLty k ty w (AsSliceLty k ty (SliceLty (OfTy ty))))) in
    let lt' := AsSliceLty n ty (pctx_plug Ks (SliceLty (OfTy ty))) in
    0 < k → pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[] (pctx_plug K lt') +[] 2
      (λ post '-[a], post -[a]).
  Proof.
    intros lt lt' Hk HKs Alv. eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole E L p K lt lt' +[] +[] -[] (λ _, True)
      (λ _ _, True) True)].
    - intros post [a []] mask π Hpost. split; [done|]. by intros _.
    - done.
    - done.
    - apply lty_num_receipts_le_of_eq, lty_num_receipts_asslice_concats. by intros.
    - apply (lty_blk_ok_plug_nil _ _ _ (PAsSlice n ty Ks)); [by apply (pctx_concats_noshr Ks)|done].
    - by apply pctx_hnsl_nslice.
    - intros ? ?. apply lty_wf_to_all=> s. apply (lty_wfg_concats_conv (PAsSlice n ty Ks)); [done|].
      intros s'. apply lty_wfg_asarray_slice.
    - intros. by rewrite /lt /lt' !(lty_rfn_plug (PAsSlice n ty Ks)) lty_rfn_asarray_slice.
    - by iIntros.
    - apply (vhole_conv_asslice n K ty Ks _ _ _ (λ _ (_: plist (~~) []), True));
        [done|exact Hk|done|done|done|first [vxeq_solve | (apply lty_vxeq_concat_slice; [done|by intros]) | (apply lty_vxeq_sym, lty_vxeq_concat_slice; [done|by intros])]| |].
      + intros. symmetry. apply lty_rfn_asarray_slice.
      + intros xl _ ? ? E' ? ζm ys q tπ d g tid l _. by apply asarray_to_slice_bconv.
    - by iIntros.
  Qed.

  Lemma type_vplace_asslice_asarray_to_subslice_instr {𝔄 𝔅} E L I p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoRes K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) k `{!ArrayLen k} (w: ~~(arrayₛ k 𝔄)) :
    let lt := AsSliceLty n ty (pctx_plug Ks (AsArrayLty k ty w (AsSliceLty k ty (SliceLty (OfTy ty))))) in
    let lt' := AsSliceLty n ty (pctx_plug Ks (SliceLty (OfTy ty))) in
    0 < k → pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt] (Seq Skip Skip) (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[a], post -[a]).
  Proof.
    intros lt lt' Hk HKs Alv.
    apply (type_change_vplace_view_ctx _ _ _ _ K lt lt' +[] +[] -[] (λ _, True) (λ _ _, True) True).
    - intros ?. apply typed_instr_of_ghost2. by eapply ghost_vplace_asslice_asarray_to_subslice.
    - intros _. split_and!.
      + exact Alv.
      + done.
      + apply lty_num_receipts_le_of_eq, lty_num_receipts_asslice_concats. by intros.
      + intros ? ?. apply lty_wf_to_all=> s. apply (lty_wfg_concats_conv (PAsSlice n ty Ks)); [done|].
        intros s'. apply lty_wfg_asarray_slice.
      + by iIntros.
      + intros xl y Hq HP Hy. subst lt lt'. apply (lty_vin_plug (PAsSlice n ty Ks)) in Hy as (Hvk & Hvh & Hfe).
        split; [done|]. apply (lty_vin_plug (PAsSlice n ty Ks)).
        split_and!; [done| |erewrite (pctx_feq_fold (PAsSlice n ty Ks)); [exact Hfe|done]].
        done.
      + by iIntros.
      + intros post [a []] mask π Hpost. split; [done|]. by intros _.
  Qed.


  (** ** Slice places at a slice-typed hole

      The sub-slice at the hole of [Ks] (concatenation steps) in the slice place at the hole of
      [K] (of a slice type): in [Uniq κ] mode if it is the whole referent of a unique borrow (as
      [uniq_hole_conv_slice]), in [Owned] mode otherwise (the tail of a struct, the pointee of an
      owned pointer, [concats_bconv]). *)
  Lemma vhole_conv_concats_rfn {𝔄 𝔅 ℭl} `{!Sized 𝔄} (K: pctx (sliceₛ 𝔄) 𝔅)
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (X X': lty (sliceₛ 𝔄))
      (Q: plist (~~) ℭl → Prop) (P: list (~~𝔄) → plist (~~) ℭl → Prop) (R: Prop) :
    pctx_concats Ks → lty_sshape X → lty_sshape X' →
    lty_fold X' = lty_fold X → pat_blk_lfts (lty_pat X') = [] → lty_vxeq X X' →
    (∀ xl xs ζm q, Q xl → P (pctx_get Ks xs) xl →
      rfn_conv (lty_rfn (pctx_plug Ks X) xs ζm q) (lty_rfn (pctx_plug Ks X') xs ζm q)) →
    (∀ xl, Q xl → ∀ bk iv E m ζm ys q tπ d g tid l, P ys xl →
      ltype_obownb bk false false false iv X m (lty_pat X) (lty_rfn X ys ζm q) tπ d g tid l ={E}=∗
      ⌜R⌝ ∗ ltype_obownb bk false false false iv X' m (lty_pat X') (lty_rfn X' ys ζm q) tπ d g tid l) →
    vhole_conv K (pctx_plug Ks X) (pctx_plug Ks X') Q (λ y xl, P (pctx_get Ks y) xl) R.
  Proof.
    intros HKs HX HX' Hf Hp Hx Hr Hc. split.
    - intros κ _. apply (uniq_hole_conv_slice_rfn κ Ks X X');
        [done|done|done|done|rewrite Hp; apply list_subseteq_nil|done|].
      intros xl Hq E ζm ys q tπ d g tid l _ Hy. by apply (Hc xl Hq [] false E 0).
    - intros _. split_and!; [by apply lty_sshape_fatb, lty_sshape_concats..|by apply (lty_vxeq_plug_concats Ks X X')|].
      intros xl Hq bk E m ζm y q tπ d g tid l Hy.
      exact (concats_bconv Ks X X' (λ ys, P ys xl) R m E ζm HKs HX HX'
        (λ ys q tπ d g tid l HPy, Hc xl Hq bk _ E m ζm ys q tπ d g tid l HPy) y q tπ d g tid l Hy).
  Qed.

  Lemma vhole_conv_concats {𝔄 𝔅 ℭl} `{!Sized 𝔄} (K: pctx (sliceₛ 𝔄) 𝔅)
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (X X': lty (sliceₛ 𝔄))
      (Q: plist (~~) ℭl → Prop) (P: list (~~𝔄) → plist (~~) ℭl → Prop) (R: Prop) :
    pctx_concats Ks → lty_sshape X → lty_sshape X' →
    lty_fold X' = lty_fold X → pat_blk_lfts (lty_pat X') = [] → lty_vxeq X X' →
    (∀ xl ys ζm q, Q xl → P ys xl → lty_rfn X' ys ζm q = lty_rfn X ys ζm q) →
    (∀ xl, Q xl → ∀ bk iv E m ζm ys q tπ d g tid l, P ys xl →
      ltype_obownb bk false false false iv X m (lty_pat X) (lty_rfn X ys ζm q) tπ d g tid l ={E}=∗
      ⌜R⌝ ∗ ltype_obownb bk false false false iv X' m (lty_pat X') (lty_rfn X' ys ζm q) tπ d g tid l) →
    vhole_conv K (pctx_plug Ks X) (pctx_plug Ks X') Q (λ y xl, P (pctx_get Ks y) xl) R.
  Proof.
    intros HKs HX HX' Hf Hp Hx Hr. apply vhole_conv_concats_rfn; [done..|].
    intros xl xs ζm q HQ HP. apply rfn_conv_eq. by rewrite !lty_rfn_plug (Hr xl _ _ _ HQ HP).
  Qed.

  (** As [vhole_conv_concats_rfn], for a new slice place whose blocked lifetimes are among those
      of the old one, and whose exclusive bytes may change where no union above the hole sees
      them ([hole_xok]). *)
  Lemma vhole_conv_concats_rfnm {𝔄 𝔅 ℭl} `{!Sized 𝔄} (K: pctx (sliceₛ 𝔄) 𝔅)
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (X X': lty (sliceₛ 𝔄))
      (Q: plist (~~) ℭl → Prop) (P: list (~~𝔄) → plist (~~) ℭl → Prop) (R: Prop) :
    pctx_concats Ks → lty_sshape X → lty_sshape X' →
    lty_fold X' = lty_fold X → pat_blk_lfts (lty_pat X') ⊆ pat_blk_lfts (lty_pat X) →
    (pctx_uend K = None → hole_xok K (pctx_plug Ks X) (pctx_plug Ks X') (λ y y', y' = y)) →
    (∀ xl xs ζm q, Q xl → P (pctx_get Ks xs) xl →
      rfn_conv (lty_rfn (pctx_plug Ks X) xs ζm q) (lty_rfn (pctx_plug Ks X') xs ζm q)) →
    (∀ xl, Q xl → ∀ bk iv E m ζm ys q tπ d g tid l, P ys xl →
      ltype_obownb bk false false false iv X m (lty_pat X) (lty_rfn X ys ζm q) tπ d g tid l ={E}=∗
      ⌜R⌝ ∗ ltype_obownb bk false false false iv X' m (lty_pat X') (lty_rfn X' ys ζm q) tπ d g tid l) →
    vhole_convm K (pctx_plug Ks X) (pctx_plug Ks X') Q (λ y _ _ xl, P (pctx_get Ks y) xl) R.
  Proof.
    intros HKs HX HX' Hf Hp Hx Hr Hc. split.
    - intros κ _. apply (uniq_hole_conv_slice_rfn κ Ks X X'); [done..|].
      intros xl Hq E ζm ys q tπ d g tid l _ Hy. by apply (Hc xl Hq [] false E 0).
    - intros Hu. split_and!; [by apply lty_sshape_fatb, lty_sshape_concats..|by apply Hx|].
      iIntros (xl Hq bk E m ζm y q tπ d g tid l _ Hy _ _) "_ H".
      iApply (concats_bconv Ks X X' (λ ys, P ys xl) R m E ζm HKs HX HX'
        (λ ys q tπ d g tid l HPy, Hc xl Hq bk _ E m ζm ys q tπ d g tid l HPy) y q tπ d g tid l Hy with "H").
  Qed.

  (** Rules 2–5 at a slice-typed hole of any context [K] below no shared reference that is not
      a part of a slice place ([pctx_hnsl K]): the whole referent of a unique borrow of a slice
      ([p ◁ₗ{κ} …], or nested, [pctx_uend K = Some κ]), the tail of a struct with a slice tail,
      the pointee of a [Box<[T]>]. The slice places are uniform, of any element place type
      [lte] without blocked leaves ([pat_blk_lfts], so that the refinements of the elements do
      not depend on their paths); the splits also need elements without receipts ([lty_ncol]:
      the parts hold the receipts of the columns twice). *)
  Lemma ghost_vplace_slice_split_path_elem {𝔄 𝔅} `{!Sized 𝔄} E L p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (lte: lty 𝔄) pi :
    let lt := pctx_plug Ks (SliceLty lte) in
    let lt' := pctx_plug Ks (ConcatLty (SliceLty lte) (SliceLty lte) (VariableLength pi)) in
    pat_blk_lfts (lty_pat lte) = [] → (∀ e mm, lty_ncol lte e mm = 0) →
    pctx_hnsl K → pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[pi ◁ᵥ int_ty usize] (pctx_plug K lt') +[] 2
      (λ post '-[a; i], λ mask π,
        Z.to_nat i ≤ length (pctx_get Ks (pctx_get K a.1)) ∧
        (px_len (VariableLength pi) 0 = Z.to_nat i → post -[a] mask π)).
  Proof.
    intros lt lt' Hb Hn Hh HKs Alv. eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole E L p K lt lt' +[pi ◁ᵥ int_ty usize] +[] -[]
      (λ xl, px_ok (VariableLength pi) ∧ px_len (VariableLength pi) 0 = Z.to_nat (phd xl))
      (λ y xl, Z.to_nat (phd xl) ≤ length (pctx_get Ks y)) True)].
    - intros post [a [i []]] mask π [Hi Hpost]. split; [done|]. intros [_ Hl]. by apply Hpost.
    - done.
    - by apply lty_fold_plug_eq'.
    - apply lty_num_receipts_le_of_eq, lty_num_receipts_concats. fun_ext=> e. fun_ext=> mm. by rewrite /= Hn.
    - apply (lty_blk_ok_plug_nil _ _ _ Ks); [by apply (pctx_concats_noshr Ks)|by apply pat_blk_concat_slice_elem].
    - done.
    - intros xl [Hok _]. apply lty_wf_to_all=> s. apply lty_wfg_concats_conv; [done|]. intros s'. apply lty_wfg_slice_split_elem; [done|exact (px_ok_closed _ Hok)].
    - intros. by rewrite /lt /lt' !lty_rfn_plug lty_rfn_concat_slice_elem.
    - iIntros (tid [i []]) "[Ti _]". iDestruct (tctx_val_elim with "Ti") as (v Hpv w d [-> Hw]) "_".
      apply int_ty_val_inv in Hw as [-> Hr]. iPureIntro. split; [by exists i|].
      by rewrite /px_len Hpv.
    - apply (vhole_conv_concats K Ks _ _ _ (λ ys (xl: plist (~~) [intₛ usize]), Z.to_nat (phd xl) ≤ length ys));
        [done|done|done|done|by apply pat_blk_concat_slice_elem|first [vxeq_solve | (apply lty_vxeq_concat_slice; [done|by intros]) | (apply lty_vxeq_sym, lty_vxeq_concat_slice; [done|by intros])]| |].
      + intros. by apply lty_rfn_concat_slice_elem.
      + intros xl [Hok Hl] ? ? E' ? ζm ys q tπ d g tid l Hy. apply slice_split_elem_bconv; [done|]. split; [done|].
        by rewrite (px_len_var _ _ 0) Hl.
    - by iIntros.
  Qed.

  Lemma type_vplace_slice_split_path_elem_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoRes K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (lte: lty 𝔄) pi :
    let lt := pctx_plug Ks (SliceLty lte) in
    let lt' := pctx_plug Ks (ConcatLty (SliceLty lte) (SliceLty lte) (VariableLength pi)) in
    pat_blk_lfts (lty_pat lte) = [] → (∀ e mm, lty_ncol lte e mm = 0) →
    pctx_hnsl K → pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt; pi ◁ᵥ int_ty usize] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[a; i], λ mask π,
        Z.to_nat i ≤ length (pctx_get Ks (pctx_get K a.1)) ∧
        (px_len (VariableLength pi) 0 = Z.to_nat i → post -[a] mask π)).
  Proof.
    intros lt lt' Hb Hn Hh HKs Alv. apply (type_change_vplace_view_ctx _ _ _ _ K lt lt' +[pi ◁ᵥ int_ty usize] +[] -[] (λ xl, px_ok (VariableLength pi) ∧ px_len (VariableLength pi) 0 = Z.to_nat (phd xl)) (λ y xl, Z.to_nat (phd xl) ≤ length (pctx_get Ks y)) True).
    - intros ?. apply typed_instr_of_ghost2. by eapply ghost_vplace_slice_split_path_elem.
    - intros _. split_and!.
      + exact Alv.
      + { by apply lty_fold_plug_eq'. }
      + { apply lty_num_receipts_le_of_eq, lty_num_receipts_concats. fun_ext=> e. fun_ext=> mm. by rewrite /= Hn. }
      + { intros xl [Hok _]. apply lty_wf_to_all=> s. apply lty_wfg_concats_conv; [done|]. intros s'. apply lty_wfg_slice_split_elem; [done|exact (px_ok_closed _ Hok)]. }
      + { iIntros (tid [i []]) "[Ti _]". iDestruct (tctx_val_elim with "Ti") as (v Hpv w d [-> Hw]) "_".
        apply int_ty_val_inv in Hw as [-> Hr]. iPureIntro. split; [by exists i|].
        by rewrite /px_len Hpv. }
      + intros xl y Hq HP Hy. subst lt lt'. apply (lty_vin_plug Ks) in Hy as (Hk & Hvh & Hfe).
        split; [done|]. apply (lty_vin_plug Ks). split_and!; [done| |erewrite (pctx_feq_fold Ks); [exact Hfe|done]].
        destruct Hq as [Hok Hl]; apply lty_vin_slice_concat_elem; [done|by rewrite (px_len_var _ _ 0) Hl|done].
      + { by iIntros. }
      + { intros post [a [i []]] mask π [Hi Hpost]. split; [done|]. intros [_ Hl]. by apply Hpost. }
  Qed.

  Lemma ghost_vplace_slice_split_const_elem {𝔄 𝔅} `{!Sized 𝔄} E L p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (lte: lty 𝔄) k :
    let lt := pctx_plug Ks (SliceLty lte) in
    let lt' := pctx_plug Ks (ConcatLty (SliceLty lte) (SliceLty lte) (ConstLength k)) in
    pat_blk_lfts (lty_pat lte) = [] → (∀ e mm, lty_ncol lte e mm = 0) →
    pctx_hnsl K → pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[] (pctx_plug K lt') +[] 2
      (λ post '-[a], λ mask π, k ≤ length (pctx_get Ks (pctx_get K a.1)) ∧ post -[a] mask π).
  Proof.
    intros lt lt' Hb Hn Hh HKs Alv. eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole E L p K lt lt' +[] +[] -[] (λ _, True)
      (λ y _, k ≤ length (pctx_get Ks y)) True)].
    - intros post [a []] mask π [Hk Hpost]. split; [done|]. by intros _.
    - done.
    - by apply lty_fold_plug_eq'.
    - apply lty_num_receipts_le_of_eq, lty_num_receipts_concats. fun_ext=> e. fun_ext=> mm. by rewrite /= Hn.
    - apply (lty_blk_ok_plug_nil _ _ _ Ks); [by apply (pctx_concats_noshr Ks)|by apply pat_blk_concat_slice_elem].
    - done.
    - intros ? ?. apply lty_wf_to_all=> s. apply lty_wfg_concats_conv; [done|]. intros s'. by apply lty_wfg_slice_split_elem.
    - intros. by rewrite /lt /lt' !lty_rfn_plug lty_rfn_concat_slice_elem.
    - by iIntros.
    - apply (vhole_conv_concats K Ks _ _ _ (λ ys (_: plist (~~) []), k ≤ length ys));
        [done|done|done|done|by apply pat_blk_concat_slice_elem|first [vxeq_solve | (apply lty_vxeq_concat_slice; [done|by intros]) | (apply lty_vxeq_sym, lty_vxeq_concat_slice; [done|by intros])]| |].
      + intros. by apply lty_rfn_concat_slice_elem.
      + intros xl _ ? ? E' ? ζm ys q tπ d g tid l Hy. by apply slice_split_elem_bconv.
    - by iIntros.
  Qed.

  (** The split at [EndLength k], at a position with the metadata of the slice. *)
  Lemma ghost_vplace_slice_split_end_elem {𝔄 𝔅} `{!Sized 𝔄} E L p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (lte: lty 𝔄) k :
    let lt := pctx_plug Ks (SliceLty lte) in
    let lt' := pctx_plug Ks (ConcatLty (SliceLty lte) (SliceLty lte) (EndLength k)) in
    pat_blk_lfts (lty_pat lte) = [] → (∀ e mm, lty_ncol lte e mm = 0) →
    pctx_hnsl K → pctx_concats Ks → wp_meta (pctx_pos K) = true →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[] (pctx_plug K lt') +[] 2
      (λ post '-[a], λ mask π, k ≤ length (pctx_get Ks (pctx_get K a.1)) ∧ post -[a] mask π).
  Proof.
    intros lt lt' Hb Hn Hh HKs Hm Alv. eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole E L p K lt lt' +[] +[] -[] (λ _, True)
      (λ y _, k ≤ length (pctx_get Ks y)) True)].
    - intros post [a []] mask π [Hk Hpost]. split; [done|]. by intros _.
    - done.
    - by apply lty_fold_plug_eq'.
    - apply lty_num_receipts_le_of_eq, lty_num_receipts_concats. fun_ext=> e. fun_ext=> mm. by rewrite /= Hn.
    - apply (lty_blk_ok_plug_nil _ _ _ Ks); [by apply (pctx_concats_noshr Ks)|by apply pat_blk_concat_slice_elem].
    - done.
    - intros ? ?. rewrite /lty_wf_to /lty_wf_at /lt /lt'=> Hw.
      eapply (lty_wfg_plug_change Ks _ (SliceLty lte)); [done|exact Hw|].
      apply lty_wfg_slice_split_end_elem; [by rewrite pctx_concats_meta|exact (lty_wfg_plug Ks _ _ Hw)].
    - intros. by rewrite /lt /lt' !lty_rfn_plug lty_rfn_concat_slice_elem.
    - by iIntros.
    - apply (vhole_conv_concats K Ks _ _ _ (λ ys (_: plist (~~) []), k ≤ length ys));
        [done|done|done|done|by apply pat_blk_concat_slice_elem|first [vxeq_solve | (apply lty_vxeq_concat_slice; [done|by intros]) | (apply lty_vxeq_sym, lty_vxeq_concat_slice; [done|by intros])]| |].
      + intros. by apply lty_rfn_concat_slice_elem.
      + intros xl _ ? ? E' ? ζm ys q tπ d g tid l Hy. apply slice_split_elem_bconv; [done|].
        split; [done|]. rewrite px_len_end //. lia.
    - by iIntros.
  Qed.

  Lemma type_vplace_slice_split_const_elem_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoRes K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (lte: lty 𝔄) k :
    let lt := pctx_plug Ks (SliceLty lte) in
    let lt' := pctx_plug Ks (ConcatLty (SliceLty lte) (SliceLty lte) (ConstLength k)) in
    pat_blk_lfts (lty_pat lte) = [] → (∀ e mm, lty_ncol lte e mm = 0) →
    pctx_hnsl K → pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt] (Seq Skip Skip) (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[a], λ mask π, k ≤ length (pctx_get Ks (pctx_get K a.1)) ∧ post -[a] mask π).
  Proof.
    intros lt lt' Hb Hn Hh HKs Alv. apply (type_change_vplace_view_ctx _ _ _ _ K lt lt' +[] +[] -[] (λ _, True) (λ y _, k ≤ length (pctx_get Ks y)) True).
    - intros ?. apply typed_instr_of_ghost2. by eapply ghost_vplace_slice_split_const_elem.
    - intros _. split_and!.
      + exact Alv.
      + { by apply lty_fold_plug_eq'. }
      + { apply lty_num_receipts_le_of_eq, lty_num_receipts_concats. fun_ext=> e. fun_ext=> mm. by rewrite /= Hn. }
      + { intros ? ?. apply lty_wf_to_all=> s. apply lty_wfg_concats_conv; [done|]. intros s'. by apply lty_wfg_slice_split_elem. }
      + { by iIntros. }
      + intros xl y Hq HP Hy. subst lt lt'. apply (lty_vin_plug Ks) in Hy as (Hk & Hvh & Hfe).
        split; [done|]. apply (lty_vin_plug Ks). split_and!; [done| |erewrite (pctx_feq_fold Ks); [exact Hfe|done]].
        apply lty_vin_slice_concat_elem; simpl; done.
      + { by iIntros. }
      + { intros post [a []] mask π [Hk Hpost]. split; [done|]. by intros _. }
  Qed.

  Lemma ghost_vplace_slice_join_path_elem {𝔄 𝔅} `{!Sized 𝔄} E L p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (lte: lty 𝔄) pi :
    let lt := pctx_plug Ks (ConcatLty (SliceLty lte) (SliceLty lte) (VariableLength pi)) in
    let lt' := pctx_plug Ks (SliceLty lte) in
    pat_blk_lfts (lty_pat lte) = [] →
    pctx_hnsl K → pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[] (pctx_plug K lt') +[pi ◁ᵥ int_ty usize] 2
      (λ post '-[a], post -[a; Z.of_nat (px_len (VariableLength pi) 0)]).
  Proof.
    intros lt lt' Hb Hh HKs Alv. eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole E L p K lt lt' +[] +[pi ◁ᵥ int_ty usize]
      -[Z.of_nat (px_len (VariableLength pi) 0)] (λ _, True) (λ _ _, True) (px_ok (VariableLength pi)))].
    - intros post [a []] mask π Hpost. split; [done|]. by intros _.
    - done.
    - by apply lty_fold_plug_eq'.
    - apply lty_num_receipts_plug_le=> e mm /=. lia.
    - apply (lty_blk_ok_plug_nil _ _ _ Ks); [by apply (pctx_concats_noshr Ks)|by apply pat_blk_slice_elem].
    - done.
    - intros ? ?. apply lty_wf_to_all=> s. apply lty_wfg_concats_conv; [done|]. intros s'. apply lty_wfg_slice_join_elem.
    - intros. by rewrite /lt /lt' !lty_rfn_plug lty_rfn_concat_slice_elem.
    - by iIntros.
    - apply (vhole_conv_concats K Ks _ _ _ (λ _ (_: plist (~~) []), True));
        [done|done|done|done|by apply pat_blk_slice_elem|first [vxeq_solve | (apply lty_vxeq_concat_slice; [done|by intros]) | (apply lty_vxeq_sym, lty_vxeq_concat_slice; [done|by intros])]| |].
      + intros. symmetry. by apply lty_rfn_concat_slice_elem.
      + intros xl _ ? ? E' ? ζm ys q tπ d g tid l _. by apply slice_join_elem_bconv.
    - intros (z & Hpz & Hr) tid D. iIntros "⧖". iSplit; [|done].
      rewrite /px_len Hpz Z2Nat.id; [|by destruct Hr].
      iApply (tctx_val_intro with "⧖ []"); [done|by apply int_ty_val|done].
  Qed.

  Lemma type_vplace_slice_join_path_elem_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoRes K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (lte: lty 𝔄) pi :
    let lt := pctx_plug Ks (ConcatLty (SliceLty lte) (SliceLty lte) (VariableLength pi)) in
    let lt' := pctx_plug Ks (SliceLty lte) in
    pat_blk_lfts (lty_pat lte) = [] →
    pctx_hnsl K → pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K lt'; pi ◁ᵥ int_ty usize])
      (λ post '-[a], post -[a; Z.of_nat (px_len (VariableLength pi) 0)]).
  Proof.
    intros lt lt' Hb Hh HKs Alv. apply (type_change_vplace_view_ctx _ _ _ _ K lt lt' +[] +[pi ◁ᵥ int_ty usize] -[Z.of_nat (px_len (VariableLength pi) 0)] (λ _, True) (λ _ _, True) (px_ok (VariableLength pi))).
    - intros ?. apply typed_instr_of_ghost2. by eapply ghost_vplace_slice_join_path_elem.
    - intros _. split_and!.
      + exact Alv.
      + { by apply lty_fold_plug_eq'. }
      + { apply lty_num_receipts_plug_le=> e mm /=. lia. }
      + { intros ? ?. apply lty_wf_to_all=> s. apply lty_wfg_concats_conv; [done|]. intros s'. apply lty_wfg_slice_join_elem. }
      + { by iIntros. }
      + intros xl y Hq HP Hy. subst lt lt'. apply (lty_vin_plug Ks) in Hy as (Hk & Hvh & Hfe).
        split; [by destruct Hvh as (? & _)|]. apply (lty_vin_plug Ks). split_and!; [done| |erewrite (pctx_feq_fold Ks); [exact Hfe|done]].
        by eapply lty_vin_concat_slice_elem.
      + { intros (z & Hpz & Hr) tid D. iIntros "⧖". iSplit; [|done].
        rewrite /px_len Hpz Z2Nat.id; [|by destruct Hr].
        iApply (tctx_val_intro with "⧖ []"); [done|by apply int_ty_val|done]. }
      + { intros post [a []] mask π Hpost. split; [done|]. by intros _. }
  Qed.

  (** The join of a split at any length. *)
  Lemma ghost_vplace_slice_join_len_elem {𝔄 𝔅} `{!Sized 𝔄} E L p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (lte: lty 𝔄) px :
    let lt := pctx_plug Ks (ConcatLty (SliceLty lte) (SliceLty lte) px) in
    let lt' := pctx_plug Ks (SliceLty lte) in
    pat_blk_lfts (lty_pat lte) = [] →
    pctx_hnsl K → pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[] (pctx_plug K lt') +[] 2
      (λ post '-[a], post -[a]).
  Proof.
    intros lt lt' Hb Hh HKs Alv. eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole E L p K lt lt' +[] +[] -[] (λ _, True)
      (λ _ _, True) True)].
    - intros post [a []] mask π Hpost. split; [done|]. by intros _.
    - done.
    - by apply lty_fold_plug_eq'.
    - apply lty_num_receipts_plug_le=> e mm /=. lia.
    - apply (lty_blk_ok_plug_nil _ _ _ Ks); [by apply (pctx_concats_noshr Ks)|by apply pat_blk_slice_elem].
    - done.
    - intros ? ?. apply lty_wf_to_all=> s. apply lty_wfg_concats_conv; [done|]. intros s'. apply lty_wfg_slice_join_elem.
    - intros. by rewrite /lt /lt' !lty_rfn_plug lty_rfn_concat_slice_elem.
    - by iIntros.
    - apply (vhole_conv_concats K Ks _ _ _ (λ _ (_: plist (~~) []), True));
        [done|done|done|done|by apply pat_blk_slice_elem|first [vxeq_solve | (apply lty_vxeq_concat_slice; [done|by intros]) | (apply lty_vxeq_sym, lty_vxeq_concat_slice; [done|by intros])]| |].
      + intros. symmetry. by apply lty_rfn_concat_slice_elem.
      + intros xl _ ? ? E' ? ζm ys q tπ d g tid l _. iIntros "H".
        iMod (slice_join_elem_bconv with "H") as "[_ $]"; [done|]. done.
    - by iIntros.
  Qed.

  Lemma ghost_vplace_slice_join_const_elem {𝔄 𝔅} `{!Sized 𝔄} E L p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (lte: lty 𝔄) k :
    let lt := pctx_plug Ks (ConcatLty (SliceLty lte) (SliceLty lte) (ConstLength k)) in
    let lt' := pctx_plug Ks (SliceLty lte) in
    pat_blk_lfts (lty_pat lte) = [] →
    pctx_hnsl K → pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[] (pctx_plug K lt') +[] 2
      (λ post '-[a], post -[a]).
  Proof. intros. by apply ghost_vplace_slice_join_len_elem. Qed.

  Lemma type_vplace_slice_join_const_elem_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoRes K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (lte: lty 𝔄) k :
    let lt := pctx_plug Ks (ConcatLty (SliceLty lte) (SliceLty lte) (ConstLength k)) in
    let lt' := pctx_plug Ks (SliceLty lte) in
    pat_blk_lfts (lty_pat lte) = [] →
    pctx_hnsl K → pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt] (Seq Skip Skip) (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[a], post -[a]).
  Proof.
    intros lt lt' Hb Hh HKs Alv. apply (type_change_vplace_view_ctx _ _ _ _ K lt lt' +[] +[] -[] (λ _, True) (λ _ _, True) True).
    - intros ?. apply typed_instr_of_ghost2. by eapply ghost_vplace_slice_join_const_elem.
    - intros _. split_and!.
      + exact Alv.
      + { by apply lty_fold_plug_eq'. }
      + { apply lty_num_receipts_plug_le=> e mm /=. lia. }
      + { intros ? ?. apply lty_wf_to_all=> s. apply lty_wfg_concats_conv; [done|]. intros s'. apply lty_wfg_slice_join_elem. }
      + { by iIntros. }
      + intros xl y Hq HP Hy. subst lt lt'. apply (lty_vin_plug Ks) in Hy as (Hk & Hvh & Hfe).
        split; [done|]. apply (lty_vin_plug Ks). split_and!; [done| |erewrite (pctx_feq_fold Ks); [exact Hfe|done]].
        by eapply lty_vin_concat_slice_elem.
      + { by iIntros. }
      + { intros post [a []] mask π Hpost. split; [done|]. by intros _. }
  Qed.

  (** The split of a slice before its last [k] elements ([EndLength k]), at a position with the
      metadata of the slice ([wp_meta]), and its join. *)
  Lemma type_vplace_slice_split_end_elem_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoRes K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (lte: lty 𝔄) k :
    let lt := pctx_plug Ks (SliceLty lte) in
    let lt' := pctx_plug Ks (ConcatLty (SliceLty lte) (SliceLty lte) (EndLength k)) in
    pat_blk_lfts (lty_pat lte) = [] → (∀ e mm, lty_ncol lte e mm = 0) →
    pctx_hnsl K → pctx_concats Ks → wp_meta (pctx_pos K) = true →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt] (Seq Skip Skip) (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[a], λ mask π, k ≤ length (pctx_get Ks (pctx_get K a.1)) ∧ post -[a] mask π).
  Proof.
    intros lt lt' Hb Hn Hh HKs Hm Alv. apply (type_change_vplace_view_ctx _ _ _ _ K lt lt' +[] +[] -[] (λ _, True) (λ y _, k ≤ length (pctx_get Ks y)) True).
    - intros ?. apply typed_instr_of_ghost2. by eapply ghost_vplace_slice_split_end_elem.
    - intros _. split_and!.
      + exact Alv.
      + { by apply lty_fold_plug_eq'. }
      + { apply lty_num_receipts_le_of_eq, lty_num_receipts_concats. fun_ext=> e. fun_ext=> mm. by rewrite /= Hn. }
      + { intros ? ?. rewrite /lty_wf_to /lty_wf_at /lt /lt'=> Hw.
          eapply (lty_wfg_plug_change Ks _ (SliceLty lte)); [done|exact Hw|].
          apply lty_wfg_slice_split_end_elem; [by rewrite pctx_concats_meta|exact (lty_wfg_plug Ks _ _ Hw)]. }
      + { by iIntros. }
      + intros xl y Hq HP Hy. subst lt lt'. apply (lty_vin_plug Ks) in Hy as (Hk & Hvh & Hfe).
        split; [done|]. apply (lty_vin_plug Ks). split_and!; [done| |erewrite (pctx_feq_fold Ks); [exact Hfe|done]].
        apply lty_vin_slice_concat_elem; [done| |done]. rewrite px_len_end //. lia.
      + { by iIntros. }
      + { intros post [a []] mask π [Hk Hpost]. split; [done|]. by intros _. }
  Qed.

  Lemma type_vplace_slice_join_end_elem_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoRes K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (lte: lty 𝔄) k :
    let lt := pctx_plug Ks (ConcatLty (SliceLty lte) (SliceLty lte) (EndLength k)) in
    let lt' := pctx_plug Ks (SliceLty lte) in
    pat_blk_lfts (lty_pat lte) = [] →
    pctx_hnsl K → pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt] (Seq Skip Skip) (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[a], post -[a]).
  Proof.
    intros lt lt' Hb Hh HKs Alv. apply (type_change_vplace_view_ctx _ _ _ _ K lt lt' +[] +[] -[] (λ _, True) (λ _ _, True) True).
    - intros ?. apply typed_instr_of_ghost2. by eapply ghost_vplace_slice_join_len_elem.
    - intros _. split_and!.
      + exact Alv.
      + { by apply lty_fold_plug_eq'. }
      + { apply lty_num_receipts_plug_le=> e mm /=. lia. }
      + { intros ? ?. apply lty_wf_to_all=> s. apply lty_wfg_concats_conv; [done|]. intros s'. apply lty_wfg_slice_join_elem. }
      + { by iIntros. }
      + intros xl y Hq HP Hy. subst lt lt'. apply (lty_vin_plug Ks) in Hy as (Hk & Hvh & Hfe).
        split; [done|]. apply (lty_vin_plug Ks). split_and!; [done| |erewrite (pctx_feq_fold Ks); [exact Hfe|done]].
        by eapply lty_vin_concat_slice_elem.
      + { by iIntros. }
      + { intros post [a []] mask π Hpost. split; [done|]. by intros _. }
  Qed.

  (** The same at folded elements ([lte = OfTy ty]). *)
  Lemma ghost_vplace_slice_split_path {𝔄 𝔅} `{!Sized 𝔄} E L p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) pi :
    let lt := pctx_plug Ks (SliceLty (OfTy ty)) in
    let lt' := pctx_plug Ks (ConcatLty (SliceLty (OfTy ty)) (SliceLty (OfTy ty)) (VariableLength pi)) in
    pctx_hnsl K → pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[pi ◁ᵥ int_ty usize] (pctx_plug K lt') +[] 2
      (λ post '-[a; i], λ mask π,
        Z.to_nat i ≤ length (pctx_get Ks (pctx_get K a.1)) ∧
        (px_len (VariableLength pi) 0 = Z.to_nat i → post -[a] mask π)).
  Proof. intros. apply (ghost_vplace_slice_split_path_elem E L p K Ks (OfTy ty) pi); by try intros. Qed.

  Lemma type_vplace_slice_split_path_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoRes K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) pi :
    let lt := pctx_plug Ks (SliceLty (OfTy ty)) in
    let lt' := pctx_plug Ks (ConcatLty (SliceLty (OfTy ty)) (SliceLty (OfTy ty)) (VariableLength pi)) in
    pctx_hnsl K → pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt; pi ◁ᵥ int_ty usize] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[a; i], λ mask π,
        Z.to_nat i ≤ length (pctx_get Ks (pctx_get K a.1)) ∧
        (px_len (VariableLength pi) 0 = Z.to_nat i → post -[a] mask π)).
  Proof. intros. apply (type_vplace_slice_split_path_elem_instr E L I p K Ks (OfTy ty) pi); by try intros. Qed.

  Lemma ghost_vplace_slice_split_const {𝔄 𝔅} `{!Sized 𝔄} E L p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) k :
    let lt := pctx_plug Ks (SliceLty (OfTy ty)) in
    let lt' := pctx_plug Ks (ConcatLty (SliceLty (OfTy ty)) (SliceLty (OfTy ty)) (ConstLength k)) in
    pctx_hnsl K → pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[] (pctx_plug K lt') +[] 2
      (λ post '-[a], λ mask π, k ≤ length (pctx_get Ks (pctx_get K a.1)) ∧ post -[a] mask π).
  Proof. intros. apply (ghost_vplace_slice_split_const_elem E L p K Ks (OfTy ty) k); by try intros. Qed.

  (** The split at [EndLength k], at a position with the metadata of the slice. *)
  Lemma ghost_vplace_slice_split_end {𝔄 𝔅} `{!Sized 𝔄} E L p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) k :
    let lt := pctx_plug Ks (SliceLty (OfTy ty)) in
    let lt' := pctx_plug Ks (ConcatLty (SliceLty (OfTy ty)) (SliceLty (OfTy ty)) (EndLength k)) in
    pctx_hnsl K → pctx_concats Ks → wp_meta (pctx_pos K) = true →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[] (pctx_plug K lt') +[] 2
      (λ post '-[a], λ mask π, k ≤ length (pctx_get Ks (pctx_get K a.1)) ∧ post -[a] mask π).
  Proof. intros. apply (ghost_vplace_slice_split_end_elem E L p K Ks (OfTy ty) k); by try intros. Qed.

  Lemma type_vplace_slice_split_const_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoRes K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) k :
    let lt := pctx_plug Ks (SliceLty (OfTy ty)) in
    let lt' := pctx_plug Ks (ConcatLty (SliceLty (OfTy ty)) (SliceLty (OfTy ty)) (ConstLength k)) in
    pctx_hnsl K → pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt] (Seq Skip Skip) (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[a], λ mask π, k ≤ length (pctx_get Ks (pctx_get K a.1)) ∧ post -[a] mask π).
  Proof. intros. apply (type_vplace_slice_split_const_elem_instr E L I p K Ks (OfTy ty) k); by try intros. Qed.

  Lemma ghost_vplace_slice_join_path {𝔄 𝔅} `{!Sized 𝔄} E L p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) pi :
    let lt := pctx_plug Ks (ConcatLty (SliceLty (OfTy ty)) (SliceLty (OfTy ty)) (VariableLength pi)) in
    let lt' := pctx_plug Ks (SliceLty (OfTy ty)) in
    pctx_hnsl K → pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[] (pctx_plug K lt') +[pi ◁ᵥ int_ty usize] 2
      (λ post '-[a], post -[a; Z.of_nat (px_len (VariableLength pi) 0)]).
  Proof. intros. apply (ghost_vplace_slice_join_path_elem E L p K Ks (OfTy ty) pi); by try intros. Qed.

  Lemma type_vplace_slice_join_path_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoRes K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) pi :
    let lt := pctx_plug Ks (ConcatLty (SliceLty (OfTy ty)) (SliceLty (OfTy ty)) (VariableLength pi)) in
    let lt' := pctx_plug Ks (SliceLty (OfTy ty)) in
    pctx_hnsl K → pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K lt'; pi ◁ᵥ int_ty usize])
      (λ post '-[a], post -[a; Z.of_nat (px_len (VariableLength pi) 0)]).
  Proof. intros. apply (type_vplace_slice_join_path_elem_instr E L I p K Ks (OfTy ty) pi); by try intros. Qed.

  (** The join of a split at any length. *)
  Lemma ghost_vplace_slice_join_len {𝔄 𝔅} `{!Sized 𝔄} E L p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) px :
    let lt := pctx_plug Ks (ConcatLty (SliceLty (OfTy ty)) (SliceLty (OfTy ty)) px) in
    let lt' := pctx_plug Ks (SliceLty (OfTy ty)) in
    pctx_hnsl K → pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[] (pctx_plug K lt') +[] 2
      (λ post '-[a], post -[a]).
  Proof. intros. apply (ghost_vplace_slice_join_len_elem E L p K Ks (OfTy ty) px); by try intros. Qed.

  Lemma ghost_vplace_slice_join_const {𝔄 𝔅} `{!Sized 𝔄} E L p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) k :
    let lt := pctx_plug Ks (ConcatLty (SliceLty (OfTy ty)) (SliceLty (OfTy ty)) (ConstLength k)) in
    let lt' := pctx_plug Ks (SliceLty (OfTy ty)) in
    pctx_hnsl K → pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[] (pctx_plug K lt') +[] 2
      (λ post '-[a], post -[a]).
  Proof. intros. apply (ghost_vplace_slice_join_const_elem E L p K Ks (OfTy ty) k); by try intros. Qed.

  Lemma type_vplace_slice_join_const_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoRes K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) k :
    let lt := pctx_plug Ks (ConcatLty (SliceLty (OfTy ty)) (SliceLty (OfTy ty)) (ConstLength k)) in
    let lt' := pctx_plug Ks (SliceLty (OfTy ty)) in
    pctx_hnsl K → pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt] (Seq Skip Skip) (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[a], post -[a]).
  Proof. intros. apply (type_vplace_slice_join_const_elem_instr E L I p K Ks (OfTy ty) k); by try intros. Qed.

  (** The split of a slice before its last [k] elements ([EndLength k]), at a position with the
      metadata of the slice ([wp_meta]), and its join. *)
  Lemma type_vplace_slice_split_end_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoRes K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) k :
    let lt := pctx_plug Ks (SliceLty (OfTy ty)) in
    let lt' := pctx_plug Ks (ConcatLty (SliceLty (OfTy ty)) (SliceLty (OfTy ty)) (EndLength k)) in
    pctx_hnsl K → pctx_concats Ks → wp_meta (pctx_pos K) = true →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt] (Seq Skip Skip) (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[a], λ mask π, k ≤ length (pctx_get Ks (pctx_get K a.1)) ∧ post -[a] mask π).
  Proof. intros. apply (type_vplace_slice_split_end_elem_instr E L I p K Ks (OfTy ty) k); by try intros. Qed.

  Lemma type_vplace_slice_join_end_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoRes K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) k :
    let lt := pctx_plug Ks (ConcatLty (SliceLty (OfTy ty)) (SliceLty (OfTy ty)) (EndLength k)) in
    let lt' := pctx_plug Ks (SliceLty (OfTy ty)) in
    pctx_hnsl K → pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt] (Seq Skip Skip) (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[a], post -[a]).
  Proof. intros. apply (type_vplace_slice_join_end_elem_instr E L I p K Ks (OfTy ty) k); by try intros. Qed.

  Lemma ghost_vplace_slice_subslice_to_array {𝔄 𝔅} `{!Sized 𝔄} E L p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) k :
    let lt := pctx_plug Ks (SliceLty (OfTy ty)) in
    let lt' := pctx_plug Ks (ArrayLty k (OfTy ty)) in
    pctx_hnsl K → pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[] (pctx_plug K lt') +[] 2
      (λ post '-[a], λ mask π, length (pctx_get Ks (pctx_get K a.1)) = k ∧ post -[a] mask π).
  Proof.
    intros lt lt' Hh HKs Alv. eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole E L p K lt lt' +[] +[] -[] (λ _, True)
      (λ y _, length (pctx_get Ks y) = k) True)].
    - intros post [a []] mask π [Hk Hpost]. split; [done|]. by intros _.
    - done.
    - by apply lty_fold_plug_eq'.
    - apply lty_num_receipts_le_of_eq, lty_num_receipts_concats. fun_ext=> e. fun_ext=> mm. by rewrite /= Nat.mul_0_r.
    - apply (lty_blk_ok_plug_nil _ _ _ Ks); [by apply (pctx_concats_noshr Ks)|by induction k].
    - done.
    - intros ? ?. apply lty_wf_to_all=> s. apply lty_wfg_concats_conv; [done|]. intros s'. apply lty_wfg_slice_to_array.
    - intros. by rewrite /lt /lt' !lty_rfn_plug lty_rfn_array_ofty.
    - by iIntros.
    - apply (vhole_conv_concats K Ks _ _ _ (λ ys (_: plist (~~) []), length ys = k));
        [done|done|done|done|apply pat_blk_array_ofty|first [vxeq_solve | (apply lty_vxeq_concat_slice; [done|by intros]) | (apply lty_vxeq_sym, lty_vxeq_concat_slice; [done|by intros])]| |].
      + intros. apply lty_rfn_array_ofty.
      + intros xl _ ? ? E' ? ζm ys q tπ d g tid l Hy. by apply (slice_to_array_bconv false).
    - by iIntros.
  Qed.

  Lemma type_vplace_slice_subslice_to_array_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoRes K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) k :
    let lt := pctx_plug Ks (SliceLty (OfTy ty)) in
    let lt' := pctx_plug Ks (ArrayLty k (OfTy ty)) in
    pctx_hnsl K → pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt] (Seq Skip Skip) (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[a], λ mask π, length (pctx_get Ks (pctx_get K a.1)) = k ∧ post -[a] mask π).
  Proof.
    intros lt lt' Hh HKs Alv. apply (type_change_vplace_view_ctx _ _ _ _ K lt lt' +[] +[] -[] (λ _, True) (λ y _, length (pctx_get Ks y) = k) True).
    - intros ?. apply typed_instr_of_ghost2. by eapply ghost_vplace_slice_subslice_to_array.
    - intros _. split_and!.
      + exact Alv.
      + { by apply lty_fold_plug_eq'. }
      + { apply lty_num_receipts_le_of_eq, lty_num_receipts_concats. fun_ext=> e. fun_ext=> mm. by rewrite /= Nat.mul_0_r. }
      + { intros ? ?. apply lty_wf_to_all=> s. apply lty_wfg_concats_conv; [done|]. intros s'. apply lty_wfg_slice_to_array. }
      + { by iIntros. }
      + intros xl y Hq HP Hy. subst lt lt'. apply (lty_vin_plug Ks) in Hy as (Hk & Hvh & Hfe).
        split; [done|]. apply (lty_vin_plug Ks). split_and!; [done| |erewrite (pctx_feq_fold Ks); [exact Hfe|done]].
        split; [done|]; by apply Forall_true.
      + { by iIntros. }
      + { intros post [a []] mask π [Hk Hpost]. split; [done|]. by intros _. }
  Qed.

  Lemma ghost_vplace_slice_array_to_subslice {𝔄 𝔅} `{!Sized 𝔄} E L p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) k :
    let lt := pctx_plug Ks (ArrayLty k (OfTy ty)) in
    let lt' := pctx_plug Ks (SliceLty (OfTy ty)) in
    pctx_hnsl K → pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[] (pctx_plug K lt') +[] 2
      (λ post '-[a], post -[a]).
  Proof.
    intros lt lt' Hh HKs Alv. eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole E L p K lt lt' +[] +[] -[] (λ _, True)
      (λ _ _, True) True)].
    - intros post [a []] mask π Hpost. split; [done|]. by intros _.
    - done.
    - by apply lty_fold_plug_eq'.
    - apply lty_num_receipts_le_of_eq, lty_num_receipts_concats. fun_ext=> e. fun_ext=> mm. by rewrite /= Nat.mul_0_r.
    - apply (lty_blk_ok_plug_nil _ _ _ Ks); [by apply (pctx_concats_noshr Ks)|done].
    - done.
    - intros ? ?. apply lty_wf_to_all=> s. apply lty_wfg_concats_conv; [done|]. intros s'. apply lty_wfg_array_to_slice.
    - intros. by rewrite /lt /lt' !lty_rfn_plug lty_rfn_array_ofty.
    - by iIntros.
    - apply (vhole_conv_concats K Ks _ _ _ (λ _ (_: plist (~~) []), True));
        [done|done|done|done|done|first [vxeq_solve | (apply lty_vxeq_concat_slice; [done|by intros]) | (apply lty_vxeq_sym, lty_vxeq_concat_slice; [done|by intros])]| |].
      + intros. symmetry. apply lty_rfn_array_ofty.
      + intros xl _ ? ? E' ? ζm ys q tπ d g tid l _. by apply (array_to_slice_bconv false).
    - by iIntros.
  Qed.

  Lemma type_vplace_slice_array_to_subslice_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoRes K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) k :
    let lt := pctx_plug Ks (ArrayLty k (OfTy ty)) in
    let lt' := pctx_plug Ks (SliceLty (OfTy ty)) in
    pctx_hnsl K → pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt] (Seq Skip Skip) (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[a], post -[a]).
  Proof.
    intros lt lt' Hh HKs Alv. apply (type_change_vplace_view_ctx _ _ _ _ K lt lt' +[] +[] -[] (λ _, True) (λ _ _, True) True).
    - intros ?. apply typed_instr_of_ghost2. by eapply ghost_vplace_slice_array_to_subslice.
    - intros _. split_and!.
      + exact Alv.
      + { by apply lty_fold_plug_eq'. }
      + { apply lty_num_receipts_le_of_eq, lty_num_receipts_concats. fun_ext=> e. fun_ext=> mm. by rewrite /= Nat.mul_0_r. }
      + { intros ? ?. apply lty_wf_to_all=> s. apply lty_wfg_concats_conv; [done|]. intros s'. apply lty_wfg_array_to_slice. }
      + { by iIntros. }
      + intros xl y Hq HP Hy. subst lt lt'. apply (lty_vin_plug Ks) in Hy as (Hk & Hvh & Hfe).
        split; [done|]. apply (lty_vin_plug Ks). split_and!; [done| |erewrite (pctx_feq_fold Ks); [exact Hfe|done]].
        done.
      + { by iIntros. }
      + { intros post [a []] mask π Hpost. split; [done|]. by intros _. }
  Qed.

  (** A sub-slice of known length of a uniform slice place, as the array place of its elements,
      and back: at any element place type of a uniform slice ([lty_colok]) without blocked
      leaves and receipts. The refinements agree at the length of the array, which both
      directions require. *)
  Lemma ghost_vplace_slice_subslice_to_array_elem {𝔄 𝔅} `{!Sized 𝔄} E L p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (lte: lty 𝔄) k :
    let lt := pctx_plug Ks (SliceLty lte) in
    let lt' := pctx_plug Ks (ArrayLty k lte) in
    lty_colok false lte = true → (∀ e mm, lty_ncol lte e mm = 0) →
    pat_blk_lfts (lty_pat lte) = [] →
    pctx_hnsl K → pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[] (pctx_plug K lt') +[] 2
      (λ post '-[a], λ mask π, length (pctx_get Ks (pctx_get K a.1)) = k ∧ post -[a] mask π).
  Proof.
    intros lt lt' Hc Hn Hb Hh HKs Alv. eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole E L p K lt lt' +[] +[] -[] (λ _, True)
      (λ y _, length (pctx_get Ks y) = k) True)].
    - intros post [a []] mask π [Hk Hpost]. split; [done|]. by intros _.
    - done.
    - by apply lty_fold_plug_eq'.
    - apply lty_num_receipts_le_of_eq, lty_num_receipts_concats. by apply lty_num_receipts_array_slice_elem.
    - apply (lty_blk_ok_plug_nil _ _ _ Ks); [by apply (pctx_concats_noshr Ks)|by apply pat_blk_array_elem].
    - done.
    - intros ? ?. apply lty_wf_to_all=> s. apply lty_wfg_concats_conv; [done|]. intros s'. apply lty_wfg_slice_to_array_elem.
    - intros xl y ζm q _ Hy. rewrite /lt /lt' !lty_rfn_plug. by rewrite lty_rfn_array_slice_elem.
    - by iIntros.
    - apply (vhole_conv_concats K Ks _ _ _ (λ ys (_: plist (~~) []), length ys = k));
        [done|done|done|done|by apply pat_blk_array_elem|apply lty_vxeq_of_xnil; by rewrite ?lty_xexcl_array_elem ?lty_xexcl_slice_elem| |].
      + intros _ ys ζm q _ Hy. by apply lty_rfn_array_slice_elem.
      + intros xl _ ? ? E' ? ζm ys q tπ d g tid l Hy. by apply (slice_to_array_bconv false).
    - by iIntros.
  Qed.

  Lemma type_vplace_slice_subslice_to_array_elem_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoRes K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (lte: lty 𝔄) k :
    let lt := pctx_plug Ks (SliceLty lte) in
    let lt' := pctx_plug Ks (ArrayLty k lte) in
    lty_colok false lte = true → (∀ e mm, lty_ncol lte e mm = 0) →
    pat_blk_lfts (lty_pat lte) = [] →
    pctx_hnsl K → pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt] (Seq Skip Skip) (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[a], λ mask π, length (pctx_get Ks (pctx_get K a.1)) = k ∧ post -[a] mask π).
  Proof.
    intros lt lt' Hc Hn Hb Hh HKs Alv. apply (type_change_vplace_view_ctx _ _ _ _ K lt lt' +[] +[] -[] (λ _, True) (λ y _, length (pctx_get Ks y) = k) True).
    - intros ?. apply typed_instr_of_ghost2. by eapply ghost_vplace_slice_subslice_to_array_elem.
    - intros _. split_and!.
      + exact Alv.
      + { by apply lty_fold_plug_eq'. }
      + { apply lty_num_receipts_le_of_eq, lty_num_receipts_concats. by apply lty_num_receipts_array_slice_elem. }
      + { intros ? ?. apply lty_wf_to_all=> s. apply lty_wfg_concats_conv; [done|]. intros s'. apply lty_wfg_slice_to_array_elem. }
      + { by iIntros. }
      + intros xl y Hq HP Hy. subst lt lt'. apply (lty_vin_plug Ks) in Hy as (Hk & Hvh & Hfe).
        split; [done|]. apply (lty_vin_plug Ks). split_and!; [done| |erewrite (pctx_feq_fold Ks); [exact Hfe|done]].
        by split.
      + { by iIntros. }
      + { intros post [a []] mask π [Hk Hpost]. split; [done|]. by intros _. }
  Qed.

  Lemma ghost_vplace_slice_array_to_subslice_elem {𝔄 𝔅} `{!Sized 𝔄} E L p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (lte: lty 𝔄) k :
    let lt := pctx_plug Ks (ArrayLty k lte) in
    let lt' := pctx_plug Ks (SliceLty lte) in
    lty_colok false lte = true → (∀ e mm, lty_ncol lte e mm = 0) →
    pat_blk_lfts (lty_pat lte) = [] →
    pctx_hnsl K → pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[] (pctx_plug K lt') +[] 2
      (λ post '-[a], λ mask π, length (pctx_get Ks (pctx_get K a.1)) = k ∧ post -[a] mask π).
  Proof.
    intros lt lt' Hc Hn Hb Hh HKs Alv. eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole E L p K lt lt' +[] +[] -[] (λ _, True)
      (λ y _, length (pctx_get Ks y) = k) True)].
    - intros post [a []] mask π [Hk Hpost]. split; [done|]. by intros _.
    - done.
    - by apply lty_fold_plug_eq'.
    - apply lty_num_receipts_le_of_eq, lty_num_receipts_concats. symmetry. by apply lty_num_receipts_array_slice_elem.
    - apply (lty_blk_ok_plug_nil _ _ _ Ks); [by apply (pctx_concats_noshr Ks)|by apply pat_blk_slice_elem].
    - done.
    - intros ? ?. apply lty_wf_to_all=> s. apply lty_wfg_concats_conv; [done|]. intros s'. by apply lty_wfg_array_to_slice_elem.
    - intros xl y ζm q _ Hy. rewrite /lt /lt' !lty_rfn_plug. by rewrite lty_rfn_array_slice_elem.
    - by iIntros.
    - apply (vhole_conv_concats K Ks _ _ _ (λ ys (_: plist (~~) []), length ys = k));
        [done|done|done|done|by apply pat_blk_slice_elem|apply lty_vxeq_of_xnil; by rewrite ?lty_xexcl_array_elem ?lty_xexcl_slice_elem| |].
      + intros _ ys ζm q _ Hy. symmetry. by apply lty_rfn_array_slice_elem.
      + intros xl _ ? ? E' ? ζm ys q tπ d g tid l _. by apply (array_to_slice_bconv false).
    - by iIntros.
  Qed.

  Lemma type_vplace_slice_array_to_subslice_elem_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoRes K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (lte: lty 𝔄) k :
    let lt := pctx_plug Ks (ArrayLty k lte) in
    let lt' := pctx_plug Ks (SliceLty lte) in
    lty_colok false lte = true → (∀ e mm, lty_ncol lte e mm = 0) →
    pat_blk_lfts (lty_pat lte) = [] →
    pctx_hnsl K → pctx_concats Ks →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt] (Seq Skip Skip) (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[a], λ mask π, length (pctx_get Ks (pctx_get K a.1)) = k ∧ post -[a] mask π).
  Proof.
    intros lt lt' Hc Hn Hb Hh HKs Alv. apply (type_change_vplace_view_ctx _ _ _ _ K lt lt' +[] +[] -[] (λ _, True) (λ y _, length (pctx_get Ks y) = k) True).
    - intros ?. apply typed_instr_of_ghost2. by eapply ghost_vplace_slice_array_to_subslice_elem.
    - intros _. split_and!.
      + exact Alv.
      + { by apply lty_fold_plug_eq'. }
      + { apply lty_num_receipts_le_of_eq, lty_num_receipts_concats. symmetry. by apply lty_num_receipts_array_slice_elem. }
      + { intros ? ?. apply lty_wf_to_all=> s. apply lty_wfg_concats_conv; [done|]. intros s'. by apply lty_wfg_array_to_slice_elem. }
      + { by iIntros. }
      + intros xl y Hq HP Hy. subst lt lt'. apply (lty_vin_plug Ks) in Hy as (Hk & Hvh & Hfe).
        split; [done|]. apply (lty_vin_plug Ks). split_and!; [done| |erewrite (pctx_feq_fold Ks); [exact Hfe|done]].
        exact (proj2 Hvh).
      + { by iIntros. }
      + { intros post [a []] mask π [Hk Hpost]. split; [done|]. by intros _. }
  Qed.

  (** ** An owned pointer at the whole referent of a unique borrow *)

  (** The fold of a box and back at the exact bytes of
      the pointer (the node of a compound body, [ltype_bown]). The byte tree of the node has
      the bytes [bs] of the pointee as its kid; they are those of the box value. *)
  Lemma ownptr_ofty_unfold_bown {iv: bool} {o 𝔄} n (ty: type 𝔄) l' bs x fbs d g tid l :
    syn_sized 𝔄 ∨ syn_kind 𝔄 ≠ MKThin →
    ty_gho_own (own_ty n ty) ((l', bs), x) d g tid ∗ bytes_frz (own_ty n ty) l ((l', bs), x) fbs ⊢
    ltype_obown o false true iv (OwnPtrLty n (OfTy ty)) 0 (lty_pat (OwnPtrLty n (OfTy ty)))
      (inr (l', bs, inl (PlaceIn x))) (λ _, bt_leaf fbs) d g tid l.
  Proof.
    intros Hk. rewrite bytes_frz_box_gen.
    iIntros "[H (%bp & -> & Pt)]". destruct d as [|d]; [done|]. simpl.
    iDestruct "H" as "(B & (Fr & %Hv & Vp) & Gho)".
    iAssert (▷ pm_vtable_own (syn_pmeta x))%I as "#Vtable". { iNext. by iApply ty_gho_own_pm_vtable. }
    iDestruct (oroot_own_ty_frz_inv with "B Fr [//] Vtable") as "(B & %Hok & Fr)"; [done|].
    rewrite /= /own_bnodeb /ptr_bcellb /bleaf /rofty_rel_b /rofty_owned_at /prfn_pmeta !prfn_wit_in.
    iExists (λ _, bt_leaf bs). iSplitL "Pt"; [iExists bp; by iFrame|].
    iFrame "Fr Vp". iSplit; [done|]. iSplit; [done|].
    iSplit; [iPureIntro; intros π; by rewrite prfn_breg_in|].
    iSplit; [iPureIntro; intros π; rewrite bt_marks_leaf; apply bmark_ok_none|]. iExists (λ _, bs). iSplit; [done|].
    iExists x, bs. iFrame. done.
  Qed.

  Lemma ownptr_ofty_fold_bown {iv: bool} {o 𝔄} n (ty: type 𝔄) l' bs x tπ d g tid l :
    ltype_obown o false true iv (OwnPtrLty n (OfTy ty)) 0 (lty_pat (OwnPtrLty n (OfTy ty)))
      (inr (l', bs, inl (PlaceIn x))) tπ d g tid l ⊢
    ∃ fbs, ty_gho_own (own_ty n ty) ((l', bs), x) d g tid ∗
      bytes_frz (own_ty n ty) l ((l', bs), x) fbs.
  Proof.
    rewrite /= /own_bnodeb /ptr_bcellb /bleaf /rofty_rel_b /rofty_owned_at /prfn_pmeta !prfn_wit_in.
    iIntros "(%tπ' & (%bp & _ & Pt) & %Hok & Vp & % & Fr & %Hpin & _ & %bπl & %Htl & %y & %fb & -> & _ & %Hbf & B & Gho)".
    have -> : fb = bs.
    { set π := @inhabitant _ proph_asn_inhabited. have := Hpin π. by rewrite Htl /= Hbf prfn_breg_in. }
    iExists (inr <$> bp).
    rewrite bytes_frz_box_gen. iSplitR "Pt"; [|iExists bp; by iFrame].
    destruct d as [|d]; [done|]. simpl.
    iDestruct (oroot_own_ty_frz with "B [//] Fr") as "($ & $ & $)". by iFrame.
  Qed.

  (** The exact bytes of a box are a pointer (they are not empty). *)
  Local Lemma vbytes_frz_box_ne {𝔄} n (ty: type 𝔄) l x fbs :
    vbytes_frz (own_ty n ty) l x fbs ⊢ ⌜fbs ≠ []⌝.
  Proof.
    rewrite vbytes_frz_sized bytes_frz_box_gen. iIntros "(%bp & -> & _ & %Hpv & _)".
    iPureIntro. apply ptr_vbytes_length in Hpv. destruct bp; [|done]. simpl in Hpv.
    have := PTR_SIZE_pos. destruct (pm_kind _); simpl in Hpv; lia.
  Qed.

  (** Unfolding the box at the whole referent of a unique borrow: the byte tree of the body is
      the pointer with the bytes of the pointee (those of the box value) as its kid. *)
  Lemma vplace_conv_own_unfold_uniq {𝔅 𝔄} (K: pctx (boxₛ 𝔅) 𝔄) κx κ n (ty: type 𝔅) :
    syn_sized 𝔅 ∨ syn_kind 𝔅 ≠ MKThin → pctx_uend K = Some κ →
    vplace_uconv K κx (OfTy (own_ty n ty)) (OwnPtrLty n (OfTy ty)) (=).
  Proof.
    intros Hsk Hu. apply vplace_uconv_sized.
    iIntros (x ζm dh gh D tid lh G E ? HE ???) "#LFT #PROPH #UNIQ _ #Gk G _ _ _ H".
    destruct (pctx_get K x) as [[l' bs] y] eqn:Hy.
    iModIntro. iExists ((l', bs), y), [], 1%Qp. iSplit; [done|].
    iSplit; [iPureIntro; intros ??; apply prfn_rsv_in|].
    iSplitR; [done|]. iIntros "_". rewrite (pctx_kind_uniq K κ) //.
    iApply (cpd_unfold_uniq_gen (OwnPtrLty n (OfTy ty)) κ _ ((l', bs), y)
      (λ x' fbs, x' = ((l', bs), y) ∧ fbs ≠ []) (λ _ fbs, bt_leaf fbs)
      with "LFT PROPH UNIQ [] G H");
      [done|done|done|by eexists|apply prfn_rsv_in|intros; simpl; done|done|done| | | | |].
    + intros x' fbs [-> Hne]. split_and!; [intros π; by rewrite /= prfn_breg_in prfn_den_in|done|done].
    + iIntros (d g fbs) "[Pt U]". iDestruct (vbytes_frz_box_ne with "Pt") as %Hne.
      iExists ((l', bs), y). iFrame. done.
    + iIntros (x' d g fbs [-> Hne]) "[Gho Pt] !>". rewrite vbytes_frz_sized.
      iExists (λ _, bt_leaf fbs). iSplit; [iPureIntro; apply bt_agree_refl|].
      by iApply (ownptr_ofty_unfold_bown with "[$Gho $Pt]").
    + trans lazyE; [|set_solver]. rewrite /lazyE. solve_ndisj.
    + iApply (guards_transitive with "Gk"). iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|].
      by iApply pctx_ulft_uend.
  Qed.

  Lemma vplace_conv_own_fold_uniq {𝔅 𝔄} (K: pctx (boxₛ 𝔅) 𝔄) κx κ n (ty: type 𝔅) :
    pctx_uend K = Some κ →
    vplace_uconv K κx (OwnPtrLty n (OfTy ty)) (OfTy (own_ty n ty)) (=).
  Proof.
    intros Hu. apply vplace_uconv_sized.
    iIntros (x ζm dh gh D tid lh G E ? HE ???) "#LFT #PROPH #UNIQ _ #Gk G _ £ _ H".
    iDestruct (lc_weaken 1 with "£") as "£"; [lia|].
    destruct (pctx_get K x) as [[l' bs] y] eqn:Hy. rewrite (pctx_kind_uniq K κ) //.
    iMod (cpd_fold_uniq_gen (OwnPtrLty n (OfTy ty)) κ _ (eq ((l', bs), y))
      with "LFT PROPH UNIQ [] [] G £ H") as (x' Hx') "[H G]";
      [done| |trans lazyE; [|set_solver]; done| | |].
    + iIntros (x₀ tπ d g _) "H !>".
      iDestruct (ownptr_ofty_fold_bown with "H") as (fbs) "[Gho Pt]". iExists ((l', bs), y), fbs.
      rewrite vbytes_frz_sized. iFrame. iPureIntro. split; [done|]. done.
    + iApply (guards_transitive with "Gk"). iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|].
      by iApply pctx_ulft_uend.
    + iApply (guards_transitive with "Gk"). by iApply pctx_ulft_uend_fold_l.
    + iModIntro. iExists x', [], 1%Qp. iSplit; [done|].
      iSplit; [iPureIntro; intros ??; apply prfn_rsv_in|]. iSplitR; [done|]. iIntros "_ !>". by iFrame.
  Qed.

  (** The rules at any hole (in [Owned] mode by [vplace_conv_own_unfold], below a unique
      borrow by [vplace_conv_own_unfold_uniq]). *)
  Lemma ghost_unfold_vplace_own_any {𝔅 𝔄} E L p (K: pctx (boxₛ 𝔅) 𝔄)
      `{!PctxNoShr K} `{!PctxVRoot K} n (ty: type 𝔅) :
    syn_sized 𝔅 ∨ syn_kind 𝔅 ≠ MKThin →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K (OfTy (own_ty n ty))) +[] (pctx_plug K (OwnPtrLty n (OfTy ty))) +[] 2
      (λ post '-[x], post -[x]).
  Proof.
    intros Hsk Alv. eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change _ _ _ K static _ _ (=)); [by apply lctx_lft_alive_static_r|done|done|done|done|
        by apply pctx_hnsl_nslice|apply lty_wf_to_all=> s; by apply lty_wfg_unfold_own|by intros ?? ->|]].
    - intros post [[x₀ ζm] []] mask π Hπ [x₀' ζm'] Hζ Hin (y' & <- & Hx).
      simpl in *. subst. by rewrite pctx_set_get.
    - destruct (pctx_uend K) as [κ|] eqn:Hu;
        [apply vplace_conv_of_uniq; [by eexists|by eapply vplace_conv_own_unfold_uniq]|
         by apply vplace_conv_own_unfold].
  Qed.

  Lemma type_unfold_vplace_own_any_instr {𝔅 𝔄} E L I p (K: pctx (boxₛ 𝔅) 𝔄)
      `{!PctxNoRes K} `{!PctxVRoot K} n (ty: type 𝔅) :
    syn_sized 𝔅 ∨ syn_kind 𝔅 ≠ MKThin →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (OfTy (own_ty n ty))] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (OwnPtrLty n (OfTy ty))])
      (λ post '-[x], post -[x]).
  Proof.
    intros Hsk Alv. apply (type_change_vplace_view _ _ _ _ K _ _ (λ _, True)).
    - intros ?. apply typed_instr_of_ghost2. by eapply ghost_unfold_vplace_own_any.
    - intros _. split_and!; [done|done|done|apply lty_wf_to_all=> s; by apply lty_wfg_unfold_own|done|
        intros post x mask π Hp; split; [done|intros _; exact Hp]].
  Qed.

  (** Folding a box: its value is unchanged (it records the bytes of its pointee). *)
  Lemma ghost_fold_vplace_own_any {𝔅 𝔄} E L p (K: pctx (boxₛ 𝔅) 𝔄)
      `{!PctxNoShr K} `{!PctxVRoot K} n (ty: type 𝔅) :
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K (OwnPtrLty n (OfTy ty))) +[] (pctx_plug K (OfTy (own_ty n ty))) +[] 2
      (λ post '-[x], post -[x]).
  Proof.
    intros Alv. eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change _ _ _ K static _ _ (=)); [by apply lctx_lft_alive_static_r|done|done|done|done|
        by apply pctx_hnsl_nslice|apply lty_wf_to_all=> s; apply lty_wfg_fold_ofty; [by intros []|done]|
        by intros ?? ->|]].
    - intros post [[x₀ ζm] []] mask π Hπ [x₀' ζm'] Hζ Hin (y' & <- & Hx).
      simpl in *. subst. by rewrite pctx_set_get.
    - destruct (pctx_uend K) as [κ|] eqn:Hu;
        [apply vplace_conv_of_uniq; [by eexists|by eapply vplace_conv_own_fold_uniq]|
         by apply vplace_conv_own_fold].
  Qed.

  Lemma type_fold_vplace_own_any_instr {𝔅 𝔄} E L I p (K: pctx (boxₛ 𝔅) 𝔄)
      `{!PctxNoRes K} `{!PctxVRoot K} n (ty: type 𝔅) :
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (OwnPtrLty n (OfTy ty))] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (OfTy (own_ty n ty))]) (λ post '-[x], post -[x]).
  Proof.
    intros Alv. apply (type_change_vplace_view _ _ _ _ K _ _ (λ _, True)).
    - intros ?. apply typed_instr_of_ghost2. by eapply ghost_fold_vplace_own_any.
    - intros _. split_and!; [done|done|done|
        apply lty_wf_to_all=> s; apply lty_wfg_fold_ofty; [by intros []|done]|done|intros post x mask π Hp; split; [done|intros _; exact Hp]].
  Qed.
End proj_cases.
