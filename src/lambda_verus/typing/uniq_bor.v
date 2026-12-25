From lrust.prophecy Require Import pbrel.
From lrust.typing Require Export type.
From lrust.typing Require Import type_context programs mod_ty uniq_util own.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

(** * Unique borrows of bytes

[&uniq{κ} ty] is the unique borrow with the body of
[typing/uniq_util.v]: the referent owns bytes that represent its value ([cbytes]).
It is the parent type of the referents of the places below unique borrows
([typing/place_puniq.v]). *)

Implicit Type 𝔄 𝔅: syn_type.

Section uniq_ty.
  Context `{!typeG Σ}.

  (** The sharing law of [&uniq{κ} ty] (its [ty_share]), also used for the unresolved
      disjunct of its resolved ownership ([ty_share_res]). *)
  Lemma uniq_ty_share_body {𝔄} κ (ty: type 𝔄) E κ0 l x0 ξi d' g' idx d g tid G :
    ↑Nllft ∪ ↑prophN ∪ ↑uniqN ∪ ↑gmbN ⊆ E → Timeless G →
    llft_ctx -∗ κ0 ⊑ lft_intersect_list (κ :: ty.(ty_lfts)) -∗
    (⌜ty_vvalid ty l x0⌝ ∗ vptr_ok l x0 ∗ ⌜S d' ≤ d ∧ g' ≤ g⌝ ∗
      uniq_body_pers_component ty x0 ξi d' g' idx κ tid l) -∗
    (G &&{↑NllftG}&&> @[κ0]) -∗ G -∗
    &{κ0} (κ ⊑ ty_lft ty ∗ (⌜ty_vvalid ty l x0⌝ ∗ vptr_ok l x0 ∗ ⌜S d' ≤ d ∧ g' ≤ g⌝ ∗
      uniq_body ty x0 ξi d' g' idx κ tid l)) ={E}=∗
    |={E}▷=>^d |={E}=> G ∗ (⌜ty_vvalid ty l x0⌝ ∗ vptr_ok l x0 ∗ ⌜S d' ≤ d ∧ g' ≤ g⌝ ∗
      vbytes_shr (κ0 ⊓ κ) (g+1) ty l x0 ∗
      ((@[κ0 ⊓ κ] &&{↑NllftG; g+1}&&> 1:[uniq_prvar x0 ξi]) ∨
       ⟨π, (π (uniq_prvar x0 ξi)).1 = vπ x0 π⟩) ∗
      ▷ ty.(ty_shr) (κ0 ⊓ κ) x0 d' g tid).
  Proof.
    intros ??. iIntros "#LFT #Incl0 #Pers #Gκ0 G Bor".
    iDestruct "Pers" as "(%V & #Vp & [%Le1 %Le2] & (%κpp & _ & #IdxBor))".
    iAssert (κ0 ⊑ κ)%I as "#Hκ0κ".
    { iApply (llftl_incl_trans with "Incl0"). iApply llftl_intersect_incl_l. }
    iAssert (κ0 ⊓ κ ⊑ ty_lft ty)%I as "#Incl'".
    { iApply (llftl_incl_trans with "[]"); [iApply llftl_intersect_incl_l|].
      iApply (llftl_incl_trans with "Incl0"). iApply llftl_intersect_incl_r. }
    iAssert (G &&{↑NllftG}&&> @[κ0 ⊓ κ])%I as "#Gκ".
    { iApply guards_llft_glb; [done|]. iApply (guards_transitive with "Gκ0 Hκ0κ"). }
    (* Unnest the borrow of the payload, at [κ0 ⊓ κ]. *)
    iMod (llftl_sep_split with "LFT Bor") as "[_ Bor]"; [solve_ndisj|].
    iMod (llftl_sep_split with "LFT Bor") as "[_ Bor]"; [solve_ndisj|].
    iMod (llftl_sep_split with "LFT Bor") as "[_ Bor]"; [solve_ndisj|].
    iMod (llftl_sep_split with "LFT Bor") as "[_ Body]"; [solve_ndisj|].
    rewrite uniq_body_unfold.
    iMod (llftl_bor_freeze with "LFT Body") as (κp) "Body"; [solve_ndisj|].
    iMod (llftl_bor_freeze with "LFT Body") as (γ) "Body"; [solve_ndisj|].
    iDestruct (llftl_bor_iff _ _
      ((proph_bor_tok (uniq_prvar x0 ξi) (uniq_cell x0 d' g' γ) idx ∗
        ghost_var γ (1/2) (lstate_triv x0)) ∗
       (uniq_pat_lft κ κp ∗ ⧗1 ∗ uniq_persγ ty x0 ξi idx κ κp tid l)) with "[] Body") as "Body".
    { iIntros "!> !>". rewrite /uniq_tokγ. iSplit.
      - iIntros "($ & [$ $] & $ & $)".
      - iIntros "[[$ $] ($ & $ & $)]". }
    iMod (llftl_sep_split with "LFT Body") as "[Tok _]"; [solve_ndisj|].
    iMod (proph_bor_tok_share_gen _ κ κ0 (uniq_prvar x0 ξi) (uniq_cell x0 d' g' γ) idx
      (uniq_gbody κpp ty (syn_pmeta x0) tid l) (ghost_var γ (1/2) (lstate_triv x0))
      (ghost_var γ (1/2) (lstate_triv x0) ∗ ghost_var γ (1/2) (lstate_triv x0) ∗
        guarded_upd lazyE @[ty_lft ty] (⧖(S d' `max` g') ∗ ty.(ty_gho_own) x0 d' g' tid))
      (λ wπ, ⌜∀ π, (wπ π).1 = vπ x0 π ∧ (wπ π).2.1 = (wπ inhabitant).2.1⌝ ∗
        vbytes_frz ty l x0 (wπ inhabitant).2.1)%I
      with "LFT IdxBor [] Tok") as "(PBor & #TokG & %wπ0 & #BG)"; [solve_ndisj| |].
    { iIntros "!> !>" (wπ). rewrite uniq_gbody_triv_iff /uniq_payload_at. iSplit.
      - iIntros "(%Hw & %fbs & %Hb & $ & $ & B & $)". rewrite -(Hb inhabitant). iFrame "B".
        iPureIntro. intros π. by rewrite Hw !Hb.
      - iIntros "([%Hw B] & G1 & G2 & U)". iSplit; [iPureIntro; apply Hw|].
        iExists _. iSplit; [iPureIntro; apply Hw|]. iFrame. }
    iMod (llftl_sep_split with "LFT PBor") as "[_ PBor]"; [solve_ndisj|].
    iMod (llftl_sep_split with "LFT PBor") as "[_ PBor]"; [solve_ndisj|].
    iAssert (vbytes_grd (@[κ0 ⊓ κ]) (↑NllftG) 1 ty l x0) as "#Pt".
    { iSplit; [done|]. iExists _. iApply (guards_transitive_left with "BG"). leaf_by_sep.
      iIntros "[% $]". by iIntros "$". }
    (* Open the borrow of the lazy contents before the step (with half of [G]), run the
       lazy update after the step (with the other half, which also guards the lifetime
       of the type; this also gives the persistent predicate of the contents), and close
       the borrow with the non-lazy contents. *)
    iMod (fractional.frac_split_guard_in_half with "G Gκ") as (γh) "[H1 [H2 [#Gh #Back]]]";
      [solve_ndisj|].
    iMod (llftl_bor_acc_guarded with "LFT PBor Gh H1") as "[Upd Close]"; [solve_ndisj|].
    iModIntro. iApply (step_fupdN_nmono (S d')); [lia|]. simpl.
    iModIntro. iNext.
    iMod (guarded_upd_run with "[] H2 Upd") as "(H2 & #⧖ & Gho)";
      [rewrite /lazyE; solve_ndisj| |].
    { iApply (guards_transitive with "Gh Incl'"). }
    iDestruct (ty_gho_pers_impl with "Gho") as "#InnerPers".
    iMod (fupd_mask_subseteq (↑Nllft)) as "Upd"; [solve_ndisj|].
    iMod ("Close" $! (ty.(ty_gho_own) x0 d' g' tid)%I
      with "[Gho]") as "[Gho H1]".
    { iSplitR; [|iNext; iFrame]. iIntros "!> GP !> !>". iApply guarded_upd_intro.
      iModIntro. by iFrame "⧖ GP". }
    iMod "Upd" as "_".
    iMod (fupd_mask_mono with "(Back H1 H2)") as "G"; [solve_ndisj|].
    iMod (ty_share with "LFT Incl' InnerPers Gκ G Gho") as "Upd"; [solve_ndisj|].
    iModIntro. iApply (step_fupdN_wand with "Upd"). iIntros ">[$ Shr] !>".
    iSplit; [done|]. iSplit; [done|]. iSplit; [iPureIntro; lia|].
    iSplitR "Shr"; last first.
    { iSplitR. { iLeft. leaf_goal laters to 1. { lia. } iFrame "TokG". }
      iNext; iApply (ty_shr_depth_mono with "Shr"); lia. }
    iApply (vbytes_grd_later_mono with "Pt"). lia.
  Qed.

  Program Definition uniq_ty {𝔄} (κ: lft) (ty: type 𝔄) : type (uniq_borₛ 𝔄) := {|  
    ty_lfts := κ :: ty.(ty_lfts);  
    ty_E := ty.(ty_E) ++ ty_outlives_E ty κ;
    
    ty_gho_own (x : ~~ (uniq_borₛ 𝔄)) d g tid :=
      κ ⊑ ty_lft ty ∗
      match x with
        (l, x0, ξi, d', g', idx) =>
          ⌜ty_vvalid ty l x0⌝ ∗ vptr_ok l x0 ∗ ⌜S d' ≤ d ∧ g' ≤ g⌝ ∗
          uniq_body ty x0 ξi d' g' idx κ tid l
      end;

    (* The resolved ownership: either the borrow has not been resolved (its body is
       kept: resolving needs κ to be alive, which is not known when an arbitrary value
       is resolved by [resolve_keep_just], e.g. at a dead κ), or the prophecy variable
       has been resolved, and the referent has been shared at κ ([resolve_uniq_body]):
       a guard of its bytes and its sharing predicate, i.e. the ownership of [&shr{κ} ty] at the current value of the referent; the resolved disjunct also keeps the observation of the
       resolution and the persistent component of the body, which the persistent and the
       sharing predicates of the borrow need ([ty_gho_pers_of_res], [ty_share_res]). *)
    ty_gho_res (x : ~~ (uniq_borₛ 𝔄)) d g tid :=
      κ ⊑ ty_lft ty ∗
      match x with
        (l, x0, ξi, d', g', idx) =>
          ⌜ty_vvalid ty l x0⌝ ∗ vptr_ok l x0 ∗ ⌜S d' ≤ d ∧ g' ≤ g⌝ ∗
            (uniq_body ty x0 ξi d' g' idx κ tid l ∨
             vbytes_shr κ 1 ty l x0 ∗
             ty.(ty_shr) κ x0 d' g' tid ∗
             ⟨π, (π (uniq_prvar x0 ξi)).1 = vπ x0 π⟩ ∗
             uniq_body_pers_component ty x0 ξi d' g' idx κ tid l)
      end;
    
    (* The persistent predicate does not contain the persistent predicate of the
       referent: the referent can change while [&uniq] is reborrowed, and the
       persistent predicate of its final value is not available when the reborrow
       ends. *)
    ty_gho_pers (x: ~~ (uniq_borₛ 𝔄)) d g tid :=
      match x with
        (l, x0, ξi, d', g', idx) =>
            ⌜ty_vvalid ty l x0⌝ ∗ vptr_ok l x0 ∗ ⌜S d' ≤ d ∧ g' ≤ g⌝
              ∗ uniq_body_pers_component ty x0 ξi d' g' idx κ tid l
      end;
      
    ty_meta := syn_meta _; ty_val := syn_val; ty_meta_eq := eq_refl; ty_val_eq _ := eq_refl;
    ty_fval := syn_fval; ty_fval_eq _ := eq_refl;
    
    (* The sharing predicate is structural: sharing [&uniq{κ} ty] at κ0 gives shared
       access to the referent at [κ0 ⊓ κ]. For the prophecy variable, it has a guard of
       its token, or (for a borrow resolved already, see [ty_gho_res]) the observation of
       its resolution to the value of the referent; this is what [ty_shr_guard_proph]
       needs for it. The guards have [g+1]
       laters and the sharing predicate of the referent is at depth [g] (rather than
       the [g'] of the value), so that lifetime monotonicity can absorb the laters of a
       lifetime inclusion into [g] (see [ty_shr_lft_mono]). *)
    ty_shr κ0 (x : ~~ (uniq_borₛ 𝔄)) d g tid :=
      match x with
        (l, x0, ξi, d', g', idx) =>
          ⌜ty_vvalid ty l x0⌝ ∗ vptr_ok l x0 ∗ ⌜S d' ≤ d ∧ g' ≤ g⌝ ∗
          vbytes_shr (κ0 ⊓ κ) (g+1) ty l x0 ∗
          ((@[κ0 ⊓ κ] &&{↑NllftG; g+1}&&> 1:[uniq_prvar x0 ξi]) ∨
           ⟨π, (π (uniq_prvar x0 ξi)).1 = vπ x0 π⟩) ∗
          ▷ ty.(ty_shr) (κ0 ⊓ κ) x0 d' g tid
      end;
  |}%I.
  Next Obligation. intros 𝔄 κ ty d0 g0 d1 g1 x tid Hle Hle2. simpl.
    destruct x as [[[[[l x0] ξi] d'] g'] idx].
    iIntros "[#A [%V [#Vp [%B C]]]]".
    iFrame. iFrame "#". iSplit. { iPureIntro. split; [done|lia]. }
    iIntros "[#A1 [%V1 [#Vp1 [%B1 C1]]]]". iFrame. iFrame "#". done.
  Qed.
  Next Obligation. intros 𝔄 κ ty d0 g0 d1 g1 x tid Hle Hle2. simpl.
    destruct x as [[[[[l x0] ξi] d'] g'] idx].
    iIntros "[%V [#Vp [%B C]]]". iFrame "Vp C". iPureIntro. split; [done|lia].
  Qed.
  Next Obligation.
    destruct x as [[[[[l x0] ξi] d'] g'] idx]. fold indep_interp_of_syn_type. simpl.
    typeclasses eauto.
  Qed.
  Next Obligation.
    destruct x as [[[[[l x0] ξi] d'] g'] idx]. fold indep_interp_of_syn_type. simpl.
    intros d g tid. iIntros "[A [B [Vp [C D]]]]". iFrame "B Vp C".
    iApply (uniq_body_pers_component_impl with "D").
  Qed.
  Next Obligation.
    destruct x as [[[[[l x0] ξi] d'] g'] idx]. fold indep_interp_of_syn_type. simpl.
    typeclasses eauto.
  Qed.
  Next Obligation.
    intros 𝔄 κ ty κ0 κ1 x n d g tid. destruct x as [[[[[l x0] ξi] d'] g'] idx]. simpl.
    iIntros "#Incl (%V & #Vp & [%Le1 %Le2] & #Pt & #Tok & Shr)". iSplit; [done|]. iSplit; [done|].
    iAssert (@[κ1 ⊓ κ] &&{↑NllftG; n}&&> @[κ0 ⊓ κ])%I as "#Incl'".
    { iApply guards_llft_glb.
      - leaf_goal laters to (0 + n). { lia. }
        iApply (guards_transitive_additive with "[] Incl"). iApply llftl_intersect_incl_l.
      - leaf_goal laters to 0. { lia. } iApply llftl_intersect_incl_r. }
    iSplit. { iPureIntro. lia. }
    replace (g + n + 1) with (n + (g + 1)) by lia.
    iSplit; [iApply (vbytes_grd_trans with "Incl' Pt")|].
    iSplit; [iDestruct "Tok" as "[Tok|$]"; iLeft;
      iApply (guards_transitive_additive with "Incl' Tok")|].
    iNext; iApply (ty_shr_lft_mono with "Incl' Shr").
  Qed.
  Next Obligation.
    intros 𝔄 κ ty κ0 d g d1 g1 x tid ??. destruct x as [[[[[l x0] ξi] d'] g'] idx]. simpl.
    iIntros "(%V & #Vp & %Le & Pt & Tok & Shr)". iSplit; [done|]. iSplit; [done|]. iSplit; [iPureIntro; lia|].
    iSplitL "Pt". { iApply (vbytes_grd_later_mono with "Pt"). lia. }
    iSplitL "Tok".
    { iDestruct "Tok" as "[Tok|$]". iLeft. leaf_goal laters to (g+1). { lia. } iFrame "Tok". }
    iNext. iApply (ty_shr_depth_mono with "Shr"); lia.
  Qed.
  Next Obligation.
    intros 𝔄 κ ty E κ0 x d g tid G ??. destruct x as [[[[[l x0] ξi] d'] g'] idx]. simpl.
    by apply uniq_ty_share_body.
  Qed.
  Next Obligation.
    intros 𝔄 κ ty κ0 x n d g tid R. destruct x as [[[[[l x0] ξi] d'] g'] idx]. simpl.
    iIntros "#LFT #Incl0 (_ & _ & [%Le1 %Le2] & _ & #TokG & #Shr)".
    iAssert (κ0 ⊑ κ)%I as "#Hκ0κ".
    { iApply (llftl_incl_trans with "Incl0"). iApply llftl_intersect_incl_l. }
    iAssert (κ0 ⊓ κ ⊑ ty_lft ty)%I as "#Incl'".
    { iApply (llftl_incl_trans with "[]"); [iApply llftl_intersect_incl_l|].
      iApply (llftl_incl_trans with "Incl0"). iApply llftl_intersect_incl_r. }
    (* The later of the sharing predicate of the referent, then the laters of the referent. *)
    iApply (bi.laterN_le (S (d' * (g + 2)))). { nia. }
    iNext.
    iDestruct (ty_shr_guard_proph ty (κ0 ⊓ κ) x0 n d' g tid R with "LFT Incl' Shr") as "GP".
    iNext. iIntros "#Rκ".
    iAssert (R &&{↑NllftG; n}&&> @[κ0 ⊓ κ])%I as "#Rκ'".
    { iApply guards_llft_glb; [done|]. iApply (guards_transitive_left with "Rκ Hκ0κ"). }
    iDestruct ("GP" with "Rκ'") as "#GP'".
    iDestruct (proph_grd_mono _ _ (n + (d+1)*(g+1)) with "GP'") as "#GP''"; [nia|].
    iApply (proph_grd_eq _ _ (λ π, (vπ x0 π, (π (uniq_prvar x0 ξi)).1)));
      [intros π; rewrite ?vπ_uniq_bor; done|].
    iDestruct "TokG" as "[TokG|#Obs]".
    - iApply (proph_grd_pair with "GP''"). iApply (proph_grd_map _ _ fst (λ π, π (uniq_prvar x0 ξi))).
      iPoseProof (proph_grd_tok R (n + (d+1)*(g+1)) (uniq_prvar x0 ξi) with "[]") as "T".
      { iApply (lguards_weaken_later _ _ _ (n + (g + 1))); [nia|].
        iApply (guards_transitive_additive with "Rκ' TokG"). }
      iExact "T".
    - iApply (proph_grd_obs _ _ (λ π, (vπ x0 π, vπ x0 π))).
      { iApply (proph_obs_impl with "Obs")=> π /= H. by rewrite H. }
      iApply (proph_grd_map _ _ (λ a, (a, a)) with "GP''").
  Qed.
  Next Obligation.
    intros 𝔄 κ ty x d g tid. destruct x as [[[[[l x0] ξi] d'] g'] idx]. simpl.
    iIntros "($ & $ & $ & $ & Body)". by iLeft.
  Qed.
  Next Obligation.
    intros 𝔄 κ ty x d g tid. destruct x as [[[[[l x0] ξi] d'] g'] idx]. simpl.
    iIntros "(_ & $ & $ & $ & [Body|(_ & _ & _ & $)])".
    iApply (uniq_body_pers_component_impl with "Body").
  Qed.
  Next Obligation.
    intros 𝔄 κ ty E κ0 x d g tid G ??. destruct x as [[[[[l x0] ξi] d'] g'] idx]. simpl.
    iIntros "#LFT #Incl0 #Gκ0 G (#In & %V & #Vp & %Le & [Body|(#Pt & #Shr & #Obs & #BP)])".
    - iDestruct (uniq_body_pers_component_impl with "Body") as "#BP".
      iMod (llftl_borrow _ κ0 (κ ⊑ ty_lft ty ∗ (⌜ty_vvalid ty l x0⌝ ∗ vptr_ok l x0 ∗ ⌜S d' ≤ d ∧ g' ≤ g⌝ ∗
        uniq_body ty x0 ξi d' g' idx κ tid l))%I with "LFT [Body]") as "[Bor Inh]";
        [solve_ndisj|iNext; by iFrame "In Vp Body"|].
      iMod (uniq_ty_share_body with "LFT Incl0 [] Gκ0 G Bor") as "Upd"; [done..|by iFrame "Vp BP"|].
      iModIntro. iApply (step_fupdN_wand with "Upd"). iIntros ">[$ $] !>".
      iIntros "#†". iMod ("Inh" with "†") as "Own". iModIntro. iNext.
      iDestruct "Own" as "($ & $ & $ & $ & Body)". by iLeft.
    - iAssert (κ0 ⊓ κ ⊑ κ)%I as "#Iκ"; [iApply llftl_intersect_incl_r|].
      iModIntro. iApply step_fupdN_intro; [done|]. iApply bi.laterN_intro. iModIntro.
      iFrame "G". iSplitR.
      + iSplit; [done|]. iSplit; [done|]. iSplit; [iPureIntro; lia|].
        iSplit; [iApply (vbytes_grd_later_mono with "[]"); [|iApply (vbytes_grd_trans_r with "Iκ Pt")]; lia|].
        iSplit; [by iRight|]. iNext.
        iApply (ty_shr_depth_mono _ _ d' g'); [lia|lia|]. iApply (ty_shr_lft_mono0 with "Iκ Shr").
      + iIntros "_ !> !>". iFrame "In". iSplit; [done|]. iSplit; [done|]. iSplit; [done|]. iRight.
        by iFrame "Pt Shr Obs BP".
  Qed.
  Next Obligation. solve_vtable_nil. Qed.
  (* The check of a mutable reference does not read its referent ([check_ptr]). *)
  Next Obligation.
    intros 𝔄 κ ty E [[[[[l x0] ξi] d'] g'] idx] d g tid G σ fv v' ? Hfv Hag.
    iIntros "_ _ $ σ Own".
    destruct (syn_fval_agree_nocell _ _ _ Hfv Hag ltac:(done)) as (v & Hv & Hcv).
    iAssert ⌜check_value σ (syn_mty (uniq_borₛ 𝔄)) v⌝%I as %?;
      [|iFrame; iApply laterN_except_0_pure_intro; by apply Hcv].
    iDestruct "Own" as "(_ & %Hvv & Vp & _)".
    simpl in Hv. apply ptr_val_Some in Hv as ->.
    change (syn_mty (uniq_borₛ 𝔄)) with (MPtr (PTRef Mutable (syn_pointee (syn_meta 𝔄) (syn_inhabited 𝔄) (syn_freeze 𝔄)))).
    rewrite check_value_ptr_value /=.
    iDestruct (check_safe_ptr_intro ty σ false with "σ Vp") as %?; [done|by intros ?|done].
  Qed.
  
  Global Instance uniq_bor_ne {𝔄} κ : NonExpansive (@uniq_ty 𝔄 κ).
  Proof. 
    intros n ty ty' Heqv. split.
     - simpl. f_equiv. apply Heqv.
     - simpl. f_equiv. { apply Heqv. } 
        unfold ty_outlives_E. f_equiv. apply Heqv.
     - intros x d g tid. destruct x as [[[[[l x0] ξi] d'] g'] idx]. simpl.
        rewrite (ty_vvalid_same ty ty'). f_equiv.
        + do 2 f_equiv. apply Heqv.
        + do 3 f_equiv. apply uniq_body_ne; [|intros; apply Heqv..].
          rewrite (ty_lfts_ne _ _ _ Heqv). apply lft_equiv_refl.
     - intros x d g tid. destruct x as [[[[[l x0] ξi] d'] g'] idx]. simpl.
       rewrite (ty_vvalid_same ty ty'). do 3 f_equiv.
       apply uniq_pers_component_ne; [|intros; apply Heqv..].
       rewrite (ty_lfts_ne _ _ _ Heqv). apply lft_equiv_refl.
     - intros κ0 x d g tid. destruct x as [[[[[l x0] ξi] d'] g'] idx]. simpl.
       rewrite (ty_vvalid_same ty ty'). f_equiv.
       destruct Heqv as [_ _ _ _ EqShr]. rewrite (vbytes_grd_same _ _ _ ty ty').
       do 5 f_equiv. apply EqShr.
  Qed.
End uniq_ty.

Notation "&uniq{ κ }" := (uniq_ty κ) (format "&uniq{ κ }") : lrust_type_scope.

Section typing.
  Context `{!typeG Σ}.

  Global Instance uniq_type_contractive {𝔄} κ : TypeContractive (uniq_ty (𝔄:=𝔄) κ).
  Proof.
    split; [by apply (type_lft_morphism_add_one κ)| | |].
     - intros n ty ty' Heq1 Heq2 Heq3 Heq4 _ x d g tid.
       destruct x as [[[[[l x0] ξi] d'] g'] idx]. simpl.
       rewrite (ty_vvalid_same ty ty'). f_equiv.
        + apply equiv_dist. iDestruct Heq1 as "#[??]".
          iSplit; iIntros "#H"; (iApply llftl_incl_trans; [iApply "H"|done]).
        + do 3 f_equiv.
          apply uniq_body_contractive; [done|intros; apply Heq3].
     - intros n ty ty' Heq1 Heq2 Heq3 Heq4 _ x d g tid.
       destruct x as [[[[[l x0] ξi] d'] g'] idx]. simpl.
       rewrite (ty_vvalid_same ty ty'). do 3 f_equiv.
       apply uniq_pers_component_contractive; [done|intros; apply Heq3].
     - intros n ty ty' _ _ _ EqPers EqShr κ0 x d g tid.
       destruct x as [[[[[l x0] ξi] d'] g'] idx]. simpl. rewrite (vbytes_grd_same _ _ _ ty ty').
       rewrite (ty_vvalid_same ty ty'). f_equiv.
       do 4 f_equiv. apply later_contractive; apply EqShr.
  Qed.
  
  Global Instance uniq_sync {𝔄} κ (ty: type 𝔄) : Sync ty → Sync (&uniq{κ} ty).
  Proof. 
    intros SyncTy tid tid' x d g.
    destruct x as [[[[[l x0] ξi] d'] g'] idx].
    destruct (SyncTy tid tid' x0 d g) as [Hgho [Hpers _]].
    have Hg: ∀ x d g, ty.(ty_gho_own) x d g tid ⊣⊢ ty.(ty_gho_own) x d g tid'.
    { intros. apply SyncTy. }
    have Hps: ∀ x d g, ty.(ty_gho_pers) x d g tid ⊣⊢ ty.(ty_gho_pers) x d g tid'.
    { intros. apply SyncTy. }
    split. { unfold uniq_ty, ty_gho_own. do 4 f_equiv.
      apply uniq_body_proper; [apply lft_equiv_refl|done..]. }
    split. { unfold uniq_ty, ty_gho_pers. do 3 f_equiv.
      apply uniq_pers_component_proper; [apply lft_equiv_refl|done..]. }
    intros κ0. simpl. destruct (SyncTy tid tid' x0 d' g) as [_ [_ H'shr]].
    by rewrite H'shr.
  Qed.

  (** [&mut T: Send] when [T: Send], as in RustBelt: [Send] is the thread-independence of
      [ty_gho_own], and the body of the borrow only depends on the thread through the
      ownership of the referent ([uniq_body_proper]). *)
  Global Instance uniq_send {𝔄} κ (ty: type 𝔄) : Send ty → Send (&uniq{κ} ty).
  Proof.
    intros Hsend tid tid' x d g. destruct x as [[[[[l x0] ξi] d'] g'] idx].
    unfold uniq_ty, ty_gho_own. do 4 f_equiv.
    apply uniq_body_proper; [apply lft_equiv_refl|]. intros. apply Hsend.
  Qed.

  Lemma uniq_resolve {𝔄} E L κ (ty: type 𝔄) :
    lctx_lft_alive E L κ → resolve E L (&uniq{κ} ty) (λ x π, snd (vπ x π) = fst (vπ x π)).
  Proof.
    intros Alive G F x d g tid TimelessRes Hmask.
    iIntros "#LFT #LCNT PROPH UNIQ TIME E #Lguard G [#In uniq]".
    destruct x as [[[[[l x0] ξi] d'] g'] idx].
    iDestruct "uniq" as "(%Hvr & #Vp & %Hle & uniq)".
    (* Settle the borrow first, with a program step, to get the time receipt of its
       contents, which pays for the later credits of the resolution. *)
    leaf_open "Lguard" with "G" as "[L Back]". { solve_ndisj. }
    iDestruct (Alive with "LCNT L E") as "#Alv".
    iMod ("Back" with "L") as "G".
    iDestruct (guards_transitive with "Lguard Alv") as "#Gk".
    destruct d as [|d0]; [lia|].
    replace (S d0 * (g + 1)) with (S (d0 * (g + 1) + g)) by lia.
    iModIntro. simpl.
    iMod (uniq_body_settle_step _ _ _ _ _ _ _ _ _ F G with "LFT Gk In uniq G") as "Upd";
      [rewrite /lazyE; solve_ndisj|].
    iModIntro. iNext. iMod "Upd" as "(#⧖ & uniq & G)".
    iMod (resolve_uniq_body with "LFT LCNT PROPH UNIQ TIME In E Lguard G ⧖ uniq") as "[X [G _]]".
      { done. } { set_solver. } { done. }
    iModIntro.
    iApply step_fupdN_intro. { set_solver. }
    iModIntro. iModIntro. iFrame "G".
    iApply proph_obs_eq; last by done. intros π. simpl.
    f_equal.
  Qed.

  (** As [uniq_resolve], keeping the shared view of the referent ([ty_gho_res]). *)
  Lemma uniq_resolve_keep {𝔄} E L κ (ty: type 𝔄) :
    lctx_lft_alive E L κ →
    resolve_keep E L (&uniq{κ} ty) (λ x π, snd (vπ x π) = fst (vπ x π)).
  Proof.
    intros Alive G F x d g tid TimelessRes Hmask.
    iIntros "#LFT #LCNT PROPH UNIQ TIME E #Lguard G [#In uniq]".
    destruct x as [[[[[l x0] ξi] d'] g'] idx].
    iDestruct "uniq" as "(%Hvr & #Vp & %Hle & uniq)".
    leaf_open "Lguard" with "G" as "[L Back]". { solve_ndisj. }
    iDestruct (Alive with "LCNT L E") as "#Alv".
    iMod ("Back" with "L") as "G".
    iDestruct (guards_transitive with "Lguard Alv") as "#Gk".
    destruct d as [|d0]; [lia|].
    replace (S d0 * (g + 1)) with (S (d0 * (g + 1) + g)) by lia.
    iModIntro. simpl.
    iMod (uniq_body_settle_step _ _ _ _ _ _ _ _ _ F G with "LFT Gk In uniq G") as "Upd";
      [rewrite /lazyE; solve_ndisj|].
    iModIntro. iNext. iMod "Upd" as "(#⧖ & uniq & G)".
    iDestruct (uniq_body_pers_component_impl with "uniq") as "#BP".
    iMod (resolve_uniq_body with "LFT LCNT PROPH UNIQ TIME In E Lguard G ⧖ uniq")
      as "(#X & G & #Shr & #PtG & #Pers)"; [done|set_solver|done|].
    iModIntro.
    iApply step_fupdN_intro. { set_solver. }
    iModIntro. iModIntro. iFrame "G In". iSplit.
    - iApply proph_obs_eq; last by done. intros π. simpl. f_equal.
    - iSplit; [done|]. iSplit; [done|]. iSplit; [iPureIntro; lia|]. iRight. by iFrame "Shr PtG X BP".
  Qed.

  (** ** The metadata of the final value

      The final value of a unique borrow has the metadata of its current value: this is the
      constraint of the borrow's prophecy variable ([pc_cstr]), which the controller in the
      borrow knows ([proph_idx_bor_gen_constr]). Reading it needs [κ] alive. The typing form
      is [uniq_bor_future_pmeta] ([typing/slice_uniq.v]). *)
  Lemma uniq_own_future_pmeta {𝔄} E G κ (ty: type 𝔄) b d g tid :
    Timeless G → ↑Nllft ⊆ E →
    llft_ctx -∗ (G &&{↑NllftG}&&> @[κ]) -∗ G -∗ (&uniq{κ} ty).(ty_gho_own) b d g tid ={E}=∗
      G ∗ (&uniq{κ} ty).(ty_gho_own) b d g tid ∗
      ⟨π, sem_pmeta (uniq_bor_future b π) = syn_pmeta (uniq_bor_current b)⟩.
  Proof.
    iIntros (??) "#LFT #Gk G [#In uniq]". destruct b as [[[[[l x0] ξi] d'] g'] idx].
    iDestruct "uniq" as "(%Hvr & #Vp & %Hle & %κp & %γ & #Pat & [Gv Tok] & ⧗ & #Pers)".
    iMod (proph_idx_bor_gen_constr with "LFT Gk Tok Pers G") as "(Tok & G & #C)"; [done..|].
    iModIntro. iFrame "G In Vp ⧗ Gv Tok Pat Pers %".
    iApply (proph_obs_impl with "[]"); [|by iApply proph_constr_obs].
    intros π [Hm _]. exact Hm.
  Qed.

  (** ** The final bytes

      The final bytes of a unique borrow ([uniq_bor_fbytes]) are related to its final value
      ([pbrel], [design_docs/byte-prophecies.md]): this is the byte part of the constraint of
      its prophecy variable, at a metadata at which [pbrel] is inhabited ([cbrel_inh]; for a
      sized type of a value with bytes, e.g. any integer type). *)
  Lemma uniq_own_future_fbytes {𝔄} E G κ (ty: type 𝔄) b d g tid :
    Timeless G → ↑Nllft ⊆ E → cbrel_inh (𝔄:=𝔄) (syn_pmeta (uniq_bor_current b)) →
    llft_ctx -∗ (G &&{↑NllftG}&&> @[κ]) -∗ G -∗ (&uniq{κ} ty).(ty_gho_own) b d g tid ={E}=∗
      G ∗ (&uniq{κ} ty).(ty_gho_own) b d g tid ∗
      ⟨π, pbrel (uniq_bor_future b π) (uniq_bor_fbytes b π)⟩.
  Proof.
    iIntros (?? Hinh) "#LFT #Gk G [#In uniq]". destruct b as [[[[[l x0] ξi] d'] g'] idx].
    iDestruct "uniq" as "(%Hvr & #Vp & %Hle & %κp & %γ & #Pat & [Gv Tok] & ⧗ & #Pers)".
    iMod (proph_idx_bor_gen_constr with "LFT Gk Tok Pers G") as "(Tok & G & #C)"; [done..|].
    iModIntro. iFrame "G In Vp ⧗ Gv Tok Pat Pers %".
    iApply (proph_obs_impl with "[]"); [|by iApply proph_constr_obs].
    intros π Hc. by apply (pc_cstr_brel _ _ Hc).
  Qed.

End typing.
