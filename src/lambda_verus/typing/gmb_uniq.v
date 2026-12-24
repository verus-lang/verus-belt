From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From lrust.typing Require Export type.
From lrust.prophecy Require Import pbrel.
From lrust.typing Require Import bytes_layout.
From lrust.typing Require Import own uniq_util.
From lrust.lifetime Require Import lifetime_full guarded_bor guarded_bor_proph.
From lrust.util Require Import proph_bor.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

(** * Lends of guarded mutable borrows from the bodies of unique borrows

This is the prophetic lend (L3p) for the bodies of [&uniq] (see
[design_docs/guarded-mutable-borrows-plan.md]): from the owner's share guard of the move right
[gmb_a γ l] at [κ] and the body of a unique borrow at [κ] of a _permission type_ [pty] (whose
ownership predicate holds the permission [gmb_b γ] of the instance), we get the body of a
fresh unique borrow at [κ] of the _contents type_ [ty] at the location [l] of the contents
(with pattern lifetime [κ]), and the prophecy variable of the old borrow is resolved to [fp]
of the new one ([fv] maps the values of the contents to values of the permission, e.g.
[x ↦ (g, x)]).

The lend is lazy ([gmb_lend_proph_map_lazy]): when [κ] ends, the final body of the new
borrow is stored in the instance, with a settle law that forces its bytes with the mask
[lazyB] and the dead token of [κ] ([leaf_contents_unblock]); the old body is given back
blocked at [κ], and its lazy ghost update takes the lender's claim ([gmb_claim_take], which
settles the lend if the owner has not moved yet). So the owner can move after [κ] without the
lender, and without a guard for the lifetime of the contents.

The instance and the types are abstract, related by an interface:
- the contents [c l (fv_top fv)] of the instance are the fancy root bytes of [ty] at [l]
  ([rfbytes], [Hc], [Hb]): the instance holds the fancy value without the tag of a trait
  object ([fv_top]), the bytes of the concrete value;
- the permission type has trivial bytes ([Hpf], [Hpz]: its frozen bytes are empty, and
  [Hpb]: they are related to every value [fp v]);
- its ownership predicate at [fv y] is the permission [gmb_b γ (fv_top (ty_fval y))] and the ownership
  predicate of [ty] at [y] ([HGf], which may settle a claim, and [HGb]; they are persistent
  hypotheses, so that they may depend on persistent facts such as the registry entry of the
  instance);
- the bytes mask of the instance is [lazyB].
The owner's share guard may have any step-index [n] (paid with [£ n], and [£ (1 + n)] prepaid
for the moves, see [gmb_lend_start]). *)

Section gmb_uniq.
  Context `{!typeG Σ}.
  Context {W : Type}.
  Context `{!gmbG Σ thin_ptr FValue W}.
  Context (ce : thin_ptr → FValue → W → iProp Σ).
  Context `{ce_timeless : !∀ l fv w, Timeless (ce l fv w)}.
  Local Notation c := (gmb_c ce).

  Lemma gmb_lend_uniq {𝔄p 𝔄} `{!Sized 𝔄p} (pty: type 𝔄p) (ty: type 𝔄) (fv: ~~𝔄 → ~~𝔄p) (fp: 𝔄 → 𝔄p)
      (fvp: FValue) γ (l lp: thin_ptr) (y: ~~𝔄) ξi d g idx κ tid E G n :
    Timeless G → (∃ fpi: 𝔄p → 𝔄, ∀ v, fpi (fp v) = v) → (∀ y π, vπ (fv y) π = fp (vπ y π)) →
    lazyE ⊆ E → gmb_bmask γ = lazyB →
    (∀ fv0, ty.(ty_fval) y = Some fv0 → c l (fv_top fv0) ⊢ rbytes ty y l) →
    (∀ fv0, rfbytes ty (syn_pmeta y) l fv0 ⊢ c l (fv_top fv0)) →
    (∀ v, pty.(ty_fval) v = Some fvp) → (∀ v, ⊢ vbytes_frz pty lp v []) →
    (∀ v, pbrel (fp v) []) →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ gmb_inv ce γ -∗
    □ (∀ y' d' g', ty_gho_own pty (fv y') d' g' tid ={lazyE}=∗
       ∃ fv0, ⌜ty.(ty_fval) y' = Some fv0⌝ ∗ gmb_b γ (fv_top fv0) ∗ ty_gho_own ty y' d' g' tid) -∗
    □ (∀ y' d' g' fv0, ⌜ty.(ty_fval) y' = Some fv0⌝ -∗ ⌜syn_pmeta y' = syn_pmeta y⌝ -∗
       gmb_b γ (fv_top fv0) ∗ ty_gho_own ty y' d' g' tid -∗ ty_gho_own pty (fv y') d' g' tid) -∗
    (@[κ] &&{↑NllftG; n}&&> gmb_a γ l) -∗ κ ⊑ ty_lft pty -∗ ty_lft pty ⊑ ty_lft ty -∗
    (G &&{↑NllftG}&&> @[κ]) -∗ G -∗ £ 5 -∗ £ n -∗ £ (1 + n) -∗
    uniq_body pty (fv y) ξi d g idx κ tid lp ={E}=∗ ∃ ζi ζidx,
      ⟨π, (π (uniq_prvar (fv y) ξi)).1 = fp ((π (uniq_prvar y ζi)).1)⟩ ∗
      uniq_body ty y ζi d g ζidx κ tid l ∗ G.
  Proof using All.
    iIntros (HT [fpi Hfpi] Hcomm HE Hbm Hc Hb Hfvp Hpz Hpb)
      "#LFT #PROPH #UNIQ #GI #HGf #HGb #Ga #In #Incl #Gk G £ Lcn Pre".
    iIntros "(%κp & %γo & #Inclp & (Gho & Tok) & ⧗ & #Bor)".
    have ?: ↑Nllft ∪ ↑prophN ⊆ E. { etrans; [|done]. rewrite /lazyE. set_solver. }
    iDestruct (lc_split 1 4 with "£") as "[£1 £3]".
    iMod (ghost_var_alloc (lstate_triv y)) as (γn) "[Ghn Ghn']".
    (* The old controller: [fp] of the value, and no bytes (the permission is zero-sized). *)
    set fπ := λ (cc: (uniq_cellₛ 𝔄)),
      ((fp cc.1, ([], (1%positive, (1%positive, 1%positive)))) : uniq_cellₛ 𝔄p).
    iMod (gmb_lend_proph_map_lazy ce E κ (uniq_prvar (fv y) ξi) (uniq_cell (fv y) d g γo) idx
      (uniq_gbody κp pty (syn_pmeta (fv y)) tid lp) (uniq_cell_tyi y) (uniq_cell y d g γn)
      (uniq_gbody κ ty (syn_pmeta y) tid l) fπ G γ l n
      with "LFT PROPH UNIQ GI Ga Lcn Pre £3 Gk [Gho Ghn' £1] G Tok Bor")
      as (ζi) "(#Obs & _ & Bor' & G)"; [done| | |].
    { intros v _. apply pc_cstr_uniq_intro; [|apply Hpb].
      change (sem_pmeta (fp v.1) = syn_pmeta (fv y)).
      by rewrite sem_pmeta_sized ?syn_pmeta_sized. }
    { (* the forward direction: force the payload of the permission, split the permission
         off its ownership predicate, and build the new body from the contents *)
      iIntros (G' wπ ?) "#G'k G' Body".
      iMod (uniq_gbody_triv_open with "Gho Body") as "(_ & Gho & Gho' & P)".
      iMod (uniq_payload_force with "[] G' £1 P") as "(G' & #⧖ & GhoP & _)"; [done| |].
      { iApply (guards_transitive with "G'k In"). }
      iDestruct ("HGf" with "GhoP") as "X".
      iMod (fupd_mask_mono with "X") as (fv0 Hfv0) "[B GhoC]"; [done|].
      iModIntro. iFrame "G'". iExists (fv_top fv0). iFrame "B". iIntros "C".
      iDestruct (Hc with "C") as "Pt"; [done|].
      iEval (rewrite /rbytes vbytes_own_frz) in "Pt". iDestruct "Pt" as (fbs) "Pt".
      iDestruct (vbytes_frz_pbrel with "Pt") as %Hfbs.
      iModIntro. iExists (uniq_cellπ y fbs d g γn).
      iSplitR. { iApply proph_obs_true=> π. by apply pc_cstr_cellπ. }
      iSplitL "Ghn' Pt GhoC".
      { iApply (uniq_gbody_triv_close _ _ _ _ _ _ fbs with "Ghn'"); [by intros|by intros|].
        iApply uniq_payload_at_intro_later. iNext. iFrame "⧖ GhoC Pt". }
      (* the way back, in the back-map: store the final new body lazily *)
      iIntros (ζi y' wζ' Eqζ) ">Pc Body #Dead".
      set ζ := uniq_prvar y ζi.
      change (syn_pmeta y'.1 = syn_pmeta y) in Eqζ.
      iEval (rewrite /uniq_gbody) in "Body".
      iMod (bi.later_exist_except_0 with "Body") as (p) "Body".
      iMod (bi.later_exist_except_0 with "Body") as (r) "(Ok & >%Hw0 & _ & C)".
      set lrn := prfn_place_v r (λ π, (wζ' π).1).
      set d1 := cell_d y'. set g1 := cell_g y'.
      set lr_old : place_rfn 𝔄p := PlaceProph (fv y'.1) (λ π, fp ((π ζ).1)) (λ _, []).
      iMod (ghost_var_update_halves (lstate (PatUniqBlocked κ) (inl lr_old)) with "Gho Gho'")
        as "[Gho _]".
      iModIntro.
      iExists (pat_ok κ p ∗ leaf_contents κ ty (syn_pmeta y) p r (λ π, (wζ' π).1)
        (λ π, (wζ' π).2.1) d1 g1 tid l)%I,
        (λ t, ∃ fv', ⌜fv_top fv' = t⌝ ∗ ⌜∃ x0, ty.(ty_fval) x0 = Some fv' ∧ syn_pmeta x0 = syn_pmeta y⌝ ∗
          ∃ fbs', ⌜∀ x1, ty.(ty_fval) x1 = Some fv' → ∀ π, pbrel (vπ x1 π) fbs'⌝ ∗
          guarded_upd lazyE @[ty_lft ty]
          (∃ d' g', ⧖(S d' `max` g') ∗ ofty_gho 0 ty lrn fv' d' g' tid))%I.
      iSplitL "Ok C". { iNext. iFrame. }
      iSplitR.
      { (* the settle law: force the bytes with the dead token *)
        iIntros "[#Ok C] #D". rewrite Hbm.
        iDestruct "D" as (κ') "[#Incl' #Dead']".
        iMod (llftl_incl_dead_implies_dead with "LFT Incl' Dead'") as "#†κ";
          [apply lazyB_NllftG|].
        iMod (leaf_contents_unblock with "LFT Ok †κ C") as (fv' fbs') "[B Upd]".
        iDestruct "B" as (x0 Hx0 Hpm) "B".
        iDestruct (vbytes_frz_pbrel_all with "B") as %Hall.
        iAssert (c l (fv_top fv')) with "[B]" as "C".
        { iApply Hb. iExists x0. do 2 (iSplit; [done|]). by iApply vbytes_frz_own. }
        iModIntro. iExists (fv_top fv'). iFrame "C". iExists fv'. iSplit; [done|].
        iSplit; [iPureIntro; by exists x0|].
        iExists fbs'. iSplit. { iPureIntro. intros x1 Hx1. apply Hall. by rewrite Hx1 Hx0. }
        iApply (guarded_upd_mono with "[] Upd"). iIntros "(%d' & %g' & ⧖' & Gh) !>".
        iExists d', g'. iFrame "⧖'". by iApply ofty_gho_b_gho. }
      (* the old body, blocked at [κ]: its lazy ghost update takes the claim *)
      iIntros "Cl". iNext. iExists (uniq_cell (fv y'.1) d1 g1 γo).
      iSplit. { iPureIntro. by rewrite !cell_pmeta_uniq_cell !syn_pmeta_sized. }
      rewrite uniq_gbody_cell. iExists (PatUniqBlocked κ), (inl lr_old). iFrame "Gho".
      iSplit; [iApply pat_ok_uniq_blocked; iExact "Inclp"|].
      iSplit. { iPureIntro. by apply prfn_den_ok_inl. }
      iExists fvp. rewrite /leaf_root_b /leaf_owned_lz /uniq_blocked_root /=. iSplitL; [|done].
      iSplit. { iApply proph_obs_true=> π. apply Hpb. }
      iIntros "#†κ". iModIntro. iExists fvp, [].
      iSplitR.
      { iExists (fv y'.1). iSplit; [done|]. iSplit; [iPureIntro; apply syn_pmeta_eq_sized|].
        iApply Hpz. }
      iIntros (G'' ?) "#G''ty G''".
      iMod (gmb_claim_take with "GI Cl") as (t) "[B (%fv' & <- & %Hx0 & %fbs' & %Hall & R)]".
      { rewrite Hbm /lazyE /lazyB. solve_ndisj. }
      iMod (guarded_upd_run with "[] G'' R") as "[$ (%d' & %g' & #⧖' & %x' & %Hx' & Rel & GhoC)]";
        [done| |].
      { iApply (guards_transitive with "G''ty Incl"). }
      iModIntro. iExists d', g'. iFrame "⧖'".
      iExists (fv x'). iSplit; [done|]. iSplitL "Rel Pc".
      { iApply (place_rfn_rel_brel lr_old (fv x') []).
        iDestruct (place_rfn_rel_eqz with "Rel") as "Eqz".
        rewrite /place_rfn_rel. iNext.
        iDestruct (uniq_ctrl_eqz_fst _ _ _ _ (vπ x') fbs' with "PROPH [] Pc [Eqz]") as "Eqz".
        { iApply proph_obs_true=> π. split; [|by apply Hall]. rewrite sem_pmeta_vπ Eqζ.
          have [x0 [Hx0a <-]] := Hx0. have Hx'a := Hx'.
          rewrite -!ty_fval_eq in Hx0a Hx'a. by eapply syn_fval_pmeta. }
        { iApply (proph_eqz_eq with "Eqz"); [|done]. fun_ext=>π /=.
          by rewrite (prfn_place_v_ok _ _ Hw0). }
        iDestruct (proph_eqz_constr fp fpi with "Eqz") as "Eqz"; [done|].
        iApply (proph_eqz_eq with "Eqz"); [done|]. fun_ext=>π /=. by rewrite Hcomm. }
      iApply "HGb"; [done| |]; [|iFrame].
      iPureIntro. destruct Hx0 as (x0 & Hx0 & <-). rewrite -!ty_fval_eq in Hx0 Hx'.
      by eapply syn_fval_pmeta. }
    iDestruct "Bor'" as (ζidx) "[Tok' #Bor']".
    iModIntro. iExists ζi, ζidx. iFrame "G".
    iSplitR. { iApply (proph_obs_impl with "Obs")=> π ->. done. }
    iExists κ, γn. iFrame "Tok' Bor' ⧗ Ghn". rewrite /uniq_pat_lft. iApply guards_refl.
  Qed.
End gmb_uniq.
