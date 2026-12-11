(** * Shared borrows of places, and places below shared references

  ** Shared borrows of a place

  A leaf [OfTy ty] of a place can be borrowed shared at a lifetime [α] (as RefinedRust's
  [type_borrow_shr]; the rule is [type_share_place_instr] of [place_fat.v], for any place):
  its points-to and its ownership predicate are borrowed at [α], the borrow of the
  points-to becomes a guard and the borrow of the ownership predicate is shared
  ([ty_share], whose steps are paid with later credits of the
  instruction). The leaf becomes _shared-blocked_, [ShrBlocked (OfTy ty) α] ([shr_blocked_owned]
  in [ltype.v]): its value does not change, it keeps the (persistent) sharing information,
  so that it can still be read ([type_read_place_instr] of [place_read.v]), and the
  inheritance of the borrow, which gives back the points-to and the ownership predicate
  once [α] has ended ([unblock_tctx_oplace_shr]; below unique borrows,
  [unblock_tctx_vplace_shr_deep] of [place_puniq.v]).

  ** Places below shared references

  The ownership of [&shr{κ} ty] is persistent, so the place type of the referent of a
  shared reference never changes: there is nothing to block or unblock. The subplaces
  below a shared reference are the read-only views [ShrLty] of [place_pshr.v] (fields,
  sums, owned pointers and unique borrows below the reference); a shared reference to a
  subplace is [type_share_place_instr] ([place_fat.v]), and reads below a shared reference
  are [type_read_place_instr] ([place_read.v]). This file also has the shared references
  to the fields of shared references to bytes (below). *)

From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export type ltype lpath place_own shr_bor.
From lrust.typing Require Import type_context programs lft_contexts uniq_util uniq_bor own bytes_layout value_ctx unit.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅: syn_type.

Section place_shr.
  Context `{!typeG Σ}.

  (** * Sharing the contents of a leaf *)

  (** Sharing the body of a unique borrow at [α ⊑ κ] while keeping the borrow (the whole
      referent of a unique borrow, [design_docs/deep-projection-rules.md]):
      the token of the borrow (at the trivial state, i.e. pinned to the current value [x]) is
      borrowed at [α]; its structural sharing ([proph_bor_tok_share_gen], as the sharing of
      [&uniq{κ} ty]) gives a borrow of the payload at [α ⊓ κ], whose bytes become a guard and
      whose ownership is shared ([ty_share], paid with later credits). The inheritance gives
      back the body at the same value, depths and index once [α] has ended.
      The structural sharing also gives a guard, by [@[α]], of the token of the prophecy
      variable of the borrow (used by the reservations of two-phase borrows,
      [reserved_uniq_ty]). *)
  Lemma uniq_body_share_tok {𝔄} E (ty: type 𝔄) x ξi d g idx κ α tid (l: loc) G :
    Timeless G → lazyE ⊆ E → ty_vvalid ty l x →
    llft_ctx -∗ α ⊑ κ -∗ α ⊑ ty_lft ty -∗ (G &&{↑NllftG}&&> @[α]) -∗ G -∗ £(d + 2) -∗
    uniq_body ty x ξi d g idx κ tid l ={E}=∗
      G ∗ vbytes_shr α (g+1) ty l x ∗ ty.(ty_shr) α x d g tid ∗ ty.(ty_gho_pers) x d g tid ∗
      (@[α] &&{↑NllftG; 1}&&> 1:[uniq_prvar x ξi]) ∗
      ([†α] ={lazyB}=∗ uniq_body ty x ξi d g idx κ tid l).
  Proof.
    iIntros (? HE Hv) "#LFT #Inclκ #Incl #Gα G (£d & £1 & £2) Body".
    have ?: ↑Nllft ⊆ E. { trans lazyE; [rewrite /lazyE; solve_ndisj|done]. }
    iDestruct "Body" as (κp γ) "(#Inclp & [Gh Tok] & ⧗ & #IBor)".
    iMod (llftl_borrow _ α (proph_bor_tok (uniq_prvar x ξi) (uniq_cell x d g γ) idx ∗
      ghost_var γ (1/2) (lstate_triv x)) with "LFT [Gh Tok]") as "[Bor Inh]"; [done|by iFrame|].
    iMod (proph_bor_tok_share_gen _ κ α (uniq_prvar x ξi) (uniq_cell x d g γ) idx
      (uniq_gbody κp ty (syn_pmeta x) tid l) (ghost_var γ (1/2) (lstate_triv x))
      (ghost_var γ (1/2) (lstate_triv x) ∗ ghost_var γ (1/2) (lstate_triv x) ∗
        guarded_upd lazyE @[ty_lft ty] (⧖(S d `max` g) ∗ ty.(ty_gho_own) x d g tid))
      (λ wπ, ⌜∀ π, (wπ π).1 = vπ x π ∧ (wπ π).2.1 = (wπ inhabitant).2.1⌝ ∗
        vbytes_frz ty l x (wπ inhabitant).2.1)%I
      with "LFT IBor [] Bor") as "(PBor & #TokG & %wπ0 & #BG)"; [done| |].
    { iIntros "!> !>" (wπ). rewrite uniq_gbody_triv_iff /uniq_payload_at. iSplit.
      - iIntros "(%Hw & %fbs & %Hb & $ & $ & B & $)". rewrite -(Hb inhabitant). iFrame "B".
        iPureIntro. intros π. by rewrite Hw !Hb.
      - iIntros "([%Hw B] & G1 & G2 & U)". iSplit; [iPureIntro; apply Hw|].
        iExists _. iSplit; [iPureIntro; apply Hw|]. iFrame. }
    iAssert (α ⊑ α ⊓ κ)%I as "#Inclακ".
    { iApply llftl_incl_glb; [iApply guards_refl|done]. }
    iAssert (G &&{↑NllftG}&&> @[α ⊓ κ])%I as "#Gακ".
    { iApply (guards_transitive with "Gα Inclακ"). }
    iAssert (α ⊓ κ ⊑ ty_lft ty)%I as "#Incl'".
    { iApply (llftl_incl_trans with "[] Incl"). iApply llftl_intersect_incl_l. }
    iMod (llftl_sep_split with "LFT PBor") as "[_ PBor]"; [done|].
    iMod (llftl_sep_split with "LFT PBor") as "[_ PBor]"; [done|].
    iAssert (vbytes_grd (@[α ⊓ κ]) (↑NllftG) 1 ty l x) as "#Pt".
    { iSplit; [done|]. iExists _. iApply (guards_transitive_left with "BG"). leaf_by_sep.
      iIntros "[% $]". by iIntros "$". }
    iMod (fractional.frac_split_guard_in_half with "G Gακ") as (γh) "[H1 [H2 [#Gh #Back]]]";
      [solve_ndisj|].
    iMod (llftl_bor_acc_guarded with "LFT PBor Gh H1") as "[Upd Close]"; [done|].
    iMod (lc_fupd_elim_later with "£1 Upd") as "Upd".
    iMod (guarded_upd_run with "[] H2 Upd") as "(H2 & #⧖ & Gho)"; [done| |].
    { iApply (guards_transitive with "Gh Incl'"). }
    iDestruct (ty_gho_pers_impl with "Gho") as "#Pers".
    iMod (fupd_mask_subseteq (↑Nllft)) as "Upd"; [done|].
    iMod ("Close" $! (ty.(ty_gho_own) x d g tid)%I with "[Gho]") as "[Gho H1]".
    { iSplitR; [|iNext; iFrame]. iIntros "!> GP !> !>". iApply guarded_upd_intro.
      iModIntro. by iFrame "⧖ GP". }
    iMod "Upd" as "_".
    iMod (fupd_mask_mono with "(Back H1 H2)") as "G"; [solve_ndisj|].
    iMod (ty_share with "LFT Incl' Pers Gακ G Gho") as "Upd"; [solve_ndisj..|].
    iMod (lc_step_fupdN_elim_later with "£d Upd") as ">[$ #Shr]".
    iModIntro. iSplitR.
    { iDestruct (vbytes_grd_trans with "Inclακ Pt") as "Pt'".
      iApply (vbytes_grd_later_mono with "Pt'"). lia. }
    iSplitR. { iDestruct (ty_shr_lft_mono with "Inclακ Shr") as "Shr'". by rewrite Nat.add_0_r. }
    iSplitR; [done|].
    iSplitR. { leaf_goal laters to (0 + 1). { lia. }
      iApply (guards_transitive_additive with "Inclακ TokG"). }
    iIntros "#†α". iMod (fupd_mask_mono with "(Inh †α)") as "Pl"; [rewrite /lazyB; solve_ndisj|].
    iMod (lc_fupd_elim_later with "£2 Pl") as "[Tk Gv]". iModIntro.
    iExists κp, γ. iFrame "Inclp ⧗ IBor". iFrame.
  Qed.

  (** The sharing predicate of [&shr{α} ty] at depth [S d'], from the guard of the
      points-to and the sharing predicate of [ty] at [d' g'], with
      [d' ≤ d'' ≤ D] and [g' ≤ D]. *)
  Lemma shr_bor_own_intro {𝔄} α (ty: type 𝔄) (l: loc) x d g D tid :
    d ≤ D → g ≤ S D → ptr_valid_range l (ty_bsize ty) →
    bytes_shr α (S D + 1) ty l x -∗
    ty.(ty_shr) α x d g tid -∗ (&shr{α} ty).(ty_gho_own) (l, x) (S D) (S D) tid.
  Proof.
    iIntros (?? Hv) "#Pt #Shr". have ? : Sized 𝔄 by apply (ptr_valid_range_Sized l); rewrite -(ty_bsize_eq ty).
    rewrite /= /by_succ shr_ty_own_sized ty_vvalid_sized. iFrame "Pt". iSplit; [done|].
    iApply (ty_shr_depth_mono with "Shr"); lia.
  Qed.
End place_shr.

(* Shared references to subplaces of a folded shared place are given by
   [type_share_place_instr] of [typing/place_fat.v] and by the field projections below. *)

(** * Fields of shared references to bytes

The referent of [&shr{κ} (struct_ty Lay tyl)] is the bytes of its fields at their offsets
and its padding ([bytes_own_struct]; frozen, [bytes_grd_struct_field]), so a shared reference to a field is the shared
reference at the offset of the field (a pointer offset, no load). *)
Section shr_ty_fields.
  Context `{!typeG Σ}.

  Lemma type_shr_ty_field_instr {𝔄lb 𝔄 𝔄la} κ Lay (tb: typel 𝔄lb) (ty: type 𝔄)
      (ta: typel 𝔄la) p E L I :
    typed_instr E L I +[p ◁ᵥ &shr{κ} (struct_ty Lay (tb h++ ty +:: ta))]
      (p +ₗ #(struct_off Lay (𝔄lb ++ 𝔄 :: 𝔄la) (length 𝔄lb)))%E
      (λ v, +[v ◁ᵥ &shr{κ} ty])
      (λ post '-[a], post -[((a.1 +ₗ struct_off Lay (𝔄lb ++ 𝔄 :: 𝔄la) (length 𝔄lb)),
        phd (psepr (Xl:=𝔄lb) a.2))]).
  Proof.
    iIntros (tid post mask iκs [[l x] []]) "_ _ _ _ _ _ $ $ [p _] Obs".
    wp_bind p. iApply (wp_val with "p"). iIntros (w d Hp Hw) "#⧖ #Own".
    inv_ptr_val Hw. wp_op.
    set o := struct_off Lay (𝔄lb ++ 𝔄 :: 𝔄la) (length 𝔄lb).
    iExists -[((l +ₗ o), phd (psepr x))]. iFrame "Obs". iSplit; [|done].
    destruct d as [|d]; [done|]. rewrite /= /by_succ.
    iDestruct "Own" as "(%Hv & #Pt & Shr)".
    rewrite ty_vvalid_sized in Hv. iEval (rewrite shr_ty_own_sized) in "Pt".
    have Hvo : ptr_valid_range (l +ₗ o) (ty_bsize ty).
    { eapply ptr_valid_range_shift; [done|]. rewrite !ty_bsize_eq. apply struct_off_bound. }
    have ? : Sized 𝔄 by apply (ptr_valid_range_Sized (l +ₗ o)); rewrite -(ty_bsize_eq ty).
    rewrite tctx_val_val. iExists (S d). iFrame "⧖". iSplit; [iPureIntro; by eapply syn_val_at_loc_valid|].
    rewrite /= /by_succ ty_vvalid_sized shr_ty_own_sized. iSplit; [done|].
    iEval (rewrite fields_ty_shr_app) in "Shr".
    iDestruct "Shr" as "[_ [$ _]]".
    by iApply (bytes_grd_struct_field with "Pt").
  Qed.
End shr_ty_fields.
