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

  (** The sharing predicate of [&shr{α} ty] at depth [S d'], from the alignment of [l], the
      guard of the points-to and the sharing predicate of [ty] at [d' g'], with
      [d' ≤ d'' ≤ D] and [g' ≤ D]. *)
  Lemma shr_bor_own_intro {𝔄} α (ty: type 𝔄) (l: thin_ptr) x d g D tid :
    d ≤ D → g ≤ S D → ptr_valid_range l (ty_bsize ty) → thin_ptr_aligned l (ty_align ty) →
    bytes_shr α (S D + 1) ty l x -∗
    ty.(ty_shr) α x d g tid -∗ (&shr{α} ty).(ty_gho_own) (l, x) (S D) (S D) tid.
  Proof.
    iIntros (?? Hv Hal) "#Pt #Shr". have ? : Sized 𝔄 by apply (ptr_valid_range_Sized l); rewrite -(ty_bsize_eq ty).
    rewrite /= /by_succ shr_ty_own_sized ty_vvalid_sized vptr_ok_Sized -(ty_align_eq ty).
    iFrame "Pt". iSplit; [done|]. iSplit; [done|].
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
      (p +ₗ #(struct_offset Lay (𝔄lb ++ 𝔄 :: 𝔄la) (length 𝔄lb)))%E
      (λ v, +[v ◁ᵥ &shr{κ} ty])
      (λ post '-[a], post -[((a.1 +ₗ struct_offset Lay (𝔄lb ++ 𝔄 :: 𝔄la) (length 𝔄lb)),
        phd (psepr (Xl:=𝔄lb) a.2))]).
  Proof.
    iIntros (tid post mask iκs [[l x] []]) "_ _ _ _ _ _ $ $ [p _] Obs".
    wp_bind p. iApply (wp_val with "p"). iIntros (w d Hp Hw) "#⧖ #Own".
    inv_ptr_val Hw. wp_op.
    set o := struct_offset Lay (𝔄lb ++ 𝔄 :: 𝔄la) (length 𝔄lb).
    iExists -[((l +ₗ o), phd (psepr x))]. iFrame "Obs". iSplit; [|done].
    destruct d as [|d]; [done|]. rewrite /= /by_succ.
    iDestruct "Own" as "(%Hv & #Vp & #Pt & Shr)".
    iDestruct "Vp" as "[%Hal _]". apply lm_vmty_aligned in Hal.
    rewrite ty_vvalid_sized in Hv. iEval (rewrite shr_ty_own_sized) in "Pt".
    have Hvo : ptr_valid_range (l +ₗ o) (ty_bsize ty).
    { eapply ptr_valid_range_shift; [done|]. rewrite !ty_bsize_eq. apply struct_offset_bound. }
    have ? : Sized 𝔄 by apply (ptr_valid_range_Sized (l +ₗ o)); rewrite -(ty_bsize_eq ty).
    rewrite tctx_val_val. iExists (S d). iFrame "⧖". iSplit; [iPureIntro; by eapply syn_val_at_thin_ptr_valid|].
    rewrite /= /by_succ ty_vvalid_sized shr_ty_own_sized. iSplit; [done|].
    iSplit.
    { rewrite vptr_ok_Sized. iPureIntro.
      apply thin_ptr_aligned_struct_field; [|done]. by rewrite lookup_app_r // Nat.sub_diag. }
    iEval (rewrite fields_ty_shr_app) in "Shr".
    iDestruct "Shr" as "[_ [$ _]]".
    by iApply (bytes_grd_struct_field with "Pt").
  Qed.
End shr_ty_fields.
