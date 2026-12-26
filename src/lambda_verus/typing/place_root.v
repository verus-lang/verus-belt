(** * Boxes as owned places with the pointee at the root (fat leaves)

  The pointee of the root owned pointer of a place rooted at an owned location ([oplace_own])
  is at a _fat position_: a leaf there holds the root bytes of its value ([ltype_vown],
  [rleaf_owned_s] of [ltype.v]), so it may be of an unsized type, e.g. the whole slice of a box
  [b: Box<[T]>], [p ◁ₗown{n} OfTy (slice_ty ty)] (see
  [design_docs/layout-meta-and-slices.md], §12.3).

  A box of any type is a place with its pointee at the root ([tctx_own_to_oplace_gen] of [place_own.v],
  [tctx_oplace_to_own]); the whole slice at the root is the slice place of its elements
  ([tctx_oplace_ofty_to_slice], [tctx_oplace_slice_to_ofty]). The leaf at the root, of any
  type, is shared or mutably borrowed whole ([&*b], [&mut *b]) by the generic rules
  ([type_share_place_instr], [type_borrow_place_instr] at [POwn n PHole]: the program is the
  root pointer itself, [pctx_vptr]), whose
  fat cases use the lemmas below ([shr_bor_own_vintro]). *)

From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export type ltype lpath vplace place_own place_shr place_share place_puniq
  slice_own_place.
From lrust.typing Require Import type_context programs lft_contexts uniq_util uniq_bor own shr_bor
  bytes_layout value_ctx unit freeable_util slice.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅: syn_type.

Section place_root.
  Context `{!typeG Σ}.

  (** * The whole slice at the root and the slice place of its elements *)

  Lemma tctx_oplace_ofty_to_slice {𝔄} `{!Sized 𝔄} E L p n (ty: type 𝔄) :
    tctx_incl E L +[p ◁ₗown{n} OfTy (slice_ty ty)] +[p ◁ₗown{n} SliceLty (OfTy ty)]
      (λ post '-[x], post -[(x.1, [])]).
  Proof.
    eapply tctx_incl_ext;
      [eapply tctx_incl_trans; [apply tctx_oplace_to_own|apply tctx_own_slice_to_oplace]|].
    by intros ? [? []] ??.
  Qed.

  Lemma tctx_oplace_slice_to_ofty {𝔄} `{!Sized 𝔄} E L p n (ty: type 𝔄) :
    tctx_incl E L +[p ◁ₗown{n} SliceLty (OfTy ty)] +[p ◁ₗown{n} OfTy (slice_ty ty)]
      (λ post '-[x], post -[(x.1, [])]).
  Proof.
    eapply tctx_incl_ext;
      [eapply tctx_incl_trans; [apply tctx_oplace_slice_to_own|by apply tctx_own_to_oplace_gen; right]|].
    by intros ? [? []] ??.
  Qed.

  (** * Sharing the whole pointee *)

  (** The ownership of [&shr{α} ty] at a pointee of any type. *)
  Lemma shr_bor_own_vintro {𝔄} α (ty: type 𝔄) (l: thin_ptr) x d g D tid :
    d ≤ D → g ≤ S D → ty_vvalid ty l x → vptr_ok l x -∗
    vbytes_shr α (S D + 1) ty l x -∗
    ty.(ty_shr) α x d g tid -∗ (&shr{α} ty).(ty_gho_own) (l, x) (S D) (S D) tid.
  Proof.
    iIntros (?? Hv) "#Vp #Pt #Shr". rewrite /= /by_succ /shr_ty_own. iFrame "Pt Vp". iSplit; [done|].
    iApply (ty_shr_depth_mono with "Shr"); lia.
  Qed.

End place_root.
