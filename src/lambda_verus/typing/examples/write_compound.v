From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs int value_ctx own struct place_own place_write
  uniq_bor place_puniq.
From lrust.typing Require Import tyapply uniq_util.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * Overwriting compound places

  A write overwrites any place that owns its bytes ([lty_forget]: no blocked,
  shared-blocked or reserved-blocked leaf outside the pointees of its pointers), compound
  places included, with a value of its folded type ([pctx_wty_keep]):
  - [overwrite_box_pair]: an unfolded pair (in an owned place) whose first field is an
    unfolded box whose pointee is lent to a reborrow ([OwnPtrLty 4 (UniqBlocked i32 α)]): the
    box (and the borrow of its pointee) is leaked, the pair becomes a leaf [OfTy];
  - [overwrite_uniq_pair]: the whole referent of a unique borrow, unfolded as a pair (the
    hole in [Uniq] mode): its body is switched to the leaf body of the pair at the new
    value. *)

Section write_compound.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Local Definition PL := c_layout [MInt i32; MInt i32].
  Local Definition QL := c_layout [MPtr; MInt i32].

  (** [*x = q] for [x: Box<(Box<i32>, i32)>], [*x] unfolded, [*( *x).0] lent at [α]. *)
  Local Notation Qₛ := (structₛ QL [boxₛ (intₛ i32); intₛ i32]).
  Local Notation Ko n := (POwn n (PHole: pctx Qₛ Qₛ)).
  Local Notation box_pair α :=
    (StructLty QL +[OwnPtrLty 4 (UniqBlocked i32t α); OfTy i32t]).

  Lemma overwrite_box_pair E L I n α p pb :
    typed_instr E L I
      +[p ◁ₗ pctx_plug (Ko n) (box_pair α); pb ◁ᵥ struct_ty QL +[own_ty 4 i32t; i32t]]
      (pctx_vexpr (Ko n) p <-{(ty_mty (struct_ty QL +[own_ty 4 i32t; i32t]))} pb)
      (λ _, +[p ◁ₗ pctx_plug (Ko n) (OfTy (struct_ty QL +[own_ty 4 i32t; i32t]))])
      (λ post '-[x; b], λ mask π, ∀ fb, syn_sbytes b fb →
        post -[(pctx_bset (Ko n) (pctx_set (Ko n) x.1 b) 0 fb, x.2)] mask π).
  Proof.
    eapply typed_instr_tr_impl; last first.
    { apply (type_write_place_instr _ _ _ p pb (Ko n) (box_pair α)
        (lty_fold (box_pair α)) (Ko n) (pctx_set (Ko n)) (λ _ _, True));
        [apply pctx_wty_keep; cbn; tauto|done|solve_typing]. }
    intros post [x [b []]] mask π H _. exact H.
  Qed.

  (** [*x = q] for [x: &'κ mut (i32, i32)], [*x] unfolded as a pair. *)
  Local Notation Pₛ := (structₛ PL [intₛ i32; intₛ i32]).
  Local Notation Ku κ := (PUniq κ (PHole: pctx Pₛ Pₛ)).
  Local Notation pair := (StructLty PL +[OfTy i32t; OfTy i32t]).

  Lemma overwrite_uniq_pair E L I κ p pb :
    lctx_lft_alive E L κ →
    typed_instr E L I
      +[p ◁ₗ pctx_plug (Ku κ) pair; pb ◁ᵥ struct_ty PL +[i32t; i32t]]
      (pctx_vexpr (Ku κ) p <-{(ty_mty (struct_ty PL +[i32t; i32t]))} pb)
      (λ _, +[p ◁ₗ pctx_plug (Ku κ) (OfTy (struct_ty PL +[i32t; i32t]))])
      (λ post '-[x; b], λ mask π,
        post -[(pctx_bset (Ku κ) (pctx_set (Ku κ) x.1 b) 0 (syn_cfbytes b), x.2)] mask π).
  Proof.
    intros Alv. eapply typed_instr_tr_impl; last first.
    { apply (type_write_place_nocell_instr _ _ _ p pb (Ku κ) pair
        (lty_fold pair) (Ku κ) (pctx_set (Ku κ)) (λ _ _, True));
        [apply pctx_wty_keep; cbn; tauto|done|solve_typing]. }
    intros post [x [b []]] mask π H _. exact H.
  Qed.
End write_compound.
