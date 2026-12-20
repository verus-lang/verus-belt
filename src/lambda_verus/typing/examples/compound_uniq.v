From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit value_ctx own shr_bor uniq_util uniq_bor place_own place_share place_share_comp place_puniq.
From lrust.typing Require Import place_fat place_read place_res_ops place_res_rslv bytes_comb.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * Sharing and reading the whole referent of a unique borrow as a compound
    ([design_docs/compound-read-share.md], §6)

For [x: &mut S] whose field [( *x).f] is shared at [β] (the place
[PUniq κ (StructLty L +[…; ShrBlocked _ β; …])]):
- [&*x] at [α ⊑ β] ([type_share_place_instr] with a compound whole referent,
  [lty_sleaf_comp]): the referent becomes [ShrBlocked _ α], in the body of the borrow (its
  state [PatShrBlocked α _], [vroot_bacc_cpd]); two steps ([lty_num_skips]);
- [x] given up while [&*x] is live ([giveup_whole_uniq]): its prophecy is resolved to the
  current value of [*x];
- [*x] read whole from its shared view ([type_read_place_instr] with [lty_rleaf_shrblk]); the
  place does not change;
- after [α], the referent is given back ([unblock_tctx_vplace_shr_deep]); after [β], the field
  shared at [β] ([unblock_tctx_vplace_shr_deep]).
The structs: [(i32, i32)] (no padding) and [(u8, u32)] ([repr(C)]: three padding bytes after
the [u8]). *)

Section compound_uniq.
  Context `{!typeG Σ}.

  Notation u8t := (int_ty u8).
  Notation u32t := (int_ty u32).
  Notation i32t := (int_ty i32).

  (* [(i32, i32)] and [(u8, u32)], laid out by [repr(C)]. *)
  Local Definition PL := c_layout [MInt i32; MInt i32].
  Local Definition Pt := struct_ty PL +[i32t; i32t].
  Local Definition QL := c_layout [MInt u8; MInt u32].
  Local Definition Qt := struct_ty QL +[u8t; u32t].

  Local Notation E := ([]: elctx).
  Local Notation Lu α β κ := ([α ⊑ₗ [β]; β ⊑ₗ [κ]; κ ⊑ₗ []]: llctx).
  Local Notation Lb β κ := ([β ⊑ₗ [κ]; κ ⊑ₗ []]: llctx).

  (** ** [x: &mut (i32, i32)] with [( *x).0] shared at [β] *)

  Local Notation KP κ := (PUniq κ (PHole (𝔅:=structₛ PL [intₛ i32; intₛ i32]))).
  Local Notation PL0 β := (StructLty PL +[ShrBlocked (OfTy i32t) β; OfTy i32t]).
  Local Notation PL1 α β := (ShrBlocked (PL0 β) α).

  (** [&*x]. *)
  Lemma share_whole_uniq α β κ I p :
    typed_instr E (Lu α β κ) I +[p ◁ₗ pctx_plug (KP κ) (PL0 β)]
      (skips 2 (&ˢ (pctx_vptr (KP κ) p))%E)
      (λ v, +[v ◁ᵥ &shr{α} Pt; p ◁ₗ pctx_plug (KP κ) (PL1 α β)])
      (λ post '-[x], post -[(pctx_vloc (KP κ) (lty_size (PL0 β)) x.1, pctx_get (KP κ) x.1); x]).
  Proof.
    apply (type_share_place_instr _ _ _ p (KP κ) α (PL0 β) (lty_fold (PL0 β)) (PL1 α β));
      [done| |simpl; solve_typing..].
    cbn [pctx_sleaf]. apply lty_sleaf_comp; [done|done|done|solve_typing|solve_lty_shrok].
  Qed.

  (** [x] given up while [&*x] is live ([type_giveup_vplace_uniq_instr] at the shared-blocked
      compound whole referent): the prophecy of [x] is resolved to the current value of [*x];
      the shared reference [&*x] stays. *)
  Lemma giveup_whole_uniq α β κ I p :
    typed_instr E (Lu α β κ) I +[p ◁ₗ pctx_plug (KP κ) (PL1 α β)] (Skip;; #☠)%E (λ _, +[])
      (λ post '-[x], λ mask π,
        uniq_bor_future (𝔄:=structₛ PL [intₛ i32; intₛ i32]) x.1 π =
          prfn_den (lty_rfn (PL1 α β) (uniq_bor_current (𝔄:=structₛ PL [intₛ i32; intₛ i32]) x.1) x.2 []) π →
        post -[] mask π).
  Proof. apply type_giveup_vplace_uniq_instr; [solve_typing|simpl; solve_typing|done]. Qed.

  (** [*x], while [&*x] is live. *)
  Lemma read_whole_uniq α β κ I p :
    typed_instr E (Lu α β κ) I +[p ◁ₗ pctx_plug (KP κ) (PL1 α β)]
      (!ᶜ{ty_mty Pt} (pctx_vexpr (KP κ) p))
      (λ v, +[v ◁ᵥ Pt; p ◁ₗ pctx_plug (KP κ) (PL1 α β)])
      (λ post '-[x], post -[pctx_get (KP κ) x.1; x]).
  Proof.
    apply (type_read_place_instr _ _ _ p (KP κ) (PL1 α β) Pt (lty_rlft (PL1 α β))); [|apply _|solve_typing|].
    - cbn [pctx_rleaf]. apply (lty_rleaf_shrblk (PL0 β) α); solve_lty_shrin.
    - simpl. solve_typing.
  Qed.

  (** After [α]: the field [( *x).1] and the padding are given back. *)
  Lemma unblock_whole_uniq α β κ p :
    unblock_tctx E (Lb β κ) α +[p ◁ₗ pctx_plug (KP κ) (PL1 α β)] +[p ◁ₗ pctx_plug (KP κ) (PL0 β)]
      (λ π '(x -:: _), λ '(x' -:: _), x' = x ∧ True).
  Proof.
    apply (unblock_tctx_vplace_shr_deep p α (KP κ) (PL0 β) +[] +[] E (Lb β κ) (λ _ _ _, True));
      [simpl; solve_typing|apply unblock_tctx_nil].
  Qed.

  (** After [β]: the field [( *x).0] is given back; [x] is unblocked. *)
  Lemma unblock_field_uniq β κ p :
    unblock_tctx E [κ ⊑ₗ []] β
      +[p ◁ₗ pctx_plug (PUniq κ (GPField PL false +[] (PHole (𝔅:=intₛ i32)) +[OfTy i32t]))
          (ShrBlocked (OfTy i32t) β)]
      +[p ◁ₗ pctx_plug (PUniq κ (GPField PL false +[] (PHole (𝔅:=intₛ i32)) +[OfTy i32t]))
          (OfTy i32t)]
      (λ π '(x -:: _), λ '(x' -:: _), x' = x ∧ True).
  Proof.
    have H := unblock_tctx_vplace_shr_deep p β
      (PUniq κ (GPField PL false +[] (PHole (𝔅:=intₛ i32)) +[OfTy i32t])) (OfTy i32t) +[] +[]
      E [κ ⊑ₗ []] (λ _ _ _, True).
    apply (H Σ _ _ _); clear H; [simpl; solve_typing|apply unblock_tctx_nil].
  Qed.

  (** ** [x: &mut (u8, u32)] with [( *x).1] shared at [β] *)

  Local Notation KQ κ := (PUniq κ (PHole (𝔅:=structₛ QL [intₛ u8; intₛ u32]))).
  Local Notation QL0 β := (StructLty QL +[OfTy u8t; ShrBlocked (OfTy u32t) β]).
  Local Notation QL1 α β := (ShrBlocked (QL0 β) α).

  (** [&*x]. *)
  Lemma share_whole_uniq_padded α β κ I p :
    typed_instr E (Lu α β κ) I +[p ◁ₗ pctx_plug (KQ κ) (QL0 β)]
      (skips 2 (&ˢ (pctx_vptr (KQ κ) p))%E)
      (λ v, +[v ◁ᵥ &shr{α} Qt; p ◁ₗ pctx_plug (KQ κ) (QL1 α β)])
      (λ post '-[x], post -[(pctx_vloc (KQ κ) (lty_size (QL0 β)) x.1, pctx_get (KQ κ) x.1); x]).
  Proof.
    apply (type_share_place_instr _ _ _ p (KQ κ) α (QL0 β) (lty_fold (QL0 β)) (QL1 α β));
      [done| |simpl; solve_typing..].
    cbn [pctx_sleaf]. apply lty_sleaf_comp; [done|done|done|solve_typing|solve_lty_shrok].
  Qed.

  (** [*x], while [&*x] is live. *)
  Lemma read_whole_uniq_padded α β κ I p :
    typed_instr E (Lu α β κ) I +[p ◁ₗ pctx_plug (KQ κ) (QL1 α β)]
      (!ᶜ{ty_mty Qt} (pctx_vexpr (KQ κ) p))
      (λ v, +[v ◁ᵥ Qt; p ◁ₗ pctx_plug (KQ κ) (QL1 α β)])
      (λ post '-[x], post -[pctx_get (KQ κ) x.1; x]).
  Proof.
    apply (type_read_place_instr _ _ _ p (KQ κ) (QL1 α β) Qt (lty_rlft (QL1 α β))); [|apply _|solve_typing|].
    - cbn [pctx_rleaf]. apply (lty_rleaf_shrblk (QL0 β) α); solve_lty_shrin.
    - simpl. solve_typing.
  Qed.

  (** After [α]: the field [( *x).0] and the padding are given back. *)
  Lemma unblock_whole_uniq_padded α β κ p :
    unblock_tctx E (Lb β κ) α +[p ◁ₗ pctx_plug (KQ κ) (QL1 α β)] +[p ◁ₗ pctx_plug (KQ κ) (QL0 β)]
      (λ π '(x -:: _), λ '(x' -:: _), x' = x ∧ True).
  Proof.
    apply (unblock_tctx_vplace_shr_deep p α (KQ κ) (QL0 β) +[] +[] E (Lb β κ) (λ _ _ _, True));
      [simpl; solve_typing|apply unblock_tctx_nil].
  Qed.
End compound_uniq.
