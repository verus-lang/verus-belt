From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit value_ctx own shr_bor uniq_util uniq_bor place_own place_share place_share_comp slice_ty.
From lrust.typing Require Import place_fat place_read place_res_ops bytes_comb tyapply.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * Sharing and reading an array place split into parts as a whole
([design_docs/compound-read-share.md], §5.10)

The pointee of [x: Box<[i32; 4]>] as the slice place of the array, split into parts
([AsSliceLty 4 i32 (ConcatLty …)]), with one element shared at [β]:
- [&*x] at [α ⊑ β] ([type_share_place_instr], [lty_sleaf_comp]): the place becomes
  [ShrBlocked _ α]; [lty_num_skips] steps (one for each unblocked element and the node);
- the same with the split point of the first part at the value of a path [vi]
  ([VariableLength]), the parts being arrays of [px_len] elements;
- [*x] read as a whole ([type_read_place_instr], [lty_rleaf_comp] with [crleaf_asslice]);
- after [α], the place shared at [α] is unblocked ([unblock_tctx_vplace_comp], [cunblk_shr]). *)

Section compound_slice.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Notation i32ₛ := (intₛ i32).

  Local Notation E := ([]: elctx).
  Local Notation L α β := ([α ⊑ₗ [β]; β ⊑ₗ []]: llctx).

  (** The pointee of the box, split after its first and second elements; the second one is
      shared at [β]. *)
  Local Notation Xs β := (AsSliceLty 4 i32t (ConcatLty (ArrayLty 1 (OfTy i32t))
    (ConcatLty (ArrayLty 1 (ShrBlocked (OfTy i32t) β)) (ArrayLty 2 (OfTy i32t)) (ConstLength 1))
    (ConstLength 1))).
  Local Notation Xs' α β := (ShrBlocked (Xs β) α).

  (** [&*x] for [x: Box<[i32; 4]>] whose element [1] is shared at [β]: three steps, one for
      each unblocked element. *)
  Lemma share_array_whole α β I p :
    let K := POwn 16 (PHole (𝔅:=arrayₛ 4 i32ₛ)) in
    typed_instr E (L α β) I +[p ◁ₗ pctx_plug K (Xs β)] (skips (lty_num_skips (Xs β)) (&ˢ (pctx_vptr K p))%E)
      (λ v, +[v ◁ᵥ &shr{α} (array_ty 4 i32t); p ◁ₗ pctx_plug K (Xs' α β)])
      (λ post '-[x], post -[(pctx_vloc K (lty_size (Xs β)) x.1, pctx_get K x.1); x]).
  Proof.
    intros K. apply (type_share_place_instr _ _ _ p K α (Xs β) (lty_fold (Xs β)) (Xs' α β));
      [done| |simpl; solve_typing..].
    subst K. cbn [pctx_sleaf]. apply lty_sleaf_comp; [done|done|done|solve_typing|solve_lty_shrok].
  Qed.

  (** The same, split at the value of the path [vi]: the parts are arrays of
      [px_len (VariableLength vi) 0] and [3 - px_len (VariableLength vi) 0] elements. *)
  Local Notation k vi := (px_len (VariableLength (of_val vi)) 0).
  Local Notation Ys vi β := (AsSliceLty 4 i32t (ConcatLty (ArrayLty (k vi) (OfTy i32t))
    (ConcatLty (ArrayLty 1 (ShrBlocked (OfTy i32t) β)) (ArrayLty (3 - k vi) (OfTy i32t)) (ConstLength 1))
    (VariableLength (of_val vi)))).
  Local Notation Ys' vi α β := (ShrBlocked (Ys vi β) α).

  Lemma share_array_whole_path α β I p (vi: val) :
    let K := POwn 16 (PHole (𝔅:=arrayₛ 4 i32ₛ)) in
    typed_instr E (L α β) I +[p ◁ₗ pctx_plug K (Ys vi β)]
      (skips (lty_num_skips (Ys vi β)) (&ˢ (pctx_vptr K p))%E)
      (λ v, +[v ◁ᵥ &shr{α} (array_ty 4 i32t); p ◁ₗ pctx_plug K (Ys' vi α β)])
      (λ post '-[x], post -[(pctx_vloc K (lty_size (Ys vi β)) x.1, pctx_get K x.1); x]).
  Proof.
    intros K. apply (type_share_place_instr _ _ _ p K α (Ys vi β) (lty_fold (Ys vi β)) (Ys' vi α β));
      [done| |simpl; solve_typing..].
    subst K. cbn [pctx_sleaf]. apply lty_sleaf_comp; [done|done|done|solve_typing|solve_lty_shrok].
  Qed.

  (** [*x] for [x: Box<[i32; 4]>] whose element [1] is shared at [β]: the array is read
      whole; the place does not change. *)
  Lemma read_array_whole β I p :
    let K := POwn 16 (PHole (𝔅:=arrayₛ 4 i32ₛ)) in
    typed_instr E [β ⊑ₗ []] I +[p ◁ₗ pctx_plug K (Xs β)] (!ᶜ{ty_mty (array_ty 4 i32t)} (pctx_vexpr K p))
      (λ v, +[v ◁ᵥ array_ty 4 i32t; p ◁ₗ pctx_plug K (Xs β)])
      (λ post '-[x], post -[pctx_get K x.1; x]).
  Proof.
    intros K. apply (type_read_place_instr _ _ _ p K (Xs β) (array_ty 4 i32t) (lty_rlft (Xs β)));
      [|apply _|].
    - apply (lty_rleaf_comp (Xs β)); [done|]. apply crleaf_asslice; [done|apply _|done|].
      apply scrleaf_concat; [done|apply scrleaf_array, crleaf_ofty; apply _| |done].
      apply scrleaf_concat; [done|apply scrleaf_array, crleaf_shrblk; [apply _|done]| |done].
      apply scrleaf_array, crleaf_ofty; apply _.
    - simpl. solve_typing.
  Qed.

  (** After [α], the elements of the owned place [p ◁ₗown{16} Xs' α β] shared at [α] are
      unblocked. *)
  Lemma unblock_array_whole α β p :
    ∃ f, unblock_tctx E (L α β) α +[p ◁ₗown{16} pctx_plug PHole (Xs' α β)]
      +[p ◁ₗown{16} pctx_plug PHole (Xs β)] f.
  Proof.
    eexists. apply (unblock_tctx_vplace_comp p α (POwn 16 PHole) (Xs' α β) (Xs β)); [|by left|apply unblock_tctx_nil].
    apply cunblk_shr. solve_lty_shrin.
  Qed.
End compound_slice.
