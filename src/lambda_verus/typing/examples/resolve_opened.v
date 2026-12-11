From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs int value_ctx place_own place_write place_opened
  place_res_rslv uniq_bor place_puniq.
From lrust.typing Require Import tyapply uniq_util.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * Resolving the contents of an opened place below a unique borrow

  Below an opened node the contents are an owned place: they can be resolved
  ([type_resolve_place_instr] at a context [PctxMovable], as in an owned place), and the
  resolved leaf can be overwritten ([pctx_wty_res]), as in an owned place. For [x: &mut i32], instruction by instruction:
  [p ◁ₗ UniqLty (OfTy i32) κ] → open → [UniqLty (OpenedLty (OfTy i32) i32 κ _) κ] → resolve
  the contents → [… OpenedLty (OfRes i32) …] → write an [i32] → [… OpenedLty (OfTy i32) …] →
  close → [UniqLty (OfTy i32) κ]; and the same for the field [p.1] of [p: &mut (i32, i32)]. *)

Section resolve_opened.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Local Definition PL := c_layout [MInt i32; MInt i32].

  Local Notation E := ([]: elctx).
  Local Notation L0 κ := ([κ ⊑ₗ{0%nat} []]: llctx).
  Local Notation L1 κ := ([κ ⊑ₗ{1%nat} []]: llctx).
  Local Notation κl κ := ([(κ, [])]: list (lft * list lft)).

  (** ** The whole referent *)

  Local Notation Kw κ := (PUniq κ PHole).
  Local Notation Kw1 κ := (PUniq κ (POpened i32t κ (κl κ) PHole)).

  Lemma open_whole κ I p :
    typed_ctx_instr E (L0 κ) I +[p ◁ₗ pctx_plug (Kw κ) (OfTy i32t)] (Seq Skip Skip) (L1 κ) I
      (const +[p ◁ₗ pctx_plug (Kw κ) (OpenedLty (OfTy i32t) i32t κ (κl κ))]) (λ post '-[x], post -[x]).
  Proof.
    apply (type_open_vplace_instr _ _ _ _ p (Kw κ) (OfTy i32t) κ (κl κ)); [done|done| | | |].
    - eapply (lctx_lft_alive_count_local' _ _ _ _ 0 0); [done|apply lctx_lft_alive_count_nil|done|done].
    - simpl. solve_typing.
    - solve_typing.
    - solve_lty_wf_to.
  Qed.

  Lemma resolve_whole κ I p :
    typed_instr E (L1 κ) I +[p ◁ₗ pctx_plug (Kw1 κ) (OfTy i32t)] (place_resolve.skipn 2)
      (const +[p ◁ₗ pctx_plug (Kw1 κ) (OfRes i32t)])
      (λ post '-[x], λ mask π, True → post -[x] mask π).
  Proof.
    apply (type_resolve_place_instr _ _ _ p (Kw1 κ) (OfTy i32t) (OfRes i32t) 1 (λ _ _ _ _, True));
      [|by intros []|solve_lty_wf_to|done].
    eapply lty_res_impl; [apply lty_res_ofty, resolve_keep_just|done].
  Qed.

  Lemma write_whole κ I p pb :
    typed_instr E (L1 κ) I +[p ◁ₗ pctx_plug (Kw1 κ) (OfRes i32t); pb ◁ᵥ i32t]
      (pctx_vexpr (Kw1 κ) p <-{(ty_mty i32t)} pb)
      (λ _, +[p ◁ₗ pctx_plug (Kw1 κ) (OfTy i32t)])
      (λ post '-[x; b], λ mask π, True →
        post -[(pctx_bset (Kw1 κ) (pctx_set (Kw1 κ) x.1 b) 0 (syn_cfbytes b), x.2)] mask π).
  Proof.
    apply (type_write_place_nocell_instr _ _ _ p pb (Kw1 κ) (OfRes i32t) i32t (Kw1 κ) (pctx_set (Kw1 κ))
      (λ _ _, True)); [by apply pctx_wty_res|apply lty_wres_res|solve_typing].
  Qed.

  Lemma close_whole κ I p :
    typed_ctx_instr E (L1 κ) I +[p ◁ₗ pctx_plug (Kw κ) (OpenedLty (OfTy i32t) i32t κ (κl κ))]
      (Seq Skip Skip) (L0 κ) I (const +[p ◁ₗ pctx_plug (Kw κ) (OfTy i32t)]) (λ post '-[x], post -[x]).
  Proof.
    apply (type_close_vplace_instr _ _ _ _ p (Kw κ) (OfTy i32t) i32t κ (κl κ)); [done|done|done| | |].
    - by eapply (llctx_release_cons _ _ 0); [|apply llctx_release_nil].
    - solve_typing.
    - solve_lty_wf_to.
  Qed.

  (** ** A field of the referent *)

  Local Notation K0 κ := (PUniq κ (PField PL +[OfTy i32t] PHole +[])).
  Local Notation K1 κ := (PUniq κ (PField PL +[OfTy i32t] (POpened i32t κ (κl κ) PHole) +[])).

  Lemma open_field κ I p :
    typed_ctx_instr E (L0 κ) I +[p ◁ₗ pctx_plug (K0 κ) (OfTy i32t)] (Seq Skip Skip) (L1 κ) I
      (const +[p ◁ₗ pctx_plug (K0 κ) (OpenedLty (OfTy i32t) i32t κ (κl κ))]) (λ post '-[x], post -[x]).
  Proof.
    apply (type_open_vplace_instr _ _ _ _ p (K0 κ) (OfTy i32t) κ (κl κ)); [done|done| | | |].
    - eapply (lctx_lft_alive_count_local' _ _ _ _ 0 0); [done|apply lctx_lft_alive_count_nil|done|done].
    - simpl. solve_typing.
    - solve_typing.
    - solve_lty_wf_to.
  Qed.

  Lemma resolve_field κ I p :
    typed_instr E (L1 κ) I +[p ◁ₗ pctx_plug (K1 κ) (OfTy i32t)] (place_resolve.skipn 2)
      (const +[p ◁ₗ pctx_plug (K1 κ) (OfRes i32t)])
      (λ post '-[x], λ mask π, True → post -[x] mask π).
  Proof.
    apply (type_resolve_place_instr _ _ _ p (K1 κ) (OfTy i32t) (OfRes i32t) 1 (λ _ _ _ _, True));
      [|by intros []|solve_lty_wf_to|done].
    eapply lty_res_impl; [apply lty_res_ofty, resolve_keep_just|done].
  Qed.

  Lemma write_field κ I p pb :
    typed_instr E (L1 κ) I +[p ◁ₗ pctx_plug (K1 κ) (OfRes i32t); pb ◁ᵥ i32t]
      (pctx_vexpr (K1 κ) p <-{(ty_mty i32t)} pb)
      (λ _, +[p ◁ₗ pctx_plug (K1 κ) (OfTy i32t)])
      (λ post '-[x; b], λ mask π, True →
        post -[(pctx_bset (K1 κ) (pctx_set (K1 κ) x.1 b) 0 (syn_cfbytes b), x.2)] mask π).
  Proof.
    apply (type_write_place_nocell_instr _ _ _ p pb (K1 κ) (OfRes i32t) i32t (K1 κ) (pctx_set (K1 κ))
      (λ _ _, True)); [by apply pctx_wty_res|apply lty_wres_res|solve_typing].
  Qed.

  Lemma close_field κ I p :
    typed_ctx_instr E (L1 κ) I +[p ◁ₗ pctx_plug (K0 κ) (OpenedLty (OfTy i32t) i32t κ (κl κ))]
      (Seq Skip Skip) (L0 κ) I (const +[p ◁ₗ pctx_plug (K0 κ) (OfTy i32t)]) (λ post '-[x], post -[x]).
  Proof.
    apply (type_close_vplace_instr _ _ _ _ p (K0 κ) (OfTy i32t) i32t κ (κl κ)); [done|done|done| | |].
    - by eapply (llctx_release_cons _ _ 0); [|apply llctx_release_nil].
    - solve_typing.
    - solve_lty_wf_to.
  Qed.
End resolve_opened.
