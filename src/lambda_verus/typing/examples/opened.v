From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs int value_ctx place_own place_write place_memcpy place_opened slice unit sum union base_type uniq_bor place_puniq.
From lrust.typing Require Import tyapply uniq_util.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * Opened places below a unique borrow ([design_docs/opened-leaves.md], §6)

  Example 2 of the design document, instruction by instruction: [fn g(p: &mut (i32, i32))] with
  [let b = p.1; p.1 = c;]: the field [p.1] is opened (the count of the local lifetime [κ]
  goes up), moved out (it is a moved-out leaf below the unique borrow), re-initialized, and
  closed (the count goes down). *)

Section opened.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Local Definition Pl : syn_typel := [intₛ i32; intₛ i32].
  Local Definition PL := c_layout [MInt i32; MInt i32].

  Local Notation E := ([]: elctx).
  (** The local lifetime [κ] of the borrow, before and while the field is open. *)
  Local Notation L0 κ := ([κ ⊑ₗ{0%nat} []]: llctx).
  Local Notation L1 κ := ([κ ⊑ₗ{1%nat} []]: llctx).
  Local Notation κl κ := ([(κ, [])]: list (lft * list lft)).

  (** The field [p.1] of the referent. *)
  Local Notation K0 κ := (PUniq κ (PField PL +[OfTy i32t] PHole +[])).
  (** The contents of the opened field. *)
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

  Lemma move_field κ I p :
    typed_instr E (L1 κ) I +[p ◁ₗ pctx_plug (K1 κ) (OfTy i32t)] (!ᵐ{(ty_mty i32t)} (pctx_vexpr (K1 κ) p))
      (λ v, +[v ◁ᵥ i32t; p ◁ₗ pctx_plug (K1 κ) (Moved i32t)])
      (λ post '-[x], post -[pctx_get (K1 κ) x.1; x]).
  Proof.
    apply (type_move_place_instr _ _ _ p (K1 κ) i32t); solve_typing.
  Qed.

  Lemma reinit_field κ I p pb :
    typed_instr E (L1 κ) I +[p ◁ₗ pctx_plug (K1 κ) (Moved i32t); pb ◁ᵥ i32t]
      (pctx_vexpr (K1 κ) p <-{(ty_mty i32t)} pb)
      (λ _, +[p ◁ₗ pctx_plug (K1 κ) (OfTy i32t)])
      (λ post '-[x; b], λ mask π, True →
        post -[(pctx_bset (K1 κ) (pctx_set (K1 κ) x.1 b) 0 (syn_cfbytes b), x.2)] mask π).
  Proof.
    apply (type_write_place_nocell_instr _ _ _ p pb (K1 κ) (Moved i32t) i32t (K1 κ) (pctx_set (K1 κ))
      (λ _ _, True)); [by apply pctx_wty_moved|apply lty_wres_moved|solve_typing].
  Qed.

  (** Moving the bytes of the opened field into a moved-out box (memcpy-move); [PctxMovable]
      is computed. *)
  Local Notation Kb := (POwn 4 (PHole (𝔅:=intₛ i32))).
  Lemma memcpy_move_field κ I pd p :
    typed_instr E (L1 κ) I +[pd ◁ₗ pctx_plug Kb (Moved i32t); p ◁ₗ pctx_plug (K1 κ) (OfTy i32t)]
      (pctx_vexpr Kb pd <-ᵇ{(ty_mty i32t)} pctx_vexpr (K1 κ) p)
      (λ _, +[pd ◁ₗ pctx_plug Kb (OfTy i32t); p ◁ₗ pctx_plug (K1 κ) (Moved i32t)])
      (λ post '-[xd; xs], λ mask π, True →
        ∀ fb, syn_vfbytes_ok (pctx_get (K1 κ) xs.1) fb →
        (∀ fb'', pctx_bget (K1 κ) (syn_bsize (intₛ i32)) xs.1 = Some fb'' → fb = fb'') →
        post -[(pctx_bset Kb (pctx_set Kb xd.1 (pctx_get (K1 κ) xs.1)) 0 fb, xd.2); xs] mask π).
  Proof.
    apply (type_memcpy_move_place_instr _ _ _ pd p Kb (Moved i32t) Kb (pctx_set Kb)
      (λ _ _, True) (K1 κ) i32t); [by apply pctx_wty_moved|apply lty_wres_moved|solve_typing|solve_typing].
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

  (** Example 3: [q: &mut &mut (i32, i32)], opening [( **q).1] at [κ' ⊓ κ]: the counts of both
      lifetimes go up. *)
  Local Notation K0n κ' κ := (PUniq κ' (PUniq κ (PField PL +[OfTy i32t] PHole +[]))).
  Lemma open_nested_field κ' κ I p :
    typed_ctx_instr E [κ' ⊑ₗ{0%nat} []; κ ⊑ₗ{0%nat} []] I +[p ◁ₗ pctx_plug (K0n κ' κ) (OfTy i32t)]
      (Seq Skip Skip) [κ' ⊑ₗ{1%nat} []; κ ⊑ₗ{1%nat} []] I
      (const +[p ◁ₗ pctx_plug (K0n κ' κ) (OpenedLty (OfTy i32t) i32t (κ' ⊓ κ) [(κ', []); (κ, [])])])
      (λ post '-[x], post -[x]).
  Proof.
    apply (type_open_vplace_instr _ _ _ _ p (K0n κ' κ) (OfTy i32t) (κ' ⊓ κ) [(κ', []); (κ, [])]);
      [done|done| | | |].
    - apply (lctx_lft_alive_count_intersect _ _ [κ' ⊑ₗ{1%nat} []; κ ⊑ₗ{0%nat} []] _ _ _ [(κ', [])] [(κ, [])]).
      + eapply (lctx_lft_alive_count_local' _ _ _ _ 0 0); [done|apply lctx_lft_alive_count_nil|done|done].
      + eapply (lctx_lft_alive_count_local' _ _ _ _ 1 1); [done|apply lctx_lft_alive_count_nil|done|done].
    - simpl. solve_typing.
    - solve_typing.
    - solve_lty_wf_to.
  Qed.

  (** Example 5: the element of a slice of one element, [( *s)[0]] for [s: &mut [i32]] split
      to one element ([PElem]). *)
  Local Notation K0e κ := (PUniq κ (PElem (0%Z: ~~ (intₛ i32)) PHole)).
  Lemma open_elem κ I p :
    typed_ctx_instr E (L0 κ) I +[p ◁ₗ pctx_plug (K0e κ) (OfTy i32t)] (Seq Skip Skip) (L1 κ) I
      (const +[p ◁ₗ pctx_plug (K0e κ) (OpenedLty (OfTy i32t) i32t κ (κl κ))]) (λ post '-[x], post -[x]).
  Proof.
    apply (type_open_vplace_instr _ _ _ _ p (K0e κ) (OfTy i32t) κ (κl κ)); [done|done| | | |].
    - eapply (lctx_lft_alive_count_local' _ _ _ _ 0 0); [done|apply lctx_lft_alive_count_nil|done|done].
    - simpl. solve_typing.
    - solve_typing.
    - solve_lty_wf_to.
  Qed.

  (** Example 1: the whole referent, [fn f(x: &mut i32) { let t = *x; *x = c; }]: the borrow
      is opened at [PUniq κ PHole], moved out, re-initialized and closed. *)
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

  Lemma move_whole κ I p :
    typed_instr E (L1 κ) I +[p ◁ₗ pctx_plug (Kw1 κ) (OfTy i32t)] (!ᵐ{(ty_mty i32t)} (pctx_vexpr (Kw1 κ) p))
      (λ v, +[v ◁ᵥ i32t; p ◁ₗ pctx_plug (Kw1 κ) (Moved i32t)])
      (λ post '-[x], post -[pctx_get (Kw1 κ) x.1; x]).
  Proof.
    apply (type_move_place_instr _ _ _ p (Kw1 κ) i32t); solve_typing.
  Qed.

  Lemma reinit_whole κ I p pb :
    typed_instr E (L1 κ) I +[p ◁ₗ pctx_plug (Kw1 κ) (Moved i32t); pb ◁ᵥ i32t]
      (pctx_vexpr (Kw1 κ) p <-{(ty_mty i32t)} pb)
      (λ _, +[p ◁ₗ pctx_plug (Kw1 κ) (OfTy i32t)])
      (λ post '-[x; b], λ mask π, True →
        post -[(pctx_bset (Kw1 κ) (pctx_set (Kw1 κ) x.1 b) 0 (syn_cfbytes b), x.2)] mask π).
  Proof.
    apply (type_write_place_nocell_instr _ _ _ p pb (Kw1 κ) (Moved i32t) i32t (Kw1 κ) (pctx_set (Kw1 κ))
      (λ _ _, True)); [by apply pctx_wty_moved|apply lty_wres_moved|solve_typing].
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

  (** An unsized whole referent, [s: &mut [i32]], opened and closed. *)
  Lemma open_close_slice κ I p :
    typed_ctx_instr E (L0 κ) I +[p ◁ₗ pctx_plug (Kw κ) (OfTy (slice_ty i32t))] (Seq Skip Skip) (L1 κ) I
      (const +[p ◁ₗ pctx_plug (Kw κ) (OpenedLty (OfTy (slice_ty i32t)) (slice_ty i32t) κ (κl κ))])
      (λ post '-[x], post -[x]) ∧
    typed_ctx_instr E (L1 κ) I
      +[p ◁ₗ pctx_plug (Kw κ) (OpenedLty (OfTy (slice_ty i32t)) (slice_ty i32t) κ (κl κ))]
      (Seq Skip Skip) (L0 κ) I (const +[p ◁ₗ pctx_plug (Kw κ) (OfTy (slice_ty i32t))])
      (λ post '-[x], post -[x]).
  Proof.
    split.
    - apply (type_open_vplace_instr _ _ _ _ p (Kw κ) (OfTy (slice_ty i32t)) κ (κl κ)); [done|done| | | |].
      + eapply (lctx_lft_alive_count_local' _ _ _ _ 0 0); [done|apply lctx_lft_alive_count_nil|done|done].
      + simpl. solve_typing.
      + solve_typing.
      + solve_lty_wf_to.
    - apply (type_close_vplace_instr _ _ _ _ p (Kw κ) (OfTy (slice_ty i32t)) (slice_ty i32t) κ (κl κ)); [done|done|done| | |].
      + by eapply (llctx_release_cons _ _ 0); [|apply llctx_release_nil].
      + solve_typing.
      + solve_lty_wf_to.
  Qed.
  (** Example 4: an enum payload, [x: &mut Option<i32>] at [Some]: open the payload, move it
      out and back, close. *)
  Local Definition OL := tagged_layout [zst_mty; syn_mty (intₛ i32)].
  Local Notation Ks0 κ := (PUniq κ (PSum OL +[(); i32t]%T 1%fin (0%Z: ~~ (intₛ i32)) PHole)).
  Local Notation Ks1 κ :=
    (PUniq κ (PSum OL +[(); i32t]%T 1%fin (0%Z: ~~ (intₛ i32)) (POpened i32t κ (κl κ) PHole))).

  Lemma open_payload κ I p :
    typed_ctx_instr E (L0 κ) I +[p ◁ₗ pctx_plug (Ks0 κ) (OfTy i32t)] (Seq Skip Skip) (L1 κ) I
      (const +[p ◁ₗ pctx_plug (Ks0 κ) (OpenedLty (OfTy i32t) i32t κ (κl κ))]) (λ post '-[x], post -[x]).
  Proof.
    apply (type_open_vplace_instr _ _ _ _ p (Ks0 κ) (OfTy i32t) κ (κl κ)); [done|done| | | |].
    - eapply (lctx_lft_alive_count_local' _ _ _ _ 0 0); [done|apply lctx_lft_alive_count_nil|done|done].
    - simpl. solve_typing.
    - solve_typing.
    - solve_lty_wf_to.
  Qed.

  Lemma move_payload κ I p :
    typed_instr E (L1 κ) I +[p ◁ₗ pctx_plug (Ks1 κ) (OfTy i32t)] (!ᵐ{(ty_mty i32t)} (pctx_vexpr (Ks1 κ) p))
      (λ v, +[v ◁ᵥ i32t; p ◁ₗ pctx_plug (Ks1 κ) (Moved i32t)])
      (λ post '-[x], post -[pctx_get (Ks1 κ) x.1; x]).
  Proof.
    apply (type_move_place_instr _ _ _ p (Ks1 κ) i32t); solve_typing.
  Qed.

  Lemma reinit_payload κ I p pb :
    typed_instr E (L1 κ) I +[p ◁ₗ pctx_plug (Ks1 κ) (Moved i32t); pb ◁ᵥ i32t]
      (pctx_vexpr (Ks1 κ) p <-{(ty_mty i32t)} pb)
      (λ _, +[p ◁ₗ pctx_plug (Ks1 κ) (OfTy i32t)])
      (λ post '-[x; b], λ mask π, True →
        post -[(pctx_bset (Ks1 κ) (pctx_set (Ks1 κ) x.1 b) 0 (syn_cfbytes b), x.2)] mask π).
  Proof.
    apply (type_write_place_nocell_instr _ _ _ p pb (Ks1 κ) (Moved i32t) i32t (Ks1 κ) (pctx_set (Ks1 κ))
      (λ _ _, True)); [by apply pctx_wty_moved|apply lty_wres_moved|solve_typing].
  Qed.

  Lemma close_payload κ I p :
    typed_ctx_instr E (L1 κ) I +[p ◁ₗ pctx_plug (Ks0 κ) (OpenedLty (OfTy i32t) i32t κ (κl κ))]
      (Seq Skip Skip) (L0 κ) I (const +[p ◁ₗ pctx_plug (Ks0 κ) (OfTy i32t)]) (λ post '-[x], post -[x]).
  Proof.
    apply (type_close_vplace_instr _ _ _ _ p (Ks0 κ) (OfTy i32t) i32t κ (κl κ)); [done|done|done| | |].
    - by eapply (llctx_release_cons _ _ 0); [|apply llctx_release_nil].
    - solve_typing.
    - solve_lty_wf_to.
  Qed.

  (** A union field ([PUnionF], no valid sibling), [u: &mut U] for [union U { a: i32, b: i32 }]:
      open [u.a], move it out (a moved-out union field below a unique borrow, inside the opened
      node: [ptr::read(&u.a)]), re-initialize it ([ptr::write(&mut u.a, c)]), close. *)
  Local Definition Ul : syn_typel := [intₛ i32; intₛ i32].
  Local Definition UL := c_union_layout (syn_mty <$> Ul).
  Local Notation Unone := (+[None; None] : hlist (λ 𝔄, option (lty 𝔄)) Ul).
  Local Notation Ku0 κ := (PUniq κ (PUnionF UL +[i32t; i32t] Unone 0%fin (0%Z: ~~ (intₛ i32)) PHole)).
  Local Notation Ku1 κ :=
    (PUniq κ (PUnionF UL +[i32t; i32t] Unone 0%fin (0%Z: ~~ (intₛ i32)) (POpened i32t κ (κl κ) PHole))).

  Lemma open_union_field κ I p :
    typed_ctx_instr E (L0 κ) I +[p ◁ₗ pctx_plug (Ku0 κ) (OfTy i32t)] (Seq Skip Skip) (L1 κ) I
      (const +[p ◁ₗ pctx_plug (Ku0 κ) (OpenedLty (OfTy i32t) i32t κ (κl κ))]) (λ post '-[x], post -[x]).
  Proof.
    apply (type_open_vplace_instr _ _ _ _ p (Ku0 κ) (OfTy i32t) κ (κl κ)); [done|done| | | |].
    - eapply (lctx_lft_alive_count_local' _ _ _ _ 0 0); [done|apply lctx_lft_alive_count_nil|done|done].
    - simpl. solve_typing.
    - solve_typing.
    - solve_lty_wf_to.
  Qed.

  Lemma move_union_field κ I p :
    typed_instr E (L1 κ) I +[p ◁ₗ pctx_plug (Ku1 κ) (OfTy i32t)] (!ᵐ{(ty_mty i32t)} (pctx_vexpr (Ku1 κ) p))
      (λ v, +[v ◁ᵥ i32t; p ◁ₗ pctx_plug (Ku1 κ) (Moved i32t)])
      (λ post '-[x], post -[pctx_get (Ku1 κ) x.1; x]).
  Proof.
    apply (type_move_place_instr _ _ _ p (Ku1 κ) i32t); solve_typing.
  Qed.

  Lemma reinit_union_field κ I p pb :
    typed_instr E (L1 κ) I +[p ◁ₗ pctx_plug (Ku1 κ) (Moved i32t); pb ◁ᵥ i32t]
      (pctx_vexpr (Ku1 κ) p <-{(ty_mty i32t)} pb)
      (λ _, +[p ◁ₗ pctx_plug (Ku1 κ) (OfTy i32t)])
      (λ post '-[x; b], λ mask π, True →
        post -[(pctx_bset (Ku1 κ) (pctx_set (Ku1 κ) x.1 b) 0 (syn_cfbytes b), x.2)] mask π).
  Proof.
    apply (type_write_place_nocell_instr _ _ _ p pb (Ku1 κ) (Moved i32t) i32t (Ku1 κ) (pctx_set (Ku1 κ))
      (λ _ _, True)); [by apply pctx_wty_moved|apply lty_wres_moved|solve_typing].
  Qed.

  Lemma close_union_field κ I p :
    typed_ctx_instr E (L1 κ) I +[p ◁ₗ pctx_plug (Ku0 κ) (OpenedLty (OfTy i32t) i32t κ (κl κ))]
      (Seq Skip Skip) (L0 κ) I (const +[p ◁ₗ pctx_plug (Ku0 κ) (OfTy i32t)]) (λ post '-[x], post -[x]).
  Proof.
    apply (type_close_vplace_instr _ _ _ _ p (Ku0 κ) (OfTy i32t) i32t κ (κl κ)); [done|done|done| | |].
    - by eapply (llctx_release_cons _ _ 0); [|apply llctx_release_nil].
    - solve_typing.
    - solve_lty_wf_to.
  Qed.

  (** Example 6: a live reborrow [&mut p.1] at [α ⊑ κ] inside the opened field, and
      closing with the blocked leaf. *)
  Local Notation L1b κ α := ([α ⊑ₗ{0%nat} [κ]; κ ⊑ₗ{1%nat} []]: llctx).
  Local Notation L0b κ α := ([α ⊑ₗ{0%nat} [κ]; κ ⊑ₗ{0%nat} []]: llctx).

  Lemma borrow_opened κ α I p :
    typed_instr E (L1b κ α) I +[p ◁ₗ pctx_plug (K1 κ) (OfTy i32t)] (&ᵘ (pctx_vptr (K1 κ) p))
      (λ w, +[w ◁ᵥ &uniq{α} i32t; p ◁ₗ pctx_plug (K1 κ) (UniqBlocked i32t α)])
      (λ post '-[x], λ mask π, ∀ m1: ~~ (uniq_borₛ (intₛ i32)),
        uniq_bor_current m1 = pctx_get (K1 κ) x.1 →
        post -[m1; (x.1, (pctx_vpath (K1 κ), uniq_bor_ξi m1) :: x.2)] mask π).
  Proof. apply (type_borrow_place_instr _ _ _ p (K1 κ) α i32t); [done|solve_typing..]. Qed.

  Lemma close_uniq_blocked κ α I p :
    typed_ctx_instr E (L1b κ α) I
      +[p ◁ₗ pctx_plug (K0 κ) (OpenedLty (UniqBlocked i32t α) i32t κ (κl κ))]
      (Seq Skip Skip) (L0b κ α) I (const +[p ◁ₗ pctx_plug (K0 κ) (UniqBlocked i32t α)])
      (λ post '-[x], post -[x]).
  Proof.
    apply (type_close_vplace_instr _ _ _ _ p (K0 κ) (UniqBlocked i32t α) i32t κ (κl κ));
      [done|done|done| | |].
    - by eapply (llctx_release_cons _ _ 1); [|apply llctx_release_nil].
    - solve_typing.
    - solve_lty_wf_to.
  Qed.

  (** The moved-out field of example 2 retyped inside the opened node (here to the empty
      type [base] of the same model type and back): the folded type of the opened node does
      not change. *)
  Lemma retype_moved κ I p :
    typed_ctx_instr E (L1 κ) I +[p ◁ₗ pctx_plug (K0 κ) (OpenedLty (Moved i32t) i32t κ (κl κ))]
      (Seq Skip Skip) (L1 κ) I
      (const +[p ◁ₗ pctx_plug (K0 κ) (OpenedLty (Moved (base: type (intₛ i32))) i32t κ (κl κ))])
      (λ post '-[x], post -[x]).
  Proof.
    apply (type_change_opened_vplace_instr _ _ _ p (K0 κ) (Moved i32t) (Moved base) i32t κ (κl κ));
      [done|done|apply opened_conv_moved|done|done| | |].
    - by apply lty_blk_ok_same.
    - solve_typing.
    - solve_lty_wf_to.
  Qed.
End opened.
