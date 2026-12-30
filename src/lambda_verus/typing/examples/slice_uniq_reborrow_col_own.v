From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int value_ctx own slice uniq_bor place_resolve
  place_read place_write.
From lrust.typing Require Import uniq_util tyapply place_fat place_proj_cases place_puniq place_view
  place_res_rslv slice_uniq_place slice_elem_place slice_focus_place slice_absorb_place place_ghost
  slice_uniq_col slice_uniq_absorb slice_uniq_unblock minirust_ops.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * A reborrow of the referent of a unique borrow inside an element of a slice in a box

[set_ref_box_col] is [set_ref_col] of [slice_uniq_column.v] for [b: &mut Box<[(&mut u64,
u64)]>]: the slice place is the pointee of the box below the borrow, in [Owned] mode. The borrows
[.0] are unfolded at once ([type_vplace_slice_uniq_unfold_own_instr]), the element [i] focused,
[*b[i].0] reborrowed at a local lifetime [γ], the other elements absorbed by the phantom of the
reborrow in [Owned] mode ([type_vplace_slice_uniq_absorb_own_instr]), the referent written through
the reborrow, the reborrow resolved. When [γ] ends, the column is unblocked at once
([unblock_tctx_vplace_slice_ucol_own]), the borrows folded back
([type_vplace_slice_uniq_fold_own_instr]) and [b] given up. *)

Section slice_uniq_reborrow_col_own.
  Context `{!typeG Σ}.

  Notation u64t := (int_ty u64).
  Notation u64ₛ := (intₛ u64).
  Local Definition ML := c_layout [syn_mty (uniq_borₛ u64ₛ); MInt u64].
  Local Definition Ml := [uniq_borₛ u64ₛ; u64ₛ].
  Local Definition Mt β := struct_ty ML (+[(&uniq{β} u64t)%T; u64t] : typel Ml).
  Local Definition Mₛ := structₛ ML Ml.
  Local Definition M0 β : lty Mₛ :=
    StructLty ML (hmap (λ _ ty, OfTy ty) (+[(&uniq{β} u64t)%T; u64t] : typel Ml)).

  (** The field [.0] of a pair. *)
  Notation Kf0 := (PField ML +[] PHole +[OfTy u64t]).
  (** The element place type with the borrow [.0] unfolded. *)
  Notation MU β := (pctx_plug Kf0 (UniqLty (OfTy u64t) β)).
  (** The referent of the field [.0] of the focused element [i]. *)
  Notation Kref β vi wd := (PSliceAt (MU β) (VariableLength (of_val vi)) (wd: ~~ Mₛ)
    (PField ML +[] (PUniq β PHole) +[OfTy u64t])).
  (** The pointee of the box referent of a unique borrow. *)
  Notation Kb α := (PUniq α (POwn 0 PHole)).
  (** The place [( **b)[i].0] of the pointer [b], and the referent of its borrow. *)
  Notation fst b i := ((PEIndex (VariableLength i) (syn_bsize Mₛ)
    ((PEVal b) .*{boxₛ (sliceₛ Mₛ)} .*{sliceₛ Mₛ})) .[struct_offset ML Ml 0]).
  Notation rf b i := ((fst b i) .*{u64ₛ}).

  Lemma Kref_box_vptr α β (vb vi: val) wd :
    pctx_vptr (PUniq α (POwn 0 (Kref β vi wd))) vb = pe_ptr (rf vb vi).
  Proof. done. Qed.

  (** The fold of the column changes only the depths and the indices of the values of the borrows,
      which no denotation reads. *)
  Lemma imap_rel {A B} (R: A → A → Prop) (L ys': list A) (h: nat → A → B) :
    (∀ j y y', R y y' → h j y' = h j y) → Forall2 R L ys' → imap h ys' = imap h L.
  Proof.
    intros Hh HF. revert h Hh. induction HF as [|y y' L ys' Hy _ IH]; intros h Hh; [done|].
    rewrite !imap_cons. f_equal; [by apply Hh|]. apply (IH (λ j, h (S j))). intros j. apply Hh.
  Qed.

  Lemma imap_zip_with_eq {A B C D} (h: nat → C → D) (f: A → B → C) (g: nat → A → D) (xs: list A)
      (zs: list B) :
    length zs = length xs → (∀ j x z, xs !! j = Some x → zs !! j = Some z → h j (f x z) = g j x) →
    imap h (zip_with f xs zs) = imap g xs.
  Proof.
    intros Hl H. apply list_eq=> j. rewrite !list_lookup_imap lookup_zip_with.
    destruct (xs !! j) as [x|] eqn:Hx; simpl; [|done].
    destruct (zs !! j) as [z|] eqn:Hz; simpl.
    - f_equal. by apply H.
    - exfalso. apply lookup_ge_None in Hz. apply lookup_lt_Some in Hx. lia.
  Qed.

  (*
  ```
  fn set_ref_box_col<'a, 'b>(b: &'a mut Box<[(&'b mut u64, u64)]>, i: usize, v: u64) {
      'γ: { let r = &mut *b[i].0; *r = v; }    // the reborrow ends
  }
  ```
  *)
  Definition set_ref_box_col : expr := (
    Skip;;                                                           (* b as a place *)
    Seq Skip Skip;;                                                  (* the box *b unfolded *)
    Seq Skip Skip;;                                                  (* its pointee as a slice place *)
    Seq Skip Skip;;                                                  (* the elements unfolded *)
    skips (max_usize * 2) (Seq Skip Skip);;                          (* the borrows ( **b)[_].0 unfolded *)
    Seq Skip Skip;;                                                  (* focus on ( **b)[i] *)
    Newlft;;                                                         (* γ *)
    let: "r" := &ᵘ (pe_ptr (rf "b" "i")) in                          (* &mut *b[i].0, at γ *)
    skips max_usize (Seq Skip Skip);;                                (* absorb *)
    Skip;;                                                           (* r as a place *)
    pe_addr ((PEVal "r") .*{u64ₛ}) <-{MInt u64} "v";;                (* *r = v *)
    Skip;;                                                           (* drop r *)
    Endlft;;                                                         (* end γ: unblock the column *)
    Seq Skip Skip;;                                                  (* the borrows ( **b)[_].0 folded *)
    (Skip;; #☠);;                                                    (* give up b *)
    jump: "return" [])%E.

  Definition ret_unit : predl_trans' [] (Π! []) := λ post '-[], post -[].

  (** RustHorn's specification: the final slice in the box is its current value (in the
      denotations of the elements) with the referent of [b[i].0] set to [v] (the final value of
      [b[i].0] unchanged). *)
  Definition set_ref_box_col_spec :
      predl_trans' [uniq_borₛ (boxₛ (sliceₛ Mₛ)); intₛ usize; u64ₛ] (Π! []) :=
    λ post '-[b; i; v], λ mask π, (Z.to_nat i < length (uniq_bor_current b).2)%nat ∧
      ((uniq_bor_future b π).2 = imap (λ j (y: ~~ Mₛ), if decide (j = Z.to_nat i)
          then -[(v, (vπ (phd y: ~~ (uniq_borₛ u64ₛ)) π).2); vπ (phd (ptl y): ~~ u64ₛ) π]
          else vπ y π) (uniq_bor_current b).2 →
        post -[] mask π).

  Lemma set_ref_box_col_type ϝ α β (kr vb vi vv: val) (wd: ~~ Mₛ) :
    ⊢ typed_body [ϝ ⊑ₑ α; α ⊑ₑ β] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [kr ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 0, +[] } ret_unit]
        +[vb ◁ᵥ &uniq{α} (own_slice (Mt β)); vi ◁ᵥ int_ty usize; vv ◁ᵥ u64t]
        (subst "return" kr (subst "b" vb (subst "i" vi (subst "v" vv set_ref_box_col))))
        set_ref_box_col_spec.
  Proof.
    rewrite /set_ref_box_col. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vb α (own_slice (Mt β))). }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_unfold_vplace_own_any_instr _ _ _ vb (PUniq α PHole) 0 (slice_ty (Mt β)));
          [by right|solve_typing]).
      tyseq (apply (type_vplace_ofty_to_slice_instr _ _ _ vb (Kb α) (Mt β)); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_unfold_struct_instr _ _ _ vb ML (Kb α)
          (+[(&uniq{β} u64t)%T; u64t] : typel Ml)); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_uniq_unfold_own_instr _ _ _ vb (Kb α) Kf0 u64t β);
          [done|done|done|done|solve_typing|solve_typing]).
      tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ vb (Kb α) PHole (MU β) vi);
          [done|done|by intros|done|done|done|solve_typing]).
      cbn [pctx_plug].
      tyapply (type_newlft [α]). iIntros (γ).
      (* &mut *b[i].0, at γ *)
      tylet (rewrite -(Kref_box_vptr α β vb vi wd);
          apply (type_borrow_place_instr _ _ _ vb (PUniq α (POwn 0 (Kref β vi wd))) γ u64t);
          [done|solve_typing|simpl; solve_typing..]).
      iIntros (vr); pe_simpl_subst.
      cbn [pctx_plug].
      (* the other elements absorbed *)
      tyseq (apply (type_vplace_slice_uniq_absorb_own_instr _ _ _ vb (Kb α) Kf0 u64t γ β
          (VariableLength vi)); [done|done|done|done|done|solve_typing|solve_typing|solve_typing]).
      (* r as a place, *r = v, r as a borrow, r dropped *)
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vr γ u64t). }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vr vv (PUniq γ PHole) (OfTy u64t) u64t);
          [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_vplace_to_uniq. }
      tyapply type_seq.
      { apply (type_resolve_val_instr vr (&uniq{γ} u64t)). apply uniq_bor.uniq_resolve. solve_typing. }
      { solve_typing. } { reflexivity. }
      (* end γ: unblock the column .0 *)
      tyapply (type_endlft _ _ _ _ γ).
      { solve_typing. }
      { simpl. eapply unblock_tctx_impl; last first.
        { apply (unblock_tctx_vplace_slice_ucol_own _ (Kb α) Kf0 u64t γ β);
            [done|done|done|solve_typing|solve_typing|]. apply unblock_tctx_nil. }
        intros π xl xl' H. exact H. }
      tyseq (apply (type_vplace_slice_uniq_fold_own_instr _ _ _ vb (Kb α) Kf0 u64t β);
          [done|done|done|done|solve_typing]).
      tyseq (apply (type_giveup_vplace_uniq_instr _ _ _ vb α (OwnPtrLty 0 (SliceLty (M0 β))));
          [solve_typing|simpl; solve_typing|done]).
      ty_jump_ret.
    }
    intros post [b [i [v []]]] mask π. simpl.
    rewrite /trans_upper /trans_tail /ret_unit /=.
    intros [Hi Hspec]. split; [exact Hi|].
    set ii := match eval_path vi with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    intros Hii m1 Hm1 _ fb _ d g idx Hres [x' []] (Hζ & (zs & Hl & Hx' & Hz) & _) ys' Hys Hfin.
    destruct m1 as [[[[[l1 y1] ζ1] d1] g1] idx1].
    cbn [uniq_bor_ξi uniq_bor_current uniq_bor_set_current uniq_bor_set_meta] in *.
    (* r was resolved: its final value is v. *)
    have Hres' : (π (uniq_prvar (𝔄:=u64ₛ) v ζ1)).1 = v := Hres.
    destruct x' as [x1 ζm']. cbn in Hx', Hys, Hfin |- *. subst x1.
    destruct b as [[[[[lb [[bl bbs] ys]] ξb] db] gb] ib].
    cbn [uniq_bor_current uniq_bor_set_current Datatypes.fst Datatypes.snd] in *.
    apply Hspec.
    apply (f_equal Datatypes.snd) in Hfin. cbn [Datatypes.snd] in Hfin.
    rewrite fmap_imap in Hfin. erewrite (imap_rel _ _ ys') in Hfin; last exact Hys.
    2: { intros j' y y' (dd & gg & ix & ->). by destruct y as [[[[[[? ?] ?] ?] ?] ?] [? []]]. }
    rewrite -fmap_imap in Hfin.
    rewrite uniq_bor_future_eq in Hfin.
    rewrite (uniq_prvar_app_irrel _ ((bl, bbs, ys) : ~~ (boxₛ (sliceₛ Mₛ)))) in Hfin.
    rewrite uniq_bor_future_eq Hfin.
    rewrite fmap_imap. apply imap_zip_with_eq; [done|]. intros j y z Hy Hzj.
    have Hzv := Hz j y z Hy Hzj.
    have Hpa : ∀ n, false :: false :: false :: replicate n true ++ [false] =
      [false; false] ++ fcode n ++ [false] by done.
    rewrite !Hpa /blk_rfn blk_lookup_opt_col_filter in Hzv.
    destruct y as [[[[[[l0 c0] ξ0] ?] ?] ?] [n0 []]].
    case_decide as Hc; rewrite col_path_elem in Hc.
    - rewrite decide_False; [|intros ->; apply Hc; by rewrite Hii]. simpl in Hzv. subst z. done.
    - have Hj : j = ii by destruct (decide (j = ii)); [|exfalso; apply Hc; congruence].
      subst j. rewrite decide_True; [|by rewrite Hii].
      cbn [blk_lookup_opt] in Hzv. rewrite decide_True // in Hzv. simpl in Hzv.
      rewrite (uniq_prvar_app_irrel (𝔄:=u64ₛ) c0 v) Hres' in Hzv. subst z. simpl.
      apply (f_equal (λ w: Z, -[(v, w); n0])). exact (uniq_prvar_fst_irrel (𝔄:=u64ₛ) v c0 ξ0 π).
  Qed.
End slice_uniq_reborrow_col_own.
