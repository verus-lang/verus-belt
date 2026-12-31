From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int value_ctx own slice uniq_bor place_resolve
  place_read place_write.
From lrust.typing Require Import uniq_util tyapply place_fat place_proj_cases place_puniq
  slice_uniq_place slice_elem_place slice_focus_place slice_absorb_place slice_box_place slice_box_arr
  slice_box_arr_own place_res_rslv minirust_ops place_view.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * Boxes inside the elements of an array in a box, the column unblocked in [Owned] mode

[set_box_boxarr] is [set_box_arr] of [slice_box_arr.v] for [b: &mut Box<[(Box<u64>, u64); 4]>]:
the array is the pointee of the box below the borrow, in [Owned] mode. The box unfolded, the array
as the slice place of its elements, the elements and the boxes of the column [.0] unfolded, the
pointee of the box of the element [i] borrowed at a local lifetime [β] and absorbed below the box
([type_vplace_asslice_absorb_instr] at [pctx_ltail]), written; at the end of [β] the column
unblocked through the boxes at the slice place of the array in [Owned] mode
([unblock_tctx_vplace_asslice_col_cpos_own]: the bytes of the elements do not change); the boxes,
the elements and the array folded back, [b] given up. *)

Section slice_box_arr_own.
  Context `{!typeG Σ}.

  Notation u64t := (int_ty u64).
  Notation u64ₛ := (intₛ u64).
  Notation bxt := (own_ty (ty_bsize u64t) u64t).
  Notation bxₛ := (boxₛ u64ₛ).
  Local Definition PL := c_layout [syn_mty bxₛ; MInt u64].
  Local Definition Pl := [bxₛ; u64ₛ].
  Local Definition Pt := struct_ty PL +[bxt; u64t].
  Local Definition Pₛ := structₛ PL Pl.
  (** A default value of an element. *)
  Local Definition dflt : ~~ Pₛ := -[((inhabitant, []), 0%Z); 0%Z].

  (** The field [.0] of a pair. *)
  Notation Kf0 := (PField PL +[] PHole +[OfTy u64t]).
  (** The element place type with the box of the field [.0] unfolded. *)
  Notation P1 := (pctx_plug Kf0 (OwnPtrLty (ty_bsize u64t) (OfTy u64t))).
  (** The pointee of the box of the field [.0] of a pair. *)
  Notation Kb0 := (PField PL +[] (POwn (ty_bsize u64t) PHole) +[OfTy u64t]).
  (** The pointee of the box [.0] of the focused element [i] of the slice place of the array. *)
  Notation KelA vi := (PAsSlice 4 Pt (PSliceAt P1 (VariableLength (of_val vi)) dflt Kb0)).
  (** The pointee of the box referent of a unique borrow. *)
  Notation Kb α nb := (PUniq α (POwn nb (PHole (𝔅:=arrayₛ 4 Pₛ)))).
  (** The place [*( **b)[i].0] of the pointer [b] to the box of the array. *)
  Notation fstbB b i := ((((PEIndex (VariableLength i) (syn_bsize Pₛ)
    (PEUnsize 4 ((PEVal b) .*{boxₛ (arrayₛ 4 Pₛ)} .*{arrayₛ 4 Pₛ}))) .[struct_offset PL Pl 0]) .*{u64ₛ})).

  Lemma KelA_box_vptr α nb (vb vi: val) : pctx_vptr (PUniq α (POwn nb (KelA vi))) vb = pe_ptr (fstbB vb vi).
  Proof. done. Qed.

  Local Definition vals (xs: list (~~ Pₛ)) : list (Z * Z) := (λ x, ((phd x).2, phd (ptl x))) <$> xs.

  (*
  ```
  fn set_box_boxarr<'a>(b: &'a mut Box<[(Box<u64>, u64); 4]>, i: usize, v: u64) {
      'β: { let r = &mut *b[i].0; *r = v; }
  }
  ```
  *)
  Definition set_box_boxarr : expr := (
    Skip;;                                                           (* b as a place *)
    Seq Skip Skip;;                                                  (* the box *b unfolded *)
    Seq Skip Skip;;                                                  (* **b as the slice place of its elements *)
    Seq Skip Skip;;                                                  (* the elements unfolded *)
    Seq Skip Skip;;                                                  (* the boxes b[_].0 unfolded *)
    Seq Skip Skip;;                                                  (* focus on ( **b)[i] *)
    Newlft;;                                                         (* β *)
    let: "r" := &ᵘ (pe_ptr (fstbB "b" "i")) in                       (* &mut *b[i].0, at β *)
    Seq Skip Skip;;                                                  (* absorb *)
    Skip;;                                                           (* r as a place *)
    pe_addr ((PEVal "r") .*{u64ₛ}) <-{MInt u64} "v";;                (* *r = v *)
    Skip;;                                                           (* drop r *)
    Endlft;;                                                         (* end β: unblock the column *.0 *)
    Seq Skip Skip;;                                                  (* the boxes folded *)
    Seq Skip Skip;;                                                  (* the elements folded *)
    Seq Skip Skip;;                                                  (* **b folded *)
    (Skip;; #☠);;                                                    (* give up b *)
    jump: "return" [])%E.

  Definition ret_unit : predl_trans' [] (Π! []) := λ post '-[], post -[].

  (** RustHorn's specification on the values as Rust sees them: the final array in the box is
      (the denotation of) an array whose pointee of the box of the element [i] is [v], the other
      values being the current ones. *)
  Definition set_box_boxarr_spec :
      predl_trans' [uniq_borₛ (boxₛ (arrayₛ 4 Pₛ)); intₛ usize; u64ₛ] (Π! []) :=
    λ post '-[b; i; v], λ mask π, (Z.to_nat i < 4)%nat ∧
      ∀ xs': ~~ (arrayₛ 4 Pₛ),
        vals (array_to_list xs') = imap (λ j (x: Z * Z), if decide (j = Z.to_nat i)
          then (v, x.2) else x) (vals (array_to_list (uniq_bor_current b).2)) →
        (uniq_bor_future b π).2 = vπ xs' π →
        post -[] mask π.

  Lemma set_box_boxarr_type ϝ α nb (k vb vi vv: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 0, +[] } ret_unit]
        +[vb ◁ᵥ &uniq{α} (own_ty nb (array_ty 4 Pt)); vi ◁ᵥ int_ty usize; vv ◁ᵥ u64t]
        (subst "return" k (subst "b" vb (subst "i" vi (subst "v" vv set_box_boxarr))))
        set_box_boxarr_spec.
  Proof.
    rewrite /set_box_boxarr. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vb α (own_ty nb (array_ty 4 Pt))). }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_unfold_vplace_own_any_instr _ _ _ vb (PUniq α PHole) nb (array_ty 4 Pt));
          [by left|solve_typing]).
      tyseq (apply (type_unfold_vplace_asslice_instr _ _ _ vb 4 (Kb α nb) Pt); solve_typing).
      tyseq (apply (type_vplace_asslice_unfold_struct_instr _ _ _ vb 4 PL (Kb α nb)
          (+[bxt; u64t] : typel Pl)); solve_typing).
      tyseq (apply (type_vplace_asslice_unfold_own_at_instr _ _ _ vb 4 Pt (ty_bsize u64t) Kf0
          (Kb α nb) u64t); [by left|done|done|by intros|solve_typing]).
      tyseq (apply (type_vplace_asslice_focus_path_instr _ _ _ vb 4 (Kb α nb) PHole Pt P1 vi);
          [done|done|by intros|done|done|solve_typing]).
      cbn [pctx_plug].
      tyapply (type_newlft [α]). iIntros (β).
      (* &mut *b[i].0, at β; the element i absorbed below the box *)
      tylet (rewrite -(KelA_box_vptr α nb); apply (type_borrow_place_instr _ _ _ vb (PUniq α (POwn nb (KelA vi))) β u64t);
          [done|solve_typing|simpl; solve_typing..]).
      iIntros (vr); pe_simpl_subst.
      cbn [pctx_plug].
      tyseq (apply (type_vplace_asslice_absorb_instr _ _ _ vb 4 (Kb α nb) Pt Kb0 u64t β
          (VariableLength vi)); [done|done|done|right; done|solve_typing]).
      (* r as a place, *r = v, r as a borrow, r dropped *)
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vr β u64t). }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vr vv (PUniq β PHole) (OfTy u64t) u64t);
          [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_vplace_to_uniq. }
      tyapply type_seq.
      { apply (type_resolve_val_instr vr (&uniq{β} u64t)). apply uniq_bor.uniq_resolve. solve_typing. }
      { solve_typing. } { reflexivity. }
      (* end β: unblock the column *.0 through the boxes, in [Owned] mode *)
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { simpl. eapply unblock_tctx_impl; last first.
        { apply (unblock_tctx_vplace_asslice_col_cpos_own _ 4 (Kb α nb) Pt Kb0 u64t β);
            [done|done|done|solve_typing|]. apply unblock_tctx_nil. }
        intros π xl xl' H. exact H. }
      (* the boxes, the elements and **b folded; b given up *)
      tyseq (apply (type_vplace_asslice_fold_own_at_instr _ _ _ vb 4 Pt (ty_bsize u64t) Kf0
          (Kb α nb) u64t); [done|done|solve_typing]).
      tyseq (apply (type_vplace_asslice_fold_struct_instr _ _ _ vb 4 PL (Kb α nb)
          (+[bxt; u64t] : typel Pl)); solve_typing).
      tyseq (apply (type_fold_vplace_asslice_instr _ _ _ vb 4 (Kb α nb) Pt); solve_typing).
      tyseq (apply (type_giveup_vplace_uniq_instr _ _ _ vb α (OwnPtrLty nb (OfTy (array_ty 4 Pt))));
          [solve_typing|simpl; solve_typing|done]).
      ty_jump_ret.
    }
    intros post [b [i [v []]]] mask π. simpl.
    rewrite /trans_upper /trans_tail /ret_unit /=.
    intros [Hi Hspec]. split.
    { refine (eq_ind _ (λ k, (Z.to_nat i < k)%nat) Hi _ _). symmetry. apply (length_array_to_list (𝔄:=Pₛ) (n:=4)). }
    set kk := match eval_path vi with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    intros Hk m1 Hm1 _ fb _ d g idx Hres [x' []] (Hζ & (zs & Hl & Hx' & Hz) & _) Hfin.
    destruct m1 as [[[[[l1 y1] ζ1] d1] g1] idx1]. cbn [uniq_bor_ξi uniq_bor_current] in *.
    (* r was resolved: its final value is v. *)
    have Hres' : (π (uniq_prvar (𝔄:=u64ₛ) v ζ1)).1 = v := Hres.
    destruct x' as [x1 ζm']. cbn in Hx'. subst x1.
    destruct b as [[[[[lb [[bl bbs] xsa]] ξb] db] gb] ib].
    cbn [uniq_bor_current uniq_bor_set_current Datatypes.fst Datatypes.snd] in *.
    apply (f_equal Datatypes.snd) in Hfin. cbn [Datatypes.snd] in Hfin.
    rewrite uniq_bor_future_eq in Hfin.
    rewrite (uniq_prvar_app_irrel _ ((bl, bbs, xsa) : ~~ (boxₛ (arrayₛ 4 Pₛ)))) in Hfin.
    apply (Hspec (parray_set 4 xsa (zip_with (λ y z, pctx_wset Kb0 y z.1 z.2) (array_to_list xsa) zs)));
      last first.
    { rewrite uniq_bor_future_eq Hfin. done. }
    have Hzw : ∀ j y z, array_to_list xsa !! j = Some y → zs !! j = Some z →
        (λ x : ~~ Pₛ, ((phd x).2, phd (ptl x))) (pctx_wset Kb0 y z.1 z.2) =
          (if decide (j = Z.to_nat i) then (v, (phd (ptl y))) else ((phd y).2, phd (ptl y))).
    { intros j y z Hy Hzj. have Hzv := Hz j y z Hy Hzj. destruct y as [[[yl yb] y0] [y1' []]].
      have Hpa : ∀ n, false :: false :: false :: replicate n true ++ [false; false] =
        [false; false] ++ fcode n ++ [false; false] by done.
      rewrite !Hpa /blk_rfn blk_lookup_opt_col_filter in Hzv.
      case_decide as Hc; rewrite col_path_elem in Hc.
      + simpl. rewrite decide_False; [|intros ->; apply Hc; by rewrite Hk]. simpl in Hzv. by rewrite Hzv.
      + have Hj : j = kk by destruct (decide (j = kk)); [|exfalso; apply Hc; congruence].
        subst j. simpl. rewrite decide_True; [|by rewrite Hk].
        cbn [blk_lookup_opt] in Hzv. rewrite decide_True // in Hzv. simpl in Hzv.
        rewrite Hzv (uniq_prvar_app_irrel (𝔄:=u64ₛ) y0 v) Hres'. done. }
    destruct xsa as [e0 [e1 [e2 [e3 []]]]].
    destruct zs as [|z0 [|z1 [|z2 [|z3 [|]]]]]; try discriminate Hl.
    rewrite /vals /=. rewrite (Hzw 0%nat e0 z0) // (Hzw 1%nat e1 z1) // (Hzw 2%nat e2 z2) // (Hzw 3%nat e3 z3) //.
  Qed.
End slice_box_arr_own.
