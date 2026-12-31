From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int value_ctx own slice uniq_bor place_resolve
  place_read place_write.
From lrust.typing Require Import uniq_util tyapply place_fat place_proj_cases place_puniq
  slice_uniq_place slice_elem_place slice_focus_place slice_absorb_place slice_unblock_place
  slice_unblock_arr_own place_res_rslv minirust_ops place_view.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * A blocked column of the slice place of an array in a box, unblocked in [Owned] mode

[set_fst_boxarr] is [set_fst_arr] of [slice_unblock.v] for [b: &mut Box<[(u64, u64); 4]>]: the
array is the pointee of the box below the borrow, in [Owned] mode. The array is unfolded to the
slice place of its elements, [b[i].0] borrowed at a local lifetime [β], the other elements absorbed
([type_vplace_asslice_absorb_instr] at [pctx_ltail]), the referent written; at the end of [β] the
column is unblocked at the slice place of the array in [Owned] mode
([unblock_tctx_vplace_asslice_col_own]: the bytes recorded for the array in the box get the
final bytes of the borrowed field); the array is folded back and [b] given up. *)

Section slice_unblock_arr_box.
  Context `{!typeG Σ}.

  Notation u64t := (int_ty u64).
  Notation u64ₛ := (intₛ u64).
  Local Definition PL := c_layout [MInt u64; MInt u64].
  Local Definition Pl := [u64ₛ; u64ₛ].
  Local Definition Pt := struct_ty PL +[u64t; u64t].
  Local Definition Pₛ := structₛ PL Pl.
  Local Definition P0 : lty Pₛ := StructLty PL (hmap (λ _ ty, OfTy ty) (+[u64t; u64t] : typel Pl)).

  (** The field [.0] of a pair. *)
  Notation Kf0 := (PField PL +[] PHole +[OfTy u64t]).
  (** The field [.0] of the focused element [i] (a default value of the element). *)
  Notation Kel vi := (PSliceAt P0 (VariableLength (of_val vi)) (-[0%Z; 0%Z]: ~~ Pₛ) Kf0).
  (** The field [.0] of the focused element [i] of the slice place of the array. *)
  Notation KelA vi := (PAsSlice 4 Pt (Kel vi)).
  (** The pointee of the box referent of a unique borrow. *)
  Notation Kb α nb := (PUniq α (POwn nb (PHole (𝔅:=arrayₛ 4 Pₛ)))).
  (** The place [( **b)[i].0] of the pointer [b] to the box of the array. *)
  Notation fstB b i := ((PEIndex (VariableLength i) (syn_bsize Pₛ)
    (PEUnsize 4 ((PEVal b) .*{boxₛ (arrayₛ 4 Pₛ)} .*{arrayₛ 4 Pₛ}))) .[struct_offset PL Pl 0]).

  Lemma KelA_box_vptr α nb (vb vi: val) : pctx_vptr (PUniq α (POwn nb (KelA vi))) vb = pe_ptr (fstB vb vi).
  Proof. done. Qed.

  (*
  ```
  fn set_fst_boxarr<'a>(b: &'a mut Box<[(u64, u64); 4]>, i: usize, v: u64) {
      'β: { let r = &mut b[i].0; *r = v; }    // the column borrow ends
  }
  ```
  *)
  Definition set_fst_boxarr : expr := (
    Skip;;                                                           (* b as a place *)
    Seq Skip Skip;;                                                  (* the box *b unfolded *)
    Seq Skip Skip;;                                                  (* **b as the slice place of its elements *)
    Seq Skip Skip;;                                                  (* the elements unfolded *)
    Seq Skip Skip;;                                                  (* focus on ( **b)[i] *)
    Newlft;;                                                         (* β *)
    let: "r" := &ᵘ (pe_ptr (fstB "b" "i")) in                        (* &mut b[i].0, at β *)
    Seq Skip Skip;;                                                  (* absorb *)
    Skip;;                                                           (* r as a place *)
    pe_addr ((PEVal "r") .*{u64ₛ}) <-{MInt u64} "v";;                (* *r = v *)
    Skip;;                                                           (* drop r *)
    Endlft;;                                                         (* end β: unblock the column *)
    Seq Skip Skip;;                                                  (* the elements folded *)
    Seq Skip Skip;;                                                  (* **b folded *)
    (Skip;; #☠);;                                                    (* give up b *)
    jump: "return" [])%E.

  Definition ret_unit : predl_trans' [] (Π! []) := λ post '-[], post -[].

  (** RustHorn's specification: the final array in the box is the current one with [.0] of the
      element [i] set to [v]. *)
  Definition set_fst_boxarr_spec :
      predl_trans' [uniq_borₛ (boxₛ (arrayₛ 4 Pₛ)); intₛ usize; u64ₛ] (Π! []) :=
    λ post '-[b; i; v], λ mask π, (Z.to_nat i < 4)%nat ∧
      ((uniq_bor_future b π).2 = vπ (parray_set 4 (uniq_bor_current b).2
          (imap (λ j (x: ~~ Pₛ), if decide (j = Z.to_nat i) then -[v; phd (ptl x)] else x)
            (array_to_list (uniq_bor_current b).2)) : ~~ (arrayₛ 4 Pₛ)) π →
        post -[] mask π).

  Lemma set_fst_boxarr_type ϝ α nb (k vb vi vv: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 0, +[] } ret_unit]
        +[vb ◁ᵥ &uniq{α} (own_ty nb (array_ty 4 Pt)); vi ◁ᵥ int_ty usize; vv ◁ᵥ u64t]
        (subst "return" k (subst "b" vb (subst "i" vi (subst "v" vv set_fst_boxarr))))
        set_fst_boxarr_spec.
  Proof.
    rewrite /set_fst_boxarr. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vb α (own_ty nb (array_ty 4 Pt))). }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_unfold_vplace_own_any_instr _ _ _ vb (PUniq α PHole) nb (array_ty 4 Pt));
          [by left|solve_typing]).
      tyseq (apply (type_unfold_vplace_asslice_instr _ _ _ vb 4 (Kb α nb) Pt); solve_typing).
      tyseq (apply (type_vplace_asslice_unfold_struct_instr _ _ _ vb 4 PL (Kb α nb)
          (+[u64t; u64t] : typel Pl)); solve_typing).
      tyseq (apply (type_vplace_asslice_focus_path_instr _ _ _ vb 4 (Kb α nb) PHole Pt P0 vi);
          [done|done|by intros|done|done|solve_typing]).
      cbn [pctx_plug].
      tyapply (type_newlft [α]). iIntros (β).
      (* &mut b[i].0, at β; the element i absorbed *)
      tylet (rewrite -(KelA_box_vptr α nb); apply (type_borrow_place_instr _ _ _ vb (PUniq α (POwn nb (KelA vi))) β u64t);
          [done|solve_typing|simpl; solve_typing..]).
      iIntros (vr); pe_simpl_subst.
      cbn [pctx_plug].
      tyseq (apply (type_vplace_asslice_absorb_instr _ _ _ vb 4 (Kb α nb) Pt Kf0 u64t β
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
      (* end β: unblock the column .0 *)
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { simpl. eapply unblock_tctx_impl; last first.
        { apply (unblock_tctx_vplace_asslice_col_own _ 4 (Kb α nb) Pt Kf0 u64t β);
            [done|done|done|solve_typing|]. apply unblock_tctx_nil. }
        intros π xl xl' H. exact H. }
      (* the elements folded; **b folded; b given up *)
      tyseq (apply (type_vplace_asslice_fold_struct_instr _ _ _ vb 4 PL (Kb α nb)
          (+[u64t; u64t] : typel Pl)); solve_typing).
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
    intros Hk m1 Hm1 _ fb _ d g idx Hres [x' []] (Hζ & (xs & Hl & Hx' & Hz) & _) Hfin.
    destruct m1 as [[[[[l1 y1] ζ1] d1] g1] idx1]. cbn [uniq_bor_ξi uniq_bor_current] in *.
    (* r was resolved: its final value is v. *)
    have Hres' : (π (uniq_prvar (𝔄:=u64ₛ) v ζ1)).1 = v := Hres.
    destruct x' as [x1 ζm']. cbn in Hx'. subst x1.
    destruct b as [[[[[lb [[bl bbs] xsa]] ξb] db] gb] ib].
    cbn [uniq_bor_current uniq_bor_set_current Datatypes.fst Datatypes.snd] in *.
    apply Hspec.
    apply (f_equal Datatypes.snd) in Hfin. cbn [Datatypes.snd] in Hfin.
    rewrite uniq_bor_future_eq in Hfin.
    rewrite (uniq_prvar_app_irrel _ ((bl, bbs, xsa) : ~~ (boxₛ (arrayₛ 4 Pₛ)))) in Hfin.
    rewrite uniq_bor_future_eq Hfin.
    have Hzw : ∀ j y z, array_to_list xsa !! j = Some y → xs !! j = Some z →
      z -:: ptl y = (if decide (j = Z.to_nat i) then -[v; phd (ptl y)] else y).
    { intros j y z Hy Hzj. have Hzv := Hz j y z Hy Hzj. destruct y as [y0 [y1' []]].
      have Hp : ∀ n, false :: false :: replicate n true ++ [false; false] =
        [false] ++ fcode n ++ [false; false] by done.
      rewrite !Hp /blk_rfn blk_lookup_opt_col_filter in Hzv.
      case_decide as Hc; rewrite col_path_elem in Hc.
      + rewrite decide_False; [|intros ->; apply Hc; by rewrite Hk]. simpl in Hzv. by subst z.
      + have Hj : j = kk by destruct (decide (j = kk)); [|exfalso; apply Hc; congruence].
        subst j. rewrite decide_True; [|by rewrite Hk].
        cbn [blk_lookup_opt] in Hzv. rewrite decide_True // in Hzv. simpl in Hzv.
        rewrite Hzv (uniq_prvar_app_irrel (𝔄:=u64ₛ) y0 v) Hres'. done. }
    destruct xsa as [e0 [e1 [e2 [e3 []]]]].
    destruct xs as [|z0 [|z1 [|z2 [|z3 [|]]]]]; try discriminate Hl.
    simpl. rewrite -(Hzw 0%nat e0 z0) // -(Hzw 1%nat e1 z1) // -(Hzw 2%nat e2 z2) // -(Hzw 3%nat e3 z3) //.
  Qed.
End slice_unblock_arr_box.
