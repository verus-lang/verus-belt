From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int value_ctx own slice uniq_bor place_resolve
  place_read place_write.
From lrust.typing Require Import uniq_util tyapply place_fat place_proj_cases place_puniq
  slice_uniq_place slice_elem_place slice_focus_place slice_absorb_place slice_unblock_place minirust_ops place_view.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * A blocked column of a uniform slice place unblocked ([design_docs/slice-unfold-design.md], §3.4 rule 6)

[set_fst] writes [v] through a unique borrow of the field [.0] of the element [i] of a
[&mut [(u64, u64)]] at a local lifetime [β]: the elements of the referent are unfolded, the
element [i] focused, its field [.0] borrowed and absorbed ([SliceLty S1], as in
[examples/slice_absorb.v]); [r] is written and dropped (resolved); at the end of [β] the column
[.0] is unblocked ([unblock_tctx_vplace_slice_col]): the field [.0] of the element [i] gets the
final value of [r], the field [.0] of every other element its current value. The elements are
folded back, and [a] is returned.

[set_fst_arr] is the same for [a: &mut [(u64, u64); 4]]: the referent as the slice place of its
elements ([AsSliceLty]), the column absorbed there ([type_vplace_asslice_absorb_instr]) and
unblocked there ([unblock_tctx_vplace_asslice_col]); the array is folded back. *)

Section slice_unblock.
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
  (** The place [a[i].0] of the referent of the pointer [a]. *)
  Notation fst a i := ((PEIndex (VariableLength i) (syn_bsize Pₛ) ((PEVal a) .*{sliceₛ Pₛ}))
    .[struct_offset PL Pl 0]).

  Lemma Kel_uniq_vptr α (va vi: val) : pctx_vptr (PUniq α (Kel vi)) va = pe_ptr (fst va vi).
  Proof. done. Qed.

  (*
  ```
  fn set_fst<'a>(a: &'a mut [(u64, u64)], i: usize, v: u64) -> &'a mut [(u64, u64)] {
      'β: { let r = &mut a[i].0; *r = v; }    // the column borrow ends
      a
  }
  ```
  *)
  Definition set_fst : expr := (
    Skip;;                                                           (* a as a place *)
    Seq Skip Skip;;                                                  (* the elements of *a unfolded *)
    Seq Skip Skip;;                                                  (* focus on a[i] *)
    Newlft;;                                                         (* β *)
    let: "r" := &ᵘ (pe_ptr (fst "a" "i")) in                         (* &mut a[i].0, at β *)
    Seq Skip Skip;;                                                  (* absorb *)
    Skip;;                                                           (* r as a place *)
    pe_addr ((PEVal "r") .*{u64ₛ}) <-{MInt u64} "v";;                (* *r = v *)
    Skip;;                                                           (* drop r *)
    Endlft;;                                                         (* end β: unblock the column *)
    Seq Skip Skip;;                                                  (* the elements folded *)
    Skip;;                                                           (* a as a borrow *)
    jump: "return" ["a"])%E.

  Local Lemma zip_with_imap_eq {A B C} (f: A → B → C) (g: nat → A → C) (xs: list A) (zs: list B) :
    length zs = length xs → (∀ j x z, xs !! j = Some x → zs !! j = Some z → f x z = g j x) →
    zip_with f xs zs = imap g xs.
  Proof.
    intros Hl H. apply list_eq=> j. rewrite lookup_zip_with list_lookup_imap.
    destruct (xs !! j) as [x|] eqn:Hx; simpl; [|done].
    destruct (zs !! j) as [z|] eqn:Hz; simpl.
    - f_equal. by apply H.
    - exfalso. apply lookup_ge_None in Hz. apply lookup_lt_Some in Hx. lia.
  Qed.

  Definition ret_a : predl_trans' [uniq_borₛ (sliceₛ Pₛ)] (uniq_borₛ (sliceₛ Pₛ)) :=
    λ post '-[a], post a.

  Definition set_fst_spec : predl_trans' [uniq_borₛ (sliceₛ Pₛ); intₛ usize; u64ₛ] (uniq_borₛ (sliceₛ Pₛ)) :=
    λ post '-[a; i; v], λ mask π, (Z.to_nat i < length (uniq_bor_current a))%nat ∧
      ∀ a': ~~ (uniq_borₛ (sliceₛ Pₛ)),
        uniq_bor_current a' = imap (λ j (x: ~~ Pₛ), if decide (j = Z.to_nat i)
          then -[v; phd (ptl x)] else x) (uniq_bor_current a) →
        uniq_bor_future a π = uniq_bor_future a' π →
        post a' mask π.

  Lemma set_fst_type ϝ α (k va vi vv: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} (slice_ty Pt)] } ret_a]
        +[va ◁ᵥ &uniq{α} (slice_ty Pt); vi ◁ᵥ int_ty usize; vv ◁ᵥ u64t]
        (subst "return" k (subst "a" va (subst "i" vi (subst "v" vv set_fst)))) set_fst_spec.
  Proof.
    rewrite /set_fst. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      (* a as a place; the elements of its referent unfolded; its element i focused *)
      tyapply type_seq. { apply (type_uniq_slice_to_vplace_instr _ _ _ va α Pt). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_vplace_slice_unfold_struct_instr _ _ _ va PL (PUniq α PHole)
          (+[u64t; u64t] : typel Pl)); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ va (PUniq α PHole) PHole P0 vi);
          [done|done|by intros|done|done|done|solve_typing]).
      cbn [pctx_plug].
      tyapply (type_newlft [α]). iIntros (β).
      (* &mut a[i].0, at β; the element i absorbed *)
      tylet (rewrite -(Kel_uniq_vptr α); apply (type_borrow_place_instr _ _ _ va (PUniq α (Kel vi)) β u64t);
          [done|solve_typing|simpl; solve_typing..]).
      iIntros (vr); pe_simpl_subst.
      cbn [pctx_plug].
      tyseq (apply (type_vplace_slice_absorb_instr _ _ _ va (PUniq α PHole) Kf0 u64t β (VariableLength vi));
          [done|done|done|done|left; by eexists|solve_typing]).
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
        { apply (unblock_tctx_vplace_slice_col _ (PUniq α PHole) Kf0 u64t β);
            [done|done|by eexists|solve_typing|]. apply unblock_tctx_nil. }
        intros π xl xl' H. exact H. }
      (* the elements folded; a as a borrow *)
      tyseq (apply (type_vplace_slice_fold_struct_instr _ _ _ va PL (PUniq α PHole)
          (+[u64t; u64t] : typel Pl)); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_to_uniq_instr _ _ _ va α Pt); solve_typing).
      ty_jump_ret.
    }
    intros post [a [i [v []]]] mask π. simpl.
    rewrite /trans_upper /trans_tail /ret_a /=.
    destruct a as [[[[[la xsa] ξa] da] ga] idxa]. cbn [uniq_bor_current] in *.
    intros [Hi Hspec]. split; [exact Hi|].
    set kk := match eval_path vi with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    intros Hk m1 Hm1 _ fb _ d g idx Hres [x' []] (Hζ & (xs & Hl & Hx' & Hz) & _) d0 g0 idx0.
    destruct m1 as [[[[[l1 y1] ζ1] d1] g1] idx1]. cbn [uniq_bor_ξi uniq_bor_current] in *.
    (* r was resolved: its final value is v. *)
    have Hres' : (π (uniq_prvar (𝔄:=u64ₛ) v ζ1)).1 = v := Hres.
    destruct x' as [[[[[[l' xs'] ξ'] d'] g'] idx'] ζm']. simpl in Hx'. injection Hx' as -> -> -> -> -> ->.
    apply Hspec.
    - simpl. apply zip_with_imap_eq; [done|]. intros j y z Hy Hzj.
      have Hzv := Hz j y z Hy Hzj. destruct y as [y0 [y1' []]].
      have Hp : ∀ n, false :: false :: replicate n true ++ [] = [false] ++ fcode n ++ [] by done.
      rewrite !Hp /blk_rfn blk_lookup_opt_col_filter in Hzv.
      case_decide as Hc; rewrite col_path_elem in Hc.
      + rewrite decide_False; [|intros ->; apply Hc; by rewrite Hk]. simpl in Hzv. by subst z.
      + have Hj : j = kk by destruct (decide (j = kk)); [|exfalso; apply Hc; congruence].
        subst j. rewrite decide_True; [|by rewrite Hk].
        cbn [blk_lookup_opt] in Hzv. rewrite decide_True // in Hzv. simpl in Hzv.
        rewrite Hzv (uniq_prvar_app_irrel (𝔄:=u64ₛ) y0 v) Hres'. done.
    - rewrite !uniq_bor_future_eq. apply (uniq_prvar_app_irrel (𝔄:=sliceₛ Pₛ)).
  Qed.
  (** ** The same for an array: [set_fst_arr] *)

  (** The field [.0] of the focused element [i] of the slice place of the array [[(u64, u64); 4]]. *)
  Notation KelA vi := (PAsSlice 4 Pt (Kel vi)).
  (** The place [a[i].0] of the referent of the pointer [a] to the array. *)
  Notation fstA a i := ((PEIndex (VariableLength i) (syn_bsize Pₛ)
    (PEUnsize 4 ((PEVal a) .*{arrayₛ 4 Pₛ}))) .[struct_offset PL Pl 0]).

  Lemma KelA_uniq_vptr α (va vi: val) : pctx_vptr (PUniq α (KelA vi)) va = pe_ptr (fstA va vi).
  Proof. done. Qed.

  (*
  ```
  fn set_fst_arr<'a>(a: &'a mut [(u64, u64); 4], i: usize, v: u64) -> &'a mut [(u64, u64); 4] {
      'β: { let r = &mut a[i].0; *r = v; }    // the column borrow ends
      a
  }
  ```
  *)
  Definition set_fst_arr : expr := (
    Skip;;                                                           (* a as a place *)
    Seq Skip Skip;;                                                  (* *a as the slice place of its elements *)
    Seq Skip Skip;;                                                  (* the elements unfolded *)
    Seq Skip Skip;;                                                  (* focus on a[i] *)
    Newlft;;                                                         (* β *)
    let: "r" := &ᵘ (pe_ptr (fstA "a" "i")) in                        (* &mut a[i].0, at β *)
    Seq Skip Skip;;                                                  (* absorb *)
    Skip;;                                                           (* r as a place *)
    pe_addr ((PEVal "r") .*{u64ₛ}) <-{MInt u64} "v";;                (* *r = v *)
    Skip;;                                                           (* drop r *)
    Endlft;;                                                         (* end β: unblock the column *)
    Seq Skip Skip;;                                                  (* the elements folded *)
    Seq Skip Skip;;                                                  (* *a folded *)
    jump: "return" ["a"])%E.

  Definition ret_arr : predl_trans' [uniq_borₛ (arrayₛ 4 Pₛ)] (uniq_borₛ (arrayₛ 4 Pₛ)) :=
    λ post '-[a], post a.

  Definition set_fst_arr_spec : predl_trans' [uniq_borₛ (arrayₛ 4 Pₛ); intₛ usize; u64ₛ] (uniq_borₛ (arrayₛ 4 Pₛ)) :=
    λ post '-[a; i; v], λ mask π, (Z.to_nat i < 4)%nat ∧
      ∀ a': ~~ (uniq_borₛ (arrayₛ 4 Pₛ)),
        array_to_list (uniq_bor_current a') = imap (λ j (x: ~~ Pₛ), if decide (j = Z.to_nat i)
          then -[v; phd (ptl x)] else x) (array_to_list (uniq_bor_current a)) →
        uniq_bor_future a π = uniq_bor_future a' π →
        post a' mask π.

  Lemma set_fst_arr_type ϝ α (k va vi vv: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} (array_ty 4 Pt)] } ret_arr]
        +[va ◁ᵥ &uniq{α} (array_ty 4 Pt); vi ◁ᵥ int_ty usize; vv ◁ᵥ u64t]
        (subst "return" k (subst "a" va (subst "i" vi (subst "v" vv set_fst_arr)))) set_fst_arr_spec.
  Proof.
    rewrite /set_fst_arr. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      (* a as a place; its referent as the slice place of its elements, unfolded; a[i] focused *)
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ va α (array_ty 4 Pt)). }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_unfold_vplace_asslice_instr _ _ _ va 4 (PUniq α PHole) Pt); solve_typing).
      tyseq (apply (type_vplace_asslice_unfold_struct_instr _ _ _ va 4 PL (PUniq α PHole)
          (+[u64t; u64t] : typel Pl)); solve_typing).
      tyseq (apply (type_vplace_asslice_focus_path_instr _ _ _ va 4 (PUniq α PHole) PHole Pt P0 vi);
          [done|done|by intros|done|done|solve_typing]).
      cbn [pctx_plug].
      tyapply (type_newlft [α]). iIntros (β).
      (* &mut a[i].0, at β; the element i absorbed *)
      tylet (rewrite -(KelA_uniq_vptr α); apply (type_borrow_place_instr _ _ _ va (PUniq α (KelA vi)) β u64t);
          [done|solve_typing|simpl; solve_typing..]).
      iIntros (vr); pe_simpl_subst.
      cbn [pctx_plug].
      tyseq (apply (type_vplace_asslice_absorb_instr _ _ _ va 4 (PUniq α PHole) Pt Kf0 u64t β
          (VariableLength vi)); [done|done|done|left; by eexists|solve_typing]).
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
        { apply (unblock_tctx_vplace_asslice_col _ 4 (PUniq α PHole) Pt Kf0 u64t β);
            [done|by eexists|solve_typing|]. apply unblock_tctx_nil. }
        intros π xl xl' H. exact H. }
      (* the elements folded; *a folded; a as a borrow *)
      tyseq (apply (type_vplace_asslice_fold_struct_instr _ _ _ va 4 PL (PUniq α PHole)
          (+[u64t; u64t] : typel Pl)); solve_typing).
      tyseq (apply (type_fold_vplace_asslice_instr _ _ _ va 4 (PUniq α PHole) Pt); solve_typing).
      tyapply typed_body_tctx_incl. { apply tctx_vplace_to_uniq. }
      ty_jump_ret.
    }
    intros post [a [i [v []]]] mask π. simpl.
    rewrite /trans_upper /trans_tail /ret_arr /=.
    destruct a as [[[[[la xsa] ξa] da] ga] idxa]. cbn [uniq_bor_current] in *.
    intros [Hi Hspec]. split.
    { refine (eq_ind _ (λ k, (Z.to_nat i < k)%nat) Hi _ _). symmetry. apply (length_array_to_list (𝔄:=Pₛ) (n:=4)). }
    set kk := match eval_path vi with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    intros Hk m1 Hm1 _ fb _ d g idx Hres [x' []] (Hζ & (xs & Hl & Hx' & Hz) & _) d0 g0 idx0.
    destruct m1 as [[[[[l1 y1] ζ1] d1] g1] idx1]. cbn [uniq_bor_ξi uniq_bor_current] in *.
    (* r was resolved: its final value is v. *)
    have Hres' : (π (uniq_prvar (𝔄:=u64ₛ) v ζ1)).1 = v := Hres.
    destruct x' as [[[[[[l' xs'] ξ'] d'] g'] idx'] ζm']. simpl in Hx'. injection Hx' as -> -> -> -> -> ->.
    apply Hspec.
    - have Hzw : ∀ j y z, array_to_list xsa !! j = Some y → xs !! j = Some z →
        z -:: ptl y = (if decide (j = Z.to_nat i) then -[v; phd (ptl y)] else y).
      { intros j y z Hy Hzj. have Hzv := Hz j y z Hy Hzj. destruct y as [y0 [y1' []]].
        have Hp : ∀ n, false :: false :: replicate n true ++ [false] = [false] ++ fcode n ++ [false] by done.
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
    - rewrite !uniq_bor_future_eq. apply (uniq_prvar_app_irrel (𝔄:=arrayₛ 4 Pₛ)).
  Qed.
End slice_unblock.
