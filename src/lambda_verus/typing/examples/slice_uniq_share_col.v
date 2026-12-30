From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int value_ctx own slice uniq_bor place_resolve
  place_read place_write.
From lrust.typing Require Import uniq_util tyapply place_fat place_proj_cases place_puniq place_view
  place_res_rslv slice_uniq_place slice_elem_place slice_focus_place slice_absorb_place place_ghost
  place_share slice_uniq_col slice_uniq_share minirust_ops.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * Shares of the referents of the unique borrows inside the elements of a uniform slice place

[share_two_col] shares the referents of [a[i].0] and [a[j].0] of [a: &mut [(&mut u64, u64)]] in
the column form (m2 of [design_docs/slice-unfold-d8-design.md], §9): the column [.0] is unfolded
([type_vplace_slice_uniq_unfold_instr]), the element [i] focused, [*a[i].0] shared at [α] (the
generic rule, at the whole referent of the borrow), the other elements absorbed by the
share-absorb through their borrows ([type_vplace_slice_uniq_share_absorb_instr]: the referent of
each borrow shared at [α], one package per element), the element [j] focused by the [_blk] focus,
[*a[j].0] shared again (its referent is shared-blocked), the element unfocused, and the two
referents read and added; [a] is given up while the column is shared ([tctx_drop_vplace_uniq]). *)

Section slice_uniq_share_ex.
  Context `{!typeG Σ}.

  Notation u64t := (int_ty u64).
  Notation u64ₛ := (intₛ u64).
  Local Definition ML := c_layout [syn_mty (uniq_borₛ u64ₛ); MInt u64].
  Local Definition Ml := [uniq_borₛ u64ₛ; u64ₛ].
  Local Definition Mt β := struct_ty ML (+[(&uniq{β} u64t)%T; u64t] : typel Ml).
  Local Definition Mₛ := structₛ ML Ml.

  (** The field [.0] of a pair. *)
  Notation Kf0 := (PField ML +[] PHole +[OfTy u64t]).
  (** The element place type with the borrow [.0] unfolded. *)
  Notation MU β := (pctx_plug Kf0 (UniqLty (OfTy u64t) β)).
  (** The element place type with the referent of the borrow [.0] shared at [α]. *)
  Notation MS α β := (pctx_plug Kf0 (UniqLty (ShrBlocked (OfTy u64t) α) β)).
  (** The referent of the field [.0] of the focused element [i]. *)
  Notation Kref β vi wd := (PSliceAt (MU β) (VariableLength (of_val vi)) (wd: ~~ Mₛ)
    (PField ML +[] (PUniq β PHole) +[OfTy u64t])).
  Notation KrefS α β vj wd := (PSliceAt (MS α β) (VariableLength (of_val vj)) (wd: ~~ Mₛ)
    (PField ML +[] (PUniq β PHole) +[OfTy u64t])).
  Notation fst a i := ((PEIndex (VariableLength i) (syn_bsize Mₛ) ((PEVal a) .*{sliceₛ Mₛ}))
    .[struct_offset ML Ml 0]).
  Notation rf a i := ((fst a i) .*{u64ₛ}).

  Lemma Kref_uniq_vptr α β (va vi: val) wd :
    pctx_vptr (PUniq α (Kref β vi wd)) va = pe_ptr (rf va vi).
  Proof. done. Qed.
  Lemma KrefS_uniq_vptr α' α β (va vj: val) wd :
    pctx_vptr (PUniq α' (KrefS α β vj wd)) va = pe_ptr (rf va vj).
  Proof. done. Qed.

  Lemma M_bsize_pos : (0 < syn_bsize Mₛ)%nat.
  Proof.
    have := struct_offset_bound ML [uniq_borₛ u64ₛ] u64ₛ []. rewrite /Mₛ /Ml syn_bsize_struct. cbn [app].
    intros H. have Hu : syn_bsize u64ₛ = 8%nat by done. lia.
  Qed.

  (*
  ```
  fn share_two_col<'a, 'b>(a: &'a mut [(&'b mut u64, u64)], i: usize, j: usize) -> u64 {
      let x = &*a[i].0;
      let y = &*a[j].0;
      ( *x ).wrapping_add( *y )          // *x + *y, without the overflow check
  }
  ```
  *)
  Definition share_two_col : expr := (
    Skip;;                                                           (* a as a place *)
    Seq Skip Skip;;                                                  (* the elements of *a unfolded *)
    skips max_usize (Seq Skip Skip);;                                (* the borrows a[_].0 unfolded *)
    Seq Skip Skip;;                                                  (* focus on a[i] *)
    let: "x" := &ˢ (pe_ptr (rf "a" "i")) in                          (* &*a[i].0 *)
    skips max_usize (Seq Skip Skip);;                                (* share-absorb *)
    skips 1 (Seq Skip Skip);;                                        (* focus on a[j] *)
    let: "y" := &ˢ (pe_ptr (rf "a" "j")) in                          (* &*a[j].0 *)
    Seq Skip Skip;;                                                  (* unfocus *)
    let: "s" := !ᶜ{MInt u64} "x" in let: "t" := !ᶜ{MInt u64} "y" in
    let: "r" := BinOp (IntOp IAdd u64) "s" "t" in
    jump: "return" ["r"])%E.

  Definition ret_r : predl_trans' [u64ₛ] u64ₛ := λ post '-[r], post r.

  (** RustHorn's specification: the result is the sum of the referents of [a[i].0] and [a[j].0];
      the final value of [a] is its current value. *)
  Definition share_two_col_spec (wd: ~~ Mₛ) :
      predl_trans' [uniq_borₛ (sliceₛ Mₛ); intₛ usize; intₛ usize] u64ₛ :=
    λ post '-[a; i; j], λ mask π, (Z.to_nat i < length (uniq_bor_current a))%nat ∧
      (Z.to_nat j < length (uniq_bor_current a))%nat ∧
      (uniq_bor_future a π = (λ y: ~~ Mₛ, vπ y π) <$> uniq_bor_current a →
        post (int_wrap u64
          (uniq_bor_current (phd (nth (Z.to_nat i) (uniq_bor_current a) wd): ~~ (uniq_borₛ u64ₛ)) +
           uniq_bor_current (phd (nth (Z.to_nat j) (uniq_bor_current a) wd): ~~ (uniq_borₛ u64ₛ))))
          mask π).

  Lemma share_two_col_type ϝ α β (kr va vi vj: val) (wd: ~~ Mₛ) :
    ⊢ typed_body [ϝ ⊑ₑ α; α ⊑ₑ β] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [kr ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 1, +[vhd v ◁ᵥ u64t] } ret_r]
        +[va ◁ᵥ &uniq{α} (slice_ty (Mt β)); vi ◁ᵥ int_ty usize; vj ◁ᵥ int_ty usize]
        (subst "return" kr (subst "a" va (subst "i" vi (subst "j" vj share_two_col))))
        (share_two_col_spec wd).
  Proof.
    rewrite /share_two_col. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_slice_to_vplace_instr _ _ _ va α (Mt β)). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_vplace_slice_unfold_struct_instr _ _ _ va ML (PUniq α PHole)
          (+[(&uniq{β} u64t)%T; u64t] : typel Ml)); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_uniq_unfold_instr _ _ _ va (PUniq α PHole) Kf0 u64t β);
          [done|done|by eexists|solve_typing|solve_typing|exact M_bsize_pos]).
      tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ va (PUniq α PHole) PHole (MU β) vi);
          [done|done|by intros|done|done|done|solve_typing]).
      cbn [pctx_plug].
      (* &*a[i].0, at α *)
      tylet (rewrite -(Kref_uniq_vptr α β va vi wd); eapply (type_share_place_instr _ _ _ va
          (PUniq α (Kref β vi wd)) α (OfTy u64t) u64t);
          [done|apply lty_sleaf_ofty; solve_typing|simpl; solve_typing..]).
      iIntros (vx); pe_simpl_subst.
      cbn [pctx_plug].
      (* the other elements absorbed: the referents of their borrows shared at α *)
      tyseq (apply (type_vplace_slice_uniq_share_absorb_instr _ _ _ va (PUniq α PHole) Kf0 u64t α β
          (VariableLength vi)); [done|done|by eexists|solve_typing..|exact M_bsize_pos]).
      (* the element j focused, &*a[j].0, unfocused *)
      tyseq (apply (type_vplace_slice_focus_blk_path_instr _ _ _ va (PUniq α PHole) PHole (MS α β) vj);
          [done|done|done|left; by eexists|done|solve_typing]).
      cbn [pctx_plug].
      tylet (rewrite -(KrefS_uniq_vptr α α β va vj wd); eapply (type_share_place_instr _ _ _ va
          (PUniq α (KrefS α β vj wd)) α (ShrBlocked (OfTy u64t) α) u64t);
          [done|apply lty_sleaf_shrblk_ofty; solve_typing|simpl; solve_typing..]).
      iIntros (vy); pe_simpl_subst.
      cbn [pctx_plug].
      tyseq (apply (type_vplace_slice_unfocus_blk_instr _ _ _ va (PUniq α PHole) PHole (MS α β)
          (VariableLength vj)); [done|done|done|left; by eexists|solve_typing]).
      (* *x, *y *)
      tylet (apply (type_load_shr_ty_copy_instr α u64t); [apply _|solve_typing|solve_typing]).
      iIntros (vs); pe_simpl_subst.
      tylet (apply (type_load_shr_ty_copy_instr α u64t); [apply _|solve_typing|solve_typing]).
      iIntros (vt); pe_simpl_subst.
      tylet (apply (type_add_instr u64 vs vt)).
      iIntros (vr); pe_simpl_subst.
      (* a, x and y given up, r returned *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_; _; _]). apply (tctx_incl_frame_r +[_] +[]).
        apply tctx_drop_vplace_uniq; [solve_typing|done|done]. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_]). apply tctx_incl_resolve_head. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_]). apply tctx_incl_resolve_head. }
      ty_jump_ret.
    }
    intros post [a [i [j []]]] mask π. simpl.
    intros (Hi & Hj & Hspec). rewrite /trans_upper /trans_tail /ret_r /=.
    set ii := match eval_path vi with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    set jj := match eval_path vj with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    split; [exact Hi|]. intros Hii. split; [exact Hj|]. intros Hjj.
    rewrite /trans_lower /=. intros Hfin.
    rewrite Hii Hjj. apply Hspec. rewrite Hfin.
    destruct a as [[[[[la ys] ξa] da] ga] ia]. cbn [uniq_bor_current].
    apply list_eq=> n. rewrite !list_lookup_fmap list_lookup_imap.
    destruct (ys !! n) as [y|] eqn:Hyn; rewrite ?Hyn /=; [|done].
    by destruct y as [[[[[[l0 c0] ξ0] ?] ?] ?] [m0 []]].
  Qed.
End slice_uniq_share_ex.
