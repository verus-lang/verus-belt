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
referents read and added; [a] is given up while the column is shared ([tctx_drop_vplace_uniq]).

[sum_into_col] does the same at a local lifetime [γ] and writes the sum into [a[k].1] after [γ]:
when [γ] ends, the column is unblocked at once ([unblock_tctx_vplace_slice_ushr]: the referent of
every element's borrow given back by the inheritance of its share, at the same value), the element
[k] focused and written, the borrows [.0] and the elements folded back and [a] returned. The
transformers of the steps whose place contexts mention [γ] are given in a form without [γ]
([change]), as they are unified with an evar created before [γ]. *)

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
  (** The field [.1] of the focused element [k], with the borrow [.0] unfolded. *)
  Notation Kel1 β vk wd := (PSliceAt (MU β) (VariableLength (of_val vk)) (wd: ~~ Mₛ)
    (PField ML +[UniqLty (OfTy u64t) β] PHole +[])).
  Notation snd a k := ((PEIndex (VariableLength k) (syn_bsize Mₛ) ((PEVal a) .*{sliceₛ Mₛ}))
    .[struct_offset ML Ml 1]).

  Lemma fmap_rel {A B} (R: A → A → Prop) (L ys': list A) (h: A → B) :
    Forall2 R L ys' → (∀ y y', R y y' → h y' = h y) → h <$> ys' = h <$> L.
  Proof.
    intros HF Hh. induction HF as [|y y' L ys' Hy _ IH]; [done|]. rewrite !fmap_cons IH. f_equal. by apply Hh.
  Qed.

  Lemma Kel1_uniq_vexpr α β (va vk: val) wd :
    pctx_vexpr (PUniq α (Kel1 β vk wd)) va = pe_addr (snd va vk).
  Proof. done. Qed.

  (*
  ```
  fn sum_into_col<'a, 'b>(a: &'a mut [(&'b mut u64, u64)], i: usize, j: usize, k: usize)
      -> &'a mut [(&'b mut u64, u64)] {
      let s;
      'γ: {
          let x = &*a[i].0;
          let y = &*a[j].0;
          s = ( *x ).wrapping_add( *y );   // *x + *y, without the overflow check
      }
      a[k].1 = s;
      a
  }
  ```
  *)
  Definition sum_into_col : expr := (
    Skip;;                                                           (* a as a place *)
    Seq Skip Skip;;                                                  (* the elements of *a unfolded *)
    skips max_usize (Seq Skip Skip);;                                (* the borrows a[_].0 unfolded *)
    Seq Skip Skip;;                                                  (* focus on a[i] *)
    Newlft;;                                                         (* γ *)
    let: "x" := &ˢ (pe_ptr (rf "a" "i")) in                          (* &*a[i].0, at γ *)
    skips max_usize (Seq Skip Skip);;                                (* share-absorb *)
    skips 1 (Seq Skip Skip);;                                        (* focus on a[j] *)
    let: "y" := &ˢ (pe_ptr (rf "a" "j")) in                          (* &*a[j].0 *)
    Seq Skip Skip;;                                                  (* unfocus *)
    let: "s" := !ᶜ{MInt u64} "x" in let: "t" := !ᶜ{MInt u64} "y" in
    let: "r" := BinOp (IntOp IAdd u64) "s" "t" in
    Endlft;;                                                         (* end γ: unblock the column *)
    Seq Skip Skip;;                                                  (* focus on a[k] *)
    pe_addr (snd "a" "k") <-{MInt u64} "r";;                         (* a[k].1 = s *)
    Seq Skip Skip;;                                                  (* unfocus *)
    Seq Skip Skip;;                                                  (* the borrows a[_].0 folded *)
    Seq Skip Skip;;                                                  (* the elements folded *)
    Skip;;                                                           (* a as a borrow *)
    jump: "return" ["a"])%E.

  Definition ret_a : predl_trans' [uniq_borₛ (sliceₛ Mₛ)] (uniq_borₛ (sliceₛ Mₛ)) :=
    λ post '-[a], post a.

  (** RustHorn's specification: the result [a'] is [a] with [a[k].1] set to the sum of the
      referents of [a[i].0] and [a[j].0] (in the denotations of the elements), at the final value
      of [a]. *)
  Definition sum_into_col_spec (wd: ~~ Mₛ) :
      predl_trans' [uniq_borₛ (sliceₛ Mₛ); intₛ usize; intₛ usize; intₛ usize] (uniq_borₛ (sliceₛ Mₛ)) :=
    λ post '-[a; i; j; k], λ mask π, (Z.to_nat i < length (uniq_bor_current a))%nat ∧
      (Z.to_nat j < length (uniq_bor_current a))%nat ∧ (Z.to_nat k < length (uniq_bor_current a))%nat ∧
      let s := int_wrap u64
        (uniq_bor_current (phd (nth (Z.to_nat i) (uniq_bor_current a) wd): ~~ (uniq_borₛ u64ₛ)) +
         uniq_bor_current (phd (nth (Z.to_nat j) (uniq_bor_current a) wd): ~~ (uniq_borₛ u64ₛ))) in
      ∀ a': ~~ (uniq_borₛ (sliceₛ Mₛ)),
        (λ y: ~~ Mₛ, vπ y π) <$> uniq_bor_current a' = imap (λ n (y: ~~ Mₛ), if decide (n = Z.to_nat k)
          then -[vπ (phd y: ~~ (uniq_borₛ u64ₛ)) π; s] else vπ y π) (uniq_bor_current a) →
        uniq_bor_future a π = uniq_bor_future a' π →
        post a' mask π.

  Lemma sum_into_col_type ϝ α β (kr va vi vj vk: val) (wd: ~~ Mₛ) :
    ⊢ typed_body [ϝ ⊑ₑ α; α ⊑ₑ β] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [kr ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} (slice_ty (Mt β))] } ret_a]
        +[va ◁ᵥ &uniq{α} (slice_ty (Mt β)); vi ◁ᵥ int_ty usize; vj ◁ᵥ int_ty usize; vk ◁ᵥ int_ty usize]
        (subst "return" kr (subst "a" va (subst "i" vi (subst "j" vj (subst "k" vk sum_into_col)))))
        (sum_into_col_spec wd).
  Proof.
    rewrite /sum_into_col. pe_simpl_subst.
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
      tyapply (type_newlft [α]). iIntros (γ).
      (* &*a[i].0, at γ *)
      tylet (rewrite -(Kref_uniq_vptr α β va vi wd); eapply (type_share_place_instr _ _ _ va
          (PUniq α (Kref β vi wd)) γ (OfTy u64t) u64t);
          [done|apply lty_sleaf_ofty; solve_typing|simpl; solve_typing..]).
      iIntros (vx); pe_simpl_subst.
      cbn [pctx_plug].
      (* the other elements absorbed: the referents of their borrows shared at γ *)
      tyseq (apply (type_vplace_slice_uniq_share_absorb_instr _ _ _ va (PUniq α PHole) Kf0 u64t γ β
          (VariableLength vi)); [done|done|by eexists|solve_typing..|exact M_bsize_pos]).
      (* the element j focused, &*a[j].0, unfocused *)
      tyseq (apply (type_vplace_slice_focus_blk_path_instr _ _ _ va (PUniq α PHole) PHole (MS γ β) vj);
          [done|done|done|left; by eexists|done|solve_typing]).
      cbn [pctx_plug].
      tyapply type_let.
      { rewrite -(KrefS_uniq_vptr α γ β va vj wd). eapply (type_share_place_instr _ _ _ va
          (PUniq α (KrefS γ β vj wd)) γ (ShrBlocked (OfTy u64t) γ) u64t).
        - done.
        - apply lty_sleaf_shrblk_ofty. solve_typing.
        - simpl. solve_typing.
        - simpl. solve_typing. }
      { solve_typing. }
      { change (lty_size (ShrBlocked (OfTy u64t) γ)) with (lty_size (OfTy u64t)).
        change (pctx_vloc (PUniq α (KrefS γ β vj wd))) with (pctx_vloc (PUniq α (Kref β vj wd))).
        change (pctx_get (PUniq α (KrefS γ β vj wd))) with (pctx_get (PUniq α (Kref β vj wd))).
        reflexivity. }
      iIntros (vy); pe_simpl_subst.
      cbn [pctx_plug].
      tyseq (apply (type_vplace_slice_unfocus_blk_instr _ _ _ va (PUniq α PHole) PHole (MS γ β)
          (VariableLength vj)); [done|done|done|left; by eexists|solve_typing]).
      (* *x, *y *)
      tylet (apply (type_load_shr_ty_copy_instr γ u64t); [apply _|solve_typing|solve_typing]).
      iIntros (vs); pe_simpl_subst.
      tylet (apply (type_load_shr_ty_copy_instr γ u64t); [apply _|solve_typing|solve_typing]).
      iIntros (vt); pe_simpl_subst.
      tylet (apply (type_add_instr u64 vs vt)).
      iIntros (vr); pe_simpl_subst.
      (* x and y dropped *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_; _]). apply tctx_incl_resolve_head. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_]). apply tctx_incl_resolve_head. }
      (* end γ: the column unblocked *)
      tyapply (type_endlft _ _ _ _ γ).
      { solve_typing. }
      { simpl. eapply unblock_tctx_impl; last first.
        { apply unblock_tctx_cons_just. apply (unblock_tctx_vplace_slice_ushr _ (PUniq α PHole) Kf0 u64t γ β);
            [done|done|by eexists|solve_typing|solve_typing|]. apply unblock_tctx_cons_just. apply unblock_tctx_nil. }
        intros π xl xl' H. exact H. }
      (* a[k].1 = s *)
      tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ va (PUniq α PHole) PHole (MU β) vk);
          [done|done|by intros|done|done|done|solve_typing]).
      cbn [pctx_plug].
      tyseq (rewrite -(Kel1_uniq_vexpr α β va vk wd); eapply (type_write_place_instr _ _ _ va vr
          (PUniq α (Kel1 β vk wd)) (OfTy u64t) u64t); [by apply pctx_wty_same|apply resolve_just|solve_typing]).
      cbn [pctx_plug].
      tyseq (apply (type_vplace_slice_unfocus_instr _ _ _ va (PUniq α PHole) PHole (MU β) (VariableLength vk));
          [done|done|done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_uniq_fold_instr _ _ _ va (PUniq α PHole) Kf0 u64t β);
          [done|done|by eexists|solve_typing]).
      tyseq (apply (type_vplace_slice_fold_struct_instr _ _ _ va ML (PUniq α PHole)
          (+[(&uniq{β} u64t)%T; u64t] : typel Ml)); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_to_uniq_instr _ _ _ va α (Mt β)); solve_typing).
      ty_jump_ret.
    }
    intros post [a [i [j [k []]]]] mask π. simpl.
    rewrite /trans_upper /trans_tail /ret_a /=.
    intros (Hi & Hj & Hk & Hspec). split; [exact Hi|]. intros Hii. split; [exact Hj|]. intros Hjj.
    rewrite /trans_lower /=.
    intros [s [[x₀ ζm] [k' []]]] (Hs & Hx & Hk' & _). injection Hx as -> ->. subst k'.
    cbn [Datatypes.fst] in *. split; [exact Hk|]. intros Hkk _ fb _ ys' Hys.
    rewrite Hkk in Hys |- *. rewrite Hii Hjj in Hs.
    destruct a as [[[[[la ys] ξa] da] ga] ia].
    cbn [uniq_bor_current uniq_bor_set_current uniq_bor_set_meta] in *.
    destruct (lookup_lt_is_Some_2 ys (Z.to_nat k) Hk) as [[yk0 [yk1 []]] Hyk].
    have Hn : nth (Z.to_nat k) ys wd = -[yk0; yk1] by apply nth_lookup_Some.
    rewrite Hn in Hys. cbn [phd ptl] in Hys.
    rewrite !nth_list_insert in Hys; [|rewrite ?length_insert; exact Hk..].
    cbn [phd ptl] in Hys. rewrite !list_insert_insert in Hys.
    intros d0 g0 idx0. apply Hspec; cbn [uniq_bor_current].
    - rewrite (fmap_rel _ _ _ _ Hys); last first.
      { intros y y' (dd & gg & ix & ->). by destruct y as [[[[[[? ?] ?] ?] ?] ?] [? []]]. }
      apply list_eq=> n. rewrite list_lookup_fmap list_lookup_imap.
      destruct (decide (n = Z.to_nat k)) as [->|Hn'].
      + rewrite list_lookup_insert // Hyk /= -Hs. by rewrite ?decide_True.
      + by rewrite list_lookup_insert_ne.
    - rewrite !uniq_bor_future_eq. apply (uniq_prvar_app_irrel (𝔄:=sliceₛ Mₛ)).
  Qed.
End slice_uniq_share_ex.
