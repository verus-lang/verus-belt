From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int value_ctx own slice uniq_bor place_resolve
  place_read place_write.
From lrust.typing Require Import uniq_util tyapply place_fat place_proj_cases place_puniq place_view
  place_res_rslv slice_uniq_place slice_elem_place slice_focus_place slice_absorb_place place_ghost
  slice_uniq_col minirust_ops.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * The column of the unique borrows inside the elements of a uniform slice place

[incr_col] writes through the unique borrow [a[i].0] of [a: &mut [(&mut u64, u64)]], as [incr_ref]
of [slice_uniq_elem.v], in the column form: the borrows [.0] of all the elements are unfolded at
once ([type_vplace_slice_uniq_unfold_instr], whose [Skip]s pay the receipts of the nodes, one
package per element), the element [i] is focused, its referent read and written through the node
of its borrow, the element unfocused, and the borrows folded back at once
([type_vplace_slice_uniq_fold_instr]); [a] is given up. *)

Section slice_uniq_column.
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
  Notation fst a i := ((PEIndex (VariableLength i) (syn_bsize Mₛ) ((PEVal a) .*{sliceₛ Mₛ}))
    .[struct_offset ML Ml 0]).
  Notation rf a i := ((fst a i) .*{u64ₛ}).

  Lemma Kref_uniq_vexpr α β (va vi: val) wd :
    pctx_vexpr (PUniq α (Kref β vi wd)) va = pe_addr (rf va vi).
  Proof. done. Qed.

  Lemma M_bsize_pos : (0 < syn_bsize Mₛ)%nat.
  Proof.
    have := struct_offset_bound ML [uniq_borₛ u64ₛ] u64ₛ []. rewrite /Mₛ /Ml syn_bsize_struct. cbn [app].
    intros H. have Hu : syn_bsize u64ₛ = 8%nat by done. lia.
  Qed.

  (** The fold of the column changes only the depths and the indices of the values of the borrows,
      which no denotation reads. *)
  Lemma imap_rel {A B} (R: A → A → Prop) (L ys': list A) (h: nat → A → B) :
    (∀ j y y', R y y' → h j y' = h j y) → Forall2 R L ys' → imap h ys' = imap h L.
  Proof.
    intros Hh HF. revert h Hh. induction HF as [|y y' L ys' Hy _ IH]; intros h Hh; [done|].
    rewrite !imap_cons. f_equal; [by apply Hh|]. apply (IH (λ j, h (S j))). intros j. apply Hh.
  Qed.

  (*
  ```
  fn incr_col<'a, 'b>(a: &'a mut [(&'b mut u64, u64)], i: usize) -> u64 {
      *a[i].0 = ( *a[i].0 ).wrapping_add(1);   // *a[i].0 += 1, without the overflow check
      *a[i].0
  }
  ```
  (The index is evaluated once.)
  *)
  Definition incr_col : expr := (
    Skip;;                                                           (* a as a place *)
    Seq Skip Skip;;                                                  (* the elements of *a unfolded *)
    skips max_usize (Seq Skip Skip);;                                (* the borrows a[_].0 unfolded *)
    Seq Skip Skip;;                                                  (* focus on a[i] *)
    let: "t" := !ᶜ{MInt u64} (pe_addr (rf "a" "i")) in let: "one" := MLit (VInt 1) in
    let: "u" := BinOp (IntOp IAdd u64) "t" "one" in pe_addr (rf "a" "i") <-{MInt u64} "u";;
    let: "w" := !ᶜ{MInt u64} (pe_addr (rf "a" "i")) in               (* *a[i].0 *)
    Seq Skip Skip;;                                                  (* unfocus *)
    Seq Skip Skip;;                                                  (* the borrows a[_].0 folded *)
    (Skip;; #☠);;                                                    (* give up a *)
    jump: "return" ["w"])%E.

  Definition ret_w : predl_trans' [u64ₛ] u64ₛ := λ post '-[w], post w.

  (** RustHorn's specification (as for [incr_ref]): the result is the incremented referent [v'] of
      [a[i].0], and the final value of [a] is its current value with the current value of [a[i].0]
      set to [v'] (its final value unchanged). *)
  Definition incr_col_spec (wd: ~~ Mₛ) : predl_trans' [uniq_borₛ (sliceₛ Mₛ); intₛ usize] u64ₛ :=
    λ post '-[a; i], λ mask π, (Z.to_nat i < length (uniq_bor_current a))%nat ∧
      let r : ~~ (uniq_borₛ u64ₛ) := phd (nth (Z.to_nat i) (uniq_bor_current a) wd) in
      let n : ~~ u64ₛ := phd (ptl (nth (Z.to_nat i) (uniq_bor_current a) wd)) in
      let v' := int_wrap u64 (uniq_bor_current r + 1) in
      (uniq_bor_future a π = <[Z.to_nat i := -[(v', (vπ r π).2); vπ n π]]>
          ((λ y: ~~ Mₛ, vπ y π) <$> uniq_bor_current a) →
        post v' mask π).

  Lemma incr_col_type ϝ α β (kr va vi: val) (wd: ~~ Mₛ) :
    ⊢ typed_body [ϝ ⊑ₑ α; α ⊑ₑ β] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [kr ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 1, +[vhd v ◁ᵥ u64t] } ret_w]
        +[va ◁ᵥ &uniq{α} (slice_ty (Mt β)); vi ◁ᵥ int_ty usize]
        (subst "return" kr (subst "a" va (subst "i" vi incr_col))) (incr_col_spec wd).
  Proof.
    rewrite /incr_col. pe_simpl_subst.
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
      tylet (rewrite -(Kref_uniq_vexpr α β va vi wd); apply (type_read_place_instr _ _ _ va (PUniq α (Kref β vi wd))
          (OfTy u64t) u64t static); [by constructor|apply _|solve_typing|solve_typing]).
      iIntros (vt); pe_simpl_subst.
      tylet (apply (type_val_int_instr u64); apply (bool_decide_unpack _); by vm_compute).
      iIntros (v1); pe_simpl_subst.
      tylet (apply (type_add_instr u64 vt v1)).
      iIntros (vu); pe_simpl_subst.
      tyseq (rewrite -(Kref_uniq_vexpr α β va vi wd); eapply (type_write_place_instr _ _ _ va vu (PUniq α (Kref β vi wd))
          (OfTy u64t) u64t); [by apply pctx_wty_same|apply resolve_just|solve_typing]).
      cbn [pctx_plug].
      tylet (rewrite -(Kref_uniq_vexpr α β va vi wd); apply (type_read_place_instr _ _ _ va (PUniq α (Kref β vi wd))
          (OfTy u64t) u64t static); [by constructor|apply _|solve_typing|solve_typing]).
      iIntros (vw); pe_simpl_subst.
      tyseq (apply (type_vplace_slice_unfocus_instr _ _ _ va (PUniq α PHole) PHole (MU β) (VariableLength vi));
          [done|done|done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_uniq_fold_instr _ _ _ va (PUniq α PHole) Kf0 u64t β);
          [done|done|by eexists|solve_typing]).
      tyseq (apply (type_giveup_vplace_uniq_instr _ _ _ va α (SliceLty (M0 β)));
          [solve_typing|simpl; solve_typing|done]).
      ty_jump_ret.
    }
    intros post [a [i []]] mask π. simpl.
    intros [Hi Hspec]. rewrite /trans_upper /trans_tail /ret_w /=.
    set ii := match eval_path vi with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    split; [exact Hi|]. intros Hii _ fb _ ys' Hys Hfin.
    destruct a as [[[[[la ys] ξa] da] ga] ia]. cbn [uniq_bor_current uniq_bor_set_current] in *.
    rewrite fmap_imap in Hfin. erewrite (imap_rel _ _ ys') in Hfin; last exact Hys.
    2: { intros j y y' (d & g & idx & ->). by destruct y as [[[[[[? ?] ?] ?] ?] ?] [? []]]. }
    rewrite -fmap_imap in Hfin.
    destruct (lookup_lt_is_Some_2 ys (Z.to_nat i) Hi) as [[[[[[[lr cr] ξr] dr] gr] ir] [n []]] Hp].
    have Hn : nth (Z.to_nat i) ys wd = -[(lr, cr, ξr, dr, gr, ir); n] by apply nth_lookup_Some.
    rewrite Hii in Hfin |- *. rewrite Hn in Hspec Hfin |- *. cbn [phd ptl] in *.
    rewrite !nth_list_insert in Hfin |- *; [|rewrite ?length_insert; exact Hi..].
    cbn [phd ptl uniq_bor_set_current uniq_bor_current uniq_bor_set_meta] in *.
    rewrite !list_insert_insert in Hfin.
    apply Hspec. rewrite uniq_bor_future_eq in Hfin. rewrite (uniq_prvar_app_irrel _ ys) in Hfin.
    rewrite uniq_bor_future_eq Hfin.
    apply list_eq=> k. rewrite list_lookup_fmap list_lookup_imap.
    destruct (decide (k = Z.to_nat i)) as [->|Hk].
    - rewrite list_lookup_insert ?length_fmap //. rewrite list_lookup_insert ?length_fmap //.
      simpl. apply (f_equal (λ z: Z, Some -[(int_wrap u64 (cr + 1), z); n])).
      exact (uniq_prvar_fst_irrel (𝔄:=u64ₛ) (int_wrap u64 (cr + 1)) cr ξr π).
    - rewrite !list_lookup_insert_ne // list_lookup_fmap.
      destruct (ys !! k) as [[[[[[[l0 c0] ξ0] ?] ?] ?] [m0 []]]|] eqn:Hyk; rewrite ?Hyk; simpl; [|reflexivity].
      apply (f_equal (λ z: Z, Some -[(c0, z); m0])). exact (uniq_prvar_fst_irrel (𝔄:=u64ₛ) _ _ ξ0 π).
  Qed.
End slice_uniq_column.
