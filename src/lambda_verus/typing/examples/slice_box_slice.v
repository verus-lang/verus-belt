From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int value_ctx own slice uniq_bor place_resolve
  place_read place_write.
From lrust.typing Require Import uniq_util tyapply place_fat place_proj_cases place_puniq
  slice_uniq_place slice_elem_place slice_focus_place slice_absorb_place minirust_ops.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * Boxes of slices inside the elements of a uniform slice place
([design_docs/slice-unfold-d8-design.md], §3.4)

[incr2] increments [a[i][k]] for [a: &mut [Box<[u64]>]], by composition of the generic rules: the
element [i] is focused, its box unfolded ([type_unfold_vplace_own_any_instr] at the hole
[PSliceAt _ _ _ PHole]), the pointee of the box made the slice place of its elements
([type_vplace_ofty_to_slice_instr], at the fat position below the box), the element [k] of the
inner slice focused (its length is the metadata of the box), read and written, and everything
folded back in reverse order.

[get2] returns [&mut a[i][k]]: the same steps up to the inner focus, the borrow of the element [k]
and the absorb of the inner slice in [Owned] mode ([type_vplace_slice_absorb_instr] at the
pointee of the box of the focused element [i]); the place is given up in the focus form. An
absorb of the outer focus (every other element's inner slice with a blocked column) is not
needed: Rust rejects every access to [a[j]] while [a[i][k]] is borrowed (the indices are not
told apart by the borrow checker, E0499/E0502). *)

Section slice_box_slice.
  Context `{!typeG Σ}.

  Notation u64t := (int_ty u64).
  Notation u64ₛ := (intₛ u64).
  Notation bst := (own_slice u64t).
  Notation bsₛ := (boxₛ (sliceₛ u64ₛ)).
  (** A default value of an element. *)
  Local Definition dflt : ~~ bsₛ := ((inhabitant, []), []).

  (** The pointee of the box of the focused element [i]. *)
  Notation Kb vi := (PSliceAt (OfTy bst) (VariableLength (of_val vi)) dflt (POwn 0 PHole)).
  (** The element [k] of the pointee of the box of the focused element [i]. *)
  Notation Kbk vi vk := (PSliceAt (OfTy bst) (VariableLength (of_val vi)) dflt
    (POwn 0 (PSliceAt (OfTy u64t) (VariableLength (of_val vk)) 0%Z PHole))).
  (** The place [a[i][k]] of the referent of the pointer [a]. *)
  Notation elt a i k := (PEIndex (VariableLength k) (syn_bsize u64ₛ)
    ((PEIndex (VariableLength i) (syn_bsize bsₛ) ((PEVal a) .*{sliceₛ bsₛ})) .*{sliceₛ u64ₛ})).

  Lemma Kbk_uniq_vexpr α (va vi vk: val) : pctx_vexpr (PUniq α (Kbk vi vk)) va = pe_addr (elt va vi vk).
  Proof. done. Qed.

  (** The values of the boxes [xs] as Rust sees them: their pointees. *)
  Local Definition svals (xs: list (~~ bsₛ)) : list (list Z) := (λ b, b.2) <$> xs.

  (*
  ```
  fn incr2<'a>(a: &'a mut [Box<[u64]>], i: usize, k: usize) -> &'a mut [Box<[u64]>] {
      a[i][k] = a[i][k].wrapping_add(1);
      a
  }
  ```
  *)
  Definition incr2 : expr := (
    Skip;;                                                           (* a as a place *)
    Seq Skip Skip;;                                                  (* focus on a[i] *)
    Seq Skip Skip;;                                                  (* the box a[i] unfolded *)
    Seq Skip Skip;;                                                  (* its pointee as a slice place *)
    Seq Skip Skip;;                                                  (* focus on a[i][k] *)
    let: "t" := !ᶜ{MInt u64} (pe_addr (elt "a" "i" "k")) in let: "one" := MLit (VInt 1) in
    let: "u" := BinOp (IntOp IAdd u64) "t" "one" in pe_addr (elt "a" "i" "k") <-{MInt u64} "u";;
    Seq Skip Skip;;                                                  (* unfocus a[i][k] *)
    Seq Skip Skip;;                                                  (* the pointee as a leaf *)
    Seq Skip Skip;;                                                  (* the box a[i] folded *)
    Seq Skip Skip;;                                                  (* unfocus a[i] *)
    Skip;;                                                           (* a as a borrow *)
    jump: "return" ["a"])%E.

  Definition ret_a : predl_trans' [uniq_borₛ (sliceₛ bsₛ)] (uniq_borₛ (sliceₛ bsₛ)) := λ post '-[a], post a.

  (** RustHorn's specification on the values as Rust sees them: both indices in bounds; the
      returned borrow has the current value of [a] with [a[i][k]] incremented, and the final
      value of [a]. *)
  Definition incr2_spec : predl_trans' [uniq_borₛ (sliceₛ bsₛ); intₛ usize; intₛ usize]
      (uniq_borₛ (sliceₛ bsₛ)) :=
    λ post '-[a; i; k], λ mask π,
      let row := nth (Z.to_nat i) (svals (uniq_bor_current a)) [] in
      (Z.to_nat i < length (uniq_bor_current a))%nat ∧ (Z.to_nat k < length row)%nat ∧
      ∀ a': ~~ (uniq_borₛ (sliceₛ bsₛ)),
        svals (uniq_bor_current a') = <[Z.to_nat i := <[Z.to_nat k :=
          int_wrap u64 (nth (Z.to_nat k) row 0%Z + 1)]> row]> (svals (uniq_bor_current a)) →
        uniq_bor_future a π = uniq_bor_future a' π →
        post a' mask π.

  Lemma incr2_type ϝ α (kr va vi vk: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [kr ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} (slice_ty bst)] } ret_a]
        +[va ◁ᵥ &uniq{α} (slice_ty bst); vi ◁ᵥ int_ty usize; vk ◁ᵥ int_ty usize]
        (subst "return" kr (subst "a" va (subst "i" vi (subst "k" vk incr2)))) incr2_spec.
  Proof.
    rewrite /incr2. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_slice_to_vplace_instr _ _ _ va α bst). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ va (PUniq α PHole) PHole (OfTy bst) vi);
          [done|done|by intros|done|done|done|solve_typing]).
      cbn [pctx_plug].
      tyseq (apply (type_unfold_vplace_own_any_instr _ _ _ va
          (PUniq α (PSliceAt (OfTy bst) (VariableLength vi) dflt PHole)) 0 (slice_ty u64t));
          [by right|solve_typing]).
      tyseq (apply (type_vplace_ofty_to_slice_instr _ _ _ va (PUniq α (Kb vi)) u64t); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ va (PUniq α (Kb vi)) PHole (OfTy u64t) vk);
          [done|done|by intros|done|done|done|solve_typing]).
      cbn [pctx_plug].
      tylet (rewrite -(Kbk_uniq_vexpr α); apply (type_read_place_instr _ _ _ va (PUniq α (Kbk vi vk)) (OfTy u64t) u64t static);
        [by constructor|apply _|solve_typing|solve_typing]).
      iIntros (vt); pe_simpl_subst.
      tylet (apply (type_val_int_instr u64); apply (bool_decide_unpack _); by vm_compute).
      iIntros (v1); pe_simpl_subst.
      tylet (apply (type_add_instr u64 vt v1)).
      iIntros (vu); pe_simpl_subst.
      tyseq (rewrite -(Kbk_uniq_vexpr α); eapply (type_write_place_instr _ _ _ va vu (PUniq α (Kbk vi vk)) (OfTy u64t) u64t);
        [by apply pctx_wty_same|apply resolve_just|solve_typing]).
      cbn [pctx_plug].
      tyseq (apply (type_vplace_slice_unfocus_instr _ _ _ va (PUniq α (Kb vi)) PHole (OfTy u64t) (VariableLength vk));
          [done|done|done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_to_ofty_instr _ _ _ va (PUniq α (Kb vi)) u64t); [done|solve_typing]).
      tyseq (apply (type_fold_vplace_own_any_instr _ _ _ va
          (PUniq α (PSliceAt (OfTy bst) (VariableLength vi) dflt PHole)) 0 (slice_ty u64t)); solve_typing).
      tyseq (apply (type_vplace_slice_unfocus_instr _ _ _ va (PUniq α PHole) PHole (OfTy bst) (VariableLength vi));
          [done|done|done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_to_uniq_instr _ _ _ va α bst); solve_typing).
      ty_jump_ret.
    }
    intros post [a [i [k []]]] mask π. simpl.
    rewrite /trans_upper /trans_tail /trans_lower /ret_a /=.
    destruct a as [[[[[la xs] ξa] da] ga] idxa]. cbn [uniq_bor_current] in *.
    intros (Hi & Hk & Hspec). split; [exact Hi|].
    set ii := match eval_path vi with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    set kk := match eval_path vk with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    intros Hii. rewrite Hii.
    destruct (lookup_lt_is_Some_2 xs (Z.to_nat i) Hi) as [b Hb].
    have Hb' : svals xs !! Z.to_nat i = Some b.2 by rewrite /svals list_lookup_fmap Hb.
    rewrite (nth_lookup_Some _ _ _ _ Hb') in Hk Hspec. rewrite (nth_lookup_Some _ _ _ _ Hb).
    split; [exact Hk|]. intros Hkk _ fb _ d g idx. rewrite Hkk.
    cbn [uniq_bor_current uniq_bor_set_current uniq_bor_set_meta].
    rewrite nth_list_insert; [|done]. rewrite !list_insert_insert.
    apply Hspec.
    - cbn [uniq_bor_current]. rewrite /svals list_fmap_insert /= nth_list_insert; [done|exact Hk].
    - rewrite !uniq_bor_future_eq. apply (uniq_prvar_app_irrel (𝔄:=sliceₛ bsₛ)).
  Qed.
  (** ** A borrow of an element of the slice in a box: [get2] *)

  (*
  ```
  fn get2<'a>(a: &'a mut [Box<[u64]>], i: usize, k: usize) -> &'a mut u64 {
      &mut a[i][k]
  }
  ```
  *)
  Definition get2 : expr := (
    Skip;;                                                           (* a as a place *)
    Seq Skip Skip;;                                                  (* focus on a[i] *)
    Seq Skip Skip;;                                                  (* the box a[i] unfolded *)
    Seq Skip Skip;;                                                  (* its pointee as a slice place *)
    Seq Skip Skip;;                                                  (* focus on a[i][k] *)
    let: "r" := &ᵘ (pe_ptr (elt "a" "i" "k")) in                     (* &mut a[i][k] *)
    Seq Skip Skip;;                                                  (* absorb in the inner slice *)
    jump: "return" ["r"])%E.

  Lemma Kbk_uniq_vptr α (va vi vk: val) : pctx_vptr (PUniq α (Kbk vi vk)) va = pe_ptr (elt va vi vk).
  Proof. done. Qed.

  Definition ret_r : predl_trans' [uniq_borₛ u64ₛ] (uniq_borₛ u64ₛ) := λ post '-[r], post r.

  (** RustHorn's specification on the values as Rust sees them: both indices in bounds; the
      result starts at [a[i][k]], and the final value of [a] is its current value with
      [a[i][k]] at the final value of the result. *)
  Definition get2_spec : predl_trans' [uniq_borₛ (sliceₛ bsₛ); intₛ usize; intₛ usize] (uniq_borₛ u64ₛ) :=
    λ post '-[a; i; k], λ mask π,
      let row := nth (Z.to_nat i) (svals (uniq_bor_current a)) [] in
      (Z.to_nat i < length (uniq_bor_current a))%nat ∧ (Z.to_nat k < length row)%nat ∧
      ∀ r: ~~ (uniq_borₛ u64ₛ), uniq_bor_current r = nth (Z.to_nat k) row 0%Z →
        svals (uniq_bor_future a π) =
          <[Z.to_nat i := <[Z.to_nat k := uniq_bor_future r π]> row]> (svals (uniq_bor_current a)) →
        post r mask π.

  Lemma get2_type ϝ α (kr va vi vk: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [kr ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} u64t] } ret_r]
        +[va ◁ᵥ &uniq{α} (slice_ty bst); vi ◁ᵥ int_ty usize; vk ◁ᵥ int_ty usize]
        (subst "return" kr (subst "a" va (subst "i" vi (subst "k" vk get2)))) get2_spec.
  Proof.
    rewrite /get2. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_slice_to_vplace_instr _ _ _ va α bst). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ va (PUniq α PHole) PHole (OfTy bst) vi);
          [done|done|by intros|done|done|done|solve_typing]).
      cbn [pctx_plug].
      tyseq (apply (type_unfold_vplace_own_any_instr _ _ _ va
          (PUniq α (PSliceAt (OfTy bst) (VariableLength vi) dflt PHole)) 0 (slice_ty u64t));
          [by right|solve_typing]).
      tyseq (apply (type_vplace_ofty_to_slice_instr _ _ _ va (PUniq α (Kb vi)) u64t); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ va (PUniq α (Kb vi)) PHole (OfTy u64t) vk);
          [done|done|by intros|done|done|done|solve_typing]).
      cbn [pctx_plug].
      tylet (rewrite -(Kbk_uniq_vptr α); apply (type_borrow_place_instr _ _ _ va (PUniq α (Kbk vi vk)) α u64t);
          [done|solve_typing|simpl; solve_typing..]).
      iIntros (vr); pe_simpl_subst.
      cbn [pctx_plug].
      tyseq (apply (type_vplace_slice_absorb_instr _ _ _ va (PUniq α (Kb vi)) PHole u64t α (VariableLength vk));
          [done|done|done|done|right; done|solve_typing]).
      tyapply typed_body_tctx_incl.
      { apply (tctx_incl_frame_r +[_] +[]). apply tctx_drop_vplace_uniq; [solve_typing|done|]. 
        split; [intros ???; done|done]. }
      ty_jump_ret.
    }
    intros post [a [i [k []]]] mask π. simpl.
    rewrite /trans_upper /trans_tail /trans_lower /ret_r /=.
    destruct a as [[[[[la xs] ξa] da] ga] idxa]. cbn [uniq_bor_current] in *.
    intros (Hi & Hk & Hspec). split; [exact Hi|].
    set ii := match eval_path vi with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    set kk := match eval_path vk with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    intros Hii. rewrite Hii.
    destruct (lookup_lt_is_Some_2 xs (Z.to_nat i) Hi) as [b Hb].
    have Hb' : svals xs !! Z.to_nat i = Some b.2 by rewrite /svals list_lookup_fmap Hb.
    rewrite (nth_lookup_Some _ _ _ _ Hb') in Hk Hspec. rewrite (nth_lookup_Some _ _ _ _ Hb).
    split; [exact Hk|]. intros Hkk. rewrite Hkk. intros m1 Hm1 Hfin.
    apply Hspec; [by rewrite Hm1|]. rewrite Hfin.
    have Hp : ∀ n, false :: replicate n true ++ false :: false :: replicate (Z.to_nat i) true ++ [] =
      [] ++ fcode n ++ (false :: false :: replicate (Z.to_nat i) true ++ []) by done.
    rewrite /svals -list_fmap_compose fmap_imap. apply list_eq=> j. rewrite list_lookup_imap.
    destruct (decide (j = Z.to_nat i)) as [->|Hj].
    - rewrite Hb list_lookup_insert; [|by rewrite length_fmap]. simpl.
      f_equal. rewrite fmap_imap. apply list_eq=> j0. rewrite list_lookup_imap. rewrite !Hp.
      rewrite /blk_rfn blk_lookup_opt_col_filter. case_decide as Hc; rewrite col_path_elem in Hc.
      + rewrite list_lookup_insert_ne; [|intros Heq; apply Hc; by rewrite Heq].
        destruct (b.2 !! j0); simpl; done.
      + have -> : j0 = Z.to_nat k by destruct (decide (j0 = Z.to_nat k)); [|exfalso; apply Hc; congruence].
        rewrite list_lookup_insert; [|done]. cbn [blk_lookup_opt]. rewrite decide_True; [|done].
        destruct (lookup_lt_is_Some_2 b.2 (Z.to_nat k) Hk) as [x0 Hx0]. rewrite Hx0 /=.
        destruct m1 as [[[[[l1 y1] ζi] d1] g1] idx1]. rewrite uniq_bor_future_eq.
        by rewrite (uniq_prvar_app_irrel (𝔄:=u64ₛ) x0 y1).
    - rewrite list_lookup_insert_ne; [|done]. rewrite list_lookup_fmap.
      apply option_fmap_ext=> x /=. apply list_fmap_id.
  Qed.
End slice_box_slice.
