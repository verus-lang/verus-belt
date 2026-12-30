From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int value_ctx own slice uniq_bor place_resolve
  place_read place_write.
From lrust.typing Require Import uniq_util tyapply place_fat place_proj_cases place_puniq place_view
  place_res_rslv slice_uniq_place slice_elem_place slice_focus_place slice_absorb_place place_ghost
  slice_uniq_col slice_uniq_absorb minirust_ops.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * The column of the unique borrows inside the elements of a uniform slice place

[incr_col] writes through the unique borrow [a[i].0] of [a: &mut [(&mut u64, u64)]], as [incr_ref]
of [slice_uniq_elem.v], in the column form: the borrows [.0] of all the elements are unfolded at
once ([type_vplace_slice_uniq_unfold_instr], whose [Skip]s pay the receipts of the nodes, one
package per element), the element [i] is focused, its referent read and written through the node
of its borrow, the element unfocused, and the borrows folded back at once
([type_vplace_slice_uniq_fold_instr]); [a] is given up.

[reborrow_col] reborrows the referent of [a[i].0] in the column form and writes [a[k].1] while the
reborrow lives: the column [.0] unfolded, the element [i] focused, [*a[i].0] reborrowed at [α], the
other elements absorbed ([type_vplace_slice_uniq_absorb_instr]: the body of each of their borrows
gets the phantom of the reborrow, one package per element), the element [k] focused and written by
the [_blk] focus, [a] given up while [*a[i].0] is borrowed ([tctx_drop_vplace_uniq]) and the
reborrow returned. *)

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
  (** The element place type with the referent of [.0] reborrowed at [α]. *)
  Notation MB α β := (pctx_plug Kf0 (UniqLty (UniqBlocked u64t α) β)).
  Notation Kf1 α β := (PField ML +[UniqLty (UniqBlocked u64t α) β] PHole +[]).
  Notation Kel1 α β vk wd := (PSliceAt (MB α β) (VariableLength (of_val vk)) (wd: ~~ Mₛ) (Kf1 α β)).
  Notation snd a k := ((PEIndex (VariableLength k) (syn_bsize Mₛ) ((PEVal a) .*{sliceₛ Mₛ}))
    .[struct_offset ML Ml 1]).

  Lemma Kref_uniq_vptr α β (va vi: val) wd :
    pctx_vptr (PUniq α (Kref β vi wd)) va = pe_ptr (rf va vi).
  Proof. done. Qed.
  Lemma Kel1_uniq_vexpr α β (va vk: val) wd :
    pctx_vexpr (PUniq α (Kel1 α β vk wd)) va = pe_addr (snd va vk).
  Proof. done. Qed.

  (*
  ```
  fn reborrow_col<'a, 'b>(a: &'a mut [(&'b mut u64, u64)], i: usize, k: usize) -> &'a mut u64 {
      let r = &mut *a[i].0;
      a[k].1 = a[k].1.wrapping_add(1);   // a[k].1 += 1, without the overflow check
      r
  }
  ```
  (Rust accepts the write while [*a[i].0] is borrowed: the fields differ.)
  *)
  Definition reborrow_col : expr := (
    Skip;;                                                           (* a as a place *)
    Seq Skip Skip;;                                                  (* the elements of *a unfolded *)
    skips max_usize (Seq Skip Skip);;                                (* the borrows a[_].0 unfolded *)
    Seq Skip Skip;;                                                  (* focus on a[i] *)
    let: "r" := &ᵘ (pe_ptr (rf "a" "i")) in                          (* &mut *a[i].0 *)
    skips max_usize (Seq Skip Skip);;                                (* absorb *)
    skips 3 (Seq Skip Skip);;                                        (* focus on a[k] *)
    let: "t" := !ᶜ{MInt u64} (pe_addr (snd "a" "k")) in let: "one" := MLit (VInt 1) in
    let: "u" := BinOp (IntOp IAdd u64) "t" "one" in pe_addr (snd "a" "k") <-{MInt u64} "u";;
    Seq Skip Skip;;                                                  (* unfocus *)
    jump: "return" ["r"])%E.

  Definition ret_r : predl_trans' [uniq_borₛ u64ₛ] (uniq_borₛ u64ₛ) := λ post '-[r], post r.

  Definition incr_at (xs: list (~~ Mₛ)) (j: nat) : list (~~ Mₛ) :=
    match xs !! j with
    | Some p => <[j := -[phd p; int_wrap u64 (phd (ptl p) + 1)]]> xs
    | None => xs
    end.

  (** RustHorn's specification: [r] is a reborrow of the referent of [a[i].0]; the final value of
      [a] is its current value with [a[k].1] incremented and the referent of [a[i].0] at the final
      value of [r] (the final value of [a[i].0] unchanged). *)
  Definition reborrow_col_spec (wd: ~~ Mₛ) :
      predl_trans' [uniq_borₛ (sliceₛ Mₛ); intₛ usize; intₛ usize] (uniq_borₛ u64ₛ) :=
    λ post '-[a; i; k], λ mask π, (Z.to_nat i < length (uniq_bor_current a))%nat ∧
      (Z.to_nat k < length (uniq_bor_current a))%nat ∧
      let ri : ~~ (uniq_borₛ u64ₛ) := phd (nth (Z.to_nat i) (uniq_bor_current a) wd) in
      ∀ r: ~~ (uniq_borₛ u64ₛ), uniq_bor_current r = uniq_bor_current ri →
        uniq_bor_future a π = imap (λ j (y: ~~ Mₛ), if decide (j = Z.to_nat i)
          then -[(uniq_bor_future r π, (vπ (phd y: ~~ (uniq_borₛ u64ₛ)) π).2);
                 vπ (phd (ptl y): ~~ u64ₛ) π]
          else vπ y π)
          (incr_at (uniq_bor_current a) (Z.to_nat k)) →
        post r mask π.

  Lemma reborrow_col_type ϝ α β (kr va vi vk: val) (wd: ~~ Mₛ) :
    ⊢ typed_body [ϝ ⊑ₑ α; α ⊑ₑ β] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [kr ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} u64t] } ret_r]
        +[va ◁ᵥ &uniq{α} (slice_ty (Mt β)); vi ◁ᵥ int_ty usize; vk ◁ᵥ int_ty usize]
        (subst "return" kr (subst "a" va (subst "i" vi (subst "k" vk reborrow_col))))
        (reborrow_col_spec wd).
  Proof.
    rewrite /reborrow_col. pe_simpl_subst.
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
      (* &mut *a[i].0, at α *)
      tylet (rewrite -(Kref_uniq_vptr α β va vi wd);
        apply (type_borrow_place_instr _ _ _ va (PUniq α (Kref β vi wd)) α u64t);
          [done|solve_typing|simpl; solve_typing..]).
      iIntros (vr); pe_simpl_subst.
      cbn [pctx_plug].
      (* the other elements absorbed *)
      tyseq (apply (type_vplace_slice_uniq_absorb_instr _ _ _ va (PUniq α PHole) Kf0 u64t α β
          (VariableLength vi)); [done|done|done|by eexists|solve_typing|solve_typing|solve_typing|
          exact M_bsize_pos]).
      (* the element k focused *)
      tyseq (apply (type_vplace_slice_focus_blk_path_instr _ _ _ va (PUniq α PHole) PHole (MB α β) vk);
          [done|done|done|left; by eexists|done|solve_typing]).
      cbn [pctx_plug].
      tylet (rewrite -(Kel1_uniq_vexpr α β va vk wd);
        apply (type_read_place_instr _ _ _ va (PUniq α (Kel1 α β vk wd)) (OfTy u64t) u64t static);
        [by constructor|apply _|solve_typing|solve_typing]).
      iIntros (vt); pe_simpl_subst.
      tylet (apply (type_val_int_instr u64); apply (bool_decide_unpack _); by vm_compute).
      iIntros (v1); pe_simpl_subst.
      tylet (apply (type_add_instr u64 vt v1)).
      iIntros (vu); pe_simpl_subst.
      tyseq (rewrite -(Kel1_uniq_vexpr α β va vk wd);
        eapply (type_write_place_instr _ _ _ va vu (PUniq α (Kel1 α β vk wd)) (OfTy u64t) u64t);
        [by apply pctx_wty_same|apply resolve_just|solve_typing]).
      cbn [pctx_plug].
      tyseq (apply (type_vplace_slice_unfocus_blk_instr _ _ _ va (PUniq α PHole) PHole (MB α β)
          (VariableLength vk)); [done|done|done|left; by eexists|solve_typing]).
      tyapply typed_body_tctx_incl.
      { apply (tctx_incl_frame_r +[_] +[]). apply tctx_drop_vplace_uniq; [solve_typing|done|done]. }
      ty_jump_ret.
    }
    intros post [a [i [k []]]] mask π. simpl.
    intros (Hi & Hk & Hspec). rewrite /trans_upper /trans_tail /ret_r /=.
    set ii := match eval_path vi with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    set kk := match eval_path vk with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    split; [exact Hi|]. intros Hii m1 Hm1. split; [exact Hk|]. intros Hkk _ fb _ Hfin.
    apply (Hspec m1); [by rewrite Hm1 Hii|].
    destruct a as [[[[[la ys] ξa] da] ga] ia]. cbn [uniq_bor_current uniq_bor_set_current] in *.
    rewrite uniq_bor_future_eq in Hfin. rewrite (uniq_prvar_app_irrel _ ys) in Hfin.
    rewrite uniq_bor_future_eq Hfin.
    destruct (lookup_lt_is_Some_2 ys (Z.to_nat k) Hk) as [p Hp].
    rewrite /incr_at Hp Hkk (nth_lookup_Some _ _ _ _ Hp) nth_list_insert; [|done].
    rewrite list_insert_insert. destruct p as [p0 [p1 []]]. cbn [phd ptl].
    rewrite fmap_imap. apply imap_ext=> j x Hx.
    have Hpa : ∀ n, false :: false :: false :: replicate n true ++ [] = [false; false] ++ fcode n ++ []
      by done.
    rewrite !Hpa /blk_rfn blk_lookup_opt_col_filter.
    case_decide as Hc; rewrite col_path_elem in Hc.
    - rewrite decide_False; [|intros ->; apply Hc; by rewrite Hii]. simpl.
      destruct x as [[[[[[l0 c0] ξ0] ?] ?] ?] [x1 []]]. done.
    - have -> : j = ii by destruct (decide (j = ii)); [|exfalso; apply Hc; congruence].
      rewrite /= decide_True // decide_True //.
      destruct m1 as [[[[[l1 y1] ζi] d1] g1] idx1]. rewrite uniq_bor_future_eq.
      destruct x as [[[[[[l0 c0] ξ0] ?] ?] ?] [x1 []]]. simpl.
      by rewrite (uniq_prvar_app_irrel (𝔄:=u64ₛ) c0 y1).
  Qed.
End slice_uniq_column.
