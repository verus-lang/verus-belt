From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int value_ctx own slice uniq_bor place_resolve
  place_read place_write.
From lrust.typing Require Import uniq_util tyapply place_fat place_proj_cases place_puniq
  slice_uniq_place slice_elem_place slice_focus_place slice_absorb_place slice_absorb_dep minirust_ops.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * A column of a uniform slice place blocked, at a leaf type with prophecies
([design_docs/slice-unfold-handover.md], "Representation of decision 1")

[get] returns a unique borrow of the field [.0] of the element [i] of a
[&mut [(&mut u64, u64)]]: as [get] of [slice_absorb.v], but the field [.0] is a unique borrow, so
the other elements get blocked leaves refined by fresh variables, resolved to their current
values by the absorb ([type_vplace_slice_absorb_dep_instr]). The final value of the slice is its
current value with the field [.0] of the element [i] at the final value of the result. *)

Section slice_absorb_dep.
  Context `{!typeG Σ}.

  Notation u64t := (int_ty u64).
  Notation u64ₛ := (intₛ u64).
  Local Definition ML := c_layout [syn_mty (uniq_borₛ u64ₛ); MInt u64].
  Local Definition Ml := [uniq_borₛ u64ₛ; u64ₛ].
  Local Definition Mt α := struct_ty ML (+[(&uniq{α} u64t)%T; u64t] : typel Ml).
  Local Definition Mₛ := structₛ ML Ml.
  Local Definition M0 α : lty Mₛ := StructLty ML (hmap (λ _ ty, OfTy ty) (+[(&uniq{α} u64t)%T; u64t] : typel Ml)).

  (** The field [.0] of a pair. *)
  Notation Kf0 := (PField ML +[] PHole +[OfTy u64t]).
  (** The field [.0] of the focused element [i] (a default value of the element). *)
  Notation Kel α vi wd := (PSliceAt (M0 α) (VariableLength (of_val vi)) (wd: ~~ Mₛ) Kf0).
  (** The place [a[i].0] of the referent of the pointer [a]. *)
  Notation fst a i := ((PEIndex (VariableLength i) (syn_bsize Mₛ) ((PEVal a) .*{sliceₛ Mₛ}))
    .[struct_offset ML Ml 0]).

  Lemma Kel_uniq_vptr α (va vi: val) wd : pctx_vptr (PUniq α (Kel α vi wd)) va = pe_ptr (fst va vi).
  Proof. done. Qed.

  (*
  ```
  fn get<'a>(a: &'a mut [(&'a mut u64, u64)], i: usize) -> &'a mut &'a mut u64 {
      &mut a[i].0
  }
  ```
  *)
  Definition get : expr := (
    Skip;;                                                           (* a as a place *)
    Seq Skip Skip;;                                                  (* the elements of *a unfolded *)
    Seq Skip Skip;;                                                  (* focus on a[i] *)
    let: "r" := &ᵘ (pe_ptr (fst "a" "i")) in                         (* &mut a[i].0 *)
    Seq Skip Skip;;                                                  (* absorb *)
    jump: "return" ["r"])%E.

  Definition ret_r : predl_trans' [uniq_borₛ (uniq_borₛ u64ₛ)] (uniq_borₛ (uniq_borₛ u64ₛ)) :=
    λ post '-[r], post r.

  Definition get_spec (wd: ~~ Mₛ) : predl_trans' [uniq_borₛ (sliceₛ Mₛ); intₛ usize] (uniq_borₛ (uniq_borₛ u64ₛ)) :=
    λ post '-[a; i], λ mask π, (Z.to_nat i < length (uniq_bor_current a))%nat ∧
      ∀ r: ~~ (uniq_borₛ (uniq_borₛ u64ₛ)),
        uniq_bor_current r = phd (nth (Z.to_nat i) (uniq_bor_current a) wd) →
        uniq_bor_future a π = imap (λ j (x: ~~ Mₛ), if decide (j = Z.to_nat i)
          then -[uniq_bor_future r π; phd (ptl x)] else vπ x π) (uniq_bor_current a) →
        post r mask π.

  Lemma get_type ϝ α (k va vi: val) (wd: ~~ Mₛ) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} (&uniq{α} u64t)] } ret_r]
        +[va ◁ᵥ &uniq{α} (slice_ty (Mt α)); vi ◁ᵥ int_ty usize]
        (subst "return" k (subst "a" va (subst "i" vi get))) (get_spec wd).
  Proof.
    rewrite /get. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_slice_to_vplace_instr _ _ _ va α (Mt α)). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_vplace_slice_unfold_struct_instr _ _ _ va ML (PUniq α PHole)
          (+[(&uniq{α} u64t)%T; u64t] : typel Ml)); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ va (PUniq α PHole) PHole (M0 α) vi);
          [done|done|by intros|done|done|solve_typing]).
      cbn [pctx_plug].
      tylet (rewrite -(Kel_uniq_vptr α va vi wd); apply (type_borrow_place_instr _ _ _ va (PUniq α (Kel α vi wd)) α (&uniq{α} u64t)%T);
          [done|solve_typing|simpl; solve_typing..]).
      iIntros (vr); pe_simpl_subst.
      cbn [pctx_plug].
      tyseq (apply (type_vplace_slice_absorb_dep_instr _ _ _ va (PUniq α PHole) Kf0 (&uniq{α} u64t)%T α (VariableLength vi));
          [done|done|done|by eexists|solve_typing]).
      tyapply typed_body_tctx_incl.
      { apply (tctx_incl_frame_r +[_] +[]). apply tctx_drop_vplace_uniq; [solve_typing|done|done]. }
      ty_jump_ret.
    }
    intros post [a [i []]] mask π. simpl.
    intros [Hi Hspec]. rewrite /trans_upper /trans_tail /ret_r /=.
    set kk := match eval_path vi with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    split; [exact Hi|]. intros Hk m1 Hm1 ξs Hξl Hobs Hfin.
    apply Hspec; [by rewrite Hm1 Hk|]. rewrite Hfin.
    rewrite fmap_imap. apply imap_ext=> j x Hx.
    have Hp : ∀ n, false :: false :: replicate n true ++ [] = [false] ++ fcode n ++ [] by done.
    rewrite !Hp. destruct (decide (j = kk)) as [->|Hj].
    - rewrite decide_True; [|done]. rewrite /blk_rfn blk_lookup_opt_col_entries_out; last first.
      { rewrite col_path_elem. by intros ?. }
      rewrite /= decide_True //.
      destruct m1 as [[[[[l1 y1] ζi] d1] g1] idx1]. rewrite uniq_bor_future_eq.
      destruct x as [x0 [x1 []]]. simpl. by rewrite (uniq_prvar_app_irrel (𝔄:=uniq_borₛ u64ₛ) x0 y1).
    - rewrite decide_False; [|by rewrite -Hk].
      have [ξ Hξ] : is_Some (ξs !! j).
      { apply lookup_lt_is_Some_2. rewrite Hξl. by eapply lookup_lt_Some. }
      rewrite /blk_rfn (blk_lookup_opt_col_entries_in _ _ _ _ _ j ξ) //.
      have Hπ := Hobs j x Hj Hx. rewrite (list_lookup_total_correct _ _ _ Hξ) in Hπ.
      destruct x as [x0 [x1 []]]. simpl in *. by rewrite Hπ.
  Qed.
End slice_absorb_dep.
