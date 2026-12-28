From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int value_ctx own slice uniq_bor place_resolve.
From lrust.typing Require Import uniq_util tyapply place_fat place_proj_cases place_puniq
  slice_uniq_place slice_elem_place slice_focus_place slice_absorb_place minirust_ops.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * A column of a uniform slice place blocked ([design_docs/slice-unfold-design.md], §3.4)

[get] returns a unique borrow of the field [.0] of the element [i] of a [&mut [(u64, u64)]]:
the elements of the referent are unfolded ([P0 := StructLty PL (hmap OfTy +[u64t; u64t])]), the
element [i] is focused, its field [.0] is borrowed by the generic rule
([type_borrow_place_instr], at the hole [PSliceAt]), and the focused element is absorbed
([type_vplace_slice_absorb_instr]): the slice place is [SliceLty S1], [S1 := StructLty PL
+[UniqBlocked u64t α; OfTy u64t]], the field [.0] of every other element is a blocked leaf from
which nothing was lent. The place is then given up ([tctx_drop_vplace_uniq]): the final value of
the slice is its current value with the field [.0] of the element [i] at the final value of the
result. *)

Section slice_absorb.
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
  fn get<'a>(a: &'a mut [(u64, u64)], i: usize) -> &'a mut u64 {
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

  Definition ret_r : predl_trans' [uniq_borₛ u64ₛ] (uniq_borₛ u64ₛ) := λ post '-[r], post r.

  Definition get_spec : predl_trans' [uniq_borₛ (sliceₛ Pₛ); intₛ usize] (uniq_borₛ u64ₛ) :=
    λ post '-[a; i], λ mask π, (Z.to_nat i < length (uniq_bor_current a))%nat ∧
      ∀ r: ~~ (uniq_borₛ u64ₛ),
        uniq_bor_current r = phd (nth (Z.to_nat i) (uniq_bor_current a) -[0%Z; 0%Z]) →
        uniq_bor_future a π = imap (λ j (x: ~~ Pₛ), if decide (j = Z.to_nat i)
          then -[uniq_bor_future r π; phd (ptl x)] else x) (uniq_bor_current a) →
        post r mask π.

  Lemma get_type ϝ α (k va vi: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} u64t] } ret_r]
        +[va ◁ᵥ &uniq{α} (slice_ty Pt); vi ◁ᵥ int_ty usize]
        (subst "return" k (subst "a" va (subst "i" vi get))) get_spec.
  Proof.
    rewrite /get. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      (* a as a place; the elements of its referent unfolded; its element i focused *)
      tyapply type_seq. { apply (type_uniq_slice_to_vplace_instr _ _ _ va α Pt). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_vplace_slice_unfold_struct_instr _ _ _ va PL (PUniq α PHole)
          (+[u64t; u64t] : typel Pl)); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ va (PUniq α PHole) PHole P0 vi);
          [done|done|by intros|done|done|solve_typing]).
      cbn [pctx_plug].
      (* &mut a[i].0, at α *)
      tylet (rewrite -(Kel_uniq_vptr α); apply (type_borrow_place_instr _ _ _ va (PUniq α (Kel vi)) α u64t);
          [done|solve_typing|simpl; solve_typing..]).
      iIntros (vr); pe_simpl_subst.
      cbn [pctx_plug].
      (* the element i absorbed *)
      tyseq (apply (type_vplace_slice_absorb_instr _ _ _ va (PUniq α PHole) Kf0 u64t α (VariableLength vi));
          [done|done|done|done|left; by eexists|solve_typing]).
      (* a given up, r returned *)
      tyapply typed_body_tctx_incl.
      { apply (tctx_incl_frame_r +[_] +[]). apply tctx_drop_vplace_uniq; [solve_typing|done|done]. }
      ty_jump_ret.
    }
    intros post [a [i []]] mask π. simpl.
    intros [Hi Hspec]. rewrite /trans_upper /trans_tail /ret_r /=.
    set kk := match eval_path vi with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    split; [exact Hi|]. intros Hk m1 Hm1 Hfin.
    apply Hspec; [by rewrite Hm1 Hk|]. rewrite Hfin.
    rewrite fmap_imap. apply imap_ext=> j x Hx.
    have Hp : ∀ n, false :: false :: replicate n true ++ [] = [false] ++ fcode n ++ [] by done.
    rewrite !Hp /blk_rfn blk_lookup_opt_col_filter.
    case_decide as Hc; rewrite col_path_elem in Hc.
    - rewrite decide_False; [|intros ->; apply Hc; by rewrite Hk]. simpl.
      destruct x as [x0 [x1 []]]. done.
    - have -> : j = kk by destruct (decide (j = kk)); [|exfalso; apply Hc; congruence].
      rewrite /= decide_True // decide_True //.
      destruct m1 as [[[[[l1 y1] ζi] d1] g1] idx1]. rewrite uniq_bor_future_eq.
      destruct x as [x0 [x1 []]]. simpl. by rewrite (uniq_prvar_app_irrel (𝔄:=u64ₛ) x0 y1).
  Qed.
End slice_absorb.
