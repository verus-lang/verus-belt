From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit value_ctx own uniq_util uniq_bor place_own place_puniq place_resolve place_res_rslv. From lrust.typing Require Import tyapply.
From lrust.lang Require Import lang notation new_delete.
Set Default Proof Using "Type".

(** * Partial resolution of unique borrows

Giving up a place rooted at a unique borrow value while one of its leaves is reborrowed out
(blocked) and the others are not:
- [first_then_end]: the other leaf is an [i32] (prophecy-independent), the borrow is given up
  without a step ([tctx_drop_vplace_uniq], [lty_blk_plain]), then the reborrow ends;
- [snd_of_mut_pair]: the other leaf is a unique borrow (whose value depends on its own
  prophecy), the borrow is given up in a step ([type_giveup_vplace_uniq_instr]).
The final value of the borrow is its current value with the blocked leaf at the final value of
the reborrow. *)

Section uniq_partial.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  (* [S]: a [repr(C)] struct of two [i32]. *)
  Local Definition Sl : syn_typel := [intₛ i32; intₛ i32].
  Local Definition SL := c_layout [MInt i32; MInt i32].
  Local Definition Sₛ := structₛ SL Sl.
  Local Definition St := struct_ty SL +[i32t; i32t].
  (* [X]: a [repr(C)] struct of a unique borrow of an [i32] and an [i32]. *)
  Local Definition Xl : syn_typel := [uniq_borₛ (intₛ i32); intₛ i32].
  Local Definition XL := c_layout [MPtr; MInt i32].
  Local Definition Xₛ := structₛ XL Xl.
  Local Definition Xt α := struct_ty XL +[&uniq{α} i32t; i32t]%T.

  (*
  ```
  fn first_then_end(x: &mut (i32, i32)) {
      let r = &mut x.0;
      /* give up x, with x.0 reborrowed and x.1 not */
      drop(r)
  }
  ```
  *)
  Definition first_then_end : expr := (
    Skip;;                                          (* b as a place *)
    ReBor;;                                         (* unfold *b *)
    let: "r0" := &ᵘ ("b" +ₗ #(struct_off SL Sl 0)) in    (* &mut ( *b).0 *)
    Skip;;                                          (* resolve r0 *)
    jump: "return" [])%E.

  Definition ret_unit : predl_trans' [] unitₛ := λ post '-[], post ().

  (** The final value of [x] is its current value. *)
  Definition first_then_end_spec : predl_trans' [uniq_borₛ Sₛ] unitₛ :=
    λ post '-[m], λ mask π,
      uniq_bor_future (𝔄:=Sₛ) m π =
        -[phd (uniq_bor_current (𝔄:=Sₛ) m); phd (ptl (uniq_bor_current (𝔄:=Sₛ) m))] →
      post () mask π.

  Lemma first_then_end_type ϝ α (k vb: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 0, +[] } ret_unit]
        +[vb ◁ᵥ &uniq{α} St]
        (subst "return" k (subst "b" vb first_then_end)) first_then_end_spec.
  Proof.
    rewrite /first_then_end. simpl_subst.
    tyapply typed_body_impl; last first. {
      (* b as a place rooted at its value, and its referent unfolded *)
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vb α St). }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_unfold_vplace_struct_instr _ _ _ vb SL (PUniq α PHole) +[i32t; i32t]). simpl. solve_typing. }
      { solve_typing. } { reflexivity. }
      (* &mut ( *b).0, at α *)
      tyapply type_let.
      { apply (type_borrow_place_instr _ _ _ vb (PUniq α (PField SL +[] PHole +[OfTy i32t])) α i32t);
          [done|solve_typing|simpl; solve_typing..]. }
      { solve_typing. } { simpl. reflexivity. }
      iIntros (vr0). simpl_subst.
      (* give up b while field 0 is blocked and field 1 is an i32 *)
      tyapply typed_body_tctx_incl.
      { apply (tctx_incl_frame_l +[_] +[] +[_]). apply tctx_drop_vplace_uniq;
          [solve_typing|done|split; [done|split; [by intros ???|done]]]. }
      (* end the reborrow of field 0 *)
      tyapply type_seq.
      { apply (type_resolve_val_instr vr0 (&uniq{α} i32t)). apply uniq_bor.uniq_resolve.
        solve_typing. }
      { solve_typing. } { reflexivity. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [m []] mask π. simpl.
    destruct m as [[[[[l [x1 [x2 []]]] ξi] d] g] idx]. simpl.
    intros Hspec. rewrite /trans_lower /trans_tail /ret_unit /=.
    intros m1 Hc1 Hfin Hres.
    destruct m1 as [[[[[l1 y1] ζi] d1] g1] idx1]. simpl in *. subst y1.
    apply Hspec. rewrite Hfin /=. f_equal. exact Hres.
  Qed.

  (*
  ```
  fn snd_of_mut_pair<'a>(x: &'a mut (&'a mut i32, i32)) -> &'a mut i32 {
      &mut x.1        // x is given up, with x.1 reborrowed and x.0 not
  }
  ```
  *)
  Definition snd_of_mut_pair : expr := (
    Skip;;                                          (* b as a place *)
    ReBor;;                                         (* unfold *b *)
    let: "r1" := &ᵘ ("b" +ₗ #(struct_off XL Xl 1)) in    (* &mut ( *b).1 *)
    (Skip;; #☠);;                                   (* give up b *)
    jump: "return" ["r1"])%E.

  Definition ret_uniq : predl_trans' [uniq_borₛ (intₛ i32)] (uniq_borₛ (intₛ i32)) :=
    λ post '-[r], post r.

  (** The final value of [x] is the (full) value of [x.0] (the inner borrow, which goes back to
      the lender unresolved) and the final value of the result. *)
  Definition snd_of_mut_pair_spec :
      predl_trans' [uniq_borₛ Xₛ] (uniq_borₛ (intₛ i32)) :=
    λ post '-[m], λ mask π, ∀ r: ~~ (uniq_borₛ (intₛ i32)),
      uniq_bor_current r = phd (ptl (uniq_bor_current (𝔄:=Xₛ) m)) →
      uniq_bor_future (𝔄:=Xₛ) m π =
        -[vπ (𝔄:=uniq_borₛ (intₛ i32)) (phd (uniq_bor_current (𝔄:=Xₛ) m)) π;
          uniq_bor_future r π] →
      post r mask π.

  Lemma snd_of_mut_pair_type ϝ α (k vb: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} i32t] } ret_uniq]
        +[vb ◁ᵥ &uniq{α} (Xt α)]
        (subst "return" k (subst "b" vb snd_of_mut_pair)) snd_of_mut_pair_spec.
  Proof.
    rewrite /snd_of_mut_pair. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vb α (Xt α)). }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_unfold_vplace_struct_instr _ _ _ vb XL (PUniq α PHole) +[&uniq{α} i32t; i32t]%T).
        simpl. solve_typing. }
      { solve_typing. } { reflexivity. }
      (* &mut ( *b).1, at α *)
      tyapply type_let.
      { apply (type_borrow_place_instr _ _ _ vb
          (PUniq α (PField XL +[OfTy (&uniq{α} i32t)] PHole +[])) α i32t);
          [done|solve_typing|simpl; solve_typing..]. }
      { solve_typing. } { simpl. reflexivity. }
      iIntros (vr1). simpl_subst.
      (* give up b, with the unblocked unique borrow at field 0 *)
      tyapply type_seq.
      { apply (type_giveup_vplace_uniq_instr _ _ _ vb α
          (StructLty XL +[OfTy (&uniq{α} i32t)%T; UniqBlocked i32t α]));
          [solve_typing|solve_typing|done]. }
      { solve_typing. } { reflexivity. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [m []] mask π. simpl.
    destruct m as [[[[[l [x1 [x2 []]]] ξi] d] g] idx]. simpl.
    intros Hspec. rewrite /trans_upper /trans_tail /ret_uniq /=.
    intros m1 Hc1 Hfin. apply Hspec; [done|]. rewrite Hfin.
    destruct m1 as [[[[[l1 y1] ζi] d1] g1] idx1]. simpl in Hc1. subst y1. done.
  Qed.
End uniq_partial.
