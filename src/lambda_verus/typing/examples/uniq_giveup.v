From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int value_ctx own uniq_bor slice
  place_puniq place_resolve place_read place_write slice_uniq_place.
From lrust.typing Require Import uniq_util place_res_rslv. From lrust.typing Require Import tyapply.
From lrust.lang Require Import lang notation.
From lrust.typing Require Import place_proj_cases.
Set Default Proof Using "Type".

(** * Giving up unique borrows with nested unfolded borrows

The giveup rule [type_giveup_vplace_uniq_instr] has a single condition on the place, that it has
no opened node ([lty_no_opened];
[design_docs/rule-simplification.md]). A borrow [w: &mut &mut [i32]] is given
up:
- with [*w] unfolded, the inner referent a leaf of the unsized [[i32]] ([give_nested]);
- with [*w] unfolded, [**w] a slice place split at [i], its element [i] written (a nested
  fat compound referent, [set_nested]). *)

Section uniq_giveup.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Notation i32ₛ := (intₛ i32).
  Local Definition St := slice_ty i32t.
  Local Definition Sₛ := sliceₛ i32ₛ.

  Notation Kw α β := (PUniq α (PUniq β PHole)).
  Notation Ks1 vi := (PConcatR (SliceLty i32t) PHole (VariableLength (of_val vi))).
  Notation Ks2 vi := (PConcatR (SliceLty i32t)
    (PConcatL PHole (SliceLty i32t) (ConstLength 1)) (VariableLength (of_val vi))).
  Notation Kel α β vi := (PUniq α (PUniq β (PConcatR (SliceLty i32t)
    (PConcatL (PElem (0%Z: ~~ i32ₛ) PHole) (SliceLty i32t) (ConstLength 1))
    (VariableLength (of_val vi))))).
  Notation Dsplit lel vi := (ConcatLty (SliceLty i32t)
    (ConcatLty (ArrayLty 1 lel) (SliceLty i32t) (ConstLength 1)) (VariableLength (of_val vi))).

  Definition ret_none : predl_trans' [] (Π! []) := λ post '-[], post -[].

  (*
  ```
  fn give_nested<'a, 'b>(w: &'a mut &'b mut [i32]) { let _ = &mut **w; }
  ```
  [*w] is unfolded ([w ◁ₗ UniqLty (UniqLty (OfTy [i32]) β) α]) and [w] given up.
  *)
  Definition give_nested : expr := (
    Skip;;                                                      (* w as a place *)
    Seq Skip Skip;;                                             (* *w unfolded *)
    (Skip;; #☠);;                                               (* w given up *)
    jump: "return" [])%E.

  Lemma give_nested_type ϝ α β (k vw: val) :
    ⊢ typed_body [ϝ ⊑ₑ α; α ⊑ₑ β] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 0, +[] } ret_none]
        +[vw ◁ᵥ &uniq{α} (&uniq{β} St)]
        (subst "return" k (subst "w" vw give_nested))
        (λ post '-[w], λ mask π, post -[] mask π).
  Proof.
    rewrite /give_nested. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq.
      { apply (type_uniq_to_vplace_instr _ _ _ vw α (&uniq{β} St)). }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_unfold_vplace_uniq_instr _ _ _ vw (PUniq α PHole) St β). solve_typing. }
      { solve_typing. } { reflexivity. }
      (* give up w: the inner referent is a leaf of an unsized type *)
      tyapply type_seq.
      { apply (type_giveup_vplace_uniq_instr _ _ _ vw α (UniqLty (OfTy St) β));
          [solve_typing|solve_typing|done]. }
      { solve_typing. } { reflexivity. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [w []] mask π. simpl. intros Hp. rewrite /trans_upper /trans_tail /ret_none /=.
    intros. done.
  Qed.

  (** The address of [( **w)[i]]: the inner fat pointer is loaded, its address projected out. *)
  Notation w_elem w i := (Proj 0 (Load Na1Ord fat_mty w) +ₗ i * #(syn_bsize i32ₛ))%E.

  Lemma Kel_vexpr α β (vw vi: val) : pctx_vexpr (Kel α β vi) vw = w_elem (of_val vw) (of_val vi).
  Proof. by rewrite /= eval_path_of_val. Qed.

  (*
  ```
  fn set_nested<'a, 'b>(w: &'a mut &'b mut [i32], i: usize, v: i32) { ( **w)[i] = v; }
  ```
  [*w] is unfolded, [**w] is the slice place of its elements, split at [i]; the element is
  written; [w] is given up with its inner referent unfolded.
  *)
  Definition set_nested : expr := (
    Skip;;                                                      (* w as a place *)
    Seq Skip Skip;;                                             (* *w unfolded *)
    Seq Skip Skip;;                                             (* **w as a slice place *)
    Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;;             (* its element i *)
    w_elem "w" "i" <-{MInt i32} "v";;                           (* ( **w)[i] = v *)
    (Skip;; #☠);;                                               (* w given up *)
    jump: "return" [])%E.

  Lemma set_nested_type ϝ α β (k vw vi vv: val) :
    ⊢ typed_body [ϝ ⊑ₑ α; α ⊑ₑ β] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 0, +[] } ret_none]
        +[vw ◁ᵥ &uniq{α} (&uniq{β} St); vi ◁ᵥ int_ty usize; vv ◁ᵥ i32t]
        (subst "return" k (subst "w" vw (subst "i" vi (subst "v" vv set_nested))))
        (λ post '-[w; i; v], λ mask π,
          (Z.to_nat i < length (uniq_bor_current (𝔄:=Sₛ) (uniq_bor_current (𝔄:=uniq_borₛ Sₛ) w)) ∧
          post -[] mask π)%type).
  Proof.
    rewrite /set_nested. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq.
      { apply (type_uniq_to_vplace_instr _ _ _ vw α (&uniq{β} St)). }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_unfold_vplace_uniq_instr _ _ _ vw (PUniq α PHole) St β). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_unfold_vplace_uniq_slice_instr _ _ _ vw (Kw α β) β i32t); [done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_split_path_instr _ _ _ vw (Kw α β) PHole i32t vi);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_split_const_instr _ _ _ vw (Kw α β) (Ks1 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_subslice_to_array_instr _ _ _ vw (Kw α β) (Ks2 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* ( **w)[i] = v *)
      tyapply type_seq.
      { rewrite -(Kel_vexpr α β).
        eapply (type_write_place_instr _ _ _ vw vv (Kel α β vi) (OfTy i32t) i32t);
          [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      (* give up w: the inner referent is a split slice place *)
      tyapply type_seq.
      { apply (type_giveup_vplace_uniq_instr _ _ _ vw α (UniqLty (Dsplit (OfTy i32t) vi) β));
          [solve_typing|solve_typing|done]. }
      { solve_typing. } { reflexivity. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [w [i [v []]]] mask π. simpl.
    rewrite /trans_upper /trans_tail /trans_lower /ret_none /=.
    destruct w as [[[[[l [[[[[l' xs] ξb] db] gb] idxb]] ξa] da] ga] idxa]. simpl.
    intros [Hi Hspec]. split; [lia|]. intros Hk. rewrite Hk.
    have Hlt : (Z.to_nat i < length xs)%nat by lia.
    destruct (lookup_lt_is_Some_2 xs (Z.to_nat i) Hlt) as [x Hx].
    rewrite (drop_S xs x (Z.to_nat i) Hx) /=.
    split; [lia|]. split; [done|]. intros. done.
  Qed.
End uniq_giveup.
