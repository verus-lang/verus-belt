From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit value_ctx own shr_bor uniq_bor uniq_util
  place_own place_puniq place_resolve place_read place_write union place_union.
From lrust.typing Require Import tyapply place_fat.
From lrust.prophecy Require Import pbrel.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * A union with a field of a generic type ([typing/place_union.v])

The union [union U<T> { a: ManuallyDrop<T>, b: u32 }] for a type [T] that may have cells (the
field [a] has the type [ty] of [T]; [ManuallyDrop] has no counterpart here), in a box [u]:

- [gen_write]: [u.a = t; u.b = 5]: the write of [a] (a field write of the union leaf), then
  (IL-c) at [a] (its cells are forgotten, [type_union_invalidate_leaf_cell_oplace_instr]), so
  that the write of [b] finds no other valid entry with cells.
- [gen_borrow]: [u.a = t; u.b = 5; &mut u.b]: the write of [a], (U) at [a], (I-c) at [a]
  ([type_union_invalidate_cell_oplace_instr]), the write (W0) of [b], the unique borrow of
  [u.b] (no valid sibling: [PctxUExcl]), its resolution and end, and the fold (F). A field that
  is not valid has no place, so [b] is written before it is borrowed. *)

Section union_generic.
  Context `{!typeG Σ} {𝔄} (ty: type 𝔄).

  Notation u32t := (int_ty u32).
  Local Definition Ul : syn_typel := [𝔄; intₛ u32].
  Local Definition UL := c_union_layout (syn_mty <$> Ul).
  Local Definition Uₛ := unionₛ UL Ul.
  Local Definition Ut := union_ty UL +[ty; u32t].

  Definition ret_ubox : predl_trans' [boxₛ Uₛ] (boxₛ Uₛ) := λ post '-[u], post u.

  (** The valid entries other than [a] (at most [b]) have no cells. *)
  Local Lemma uothers_a (x: ~~ Uₛ) : uothers_nocell (UL:=UL) (0%fin: fin (length Ul)) x.
  Proof.
    intros j Hne _. inv_fin j; [done|]. intros j _. inv_fin j; [done|]. intros j. inv_fin j.
  Qed.

  (*
  ```
  fn gen_write<T>(mut u: Box<U<T>>, t: T) -> Box<U<T>> {
      u.a = ManuallyDrop::new(t);
      u.b = 5;     // a is invalidated first: its cells are forgotten
      u
  }
  ```
  *)
  Definition gen_write : expr := (
    ("u" +ₗ #(union_off UL Ul 0)) <-{ty_mty ty} "t";;           (* u.a = t *)
    (Skip;; Skip);;                                              (* invalidate u.a *)
    let: "five" := MLit (VInt 5) in
    ("u" +ₗ #(union_off UL Ul 1)) <-{MInt u32} "five";;         (* u.b = 5 *)
    jump: "return" ["u"])%E.

  Lemma gen_write_type ϝ (k vu vt: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ own_ty 4 Ut] } ret_ubox]
        +[vu ◁ᵥ own_ty 4 Ut; vt ◁ᵥ ty]
        (subst "return" k (subst "t" vt (subst "u" vu gen_write)))
        (λ post '-[u; t], λ mask π, ∀ u', post u' mask π)%type.
  Proof.
    rewrite /gen_write. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_own_to_oplace. }
      (* u.a = t *)
      tyapply type_seq.
      { apply (type_write_union_field_instr (UL:=UL) _ _ _ vu vt (POwn 4 PHole) +[ty; u32t] 0%fin).
        solve_typing. }
      { solve_typing. } { reflexivity. }
      (* (IL-c) at u.a *)
      tyapply type_seq.
      { apply (type_union_invalidate_leaf_cell_oplace_instr (UL:=UL) _ _ _ vu 4 PHole +[ty; u32t] 0%fin).
        solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply type_let.
      { apply (type_val_int_instr u32). apply (bool_decide_unpack _); by vm_compute. }
      { solve_typing. } { reflexivity. }
      iIntros (v5). simpl_subst.
      (* u.b = 5 *)
      tyapply type_seq.
      { apply (type_write_union_field_instr (UL:=UL) _ _ _ vu v5 (POwn 4 PHole) +[ty; u32t] 1%fin).
        solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl.
      { apply tctx_oplace_to_own. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [[lb u] [t []]] mask π.
    rewrite /trans_upper /trans_tail /trans_lower /ret_ubox.
    cbn - [union_merge syn_val syn_fval syn_fbytes_ok ufield_forget uothers_nocell].
    intros Hp. split; [apply uothers_a|]. intros fb _ _ fb' _. split.
    - intros j Hne [y Hy]. exfalso. move: Hy. inv_fin j; [done|]. intros j. inv_fin j; [|intros j; inv_fin j].
      intros _. done.
    - intros fb'' _ _. apply Hp.
  Qed.

  (** The field [b] of [u] with the sibling [o] (the place of [a]). *)
  Local Notation Fb o := (PUnionF UL +[ty; u32t] (+[o; None] : hlist (λ 𝔄, option (lty 𝔄)) Ul)
    1%fin (0%Z : ~~ (intₛ u32)) PHole).

  (*
  ```
  fn gen_borrow<T>(mut u: Box<U<T>>, t: T) -> Box<U<T>> {
      u.a = ManuallyDrop::new(t);
      u.b = 5;              // a is invalidated first ((I-c), on the unfolded union)
      let z = &mut u.b;     // γ: no valid sibling of b
      end z;
      u
  }
  ```
  *)
  Definition gen_borrow : expr := (
    ("u" +ₗ #(union_off UL Ul 0)) <-{ty_mty ty} "t";;           (* u.a = t *)
    (Skip;; Skip);;                                              (* (U) u at a *)
    (Skip;; Skip);;                                              (* (I-c) u.a *)
    let: "five" := MLit (VInt 5) in
    ("u" +ₗ #(union_off UL Ul 1)) <-{MInt u32} "five";;         (* u.b = 5 (W0) *)
    Newlft;;                                                     (* γ *)
    let: "z" := &ᵘ ("u" +ₗ #(union_off UL Ul 1)) in            (* &mut u.b at γ *)
    Skip;;                                                       (* resolve z *)
    Endlft;;                                                     (* end γ *)
    (Skip;; Skip);;                                              (* fold u *)
    jump: "return" ["u"])%E.

  Lemma gen_borrow_type ϝ (k vu vt: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ own_ty 4 Ut] } ret_ubox]
        +[vu ◁ᵥ own_ty 4 Ut; vt ◁ᵥ ty]
        (subst "return" k (subst "t" vt (subst "u" vu gen_borrow)))
        (λ post '-[u; t], λ mask π, ∀ u', post u' mask π)%type.
  Proof.
    rewrite /gen_borrow. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_own_to_oplace. }
      (* u.a = t *)
      tyapply type_seq.
      { apply (type_write_union_field_instr (UL:=UL) _ _ _ vu vt (POwn 4 PHole) +[ty; u32t] 0%fin).
        solve_typing. }
      { solve_typing. } { reflexivity. }
      (* (U) at a *)
      tyapply type_seq.
      { apply (type_unfold_oplace_union_instr (UL:=UL) _ _ _ vu 4 PHole +[ty; u32t] [true; false]);
          [apply (uapart_one UL Ul _ 0%fin)=> j; inv_fin j; [done|];
           intros j; inv_fin j; [by intros [=]|]; intros j; inv_fin j|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* (I-c) at a *)
      tyapply type_seq.
      { apply (type_union_invalidate_cell_oplace_instr (UL:=UL) _ _ _ vu 4 PHole +[ty; u32t]
          [true; false] 0%fin). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply type_let.
      { apply (type_val_int_instr u32). apply (bool_decide_unpack _); by vm_compute. }
      { solve_typing. } { reflexivity. }
      iIntros (v5). simpl_subst.
      (* u.b = 5 (W0) *)
      tyapply type_seq.
      { apply (type_write_union_empty_instr (UL:=UL) _ _ _ vu v5 (POwn 4 PHole) +[ty; u32t]
          [false; false] 1%fin). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply (type_newlft [ϝ]). iIntros (γ).
      (* &mut u.b at γ *)
      tyapply type_let.
      { eapply (typed_instr_tr_impl _ _ _ _ _ _ _ (λ (post: predl [uniq_borₛ (intₛ u32); oplaceₛ Uₛ])
          '(-[x]: plist (~~) [oplaceₛ Uₛ]), λ mask π, ∀ m1: ~~ (uniq_borₛ (intₛ u32)),
          uniq_bor_current m1 = pctx_get (POwn 4 (Fb None)) x.1 →
          post -[m1; (x.1, (pctx_vpath (POwn 4 (Fb None)), uniq_bor_ξi m1) :: x.2)] mask π));
          last first.
        { apply (type_borrow_place_instr _ _ _ vu (POwn 4 (Fb None)) γ u32t);
            [done|solve_typing|simpl; solve_typing..]. }
        done. }
      { solve_typing. } { reflexivity. }
      iIntros (vz). simpl_subst.
      tyapply type_seq.
      { apply (type_resolve_val_instr vz (&uniq{γ} u32t)). apply uniq_bor.uniq_resolve.
        solve_typing. }
      { solve_typing. } { reflexivity. }
      (* end γ *)
      tyapply (type_endlft _ _ _ _ γ).
      { solve_typing. }
      { simpl. eapply unblock_tctx_impl; last first.
        { apply (unblock_tctx_oplace_deep _ _ _ (Fb None) u32t); [done|solve_typing|].
          apply unblock_tctx_nil. }
        intros π xl xl' H. exact H. }
      (* fold u *)
      tyapply type_seq.
      { apply (type_fold_oplace_union_instr (UL:=UL) _ _ _ vu 4 PHole +[ty; u32t]
          (+[None; Some u32t] : hlist (λ 𝔄, option (type 𝔄)) Ul)). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl.
      { apply tctx_oplace_to_own. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [[lb u] [t []]] mask π.
    rewrite /trans_upper /trans_tail /trans_lower /ret_ubox.
    cbn - [union_merge syn_val syn_fval syn_fbytes_ok ufield_forget uothers_nocell].
    intros Hp. split; [apply uothers_a|]. intros fb _ _. split; [done|]. intros fb' _. split.
    - intros j Hne [y Hy]. exfalso. move: Hy. inv_fin j; [done|]. intros j. inv_fin j; [|intros j; inv_fin j].
      intros _. done.
    - repeat (intros ? || case_match); apply Hp.
  Qed.
End union_generic.
