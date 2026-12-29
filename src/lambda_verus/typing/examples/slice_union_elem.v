From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int value_ctx own slice uniq_bor union place_resolve
  place_read place_write.
From lrust.typing Require Import uniq_util tyapply place_fat place_proj_cases place_puniq place_view
  place_union slice_uniq_place slice_elem_place slice_focus_place minirust_ops.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * Unions as the elements of a uniform slice place

[set_b_at] writes the field [b] of the union [a[i]] for [a: &mut [U]] (design u3, a transient
field access): the element [i] focused, the field written at the hole of the focus
([type_write_union_field_instr], which makes [b] the valid field of that element only), the
element unfocused; no column unfold of the union and no new rule. *)

Section slice_union_elem.
  Context `{!typeG Σ}.

  Notation u32t := (int_ty u32).
  Notation u8t := (int_ty u8).
  Local Definition Bl : syn_typel := [intₛ u8; intₛ u8; intₛ u8; intₛ u8].
  Local Definition BL := c_layout (syn_mty <$> Bl).
  Local Definition Bₛ := structₛ BL Bl.
  Local Definition Bt := struct_ty BL +[u8t; u8t; u8t; u8t].
  (* [union U { a: u32, b: [u8; 4] }] (the array as a struct of four bytes). *)
  Local Definition Ul : syn_typel := [intₛ u32; Bₛ].
  Local Definition UL := c_union_layout (syn_mty <$> Ul).
  Local Definition Uₛ := unionₛ UL Ul.
  Local Definition Ut := union_ty UL +[u32t; Bt].

  (** The element [i] of the slice. *)
  Notation Kel vi wd := (PSliceAt (OfTy Ut) (VariableLength (of_val vi)) (wd: ~~ Uₛ) PHole).
  Notation el a i := (PEIndex (VariableLength i) (syn_bsize Uₛ) ((PEVal a) .*{sliceₛ Uₛ})).

  Lemma Kel_uniq_vexpr α (va vi: val) wd : pctx_vexpr (PUniq α (Kel vi wd)) va = pe_addr (el va vi).
  Proof. done. Qed.

  Definition ret_unit : predl_trans' [] (Π! []) := λ post '-[], post -[].

  (** RustHorn's specification: the final value of [a] is its current value with the element [i]
      at the bytes of [y] at the offset of [b] (the other bytes unchanged) and only [b] valid. *)
  Definition set_b_at_spec (wd: ~~ Uₛ) : predl_trans' [uniq_borₛ (sliceₛ Uₛ); intₛ usize; Bₛ] (Π! []) :=
    λ post '-[a; i; y], λ mask π, (Z.to_nat i < length (uniq_bor_current a))%nat ∧
      ∀ fb, syn_fbytes_ok y fb →
        uniq_bor_future a π = <[Z.to_nat i := (union_merge UL Ul
          (nth (Z.to_nat i) (uniq_bor_current a) wd).1 1%fin fb, ponly (Xl:=Ul) 1%fin (Some y))]>
          (uniq_bor_current a) →
        post -[] mask π.

  (*
  ```
  fn set_b_at(a: &mut [U], i: usize, y: [u8; 4]) {
      a[i].b = y;   // a write of a Copy field of a union is safe
  }
  ```
  *)
  Definition set_b_at : expr := (
    Skip;;                                                           (* a as a place *)
    Seq Skip Skip;;                                                  (* focus on a[i] *)
    (pe_addr (el "a" "i") +ₗ #(union_offset UL Ul 1)) <-{(ty_mty Bt)} "y";;   (* a[i].b = y *)
    Seq Skip Skip;;                                                  (* unfocus *)
    jump: "return" [])%E.

  Lemma set_b_at_type ϝ α (k va vi vy: val) (wd: ~~ Uₛ) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 0, +[] } ret_unit]
        +[va ◁ᵥ &uniq{α} (slice_ty Ut); vi ◁ᵥ int_ty usize; vy ◁ᵥ Bt]
        (subst "return" k (subst "a" va (subst "i" vi (subst "y" vy set_b_at))))
        (set_b_at_spec wd).
  Proof.
    rewrite /set_b_at. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_slice_to_vplace_instr _ _ _ va α Ut). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ va (PUniq α PHole) PHole (OfTy Ut) vi);
          [done|done|by intros|done|done|done|solve_typing]).
      cbn [pctx_plug].
      tyseq (rewrite -(Kel_uniq_vexpr α va vi wd);
        apply (type_write_union_field_instr (UL:=UL) _ _ _ va vy (PUniq α (Kel vi wd)) +[u32t; Bt] 1%fin);
        simpl; solve_typing).
      cbn [pctx_plug].
      tyseq (apply (type_vplace_slice_unfocus_instr _ _ _ va (PUniq α PHole) PHole (OfTy Ut) (VariableLength vi));
          [done|done|done|done|solve_typing]).
      tyapply typed_body_tctx_incl.
      { apply tctx_drop_vplace_uniq; [solve_typing|done|done]. }
      ty_jump_ret.
    }
    intros post [a [i [y []]]] mask π.
    rewrite /trans_upper /trans_tail /trans_lower /ret_unit. cbn - [union_merge syn_val syn_fval syn_fbytes_ok].
    intros [Hi Hp]. split; [exact Hi|]. intros Hii. split; [by apply uothers_nocell_of_l|].
    intros fb Hfb _ Hf. apply (Hp fb Hfb).
    destruct a as [[[[[la ys] ξa] da] ga] ia]. cbn [uniq_bor_current uniq_bor_set_current] in *.
    rewrite Hii in Hf. rewrite nth_list_insert in Hf; [|done]. rewrite list_insert_insert in Hf.
    rewrite uniq_bor_future_eq in Hf. rewrite (uniq_prvar_app_irrel _ ys) in Hf.
    rewrite uniq_bor_future_eq Hf fmap_imap.
    etrans; [apply (imap_ext _ (λ _ x, x))|].
    { intros n [bs [o1 [o2 []]]] _. destruct o1, o2 as [[?[?[?[?[]]]]]|]; done. }
    etrans; [apply (imap_const (λ x: ~~ Uₛ, x))|]. apply list_fmap_id.
  Qed.
End slice_union_elem.
