From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit value_ctx struct union union_val
  uniq_bor uniq_util slice tstruct place_puniq place_read place_write place_union place_fat
  place_res_rslv.
From lrust.typing Require Import tyapply.
From lrust.prophecy Require Import pbrel.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * A union in a head field of a struct with an unsized tail, below a unique borrow

[struct T { u: U, data: [u32] }] with [union U { a: u32, b: u32 }]. Inside the region of a
unique borrow, a union may be unfolded in a head field of a struct with an unsized tail: the
head fields are at static offsets and sizes, so the denotation of the struct ([prfn_den])
reads the field at its bytes ([design_docs/union-cells-and-byte-prophecies.md] §12.4).
- [set_tu_a_mut]: [s.u.a = x] for [s: &mut T] with [a] valid: the referent is unfolded into its
  fields ([type_unfold_vplace_tstruct_instr]), the field [b] of [u] invalidated (IL), [u]
  unfolded at [a] (U, below the unique borrow in the head of [T]), [a] written, and [u] folded
  back (F); [s] is given up ([type_giveup_vplace_uniq_instr]). *)

Section union_tail_example.
  Context `{!typeG Σ}.

  (** The valid fields of a cell-free union are apart ([uapart]). *)
  Local Ltac solve_uapart :=
    let i := fresh "i" in let j := fresh "j" in let Hc := fresh "Hc" in
    intros i j ? ? ? Hc; exfalso; apply Hc; repeat (inv_fin i; [done|intros i]); inv_fin i.

  Notation u32t := (int_ty u32).
  Notation u32ₛ := (intₛ u32).
  Local Definition Ul : syn_typel := [u32ₛ; u32ₛ].
  Local Definition UL := c_union_layout (syn_mty <$> Ul).
  Local Definition Uₛ := unionₛ UL Ul.
  Local Definition Ut := union_ty UL +[u32t; u32t].
  Local Definition T_head : struct_layout := c_hlayout [syn_mty Uₛ].
  Local Definition Tₛ := tstructₛ T_head ([Uₛ] ++ [sliceₛ u32ₛ]).
  Local Definition T_ty : type Tₛ := tstruct_ty T_head (+[Ut] h++ +[slice_ty u32t]).
  Local Definition T_u_off : nat := tstruct_off T_head [Uₛ] 0.

  Local Lemma T_goffs_u : tstruct_goffs T_head [Uₛ; sliceₛ u32ₛ] !! 0%nat = Some T_u_off.
  Proof.
    change [Uₛ; sliceₛ u32ₛ] with ([Uₛ] ++ [sliceₛ u32ₛ]).
    rewrite tstruct_goffs_snoc lookup_app_l; [|rewrite length_tstruct_offs /=; lia].
    destruct (lookup_lt_is_Some_2 (tstruct_lay T_head [Uₛ]).(sl_offs) 0) as [o Ho];
      [rewrite length_tstruct_offs /=; lia|].
    by rewrite /T_u_off /tstruct_off Ho.
  Qed.

  (** [( *s).u] and [( *s).u.a]. *)
  Local Notation Ku α := (PUniq α (GPField T_head true +[] PHole +[OfTy (slice_ty u32t)])).
  Local Notation Unone := (+[None; None] : hlist (λ 𝔄, option (lty 𝔄)) Ul).
  Local Notation Kua α := (PUniq α (GPField T_head true +[]
    (PUnionF UL +[u32t; u32t] Unone 0%fin (0%Z: ~~ u32ₛ) PHole) +[OfTy (slice_ty u32t)])).
  Local Notation Ua := (+[Some u32t; None] : hlist (λ 𝔄, option (type 𝔄)) Ul).

  Local Lemma Kua_vexpr α (vs: val) :
    pctx_vexpr (Kua α) vs =
      (BinOp OffsetOp (Proj 0 vs) (MLit (VInt (Z.of_nat T_u_off))) +ₗ #(union_off UL Ul 0))%E.
  Proof.
    rewrite /pctx_vexpr /pctx_place. cbn [pe_addr pe_load ptr_addr syn_kind]. rewrite /struct_goff.
    change (tstruct_goffs T_head [unionₛ UL [u32ₛ; u32ₛ]; sliceₛ u32ₛ])
      with (tstruct_goffs T_head [Uₛ; sliceₛ u32ₛ]).
    by rewrite T_goffs_u.
  Qed.

  Definition ret_unit : predl_trans' [] ()%ST := λ post '-[], post ().

  (*
  ```
  struct T { u: U, data: [u32] }
  fn set_tu_a_mut(s: &mut T, x: u32) { s.u.a = x }
  ```
  (requires [a] valid)
  *)
  Definition set_tu_a_mut : expr := (
    Skip;;                                                       (* s as a place *)
    Seq Skip Skip;;                                              (* its fields *)
    (Skip;; Skip);;                                              (* invalidate ( *s).u.b *)
    (Skip;; Skip);;                                              (* ( *s).u at a *)
    (tstruct_field "s" T_u_off +ₗ #(union_off UL Ul 0)) <-{MInt u32} "x";; (* s.u.a = x *)
    (Skip;; Skip);;                                              (* fold ( *s).u *)
    (Skip;; #☠);;                                                (* s given up *)
    jump: "return" [])%E.

  Lemma set_tu_a_mut_type ϝ α (k vs vx: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 0, +[] } ret_unit]
        +[vs ◁ᵥ &uniq{α} T_ty; vx ◁ᵥ u32t]
        (subst "return" k (subst "s" vs (subst "x" vx set_tu_a_mut)))
        (λ post '-[m; x], λ mask π,
          is_Some ((phd (uniq_bor_current (𝔄:=Tₛ) m)).2 -!! 0%fin) ∧ post tt mask π)%type.
  Proof.
    rewrite /set_tu_a_mut /tstruct_field. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vs α T_ty). }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_unfold_vplace_tstruct_instr _ _ _ vs T_head (PUniq α PHole) +[Ut] u32t);
          [by eexists|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_union_invalidate_leaf_vplace_instr (UL:=UL) _ _ _ vs (Ku α) +[u32t; u32t] 1%fin);
          [apply _|simpl; solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_unfold_vplace_union_instr (UL:=UL) _ _ _ vs (Ku α) +[u32t; u32t] [true; false]);
          [solve_uapart|simpl; solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { rewrite -(Kua_vexpr α vs).
        eapply (type_write_place_instr _ _ _ vs vx (Kua α) (OfTy u32t) u32t);
          [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_fold_vplace_union_instr (UL:=UL) _ _ _ vs (Ku α) +[u32t; u32t] Ua);
          simpl; solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_giveup_vplace_uniq_instr _ _ _ vs α
          (GStructLty T_head true +[OfTy Ut; OfTy (slice_ty u32t)]));
          [solve_typing|solve_typing|done]. }
      { solve_typing. } { reflexivity. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [m [x []]] mask π.
    rewrite /trans_upper /trans_tail /trans_lower /ret_unit /=.
    destruct m as [[[[[l [[cs [o0 [o1 []]]] tl]] ξi] d] g] idx].
    intros [[a Ha] Hp]. simpl in Ha. subst o0. simpl. split; [done|]. intros. exact Hp.
  Qed.
End union_tail_example.
