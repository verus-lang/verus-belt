From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int value_ctx own shr_bor uniq_bor slice
  place_own place_puniq place_resolve place_read place_write place_pshr slice_uniq_place.
From lrust.typing Require Import uniq_util. From lrust.typing Require Import tyapply.
From lrust.lang Require Import lang notation.
From lrust.typing Require Import place_proj_cases.
Set Default Proof Using "Type".

(** * Slice borrows stored in places ([design_docs/layout-meta-and-slices.md], §14)

A struct [S { f: &mut [i32], g: &[i32] }] in a box [s: Box<S>] (an owned place,
[s ◁ₗown{32} …]). Its fields are fat pointers ([fat_mty]); in the place, the field [f] is a
fat pointer node ([UniqLty (OfTy (slice_ty i32t)) α], [uniq_node]) and [g] the view of a shared
reference ([ShrLty … β]).
- [set_f]: [s.f[i] = v], at a runtime index [i]: the field is unfolded into the node
  ([type_unfold_oplace_uniq_instr], which also covers an unsized referent), the referent into the slice
  place of its elements ([type_unfold_vplace_uniq_slice_instr]), which is split at [i] and [1]
  at the nested borrow ([type_vplace_slice_*_instr]); the element is written with the
  generic [type_write_place_instr] at the address [Proj 0 (!{fat} (s +ₗ 0)) +ₗ i * 4] (the load
  of the fat pointer, [ptr_load_expr]); everything is folded back;
- [get_g]: [s.g[1]], a constant index below the shared reference in the place: the view of its
  referent is changed for a split one ([type_change_vplace_shr_gen_instr], under [2 ≤ len]),
  the element read with the generic [type_read_place_instr], the view changed back;
- [local_rw]: [x = b[i]; b[i] = v] for [b: Box<&mut [i32]>] (a local of type [&mut [i32]]): the
  place [b ◁ₗown{16} UniqLty (OfTy (slice_ty i32t)) α] (the fat pointer node directly below the
  box), its slice place, the element read and written;
- [borrow_elem]: [&mut b[i]] at a local lifetime (the generic [type_borrow_place_instr]), the
  lifetime ended and the element unblocked ([unblock_tctx_oplace_deep]), folded back. *)

Section slice_field.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Notation i32ₛ := (intₛ i32).
  Local Definition St := slice_ty i32t.
  Local Definition Sₛ := sliceₛ i32ₛ.
  Local Definition Sl : syn_typel := [uniq_borₛ Sₛ; at_locₛ Sₛ].
  Local Definition SL := c_layout [fat_mty; fat_mty].
  Local Definition S (α β: lft) := struct_ty SL +[(&uniq{α} St)%T; (&shr{β} St)%T].

  (** The field [f] (below [s]), the element [i] of its referent. *)
  Notation Kf α β := (PField SL +[] PHole +[OfTy (&shr{β} St)%T]).
  Notation Kfu α β := (POwn 32 (PField SL +[] (PUniq α PHole) +[OfTy (&shr{β} St)%T])).
  Notation Ks1 vi := (PConcatR (SliceLty i32t) PHole (VariableLength (of_val vi))).
  Notation Ks2 vi := (PConcatR (SliceLty i32t)
    (PConcatL PHole (SliceLty i32t) (ConstLength 1)) (VariableLength (of_val vi))).
  Notation Kel α β vi := (POwn 32 (PField SL +[] (PUniq α (PConcatR (SliceLty i32t)
    (PConcatL (PElem (0%Z: ~~ i32ₛ) PHole) (SliceLty i32t) (ConstLength 1))
    (VariableLength (of_val vi)))) +[OfTy (&shr{β} St)%T])).

  (** [&mut s.f[i]]'s address: the fat pointer [s.f] is loaded, its address projected out. *)
  Notation f_elem s i :=
    (Proj 0 (Load Na1Ord fat_mty (s +ₗ #(struct_off SL Sl 0))) +ₗ i * #(syn_bsize i32ₛ))%E.

  Lemma Kel_vexpr α β (vs vi: val) : pctx_vexpr (Kel α β vi) vs = f_elem (of_val vs) (of_val vi).
  Proof. by rewrite /= eval_path_of_val. Qed.

  Definition ret_s : predl_trans' [boxₛ (structₛ SL Sl)] (boxₛ (structₛ SL Sl)) :=
    λ post '-[s], post s.

  (*
  ```
  struct S<'a, 'b> { f: &'a mut [i32], g: &'b [i32] }
  fn set_f(mut s: Box<S>, i: usize, v: i32) -> Box<S> { s.f[i] = v; s }
  ```
  *)
  Definition set_f : expr := (
    (Skip;; Skip);;                                              (* *s.f as a place *)
    (Skip;; Skip);;                                              (* its slice place *)
    (Skip;; Skip);; (Skip;; Skip);; (Skip;; Skip);;              (* its element i *)
    f_elem "s" "i" <-{MInt i32} "v";;                            (* s.f[i] = v *)
    (Skip;; Skip);; (Skip;; Skip);; (Skip;; Skip);;              (* fold the slice place *)
    (Skip;; Skip);; (Skip;; Skip);;                              (* fold s.f *)
    jump: "return" ["s"])%E.

  Lemma set_f_type ϝ α β (k vs vi vv: val) :
    ⊢ typed_body [ϝ ⊑ₑ α; ϝ ⊑ₑ β] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ own_ty 32 (S α β)] } ret_s]
        +[vs ◁ᵥ own_ty 32 (S α β); vi ◁ᵥ int_ty usize; vv ◁ᵥ i32t]
        (subst "return" k (subst "s" vs (subst "i" vi (subst "v" vv set_f))))
        (λ post '-[((l, _), -[u; r]); i; v], λ mask π,
          (Z.to_nat i < length (uniq_bor_current (𝔄:=Sₛ) u) ∧
          ∀ u': ~~ (uniq_borₛ Sₛ),
            uniq_bor_current u' = <[Z.to_nat i := v]> (uniq_bor_current (𝔄:=Sₛ) u) →
            uniq_bor_future u' π = uniq_bor_future (𝔄:=Sₛ) u π →
            ∀ fb, post ((l, fb), -[u'; r]) mask π)%type).
  Proof.
    rewrite /set_f. simpl_subst.
    tyapply typed_body_impl; last first. {
      (* s as an owned place, its fields *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). eapply tctx_incl_trans; [apply tctx_own_to_oplace|].
        apply (tctx_unfold_oplace_struct _ _ _ _ SL PHole +[(&uniq{α} St)%T; (&shr{β} St)%T]). }
      (* *s.f as a place: the fat pointer node *)
      tyapply type_seq.
      { apply (type_unfold_oplace_uniq_instr _ _ _ vs 32 (Kf α β) St α). solve_typing. }
      { solve_typing. } { reflexivity. }
      (* its slice place *)
      tyapply type_seq.
      { apply (type_unfold_vplace_uniq_slice_instr _ _ _ vs (Kfu α β) α i32t);
          [done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* its element i *)
      tyapply type_seq.
      { apply (type_vplace_slice_split_path_instr _ _ _ vs (Kfu α β) PHole i32t vi);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_split_const_instr _ _ _ vs (Kfu α β) (Ks1 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_subslice_to_array_instr _ _ _ vs (Kfu α β) (Ks2 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* s.f[i] = v *)
      tyapply type_seq.
      { rewrite -(Kel_vexpr α β).
        eapply (type_write_place_instr _ _ _ vs vv (Kel α β vi) (OfTy i32t) i32t);
          [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      (* fold the slice place *)
      tyapply type_seq.
      { apply (type_vplace_slice_array_to_subslice_instr _ _ _ vs (Kfu α β) (Ks2 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_join_const_instr _ _ _ vs (Kfu α β) (Ks1 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_join_path_instr _ _ _ vs (Kfu α β) PHole i32t vi);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* fold s.f *)
      tyapply type_seq.
      { apply (type_fold_vplace_uniq_slice_instr _ _ _ vs (Kfu α β) α i32t); [done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_fold_oplace_uniq_instr _ _ _ vs 32 (Kf α β) St α). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). eapply tctx_incl_trans;
          [apply (tctx_fold_oplace_struct _ _ _ _ SL PHole +[(&uniq{α} St)%T; (&shr{β} St)%T])|].
        apply tctx_oplace_to_own. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { apply resolve_tctx_cons_just. apply resolve_tctx_nil. }
      { reflexivity. }
    }
    intros post [[[l bs] [u [r []]]] [i [v []]]] mask π. simpl.
    rewrite /trans_upper /trans_tail /trans_lower /ret_s /=.
    destruct u as [[[[[l' xs] ξi] d0] g0] idx0]. simpl. intros [Hi Hspec].
    split; [lia|]. intros Hk. rewrite Hk.
    have Hlt : (Z.to_nat i < length xs)%nat by lia.
    destruct (lookup_lt_is_Some_2 xs (Z.to_nat i) Hlt) as [x Hx].
    rewrite (drop_S xs x (Z.to_nat i) Hx) /=.
    split; [lia|]. split; [done|]. intros _ fb _ d g idx.
    rewrite (_: ∀ (l: list Z), match l with [] => [] | x :: xs' => x :: xs' end = l); [|by intros []].
    rewrite !take_drop. apply Hspec.
    - simpl. rewrite drop_0 insert_take_drop //.
    - rewrite /uniq_bor_future !vπ_uniq_bor /=. apply (uniq_prvar_app_irrel (𝔄:=Sₛ)).
  Qed.
  (** The field [g] (below [s]), the element [1] of its referent, below the shared reference. *)
  Notation Kg α := (PField SL +[OfTy (&uniq{α} St)%T] PHole +[]).
  Notation Lg := (ConcatLty (SliceLty i32t)
    (ConcatLty (ArrayLty 1 (OfTy i32t)) (SliceLty i32t) (ConstLength 1)) (ConstLength 1)).
  Notation Kr α β := (POwn 32 (PField SL +[OfTy (&uniq{α} St)%T] (PShr β (PConcatR (SliceLty i32t)
    (PConcatL (PElem (0%Z: ~~ i32ₛ) PHole) (SliceLty i32t) (ConstLength 1)) (ConstLength 1))) +[])).

  Notation g_elem s :=
    (Proj 0 (Load Na1Ord fat_mty (s +ₗ #(struct_off SL Sl 1))) +ₗ #(1 * syn_bsize i32ₛ)%nat)%E.

  Lemma Kr_vexpr α β (vs: val) : pctx_vexpr (Kr α β) vs = g_elem (of_val vs).
  Proof. done. Qed.

  Definition ret_sx : predl_trans' [boxₛ (structₛ SL Sl); i32ₛ] (Π! [boxₛ (structₛ SL Sl); i32ₛ]) :=
    λ post '-[s; x], post -[s; x].

  (*
  ```
  fn get_g(s: Box<S>) -> (Box<S>, i32) { let x = s.g[1]; (s, x) }
  ```
  *)
  Definition get_g : expr := (
    (Skip;; Skip);;                                              (* *s.g as a view *)
    (Skip;; Skip);;                                              (* its element 1 *)
    let: "x" := !ᶜ{MInt i32} (g_elem "s") in                     (* s.g[1] *)
    (Skip;; Skip);;                                              (* the view back *)
    (Skip;; Skip);;                                              (* fold s.g *)
    jump: "return" ["s"; "x"])%E.

  Lemma get_g_type ϝ α β (k vs: val) :
    ⊢ typed_body [ϝ ⊑ₑ α; ϝ ⊑ₑ β] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 2, +[vhd v ◁ᵥ own_ty 32 (S α β); vhd (vtl v) ◁ᵥ i32t] } ret_sx]
        +[vs ◁ᵥ own_ty 32 (S α β)]
        (subst "return" k (subst "s" vs get_g))
        (λ post '-[((l, _), -[u; r])], λ mask π,
          (2 ≤ length r.2 ∧ ∀ fb, post -[((l, fb), -[u; r]); (r.2 !!! 1%nat)] mask π)%type).
  Proof.
    rewrite /get_g. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_trans; [apply tctx_own_to_oplace|].
        apply (tctx_unfold_oplace_struct _ _ _ _ SL PHole +[(&uniq{α} St)%T; (&shr{β} St)%T]). }
      (* *s.g as a view *)
      tyapply type_seq.
      { apply (type_unfold_oplace_shr_instr _ _ _ vs 32 (Kg α) β St). solve_typing. }
      { solve_typing. } { reflexivity. }
      (* its element 1, for 2 ≤ len *)
      tyapply type_seq.
      { apply (type_change_vplace_shr_gen_instr _ _ _ vs (POwn 32 (Kg α)) β PHole (OfTy St) Lg
          (λ ys, 2 ≤ length ys)); [solve_typing|done| | |].
        - apply lty_num_receipts_le_of_eq; fun_ext=> e. fun_ext=> mm. by rewrite /= ?Nat.mul_0_r.
        - solve_lty_wf_to.
        - intros ys _ Hl. simpl. rewrite !length_take !length_drop.
          split_and!; try done; try lia. apply Forall_true. by intros. }
      { solve_typing. } { reflexivity. }
      (* s.g[1] *)
      tyapply type_let.
      { rewrite -(Kr_vexpr α β).
        apply (type_read_place_instr _ _ _ vs (Kr α β) (OfTy i32t) i32t static);
          [done|apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vx). simpl_subst.
      (* the view back *)
      tyapply type_seq.
      { apply (type_change_vplace_shr_instr _ _ _ vs (POwn 32 (Kg α)) β PHole Lg (OfTy St));
          [solve_typing|done| |done|solve_lty_wf_to].
        apply lty_num_receipts_le_of_eq; fun_ext=> e. fun_ext=> mm. by rewrite /= ?Nat.mul_0_r. }
      { solve_typing. } { reflexivity. }
      (* fold s.g *)
      tyapply type_seq.
      { apply (type_fold_oplace_shr_instr _ _ _ vs 32 (Kg α) β St). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). eapply tctx_incl_trans;
          [apply (tctx_fold_oplace_struct _ _ _ _ SL PHole +[(&uniq{α} St)%T; (&shr{β} St)%T])|].
        apply tctx_oplace_to_own. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [[[l bs] [u [r []]]] []] mask π. simpl.
    rewrite /trans_upper /trans_tail /trans_lower /ret_sx /=.
    intros [Hl Hpost]. split; [done|].
    destruct r as [lr [|y0 [|y1 ys]]]; simpl in *; [lia|lia|done].
  Qed.
  (** A slice borrow in a box (or a local): [b ◁ₗown{16} UniqLty (OfTy St) α] after the unfolding
      of [*b], the place of §14 ([design_docs/layout-meta-and-slices.md]). *)
  Notation Kb α := (POwn 16 (PUniq α PHole)).
  Notation Kbe α vi := (POwn 16 (PUniq α (PConcatR (SliceLty i32t)
    (PConcatL (PElem (0%Z: ~~ i32ₛ) PHole) (SliceLty i32t) (ConstLength 1))
    (VariableLength (of_val vi))))).

  Notation b_elem b i := (Proj 0 (Load Na1Ord fat_mty b) +ₗ i * #(syn_bsize i32ₛ))%E.

  Lemma Kbe_vexpr α (vb vi: val) : pctx_vexpr (Kbe α vi) vb = b_elem (of_val vb) (of_val vi).
  Proof. by rewrite /= eval_path_of_val. Qed.

  Definition ret_bx : predl_trans' [boxₛ (uniq_borₛ Sₛ); i32ₛ]
      (Π! [boxₛ (uniq_borₛ Sₛ); i32ₛ]) := λ post '-[b; x], post -[b; x].

  (*
  ```
  fn local_rw(mut b: Box<&mut [i32]>, i: usize, v: i32) -> (Box<&mut [i32]>, i32) {
      let x = b[i]; b[i] = v; (b, x)          // through the borrow in the box
  }
  ```
  *)
  Definition local_rw : expr := (
    (Skip;; Skip);;                                              (* **b as a place *)
    (Skip;; Skip);;                                              (* its slice place *)
    (Skip;; Skip);; (Skip;; Skip);; (Skip;; Skip);;              (* its element i *)
    let: "x" := !ᶜ{MInt i32} (b_elem "b" "i") in                 (* x = b[i], through the borrow *)
    b_elem "b" "i" <-{MInt i32} "v";;                            (* b[i] = v, through the borrow *)
    (Skip;; Skip);; (Skip;; Skip);; (Skip;; Skip);;              (* fold the slice place *)
    (Skip;; Skip);; (Skip;; Skip);;                              (* fold *b *)
    jump: "return" ["b"; "x"])%E.

  Lemma local_rw_type ϝ α (k vb vi vv: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 2, +[vhd v ◁ᵥ own_ty 16 (&uniq{α} St); vhd (vtl v) ◁ᵥ i32t] } ret_bx]
        +[vb ◁ᵥ own_ty 16 (&uniq{α} St); vi ◁ᵥ int_ty usize; vv ◁ᵥ i32t]
        (subst "return" k (subst "b" vb (subst "i" vi (subst "v" vv local_rw))))
        (λ post '-[((l, _), u); i; v], λ mask π,
          (Z.to_nat i < length (uniq_bor_current (𝔄:=Sₛ) u) ∧
          ∀ u': ~~ (uniq_borₛ Sₛ),
            uniq_bor_current u' = <[Z.to_nat i := v]> (uniq_bor_current (𝔄:=Sₛ) u) →
            uniq_bor_future u' π = uniq_bor_future (𝔄:=Sₛ) u π →
            ∀ fb, post -[((l, fb), u'); uniq_bor_current (𝔄:=Sₛ) u !!! Z.to_nat i] mask π)%type).
  Proof.
    rewrite /local_rw. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_own_to_oplace. }
      (* **b as a place: b ◁ₗown{16} UniqLty (OfTy St) α *)
      tyapply type_seq.
      { apply (type_unfold_oplace_uniq_instr _ _ _ vb 16 PHole St α). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_unfold_vplace_uniq_slice_instr _ _ _ vb (Kb α) α i32t);
          [done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_split_path_instr _ _ _ vb (Kb α) PHole i32t vi);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_split_const_instr _ _ _ vb (Kb α) (Ks1 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_subslice_to_array_instr _ _ _ vb (Kb α) (Ks2 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* x = b[i], through the borrow *)
      tyapply type_let.
      { rewrite -(Kbe_vexpr α).
        apply (type_read_place_instr _ _ _ vb (Kbe α vi) (OfTy i32t) i32t static);
          [by constructor|apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vx). simpl_subst.
      (* b[i] = v, through the borrow *)
      tyapply type_seq.
      { rewrite -(Kbe_vexpr α).
        eapply (type_write_place_instr _ _ _ vb vv (Kbe α vi) (OfTy i32t) i32t);
          [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_array_to_subslice_instr _ _ _ vb (Kb α) (Ks2 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_join_const_instr _ _ _ vb (Kb α) (Ks1 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_join_path_instr _ _ _ vb (Kb α) PHole i32t vi);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_fold_vplace_uniq_slice_instr _ _ _ vb (Kb α) α i32t); [done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_fold_oplace_uniq_instr _ _ _ vb 16 PHole St α). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_oplace_to_own. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { apply resolve_tctx_cons_just. apply resolve_tctx_nil. }
      { reflexivity. }
    }
    intros post [[[l bs] u] [i [v []]]] mask π. simpl.
    rewrite /trans_upper /trans_tail /trans_lower /ret_bx /=.
    destruct u as [[[[[l' xs] ξi] d0] g0] idx0]. simpl. intros [Hi Hspec].
    split; [lia|]. intros Hk. rewrite Hk.
    have Hlt : (Z.to_nat i < length xs)%nat by lia.
    destruct (lookup_lt_is_Some_2 xs (Z.to_nat i) Hlt) as [x Hx].
    rewrite (drop_S xs x (Z.to_nat i) Hx) /=.
    split; [lia|]. split; [done|]. intros _ fb _ d g idx.
    rewrite (_: ∀ (l: list Z), match l with [] => [] | x :: xs' => x :: xs' end = l); [|by intros []].
    rewrite !take_drop.
    rewrite (list_lookup_total_correct xs (Z.to_nat i) x Hx) in Hspec. apply Hspec.
    - simpl. rewrite drop_0 insert_take_drop //.
    - rewrite /uniq_bor_future !vπ_uniq_bor /=. apply (uniq_prvar_app_irrel (𝔄:=Sₛ)).
  Qed.
  Definition ret_b : predl_trans' [boxₛ (uniq_borₛ Sₛ)] (boxₛ (uniq_borₛ Sₛ)) :=
    λ post '-[b], post b.

  (*
  ```
  fn borrow_elem(mut b: Box<&mut [i32]>, i: usize) -> Box<&mut [i32]> {
      { let e = &mut b[i]; }   // a borrow of the element, at a local lifetime
      b
  }
  ```
  *)
  Definition borrow_elem : expr := (
    (Skip;; Skip);; (Skip;; Skip);;                              (* the slice place of *b *)
    (Skip;; Skip);; (Skip;; Skip);; (Skip;; Skip);;              (* its element i *)
    Newlft;;                                                     (* β *)
    let: "e" := &ᵘ (b_elem "b" "i") in                           (* &mut b[i], at β *)
    Skip;;                                                       (* drop e *)
    Endlft;;                                                     (* end β: unblock b[i] *)
    (Skip;; Skip);; (Skip;; Skip);; (Skip;; Skip);;              (* fold the slice place *)
    (Skip;; Skip);; (Skip;; Skip);;                              (* fold *b *)
    jump: "return" ["b"])%E.

  (** For [i < len]: some box is returned (the value of the element after the borrow is not
      tracked by this specification). *)
  Lemma borrow_elem_type ϝ α (k vb vi: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ own_ty 16 (&uniq{α} St)] } ret_b]
        +[vb ◁ᵥ own_ty 16 (&uniq{α} St); vi ◁ᵥ int_ty usize]
        (subst "return" k (subst "b" vb (subst "i" vi borrow_elem)))
        (λ post '-[(_, u); i], λ mask π,
          (Z.to_nat i < length (uniq_bor_current (𝔄:=Sₛ) u) ∧ ∀ b', post b' mask π)%type).
  Proof.
    rewrite /borrow_elem. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_own_to_oplace. }
      tyapply type_seq.
      { apply (type_unfold_oplace_uniq_instr _ _ _ vb 16 PHole St α). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_unfold_vplace_uniq_slice_instr _ _ _ vb (Kb α) α i32t);
          [done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_split_path_instr _ _ _ vb (Kb α) PHole i32t vi);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_split_const_instr _ _ _ vb (Kb α) (Ks1 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_subslice_to_array_instr _ _ _ vb (Kb α) (Ks2 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply (type_newlft [α]). iIntros (β).
      (* &mut b[i], at β *)
      tyapply type_let.
      { rewrite -(Kbe_vexpr α).
        apply (type_borrow_place_instr _ _ _ vb (Kbe α vi) β i32t);
          [done|solve_typing|simpl; solve_typing..]. }
      { solve_typing. } { reflexivity. }
      iIntros (ve). simpl_subst.
      (* drop e *)
      tyapply type_seq.
      { apply (type_resolve_val_instr ve (&uniq{β} i32t)). apply uniq_bor.uniq_resolve. solve_typing. }
      { solve_typing. } { reflexivity. }
      (* end β: unblock b[i] *)
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { simpl. eapply unblock_tctx_impl; last first.
        { apply (unblock_tctx_oplace_deep _ _ _ (PUniq α (PConcatR (SliceLty i32t)
            (PConcatL (PElem (0%Z: ~~ i32ₛ) PHole) (SliceLty i32t) (ConstLength 1))
            (VariableLength (of_val vi)))) i32t);
            [done|solve_typing|]. apply unblock_tctx_nil. }
        intros π xl xl' H. exact H. }
      tyapply type_seq.
      { apply (type_vplace_slice_array_to_subslice_instr _ _ _ vb (Kb α) (Ks2 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_join_const_instr _ _ _ vb (Kb α) (Ks1 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_join_path_instr _ _ _ vb (Kb α) PHole i32t vi);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_fold_vplace_uniq_slice_instr _ _ _ vb (Kb α) α i32t); [done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_fold_oplace_uniq_instr _ _ _ vb 16 PHole St α). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_oplace_to_own. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { apply resolve_tctx_cons_just. apply resolve_tctx_nil. }
      { reflexivity. }
    }
    intros post [[[l bs] u] [i []]] mask π. simpl.
    rewrite /trans_upper /trans_tail /trans_lower /ret_b /=.
    destruct u as [[[[[l' xs] ξi] d0] g0] idx0]. simpl. intros [Hi Hspec].
    split; [lia|]. intros Hk. rewrite Hk.
    have Hlt : (Z.to_nat i < length xs)%nat by lia.
    destruct (lookup_lt_is_Some_2 xs (Z.to_nat i) Hlt) as [x Hx].
    rewrite (drop_S xs x (Z.to_nat i) Hx) /=.
    split; [lia|]. split; [done|].
    intros m1 _ _ [x' []] _. simpl. intros. apply Hspec.
  Qed.
End slice_field.
