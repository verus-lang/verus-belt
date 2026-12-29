From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int value_ctx own shr_bor uniq_bor slice
  place_own place_puniq place_resolve place_read place_write slice_own_place.
From lrust.typing Require Import uniq_util tyapply place_proj_cases place_fat.
From lrust.typing.examples Require Import tstruct.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * Conversions at the tail of the pointee of a nested box

A hole on a tail path of the pointee of a box that is not the root of the place
([pctx_nbfat false]) is a whole unsized hole ([pctx_fhole]): the struct, tail and slice
conversions hold there, below unique borrows (the box converted at its node, in [Owned] mode)
and in owned places; below a shared reference they are changes of the view. The fold of a slice
place into a leaf ([type_vplace_slice_to_ofty_instr]) needs the alignment of the slice: below no
shared reference only at the whole pointee of a box ([pctx_fwhole]); at a tail the slice place is
folded at the node of the struct ([type_tstruct_slice_to_tail_instr]).
- [get_data]: [( **x).data[i]] for [x: &mut Box<S>] ([S] of [examples/tstruct.v]): the struct
  unfolded at the whole pointee, its tail leaf as a slice place at the tail
  ([type_vplace_ofty_to_slice_instr] at the tail of the pointee), split at [i] and [1], read;
  folded back at the node of the struct;
- [get_data_shr]: the same for [x: &Box<S>], below a shared reference (the view changed at the
  tail, folded back with [type_vplace_slice_to_ofty_instr] at the tail);
- [get_sdata]: [b.s.data[i]] for [b: Box<Box<T>>], [struct T { a: i32, s: S }] (an owned
  place): the struct [S] at the tail of the pointee of the inner box unfolded and folded
  ([type_unfold_vplace_tstruct_instr], [type_fold_vplace_tstruct_instr] at a tail), its tail as
  a slice place ([type_tstruct_tail_to_slice_instr], [type_tstruct_slice_to_tail_instr] at a
  tail), split and read at the tail of the tail. *)

Section box_conv_tail.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Notation i32ₛ := (intₛ i32).
  Notation usizet := (int_ty usize).
  Local Definition SSₛ := tstructₛ S_head ([intₛ usize] ++ [sliceₛ i32ₛ]).
  (** [Kd K]: the context [K] in the tail [data] of [S]. *)
  Notation Kd K := (GPField S_head true +[OfTy usizet] K +[]).

  Notation Ks1 vi := (PConcatR (SliceLty (OfTy i32t)) PHole (VariableLength (of_val vi))).
  Notation Ks2 vi := (PConcatR (SliceLty (OfTy i32t))
    (PConcatL PHole (SliceLty (OfTy i32t)) (ConstLength 1)) (VariableLength (of_val vi))).
  (** The element at [vi] of the slice place at the hole. *)
  Notation Kel vi := (PConcatR (SliceLty (OfTy i32t))
    (PConcatL (PElem (0%Z: ~~ i32ₛ) PHole) (SliceLty (OfTy i32t)) (ConstLength 1))
    (VariableLength (of_val vi))).

  (** The element at the index [px] of a slice place [r] of elements of size [w] (the first
      element of [r[px..]]). *)
  Notation elem_at r px w := (PEElem (PESubL (ConstLength 1) (PESubR px w r))).

  (** ** [( **x).data[i]] for [x: &mut Box<S>] *)
  Notation Kx κ nb := (PUniq κ (POwn nb (PHole (𝔅:=SSₛ)))).
  Notation Kxd κ nb := (PUniq κ (POwn nb (Kd (PHole (𝔅:=sliceₛ i32ₛ))))).
  Notation Kxe κ nb vi := (PUniq κ (POwn nb (Kd (Kel vi)))).

  (** The place [( **x).data[i]]. *)
  Notation xdata_elem x i :=
    (elem_at ((PEVal x) .*{boxₛ SSₛ} .*{SSₛ} .[S_data_offset; MKLen]) (VariableLength i)
      (syn_bsize i32ₛ)).

  Lemma Kxe_vexpr κ nb (vx vi: val) : pctx_vexpr (Kxe κ nb vi) vx = pe_addr (xdata_elem vx vi).
  Proof. by rewrite /pctx_vexpr /= S_goffsets_data. Qed.

  Definition ret_xr : predl_trans' [uniq_borₛ (boxₛ SSₛ); i32ₛ] (Π! [uniq_borₛ (boxₛ SSₛ); i32ₛ]) :=
    λ post '-[x; r], post -[x; r].

  (*
  ```
  fn get_data(x: &mut Box<S>, i: usize) -> (&mut Box<S>, i32) { let r = ( **x).data[i]; (x, r) }
  ```
  *)
  Definition get_data : expr := (
    Skip;;                                                       (* x as a place *)
    (Skip;; Skip);; (Skip;; Skip);;                              (* unfold the box *x, its pointee *)
    (Skip;; Skip);;                                              (* the tail as a slice place *)
    (Skip;; Skip);; (Skip;; Skip);; (Skip;; Skip);;              (* the element i *)
    let: "r" := !ᶜ{MInt i32} (pe_addr (xdata_elem "x" "i")) in             (* ( **x).data[i] *)
    (Skip;; Skip);; (Skip;; Skip);; (Skip;; Skip);;              (* fold the slice place *)
    (Skip;; Skip);;                                              (* the tail as a leaf *)
    (Skip;; Skip);; (Skip;; Skip);;                              (* fold the pointee, the box *)
    jump: "return" ["x"; "r"])%E.

  Lemma get_data_type ϝ κ nb (k vx vi: val) :
    ⊢ typed_body [ϝ ⊑ₑ κ] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 2, +[vhd v ◁ᵥ &uniq{κ} (own_ty nb S_ty); vhd (vtl v) ◁ᵥ i32t] } ret_xr]
        +[vx ◁ᵥ &uniq{κ} (own_ty nb S_ty); vi ◁ᵥ usizet]
        (subst "return" k (subst "x" vx (subst "i" vi get_data)))
        (λ post '-[x; i], λ mask π,
          let s := (uniq_bor_current x).2 in
          ((Z.to_nat i < length (phd (ptl s)))%nat ∧ ∀ d g idx,
            post -[uniq_bor_set_meta x d g idx; phd (ptl s) !!! Z.to_nat i] mask π)%type).
  Proof.
    rewrite /get_data. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vx κ (own_ty nb S_ty)). }
      { solve_typing. } { reflexivity. }
      (* unfold the box *x, its pointee into the place of the fields of S (the whole pointee) *)
      tyseq (apply (type_unfold_vplace_own_any_instr _ _ _ vx (PUniq κ PHole) nb S_ty);
          [by right|solve_typing]).
      tyseq (apply (type_unfold_vplace_tstruct_instr _ _ _ vx S_head (Kx κ nb) +[usizet] i32t);
          [done|solve_typing]).
      (* the tail leaf as the slice place of its elements, at the tail of the pointee *)
      tyseq (apply (type_vplace_ofty_to_slice_instr _ _ _ vx (Kxd κ nb) i32t); [done|solve_typing]).
      (* the element i *)
      tyseq (apply (type_vplace_slice_split_path_instr _ _ _ vx (Kxd κ nb) PHole i32t vi);
          [done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_split_const_instr _ _ _ vx (Kxd κ nb) (Ks1 vi) i32t 1);
          [done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_subslice_to_array_instr _ _ _ vx (Kxd κ nb) (Ks2 vi) i32t 1);
          [done|done|solve_typing]).
      tyapply type_let.
      { rewrite -(Kxe_vexpr κ nb).
        apply (type_read_place_instr _ _ _ vx (Kxe κ nb vi) (OfTy i32t) i32t static);
          [by constructor|apply _|solve_typing|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vr). pe_simpl_subst.
      (* fold the slice place; the tail as a leaf at the node of the struct; fold the pointee and
         the box *)
      tyseq (apply (type_vplace_slice_array_to_subslice_instr _ _ _ vx (Kxd κ nb) (Ks2 vi) i32t 1);
          [done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_join_const_instr _ _ _ vx (Kxd κ nb) (Ks1 vi) i32t 1);
          [done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_join_path_instr _ _ _ vx (Kxd κ nb) PHole i32t vi);
          [done|done|solve_typing]).
      tyseq (apply (type_tstruct_slice_to_tail_instr _ _ _ vx S_head (Kx κ nb) +[OfTy usizet] i32t);
          [done|done|solve_typing]).
      tyseq (apply (type_fold_vplace_tstruct_instr _ _ _ vx S_head (Kx κ nb) +[usizet] i32t);
          [done|solve_typing]).
      tyseq (apply (type_fold_vplace_own_any_instr _ _ _ vx (PUniq κ PHole) nb S_ty); solve_typing).
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_vplace_to_uniq. }
      ty_jump_ret with ((repeat apply resolve_tctx_cons_just); apply resolve_tctx_nil).
    }
    intros post [x [i []]] mask π. simpl.
    rewrite /trans_upper /trans_tail /trans_lower /ret_xr /=.
    intros [Hi Hpost].
    change (match (uniq_bor_current x).2 with _ -:: xl' => xl' end) with (ptl (uniq_bor_current x).2).
    have Hlt := Hi.
    destruct (lookup_lt_is_Some_2 _ _ Hlt) as [y Hy].
    rewrite (list_lookup_total_correct _ _ _ Hy) in Hpost.
    split; [apply Nat.lt_le_incl; exact Hi|]. intros Hk. rewrite Hk (drop_S _ y _ Hy) /=.
    split; [lia|]. by split.
  Qed.
  (** ** [( **x).data[i]] for [x: &Box<S>]: the same steps in the view of the referent *)
  Notation Ksx α nb := (PShr α (POwn nb (PHole (𝔅:=SSₛ)))).
  Notation Ksxd α nb := (PShr α (POwn nb (Kd (PHole (𝔅:=sliceₛ i32ₛ))))).
  Notation Ksxe α nb vi := (PShr α (POwn nb (Kd (Kel vi)))).

  Lemma Ksxe_vexpr α nb (vx vi: val) : pctx_vexpr (Ksxe α nb vi) vx = pe_addr (xdata_elem vx vi).
  Proof. by rewrite /pctx_vexpr /= S_goffsets_data. Qed.

  Definition ret_z : predl_trans' [i32ₛ] i32ₛ := λ post '-[z], post z.

  (*
  ```
  fn get_data_shr(x: &Box<S>, i: usize) -> i32 { ( **x).data[i] }
  ```
  *)
  Definition get_data_shr : expr := (
    (Skip;; Skip);; (Skip;; Skip);;                              (* unfold the box *x, its pointee *)
    (Skip;; Skip);;                                              (* the tail as a slice place *)
    (Skip;; Skip);; (Skip;; Skip);; (Skip;; Skip);;              (* the element i *)
    let: "r" := !ᶜ{MInt i32} (pe_addr (xdata_elem "x" "i")) in             (* ( **x).data[i] *)
    (Skip;; Skip);; (Skip;; Skip);; (Skip;; Skip);;              (* fold the slice place *)
    (Skip;; Skip);;                                              (* the tail as a leaf *)
    (Skip;; Skip);; (Skip;; Skip);;                              (* fold the pointee, the box *)
    jump: "return" ["r"])%E.

  Lemma get_data_shr_type ϝ α nb (k vx vi: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 1, +[vhd v ◁ᵥ i32t] } ret_z]
        +[vx ◁ᵥ &shr{α} (own_ty nb S_ty); vi ◁ᵥ usizet]
        (subst "return" k (subst "x" vx (subst "i" vi get_data_shr)))
        (λ post '-[(_, (_, s)); i], λ mask π,
          ((Z.to_nat i < length (phd (ptl s)))%nat ∧ post (phd (ptl s) !!! Z.to_nat i) mask π : Prop)).
  Proof.
    rewrite /get_data_shr. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      (* x as the view of its referent *)
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_trans; [eapply (tctx_incl_frame_r +[_] +[_]); apply tctx_ty_to_vplace|].
        eapply (tctx_incl_frame_r +[_] +[_]); apply tctx_vplace_unfold_shr. }
      (* unfold the box *x, its pointee into the place of the fields of S *)
      tyseq (apply (type_unfold_vplace_own_any_instr _ _ _ vx (PShr α PHole) nb S_ty);
          [by right|solve_typing]).
      tyseq (apply (type_unfold_vplace_tstruct_instr _ _ _ vx S_head (Ksx α nb) +[usizet] i32t);
          [done|solve_typing]).
      (* the tail leaf as the slice place of its elements, at the tail of the pointee *)
      tyseq (apply (type_vplace_ofty_to_slice_instr _ _ _ vx (Ksxd α nb) i32t); [done|solve_typing]).
      (* the element i *)
      tyseq (apply (type_vplace_slice_split_path_instr _ _ _ vx (Ksxd α nb) PHole i32t vi);
          [done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_split_const_instr _ _ _ vx (Ksxd α nb) (Ks1 vi) i32t 1);
          [done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_subslice_to_array_instr _ _ _ vx (Ksxd α nb) (Ks2 vi) i32t 1);
          [done|done|solve_typing]).
      tyapply type_let.
      { rewrite -(Ksxe_vexpr α nb).
        apply (type_read_place_instr _ _ _ vx (Ksxe α nb vi) (OfTy i32t) i32t static);
          [first [done|by split|by constructor]|apply _|solve_typing|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vr). pe_simpl_subst.
      (* fold the slice place, the tail back into a leaf at the tail, fold the pointee and the
         box *)
      tyseq (apply (type_vplace_slice_array_to_subslice_instr _ _ _ vx (Ksxd α nb) (Ks2 vi) i32t 1);
          [done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_join_const_instr _ _ _ vx (Ksxd α nb) (Ks1 vi) i32t 1);
          [done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_join_path_instr _ _ _ vx (Ksxd α nb) PHole i32t vi);
          [done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_to_ofty_instr _ _ _ vx (Ksxd α nb) i32t); [done|solve_typing]).
      tyseq (apply (type_fold_vplace_tstruct_instr _ _ _ vx S_head (Ksx α nb) +[usizet] i32t);
          [done|solve_typing]).
      tyseq (apply (type_fold_vplace_own_any_instr _ _ _ vx (PShr α PHole) nb S_ty); solve_typing).
      ty_jump_ret with ((repeat apply resolve_tctx_cons_just); apply resolve_tctx_nil).
    }
    intros post [[l [l' s]] [i []]] mask π. simpl.
    rewrite /trans_upper /trans_tail /trans_lower /ret_z /=.
    intros [Hi Hpost].
    change (match s with _ -:: xl' => xl' end) with (ptl s).
    destruct (lookup_lt_is_Some_2 _ _ Hi) as [y Hy].
    rewrite (list_lookup_total_correct _ _ _ Hy) in Hpost.
    split; [apply Nat.lt_le_incl; exact Hi|]. intros Hk. rewrite Hk (drop_S _ y _ Hy) /=.
    split; [lia|]. by split.
  Qed.

  (** ** [b.s.data[i]] for [b: Box<Box<T>>], [struct T { a: i32, s: S }]

      An owned place: the root box and the inner box unfolded, [T] into its fields as leaves
      ([tctx_unfold_oplace_tstruct_vtable]); the struct [S] at the tail of the pointee of the
      inner box and its tail converted with the rules at a whole unsized hole. *)
  Local Definition T_head : struct_layout := c_hlayout [MInt i32].
  Local Definition TTₛ := tstructₛ T_head ([i32ₛ] ++ [SSₛ]).
  Local Definition T_ty : type TTₛ := tstruct_ty T_head (+[i32t] h++ +[S_ty]).
  Local Definition T_s_offset : nat := tstruct_toffset T_head [i32ₛ] (syn_align SSₛ).

  (** [Ks K]: the context [K] in the tail [s] of [T]. *)
  Notation Ks K := (GPField T_head true +[OfTy i32t] K +[]).
  Notation Kt n0 nb := (POwn n0 (POwn nb (Ks (PHole (𝔅:=SSₛ))))).
  Notation Ktd n0 nb := (POwn n0 (POwn nb (Ks (Kd (PHole (𝔅:=sliceₛ i32ₛ)))))).
  Notation Kte n0 nb vi := (POwn n0 (POwn nb (Ks (Kd (Kel vi))))).

  (** The place [b.s.data[i]]. *)
  Notation bsdata_elem b i :=
    (elem_at ((PEVal b) .*{boxₛ TTₛ} .*{TTₛ} .[T_s_offset; MKLen] .[S_data_offset; MKLen])
      (VariableLength i) (syn_bsize i32ₛ)).

  Lemma Kte_vexpr n0 nb (vb vi: val) : pctx_vexpr (Kte n0 nb vi) vb = pe_addr (bsdata_elem vb vi).
  Proof. by rewrite /pctx_vexpr /= S_goffsets_data. Qed.

  (*
  ```
  struct T { a: i32, s: S }
  fn get_sdata(b: Box<Box<T>>, i: usize) -> i32 { b.s.data[i] }   // b leaked, not dropped
  ```
  *)
  Definition get_sdata : expr := (
    (Skip;; Skip);; (Skip;; Skip);;                              (* unfold b.s, its tail *)
    (Skip;; Skip);; (Skip;; Skip);; (Skip;; Skip);;              (* the element i *)
    let: "r" := !ᶜ{MInt i32} (pe_addr (bsdata_elem "b" "i")) in            (* b.s.data[i] *)
    (Skip;; Skip);; (Skip;; Skip);; (Skip;; Skip);;              (* fold the slice place *)
    (Skip;; Skip);; (Skip;; Skip);;                              (* fold the tail, b.s *)
    jump: "return" ["r"])%E.

  Lemma get_sdata_type ϝ n0 nb (k vb vi: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 1, +[vhd v ◁ᵥ i32t] } ret_z]
        +[vb ◁ᵥ own_ty n0 (own_ty nb T_ty); vi ◁ᵥ usizet]
        (subst "return" k (subst "b" vb (subst "i" vi get_sdata)))
        (λ post '-[b; i], λ mask π,
          let ys := phd (ptl (phd (ptl b.2.2))) in
          ((Z.to_nat i < length ys)%nat ∧ post (ys !!! Z.to_nat i) mask π : Prop)).
  Proof.
    rewrite /get_sdata. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      (* b as an owned place; the inner box unfolded, T into its fields as leaves *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). eapply tctx_incl_trans; [apply tctx_own_to_oplace|].
        eapply tctx_incl_trans; [apply (tctx_unfold_oplace_own _ _ _ _ PHole nb T_ty); [by right|done]|].
        by apply (tctx_unfold_oplace_tstruct_vtable _ _ _ _ T_head (POwn nb PHole) +[i32t] S_ty). }
      (* b.s (at the tail of the pointee of the inner box) into its fields, its tail as a slice
         place *)
      tyseq (apply (type_unfold_vplace_tstruct_instr _ _ _ vb S_head (Kt n0 nb) +[usizet] i32t);
          [done|solve_typing]).
      tyseq (apply (type_tstruct_tail_to_slice_instr _ _ _ vb S_head (Kt n0 nb) +[OfTy usizet] i32t);
          [done|done|solve_typing]).
      (* the element i *)
      tyseq (apply (type_vplace_slice_split_path_instr _ _ _ vb (Ktd n0 nb) PHole i32t vi);
          [done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_split_const_instr _ _ _ vb (Ktd n0 nb) (Ks1 vi) i32t 1);
          [done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_subslice_to_array_instr _ _ _ vb (Ktd n0 nb) (Ks2 vi) i32t 1);
          [done|done|solve_typing]).
      tyapply type_let.
      { rewrite -(Kte_vexpr n0 nb).
        apply (type_read_place_instr _ _ _ vb (Kte n0 nb vi) (OfTy i32t) i32t static);
          [first [done|by split|by constructor]|apply _|solve_typing|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vr). pe_simpl_subst.
      (* fold the slice place, the tail of b.s, b.s *)
      tyseq (apply (type_vplace_slice_array_to_subslice_instr _ _ _ vb (Ktd n0 nb) (Ks2 vi) i32t 1);
          [done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_join_const_instr _ _ _ vb (Ktd n0 nb) (Ks1 vi) i32t 1);
          [done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_join_path_instr _ _ _ vb (Ktd n0 nb) PHole i32t vi);
          [done|done|solve_typing]).
      tyseq (apply (type_tstruct_slice_to_tail_instr _ _ _ vb S_head (Kt n0 nb) +[OfTy usizet] i32t);
          [done|done|solve_typing]).
      tyseq (apply (type_fold_vplace_tstruct_instr _ _ _ vb S_head (Kt n0 nb) +[usizet] i32t);
          [done|solve_typing]).
      ty_jump_ret with ((repeat apply resolve_tctx_cons_just); apply resolve_tctx_nil).
    }
    intros post [b [i []]] mask π. simpl.
    rewrite /trans_upper /trans_tail /trans_lower /ret_z /=.
    intros [Hi Hpost].
    change (match b.2.2 with _ -:: xl' => xl' end) with (ptl b.2.2).
    change (match phd (ptl b.2.2) with _ -:: xl' => xl' end) with (ptl (phd (ptl b.2.2))).
    destruct (lookup_lt_is_Some_2 _ _ Hi) as [y Hy].
    rewrite (list_lookup_total_correct _ _ _ Hy) in Hpost.
    split; [apply Nat.lt_le_incl; exact Hi|]. intros Hk. rewrite Hk (drop_S _ y _ Hy) /=.
    split; [lia|]. by split.
  Qed.
End box_conv_tail.
