From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int value_ctx own shr_bor uniq_bor slice
  place_own place_puniq place_resolve place_res_ops place_read place_write slice_own_place.
From lrust.typing Require Import uniq_util tyapply place_proj_cases place_fat.
From lrust.typing.examples Require Import tstruct.
From lrust.lang Require Import lang notation new_delete.
Set Default Proof Using "Type".

(** * Freeing nested boxes of unsized pointees ([design_docs/nested-box-slice-places.md], §4)

The pointee of an owned pointer node of a place is freed with the place
([type_drop_oplace_instr]), also when it is unsized: its block has the size of its value,
computed at runtime from the metadata of the (wide) pointer in memory ([size_expr], MiniRust's
[ComputeSize]); the slice place types and structs with an unsized tail own their memory
([lty_mfreeb]), so a box whose slice pointee has a moved-out element or is split is freed. An
owned place of an unsized type is dropped by [type_drop_oplace_fat_instr]. The places are
resolved part by part ([lty_resolve_struct], [lty_resolve_own], [lty_resolve_slice],
[lty_resolve_array], [lty_resolve_concat]).
- [drop_s2]: [s: Box<S2>], [struct S2 { a: i32, b: Box<[i32]> }], with [s.b] unfolded into a
  slice place ([drop_s2_prog]: the program, with [SizeOfOp (LSSlice 4 4)]);
- [take_elem]: [let t = s.b[i]; drop(s); t] for [s: Box<S5>],
  [struct S5 { a: i32, b: Box<[Box<i32>]> }]: the box [s.b] is freed with element [i] moved out;
- [drop_vk]: [v: Box<[Box<S>]>] (an unsized root), [struct S { len: usize, data: [i32] }], split
  at [k] and [1], with the element box [v[k]] unfolded and the tail of its pointee split at [2];
- [drop_moved_root]: [v: Box<[Box<i32>]>] (an unsized root) with element [2] moved out;
- [drop_slice_root]: [v: Box<[i32]>] as a slice place, its elements resolved. *)

Section box_free.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Notation i32ₛ := (intₛ i32).
  Notation usizet := (int_ty usize).
  Notation Sₛ := (sliceₛ i32ₛ).

  (** ** [s: Box<S2>] with [s.b] a slice place *)
  Local Definition Sl : syn_typel := [i32ₛ; boxₛ Sₛ].
  Local Definition SL := c_layout [MInt i32; ptr_mty MKLen].
  Local Definition lt_s2 nb := StructLty SL +[OfTy i32t; OwnPtrLty nb (SliceLty (OfTy i32t))].

  (** The resolution of the fields of [s]: the elements of [s.b]. *)
  Local Definition s2_rslv : plist (λ 𝔄, ~~𝔄 → proph_asn → Prop) Sl :=
    (λ _ _, True) -:: (λ (b: ~~ (boxₛ Sₛ)) _, Forall (λ _, True) b.2) -:: -[].

  (** The block of [s.b] is freed at the size computed from its length and at the alignment
      of its layout ([ComputeSize] and [ComputeAlign] of a slice of [i32]), then the block of
      [s]. *)
  Lemma drop_s2_prog nb e :
    drop_boxes (lt_s2 nb) e (#☠)%E =
      (#☠;; ((#☠;; delete [UnOp (SizeOfOp (LSSlice 4 4))
                (UnOp MetaOp (Load Na1Ord (ptr_mty MKLen) (e +ₗ #(struct_offset SL Sl 1))));
              UnOp (AlignOfOp (LSSlice 4 4)) (UnOp MetaOp (Load Na1Ord (ptr_mty MKLen) (e +ₗ #(struct_offset SL Sl 1))));
              UnOp ThinPtrOp (Load Na1Ord (ptr_mty MKLen) (e +ₗ #(struct_offset SL Sl 1)))]);; #☠))%E.
  Proof. reflexivity. Qed.

  Lemma drop_s2 E L I p nb :
    typed_instr E L I +[p ◁ₗown{syn_bsize (structₛ SL Sl)} lt_s2 nb]
      (drop_boxes (lt_s2 nb) p #☠;;
        delete [ #(Z.of_nat (syn_bsize (structₛ SL Sl))); #(Z.of_nat (syn_align (structₛ SL Sl))); p])%E
      (λ _, +[]) (λ post '-[x], λ mask π,
        fields_rslv_pred s2_rslv x.1.2 π → post -[] mask π).
  Proof.
    apply (type_drop_oplace_instr _ _ _ p _ _ (lt_s2 nb)
      (fields_rslv_pred s2_rslv)); [done..|].
    apply lty_resolve_struct.
    constructor; [|constructor; [|constructor]].
    - apply lty_resolve_ofty, resolve_just.
    - refine (lty_resolve_own _ _ _ _ (λ (ys: ~~ Sₛ) _, Forall (λ _, True) ys) _).
      apply (lty_resolve_slice _ _ i32t (const (const True))), resolve_just.
  Qed.

  (** ** [s: Box<S5>] with element [i] of [s.b] moved out *)
  Local Definition Bi (nm: nat) := own_ty nm i32t.
  Local Definition Biₛ := boxₛ i32ₛ.
  Local Definition S5ₛ := sliceₛ Biₛ.
  Local Definition Sl5 : syn_typel := [i32ₛ; boxₛ S5ₛ].
  Local Definition S5 (nb nm: nat) := struct_ty SL +[i32t; own_ty nb (slice_ty (Bi nm))].
  Notation wB := (((thin_ptr_dummy, []), 0%Z) : ~~ Biₛ).

  Notation K5 := (PField SL +[OfTy i32t] PHole +[]).
  Notation K5s n0 nb := (POwn n0 (PField SL +[OfTy i32t] (POwn nb (PHole (𝔅:=S5ₛ))) +[])).
  Notation K5s1 nm vi := (PConcatR (SliceLty (OfTy (Bi nm))) PHole (VariableLength (of_val vi))).
  Notation K5s2 nm vi := (PConcatR (SliceLty (OfTy (Bi nm)))
    (PConcatL PHole (SliceLty (OfTy (Bi nm))) (ConstLength 1)) (VariableLength (of_val vi))).
  Notation K5e n0 nb nm vi := (POwn n0 (PField SL +[OfTy i32t] (POwn nb (PConcatR (SliceLty (OfTy (Bi nm)))
    (PConcatL (PElem wB PHole) (SliceLty (OfTy (Bi nm))) (ConstLength 1))
    (VariableLength (of_val vi)))) +[])).
  (* The place of [s] after the move. *)
  Notation lt5 nb nm vi := (StructLty SL +[OfTy i32t; OwnPtrLty nb (ConcatLty (SliceLty (OfTy (Bi nm)))
    (ConcatLty (ArrayLty 1 (Moved (Bi nm))) (SliceLty (OfTy (Bi nm))) (ConstLength 1))
    (VariableLength (of_val vi)))]).

  (** The place [( *s).b[i]]: the element at the index [i] of the referent of [s.b] (the first
      element of [( *s).b[i..]]). *)
  Notation s5_elem s i := (PEElem (PESubL (ConstLength 1) (PESubR (VariableLength i)
    (syn_bsize Biₛ) ((PEVal s) .*{structₛ SL Sl5} .[struct_offset SL Sl5 1] .*{S5ₛ})))).
  Notation s5_b s := (s +ₗ #(struct_offset SL Sl5 1))%E.
  (* The program dropping [s]: the boxes of the elements other than [i] are leaked (they are
     folded leaves), the block of [s.b] is freed at the size of its value, then [s]. *)
  Notation s5_drop s i :=
    ((#☠;; (((#☠;; ((#☠;; #☠);; #☠));;
        delete [UnOp (SizeOfOp (LSSlice PTR_SIZE PTR_ALIGN)) (UnOp MetaOp (Load Na1Ord (ptr_mty MKLen) (s5_b s)));
          UnOp (AlignOfOp (LSSlice PTR_SIZE PTR_ALIGN)) (UnOp MetaOp (Load Na1Ord (ptr_mty MKLen) (s5_b s)));
          UnOp ThinPtrOp (Load Na1Ord (ptr_mty MKLen) (s5_b s))]);; #☠));;
      delete [ #(Z.of_nat (syn_bsize (structₛ SL Sl5))); #(Z.of_nat (syn_align (structₛ SL Sl5))); s])%E.

  Lemma K5e_vexpr n0 nb nm (vs vi: val) :
    pctx_vexpr (K5e n0 nb nm vi) vs = pe_addr (s5_elem vs vi).
  Proof. done. Qed.

  Lemma s5_drop_eq nb nm (vs vi: val) :
    (drop_boxes (lt5 nb nm vi) (of_val vs) #☠;;
      delete [ #(Z.of_nat (syn_bsize (structₛ SL Sl5))); #(Z.of_nat (syn_align (structₛ SL Sl5)));
        of_val vs])%E = s5_drop (of_val vs) (of_val vi).
  Proof. reflexivity. Qed.

  Definition ret_t : predl_trans' [Biₛ] Biₛ := λ post '-[t], post t.

  (*
  ```
  struct S5 { a: i32, b: Box<[Box<i32>]> }
  fn take_elem(s: Box<S5>, i: usize) -> Box<i32> { let t = s.b[i]; drop(s); t }
  ```
  *)
  Definition take_elem : expr := (
    (Skip;; Skip);; (Skip;; Skip);; (Skip;; Skip);;              (* the element i of s.b *)
    let: "t" := !ᵐ{syn_mty Biₛ} (pe_addr (s5_elem "s" "i")) in          (* move s.b[i] out *)
    s5_drop "s" "i";;                                            (* drop s *)
    jump: "return" ["t"])%E.

  Lemma take_elem_type ϝ n0 nb nm (k vs vi: val) :
    n0 = syn_bsize (structₛ SL Sl5) →
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 1, +[vhd v ◁ᵥ Bi nm] } ret_t]
        +[vs ◁ᵥ own_ty n0 (S5 nb nm); vi ◁ᵥ usizet]
        (subst "return" k (subst "s" vs (subst "i" vi take_elem)))
        (λ post '-[(_, -[a; (_, xs)]); i], λ mask π,
          (∃ y, xs !! Z.to_nat i = Some y ∧ post y mask π)%type).
  Proof.
    intros Hn0. rewrite /take_elem. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      (* s as an owned place, its fields; s.b as a fat pointer node and its slice place *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). eapply tctx_incl_trans; [apply tctx_own_to_oplace|].
        eapply tctx_incl_trans;
          [apply (tctx_unfold_oplace_struct _ _ _ _ SL PHole +[i32t; own_ty nb (slice_ty (Bi nm))])|].
        eapply tctx_incl_trans; [apply (tctx_unfold_oplace_own _ _ _ _ K5 nb (slice_ty (Bi nm)));
          [by right|done]|].
        apply (tctx_oplace_own_slice_unfold _ _ _ _ K5 nb (Bi nm)). }
      (* its element i *)
      tyseq (apply (type_vplace_slice_split_path_instr _ _ _ vs (K5s n0 nb) PHole (Bi nm) vi);
          [done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_split_const_instr _ _ _ vs (K5s n0 nb) (K5s1 nm vi) (Bi nm) 1);
          [done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_subslice_to_array_instr _ _ _ vs (K5s n0 nb) (K5s2 nm vi) (Bi nm) 1);
          [done|done|solve_typing]).
      (* move s.b[i] out *)
      tyapply type_let.
      { rewrite -(K5e_vexpr n0 nb nm).
        apply (type_move_place_instr _ _ _ vs (K5e n0 nb nm vi) (Bi nm)); solve_typing. }
      { solve_typing. } { reflexivity. }
      iIntros (vtable). pe_simpl_subst.
      (* drop s: the box s.b is freed with its moved-out element *)
      tyapply type_seq.
      { rewrite -(s5_drop_eq nb nm vs vi).
        eapply (type_drop_oplace_instr _ _ _ vs n0 _ (lt5 nb nm vi));
          [done|by rewrite Hn0|by rewrite Hn0|done|].
        eapply (lty_resolve_struct (𝔄l:=Sl5) _ _ _ _ _ (_ -:: _ -:: -[])).
        constructor; [|constructor; [|constructor]].
        - apply lty_resolve_ofty, resolve_just.
        - apply lty_resolve_own, lty_resolve_concat;
            [done|done|apply (lty_resolve_slice _ _ (Bi nm)), resolve_just|].
          apply lty_resolve_concat; [done|done| |apply (lty_resolve_slice _ _ (Bi nm)), resolve_just].
          apply lty_resolve_array, lty_resolve_just. }
      { solve_typing. } { reflexivity. }
      ty_jump_ret with ((repeat apply resolve_tctx_cons_just); apply resolve_tctx_nil).
    }
    intros post [[[l bs] [a [[[lb bsb] xs] []]]] [i []]] mask π. simpl.
    rewrite /trans_upper /trans_tail /trans_lower /ret_t /=.
    intros (y & Hy & Hpost). have Hlt := lookup_lt_Some _ _ _ Hy.
    split; [lia|]. intros Hk. rewrite Hk (drop_S xs y (Z.to_nat i) Hy) /=.
    split; [lia|]. split; [done|]. intros _. done.
  Qed.

  (** ** [v: Box<[Box<S>]>] split, with [v[k]] unfolded and the tail of its pointee split *)
  Local Definition Tₛ := tstructₛ S_head ([intₛ usize] ++ [sliceₛ i32ₛ]).
  Local Definition Bs (nb: nat) := own_ty nb S_ty.
  Local Definition lt_vk ns k := ConcatLty (SliceLty (OfTy (Bs ns)))
    (ConcatLty (ArrayLty 1 (OwnPtrLty ns (GStructLty S_head true
      +[OfTy usizet; ConcatLty (SliceLty (OfTy i32t)) (SliceLty (OfTy i32t)) (ConstLength 2)])))
      (SliceLty (OfTy (Bs ns))) (ConstLength 1)) (ConstLength k).

  (** The resolution of [v]: of the elements, and of the fields of the pointee of [v[k]]. *)
  Local Definition vk_fl : plist (λ 𝔄, ~~𝔄 → proph_asn → Prop) [intₛ usize; sliceₛ i32ₛ] :=
    (λ _ _, True) -::
    (λ (ys: list (~~ i32ₛ)) _, Forall (λ _, True) (take 2 ys) ∧ Forall (λ _, True) (drop 2 ys))
    -:: -[].
  Local Definition vk_rslv (k: nat) (xs: list (~~ (boxₛ Tₛ))) (π: proph_asn) : Prop :=
    Forall (λ _, True) (take k xs) ∧
    (Forall (λ b, fields_rslv_pred vk_fl b.2 π) (take 1 (drop k xs)) ∧
     Forall (λ _, True) (drop 1 (drop k xs))).
  Local Notation Ftrue A := (λ (ys: ~~ (sliceₛ A)) (_: proph_asn), Forall (λ _, True) ys).

  (** The element box is freed at the size of its value ([LSTail] of the head layout and the
      slice of [i32]), then the block of the slice. *)
  Lemma drop_vk E L I p n ns k :
    typed_instr E L I +[p ◁ₗown{n} lt_vk ns k]
      (drop_boxes (lt_vk ns k) (shr_root_expr (sliceₛ (boxₛ Tₛ)) p) (UnOp MetaOp p);;
        delete [root_size_expr (sliceₛ (boxₛ Tₛ)) p; root_align_expr (sliceₛ (boxₛ Tₛ)) p;
          shr_root_expr (sliceₛ (boxₛ Tₛ)) p])%E
      (λ _, +[]) (λ post '-[x], λ mask π, vk_rslv k x.1.2 π → post -[] mask π).
  Proof.
    apply (type_drop_oplace_fat_instr _ _ _ p _ (lt_vk ns k) (vk_rslv k));
      [done|reflexivity|].
    refine (lty_resolve_concat _ _ _ _ _ (Ftrue (boxₛ Tₛ))
      (λ (ys: ~~ (sliceₛ (boxₛ Tₛ))) π,
        Forall (λ b, fields_rslv_pred vk_fl b.2 π) (take 1 ys) ∧ Forall (λ _, True) (drop 1 ys))
      _ _ _ _);
      [done|done|apply (lty_resolve_slice _ _ (Bs ns) (const (const True))), resolve_just|].
    refine (lty_resolve_concat _ _ _ _ _
      (λ (ys: ~~ (sliceₛ (boxₛ Tₛ))) π, Forall (λ b, fields_rslv_pred vk_fl b.2 π) ys)
      (Ftrue (boxₛ Tₛ)) _ _ _ _);
      [done|done| |apply (lty_resolve_slice _ _ (Bs ns) (const (const True))), resolve_just].
    refine (lty_resolve_array _ _ _ _
      (λ (b: ~~ (boxₛ Tₛ)) π, fields_rslv_pred vk_fl b.2 π) _).
    refine (lty_resolve_own _ _ _ _ (λ (y: ~~ Tₛ) π, fields_rslv_pred vk_fl y π) _).
    apply lty_resolve_struct. constructor; [|constructor; [|constructor]].
    - apply lty_resolve_ofty, resolve_just.
    - refine (lty_resolve_concat _ _ _ _ _ (Ftrue i32ₛ) (Ftrue i32ₛ) _ _ _ _);
        [done|done|apply (lty_resolve_slice _ _ i32t (const (const True))), resolve_just..].
  Qed.

  (** ** [v: Box<[Box<i32>]>] with element [2] moved out *)
  Local Definition lt_mv nm := ConcatLty (SliceLty (OfTy (Bi nm)))
    (ConcatLty (ArrayLty 1 (Moved (Bi nm))) (SliceLty (OfTy (Bi nm))) (ConstLength 1)) (ConstLength 2).

  (** The program: no box to free in the slice place (the element boxes are leaked as folded
      leaves), then the block at the size of [2 + 1 + (n - 3)] pointers. *)
  Lemma drop_moved_root_prog nm (e: expr) :
    (drop_boxes (lt_mv nm) (shr_root_expr (sliceₛ Biₛ) e) (UnOp MetaOp e);;
      delete [root_size_expr (sliceₛ Biₛ) e; root_align_expr (sliceₛ Biₛ) e; shr_root_expr (sliceₛ Biₛ) e])%E =
    ((#☠;; ((#☠;; #☠);; #☠));;
      delete [UnOp (SizeOfOp (LSSlice PTR_SIZE PTR_ALIGN)) (UnOp MetaOp e);
        UnOp (AlignOfOp (LSSlice PTR_SIZE PTR_ALIGN)) (UnOp MetaOp e); UnOp ThinPtrOp e])%E.
  Proof. reflexivity. Qed.

  Lemma drop_moved_root E L I p n nm :
    typed_instr E L I +[p ◁ₗown{n} lt_mv nm]
      (drop_boxes (lt_mv nm) (shr_root_expr (sliceₛ Biₛ) p) (UnOp MetaOp p);;
        delete [root_size_expr (sliceₛ Biₛ) p; root_align_expr (sliceₛ Biₛ) p; shr_root_expr (sliceₛ Biₛ) p])%E
      (λ _, +[]) (λ post '-[x], λ mask π,
        Forall (λ _, True) (take 2 x.1.2) ∧ (Forall (λ _, True) (take 1 (drop 2 x.1.2)) ∧
          Forall (λ _, True) (drop 1 (drop 2 x.1.2))) → post -[] mask π).
  Proof.
    apply (type_drop_oplace_fat_instr _ _ _ p _ (lt_mv nm) (λ xs π,
      Forall (λ _, True) (take 2 xs) ∧ (Forall (λ _, True) (take 1 (drop 2 xs)) ∧
        Forall (λ _, True) (drop 1 (drop 2 xs))))); [done|reflexivity|].
    refine (lty_resolve_concat _ _ _ _ _ (Ftrue Biₛ) (λ (ys: ~~ (sliceₛ Biₛ)) _,
      Forall (λ _, True) (take 1 ys) ∧ Forall (λ _, True) (drop 1 ys)) _ _ _ _);
      [done|done|apply (lty_resolve_slice _ _ (Bi nm) (const (const True))), resolve_just|].
    refine (lty_resolve_concat _ _ _ _ _ (Ftrue Biₛ) (Ftrue Biₛ) _ _ _ _);
      [done|done|refine (lty_resolve_array _ _ _ _ (λ _ _, True) (lty_resolve_just _ _ _))|].
    apply (lty_resolve_slice _ _ (Bi nm) (const (const True))), resolve_just.
  Qed.
  (** ** [v: Box<[i32]>] as a slice place (an unsized root), its elements resolved *)
  Lemma drop_slice_root E L I p n :
    typed_instr E L I +[p ◁ₗown{n} SliceLty (OfTy i32t)]
      (drop_boxes (SliceLty (OfTy i32t)) (shr_root_expr Sₛ p) (UnOp MetaOp p);;
        delete [root_size_expr Sₛ p; root_align_expr Sₛ p; shr_root_expr Sₛ p])%E
      (λ _, +[]) (λ post '-[x], λ mask π, Forall (λ _, True) x.1.2 → post -[] mask π).
  Proof.
    apply (type_drop_oplace_fat_instr _ _ _ p _ (SliceLty (OfTy i32t))
      (λ xs π, Forall (λ y, const (const True) y π) xs)); [done|reflexivity|].
    apply (lty_resolve_slice _ _ i32t (const (const True))), resolve_just.
  Qed.
End box_free.
