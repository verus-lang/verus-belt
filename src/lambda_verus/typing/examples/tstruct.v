From iris.proofmode Require Import proofmode.
From lrust.typing Require Import unsize unsize_uniq.
From lrust.typing Require Export type programs cont int unit value_ctx shr_bor slice tstruct
  vplace place_own place_pshr place_read place_write place_slice tstruct_place place_fat.
From lrust.typing Require Import tyapply.
From lrust.typing Require Import ghost uniq_util.
From lrust.lang Require Import lang notation.
From lrust.typing Require Import place_proj_cases.
Set Default Proof Using "Type".

(** * Structs whose last field is a slice, as places

[struct S { len: usize, data: [i32] }] ([S_ty]; the head is laid out by [repr(C)],
[S_head]), and its sized instance [S<[i32; 3]>] ([S3_ty]). The struct place of [S] is
[Sp = GStructLty S_head true +[OfTy usize; SliceLty i32]]: the field [len], and the slice place
of the tail [data] ([design_docs/layout-meta-and-slices.md] §13.4).
- [get_type]: a shared reference to [S<[i32; 3]>] is unsized to a shared reference to [S]
  ([type_unsize_shr_gen_instr]: the fat pointer is the pair of the address and the length of
  [data]); its referent is viewed as [Sp] ([tctx_change_vplace_shr]); [s.len] is read below the
  shared reference ([type_read_place_instr] at [KlenS]); the view of the tail is split at [1]
  and [1] ([tctx_vplace_shr_split_const]), and [s.data[1]] is read at [Kd1S].
- [bx_type]: a box of [S<[i32; 3]>] is unsized to a box of [S], which is the place
  [Sp] ([tctx_own_to_oplace_gen], [tctx_unfold_oplace_tstruct],
  [tctx_oplace_tstruct_tail_to_slice]); [s.len] is read; the slice place of the tail is split
  at the runtime index [i] and at [1] ([type_vplace_slice_split_path_instr],
  [type_vplace_slice_split_const_instr] at the hole of [Ktl]),
  and [s.data[i]] is written and read ([type_write_place_instr], [type_read_place_instr] at
  [Kel]); the place is folded back into the box ([tctx_oplace_tstruct_slice_to_tail],
  [tctx_fold_oplace_tstruct], [tctx_oplace_to_own]), which is
  returned. *)

Section tstruct_example.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Notation usizet := (int_ty usize).

  Definition S_head : struct_layout := c_hlayout [MInt usize].
  Local Definition Sₛ := tstructₛ S_head ([intₛ usize] ++ [sliceₛ (intₛ i32)]).
  Definition S_ty : type Sₛ := tstruct_ty S_head (+[usizet] h++ +[slice_ty i32t]).
  Definition S3_ty : type (tstructₛ S_head ([intₛ usize] ++ [arrayₛ 3 (intₛ i32)])) :=
    tstruct_ty S_head (+[usizet] h++ +[array_ty 3 i32t]).

  Definition S_len_off : nat := tstruct_off S_head [intₛ usize] 0.
  Definition S_data_off : nat := tstruct_toff S_head [intₛ usize] (syn_align (intₛ i32)).

  Lemma S_goffs_len : tstruct_goffs S_head [intₛ usize; sliceₛ (intₛ i32)] !! 0%nat = Some S_len_off.
  Proof.
    change [intₛ usize; sliceₛ (intₛ i32)] with ([intₛ usize] ++ [sliceₛ (intₛ i32)]).
    rewrite tstruct_goffs_snoc lookup_app_l; [|rewrite length_tstruct_offs /=; lia].
    destruct (lookup_lt_is_Some_2 (tstruct_lay S_head [intₛ usize]).(sl_offs) 0) as [o Ho];
      [rewrite length_tstruct_offs /=; lia|].
    by rewrite /S_len_off /tstruct_off Ho.
  Qed.
  Lemma S_goffs_data : tstruct_goffs S_head [intₛ usize; sliceₛ (intₛ i32)] !! 1%nat = Some S_data_off.
  Proof.
    change [intₛ usize; sliceₛ (intₛ i32)] with ([intₛ usize] ++ [sliceₛ (intₛ i32)]).
    rewrite tstruct_goffs_snoc lookup_app_r length_tstruct_offs //.
  Qed.


  (** The struct place of [S]; [Kd K]: the context [K] in the tail [data] of [S]. *)
  Notation Sp := (GStructLty S_head true +[OfTy usizet; SliceLty i32t]).
  Notation Kd K := (GPField S_head true +[OfTy usizet] K +[]).

  (** [s.len] and [s.data[1]] in the view of [s: &S]. *)
  Notation KlenS α := (PShr α (GPField S_head true +[] (PHole (𝔅:=intₛ usize)) +[SliceLty i32t])).
  Notation Kd1S α := (PShr α (Kd (PConcatR (SliceLty i32t)
    (PConcatL (PElem (𝔄:=intₛ i32) 0%Z PHole) (SliceLty i32t) (ConstLength 1)) (ConstLength 1)))).

  Lemma KlenS_vexpr α (vs: val) :
    pctx_vexpr (KlenS α) vs = BinOp OffsetOp (Proj 0 vs) (MLit (VInt (Z.of_nat S_len_off))).
  Proof. by rewrite /= S_goffs_len. Qed.
  Lemma Kd1S_vexpr α (vs: val) :
    pctx_vexpr (Kd1S α) vs = BinOp OffsetOp (BinOp OffsetOp (Proj 0 vs)
      (MLit (VInt (Z.of_nat S_data_off)))) (MLit (VInt (Z.of_nat (syn_bsize (intₛ i32))))).
  Proof. by rewrite /= S_goffs_data. Qed.

  (*
  ```
  fn get(a: &S<[i32; 3]>) -> (usize, i32) { let s: &S = a; (s.len, s.data[1]) }
  ```
  (the pair is returned as two values)
  *)
  Definition get : expr := (
    let: "s" := MkTuple ["a"; MLit (VInt 3)] in                (* a as &S *)
    let: "n" := !ᶜ{MInt usize} (tstruct_field "s" S_len_off) in  (* s.len *)
    let: "v" := !ᶜ{MInt i32}
      (tstruct_field "s" S_data_off +ₗ #(syn_bsize (intₛ i32))) in  (* s.data[1] *)
    jump: "return" ["n"; "v"])%E.

  Definition ret_nz : predl_trans' [intₛ usize; intₛ i32] (Π! [intₛ usize; intₛ i32]) :=
    λ post '-[n; z], post -[n; z].

  Lemma get_type ϝ α (k va: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 2, +[vhd v ◁ᵥ usizet; vhd (vtl v) ◁ᵥ i32t] } ret_nz]
        +[va ◁ᵥ &shr{α} S3_ty]
        (subst "return" k (subst "a" va get))
        (λ post '-[(_, xs)], λ mask π, post -[phd xs; phd (ptl (phd (ptl xs)))] mask π).
  Proof.
    rewrite /get /tstruct_field. simpl_subst.
    tyapply typed_body_impl; last first. {
      (* a as &S *)
      tyapply type_let.
      { apply (type_unsize_shr_gen_instr α S3_ty S_ty 3 tstruct_of_inst). }
      { solve_typing. } { reflexivity. }
      iIntros (vs). simpl_subst.
      (* s as the view of a struct place *)
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_trans; [apply tctx_ty_to_vplace|].
        eapply tctx_incl_trans; [apply tctx_vplace_unfold_shr|].
        apply (tctx_change_vplace_shr _ _ vs α PHole (OfTy S_ty) Sp); [done|done|by intros|solve_lty_wf_to]. }
      (* s.len *)
      tyapply type_let.
      { rewrite -(KlenS_vexpr α).
        apply (type_read_place_instr _ _ _ vs (KlenS α) (OfTy usizet) usizet static);
          [by split|apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vn). simpl_subst.
      (* s.data[1..] and s.data[1..2] *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_]).
        eapply tctx_incl_trans; [apply (tctx_vplace_shr_split_const _ _ _ _ (Kd PHole) i32t 1)|].
        eapply tctx_incl_trans;
          [apply (tctx_vplace_shr_split_const _ _ _ _ (Kd (PConcatR (SliceLty i32t) PHole (ConstLength 1))) i32t 1)|].
        apply (tctx_vplace_shr_subslice_to_array _ _ _ _
          (Kd (PConcatR (SliceLty i32t) (PConcatL PHole (SliceLty i32t) (ConstLength 1)) (ConstLength 1))) i32t 1). }
      (* s.data[1] *)
      tyapply type_let.
      { rewrite -(Kd1S_vexpr α).
        apply (type_read_place_instr _ _ _ vs (Kd1S α) (OfTy i32t) i32t static);
          [by split|apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vv). simpl_subst.
      (* drop s *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_]). eapply (tctx_incl_frame_r +[_] +[] +[_]).
        apply tctx_drop_vplace_shr. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [[l xs] []] mask π. simpl.
    rewrite /trans_upper /trans_tail /ret_nz /=. intros Hp.
    destruct xs as [n [ys []]]. destruct ys as [y0 [y1 [y2 []]]].
    rewrite /trans_lower /=. split; [lia|]. split; [lia|]. split; [done|]. exact Hp.
  Qed.

  (** The tail [s.data] ([Ktl]), its slice steps, [s.data[i]] and [s.len] in the place of
      [s: Box<S>]. *)
  Notation Ktl := (POwn 0 (Kd (PHole (𝔅:=sliceₛ (intₛ i32))))).
  Notation Ks1 vi := (PConcatR (SliceLty i32t) PHole (VariableLength (of_val vi))).
  Notation Ks2 vi := (PConcatR (SliceLty i32t)
    (PConcatL PHole (SliceLty i32t) (ConstLength 1)) (VariableLength (of_val vi))).
  Notation Kel vi := (POwn 0 (Kd (PConcatR (SliceLty i32t)
    (PConcatL (PElem (𝔄:=intₛ i32) 0%Z PHole) (SliceLty i32t) (ConstLength 1)) (VariableLength (of_val vi))))).
  Notation Klen := (POwn 0 (GPField S_head true +[] (PHole (𝔅:=intₛ usize)) +[SliceLty i32t])).

  Lemma Klen_vexpr (vs: val) : pctx_vexpr Klen vs = BinOp OffsetOp (Proj 0 vs) (MLit (VInt (Z.of_nat S_len_off))).
  Proof. by rewrite /= S_goffs_len. Qed.
  Lemma Kel_vexpr (vs vi: val) :
    pctx_vexpr (Kel vi) vs = BinOp OffsetOp (BinOp OffsetOp (Proj 0 vs) (MLit (VInt (Z.of_nat S_data_off))))
      (BinOp MultOp vi (MLit (VInt (Z.of_nat (syn_bsize (intₛ i32)))))).
  Proof. by rewrite /= S_goffs_data eval_path_of_val. Qed.


  (*
  ```
  fn bx(b: Box<S<[i32; 3]>>, i: usize) -> (Box<S>, usize, i32) {
    let s: Box<S> = b; let n = s.len; s.data[i] = 7; let v = s.data[i]; (s, n, v)
  }
  ```
  (for [i < 3]; the box is returned)
  *)
  Definition bx : expr := (
    let: "s" := MkTuple ["b"; MLit (VInt 3)] in                (* b as Box<S> *)
    let: "n" := !ᶜ{MInt usize} (tstruct_field "s" S_len_off) in   (* s.len *)
    Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;;             (* data split at i and 1 *)
    let: "seven" := MLit (VInt 7) in
    tstruct_elem "s" S_data_off "i" (syn_bsize (intₛ i32)) <-{MInt i32} "seven";;  (* s.data[i] = 7 *)
    let: "v" := !ᶜ{MInt i32} (tstruct_elem "s" S_data_off "i" (syn_bsize (intₛ i32))) in  (* s.data[i] *)
    Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;;             (* fold the slice place *)
    jump: "return" ["s"; "n"; "v"])%E.

  Definition ret_bnz : predl_trans' [boxₛ Sₛ; intₛ usize; intₛ i32]
      (Π! [boxₛ Sₛ; intₛ usize; intₛ i32]) :=
    λ post '-[s; n; z], post -[s; n; z].

  Lemma bx_type ϝ (k vb vi: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 3, +[vhd v ◁ᵥ own_ty 0 S_ty; vhd (vtl v) ◁ᵥ usizet;
            vhd (vtl (vtl v)) ◁ᵥ i32t] } ret_bnz]
        +[vi ◁ᵥ usizet; vb ◁ᵥ own_ty (ty_bsize S3_ty) S3_ty]
        (subst "return" k (subst "i" vi (subst "b" vb bx)))
        (λ post '-[i; ((l, _), xs)], λ mask π, ((Z.to_nat i < 3)%nat ∧ ∀ fb,
          post -[((l, fb), psnoc (psepl (tstruct_of_inst xs))
              (<[Z.to_nat i := 7%Z]> (plast (tstruct_of_inst xs)))); phd xs; 7%Z] mask π)%type).
  Proof.
    rewrite /bx /tstruct_field /tstruct_elem. set (n := ty_bsize S3_ty). simpl_subst. subst n.
    tyapply typed_body_impl; last first. {
      (* b as Box<S> *)
      tyapply type_let.
      { apply (type_unsize_own_gen_instr (ty_bsize S3_ty) S3_ty S_ty 3 tstruct_of_inst). done. }
      { solve_typing. } { reflexivity. }
      iIntros (vs). simpl_subst.
      (* s as a place; its element i *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]); (eapply tctx_incl_trans; [apply tctx_own_to_oplace_gen; by right|]; eapply tctx_incl_trans; [by apply (tctx_unfold_oplace_tstruct _ _ _ _ S_head PHole (+[usizet]: typel [intₛ usize]) i32t)|]; by apply (tctx_oplace_tstruct_tail_to_slice _ _ _ _ S_head PHole)). }
      (* s.len *)
      tyapply type_let.
      { rewrite -Klen_vexpr.
        apply (type_read_place_instr _ _ _ vs Klen (OfTy usizet) usizet static);
          [by constructor|apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vn). simpl_subst.
      (* the tail split at i and 1 *)
      tyapply type_seq.
      { apply (type_vplace_slice_split_path_instr _ _ _ vs Ktl PHole i32t vi);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_split_const_instr _ _ _ vs Ktl (Ks1 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_subslice_to_array_instr _ _ _ vs Ktl (Ks2 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      simpl.
      tyapply type_let.
      { apply (type_val_int_instr i32 7). apply (bool_decide_unpack _); by vm_compute. }
      { solve_typing. } { reflexivity. }
      iIntros (sv). simpl_subst.
      (* s.data[i] = 7 *)
      tyapply type_seq.
      { rewrite -Kel_vexpr.
        eapply (type_write_place_instr _ _ _ vs sv (Kel vi) (OfTy i32t) i32t);
          [by apply pctx_wty_same|apply resolve_just|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* s.data[i] *)
      tyapply type_let.
      { rewrite -Kel_vexpr.
        apply (type_read_place_instr _ _ _ vs (Kel vi) (OfTy i32t) i32t static);
          [by constructor|apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vv). simpl_subst.
      (* fold back *)
      tyapply type_seq.
      { apply (type_vplace_slice_array_to_subslice_instr _ _ _ vs Ktl (Ks2 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_join_const_instr _ _ _ vs Ktl (Ks1 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_join_path_instr _ _ _ vs Ktl PHole i32t vi);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_; _] +[_; _]). eapply (tctx_incl_frame_r +[_] +[_]);
        (eapply tctx_incl_trans; [by apply (tctx_oplace_tstruct_slice_to_tail _ _ _ _ S_head PHole)|]; eapply tctx_incl_trans; [by apply (tctx_fold_oplace_tstruct _ _ _ _ S_head PHole (+[usizet]: typel [intₛ usize]) i32t)|]; apply tctx_oplace_to_own). }
      simpl. fold S_ty.
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { apply resolve_tctx_cons_just. apply resolve_tctx_nil. }
      { reflexivity. }
    }
    intros post [i [[[l bs] xs] []]] mask π [Hi Hp].
    destruct xs as [n [ys []]]. destruct ys as [y0 [y1 [y2 []]]].
    rewrite /trans_upper /trans_tail /trans_lower /ret_bnz /=.
    split; [lia|]. intros Hk. rewrite Hk.
    destruct (Z.to_nat i) as [|[|[|?]]]; [..|lia]; simpl in *;
      (split; [lia|]); (split; [done|]); intros _ fb _; apply Hp.
  Qed.
End tstruct_example.
