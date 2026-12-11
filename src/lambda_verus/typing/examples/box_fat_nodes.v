From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int value_ctx own shr_bor uniq_bor slice
  place_own place_puniq place_resolve place_read place_write slice_own_place.
From lrust.typing Require Import uniq_util tyapply place_proj_cases place_fat.
From lrust.typing.examples Require Import tstruct.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * Boxes of slices as fat pointer nodes inside places
    ([design_docs/rule-simplification.md])

A box stored in a place (a field, an element) is a fat pointer node ([own_node]): a
[Box<[i32]>] field is unfolded into the node [OwnPtrLty nb (OfTy (slice_ty i32t))]
([tctx_unfold_oplace_own], for a pointee with a length) and its pointee into the slice place of
its elements ([tctx_oplace_own_slice_unfold]); the elements are reached by the generic split
rules and accesses, at the address [Proj 0 (!{fat} (s +ₗ o)) +ₗ i * 4] (the load of the fat
pointer, [ptr_load_expr]).
- [set_b]: [s.b[i] = v] for [s: Box<S2>], [struct S2 { a: i32, b: Box<[i32]> }];
- [get_ij]: [x[i][j]] for [x: Box<[Box<[i32]>]>]: the element [i] of the outer slice place is a
  box, unfolded into a fat pointer node and the slice place of its elements, split at [j];
- [get_kdata]: [( *v)[k].data[i]] for [v: Box<[Box<S>]>], [struct S { len: usize, data: [i32] }]
  ([examples/tstruct.v]): the element [k] is a box of a struct with a slice tail, unfolded into
  the place of its fields ([tctx_unfold_oplace_tstruct], at the fat position of the pointee of
  a box, [pctx_hfat]) and its tail into the slice place of its elements
  ([tctx_oplace_tstruct_tail_to_slice]). *)

Section box_fat_nodes.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Notation i32ₛ := (intₛ i32).
  Notation usizet := (int_ty usize).
  Local Definition Sₛ := sliceₛ i32ₛ.
  Local Definition Sl : syn_typel := [i32ₛ; boxₛ Sₛ].
  Local Definition SL := c_layout [MInt i32; fat_mty].
  Local Definition S2 (nb: nat) := struct_ty SL +[i32t; own_ty nb (slice_ty i32t)].

  Notation Kb := (PField SL +[OfTy i32t] PHole +[]).
  Notation Kbs n0 nb := (POwn n0 (PField SL +[OfTy i32t] (POwn nb PHole) +[])).
  Notation Ks1 vi := (PConcatR (SliceLty i32t) PHole (VariableLength (of_val vi))).
  Notation Ks2 vi := (PConcatR (SliceLty i32t)
    (PConcatL PHole (SliceLty i32t) (ConstLength 1)) (VariableLength (of_val vi))).
  Notation Kel n0 nb vi := (POwn n0 (PField SL +[OfTy i32t] (POwn nb (PConcatR (SliceLty i32t)
    (PConcatL (PElem (0%Z: ~~ i32ₛ) PHole) (SliceLty i32t) (ConstLength 1))
    (VariableLength (of_val vi)))) +[])).

  Notation b_elem s i :=
    (Proj 0 (Load Na1Ord fat_mty (s +ₗ #(struct_off SL Sl 1))) +ₗ i * #(syn_bsize i32ₛ))%E.

  Lemma Kel_vexpr n0 nb (vs vi: val) : pctx_vexpr (Kel n0 nb vi) vs = b_elem (of_val vs) (of_val vi).
  Proof. by rewrite /= eval_path_of_val. Qed.

  Definition ret_s : predl_trans' [boxₛ (structₛ SL Sl)] (boxₛ (structₛ SL Sl)) :=
    λ post '-[s], post s.

  (*
  ```
  struct S2 { a: i32, b: Box<[i32]> }
  fn set_b(mut s: Box<S2>, i: usize, v: i32) -> Box<S2> { s.b[i] = v; s }
  ```
  *)
  Definition set_b : expr := (
    (Skip;; Skip);; (Skip;; Skip);; (Skip;; Skip);;              (* the element i of s.b *)
    b_elem "s" "i" <-{MInt i32} "v";;                            (* s.b[i] = v *)
    (Skip;; Skip);; (Skip;; Skip);; (Skip;; Skip);;              (* fold the slice place *)
    jump: "return" ["s"])%E.

  Lemma set_b_type ϝ n0 nb (k vs vi vv: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ own_ty n0 (S2 nb)] } ret_s]
        +[vs ◁ᵥ own_ty n0 (S2 nb); vi ◁ᵥ int_ty usize; vv ◁ᵥ i32t]
        (subst "return" k (subst "s" vs (subst "i" vi (subst "v" vv set_b))))
        (λ post '-[((l, _), -[a; ((lb, _), xs)]); i; v], λ mask π,
          (Z.to_nat i < length xs ∧ ∀ fbb fb,
          post ((l, fb), -[a; ((lb, fbb), <[Z.to_nat i := v]> xs)]) mask π)%type).
  Proof.
    rewrite /set_b. simpl_subst.
    tyapply typed_body_impl; last first. {
      (* s as an owned place, its fields; s.b as a fat pointer node and its slice place *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). eapply tctx_incl_trans; [apply tctx_own_to_oplace|].
        eapply tctx_incl_trans;
          [apply (tctx_unfold_oplace_struct _ _ _ _ SL PHole +[i32t; own_ty nb (slice_ty i32t)])|].
        eapply tctx_incl_trans; [apply (tctx_unfold_oplace_own _ _ _ _ Kb nb (slice_ty i32t));
          [by right|done]|].
        apply (tctx_oplace_own_slice_unfold _ _ _ _ Kb nb i32t). }
      (* its element i *)
      tyapply type_seq.
      { apply (type_vplace_slice_split_path_instr _ _ _ vs (Kbs n0 nb) PHole i32t vi);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_split_const_instr _ _ _ vs (Kbs n0 nb) (Ks1 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_subslice_to_array_instr _ _ _ vs (Kbs n0 nb) (Ks2 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* s.b[i] = v *)
      tyapply type_seq.
      { rewrite -(Kel_vexpr n0 nb).
        eapply (type_write_place_instr _ _ _ vs vv (Kel n0 nb vi) (OfTy i32t) i32t);
          [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      (* fold the slice place *)
      tyapply type_seq.
      { apply (type_vplace_slice_array_to_subslice_instr _ _ _ vs (Kbs n0 nb) (Ks2 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_join_const_instr _ _ _ vs (Kbs n0 nb) (Ks1 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_join_path_instr _ _ _ vs (Kbs n0 nb) PHole i32t vi);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]).
        eapply tctx_incl_trans; [apply (tctx_oplace_own_slice_fold _ _ _ _ Kb nb i32t)|].
        eapply tctx_incl_trans; [apply (tctx_fold_oplace_own _ _ _ _ Kb nb (slice_ty i32t))|].
        eapply tctx_incl_trans;
          [apply (tctx_fold_oplace_struct _ _ _ _ SL PHole +[i32t; own_ty nb (slice_ty i32t)])|].
        apply tctx_oplace_to_own. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { apply resolve_tctx_cons_just. apply resolve_tctx_nil. }
      { reflexivity. }
    }
    intros post [[[l bs] [a [[[lb bsb] xs] []]]] [i [v []]]] mask π. simpl.
    rewrite /trans_upper /trans_tail /trans_lower /ret_s /=. intros [Hi Hpost].
    split; [lia|]. intros Hk. rewrite Hk.
    have Hlt : (Z.to_nat i < length xs)%nat by lia.
    destruct (lookup_lt_is_Some_2 xs (Z.to_nat i) Hlt) as [x Hx].
    rewrite (drop_S xs x (Z.to_nat i) Hx) /=.
    split; [lia|]. simpl. split; [done|]. intros _ fb _.
    rewrite (_: ∀ M: list Z, match M with [] => [] | y::ys => y::ys end = M); [|by intros []].
    rewrite !take_drop drop_0 -insert_take_drop //.
  Qed.

  (** [x: Box<[Box<[i32]>]>]. *)
  Local Definition Bt (nb: nat) := own_ty nb (slice_ty i32t).
  Local Definition Bₛ := boxₛ Sₛ.
  Notation wB := (((loc_dummy, []), []) : ~~ Bₛ).
  Notation Ko1 nb vi := (PConcatR (SliceLty (Bt nb)) PHole (VariableLength (of_val vi))).
  Notation Ko2 nb vi := (PConcatR (SliceLty (Bt nb))
    (PConcatL PHole (SliceLty (Bt nb)) (ConstLength 1)) (VariableLength (of_val vi))).
  Notation Ke nb vi := (PConcatR (SliceLty (Bt nb)) (PConcatL (PElem wB PHole)
    (SliceLty (Bt nb)) (ConstLength 1)) (VariableLength (of_val vi))).
  Notation Kei n0 nb vi := (POwn n0 (PConcatR (SliceLty (Bt nb)) (PConcatL (PElem wB (POwn nb PHole))
    (SliceLty (Bt nb)) (ConstLength 1)) (VariableLength (of_val vi)))).
  Notation Kel2 n0 nb vi vj := (POwn n0 (PConcatR (SliceLty (Bt nb)) (PConcatL (PElem wB
    (POwn nb (PConcatR (SliceLty i32t) (PConcatL (PElem (0%Z: ~~ i32ₛ) PHole) (SliceLty i32t)
      (ConstLength 1)) (VariableLength (of_val vj)))))
    (SliceLty (Bt nb)) (ConstLength 1)) (VariableLength (of_val vi)))).

  Notation elem2 x i j :=
    (Proj 0 (Load Na1Ord fat_mty (Proj 0 x +ₗ i * #(syn_bsize Bₛ))) +ₗ j * #(syn_bsize i32ₛ))%E.

  Lemma Kel2_vexpr n0 nb (vx vi vj: val) :
    pctx_vexpr (Kel2 n0 nb vi vj) vx = elem2 (of_val vx) (of_val vi) (of_val vj).
  Proof. by rewrite /= !eval_path_of_val. Qed.

  Definition ret_xr : predl_trans' [boxₛ (sliceₛ Bₛ); i32ₛ] (Π! [boxₛ (sliceₛ Bₛ); i32ₛ]) :=
    λ post '-[x; r], post -[x; r].

  (*
  ```
  fn get_ij(x: Box<[Box<[i32]>]>, i: usize, j: usize) -> (Box<[Box<[i32]>]>, i32) {
    let r = x[i][j]; (x, r) }
  ```
  *)
  Definition get_ij : expr := (
    (Skip;; Skip);; (Skip;; Skip);; (Skip;; Skip);;              (* x[i] *)
    (Skip;; Skip);; (Skip;; Skip);; (Skip;; Skip);;              (* x[i][j] *)
    let: "r" := !ᶜ{MInt i32} (elem2 "x" "i" "j") in              (* x[i][j] *)
    (Skip;; Skip);; (Skip;; Skip);; (Skip;; Skip);;              (* fold x[i] *)
    (Skip;; Skip);; (Skip;; Skip);; (Skip;; Skip);;              (* fold x *)
    jump: "return" ["x"; "r"])%E.

  Lemma get_ij_type ϝ n0 nb (k vx vi vj: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 2, +[vhd v ◁ᵥ own_ty n0 (slice_ty (Bt nb)); vhd (vtl v) ◁ᵥ i32t] } ret_xr]
        +[vx ◁ᵥ own_ty n0 (slice_ty (Bt nb)); vi ◁ᵥ int_ty usize; vj ◁ᵥ int_ty usize]
        (subst "return" k (subst "x" vx (subst "i" vi (subst "j" vj get_ij))))
        (λ post '-[((l, _), xss); i; j], λ mask π,
          (Z.to_nat i < length xss ∧ Z.to_nat j < length (xss !!! Z.to_nat i).2 ∧ ∀ fbi fb,
          post -[((l, fb), <[Z.to_nat i := ((bx_loc (xss !!! Z.to_nat i), fbi),
              (xss !!! Z.to_nat i).2)]> xss); (xss !!! Z.to_nat i).2 !!! Z.to_nat j] mask π)%type).
  Proof.
    rewrite /get_ij. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply (tctx_own_slice_to_oplace _ _ _ n0 (Bt nb)). }
      (* x[i] *)
      tyapply type_seq.
      { apply (type_vplace_slice_split_path_instr _ _ _ vx (POwn n0 PHole) PHole (Bt nb) vi);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_split_const_instr _ _ _ vx (POwn n0 PHole) (Ko1 nb vi) (Bt nb) 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_subslice_to_array_instr _ _ _ vx (POwn n0 PHole) (Ko2 nb vi) (Bt nb) 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* the box x[i] as a fat pointer node, its slice place *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]).
        eapply tctx_incl_trans; [apply (tctx_unfold_oplace_own _ _ _ _ (Ke nb vi) nb (slice_ty i32t));
          [by right|done]|].
        apply (tctx_oplace_own_slice_unfold _ _ _ _ (Ke nb vi) nb i32t). }
      (* x[i][j] *)
      tyapply type_seq.
      { apply (type_vplace_slice_split_path_instr _ _ _ vx (Kei n0 nb vi) PHole i32t vj);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_split_const_instr _ _ _ vx (Kei n0 nb vi) (Ks1 vj) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_subslice_to_array_instr _ _ _ vx (Kei n0 nb vi) (Ks2 vj) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_let.
      { rewrite -(Kel2_vexpr n0 nb).
        apply (type_read_place_instr _ _ _ vx (Kel2 n0 nb vi vj) (OfTy i32t) i32t static);
          [by constructor|apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vr). simpl_subst.
      (* fold x[i] *)
      tyapply type_seq.
      { apply (type_vplace_slice_array_to_subslice_instr _ _ _ vx (Kei n0 nb vi) (Ks2 vj) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_join_const_instr _ _ _ vx (Kei n0 nb vi) (Ks1 vj) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_join_path_instr _ _ _ vx (Kei n0 nb vi) PHole i32t vj);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]).
        eapply tctx_incl_trans; [apply (tctx_oplace_own_slice_fold _ _ _ _ (Ke nb vi) nb i32t)|].
        apply (tctx_fold_oplace_own _ _ _ _ (Ke nb vi) nb (slice_ty i32t)). }
      (* fold x *)
      tyapply type_seq.
      { apply (type_vplace_slice_array_to_subslice_instr _ _ _ vx (POwn n0 PHole) (Ko2 nb vi) (Bt nb) 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_join_const_instr _ _ _ vx (POwn n0 PHole) (Ko1 nb vi) (Bt nb) 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_join_path_instr _ _ _ vx (POwn n0 PHole) PHole (Bt nb) vi);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_oplace_slice_to_own. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { repeat apply resolve_tctx_cons_just. apply resolve_tctx_nil. }
      { reflexivity. }
    }
    intros post [[[l bs] xss] [i [j []]]] mask π. simpl.
    rewrite /trans_upper /trans_tail /trans_lower /ret_xr /=.
    intros (Hi & Hj & Hpost).
    have Hlt : (Z.to_nat i < length xss)%nat by lia.
    destruct (lookup_lt_is_Some_2 xss (Z.to_nat i) Hlt) as [xs Hx].
    have Hd := drop_S xss xs (Z.to_nat i) Hx.
    rewrite (list_lookup_total_correct _ _ _ Hx) in Hj Hpost.
    have Hlt' : (Z.to_nat j < length xs.2)%nat by lia.
    destruct (lookup_lt_is_Some_2 xs.2 (Z.to_nat j) Hlt') as [y Hy].
    have Hd' := drop_S xs.2 y (Z.to_nat j) Hy.
    rewrite (list_lookup_total_correct _ _ _ Hy) in Hpost.
    split; [lia|]. intros Hei. rewrite Hei Hd /=.
    split; [lia|]. split; [done|]. split; [lia|]. intros Hej. rewrite Hej Hd' /=.
    split; [lia|]. split; [done|]. move: (Hpost xs.1.2 bs).
    by rewrite -!surjective_pairing list_insert_id.
  Qed.

  (** [v: Box<[Box<S>]>]. *)
  Local Definition Tₛ := tstructₛ S_head ([intₛ usize] ++ [sliceₛ i32ₛ]).
  Local Definition Bs (nb: nat) := own_ty nb S_ty.
  Local Definition BTₛ := boxₛ Tₛ.
  Notation wT := (((loc_dummy, []), -[0%Z; []]) : ~~ BTₛ).
  Notation Kv1 nb vk := (PConcatR (SliceLty (Bs nb)) PHole (VariableLength (of_val vk))).
  Notation Kv2 nb vk := (PConcatR (SliceLty (Bs nb))
    (PConcatL PHole (SliceLty (Bs nb)) (ConstLength 1)) (VariableLength (of_val vk))).
  Notation Keb nb vk := (PConcatR (SliceLty (Bs nb)) (PConcatL (PElem wT PHole)
    (SliceLty (Bs nb)) (ConstLength 1)) (VariableLength (of_val vk))).
  Notation Kt nb vk := (PConcatR (SliceLty (Bs nb)) (PConcatL (PElem wT (POwn nb PHole))
    (SliceLty (Bs nb)) (ConstLength 1)) (VariableLength (of_val vk))).
  Notation Kdt n0 nb vk := (POwn n0 (PConcatR (SliceLty (Bs nb)) (PConcatL (PElem wT
    (POwn nb (GPField S_head true +[OfTy usizet] (PHole (𝔅:=sliceₛ i32ₛ)) +[])))
    (SliceLty (Bs nb)) (ConstLength 1)) (VariableLength (of_val vk)))).
  Notation Kel3 n0 nb vk vi := (POwn n0 (PConcatR (SliceLty (Bs nb)) (PConcatL (PElem wT
    (POwn nb (GPField S_head true +[OfTy usizet] (PConcatR (SliceLty i32t)
      (PConcatL (PElem (0%Z: ~~ i32ₛ) PHole) (SliceLty i32t) (ConstLength 1))
      (VariableLength (of_val vi))) +[])))
    (SliceLty (Bs nb)) (ConstLength 1)) (VariableLength (of_val vk)))).

  Notation elem3 v k i :=
    (Proj 0 (Load Na1Ord fat_mty (Proj 0 v +ₗ k * #(syn_bsize BTₛ))) +ₗ #S_data_off
      +ₗ i * #(syn_bsize i32ₛ))%E.

  Lemma Kel3_vexpr n0 nb (vv vk vi: val) :
    pctx_vexpr (Kel3 n0 nb vk vi) vv = elem3 (of_val vv) (of_val vk) (of_val vi).
  Proof. by rewrite /= S_goffs_data /= !eval_path_of_val. Qed.

  Definition ret_vr : predl_trans' [boxₛ (sliceₛ BTₛ); i32ₛ] (Π! [boxₛ (sliceₛ BTₛ); i32ₛ]) :=
    λ post '-[v; r], post -[v; r].

  (*
  ```
  struct S { len: usize, data: [i32] }
  fn get_kdata(v: Box<[Box<S>]>, k: usize, i: usize) -> (Box<[Box<S>]>, i32) {
    let r = ( *v)[k].data[i]; (v, r) }
  ```
  *)
  Definition get_kdata : expr := (
    (Skip;; Skip);; (Skip;; Skip);; (Skip;; Skip);;              (* v[k] *)
    (Skip;; Skip);; (Skip;; Skip);; (Skip;; Skip);;              (* v[k].data[i] *)
    let: "r" := !ᶜ{MInt i32} (elem3 "v" "k" "i") in
    (Skip;; Skip);; (Skip;; Skip);; (Skip;; Skip);;              (* fold v[k] *)
    (Skip;; Skip);; (Skip;; Skip);; (Skip;; Skip);;              (* fold v *)
    jump: "return" ["v"; "r"])%E.

  Lemma get_kdata_type ϝ n0 nb (k vv vk vi: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 2, +[vhd v ◁ᵥ own_ty n0 (slice_ty (Bs nb)); vhd (vtl v) ◁ᵥ i32t] } ret_vr]
        +[vv ◁ᵥ own_ty n0 (slice_ty (Bs nb)); vk ◁ᵥ int_ty usize; vi ◁ᵥ int_ty usize]
        (subst "return" k (subst "v" vv (subst "k" vk (subst "i" vi get_kdata))))
        (λ post '-[((l, _), ss); kk; i], λ mask π,
          (∃ (s: ~~ BTₛ) (y: Z), ss !! Z.to_nat kk = Some s ∧ phd (ptl s.2) !! Z.to_nat i = Some y ∧
            ∀ fbs fb, post -[((l, fb), <[Z.to_nat kk := ((bx_loc s, fbs), s.2)]> ss); y] mask π)%type).
  Proof.
    rewrite /get_kdata. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply (tctx_own_slice_to_oplace _ _ _ n0 (Bs nb)). }
      (* v[k] *)
      tyapply type_seq.
      { apply (type_vplace_slice_split_path_instr _ _ _ vv (POwn n0 PHole) PHole (Bs nb) vk);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_split_const_instr _ _ _ vv (POwn n0 PHole) (Kv1 nb vk) (Bs nb) 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_subslice_to_array_instr _ _ _ vv (POwn n0 PHole) (Kv2 nb vk) (Bs nb) 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* the box v[k] as a fat pointer node, its pointee the place of its fields, its tail a slice
         place *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]).
        eapply tctx_incl_trans; [apply (tctx_unfold_oplace_own _ _ _ _ (Keb nb vk) nb S_ty);
          [by right|done]|].
        eapply tctx_incl_trans; [apply (tctx_unfold_oplace_tstruct _ _ _ _ S_head (Kt nb vk)
          (+[usizet]: typel [intₛ usize]) i32t); done|].
        apply (tctx_oplace_tstruct_tail_to_slice _ _ _ _ S_head (Kt nb vk) +[OfTy usizet] i32t). done. }
      (* v[k].data[i] *)
      tyapply type_seq.
      { apply (type_vplace_slice_split_path_instr _ _ _ vv (Kdt n0 nb vk) PHole i32t vi);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_split_const_instr _ _ _ vv (Kdt n0 nb vk) (Ks1 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_subslice_to_array_instr _ _ _ vv (Kdt n0 nb vk) (Ks2 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_let.
      { rewrite -(Kel3_vexpr n0 nb).
        apply (type_read_place_instr _ _ _ vv (Kel3 n0 nb vk vi) (OfTy i32t) i32t static);
          [by constructor|apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vr). simpl_subst.
      (* fold v[k] *)
      tyapply type_seq.
      { apply (type_vplace_slice_array_to_subslice_instr _ _ _ vv (Kdt n0 nb vk) (Ks2 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_join_const_instr _ _ _ vv (Kdt n0 nb vk) (Ks1 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_join_path_instr _ _ _ vv (Kdt n0 nb vk) PHole i32t vi);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]).
        eapply tctx_incl_trans; [apply (tctx_oplace_tstruct_slice_to_tail _ _ _ _ S_head (Kt nb vk)
          +[OfTy usizet] i32t); done|].
        eapply tctx_incl_trans; [apply (tctx_fold_oplace_tstruct _ _ _ _ S_head (Kt nb vk)
          (+[usizet]: typel [intₛ usize]) i32t); done|].
        apply (tctx_fold_oplace_own _ _ _ _ (Keb nb vk) nb S_ty). }
      (* fold v *)
      tyapply type_seq.
      { apply (type_vplace_slice_array_to_subslice_instr _ _ _ vv (POwn n0 PHole) (Kv2 nb vk) (Bs nb) 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_join_const_instr _ _ _ vv (POwn n0 PHole) (Kv1 nb vk) (Bs nb) 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_join_path_instr _ _ _ vv (POwn n0 PHole) PHole (Bs nb) vk);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_oplace_slice_to_own. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { repeat apply resolve_tctx_cons_just. apply resolve_tctx_nil. }
      { reflexivity. }
    }
    intros post [[[l bs] ss] [kk [i []]]] mask π. simpl.
    rewrite /trans_upper /trans_tail /trans_lower /ret_vr /=.
    intros (s & y & Hs & Hy & Hpost).
    have Hlt := lookup_lt_Some _ _ _ Hs. have Hlt' := lookup_lt_Some _ _ _ Hy.
    have Hd := drop_S ss s (Z.to_nat kk) Hs.
    have Hd' := drop_S (phd (ptl s.2)) y (Z.to_nat i) Hy.
    split; [lia|]. intros Hek. rewrite Hek Hd /=.
    split; [lia|]. split; [done|].
    change (match s.2 with _ -:: xl' => xl' end) with (ptl s.2).
    split; [lia|]. intros Hei. rewrite Hei Hd' /=. split; [lia|]. split; [done|].
    move: (Hpost s.1.2 bs). by rewrite -!surjective_pairing list_insert_id.
  Qed.

  (** ** Whole-pointee borrows of nested boxes

      The pointee of a box in a place is at a fat position ([pctx_hfat]); its leaf, of a type with
      a length, is borrowed or shared whole by the generic rules ([type_borrow_place_instr],
      [type_share_place_instr]: [pctx_uniq_bor_ok], [pctx_ltail]), and so is the tail of a struct at that
      position. The new reference is the fat pointer loaded from the field ([pctx_vptr]), or,
      for the tail, the address of the tail with the metadata of the loaded pointer, loaded
      once ([widen]). *)

  Lemma Kbs_bexpr n0 nb (vs: val) :
    pctx_vptr (𝔅:=Sₛ) (Kbs n0 nb) vs = (Load Na1Ord fat_mty (vs +ₗ #(struct_off SL Sl 1)))%E.
  Proof. done. Qed.

  (** [&mut *s.b] for [s: Box<S2>] (the field [s.b] unfolded into its node). *)
  Lemma borrow_nested_whole ϝ β I n0 nb (vs: val) :
    typed_instr [] [ϝ ⊑ₗ []; β ⊑ₗ [ϝ]] I +[vs ◁ₗ pctx_plug (Kbs n0 nb) (OfTy (slice_ty i32t))]
      (&ᵘ (Load Na1Ord fat_mty (vs +ₗ #(struct_off SL Sl 1))))%E
      (λ w, +[w ◁ᵥ &uniq{β} (slice_ty i32t);
        vs ◁ₗ pctx_plug (Kbs n0 nb) (UniqBlocked (slice_ty i32t) β)])
      (λ post '-[x], λ mask π, ∀ m1: ~~ (uniq_borₛ Sₛ),
        uniq_bor_current m1 = pctx_get (𝔅:=Sₛ) (Kbs n0 nb) x.1 →
        post -[m1; (x.1, (pctx_vpath (𝔅:=Sₛ) (Kbs n0 nb), uniq_bor_ξi m1) :: x.2)] mask π).
  Proof.
    rewrite -(Kbs_bexpr n0 nb).
    apply (type_borrow_place_instr _ _ _ vs (Kbs n0 nb) β (slice_ty i32t)); [done|solve_typing..].
  Qed.

  (** [&*s.b] for [s: Box<S2>]. *)
  Lemma share_nested_whole ϝ β I n0 nb (vs: val) :
    typed_instr [] [ϝ ⊑ₗ []; β ⊑ₗ [ϝ]] I +[vs ◁ₗ pctx_plug (Kbs n0 nb) (OfTy (slice_ty i32t))]
      (&ˢ (Load Na1Ord fat_mty (vs +ₗ #(struct_off SL Sl 1))))%E
      (λ w, +[w ◁ᵥ &shr{β} (slice_ty i32t);
        vs ◁ₗ pctx_plug (Kbs n0 nb) (ShrBlocked (OfTy (slice_ty i32t)) β)])
      (λ post '-[x], post -[(pctx_vloc (𝔅:=Sₛ) (Kbs n0 nb) (lty_size (OfTy (slice_ty i32t))) x.1,
        pctx_get (𝔅:=Sₛ) (Kbs n0 nb) x.1); x]).
  Proof.
    rewrite -(Kbs_bexpr n0 nb).
    eapply (type_share_place_instr _ _ _ vs (Kbs n0 nb) β (OfTy (slice_ty i32t)) (slice_ty i32t));
      [done|apply lty_sleaf_ofty; solve_typing|simpl; solve_typing..].
  Qed.

  (** [&mut s.b.data] for [s: Box<S3>], [struct S3 { a: i32, b: Box<S> }],
      [struct S { len: usize, data: [i32] }] ([examples/tstruct.v]; the pointee of [s.b]
      unfolded into its fields, [tctx_unfold_oplace_tstruct]). *)
  Local Definition Tfl : syn_typel := [i32ₛ; boxₛ Tₛ].
  Notation Ktl n0 nb := (POwn n0 (PField SL +[OfTy i32t]
    (POwn nb (GPField S_head true +[OfTy usizet] (PHole (𝔅:=Sₛ)) +[])) +[])).

  Lemma Kt_bexpr n0 nb (vs: val) :
    pctx_vptr (Ktl n0 nb) vs = (let: "f" := Load Na1Ord fat_mty (vs +ₗ #(struct_off SL Tfl 1)) in
      MkTuple [Proj 0 "f" +ₗ #S_data_off; Proj 1 "f"])%E.
  Proof. by rewrite /= /widen /struct_goff S_goffs_data. Qed.

  Lemma borrow_nested_tail ϝ β I n0 nb (vs: val) :
    typed_instr [] [ϝ ⊑ₗ []; β ⊑ₗ [ϝ]] I +[vs ◁ₗ pctx_plug (Ktl n0 nb) (OfTy (slice_ty i32t))]
      (&ᵘ (let: "f" := Load Na1Ord fat_mty (vs +ₗ #(struct_off SL Tfl 1)) in
        MkTuple [Proj 0 "f" +ₗ #S_data_off; Proj 1 "f"]))%E
      (λ w, +[w ◁ᵥ &uniq{β} (slice_ty i32t);
        vs ◁ₗ pctx_plug (Ktl n0 nb) (UniqBlocked (slice_ty i32t) β)])
      (λ post '-[x], λ mask π, ∀ m1: ~~ (uniq_borₛ Sₛ),
        uniq_bor_current m1 = pctx_get (Ktl n0 nb) x.1 →
        post -[m1; (x.1, (pctx_vpath (Ktl n0 nb), uniq_bor_ξi m1) :: x.2)] mask π).
  Proof.
    rewrite -(Kt_bexpr n0 nb).
    apply (type_borrow_place_instr _ _ _ vs (Ktl n0 nb) β (slice_ty i32t)); [done|solve_typing..].
  Qed.

  (** [&s.b.data] for [s: Box<S3>]. *)
  Lemma share_nested_tail ϝ β I n0 nb (vs: val) :
    typed_instr [] [ϝ ⊑ₗ []; β ⊑ₗ [ϝ]] I +[vs ◁ₗ pctx_plug (Ktl n0 nb) (OfTy (slice_ty i32t))]
      (&ˢ (let: "f" := Load Na1Ord fat_mty (vs +ₗ #(struct_off SL Tfl 1)) in
        MkTuple [Proj 0 "f" +ₗ #S_data_off; Proj 1 "f"]))%E
      (λ w, +[w ◁ᵥ &shr{β} (slice_ty i32t);
        vs ◁ₗ pctx_plug (Ktl n0 nb) (ShrBlocked (OfTy (slice_ty i32t)) β)])
      (λ post '-[x], post -[(pctx_vloc (Ktl n0 nb) (lty_size (OfTy (slice_ty i32t))) x.1,
        pctx_get (Ktl n0 nb) x.1); x]).
  Proof.
    rewrite -(Kt_bexpr n0 nb).
    eapply (type_share_place_instr _ _ _ vs (Ktl n0 nb) β (OfTy (slice_ty i32t)) (slice_ty i32t));
      [done|apply lty_sleaf_ofty; solve_typing|simpl; solve_typing..].
  Qed.
  (** ** Borrows of the elements of a nested box of a slice

      [&mut s.b[i]] and [&s.b[i]] for [s: Box<S2>] (the place of [set_b], split at [i] and [1]):
      the generic rules at the sized element, at its address [b_elem s i]. *)
  Lemma borrow_nested_elem ϝ β I n0 nb (vs vi: val) :
    typed_instr [] [ϝ ⊑ₗ []; β ⊑ₗ [ϝ]] I +[vs ◁ₗ pctx_plug (Kel n0 nb vi) (OfTy i32t)]
      (&ᵘ (b_elem vs vi))%E
      (λ w, +[w ◁ᵥ &uniq{β} i32t; vs ◁ₗ pctx_plug (Kel n0 nb vi) (UniqBlocked i32t β)])
      (λ post '-[x], λ mask π, ∀ m1: ~~ (uniq_borₛ i32ₛ),
        uniq_bor_current m1 = pctx_get (Kel n0 nb vi) x.1 →
        post -[m1; (x.1, (pctx_vpath (Kel n0 nb vi), uniq_bor_ξi m1) :: x.2)] mask π).
  Proof.
    rewrite -(Kel_vexpr n0 nb).
    apply (type_borrow_place_instr _ _ _ vs (Kel n0 nb vi) β i32t); [done|solve_typing..].
  Qed.

  Lemma share_nested_elem ϝ β I n0 nb (vs vi: val) :
    typed_instr [] [ϝ ⊑ₗ []; β ⊑ₗ [ϝ]] I +[vs ◁ₗ pctx_plug (Kel n0 nb vi) (OfTy i32t)]
      (&ˢ (b_elem vs vi))%E
      (λ w, +[w ◁ᵥ &shr{β} i32t; vs ◁ₗ pctx_plug (Kel n0 nb vi) (ShrBlocked (OfTy i32t) β)])
      (λ post '-[x], post -[(pctx_vloc (Kel n0 nb vi) (lty_size (OfTy i32t)) x.1,
        pctx_get (Kel n0 nb vi) x.1); x]).
  Proof.
    rewrite -(Kel_vexpr n0 nb).
    eapply (type_share_place_instr _ _ _ vs (Kel n0 nb vi) β (OfTy i32t) i32t);
      [done|apply lty_sleaf_ofty; solve_typing|simpl; solve_typing..].
  Qed.
End box_fat_nodes.
