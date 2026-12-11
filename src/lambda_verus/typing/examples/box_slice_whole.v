From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int value_ctx own shr_bor uniq_bor slice
  slice_uniq place_own place_puniq place_resolve place_read place_write place_share
  slice_uniq_place place_root.
From lrust.typing Require Import uniq_util place_shr. From lrust.typing Require Import tyapply.
From lrust.lang Require Import lang notation.
From lrust.typing Require Import place_proj_cases place_share_comp.
Set Default Proof Using "Type".

(** * Whole-slice reborrows of boxes of slices

A box of a slice [b: Box<[i32]>] is the place [b ◁ₗown{0} OfTy (slice_ty i32t)], whose leaf at
the root holds the root bytes of the slice ([tctx_own_to_oplace_gen]: the pointee of the root
owned pointer is at a fat position). The whole slice is borrowed by the generic
[type_borrow_place_instr] at [POwn 0 PHole] ([&mut *b], the program is the fat pointer [b]
itself, [pctx_vptr]) or shared by [type_share_place_instr] ([&*b]); after the lifetime, the
generic unblocking rules give back the box ([unblock_tctx_oplace], [unblock_tctx_oplace_shr] at the empty context).
- [len_mut]: [s = &mut *b], [s.len()], [s] dropped;
- [set_whole]: [s = &mut *b], [s[i] = v] through the slice borrow as a place (the root rules
  of [slice_uniq_place.v], as [set_elem] of [slice_borrow.v]), [s] dropped: the box has [v] at
  [i]. *)

Section box_slice_whole.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Notation i32ₛ := (intₛ i32).
  Local Definition St := slice_ty i32t.
  Local Definition Sₛ := sliceₛ i32ₛ.

  (** The slice steps of [s]: [s[..i]] and [s[i..]]; in [s[i..]], [s[i..i+1]] and [s[i+1..]]. *)
  Notation Ks1 vi := (PConcatR (SliceLty i32t) PHole (VariableLength (of_val vi))).
  Notation Ks2 vi := (PConcatR (SliceLty i32t)
    (PConcatL PHole (SliceLty i32t) (ConstLength 1)) (VariableLength (of_val vi))).

  Definition ret_bk : predl_trans' [boxₛ Sₛ; intₛ usize] (Π! [boxₛ Sₛ; intₛ usize]) :=
    λ post '-[a; k], post -[a; k].

  (*
  ```
  fn len_mut(mut b: Box<[i32]>) -> (Box<[i32]>, usize) {
      let k = { let s: &mut [i32] = &mut *b; s.len() };   // a whole-slice reborrow
      (b, k)
  }
  ```
  *)
  Definition len_mut : expr := (
    Newlft;;                                                     (* β *)
    let: "s" := &ᵘ "b" in                                        (* &mut *b, at β *)
    let: "k" := Proj 1 "s" in                                    (* s.len() *)
    Skip;;                                                       (* drop s *)
    Endlft;;                                                     (* end β: unblock *b *)
    jump: "return" ["b"; "k"])%E.

  Lemma len_mut_type ϝ (k vb: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 2, +[vhd v ◁ᵥ own_slice i32t; vhd (vtl v) ◁ᵥ int_ty usize] } ret_bk]
        +[vb ◁ᵥ own_slice i32t]
        (subst "return" k (subst "b" vb len_mut))
        (λ post '-[((l, _), xs)], λ mask π, (∀ fb, post -[((l, fb), xs); Z.of_nat (length xs)] mask π)%type).
  Proof.
    rewrite /len_mut. simpl_subst.
    tyapply typed_body_impl; last first. {
      (* b as a place: the whole slice at the root *)
      tyapply typed_body_tctx_incl.
      { apply (tctx_own_to_oplace_gen _ _ vb 0 St). by right. }
      tyapply (type_newlft []). iIntros (β).
      (* &mut *b, at β *)
      tyapply type_let.
      { apply (type_borrow_place_instr _ _ _ vb (POwn 0 PHole) β St); [done|solve_typing..]. }
      { solve_typing. } { reflexivity. }
      iIntros (vs). simpl_subst.
      (* s.len() *)
      tyapply type_let.
      { apply (type_slice_len_uniq_instr β i32t vs). }
      { solve_typing. } { reflexivity. }
      iIntros (vk). simpl_subst.
      (* drop s *)
      tyapply type_seq.
      { apply (type_resolve_val_instr vs (&uniq{β} St)). apply uniq_bor.uniq_resolve. solve_typing. }
      { solve_typing. } { reflexivity. }
      (* end β: unblock *b *)
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { apply unblock_tctx_cons_just.
        apply (unblock_tctx_oplace _ _ _ PHole St); [solve_typing|]. apply unblock_tctx_nil. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_]). apply tctx_oplace_to_own. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [[[l bs] xs] []] mask π. simpl.
    rewrite /trans_upper /trans_tail /trans_lower /ret_bk /=. intros Hp.
    intros [[[[[l1 ys] ξi] d1] g1] idx1] Hys Hres [k' [[[[l' bs'] xs'] ζm'] []]] (Hk & Hx & _ & Hfin & _).
    simpl in *. rewrite /pctx_wset /= in Hx. injection Hx as -> ->. subst ys k'.
    have -> : xs' = xs.
    { rewrite -(list_fmap_id xs') Hfin /oplace_blk_fin /=. rewrite -{2}(list_fmap_id xs) -Hres.
      apply (uniq_util.uniq_prvar_app_irrel (𝔄:=sliceₛ i32ₛ)). }
    apply Hp.
  Qed.
  (** The element [s[i]] of the slice borrow [s] at [β]. *)
  Notation Kel β vi := (PUniq β (PConcatR (SliceLty i32t)
    (PConcatL (PElem (0%Z: ~~ i32ₛ) PHole) (SliceLty i32t) (ConstLength 1))
    (VariableLength (of_val vi)))).

  Lemma Kel_vexpr β (vs vi: val) :
    pctx_vexpr (Kel β vi) vs =
      BinOp OffsetOp (Proj 0 vs) (BinOp MultOp vi (MLit (VInt (Z.of_nat (syn_bsize i32ₛ))))).
  Proof. by rewrite /= eval_path_of_val. Qed.

  Definition ret_b : predl_trans' [boxₛ Sₛ] (Π! [boxₛ Sₛ]) := λ post '-[a], post -[a].

  (*
  ```
  fn set_whole(mut b: Box<[i32]>, i: usize, v: i32) -> Box<[i32]> {
      { let s: &mut [i32] = &mut *b; s[i] = v; }   // a write through a whole-slice reborrow
      b
  }
  ```
  *)
  Definition set_whole : expr := (
    Newlft;;                                                     (* β *)
    let: "s" := &ᵘ "b" in                                        (* &mut *b, at β *)
    Skip;;                                                       (* s as a place *)
    Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;;              (* its element i *)
    slice_elem "s" "i" (syn_bsize i32ₛ) <-{MInt i32} "v";;       (* s[i] = v *)
    Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;;              (* fold the slice place *)
    Skip;;                                                       (* s as a borrow *)
    Skip;;                                                       (* drop s *)
    Endlft;;                                                     (* end β: unblock *b *)
    jump: "return" ["b"])%E.

  Lemma set_whole_type ϝ (k vb vi vv: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ own_slice i32t] } ret_b]
        +[vb ◁ᵥ own_slice i32t; vi ◁ᵥ int_ty usize; vv ◁ᵥ i32t]
        (subst "return" k (subst "b" vb (subst "i" vi (subst "v" vv set_whole))))
        (λ post '-[((l, _), xs); i; v], λ mask π, (Z.to_nat i < length xs ∧
          ∀ fb, post -[((l, fb), <[Z.to_nat i := v]> xs)] mask π)%type).
  Proof.
    rewrite /set_whole /slice_elem. simpl_subst.
    tyapply typed_body_impl; last first. {
      (* b as a place: the whole slice at the root *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply (tctx_own_to_oplace_gen _ _ vb 0 St). by right. }
      tyapply (type_newlft []). iIntros (β).
      (* &mut *b, at β *)
      tyapply type_let.
      { apply (type_borrow_place_instr _ _ _ vb (POwn 0 PHole) β St); [done|solve_typing..]. }
      { solve_typing. } { reflexivity. }
      iIntros (vs). simpl_subst.
      (* s as a place; its element i *)
      (* (the transformers of [type_vplace_slice_*_instr] mention the local [β] through
         [pctx_get (PUniq β PHole)]; [simpl] drops it before the transformer is unified) *)
      tyapply type_seq. { apply (type_uniq_slice_to_vplace_instr _ _ _ vs β i32t). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_split_path_instr _ _ _ vs (PUniq β PHole) PHole i32t vi);
          [done|done|solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_split_const_instr _ _ _ vs (PUniq β PHole) (Ks1 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_subslice_to_array_instr _ _ _ vs (PUniq β PHole) (Ks2 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      (* s[i] = v *)
      tyapply type_seq.
      { rewrite -(Kel_vexpr β vs vi).
        eapply (type_write_place_instr _ _ _ vs vv (Kel β vi) (OfTy i32t) i32t);
          [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      (* fold the slice place back; s as a borrow *)
      tyapply type_seq.
      { apply (type_vplace_slice_array_to_subslice_instr _ _ _ vs (PUniq β PHole) (Ks2 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_join_const_instr _ _ _ vs (PUniq β PHole) (Ks1 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_join_path_instr _ _ _ vs (PUniq β PHole) PHole i32t vi);
          [done|done|solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_to_uniq_instr _ _ _ vs β i32t); solve_typing. }
      { solve_typing. } { reflexivity. }
      (* drop s *)
      tyapply type_seq.
      { apply (type_resolve_val_instr vs (&uniq{β} St)). apply uniq_bor.uniq_resolve. solve_typing. }
      { solve_typing. } { reflexivity. }
      (* end β: unblock *b *)
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { apply unblock_tctx_cons_just.
        apply (unblock_tctx_oplace _ _ _ PHole St); [solve_typing|]. apply unblock_tctx_nil. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_]). apply tctx_oplace_to_own. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { apply resolve_tctx_cons_just. apply resolve_tctx_nil. }
      { reflexivity. }
    }
    intros post [[[l bs] xs] [i [v []]]] mask π. simpl.
    rewrite /trans_upper /trans_tail /trans_lower /ret_b /=.
    intros [Hi Hpost] [[[[[l1 ys] ξi] d1] g1] idx1] Hys. simpl in Hys |- *. subst ys.
    split; [lia|]. intros Hk. rewrite Hk.
    have Hlt : (Z.to_nat i < length xs)%nat by lia.
    destruct (lookup_lt_is_Some_2 xs (Z.to_nat i) Hlt) as [x Hx].
    rewrite (drop_S xs x (Z.to_nat i) Hx) /=.
    split; [lia|]. split; [done|]. intros _ fb _ d0 g0 idx0 Hres.
    have Hm : ∀ (M: list Z), (match M with [] => [] | y :: ys => y :: ys end) = M by intros [].
    rewrite Hm take_drop take_drop in Hres.
    intros [i' [[[[l' bs'] xs'] ζm'] []]] (Hi' & Hxv & _ & Hfin & _). simpl in *.
    rewrite /pctx_wset /= in Hxv. injection Hxv as -> ->. subst i'.
    have -> : xs' = <[Z.to_nat i := v]> xs.
    { rewrite -(list_fmap_id xs') Hfin /oplace_blk_fin /=.
      rewrite insert_take_drop; [|done]. rewrite drop_0 in Hres. rewrite -{1}(list_fmap_id (take _ _ ++ _)) -Hres.
      apply (uniq_util.uniq_prvar_app_irrel (𝔄:=sliceₛ i32ₛ)). }
    apply Hpost.
  Qed.
End box_slice_whole.
