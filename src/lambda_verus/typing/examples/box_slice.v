From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int value_ctx own shr_bor uniq_bor slice
  place_own place_puniq place_resolve place_read place_write place_share slice_own_place.
From lrust.typing Require Import uniq_util place_shr. From lrust.typing Require Import tyapply.
From lrust.typing Require Import place_fat.
From lrust.lang.lib Require Import new_delete.
From lrust.lang Require Import lang notation.
From lrust.typing Require Import place_proj_cases.
Set Default Proof Using "Type".

(** * Boxes of slices as places

A box of a slice [b: Box<[i32]>] is the place [b ◁ₗown{0} SliceLty i32t] of its elements
([tctx_own_slice_to_oplace]); the slice place at its root is split at a runtime index [i]
([type_vplace_slice_split_path_instr] at [K := POwn 0 PHole]), its right part at [1]
([type_vplace_slice_split_const_instr]), and the left part of that is an array of one element
([type_vplace_slice_subslice_to_array_instr]). The element [b[i]]
is the hole of [Kel] (the root owned pointer, a fat pointer, then the slice steps), at the
address [Proj 0 b +ₗ i * #4] ([slice_elem]); the generic place rules read, write, borrow and
share it. The slice place is folded back in reverse order and is the box again
([tctx_oplace_slice_to_own]).
- [replace_at]: [b[i]] is read and written;
- [set_mut]: [&mut b[i]] at a local lifetime, written through; the lifetime ends, the element
  is unblocked, and the box is returned;
- [get_free]: [&b[i]] at a local lifetime, read through; the lifetime ends, and the box is
  freed ([type_delete_own_slice_instr] after folding back). *)

Section box_slice.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Notation i32ₛ := (intₛ i32).
  Local Definition St := slice_ty i32t.
  Local Definition Sₛ := sliceₛ i32ₛ.

  (** The slice steps: [b[..i]] and [b[i..]]; in [b[i..]], [b[i..i+1]] and [b[i+1..]]. *)
  Notation Ks1 vi := (PConcatR (SliceLty i32t) PHole (VariableLength (of_val vi))).
  Notation Ks2 vi := (PConcatR (SliceLty i32t)
    (PConcatL PHole (SliceLty i32t) (ConstLength 1)) (VariableLength (of_val vi))).
  (** The element [b[i]]. *)
  Notation Kel vi := (oslice_elem_ctx 0 i32t (0%Z: ~~ i32ₛ) vi).

  Lemma Kel_vexpr (vb vi: val) :
    pctx_vexpr (Kel vi) vb =
      BinOp OffsetOp (Proj 0 vb) (BinOp MultOp vi (MLit (VInt (Z.of_nat (syn_bsize i32ₛ))))).
  Proof. apply oslice_elem_ctx_vexpr. Qed.

  (*
  ```
  fn replace_at(mut b: Box<[i32]>, i: usize, v: i32) -> (Box<[i32]>, i32) {
      let r = b[i];   // read element i
      b[i] = v;       // write it
      (b, r)
  }
  ```
  (the pair is returned as two values)
  *)
  Definition replace_at : expr := (
    Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;;                       (* its element i *)
    let: "r" := !ᶜ{MInt i32} (slice_elem "b" "i" (syn_bsize i32ₛ)) in    (* let r = b[i] *)
    slice_elem "b" "i" (syn_bsize i32ₛ) <-{MInt i32} "v";;              (* b[i] = v *)
    Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;;                       (* fold the slice place *)
    jump: "return" ["b"; "r"])%E.

  Definition ret_bz : predl_trans' [boxₛ Sₛ; i32ₛ] (Π! [boxₛ Sₛ; i32ₛ]) :=
    λ post '-[a; z], post -[a; z].

  Lemma replace_at_type ϝ (k vb vi vv: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 2, +[vhd v ◁ᵥ own_slice i32t; vhd (vtl v) ◁ᵥ i32t] } ret_bz]
        +[vb ◁ᵥ own_slice i32t; vi ◁ᵥ int_ty usize; vv ◁ᵥ i32t]
        (subst "return" k (subst "b" vb (subst "i" vi (subst "v" vv replace_at))))
        (λ post '-[((l, _), xs); i; v], λ mask π, (Z.to_nat i < length xs ∧
          ∀ fb, post -[((l, fb), <[Z.to_nat i := v]> xs); xs !!! Z.to_nat i] mask π)%type).
  Proof.
    rewrite /replace_at /slice_elem. simpl_subst.
    tyapply typed_body_impl; last first. {
      (* b as a place; its element i *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]); apply tctx_own_slice_to_oplace. }
      tyapply type_seq.
      { apply (type_vplace_slice_split_path_instr _ _ _ vb (POwn 0 PHole) PHole i32t vi);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_split_const_instr _ _ _ vb (POwn 0 PHole) (Ks1 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_subslice_to_array_instr _ _ _ vb (POwn 0 PHole) (Ks2 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      simpl.
      (* let r = b[i] *)
      tyapply type_let.
      { rewrite -Kel_vexpr.
        apply (type_read_place_instr _ _ _ vb (Kel vi) (OfTy i32t) i32t static);
          [by constructor|apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vr). simpl_subst.
      (* b[i] = v *)
      tyapply type_seq.
      { rewrite -Kel_vexpr.
        eapply (type_write_place_instr _ _ _ vb vv (Kel vi) (OfTy i32t) i32t);
          [by apply pctx_wty_same|apply resolve_just|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* fold back, return (b, r) *)
      tyapply type_seq.
      { apply (type_vplace_slice_array_to_subslice_instr _ _ _ vb (POwn 0 PHole) (Ks2 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_join_const_instr _ _ _ vb (POwn 0 PHole) (Ks1 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_join_path_instr _ _ _ vb (POwn 0 PHole) PHole i32t vi);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]); apply tctx_oplace_slice_to_own. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { apply resolve_tctx_cons_just. apply resolve_tctx_nil. }
      { reflexivity. }
    }
    intros post [[[l bs] xs] [i [v []]]] mask π [Hi Hspec].
    rewrite /trans_upper /trans_tail /trans_lower /ret_bz /=.
    split; [lia|]. intros Hk. rewrite Hk.
    have Hlt : (Z.to_nat i < length xs)%nat by lia.
    destruct (lookup_lt_is_Some_2 xs (Z.to_nat i) Hlt) as [x Hx].
    rewrite (drop_S xs x (Z.to_nat i) Hx) /=.
    split; [lia|]. split; [done|]. intros _ fb _.
    rewrite insert_take_drop // (list_lookup_total_correct _ _ _ Hx) in Hspec.
    have Hm : ∀ (M: list Z), (match M with [] => [] | y :: ys => y :: ys end) = M by intros [].
    rewrite Hm take_drop take_drop drop_0. apply Hspec.
  Qed.

  (*
  ```
  fn set_mut(mut b: Box<[i32]>, i: usize, v: i32) -> Box<[i32]> {
      'β: { let e = &mut b[i]; *e = v; }    // the element borrow ends
      b                                     // the box is used again
  }
  ```
  *)
  Definition set_mut : expr := (
    Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;;                       (* its element i *)
    Newlft;;                                                      (* β *)
    let: "e" := &ᵘ (slice_elem "b" "i" (syn_bsize i32ₛ)) in        (* &mut b[i], at β *)
    Skip;;                                                        (* e as a place *)
    "e" <-{MInt i32} "v";;                                         (* *e = v *)
    Skip;;                                                        (* drop e *)
    Endlft;;                                                      (* end β: unblock b[i] *)
    Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;;                       (* fold the slice place *)
    jump: "return" ["b"])%E.

  Definition ret_b : predl_trans' [boxₛ Sₛ] (boxₛ Sₛ) := λ post '-[b], post b.

  Lemma set_mut_type ϝ (k vb vi vv: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ own_slice i32t] } ret_b]
        +[vb ◁ᵥ own_slice i32t; vi ◁ᵥ int_ty usize; vv ◁ᵥ i32t]
        (subst "return" k (subst "b" vb (subst "i" vi (subst "v" vv set_mut))))
        (λ post '-[((l, _), xs); i; v], λ mask π, (Z.to_nat i < length xs ∧
          ∀ fb, post ((l, fb), <[Z.to_nat i := v]> xs) mask π)%type).
  Proof.
    rewrite /set_mut /slice_elem. simpl_subst.
    tyapply typed_body_impl; last first. {
      (* b as a place; its element i *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]); apply tctx_own_slice_to_oplace. }
      tyapply type_seq.
      { apply (type_vplace_slice_split_path_instr _ _ _ vb (POwn 0 PHole) PHole i32t vi);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_split_const_instr _ _ _ vb (POwn 0 PHole) (Ks1 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_subslice_to_array_instr _ _ _ vb (POwn 0 PHole) (Ks2 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      simpl.
      tyapply (type_newlft []). iIntros (β).
      (* &mut b[i], at β *)
      tyapply type_let.
      { rewrite -Kel_vexpr.
        apply (type_borrow_place_instr _ _ _ vb (Kel vi) β i32t); [done|solve_typing..]. }
      { solve_typing. } { reflexivity. }
      iIntros (ve). simpl_subst.
      (* *e = v, through e as a place; drop e *)
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ ve β i32t). }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ ve vv (PUniq β PHole) (OfTy i32t) i32t);
          [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_vplace_to_uniq. }
      tyapply type_seq.
      { apply (type_resolve_val_instr ve (&uniq{β} i32t)). apply uniq_bor.uniq_resolve. solve_typing. }
      { solve_typing. } { reflexivity. }
      (* end β: unblock b[i] *)
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { simpl. eapply unblock_tctx_impl; last first.
        { apply (unblock_tctx_oplace _ 0 β (PConcatR (SliceLty i32t)
            (PConcatL (PElem (0%Z: ~~ i32ₛ) PHole) (SliceLty i32t) (ConstLength 1))
            (VariableLength (of_val vi))) i32t); [solve_typing|]. apply unblock_tctx_nil. }
        intros π xl xl' H. exact H. }
      (* fold back, return b *)
      tyapply type_seq.
      { apply (type_vplace_slice_array_to_subslice_instr _ _ _ vb (POwn 0 PHole) (Ks2 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_join_const_instr _ _ _ vb (POwn 0 PHole) (Ks1 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_join_path_instr _ _ _ vb (POwn 0 PHole) PHole i32t vi);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]); apply tctx_oplace_slice_to_own. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { apply resolve_tctx_cons_just. apply resolve_tctx_nil. }
      { reflexivity. }
    }
    intros post [[[l bs] xs] [i [v []]]] mask π [Hi Hspec].
    rewrite /trans_upper /trans_tail /trans_lower /ret_b /=.
    split; [lia|]. intros Hk. rewrite Hk.
    have Hlt : (Z.to_nat i < length xs)%nat by lia.
    destruct (lookup_lt_is_Some_2 xs (Z.to_nat i) Hlt) as [x Hx].
    rewrite (drop_S xs x (Z.to_nat i) Hx) /=.
    split; [lia|]. split; [done|].
    intros [[[[[l1 w1] ζi] d1] g1] idx1] Hc1 _ fb _ d g idx Hres [[[[l' bs'] xs'] ζm'] []] (Hx' & _ & Hfin & _).
    simpl in *. rewrite /pctx_wset /= in Hx'. injection Hx' as -> -> Hx'. subst.
    have Hv : hd 0%Z (take 1 (drop (Z.to_nat i) xs')) = v.
    { rewrite Hfin /oplace_blk_fin /= Hk (drop_S xs x (Z.to_nat i) Hx) /= -Hres.
      apply (uniq_util.uniq_prvar_app_irrel (𝔄:=i32ₛ)). }
    have Hm : ∀ (M: list Z), (match M with [] => [] | y :: ys => y :: ys end) = M by intros [].
    rewrite Hv Hm take_drop take_drop Hk (drop_S xs x (Z.to_nat i) Hx) /= in Hx'.
    rewrite Hx' -insert_take_drop //.
  Qed.

  (*
  ```
  fn get_free(b: Box<[i32]>, i: usize) -> i32 {
      let r = { let s = &b[i]; *s };    // a shared borrow of b[i] at γ
      drop(b);                          // the box is freed
      r
  }
  ```
  *)
  Definition get_free : expr := (
    Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;;                       (* its element i *)
    Newlft;;                                                      (* γ *)
    let: "s" := &ˢ (slice_elem "b" "i" (syn_bsize i32ₛ)) in        (* &b[i], at γ *)
    let: "r" := Load Na1Ord (MInt i32) "s" in                     (* *s *)
    Endlft;;                                                      (* end γ: unblock b[i] *)
    Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;;                       (* fold the slice place *)
    new_delete.delete [BinOp MultOp (Proj 1 "b") #(syn_bsize i32ₛ); #(ty_align i32t); Proj 0 "b"];;
    jump: "return" ["r"])%E.

  Definition ret_z : predl_trans' [i32ₛ] i32ₛ := λ post '-[z], post z.

  Lemma get_free_type ϝ (k vb vi: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 1, +[vhd v ◁ᵥ i32t] } ret_z]
        +[vb ◁ᵥ own_slice i32t; vi ◁ᵥ int_ty usize]
        (subst "return" k (subst "b" vb (subst "i" vi get_free)))
        (λ post '-[(_, xs); i], λ mask π, (Z.to_nat i < length xs ∧
          post (xs !!! Z.to_nat i) mask π : Prop)).
  Proof.
    rewrite /get_free /slice_elem. simpl_subst.
    tyapply typed_body_impl; last first. {
      (* b as a place; its element i *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]); apply tctx_own_slice_to_oplace. }
      tyapply type_seq.
      { apply (type_vplace_slice_split_path_instr _ _ _ vb (POwn 0 PHole) PHole i32t vi);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_split_const_instr _ _ _ vb (POwn 0 PHole) (Ks1 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_subslice_to_array_instr _ _ _ vb (POwn 0 PHole) (Ks2 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      simpl.
      tyapply (type_newlft []). iIntros (γ).
      (* &b[i], at γ *)
      tyapply type_let.
      { rewrite -Kel_vexpr.
        eapply (type_share_place_instr _ _ _ vb (Kel vi) γ (OfTy i32t) i32t);
          [done|apply lty_sleaf_ofty; solve_typing|simpl; solve_typing..]. }
      { solve_typing. } { reflexivity. }
      iIntros (vs). simpl_subst.
      (* *s *)
      tyapply type_let.
      { apply (type_load_shr_ty_copy_instr γ i32t); [apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vr). simpl_subst.
      tyapply typed_body_tctx_incl. { apply tctx_incl_resolve_head. }
      (* end γ: unblock b[i] *)
      tyapply (type_endlft _ _ _ _ γ).
      { solve_typing. }
      { apply unblock_tctx_cons_just.
        apply (unblock_tctx_oplace_shr _ _ _ (PConcatR (SliceLty i32t)
          (PConcatL (PElem (0%Z: ~~ i32ₛ) PHole) (SliceLty i32t) (ConstLength 1))
          (VariableLength (of_val vi))) i32t).
        apply unblock_tctx_nil. }
      (* fold back; drop b *)
      tyapply type_seq.
      { apply (type_vplace_slice_array_to_subslice_instr _ _ _ vb (POwn 0 PHole) (Ks2 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_join_const_instr _ _ _ vb (POwn 0 PHole) (Ks1 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_join_path_instr _ _ _ vb (POwn 0 PHole) PHole i32t vi);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]); apply tctx_oplace_slice_to_own. }
      tyapply type_seq.
      { eapply (type_delete_own_slice_instr 0 i32t vb); apply resolve_just. }
      { solve_typing. } { reflexivity. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { apply resolve_tctx_cons_just. apply resolve_tctx_nil. }
      { reflexivity. }
    }
    intros post [[[l bs] xs] [i []]] mask π [Hi Hspec].
    rewrite /trans_upper /trans_tail /trans_lower /ret_z /=.
    split; [lia|]. intros Hk. rewrite Hk.
    have Hlt : (Z.to_nat i < length xs)%nat by lia.
    destruct (lookup_lt_is_Some_2 xs (Z.to_nat i) Hlt) as [x Hx].
    rewrite (drop_S xs x (Z.to_nat i) Hx) /=.
    split; [lia|]. split; [done|].
    intros [r [x' []]] (<- & -> & _) _. simpl.
    by rewrite (list_lookup_total_correct _ _ _ Hx) in Hspec.
  Qed.
End box_slice.
