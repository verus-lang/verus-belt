From iris.proofmode Require Import proofmode.
From lrust.typing Require Import unsize unsize_uniq.
From lrust.typing Require Export type programs cont int unit value_ctx shr_bor uniq_bor slice
  slice_uniq pcell_slice.
From lrust.typing Require Import tyapply uniq_util.
From lrust.lang Require Import lang notation.
From lrust.lang.lib Require Import new_delete.
Set Default Proof Using "Type".

(** * [PCell<[T]>]

- [roundtrip_type]: a box of an array is unsized to a box of a slice
  ([type_unsize_own_instr]), made into a box of a cell of a slice and its permission
  ([type_pcell_new_instr]), and back ([type_pcell_into_inner_instr]); the length
  of the box is read and the box freed.
- [unsize_type]: a box of an array is made into a cell of the array ([type_pcell_new_instr]),
  the box of the cell and the permission are unsized ([type_unsize_pcell_own_instr],
  [tctx_cell_points_to_unsize]) and the contents taken back.
- [len_type]: [c.borrow(perm).len()] for [c: &PCell<[i32; 3]>] (unsized,
  [type_unsize_pcell_shr_instr]) and [perm: &PointsTo<[i32]>] ([type_pcell_borrow_instr]).
- [len_arr_type]: the same for [perm: &PointsTo<[i32; 3]>], unsized to [&PointsTo<[i32]>]
  ([tctx_shr_cell_points_to_unsize]).
- [len_mut_type]: [c.borrow_mut(perm).len()] for [c: &PCell<[i32]>] and
  [perm: &mut PointsTo<[i32]>] ([type_pcell_borrow_mut_instr]); the unique borrow of the
  contents is resolved, so the final permission is the current one. *)

Section pcell_slice_example.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).

  Definition ret_n : predl_trans' [intₛ usize] (Π! [intₛ usize]) := λ post '-[n], post -[n].

  (*
  ```
  fn roundtrip(b: Box<[i32; 3]>) -> usize {
    let s: Box<[i32]> = b;
    let (c, Tracked(perm)) = PCell::new(s);   // c: Box<PCell<[i32]>>
    let t = PCell::into_inner(c, perm);       // t: Box<[i32]>
    let n = t.len(); drop(t); n
  }
  ```
  *)
  Definition roundtrip : expr := (
    let: "s" := MkTuple ["b"; MLit (VInt 3)] in                (* b as Box<[i32]> *)
    let: "perm" := PCellNew ["s"] in                             (* "s" is now the cell *)
    let: "t" := PCellIntoInner ["s"; "perm"] in
    let: "n" := Proj 1 "t" in                                    (* t.len() *)
    new_delete.delete [BinOp MultOp (Proj 1 "t") #(syn_bsize (intₛ i32));
      #(syn_align (intₛ i32)); Proj 0 "t"];;                    (* drop(t) *)
    jump: "return" ["n"])%E.

  Lemma roundtrip_type ϝ (k vb: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ int_ty usize] } ret_n]
        +[vb ◁ᵥ own_ty 12 (array_ty 3 i32t)]
        (subst "return" k (subst "b" vb roundtrip))
        (λ post '-[_], λ mask π, post -[3%Z] mask π).
  Proof.
    rewrite /roundtrip. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_let.
      { by apply (type_unsize_own_instr 12 3 i32t). }
      { solve_typing. } { reflexivity. }
      iIntros (s). simpl_subst.
      (* PCell::new *)
      tyapply type_let.
      { apply (type_pcell_new_instr 0 (slice_ty i32t)). }
      { solve_typing. } { reflexivity. }
      iIntros (perm). simpl_subst.
      (* PCell::into_inner *)
      tyapply type_let.
      { apply (type_pcell_into_inner_instr 0 (slice_ty i32t)). }
      { solve_typing. } { reflexivity. }
      iIntros (t). simpl_subst.
      tyapply type_let.
      { apply (type_slice_len_own_instr 0 i32t). }
      { solve_typing. } { reflexivity. }
      iIntros (n). simpl_subst.
      tyapply type_seq.
      { apply (type_delete_own_slice_instr 0 i32t t (const (const True))). apply resolve_just. }
      { solve_typing. } { reflexivity. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [[[l bs] xs] []] mask π. simpl.
    rewrite /trans_upper /trans_tail /ret_n /=. intros Hp.
    destruct xs as [x0 [x1 [x2 []]]]. intros g fb0 _ _. split; [done|]. intros fb _ _. done.
  Qed.

  (*
  ```
  fn unsize(b: Box<[i32; 3]>) -> usize {
    let (c, Tracked(perm)) = PCell::new(b);    // Box<PCell<[i32; 3]>>, PointsTo<[i32; 3]>
    let c: Box<PCell<[i32]>> = c;
    let tracked perm: PointsTo<[i32]> = perm;
    let t = PCell::into_inner(c, perm);        // t: Box<[i32]>
    let n = t.len(); drop(t); n
  }
  ```
  *)
  Definition unsize : expr := (
    let: "perm" := PCellNew ["b"] in
    let: "c" := MkTuple ["b"; MLit (VInt 3)] in                (* c as Box<PCell<[i32]>> *)
    let: "t" := PCellIntoInner ["c"; "perm"] in
    let: "n" := Proj 1 "t" in                                    (* t.len() *)
    new_delete.delete [BinOp MultOp (Proj 1 "t") #(syn_bsize (intₛ i32));
      #(syn_align (intₛ i32)); Proj 0 "t"];;                    (* drop(t) *)
    jump: "return" ["n"])%E.

  Lemma unsize_type ϝ (k vb: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ int_ty usize] } ret_n]
        +[vb ◁ᵥ own_ty 12 (array_ty 3 i32t)]
        (subst "return" k (subst "b" vb unsize))
        (λ post '-[_], λ mask π, post -[3%Z] mask π).
  Proof.
    rewrite /unsize. simpl_subst.
    tyapply typed_body_impl; last first. {
      (* PCell::new *)
      tyapply type_let.
      { apply (type_pcell_new_instr 12 (array_ty 3 i32t)). }
      { solve_typing. } { reflexivity. }
      iIntros (perm). simpl_subst.
      (* unsize the cell, and the permission *)
      tyapply type_let.
      { by apply (type_unsize_pcell_own_instr 12 3 i32t). }
      { solve_typing. } { reflexivity. }
      iIntros (c). simpl_subst.
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_trans; [apply tctx_incl_swap|].
        apply (tctx_cell_points_to_unsize 3 i32t). }
      (* PCell::into_inner *)
      tyapply type_let.
      { apply (type_pcell_into_inner_instr 0 (slice_ty i32t)). }
      { solve_typing. } { reflexivity. }
      iIntros (t). simpl_subst.
      tyapply type_let.
      { apply (type_slice_len_own_instr 0 i32t). }
      { solve_typing. } { reflexivity. }
      iIntros (n). simpl_subst.
      tyapply type_seq.
      { apply (type_delete_own_slice_instr 0 i32t t (const (const True))). apply resolve_just. }
      { solve_typing. } { reflexivity. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [[[l bs] xs] []] mask π. simpl.
    rewrite /trans_upper /trans_tail /ret_n /=. intros Hp g fb0 _ _. split; [done|]. intros fb _ _.
    by destruct xs as [x0 [x1 [x2 []]]].
  Qed.

  (*
  ```
  fn len<'a>(c: &'a PCell<[i32; 3]>, perm: &'a PointsTo<[i32]>) -> usize {
    let c: &PCell<[i32]> = c; c.borrow(perm).len()
  }
  ```
  *)
  Definition len : expr := (
    let: "c'" := MkTuple ["c"; MLit (VInt 3)] in               (* c as &PCell<[i32]> *)
    let: "s" := PCellBorrow ["c'"; "perm"] in                   (* &[i32] *)
    let: "n" := Proj 1 "s" in                                    (* s.len() *)
    Skip;;                                                       (* drop s *)
    jump: "return" ["n"])%E.

  Lemma len_type ϝ α (k vc vp: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ int_ty usize] } ret_n]
        +[vc ◁ᵥ &shr{α} (pcell_ty (syn_wlm (arrayₛ 3 (intₛ i32))));
          vp ◁ᵥ &shr{α} (cell_points_to_ty (slice_ty i32t))]
        (subst "return" k (subst "c" vc (subst "perm" vp len)))
        (λ post '-[(_, g); (_, (g', xs))], λ mask π,
          g = g' ∧ post -[Z.of_nat (length xs)] mask π)%type.
  Proof.
    rewrite /len. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_let.
      { apply (type_unsize_pcell_shr_instr α 3 i32t). }
      { solve_typing. } { reflexivity. }
      iIntros (c'). simpl_subst.
      (* c.borrow(perm) *)
      tyapply type_let.
      { apply (type_pcell_borrow_instr α (slice_ty i32t) c' vp). solve_typing. }
      { solve_typing. } { reflexivity. }
      iIntros (s). simpl_subst.
      tyapply type_let.
      { apply (type_slice_len_instr α i32t). }
      { solve_typing. } { reflexivity. }
      iIntros (n). simpl_subst.
      tyapply type_seq. { apply (type_resolve_val_instr s (&shr{α} (slice_ty i32t))).
        apply resolve_just. }
      { solve_typing. } { reflexivity. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [[l g] [[l' [g' xs]] []]] mask π. simpl.
    rewrite /trans_upper /trans_tail /ret_n /=. intros [-> Hp]. split; [done|]. done.
  Qed.

  (*
  ```
  fn len_arr<'a>(c: &'a PCell<[i32; 3]>, perm: &'a PointsTo<[i32; 3]>) -> usize {
    let c: &PCell<[i32]> = c; let perm: &PointsTo<[i32]> = perm; c.borrow(perm).len()
  }
  ```
  *)
  Lemma len_arr_type ϝ α (k vc vp: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ int_ty usize] } ret_n]
        +[vc ◁ᵥ &shr{α} (pcell_ty (syn_wlm (arrayₛ 3 (intₛ i32))));
          vp ◁ᵥ &shr{α} (cell_points_to_ty (array_ty 3 i32t))]
        (subst "return" k (subst "c" vc (subst "perm" vp len)))
        (λ post '-[(_, g); (_, (g', _))], λ mask π, g = g' ∧ post -[3%Z] mask π)%type.
  Proof.
    rewrite /len. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_let.
      { apply (type_unsize_pcell_shr_instr α 3 i32t). }
      { solve_typing. } { reflexivity. }
      iIntros (c'). simpl_subst.
      (* the permission as &PointsTo<[i32]> *)
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_trans; [apply tctx_incl_swap|].
        apply (tctx_shr_cell_points_to_unsize α 3 i32t). }
      (* c.borrow(perm) *)
      tyapply type_let.
      { apply (type_pcell_borrow_instr α (slice_ty i32t) c' vp). solve_typing. }
      { solve_typing. } { reflexivity. }
      iIntros (s). simpl_subst.
      tyapply type_let.
      { apply (type_slice_len_instr α i32t). }
      { solve_typing. } { reflexivity. }
      iIntros (n). simpl_subst.
      tyapply type_seq. { apply (type_resolve_val_instr s (&shr{α} (slice_ty i32t))).
        apply resolve_just. }
      { solve_typing. } { reflexivity. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [[l g] [[l' [g' xs]] []]] mask π. simpl.
    rewrite /trans_upper /trans_tail /ret_n /=. intros [-> Hp]. split; [done|].
    intros _. by destruct xs as [x0 [x1 [x2 []]]].
  Qed.

  (*
  ```
  fn len_mut<'a>(c: &'a PCell<[i32]>, perm: &'a mut PointsTo<[i32]>) -> usize {
    let s: &mut [i32] = c.borrow_mut(perm); s.len()
  }
  ```
  *)
  Definition len_mut : expr := (
    let: "s" := PCellBorrowMut ["c"; "perm"] in                 (* &mut [i32] *)
    let: "n" := Proj 1 "s" in                                    (* s.len() *)
    Skip;;                                                       (* drop s *)
    jump: "return" ["n"])%E.

  Lemma len_mut_type ϝ α (k vc vp: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ int_ty usize] } ret_n]
        +[vc ◁ᵥ &shr{α} (pcell_ty (syn_wlm (sliceₛ (intₛ i32))));
          vp ◁ᵥ &uniq{α} (cell_points_to_ty (slice_ty i32t))]
        (subst "return" k (subst "c" vc (subst "perm" vp len_mut)))
        (λ post '-[(_, g); bor], λ mask π,
          let '(_, (g', xs), _, _, _, _) := bor in g = g' ∧
          (uniq_bor_future bor π = (g, xs) → post -[Z.of_nat (length xs)] mask π))%type.
  Proof.
    rewrite /len_mut. simpl_subst.
    tyapply typed_body_impl; last first. {
      (* c.borrow_mut(perm) *)
      tyapply type_let.
      { apply (type_pcell_borrow_mut_instr α (slice_ty i32t) vc vp). solve_typing. }
      { solve_typing. } { reflexivity. }
      iIntros (s). simpl_subst.
      tyapply type_let.
      { apply (type_slice_len_uniq_instr α i32t). }
      { solve_typing. } { reflexivity. }
      iIntros (n). simpl_subst.
      tyapply type_seq. { apply (type_resolve_val_instr s (&uniq{α} (slice_ty i32t))).
        apply lrust.typing.uniq_bor.uniq_resolve. solve_typing. }
      { solve_typing. } { reflexivity. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [[l g] [[[[[[l' [g' xs]] ξi] d] g0] idx] []]] mask π. simpl.
    rewrite /trans_upper /trans_tail /ret_n /=. intros [-> Hp]. split; [done|].
    intros bor' Hc Hf Hg _ Hres. rewrite Hc. apply Hp.
    apply injective_projections; simpl; [done|]. rewrite -Hf /uniq_bor_future Hres.
    destruct bor' as [[[[[l1 x1] ξ1] d1] g2] i1]. rewrite /uniq_bor_current /= in Hc.
    subst x1. simpl. apply list_fmap_id.
  Qed.
End pcell_slice_example.
