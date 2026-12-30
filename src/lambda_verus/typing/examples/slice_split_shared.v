From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int value_ctx own slice uniq_bor place_resolve
  place_read place_write.
From lrust.typing Require Import uniq_util tyapply place_fat place_proj_cases place_puniq
  slice_uniq_place slice_elem_place slice_focus_place slice_absorb_place slice_split_place
  slice_share_place place_share minirust_ops.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * A split of a uniform slice place with a shared column

[sum_last] shares the field [.0] of the element [i] of a [&mut [(u64, u64)]] (the share-absorb:
the column [.0] shared) and, while it is shared, reads the field [.1] of the last element by a
from-end pattern: the slice place is split at [EndLength 1] with the shared column
([type_vplace_slice_split_blk_end_instr], whose [Skip]s mint the receipt of the shared column of
the new part), the last part converted to an array and back, the parts joined. The sum is
returned. *)

Section slice_split_shared.
  Context `{!typeG Σ}.

  Notation u64t := (int_ty u64).
  Notation u64ₛ := (intₛ u64).
  Local Definition PL := c_layout [MInt u64; MInt u64].
  Local Definition Pl := [u64ₛ; u64ₛ].
  Local Definition Pt := struct_ty PL +[u64t; u64t].
  Local Definition Pₛ := structₛ PL Pl.
  Local Definition P0 : lty Pₛ := StructLty PL (hmap (λ _ ty, OfTy ty) (+[u64t; u64t] : typel Pl)).

  (** The field [.0] of a pair. *)
  Notation Kf0 := (PField PL +[] PHole +[OfTy u64t]).
  (** The field [.0] of the focused element [i] (a default value of the element). *)
  Notation Kel vi := (PSliceAt P0 (VariableLength (of_val vi)) (-[0%Z; 0%Z]: ~~ Pₛ) Kf0).
  (** The place [a[i].0] of the referent of the pointer [a]. *)
  Notation fst a i := ((PEIndex (VariableLength i) (syn_bsize Pₛ) ((PEVal a) .*{sliceₛ Pₛ}))
    .[struct_offset PL Pl 0]).

  Lemma Kel_uniq_vptr α (va vi: val) : pctx_vptr (PUniq α (Kel vi)) va = pe_ptr (fst va vi).
  Proof. done. Qed.

  (** The element place type of a slice place whose column [.0] is shared at [α]. *)
  Notation Sh α := (pctx_plug Kf0 (ShrBlocked (OfTy u64t) α)).
  (** The last element as the second part of the split at [EndLength 1]. *)
  Notation Kend α := (PConcatR (SliceLty (Sh α)) PHole (EndLength 1)).
  (** The field [.1] of the last element, in that part as an array of one element. *)
  Notation Klast1 α := (PConcatR (SliceLty (Sh α))
    (PElem (-[0%Z; 0%Z]: ~~ Pₛ) (PField PL +[ShrBlocked (OfTy u64t) α] PHole +[])) (EndLength 1)).
  (** The place [( *a)[-1 of 1].1]. *)
  Notation last1 a := ((PEElem (PESubR (EndLength 1) (syn_bsize Pₛ) ((PEVal a) .*{sliceₛ Pₛ})))
    .[struct_offset PL Pl 1]).

  Lemma Klast1_uniq_vexpr α (va: val) : pctx_vexpr (PUniq α (Klast1 α)) va = pe_addr (last1 va).
  Proof. done. Qed.

  (*
  ```
  fn sum_last<'a>(a: &'a mut [(u64, u64)], i: usize) -> u64 {
      let x = &a[i].0;
      let [.., (_, y)] = *a else { unreachable!() };   // MIR: y = copy (( *a)[-1 of 1]).1
      ( *x ).wrapping_add(y)                           // *x + y, without the overflow check
  }
  ```
  (Rust accepts the pattern while [a[i].0] is shared. The length test of the pattern is not
  modelled: [a] is not empty, as [i < len].)
  *)
  Definition sum_last : expr := (
    Skip;;                                                           (* a as a place *)
    Seq Skip Skip;;                                                  (* the elements of *a unfolded *)
    Seq Skip Skip;;                                                  (* focus on a[i] *)
    let: "x" := &ˢ (pe_ptr (fst "a" "i")) in                         (* &a[i].0 *)
    Seq Skip Skip;;                                                  (* share-absorb *)
    skips 1 (Seq Skip Skip);;                                        (* a[..len-1], a[len-1..] *)
    skips 1 (Seq Skip Skip);;                                        (* a[len-1..] as an array *)
    let: "y" := !ᶜ{MInt u64} (pe_addr (last1 "a")) in                (* y = a[len-1].1 *)
    skips 1 (Seq Skip Skip);;                                        (* back to the sub-slice *)
    Seq Skip Skip;;                                                  (* the join *)
    let: "s" := !ᶜ{MInt u64} "x" in                                  (* *x *)
    let: "r" := BinOp (IntOp IAdd u64) "s" "y" in
    jump: "return" ["r"])%E.

  Definition ret_r : predl_trans' [u64ₛ] u64ₛ := λ post '-[r], post r.

  (** RustHorn's specification: [i] in bounds; the result is the sum of [a[i].0] and the field
      [.1] of the last element; [a] is unchanged. *)
  Definition sum_last_spec : predl_trans' [uniq_borₛ (sliceₛ Pₛ); intₛ usize] u64ₛ :=
    λ post '-[a; i], λ mask π, (Z.to_nat i < length (uniq_bor_current a))%nat ∧
      (uniq_bor_future a π = uniq_bor_current a →
        post (int_wrap u64 (phd (nth (Z.to_nat i) (uniq_bor_current a) -[0%Z; 0%Z]) +
          phd (ptl (nth (length (uniq_bor_current a) - 1) (uniq_bor_current a) -[0%Z; 0%Z])))) mask π).

  Lemma sum_last_type ϝ α (kr va vi: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [kr ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ u64t] } ret_r]
        +[va ◁ᵥ &uniq{α} (slice_ty Pt); vi ◁ᵥ int_ty usize]
        (subst "return" kr (subst "a" va (subst "i" vi sum_last))) sum_last_spec.
  Proof.
    rewrite /sum_last. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_slice_to_vplace_instr _ _ _ va α Pt). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_vplace_slice_unfold_struct_instr _ _ _ va PL (PUniq α PHole)
          (+[u64t; u64t] : typel Pl)); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ va (PUniq α PHole) PHole P0 vi);
          [done|done|by intros|done|done|done|solve_typing]).
      cbn [pctx_plug].
      (* &a[i].0, at α; the element i absorbed: the column .0 shared at α *)
      tylet (rewrite -(Kel_uniq_vptr α); eapply (type_share_place_instr _ _ _ va (PUniq α (Kel vi)) α
          (OfTy u64t) u64t); [done|apply lty_sleaf_ofty; solve_typing|simpl; solve_typing..]).
      iIntros (vx); pe_simpl_subst.
      cbn [pctx_plug].
      tyseq (apply (type_vplace_slice_share_absorb_instr _ _ _ va (PUniq α PHole) Kf0 u64t α
          (VariableLength vi)); [done|done|done|left; by eexists|solve_typing..]).
      (* a[..len-1], a[len-1..]; a[len-1..] as an array *)
      tyseq (apply (type_vplace_slice_split_blk_end_instr _ _ _ va (PUniq α PHole) PHole (Sh α) 1);
          [done|done|done|done|left; by eexists|solve_typing]).
      tyseq (apply (type_vplace_slice_subslice_to_array_blk_instr _ _ _ va (PUniq α PHole) (Kend α) (Sh α) 1);
          [done|done|done|left; by eexists|solve_typing]).
      cbn [pctx_plug].
      (* y = a[len-1].1 *)
      tylet (rewrite -(Klast1_uniq_vexpr α); apply (type_read_place_instr _ _ _ va (PUniq α (Klast1 α)) (OfTy u64t) u64t static);
        [by constructor|apply _|solve_typing|solve_typing]).
      iIntros (vy); pe_simpl_subst.
      cbn [pctx_plug].
      (* back to the sub-slice; the join *)
      tyseq (apply (type_vplace_slice_array_to_subslice_blk_instr _ _ _ va (PUniq α PHole) (Kend α) (Sh α) 1);
          [done|lia|done|done|left; by eexists|solve_typing]).
      tyseq (apply (type_vplace_slice_join_blk_end_instr _ _ _ va (PUniq α PHole) PHole (Sh α) 1);
          [done|done|left; by eexists|solve_typing]).
      (* a given up; *x + y *)
      cbn [happ].
      tyapply typed_body_tctx_incl.
      { apply (tctx_incl_frame_r +[_] +[] +[_; _]). apply tctx_drop_vplace_uniq; [solve_typing|done|done]. }
      tylet (apply (type_load_shr_ty_copy_instr α u64t); [apply _|solve_typing|solve_typing]).
      iIntros (vs); pe_simpl_subst.
      tylet (apply (type_add_instr u64 vs vy)).
      iIntros (vr); pe_simpl_subst.
      (* x dropped *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_]). apply tctx_incl_resolve_head. }
      ty_jump_ret.
    }
    intros post [a [i []]] mask π. simpl.
    intros (Hi & Hspec). rewrite /trans_upper /trans_tail /ret_r /=.
    set ii := match eval_path vi with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    set xs := uniq_bor_current a.
    have Hn : (1 ≤ length xs)%nat := Nat.le_lt_trans _ _ _ (Nat.le_0_l _) Hi.
    split; [exact Hi|]. intros Hii. split; [exact Hn|]. intros ζm1 H1.
    rewrite bool_decide_true; [|exact Hn].
    have Hl1 : length (drop (length xs - 1) xs) = 1%nat by rewrite length_drop; lia.
    split; [exact Hl1|]. split; [exact Hl1|]. intros ζm2 H2 Hfin.
    destruct (lookup_lt_is_Some_2 xs (length xs - 1)) as [xl Hxl]; [lia|].
    have Hn1 : nth (length xs - 1) xs -[0%Z; 0%Z] = xl by apply nth_lookup_Some.
    rewrite /trans_lower /=. rewrite (drop_S _ _ _ Hxl) /=. rewrite Hn1 Hii in Hspec |- *.
    destruct xl as [x0 [x1 []]]. apply Hspec. rewrite Hfin.
    apply list_eq=> n. rewrite list_lookup_fmap list_lookup_imap.
    by destruct (_ !! n) as [[y0 [y1 []]]|].
  Qed.
End slice_split_shared.
