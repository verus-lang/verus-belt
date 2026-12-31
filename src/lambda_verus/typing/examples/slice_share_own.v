From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int value_ctx own slice uniq_bor place_resolve
  place_read place_write.
From lrust.typing Require Import uniq_util tyapply place_fat place_proj_cases place_puniq place_own
  slice_uniq_place slice_elem_place slice_focus_place slice_absorb_place slice_share_place slice_own_place
  slice_share_own minirust_ops place_view place_ghost function.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * A shared column of a slice in a box value, at a local lifetime

[get_set_boxval] is [get_set_inbox] of [slice_share_box_col.v] for a box value [b: Box<[(u64,
u64)]>] (no unique borrow above it): the box is the owned place of its elements
([tctx_own_slice_to_oplace]), the field [.0] of the element [i] is shared at a local lifetime [β]
(the share-absorb, [type_vplace_slice_share_absorb_instr] at [pctx_ltail]) and read; at the end of
[β] the compound unblock of the shared column on the owned path
([unblock_tctx_oplace_slice_comp]); then [b[j].0] is written and [b] returned. *)

Section slice_share_own.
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
  (** The element place type of a slice place whose column [.0] is shared at [α]. *)
  Notation Sh α := (pctx_plug Kf0 (ShrBlocked (OfTy u64t) α)).
  (** The place [( *b)[i].0] of the box [b]. *)
  Notation fst b i := ((PEIndex (VariableLength i) (syn_bsize Pₛ)
    ((PEVal b) .*{sliceₛ Pₛ})) .[struct_offset PL Pl 0]).

  Lemma Kel_own_vptr (vb vi: val) : pctx_vptr (POwn 0 (Kel vi)) vb = pe_ptr (fst vb vi).
  Proof. done. Qed.
  Lemma Kel_own_vexpr (vb vi: val) : pctx_vexpr (POwn 0 (Kel vi)) vb = pe_addr (fst vb vi).
  Proof. done. Qed.

  (*
  ```
  fn get_set_boxval(mut b: Box<[(u64, u64)]>, i: usize, j: usize) -> Box<[(u64, u64)]> {
      let y = { let x = &b[i].0; *x };   // the shared borrow, at a local lifetime 'β
      b[j].0 = y;                        // after 'β: the column .0 is not shared any more
      b
  }
  ```
  *)
  Definition get_set_boxval : expr := (
    Seq Skip Skip;;                                                  (* the elements unfolded *)
    Seq Skip Skip;;                                                  (* focus on b[i] *)
    Newlft;;                                                         (* β *)
    let: "x" := &ˢ (pe_ptr (fst "b" "i")) in                         (* &b[i].0, at β *)
    Seq Skip Skip;;                                                  (* share-absorb *)
    let: "y" := !ᶜ{MInt u64} "x" in                                  (* *x *)
    Endlft;;                                                         (* end β: unblock the column *)
    Seq Skip Skip;;                                                  (* focus on b[j] *)
    pe_addr (fst "b" "j") <-{MInt u64} "y";;                         (* b[j].0 = y *)
    Seq Skip Skip;;                                                  (* unfocus *)
    Seq Skip Skip;;                                                  (* the elements folded *)
    jump: "return" ["b"])%E.

  Definition ret_b : predl_trans' [boxₛ (sliceₛ Pₛ)] (boxₛ (sliceₛ Pₛ)) := λ post '-[b], post b.

  (** The specification: both indices in bounds; the returned box has the slice of [b] with [.0]
      of the element [j] set to [b[i].0]. *)
  Definition get_set_boxval_spec :
      predl_trans' [boxₛ (sliceₛ Pₛ); intₛ usize; intₛ usize] (boxₛ (sliceₛ Pₛ)) :=
    λ post '-[((l, _), ys); i; j], λ mask π, (Z.to_nat i < length ys)%nat ∧
      (Z.to_nat j < length ys)%nat ∧
      ∀ fb, post ((l, fb), <[Z.to_nat j := -[phd (nth (Z.to_nat i) ys -[0%Z; 0%Z]);
          phd (ptl (nth (Z.to_nat j) ys -[0%Z; 0%Z]))]]> ys) mask π.

  Lemma get_set_boxval_type ϝ (kr vb vi vj: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [kr ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ own_slice Pt] } ret_b]
        +[vb ◁ᵥ own_slice Pt; vi ◁ᵥ int_ty usize; vj ◁ᵥ int_ty usize]
        (subst "return" kr (subst "b" vb (subst "i" vi (subst "j" vj get_set_boxval))))
        get_set_boxval_spec.
  Proof.
    rewrite /get_set_boxval. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      (* b as the owned place of its elements, unfolded; b[i] focused *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]); apply tctx_own_slice_to_oplace. }
      tyseq (apply (type_vplace_slice_unfold_struct_instr _ _ _ vb PL (POwn 0 PHole)
          (+[u64t; u64t] : typel Pl)); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ vb (POwn 0 PHole) PHole P0 vi);
          [done|done|by intros|done|done|done|solve_typing]).
      cbn [pctx_plug].
      tyapply (type_newlft []). iIntros (β).
      (* &b[i].0, at β; the element i absorbed: the column .0 shared at β *)
      tylet (rewrite -Kel_own_vptr; eapply (type_share_place_instr _ _ _ vb (POwn 0 (Kel vi)) β
          (OfTy u64t) u64t); [done|apply lty_sleaf_ofty; solve_typing|simpl; solve_typing..]).
      iIntros (vx); pe_simpl_subst.
      cbn [pctx_plug].
      tyseq (apply (type_vplace_slice_share_absorb_instr _ _ _ vb (POwn 0 PHole) Kf0 u64t β
          (VariableLength vi)); [done|done|done|right; done|solve_typing..]).
      (* *x *)
      tylet (apply (type_load_shr_ty_copy_instr β u64t); [apply _|solve_typing|solve_typing]).
      iIntros (vy); pe_simpl_subst.
      tyapply typed_body_tctx_incl. { apply tctx_incl_resolve_head. }
      (* end β: unblock the column .0 on the owned path *)
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { simpl. eapply unblock_tctx_impl; last first.
        { apply unblock_tctx_cons_just.
          apply (unblock_tctx_oplace_slice_comp _ 0 β PHole (SliceLty (Sh β)) (SliceLty P0)).
          - apply scunblk_slice; [done|done|]. rewrite /P0 /=. apply cunblk_struct.
            apply cunblks_cons; [by apply cunblk_shr|]. apply cunblks_cons; [by apply cunblk_leaf|].
            apply cunblks_nil.
          - done.
          - apply unblock_tctx_just. }
        intros π xl xl' H. exact H. }
      (* b[j].0 = y *)
      tyapply typed_body_tctx_incl. { apply (copy_val_tctx_incl u64t). }
      tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ vb (POwn 0 PHole) PHole P0 vj);
          [done|done|by intros|done|done|done|solve_typing]).
      cbn [pctx_plug].
      tyseq (rewrite -Kel_own_vexpr; eapply (type_write_place_instr _ _ _ vb vy (POwn 0 (Kel vj))
          (OfTy u64t) u64t); [by apply pctx_wty_same|apply resolve_just|solve_typing]).
      cbn [pctx_plug].
      tyseq (apply (type_vplace_slice_unfocus_instr _ _ _ vb (POwn 0 PHole) PHole P0 (VariableLength vj));
          [done|done|done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_fold_struct_instr _ _ _ vb PL (POwn 0 PHole)
          (+[u64t; u64t] : typel Pl)); [done|solve_typing]).
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]); apply tctx_oplace_slice_to_own. }
      ty_jump_ret with ((repeat apply resolve_tctx_cons_just); apply resolve_tctx_nil).
    }
    intros post [[[l bs] ys] [i [j []]]] mask π. simpl.
    intros (Hi & Hj & Hspec). rewrite /trans_upper /trans_tail /trans_lower /ret_b /=.
    split; [exact Hi|]. intros Hii [y [w [j' []]]]. cbn. intros (Hy & -> & [= ->]). cbn.
    split; [exact Hj|]. intros Hjj _ fb _.
    destruct (lookup_lt_is_Some_2 ys (Z.to_nat j) Hj) as [p Hp]. destruct p as [p0 [p1 []]].
    have Hn : nth (Z.to_nat j) ys -[0%Z; 0%Z] = -[p0; p1] by apply nth_lookup_Some.
    rewrite Hii in Hy. rewrite Hjj. rewrite Hn in Hspec |- *. cbn [phd ptl] in *.
    rewrite nth_list_insert; [|exact Hj]. cbn [phd ptl].
    rewrite list_insert_insert. subst y. apply Hspec.
  Qed.
End slice_share_own.
