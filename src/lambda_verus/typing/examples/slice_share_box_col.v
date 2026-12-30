From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int value_ctx own slice uniq_bor place_resolve
  place_read place_write.
From lrust.typing Require Import uniq_util tyapply place_fat place_proj_cases place_puniq
  slice_uniq_place slice_elem_place slice_focus_place slice_absorb_place slice_share_place
  minirust_ops place_view place_ghost place_res_rslv function.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * A shared column of a slice in a box, at a local lifetime

[get_set_inbox] is [get_set] of [slice_share.v] for [b: &mut Box<[(u64, u64)]>]: the slice place
is the pointee of the box below the borrow, in [Owned] mode. The field [.0] of the element [i] is
shared at a local lifetime [β] (the share-absorb in [Owned] mode,
[type_vplace_slice_share_absorb_instr] at [pctx_ltail]) and read; at the end of [β] the compound
unblock of the shared column ([unblock_tctx_vplace_slice_comp] at the slice-typed hole in the box);
then [b[j].0] is written and [b] given up. *)

Section slice_share_box_col.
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
  (** The pointee of the box referent of a unique borrow. *)
  Notation Kb α := (PUniq α (POwn 0 PHole)).
  (** The place [( **b)[i].0] of the pointer [b]. *)
  Notation fst b i := ((PEIndex (VariableLength i) (syn_bsize Pₛ)
    ((PEVal b) .*{boxₛ (sliceₛ Pₛ)} .*{sliceₛ Pₛ})) .[struct_offset PL Pl 0]).

  Lemma Kel_box_vptr α (vb vi: val) : pctx_vptr (PUniq α (POwn 0 (Kel vi))) vb = pe_ptr (fst vb vi).
  Proof. done. Qed.
  Lemma Kel_box_vexpr α (vb vi: val) : pctx_vexpr (PUniq α (POwn 0 (Kel vi))) vb = pe_addr (fst vb vi).
  Proof. done. Qed.

  (*
  ```
  fn get_set_inbox(b: &mut Box<[(u64, u64)]>, i: usize, j: usize) -> u64 {
      let y = { let x = &b[i].0; *x };   // the shared borrow, at a local lifetime 'β
      b[j].0 = y;                        // after 'β: the column .0 is not shared any more
      y
  }
  ```
  *)
  Definition get_set_inbox : expr := (
    Skip;;                                                           (* b as a place *)
    Seq Skip Skip;;                                                  (* the box *b unfolded *)
    Seq Skip Skip;;                                                  (* its pointee as a slice place *)
    Seq Skip Skip;;                                                  (* the elements unfolded *)
    Seq Skip Skip;;                                                  (* focus on ( **b)[i] *)
    Newlft;;                                                         (* β *)
    let: "x" := &ˢ (pe_ptr (fst "b" "i")) in                         (* &b[i].0, at β *)
    Seq Skip Skip;;                                                  (* share-absorb *)
    let: "y" := !ᶜ{MInt u64} "x" in                                  (* *x *)
    Endlft;;                                                         (* end β: unblock the column *)
    Seq Skip Skip;;                                                  (* focus on ( **b)[j] *)
    pe_addr (fst "b" "j") <-{MInt u64} "y";;                         (* b[j].0 = y *)
    Seq Skip Skip;;                                                  (* unfocus *)
    (Skip;; #☠);;                                                    (* give up b *)
    jump: "return" ["y"])%E.

  Definition ret_r : predl_trans' [u64ₛ] u64ₛ := λ post '-[r], post r.

  (** RustHorn's specification: both indices in bounds; the result is [b[i].0], and the final
      slice in the box is the current one with [.0] of the element [j] set to it. *)
  Definition get_set_inbox_spec :
      predl_trans' [uniq_borₛ (boxₛ (sliceₛ Pₛ)); intₛ usize; intₛ usize] u64ₛ :=
    λ post '-[b; i; j], λ mask π, (Z.to_nat i < length (uniq_bor_current b).2)%nat ∧
      (Z.to_nat j < length (uniq_bor_current b).2)%nat ∧
      ((uniq_bor_future b π).2 = <[Z.to_nat j := -[phd (nth (Z.to_nat i) (uniq_bor_current b).2 -[0%Z; 0%Z]);
          phd (ptl (nth (Z.to_nat j) (uniq_bor_current b).2 -[0%Z; 0%Z]))]]> (uniq_bor_current b).2 →
        post (phd (nth (Z.to_nat i) (uniq_bor_current b).2 -[0%Z; 0%Z])) mask π).

  Lemma get_set_inbox_type ϝ α (kr vb vi vj: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [kr ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ u64t] } ret_r]
        +[vb ◁ᵥ &uniq{α} (own_slice Pt); vi ◁ᵥ int_ty usize; vj ◁ᵥ int_ty usize]
        (subst "return" kr (subst "b" vb (subst "i" vi (subst "j" vj get_set_inbox))))
        get_set_inbox_spec.
  Proof.
    rewrite /get_set_inbox. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vb α (own_slice Pt)). }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_unfold_vplace_own_any_instr _ _ _ vb (PUniq α PHole) 0 (slice_ty Pt));
          [by right|solve_typing]).
      tyseq (apply (type_vplace_ofty_to_slice_instr _ _ _ vb (Kb α) Pt); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_unfold_struct_instr _ _ _ vb PL (Kb α)
          (+[u64t; u64t] : typel Pl)); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ vb (Kb α) PHole P0 vi);
          [done|done|by intros|done|done|done|solve_typing]).
      cbn [pctx_plug].
      tyapply (type_newlft [α]). iIntros (β).
      (* &b[i].0, at β; the element i absorbed: the column .0 shared at β *)
      tylet (rewrite -(Kel_box_vptr α); eapply (type_share_place_instr _ _ _ vb (PUniq α (POwn 0 (Kel vi))) β
          (OfTy u64t) u64t); [done|apply lty_sleaf_ofty; solve_typing|simpl; solve_typing..]).
      iIntros (vx); pe_simpl_subst.
      cbn [pctx_plug].
      tyseq (apply (type_vplace_slice_share_absorb_instr _ _ _ vb (Kb α) Kf0 u64t β
          (VariableLength vi)); [done|done|done|right; done|solve_typing..]).
      (* *x *)
      tylet (apply (type_load_shr_ty_copy_instr β u64t); [apply _|solve_typing|solve_typing]).
      iIntros (vy); pe_simpl_subst.
      tyapply typed_body_tctx_incl. { apply tctx_incl_resolve_head. }
      (* end β: unblock the column .0 *)
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { simpl. eapply unblock_tctx_impl; last first.
        { apply unblock_tctx_cons_just.
          apply (unblock_tctx_vplace_slice_comp _ β (Kb α) (SliceLty (Sh β)) (SliceLty P0)).
          - apply scunblk_slice; [done|done|]. rewrite /P0 /=. apply cunblk_struct.
            apply cunblks_cons; [by apply cunblk_shr|]. apply cunblks_cons; [by apply cunblk_leaf|].
            apply cunblks_nil.
          - done.
          - done.
          - cbn. lia.
          - solve_typing.
          - apply unblock_tctx_just. }
        intros π xl xl' H. exact H. }
      (* b[j].0 = y *)
      tyapply typed_body_tctx_incl. { apply (copy_val_tctx_incl u64t). }
      tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ vb (Kb α) PHole P0 vj);
          [done|done|by intros|done|done|done|solve_typing]).
      cbn [pctx_plug].
      tyseq (rewrite -(Kel_box_vexpr α); eapply (type_write_place_instr _ _ _ vb vy (PUniq α (POwn 0 (Kel vj)))
          (OfTy u64t) u64t); [by apply pctx_wty_same|apply resolve_just|solve_typing]).
      cbn [pctx_plug].
      tyseq (apply (type_vplace_slice_unfocus_instr _ _ _ vb (Kb α) PHole P0 (VariableLength vj));
          [done|done|done|done|solve_typing]).
      tyseq (apply (type_giveup_vplace_uniq_instr _ _ _ vb α (OwnPtrLty 0 (SliceLty P0)));
          [solve_typing|simpl; solve_typing|done]).
      ty_jump_ret.
    }
    intros post [b [i [j []]]] mask π. simpl.
    intros (Hi & Hj & Hspec). rewrite /trans_upper /trans_tail /ret_r /=.
    set ii := match eval_path vi with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    set jj := match eval_path vj with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    split; [exact Hi|]. intros Hii [y [w [j' []]]]. cbn. intros (Hy & -> & [= ->]). cbn.
    split; [exact Hj|]. intros Hjj _ fb _ Hfin.
    destruct b as [[[[[lb [[bl bbs] ys]] ξb] db] gb] ib].
    cbn [uniq_bor_current uniq_bor_set_current Datatypes.fst Datatypes.snd] in *.
    apply (f_equal Datatypes.snd) in Hfin. cbn [Datatypes.snd] in Hfin.
    rewrite uniq_bor_future_eq in Hfin.
    rewrite (uniq_prvar_app_irrel _ ((bl, bbs, ys) : ~~ (boxₛ (sliceₛ Pₛ)))) in Hfin.
    destruct (lookup_lt_is_Some_2 ys (Z.to_nat j) Hj) as [p Hp]. destruct p as [p0 [p1 []]].
    have Hn : nth (Z.to_nat j) ys -[0%Z; 0%Z] = -[p0; p1] by apply nth_lookup_Some.
    rewrite Hii in Hy. rewrite Hjj in Hfin. rewrite Hn in Hfin Hspec. cbn [phd ptl] in *.
    rewrite nth_list_insert in Hfin; [|exact Hj]. cbn [phd ptl] in Hfin.
    rewrite list_insert_insert in Hfin. subst y.
    apply Hspec. rewrite uniq_bor_future_eq Hfin.
    apply list_eq=> n. rewrite list_lookup_fmap list_lookup_imap.
    by destruct (_ !! n) as [[x0 [x1 []]]|].
  Qed.
End slice_share_box_col.
