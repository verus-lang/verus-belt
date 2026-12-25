From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit uninit value_ctx own uniq_util place_own place_resolve place_write subtype pcell. From lrust.typing Require Import tyapply.
From lrust.lang Require Import lang notation new_delete.
Set Default Proof Using "Type".

(** * Moves of values that contain cells

Typed moves ([Load] of a place, [Store] of the loaded value) of values that contain
[PCell]s, without [NoCell]: the generic move rules move the cells (GMB instances,
[typing/gmb_cells.v]) with the moved value. A cell is moved out of its box into the second
field of a pair; the pair (whose fancy value is [FVTuple [FVInt 5; FVCell g]]) is moved
into another box; its cell field is moved into a third box, and the contents of the cell
are read back through [PCell::into_inner]. *)

Section pcell_move.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Local Definition cellt := pcell_ty (syn_wlm (intₛ i32)).
  (* The struct of an [i32] and a [PCell<i32>], laid out as the split of [↯{4} 8]
     ([uninit_pair_layout]). *)
  Local Definition UL := uninit_pair_layout 4 4 4.
  Local Definition pairₛ := structₛ UL [intₛ i32; pcellₛ (syn_wlm (intₛ i32))].
  Local Definition pairt := struct_ty UL +[i32t; cellt].
  (* The fields of [q] before its first and its second write, and of the pair; the cell. *)
  Local Definition Ul0 : syn_typel := [uninitₛ 4 4; uninitₛ 4 4].
  Local Definition Ul1 : syn_typel := [intₛ i32; uninitₛ 4 4].
  Local Notation cellₛ := (pcellₛ (syn_wlm (intₛ i32))).
  Local Definition Ul2 : syn_typel := [intₛ i32; cellₛ].

  (*
  ```
  fn pcell_move() -> i32 {
      let (c, Tracked(perm)) = PCell::new(17);  // c: Box<PCell<i32>>
      let mut q: Box<(i32, PCell<i32>)> = Box::new_uninit();
      q.0 = 5;
      q.1 = *c;                                  // move the cell out of c
      let mut r: Box<(i32, PCell<i32>)> = Box::new_uninit();
      *r = *q;                                   // move the pair
      let mut s: Box<PCell<i32>> = Box::new_uninit();
      *s = r.1;                                  // move the cell out of the pair
      *s.into_inner(Tracked(perm))
  }
  ```
  *)
  Definition pcell_move : expr := (
    let: "c" := (Alloc #4 #4) in
    let: "seventeen" := MLit (VInt 17) in
    pe_addr ((PEVal "c") .*{uninitₛ 4 4}) <-{MInt i32} "seventeen";;
    let: "perm" := PCellNew ["c"] in                            (* c: a cell *)
    let: "q" := (Alloc #8 #4) in
    let: "five" := MLit (VInt 5) in
    pe_addr ((PEVal "q") .*{structₛ UL Ul0} .[struct_offset UL Ul0 0]) <-{MInt i32} "five";;  (* q.0 = 5 *)
    let: "v" := !ᵐ{MInt i32} (pe_addr ((PEVal "c") .*{cellₛ})) in                     (* move *c out *)
    pe_addr ((PEVal "q") .*{structₛ UL Ul1} .[struct_offset UL Ul1 1]) <-{MInt i32} "v";;  (* q.1 = v *)
    (#☠;; delete [ #4; #4; "c"]);;                            (* drop c (moved out) *)
    let: "r" := (Alloc #8 #4) in
    let: "pair" := !ᵐ{syn_mty pairₛ} (pe_addr ((PEVal "q") .*{pairₛ})) in             (* move *q out *)
    pe_addr ((PEVal "r") .*{uninitₛ 8 4}) <-{syn_mty pairₛ} "pair";;                        (* *r = pair *)
    (#☠;; delete [ #8; #4; "q"]);;                            (* drop q (moved out) *)
    let: "s" := (Alloc #4 #4) in
    let: "w" := !ᵐ{MInt i32} (pe_addr ((PEVal "r") .*{pairₛ} .[struct_offset UL Ul2 1])) in
                                                          (* move r.1 out *)
    pe_addr ((PEVal "s") .*{uninitₛ 4 4}) <-{MInt i32} "w";;                                (* *s = w *)
    ((#☠;; (#☠;; #☠));; delete [ #8; #4; "r"]);;               (* drop r *)
    let: "b" := PCellIntoInner ["s"; "perm"] in                 (* s.into_inner(perm) *)
    let: "x" := Load Na1Ord (MInt i32) "b" in           (* *b *)
    (#☠;; delete [ #4; #4; "b"]);;                            (* drop b *)
    jump: "return" ["x"])%E.

  Definition ret_z : predl_trans' [intₛ i32] (intₛ i32) := λ post '-[z], post z.

  Lemma pcell_move_type ϝ (k: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 1, +[vhd v ◁ᵥ i32t] } ret_z]
        +[] (subst "return" k pcell_move)
        (λ post '-[], λ mask π, post 17%Z mask π).
  Proof.
    rewrite /pcell_move. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply (type_new_bytes 4 4); [lia|by exists 2%nat|apply int_in_range_isize_small; lia|by apply Nat.Lcm0.mod_divide|]. iIntros (vc). pe_simpl_subst.
      tyapply type_let.
      { apply (type_val_int_instr i32). apply (bool_decide_unpack _); by vm_compute. }
      { solve_typing. } { reflexivity. }
      iIntros (v17). pe_simpl_subst.
      (* *c = 17 *)
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_trans; [apply tctx_incl_swap|]. eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_own_to_oplace. }
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vc v17 (POwn 4 PHole) (OfTy (↯{4} 4)) i32t);
          [by apply pctx_wty_strong|apply uninit_resolve|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl. { apply tctx_oplace_to_own. }
      (* PCell::new *)
      tylet (apply (type_pcell_new_instr 4 i32t)).
      iIntros (vperm). pe_simpl_subst.
      (* q: a box of a pair, uninitialized *)
      tyapply (type_new_bytes 8 4); [lia|by exists 2%nat|apply int_in_range_isize_small; lia|by apply Nat.Lcm0.mod_divide|]. iIntros (vq). pe_simpl_subst.
      tyapply typed_body_tctx_incl.
      { apply (tctx_subtype_own_ty 8 (↯{4} (4 + 4)) (struct_ty UL +[↯{4} 4; ↯{4} 4]%T)
          uninit_split_structₛ).
        apply uninit_plus_struct_1; [by exists 2%nat|apply Nat.divide_refl..]. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]).
        eapply tctx_incl_trans; [apply tctx_own_to_oplace|].
        apply (tctx_unfold_oplace_struct _ _ _ _ UL PHole +[↯{4} 4; ↯{4} 4]%T). }
      (* q.0 = 5 *)
      tyapply type_let.
      { apply (type_val_int_instr i32). apply (bool_decide_unpack _); by vm_compute. }
      { solve_typing. } { reflexivity. }
      iIntros (v5). pe_simpl_subst.
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vq v5 (POwn 8 (PField UL +[] PHole +[OfTy (↯{4} 4)])) (OfTy (↯{4} 4)) i32t);
          [by apply pctx_wty_strong|apply uninit_resolve|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* move *c out: the cell is in transit *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_]). eapply (tctx_incl_frame_r +[_] +[_]).
        apply tctx_own_to_oplace. }
      tylet (apply (type_move_place_instr _ _ _ vc (POwn 4 PHole) cellt); solve_typing).
      iIntros (vv). pe_simpl_subst.
      (* q.1 = v *)
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vq vv (POwn 8 (PField UL +[OfTy i32t] PHole +[])) (OfTy (↯{4} 4)) cellt);
          [by apply pctx_wty_strong|apply uninit_resolve|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* drop c *)
      tyseq (apply (type_drop_oplace_instr _ _ _ vc 4 4 (Moved cellt) (const (const True)));
          [done|done|done|done|apply lty_resolve_just]).
      (* r: a box, uninitialized; move the pair *q into it *)
      tyapply (type_new_bytes 8 4); [lia|by exists 2%nat|apply int_in_range_isize_small; lia|by apply Nat.Lcm0.mod_divide|]. iIntros (vr). pe_simpl_subst.
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_]). eapply (tctx_incl_frame_r +[_] +[_]).
        apply (tctx_fold_oplace_struct _ _ _ _ UL PHole +[i32t; cellt]). }
      tylet (apply (type_move_place_instr _ _ _ vq (POwn 8 PHole) pairt); solve_typing).
      iIntros (vpair). pe_simpl_subst.
      (* *r = pair *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_; _]). eapply (tctx_incl_frame_r +[_] +[_]).
        apply tctx_own_to_oplace. }
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vr vpair (POwn 8 PHole) (OfTy (↯{4} 8)) pairt);
          [by apply pctx_wty_strong|apply uninit_resolve|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* drop q *)
      tyseq (apply (type_drop_oplace_instr _ _ _ vq 8 8 (Moved pairt) (const (const True)));
          [done|done|done|done|apply lty_resolve_just]).
      (* s: a box, uninitialized; move r.1 into it *)
      tyapply (type_new_bytes 4 4); [lia|by exists 2%nat|apply int_in_range_isize_small; lia|by apply Nat.Lcm0.mod_divide|]. iIntros (vs). pe_simpl_subst.
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_]). eapply (tctx_incl_frame_r +[_] +[_]).
        apply (tctx_unfold_oplace_struct _ _ _ _ UL PHole +[i32t; cellt]). }
      tylet (apply (type_move_place_instr _ _ _ vr (POwn 8 (PField UL +[OfTy i32t] PHole +[])) cellt); solve_typing).
      iIntros (vw). pe_simpl_subst.
      (* *s = w *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_; _]). eapply (tctx_incl_frame_r +[_] +[_]).
        apply tctx_own_to_oplace. }
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vs vw (POwn 4 PHole) (OfTy (↯{4} 4)) cellt);
          [by apply pctx_wty_strong|apply uninit_resolve|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* drop r *)
      tyseq (apply (type_drop_oplace_instr _ _ _ vr 8 8 (StructLty UL +[OfTy i32t; Moved cellt])
          (const (const True))); [done|done|done|done|apply lty_resolve_just]).
      (* s.into_inner(perm) *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_oplace_to_own. }
      tylet (apply (type_pcell_into_inner_instr 4 i32t vs vperm)).
      iIntros (vb). pe_simpl_subst.
      (* *b *)
      tyapply type_let.
      { apply (type_load_own_ty_copy_instr 4 i32t vb); [apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vx). pe_simpl_subst.
      (* drop b *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_own_to_oplace. }
      tyseq (apply (type_drop_oplace_instr _ _ _ vb 4 4 (OfTy i32t) (const (const True)));
          [done|done|done|done|apply lty_resolve_just]).
      ty_jump_ret.
    }
    intros post [] mask π Hspec. rewrite /trans_upper /trans_tail /ret_z /=.
    intros. rewrite /trans_lower /=. intros. split; [done|]. auto.
  Qed.
End pcell_move.
