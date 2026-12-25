From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit uninit value_ctx own array place_own
  place_write place_memcpy place_resolve.
From lrust.typing Require Import tyapply.
From lrust.lang Require Import lang notation new_delete.
Set Default Proof Using "Type".

(** * Reassigning an array after a pattern move ([design_docs/two-phase-p-design.md] §6)

An array [[T; n]] is a struct ([array_ty n ty], [typing/array.v]): its unfolded place is a
[StructLty] ([tctx_unfold_oplace_array]), so after its elements are moved out (or kept) the whole
array is overwritten by [type_write_place_instr] at [pctx_wty_keep] ([lty_forget] holds of a struct
of moved-out and unblocked leaves), with a new array value built by [type_mk_struct_val_instr].
[String] is modelled by [Box<i32>], [String::new()] by a box given as an argument.
- [g5] (`let [a, _] = arr; arr = [a, String::new()]; arr`, [arr: [String; 2]]): element 0
  moved out, element 1 dropped (the MIR's `drop(arr[1..2])`, translated as the drop of the
  element), the whole array written.
- [g5_leak]: the same without the drop: the old element 1 is forgotten (leaked) by the write.
- [g5e] (`let [a, rest @ ..] = arr; drop(rest); arr = [a, String::new(), String::new()]; arr`,
  [arr: [String; 3]]), in the translated form: the by-value subslice pattern `rest @ ..` is
  translated element by element (the elements moved out of [arr]) and `drop(rest)` as the
  drops of its elements. *)

Section g5.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Notation i32ₛ := (intₛ i32).
  Local Definition boxt := own_ty 4 i32t.
  Local Definition bxₛ := boxₛ i32ₛ.
  Local Definition Bt := array_ty 2 boxt.
  Local Definition Bₛ := arrayₛ 2 bxₛ.

  Definition g5 : expr := (
    let: "a" := !ᵐ{syn_mty bxₛ} (pe_addr ((PEAt "x") .[array_offset 2 bxₛ 0])) in      (* let [a, _] = arr: move arr[0] *)
    let: "b" := !ᵐ{syn_mty bxₛ} (pe_addr ((PEAt "x") .[array_offset 2 bxₛ 1])) in      (* drop(arr[1..2]): arr[1] ... *)
    (#☠;; delete [ #4; #4; "b"]);;                              (* ... dropped *)
    let: "v" := MkTuple ["a"; "y"] in                           (* [a, String::new()] *)
    pe_addr (PEAt "x") <-{ty_mty Bt} "v";;                                (* arr = [..] *)
    jump: "return" ["x"])%E.

  Definition ret_barr : predl_trans' [boxₛ Bₛ] (boxₛ Bₛ) := λ post '-[r], post r.

  Lemma g5_type ϝ (k vx vy: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ own_ty (syn_bsize Bₛ) Bt] } ret_barr]
        +[vx ◁ᵥ own_ty (syn_bsize Bₛ) Bt; vy ◁ᵥ boxt]
        (subst "return" k (subst "x" vx (subst "y" vy g5)))
        (λ post '-[((l, _), -[b0; _]); b], λ mask π, (∀ fb, post ((l, fb), -[b0; b]) mask π)%type).
  Proof.
    rewrite /g5. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]).
        eapply tctx_incl_trans; [apply tctx_own_to_oplace|].
        apply (tctx_unfold_oplace_array _ _ _ _ 2 PHole boxt). }
      simpl.
      tylet (apply (type_move_place_instr _ _ _ vx
          (PLocal (syn_bsize Bₛ) (PFieldIndex 2 bxₛ +[] PHole +[OfTy boxt])) boxt); solve_typing).
      iIntros (va). pe_simpl_subst.
      tylet (apply (type_move_place_instr _ _ _ vx
          (PLocal (syn_bsize Bₛ) (PFieldIndex 2 bxₛ +[Moved boxt] PHole +[])) boxt); solve_typing).
      iIntros (vb). pe_simpl_subst.
      (* drop the moved-out element 1 *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] _ +[_; _; _]). apply tctx_own_to_oplace. }
      tyseq (apply (type_drop_oplace_instr _ _ _ vb 4 4 (OfTy i32t) (const (const True)));
          [done|done|done|done|apply lty_resolve_just]).
      (* [a, String::new()] *)
      tylet (by apply (type_mk_struct_val_instr (array_lay 2 bxₛ) +[boxt; boxt] -[(va: path); (vy: path)])).
      iIntros (vv). pe_simpl_subst.
      (* arr = [..]: the whole array place, both elements moved out, overwritten *)
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vx vv (PLocal (syn_bsize Bₛ) PHole)
          (ArrayFieldsLty 2 bxₛ +[Moved boxt; Moved boxt])
          (lty_fold (ArrayFieldsLty 2 bxₛ +[Moved boxt; Moved boxt])) _ _ (λ _ _, True));
          [eapply pctx_wty_keep; [done|cbn; tauto]|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl. { apply tctx_oplace_to_own. }
      ty_jump_ret.
    }
    intros post [[[l bs] [b0 [b1 []]]] [b []]] mask π Hspec.
    rewrite /trans_upper /trans_tail /trans_lower /ret_barr /=. intros _ _ fb _. apply Hspec.
  Qed.

  Definition g5_leak : expr := (
    let: "a" := !ᵐ{syn_mty bxₛ} (pe_addr ((PEAt "x") .[array_offset 2 bxₛ 0])) in      (* move arr[0] *)
    let: "v" := MkTuple ["a"; "y"] in                           (* [a, String::new()] *)
    pe_addr (PEAt "x") <-{ty_mty Bt} "v";;                                (* arr = [..]: arr[1] leaked *)
    jump: "return" ["x"])%E.

  Lemma g5_leak_type ϝ (k vx vy: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ own_ty (syn_bsize Bₛ) Bt] } ret_barr]
        +[vx ◁ᵥ own_ty (syn_bsize Bₛ) Bt; vy ◁ᵥ boxt]
        (subst "return" k (subst "x" vx (subst "y" vy g5_leak)))
        (λ post '-[((l, _), -[b0; _]); b], λ mask π, (∀ fb, post ((l, fb), -[b0; b]) mask π)%type).
  Proof.
    rewrite /g5_leak. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]).
        eapply tctx_incl_trans; [apply tctx_own_to_oplace|].
        apply (tctx_unfold_oplace_array _ _ _ _ 2 PHole boxt). }
      simpl.
      tylet (apply (type_move_place_instr _ _ _ vx
          (PLocal (syn_bsize Bₛ) (PFieldIndex 2 bxₛ +[] PHole +[OfTy boxt])) boxt); solve_typing).
      iIntros (va). pe_simpl_subst.
      tylet (by apply (type_mk_struct_val_instr (array_lay 2 bxₛ) +[boxt; boxt] -[(va: path); (vy: path)])).
      iIntros (vv). pe_simpl_subst.
      (* the old element 1 is forgotten: [lty_forget] holds of an unblocked leaf *)
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vx vv (PLocal (syn_bsize Bₛ) PHole)
          (ArrayFieldsLty 2 bxₛ +[Moved boxt; OfTy boxt])
          (lty_fold (ArrayFieldsLty 2 bxₛ +[Moved boxt; OfTy boxt])) _ _ (λ _ _, True));
          [eapply pctx_wty_keep; [done|cbn; tauto]|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl. { apply tctx_oplace_to_own. }
      ty_jump_ret.
    }
    intros post [[[l bs] [b0 [b1 []]]] [b []]] mask π Hspec.
    rewrite /trans_upper /trans_tail /trans_lower /ret_barr /=. intros _ fb _. apply Hspec.
  Qed.

  Local Definition Ct := array_ty 3 boxt.
  Local Definition Cₛ := arrayₛ 3 bxₛ.

  Definition g5e : expr := (
    let: "a" := !ᵐ{syn_mty bxₛ} (pe_addr ((PEAt "x") .[array_offset 3 bxₛ 0])) in      (* let [a, rest @ ..] = arr: arr[0] *)
    let: "b" := !ᵐ{syn_mty bxₛ} (pe_addr ((PEAt "x") .[array_offset 3 bxₛ 1])) in      (* rest = [arr[1], arr[2]] *)
    let: "c" := !ᵐ{syn_mty bxₛ} (pe_addr ((PEAt "x") .[array_offset 3 bxₛ 2])) in
    (#☠;; delete [ #4; #4; "b"]);;                              (* drop(rest): its elements *)
    (#☠;; delete [ #4; #4; "c"]);;
    let: "v" := MkTuple ["a"; "y"; "z"] in                      (* [a, String::new(), String::new()] *)
    pe_addr (PEAt "x") <-{ty_mty Ct} "v";;                                (* arr = [..] *)
    jump: "return" ["x"])%E.

  Definition ret_carr : predl_trans' [boxₛ Cₛ] (boxₛ Cₛ) := λ post '-[r], post r.

  Lemma g5e_type ϝ (k vx vy vz: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ own_ty (syn_bsize Cₛ) Ct] } ret_carr]
        +[vx ◁ᵥ own_ty (syn_bsize Cₛ) Ct; vy ◁ᵥ boxt; vz ◁ᵥ boxt]
        (subst "return" k (subst "x" vx (subst "y" vy (subst "z" vz g5e))))
        (λ post '-[((l, _), -[b0; _; _]); b; c], λ mask π,
          (∀ fb, post ((l, fb), -[b0; b; c]) mask π)%type).
  Proof.
    rewrite /g5e. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]).
        eapply tctx_incl_trans; [apply tctx_own_to_oplace|].
        apply (tctx_unfold_oplace_array _ _ _ _ 3 PHole boxt). }
      simpl.
      tylet (apply (type_move_place_instr _ _ _ vx
          (PLocal (syn_bsize Cₛ) (PFieldIndex 3 bxₛ +[] PHole +[OfTy boxt; OfTy boxt])) boxt); solve_typing).
      iIntros (va). pe_simpl_subst.
      tylet (apply (type_move_place_instr _ _ _ vx
          (PLocal (syn_bsize Cₛ) (PFieldIndex 3 bxₛ +[Moved boxt] PHole +[OfTy boxt])) boxt); solve_typing).
      iIntros (vb). pe_simpl_subst.
      tylet (apply (type_move_place_instr _ _ _ vx
          (PLocal (syn_bsize Cₛ) (PFieldIndex 3 bxₛ +[Moved boxt; Moved boxt] PHole +[])) boxt); solve_typing).
      iIntros (vc). pe_simpl_subst.
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_; _]). eapply (tctx_incl_frame_r +[_] +[_]).
        apply tctx_own_to_oplace. }
      tyseq (apply (type_drop_oplace_instr _ _ _ vb 4 4 (OfTy i32t) (const (const True)));
          [done|done|done|done|apply lty_resolve_just]).
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_own_to_oplace. }
      tyseq (apply (type_drop_oplace_instr _ _ _ vc 4 4 (OfTy i32t) (const (const True)));
          [done|done|done|done|apply lty_resolve_just]).
      tylet (by apply (type_mk_struct_val_instr (array_lay 3 bxₛ) +[boxt; boxt; boxt]
        -[(va: path); (vy: path); (vz: path)])).
      iIntros (vv). pe_simpl_subst.
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vx vv (PLocal (syn_bsize Cₛ) PHole)
          (ArrayFieldsLty 3 bxₛ +[Moved boxt; Moved boxt; Moved boxt])
          (lty_fold (ArrayFieldsLty 3 bxₛ +[Moved boxt; Moved boxt; Moved boxt])) _ _ (λ _ _, True));
          [eapply pctx_wty_keep; [done|cbn; tauto]|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl. { apply tctx_oplace_to_own. }
      ty_jump_ret.
    }
    intros post [[[l bs] [b0 [b1 [b2 []]]]] [b [c []]]] mask π Hspec.
    rewrite /trans_upper /trans_tail /trans_lower /ret_carr /=. intros _ _ _ fb _. apply Hspec.
  Qed.
End g5.
