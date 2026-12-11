From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit uninit value_ctx own uniq_util uniq_bor place_own place_puniq place_resolve place_read place_write. From lrust.typing Require Import tyapply.
From lrust.lang Require Import lang notation new_delete.
Set Default Proof Using "Type".

(** * Examples of the place machinery on bytes

The body of [set_snd], on bytes: the argument is a box of
bytes ([own_ty]); the leaves are read and written with typed [Load] and [Store]; the
borrow [&mut x.1] is a MiniRust pointer value ([&uniqb]); it is written as a place rooted
at its value ([type_uniq_to_vplace_instr], [type_write_place_instr]). The body is
stated as a function body ([typed_body], with the return continuation [k]), without the
function type. *)

Section place_own.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  (* [P]: a [repr(C)] struct of two [i32]. *)
  Local Definition Pl : syn_typel := [intₛ i32; intₛ i32].
  Local Definition PL := c_layout [MInt i32; MInt i32].
  Local Definition Pₛ := structₛ PL Pl.
  Local Definition Pt := struct_ty PL +[i32t; i32t].
  (* [B]: a [repr(C)] struct of a box of an [i32] and an [i32]. *)
  Local Definition Bl : syn_typel := [boxₛ (intₛ i32); intₛ i32].
  Local Definition BL := c_layout [MPtr; MInt i32].
  Local Definition Bt := struct_ty BL +[own_ty 4 i32t; i32t].

  (*
  ```
  fn set_snd(mut x: (i32, i32)) -> i32 {
      { let r = &mut x.1; *r = 5; }   // the borrow ends here
      x.0 = 3;
      x.1
  }
  ```
  *)
  Definition set_snd : expr := (
    Newlft;;
    let: "r" := &ᵘ ("x" +ₗ #(struct_off PL Pl 1)) in   (* &mut x.1 *)
    let: "five" := MLit (VInt 5) in
    Skip;;                                                (* r as a place *)
    "r" <-{MInt i32} "five";;                        (* *r = 5 *)
    Skip;;                                                (* resolve r *)
    Endlft;;                                              (* unblock x.1 *)
    let: "three" := MLit (VInt 3) in
    ("x" +ₗ #(struct_off PL Pl 0)) <-{MInt i32} "three";;  (* x.0 = 3 *)
    let: "v" := !ᶜ{MInt i32} ("x" +ₗ #(struct_off PL Pl 1)) in  (* x.1 *)
    ((#☠;; (#☠;; #☠));; delete [ #8; #4; "x"]);;        (* drop x *)
    jump: "return" ["v"])%E.

  Definition ret_z : predl_trans' [intₛ i32] (intₛ i32) := λ post '-[z], post z.

  Lemma set_snd_type ϝ (k vx: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 1, +[vhd v ◁ᵥ i32t] } ret_z]
        +[vx ◁ᵥ own_ty 8 Pt]
        (subst "return" k (subst "x" vx set_snd))
        (λ post '-[_], λ mask π, post 5%Z mask π).
  Proof.
    rewrite /set_snd. simpl_subst.
    tyapply typed_body_impl; last first. {
      (* x as an owned place, unfolded *)
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_trans; [apply tctx_own_to_oplace|].
        apply (tctx_unfold_oplace_struct _ _ _ _ PL PHole +[i32t; i32t]). }
      tyapply (type_newlft []). iIntros (β).
      (* &mut x.1 *)
      tyapply type_let.
      { eapply (type_borrow_place_instr _ _ _ vx (POwn _ (PField PL +[OfTy i32t] PHole +[])) β i32t);
          [done|solve_typing..]. }
      { solve_typing. } { reflexivity. }
      iIntros (vr). simpl_subst.
      (* write through the borrow, as a place; resolve it *)
      tyapply type_let.
      { apply (type_val_int_instr i32). apply (bool_decide_unpack _); by vm_compute. }
      { solve_typing. } { reflexivity. }
      iIntros (v5). simpl_subst.
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vr β i32t). }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vr v5 (PUniq β PHole) (OfTy i32t) i32t);
          [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_vplace_to_uniq. }
      tyapply type_seq. { apply (type_resolve_val_instr vr (&uniq{β} i32t)). apply uniq_bor.uniq_resolve. solve_typing. }
      { solve_typing. } { reflexivity. }
      (* end β: unblock x.1 *)
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { apply (unblock_tctx_oplace _ _ _ (PField PL +[OfTy i32t] PHole +[]) i32t); [solve_typing|].
        apply unblock_tctx_nil. }
      (* x.0 = 3 *)
      tyapply type_let.
      { apply (type_val_int_instr i32). apply (bool_decide_unpack _); by vm_compute. }
      { solve_typing. } { reflexivity. }
      iIntros (v3). simpl_subst.
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vx v3 (POwn 8 (PField PL +[] PHole +[OfTy i32t])) (OfTy i32t) i32t);
          [by apply pctx_wty_same|apply resolve_just|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* x.1 *)
      tyapply type_let.
      { apply (type_read_place_instr _ _ _ vx (POwn 8 (PField PL +[OfTy i32t] PHole +[])) (OfTy i32t) i32t
          static); [by constructor|apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vv). simpl_subst.
      (* drop x *)
      tyapply type_seq.
      { apply (type_drop_oplace_instr _ _ _ vx 8 8 (StructLty PL +[OfTy i32t; OfTy i32t])
          (const (const True))); [done|done|done|done|apply lty_resolve_just]. }
      { solve_typing. } { reflexivity. }
      (* return x.1 *)
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [[lx [a [b []]]] []] mask π Hspec. rewrite /trans_upper /trans_tail /ret_z /=.
    intros [[[[[l1 w1] ζi] d1] g1] idx1] Hc1 _ fb Hfb d g idx Hres
      [[[lx' [a' [b' []]]] ζm'] []] (_ & _ & Hfin & _) _ fb' Hfb' _.
    simpl in Hc1, Hres, Hfin |- *. subst w1.
    rewrite Hfin /oplace_blk_fin /= (uniq_util.uniq_prvar_app_irrel b 5%Z ζi π) Hres. apply Hspec.
  Qed.
  (*
  ```
  fn box_pair(mut b: Box<(Box<i32>, i32)>) -> Box<(Box<i32>, i32)> {
      { let r = &mut *b.0; *r = 7; }   // the borrow ends here
      let c = b.0;                     // move out: b.0 is uninitialized
      b.0 = c;                         // re-assign
      b
  }
  ```

  The body of [box_pair] (borrowing [&mut *b.0], through a double dereference), on bytes: the
  inner box is unfolded in place
  ([tctx_unfold_oplace_own]) and its pointee borrowed through it (the path
  [PField BL +[] (POwn 4 PHole) +[_]] loads the address of the inner box); the move out of [b.0] is
  a typed [Load] of [MPtr] ([!ᵐ{MPtr}], [type_move_place_instr]), which leaves the moved-out leaf
  [Moved (own_ty 4 i32t)]; the re-assignment a typed [Store], which re-initializes it
  ([pctx_wty_moved]). *)
  Definition box_pair : expr := (
    Newlft;;
    let: "r" := &ᵘ (Load Na1Ord MPtr ("b" +ₗ #(struct_off BL Bl 0))) in  (* &mut *( *b).0 *)
    let: "seven" := MLit (VInt 7) in
    Skip;;                                                (* r as a place *)
    "r" <-{MInt i32} "seven";;                       (* *r = 7 *)
    Skip;;                                                (* resolve r *)
    Endlft;;                                              (* unblock *( *b).0 *)
    let: "c" := !ᵐ{MPtr} ("b" +ₗ #(struct_off BL Bl 0)) in  (* move ( *b).0 out *)
    ("b" +ₗ #(struct_off BL Bl 0)) <-{MPtr} "c";;         (* re-assign ( *b).0 *)
    jump: "return" ["b"])%E.

  Local Definition box_pairₛ := (boxₛ (structₛ BL Bl))%ST.

  Definition ret_box_pair : predl_trans' [box_pairₛ] box_pairₛ := λ post '-[r], post r.

  Lemma box_pair_type ϝ (k vb: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ own_ty (struct_size BL Bl) Bt] }
          ret_box_pair]
        +[vb ◁ᵥ own_ty (struct_size BL Bl) Bt]
        (subst "return" k (subst "b" vb box_pair))
        (λ post '-[((l, _), ((lb, _), _) -:: w)], λ mask π,
          (∀ fbi fb, post ((l, fb), ((lb, fbi), 7%Z) -:: w) mask π)%type).
  Proof.
    rewrite /box_pair. simpl_subst.
    tyapply typed_body_impl; last first. {
      (* the pointee of b as an owned place, unfolded, with the inner box unfolded *)
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_trans; [apply tctx_own_to_oplace|].
        eapply tctx_incl_trans; [apply (tctx_unfold_oplace_struct _ _ _ _ BL PHole +[own_ty 4 i32t; i32t])|].
        apply (tctx_unfold_oplace_own _ _ _ _ (PField BL +[] PHole +[OfTy i32t]) 4 i32t); [by left|done]. }
      tyapply (type_newlft []). iIntros (β).
      (* &mut *( *b).0 *)
      tyapply type_let.
      { eapply (type_borrow_place_instr _ _ _ vb (POwn _ (PField BL +[] (POwn 4 PHole) +[OfTy i32t])) β i32t);
          [done|solve_typing..]. }
      { solve_typing. } { reflexivity. }
      iIntros (vr). simpl_subst.
      (* write through the borrow, as a place; resolve it *)
      tyapply type_let.
      { apply (type_val_int_instr i32). apply (bool_decide_unpack _); by vm_compute. }
      { solve_typing. } { reflexivity. }
      iIntros (v7). simpl_subst.
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vr β i32t). }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vr v7 (PUniq β PHole) (OfTy i32t) i32t);
          [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_vplace_to_uniq. }
      tyapply type_seq. { apply (type_resolve_val_instr vr (&uniq{β} i32t)). apply uniq_bor.uniq_resolve. solve_typing. }
      { solve_typing. } { reflexivity. }
      (* end β: unblock *( *b).0 *)
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { apply (unblock_tctx_oplace _ _ _ (PField BL +[] (POwn 4 PHole) +[OfTy i32t]) i32t); [solve_typing|].
        apply unblock_tctx_nil. }
      (* fold the inner box back; move ( *b).0 out *)
      tyapply typed_body_tctx_incl.
      { apply (tctx_fold_oplace_own _ _ _ _ (PField BL +[] PHole +[OfTy i32t]) 4 i32t). }
      tyapply type_let.
      { apply (type_move_place_instr _ _ _ vb (POwn (struct_size BL Bl) (PField BL +[] PHole +[OfTy i32t]))
          (own_ty 4 i32t)). }
      { solve_typing. } { reflexivity. }
      iIntros (vc). simpl_subst.
      (* re-assign ( *b).0 *)
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vb vc (POwn (struct_size BL Bl) (PField BL +[] PHole +[OfTy i32t]))
          (Moved (own_ty 4 i32t)) (own_ty 4 i32t));
          [by apply pctx_wty_moved|apply lty_wres_moved|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* fold back, return b *)
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_trans; [apply (tctx_fold_oplace_struct _ _ _ _ BL PHole +[own_ty 4 i32t; i32t])|].
        apply tctx_oplace_to_own. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [[[l bs] [[[lb bsi] v0] w]] []] mask π Hspec. rewrite /trans_upper /trans_tail /=.
    intros [[[[[l1 w1] ζi] d1] g1] idx1] Hc1 _ fb1 _ d g idx Hres
      [[[[l' bs'] [[[lb' bsi'] v'] w']] ζm'] []] (Hx & _ & Hfin & _) _ fb _.
    simpl in Hc1, Hres, Hx, Hfin |- *. subst w1. rewrite /pctx_wset /= in Hx. injection Hx as -> -> -> -> ->.
    rewrite Hfin /oplace_blk_fin /= (uniq_util.uniq_prvar_app_irrel v0 7%Z ζi π) Hres. apply Hspec.
  Qed.
End place_own.
