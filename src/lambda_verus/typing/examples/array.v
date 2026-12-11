From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit uninit value_ctx own shr_bor uniq_util uniq_bor array place_own place_puniq place_resolve place_read place_write place_share place_shr place_memcpy. From lrust.typing Require Import tyapply.
From lrust.typing Require Import place_fat.
From lrust.lang Require Import lang notation new_delete.
Set Default Proof Using "Type".

(** * Arrays (constant indices)

An array [[T; n]] is [array_ty n ty] ([typing/array.v]): a struct of [n] elements at the
offsets [i * stride] ([array_off n 𝔄 i], [array_off_eq]). An owned array is unfolded into an
array place ([tctx_unfold_oplace_array]), whose element [i] is reached by the zipper step
[PFieldIndex n 𝔄 lb PHole la] with [i] elements in [lb]; programs address it with
[+ₗ #(array_off n 𝔄 i)]. The unified place rules work through it unchanged. *)

Section array.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Notation i32ₛ := (intₛ i32).
  (* [[i32; 3]]: 12 bytes, alignment 4. *)
  Local Definition At := array_ty 3 i32t.
  Local Definition Aₛ := arrayₛ 3 i32ₛ.

  Lemma At_size : syn_bsize Aₛ = 12%nat.
  Proof. done. Qed.

  Lemma At_off i : (i < 3)%nat → array_off 3 i32ₛ i = (i * 4)%nat.
  Proof. apply array_off_eq. Qed.

  (*
  ```
  fn arr_ops(mut x: Box<[i32; 3]>) -> Box<[i32; 3]> {
      x[1] = 5;                          // write element 1
      let v = x[1];                      // read it back
      { let r = &mut x[2]; *r = v; }     // borrow element 2 mutably, write through the borrow
      let w = { let s = &x[0]; *s };     // share element 0, read through the reference
      x[1] = w;
      x
  }
  ```
  *)
  Definition arr_ops : expr := (
    let: "five" := MLit (VInt 5) in
    ("x" +ₗ #(array_off 3 i32ₛ 1)) <-{MInt i32} "five";;           (* x[1] = 5 *)
    let: "v" := !ᶜ{MInt i32} ("x" +ₗ #(array_off 3 i32ₛ 1)) in      (* let v = x[1] *)
    Newlft;;
    let: "r" := &ᵘ ("x" +ₗ #(array_off 3 i32ₛ 2)) in                (* &mut x[2] *)
    Skip;;                                                          (* r as a place *)
    "r" <-{MInt i32} "v";;                                          (* *r = v *)
    Skip;;                                                          (* resolve r *)
    Endlft;;                                                        (* unblock x[2] *)
    Newlft;;
    let: "s" := &ˢ ("x" +ₗ #(array_off 3 i32ₛ 0)) in                (* &x[0] *)
    let: "w" := Load Na1Ord (MInt i32) "s" in                       (* *s *)
    Endlft;;                                                        (* unblock x[0] *)
    ("x" +ₗ #(array_off 3 i32ₛ 1)) <-{MInt i32} "w";;               (* x[1] = w *)
    jump: "return" ["x"])%E.

  Definition ret_arr : predl_trans' [boxₛ Aₛ] (boxₛ Aₛ) := λ post '-[r], post r.

  Lemma arr_ops_type ϝ (k vx: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 1, +[vhd v ◁ᵥ own_ty 12 At] } ret_arr]
        +[vx ◁ᵥ own_ty 12 At]
        (subst "return" k (subst "x" vx arr_ops))
        (λ post '-[((l, _), -[a0; _; _])], λ mask π, (∀ fb, post ((l, fb), -[a0; a0; 5%Z]) mask π)%type).
  Proof.
    rewrite /arr_ops. simpl_subst.
    tyapply typed_body_impl; last first. {
      (* x as an owned place, unfolded *)
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_trans; [apply tctx_own_to_oplace|].
        apply (tctx_unfold_oplace_array _ _ _ _ 3 PHole i32t). }
      simpl.
      (* x[1] = 5 *)
      tyapply type_let.
      { apply (type_val_int_instr i32). apply (bool_decide_unpack _); by vm_compute. }
      { solve_typing. } { reflexivity. }
      iIntros (v5). simpl_subst.
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vx v5
          (POwn 12 (PFieldIndex 3 i32ₛ +[OfTy i32t] PHole +[OfTy i32t])) (OfTy i32t) i32t);
          [by apply pctx_wty_same|apply resolve_just|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* let v = x[1] *)
      tyapply type_let.
      { apply (type_read_place_instr _ _ _ vx
          (POwn 12 (PFieldIndex 3 i32ₛ +[OfTy i32t] PHole +[OfTy i32t])) (OfTy i32t) i32t static);
          [by constructor|apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vv). simpl_subst.
      (* &mut x[2] *)
      tyapply (type_newlft []). iIntros (β).
      tyapply type_let.
      { eapply (type_borrow_place_instr _ _ _ vx
          (POwn _ (PFieldIndex 3 i32ₛ +[OfTy i32t; OfTy i32t] PHole +[])) β i32t); [done|solve_typing..]. }
      { solve_typing. } { reflexivity. }
      iIntros (vr). simpl_subst.
      (* *r = v, as a place; resolve r *)
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vr β i32t). }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vr vv (PUniq β PHole) (OfTy i32t) i32t);
          [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_vplace_to_uniq. }
      tyapply type_seq. { apply (type_resolve_val_instr vr (&uniq{β} i32t)). apply uniq_bor.uniq_resolve. solve_typing. }
      { solve_typing. } { reflexivity. }
      (* end β: unblock x[2] *)
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { apply (unblock_tctx_oplace _ _ _ (PFieldIndex 3 i32ₛ +[OfTy i32t; OfTy i32t] PHole +[]) i32t);
          [solve_typing|]. apply unblock_tctx_nil. }
      (* &x[0], read through it *)
      tyapply (type_newlft []). iIntros (κ).
      tyapply type_let.
      { eapply (type_share_place_instr _ _ _ vx
          (POwn 12 (PFieldIndex 3 i32ₛ +[] PHole +[OfTy i32t; OfTy i32t])) κ (OfTy i32t) i32t);
          [done|apply lty_sleaf_ofty; solve_typing|simpl; solve_typing..]. }
      { solve_typing. } { reflexivity. }
      iIntros (vs). simpl_subst.
      tyapply type_let.
      { apply (type_load_shr_ty_copy_instr κ i32t); [apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vw). simpl_subst.
      tyapply typed_body_tctx_incl. { apply tctx_incl_resolve_head. }
      (* end κ: unblock x[0] *)
      tyapply (type_endlft _ _ _ _ κ).
      { solve_typing. }
      { apply unblock_tctx_cons_just.
        apply (unblock_tctx_oplace_shr _ _ _ (PFieldIndex 3 i32ₛ +[] PHole +[OfTy i32t; OfTy i32t]) i32t).
        apply unblock_tctx_nil. }
      (* x[1] = w *)
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vx vw
          (POwn 12 (PFieldIndex 3 i32ₛ +[OfTy i32t] PHole +[OfTy i32t])) (OfTy i32t) i32t);
          [by apply pctx_wty_same|apply resolve_just|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* fold back, return x *)
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_trans; [apply (tctx_fold_oplace_array _ _ _ _ 3 PHole i32t)|].
        apply tctx_oplace_to_own. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [[[l bs] [a0 [a1 [a2 []]]]] []] mask π Hspec.
    rewrite /trans_upper /trans_tail /ret_arr /=.
    intros _ fb0 _ [[[[[l1 w1] ζi] d1] g1] idx1] Hc1 _ fb1 _ d g idx Hres [[[[l' bs'] xs'] ζm'] []] (Hx & _ & Hfin & _).
    simpl in *. intros [w [c []]] (Hw & Hc & _) _ fb _. subst.
    destruct xs' as [x0 [x1 [x2 []]]]. simpl in *. rewrite /pctx_wset /= in Hx. injection Hx as -> -> -> ->.
    rewrite Hfin /oplace_blk_fin /= (uniq_util.uniq_prvar_app_irrel (𝔄:=i32ₛ) a2 5%Z ζi π) Hres. apply Hspec.
  Qed.
  (* [[Box<i32>; 2]]: [2 * PTR_SIZE] bytes. *)
  Local Definition boxt := own_ty 4 i32t.
  Local Definition bxₛ := boxₛ i32ₛ.
  Local Definition Bt := array_ty 2 boxt.
  Local Definition Bₛ := arrayₛ 2 bxₛ.

  (*
  ```
  fn replace_first(mut x: Box<[Box<i32>; 2]>, y: Box<i32>) -> Box<[Box<i32>; 2]> {
      let z = x[0];   // move element 0 out: x[0] is moved-out
      x[0] = y;       // re-initialize it
      drop(z);
      x
  }
  ```
  *)
  Definition replace_first : expr := (
    let: "z" := !ᵐ{MPtr} ("x" +ₗ #(array_off 2 bxₛ 0)) in    (* move x[0] out *)
    ("x" +ₗ #(array_off 2 bxₛ 0)) <-{MPtr} "y";;               (* x[0] = y *)
    (#☠;; delete [ #4; #4; "z"]);;                              (* drop z: a box of i32 *)
    jump: "return" ["x"])%E.

  Definition ret_barr : predl_trans' [boxₛ Bₛ] (boxₛ Bₛ) := λ post '-[r], post r.

  Lemma replace_first_type ϝ (k vx vy: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ own_ty (syn_bsize Bₛ) Bt] } ret_barr]
        +[vx ◁ᵥ own_ty (syn_bsize Bₛ) Bt; vy ◁ᵥ boxt]
        (subst "return" k (subst "x" vx (subst "y" vy replace_first)))
        (λ post '-[((l, _), -[_; b1]); b], λ mask π, (∀ fb, post ((l, fb), -[b; b1]) mask π)%type).
  Proof.
    rewrite /replace_first. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]).
        eapply tctx_incl_trans; [apply tctx_own_to_oplace|].
        apply (tctx_unfold_oplace_array _ _ _ _ 2 PHole boxt). }
      simpl.
      (* move x[0] out *)
      tyapply type_let.
      { apply (type_move_place_instr _ _ _ vx
          (POwn (syn_bsize Bₛ) (PFieldIndex 2 bxₛ +[] PHole +[OfTy boxt])) boxt). }
      { solve_typing. } { reflexivity. }
      iIntros (vz). simpl_subst.
      (* x[0] = y *)
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vx vy
          (POwn (syn_bsize Bₛ) (PFieldIndex 2 bxₛ +[] PHole +[OfTy boxt])) (Moved boxt) boxt);
          [by apply pctx_wty_moved|apply lty_wres_moved|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* drop z *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_]). apply tctx_own_to_oplace. }
      tyapply type_seq.
      { apply (type_drop_oplace_instr _ _ _ vz 4 4 (OfTy i32t) (const (const True)));
          [done|done|done|done|apply lty_resolve_just]. }
      { solve_typing. } { reflexivity. }
      (* fold back, return x *)
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_trans; [apply (tctx_fold_oplace_array _ _ _ _ 2 PHole boxt)|].
        apply tctx_oplace_to_own. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [[[l bs] [b0 [b1 []]]] [b []]] mask π Hspec.
    rewrite /trans_upper /trans_tail /trans_lower /ret_barr /=. intros _ fb _ _. apply Hspec.
  Qed.

  (* [S]: a [repr(C)] struct of an [i32] and an [[i32; 2]] (offsets 0 and 4, 12 bytes). *)
  Local Definition Sl : syn_typel := [i32ₛ; arrayₛ 2 i32ₛ].
  Local Definition SL := c_layout [MInt i32; array_mty (MInt i32) 2].
  Local Definition St := struct_ty SL +[i32t; array_ty 2 i32t].
  Local Definition Sₛ := structₛ SL Sl.

  Lemma St_size : syn_bsize Sₛ = 12%nat.
  Proof. by vm_compute. Qed.

  (*
  ```
  #[repr(C)] struct S { a: i32, b: [i32; 2] }
  fn set_inner(mut s: Box<S>) -> Box<S> { s.b[1] = 3; s.b[0] = s.a; s }
  ```
  *)
  Definition set_inner : expr := (
    let: "three" := MLit (VInt 3) in
    (("s" +ₗ #(struct_off SL Sl 1)) +ₗ #(array_off 2 i32ₛ 1)) <-{MInt i32} "three";;   (* s.b[1] = 3 *)
    let: "a" := !ᶜ{MInt i32} ("s" +ₗ #(struct_off SL Sl 0)) in                     (* s.a *)
    (("s" +ₗ #(struct_off SL Sl 1)) +ₗ #(array_off 2 i32ₛ 0)) <-{MInt i32} "a";;      (* s.b[0] = s.a *)
    jump: "return" ["s"])%E.

  Definition ret_s : predl_trans' [boxₛ Sₛ] (boxₛ Sₛ) := λ post '-[r], post r.

  Lemma set_inner_type ϝ (k vs: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 1, +[vhd v ◁ᵥ own_ty 12 St] } ret_s]
        +[vs ◁ᵥ own_ty 12 St]
        (subst "return" k (subst "s" vs set_inner))
        (λ post '-[((l, _), -[a; _])], λ mask π, (∀ fb, post ((l, fb), -[a; -[a; 3%Z]]) mask π)%type).
  Proof.
    rewrite /set_inner. simpl_subst.
    tyapply typed_body_impl; last first. {
      (* s as an owned place: the struct unfolded, then its array field *)
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_trans; [apply tctx_own_to_oplace|].
        eapply tctx_incl_trans; [apply (tctx_unfold_oplace_struct _ _ _ _ SL PHole +[i32t; array_ty 2 i32t])|].
        apply (tctx_unfold_oplace_array _ _ _ _ 2 (PField SL +[OfTy i32t] PHole +[]) i32t). }
      simpl.
      (* s.b[1] = 3 *)
      tyapply type_let.
      { apply (type_val_int_instr i32). apply (bool_decide_unpack _); by vm_compute. }
      { solve_typing. } { reflexivity. }
      iIntros (v3). simpl_subst.
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vs v3
          (POwn 12 (PField SL +[OfTy i32t] (PFieldIndex 2 i32ₛ +[OfTy i32t] PHole +[]) +[])) (OfTy i32t) i32t);
          [by apply pctx_wty_same|apply resolve_just|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* s.a *)
      tyapply type_let.
      { apply (type_read_place_instr _ _ _ vs
          (POwn 12 (PField SL +[] PHole +[StructLty (array_lay 2 i32ₛ) +[OfTy i32t; OfTy i32t]]))
          (OfTy i32t) i32t static); [by constructor|apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (va). simpl_subst.
      (* s.b[0] = s.a *)
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vs va
          (POwn 12 (PField SL +[OfTy i32t] (PFieldIndex 2 i32ₛ +[] PHole +[OfTy i32t]) +[])) (OfTy i32t) i32t);
          [by apply pctx_wty_same|apply resolve_just|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* fold back, return s *)
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_trans; [apply (tctx_fold_oplace_array _ _ _ _ 2 (PField SL +[OfTy i32t] PHole +[]) i32t)|].
        eapply tctx_incl_trans; [apply (tctx_fold_oplace_struct _ _ _ _ SL PHole +[i32t; array_ty 2 i32t])|].
        apply tctx_oplace_to_own. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [[[l bs] [a [[b0 [b1 []]] []]]] []] mask π Hspec.
    rewrite /trans_upper /trans_tail /ret_s /=. intros. apply Hspec.
  Qed.
  (*
  ```
  fn set_mid<'a>(x: &'a mut [i32; 3]) -> &'a mut [i32; 3] { x[1] = 4; x }
  ```
  The referent of the unique borrow is unfolded in place ([type_unfold_vplace_array_instr])
  and folded back ([type_fold_vplace_array_instr]). *)
  Definition set_mid : expr := (
    Skip;;                                                      (* b as a place *)
    Seq Skip Skip;;                                             (* unfold *b *)
    let: "four" := MLit (VInt 4) in
    ("b" +ₗ #(array_off 3 i32ₛ 1)) <-{MInt i32} "four";;        (* ( *b)[1] = 4 *)
    Seq Skip Skip;;                                             (* fold *b *)
    jump: "return" ["b"])%E.

  Definition ret_uarr : predl_trans' [uniq_borₛ Aₛ] (uniq_borₛ Aₛ) := λ post '-[r], post r.

  Definition set_mid_spec : predl_trans' [uniq_borₛ Aₛ] (uniq_borₛ Aₛ) :=
    λ post '-[m], λ mask π, ∀ r: ~~ (uniq_borₛ Aₛ),
      (let '-[c0; _; c2] := uniq_bor_current (𝔄:=Aₛ) m in uniq_bor_current r = -[c0; 4%Z; c2]) →
      uniq_bor_future (𝔄:=Aₛ) m π = uniq_bor_future r π → post r mask π.

  Lemma set_mid_type ϝ α (k vb: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} At] } ret_uarr]
        +[vb ◁ᵥ &uniq{α} At]
        (subst "return" k (subst "b" vb set_mid)) set_mid_spec.
  Proof.
    rewrite /set_mid. simpl_subst.
    tyapply typed_body_impl; last first. {
      (* b as a place rooted at its value, and its referent unfolded *)
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vb α At). }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_unfold_vplace_array_instr _ _ _ vb 3 (PUniq α PHole) i32t). simpl. solve_typing. }
      { solve_typing. } { reflexivity. }
      simpl.
      (* ( *b)[1] = 4 *)
      tyapply type_let.
      { apply (type_val_int_instr i32). apply (bool_decide_unpack _); by vm_compute. }
      { solve_typing. } { reflexivity. }
      iIntros (v4). simpl_subst.
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vb v4
          (PUniq α (PFieldIndex 3 i32ₛ +[OfTy i32t] PHole +[OfTy i32t])) (OfTy i32t) i32t);
          [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      (* fold *b, and b back to a value *)
      tyapply type_seq.
      { apply (type_fold_vplace_array_instr _ _ _ vb 3 (PUniq α PHole) i32t). simpl. solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl. { apply tctx_vplace_to_uniq. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [m []] mask π. simpl.
    destruct m as [[[[[l [c0 [c1 [c2 []]]]] ξi] d0] g0] idx0].
    intros Hspec. rewrite /trans_upper /trans_tail /ret_uarr /=. intros _ fb _ d g idx.
    apply Hspec; [done|]. rewrite !uniq_bor_future_eq /=. apply (uniq_util.uniq_prvar_app_irrel (𝔄:=Aₛ)).
  Qed.
  (** Instances: arrays of [Copy]/[Send]/[Sync] elements are [Copy]/[Send]/[Sync] ([int_ty i32]
      has no [Send] instance, so [int] is used for the latter); an array
      without cells has none. *)
  Lemma At_copy : Copy At.
  Proof. apply _. Qed.
  Lemma arr_int_send_sync : Send (array_ty 3 int) ∧ Sync (array_ty 3 int).
  Proof. split; apply _. Qed.
  Lemma Aₛ_nocell : NoCell Aₛ.
  Proof. apply _. Qed.

  (** Resolving an array value: by [array_resolve] (a hint), every element satisfies the
      predicate of the element type. *)
  Lemma resolve_array E L I p : ∃ Φ : ~~ Aₛ → proph_asn → Prop,
    typed_instr E L I +[p ◁ᵥ At] Skip (λ _, +[]) (λ post '-[a], λ mask π, Φ a π → post -[] mask π).
  Proof. eexists. apply type_resolve_val_instr. solve_typing. Qed.

  (** [MemCopy] of element 0 of an array into element 2 of another one. *)
  Lemma memcpy_elem E L I px py :
    let Kd := POwn 12 (PFieldIndex 3 i32ₛ +[OfTy i32t; OfTy i32t] PHole +[]) in
    let Ks := POwn 12 (PFieldIndex 3 i32ₛ +[] PHole +[OfTy i32t; OfTy i32t]) in
    typed_instr E L I +[px ◁ₗ pctx_plug Kd (OfTy i32t); py ◁ₗ pctx_plug Ks (OfTy i32t)]
      (pctx_vexpr Kd px <-ᵇ{MInt i32} pctx_vexpr Ks py)
      (λ _, +[px ◁ₗ pctx_plug Kd (OfTy i32t); py ◁ₗ pctx_plug Ks (OfTy i32t)])
      (λ post '-[xd; xs], λ mask π, True →
        ∀ fb, syn_vfbytes_ok (pctx_get Ks xs.1) fb →
        post -[(pctx_bset Kd (pctx_set Kd xd.1 (pctx_get Ks xs.1)) 0 fb, xd.2); xs] mask π).
  Proof.
    intros Kd Ks. apply (type_memcpy_copy_place_instr _ _ _ px py Kd (OfTy i32t) Kd (pctx_set Kd)
      (λ _ _, True) Ks (OfTy i32t) i32t static);
      [by apply pctx_wty_same|apply resolve_just|solve_typing|by constructor|apply _|solve_typing].
  Qed.

  (** Dropping a box of an unfolded [[Box<i32>; 2]]: the boxes of the elements are freed
      too ([drop_boxes]); the alignment is that of the element ([syn_align_array]). *)
  Lemma drop_box_array E L I p :
    let lt := StructLty (array_lay 2 bxₛ) +[OfTy boxt; OfTy boxt] in
    typed_instr E L I +[p ◁ₗown{syn_bsize Bₛ} lt]
      (drop_boxes lt p;; delete [ #(Z.of_nat (syn_bsize Bₛ)); #(Z.of_nat PTR_ALIGN); p])%E
      (λ _, +[]) (λ post '-[x], λ mask π, True → post -[] mask π).
  Proof.
    intros lt. apply (type_drop_oplace_instr _ _ _ p _ _ lt (const (const True)));
      [done|done|done|by rewrite /lty_align syn_align_array|apply lty_resolve_just].
  Qed.
End array.
