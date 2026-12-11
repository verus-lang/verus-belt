From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit sum value_ctx own shr_bor uniq_util uniq_bor place_own place_puniq place_resolve place_pshr place_read place_share pcell pcell_borrow. From lrust.typing Require Import tyapply.
From lrust.lang Require Import lang notation new_delete.
Set Default Proof Using "Type".

(** * Discriminators that read several times, below shared references

Below a shared reference the bytes outside the cells are frozen ([bytes_shr],
[typing/own.v]), so the discriminator of an enum may read any number of times
([wp_discr_expr_fbytes_frozen]): each read opens the guard of the bytes anew and reads the same
bytes. The layout [OL2] of this file has a discriminator that reads twice on every path (the
bytes [0] and [1], each written by both taggers). *)

Section discr_frozen.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Notation u8 := (IntTy false 1).

  (** The discriminator: byte [0], then byte [1]; variant [0] is [(0, 0)], variant [1] is
      [(1, 1)]. The payload is at offset [4] (the alignment of [i32]); size 8, alignment 4. *)
  Definition L2_discr : discr :=
    DBranch 0 u8 DInvalid
      [((0, 1)%Z, DBranch 1 u8 DInvalid [((0, 1)%Z, DKnown 0)]);
       ((1, 2)%Z, DBranch 1 u8 DInvalid [((1, 2)%Z, DKnown 1)])].
  Definition OL2 : enum_layout :=
    EnumL [(4%nat, [(0%nat, u8, 0%Z); (1%nat, u8, 0%Z)]);
           (4%nat, [(0%nat, u8, 1%Z); (1%nat, u8, 1%Z)])]
      L2_discr 8 4.

  (** It reads twice, and it is the layout of [Option<i32>] here (it is well formed). *)
  Lemma L2_discr_depth : discr_depth L2_discr = 2%nat.
  Proof. done. Qed.
  Lemma OL2_wf : el_wf OL2 [zst_mty; MInt i32].
  Proof. apply (bool_decide_unpack _). by vm_compute. Qed.

  Local Definition Ol : syn_typel := [unitₛ; intₛ i32].
  Local Definition opt2_i32 := (enum_ty OL2 +[(); i32t])%T.
  Local Definition opt2_i32ₛ := (enumₛ OL2 Ol)%ST.

  Definition ret_z : predl_trans' [intₛ i32] (intₛ i32) := λ post '-[z], post z.

  (*
  ```
  fn get_or_zero2(b: Box<&'a Option2<i32>>) -> i32 {
      match **b { Some(v) => v, None => 0 }
  }
  ```
  As [get_or_zero] of [examples/place_pshr.v], at the layout [OL2]: the discriminant of
  [**b] is read with two guarded loads through the shared reference
  ([type_case_oplace_pshr]).
  *)
  Definition get_or_zero2_pb : expr := (
    ReBor;;                                                    (* unfold *b *)
    case: (GetDiscr (syn_mty opt2_i32ₛ) (Load Na1Ord MPtr "b")) of
    [ (#☠;; delete [ #(Z.of_nat PTR_SIZE); #(Z.of_nat PTR_ALIGN); "b"]);;       (* None: drop b *)
      let: "z" := MLit (VInt 0) in
      jump: "return" ["z"];
      let: "v" := !ᶜ{MInt i32} ((Load Na1Ord MPtr "b") +ₗ #(enum_off OL2 Ol 1)) in
      (#☠;; delete [ #(Z.of_nat PTR_SIZE); #(Z.of_nat PTR_ALIGN); "b"]);;       (* Some(v): drop b *)
      jump: "return" ["v"]])%E.

  Definition get_or_zero2_pb_spec : predl_trans' [boxₛ (at_locₛ opt2_i32ₛ)] (intₛ i32) :=
    λ post '-[(_, m)], λ mask π,
      (m.2 = pinj (Xl:=[unitₛ; intₛ i32]) 0%fin () → post 0%Z mask π) ∧
      (∀ v, m.2 = pinj (Xl:=[unitₛ; intₛ i32]) 1%fin v → post v mask π).

  Lemma get_or_zero2_pb_type ϝ α (k vb: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 1, +[vhd v ◁ᵥ i32t] } ret_z]
        +[vb ◁ᵥ own_ty PTR_SIZE (&shr{α} opt2_i32)]
        (subst "return" k (subst "b" vb get_or_zero2_pb)) get_or_zero2_pb_spec.
  Proof.
    rewrite /get_or_zero2_pb. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl; [apply tctx_own_to_oplace|].
      (* unfold *b *)
      tyapply type_seq.
      { apply (type_unfold_oplace_shr_instr _ _ _ vb PTR_SIZE PHole α opt2_i32). solve_typing. }
      { solve_typing. } { reflexivity. }
      (* match **b: two reads of the discriminator *)
      iApply (type_case_oplace_pshr _ _ _ _ vb PTR_SIZE PHole α PHole +[(); i32t]%T _ _ _
        -[_; _]); [solve_typing|solve_typing|].
      iSplitL; [|iSplitL; [|done]].
      - (* None: drop b *)
        tyapply type_seq.
        { apply (type_drop_oplace_deep_instr _ _ _ vb PTR_SIZE (Z.of_nat PTR_SIZE)
            (ShrLty (SumLty OL2 +[(); i32t]%T 0%fin (OfTy ())) α)); [done|done|done|done|].
          apply lty_rslv_shr. }
        { solve_typing. } { simpl. reflexivity. }
        tyapply type_let. { by apply (type_val_int_instr i32 0). }
        { solve_typing. } { reflexivity. }
        iIntros (vz). simpl_subst.
        tyexact type_jump.
        { rewrite elem_of_list_singleton. reflexivity. }
        { solve_typing. }
        { solve_typing. }
        { reflexivity. }
      - (* Some(v): read v *)
        tyapply type_let.
        { apply (type_read_place_instr _ _ _ vb
            (POwn PTR_SIZE (PShr α (PSum OL2 +[(); i32t]%T 1%fin 0%Z PHole))) (OfTy i32t) i32t static);
            [by split|apply _|solve_typing]. }
        { solve_typing. } { simpl. reflexivity. }
        iIntros (vv). simpl_subst.
        tyapply type_seq.
        { apply (type_drop_oplace_deep_instr _ _ _ vb PTR_SIZE (Z.of_nat PTR_SIZE)
            (ShrLty (SumLty OL2 +[(); i32t]%T 1%fin (OfTy i32t)) α)); [done|done|done|done|].
          apply lty_rslv_shr. }
        { solve_typing. } { reflexivity. }
        tyexact type_jump.
        { rewrite elem_of_list_singleton. reflexivity. }
        { solve_typing. }
        { solve_typing. }
        { reflexivity. }
    }
    intros post [[[lb bs] [l1 s]] []] mask π. simpl.
    intros [Hnone Hsome]. destruct s as [[]|[v|[]]]; simpl.
    - intros _. by eapply Hnone.
    - intros _. by eapply Hsome.
  Qed.

  (*
  ```
  fn pcell_get_or_zero2(c: &'a PCell<Option2<i32>>, perm: &'a PointsTo<Option2<i32>>) -> i32 {
      match *c.borrow(perm) { Some(v) => v, None => 0 }
  }
  ```
  The enum is the contents of a cell: [PCell::borrow] freezes the contents at ['a]
  ([gcell_freeze]), so the shared reference to them is to frozen bytes, and the
  discriminant is read with two guarded loads ([type_case_vplace_pshr_root], at the root:
  the address is the reference itself, a value).
  *)
  Definition pcell_goz2_b : expr := (
    let: "r" := PCellBorrow ["c"; "perm"] in
    case: (GetDiscr (syn_mty opt2_i32ₛ) "r") of
    [ let: "z" := MLit (VInt 0) in
      jump: "return" ["z"];
      let: "v" := !ᶜ{MInt i32} ("r" +ₗ #(enum_off OL2 Ol 1)) in
      jump: "return" ["v"]])%E.

  Definition pcell_goz2_spec : predl_trans'
      [at_locₛ (pcellₛ (syn_wlm opt2_i32ₛ));
       at_locₛ (trackedₛ (pcellₛ (syn_wlm opt2_i32ₛ) * opt2_i32ₛ))] (intₛ i32) :=
    λ post '-[(_, g); (_, (g', m))], λ mask π, g = g' ∧
      (m = pinj (Xl:=[unitₛ; intₛ i32]) 0%fin () → post 0%Z mask π) ∧
      (∀ v, m = pinj (Xl:=[unitₛ; intₛ i32]) 1%fin v → post v mask π).

  Lemma pcell_goz2_type ϝ α (k vc vp: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 1, +[vhd v ◁ᵥ i32t] } ret_z]
        +[vc ◁ᵥ &shr{α} (pcell_ty (syn_wlm opt2_i32ₛ)); vp ◁ᵥ &shr{α} (cell_points_to_ty opt2_i32)]
        (subst "return" k (subst "perm" vp (subst "c" vc pcell_goz2_b))) pcell_goz2_spec.
  Proof.
    rewrite /pcell_goz2_b. simpl_subst.
    tyapply typed_body_impl; last first. {
      (* r = c.borrow(perm): a shared reference to the frozen contents *)
      tyapply type_let.
      { apply (type_pcell_borrow_instr α opt2_i32 vc vp). solve_typing. }
      { solve_typing. } { reflexivity. }
      iIntros (vr). simpl_subst.
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_trans; [apply tctx_ty_to_vplace|]. apply tctx_vplace_unfold_shr. }
      (* match *r: two reads of the discriminator, at the root *)
      iApply (type_case_vplace_pshr_root _ _ _ _ vr α PHole +[(); i32t]%T _ _ _ -[_; _]);
        [solve_typing|].
      iSplitL; [|iSplitL; [|done]].
      - (* None *)
        tyapply typed_body_tctx_incl. { apply tctx_drop_vplace_shr. }
        tyapply type_let. { by apply (type_val_int_instr i32 0). }
        { solve_typing. } { reflexivity. }
        iIntros (vz). simpl_subst.
        tyexact type_jump.
        { rewrite elem_of_list_singleton. reflexivity. }
        { solve_typing. }
        { solve_typing. }
        { reflexivity. }
      - (* Some(v): read v *)
        tyapply type_let.
        { apply (type_read_place_instr _ _ _ vr
            (PShr α (PSum OL2 +[(); i32t]%T 1%fin 0%Z PHole)) (OfTy i32t) i32t static);
            [by split|apply _|solve_typing]. }
        { solve_typing. } { simpl. reflexivity. }
        iIntros (vv). simpl_subst.
        tyapply typed_body_tctx_incl. { eapply tctx_incl_tail. apply tctx_drop_vplace_shr. }
        tyexact type_jump.
        { rewrite elem_of_list_singleton. reflexivity. }
        { solve_typing. }
        { solve_typing. }
        { reflexivity. }
    }
    intros post [[lc g] [[lp [g' m]] []]] mask π. simpl.
    intros (-> & Hnone & Hsome). split; [done|]. destruct m as [[]|[v|[]]]; simpl.
    - by eapply Hnone.
    - by eapply Hsome.
  Qed.
End discr_frozen.
