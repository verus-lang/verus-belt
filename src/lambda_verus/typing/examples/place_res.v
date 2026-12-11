From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit value_ctx own shr_bor uniq_util uniq_bor place_own place_puniq place_resolve place_pshr place_res place_res_rslv place_res_ops place_read place_write. From lrust.typing Require Import tyapply.
From lrust.lang Require Import lang notation new_delete.
Set Default Proof Using "Type".

(** * Resolving places to a readable state, on bytes

The example [res_pair], on bytes ([typing/place_res.v],
[typing/place_res_rslv.v], [typing/place_res_ops.v]): the argument is a box of bytes
holding a pair of a box and a unique borrow. *)

Section place_res.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  (* [P]: a [repr(C)] struct of two [i32]. *)
  Local Definition Pl : syn_typel := [intₛ i32; intₛ i32].
  Local Definition PL := c_layout [MInt i32; MInt i32].
  Local Definition Pₛ := structₛ PL Pl.
  Local Definition Pt := struct_ty PL +[i32t; i32t].
  (* [X]: a [repr(C)] struct of a box of an [i32] and a unique borrow of a [P]. *)
  Local Definition Xl : syn_typel := [boxₛ (intₛ i32); uniq_borₛ Pₛ].
  Local Definition XL := c_layout [MPtr; MPtr].
  Local Definition Xt α := struct_ty XL +[own_ty 4 i32t; &uniq{α} Pt]%T.

  Definition ret_zz : predl_trans' [intₛ i32; intₛ i32] Pₛ :=
    λ post '-[a; b], post -[a; b].

  (*
  Resolving a local, then reading both of its fields:

  ```
  fn res_pair<'a>(x: (Box<i32>, &'a mut (i32, i32))) -> (i32, i32) {
      /* resolve x */
      let a = *x.0;
      let b = ( *x.1).0;
      (a, b)                      // x is dropped
  }
  ```

  with the specification `ensures result == ( *x.0, ( *x.1).0)` and the observation
  `fin(x.1) == cur(x.1)`, learnt when [x] is resolved. The argument is a box of bytes, an
  owned place, unfolded as a pair; it is resolved ([type_resolve_place_instr],
  [lty_res_struct] of two [lty_res_ofty], three program steps) to
  [StructLty XL +[OfRes (own_ty 4 i32); OfRes (&uniq{'a} P)]], which stays
  readable:
    * [OfRes (own_ty 4 i32)] is converted back to [OfTy (own_ty 4 i32)]
      ([tctx_oplace_res_to_ofty]), unfolded and read ([type_read_place_instr]);
    * [OfRes (&uniq{'a} P)] is re-read as a shared reference to its referent
      at ['a] ([type_oplace_res_uniq_to_shr_instr], one step), viewed as a pair and read
      below it ([type_read_place_instr], a guarded typed load);
    * the slot is dropped ([type_drop_oplace_res_instr]), freeing the inner box.
  *)
  Definition res_pair : expr := (
    (Skip;; Skip;; Skip;; #☠);;                                         (* resolve x *)
    let: "a" := !ᶜ{MInt i32} (Load Na1Ord MPtr ("x" +ₗ #(struct_off XL Xl 0))) in  (* *x.0 *)
    (Skip;; #☠);;                                                (* *x.1 as a shared reference *)
    ReBor;;                                                      (* view *x.1 as a pair *)
    let: "b" := !ᶜ{MInt i32}
      ((Load Na1Ord MPtr ("x" +ₗ #(struct_off XL Xl 1))) +ₗ #(struct_off PL Pl 0)) in
                                                       (* ( *x.1).0 *)
    (((#☠;; delete [ #4; #4; (Load Na1Ord MPtr ("x" +ₗ #(struct_off XL Xl 0)))]);; (#☠;; #☠));;
      delete [ #(Z.of_nat (struct_size XL Xl)); #(Z.of_nat (syn_align (structₛ XL Xl))); "x"]);;   (* drop x *)
    jump: "return" ["a"; "b"])%E.

  Definition res_pair_spec : predl_trans' [boxₛ (structₛ XL Xl)] Pₛ :=
    λ post '-[(_, (_, z) -:: m -:: _)], λ mask π,
      uniq_bor_future (𝔄:=Pₛ) m π = uniq_bor_current (𝔄:=Pₛ) m →
      post -[z; phd (uniq_bor_current (𝔄:=Pₛ) m)] mask π.

  Lemma res_pair_type ϝ α (k vx: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 2, +[vhd v ◁ᵥ i32t; vhd (vtl v) ◁ᵥ i32t] } ret_zz]
        +[vx ◁ᵥ own_ty (struct_size XL Xl) (Xt α)]
        (subst "return" k (subst "x" vx res_pair)) res_pair_spec.
  Proof.
    rewrite /res_pair. simpl_subst.
    tyapply typed_body_impl; last first. {
      (* x as an owned place, unfolded *)
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_trans; [apply tctx_own_to_oplace|].
        apply (tctx_unfold_oplace_struct _ _ _ _ XL PHole +[own_ty 4 i32t; &uniq{α} Pt]%T). }
      (* resolve x *)
      tyapply type_seq.
      { eapply (type_resolve_place_instr _ _ _ vx (POwn (struct_size XL Xl) PHole)
          (StructLty XL +[OfTy (own_ty 4 i32t); OfTy (&uniq{α} Pt)%T]));
          [apply lty_res_struct;
            apply fields_res_cons; [apply lty_res_ofty; apply resolve_keep_just|];
            apply fields_res_cons; [apply lty_res_ofty; apply uniq_resolve_keep; solve_typing|];
            apply fields_res_nil|by intros []|solve_lty_wf_to|done]. }
      { solve_typing. } { reflexivity. }
      (* *x.0: the box is unresolved again, unfolded and read *)
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_trans;
          [apply (tctx_oplace_res_to_ofty _ _ _ _ (PField XL +[] PHole +[OfRes (&uniq{α} Pt)%T])
            (own_ty 4 i32t))|].
        apply (tctx_unfold_oplace_own _ _ _ _ (PField XL +[] PHole +[OfRes (&uniq{α} Pt)%T])
          4 i32t); [by left|done]. }
      tyapply type_let.
      { apply (type_read_place_instr _ _ _ vx
          (POwn (struct_size XL Xl) (PField XL +[] (POwn 4 PHole) +[OfRes (&uniq{α} Pt)%T]))
          (OfTy i32t) i32t static); [by constructor|apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (va). simpl_subst.
      (* ( *x.1).0: the resolved unique borrow is a shared reference to its referent *)
      tyapply type_seq.
      { apply (type_oplace_res_uniq_to_shr_instr _ _ _ vx (struct_size XL Xl)
          (PField XL +[OwnPtrLty 4 (OfTy i32t)] PHole +[]) α Pt); [done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_change_oplace_shr_instr _ _ _ vx (struct_size XL Xl)
          (PField XL +[OwnPtrLty 4 (OfTy i32t)] PHole +[]) α PHole (OfTy Pt)
          (StructLty PL +[OfTy i32t; OfTy i32t])); [solve_typing|done|done|by intros|solve_lty_wf_to]. }
      { solve_typing. } { reflexivity. }
      tyapply type_let.
      { apply (type_read_place_instr _ _ _ vx
          (POwn (struct_size XL Xl) (PField XL +[OwnPtrLty 4 (OfTy i32t)] (PShr α (PField PL +[] PHole +[OfTy i32t])) +[]))
          (OfTy i32t) i32t static); [by split|apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vb). simpl_subst.
      (* drop x, freeing the inner box *)
      tyapply type_seq.
      { apply (type_drop_oplace_res_instr _ _ _ vx (struct_size XL Xl)
          (Z.of_nat (struct_size XL Xl))
          (StructLty XL +[OwnPtrLty 4 (OfTy i32t); ShrLty (StructLty PL +[OfTy i32t; OfTy i32t]) α]));
          [done|done|done|done]. }
      { solve_typing. } { reflexivity. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [[lx [[lb z] [m []]]] []] mask π. simpl.
    intros Hspec. rewrite /trans_upper /trans_tail /ret_zz /=.
    intros [_ [Hres _]]. apply Hspec.
    destruct m as [[[[[l' [z1 [z2 []]]] ξi] d] g] idx]. simpl in *.
    rewrite uniq_bor_future_eq. exact Hres.
  Qed.
  (*
  Resolving a nested unique borrow while one of its leaves is blocked:

  ```
  fn res_nested<'a, 'b>(x: &'a mut &'b mut (i32, i32)) -> (i32, i32) {
      let r = &mut ( **x).0;      // at a local lifetime
      /* resolve x */             // ( **x).0 is blocked
      let b = ( **x).1;           // read the other leaf
      *r = 3;                     // r ends here: ( **x).0 is unblocked
      let a = ( **x).0;           // read it
      (a, b)                      // x is dropped
  }
  ```

  with the specification `ensures result == (3, ( **old(x)).1),
  fin(x) == ((3, ( **old(x)).1), fin( *old(x)))`. The argument is a box of bytes, an owned
  place; `*x`, `**x` (and `**x` as a pair) are unfolded; `( **x).0` is reborrowed
  ([type_borrow_place_instr]); `x` is resolved ([type_resolve_place_instr],
  [lty_res_uniq_cpd]); `( **x).1` is read in the view ([type_read_place_instr], a
  guarded typed load); `*r = 3` is a typed [Store] through the reborrow; when the local
  lifetime ends, `( **x).0` is unblocked in the view ([unblock_tctx_oplace_res]) and read;
  the slot is dropped.
  *)
  Definition res_nested : expr := (
    ReBor;; ReBor;; ReBor;;                                      (* unfold *x, **x, **x as a pair *)
    Newlft;;
    let: "r" :=
      &ᵘ ((Load Na1Ord MPtr (Load Na1Ord MPtr "x")) +ₗ #(struct_off PL Pl 0)) in
                                                                 (* &mut ( **x).0 *)
    (Skip;; Skip;; #☠);;                                                (* resolve x *)
    let: "b" := !ᶜ{MInt i32}
      ((Load Na1Ord MPtr (Load Na1Ord MPtr "x")) +ₗ #(struct_off PL Pl 1)) in  (* ( **x).1 *)
    let: "three" := MLit (VInt 3) in
    Skip;;                                                       (* r as a place *)
    "r" <-{MInt i32} "three";;                             (* *r = 3 *)
    Skip;;                                                       (* resolve r *)
    Endlft;;                                                     (* unblock ( **x).0 *)
    let: "a" := !ᶜ{MInt i32}
      ((Load Na1Ord MPtr (Load Na1Ord MPtr "x")) +ₗ #(struct_off PL Pl 0)) in  (* ( **x).0 *)
    (#☠;; delete [ #(Z.of_nat PTR_SIZE); #(Z.of_nat PTR_ALIGN); "x"]);;           (* drop x *)
    jump: "return" ["a"; "b"])%E.

  Notation pairₛ := Pₛ.

  Definition res_nested_spec :
      predl_trans' [boxₛ (uniq_borₛ (uniq_borₛ pairₛ))] pairₛ :=
    λ post '-[(_, m)], λ mask π,
      let b := uniq_bor_current (𝔄:=uniq_borₛ pairₛ) m in
      let c := uniq_bor_current (𝔄:=pairₛ) b in
      uniq_bor_future (𝔄:=uniq_borₛ pairₛ) m π =
        (-[3%Z; phd (ptl c)], uniq_bor_future (𝔄:=pairₛ) b π) →
      post -[3%Z; phd (ptl c)] mask π.

  Lemma res_nested_type ϝ α β (k vx: val) :
    ⊢ typed_body [ϝ ⊑ₑ α; α ⊑ₑ β] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 2, +[vhd v ◁ᵥ i32t; vhd (vtl v) ◁ᵥ i32t] } ret_zz]
        +[vx ◁ᵥ own_ty PTR_SIZE (&uniq{α} (&uniq{β} Pt))]
        (subst "return" k (subst "x" vx res_nested)) res_nested_spec.
  Proof.
    rewrite /res_nested. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl; [apply tctx_own_to_oplace|].
      (* unfold *x, **x, **x as a pair *)
      tyapply type_seq.
      { apply (type_unfold_oplace_uniq_instr _ _ _ vx PTR_SIZE PHole (&uniq{β} Pt) α).
        solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_unfold_oplace_uniq_instr _ _ _ vx PTR_SIZE (PUniq α PHole) Pt β).
        solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_unfold_oplace_struct_instr _ _ _ vx PTR_SIZE PL (PUniq α (PUniq β PHole))
          +[i32t; i32t]).
        solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply (type_newlft [α; β]). iIntros (γ).
      (* r = &mut ( **x).0, at γ (γ ⊑ α, β) *)
      tyapply type_let.
      { apply (type_borrow_place_instr _ _ _ vx (POwn PTR_SIZE (PUniq α (PUniq β (PField PL +[] PHole +[OfTy i32t]))))
          γ i32t); [done|simpl; solve_typing..]. }
      { solve_typing. } { reflexivity. }
      iIntros (vr). simpl_subst.
      (* resolve x *)
      tyapply type_seq.
      { (* (the observation, stated without the local lifetime) *)
        eapply (type_resolve_place_instr _ _ _ vx (POwn PTR_SIZE PHole)
          (UniqLty (UniqLty (StructLty PL +[UniqBlocked i32t γ; OfTy i32t]) β) α) _ _
          (λ x ζm q π, (π (uniq_prvar (uniq_bor_current x) (uniq_bor_ξi x))).1 =
            prfn_den (lty_rfn (UniqLty (StructLty PL +[UniqBlocked i32t static; OfTy i32t]) β)
              (uniq_bor_current x) ζm (false :: q)) π));
          [eapply lty_res_impl;
            [apply lty_res_uniq_cpd; [solve_typing|solve_typing|done|done]|done]|by intros []|solve_lty_wf_to|done]. }
      { solve_typing. } { reflexivity. }
      (* ( **x).1 *)
      tyapply type_let.
      { eapply typed_instr_tr_impl; [|apply (type_read_place_instr _ _ _ vx
          (POwn PTR_SIZE (PResUniq α (PUniq β (PField PL +[UniqBlocked i32t γ] PHole +[]))))
          (OfTy i32t) i32t static); [split; [by constructor|done]|apply _|solve_typing]].
        (* (the transformer, stated without the local lifetime) *)
        instantiate (1 := λ post '-[x], post -[phd (ptl (uniq_bor_current (𝔄:=pairₛ)
          (uniq_bor_current (𝔄:=uniq_borₛ pairₛ) x.1.2))); x]).
        by intros post [x []] mask π. }
      { solve_typing. } { reflexivity. }
      iIntros (vb). simpl_subst.
      (* *r = 3, resolve r *)
      tyapply type_let.
      { apply (type_val_int_instr i32). apply (bool_decide_unpack _); by vm_compute. }
      { solve_typing. } { reflexivity. }
      iIntros (v3). simpl_subst.
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vr γ i32t). }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vr v3 (PUniq γ PHole) (OfTy i32t) i32t);
          [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_vplace_to_uniq. }
      tyapply type_seq.
      { apply (type_resolve_val_instr vr (&uniq{γ} i32t)).
        apply uniq_bor.uniq_resolve. solve_typing. }
      { solve_typing. } { reflexivity. }
      (* end γ: unblock ( **x).0 in the view *)
      tyapply (type_endlft _ _ _ _ γ).
      { solve_typing. }
      { apply unblock_tctx_cons_just.
        eapply (unblock_tctx_oplace_res vx PTR_SIZE γ PHole α (PUniq β (PField PL +[] PHole +[OfTy i32t]))
          i32t); [done|solve_typing|solve_typing|].
        apply unblock_tctx_nil. }
      (* ( **x).0 *)
      tyapply type_let.
      { apply (type_read_place_instr _ _ _ vx
          (POwn PTR_SIZE (PResUniq α (PUniq β (PField PL +[] PHole +[OfTy i32t])))) (OfTy i32t) i32t static);
          [split; [by constructor|done]|apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (va). simpl_subst.
      (* drop x *)
      tyapply type_seq.
      { apply (type_drop_oplace_res_instr _ _ _ vx PTR_SIZE (Z.of_nat PTR_SIZE)
          (ResUniqLty (UniqLty (StructLty PL +[OfTy i32t; OfTy i32t]) β) α)); [done|done|done|done]. }
      { solve_typing. } { reflexivity. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [[lx m] []] mask π. simpl.
    intros Hspec. rewrite /trans_upper /trans_tail /ret_zz /=.
    destruct m as [[[[[l [[[[[l' [c1 [c2 []]]] ξb] db] gb] idxb]] ξa] da] ga] idxa]. simpl.
    intros [[[[[l1 w1] ζ1] d1] g1] idx1] Hc1 Hres _ fb _ d' g' idx' Hrr.
    intros [vb' [x' []]] (<- & _ & _ & _ & Hfin & _).
    simpl in *. subst w1.
    have H3: phd (uniq_bor_current (𝔄:=pairₛ)
      (uniq_bor_current (𝔄:=uniq_borₛ pairₛ) x'.1.2)) = 3%Z.
    { rewrite Hfin (uniq_util.uniq_prvar_app_irrel (𝔄:=intₛ i32) c1 3%Z ζ1 π). exact Hrr. }
    rewrite H3. apply Hspec. rewrite !uniq_bor_future_eq /=. rewrite Hres.
    rewrite (uniq_util.uniq_prvar_app_irrel (𝔄:=intₛ i32) c1 3%Z ζ1 π) Hrr. done.
  Qed.

  (*
  Resolving one field of an owned struct:

  ```
  fn res_field<'a>(s: Box<(&'a mut (i32, i32), i32)>) {
      /* resolve s.0 */
  }
  ```

  The box [s] is an owned place unfolded as a struct ([StructLty SL +[OfTy (&uniq{'a} P);
  OfTy i32]]). Only its first field is resolved ([type_resolve_place_instr] at the field
  context [Kf], [lty_res_ofty] with [uniq_resolve_keep], two program steps): it becomes
  [OfRes (&uniq{'a} P)] and `fin(s.0) == cur(s.0)` is learnt; the other field stays
  [OfTy i32].
  *)
  Local Definition Sl : syn_typel := [uniq_borₛ Pₛ; intₛ i32].
  Local Definition SL := c_layout [MPtr; MInt i32].
  Local Notation Kf := (POwn (struct_size SL Sl) (PField SL +[] PHole +[OfTy i32t])).

  Lemma res_field_type ϝ α I (vx: val) :
    typed_instr [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] I +[vx ◁ₗ pctx_plug Kf (OfTy (&uniq{α} Pt))]
      (place_resolve.skipn 2)
      (const +[vx ◁ₗ pctx_plug Kf (OfRes (&uniq{α} Pt))])
      (λ post '-[x], λ mask π,
        uniq_bor_future (𝔄:=Pₛ) (pctx_get Kf x.1) π = uniq_bor_current (𝔄:=Pₛ) (pctx_get Kf x.1) →
        post -[x] mask π).
  Proof.
    eapply typed_instr_tr_impl; last first.
    { tyexact (type_resolve_place_instr _ _ _ vx Kf (OfTy (&uniq{α} Pt)%T) (OfRes (&uniq{α} Pt)%T));
        [apply lty_res_ofty, uniq_resolve_keep; solve_typing|by intros []|solve_lty_wf_to|done]. }
    intros post [x []] mask π Hpost Hres. apply Hpost.
    destruct (pctx_get Kf x.1) as [[[[[l [z1 [z2 []]]] ξi] d] g] idx].
    simpl in Hres. rewrite uniq_bor_future_eq. exact Hres.
  Qed.
End place_res.
