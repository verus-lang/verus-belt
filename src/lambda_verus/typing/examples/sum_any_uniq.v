From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit sum value_ctx own uniq_util uniq_bor
  place_own place_puniq place_resolve place_deep place_sum place_sum_any place_sum_any_deep.
From lrust.typing Require Import tyapply elaborated_drop place_res_rslv place_read.
From lrust.typing Require Import place_view.
From lrust.lang Require Import lang notation new_delete.
Set Default Proof Using "Type".

(** * Enums at any variant below a unique borrow ([typing/place_sum_any_deep.v])

The argument [b: &mut Either<(i32, i32), (i32, i32)>] (at a tagged layout) is a place rooted at
its value. [match *b { Left((ref mut x, _)) => …, Right((_, ref mut x)) => … }] binds [x] by
mutable reference at a local lifetime [κ]: [Left.0] or [Right.1] of the referent is blocked; the
paths join with [x: &mut i32] and [*b] an enum at any variant
([type_sum_sumany_vplace_instr], at the whole referent of the borrow). Once [x] is dead, the
case on the variant of the value ([type_sumany_vplace_elim], no discriminant read) gives the
sum place at each variant; there [κ] ends, the blocked field is unblocked
([unblock_tctx_vplace_deep]), the payload and the enum are folded back, and [b] is returned
([join_uniq]).

[get]: the MIR form of [match *r { Left((ref mut x, _)) | Right((_, ref mut x)) => x }], the
reborrow at the lifetime of [r]; [r] is given up with the joined referent
([type_giveup_vplace_uniq_instr]) and [x] returned. [get_snd]: after a join of reborrows of
[Left.0] and [Right.0], the case on the variant ([type_sumany_vplace_elim]) is followed by a
read of the second field of the payload in each variant ([type_read_place_instr]; the same
code at both variants, the field being at the same address). [get_other]: after the same join
as [get], a runtime case on the discriminant of the joined referent
([type_case_vplace_sumany_deep]) reads [Left.1] at one variant and [Right.0] at the other;
[own_other]: the same for an owned enum ([type_case_vplace_sumany_deep] at [POwn n PHole]).
[join_skip_uniq]: one arm reborrows [Left.0], the other does nothing; the second path joins with
steps that pay the receipts of the blocked leaf ([type_sum_sumany_vplace_skips_instr]). *)

Section sum_any_uniq.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  (* [(i32, i32)]. *)
  Local Definition PL := c_layout [MInt i32; MInt i32].
  Local Notation Pl := [intₛ i32; intₛ i32].
  Local Definition pₛ := (structₛ PL [intₛ i32; intₛ i32])%ST.
  Local Definition pt := struct_ty PL +[i32t; i32t].
  (* [Either<(i32, i32), (i32, i32)>], at the tagged layout. *)
  Local Definition El : syn_typel := [pₛ; pₛ].
  Local Definition EL := tagged_layout (syn_mty <$> El).
  Local Definition etₛ := (enumₛ EL El)%ST.
  Local Definition tyl : typel El := +[pt; pt].
  Local Definition et := enum_ty EL tyl.
  Local Definition w0 : ~~ pₛ := -[0%Z; 0%Z].

  (** The referent after the join: [Left.0] blocked at variant [Left], [Right.1] at [Right]. *)
  Local Definition ltsb κ : hlist lty El :=
    +[StructLty PL +[UniqBlocked i32t κ; OfTy i32t]; StructLty PL +[OfTy i32t; UniqBlocked i32t κ]].

  Local Notation Kb α := (PUniq α (PHole (𝔅:=etₛ))).
  Local Notation Ks0 α := (PUniq α (PSum EL tyl 0%fin w0 PHole)).
  Local Notation Ks1 α := (PUniq α (PSum EL tyl 1%fin w0 PHole)).
  Local Notation K0 α := (PUniq α (PSum EL tyl 0%fin w0 (PField PL +[] PHole +[OfTy i32t]))).
  Local Notation K1 α := (PUniq α (PSum EL tyl 1%fin w0 (PField PL +[OfTy i32t] PHole +[]))).

  (*
  ```
  fn join<'a>(b: &'a mut Either<(i32, i32), (i32, i32)>) -> &'a mut Either<…> {
      { match *b { Left((ref mut x, _)) => …, Right((_, ref mut x)) => … } }  // join at k
      // k: x is dead (κ ends): *b is whole again
      b
  }
  ```
  *)
  Definition join_uniq (m: mty) (α: lft) (kr vb: val) : expr := (
    Skip;;                                          (* b as a place *)
    Newlft;;
    letcont: "k" ["x"] :=
      Skip;;                                        (* resolve x *)
      Seq Skip Skip;;                               (* the variant of *b *)
      Endlft;;
      Seq Skip Skip;;                               (* fold the payload *)
      Seq Skip Skip;;                               (* fold *b *)
      jump: kr [vb] in
    case: GetDiscr m (pe_addr ((PEVal vb) .*{etₛ})) of
      [ Seq Skip Skip;;                             (* unfold the payload *)
        let: "x" := &ᵘ (pe_ptr ((PEVal vb) .*{etₛ} .as[0] .[enum_offset EL El 0] .[struct_offset PL Pl 0])) in
        Seq Skip Skip;;                             (* join *)
        jump: "k" ["x"];
        Seq Skip Skip;;
        let: "x" := &ᵘ (pe_ptr ((PEVal vb) .*{etₛ} .as[1] .[enum_offset EL El 1] .[struct_offset PL Pl 1])) in
        Seq Skip Skip;;
        jump: "k" ["x"] ])%E.

  Lemma ltsb_wf_to α κ (i: fin 2) :
    lty_wf_to (pctx_pos (Kb α)) (SumLty EL tyl i (ltsb κ +!! i)) (SumAnyLty EL (ltsb κ)).
  Proof.
    apply lty_wf_to_sum_sumany_uk; [done|by right; right|intros j; apply _| |].
    - intros j p. inv_fin j; [done|]. intros j. inv_fin j; [done|]. intros j. inv_fin j.
    - intros j _. inv_fin j; [|intros j; inv_fin j; [|intros j; inv_fin j]];
        simpl; split_and!; try done; first [apply _|apply TCForall_Forall; apply _].
  Qed.

  Local Definition ret_b : predl_trans' [uniq_borₛ etₛ] (uniq_borₛ etₛ) := λ post '-[m], post m.

  Lemma join_uniq_type ϝ α (kr vb: val) :
    let I := InvCtx [] ϝ AtomicClosed in
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] I
        [kr ◁cont{[ϝ ⊑ₗ []], I, λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} et] } ret_b]
        +[vb ◁ᵥ &uniq{α} et] (join_uniq (syn_mty etₛ) α kr vb)
        (λ post '-[_], λ mask π, ∀ m, post m mask π)%type.
  Proof.
    intros I. rewrite /join_uniq.
    remember (syn_mty etₛ) as m eqn:Hm.
    tyapply typed_body_impl; last first. {
    tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vb α et). }
    { solve_typing. } { reflexivity. }
    tyapply (type_newlft [ϝ]).
    iIntros (κ).
    iApply (type_cont_norec [BNamed "x"]
      (λ v: vec val 1, +[vhd v ◁ᵥ &uniq{κ} i32t; vb ◁ₗ pctx_plug (Kb α) (SumAnyLty EL (ltsb κ))])
      (λ (post: pred' (~~ (uniq_borₛ etₛ))) _, λ mask π, ∀ m, post m mask π) (κ ⊑ₗ [ϝ] :: [ϝ ⊑ₗ []]) I).
    2: { iIntros (k v). inv_vec v=> vr. pe_simpl_subst.
      tyapply typed_body_impl; last first.
      { (* x is dead *)
        tyapply type_seq. { apply (type_resolve_val_instr vr (&uniq{κ} i32t)).
          apply uniq_bor.uniq_resolve. solve_typing. }
        { solve_typing. } { reflexivity. }
        (* the variant of *b *)
        iApply (type_sumany_vplace_elim _ _ _ _ vb (Kb α) (ltsb κ) +[] _
          (λ _ post _, λ mask π, ∀ m, post m mask π));
          [simpl; solve_typing|].
        iIntros (j). inv_fin j; [|intros j; inv_fin j; [|intros j; inv_fin j]].
        - (* Left: end κ, Left.0 is unblocked *)
          tyapply typed_body_impl; last first. {
          tyapply (type_endlft _ _ _ _ κ).
          { solve_typing. }
          { apply (unblock_tctx_vplace_deep vb κ
              (PUniq α (PSum EL (sumany_tyl (ltsb κ)) 0%fin w0 (PField PL +[] PHole +[OfTy i32t]))) i32t);
              [done|simpl; solve_typing|apply unblock_tctx_nil]. }
          tyapply type_seq.
          { apply (type_fold_vplace_struct_instr _ _ _ vb PL
              (PUniq α (PSum EL (sumany_tyl (ltsb κ)) 0%fin w0 PHole)) +[i32t; i32t]). simpl. solve_typing. }
          { solve_typing. } { simpl. reflexivity. }
          tyapply type_seq.
          { apply (type_fold_vplace_sum_deep_instr (EL:=EL) _ _ _ vb (Kb α) tyl 0%fin). simpl. solve_typing. }
          { solve_typing. } { simpl. reflexivity. }
          tyapply typed_body_tctx_incl. { apply tctx_vplace_to_uniq. }
          tyexact (type_jump (𝔅l:=[uniq_borₛ etₛ]) _ _ _ [# vb]).
          { by apply elem_of_list_here. }
          { solve_typing. }
          { apply resolve_tctx_just. }
          { reflexivity. } }
          intros post [x []] mask π Hπ. rewrite /trans_tail /trans_upper /=. intros xl' _. destruct xl' as [? []]. intros. apply Hπ.
        - (* Right: end κ, Right.1 is unblocked *)
          tyapply typed_body_impl; last first. {
          tyapply (type_endlft _ _ _ _ κ).
          { solve_typing. }
          { apply (unblock_tctx_vplace_deep vb κ
              (PUniq α (PSum EL (sumany_tyl (ltsb κ)) 1%fin w0 (PField PL +[OfTy i32t] PHole +[]))) i32t);
              [done|simpl; solve_typing|apply unblock_tctx_nil]. }
          tyapply type_seq.
          { apply (type_fold_vplace_struct_instr _ _ _ vb PL
              (PUniq α (PSum EL (sumany_tyl (ltsb κ)) 1%fin w0 PHole)) +[i32t; i32t]). simpl. solve_typing. }
          { solve_typing. } { simpl. reflexivity. }
          tyapply type_seq.
          { apply (type_fold_vplace_sum_deep_instr (EL:=EL) _ _ _ vb (Kb α) tyl 1%fin). simpl. solve_typing. }
          { solve_typing. } { simpl. reflexivity. }
          tyapply typed_body_tctx_incl. { apply tctx_vplace_to_uniq. }
          tyexact (type_jump (𝔅l:=[uniq_borₛ etₛ]) _ _ _ [# vb]).
          { by apply elem_of_list_here. }
          { solve_typing. }
          { apply resolve_tctx_just. }
          { reflexivity. } }
          intros post [x []] mask π Hπ. rewrite /trans_tail /trans_upper /=. intros xl' _. destruct xl' as [? []]. intros. apply Hπ. }
      intros post [? [? []]] mask π Hπ. rewrite /trans_tail /trans_upper /=. intros _. case_match. intros. apply Hπ. }
    iIntros (k). pe_simpl_subst. rewrite Hm.
    iApply (type_case_vplace_deep _ _ _ _ vb (Kb α) tyl +[] _ _ -[_; _]); [simpl; solve_typing|].
    iSplitL; [|iSplitL; [|done]].
    - (* Left((ref mut x, _)) *)
      tyapply type_seq.
      { apply (type_unfold_vplace_struct_instr _ _ _ vb PL (Ks0 α) +[i32t; i32t]). simpl. solve_typing. }
      { solve_typing. } { simpl. reflexivity. }
      tyapply type_let.
      { apply (type_borrow_place_instr _ _ _ vb (K0 α) κ i32t); [done|solve_typing|simpl; solve_typing..]. }
      { solve_typing. } { simpl. reflexivity. }
      iIntros (vr). pe_simpl_subst.
      tyapply type_seq.
      { apply (type_sum_sumany_vplace_instr _ _ _ vb (Kb α) tyl 0%fin (ltsb κ));
          [simpl; solve_typing|reflexivity|apply ltsb_wf_to|by fun_ext=> e; fun_ext=> mm; simpl; lia|
           simpl; set_solver|done]. }
      { solve_typing. } { simpl. reflexivity. }
      tyexact (type_jump (𝔅l:=[uniq_borₛ (intₛ i32); vplaceₛ (uniq_borₛ etₛ)]) _ _ _ [# vr]).
      { by apply elem_of_list_here. }
      { solve_typing. }
      { apply resolve_tctx_just. }
      { reflexivity. }
    - (* Right((_, ref mut x)) *)
      tyapply type_seq.
      { apply (type_unfold_vplace_struct_instr _ _ _ vb PL (Ks1 α) +[i32t; i32t]). simpl. solve_typing. }
      { solve_typing. } { simpl. reflexivity. }
      tyapply type_let.
      { apply (type_borrow_place_instr _ _ _ vb (K1 α) κ i32t); [done|solve_typing|simpl; solve_typing..]. }
      { solve_typing. } { simpl. reflexivity. }
      iIntros (vr). pe_simpl_subst.
      tyapply type_seq.
      { apply (type_sum_sumany_vplace_instr _ _ _ vb (Kb α) tyl 1%fin (ltsb κ));
          [simpl; solve_typing|reflexivity|apply ltsb_wf_to|by fun_ext=> e; fun_ext=> mm; simpl; lia|
           simpl; set_solver|done]. }
      { solve_typing. } { simpl. reflexivity. }
      tyexact (type_jump (𝔅l:=[uniq_borₛ (intₛ i32); vplaceₛ (uniq_borₛ etₛ)]) _ _ _ [# vr]).
      { by apply elem_of_list_here. }
      { solve_typing. }
      { apply resolve_tctx_just. }
      { reflexivity. } }
    intros post [m0 []] mask π Hπ. rewrite /trans_tail /trans_upper /=. case_match; inv_fin i; [|intros i; inv_fin i; [|intros i; inv_fin i]]; simpl; intros; apply Hπ.
  Qed.

  (*
  ```
  fn get<'a>(r: &'a mut Either<(i32, i32), (i32, i32)>) -> &'a mut i32 {
      match *r { Left((ref mut x, _)) | Right((_, ref mut x)) => x }  // join at k
  }   // r is given up
  ```
  *)
  Definition get (m: mty) (α: lft) (kr vb: val) : expr := (
    Skip;;                                          (* r as a place *)
    letcont: "k" ["x"] :=
      (Skip;; #☠);;                                 (* give up r *)
      jump: kr ["x"] in
    case: GetDiscr m (pe_addr ((PEVal vb) .*{etₛ})) of
      [ Seq Skip Skip;;                             (* unfold the payload *)
        let: "x" := &ᵘ (pe_ptr ((PEVal vb) .*{etₛ} .as[0] .[enum_offset EL El 0] .[struct_offset PL Pl 0])) in
        Seq Skip Skip;;                             (* join *)
        jump: "k" ["x"];
        Seq Skip Skip;;
        let: "x" := &ᵘ (pe_ptr ((PEVal vb) .*{etₛ} .as[1] .[enum_offset EL El 1] .[struct_offset PL Pl 1])) in
        Seq Skip Skip;;
        jump: "k" ["x"] ])%E.

  Local Definition ret_x : predl_trans' [uniq_borₛ (intₛ i32)] (uniq_borₛ (intₛ i32)) :=
    λ post '-[m], post m.

  (** The arms reborrow [Left.0] and [Right.1] at the lifetime [α] of [r] and join at
      [UniqLty (SumAnyLty EL (ltsb α)) α]; [r] is given up with this referent
      ([type_giveup_vplace_uniq_instr]: the joined referent is shared into its view), and [x] is
      returned. *)
  Lemma get_type ϝ α (kr vb: val) :
    let I := InvCtx [] ϝ AtomicClosed in
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] I
        [kr ◁cont{[ϝ ⊑ₗ []], I, λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} i32t] } ret_x]
        +[vb ◁ᵥ &uniq{α} et] (get (syn_mty etₛ) α kr vb)
        (λ post '-[_], λ mask π, ∀ m, post m mask π)%type.
  Proof.
    intros I. rewrite /get.
    remember (syn_mty etₛ) as m eqn:Hm.
    tyapply typed_body_impl; last first. {
    tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vb α et). }
    { solve_typing. } { reflexivity. }
    iApply (type_cont_norec [BNamed "x"]
      (λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} i32t; vb ◁ₗ pctx_plug (Kb α) (SumAnyLty EL (ltsb α))])
      (λ (post: pred' (~~ (uniq_borₛ (intₛ i32)))) _, λ mask π, ∀ m, post m mask π) [ϝ ⊑ₗ []] I).
    2: { iIntros (k v). inv_vec v=> vr. pe_simpl_subst.
      tyapply typed_body_impl; last first.
      { (* give up r, its referent joined *)
        tyseq (apply (type_giveup_vplace_uniq_instr _ _ _ vb α (SumAnyLty EL (ltsb α)));
            [solve_typing|simpl; solve_typing|done]).
        tyexact (type_jump (𝔅l:=[uniq_borₛ (intₛ i32)]) _ _ _ [# vr]).
        { by apply elem_of_list_here. }
        { solve_typing. }
        { apply resolve_tctx_just. }
        { reflexivity. } }
      intros post [x [? []]] mask π Hπ. rewrite /trans_tail /trans_upper /=. intros _. apply Hπ. }
    iIntros (k). pe_simpl_subst. rewrite Hm.
    iApply (type_case_vplace_deep _ _ _ _ vb (Kb α) tyl +[] _ _ -[_; _]); [simpl; solve_typing|].
    iSplitL; [|iSplitL; [|done]].
    - (* Left((ref mut x, _)) *)
      tyapply type_seq.
      { apply (type_unfold_vplace_struct_instr _ _ _ vb PL (Ks0 α) +[i32t; i32t]). simpl. solve_typing. }
      { solve_typing. } { simpl. reflexivity. }
      tyapply type_let.
      { apply (type_borrow_place_instr _ _ _ vb (K0 α) α i32t); [done|solve_typing|simpl; solve_typing..]. }
      { solve_typing. } { simpl. reflexivity. }
      iIntros (vr). pe_simpl_subst.
      tyapply type_seq.
      { apply (type_sum_sumany_vplace_instr _ _ _ vb (Kb α) tyl 0%fin (ltsb α));
          [simpl; solve_typing|reflexivity|apply ltsb_wf_to|by fun_ext=> e; fun_ext=> mm; simpl; lia|
           simpl; set_solver|done]. }
      { solve_typing. } { simpl. reflexivity. }
      tyexact (type_jump (𝔅l:=[uniq_borₛ (intₛ i32); vplaceₛ (uniq_borₛ etₛ)]) _ _ _ [# vr]).
      { by apply elem_of_list_here. }
      { solve_typing. }
      { apply resolve_tctx_just. }
      { reflexivity. }
    - (* Right((_, ref mut x)) *)
      tyapply type_seq.
      { apply (type_unfold_vplace_struct_instr _ _ _ vb PL (Ks1 α) +[i32t; i32t]). simpl. solve_typing. }
      { solve_typing. } { simpl. reflexivity. }
      tyapply type_let.
      { apply (type_borrow_place_instr _ _ _ vb (K1 α) α i32t); [done|solve_typing|simpl; solve_typing..]. }
      { solve_typing. } { simpl. reflexivity. }
      iIntros (vr). pe_simpl_subst.
      tyapply type_seq.
      { apply (type_sum_sumany_vplace_instr _ _ _ vb (Kb α) tyl 1%fin (ltsb α));
          [simpl; solve_typing|reflexivity|apply ltsb_wf_to|by fun_ext=> e; fun_ext=> mm; simpl; lia|
           simpl; set_solver|done]. }
      { solve_typing. } { simpl. reflexivity. }
      tyexact (type_jump (𝔅l:=[uniq_borₛ (intₛ i32); vplaceₛ (uniq_borₛ etₛ)]) _ _ _ [# vr]).
      { by apply elem_of_list_here. }
      { solve_typing. }
      { apply resolve_tctx_just. }
      { reflexivity. } }
    intros post [m0 []] mask π Hπ. rewrite /trans_tail /trans_upper /=. case_match; inv_fin i; [|intros i; inv_fin i; [|intros i; inv_fin i]]; simpl; intros; apply Hπ.
  Qed.

  (** [Left.0] or [Right.0] blocked: the second field is at the same address in both variants
      (the payloads of the tagged layout are at the same offset, [Kr1_vexpr]). *)
  Local Definition ltsc κ : hlist lty El :=
    +[StructLty PL +[UniqBlocked i32t κ; OfTy i32t]; StructLty PL +[UniqBlocked i32t κ; OfTy i32t]].

  Local Notation K10 α := (PUniq α (PSum EL tyl 1%fin w0 (PField PL +[] PHole +[OfTy i32t]))).
  Local Notation Kr α j := (PUniq α (PSum EL (sumany_tyl (ltsc α)) j w0
    (PField PL +[UniqBlocked i32t α] PHole +[]))).

  Lemma ltsc_wf_to α κ (i: fin 2) :
    lty_wf_to (pctx_pos (Kb α)) (SumLty EL tyl i (ltsc κ +!! i)) (SumAnyLty EL (ltsc κ)).
  Proof.
    apply lty_wf_to_sum_sumany_uk; [done|by right; right|intros j; apply _| |].
    - intros j p. inv_fin j; [done|]. intros j. inv_fin j; [done|]. intros j. inv_fin j.
    - intros j _. inv_fin j; [|intros j; inv_fin j; [|intros j; inv_fin j]];
        simpl; split_and!; try done; first [apply _|apply TCForall_Forall; apply _].
  Qed.

  (** The address of a field of a payload does not depend on the variant of the downcast. *)
  Local Lemma pe_addr_downcast o o' k (i j: nat) p :
    pe_addr (PEField o' k (PEField o MKThin (PEDowncast i p))) =
    pe_addr (PEField o' k (PEField o MKThin (PEDowncast j p))).
  Proof. reflexivity. Qed.

  (** The place [( *r).1] of the payload at [Left] is at the address of the one at [Right]. *)
  Lemma Kr1_vexpr α (vb: val) :
    pe_addr ((PEVal vb) .*{etₛ} .as[0] .[enum_offset EL El 0] .[struct_offset PL Pl 1]) = pctx_vexpr (Kr α 1%fin) vb.
  Proof.
    have Hoffset : enum_offset EL El 1 = enum_offset EL El 0 by vm_compute.
    rewrite /pctx_vexpr. cbn [pctx_place andb]. rewrite Hoffset.
    cbn [struct_goffset app length]. apply pe_addr_downcast.
  Qed.

  (*
  ```
  fn get_snd<'a>(r: &'a mut Either<(i32, i32), (i32, i32)>) -> (&'a mut i32, i32) {
      let x = match *r { Left((ref mut x, _)) | Right((ref mut x, _)) => x };  // join at k
      // k: the payload's second field, read at the variant of *r
      (x, ( *r).1)
  }   // r is given up
  ```
  *)
  Definition get_snd (m: mty) (α: lft) (kr vb: val) : expr := (
    Skip;;                                          (* r as a place *)
    letcont: "k" ["x"] :=
      Seq Skip Skip;;                               (* the variant of *r *)
      let: "y" := !ᶜ{ty_mty i32t} (pe_addr ((PEVal vb) .*{etₛ} .as[0] .[enum_offset EL El 0] .[struct_offset PL Pl 1])) in
      (Skip;; #☠);;                                 (* give up r *)
      jump: kr ["x"; "y"] in
    case: GetDiscr m (pe_addr ((PEVal vb) .*{etₛ})) of
      [ Seq Skip Skip;;                             (* unfold the payload *)
        let: "x" := &ᵘ (pe_ptr ((PEVal vb) .*{etₛ} .as[0] .[enum_offset EL El 0] .[struct_offset PL Pl 0])) in
        Seq Skip Skip;;                             (* join *)
        jump: "k" ["x"];
        Seq Skip Skip;;
        let: "x" := &ᵘ (pe_ptr ((PEVal vb) .*{etₛ} .as[1] .[enum_offset EL El 1] .[struct_offset PL Pl 0])) in
        Seq Skip Skip;;
        jump: "k" ["x"] ])%E.

  Local Definition ret_xy :
    predl_trans' [uniq_borₛ (intₛ i32); intₛ i32] (Π! [uniq_borₛ (intₛ i32); intₛ i32]) :=
    λ post xl, post xl.

  (** After the join at [UniqLty (SumAnyLty EL (ltsc α)) α], the case on the variant of the value
      ([type_sumany_vplace_elim]) gives the sum place at each variant, where the unblocked second
      field of the payload is read ([type_read_place_instr]) and [r] is given up. *)
  Lemma get_snd_type ϝ α (kr vb: val) :
    let I := InvCtx [] ϝ AtomicClosed in
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] I
        [kr ◁cont{[ϝ ⊑ₗ []], I, λ v: vec val 2, +[vhd v ◁ᵥ &uniq{α} i32t; vhd (vtl v) ◁ᵥ i32t] } ret_xy]
        +[vb ◁ᵥ &uniq{α} et] (get_snd (syn_mty etₛ) α kr vb)
        (λ post '-[_], λ mask π, ∀ x y, post -[x; y] mask π)%type.
  Proof.
    intros I. rewrite /get_snd.
    remember (syn_mty etₛ) as m eqn:Hm.
    tyapply typed_body_impl; last first. {
    tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vb α et). }
    { solve_typing. } { reflexivity. }
    iApply (type_cont_norec [BNamed "x"]
      (λ v: vec val 1, +[vb ◁ₗ pctx_plug (Kb α) (SumAnyLty EL (ltsc α)); vhd v ◁ᵥ &uniq{α} i32t])
      (λ (post: pred' (~~ (Π! [uniq_borₛ (intₛ i32); intₛ i32]))) _, λ mask π,
        ∀ x y, post -[x; y] mask π) [ϝ ⊑ₗ []] I).
    2: { iIntros (k v). inv_vec v=> vr. pe_simpl_subst.
      tyapply typed_body_impl; last first.
      { (* the variant of *r *)
        iApply (type_sumany_vplace_elim _ _ _ _ vb (Kb α) (ltsc α) +[vr ◁ᵥ &uniq{α} i32t] _
          (λ _ (post: pred' (~~ (Π! [uniq_borₛ (intₛ i32); intₛ i32]))) _, λ mask π,
            ∀ x y, post -[x; y] mask π));
          [simpl; solve_typing|].
        iIntros (j). inv_fin j; [|intros j; inv_fin j; [|intros j; inv_fin j]].
        - (* Left: read Left.1, give up r *)
          tyapply typed_body_impl; last first. {
          tylet (apply (type_read_place_instr _ _ _ vb (Kr α 0%fin) (OfTy i32t) i32t static);
              [by constructor|apply _|solve_typing|solve_typing]).
          iIntros (vy). pe_simpl_subst.
          tyseq (apply (type_giveup_vplace_uniq_instr _ _ _ vb α
              (SumLty EL (sumany_tyl (ltsc α)) 0%fin (StructLty PL +[UniqBlocked i32t α; OfTy i32t])));
              [solve_typing|simpl; solve_typing|done]).
          tyexact (type_jump (𝔅l:=[uniq_borₛ (intₛ i32); intₛ i32]) _ _ _ [# vr; vy]).
          { by apply elem_of_list_here. }
          { solve_typing. }
          { apply resolve_tctx_just. }
          { reflexivity. } }
          intros post [x [y []]] mask π Hπ. rewrite /trans_tail /trans_upper /=. intros. apply Hπ.
        - (* Right: read Right.1 (the same address), give up r *)
          rewrite (Kr1_vexpr α vb).
          tyapply typed_body_impl; last first. {
          tylet (apply (type_read_place_instr _ _ _ vb (Kr α 1%fin) (OfTy i32t) i32t static);
              [by constructor|apply _|solve_typing|solve_typing]).
          iIntros (vy). pe_simpl_subst.
          tyseq (apply (type_giveup_vplace_uniq_instr _ _ _ vb α
              (SumLty EL (sumany_tyl (ltsc α)) 1%fin (StructLty PL +[UniqBlocked i32t α; OfTy i32t])));
              [solve_typing|simpl; solve_typing|done]).
          tyexact (type_jump (𝔅l:=[uniq_borₛ (intₛ i32); intₛ i32]) _ _ _ [# vr; vy]).
          { by apply elem_of_list_here. }
          { solve_typing. }
          { apply resolve_tctx_just. }
          { reflexivity. } }
          intros post [x [y []]] mask π Hπ. rewrite /trans_tail /trans_upper /=. intros. apply Hπ. }
      intros post [? [? []]] mask π Hπ. rewrite /trans_tail /trans_upper /=. case_match. intros. apply Hπ. }
    iIntros (k). pe_simpl_subst. rewrite Hm.
    iApply (type_case_vplace_deep _ _ _ _ vb (Kb α) tyl +[] _ _ -[_; _]); [simpl; solve_typing|].
    iSplitL; [|iSplitL; [|done]].
    - (* Left((ref mut x, _)) *)
      tyapply type_seq.
      { apply (type_unfold_vplace_struct_instr _ _ _ vb PL (Ks0 α) +[i32t; i32t]). simpl. solve_typing. }
      { solve_typing. } { simpl. reflexivity. }
      tyapply type_let.
      { apply (type_borrow_place_instr _ _ _ vb (K0 α) α i32t); [done|solve_typing|simpl; solve_typing..]. }
      { solve_typing. } { simpl. reflexivity. }
      iIntros (vr). pe_simpl_subst.
      tyapply type_seq.
      { apply (type_sum_sumany_vplace_instr _ _ _ vb (Kb α) tyl 0%fin (ltsc α));
          [simpl; solve_typing|reflexivity|apply ltsc_wf_to|by fun_ext=> e; fun_ext=> mm; simpl; lia|
           simpl; set_solver|done]. }
      { solve_typing. } { simpl. reflexivity. }
      tyexact (type_jump (𝔅l:=[vplaceₛ (uniq_borₛ etₛ); uniq_borₛ (intₛ i32)]) _ _ _ [# vr]).
      { by apply elem_of_list_here. }
      { solve_typing. }
      { apply resolve_tctx_just. }
      { reflexivity. }
    - (* Right((ref mut x, _)) *)
      tyapply type_seq.
      { apply (type_unfold_vplace_struct_instr _ _ _ vb PL (Ks1 α) +[i32t; i32t]). simpl. solve_typing. }
      { solve_typing. } { simpl. reflexivity. }
      tyapply type_let.
      { apply (type_borrow_place_instr _ _ _ vb (K10 α) α i32t); [done|solve_typing|simpl; solve_typing..]. }
      { solve_typing. } { simpl. reflexivity. }
      iIntros (vr). pe_simpl_subst.
      tyapply type_seq.
      { apply (type_sum_sumany_vplace_instr _ _ _ vb (Kb α) tyl 1%fin (ltsc α));
          [simpl; solve_typing|reflexivity|apply ltsc_wf_to|by fun_ext=> e; fun_ext=> mm; simpl; lia|
           simpl; set_solver|done]. }
      { solve_typing. } { simpl. reflexivity. }
      tyexact (type_jump (𝔅l:=[vplaceₛ (uniq_borₛ etₛ); uniq_borₛ (intₛ i32)]) _ _ _ [# vr]).
      { by apply elem_of_list_here. }
      { solve_typing. }
      { apply resolve_tctx_just. }
      { reflexivity. } }
    intros post [m0 []] mask π Hπ. rewrite /trans_tail /trans_upper /=. case_match; inv_fin i; [|intros i; inv_fin i; [|intros i; inv_fin i]]; simpl; intros; apply Hπ.
  Qed.
  (** The second field of the payload left by [ltsb]: [Left.1] and [Right.0] (different
      addresses). *)
  Local Notation Kl1 α := (PUniq α (PSum EL (sumany_tyl (ltsb α)) 0%fin w0
    (PField PL +[UniqBlocked i32t α] PHole +[]))).
  Local Notation Kr0 α := (PUniq α (PSum EL (sumany_tyl (ltsb α)) 1%fin w0
    (PField PL +[] PHole +[UniqBlocked i32t α]))).

  (*
  ```
  fn get_other<'a>(r: &'a mut Either<(i32, i32), (i32, i32)>) -> (&'a mut i32, i32) {
      let x = match *r { Left((ref mut x, _)) | Right((_, ref mut x)) => x };  // join at k
      // k: match again, reading the field that is not borrowed
      match *r { Left((_, y)) => (x, y), Right((y, _)) => (x, y) }
  }   // r is given up
  ```
  *)
  Definition get_other (m: mty) (α: lft) (kr vb: val) : expr := (
    Skip;;                                          (* r as a place *)
    letcont: "k" ["x"] :=
      case: GetDiscr m (pe_addr ((PEVal vb) .*{etₛ})) of
        [ let: "y" := !ᶜ{ty_mty i32t} (pe_addr ((PEVal vb) .*{etₛ} .as[0] .[enum_offset EL El 0] .[struct_offset PL Pl 1])) in
          (Skip;; #☠);;                             (* give up r *)
          jump: kr ["x"; "y"];
          let: "y" := !ᶜ{ty_mty i32t} (pe_addr ((PEVal vb) .*{etₛ} .as[1] .[enum_offset EL El 1] .[struct_offset PL Pl 0])) in
          (Skip;; #☠);;
          jump: kr ["x"; "y"] ] in
    case: GetDiscr m (pe_addr ((PEVal vb) .*{etₛ})) of
      [ Seq Skip Skip;;                             (* unfold the payload *)
        let: "x" := &ᵘ (pe_ptr ((PEVal vb) .*{etₛ} .as[0] .[enum_offset EL El 0] .[struct_offset PL Pl 0])) in
        Seq Skip Skip;;                             (* join *)
        jump: "k" ["x"];
        Seq Skip Skip;;
        let: "x" := &ᵘ (pe_ptr ((PEVal vb) .*{etₛ} .as[1] .[enum_offset EL El 1] .[struct_offset PL Pl 1])) in
        Seq Skip Skip;;
        jump: "k" ["x"] ])%E.

  (** After the join at [UniqLty (SumAnyLty EL (ltsb α)) α], a runtime case on the discriminant
      of the joined referent ([type_case_vplace_sumany_deep], [Uniq] mode) gives the sum place at
      each variant, with different code: [Left.1] is read at [Left] and [Right.0] at [Right]
      ([type_read_place_instr]); [r] is given up at the sum place. *)
  Lemma get_other_type ϝ α (kr vb: val) :
    let I := InvCtx [] ϝ AtomicClosed in
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] I
        [kr ◁cont{[ϝ ⊑ₗ []], I, λ v: vec val 2, +[vhd v ◁ᵥ &uniq{α} i32t; vhd (vtl v) ◁ᵥ i32t] } ret_xy]
        +[vb ◁ᵥ &uniq{α} et] (get_other (syn_mty etₛ) α kr vb)
        (λ post '-[_], λ mask π, ∀ x y, post -[x; y] mask π)%type.
  Proof.
    intros I. rewrite /get_other.
    remember (syn_mty etₛ) as m eqn:Hm.
    tyapply typed_body_impl; last first. {
    tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vb α et). }
    { solve_typing. } { simpl. reflexivity. }
    iApply (type_cont_norec [BNamed "x"]
      (λ v: vec val 1, +[vb ◁ₗ pctx_plug (Kb α) (SumAnyLty EL (ltsb α)); vhd v ◁ᵥ &uniq{α} i32t])
      (λ (post: pred' (~~ (Π! [uniq_borₛ (intₛ i32); intₛ i32]))) _, λ mask π,
        ∀ x y, post -[x; y] mask π) [ϝ ⊑ₗ []] I).
    2: { iIntros (k v). inv_vec v=> vr. pe_simpl_subst. rewrite Hm.
      tyapply typed_body_impl; last first.
      { (* the case on the discriminant of *r *)
        iApply (type_case_vplace_sumany_deep _ _ _ _ vb (Kb α) (ltsb α) +[vr ◁ᵥ &uniq{α} i32t] _ _
          -[_; _]); [apply sumany_discr_tagged|simpl; solve_typing|].
        iSplitL; [|iSplitL; [|done]].
        - (* Left: read Left.1, give up r *)
          tyapply type_let.
          { apply (type_read_place_instr _ _ _ vb (Kl1 α) (OfTy i32t) i32t static);
              [by constructor|apply _|solve_typing|solve_typing]. }
          { solve_typing. } { simpl. reflexivity. }
          iIntros (vy). pe_simpl_subst.
          tyapply type_seq.
          { apply (type_giveup_vplace_uniq_instr _ _ _ vb α
              (SumLty EL (sumany_tyl (ltsb α)) 0%fin (StructLty PL +[UniqBlocked i32t α; OfTy i32t])));
              [solve_typing|simpl; solve_typing|done]. }
          { solve_typing. } { simpl. reflexivity. }
          tyexact (type_jump (𝔅l:=[uniq_borₛ (intₛ i32); intₛ i32]) _ _ _ [# vr; vy]).
          { by apply elem_of_list_here. }
          { solve_typing. }
          { apply resolve_tctx_just. }
          { simpl. reflexivity. }
        - (* Right: read Right.0, give up r *)
          tyapply type_let.
          { apply (type_read_place_instr _ _ _ vb (Kr0 α) (OfTy i32t) i32t static);
              [by constructor|apply _|solve_typing|solve_typing]. }
          { solve_typing. } { simpl. reflexivity. }
          iIntros (vy). pe_simpl_subst.
          tyapply type_seq.
          { apply (type_giveup_vplace_uniq_instr _ _ _ vb α
              (SumLty EL (sumany_tyl (ltsb α)) 1%fin (StructLty PL +[OfTy i32t; UniqBlocked i32t α])));
              [solve_typing|simpl; solve_typing|done]. }
          { solve_typing. } { simpl. reflexivity. }
          tyexact (type_jump (𝔅l:=[uniq_borₛ (intₛ i32); intₛ i32]) _ _ _ [# vr; vy]).
          { by apply elem_of_list_here. }
          { solve_typing. }
          { apply resolve_tctx_just. }
          { simpl. reflexivity. } }
      intros post [? [? []]] mask π Hπ. rewrite /trans_tail /trans_upper /=. case_match;
        inv_fin i; [|intros i; inv_fin i; [|intros i; inv_fin i]]; simpl; intros; apply Hπ. }
    iIntros (k). pe_simpl_subst. rewrite Hm.
    iApply (type_case_vplace_deep _ _ _ _ vb (Kb α) tyl +[] _ _ -[_; _]); [simpl; solve_typing|].
    iSplitL; [|iSplitL; [|done]].
    - (* Left((ref mut x, _)) *)
      tyapply type_seq.
      { apply (type_unfold_vplace_struct_instr _ _ _ vb PL (Ks0 α) +[i32t; i32t]). simpl. solve_typing. }
      { solve_typing. } { simpl. reflexivity. }
      tyapply type_let.
      { apply (type_borrow_place_instr _ _ _ vb (K0 α) α i32t); [done|solve_typing|simpl; solve_typing..]. }
      { solve_typing. } { simpl. reflexivity. }
      iIntros (vr). pe_simpl_subst.
      tyapply type_seq.
      { apply (type_sum_sumany_vplace_instr _ _ _ vb (Kb α) tyl 0%fin (ltsb α));
          [simpl; solve_typing|reflexivity|apply ltsb_wf_to|by fun_ext=> e; fun_ext=> mm; simpl; lia|
           simpl; set_solver|done]. }
      { solve_typing. } { simpl. reflexivity. }
      tyexact (type_jump (𝔅l:=[vplaceₛ (uniq_borₛ etₛ); uniq_borₛ (intₛ i32)]) _ _ _ [# vr]).
      { by apply elem_of_list_here. }
      { solve_typing. }
      { apply resolve_tctx_just. }
      { simpl. reflexivity. }
    - (* Right((_, ref mut x)) *)
      tyapply type_seq.
      { apply (type_unfold_vplace_struct_instr _ _ _ vb PL (Ks1 α) +[i32t; i32t]). simpl. solve_typing. }
      { solve_typing. } { simpl. reflexivity. }
      tyapply type_let.
      { apply (type_borrow_place_instr _ _ _ vb (K1 α) α i32t); [done|solve_typing|simpl; solve_typing..]. }
      { solve_typing. } { simpl. reflexivity. }
      iIntros (vr). pe_simpl_subst.
      tyapply type_seq.
      { apply (type_sum_sumany_vplace_instr _ _ _ vb (Kb α) tyl 1%fin (ltsb α));
          [simpl; solve_typing|reflexivity|apply ltsb_wf_to|by fun_ext=> e; fun_ext=> mm; simpl; lia|
           simpl; set_solver|done]. }
      { solve_typing. } { simpl. reflexivity. }
      tyexact (type_jump (𝔅l:=[vplaceₛ (uniq_borₛ etₛ); uniq_borₛ (intₛ i32)]) _ _ _ [# vr]).
      { by apply elem_of_list_here. }
      { solve_typing. }
      { apply resolve_tctx_just. }
      { simpl. reflexivity. } }
    intros post [m0 []] mask π Hπ. rewrite /trans_tail /trans_upper /=. case_match; inv_fin i; [|intros i; inv_fin i; [|intros i; inv_fin i]]; simpl; intros; apply Hπ.
  Qed.
  (** * Owned: the same at an owned place

      [e: Either<(i32, i32), (i32, i32)>] owned ([vx ◁ₗown{n} …]), the arms reborrowing [Left.0]
      or [Right.1] at a lifetime [α] of the caller. *)
  Local Definition Ko0 n : pctx (intₛ i32) (boxₛ etₛ) :=
    POwn n (PSum EL tyl 0%fin w0 (PField PL +[] PHole +[OfTy i32t])).
  Local Definition Ko1 n : pctx (intₛ i32) (boxₛ etₛ) :=
    POwn n (PSum EL tyl 1%fin w0 (PField PL +[OfTy i32t] PHole +[])).
  Local Notation Kol1 n α := (POwn n (PSum EL (sumany_tyl (ltsb α)) 0%fin w0
    (PField PL +[UniqBlocked i32t α] PHole +[]))).
  Local Notation Kor0 n α := (POwn n (PSum EL (sumany_tyl (ltsb α)) 1%fin w0
    (PField PL +[] PHole +[UniqBlocked i32t α]))).

  Lemma ltsb_own_wf_to κ n (tyl': typel El) (i: fin 2) :
    lty_wf_to (pctx_pos (POwn n (PHole (𝔅:=etₛ)))) (SumLty EL tyl' i (ltsb κ +!! i))
      (SumAnyLty EL (ltsb κ)).
  Proof.
    apply lty_wf_to_sum_sumany; [done|done|intros j; apply _| |].
    - intros j p. inv_fin j; [done|]. intros j. inv_fin j; [done|]. intros j. inv_fin j.
    - intros j _. inv_fin j; [|intros j; inv_fin j; [|intros j; inv_fin j]];
        simpl; split_and!; try done; first [apply _|apply TCForall_Forall; apply _].
  Qed.

  (*
  ```
  // e: Either<(i32, i32), (i32, i32)> owned, 'a a lifetime of the caller
  let x: &'a mut i32 = match e { Left((ref mut x, _)) | Right((_, ref mut x)) => x };  // join at k
  // k: match again, reading the field that is not borrowed
  let y = match e { Left((_, y)) => y, Right((y, _)) => y };
  (x, y, e)
  ```
  *)
  Definition own_other (m: mty) (n: nat) (α: lft) (kn vx: val) : expr := (
    letcont: "k" ["x"] :=
      case: GetDiscr m (pe_addr ((PEVal vx) .*{etₛ})) of
        [ let: "y" := !ᶜ{ty_mty i32t} (pe_addr ((PEVal vx) .*{etₛ} .as[0] .[enum_offset EL El 0] .[struct_offset PL Pl 1])) in
          jump: kn ["x"; "y"];
          let: "y" := !ᶜ{ty_mty i32t} (pe_addr ((PEVal vx) .*{etₛ} .as[1] .[enum_offset EL El 1] .[struct_offset PL Pl 0])) in
          jump: kn ["x"; "y"] ] in
    case: GetDiscr m (pe_addr ((PEVal vx) .*{etₛ})) of
      [ let: "x" := &ᵘ (pe_ptr ((PEVal vx) .*{etₛ} .as[0] .[enum_offset EL El 0] .[struct_offset PL Pl 0])) in jump: "k" ["x"];
        let: "x" := &ᵘ (pe_ptr ((PEVal vx) .*{etₛ} .as[1] .[enum_offset EL El 1] .[struct_offset PL Pl 1])) in jump: "k" ["x"] ])%E.

  Local Definition ret_xye :
    predl_trans' [uniq_borₛ (intₛ i32); intₛ i32; oplaceₛ etₛ]
      (Π! [uniq_borₛ (intₛ i32); intₛ i32; oplaceₛ etₛ]) :=
    λ post xl, post xl.

  (** After the join at [SumAnyLty EL (ltsb α)], the case on the discriminant of the owned enum
      at any variant ([type_case_vplace_sumany_deep]) reads [Left.1] at [Left] and [Right.0] at
      [Right]; the paths join again ([tctx_oplace_sum_sumany]) before returning. *)
  Lemma own_other_type ϝ α n (kn vx: val) :
    let I := InvCtx [] ϝ AtomicClosed in
    let T' := λ v: vec val 2, +[vhd v ◁ᵥ &uniq{α} i32t; vhd (vtl v) ◁ᵥ i32t;
      vx ◁ₗown{n} SumAnyLty EL (ltsb α)] in
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] I [kn ◁cont{[ϝ ⊑ₗ []], I, T'} ret_xye]
        +[vx ◁ₗown{n} OfTy et] (own_other (syn_mty etₛ) n α kn vx)
        (λ post '-[_], λ mask π, ∀ x y z, post -[x; y; z] mask π)%type.
  Proof.
    intros I T'. rewrite /own_other.
    remember (syn_mty etₛ) as m eqn:Hm.
    iApply (type_cont_norec [BNamed "x"]
      (λ v: vec val 1, +[vx ◁ₗown{n} SumAnyLty EL (ltsb α); vhd v ◁ᵥ &uniq{α} i32t])
      (λ (post: pred' (~~ (Π! [uniq_borₛ (intₛ i32); intₛ i32; oplaceₛ etₛ]))) _, λ mask π,
        ∀ x y z, post -[x; y; z] mask π) [ϝ ⊑ₗ []] I).
    2: { iIntros (k v). inv_vec v=> vr. pe_simpl_subst. rewrite Hm.
      tyapply typed_body_impl; last first.
      { (* the case on the discriminant of e *)
        iApply (type_case_vplace_sumany_deep _ _ _ _ vx (POwn n PHole) (ltsb α) +[vr ◁ᵥ &uniq{α} i32t] _ _
          -[_; _]); [apply sumany_discr_tagged|simpl; solve_typing|].
        iSplitL; [|iSplitL; [|done]].
        - (* Left: read Left.1 *)
          tyapply type_let.
          { apply (type_read_place_instr _ _ _ vx (Kol1 n α) (OfTy i32t) i32t static);
              [by constructor|apply _|solve_typing|solve_typing]. }
          { solve_typing. } { simpl. reflexivity. }
          iIntros (vy). pe_simpl_subst.
          tyapply typed_body_tctx_incl.
          { eapply tctx_incl_tail. eapply (tctx_incl_frame_r +[_] +[_]).
            apply (tctx_oplace_sum_sumany _ _ vx n PHole (sumany_tyl (ltsb α)) 0%fin (ltsb α)).
            - reflexivity.
            - apply ltsb_own_wf_to.
            - intros j e mm. inv_fin j; [done|]. intros j. inv_fin j; [done|]. intros j. inv_fin j. }
          tyexact (type_jump (𝔅l:=[uniq_borₛ (intₛ i32); intₛ i32; oplaceₛ etₛ]) _ _ _ [# vr; vy]).
          { by apply elem_of_list_here. }
          { solve_typing. }
          { apply resolve_tctx_just. }
          { simpl. reflexivity. }
        - (* Right: read Right.0 *)
          tyapply type_let.
          { apply (type_read_place_instr _ _ _ vx (Kor0 n α) (OfTy i32t) i32t static);
              [by constructor|apply _|solve_typing|solve_typing]. }
          { solve_typing. } { simpl. reflexivity. }
          iIntros (vy). pe_simpl_subst.
          tyapply typed_body_tctx_incl.
          { eapply tctx_incl_tail. eapply (tctx_incl_frame_r +[_] +[_]).
            apply (tctx_oplace_sum_sumany _ _ vx n PHole (sumany_tyl (ltsb α)) 1%fin (ltsb α)).
            - reflexivity.
            - apply ltsb_own_wf_to.
            - intros j e mm. inv_fin j; [done|]. intros j. inv_fin j; [done|]. intros j. inv_fin j. }
          tyexact (type_jump (𝔅l:=[uniq_borₛ (intₛ i32); intₛ i32; oplaceₛ etₛ]) _ _ _ [# vr; vy]).
          { by apply elem_of_list_here. }
          { solve_typing. }
          { apply resolve_tctx_just. }
          { simpl. reflexivity. } }
      intros post [? [? []]] mask π Hπ. rewrite /trans_tail /trans_upper /=. case_match;
        inv_fin i; [|intros i; inv_fin i; [|intros i; inv_fin i]]; simpl; intros; apply Hπ. }
    iIntros (k). pe_simpl_subst. rewrite Hm.
    tyapply typed_body_impl; last first.
    { iApply (type_case_vplace_deep _ _ _ _ vx (POwn n PHole) tyl +[] _ _ -[_; _]); [simpl; solve_typing|].
    iSplitL; [|iSplitL; [|done]].
    - (* Left((ref mut x, _)) *)
      tyapply typed_body_tctx_incl.
      { apply (tctx_unfold_oplace_struct _ _ vx n PL (PSum EL tyl 0%fin w0 PHole) +[i32t; i32t]). }
      tyapply type_let.
      { apply (type_borrow_place_instr _ _ _ vx (Ko0 n) α i32t); [done|solve_typing..]. }
      { solve_typing. } { simpl. reflexivity. }
      iIntros (vr). pe_simpl_subst.
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_tail. apply (tctx_oplace_sum_sumany _ _ vx n PHole tyl 0%fin (ltsb α)).
        - reflexivity.
        - apply ltsb_own_wf_to.
        - intros j e mm. inv_fin j; [done|]. intros j. inv_fin j; [done|]. intros j. inv_fin j. }
      tyexact (type_jump (𝔅l:=[oplaceₛ etₛ; uniq_borₛ (intₛ i32)]) _ _ _ [# vr]).
      { by apply elem_of_list_here. }
      { solve_typing. }
      { apply resolve_tctx_just. }
      { simpl. reflexivity. }
    - (* Right((_, ref mut x)) *)
      tyapply typed_body_tctx_incl.
      { apply (tctx_unfold_oplace_struct _ _ vx n PL (PSum EL tyl 1%fin w0 PHole) +[i32t; i32t]). }
      tyapply type_let.
      { apply (type_borrow_place_instr _ _ _ vx (Ko1 n) α i32t); [done|solve_typing..]. }
      { solve_typing. } { simpl. reflexivity. }
      iIntros (vr). pe_simpl_subst.
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_tail. apply (tctx_oplace_sum_sumany _ _ vx n PHole tyl 1%fin (ltsb α)).
        - reflexivity.
        - apply ltsb_own_wf_to.
        - intros j e mm. inv_fin j; [done|]. intros j. inv_fin j; [done|]. intros j. inv_fin j. }
      tyexact (type_jump (𝔅l:=[oplaceₛ etₛ; uniq_borₛ (intₛ i32)]) _ _ _ [# vr]).
      { by apply elem_of_list_here. }
      { solve_typing. }
      { apply resolve_tctx_just. }
      { simpl. reflexivity. } }
    intros post [[[[l bs] x0] ζm] []] mask π Hπ.
    destruct x0 as [a|[a|[]]]; rewrite /trans_upper /trans_tail /=; intros; apply Hπ.
  Qed.

  (** * A join of a reborrow with no borrow, below a unique borrow *)

  (** The referent after the join: [Left.0] blocked at variant [Left], nothing at [Right]. *)
  Local Definition ltsa κ : hlist lty El := +[StructLty PL +[UniqBlocked i32t κ; OfTy i32t]; OfTy pt].

  Lemma ltsa_wf_to α κ (i: fin 2) :
    lty_wf_to (pctx_pos (Kb α)) (SumLty EL tyl i (ltsa κ +!! i)) (SumAnyLty EL (ltsa κ)).
  Proof.
    apply lty_wf_to_sum_sumany_uk; [done|by right; right|intros j; apply _| |].
    - intros j p. inv_fin j; [done|]. intros j. inv_fin j; [done|]. intros j. inv_fin j.
    - intros j _. inv_fin j; [|intros j; inv_fin j; [|intros j; inv_fin j]];
        simpl; split_and!; try done; first [apply _|apply TCForall_Forall; apply _].
  Qed.

  (*
  ```
  fn join_skip<'a>(b: &'a mut Either<(i32, i32), (i32, i32)>) -> &'a mut Either<…> {
      { match *b { Left((ref mut x, _)) => { … }, Right(_) => { } } }  // join at k
      // k: κ ends: *b is whole again
      b
  }
  ```
  *)
  Definition join_skip_uniq (m: mty) (α: lft) (kr vb: val) : expr := (
    Skip;;                                          (* b as a place *)
    Newlft;;
    letcont: "k" [] :=
      case: GetDiscr m (pe_addr ((PEVal vb) .*{etₛ})) of
        [ Endlft;;
          Seq Skip Skip;;                           (* fold the payload *)
          Seq Skip Skip;;                           (* fold *b *)
          jump: kr [vb];
          Endlft;;
          Seq Skip Skip;;                           (* fold *b *)
          jump: kr [vb] ] in
    case: GetDiscr m (pe_addr ((PEVal vb) .*{etₛ})) of
      [ Seq Skip Skip;;                             (* unfold the payload *)
        let: "x" := &ᵘ (pe_ptr ((PEVal vb) .*{etₛ} .as[0] .[enum_offset EL El 0] .[struct_offset PL Pl 0])) in
        Skip;;                                      (* resolve x *)
        Seq Skip Skip;;                             (* join *)
        jump: "k" [];
        skips 2 (Seq Skip Skip);;                   (* join, paying the receipts *)
        jump: "k" [] ])%E.

  (** An asymmetric join below a unique borrow: the path that reborrows [Left.0] at [κ] holds
      the receipts of the blocked leaf (two, one level below the borrow) and blocks [κ]; the
      other path holds neither, so its join pays the receipts with two steps and admits [κ] as
      [κ ⊑ pctx_blft (Kb α)]
      ([type_sum_sumany_vplace_skips_instr]). After the join, the case on the discriminant
      ([type_case_vplace_sumany_deep]) ends [κ] in each variant, unblocks [Left.0] and folds the
      referent back. *)
  Lemma join_skip_uniq_type ϝ α (kr vb: val) :
    let I := InvCtx [] ϝ AtomicClosed in
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] I
        [kr ◁cont{[ϝ ⊑ₗ []], I, λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} et] } ret_b]
        +[vb ◁ᵥ &uniq{α} et] (join_skip_uniq (syn_mty etₛ) α kr vb)
        (λ post '-[_], λ mask π, ∀ m, post m mask π)%type.
  Proof.
    intros I. rewrite /join_skip_uniq.
    remember (syn_mty etₛ) as m eqn:Hm.
    tyapply typed_body_impl; last first. {
    tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vb α et). }
    { solve_typing. } { reflexivity. }
    tyapply (type_newlft [ϝ]).
    iIntros (κ).
    iApply (type_cont_norec []
      (λ _: vec val 0, +[vb ◁ₗ pctx_plug (Kb α) (SumAnyLty EL (ltsa κ))])
      (λ (post: pred' (~~ (uniq_borₛ etₛ))) _, λ mask π, ∀ m, post m mask π) (κ ⊑ₗ [ϝ] :: [ϝ ⊑ₗ []]) I).
    2: { iIntros (k v). inv_vec v. pe_simpl_subst. rewrite Hm.
      tyapply typed_body_impl; last first.
      { iApply (type_case_vplace_sumany_deep _ _ _ _ vb (Kb α) (ltsa κ) +[] _ _ -[_; _]);
          [apply sumany_discr_tagged|simpl; solve_typing|].
        iSplitL; [|iSplitL; [|done]].
        - (* Left: end κ, Left.0 is unblocked *)
          tyapply (type_endlft _ _ _ _ κ).
          { solve_typing. }
          { apply (unblock_tctx_vplace_deep vb κ
              (PUniq α (PSum EL (sumany_tyl (ltsa κ)) 0%fin w0 (PField PL +[] PHole +[OfTy i32t]))) i32t);
              [done|simpl; solve_typing|apply unblock_tctx_nil]. }
          tyapply type_seq.
          { apply (type_fold_vplace_struct_instr _ _ _ vb PL
              (PUniq α (PSum EL (sumany_tyl (ltsa κ)) 0%fin w0 PHole)) +[i32t; i32t]). simpl. solve_typing. }
          { solve_typing. } { simpl. reflexivity. }
          tyapply type_seq.
          { apply (type_fold_vplace_sum_deep_instr (EL:=EL) _ _ _ vb (Kb α) tyl 0%fin). simpl. solve_typing. }
          { solve_typing. } { simpl. reflexivity. }
          tyapply typed_body_tctx_incl. { apply tctx_vplace_to_uniq. }
          tyexact (type_jump (𝔅l:=[uniq_borₛ etₛ]) _ _ _ [# vb]).
          { by apply elem_of_list_here. }
          { solve_typing. }
          { apply resolve_tctx_just. }
          { reflexivity. }
        - (* Right: end κ, nothing is blocked *)
          tyapply (type_endlft _ _ _ _ κ).
          { solve_typing. }
          { apply unblock_tctx_just. }
          tyapply type_seq.
          { apply (type_fold_vplace_sum_deep_instr (EL:=EL) _ _ _ vb (Kb α) tyl 1%fin). simpl. solve_typing. }
          { solve_typing. } { simpl. reflexivity. }
          tyapply typed_body_tctx_incl. { apply tctx_vplace_to_uniq. }
          tyexact (type_jump (𝔅l:=[uniq_borₛ etₛ]) _ _ _ [# vb]).
          { by apply elem_of_list_here. }
          { solve_typing. }
          { apply resolve_tctx_just. }
          { reflexivity. } }
      intros post [? []] mask π Hπ. rewrite /trans_tail /trans_upper /=. case_match;
        inv_fin i; [|intros i; inv_fin i; [|intros i; inv_fin i]]; simpl; intros;
        first [apply Hπ|destruct xl' as [? []]; simpl; intros; apply Hπ]. }
    iIntros (k). pe_simpl_subst. rewrite Hm.
    iApply (type_case_vplace_deep _ _ _ _ vb (Kb α) tyl +[] _ _ -[_; _]); [simpl; solve_typing|].
    iSplitL; [|iSplitL; [|done]].
    - (* Left((ref mut x, _)) *)
      tyapply type_seq.
      { apply (type_unfold_vplace_struct_instr _ _ _ vb PL (Ks0 α) +[i32t; i32t]). simpl. solve_typing. }
      { solve_typing. } { simpl. reflexivity. }
      tyapply type_let.
      { apply (type_borrow_place_instr _ _ _ vb (K0 α) κ i32t); [done|solve_typing|simpl; solve_typing..]. }
      { solve_typing. } { simpl. reflexivity. }
      iIntros (vr). pe_simpl_subst.
      tyapply type_seq.
      { apply (type_resolve_val_instr vr (&uniq{κ} i32t)). apply uniq_bor.uniq_resolve. solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_sum_sumany_vplace_instr _ _ _ vb (Kb α) tyl 0%fin (ltsa κ));
          [simpl; solve_typing|reflexivity|apply ltsa_wf_to|by fun_ext=> e; fun_ext=> mm; simpl; lia|
           simpl; set_solver|done]. }
      { solve_typing. } { simpl. reflexivity. }
      tyexact (type_jump (𝔅l:=[vplaceₛ (uniq_borₛ etₛ)]) _ _ _ [#]).
      { by apply elem_of_list_here. }
      { solve_typing. }
      { apply resolve_tctx_just. }
      { reflexivity. }
    - (* Right(_): the join pays the receipts and admits κ *)
      tyapply type_seq.
      { apply (type_sum_sumany_vplace_skips_instr _ _ _ vb (Kb α) tyl 1%fin (ltsa κ) 2);
          [simpl; solve_typing|reflexivity|apply ltsa_wf_to|simpl; lia|].
        apply lty_blk_ok_incl. simpl. constructor; [solve_typing|constructor]. }
      { solve_typing. } { simpl. reflexivity. }
      tyexact (type_jump (𝔅l:=[vplaceₛ (uniq_borₛ etₛ)]) _ _ _ [#]).
      { by apply elem_of_list_here. }
      { solve_typing. }
      { apply resolve_tctx_just. }
      { reflexivity. } }
    intros post [m0 []] mask π Hπ. rewrite /trans_tail /trans_upper /=. case_match; inv_fin i; [|intros i; inv_fin i; [|intros i; inv_fin i]]; simpl; intros; apply Hπ.
  Qed.
End sum_any_uniq.
