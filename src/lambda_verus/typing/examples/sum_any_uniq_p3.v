From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit sum value_ctx own uniq_util uniq_bor
  place_own place_puniq place_resolve place_deep place_sum place_sum_any place_sum_any_deep.
From lrust.typing Require Import tyapply elaborated_drop place_res_rslv place_read.
From lrust.lang Require Import lang notation new_delete.
Set Default Proof Using "Type".

(** * Joins below a unique borrow as continuations typed at several signatures

The programs of [examples/sum_any_uniq.v], with the join of the arms of a [match] on an enum
below a unique borrow a continuation typed at one signature per variant: at signature [i], the
referent is the sum place at variant [i] (with the field borrowed by that arm blocked), so the
code after the join is typed once per variant and no enum at any variant appears. The join
needs no step ([type_sum_sumany_vplace_instr] is not used), and the case on the variant of the
value after the join ([type_sumany_vplace_elim]) is not needed either: the code after the join
is typed at a known variant.

[join_uniq_multi]: [match *b { Left((ref mut x, _)) => …, Right((_, ref mut x)) => … }] at a
local lifetime [κ]; after the join, [κ] ends, the blocked field is unblocked and [*b] folded
back at each signature. [get_multi]: the reborrows at the lifetime of [r], [r] given up at the
sum place of each signature. [get_snd_multi]: the reborrows of [Left.0] and [Right.0], the
second field of the payload read at each signature.

A runtime case on the discriminant after the join is at a known variant at each signature, but
there is no rule for a case on a sum place (only on an enum leaf, [type_case_vplace_deep], and
on an enum at any variant, [type_case_vplace_sumany_deep]). In [get_other_multi],
[own_other_multi] and [join_skip_uniq_multi] the sum place of each signature is therefore
turned into an enum at any variant after the join ([type_sum_sumany_vplace_instr],
[tctx_oplace_sum_sumany], [type_sum_sumany_vplace_skips_instr]) and the case is typed at both
variants, once per signature (a lemma for the code after that conversion). In
[own_other_multi] the return continuation also has a signature per variant of the enum. *)

Section sum_any_uniq_p3.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  (* [(i32, i32)]. *)
  Local Definition PL := c_layout [MInt i32; MInt i32].
  Local Definition pₛ := (structₛ PL [intₛ i32; intₛ i32])%ST.
  Local Definition pt := struct_ty PL +[i32t; i32t].
  (* [Either<(i32, i32), (i32, i32)>], at the tagged layout. *)
  Local Definition El : syn_typel := [pₛ; pₛ].
  Local Definition EL := tagged_layout (syn_mty <$> El).
  Local Definition etₛ := (enumₛ EL El)%ST.
  Local Definition tyl : typel El := +[pt; pt].
  Local Definition et := enum_ty EL tyl.
  Local Definition w0 : ~~ pₛ := -[0%Z; 0%Z].

  Local Notation Kb α := (PUniq α (PHole (𝔅:=etₛ))).
  Local Notation Ks0 α := (PUniq α (PSum EL tyl 0%fin w0 PHole)).
  Local Notation Ks1 α := (PUniq α (PSum EL tyl 1%fin w0 PHole)).
  Local Notation K0 α := (PUniq α (PSum EL tyl 0%fin w0 (PField PL +[] PHole +[OfTy i32t]))).
  Local Notation K1 α := (PUniq α (PSum EL tyl 1%fin w0 (PField PL +[OfTy i32t] PHole +[]))).

  (** The places of the programs: the referent [*b] of the borrow [b], and the field [j] of the
      payload of the variant [i] of the enum at the place [r]. *)
  Local Notation Pb vb := ((PEVal vb) .*{etₛ}).
  Local Notation Pf r i j := (r .as[i] .[enum_off EL El i] .[struct_off PL [intₛ i32; intₛ i32] j]).

  Local Tactic Notation "tyseq'" tactic3(t) :=
    tyapply type_seq; [t|solve_typing|simpl; reflexivity|].
  Local Tactic Notation "tylet'" tactic3(t) :=
    tyapply type_let; [t|solve_typing|simpl; reflexivity|].

  Local Ltac closed_tac := lazymatch goal with |- Closed _ _ => solve_closed_pe end.

  Local Definition ret_b : predl_trans' [uniq_borₛ etₛ] (uniq_borₛ etₛ) := λ post '-[m], post m.

  (** The transformer of the continuations after the joins: any result. *)
  Local Definition ret_any {𝔄l 𝔅} : predl_trans' 𝔄l 𝔅 := λ post _, λ mask π, ∀ m, post m mask π.

  (*
  ```
  fn join<'a>(b: &'a mut Either<(i32, i32), (i32, i32)>) -> &'a mut Either<…> {
      { match *b { Left((ref mut x, _)) => …, Right((_, ref mut x)) => … } }  // join at k
      // k: x is dead (κ ends): *b is whole again
      b
  }
  ```
  *)
  Definition join_uniq_multi (m: mty) (α: lft) (kr vb: val) : expr := (
    Skip;;                                          (* b as a place *)
    Newlft;;
    letcont: "k" ["x"] :=
      Skip;;                                        (* resolve x *)
      Endlft;;
      Seq Skip Skip;;                               (* fold the payload *)
      Seq Skip Skip;;                               (* fold *b *)
      jump: kr [vb] in
    case: GetDiscr m (pe_addr (Pb vb)) of
      [ Seq Skip Skip;;                             (* unfold the payload *)
        let: "x" := &ᵘ (pe_ptr (Pf (Pb vb) 0 0)) in
        jump: "k" ["x"];
        Seq Skip Skip;;
        let: "x" := &ᵘ (pe_ptr (Pf (Pb vb) 1 1)) in
        jump: "k" ["x"] ])%E.

  (** The continuation [k] at two signatures: [*b] the sum place at [Left] with [Left.0]
      blocked at [κ], or at [Right] with [Right.1] blocked. *)
  Lemma join_uniq_multi_type ϝ α (kr vb: val) :
    let I := InvCtx [] ϝ AtomicClosed in
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] I
        [kr ◁cont{[ϝ ⊑ₗ []], I, λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} et] } ret_b]
        +[vb ◁ᵥ &uniq{α} et] (join_uniq_multi (syn_mty etₛ) α kr vb)
        (λ post '-[_], λ mask π, ∀ m, post m mask π)%type.
  Proof.
    intros I. rewrite /join_uniq_multi.
    remember (syn_mty etₛ) as m eqn:Hm.
    tyapply typed_body_impl; last first. {
    tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vb α et). }
    { solve_typing. } { reflexivity. }
    tyapply (type_newlft [ϝ]).
    iIntros (κ).
    iApply (type_cont_norec_multi [BNamed "x"]
      [CSig (κ ⊑ₗ [ϝ] :: [ϝ ⊑ₗ []]) I
         (λ v: vec val 1, +[vhd v ◁ᵥ &uniq{κ} i32t; vb ◁ₗ pctx_plug (K0 α) (UniqBlocked i32t κ)]) ret_any;
       CSig (κ ⊑ₗ [ϝ] :: [ϝ ⊑ₗ []]) I
         (λ v: vec val 1, +[vhd v ◁ᵥ &uniq{κ} i32t; vb ◁ₗ pctx_plug (K1 α) (UniqBlocked i32t κ)]) ret_any]).
    all: try closed_tac.
    2: { cbn [big_opL cs_L cs_I cs_T cs_tr length]. iSplit; [|iSplit; [|done]].
      - (* Left: x is dead, κ ends, Left.0 is unblocked, *b is folded back *)
        iIntros (k v). inv_vec v=> vr. pe_simpl_subst.
        tyapply typed_body_impl; last first. {
        tyseq (apply (type_resolve_val_instr vr (&uniq{κ} i32t)); apply uniq_bor.uniq_resolve;
          solve_typing).
        tyapply (type_endlft _ _ _ _ κ). { solve_typing. }
        { apply (unblock_tctx_vplace_deep vb κ (K0 α) i32t);
            [done|simpl; solve_typing|apply unblock_tctx_nil]. }
        tyseq (apply (type_fold_vplace_struct_instr _ _ _ vb PL (Ks0 α) +[i32t; i32t]); simpl;
          solve_typing).
        tyseq (apply (type_fold_vplace_sum_deep_instr (EL:=EL) _ _ _ vb (Kb α) tyl 0%fin); simpl;
          solve_typing).
        tyapply typed_body_tctx_incl. { apply tctx_vplace_to_uniq. }
        ty_jump_ret. }
        intros post [? [? []]] mask π Hπ. rewrite /trans_tail /trans_upper /=.
        repeat (first [intros [? []]|intro]); apply Hπ.
      - (* Right: the same with Right.1 *)
        iIntros (k v). inv_vec v=> vr. pe_simpl_subst.
        tyapply typed_body_impl; last first. {
        tyseq (apply (type_resolve_val_instr vr (&uniq{κ} i32t)); apply uniq_bor.uniq_resolve;
          solve_typing).
        tyapply (type_endlft _ _ _ _ κ). { solve_typing. }
        { apply (unblock_tctx_vplace_deep vb κ (K1 α) i32t);
            [done|simpl; solve_typing|apply unblock_tctx_nil]. }
        tyseq (apply (type_fold_vplace_struct_instr _ _ _ vb PL (Ks1 α) +[i32t; i32t]); simpl;
          solve_typing).
        tyseq (apply (type_fold_vplace_sum_deep_instr (EL:=EL) _ _ _ vb (Kb α) tyl 1%fin); simpl;
          solve_typing).
        tyapply typed_body_tctx_incl. { apply tctx_vplace_to_uniq. }
        ty_jump_ret. }
        intros post [? [? []]] mask π Hπ. rewrite /trans_tail /trans_upper /=.
        repeat (first [intros [? []]|intro]); apply Hπ. }
    iIntros (k). pe_simpl_subst. rewrite Hm.
    iApply (type_case_vplace_deep _ _ _ _ vb (Kb α) tyl +[] _ _ -[_; _]); [simpl; solve_typing|].
    iSplitL; [|iSplitL; [|done]].
    - (* Left((ref mut x, _)) *)
      tyseq' (apply (type_unfold_vplace_struct_instr _ _ _ vb PL (Ks0 α) +[i32t; i32t]); simpl;
        solve_typing).
      tylet' (apply (type_borrow_place_instr _ _ _ vb (K0 α) κ i32t);
        [done|solve_typing|simpl; solve_typing..]).
      iIntros (vr). pe_simpl_subst.
      jump_sig 0%nat.
    - (* Right((_, ref mut x)) *)
      tyseq' (apply (type_unfold_vplace_struct_instr _ _ _ vb PL (Ks1 α) +[i32t; i32t]); simpl;
        solve_typing).
      tylet' (apply (type_borrow_place_instr _ _ _ vb (K1 α) κ i32t);
        [done|solve_typing|simpl; solve_typing..]).
      iIntros (vr). pe_simpl_subst.
      jump_sig 1%nat. }
    intros post [m0 []] mask π Hπ. rewrite /trans_tail /trans_upper /=. case_match;
      inv_fin i; [|intros i; inv_fin i; [|intros i; inv_fin i]]; rewrite /ret_any /=; intros; apply Hπ.
  Qed.
  (*
  ```
  fn get<'a>(r: &'a mut Either<(i32, i32), (i32, i32)>) -> &'a mut i32 {
      match *r { Left((ref mut x, _)) | Right((_, ref mut x)) => x }  // join at k
  }   // r is given up
  ```
  *)
  Definition get_multi (m: mty) (α: lft) (kr vb: val) : expr := (
    Skip;;                                          (* r as a place *)
    letcont: "k" ["x"] :=
      (Skip;; #☠);;                                 (* give up r *)
      jump: kr ["x"] in
    case: GetDiscr m (pe_addr (Pb vb)) of
      [ Seq Skip Skip;;                             (* unfold the payload *)
        let: "x" := &ᵘ (pe_ptr (Pf (Pb vb) 0 0)) in
        jump: "k" ["x"];
        Seq Skip Skip;;
        let: "x" := &ᵘ (pe_ptr (Pf (Pb vb) 1 1)) in
        jump: "k" ["x"] ])%E.

  Local Definition ret_x : predl_trans' [uniq_borₛ (intₛ i32)] (uniq_borₛ (intₛ i32)) :=
    λ post '-[m], post m.

  (** The reborrows at the lifetime [α] of [r]; at each signature of [k], [r] is given up with
      the sum place of the variant as its referent ([type_giveup_vplace_uniq_instr]) and [x] is
      returned. *)
  Lemma get_multi_type ϝ α (kr vb: val) :
    let I := InvCtx [] ϝ AtomicClosed in
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] I
        [kr ◁cont{[ϝ ⊑ₗ []], I, λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} i32t] } ret_x]
        +[vb ◁ᵥ &uniq{α} et] (get_multi (syn_mty etₛ) α kr vb)
        (λ post '-[_], λ mask π, ∀ m, post m mask π)%type.
  Proof.
    intros I. rewrite /get_multi.
    remember (syn_mty etₛ) as m eqn:Hm.
    tyapply typed_body_impl; last first. {
    tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vb α et). }
    { solve_typing. } { reflexivity. }
    iApply (type_cont_norec_multi [BNamed "x"]
      [CSig [ϝ ⊑ₗ []] I
         (λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} i32t; vb ◁ₗ pctx_plug (K0 α) (UniqBlocked i32t α)]) ret_any;
       CSig [ϝ ⊑ₗ []] I
         (λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} i32t; vb ◁ₗ pctx_plug (K1 α) (UniqBlocked i32t α)]) ret_any]).
    all: try closed_tac.
    2: { cbn [big_opL cs_L cs_I cs_T cs_tr length]. iSplit; [|iSplit; [|done]].
      - (* Left: give up r with Left.0 blocked *)
        iIntros (k v). inv_vec v=> vr. pe_simpl_subst.
        tyapply typed_body_impl; last first. {
        tyseq (apply (type_giveup_vplace_uniq_instr _ _ _ vb α
            (SumLty EL tyl 0%fin (StructLty PL +[UniqBlocked i32t α; OfTy i32t])));
          [solve_typing|simpl; solve_typing|done]).
        ty_jump_ret. }
        intros post [? [? []]] mask π Hπ. rewrite /trans_tail /trans_upper /=. intros _. apply Hπ.
      - (* Right: give up r with Right.1 blocked *)
        iIntros (k v). inv_vec v=> vr. pe_simpl_subst.
        tyapply typed_body_impl; last first. {
        tyseq (apply (type_giveup_vplace_uniq_instr _ _ _ vb α
            (SumLty EL tyl 1%fin (StructLty PL +[OfTy i32t; UniqBlocked i32t α])));
          [solve_typing|simpl; solve_typing|done]).
        ty_jump_ret. }
        intros post [? [? []]] mask π Hπ. rewrite /trans_tail /trans_upper /=. intros _. apply Hπ. }
    iIntros (k). pe_simpl_subst. rewrite Hm.
    iApply (type_case_vplace_deep _ _ _ _ vb (Kb α) tyl +[] _ _ -[_; _]); [simpl; solve_typing|].
    iSplitL; [|iSplitL; [|done]].
    - (* Left((ref mut x, _)) *)
      tyseq' (apply (type_unfold_vplace_struct_instr _ _ _ vb PL (Ks0 α) +[i32t; i32t]); simpl;
        solve_typing).
      tylet' (apply (type_borrow_place_instr _ _ _ vb (K0 α) α i32t);
        [done|solve_typing|simpl; solve_typing..]).
      iIntros (vr). pe_simpl_subst.
      jump_sig 0%nat.
    - (* Right((_, ref mut x)) *)
      tyseq' (apply (type_unfold_vplace_struct_instr _ _ _ vb PL (Ks1 α) +[i32t; i32t]); simpl;
        solve_typing).
      tylet' (apply (type_borrow_place_instr _ _ _ vb (K1 α) α i32t);
        [done|solve_typing|simpl; solve_typing..]).
      iIntros (vr). pe_simpl_subst.
      jump_sig 1%nat. }
    intros post [m0 []] mask π Hπ. rewrite /trans_tail /trans_upper /=. case_match;
      inv_fin i; [|intros i; inv_fin i; [|intros i; inv_fin i]]; rewrite /ret_any /=; intros; apply Hπ.
  Qed.

  Local Notation K10 α := (PUniq α (PSum EL tyl 1%fin w0 (PField PL +[] PHole +[OfTy i32t]))).
  Local Notation Kr α j := (PUniq α (PSum EL tyl j w0 (PField PL +[UniqBlocked i32t α] PHole +[]))).

  Lemma enum_off_eq : enum_off EL El 1 = enum_off EL El 0.
  Proof. vm_compute. reflexivity. Qed.

  (** The field [1] of the payload is at the same address at both variants: the address of a
      place does not depend on the variant of a downcast. *)
  Lemma Pf_1_eq r : pe_addr (Pf r 0 1) = pe_addr (Pf r 1 1).
  Proof. rewrite enum_off_eq. reflexivity. Qed.

  (*
  ```
  fn get_snd<'a>(r: &'a mut Either<(i32, i32), (i32, i32)>) -> (&'a mut i32, i32) {
      let x = match *r { Left((ref mut x, _)) | Right((ref mut x, _)) => x };  // join at k
      // k: the payload's second field
      (x, ( *r).1)
  }   // r is given up
  ```
  *)
  Definition get_snd_multi (m: mty) (α: lft) (kr vb: val) : expr := (
    Skip;;                                          (* r as a place *)
    letcont: "k" ["x"] :=
      let: "y" := !ᶜ{ty_mty i32t} (pe_addr (Pf (Pb vb) 0 1)) in
      (Skip;; #☠);;                                 (* give up r *)
      jump: kr ["x"; "y"] in
    case: GetDiscr m (pe_addr (Pb vb)) of
      [ Seq Skip Skip;;                             (* unfold the payload *)
        let: "x" := &ᵘ (pe_ptr (Pf (Pb vb) 0 0)) in
        jump: "k" ["x"];
        Seq Skip Skip;;
        let: "x" := &ᵘ (pe_ptr (Pf (Pb vb) 1 0)) in
        jump: "k" ["x"] ])%E.

  Local Definition ret_xy :
    predl_trans' [uniq_borₛ (intₛ i32); intₛ i32] (Π! [uniq_borₛ (intₛ i32); intₛ i32]) :=
    λ post xl, post xl.

  (** At each signature of [k], the second field of the payload of the variant is read
      ([type_read_place_instr]; the same code at both, the field being at the same address)
      and [r] is given up. *)
  Lemma get_snd_multi_type ϝ α (kr vb: val) :
    let I := InvCtx [] ϝ AtomicClosed in
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] I
        [kr ◁cont{[ϝ ⊑ₗ []], I, λ v: vec val 2, +[vhd v ◁ᵥ &uniq{α} i32t; vhd (vtl v) ◁ᵥ i32t] } ret_xy]
        +[vb ◁ᵥ &uniq{α} et] (get_snd_multi (syn_mty etₛ) α kr vb)
        (λ post '-[_], λ mask π, ∀ x y, post -[x; y] mask π)%type.
  Proof.
    intros I. rewrite /get_snd_multi.
    remember (syn_mty etₛ) as m eqn:Hm.
    tyapply typed_body_impl; last first. {
    tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vb α et). }
    { solve_typing. } { reflexivity. }
    iApply (type_cont_norec_multi [BNamed "x"]
      [CSig [ϝ ⊑ₗ []] I
         (λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} i32t; vb ◁ₗ pctx_plug (K0 α) (UniqBlocked i32t α)]) ret_any;
       CSig [ϝ ⊑ₗ []] I
         (λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} i32t; vb ◁ₗ pctx_plug (K10 α) (UniqBlocked i32t α)]) ret_any]).
    all: try closed_tac.
    2: { cbn [big_opL cs_L cs_I cs_T cs_tr length]. iSplit; [|iSplit; [|done]].
      - (* Left: read Left.1, give up r *)
        iIntros (k v). inv_vec v=> vr. pe_simpl_subst.
        tyapply typed_body_impl; last first. {
        tylet (apply (type_read_place_instr _ _ _ vb (Kr α 0%fin) (OfTy i32t) i32t static);
            [by constructor|apply _|solve_typing|solve_typing]).
        iIntros (vy). pe_simpl_subst.
        tyseq (apply (type_giveup_vplace_uniq_instr _ _ _ vb α
            (SumLty EL tyl 0%fin (StructLty PL +[UniqBlocked i32t α; OfTy i32t])));
          [solve_typing|simpl; solve_typing|done]).
        ty_jump_ret. }
        intros post [x [? []]] mask π Hπ. rewrite /trans_tail /trans_upper /=.
        repeat (first [intros [? []]|intro]). apply Hπ.
      - (* Right: read Right.1 (the same address), give up r *)
        iIntros (k v). inv_vec v=> vr. pe_simpl_subst.
        rewrite Pf_1_eq.
        tyapply typed_body_impl; last first. {
        tylet (apply (type_read_place_instr _ _ _ vb (Kr α 1%fin) (OfTy i32t) i32t static);
            [by constructor|apply _|solve_typing|solve_typing]).
        iIntros (vy). pe_simpl_subst.
        tyseq (apply (type_giveup_vplace_uniq_instr _ _ _ vb α
            (SumLty EL tyl 1%fin (StructLty PL +[UniqBlocked i32t α; OfTy i32t])));
          [solve_typing|simpl; solve_typing|done]).
        ty_jump_ret. }
        intros post [x [? []]] mask π Hπ. rewrite /trans_tail /trans_upper /=.
        repeat (first [intros [? []]|intro]). apply Hπ. }
    iIntros (k). pe_simpl_subst. rewrite Hm.
    iApply (type_case_vplace_deep _ _ _ _ vb (Kb α) tyl +[] _ _ -[_; _]); [simpl; solve_typing|].
    iSplitL; [|iSplitL; [|done]].
    - (* Left((ref mut x, _)) *)
      tyseq' (apply (type_unfold_vplace_struct_instr _ _ _ vb PL (Ks0 α) +[i32t; i32t]); simpl;
        solve_typing).
      tylet' (apply (type_borrow_place_instr _ _ _ vb (K0 α) α i32t);
        [done|solve_typing|simpl; solve_typing..]).
      iIntros (vr). pe_simpl_subst.
      jump_sig 0%nat.
    - (* Right((ref mut x, _)) *)
      tyseq' (apply (type_unfold_vplace_struct_instr _ _ _ vb PL (Ks1 α) +[i32t; i32t]); simpl;
        solve_typing).
      tylet' (apply (type_borrow_place_instr _ _ _ vb (K10 α) α i32t);
        [done|solve_typing|simpl; solve_typing..]).
      iIntros (vr). pe_simpl_subst.
      jump_sig 1%nat. }
    intros post [m0 []] mask π Hπ. rewrite /trans_tail /trans_upper /=. case_match;
      inv_fin i; [|intros i; inv_fin i; [|intros i; inv_fin i]]; rewrite /ret_any /=; intros;
      lazymatch goal with |- post ?xl _ _ => destruct xl as [? [? []]] end; apply Hπ.
  Qed.
  (** * A runtime case on the variant after the join

      There is no rule for a case on the discriminant of a sum place at a known variant below a
      unique borrow (only for an enum leaf, [type_case_vplace_deep], and for an enum at any
      variant, [type_case_vplace_sumany_deep]). After the join, the sum place of each signature
      is turned into an enum at any variant ([type_sum_sumany_vplace_instr], two steps added to
      the program before the case), and the case is typed at both variants. *)

  (** The referent: [Left.0] blocked at variant [Left], [Right.1] at [Right]. *)
  Local Definition ltsb κ : hlist lty El :=
    +[StructLty PL +[UniqBlocked i32t κ; OfTy i32t]; StructLty PL +[OfTy i32t; UniqBlocked i32t κ]].

  Lemma ltsb_wf_to α κ (i: fin 2) :
    lty_wf_to (pctx_pos (Kb α)) (SumLty EL tyl i (ltsb κ +!! i)) (SumAnyLty EL (ltsb κ)).
  Proof.
    apply lty_wf_to_sum_sumany_uk; [done|by right; right| |].
    - intros j p. inv_fin j; [done|]. intros j. inv_fin j; [done|]. intros j. inv_fin j.
    - intros j _. inv_fin j; [|intros j; inv_fin j; [|intros j; inv_fin j]];
        simpl; split_and!; done.
  Qed.

  (** The second field of the payload left by [ltsb]: [Left.1] and [Right.0]. *)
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
  Definition get_other_case (m: mty) (α: lft) (kr vb: val) (x: expr) : expr := (
    case: GetDiscr m (pe_addr (Pb vb)) of
      [ let: "y" := !ᶜ{ty_mty i32t} (pe_addr (Pf (Pb vb) 0 1)) in
        (Skip;; #☠);;                               (* give up r *)
        jump: kr [x; "y"];
        let: "y" := !ᶜ{ty_mty i32t} (pe_addr (Pf (Pb vb) 1 0)) in
        (Skip;; #☠);;
        jump: kr [x; "y"] ])%E.

  Definition get_other_multi (m: mty) (α: lft) (kr vb: val) : expr := (
    Skip;;                                          (* r as a place *)
    letcont: "k" ["x"] :=
      Seq Skip Skip;;                               (* *r at any variant *)
      get_other_case m α kr vb "x" in
    case: GetDiscr m (pe_addr (Pb vb)) of
      [ Seq Skip Skip;;                             (* unfold the payload *)
        let: "x" := &ᵘ (pe_ptr (Pf (Pb vb) 0 0)) in
        jump: "k" ["x"];
        Seq Skip Skip;;
        let: "x" := &ᵘ (pe_ptr (Pf (Pb vb) 1 1)) in
        jump: "k" ["x"] ])%E.

  (** The case after the join, at an enum at any variant (as in the original example). *)
  Lemma get_other_case_type ϝ α (kr vb vr: val) :
    let I := InvCtx [] ϝ AtomicClosed in
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] I
        [kr ◁cont{[ϝ ⊑ₗ []], I, λ v: vec val 2, +[vhd v ◁ᵥ &uniq{α} i32t; vhd (vtl v) ◁ᵥ i32t] } ret_xy]
        +[vb ◁ₗ pctx_plug (Kb α) (SumAnyLty EL (ltsb α)); vr ◁ᵥ &uniq{α} i32t]
        (get_other_case (syn_mty etₛ) α kr vb vr)
        (λ post _, λ mask π, ∀ x y, post -[x; y] mask π)%type.
  Proof.
    intros I. rewrite /get_other_case.
    tyapply typed_body_impl; last first.
    { iApply (type_case_vplace_sumany_deep _ _ _ _ vb (Kb α) (ltsb α) +[vr ◁ᵥ &uniq{α} i32t] _ _
        -[_; _]); [apply sumany_discr_tagged|simpl; solve_typing|].
      iSplitL; [|iSplitL; [|done]].
      - (* Left: read Left.1, give up r *)
        tylet' (apply (type_read_place_instr _ _ _ vb (Kl1 α) (OfTy i32t) i32t static);
          [by constructor|apply _|solve_typing|solve_typing]).
        iIntros (vy). pe_simpl_subst.
        tyseq' (apply (type_giveup_vplace_uniq_instr _ _ _ vb α
            (SumLty EL (sumany_tyl (ltsb α)) 0%fin (StructLty PL +[UniqBlocked i32t α; OfTy i32t])));
          [solve_typing|simpl; solve_typing|done]).
        ty_jump_ret.
      - (* Right: read Right.0, give up r *)
        tylet' (apply (type_read_place_instr _ _ _ vb (Kr0 α) (OfTy i32t) i32t static);
          [by constructor|apply _|solve_typing|solve_typing]).
        iIntros (vy). pe_simpl_subst.
        tyseq' (apply (type_giveup_vplace_uniq_instr _ _ _ vb α
            (SumLty EL (sumany_tyl (ltsb α)) 1%fin (StructLty PL +[OfTy i32t; UniqBlocked i32t α])));
          [solve_typing|simpl; solve_typing|done]).
        ty_jump_ret. }
    intros post [? [? []]] mask π Hπ. rewrite /trans_tail /trans_upper /=. case_match;
      inv_fin i; [|intros i; inv_fin i; [|intros i; inv_fin i]]; simpl; intros; apply Hπ.
  Qed.

  (** At each signature of [k], the sum place is turned into an enum at any variant and the
      case is typed at both variants ([get_other_case_type]). *)
  Lemma get_other_multi_type ϝ α (kr vb: val) :
    let I := InvCtx [] ϝ AtomicClosed in
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] I
        [kr ◁cont{[ϝ ⊑ₗ []], I, λ v: vec val 2, +[vhd v ◁ᵥ &uniq{α} i32t; vhd (vtl v) ◁ᵥ i32t] } ret_xy]
        +[vb ◁ᵥ &uniq{α} et] (get_other_multi (syn_mty etₛ) α kr vb)
        (λ post '-[_], λ mask π, ∀ x y, post -[x; y] mask π)%type.
  Proof.
    intros I. rewrite /get_other_multi.
    remember (syn_mty etₛ) as m eqn:Hm.
    tyapply typed_body_impl; last first. {
    tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vb α et). }
    { solve_typing. } { reflexivity. }
    iApply (type_cont_norec_multi [BNamed "x"]
      [CSig [ϝ ⊑ₗ []] I
         (λ v: vec val 1, +[vb ◁ₗ pctx_plug (Kb α) (SumLty EL tyl 0%fin (ltsb α +!! 0%fin));
           vhd v ◁ᵥ &uniq{α} i32t]) ret_any;
       CSig [ϝ ⊑ₗ []] I
         (λ v: vec val 1, +[vb ◁ₗ pctx_plug (Kb α) (SumLty EL tyl 1%fin (ltsb α +!! 1%fin));
           vhd v ◁ᵥ &uniq{α} i32t]) ret_any]).
    all: try (rewrite /get_other_case; closed_tac).
    2: { cbn [big_opL cs_L cs_I cs_T cs_tr length]. iSplit; [|iSplit; [|done]].
      - (* Left: *r at any variant, then the case *)
        iIntros (k v). inv_vec v=> vr. rewrite Hm.
        tyapply typed_body_impl; last first. {
        rewrite /get_other_case. pe_simpl_subst.
        tyseq (apply (type_sum_sumany_vplace_instr _ _ _ vb (Kb α) tyl 0%fin (ltsb α));
          [simpl; solve_typing|reflexivity|apply ltsb_wf_to|by fun_ext=> e; fun_ext=> mm; simpl; lia|
           simpl; set_solver|done]).
        iApply get_other_case_type. }
        intros post [? [? []]] mask π Hπ ??. apply Hπ.
      - (* Right: the same *)
        iIntros (k v). inv_vec v=> vr. rewrite Hm.
        tyapply typed_body_impl; last first. {
        rewrite /get_other_case. pe_simpl_subst.
        tyseq (apply (type_sum_sumany_vplace_instr _ _ _ vb (Kb α) tyl 1%fin (ltsb α));
          [simpl; solve_typing|reflexivity|apply ltsb_wf_to|by fun_ext=> e; fun_ext=> mm; simpl; lia|
           simpl; set_solver|done]).
        iApply get_other_case_type. }
        intros post [? [? []]] mask π Hπ ??. apply Hπ. }
    iIntros (k). pe_simpl_subst. rewrite Hm.
    iApply (type_case_vplace_deep _ _ _ _ vb (Kb α) tyl +[] _ _ -[_; _]); [simpl; solve_typing|].
    iSplitL; [|iSplitL; [|done]].
    - (* Left((ref mut x, _)) *)
      tyseq' (apply (type_unfold_vplace_struct_instr _ _ _ vb PL (Ks0 α) +[i32t; i32t]); simpl;
        solve_typing).
      tylet' (apply (type_borrow_place_instr _ _ _ vb (K0 α) α i32t);
        [done|solve_typing|simpl; solve_typing..]).
      iIntros (vr). pe_simpl_subst.
      jump_sig 0%nat.
    - (* Right((_, ref mut x)) *)
      tyseq' (apply (type_unfold_vplace_struct_instr _ _ _ vb PL (Ks1 α) +[i32t; i32t]); simpl;
        solve_typing).
      tylet' (apply (type_borrow_place_instr _ _ _ vb (K1 α) α i32t);
        [done|solve_typing|simpl; solve_typing..]).
      iIntros (vr). pe_simpl_subst.
      jump_sig 1%nat. }
    intros post [m0 []] mask π Hπ. rewrite /trans_tail /trans_upper /=. case_match;
      inv_fin i; [|intros i; inv_fin i; [|intros i; inv_fin i]]; rewrite /ret_any /=; intros;
      lazymatch goal with |- post ?xl _ _ => destruct xl as [? [? []]] end; apply Hπ.
  Qed.
  (** * Owned: the same at an owned place

      [e: Either<(i32, i32), (i32, i32)>] owned ([vx ◁ₗown{n} …]), the arms reborrowing [Left.0]
      or [Right.1] at a lifetime [α] of the caller. The sum place of each signature is turned
      into an enum at any variant without a step ([tctx_oplace_sum_sumany]); the return
      continuation [kn] has a signature per variant of [e]. *)
  Local Notation Ko0 := (PSum EL tyl 0%fin w0 (PField PL +[] PHole +[OfTy i32t])).
  Local Notation Ko1 := (PSum EL tyl 1%fin w0 (PField PL +[OfTy i32t] PHole +[])).
  Local Notation Kol1 n α := (PLocal n (PSum EL (sumany_tyl (ltsb α)) 0%fin w0
    (PField PL +[UniqBlocked i32t α] PHole +[]))).
  Local Notation Kor0 n α := (PLocal n (PSum EL (sumany_tyl (ltsb α)) 1%fin w0
    (PField PL +[] PHole +[UniqBlocked i32t α]))).

  Lemma ltsb_own_wf_to κ n (tyl': typel El) (i: fin 2) :
    lty_wf_to (pctx_pos (POwn n (PHole (𝔅:=etₛ)))) (SumLty EL tyl' i (ltsb κ +!! i))
      (SumAnyLty EL (ltsb κ)).
  Proof.
    apply lty_wf_to_sum_sumany; [done|done| |].
    - intros j p. inv_fin j; [done|]. intros j. inv_fin j; [done|]. intros j. inv_fin j.
    - intros j _. inv_fin j; [|intros j; inv_fin j; [|intros j; inv_fin j]];
        simpl; split_and!; done.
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
  Definition own_other_case (m: mty) (n: nat) (α: lft) (kn vx: val) (x: expr) : expr := (
    case: GetDiscr m (pe_addr (PEAt vx)) of
      [ let: "y" := !ᶜ{ty_mty i32t} (pe_addr (Pf (PEAt vx) 0 1)) in
        jump: kn [x; "y"];
        let: "y" := !ᶜ{ty_mty i32t} (pe_addr (Pf (PEAt vx) 1 0)) in
        jump: kn [x; "y"] ])%E.

  Definition own_other_multi (m: mty) (n: nat) (α: lft) (kn vx: val) : expr := (
    letcont: "k" ["x"] := own_other_case m n α kn vx "x" in
    case: GetDiscr m (pe_addr (PEAt vx)) of
      [ let: "x" := &ᵘ (pe_ptr (Pf (PEAt vx) 0 0)) in jump: "k" ["x"];
        let: "x" := &ᵘ (pe_ptr (Pf (PEAt vx) 1 1)) in jump: "k" ["x"] ])%E.

  Local Definition ret_xye :
    predl_trans' [uniq_borₛ (intₛ i32); intₛ i32; oplaceₛ etₛ]
      (Π! [uniq_borₛ (intₛ i32); intₛ i32; oplaceₛ etₛ]) :=
    λ post xl, post xl.

  (** The return continuation at a signature per variant of [e]. *)
  Local Definition kn_sigs ϝ α n (kn vx: val) : cctx (Π! [uniq_borₛ (intₛ i32); intₛ i32; oplaceₛ etₛ]) :=
    let I := InvCtx [] ϝ AtomicClosed in
    [kn ◁cont{[ϝ ⊑ₗ []], I, λ v: vec val 2, +[vhd v ◁ᵥ &uniq{α} i32t; vhd (vtl v) ◁ᵥ i32t;
       vx ◁ₗown{n} SumLty EL (sumany_tyl (ltsb α)) 0%fin (ltsb α +!! 0%fin)] } ret_xye;
     kn ◁cont{[ϝ ⊑ₗ []], I, λ v: vec val 2, +[vhd v ◁ᵥ &uniq{α} i32t; vhd (vtl v) ◁ᵥ i32t;
       vx ◁ₗown{n} SumLty EL (sumany_tyl (ltsb α)) 1%fin (ltsb α +!! 1%fin)] } ret_xye].

  (** The case after the join, at an enum at any variant; each branch returns to the signature
      of [kn] of its variant. *)
  Lemma own_other_case_type ϝ α n (kn vx vr: val) :
    let I := InvCtx [] ϝ AtomicClosed in
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] I (kn_sigs ϝ α n kn vx)
        +[vx ◁ₗown{n} SumAnyLty EL (ltsb α); vr ◁ᵥ &uniq{α} i32t]
        (own_other_case (syn_mty etₛ) n α kn vx vr)
        (λ post _, λ mask π, ∀ x y z, post -[x; y; z] mask π)%type.
  Proof.
    intros I. rewrite /own_other_case /kn_sigs.
    tyapply typed_body_impl; last first.
    { iApply (type_case_vplace_sumany_deep _ _ _ _ vx (PLocal n PHole) (ltsb α) +[vr ◁ᵥ &uniq{α} i32t]
        _ _ -[_; _]); [apply sumany_discr_tagged|simpl; solve_typing|].
      iSplitL; [|iSplitL; [|done]].
      - (* Left: read Left.1 *)
        tylet' (apply (type_read_place_instr _ _ _ vx (Kol1 n α) (OfTy i32t) i32t static);
          [by constructor|apply _|solve_typing|solve_typing]).
        iIntros (vy). pe_simpl_subst.
        jump_sig 0%nat.
      - (* Right: read Right.0 *)
        tylet' (apply (type_read_place_instr _ _ _ vx (Kor0 n α) (OfTy i32t) i32t static);
          [by constructor|apply _|solve_typing|solve_typing]).
        iIntros (vy). pe_simpl_subst.
        jump_sig 1%nat. }
    intros post [? [? []]] mask π Hπ. rewrite /trans_tail /trans_upper /=. case_match;
      inv_fin i; [|intros i; inv_fin i; [|intros i; inv_fin i]]; simpl; intros; apply Hπ.
  Qed.

  (** At each signature of [k], the sum place of [e] is turned into an enum at any variant
      ([tctx_oplace_sum_sumany]) and the case is typed at both variants
      ([own_other_case_type]). *)
  Lemma own_other_multi_type ϝ α n (kn vx: val) :
    let I := InvCtx [] ϝ AtomicClosed in
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] I (kn_sigs ϝ α n kn vx)
        +[vx ◁ₗown{n} OfTy et] (own_other_multi (syn_mty etₛ) n α kn vx)
        (λ post '-[_], λ mask π, ∀ x y z, post -[x; y; z] mask π)%type.
  Proof.
    intros I. rewrite /own_other_multi.
    remember (syn_mty etₛ) as m eqn:Hm.
    iApply (type_cont_norec_multi [BNamed "x"]
      [CSig [ϝ ⊑ₗ []] I
         (λ v: vec val 1, +[vx ◁ₗown{n} pctx_plug Ko0 (UniqBlocked i32t α); vhd v ◁ᵥ &uniq{α} i32t])
         ret_any;
       CSig [ϝ ⊑ₗ []] I
         (λ v: vec val 1, +[vx ◁ₗown{n} pctx_plug Ko1 (UniqBlocked i32t α); vhd v ◁ᵥ &uniq{α} i32t])
         ret_any]).
    all: try (rewrite /own_other_case; closed_tac).
    2: { cbn [big_opL cs_L cs_I cs_T cs_tr length]. iSplit; [|iSplit; [|done]].
      - (* Left: e at any variant, then the case *)
        iIntros (k v). inv_vec v=> vr. rewrite /own_other_case. pe_simpl_subst. rewrite Hm.
        tyapply typed_body_impl; last first. {
        tyapply typed_body_tctx_incl.
        { eapply (tctx_incl_frame_r +[_] +[_]).
          apply (tctx_oplace_sum_sumany _ _ vx n PHole tyl 0%fin (ltsb α)).
          - reflexivity.
          - apply ltsb_own_wf_to.
          - intros j e mm. inv_fin j; [done|]. intros j. inv_fin j; [done|]. intros j. inv_fin j. }
        iApply own_other_case_type. }
        intros post [? [? []]] mask π Hπ ???. apply Hπ.
      - (* Right: the same *)
        iIntros (k v). inv_vec v=> vr. rewrite /own_other_case. pe_simpl_subst. rewrite Hm.
        tyapply typed_body_impl; last first. {
        tyapply typed_body_tctx_incl.
        { eapply (tctx_incl_frame_r +[_] +[_]).
          apply (tctx_oplace_sum_sumany _ _ vx n PHole tyl 1%fin (ltsb α)).
          - reflexivity.
          - apply ltsb_own_wf_to.
          - intros j e mm. inv_fin j; [done|]. intros j. inv_fin j; [done|]. intros j. inv_fin j. }
        iApply own_other_case_type. }
        intros post [? [? []]] mask π Hπ ???. apply Hπ. }
    iIntros (k). pe_simpl_subst. rewrite Hm.
    tyapply typed_body_impl; last first.
    { iApply (type_case_vplace_deep _ _ _ _ vx (PLocal n PHole) tyl +[] _ _ -[_; _]); [simpl; solve_typing|].
    iSplitL; [|iSplitL; [|done]].
    - (* Left((ref mut x, _)) *)
      tyapply typed_body_tctx_incl.
      { apply (tctx_unfold_oplace_struct _ _ vx n PL (PSum EL tyl 0%fin w0 PHole) +[i32t; i32t]). }
      tylet' (apply (type_borrow_place_instr _ _ _ vx (PLocal n Ko0) α i32t); [done|solve_typing..]).
      iIntros (vr). pe_simpl_subst.
      jump_sig 0%nat.
    - (* Right((_, ref mut x)) *)
      tyapply typed_body_tctx_incl.
      { apply (tctx_unfold_oplace_struct _ _ vx n PL (PSum EL tyl 1%fin w0 PHole) +[i32t; i32t]). }
      tylet' (apply (type_borrow_place_instr _ _ _ vx (PLocal n Ko1) α i32t); [done|solve_typing..]).
      iIntros (vr). pe_simpl_subst.
      jump_sig 1%nat. }
    intros post [[[[l bs] x0] ζm] []] mask π Hπ.
    destruct x0 as [a|[a|[]]]; rewrite /trans_upper /trans_tail /ret_any /=; intros;
      lazymatch goal with |- post ?xl _ _ => destruct xl as [? [? [? []]]] end; apply Hπ.
  Qed.
  (** * A join of a reborrow with no borrow, below a unique borrow

      Signature [Left] has [Left.0] blocked at [κ] (the receipts of the blocked leaf are held),
      signature [Right] the payload of [Right] whole. At each signature of [k], the sum place is
      turned into an enum at any variant with two steps that pay the receipts it may gain
      ([type_sum_sumany_vplace_skips_instr]), and the case ends [κ] at both variants. *)

  (** [Left.0] blocked at variant [Left], nothing at [Right]. *)
  Local Definition ltsa κ : hlist lty El := +[StructLty PL +[UniqBlocked i32t κ; OfTy i32t]; OfTy pt].

  Lemma ltsa_wf_to α κ (i: fin 2) :
    lty_wf_to (pctx_pos (Kb α)) (SumLty EL tyl i (ltsa κ +!! i)) (SumAnyLty EL (ltsa κ)).
  Proof.
    apply lty_wf_to_sum_sumany_uk; [done|by right; right| |].
    - intros j p. inv_fin j; [done|]. intros j. inv_fin j; [done|]. intros j. inv_fin j.
    - intros j _. inv_fin j; [|intros j; inv_fin j; [|intros j; inv_fin j]];
        simpl; split_and!; done.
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
  Definition join_skip_case (m: mty) (α: lft) (kr vb: val) : expr := (
    case: GetDiscr m (pe_addr (Pb vb)) of
      [ Endlft;;
        Seq Skip Skip;;                             (* fold the payload *)
        Seq Skip Skip;;                             (* fold *b *)
        jump: kr [vb];
        Endlft;;
        Seq Skip Skip;;                             (* fold *b *)
        jump: kr [vb] ])%E.

  Definition join_skip_uniq_multi (m: mty) (α: lft) (kr vb: val) : expr := (
    Skip;;                                          (* b as a place *)
    Newlft;;
    letcont: "k" [] :=
      skips 2 (Seq Skip Skip);;                     (* *b at any variant, paying the receipts *)
      join_skip_case m α kr vb in
    case: GetDiscr m (pe_addr (Pb vb)) of
      [ Seq Skip Skip;;                             (* unfold the payload *)
        let: "x" := &ᵘ (pe_ptr (Pf (Pb vb) 0 0)) in
        Skip;;                                      (* resolve x *)
        jump: "k" [];
        jump: "k" [] ])%E.

  (** The case after the join, at an enum at any variant (as in the original example). *)
  Lemma join_skip_case_type ϝ α κ (kr vb: val) :
    let I := InvCtx [] ϝ AtomicClosed in
    ⊢ typed_body [ϝ ⊑ₑ α] (κ ⊑ₗ [ϝ] :: [ϝ ⊑ₗ []]) I
        [kr ◁cont{[ϝ ⊑ₗ []], I, λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} et] } ret_b]
        +[vb ◁ₗ pctx_plug (Kb α) (SumAnyLty EL (ltsa κ))] (join_skip_case (syn_mty etₛ) α kr vb)
        (λ post _, λ mask π, ∀ m, post m mask π)%type.
  Proof.
    intros I. rewrite /join_skip_case.
    tyapply typed_body_impl; last first.
    { iApply (type_case_vplace_sumany_deep _ _ _ _ vb (Kb α) (ltsa κ) +[] _ _ -[_; _]);
        [apply sumany_discr_tagged|simpl; solve_typing|].
      iSplitL; [|iSplitL; [|done]].
      - (* Left: end κ, Left.0 is unblocked *)
        tyapply (type_endlft _ _ _ _ κ). { solve_typing. }
        { apply (unblock_tctx_vplace_deep vb κ
            (PUniq α (PSum EL (sumany_tyl (ltsa κ)) 0%fin w0 (PField PL +[] PHole +[OfTy i32t]))) i32t);
            [done|simpl; solve_typing|apply unblock_tctx_nil]. }
        tyseq' (apply (type_fold_vplace_struct_instr _ _ _ vb PL
            (PUniq α (PSum EL (sumany_tyl (ltsa κ)) 0%fin w0 PHole)) +[i32t; i32t]); simpl;
          solve_typing).
        tyseq' (apply (type_fold_vplace_sum_deep_instr (EL:=EL) _ _ _ vb (Kb α) tyl 0%fin); simpl;
          solve_typing).
        tyapply typed_body_tctx_incl. { apply tctx_vplace_to_uniq. }
        ty_jump_ret.
      - (* Right: end κ, nothing is blocked *)
        tyapply (type_endlft _ _ _ _ κ). { solve_typing. } { apply unblock_tctx_just. }
        tyseq' (apply (type_fold_vplace_sum_deep_instr (EL:=EL) _ _ _ vb (Kb α) tyl 1%fin); simpl;
          solve_typing).
        tyapply typed_body_tctx_incl. { apply tctx_vplace_to_uniq. }
        ty_jump_ret. }
    intros post [? []] mask π Hπ. rewrite /trans_tail /trans_upper /=. case_match;
      inv_fin i; [|intros i; inv_fin i; [|intros i; inv_fin i]]; simpl; intros;
      first [apply Hπ|destruct xl' as [? []]; simpl; intros; apply Hπ].
  Qed.

  (** [k] at two signatures: [Left.0] blocked at [κ], or the payload of [Right] whole; the
      second arm jumps without a step. *)
  Lemma join_skip_uniq_multi_type ϝ α (kr vb: val) :
    let I := InvCtx [] ϝ AtomicClosed in
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] I
        [kr ◁cont{[ϝ ⊑ₗ []], I, λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} et] } ret_b]
        +[vb ◁ᵥ &uniq{α} et] (join_skip_uniq_multi (syn_mty etₛ) α kr vb)
        (λ post '-[_], λ mask π, ∀ m, post m mask π)%type.
  Proof.
    intros I. rewrite /join_skip_uniq_multi.
    remember (syn_mty etₛ) as m eqn:Hm.
    tyapply typed_body_impl; last first. {
    tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vb α et). }
    { solve_typing. } { reflexivity. }
    tyapply (type_newlft [ϝ]).
    iIntros (κ).
    iApply (type_cont_norec_multi []
      [CSig (κ ⊑ₗ [ϝ] :: [ϝ ⊑ₗ []]) I
         (λ _: vec val 0, +[vb ◁ₗ pctx_plug (K0 α) (UniqBlocked i32t κ)]) ret_any;
       CSig (κ ⊑ₗ [ϝ] :: [ϝ ⊑ₗ []]) I
         (λ _: vec val 0, +[vb ◁ₗ pctx_plug (Kb α) (SumLty EL tyl 1%fin (OfTy pt))])
         ret_any]).
    all: try (rewrite /join_skip_case; closed_tac).
    2: { cbn [big_opL cs_L cs_I cs_T cs_tr length]. iSplit; [|iSplit; [|done]].
      - (* Left: the receipts are held *)
        iIntros (k v). inv_vec v. rewrite /join_skip_case. pe_simpl_subst. rewrite Hm.
        tyapply typed_body_impl; last first. {
        tyseq (apply (type_sum_sumany_vplace_skips_instr _ _ _ vb (Kb α) tyl 0%fin (ltsa κ) 2);
          [simpl; solve_typing|reflexivity|apply ltsa_wf_to|simpl; lia|
           apply lty_blk_ok_same; simpl; set_solver]).
        iApply join_skip_case_type. }
        intros post [] mask π Hπ ?. apply Hπ.
      - (* Right: the steps pay the receipts, κ is admitted *)
        iIntros (k v). inv_vec v. rewrite /join_skip_case. pe_simpl_subst. rewrite Hm.
        tyapply typed_body_impl; last first. {
        tyseq (apply (type_sum_sumany_vplace_skips_instr _ _ _ vb (Kb α) tyl 1%fin (ltsa κ) 2);
          [simpl; solve_typing|reflexivity|apply ltsa_wf_to|simpl; lia|
           apply lty_blk_ok_incl; simpl; constructor; [solve_typing|constructor]]).
        iApply join_skip_case_type. }
        intros post [] mask π Hπ ?. apply Hπ. }
    iIntros (k). pe_simpl_subst. rewrite Hm.
    iApply (type_case_vplace_deep _ _ _ _ vb (Kb α) tyl +[] _ _ -[_; _]); [simpl; solve_typing|].
    iSplitL; [|iSplitL; [|done]].
    - (* Left((ref mut x, _)) *)
      tyseq' (apply (type_unfold_vplace_struct_instr _ _ _ vb PL (Ks0 α) +[i32t; i32t]); simpl;
        solve_typing).
      tylet' (apply (type_borrow_place_instr _ _ _ vb (K0 α) κ i32t);
        [done|solve_typing|simpl; solve_typing..]).
      iIntros (vr). pe_simpl_subst.
      tyseq' (apply (type_resolve_val_instr vr (&uniq{κ} i32t)); apply uniq_bor.uniq_resolve;
        solve_typing).
      jump_sig 0%nat.
    - (* Right(_) *)
      tyapply typed_body_tctx_incl.
      { apply (tctx_incl_refl +[vb ◁ₗ pctx_plug (Kb α) (SumLty EL tyl 1%fin (OfTy pt))]). }
      jump_sig 1%nat. }
    intros post [m0 []] mask π Hπ. rewrite /trans_tail /trans_upper /=. case_match;
      inv_fin i; [|intros i; inv_fin i; [|intros i; inv_fin i]]; rewrite /ret_any /=; intros;
      apply Hπ.
  Qed.
End sum_any_uniq_p3.
