From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit sum union value_ctx own uniq_util uniq_bor
  place_own place_puniq place_resolve place_read place_write place_union place_deep place_sum
  place_sum_any place_sum_any_deep.
From lrust.typing Require Import tyapply place_view place_res_rslv minirust_ops.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * Joins of enums at any variant below a union field ([design_docs/vexcl-design.md], §4)

[pick_a] is [match u.a { Some(ref mut x) => r = x, None => r = other }] for [u: &mut U] and
[union U { a: Option<u32>, b: u64 }] (the enum at the tagged layout): [b] is invalidated (IL),
the referent unfolded at [a] (U), the discriminant of [u.a] read ([type_case_vplace_deep] at the
union field). At [Some], the payload is borrowed ([type_borrow_place_instr] through [PSum] below
the union field) and the enum is an enum at any variant whose component [Some] is blocked
([type_sum_sumany_vplace_instr]); at [None] the same enum at any variant is reached by steps that
pay the receipts of the blocked leaf ([type_sum_sumany_vplace_skips_instr]). Both joins are
below a union field that the frame sees: the exclusive bytes of the hole are those of the
variant of its value ([slty_vexcl]). The continuation gives [u] up ([tctx_drop_vplace_uniq]) and
increments [*r].

[pick_e] is the same for [union W { e: E, raw: [u64; 2] }] with [enum E { A(u32), B(u64) }],
whose payloads overlap: at [B] the enum has no exclusive bytes, at [A] those of the payload of
[A]. [pick_po] is the same for the field [o] of [p: P] in [union U2 { p: P, w: u64 }] with
[struct P { o: Option<u32>, n: u32 }], and writes the sibling [u.p.n] after the join: the union
node reads the exclusive bytes of [p.o] at the variant of its value. *)

Section union_sum_join.
  Context `{!typeG Σ}.

  Notation u32t := (int_ty u32).
  Notation u32ₛ := (intₛ u32).
  Notation u64t := (int_ty u64).
  Notation u64ₛ := (intₛ u64).
  (* [Option<u32>], at the tagged layout. *)
  Local Definition Ol : syn_typel := [unitₛ; u32ₛ].
  Local Definition OL := tagged_layout (syn_mty <$> Ol).
  Local Definition otyl : typel Ol := +[(); u32t]%T.
  Local Definition Ot := enum_ty OL otyl.
  Local Definition Oₛ := (enumₛ OL Ol)%ST.
  (* [union U { a: Option<u32>, b: u64 }]. *)
  Local Definition Ul : syn_typel := [Oₛ; u64ₛ].
  Local Definition UL := c_union_layout (syn_mty <$> Ul).
  Local Definition Uₛ := unionₛ UL Ul.
  Local Definition Utl : typel Ul := +[Ot; u64t].
  Local Definition Ut := union_ty UL Utl.

  Local Definition wO : ~~ Oₛ := pinj (Xl:=Ol) 0%fin ().

  (** No valid sibling of [a]; the field [a] below the unique borrow, and its payload at [Some]. *)
  Local Notation Unone := (+[None; None] : hlist (λ 𝔄, option (lty 𝔄)) Ul).
  Local Notation Kua α := (PUniq α (PUnionF UL Utl Unone 0%fin wO PHole)).
  Local Notation Kpay α := (PUniq α (PUnionF UL Utl Unone 0%fin wO (PSum OL otyl 1%fin 0%Z PHole))).
  (** The components of the enum at any variant after the join: the payload of [Some] blocked. *)
  Local Notation lts1 α := (+[OfTy ()%T; UniqBlocked u32t α] : hlist lty Ol).
  (** The entries of the union after the join: [a] the enum at any variant, [b] invalid. *)
  Local Notation Ua1 α := (hlist_set Unone 0%fin (Some (SumAnyLty OL (lts1 α)))).

  Local Lemma uapart_a : uapart UL Ul [true; false].
  Proof.
    apply (uapart_one UL Ul [true; false] (0%fin : fin 2)). intros j. inv_fin j; [done|]. intros j.
    inv_fin j; [done|]. intros j. inv_fin j.
  Qed.

  Local Lemma wf_to_a α (i: fin 2) :
    lty_wf_to (pctx_pos (Kua α)) (SumLty OL otyl i (lts1 α +!! i)) (SumAnyLty OL (lts1 α)).
  Proof.
    apply lty_wf_to_sum_sumany_uk; [done|by right; left|intros j; apply _| |].
    - intros j. inv_fin j; [done|intros j; inv_fin j; [done|intros j; inv_fin j]].
    - intros j _. inv_fin j; [|intros j; inv_fin j; [|intros j; inv_fin j]];
        simpl; split_and!; try done; first [apply _|apply TCForall_Forall; apply _].
  Qed.

  (** The valid entries of the union after the join, at a value of variant [j]. *)
  Local Lemma den_a α cs ζm (j: fin 2) (a: ~~ (Ol !!ₗ j)) π :
    (prfn_den (lty_rfn (UnionLty UL Utl (Ua1 α)) (cs, -[Some (pinj (Xl:=Ol) j a); None]) ζm []) π).2 =
      -[Some (pinj (Xl:=Ol) j (prfn_den (lty_rfn (lts1 α +!! j) a ζm [false; false]) π)); None].
  Proof.
    rewrite lty_rfn_union. case_decide as Hd;
      [|exfalso; apply Hd; (inv_fin j; [done|intros j; inv_fin j; [done|intros j; inv_fin j]])].
    clear Hd. revert a. inv_fin j; [|intros j; inv_fin j; [|intros j; inv_fin j]];
      intros a; reflexivity.
  Qed.

  Definition ret_unit : predl_trans' [] (Π! []) := λ post '-[], post -[].

  (*
  ```
  fn pick_a<'a>(u: &'a mut U, other: &'a mut u32) {
      let r: &mut u32;
      unsafe { match u.a { Some(ref mut x) => r = x, None => r = other } }   // join at k
      *r = ( *r ).wrapping_add(1);   // *r += 1, without the overflow check
  }
  ```
  (requires [a] valid)
  *)
  Definition pick_a : expr := (
    Skip;;                                                           (* u as a place *)
    (Skip;; Skip);;                                                  (* invalidate ( *u).b *)
    (Skip;; Skip);;                                                  (* *u at a *)
    letcont: "k" ["r"] :=
      Skip;;                                                         (* r as a place *)
      let: "s" := !ᶜ{MInt u32} (pe_addr ((PEVal "r") .*{u32ₛ})) in let: "one" := MLit (VInt 1) in
      let: "w" := BinOp (IntOp IAdd u32) "s" "one" in pe_addr ((PEVal "r") .*{u32ₛ}) <-{MInt u32} "w";;
      Skip;;                                                         (* resolve r *)
      jump: "return" [] in
    case: GetDiscr (syn_mty Oₛ) (pe_addr ((PEVal "u") .*{Uₛ} .[union_offset UL Ul 0])) of
      [ skips 2 (Seq Skip Skip);;                                    (* None: join, paying the receipts *)
        jump: "k" ["other"];
        let: "x" := &ᵘ (pe_ptr ((PEVal "u") .*{Uₛ} .[union_offset UL Ul 0] .as[1] .[enum_offset OL Ol 1])) in
        Skip;;                                                       (* Some: other resolved *)
        Seq Skip Skip;;                                              (* join *)
        jump: "k" ["x"] ])%E.

  (** RustHorn's specification on the values as Rust sees them (the valid fields of the union):
      [a] is valid; at [None] the final value of [other] is its current value incremented and
      [u] keeps [a = None]; at [Some(x)] the final value of [u] has [a = Some(x + 1)] and [other]
      is unchanged. In both cases [b] is invalid in the final value. *)
  Definition pick_a_spec : predl_trans' [uniq_borₛ Uₛ; uniq_borₛ u32ₛ] (Π! []) :=
    λ post '-[u; o], λ mask π,
      is_Some ((uniq_bor_current u).2 -!! 0%fin) ∧
      ((uniq_bor_current u).2 -!! 0%fin = Some (pinj (Xl:=Ol) 0%fin ()) →
        (uniq_bor_future u π).2 = -[Some (pinj (Xl:=Ol) 0%fin ()); None] →
        uniq_bor_future o π = int_wrap u32 (uniq_bor_current o + 1) → post -[] mask π) ∧
      (∀ a, (uniq_bor_current u).2 -!! 0%fin = Some (pinj (Xl:=Ol) 1%fin a) →
        (uniq_bor_future u π).2 = -[Some (pinj (Xl:=Ol) 1%fin (int_wrap u32 (a + 1))); None] →
        uniq_bor_future o π = uniq_bor_current o → post -[] mask π).

  Lemma pick_a_type ϝ α (kr vu vo: val) :
    let I := InvCtx [] ϝ AtomicClosed in
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] I
        [kr ◁cont{[ϝ ⊑ₗ []], I, λ v: vec val 0, +[] } ret_unit]
        +[vu ◁ᵥ &uniq{α} Ut; vo ◁ᵥ &uniq{α} u32t]
        (subst "return" kr (subst "u" vu (subst "other" vo pick_a)))
        pick_a_spec.
  Proof.
    intros I. rewrite /pick_a. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vu α Ut). }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_union_invalidate_leaf_vplace_instr (UL:=UL) _ _ _ vu (PUniq α PHole) Utl 1%fin);
          [apply _|simpl; solve_typing]).
      tyseq (apply (type_unfold_vplace_union_instr (UL:=UL) _ _ _ vu (PUniq α PHole) Utl [true; false]);
          [apply uapart_a|simpl; solve_typing]).
      iApply (type_cont_norec [BNamed "r"]
        (λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} u32t; vu ◁ₗ pctx_plug (Kua α) (SumAnyLty OL (lts1 α))])
        (λ (post: pred' (~~ (Π! []))) '-[r; x], λ mask π,
          uniq_bor_future (x.1: ~~ (uniq_borₛ Uₛ)) π =
            prfn_den (lty_rfn (UnionLty UL Utl (Ua1 α)) (uniq_bor_current (x.1: ~~ (uniq_borₛ Uₛ))) x.2 []) π →
          uniq_bor_future r π = int_wrap u32 (uniq_bor_current r + 1) →
          post -[] mask π) [ϝ ⊑ₗ []] I).
      2: { (* k: u given up, *r incremented *)
        iIntros (k v). inv_vec v=> vr. pe_simpl_subst.
        tyapply typed_body_impl; last first.
        { tyapply typed_body_tctx_incl.
          { apply (tctx_incl_tail (𝔅l:=[])). apply tctx_drop_vplace_uniq; [solve_typing|done|done]. }
          tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vr α u32t). }
          { solve_typing. } { reflexivity. }
          have HR : pctx_rleaf (PUniq α PHole) (OfTy u32t) u32t static by constructor.
          tyapply type_let; [apply (type_read_place_instr _ _ _ vr (PUniq α PHole) (OfTy u32t) u32t static);
            [exact HR|apply _|solve_typing|solve_typing]|solve_typing|simpl; reflexivity|].
          iIntros (vs); pe_simpl_subst.
          tylet (apply (type_val_int_instr u32); apply (bool_decide_unpack _); by vm_compute).
          iIntros (v1); pe_simpl_subst.
          tylet (apply (type_add_instr u32 vs v1)).
          iIntros (vw); pe_simpl_subst.
          tyapply type_seq.
          { eapply (type_write_place_instr _ _ _ vr vw (PUniq α PHole) (OfTy u32t) u32t);
              [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]. }
          { solve_typing. } { simpl. reflexivity. }
          tyapply typed_body_tctx_incl. { apply tctx_vplace_to_uniq. }
          tyapply type_seq.
          { apply (type_resolve_val_instr vr (&uniq{α} u32t)). apply uniq_bor.uniq_resolve. solve_typing. }
          { solve_typing. } { reflexivity. }
          ty_jump_ret. }
        intros post [r [x []]] mask π Hπ. rewrite /trans_upper /trans_tail /ret_unit /=.
        intros Hx _ fb _ d g idx Hres. apply Hπ; [exact Hx|].
        destruct r as [[[[[l y] ξ] d'] g'] idx']. rewrite uniq_bor_future_eq.
        rewrite (uniq_prvar_app_irrel y (int_wrap u32 (y + 1))). exact Hres. }
      iIntros (k). pe_simpl_subst.
      iApply (type_case_vplace_deep _ _ _ _ vu (Kua α) otyl +[vo ◁ᵥ &uniq{α} u32t] _ _ -[_; _]);
        [simpl; solve_typing|].
      iSplitL; [|iSplitL; [|done]].
      - (* None: the join pays the receipts *)
        tyapply type_seq.
        { apply (type_sum_sumany_vplace_skips_instr _ _ _ vu (Kua α) otyl 0%fin (lts1 α) 2);
            [simpl; solve_typing|reflexivity|apply wf_to_a|simpl; lia|].
          apply lty_blk_ok_incl. simpl. constructor; [solve_typing|constructor]. }
        { solve_typing. } { simpl. reflexivity. }
        tyexact (type_jump (𝔅l:=[uniq_borₛ u32ₛ; vplaceₛ (uniq_borₛ Uₛ)]) _ _ _ [# vo]).
        { by apply elem_of_list_here. }
        { solve_typing. }
        { apply resolve_tctx_just. }
        { reflexivity. }
      - (* Some(ref mut x) *)
        tyapply type_let.
        { apply (type_borrow_place_instr _ _ _ vu (Kpay α) α u32t); [done|solve_typing|simpl; solve_typing..]. }
        { solve_typing. } { simpl. reflexivity. }
        iIntros (vx). pe_simpl_subst.
        tyapply type_seq.
        { apply (type_resolve_val_instr vo (&uniq{α} u32t)). apply uniq_bor.uniq_resolve. solve_typing. }
        { solve_typing. } { reflexivity. }
        tyapply type_seq.
        { apply (type_sum_sumany_vplace_instr _ _ _ vu (Kua α) otyl 1%fin (lts1 α));
            [simpl; solve_typing|reflexivity|apply wf_to_a|by fun_ext=> e; fun_ext=> mm; simpl; lia|
             simpl; set_solver|done]. }
        { solve_typing. } { simpl. reflexivity. }
        tyexact (type_jump (𝔅l:=[uniq_borₛ u32ₛ; vplaceₛ (uniq_borₛ Uₛ)]) _ _ _ [# vx]).
        { by apply elem_of_list_here. }
        { solve_typing. }
        { apply resolve_tctx_just. }
        { reflexivity. }
    }
    intros post [u [o []]] mask π (Hs & HN & HS).
    destruct u as [[[[[l [cs [o0 [o1 []]]]] ξ] d] g] idx].
    destruct Hs as [a0 Ha0]. cbn in Ha0. subst o0.
    rewrite /trans_upper /trans_tail /=. split; [done|].
    destruct a0 as [[]|[a|[]]].
    - (* None: r is other *)
      cbn - [lty_rfn prfn_den]. intros Hx Ho. apply HN; [done| |exact Ho].
      rewrite uniq_bor_future_eq in Hx. rewrite uniq_bor_future_eq.
      rewrite (uniq_prvar_app_irrel _ ((cs, -[Some (inl ()); None]) : ~~ (unionₛ UL Ul))) Hx. apply (den_a α cs [] 0%fin ()).
    - (* Some(x): r borrows the payload *)
      destruct o as [[[[[lo yo] ξo] do'] go] idxo].
      cbn. intros m1 Hm1 Ho Hx Hr. apply (HS a); [done| |exact Ho].
      destruct m1 as [[[[[l1 y1] ξ1] d1] g1] idx1]. cbn in Hm1. subst y1.
      rewrite uniq_bor_future_eq in Hx. rewrite uniq_bor_future_eq.
      rewrite (uniq_prvar_app_irrel _ ((cs, -[Some (inr (inl a)); None]) : ~~ (unionₛ UL Ul))) Hx.
      etrans; [apply (den_a α cs (([false; false], ξ1) :: []) 1%fin a)|].
      rewrite uniq_bor_future_eq in Hr. cbn [uniq_bor_current] in Hr.
      rewrite (lty_rfn_ublk_entry _ _ _ _ _ ξ1); [|reflexivity].
      cbn - [uniq_prvar]. by rewrite Hr.
  Qed.
  (** ** Example 3: payloads that overlap across the variants *)

  (* [enum E { A(u32), B(u64) }], at the tagged layout. *)
  Local Definition El3 : syn_typel := [u32ₛ; u64ₛ].
  Local Definition EL3 := tagged_layout (syn_mty <$> El3).
  Local Definition etyl : typel El3 := +[u32t; u64t].
  Local Definition Et3 := enum_ty EL3 etyl.
  Local Definition E3ₛ := (enumₛ EL3 El3)%ST.
  (* [[u64; 2]], as a struct of two [u64]s. *)
  Local Definition RL := c_layout [MInt u64; MInt u64].
  Local Definition Rl : syn_typel := [u64ₛ; u64ₛ].
  Local Definition Rₛ := structₛ RL Rl.
  Local Definition Rt := struct_ty RL +[u64t; u64t].
  (* [union W { e: E, raw: [u64; 2] }]. *)
  Local Definition Wl : syn_typel := [E3ₛ; Rₛ].
  Local Definition WL := c_union_layout (syn_mty <$> Wl).
  Local Definition Wₛ := unionₛ WL Wl.
  Local Definition Wtl : typel Wl := +[Et3; Rt].
  Local Definition Wt := union_ty WL Wtl.
  Local Definition wE3 : ~~ E3ₛ := pinj (Xl:=El3) 0%fin 0%Z.

  Local Notation Wnone := (+[None; None] : hlist (λ 𝔄, option (lty 𝔄)) Wl).
  Local Notation Kwe α := (PUniq α (PUnionF WL Wtl Wnone 0%fin wE3 PHole)).
  Local Notation KwA α := (PUniq α (PUnionF WL Wtl Wnone 0%fin wE3 (PSum EL3 etyl 0%fin 0%Z PHole))).
  (** The components after the join: the payload of [A] blocked. *)
  Local Notation lts3 α := (+[UniqBlocked u32t α; OfTy u64t] : hlist lty El3).
  Local Notation Uw1 α := (hlist_set Wnone 0%fin (Some (SumAnyLty EL3 (lts3 α)))).

  Local Lemma uapart_e : uapart WL Wl [true; false].
  Proof.
    apply (uapart_one WL Wl [true; false] (0%fin : fin 2)). intros j. inv_fin j; [done|]. intros j.
    inv_fin j; [done|]. intros j. inv_fin j.
  Qed.

  Local Lemma wf_to_e α (i: fin 2) :
    lty_wf_to (pctx_pos (Kwe α)) (SumLty EL3 etyl i (lts3 α +!! i)) (SumAnyLty EL3 (lts3 α)).
  Proof.
    apply lty_wf_to_sum_sumany_uk; [done|by right; left|intros j; apply _| |].
    - intros j. inv_fin j; [done|intros j; inv_fin j; [done|intros j; inv_fin j]].
    - intros j _. inv_fin j; [|intros j; inv_fin j; [|intros j; inv_fin j]];
        simpl; split_and!; try done; first [apply _|apply TCForall_Forall; apply _].
  Qed.

  Local Lemma den_e α cs ζm (j: fin 2) (a: ~~ (El3 !!ₗ j)) π :
    (prfn_den (lty_rfn (UnionLty WL Wtl (Uw1 α)) (cs, -[Some (pinj (Xl:=El3) j a); None]) ζm []) π).2 =
      -[Some (pinj (Xl:=El3) j (prfn_den (lty_rfn (lts3 α +!! j) a ζm [false; false]) π)); None].
  Proof.
    rewrite lty_rfn_union. case_decide as Hd;
      [|exfalso; apply Hd; (inv_fin j; [done|intros j; inv_fin j; [done|intros j; inv_fin j]])].
    clear Hd. revert a. inv_fin j; [|intros j; inv_fin j; [|intros j; inv_fin j]];
      intros a; reflexivity.
  Qed.

  (*
  ```
  #[derive(Clone, Copy)] enum E { A(u32), B(u64) }
  union W { e: E, raw: [u64; 2] }
  fn pick_e<'a>(w: &'a mut W, other: &'a mut u32) {
      let r: &mut u32;
      unsafe { match w.e { E::A(ref mut x) => r = x, E::B(_) => r = other } }   // join at k
      *r = ( *r ).wrapping_add(1);
  }
  ```
  (requires [e] valid) The payloads of [A] and [B] overlap: at [B] the exclusive bytes of [w.e]
  are none, at [A] those of the payload of [A].
  *)
  Definition pick_e : expr := (
    Skip;;                                                           (* w as a place *)
    (Skip;; Skip);;                                                  (* invalidate ( *w).raw *)
    (Skip;; Skip);;                                                  (* *w at e *)
    letcont: "k" ["r"] :=
      Skip;;                                                         (* r as a place *)
      let: "s" := !ᶜ{MInt u32} (pe_addr ((PEVal "r") .*{u32ₛ})) in let: "one" := MLit (VInt 1) in
      let: "v" := BinOp (IntOp IAdd u32) "s" "one" in pe_addr ((PEVal "r") .*{u32ₛ}) <-{MInt u32} "v";;
      Skip;;                                                         (* resolve r *)
      jump: "return" [] in
    case: GetDiscr (syn_mty E3ₛ) (pe_addr ((PEVal "w") .*{Wₛ} .[union_offset WL Wl 0])) of
      [ let: "x" := &ᵘ (pe_ptr ((PEVal "w") .*{Wₛ} .[union_offset WL Wl 0] .as[0] .[enum_offset EL3 El3 0])) in
        Skip;;                                                       (* A: other resolved *)
        Seq Skip Skip;;                                              (* join *)
        jump: "k" ["x"];
        skips 2 (Seq Skip Skip);;                                    (* B: join, paying the receipts *)
        jump: "k" ["other"] ])%E.

  (** RustHorn's specification on the valid fields: [e] is valid; at [A(x)] the final [w.e] is
      [A(x + 1)], at [B(y)] it is [B(y)] and [other] is incremented. *)
  Definition pick_e_spec : predl_trans' [uniq_borₛ Wₛ; uniq_borₛ u32ₛ] (Π! []) :=
    λ post '-[w; o], λ mask π,
      is_Some ((uniq_bor_current w).2 -!! 0%fin) ∧
      (∀ x, (uniq_bor_current w).2 -!! 0%fin = Some (pinj (Xl:=El3) 0%fin x) →
        (uniq_bor_future w π).2 = -[Some (pinj (Xl:=El3) 0%fin (int_wrap u32 (x + 1))); None] →
        uniq_bor_future o π = uniq_bor_current o → post -[] mask π) ∧
      (∀ y, (uniq_bor_current w).2 -!! 0%fin = Some (pinj (Xl:=El3) 1%fin y) →
        (uniq_bor_future w π).2 = -[Some (pinj (Xl:=El3) 1%fin y); None] →
        uniq_bor_future o π = int_wrap u32 (uniq_bor_current o + 1) → post -[] mask π).

  Lemma pick_e_type ϝ α (kr vw vo: val) :
    let I := InvCtx [] ϝ AtomicClosed in
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] I
        [kr ◁cont{[ϝ ⊑ₗ []], I, λ v: vec val 0, +[] } ret_unit]
        +[vw ◁ᵥ &uniq{α} Wt; vo ◁ᵥ &uniq{α} u32t]
        (subst "return" kr (subst "w" vw (subst "other" vo pick_e)))
        pick_e_spec.
  Proof.
    intros I. rewrite /pick_e. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vw α Wt). }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_union_invalidate_leaf_vplace_instr (UL:=WL) _ _ _ vw (PUniq α PHole) Wtl 1%fin);
          [apply _|simpl; solve_typing]).
      tyseq (apply (type_unfold_vplace_union_instr (UL:=WL) _ _ _ vw (PUniq α PHole) Wtl [true; false]);
          [apply uapart_e|simpl; solve_typing]).
      iApply (type_cont_norec [BNamed "r"]
        (λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} u32t; vw ◁ₗ pctx_plug (Kwe α) (SumAnyLty EL3 (lts3 α))])
        (λ (post: pred' (~~ (Π! []))) '-[r; x], λ mask π,
          uniq_bor_future (x.1: ~~ (uniq_borₛ Wₛ)) π =
            prfn_den (lty_rfn (UnionLty WL Wtl (Uw1 α)) (uniq_bor_current (x.1: ~~ (uniq_borₛ Wₛ))) x.2 []) π →
          uniq_bor_future r π = int_wrap u32 (uniq_bor_current r + 1) →
          post -[] mask π) [ϝ ⊑ₗ []] I).
      2: { (* k: w given up, *r incremented *)
        iIntros (k v). inv_vec v=> vr. pe_simpl_subst.
        tyapply typed_body_impl; last first.
        { tyapply typed_body_tctx_incl.
          { apply (tctx_incl_tail (𝔅l:=[])). apply tctx_drop_vplace_uniq; [solve_typing|done|done]. }
          tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vr α u32t). }
          { solve_typing. } { reflexivity. }
          have HR : pctx_rleaf (PUniq α PHole) (OfTy u32t) u32t static by constructor.
          tyapply type_let; [apply (type_read_place_instr _ _ _ vr (PUniq α PHole) (OfTy u32t) u32t static);
            [exact HR|apply _|solve_typing|solve_typing]|solve_typing|simpl; reflexivity|].
          iIntros (vs); pe_simpl_subst.
          tylet (apply (type_val_int_instr u32); apply (bool_decide_unpack _); by vm_compute).
          iIntros (v1); pe_simpl_subst.
          tylet (apply (type_add_instr u32 vs v1)).
          iIntros (vv); pe_simpl_subst.
          tyapply type_seq.
          { eapply (type_write_place_instr _ _ _ vr vv (PUniq α PHole) (OfTy u32t) u32t);
              [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]. }
          { solve_typing. } { simpl. reflexivity. }
          tyapply typed_body_tctx_incl. { apply tctx_vplace_to_uniq. }
          tyapply type_seq.
          { apply (type_resolve_val_instr vr (&uniq{α} u32t)). apply uniq_bor.uniq_resolve. solve_typing. }
          { solve_typing. } { reflexivity. }
          ty_jump_ret. }
        intros post [r [x []]] mask π Hπ. rewrite /trans_upper /trans_tail /ret_unit /=.
        intros Hx _ fb _ d g idx Hres. apply Hπ; [exact Hx|].
        destruct r as [[[[[l y] ξ] d'] g'] idx']. rewrite uniq_bor_future_eq.
        rewrite (uniq_prvar_app_irrel y (int_wrap u32 (y + 1))). exact Hres. }
      iIntros (k). pe_simpl_subst.
      iApply (type_case_vplace_deep _ _ _ _ vw (Kwe α) etyl +[vo ◁ᵥ &uniq{α} u32t] _ _ -[_; _]);
        [simpl; solve_typing|].
      iSplitL; [|iSplitL; [|done]].
      - (* A(ref mut x) *)
        tyapply type_let.
        { apply (type_borrow_place_instr _ _ _ vw (KwA α) α u32t); [done|solve_typing|simpl; solve_typing..]. }
        { solve_typing. } { simpl. reflexivity. }
        iIntros (vx). pe_simpl_subst.
        tyapply type_seq.
        { apply (type_resolve_val_instr vo (&uniq{α} u32t)). apply uniq_bor.uniq_resolve. solve_typing. }
        { solve_typing. } { reflexivity. }
        tyapply type_seq.
        { apply (type_sum_sumany_vplace_instr _ _ _ vw (Kwe α) etyl 0%fin (lts3 α));
            [simpl; solve_typing|reflexivity|apply wf_to_e|by fun_ext=> e; fun_ext=> mm; simpl; lia|
             simpl; set_solver|done]. }
        { solve_typing. } { simpl. reflexivity. }
        tyexact (type_jump (𝔅l:=[uniq_borₛ u32ₛ; vplaceₛ (uniq_borₛ Wₛ)]) _ _ _ [# vx]).
        { by apply elem_of_list_here. }
        { solve_typing. }
        { apply resolve_tctx_just. }
        { reflexivity. }
      - (* B(_): the join pays the receipts *)
        tyapply type_seq.
        { apply (type_sum_sumany_vplace_skips_instr _ _ _ vw (Kwe α) etyl 1%fin (lts3 α) 2);
            [simpl; solve_typing|reflexivity|apply wf_to_e|simpl; lia|].
          apply lty_blk_ok_incl. simpl. constructor; [solve_typing|constructor]. }
        { solve_typing. } { simpl. reflexivity. }
        tyexact (type_jump (𝔅l:=[uniq_borₛ u32ₛ; vplaceₛ (uniq_borₛ Wₛ)]) _ _ _ [# vo]).
        { by apply elem_of_list_here. }
        { solve_typing. }
        { apply resolve_tctx_just. }
        { reflexivity. }
    }
    intros post [w [o []]] mask π (Hs & HA & HB).
    destruct w as [[[[[l [cs [o0 [o1 []]]]] ξ] d] g] idx].
    destruct Hs as [a0 Ha0]. cbn in Ha0. subst o0.
    rewrite /trans_upper /trans_tail /=. split; [done|].
    destruct a0 as [x|[y|[]]].
    - (* A(x): r borrows the payload *)
      destruct o as [[[[[lo yo] ξo] do'] go] idxo].
      cbn. intros m1 Hm1 Ho Hx Hr. apply (HA x); [done| |exact Ho].
      destruct m1 as [[[[[l1 y1] ξ1] d1] g1] idx1]. cbn in Hm1. subst y1.
      rewrite uniq_bor_future_eq in Hx. rewrite uniq_bor_future_eq.
      rewrite (uniq_prvar_app_irrel _ ((cs, -[Some (inl x); None]) : ~~ (unionₛ WL Wl))) Hx.
      etrans; [apply (den_e α cs (([false; false], ξ1) :: []) 0%fin x)|].
      rewrite uniq_bor_future_eq in Hr. cbn [uniq_bor_current] in Hr.
      rewrite (lty_rfn_ublk_entry _ _ _ _ _ ξ1); [|reflexivity].
      cbn - [uniq_prvar]. by rewrite Hr.
    - (* B(y): r is other *)
      cbn. intros Hx Ho. apply (HB y); [done| |exact Ho].
      rewrite uniq_bor_future_eq in Hx. rewrite uniq_bor_future_eq.
      rewrite (uniq_prvar_app_irrel _ ((cs, -[Some (inr (inl y)); None]) : ~~ (unionₛ WL Wl))) Hx. apply (den_e α cs [] 1%fin y).
  Qed.

  (** ** Example 4: an enum at any variant as the sibling of a written field, below a union field *)

  (* [struct P { o: Option<u32>, n: u32 }]. *)
  Local Definition PL := c_layout [syn_mty Oₛ; MInt u32].
  Local Definition Pl : syn_typel := [Oₛ; u32ₛ].
  Local Definition Pₛ := structₛ PL Pl.
  Local Definition Pt := struct_ty PL +[Ot; u32t].
  (* [union U2 { p: P, w: u64 }]. *)
  Local Definition U2l : syn_typel := [Pₛ; u64ₛ].
  Local Definition U2L := c_union_layout (syn_mty <$> U2l).
  Local Definition U2ₛ := unionₛ U2L U2l.
  Local Definition U2tl : typel U2l := +[Pt; u64t].
  Local Definition U2t := union_ty U2L U2tl.
  Local Definition wP : ~~ Pₛ := -[wO; 0%Z].

  Local Notation U2none := (+[None; None] : hlist (λ 𝔄, option (lty 𝔄)) U2l).
  (** The field [p], its field [o], the payload of [o] at [Some], and the field [n] after the join. *)
  Local Notation Kup α := (PUniq α (PUnionF U2L U2tl U2none 0%fin wP PHole)).
  Local Notation Kupo α := (PUniq α (PUnionF U2L U2tl U2none 0%fin wP (PField PL +[] PHole +[OfTy u32t]))).
  Local Notation Kpay2 α := (PUniq α (PUnionF U2L U2tl U2none 0%fin wP
    (PField PL +[] (PSum OL otyl 1%fin 0%Z PHole) +[OfTy u32t]))).
  Local Notation Kupn α := (PUniq α (PUnionF U2L U2tl U2none 0%fin wP
    (PField PL +[SumAnyLty OL (lts1 α)] PHole +[]))).
  (** The entries of the union after the join: [p] with [o] the enum at any variant, [w] invalid. *)
  Local Notation Ub2 α := (hlist_set U2none 0%fin (Some (StructLty PL +[SumAnyLty OL (lts1 α); OfTy u32t]))).

  Local Lemma uapart_p : uapart U2L U2l [true; false].
  Proof.
    apply (uapart_one U2L U2l [true; false] (0%fin : fin 2)). intros j. inv_fin j; [done|]. intros j.
    inv_fin j; [done|]. intros j. inv_fin j.
  Qed.

  Local Lemma wf_to_po α (i: fin 2) :
    lty_wf_to (pctx_pos (Kupo α)) (SumLty OL otyl i (lts1 α +!! i)) (SumAnyLty OL (lts1 α)).
  Proof.
    apply lty_wf_to_sum_sumany_uk; [done|by right; left|intros j; apply _| |].
    - intros j. inv_fin j; [done|intros j; inv_fin j; [done|intros j; inv_fin j]].
    - intros j _. inv_fin j; [|intros j; inv_fin j; [|intros j; inv_fin j]];
        simpl; split_and!; try done; first [apply _|apply TCForall_Forall; apply _].
  Qed.

  Local Lemma den_p α cs ζm (j: fin 2) (a: ~~ (Ol !!ₗ j)) n π :
    (prfn_den (lty_rfn (UnionLty U2L U2tl (Ub2 α)) (cs, -[Some -[pinj (Xl:=Ol) j a; n]; None]) ζm []) π).2 =
      -[Some -[pinj (Xl:=Ol) j (prfn_den (lty_rfn (lts1 α +!! j) a ζm [false; false; false]) π); n]; None].
  Proof.
    rewrite lty_rfn_union. case_decide as Hd; [|by exfalso; apply Hd].
    clear Hd. revert a. inv_fin j; [|intros j; inv_fin j; [|intros j; inv_fin j]];
      intros a; reflexivity.
  Qed.

  (*
  ```
  fn pick_po<'a>(u: &'a mut U2, other: &'a mut u32) {
      let r: &mut u32;
      unsafe {
          match u.p.o { Some(ref mut x) => r = x, None => r = other }   // join at k
          u.p.n = 3;
      }
      *r = ( *r ).wrapping_add(1);
  }
  ```
  (requires [p] valid) The write to [u.p.n] is an exclusive access below the union whose sibling
  [u.p.o] is an enum at any variant with a blocked payload: the union node holds the exclusive
  bytes of [o] at the variant of its value.
  *)
  Definition pick_po : expr := (
    Skip;;                                                           (* u as a place *)
    (Skip;; Skip);;                                                  (* invalidate ( *u).w *)
    (Skip;; Skip);;                                                  (* *u at p *)
    Seq Skip Skip;;                                                  (* ( *u).p unfolded *)
    letcont: "k" ["r"] :=
      let: "three" := MLit (VInt 3) in
      pe_addr ((PEVal "u") .*{U2ₛ} .[union_offset U2L U2l 0] .[struct_offset PL Pl 1]) <-{MInt u32} "three";;
      Skip;;                                                         (* r as a place *)
      let: "s" := !ᶜ{MInt u32} (pe_addr ((PEVal "r") .*{u32ₛ})) in let: "one" := MLit (VInt 1) in
      let: "w" := BinOp (IntOp IAdd u32) "s" "one" in pe_addr ((PEVal "r") .*{u32ₛ}) <-{MInt u32} "w";;
      Skip;;                                                         (* resolve r *)
      jump: "return" [] in
    case: GetDiscr (syn_mty Oₛ) (pe_addr ((PEVal "u") .*{U2ₛ} .[union_offset U2L U2l 0] .[struct_offset PL Pl 0])) of
      [ skips 2 (Seq Skip Skip);;                                    (* None: join, paying the receipts *)
        jump: "k" ["other"];
        let: "x" := &ᵘ (pe_ptr ((PEVal "u") .*{U2ₛ} .[union_offset U2L U2l 0] .[struct_offset PL Pl 0]
          .as[1] .[enum_offset OL Ol 1])) in
        Skip;;                                                       (* Some: other resolved *)
        Seq Skip Skip;;                                              (* join *)
        jump: "k" ["x"] ])%E.

  (** RustHorn's specification on the valid fields: [p] is valid; the final [u.p.n] is [3]; at
      [None] [other] is incremented, at [Some(x)] the payload. *)
  Definition pick_po_spec : predl_trans' [uniq_borₛ U2ₛ; uniq_borₛ u32ₛ] (Π! []) :=
    λ post '-[u; o], λ mask π,
      is_Some ((uniq_bor_current u).2 -!! 0%fin) ∧
      (∀ n, (uniq_bor_current u).2 -!! 0%fin = Some -[pinj (Xl:=Ol) 0%fin (); n] →
        (uniq_bor_future u π).2 = -[Some -[pinj (Xl:=Ol) 0%fin (); 3%Z]; None] →
        uniq_bor_future o π = int_wrap u32 (uniq_bor_current o + 1) → post -[] mask π) ∧
      (∀ a n, (uniq_bor_current u).2 -!! 0%fin = Some -[pinj (Xl:=Ol) 1%fin a; n] →
        (uniq_bor_future u π).2 = -[Some -[pinj (Xl:=Ol) 1%fin (int_wrap u32 (a + 1)); 3%Z]; None] →
        uniq_bor_future o π = uniq_bor_current o → post -[] mask π).

  (** The specification of the continuation of [pick_po]: [u.p.n] written, [u] given up, [*r]
      incremented. *)
  Definition k_po_spec α : predl_trans' [uniq_borₛ u32ₛ; vplaceₛ (uniq_borₛ U2ₛ)] (Π! []) :=
    λ post '-[r; x], λ mask π, ∀ fb, syn_sbytes (3%Z: ~~ u32ₛ) fb →
      uniq_bor_future (pctx_bset (Kupn α) (pctx_set (Kupn α) (x.1: ~~ (uniq_borₛ U2ₛ)) 3%Z) 0 fb) π =
        prfn_den (lty_rfn (UnionLty U2L U2tl (Ub2 α))
          (uniq_bor_current (pctx_bset (Kupn α) (pctx_set (Kupn α) (x.1: ~~ (uniq_borₛ U2ₛ)) 3%Z) 0 fb))
          x.2 []) π →
      uniq_bor_future r π = int_wrap u32 (uniq_bor_current r + 1) →
      post -[] mask π.
  Global Arguments k_po_spec : simpl never.

  Lemma pick_po_type ϝ α (kr vu vo: val) :
    let I := InvCtx [] ϝ AtomicClosed in
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] I
        [kr ◁cont{[ϝ ⊑ₗ []], I, λ v: vec val 0, +[] } ret_unit]
        +[vu ◁ᵥ &uniq{α} U2t; vo ◁ᵥ &uniq{α} u32t]
        (subst "return" kr (subst "u" vu (subst "other" vo pick_po)))
        pick_po_spec.
  Proof.
    intros I. rewrite /pick_po. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vu α U2t). }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_union_invalidate_leaf_vplace_instr (UL:=U2L) _ _ _ vu (PUniq α PHole) U2tl 1%fin);
          [apply _|simpl; solve_typing]).
      tyseq (apply (type_unfold_vplace_union_instr (UL:=U2L) _ _ _ vu (PUniq α PHole) U2tl [true; false]);
          [apply uapart_p|simpl; solve_typing]).
      tyseq (apply (type_unfold_vplace_struct_instr _ _ _ vu PL (Kup α) +[Ot; u32t]); simpl; solve_typing).
      iApply (type_cont_norec [BNamed "r"]
        (λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} u32t; vu ◁ₗ pctx_plug (Kupo α) (SumAnyLty OL (lts1 α))])
        (k_po_spec α) [ϝ ⊑ₗ []] I).
      2: { (* k: u.p.n written, u given up, *r incremented *)
        iIntros (k v). inv_vec v=> vr. pe_simpl_subst.
        tyapply typed_body_impl; last first.
        { tylet (apply (type_val_int_instr u32); apply (bool_decide_unpack _); by vm_compute).
          iIntros (v3); pe_simpl_subst.
          tyapply type_seq.
          { eapply (type_write_place_instr _ _ _ vu v3 (Kupn α) (OfTy u32t) u32t);
              [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]. }
          { solve_typing. } { cbn [pctx_bset pctx_set pctx_get pctx_hole_offset pctx_in_region]; reflexivity. }
          tyapply typed_body_tctx_incl.
          { eapply (tctx_incl_frame_r +[_] +[] +[_]). apply tctx_drop_vplace_uniq; [solve_typing|done|done]. }
          tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vr α u32t). }
          { solve_typing. } { reflexivity. }
          have HR : pctx_rleaf (PUniq α PHole) (OfTy u32t) u32t static by constructor.
          tyapply type_let; [apply (type_read_place_instr _ _ _ vr (PUniq α PHole) (OfTy u32t) u32t static);
            [exact HR|apply _|solve_typing|solve_typing]|solve_typing|simpl; reflexivity|].
          iIntros (vs); pe_simpl_subst.
          tylet (apply (type_val_int_instr u32); apply (bool_decide_unpack _); by vm_compute).
          iIntros (v1); pe_simpl_subst.
          tylet (apply (type_add_instr u32 vs v1)).
          iIntros (vw); pe_simpl_subst.
          tyapply type_seq.
          { eapply (type_write_place_instr _ _ _ vr vw (PUniq α PHole) (OfTy u32t) u32t);
              [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]. }
          { solve_typing. } { simpl. reflexivity. }
          tyapply typed_body_tctx_incl. { apply tctx_vplace_to_uniq. }
          tyapply type_seq.
          { apply (type_resolve_val_instr vr (&uniq{α} u32t)). apply uniq_bor.uniq_resolve. solve_typing. }
          { solve_typing. } { reflexivity. }
          ty_jump_ret. }
        intros post [r [x []]] mask π Hπ. rewrite /k_po_spec in Hπ. rewrite /trans_upper /trans_tail /ret_unit.
        cbn - [pctx_bset pctx_set]. intros _ fb Hfb Hx _ fb' _ d g idx Hres. apply (Hπ fb Hfb); [exact Hx|].
        destruct r as [[[[[l y] ξ] d'] g'] idx']. rewrite uniq_bor_future_eq.
        rewrite (uniq_prvar_app_irrel y (int_wrap u32 (y + 1))). exact Hres. }
      iIntros (k). pe_simpl_subst.
      iApply (type_case_vplace_deep _ _ _ _ vu (Kupo α) otyl +[vo ◁ᵥ &uniq{α} u32t] _ _ -[_; _]);
        [simpl; solve_typing|].
      iSplitL; [|iSplitL; [|done]].
      - (* None: the join pays the receipts *)
        tyapply type_seq.
        { apply (type_sum_sumany_vplace_skips_instr _ _ _ vu (Kupo α) otyl 0%fin (lts1 α) 2);
            [simpl; solve_typing|reflexivity|apply wf_to_po|simpl; lia|].
          apply lty_blk_ok_incl. simpl. constructor; [solve_typing|constructor]. }
        { solve_typing. } { simpl. reflexivity. }
        tyexact (type_jump (𝔅l:=[uniq_borₛ u32ₛ; vplaceₛ (uniq_borₛ U2ₛ)]) _ _ _ [# vo]).
        { by apply elem_of_list_here. }
        { solve_typing. }
        { apply resolve_tctx_just. }
        { reflexivity. }
      - (* Some(ref mut x) *)
        tyapply type_let.
        { apply (type_borrow_place_instr _ _ _ vu (Kpay2 α) α u32t); [done|solve_typing|simpl; solve_typing..]. }
        { solve_typing. } { simpl. reflexivity. }
        iIntros (vx). pe_simpl_subst.
        tyapply type_seq.
        { apply (type_resolve_val_instr vo (&uniq{α} u32t)). apply uniq_bor.uniq_resolve. solve_typing. }
        { solve_typing. } { reflexivity. }
        tyapply type_seq.
        { apply (type_sum_sumany_vplace_instr _ _ _ vu (Kupo α) otyl 1%fin (lts1 α));
            [simpl; solve_typing|reflexivity|apply wf_to_po|by fun_ext=> e; fun_ext=> mm; simpl; lia|
             simpl; set_solver|done]. }
        { solve_typing. } { simpl. reflexivity. }
        tyexact (type_jump (𝔅l:=[uniq_borₛ u32ₛ; vplaceₛ (uniq_borₛ U2ₛ)]) _ _ _ [# vx]).
        { by apply elem_of_list_here. }
        { solve_typing. }
        { apply resolve_tctx_just. }
        { reflexivity. }
    }
    intros post [u [o []]] mask π (Hs & HN & HS).
    destruct u as [[[[[l [cs [o0 [o1 []]]]] ξ] d] g] idx].
    destruct Hs as [p0 Hp0]. cbn in Hp0. subst o0. destruct p0 as [e [n []]].
    rewrite /trans_upper /trans_tail /=. split; [done|].
    destruct e as [[]|[a|[]]].
    - (* None: r is other *)
      rewrite /k_po_spec. cbn - [uniq_bor_future lty_rfn prfn_den]. intros fb Hfb Hx Ho. apply (HN n); [done| |exact Ho].
      rewrite uniq_bor_future_eq (uniq_prvar_app_irrel _ ((cs, -[Some -[inl (); n]; o1]) : ~~ (unionₛ U2L U2l))) in Hx.
      rewrite uniq_bor_future_eq Hx.
      etrans; [eapply (den_p α _ [] 0%fin ())|]. done.
    - (* Some(x): r borrows the payload *)
      destruct o as [[[[[lo yo] ξo] do'] go] idxo].
      rewrite /k_po_spec. cbn - [uniq_bor_future lty_rfn prfn_den]. intros m1 Hm1 Ho fb Hfb Hx Hr. apply (HS a n); [done| |exact Ho].
      destruct m1 as [[[[[l1 y1] ξ1] d1] g1] idx1]. cbn in Hm1. subst y1.
      rewrite uniq_bor_future_eq (uniq_prvar_app_irrel _ ((cs, -[Some -[inr (inl a); n]; o1]) : ~~ (unionₛ U2L U2l))) in Hx.
      rewrite uniq_bor_future_eq Hx.
      etrans; [eapply (den_p α _ (([false; false; false], ξ1) :: []) 1%fin a)|].
      rewrite uniq_bor_future_eq in Hr. cbn [uniq_bor_current] in Hr.
      rewrite (lty_rfn_ublk_entry _ _ _ _ _ ξ1); [|reflexivity].
      cbn - [uniq_prvar]. by rewrite Hr.
  Qed.
End union_sum_join.
