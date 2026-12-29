From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit sum value_ctx own slice uniq_bor place_resolve
  place_read place_write.
From lrust.typing Require Import uniq_util tyapply place_fat place_proj_cases place_puniq place_deep
  place_sum place_sum_any place_sum_any_deep slice_uniq_place slice_elem_place slice_focus_place
  slice_absorb_place slice_enum_place minirust_ops place_view place_res_rslv.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * Enums inside the elements of a uniform slice place ([design_docs/slice-unfold-d8-design.md], §5)

[get_some] matches on [v[i].0] for [v: &mut [(Option<u64>, u64)]] (the enum at the tagged layout).
The elements of the referent are unfolded and their column [.0] lifted to enums at any variant
([type_vplace_slice_ofty_sumany_at_instr]); the element [i] is focused and the discriminant of
its field [.0] read ([type_case_vplace_sumany_deep] at the hole [PSliceAt]).
- [Some(ref mut x)]: the payload is borrowed ([type_borrow_place_instr] through [PSum]), the
  focused enum is an enum at any variant again ([type_sum_sumany_vplace_instr]) and the focused
  element is absorbed at the component of [Some] ([type_vplace_slice_absorb_sumany_instr]: the
  other elements at [Some] get a blocked payload from which nothing was lent, those at [None] are
  unchanged); then [v[j].1] is written while [x] is alive ([type_vplace_slice_focus_blk_path_instr])
  and [x] returned.
- [None]: the element is unfocused, [v[j].1] borrowed and absorbed ([type_vplace_slice_absorb_instr]),
  and returned.
Each path gives [v] up before it returns, so the paths do not join.

[pick_some] (j3 of the design) joins the two paths at one continuation typed at one signature: at
[Some] the column [.1] is frozen ([type_vplace_slice_freeze_instr]), at [None] the payloads of
[Some] ([type_vplace_slice_freeze_sumany_instr]), so both reach the element place type [P3 α];
the continuation gives [v] up at once ([tctx_drop_vplace_uniq]: every leaf of [P3 α] is blocked
or prophecy-independent, [lty_blk_plain], also in the components of the enum at any variant).

e3 of the design (Rust rejects it, E0503): for an enum [T] with variants [A(u64)] and [B(u64)],
[match a[i] { A(ref mut x) => …, … }] and then, while [x] is alive, [match a[j] { B(ref mut y) =>
…, … }]. After the absorb at the component of [A], borrowing the payload of [B] of the element [j]
and absorbing it at the component of [B] would give blocked leaves in two variants of the enum at
any variant, which [lty_colok] excludes (E6 (a)): that absorb does not apply, and the element [j]
can only stay focused. *)

Section slice_enum.
  Context `{!typeG Σ}.

  Notation u64t := (int_ty u64).
  Notation u64ₛ := (intₛ u64).
  (* [Option<u64>], at the tagged layout. *)
  Local Definition Ol : syn_typel := [unitₛ; u64ₛ].
  Local Definition OL := tagged_layout (syn_mty <$> Ol).
  Local Definition otyl : typel Ol := +[(); u64t]%T.
  Local Definition Ot := enum_ty OL otyl.
  Local Definition Oₛ := (enumₛ OL Ol)%ST.
  (* [(Option<u64>, u64)]. *)
  Local Definition PL := c_layout [syn_mty Oₛ; MInt u64].
  Local Definition Pl := [Oₛ; u64ₛ].
  Local Definition Pt := struct_ty PL +[Ot; u64t].
  Local Definition Pₛ := structₛ PL Pl.
  Local Definition P0 : lty Pₛ := StructLty PL (hmap (λ _ ty, OfTy ty) (+[Ot; u64t] : typel Pl)).

  (** The field [.0] of a pair, the components of the enum at any variant, and the element place
      types: [.0] lifted ([P1]), the payload of [Some] blocked at [α] ([P2 α]). *)
  Notation Kf0 := (PField PL +[] PHole +[OfTy u64t]).
  Notation lts0 := (hmap (λ _ ty, OfTy ty) otyl).
  Notation lts1 α := (hlist_set lts0 1%fin (pctx_plug PHole (UniqBlocked u64t α))).
  Notation P1 := (pctx_plug Kf0 (SumAnyLty OL lts0)).
  Notation P2 α := (pctx_plug Kf0 (SumAnyLty OL (lts1 α))).
  Local Definition w0 : ~~ Pₛ := -[pinj (Xl:=[unitₛ; u64ₛ]) 0%fin (); 0%Z].

  (** The field [.0] of the focused element [i], its payload at [Some], and the field [.1] of the
      focused element [k] of the slice places of [P1] and [P2 α]. *)
  Notation Kel vi := (PSliceAt P1 (VariableLength (of_val vi)) w0 Kf0).
  Notation Kpay vi := (PSliceAt P1 (VariableLength (of_val vi)) w0
    (PField PL +[] (PSum OL otyl 1%fin 0%Z PHole) +[OfTy u64t])).
  Notation Kel1 vk := (PSliceAt P1 (VariableLength (of_val vk)) w0 (PField PL +[SumAnyLty OL lts0] PHole +[])).
  Notation Kel2 α vk := (PSliceAt (P2 α) (VariableLength (of_val vk)) w0
    (PField PL +[SumAnyLty OL (lts1 α)] PHole +[])).
  (** The places [v[i].0], the payload of [v[i].0] at [Some], and [v[k].1]. *)
  Notation fst v i := ((PEIndex (VariableLength i) (syn_bsize Pₛ) ((PEVal v) .*{sliceₛ Pₛ}))
    .[struct_offset PL Pl 0]).
  Notation pay v i := ((fst v i) .as[1] .[enum_offset OL Ol 1]).
  Notation snd v k := ((PEIndex (VariableLength k) (syn_bsize Pₛ) ((PEVal v) .*{sliceₛ Pₛ}))
    .[struct_offset PL Pl 1]).

  Lemma Kel_uniq_vexpr α (va vi: val) : pctx_vexpr (PUniq α (Kel vi)) va = pe_addr (fst va vi).
  Proof. done. Qed.
  Lemma Kpay_uniq_vptr α (va vi: val) : pctx_vptr (PUniq α (Kpay vi)) va = pe_ptr (pay va vi).
  Proof. done. Qed.
  Lemma Kel1_uniq_vptr α (va vk: val) : pctx_vptr (PUniq α (Kel1 vk)) va = pe_ptr (snd va vk).
  Proof. done. Qed.
  Lemma Kel2_uniq_vexpr α β (va vk: val) : pctx_vexpr (PUniq α (Kel2 β vk)) va = pe_addr (snd va vk).
  Proof. done. Qed.

  Notation Kf1 := (PField PL +[SumAnyLty OL lts0] PHole +[]).

  Lemma wf_to_sum_sumany α vi (lts: hlist lty Ol) (i: fin 2) :
    (∀ j, lty_no_open (lts +!! j)) →
    (∀ j, j ≠ i → lty_wfg (wpos_child (pctx_pos (PUniq α (Kel vi))) UIn) (lts +!! j)) →
    lty_wf_to (pctx_pos (PUniq α (Kel vi))) (SumLty OL otyl i (lts +!! i)) (SumAnyLty OL lts).
  Proof.
    intros Ho Hw. apply lty_wf_to_sum_sumany_uk; [done|by right; left| |done|done].
    intros j. inv_fin j; [apply _|intros j; inv_fin j; [apply _|intros j; inv_fin j]].
  Qed.

  (** The list of pairs [xs] with the field [.1] of element [j] incremented (wrapping). *)
  Local Definition incr_at (xs: list (~~ Pₛ)) (j: nat) : list (~~ Pₛ) :=
    match xs !! j with
    | Some p => <[j := -[phd p; int_wrap u64 (phd (ptl p) + 1)]]> xs
    | None => xs
    end.

  (*
  ```
  fn get_some<'a>(v: &'a mut [(Option<u64>, u64)], i: usize, j: usize) -> &'a mut u64 {
      match v[i].0 {
          Some(ref mut x) => {
              v[j].1 = v[j].1.wrapping_add(1);   // v[j].1 += 1, without the overflow check
              x
          }
          None => &mut v[j].1,
      }
  }
  ```
  (Rust accepts the write while [x] is alive: the column [.1] is not borrowed.)
  *)
  Definition get_some : expr := (
    Skip;;                                                           (* v as a place *)
    Seq Skip Skip;;                                                  (* the elements of *v unfolded *)
    Seq Skip Skip;;                                                  (* the column .0 lifted *)
    Seq Skip Skip;;                                                  (* focus on v[i] *)
    case: (GetDiscr (syn_mty Oₛ) (pe_addr (fst "v" "i"))) of
    [ Seq Skip Skip;;                                                (* None: an enum at any variant *)
      Seq Skip Skip;;                                                (* unfocus *)
      Seq Skip Skip;;                                                (* focus on v[j] *)
      let: "r" := &ᵘ (pe_ptr (snd "v" "j")) in                       (* &mut v[j].1 *)
      Seq Skip Skip;;                                                (* absorb *)
      (Skip;; #☠);;                                                  (* give up v *)
      jump: "return" ["r"];
      let: "r" := &ᵘ (pe_ptr (pay "v" "i")) in                       (* Some(ref mut x) *)
      Seq Skip Skip;;                                                (* an enum at any variant *)
      Seq Skip Skip;;                                                (* absorb *)
      skips 2 (Seq Skip Skip);;                                      (* focus on v[j] *)
      let: "t" := !ᶜ{MInt u64} (pe_addr (snd "v" "j")) in let: "one" := MLit (VInt 1) in
      let: "u" := BinOp (IntOp IAdd u64) "t" "one" in pe_addr (snd "v" "j") <-{MInt u64} "u";;
      Seq Skip Skip;;                                                (* unfocus *)
      (Skip;; #☠);;                                                  (* give up v *)
      jump: "return" ["r"]])%E.

  Definition ret_r : predl_trans' [uniq_borₛ u64ₛ] (uniq_borₛ u64ₛ) := λ post '-[r], post r.

  (** RustHorn's specification: at [Some], [x] is the payload of [v[i].0] and the final value of
      [v] has [v[j].1] incremented and the final value of [x] in [v[i].0]; at [None], the result
      is [v[j].1] and the final value of [v] has its final value there. *)
  Definition get_some_spec : predl_trans' [uniq_borₛ (sliceₛ Pₛ); intₛ usize; intₛ usize] (uniq_borₛ u64ₛ) :=
    λ post '-[v; i; j], λ mask π, (Z.to_nat i < length (uniq_bor_current v))%nat ∧
      (Z.to_nat j < length (uniq_bor_current v))%nat ∧
      (∀ a: ~~ u64ₛ, phd (nth (Z.to_nat i) (uniq_bor_current v) w0) = pinj (Xl:=[unitₛ; u64ₛ]) 1%fin a →
        ∀ r: ~~ (uniq_borₛ u64ₛ), uniq_bor_current r = a →
        uniq_bor_future v π = imap (λ k (x: ~~ Pₛ), if decide (k = Z.to_nat i)
          then -[pinj (Xl:=[unitₛ; u64ₛ]) 1%fin (uniq_bor_future r π); phd (ptl x)] else x)
          (incr_at (uniq_bor_current v) (Z.to_nat j)) →
        post r mask π) ∧
      (phd (nth (Z.to_nat i) (uniq_bor_current v) w0) = pinj (Xl:=[unitₛ; u64ₛ]) 0%fin () →
        ∀ r: ~~ (uniq_borₛ u64ₛ), uniq_bor_current r = phd (ptl (nth (Z.to_nat j) (uniq_bor_current v) w0)) →
        uniq_bor_future v π = imap (λ k (x: ~~ Pₛ), if decide (k = Z.to_nat j)
          then -[phd x; uniq_bor_future r π] else x) (uniq_bor_current v) →
        post r mask π).

  Lemma get_some_type ϝ α (kr va vi vj: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [kr ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} u64t] } ret_r]
        +[va ◁ᵥ &uniq{α} (slice_ty Pt); vi ◁ᵥ int_ty usize; vj ◁ᵥ int_ty usize]
        (subst "return" kr (subst "v" va (subst "i" vi (subst "j" vj get_some)))) get_some_spec.
  Proof.
    rewrite /get_some. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      (* v as a place; the elements of its referent unfolded; the column .0 lifted *)
      tyapply type_seq. { apply (type_uniq_slice_to_vplace_instr _ _ _ va α Pt). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_vplace_slice_unfold_struct_instr _ _ _ va PL (PUniq α PHole)
          (+[Ot; u64t] : typel Pl)); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_ofty_sumany_at_instr _ _ _ va OL Kf0 (PUniq α PHole) otyl);
          [done|done|done|solve_typing]).
      (* the element i focused *)
      tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ va (PUniq α PHole) PHole P1 vi);
          [done|done|by intros|done|done|done|solve_typing]).
      cbn [pctx_plug].
      (* the discriminant of v[i].0 *)
      rewrite -(Kel_uniq_vexpr α va vi).
      iApply (type_case_vplace_sumany_deep _ _ _ _ va (PUniq α (Kel vi)) lts0 +[vj ◁ᵥ int_ty usize] _ _ -[_; _]);
        [apply sumany_discr_tagged|solve_typing|].
      iSplitL; [|iSplitL; [|done]].
      - (* None: the element unfocused; &mut v[j].1, absorbed *)
        tyapply type_seq.
        { apply (type_sum_sumany_vplace_instr _ _ _ va (PUniq α (Kel vi)) (sumany_tyl lts0) 0%fin lts0).
          - solve_typing.
          - reflexivity.
          - apply wf_to_sum_sumany.
            + intros j. inv_fin j; [done|intros j; inv_fin j; [done|intros j; inv_fin j]].
            + intros j Hj. inv_fin j; [done|intros j; inv_fin j; [intros _; simpl; split_and!; done|intros j; inv_fin j]].
          - by fun_ext=> e; fun_ext=> mm.
          - simpl. set_solver.
          - done. }
        { solve_typing. } { simpl. reflexivity. }
        tyseq (apply (type_vplace_slice_unfocus_instr _ _ _ va (PUniq α PHole) PHole P1 (VariableLength vi));
          [done|done|done|done|solve_typing]).
        tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ va (PUniq α PHole) PHole P1 vj);
          [done|done|by intros|done|done|done|solve_typing]).
        cbn [pctx_plug].
        tylet (rewrite -(Kel1_uniq_vptr α); apply (type_borrow_place_instr _ _ _ va (PUniq α (Kel1 vj)) α u64t);
          [done|solve_typing|simpl; solve_typing..]).
        iIntros (vr); pe_simpl_subst. cbn [pctx_plug].
        tyseq (apply (type_vplace_slice_absorb_instr _ _ _ va (PUniq α PHole) Kf1 u64t α (VariableLength vj));
          [done|done|done|done|left; by eexists|solve_typing]).
        tyseq (apply (type_giveup_vplace_uniq_instr _ _ _ va α (SliceLty (pctx_plug Kf1 (UniqBlocked u64t α))));
          [solve_typing|simpl; solve_typing|done]).
        ty_jump_ret.
      - (* Some(ref mut x) *)
        tyapply type_let.
        { rewrite -(Kpay_uniq_vptr α). apply (type_borrow_place_instr _ _ _ va (PUniq α (Kpay vi)) α u64t).
          - done.
          - solve_typing.
          - simpl. solve_typing.
          - simpl. solve_typing. }
        { solve_typing. } { simpl. reflexivity. }
        iIntros (vr); pe_simpl_subst. cbn [pctx_plug].
        tyapply type_seq.
        { apply (type_sum_sumany_vplace_instr _ _ _ va (PUniq α (Kel vi)) otyl 1%fin (lts1 α)).
          - solve_typing.
          - reflexivity.
          - apply wf_to_sum_sumany.
            + intros j. inv_fin j; [done|intros j; inv_fin j; [done|intros j; inv_fin j]].
            + intros j Hj. inv_fin j; [intros _; simpl; split_and!; done|intros j; inv_fin j; [done|intros j; inv_fin j]].
          - by fun_ext=> e; fun_ext=> mm; simpl; lia.
          - simpl. set_solver.
          - done. }
        { solve_typing. } { simpl. reflexivity. }
        tyseq (apply (type_vplace_slice_absorb_sumany_instr _ _ _ va (PUniq α PHole) OL Kf0 lts0 (lts1 α) 1%fin PHole
            u64t α (VariableLength vi));
          [done|done|done|done|done|intros i; inv_fin i; [done|intros i; inv_fin i; [done|intros i; inv_fin i]]|
           done|done|left; by eexists|solve_typing]).
        (* the element j focused, in the slice place whose Some column is blocked *)
        tyseq (apply (type_vplace_slice_focus_blk_path_instr _ _ _ va (PUniq α PHole) PHole (P2 α) vj);
          [done|done|done|left; by eexists|done|solve_typing]).
        cbn [pctx_plug].
        (* v[j].1 = v[j].1.wrapping_add(1) *)
        tylet (rewrite -(Kel2_uniq_vexpr α α); apply (type_read_place_instr _ _ _ va (PUniq α (Kel2 α vj)) (OfTy u64t) u64t static);
          [by constructor|apply _|solve_typing|solve_typing]).
        iIntros (vt); pe_simpl_subst.
        tylet (apply (type_val_int_instr u64); apply (bool_decide_unpack _); by vm_compute).
        iIntros (v1); pe_simpl_subst.
        tylet (apply (type_add_instr u64 vt v1)).
        iIntros (vu); pe_simpl_subst.
        tyseq (rewrite -(Kel2_uniq_vexpr α α); eapply (type_write_place_instr _ _ _ va vu (PUniq α (Kel2 α vj)) (OfTy u64t) u64t);
          [by apply pctx_wty_same|apply resolve_just|solve_typing]).
        cbn [pctx_plug].
        tyseq (apply (type_vplace_slice_unfocus_blk_instr _ _ _ va (PUniq α PHole) PHole (P2 α) (VariableLength vj));
          [done|done|done|left; by eexists|solve_typing]).
        tyseq (apply (type_giveup_vplace_uniq_instr _ _ _ va α (SliceLty (P2 α)));
          [solve_typing|simpl; solve_typing|done]).
        ty_jump_ret.
    }
    intros post [a [i [j []]]] mask π. simpl.
    intros (Hi & Hj & HSome & HNone). rewrite /trans_upper /trans_tail /ret_r /=.
    set ii := match eval_path vi with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    set jj := match eval_path vj with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    split; [exact Hi|]. intros Hii.
    destruct a as [[[[[la ys] ξa] da] ga] ia]. cbn [uniq_bor_current uniq_bor_set_current] in *.
    destruct (lookup_lt_is_Some_2 ys (Z.to_nat i) Hi) as [[o [n []]] Hp].
    rewrite (nth_lookup_Some _ _ _ _ Hp) in HSome HNone.
    rewrite Hii (nth_lookup_Some _ _ _ _ Hp).
    destruct o as [[]|[a|[]]]; simpl.
    - (* None *)
      specialize (HNone eq_refl).
      split; [exact Hj|]. intros Hjj m1 Hm1 Hfin.
      apply HNone; [by rewrite Hm1 Hjj|]. rewrite -Hjj.
      rewrite uniq_bor_future_eq in Hfin. rewrite (uniq_prvar_app_irrel _ ys) in Hfin.
      rewrite uniq_bor_future_eq Hfin fmap_imap. apply imap_ext=> k x _.
      have Hpa : ∀ n, false :: true :: false :: replicate n true ++ [] = [false; true] ++ fcode n ++ [] by done.
      rewrite !Hpa /blk_rfn blk_lookup_opt_col_filter.
      destruct x as [x0 [x1 []]].
      case_decide as Hc; rewrite col_path_elem in Hc.
      + rewrite decide_False; [|intros ->; by apply Hc].
        by destruct x0 as [[]|[?|[]]]; rewrite /prfn_sum /=.
      + have -> : k = jj by destruct (decide (k = jj)); [|exfalso; apply Hc; congruence].
        rewrite /= decide_True // decide_True //.
        destruct m1 as [[[[[l1 y1] ζi] d1] g1] idx1]. rewrite uniq_bor_future_eq.
        destruct x0 as [[]|[?|[]]]; rewrite /prfn_sum /=; by rewrite (uniq_prvar_app_irrel (𝔄:=u64ₛ) x1 y1).
    - (* Some *)
      specialize (HSome a eq_refl).
      intros m1 Hm1. split; [exact Hj|]. intros Hjj _ fb _ Hfin.
      apply HSome; [by rewrite Hm1 (nth_lookup_Some _ _ _ _ Hp)|].
      rewrite uniq_bor_future_eq in Hfin. rewrite (uniq_prvar_app_irrel _ ys) in Hfin.
      rewrite uniq_bor_future_eq Hfin.
      destruct (lookup_lt_is_Some_2 ys (Z.to_nat j) Hj) as [p Hq].
      rewrite /incr_at Hq Hjj (nth_lookup_Some _ _ _ _ Hq) nth_list_insert; [|done].
      rewrite list_insert_insert. destruct p as [p0 [p1 []]]. cbn [phd ptl].
      rewrite fmap_imap. apply imap_ext=> k x Hx.
      have Hpa : ∀ n, false :: false :: false :: replicate n true ++ [] = [false; false] ++ fcode n ++ [] by done.
      rewrite !Hpa.
      destruct (decide (k = Z.to_nat i)) as [->|Hki].
      + have Hx0 : phd x = inr (inl a).
        { apply list_lookup_insert_Some in Hx as [(Heq & <- & _)|(_ & Hx)].
          - rewrite -Heq Hq in Hp. by injection Hp as -> _.
          - rewrite Hp in Hx. by injection Hx as <-. }
        destruct x as [x0 [x1 []]]. cbn [phd] in Hx0. subst x0.
        rewrite /prfn_sum /= /blk_rfn blk_lookup_opt_col_filter decide_False;
          [|rewrite col_path_elem; congruence].
        rewrite /= decide_True //.
        destruct m1 as [[[[[l1 y1] ζi] d1] g1] idx1]. rewrite uniq_bor_future_eq.
        simpl. by rewrite (uniq_prvar_app_irrel (𝔄:=u64ₛ) a y1).
      + destruct x as [x0 [x1 []]]. destruct x0 as [[]|[x0|[]]]; rewrite /prfn_sum /=; [done|].
        rewrite /blk_rfn blk_lookup_opt_col_filter decide_True; [done|]. rewrite col_path_elem. congruence.
  Qed.
  (** The element place type after the join of [pick_some]: the payloads of [Some] and the field
      [.1] blocked; the field [.1] with the field [.0] an enum at any variant whose payload of
      [Some] is blocked, and the field [.0] with the field [.1] blocked. *)
  Notation P3 α := (StructLty PL +[SumAnyLty OL (lts1 α); UniqBlocked u64t α]).
  Notation Kf1b α := (PField PL +[SumAnyLty OL (lts1 α)] PHole +[]).
  Notation Kf0b α := (PField PL +[] PHole +[UniqBlocked u64t α]).

  (*
  ```
  fn pick_some<'a>(v: &'a mut [(Option<u64>, u64)], i: usize, j: usize) -> &'a mut u64 {
      let r = match v[i].0 { Some(ref mut x) => x, None => &mut v[j].1 };   // join at k
      r
  }
  ```
  *)
  Definition pick_some : expr := (
    Skip;;                                                           (* v as a place *)
    Seq Skip Skip;;                                                  (* the elements of *v unfolded *)
    Seq Skip Skip;;                                                  (* the column .0 lifted *)
    letcont: "k" ["r"] :=
      jump: "return" ["r"] in                                        (* v given up *)
    Seq Skip Skip;;                                                  (* focus on v[i] *)
    case: (GetDiscr (syn_mty Oₛ) (pe_addr (fst "v" "i"))) of
    [ Seq Skip Skip;;                                                (* None: an enum at any variant *)
      Seq Skip Skip;;                                                (* unfocus *)
      Seq Skip Skip;;                                                (* focus on v[j] *)
      let: "r" := &ᵘ (pe_ptr (snd "v" "j")) in                       (* &mut v[j].1 *)
      Seq Skip Skip;;                                                (* absorb *)
      skips 2 (Seq Skip Skip);;                                      (* the payloads of Some frozen *)
      jump: "k" ["r"];
      let: "r" := &ᵘ (pe_ptr (pay "v" "i")) in                       (* Some(ref mut x) *)
      Seq Skip Skip;;                                                (* an enum at any variant *)
      Seq Skip Skip;;                                                (* absorb *)
      skips 2 (Seq Skip Skip);;                                      (* the column .1 frozen *)
      jump: "k" ["r"]])%E.

  (** RustHorn's specification: at [Some], [r] is the payload of [v[i].0] and the final value of
      [v] has the final value of [r] there; at [None], [r] is [v[j].1] and the final value of [v]
      has the final value of [r] there. *)
  Definition pick_some_spec : predl_trans' [uniq_borₛ (sliceₛ Pₛ); intₛ usize; intₛ usize] (uniq_borₛ u64ₛ) :=
    λ post '-[v; i; j], λ mask π, (Z.to_nat i < length (uniq_bor_current v))%nat ∧
      (∀ a: ~~ u64ₛ, phd (nth (Z.to_nat i) (uniq_bor_current v) w0) = pinj (Xl:=[unitₛ; u64ₛ]) 1%fin a →
        ∀ r: ~~ (uniq_borₛ u64ₛ), uniq_bor_current r = a →
        uniq_bor_future v π = imap (λ k (x: ~~ Pₛ), if decide (k = Z.to_nat i)
          then -[pinj (Xl:=[unitₛ; u64ₛ]) 1%fin (uniq_bor_future r π); phd (ptl x)] else x)
          (uniq_bor_current v) →
        post r mask π) ∧
      (phd (nth (Z.to_nat i) (uniq_bor_current v) w0) = pinj (Xl:=[unitₛ; u64ₛ]) 0%fin () →
        (Z.to_nat j < length (uniq_bor_current v))%nat ∧
        ∀ r: ~~ (uniq_borₛ u64ₛ), uniq_bor_current r = phd (ptl (nth (Z.to_nat j) (uniq_bor_current v) w0)) →
        uniq_bor_future v π = imap (λ k (x: ~~ Pₛ), if decide (k = Z.to_nat j)
          then -[phd x; uniq_bor_future r π] else x) (uniq_bor_current v) →
        post r mask π).

  Lemma pick_some_type ϝ α (kr va vi vj: val) :
    let I := InvCtx [] ϝ AtomicClosed in
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] I
        [kr ◁cont{[ϝ ⊑ₗ []], I, λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} u64t] } ret_r]
        +[va ◁ᵥ &uniq{α} (slice_ty Pt); vi ◁ᵥ int_ty usize; vj ◁ᵥ int_ty usize]
        (subst "return" kr (subst "v" va (subst "i" vi (subst "j" vj pick_some)))) pick_some_spec.
  Proof.
    intros I. rewrite /pick_some. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      (* v as a place; the elements of its referent unfolded; the column .0 lifted *)
      tyapply type_seq. { apply (type_uniq_slice_to_vplace_instr _ _ _ va α Pt). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_vplace_slice_unfold_struct_instr _ _ _ va PL (PUniq α PHole)
          (+[Ot; u64t] : typel Pl)); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_ofty_sumany_at_instr _ _ _ va OL Kf0 (PUniq α PHole) otyl);
          [done|done|done|solve_typing]).
      iApply (type_cont_norec [BNamed "r"]
        (λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} u64t; va ◁ₗ pctx_plug (PUniq α PHole) (SliceLty (P3 α))])
        (λ (post: pred' (~~ (uniq_borₛ u64ₛ))) '-[r; x], λ mask π,
          uniq_bor_future (x.1: ~~ (uniq_borₛ (sliceₛ Pₛ))) π =
            prfn_den (lty_rfn (SliceLty (P3 α)) (uniq_bor_current (x.1: ~~ (uniq_borₛ (sliceₛ Pₛ)))) x.2 []) π →
          post r mask π) [ϝ ⊑ₗ []] I).
      2: { (* k: v given up, r returned *)
        iIntros (k v). inv_vec v=> vr. pe_simpl_subst.
        tyapply typed_body_impl; last first.
        { tyapply typed_body_tctx_incl.
          { apply (tctx_incl_tail (𝔅l:=[])). apply tctx_drop_vplace_uniq; [solve_typing|done|done]. }
          ty_jump_ret. }
        intros post [r [v []]] mask π Hπ. rewrite /trans_upper /trans_tail /ret_r /=. first [exact Hπ|by intros; apply Hπ]. }
      iIntros (k). pe_simpl_subst.
      (* the element i focused; the discriminant of v[i].0 *)
      tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ va (PUniq α PHole) PHole P1 vi);
          [done|done|by intros|done|done|done|solve_typing]).
      cbn [pctx_plug].
      rewrite -(Kel_uniq_vexpr α va vi).
      iApply (type_case_vplace_sumany_deep _ _ _ _ va (PUniq α (Kel vi)) lts0 +[vj ◁ᵥ int_ty usize] _ _ -[_; _]);
        [apply sumany_discr_tagged|solve_typing|].
      iSplitL; [|iSplitL; [|done]].
      - (* None: the element unfocused; &mut v[j].1, absorbed; the payloads of Some frozen *)
        tyapply type_seq.
        { apply (type_sum_sumany_vplace_instr _ _ _ va (PUniq α (Kel vi)) (sumany_tyl lts0) 0%fin lts0).
          - solve_typing.
          - reflexivity.
          - apply wf_to_sum_sumany.
            + intros j. inv_fin j; [done|intros j; inv_fin j; [done|intros j; inv_fin j]].
            + intros j Hj. inv_fin j; [done|intros j; inv_fin j; [intros _; simpl; split_and!; done|intros j; inv_fin j]].
          - by fun_ext=> e; fun_ext=> mm.
          - simpl. set_solver.
          - done. }
        { solve_typing. } { simpl. reflexivity. }
        tyseq (apply (type_vplace_slice_unfocus_instr _ _ _ va (PUniq α PHole) PHole P1 (VariableLength vi));
          [done|done|done|done|solve_typing]).
        tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ va (PUniq α PHole) PHole P1 vj);
          [done|done|by intros|done|done|done|solve_typing]).
        cbn [pctx_plug].
        tylet (rewrite -(Kel1_uniq_vptr α); apply (type_borrow_place_instr _ _ _ va (PUniq α (Kel1 vj)) α u64t);
          [done|solve_typing|simpl; solve_typing..]).
        iIntros (vr); pe_simpl_subst. cbn [pctx_plug].
        tyseq (apply (type_vplace_slice_absorb_instr _ _ _ va (PUniq α PHole) Kf1 u64t α (VariableLength vj));
          [done|done|done|done|left; by eexists|solve_typing]).
        tyseq (apply (type_vplace_slice_freeze_sumany_instr _ _ _ va (PUniq α PHole) OL (Kf0b α) lts0 (lts1 α)
            1%fin PHole u64t α);
          [done|done|done|done|done|intros i; inv_fin i; [done|intros i; inv_fin i; [done|intros i; inv_fin i]]|
           done|done|left; by eexists|solve_typing|solve_typing]).
        tyexact (type_jump (𝔅l:=[uniq_borₛ u64ₛ; vplaceₛ (uniq_borₛ (sliceₛ Pₛ))]) _ _ _ [# vr]).
        { by apply elem_of_list_here. }
        { solve_typing. }
        { apply resolve_tctx_just. }
        { reflexivity. }
      - (* Some(ref mut x): the payload borrowed and absorbed; the column .1 frozen *)
        tyapply type_let.
        { rewrite -(Kpay_uniq_vptr α). apply (type_borrow_place_instr _ _ _ va (PUniq α (Kpay vi)) α u64t).
          - done.
          - solve_typing.
          - simpl. solve_typing.
          - simpl. solve_typing. }
        { solve_typing. } { simpl. reflexivity. }
        iIntros (vr); pe_simpl_subst. cbn [pctx_plug].
        tyapply type_seq.
        { apply (type_sum_sumany_vplace_instr _ _ _ va (PUniq α (Kel vi)) otyl 1%fin (lts1 α)).
          - solve_typing.
          - reflexivity.
          - apply wf_to_sum_sumany.
            + intros j. inv_fin j; [done|intros j; inv_fin j; [done|intros j; inv_fin j]].
            + intros j Hj. inv_fin j; [intros _; simpl; split_and!; done|intros j; inv_fin j; [done|intros j; inv_fin j]].
          - by fun_ext=> e; fun_ext=> mm; simpl; lia.
          - simpl. set_solver.
          - done. }
        { solve_typing. } { simpl. reflexivity. }
        tyseq (apply (type_vplace_slice_absorb_sumany_instr _ _ _ va (PUniq α PHole) OL Kf0 lts0 (lts1 α) 1%fin PHole
            u64t α (VariableLength vi));
          [done|done|done|done|done|intros i; inv_fin i; [done|intros i; inv_fin i; [done|intros i; inv_fin i]]|
           done|done|left; by eexists|solve_typing]).
        tyseq (apply (type_vplace_slice_freeze_instr _ _ _ va (PUniq α PHole) (Kf1b α) u64t α);
          [done|done|done|done|left; by eexists|solve_typing|solve_typing]).
        tyexact (type_jump (𝔅l:=[uniq_borₛ u64ₛ; vplaceₛ (uniq_borₛ (sliceₛ Pₛ))]) _ _ _ [# vr]).
        { by apply elem_of_list_here. }
        { solve_typing. }
        { apply resolve_tctx_just. }
        { reflexivity. }
    }
    intros post [a [i [j []]]] mask π. simpl.
    intros (Hi & HSome & HNone). rewrite /trans_upper /trans_tail /=.
    set ii := match eval_path vi with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    set jj := match eval_path vj with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    split; [exact Hi|]. intros Hii.
    destruct a as [[[[[la ys] ξa] da] ga] ia]. cbn [uniq_bor_current uniq_bor_set_current] in *.
    destruct (lookup_lt_is_Some_2 ys (Z.to_nat i) Hi) as [[o [n []]] Hp].
    rewrite (nth_lookup_Some _ _ _ _ Hp) in HSome HNone.
    rewrite Hii (nth_lookup_Some _ _ _ _ Hp).
    have Hp0 : ∀ n, false :: false :: false :: replicate n true ++ [] = [false; false] ++ fcode n ++ [] by done.
    have Hp1 : ∀ n, false :: true :: false :: replicate n true ++ [] = [false; true] ++ fcode n ++ [] by done.
    destruct o as [[]|[a|[]]]; simpl.
    - (* None: the field .1 of the element j borrowed, the payloads of Some frozen *)
      destruct (HNone eq_refl) as [Hj HN].
      split; [exact Hj|]. intros Hjj m1 Hm1 Hfin.
      apply HN; [by rewrite Hm1 Hjj|]. rewrite -Hjj Hfin fmap_imap. apply imap_ext=> k x _.
      destruct x as [x0 [x1 []]].
      destruct x0 as [[]|[x0|[]]]; rewrite /prfn_sum /= ?Hp0 ?Hp1 /blk_rfn;
        [|rewrite (blk_lookup_opt_col_filter_out [false; false] [] None _ ([false; false] ++ fcode k ++ []));
          [|by apply col_path_elem]];
        rewrite (blk_lookup_opt_col_filter_in [false; false] [] None _ ([false; true] ++ fcode k ++ []));
          [|intros (j' & _ & Heq); simpl in Heq; congruence| |intros (j' & _ & Heq); simpl in Heq; congruence];
        rewrite blk_lookup_opt_col_filter;
        case_decide as Hc; rewrite col_path_elem in Hc.
      + rewrite decide_False; [done|intros ->; by apply Hc].
      + have -> : k = jj by destruct (decide (k = jj)); [|exfalso; apply Hc; congruence].
        rewrite /= decide_True // decide_True //.
        destruct m1 as [[[[[l1 y1] ζi] d1] g1] idx1]. rewrite uniq_bor_future_eq.
        simpl. by rewrite (uniq_prvar_app_irrel (𝔄:=u64ₛ) x1 y1).
      + rewrite decide_False; [done|intros ->; by apply Hc].
      + have -> : k = jj by destruct (decide (k = jj)); [|exfalso; apply Hc; congruence].
        rewrite /= decide_True // decide_True //.
        destruct m1 as [[[[[l1 y1] ζi] d1] g1] idx1]. rewrite uniq_bor_future_eq.
        simpl. by rewrite (uniq_prvar_app_irrel (𝔄:=u64ₛ) x1 y1).
    - (* Some: the payload of the element i borrowed, the column .1 frozen *)
      specialize (HSome a eq_refl).
      intros m1 Hm1 Hfin.
      apply HSome; [by rewrite Hm1 (nth_lookup_Some _ _ _ _ Hp)|]. rewrite Hfin fmap_imap.
      apply imap_ext=> k x Hx.
      destruct (decide (k = Z.to_nat i)) as [->|Hki].
      + have Hx0 : phd x = inr (inl a) by rewrite Hp in Hx; by injection Hx as <-.
        destruct x as [x0 [x1 []]]. cbn [phd] in Hx0. subst x0.
        rewrite /prfn_sum /= ?Hp0 ?Hp1 /blk_rfn.
        rewrite (blk_lookup_opt_col_filter_out [false; true] [] None _ ([false; true] ++ fcode (Z.to_nat i) ++ []));
          [|by apply col_path_elem].
        rewrite (blk_lookup_opt_col_filter_in [false; true] [] None _ ([false; false] ++ fcode (Z.to_nat i) ++ []));
          [|intros (j' & _ & Heq); simpl in Heq; congruence].
        rewrite blk_lookup_opt_col_filter decide_False; [|rewrite col_path_elem; congruence].
        rewrite /= decide_True //.
        destruct m1 as [[[[[l1 y1] ζi] d1] g1] idx1]. rewrite uniq_bor_future_eq.
        simpl. by rewrite (uniq_prvar_app_irrel (𝔄:=u64ₛ) a y1).
      + destruct x as [x0 [x1 []]].
        destruct x0 as [[]|[x0|[]]]; rewrite /prfn_sum /= ?Hp0 ?Hp1 /blk_rfn;
          rewrite (blk_lookup_opt_col_filter_out [false; true] [] None _ ([false; true] ++ fcode k ++ []));
          try (by apply col_path_elem); [done|].
        rewrite (blk_lookup_opt_col_filter_in [false; true] [] None _ ([false; false] ++ fcode k ++ []));
          [|intros (j' & _ & Heq); simpl in Heq; congruence].
        rewrite blk_lookup_opt_col_filter decide_True; [done|]. rewrite col_path_elem. congruence.
  Qed.
End slice_enum.
