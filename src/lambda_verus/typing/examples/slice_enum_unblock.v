From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit sum value_ctx own slice uniq_bor place_resolve
  place_read place_write.
From lrust.typing Require Import uniq_util tyapply place_fat place_proj_cases place_puniq place_deep
  place_sum place_sum_any place_sum_any_deep slice_uniq_place slice_elem_place slice_focus_place
  slice_absorb_place slice_enum_place slice_enum_unblock minirust_ops place_view place_res_rslv.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * The column unblock through enums at any variant inside the elements of a uniform slice place

[bump_some] borrows the payload of [v[i].0] for [v: &mut [(Option<u64>, u64)]] at a local
lifetime [β] ([Some(ref mut x)]), writes [v[j].1] while [x] is alive (the element [i] absorbed at
the component of [Some], [type_vplace_slice_absorb_sumany_instr]), writes through [x], and at the
end of [β] unblocks the payloads of [Some] of every element
([unblock_tctx_vplace_slice_col_sumany]); then [v[j].1] is read again. Each path of the [match]
reads [v[j].1] and returns (the paths do not join). *)

Section slice_enum_unblock.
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

  Notation Kf0 := (PField PL +[] PHole +[OfTy u64t]).
  Notation lts0 := (hmap (λ _ ty, OfTy ty) otyl).
  Notation lts1 α := (hlist_set lts0 1%fin (pctx_plug PHole (UniqBlocked u64t α))).
  Notation P1 := (pctx_plug Kf0 (SumAnyLty OL lts0)).
  Notation P2 α := (pctx_plug Kf0 (SumAnyLty OL (lts1 α))).
  Local Definition w0 : ~~ Pₛ := -[pinj (Xl:=[unitₛ; u64ₛ]) 0%fin (); 0%Z].

  Notation Kel vi := (PSliceAt P1 (VariableLength (of_val vi)) w0 Kf0).
  Notation Kpay vi := (PSliceAt P1 (VariableLength (of_val vi)) w0
    (PField PL +[] (PSum OL otyl 1%fin 0%Z PHole) +[OfTy u64t])).
  Notation Kel1 vk := (PSliceAt P1 (VariableLength (of_val vk)) w0 (PField PL +[SumAnyLty OL lts0] PHole +[])).
  Notation Kel2 α vk := (PSliceAt (P2 α) (VariableLength (of_val vk)) w0
    (PField PL +[SumAnyLty OL (lts1 α)] PHole +[])).
  Notation fst v i := ((PEIndex (VariableLength i) (syn_bsize Pₛ) ((PEVal v) .*{sliceₛ Pₛ}))
    .[struct_offset PL Pl 0]).
  Notation pay v i := ((fst v i) .as[1] .[enum_offset OL Ol 1]).
  Notation snd v k := ((PEIndex (VariableLength k) (syn_bsize Pₛ) ((PEVal v) .*{sliceₛ Pₛ}))
    .[struct_offset PL Pl 1]).

  Lemma Kel_uniq_vexpr α (va vi: val) : pctx_vexpr (PUniq α (Kel vi)) va = pe_addr (fst va vi).
  Proof. done. Qed.
  Lemma Kpay_uniq_vptr α (va vi: val) : pctx_vptr (PUniq α (Kpay vi)) va = pe_ptr (pay va vi).
  Proof. done. Qed.
  Lemma Kel1_uniq_vexpr α (va vk: val) : pctx_vexpr (PUniq α (Kel1 vk)) va = pe_addr (snd va vk).
  Proof. done. Qed.
  Lemma Kel2_uniq_vexpr α β (va vk: val) : pctx_vexpr (PUniq α (Kel2 β vk)) va = pe_addr (snd va vk).
  Proof. done. Qed.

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

  Lemma incr_at_length xs j : length (incr_at xs j) = length xs.
  Proof. rewrite /incr_at. destruct (xs !! j); [apply length_insert|done]. Qed.

  Lemma incr_at_fst xs j k x : incr_at xs j !! k = Some x → ∃ x0, xs !! k = Some x0 ∧ phd x = phd x0.
  Proof.
    rewrite /incr_at. destruct (xs !! j) as [p|] eqn:Hp; [|intros ?; by exists x].
    intros Hk. apply list_lookup_insert_Some in Hk as [(-> & <- & _)|(_ & Hk)]; [by exists p|by exists x].
  Qed.

  (** The values of the elements after the unblock of the payloads of [Some]: at [Some a], the
      payload [f k a]. *)
  Lemma zip_wset_some (ys: list (~~ Pₛ)) (zs: list (option (Z * list fbyte))) (f: nat → Z → Z) :
    length zs = length ys →
    (∀ k y a, ys !! k = Some y → phd y = pinj (Xl:=[unitₛ; u64ₛ]) 1%fin a →
      ∃ z, zs !! k = Some (Some z) ∧ z.1 = f k a) →
    zip_with (sumany_col_wset OL Kf0 +[()%T; u64t] 1%fin PHole) ys zs =
      imap (λ k (y: ~~ Pₛ), match phd y with
        | inr (inl a) => -[pinj (Xl:=[unitₛ; u64ₛ]) 1%fin (f k a); phd (ptl y)] | _ => y end) ys.
  Proof.
    revert zs f. induction ys as [|y ys IH]; intros [|z zs] f Hl H; simpl in Hl; try lia; [done|].
    cbn [zip_with]. rewrite imap_cons. f_equal.
    - destruct y as [y0 [y1 []]]. destruct y0 as [[]|[a|[]]]; simpl.
      + by destruct z.
      + destruct (H 0%nat _ a eq_refl eq_refl) as ([x fb] & Hz' & Hx). simpl in Hz'. injection Hz' as ->.
        simpl in Hx. subst x. done.
    - apply (IH zs (λ k, f (S k))); [exact (eq_add_S _ _ Hl)|]. intros k y' a Hy' Ha. exact (H (S k) y' a Hy' Ha).
  Qed.

  (*
  ```
  fn bump_some(v: &mut [(Option<u64>, u64)], i: usize, j: usize) -> u64 {
      match v[i].0 {
          Some(ref mut x) => {
              v[j].1 = v[j].1.wrapping_add(1);   // v[j].1 += 1, without the overflow check
              *x = 5;
          }
          None => {}
      }
      v[j].1
  }
  ```
  (The lifetime of [x] ends with the arm; then [v] is used again.)
  *)
  Definition bump_some : expr := (
    Skip;;                                                           (* v as a place *)
    Seq Skip Skip;;                                                  (* the elements of *v unfolded *)
    Seq Skip Skip;;                                                  (* the column .0 lifted *)
    Seq Skip Skip;;                                                  (* focus on v[i] *)
    case: (GetDiscr (syn_mty Oₛ) (pe_addr (fst "v" "i"))) of
    [ Seq Skip Skip;;                                                (* None: an enum at any variant *)
      Seq Skip Skip;;                                                (* unfocus *)
      Seq Skip Skip;;                                                (* focus on v[j] *)
      let: "w" := !ᶜ{MInt u64} (pe_addr (snd "v" "j")) in            (* v[j].1 *)
      Seq Skip Skip;;                                                (* unfocus *)
      (Skip;; #☠);;                                                  (* give up v *)
      jump: "return" ["w"];
      Newlft;;                                                       (* β *)
      let: "r" := &ᵘ (pe_ptr (pay "v" "i")) in                       (* Some(ref mut x), at β *)
      Seq Skip Skip;;                                                (* an enum at any variant *)
      Seq Skip Skip;;                                                (* absorb *)
      skips 2 (Seq Skip Skip);;                                      (* focus on v[j] *)
      let: "t" := !ᶜ{MInt u64} (pe_addr (snd "v" "j")) in let: "one" := MLit (VInt 1) in
      let: "u" := BinOp (IntOp IAdd u64) "t" "one" in pe_addr (snd "v" "j") <-{MInt u64} "u";;
      Seq Skip Skip;;                                                (* unfocus *)
      Skip;;                                                         (* r as a place *)
      let: "five" := MLit (VInt 5) in
      pe_addr ((PEVal "r") .*{u64ₛ}) <-{MInt u64} "five";;           (* *x = 5 *)
      Skip;;                                                         (* drop r *)
      Endlft;;                                                       (* end β: unblock the payloads *)
      Seq Skip Skip;;                                                (* focus on v[j] *)
      let: "w" := !ᶜ{MInt u64} (pe_addr (snd "v" "j")) in            (* v[j].1 *)
      Seq Skip Skip;;                                                (* unfocus *)
      (Skip;; #☠);;                                                  (* give up v *)
      jump: "return" ["w"]])%E.

  Definition ret_w : predl_trans' [u64ₛ] u64ₛ := λ post '-[w], post w.

  (** RustHorn's specification: at [Some], the final value of [v] has [v[j].1] incremented and
      [5] in [v[i].0], and the result is its [v[j].1]; at [None], [v] is unchanged and the result
      is [v[j].1]. *)
  Definition bump_some_spec : predl_trans' [uniq_borₛ (sliceₛ Pₛ); intₛ usize; intₛ usize] u64ₛ :=
    λ post '-[v; i; j], λ mask π, (Z.to_nat i < length (uniq_bor_current v))%nat ∧
      (Z.to_nat j < length (uniq_bor_current v))%nat ∧
      (∀ a: ~~ u64ₛ, phd (nth (Z.to_nat i) (uniq_bor_current v) w0) = pinj (Xl:=[unitₛ; u64ₛ]) 1%fin a →
        uniq_bor_future v π = imap (λ k (x: ~~ Pₛ), if decide (k = Z.to_nat i)
          then -[pinj (Xl:=[unitₛ; u64ₛ]) 1%fin 5%Z; phd (ptl x)] else x)
          (incr_at (uniq_bor_current v) (Z.to_nat j)) →
        post (phd (ptl (nth (Z.to_nat j) (incr_at (uniq_bor_current v) (Z.to_nat j)) w0))) mask π) ∧
      (phd (nth (Z.to_nat i) (uniq_bor_current v) w0) = pinj (Xl:=[unitₛ; u64ₛ]) 0%fin () →
        uniq_bor_future v π = uniq_bor_current v →
        post (phd (ptl (nth (Z.to_nat j) (uniq_bor_current v) w0))) mask π).

  Lemma bump_some_type ϝ α (kr va vi vj: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [kr ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 1, +[vhd v ◁ᵥ u64t] } ret_w]
        +[va ◁ᵥ &uniq{α} (slice_ty Pt); vi ◁ᵥ int_ty usize; vj ◁ᵥ int_ty usize]
        (subst "return" kr (subst "v" va (subst "i" vi (subst "j" vj bump_some)))) bump_some_spec.
  Proof.
    rewrite /bump_some. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      (* v as a place; the elements of its referent unfolded; the column .0 lifted *)
      tyapply type_seq. { apply (type_uniq_slice_to_vplace_instr _ _ _ va α Pt). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_vplace_slice_unfold_struct_instr _ _ _ va PL (PUniq α PHole)
          (+[Ot; u64t] : typel Pl)); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_ofty_sumany_at_instr _ _ _ va OL Kf0 (PUniq α PHole) otyl);
          [done|done|done|solve_typing]).
      (* the element i focused; the discriminant of v[i].0 *)
      tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ va (PUniq α PHole) PHole P1 vi);
          [done|done|by intros|done|done|done|solve_typing]).
      cbn [pctx_plug].
      rewrite -(Kel_uniq_vexpr α va vi).
      iApply (type_case_vplace_sumany_deep _ _ _ _ va (PUniq α (Kel vi)) lts0 +[vj ◁ᵥ int_ty usize] _ _ -[_; _]);
        [apply sumany_discr_tagged|solve_typing|].
      iSplitL; [|iSplitL; [|done]].
      - (* None: the element unfocused; v[j].1 read *)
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
        tylet (rewrite -(Kel1_uniq_vexpr α); apply (type_read_place_instr _ _ _ va (PUniq α (Kel1 vj)) (OfTy u64t) u64t static);
          [by constructor|apply _|solve_typing|solve_typing]).
        iIntros (vw); pe_simpl_subst. cbn [pctx_plug].
        tyseq (apply (type_vplace_slice_unfocus_instr _ _ _ va (PUniq α PHole) PHole P1 (VariableLength vj));
          [done|done|done|done|solve_typing]).
        tyseq (apply (type_giveup_vplace_uniq_instr _ _ _ va α (SliceLty P1));
          [solve_typing|simpl; solve_typing|done]).
        ty_jump_ret.
      - (* Some(ref mut x), at β; j copied (it is used twice) *)
        tyapply typed_body_tctx_incl.
        { eapply tctx_incl_tail. apply (copy_val_tctx_incl _ +[] vj). }
        tyapply (type_newlft [α]). iIntros (β).
        tyapply type_let.
        { rewrite -(Kpay_uniq_vptr α). apply (type_borrow_place_instr _ _ _ va (PUniq α (Kpay vi)) β u64t).
          - done.
          - solve_typing.
          - simpl. solve_typing.
          - simpl. solve_typing. }
        { solve_typing. } { simpl. reflexivity. }
        iIntros (vr); pe_simpl_subst. cbn [pctx_plug].
        tyapply type_seq.
        { apply (type_sum_sumany_vplace_instr _ _ _ va (PUniq α (Kel vi)) otyl 1%fin (lts1 β)).
          - solve_typing.
          - reflexivity.
          - apply wf_to_sum_sumany.
            + intros j. inv_fin j; [done|intros j; inv_fin j; [done|intros j; inv_fin j]].
            + intros j Hj. inv_fin j; [intros _; simpl; split_and!; done|intros j; inv_fin j; [done|intros j; inv_fin j]].
          - by fun_ext=> e; fun_ext=> mm; simpl; lia.
          - simpl. set_solver.
          - done. }
        { solve_typing. } { simpl. reflexivity. }
        tyseq (apply (type_vplace_slice_absorb_sumany_instr _ _ _ va (PUniq α PHole) OL Kf0 lts0 (lts1 β) 1%fin PHole
            u64t β (VariableLength vi));
          [done|done|done|done|done|intros i; inv_fin i; [done|intros i; inv_fin i; [done|intros i; inv_fin i]]|
           done|done|left; by eexists|solve_typing]).
        (* v[j].1 = v[j].1.wrapping_add(1), in the slice place whose Some column is blocked *)
        tyseq (apply (type_vplace_slice_focus_blk_path_instr _ _ _ va (PUniq α PHole) PHole (P2 β) vj);
          [done|done|done|left; by eexists|done|solve_typing]).
        cbn [pctx_plug].
        tyapply type_let.
        { rewrite -(Kel2_uniq_vexpr α β). apply (type_read_place_instr _ _ _ va (PUniq α (Kel2 β vj)) (OfTy u64t) u64t static).
          - simpl. constructor.
          - apply _.
          - solve_typing.
          - simpl. solve_typing. }
        { solve_typing. } { simpl. reflexivity. }
        iIntros (vt); pe_simpl_subst.
        tylet (apply (type_val_int_instr u64); apply (bool_decide_unpack _); by vm_compute).
        iIntros (v1); pe_simpl_subst.
        tylet (apply (type_add_instr u64 vt v1)).
        iIntros (vu); pe_simpl_subst.
        tyapply type_seq.
        { rewrite -(Kel2_uniq_vexpr α β). eapply (type_write_place_instr _ _ _ va vu (PUniq α (Kel2 β vj)) (OfTy u64t) u64t).
          - by apply pctx_wty_same.
          - apply resolve_just.
          - simpl. solve_typing. }
        { solve_typing. } { simpl. reflexivity. }
        cbn [pctx_plug].
        tyseq (apply (type_vplace_slice_unfocus_blk_instr _ _ _ va (PUniq α PHole) PHole (P2 β) (VariableLength vj));
          [done|done|done|left; by eexists|solve_typing]).
        (* *x = 5; x dropped *)
        tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vr β u64t). }
        { solve_typing. } { reflexivity. }
        tylet (apply (type_val_int_instr u64); apply (bool_decide_unpack _); by vm_compute).
        iIntros (v5); pe_simpl_subst.
        tyapply type_seq.
        { eapply (type_write_place_instr _ _ _ vr v5 (PUniq β PHole) (OfTy u64t) u64t);
            [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]. }
        { solve_typing. } { simpl. reflexivity. }
        tyapply typed_body_tctx_incl.
        { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_vplace_to_uniq. }
        tyapply type_seq.
        { apply (type_resolve_val_instr vr (&uniq{β} u64t)). apply uniq_bor.uniq_resolve. solve_typing. }
        { solve_typing. } { reflexivity. }
        (* end β: the payloads of Some unblocked *)
        tyapply (type_endlft _ _ _ _ β).
        { solve_typing. }
        { simpl. eapply unblock_tctx_impl; last first.
          { apply (unblock_tctx_vplace_slice_col_sumany _ (PUniq α PHole) OL Kf0 lts0 (lts1 β) 1%fin PHole u64t β);
              [done|done|done|done|done|by eexists|solve_typing|]. apply unblock_tctx_just. }
          intros π xl xl' H. exact H. }
        (* v[j].1 read *)
        tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ va (PUniq α PHole) PHole P1 vj);
          [done|done|by intros|done|done|done|solve_typing]).
        cbn [pctx_plug].
        tylet (rewrite -(Kel1_uniq_vexpr α); apply (type_read_place_instr _ _ _ va (PUniq α (Kel1 vj)) (OfTy u64t) u64t static);
          [by constructor|apply _|solve_typing|solve_typing]).
        iIntros (vw); pe_simpl_subst. cbn [pctx_plug].
        tyseq (apply (type_vplace_slice_unfocus_instr _ _ _ va (PUniq α PHole) PHole P1 (VariableLength vj));
          [done|done|done|done|solve_typing]).
        tyseq (apply (type_giveup_vplace_uniq_instr _ _ _ va α (SliceLty P1));
          [solve_typing|simpl; solve_typing|done]).
        ty_jump_ret.
    }
    intros post [a [i [j []]]] mask π. simpl.
    intros (Hi & Hj & HSome & HNone). rewrite /trans_upper /trans_tail /ret_w /=.
    set ii := match eval_path vi with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    set jj := match eval_path vj with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    split; [exact Hi|]. intros Hii.
    destruct a as [[[[[la ys] ξa] da] ga] ia]. cbn [uniq_bor_current uniq_bor_set_current] in *.
    destruct (lookup_lt_is_Some_2 ys (Z.to_nat i) Hi) as [[o [n []]] Hp].
    rewrite (nth_lookup_Some _ _ _ _ Hp) in HSome HNone.
    rewrite Hii (nth_lookup_Some _ _ _ _ Hp).
    destruct o as [[]|[a|[]]]; simpl.
    - (* None *)
      split; [exact Hj|]. intros Hjj Hfin.
      have Hnth : nth jj ys w0 = nth (Z.to_nat j) ys w0 by rewrite Hjj.
      rewrite Hnth. apply HNone; [done|]. rewrite Hfin fmap_imap.
      etrans; [apply (imap_ext _ (λ _ x, x))|].
      { intros k [x0 [x1 []]] _. destruct x0 as [[]|[?|[]]]; done. }
      etrans; [apply (imap_const (λ x: ~~ Pₛ, x))|]. apply list_fmap_id.
    - (* Some *)
      specialize (HSome a eq_refl).
      intros m1 Hm1. split; [exact Hj|]. intros Hjj _ fb _ _ fb0 _ d g idx Hres xl' Hrel.
      destruct xl' as [x' [jv []]]. destruct Hrel as (Hζ & (zs & Hlz & Hx' & Hz) & Hjv).
      injection Hjv as ->.
      destruct (lookup_lt_is_Some_2 ys (Z.to_nat j) Hj) as [p Hq].
      rewrite Hjj in Hlz Hx' Hz |- *.
      rewrite (nth_lookup_Some _ _ _ _ Hq) in Hlz Hx' Hz.
      destruct p as [p0 [p1 []]]. simpl in Hlz, Hx', Hz.
      rewrite nth_list_insert in Hlz Hx' Hz; [|lia..].
      rewrite list_insert_insert in Hlz Hx' Hz.
      match type of Hx' with context [zip_with _ ?Y0 zs] => set Yl := Y0 in Hlz Hx' Hz end.
      have HY : Yl = incr_at ys (Z.to_nat j) by rewrite /Yl /incr_at Hq.
      clearbody Yl. subst Yl.
      have Hlen : length (incr_at ys (Z.to_nat j)) = length ys by rewrite /incr_at Hq length_insert.
      destruct m1 as [[[[[l1 y1] ζ1] d1] g1] idx1]. simpl in Hres. cbn [uniq_bor_current] in Hm1.
      cbn [uniq_bor_ξi] in Hz.
      rewrite Hx'. cbn [uniq_bor_current]. split; [rewrite length_zip_with Hlz Hlen Nat.min_id; exact Hj|].
      intros _ Hfin.
      (* the payloads after the unblock: 5 at i (r resolved), the current payload elsewhere *)
      have Hpa : ∀ n, false :: false :: false :: replicate n true ++ [] = [false; false] ++ fcode n ++ [] by done.
      have HE : zip_with (sumany_col_wset OL Kf0 +[()%T; u64t] 1%fin PHole) (incr_at ys (Z.to_nat j)) zs =
        imap (λ k (y: ~~ Pₛ), match phd y with
          | inr (inl a) => -[pinj (Xl:=[unitₛ; u64ₛ]) 1%fin (if decide (k = Z.to_nat i) then 5%Z else a); phd (ptl y)]
          | _ => y end) (incr_at ys (Z.to_nat j)).
      { apply zip_wset_some; [by rewrite Hlz|]. intros k y a0 Hy Ha.
        destruct (Hz k y a0 Hy) as (z & Hzk & Hz1); [by rewrite Ha|]. exists z. split; [done|].
        rewrite Hz1 Hpa /blk_rfn blk_lookup_opt_col_filter. case_decide as Hc; rewrite col_path_elem in Hc.
        - rewrite decide_False; [done|intros ->; by apply Hc].
        - have -> : k = Z.to_nat i by destruct (decide (k = Z.to_nat i)); [|exfalso; apply Hc; congruence].
          rewrite decide_True // /= decide_True //. etrans; [exact (uniq_prvar_app_irrel (𝔄:=u64ₛ) a0 5 ζ1 π)|exact Hres]. }
      set G := (λ k (x: ~~ Pₛ), if decide (k = Z.to_nat i)
        then -[pinj (Xl:=[unitₛ; u64ₛ]) 1%fin 5%Z; phd (ptl x)] else x).
      have HF : imap (λ k (y: ~~ Pₛ), match phd y with
          | inr (inl a) => -[pinj (Xl:=[unitₛ; u64ₛ]) 1%fin (if decide (k = Z.to_nat i) then 5%Z else a); phd (ptl y)]
          | _ => y end) (incr_at ys (Z.to_nat j)) = imap G (incr_at ys (Z.to_nat j)).
      { apply imap_ext=> k x Hx. destruct (incr_at_fst _ _ _ _ Hx) as (x0 & Hx0 & Hph). rewrite /G.
        case_decide as Hki.
        - subst k. rewrite Hp in Hx0. injection Hx0 as <-. rewrite Hph /=. done.
        - destruct x as [[[]|[?|[]]] [x1 []]]; done. }
      rewrite HE HF in Hfin. rewrite uniq_bor_future_eq (uniq_prvar_app_irrel _ ys) in Hfin.
      rewrite uniq_bor_future_eq in HSome. rewrite HE HF.
      destruct (lookup_lt_is_Some_2 (incr_at ys (Z.to_nat j)) (Z.to_nat j)) as [x Hx]; [by rewrite incr_at_length|].
      rewrite (nth_lookup_Some _ _ _ _ Hx) in HSome.
      rewrite (nth_lookup_Some (imap G (incr_at ys (Z.to_nat j))) _ _ (G (Z.to_nat j) x));
        [|by rewrite list_lookup_imap Hx].
      have Hv : (π (uniq_prvar ys ξa)).1 = imap G (incr_at ys (Z.to_nat j)).
      { rewrite Hfin fmap_imap. etrans; [apply (imap_ext _ (λ _ x, x))|].
        { intros k [x0 [x1 []]] _. destruct x0 as [[]|[?|[]]]; done. }
        etrans; [apply (imap_const (λ x: ~~ Pₛ, x))|]. apply list_fmap_id. }
      rewrite /G. case_decide; apply HSome; exact Hv.
  Qed.
End slice_enum_unblock.
