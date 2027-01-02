From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit sum value_ctx own slice uniq_bor place_resolve
  place_read place_write.
From lrust.typing Require Import uniq_util tyapply place_fat place_proj_cases place_puniq place_deep
  place_sum place_sum_any place_sum_any_deep slice_uniq_place slice_elem_place slice_focus_place
  slice_absorb_place slice_enum_place slice_enum_unblock slice_enum_unblock_own minirust_ops place_view
  place_res_view place_res_rslv.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * The column unblock through enums at any variant in the elements of a slice in a box

[bump_some_box] is [bump_some] of [slice_enum_unblock.v] for [b: &mut Box<[(Option<u64>, u64)]>]:
the slice place is the pointee of the box below the borrow, in [Owned] mode. The box unfolded,
its pointee as a slice place, the elements unfolded, the column [.0] lifted to enums at any
variant, the element [i] focused and its discriminant read; at [Some], the payload borrowed at a
local lifetime [β], the element absorbed at the component of [Some] in [Owned] mode
([type_vplace_slice_absorb_sumany_instr] at [pctx_ltail]), [b[k].1] written in the slice place
with the blocked column, [5] written through the borrow, and at the end of [β] the payloads of
[Some] of every element unblocked in [Owned] mode ([unblock_tctx_vplace_slice_col_sumany_own]:
the bytes recorded for the slice in the box get the final bytes of the payloads); then [b] is
given up. At [None], the element is unfocused and [b] given up. *)

Section slice_enum_unblock_own.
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

  (** The pointee of the box referent of a unique borrow. *)
  Notation Kb α := (PUniq α (POwn 0 PHole)).
  Notation Kel vi := (PSliceAt P1 (VariableLength (of_val vi)) w0 Kf0).
  Notation Kpay vi := (PSliceAt P1 (VariableLength (of_val vi)) w0
    (PField PL +[] (PSum OL otyl 1%fin 0%Z PHole) +[OfTy u64t])).
  Notation Kel2 α vk := (PSliceAt (P2 α) (VariableLength (of_val vk)) w0
    (PField PL +[SumAnyLty OL (lts1 α)] PHole +[])).
  Notation elem b i := (PEIndex (VariableLength i) (syn_bsize Pₛ)
    ((PEVal b) .*{boxₛ (sliceₛ Pₛ)} .*{sliceₛ Pₛ})).
  Notation fst b i := ((elem b i) .[struct_offset PL Pl 0]).
  Notation pay b i := ((fst b i) .as[1] .[enum_offset OL Ol 1]).
  Notation snd b k := ((elem b k) .[struct_offset PL Pl 1]).

  Lemma Kel_box_vexpr α (vb vi: val) : pctx_vexpr (PUniq α (POwn 0 (Kel vi))) vb = pe_addr (fst vb vi).
  Proof. done. Qed.
  Lemma Kpay_box_vptr α (vb vi: val) : pctx_vptr (PUniq α (POwn 0 (Kpay vi))) vb = pe_ptr (pay vb vi).
  Proof. done. Qed.
  Lemma Kel2_box_vexpr α β (vb vk: val) : pctx_vexpr (PUniq α (POwn 0 (Kel2 β vk))) vb = pe_addr (snd vb vk).
  Proof. done. Qed.

  Lemma wf_to_sum_sumany α vi (lts: hlist lty Ol) (i: fin 2) :
    (∀ j, lty_no_open (lts +!! j)) →
    (∀ j, j ≠ i → lty_wfg (wpos_child (pctx_pos (PUniq α (POwn 0 (Kel vi)))) UIn) (lts +!! j)) →
    lty_wf_to (pctx_pos (PUniq α (POwn 0 (Kel vi)))) (SumLty OL otyl i (lts +!! i)) (SumAnyLty OL lts).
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
  fn bump_some_box<'a>(b: &'a mut Box<[(Option<u64>, u64)]>, i: usize, k: usize) {
      'β: {
          match b[i].0 {
              Some(ref mut x) => {
                  b[k].1 = b[k].1.wrapping_add(1);   // b[k].1 += 1, without the overflow check
                  *x = 5;
              }
              None => {}
          }
      }
  }
  ```
  *)
  Definition bump_some_box : expr := (
    Skip;;                                                           (* b as a place *)
    Seq Skip Skip;;                                                  (* the box *b unfolded *)
    Seq Skip Skip;;                                                  (* its pointee as a slice place *)
    Seq Skip Skip;;                                                  (* the elements unfolded *)
    Seq Skip Skip;;                                                  (* the column .0 lifted *)
    Seq Skip Skip;;                                                  (* focus on ( **b)[i] *)
    case: (GetDiscr (syn_mty Oₛ) (pe_addr (fst "b" "i"))) of
    [ Seq Skip Skip;;                                                (* None: an enum at any variant *)
      Seq Skip Skip;;                                                (* unfocus *)
      (Skip;; #☠);;                                                  (* give up b *)
      jump: "return" [];
      Newlft;;                                                       (* β *)
      let: "r" := &ᵘ (pe_ptr (pay "b" "i")) in                       (* Some(ref mut x), at β *)
      Seq Skip Skip;;                                                (* an enum at any variant *)
      Seq Skip Skip;;                                                (* absorb *)
      skips 2 (Seq Skip Skip);;                                      (* focus on ( **b)[k] *)
      let: "t" := !ᶜ{MInt u64} (pe_addr (snd "b" "k")) in let: "one" := MLit (VInt 1) in
      let: "u" := BinOp (IntOp IAdd u64) "t" "one" in pe_addr (snd "b" "k") <-{MInt u64} "u";;
      Seq Skip Skip;;                                                (* unfocus *)
      Skip;;                                                         (* r as a place *)
      let: "five" := MLit (VInt 5) in
      pe_addr ((PEVal "r") .*{u64ₛ}) <-{MInt u64} "five";;           (* *x = 5 *)
      Skip;;                                                         (* drop r *)
      Endlft;;                                                       (* end β: unblock the payloads *)
      (Skip;; #☠);;                                                  (* give up b *)
      jump: "return" []])%E.

  Definition ret_unit : predl_trans' [] (Π! []) := λ post '-[], post -[].

  (** RustHorn's specification on the slice in the box: at [Some], its final value has [b[k].1]
      incremented and [5] in [b[i].0]; at [None], it is unchanged. *)
  Definition bump_some_box_spec :
      predl_trans' [uniq_borₛ (boxₛ (sliceₛ Pₛ)); intₛ usize; intₛ usize] (Π! []) :=
    λ post '-[b; i; k], λ mask π, (Z.to_nat i < length (uniq_bor_current b).2)%nat ∧
      (Z.to_nat k < length (uniq_bor_current b).2)%nat ∧
      (∀ a: ~~ u64ₛ, phd (nth (Z.to_nat i) (uniq_bor_current b).2 w0) = pinj (Xl:=[unitₛ; u64ₛ]) 1%fin a →
        (uniq_bor_future b π).2 = imap (λ j (x: ~~ Pₛ), if decide (j = Z.to_nat i)
          then -[pinj (Xl:=[unitₛ; u64ₛ]) 1%fin 5%Z; phd (ptl x)] else x)
          (incr_at (uniq_bor_current b).2 (Z.to_nat k)) →
        post -[] mask π) ∧
      (phd (nth (Z.to_nat i) (uniq_bor_current b).2 w0) = pinj (Xl:=[unitₛ; u64ₛ]) 0%fin () →
        (uniq_bor_future b π).2 = (uniq_bor_current b).2 → post -[] mask π).

  Lemma bump_some_box_type ϝ α (kr vb vi vk: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [kr ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 0, +[] } ret_unit]
        +[vb ◁ᵥ &uniq{α} (own_slice Pt); vi ◁ᵥ int_ty usize; vk ◁ᵥ int_ty usize]
        (subst "return" kr (subst "b" vb (subst "i" vi (subst "k" vk bump_some_box)))) bump_some_box_spec.
  Proof.
    rewrite /bump_some_box. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      (* b as a place; the box unfolded; its pointee as a slice place; the elements unfolded *)
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vb α (own_slice Pt)). }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_unfold_vplace_own_any_instr _ _ _ vb (PUniq α PHole) 0 (slice_ty Pt));
          [by right|solve_typing]).
      tyseq (apply (type_vplace_ofty_to_slice_instr _ _ _ vb (Kb α) Pt); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_unfold_struct_instr _ _ _ vb PL (Kb α)
          (+[Ot; u64t] : typel Pl)); [done|solve_typing]).
      (* the column .0 lifted to enums at any variant *)
      tyseq (apply (type_vplace_slice_ofty_sumany_at_instr _ _ _ vb OL Kf0 (Kb α) otyl);
          [done|done|done|solve_typing]).
      (* the element i focused; the discriminant of b[i].0 *)
      tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ vb (Kb α) PHole P1 vi);
          [done|done|by intros|done|done|done|solve_typing]).
      cbn [pctx_plug].
      rewrite -(Kel_box_vexpr α vb vi).
      iApply (type_case_vplace_sumany_deep _ _ _ _ vb (PUniq α (POwn 0 (Kel vi))) lts0 +[vk ◁ᵥ int_ty usize] _ _ -[_; _]);
        [apply sumany_discr_tagged|solve_typing|].
      iSplitL; [|iSplitL; [|done]].
      - (* None: the element unfocused; b given up *)
        tyapply type_seq.
        { apply (type_sum_sumany_vplace_instr _ _ _ vb (PUniq α (POwn 0 (Kel vi))) (sumany_tyl lts0) 0%fin lts0).
          - solve_typing.
          - reflexivity.
          - apply wf_to_sum_sumany.
            + intros j. inv_fin j; [done|intros j; inv_fin j; [done|intros j; inv_fin j]].
            + intros j Hj. inv_fin j; [done|intros j; inv_fin j; [intros _; simpl; split_and!; done|intros j; inv_fin j]].
          - by fun_ext=> e; fun_ext=> mm.
          - simpl. set_solver.
          - done. }
        { solve_typing. } { simpl. reflexivity. }
        tyseq (apply (type_vplace_slice_unfocus_instr _ _ _ vb (Kb α) PHole P1 (VariableLength vi));
          [done|done|done|done|solve_typing]).
        tyseq (apply (type_giveup_vplace_uniq_instr _ _ _ vb α (OwnPtrLty 0 (SliceLty P1)));
          [solve_typing|simpl; solve_typing|done]).
        (* k dropped *)
        simpl. tyapply typed_body_tctx_incl. { apply tctx_incl_resolve_head. }
        ty_jump_ret.
      - (* Some(ref mut x), at β *)
        tyapply (type_newlft [α]). iIntros (β).
        tyapply type_let.
        { rewrite -(Kpay_box_vptr α). apply (type_borrow_place_instr _ _ _ vb (PUniq α (POwn 0 (Kpay vi))) β u64t).
          - done.
          - solve_typing.
          - simpl. solve_typing.
          - simpl. solve_typing. }
        { solve_typing. } { simpl. reflexivity. }
        iIntros (vr); pe_simpl_subst. cbn [pctx_plug].
        tyapply type_seq.
        { apply (type_sum_sumany_vplace_instr _ _ _ vb (PUniq α (POwn 0 (Kel vi))) otyl 1%fin (lts1 β)).
          - solve_typing.
          - reflexivity.
          - apply wf_to_sum_sumany.
            + intros j. inv_fin j; [done|intros j; inv_fin j; [done|intros j; inv_fin j]].
            + intros j Hj. inv_fin j; [intros _; simpl; split_and!; done|intros j; inv_fin j; [done|intros j; inv_fin j]].
          - by fun_ext=> e; fun_ext=> mm; simpl; lia.
          - simpl. set_solver.
          - done. }
        { solve_typing. } { simpl. reflexivity. }
        (* the element i absorbed at the component of Some, in [Owned] mode *)
        tyseq (apply (type_vplace_slice_absorb_sumany_instr _ _ _ vb (Kb α) OL Kf0 lts0 (lts1 β) 1%fin PHole
            u64t β (VariableLength vi));
          [done|done|done|done|done|intros i; inv_fin i; [done|intros i; inv_fin i; [done|intros i; inv_fin i]]|
           done|done|right; done|solve_typing]).
        (* b[k].1 = b[k].1.wrapping_add(1), in the slice place whose Some column is blocked *)
        tyseq (apply (type_vplace_slice_focus_blk_path_instr _ _ _ vb (Kb α) PHole (P2 β) vk);
          [done|done|done|right; done|done|solve_typing]).
        cbn [pctx_plug].
        tyapply type_let.
        { rewrite -(Kel2_box_vexpr α β). apply (type_read_place_instr _ _ _ vb (PUniq α (POwn 0 (Kel2 β vk)))
            (OfTy u64t) u64t static).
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
        { rewrite -(Kel2_box_vexpr α β). eapply (type_write_place_instr _ _ _ vb vu (PUniq α (POwn 0 (Kel2 β vk)))
            (OfTy u64t) u64t).
          - by apply pctx_wty_same.
          - apply resolve_just.
          - simpl. solve_typing. }
        { solve_typing. } { cbn [pctx_bset pctx_set pctx_get pctx_hole_offset pctx_in_region]; reflexivity. }
        cbn [pctx_plug].
        tyseq (apply (type_vplace_slice_unfocus_blk_instr _ _ _ vb (Kb α) PHole (P2 β) (VariableLength vk));
          [done|done|done|right; done|solve_typing]).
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
        (* end β: the payloads of Some unblocked, in [Owned] mode *)
        tyapply (type_endlft _ _ _ _ β).
        { solve_typing. }
        { simpl. eapply unblock_tctx_impl; last first.
          { apply (unblock_tctx_vplace_slice_col_sumany_own _ (Kb α) OL Kf0 lts0 (lts1 β) 1%fin PHole u64t β);
              [done|done|done|done|done|done|solve_typing|]. apply unblock_tctx_nil. }
          intros π xl xl' H. exact H. }
        tyseq (apply (type_giveup_vplace_uniq_instr _ _ _ vb α (OwnPtrLty 0 (SliceLty P1)));
          [solve_typing|simpl; solve_typing|done]).
        ty_jump_ret.
    }
    intros post [b [i [k []]]] mask π.
    intros (Hi & Hk & HSome & HNone). rewrite /trans_upper /trans_tail /ret_unit.
    cbn [compose id trans_upper trans_tail psepl psepr papp].
    split; [exact Hi|]. intros Hii.
    destruct b as [[[[[lb [[bl bbs] ys]] ξb] db] gb] ib].
    cbn [uniq_bor_current uniq_bor_set_current Datatypes.fst Datatypes.snd] in *.
    destruct (lookup_lt_is_Some_2 ys (Z.to_nat i) Hi) as [[o [n []]] Hp].
    rewrite (nth_lookup_Some _ _ _ _ Hp) in HSome HNone.
    cbn [pctx_get Datatypes.fst Datatypes.snd]. rewrite Hii (nth_lookup_Some _ _ _ _ Hp).
    destruct o as [[]|[a|[]]].
    - cbn [Ol to_xsum phd psepr plookup compose id fin_S_inv]. intros Hfin.
      apply HNone; [done|]. cbn [Datatypes.fst Datatypes.snd] in Hfin |- *. rewrite Hfin.
      cbn [lty_rfn prfn_den Datatypes.fst Datatypes.snd uniq_bor_current].
      rewrite fmap_imap. etrans; [apply (imap_ext _ (λ _ x, x))|].
      { intros k' [x0 [x1 []]] _. destruct x0 as [[]|[?|[]]]; done. }
      etrans; [apply (imap_const (λ x: ~~ Pₛ, x))|]. apply list_fmap_id.
    - specialize (HSome a eq_refl).
      cbn [Ol to_xsum phd psepr plookup compose id fin_S_inv].
      intros m1 Hm1. split; [exact Hk|]. intros Hkk _ fb _ _ fb0 _ d g idx Hres xl' Hrel.
      destruct xl' as [x' []]. destruct Hrel as (Hζ & (zs & Hlz & Hx' & Hz) & _).
      cbn beta iota. intros Hfin.
      apply HSome.
      destruct (lookup_lt_is_Some_2 ys (Z.to_nat k) Hk) as [p Hq].
      destruct m1 as [[[[[l1 y1] ζ1] d1] g1] idx1].
      destruct x' as [x1 ζm']. cbn [Datatypes.fst Datatypes.snd] in Hx', Hfin |- *. subst x1.
      cbn [uniq_bor_current uniq_bor_set_current uniq_bor_set_meta uniq_bor_ξi Datatypes.fst Datatypes.snd
        pctx_get pctx_set pctx_bset] in *.
      fold (px_len (VariableLength vk) 0) in Hlz. fold (px_len (VariableLength vk) 0) in Hfin.
      fold (px_len (VariableLength vk) 0) in Hz. rewrite Hkk in Hlz Hfin Hz.
      rewrite (nth_lookup_Some _ _ _ _ Hq) in Hlz Hfin Hz.
      destruct p as [p0 [p1 []]]. cbn [phd ptl] in Hlz, Hfin, Hz.
      rewrite nth_list_insert in Hlz Hfin Hz; [|try (rewrite ?length_insert; exact Hk)..].
      rewrite list_insert_insert in Hlz Hfin Hz.
      apply (f_equal Datatypes.snd) in Hfin.
      rewrite uniq_bor_future_eq in Hfin.
      rewrite (uniq_prvar_app_irrel _ ((bl, bbs, ys) : ~~ (boxₛ (sliceₛ Pₛ)))) in Hfin.
      rewrite uniq_bor_future_eq Hfin.
      cbn [lty_rfn prfn_den Datatypes.snd Datatypes.fst].
      rewrite fmap_imap. etrans; [apply (imap_ext _ (λ _ x, x))|].
      { intros k' [x0 [x1 []]] _. destruct x0 as [[]|[?|[]]]; done. }
      etrans; [apply (imap_const (λ x: ~~ Pₛ, x))|]. rewrite list_fmap_id.
      match goal with |- zip_with _ ?Y0 zs = _ => set Yl := Y0 in Hlz Hz |- * end.
      have HY : Yl = incr_at ys (Z.to_nat k) by rewrite /Yl /incr_at Hq.
      clearbody Yl. subst Yl.
      fold (px_len (VariableLength vi) 0) in Hz. rewrite Hii in Hz. simpl in Hz.
      have Hpa : ∀ n, false :: false :: false :: replicate n true ++ [false] = [false; false] ++ fcode n ++ [false] by done.
      have HE : zip_with (sumany_col_wset OL Kf0 +[()%T; u64t] 1%fin PHole) (incr_at ys (Z.to_nat k)) zs =
        imap (λ k' (y: ~~ Pₛ), match phd y with
          | inr (inl a) => -[pinj (Xl:=[unitₛ; u64ₛ]) 1%fin (if decide (k' = Z.to_nat i) then 5%Z else a); phd (ptl y)]
          | _ => y end) (incr_at ys (Z.to_nat k)).
      { apply zip_wset_some; [by rewrite Hlz|]. intros k' y a0 Hy Ha.
        destruct (Hz k' y a0 Hy) as (z & Hzk & Hz1); [by rewrite Ha|]. exists z. split; [done|].
        rewrite Hz1 Hpa /blk_rfn blk_lookup_opt_col_filter. case_decide as Hc; rewrite col_path_elem in Hc.
        + rewrite decide_False; [done|intros ->; by apply Hc].
        + have -> : k' = Z.to_nat i by destruct (decide (k' = Z.to_nat i)); [|exfalso; apply Hc; congruence].
          rewrite decide_True // /= decide_True //. etrans; [exact (uniq_prvar_app_irrel (𝔄:=u64ₛ) a0 5 ζ1 π)|exact Hres]. }
      etrans; [exact HE|]. apply imap_ext=> k' x Hx. destruct (incr_at_fst _ _ _ _ Hx) as (x0 & Hx0 & Hph).
      case_decide as Hki.
      + subst k'. rewrite Hp in Hx0. injection Hx0 as <-. rewrite Hph /=. done.
      + destruct x as [[[]|[?|[]]] [x1 []]]; done.
  Qed.
End slice_enum_unblock_own.
