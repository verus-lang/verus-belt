From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit sum value_ctx own slice uniq_bor place_resolve
  place_read place_write.
From lrust.typing Require Import uniq_util tyapply place_fat place_proj_cases place_puniq place_deep
  place_sum place_sum_any place_sum_any_deep slice_uniq_place slice_elem_place slice_focus_place
  slice_absorb_place slice_enum_place slice_enum_unblock slice_enum_share minirust_ops place_view place_res_rslv.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * Shared payloads of enums at any variant inside the elements of a uniform slice place

[read_some] shares the payload of [v[i].0] for [v: &mut [(Option<u64>, u64)]] ([Some(ref x)]),
writes [v[j].1] while [x] is alive (the element [i] absorbed with a shared-blocked component of
[Some], [type_vplace_slice_share_absorb_sumany_instr]: the payloads of the other elements at
[Some] are shared too), and reads [*x]; [v] is given up at the lifetime of the share.

[get_set_some] shares the payload at a local lifetime [β]; at the end of [β] the payloads of
[Some] of every element are unblocked at once ([unblock_tctx_vplace_slice_comp], through the
enum at any variant: [cunblk_sumany]), and [v[j].1] is written. *)

Section slice_enum_share.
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
  Notation P1 := (pctx_plug Kf0 (SumAnyLty OL lts0)).
  Local Definition w0 : ~~ Pₛ := -[pinj (Xl:=[unitₛ; u64ₛ]) 0%fin (); 0%Z].

  Notation Kel vi := (PSliceAt P1 (VariableLength (of_val vi)) w0 Kf0).
  Notation Kpay vi := (PSliceAt P1 (VariableLength (of_val vi)) w0
    (PField PL +[] (PSum OL otyl 1%fin 0%Z PHole) +[OfTy u64t])).
  Notation Kel1 vk := (PSliceAt P1 (VariableLength (of_val vk)) w0 (PField PL +[SumAnyLty OL lts0] PHole +[])).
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


  Notation lts2 α := (hlist_set lts0 1%fin (pctx_plug PHole (ShrBlocked (OfTy u64t) α))).
  Notation P4 α := (pctx_plug Kf0 (SumAnyLty OL (lts2 α))).
  Notation Kel4 α vk := (PSliceAt (P4 α) (VariableLength (of_val vk)) w0
    (PField PL +[SumAnyLty OL (lts2 α)] PHole +[])).
  Lemma Kel4_uniq_vexpr α β (va vk: val) : pctx_vexpr (PUniq α (Kel4 β vk)) va = pe_addr (snd va vk).
  Proof. done. Qed.

  (*
  ```
  fn read_some(v: &mut [(Option<u64>, u64)], i: usize, j: usize) -> u64 {
      match v[i].0 {
          Some(ref x) => {
              v[j].1 = v[j].1.wrapping_add(1);   // v[j].1 += 1, without the overflow check
              *x
          }
          None => v[j].1,
      }
  }
  ```
  *)
  Definition read_some : expr := (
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
      let: "x" := &ˢ (pe_ptr (pay "v" "i")) in                       (* Some(ref x) *)
      Seq Skip Skip;;                                                (* an enum at any variant *)
      Seq Skip Skip;;                                                (* share-absorb *)
      skips 1 (Seq Skip Skip);;                                      (* focus on v[j] *)
      let: "t" := !ᶜ{MInt u64} (pe_addr (snd "v" "j")) in let: "one" := MLit (VInt 1) in
      let: "u" := BinOp (IntOp IAdd u64) "t" "one" in pe_addr (snd "v" "j") <-{MInt u64} "u";;
      Seq Skip Skip;;                                                (* unfocus *)
      let: "a" := !ᶜ{MInt u64} "x" in                                (* *x *)
      jump: "return" ["a"]])%E.

  Definition ret_w : predl_trans' [u64ₛ] u64ₛ := λ post '-[w], post w.

  (** RustHorn's specification: at [Some a], the result is [a] and the final value of [v] has
      [v[j].1] incremented; at [None], the result is [v[j].1] and [v] is unchanged. *)
  Definition read_some_spec : predl_trans' [uniq_borₛ (sliceₛ Pₛ); intₛ usize; intₛ usize] u64ₛ :=
    λ post '-[v; i; j], λ mask π, (Z.to_nat i < length (uniq_bor_current v))%nat ∧
      (Z.to_nat j < length (uniq_bor_current v))%nat ∧
      (∀ a: ~~ u64ₛ, phd (nth (Z.to_nat i) (uniq_bor_current v) w0) = pinj (Xl:=[unitₛ; u64ₛ]) 1%fin a →
        uniq_bor_future v π = incr_at (uniq_bor_current v) (Z.to_nat j) → post a mask π) ∧
      (phd (nth (Z.to_nat i) (uniq_bor_current v) w0) = pinj (Xl:=[unitₛ; u64ₛ]) 0%fin () →
        uniq_bor_future v π = uniq_bor_current v →
        post (phd (ptl (nth (Z.to_nat j) (uniq_bor_current v) w0))) mask π).

  Lemma read_some_type ϝ α (kr va vi vj: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [kr ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 1, +[vhd v ◁ᵥ u64t] } ret_w]
        +[va ◁ᵥ &uniq{α} (slice_ty Pt); vi ◁ᵥ int_ty usize; vj ◁ᵥ int_ty usize]
        (subst "return" kr (subst "v" va (subst "i" vi (subst "j" vj read_some)))) read_some_spec.
  Proof.
    rewrite /read_some. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_slice_to_vplace_instr _ _ _ va α Pt). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_vplace_slice_unfold_struct_instr _ _ _ va PL (PUniq α PHole)
          (+[Ot; u64t] : typel Pl)); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_ofty_sumany_at_instr _ _ _ va OL Kf0 (PUniq α PHole) otyl);
          [done|done|done|solve_typing]).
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
      - (* Some(ref x), at α *)
        tyapply type_let.
        { rewrite -(Kpay_uniq_vptr α). eapply (type_share_place_instr _ _ _ va (PUniq α (Kpay vi)) α
            (OfTy u64t) u64t); [done|apply lty_sleaf_ofty; solve_typing|simpl; solve_typing..]. }
        { solve_typing. } { simpl. reflexivity. }
        iIntros (vx); pe_simpl_subst. cbn [pctx_plug].
        tyapply type_seq.
        { apply (type_sum_sumany_vplace_instr _ _ _ va (PUniq α (Kel vi)) otyl 1%fin (lts2 α)).
          - solve_typing.
          - reflexivity.
          - apply wf_to_sum_sumany.
            + intros j. inv_fin j; [done|intros j; inv_fin j; [done|intros j; inv_fin j]].
            + intros j Hj. inv_fin j; [intros _; simpl; split_and!; done|intros j; inv_fin j; [done|intros j; inv_fin j]].
          - by fun_ext=> e; fun_ext=> mm; simpl; lia.
          - simpl. set_solver.
          - done. }
        { solve_typing. } { simpl. reflexivity. }
        tyseq (apply (type_vplace_slice_share_absorb_sumany_instr _ _ _ va (PUniq α PHole) OL Kf0 lts0 (lts2 α)
            1%fin PHole u64t α (VariableLength vi));
          [done|done|done|done|done|done|left; by eexists|solve_typing..]).
        (* v[j].1 = v[j].1.wrapping_add(1), in the slice place whose payloads of Some are shared *)
        tyseq (apply (type_vplace_slice_focus_blk_path_instr _ _ _ va (PUniq α PHole) PHole (P4 α) vj);
          [done|done|done|left; by eexists|done|solve_typing]).
        cbn [pctx_plug].
        tyapply type_let.
        { rewrite -(Kel4_uniq_vexpr α α). apply (type_read_place_instr _ _ _ va (PUniq α (Kel4 α vj)) (OfTy u64t) u64t static).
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
        { rewrite -(Kel4_uniq_vexpr α α). eapply (type_write_place_instr _ _ _ va vu (PUniq α (Kel4 α vj)) (OfTy u64t) u64t).
          - by apply pctx_wty_same.
          - apply resolve_just.
          - simpl. solve_typing. }
        { solve_typing. } { simpl. reflexivity. }
        cbn [pctx_plug].
        tyseq (apply (type_vplace_slice_unfocus_blk_instr _ _ _ va (PUniq α PHole) PHole (P4 α) (VariableLength vj));
          [done|done|done|left; by eexists|solve_typing]).
        (* *x *)
        tylet (apply (type_load_shr_ty_copy_instr α u64t); [apply _|solve_typing|solve_typing]).
        iIntros (vy); pe_simpl_subst.
        (* v and x given up *)
        tyapply typed_body_tctx_incl.
        { eapply (tctx_incl_frame_l _ _ +[_; _]).
          apply tctx_drop_vplace_uniq; [solve_typing|done|done]. }
        tyapply typed_body_tctx_incl.
        { apply tctx_incl_resolve_head. }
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
      split; [exact Hj|]. intros Hjj _ fb _. rewrite /trans_lower /=. intros Hfin.
      rewrite /psum_proj_or (nth_lookup_Some _ _ _ _ Hp) /=. apply HSome.
      rewrite uniq_bor_future_eq in Hfin. rewrite (uniq_prvar_app_irrel _ ys) in Hfin.
      rewrite uniq_bor_future_eq Hfin fmap_imap.
      etrans; [apply (imap_ext _ (λ _ x, x))|].
      { intros k [x0 [x1 []]] _. destruct x0 as [[]|[?|[]]]; done. }
      etrans; [apply (imap_const (λ x: ~~ Pₛ, x))|]. rewrite list_fmap_id.
      destruct (lookup_lt_is_Some_2 ys (Z.to_nat j) Hj) as [[p0 [p1 []]] Hq].
      rewrite Hjj (nth_lookup_Some _ _ _ _ Hq) /= nth_list_insert; [|lia].
      rewrite list_insert_insert /incr_at Hq. done.
  Qed.

  (** ** A shared payload at a local lifetime, unblocked at its end: [get_set_some] *)

  (** The list of pairs [xs] with the field [.1] of element [j] set to [a]. *)
  Local Definition set_snd_at (xs: list (~~ Pₛ)) (j: nat) (a: Z) : list (~~ Pₛ) :=
    match xs !! j with
    | Some p => <[j := -[phd p; a]]> xs
    | None => xs
    end.

  (*
  ```
  fn get_set_some(v: &mut [(Option<u64>, u64)], i: usize, j: usize) -> u64 {
      match v[i].0 {
          Some(ref x) => {
              let y = *x;   // the shared borrow of the payload, at a local lifetime 'β, ends here
              v[j].1 = y;   // after 'β: the payloads of Some are not shared any more
              y
          }
          None => 0,
      }
  }
  ```
  *)
  Definition get_set_some : expr := (
    Skip;;                                                           (* v as a place *)
    Seq Skip Skip;;                                                  (* the elements of *v unfolded *)
    Seq Skip Skip;;                                                  (* the column .0 lifted *)
    Seq Skip Skip;;                                                  (* focus on v[i] *)
    case: (GetDiscr (syn_mty Oₛ) (pe_addr (fst "v" "i"))) of
    [ Seq Skip Skip;;                                                (* None: an enum at any variant *)
      Seq Skip Skip;;                                                (* unfocus *)
      (Skip;; #☠);;                                                  (* give up v *)
      let: "z" := MLit (VInt 0) in
      jump: "return" ["z"];
      Newlft;;                                                       (* β *)
      let: "x" := &ˢ (pe_ptr (pay "v" "i")) in                       (* Some(ref x), at β *)
      Seq Skip Skip;;                                                (* an enum at any variant *)
      Seq Skip Skip;;                                                (* share-absorb *)
      let: "y" := !ᶜ{MInt u64} "x" in                                (* *x *)
      Endlft;;                                                       (* end β: unblock the payloads *)
      Seq Skip Skip;;                                                (* focus on v[j] *)
      pe_addr (snd "v" "j") <-{MInt u64} "y";;                       (* v[j].1 = y *)
      Seq Skip Skip;;                                                (* unfocus *)
      jump: "return" ["y"]])%E.

  (** RustHorn's specification: at [Some a], the result is [a] and the final value of [v] has
      [v[j].1] set to [a]; at [None], the result is [0] and [v] is unchanged. *)
  Definition get_set_some_spec : predl_trans' [uniq_borₛ (sliceₛ Pₛ); intₛ usize; intₛ usize] u64ₛ :=
    λ post '-[v; i; j], λ mask π, (Z.to_nat i < length (uniq_bor_current v))%nat ∧
      (∀ a: ~~ u64ₛ, phd (nth (Z.to_nat i) (uniq_bor_current v) w0) = pinj (Xl:=[unitₛ; u64ₛ]) 1%fin a →
        (Z.to_nat j < length (uniq_bor_current v))%nat ∧
        (uniq_bor_future v π = set_snd_at (uniq_bor_current v) (Z.to_nat j) a → post a mask π)) ∧
      (phd (nth (Z.to_nat i) (uniq_bor_current v) w0) = pinj (Xl:=[unitₛ; u64ₛ]) 0%fin () →
        uniq_bor_future v π = uniq_bor_current v → post 0%Z mask π).

  Lemma get_set_some_type ϝ α (kr va vi vj: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [kr ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 1, +[vhd v ◁ᵥ u64t] } ret_w]
        +[va ◁ᵥ &uniq{α} (slice_ty Pt); vi ◁ᵥ int_ty usize; vj ◁ᵥ int_ty usize]
        (subst "return" kr (subst "v" va (subst "i" vi (subst "j" vj get_set_some)))) get_set_some_spec.
  Proof.
    rewrite /get_set_some. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_slice_to_vplace_instr _ _ _ va α Pt). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_vplace_slice_unfold_struct_instr _ _ _ va PL (PUniq α PHole)
          (+[Ot; u64t] : typel Pl)); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_ofty_sumany_at_instr _ _ _ va OL Kf0 (PUniq α PHole) otyl);
          [done|done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ va (PUniq α PHole) PHole P1 vi);
          [done|done|by intros|done|done|done|solve_typing]).
      cbn [pctx_plug].
      rewrite -(Kel_uniq_vexpr α va vi).
      iApply (type_case_vplace_sumany_deep _ _ _ _ va (PUniq α (Kel vi)) lts0 +[vj ◁ᵥ int_ty usize] _ _ -[_; _]);
        [apply sumany_discr_tagged|solve_typing|].
      iSplitL; [|iSplitL; [|done]].
      - (* None: the element unfocused, v given up, 0 returned *)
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
        tyseq (apply (type_giveup_vplace_uniq_instr _ _ _ va α (SliceLty P1));
          [solve_typing|simpl; solve_typing|done]).
        tyapply typed_body_tctx_incl. { apply tctx_incl_resolve_head. }
        tylet (apply (type_val_int_instr u64); apply (bool_decide_unpack _); by vm_compute).
        iIntros (vz); pe_simpl_subst.
        ty_jump_ret.
      - (* Some(ref x), at a local lifetime β *)
        tyapply (type_newlft [α]). iIntros (β).
        tyapply type_let.
        { rewrite -(Kpay_uniq_vptr α). eapply (type_share_place_instr _ _ _ va (PUniq α (Kpay vi)) β
            (OfTy u64t) u64t); [done|apply lty_sleaf_ofty; solve_typing|simpl; solve_typing..]. }
        { solve_typing. } { simpl. reflexivity. }
        iIntros (vx); pe_simpl_subst. cbn [pctx_plug].
        tyapply type_seq.
        { apply (type_sum_sumany_vplace_instr _ _ _ va (PUniq α (Kel vi)) otyl 1%fin (lts2 β)).
          - solve_typing.
          - reflexivity.
          - apply wf_to_sum_sumany.
            + intros j. inv_fin j; [done|intros j; inv_fin j; [done|intros j; inv_fin j]].
            + intros j Hj. inv_fin j; [intros _; simpl; split_and!; done|intros j; inv_fin j; [done|intros j; inv_fin j]].
          - by fun_ext=> e; fun_ext=> mm; simpl; lia.
          - simpl. set_solver.
          - done. }
        { solve_typing. } { simpl. reflexivity. }
        tyseq (apply (type_vplace_slice_share_absorb_sumany_instr _ _ _ va (PUniq α PHole) OL Kf0 lts0 (lts2 β)
            1%fin PHole u64t β (VariableLength vi));
          [done|done|done|done|done|done|left; by eexists|solve_typing..]).
        (* *x *)
        tylet (apply (type_load_shr_ty_copy_instr β u64t); [apply _|solve_typing|solve_typing]).
        iIntros (vy); pe_simpl_subst.
        tyapply typed_body_tctx_incl. { apply tctx_incl_resolve_head. }
        (* end β: unblock the payloads of Some *)
        tyapply (type_endlft _ _ _ _ β).
        { solve_typing. }
        { simpl. eapply unblock_tctx_impl; last first.
          { apply unblock_tctx_cons_just.
            apply (unblock_tctx_vplace_slice_comp _ β (PUniq α PHole) (SliceLty (P4 β)) (SliceLty P1)).
            - apply scunblk_slice; [done|done|]. simpl. apply cunblk_struct.
              apply cunblks_cons; [|apply cunblks_cons; [by apply cunblk_leaf|apply cunblks_nil]].
              apply cunblk_sumany.
              + simpl. repeat constructor.
              + simpl. apply cunblks_cons; [by apply cunblk_leaf|].
                apply cunblks_cons; [by apply cunblk_shr|]. apply cunblks_nil.
            - done.
            - done.
            - cbn. lia.
            - solve_typing.
            - apply unblock_tctx_just. }
          intros π xl xl' H. exact H. }
        (* v[j].1 = y *)
        tyapply typed_body_tctx_incl. { apply (copy_val_tctx_incl u64t). }
        tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ va (PUniq α PHole) PHole P1 vj);
            [done|done|by intros|done|done|done|solve_typing]).
        cbn [pctx_plug].
        tyseq (rewrite -(Kel1_uniq_vexpr α); eapply (type_write_place_instr _ _ _ va vy (PUniq α (Kel1 vj))
            (OfTy u64t) u64t); [by apply pctx_wty_same|apply resolve_just|solve_typing]).
        cbn [pctx_plug].
        tyseq (apply (type_vplace_slice_unfocus_instr _ _ _ va (PUniq α PHole) PHole P1 (VariableLength vj));
            [done|done|done|done|solve_typing]).
        (* v given up, y returned *)
        tyapply typed_body_tctx_incl.
        { eapply (tctx_incl_frame_r +[_] +[]). apply tctx_drop_vplace_uniq; [solve_typing|done|done]. }
        ty_jump_ret.
    }
    intros post [a [i [j []]]] mask π. simpl.
    intros (Hi & HSome & HNone). rewrite /trans_upper /trans_tail /ret_w /=.
    set ii := match eval_path vi with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    set jj := match eval_path vj with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    split; [exact Hi|]. intros Hii.
    destruct a as [[[[[la ys] ξa] da] ga] ia]. cbn [uniq_bor_current uniq_bor_set_current] in *.
    destruct (lookup_lt_is_Some_2 ys (Z.to_nat i) Hi) as [[o [n []]] Hp].
    rewrite (nth_lookup_Some _ _ _ _ Hp) in HSome HNone.
    rewrite Hii (nth_lookup_Some _ _ _ _ Hp).
    destruct o as [[]|[a|[]]]; simpl.
    - (* None *)
      intros Hfin. apply HNone; [done|]. rewrite Hfin fmap_imap.
      etrans; [apply (imap_ext _ (λ _ x, x))|].
      { intros k [x0 [x1 []]] _. destruct x0 as [[]|[?|[]]]; done. }
      etrans; [apply (imap_const (λ x: ~~ Pₛ, x))|]. apply list_fmap_id.
    - (* Some *)
      destruct (HSome a eq_refl) as [Hj HS].
      intros [y [w [j' []]]]. simpl. intros (Hy & -> & [= ->]). simpl.
      split; [exact Hj|]. intros Hjj _ fb _. rewrite /trans_lower /=. intros Hfin.
      rewrite /psum_proj_or (nth_lookup_Some _ _ _ _ Hp) /= in Hy. subst y.
      apply HS.
      rewrite uniq_bor_future_eq in Hfin. rewrite (uniq_prvar_app_irrel _ ys) in Hfin.
      rewrite uniq_bor_future_eq Hfin fmap_imap.
      etrans; [apply (imap_ext _ (λ _ x, x))|].
      { intros k [x0 [x1 []]] _. destruct x0 as [[]|[?|[]]]; done. }
      etrans; [apply (imap_const (λ x: ~~ Pₛ, x))|]. rewrite list_fmap_id.
      destruct (lookup_lt_is_Some_2 ys (Z.to_nat j) Hj) as [[q0 [q1 []]] Hq].
      rewrite Hjj (nth_lookup_Some _ _ _ _ Hq) /= nth_list_insert; [|lia].
      rewrite list_insert_insert /set_snd_at Hq. done.
  Qed.
End slice_enum_share.
