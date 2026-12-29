From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int bool value_ctx own slice uniq_bor place_resolve
  place_read place_write.
From lrust.typing Require Import uniq_util tyapply place_fat place_proj_cases place_puniq
  slice_uniq_place slice_elem_place slice_focus_place slice_absorb_place minirust_ops.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * The column freeze: one place type after paths that blocked different columns
([design_docs/slice-unfold-d8-design.md], §2.2 and §7.5)

[pick] borrows [v[i].0] on one path and [v[j].1] on the other, and joins the two paths at one
continuation [k] typed at one signature: on each path, after the absorb, the other column is
frozen ([type_vplace_slice_freeze_instr]: every element gets a blocked leaf at [α] from which
nothing was lent), so that both paths reach [SliceLty S2], [S2 := StructLty PL +[UniqBlocked u64t
α; UniqBlocked u64t α]]. After the join both columns count as borrowed, as in Rust. The
continuation gives up [v] at the refinement of [SliceLty S2] with the blocking map of the path that
ran, so the specification is RustHorn's: on each path, the final slice is the current one with the
borrowed field of the chosen element at the final value of the result. *)

Section slice_freeze.
  Context `{!typeG Σ}.

  Notation u64t := (int_ty u64).
  Notation u64ₛ := (intₛ u64).
  Local Definition PL := c_layout [MInt u64; MInt u64].
  Local Definition Pl := [u64ₛ; u64ₛ].
  Local Definition Pt := struct_ty PL +[u64t; u64t].
  Local Definition Pₛ := structₛ PL Pl.
  Local Definition P0 : lty Pₛ := StructLty PL (hmap (λ _ ty, OfTy ty) (+[u64t; u64t] : typel Pl)).

  (** The fields [.0] and [.1] of a pair whose other field is [lt]. *)
  Notation Kf0 lt := (PField PL +[] PHole +[lt]).
  Notation Kf1 lt := (PField PL +[lt] PHole +[]).
  (** The field [.0] (resp. [.1]) of the focused element [i] of the slice place of [P0]. *)
  Notation Kel0 vi := (PSliceAt P0 (VariableLength (of_val vi)) (-[0%Z; 0%Z]: ~~ Pₛ) (Kf0 (OfTy u64t))).
  Notation Kel1 vj := (PSliceAt P0 (VariableLength (of_val vj)) (-[0%Z; 0%Z]: ~~ Pₛ) (Kf1 (OfTy u64t))).
  (** The places [v[i].0] and [v[j].1] of the referent of the pointer [v]. *)
  Notation fst v i := ((PEIndex (VariableLength i) (syn_bsize Pₛ) ((PEVal v) .*{sliceₛ Pₛ}))
    .[struct_offset PL Pl 0]).
  Notation snd v j := ((PEIndex (VariableLength j) (syn_bsize Pₛ) ((PEVal v) .*{sliceₛ Pₛ}))
    .[struct_offset PL Pl 1]).
  (** The element place type after the join: both columns blocked. *)
  Notation S2 α := (StructLty PL +[UniqBlocked u64t α; UniqBlocked u64t α]).

  Lemma Kel0_uniq_vptr α (va vi: val) : pctx_vptr (PUniq α (Kel0 vi)) va = pe_ptr (fst va vi).
  Proof. done. Qed.
  Lemma Kel1_uniq_vptr α (va vj: val) : pctx_vptr (PUniq α (Kel1 vj)) va = pe_ptr (snd va vj).
  Proof. done. Qed.

  (*
  ```
  fn pick<'a>(v: &'a mut [(u64, u64)], c: bool, i: usize, j: usize) -> &'a mut u64 {
      let r = if c { &mut v[i].0 } else { &mut v[j].1 };   // join at k
      r
  }
  ```
  *)
  Definition pick : expr := (
    Skip;;                                                           (* v as a place *)
    Seq Skip Skip;;                                                  (* the elements of *v unfolded *)
    letcont: "k" ["r"] :=
      jump: "return" ["r"] in                                        (* v given up *)
    if: "c" then
      Seq Skip Skip;;                                                (* focus on v[i] *)
      let: "r" := &ᵘ (pe_ptr (fst "v" "i")) in                       (* &mut v[i].0 *)
      Seq Skip Skip;;                                                (* absorb *)
      skips 2 (Seq Skip Skip);;                                      (* column .1 frozen *)
      jump: "k" ["r"]
    else
      Seq Skip Skip;;                                                (* focus on v[j] *)
      let: "r" := &ᵘ (pe_ptr (snd "v" "j")) in                       (* &mut v[j].1 *)
      Seq Skip Skip;;                                                (* absorb *)
      skips 2 (Seq Skip Skip);;                                      (* column .0 frozen *)
      jump: "k" ["r"])%E.

  Definition ret_r : predl_trans' [uniq_borₛ u64ₛ] (uniq_borₛ u64ₛ) := λ post '-[r], post r.

  (** RustHorn's specification: the index of the path is in bounds; the result starts at the
      chosen field, and the final slice is the current one with that field at its final value. *)
  Definition pick_spec : predl_trans' [uniq_borₛ (sliceₛ Pₛ); boolₛ; intₛ usize; intₛ usize]
      (uniq_borₛ u64ₛ) :=
    λ post '-[v; c; i; j], λ mask π,
      (if c then (Z.to_nat i < length (uniq_bor_current v))%nat
       else (Z.to_nat j < length (uniq_bor_current v))%nat) ∧
      ∀ r: ~~ (uniq_borₛ u64ₛ),
        (if c then uniq_bor_current r = phd (nth (Z.to_nat i) (uniq_bor_current v) -[0%Z; 0%Z]) ∧
           uniq_bor_future v π = imap (λ k (x: ~~ Pₛ), if decide (k = Z.to_nat i)
             then -[uniq_bor_future r π; phd (ptl x)] else x) (uniq_bor_current v)
         else uniq_bor_current r = phd (ptl (nth (Z.to_nat j) (uniq_bor_current v) -[0%Z; 0%Z])) ∧
           uniq_bor_future v π = imap (λ k (x: ~~ Pₛ), if decide (k = Z.to_nat j)
             then -[phd x; uniq_bor_future r π] else x) (uniq_bor_current v)) →
        post r mask π.

  Lemma pick_type ϝ α (kr va vc vi vj: val) :
    let I := InvCtx [] ϝ AtomicClosed in
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] I
        [kr ◁cont{[ϝ ⊑ₗ []], I, λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} u64t] } ret_r]
        +[va ◁ᵥ &uniq{α} (slice_ty Pt); vc ◁ᵥ bool_ty; vi ◁ᵥ int_ty usize; vj ◁ᵥ int_ty usize]
        (subst "return" kr (subst "v" va (subst "c" vc (subst "i" vi (subst "j" vj pick)))))
        pick_spec.
  Proof.
    intros I. rewrite /pick. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      (* v as a place; the elements of its referent unfolded *)
      tyapply type_seq. { apply (type_uniq_slice_to_vplace_instr _ _ _ va α Pt). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_vplace_slice_unfold_struct_instr _ _ _ va PL (PUniq α PHole)
          (+[u64t; u64t] : typel Pl)); [done|solve_typing]).
      iApply (type_cont_norec [BNamed "r"]
        (λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} u64t; va ◁ₗ pctx_plug (PUniq α PHole) (SliceLty (S2 α))])
        (λ (post: pred' (~~ (uniq_borₛ u64ₛ))) '-[r; x], λ mask π,
          uniq_bor_future (x.1: ~~ (uniq_borₛ (sliceₛ Pₛ))) π =
            prfn_den (lty_rfn (SliceLty (S2 α)) (uniq_bor_current (x.1: ~~ (uniq_borₛ (sliceₛ Pₛ)))) x.2 []) π →
          post r mask π) [ϝ ⊑ₗ []] I).
      2: { (* k: v given up, r returned *)
        iIntros (k v). inv_vec v=> vr. pe_simpl_subst.
        tyapply typed_body_impl; last first.
        { tyapply typed_body_tctx_incl.
          { apply (tctx_incl_tail (𝔅l:=[])). apply tctx_drop_vplace_uniq; [solve_typing|done|done]. }
          ty_jump_ret. }
        intros post [r [v []]] mask π Hπ. rewrite /trans_upper /trans_tail /ret_r /=. first [exact Hπ|by intros; apply Hπ]. }
      iIntros (k). pe_simpl_subst.
      iApply (type_if_val vc). { solve_typing. }
      - (* v[i] focused; &mut v[i].0 at α; absorbed; the column .1 frozen *)
        tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ va (PUniq α PHole) PHole P0 vi);
            [done|done|by intros|done|done|done|solve_typing]).
        cbn [pctx_plug].
        tylet (rewrite -(Kel0_uniq_vptr α); apply (type_borrow_place_instr _ _ _ va (PUniq α (Kel0 vi)) α u64t);
            [done|solve_typing|simpl; solve_typing..]).
        iIntros (vr); pe_simpl_subst.
        cbn [pctx_plug].
        tyseq (apply (type_vplace_slice_absorb_instr _ _ _ va (PUniq α PHole) (Kf0 (OfTy u64t)) u64t α
            (VariableLength vi)); [done|done|done|done|left; by eexists|solve_typing]).
        tyseq (apply (type_vplace_slice_freeze_instr _ _ _ va (PUniq α PHole) (Kf1 (UniqBlocked u64t α))
            u64t α); [done|done|done|done|left; by eexists|solve_typing|solve_typing]).
        tyexact (type_jump (𝔅l:=[uniq_borₛ u64ₛ; vplaceₛ (uniq_borₛ (sliceₛ Pₛ))]) _ _ _ [# vr]).
        { by apply elem_of_list_here. }
        { solve_typing. }
        { apply resolve_tctx_just. }
        { reflexivity. }
      - (* v[j] focused; &mut v[j].1 at α; absorbed; the column .0 frozen *)
        tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ va (PUniq α PHole) PHole P0 vj);
            [done|done|by intros|done|done|done|solve_typing]).
        cbn [pctx_plug].
        tylet (rewrite -(Kel1_uniq_vptr α); apply (type_borrow_place_instr _ _ _ va (PUniq α (Kel1 vj)) α u64t);
            [done|solve_typing|simpl; solve_typing..]).
        iIntros (vr); pe_simpl_subst.
        cbn [pctx_plug].
        tyseq (apply (type_vplace_slice_absorb_instr _ _ _ va (PUniq α PHole) (Kf1 (OfTy u64t)) u64t α
            (VariableLength vj)); [done|done|done|done|left; by eexists|solve_typing]).
        tyseq (apply (type_vplace_slice_freeze_instr _ _ _ va (PUniq α PHole) (Kf0 (UniqBlocked u64t α))
            u64t α); [done|done|done|done|left; by eexists|solve_typing|solve_typing]).
        tyexact (type_jump (𝔅l:=[uniq_borₛ u64ₛ; vplaceₛ (uniq_borₛ (sliceₛ Pₛ))]) _ _ _ [# vr]).
        { by apply elem_of_list_here. }
        { solve_typing. }
        { apply resolve_tctx_just. }
        { reflexivity. }
    }
    intros post [v [c [i [j []]]]] mask π. simpl.
    intros [Hij Hspec]. rewrite /trans_upper /trans_tail /=.
    have Hp0 : ∀ n, false :: false :: replicate n true ++ [] = [false] ++ fcode n ++ [] by done.
    have Hp1 : ∀ n, false :: true :: false :: replicate n true ++ [] = [false; true] ++ fcode n ++ [] by done.
    destruct c; simpl.
    - (* the column .0 borrowed at the element i, the column .1 frozen *)
      set kk := match eval_path vi with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
      split; [exact Hij|]. intros Hk m1 Hm1 Hfin.
      apply Hspec. split; [by rewrite Hm1 Hk|]. rewrite Hfin.
      rewrite fmap_imap. apply imap_ext=> j0 x Hx.
      rewrite !Hp0 !Hp1 /blk_rfn.
      rewrite (blk_lookup_opt_col_filter_out [false; true] [] None _ ([false; true] ++ fcode j0 ++ []));
        [|by apply col_path_elem].
      rewrite (blk_lookup_opt_col_filter_in [false; true] [] None _ ([false] ++ fcode j0 ++ []));
        [|intros (j' & _ & Heq); simpl in Heq; congruence].
      rewrite blk_lookup_opt_col_filter.
      case_decide as Hc; rewrite col_path_elem in Hc.
      + rewrite decide_False; [|intros ->; apply Hc; by rewrite Hk]. simpl.
        destruct x as [x0 [x1 []]]. done.
      + have -> : j0 = kk by destruct (decide (j0 = kk)); [|exfalso; apply Hc; congruence].
        rewrite /= decide_True // decide_True //.
        destruct m1 as [[[[[l1 y1] ζi] d1] g1] idx1]. rewrite uniq_bor_future_eq.
        destruct x as [x0 [x1 []]]. simpl. by rewrite (uniq_prvar_app_irrel (𝔄:=u64ₛ) x0 y1).
    - (* the column .1 borrowed at the element j, the column .0 frozen *)
      set kk := match eval_path vj with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
      split; [exact Hij|]. intros Hk m1 Hm1 Hfin.
      apply Hspec. split; [by rewrite Hm1 Hk|]. rewrite Hfin.
      rewrite fmap_imap. apply imap_ext=> j0 x Hx.
      rewrite !Hp0 !Hp1 /blk_rfn.
      rewrite (blk_lookup_opt_col_filter_out [false] [] None _ ([false] ++ fcode j0 ++ []));
        [|by apply col_path_elem].
      rewrite (blk_lookup_opt_col_filter_in [false] [] None _ ([false; true] ++ fcode j0 ++ []));
        [|intros (j' & _ & Heq); simpl in Heq; congruence].
      rewrite blk_lookup_opt_col_filter.
      case_decide as Hc; rewrite col_path_elem in Hc.
      + rewrite decide_False; [|intros ->; apply Hc; by rewrite Hk]. simpl.
        destruct x as [x0 [x1 []]]. done.
      + have -> : j0 = kk by destruct (decide (j0 = kk)); [|exfalso; apply Hc; congruence].
        rewrite /= decide_True // decide_True //.
        destruct m1 as [[[[[l1 y1] ζi] d1] g1] idx1]. rewrite uniq_bor_future_eq.
        destruct x as [x0 [x1 []]]. simpl. by rewrite (uniq_prvar_app_irrel (𝔄:=u64ₛ) x1 y1).
  Qed.
End slice_freeze.
