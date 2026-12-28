From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int value_ctx own slice uniq_bor place_resolve
  place_read place_write.
From lrust.typing Require Import uniq_util tyapply place_fat place_proj_cases place_puniq
  slice_uniq_place slice_elem_place slice_focus_place slice_absorb_place slice_split_place
  minirust_ops.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * Splits of a uniform slice place with a blocked column ([design_docs/slice-unfold-design.md], §3.4)

[get_read] borrows [a[i].0] of a [&mut [(u64, u64)]] (the element [i] focused, its field [.0]
borrowed and absorbed: the slice place [SliceLty S1], [S1 := StructLty PL +[UniqBlocked u64t α;
OfTy u64t]]), and then reads [a[k].1] through the splits of the slice place: [a[..k]] and
[a[k..]] ([type_vplace_slice_split_blk_path_instr]), in [a[k..]] the parts [a[k..k+1]] and
[a[k+1..]] ([type_vplace_slice_split_blk_const_instr], at the hole of the concatenation step
[Ks1]), the part of one element as the array place of its element
([type_vplace_slice_subslice_to_array_blk_instr]); after the read, back to the sub-slice and the
joins. Each split and the array conversion mint the receipts of the blocked column with their
[Skip]s, and the splits and joins re-key the blocking map ([blk_split_rel]): the entry of the
borrow of [a[i].0] moves to the path of the element [i] in the parts and back. The place is then
given up: the final value of the slice is its current value with the field [.0] of the element
[i] at the final value of the result.

[copy_last] reads the field [.1] of the last element by a from-end pattern ([let [.., (_, y)] =
*a], MIR's [ConstantIndex] from the end) while [a[i].0] is borrowed, and writes it to [*r]: the
slice place is split at [EndLength 1] ([type_vplace_slice_split_blk_end_instr]), the last part
seen as an array of one element, read, and joined back ([type_vplace_slice_join_blk_end_instr]). *)

Section slice_split.
  Context `{!typeG Σ}.

  Notation u64t := (int_ty u64).
  Notation u64ₛ := (intₛ u64).
  Local Definition PL := c_layout [MInt u64; MInt u64].
  Local Definition Pl := [u64ₛ; u64ₛ].
  Local Definition Pt := struct_ty PL +[u64t; u64t].
  Local Definition Pₛ := structₛ PL Pl.
  Local Definition P0 : lty Pₛ := StructLty PL (hmap (λ _ ty, OfTy ty) (+[u64t; u64t] : typel Pl)).

  (** The field [.0] of a pair. *)
  Notation Kf0 := (PField PL +[] PHole +[OfTy u64t]).
  (** The field [.0] of the focused element [i]. *)
  Notation Kel vi := (PSliceAt P0 (VariableLength (of_val vi)) (-[0%Z; 0%Z]: ~~ Pₛ) Kf0).
  (** The place [a[i].0]. *)
  Notation fst a i := ((PEIndex (VariableLength i) (syn_bsize Pₛ) ((PEVal a) .*{sliceₛ Pₛ}))
    .[struct_offset PL Pl 0]).

  Lemma Kel_uniq_vptr α (va vi: val) : pctx_vptr (PUniq α (Kel vi)) va = pe_ptr (fst va vi).
  Proof. done. Qed.

  (** The element place type of the slice place whose column [.0] is blocked at [α]. *)
  Notation S1 α := (pctx_plug Kf0 (UniqBlocked u64t α)).
  (** The slice steps: [a[k..]]; in it, [a[k..k+1]]. *)
  Notation Ks1 α vk := (PConcatR (SliceLty (S1 α)) PHole (VariableLength (of_val vk))).
  Notation Ks2 α vk := (PConcatR (SliceLty (S1 α))
    (PConcatL PHole (SliceLty (S1 α)) (ConstLength 1)) (VariableLength (of_val vk))).
  (** The field [a[k].1]. *)
  Notation Kel1 α vk := (PConcatR (SliceLty (S1 α))
    (PConcatL (PElem (-[0%Z; 0%Z]: ~~ Pₛ) (PField PL +[UniqBlocked u64t α] PHole +[])) (SliceLty (S1 α))
      (ConstLength 1)) (VariableLength (of_val vk))).
  (** The place [a[k].1], through the sub-slices. *)
  Notation snd a k := ((PEElem (PESubL (ConstLength 1)
    (PESubR (VariableLength k) (syn_bsize Pₛ) ((PEVal a) .*{sliceₛ Pₛ})))) .[struct_offset PL Pl 1]).

  Lemma Kel1_uniq_vexpr α (va vk: val) : pctx_vexpr (PUniq α (Kel1 α vk)) va = pe_addr (snd va vk).
  Proof. done. Qed.

  (*
  ```
  fn get_read<'a>(a: &'a mut [(u64, u64)], i: usize, k: usize) -> &'a mut u64 {
      let r = &mut a[i].0;
      let _y = a[k].1;
      r
  }
  ```
  (Rust accepts the read while [a[i].0] is borrowed: the column [.1] is not borrowed. The read
  goes through the sub-slices [a[k..]] and [a[k..k+1]], a typing choice: the focus of the
  element [k] also types it.)
  *)
  Definition get_read : expr := (
    Skip;;                                                           (* a as a place *)
    Seq Skip Skip;;                                                  (* the elements of *a unfolded *)
    Seq Skip Skip;;                                                  (* focus on a[i] *)
    let: "r" := &ᵘ (pe_ptr (fst "a" "i")) in                         (* &mut a[i].0 *)
    Seq Skip Skip;;                                                  (* absorb *)
    skips 2 (Seq Skip Skip);;                                        (* a[..k], a[k..] *)
    skips 2 (Seq Skip Skip);;                                        (* a[k..k+1], a[k+1..] *)
    skips 2 (Seq Skip Skip);;                                        (* a[k..k+1] as an array *)
    let: "y" := !ᶜ{MInt u64} (pe_addr (snd "a" "k")) in              (* let _y = a[k].1 *)
    skips 2 (Seq Skip Skip);;                                        (* back to the sub-slice *)
    Seq Skip Skip;; Seq Skip Skip;;                                  (* the joins *)
    jump: "return" ["r"])%E.

  Definition ret_r : predl_trans' [uniq_borₛ u64ₛ] (uniq_borₛ u64ₛ) := λ post '-[r], post r.

  Definition get_read_spec : predl_trans' [uniq_borₛ (sliceₛ Pₛ); intₛ usize; intₛ usize] (uniq_borₛ u64ₛ) :=
    λ post '-[a; i; k], λ mask π, (Z.to_nat i < length (uniq_bor_current a))%nat ∧
      (Z.to_nat k < length (uniq_bor_current a))%nat ∧
      ∀ r: ~~ (uniq_borₛ u64ₛ),
        uniq_bor_current r = phd (nth (Z.to_nat i) (uniq_bor_current a) -[0%Z; 0%Z]) →
        uniq_bor_future a π = imap (λ j (x: ~~ Pₛ), if decide (j = Z.to_nat i)
          then -[uniq_bor_future r π; phd (ptl x)] else x) (uniq_bor_current a) →
        post r mask π.

  Lemma get_read_type ϝ α (kr va vi vk: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [kr ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} u64t] } ret_r]
        +[va ◁ᵥ &uniq{α} (slice_ty Pt); vi ◁ᵥ int_ty usize; vk ◁ᵥ int_ty usize]
        (subst "return" kr (subst "a" va (subst "i" vi (subst "k" vk get_read)))) get_read_spec.
  Proof.
    rewrite /get_read. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      (* a as a place; the elements of its referent unfolded; its element i focused *)
      tyapply type_seq. { apply (type_uniq_slice_to_vplace_instr _ _ _ va α Pt). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_vplace_slice_unfold_struct_instr _ _ _ va PL (PUniq α PHole)
          (+[u64t; u64t] : typel Pl)); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ va (PUniq α PHole) PHole P0 vi);
          [done|done|by intros|done|done|done|solve_typing]).
      cbn [pctx_plug].
      (* &mut a[i].0, at α *)
      tylet (rewrite -(Kel_uniq_vptr α); apply (type_borrow_place_instr _ _ _ va (PUniq α (Kel vi)) α u64t);
          [done|solve_typing|simpl; solve_typing..]).
      iIntros (vr); pe_simpl_subst.
      cbn [pctx_plug].
      (* the element i absorbed *)
      tyseq (apply (type_vplace_slice_absorb_instr _ _ _ va (PUniq α PHole) Kf0 u64t α (VariableLength vi));
          [done|done|done|done|left; by eexists|solve_typing]).
      (* a[..k], a[k..]; in a[k..], a[k..k+1], a[k+1..]; a[k..k+1] as an array *)
      tyseq (apply (type_vplace_slice_split_blk_path_instr _ _ _ va (PUniq α PHole) PHole (S1 α) vk);
          [done|done|done|left; by eexists|solve_typing]).
      tyseq (apply (type_vplace_slice_split_blk_const_instr _ _ _ va (PUniq α PHole) (Ks1 α vk) (S1 α) 1);
          [done|done|done|left; by eexists|solve_typing]).
      tyseq (apply (type_vplace_slice_subslice_to_array_blk_instr _ _ _ va (PUniq α PHole) (Ks2 α vk) (S1 α) 1);
          [done|done|done|left; by eexists|solve_typing]).
      cbn [pctx_plug].
      (* let _y = a[k].1 *)
      tylet (rewrite -(Kel1_uniq_vexpr α); apply (type_read_place_instr _ _ _ va (PUniq α (Kel1 α vk)) (OfTy u64t) u64t static);
        [by constructor|apply _|solve_typing|solve_typing]).
      iIntros (vy); pe_simpl_subst.
      cbn [pctx_plug].
      (* back to the sub-slice; the joins *)
      tyseq (apply (type_vplace_slice_array_to_subslice_blk_instr _ _ _ va (PUniq α PHole) (Ks2 α vk) (S1 α) 1);
          [done|lia|done|done|left; by eexists|solve_typing]).
      tyseq (apply (type_vplace_slice_join_blk_const_instr _ _ _ va (PUniq α PHole) (Ks1 α vk) (S1 α) 1);
          [done|done|left; by eexists|solve_typing]).
      tyseq (apply (type_vplace_slice_join_blk_path_instr _ _ _ va (PUniq α PHole) PHole (S1 α) vk);
          [done|done|left; by eexists|solve_typing]).
      (* a given up, r returned *)
      cbn [happ].
      tyapply typed_body_tctx_incl.
      { apply (tctx_incl_frame_r +[_] +[] +[_; _; _]). apply tctx_drop_vplace_uniq; [solve_typing|done|done]. }
      ty_jump_ret with (do 2 apply resolve_tctx_cons_just; apply resolve_tctx_nil).
    }
    intros post [a [i [k []]]] mask π. simpl.
    intros (Hi & Hk & Hspec). rewrite /trans_upper /trans_tail /ret_r /=.
    set ii := match eval_path vi with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    set kk := match eval_path vk with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    (* the lengths at two convertible element types: [exact], not [lia] *)
    split; [exact Hi|]. intros Hii m1 Hm1. split; [apply Nat.lt_le_incl; exact Hk|]. intros Hkk ζm1 H1.
    split; [rewrite length_drop Hkk; apply Nat.le_add_le_sub_r; exact Hk|]. intros ζm2 H2.
    have Hl1 : length (take 1 (drop kk (uniq_bor_current a))) = 1%nat.
    { rewrite length_take length_drop Hkk. apply Nat.min_l, Nat.le_add_le_sub_r. exact Hk. }
    split; [exact Hl1|]. split; [exact Hl1|]. intros ζm3 H3 ζm4 H4 Hfin.
    rewrite Hkk in H4.
    apply Hspec; [by rewrite Hm1 Hii|]. rewrite Hfin.
    rewrite fmap_imap. apply imap_ext=> j x Hx.
    have Hp : ∀ n, false :: false :: replicate n true ++ [] = [false] ++ fcode n ++ [] by done.
    rewrite !Hp /blk_rfn.
    (* the entries below the elements after the splits and the joins are those after the absorb *)
    rewrite (blk_split_rel_roundtrip [] _ _ ζm1 ζm3 ζm4 [false] j H1 H4); last first.
    { intros r' j' b. destruct (decide (b = 1%nat)) as [->|Hb].
      - apply (blk_split_rel_roundtrip (fcode 1 ++ []) 1%nat ζm1 ζm2 ζm2 ζm3); [exact H2|exact H3|done].
      - by rewrite -(blk_split_rel_part0 [] 1%nat ζm3 ζm2 r' j' b Hb H3) (blk_split_rel_part0 [] 1%nat ζm1 ζm2 r' j' b Hb H2). }
    rewrite blk_lookup_opt_col_filter.
    case_decide as Hc; rewrite col_path_elem in Hc.
    - rewrite decide_False; [|intros ->; apply Hc; by rewrite Hii]. simpl.
      destruct x as [x0 [x1 []]]. done.
    - have -> : j = ii by destruct (decide (j = ii)); [|exfalso; apply Hc; congruence].
      rewrite /= decide_True // decide_True //.
      destruct m1 as [[[[[l1 y1] ζi] d1] g1] idx1]. rewrite uniq_bor_future_eq.
      destruct x as [x0 [x1 []]]. simpl. by rewrite (uniq_prvar_app_irrel (𝔄:=u64ₛ) x0 y1).
  Qed.
  (** ** A from-end pattern while a column is blocked: [copy_last] *)

  (** The last element as the second part of the split at [EndLength 1]. *)
  Notation Kend α := (PConcatR (SliceLty (S1 α)) PHole (EndLength 1)).
  (** The field [.1] of the last element, in that part as an array of one element. *)
  Notation Klast1 α := (PConcatR (SliceLty (S1 α))
    (PElem (-[0%Z; 0%Z]: ~~ Pₛ) (PField PL +[UniqBlocked u64t α] PHole +[])) (EndLength 1)).
  (** The place [( *a)[-1 of 1].1]. *)
  Notation last1 a := ((PEElem (PESubR (EndLength 1) (syn_bsize Pₛ) ((PEVal a) .*{sliceₛ Pₛ})))
    .[struct_offset PL Pl 1]).

  Lemma Klast1_uniq_vexpr α (va: val) : pctx_vexpr (PUniq α (Klast1 α)) va = pe_addr (last1 va).
  Proof. done. Qed.

  (*
  ```
  fn copy_last<'a>(a: &'a mut [(u64, u64)], i: usize) -> &'a mut u64 {
      let r = &mut a[i].0;
      let [.., (_, y)] = *a else { unreachable!() };   // MIR: y = copy (( *a)[-1 of 1]).1
      *r = y;
      r
  }
  ```
  (Rust accepts the pattern while [a[i].0] is borrowed: the column [.1] is not borrowed. The
  length test of the pattern is not modelled: [a] is not empty, as [i < len].)
  *)
  Definition copy_last : expr := (
    Skip;;                                                           (* a as a place *)
    Seq Skip Skip;;                                                  (* the elements of *a unfolded *)
    Seq Skip Skip;;                                                  (* focus on a[i] *)
    let: "r" := &ᵘ (pe_ptr (fst "a" "i")) in                         (* &mut a[i].0 *)
    Seq Skip Skip;;                                                  (* absorb *)
    skips 2 (Seq Skip Skip);;                                        (* a[..len-1], a[len-1..] *)
    skips 2 (Seq Skip Skip);;                                        (* a[len-1..] as an array *)
    let: "y" := !ᶜ{MInt u64} (pe_addr (last1 "a")) in                (* y = a[len-1].1 *)
    skips 2 (Seq Skip Skip);;                                        (* back to the sub-slice *)
    Seq Skip Skip;;                                                  (* the join *)
    Skip;;                                                           (* r as a place *)
    pe_addr ((PEVal "r") .*{u64ₛ}) <-{MInt u64} "y";;                (* *r = y *)
    jump: "return" ["r"])%E.

  Definition copy_last_spec : predl_trans' [uniq_borₛ (sliceₛ Pₛ); intₛ usize] (uniq_borₛ u64ₛ) :=
    λ post '-[a; i], λ mask π, (Z.to_nat i < length (uniq_bor_current a))%nat ∧
      ∀ r: ~~ (uniq_borₛ u64ₛ),
        uniq_bor_current r =
          phd (ptl (nth (length (uniq_bor_current a) - 1) (uniq_bor_current a) -[0%Z; 0%Z])) →
        uniq_bor_future a π = imap (λ j (x: ~~ Pₛ), if decide (j = Z.to_nat i)
          then -[uniq_bor_future r π; phd (ptl x)] else x) (uniq_bor_current a) →
        post r mask π.

  Lemma copy_last_type ϝ α (kr va vi: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [kr ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} u64t] } ret_r]
        +[va ◁ᵥ &uniq{α} (slice_ty Pt); vi ◁ᵥ int_ty usize]
        (subst "return" kr (subst "a" va (subst "i" vi copy_last))) copy_last_spec.
  Proof.
    rewrite /copy_last. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      (* a as a place; the elements of its referent unfolded; its element i focused *)
      tyapply type_seq. { apply (type_uniq_slice_to_vplace_instr _ _ _ va α Pt). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_vplace_slice_unfold_struct_instr _ _ _ va PL (PUniq α PHole)
          (+[u64t; u64t] : typel Pl)); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ va (PUniq α PHole) PHole P0 vi);
          [done|done|by intros|done|done|done|solve_typing]).
      cbn [pctx_plug].
      (* &mut a[i].0, at α; the element i absorbed *)
      tylet (rewrite -(Kel_uniq_vptr α); apply (type_borrow_place_instr _ _ _ va (PUniq α (Kel vi)) α u64t);
          [done|solve_typing|simpl; solve_typing..]).
      iIntros (vr); pe_simpl_subst.
      cbn [pctx_plug].
      tyseq (apply (type_vplace_slice_absorb_instr _ _ _ va (PUniq α PHole) Kf0 u64t α (VariableLength vi));
          [done|done|done|done|left; by eexists|solve_typing]).
      (* a[..len-1], a[len-1..]; a[len-1..] as an array *)
      tyseq (apply (type_vplace_slice_split_blk_end_instr _ _ _ va (PUniq α PHole) PHole (S1 α) 1);
          [done|done|done|done|left; by eexists|solve_typing]).
      tyseq (apply (type_vplace_slice_subslice_to_array_blk_instr _ _ _ va (PUniq α PHole) (Kend α) (S1 α) 1);
          [done|done|done|left; by eexists|solve_typing]).
      cbn [pctx_plug].
      (* y = a[len-1].1 *)
      tylet (rewrite -(Klast1_uniq_vexpr α); apply (type_read_place_instr _ _ _ va (PUniq α (Klast1 α)) (OfTy u64t) u64t static);
        [by constructor|apply _|solve_typing|solve_typing]).
      iIntros (vy); pe_simpl_subst.
      cbn [pctx_plug].
      (* back to the sub-slice; the join *)
      tyseq (apply (type_vplace_slice_array_to_subslice_blk_instr _ _ _ va (PUniq α PHole) (Kend α) (S1 α) 1);
          [done|lia|done|done|left; by eexists|solve_typing]).
      tyseq (apply (type_vplace_slice_join_blk_end_instr _ _ _ va (PUniq α PHole) PHole (S1 α) 1);
          [done|done|left; by eexists|solve_typing]).
      (* a given up; *r = y; r returned *)
      cbn [happ].
      tyapply typed_body_tctx_incl.
      { apply (tctx_incl_frame_r +[_] +[] +[_; _]). apply tctx_drop_vplace_uniq; [solve_typing|done|done]. }
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vr α u64t). }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vr vy (PUniq α PHole) (OfTy u64t) u64t);
          [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      tyapply typed_body_tctx_incl. { apply tctx_vplace_to_uniq. }
      ty_jump_ret.
    }
    intros post [a [i []]] mask π. simpl.
    intros (Hi & Hspec). rewrite /trans_upper /trans_tail /ret_r /=.
    set ii := match eval_path vi with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    set xs := uniq_bor_current a.
    have Hn : (1 ≤ length xs)%nat := Nat.le_lt_trans _ _ _ (Nat.le_0_l _) Hi.
    split; [exact Hi|]. intros Hii m1 Hm1. split; [exact Hn|]. intros ζm1 H1.
    rewrite bool_decide_true; [|exact Hn].
    have Hl1 : length (drop (length xs - 1) xs) = 1%nat by rewrite length_drop; lia.
    split; [exact Hl1|]. split; [exact Hl1|]. intros ζm2 H2 Hfin _ fb _ d g idx.
    destruct (lookup_lt_is_Some_2 xs (length xs - 1)) as [xl Hxl]; [lia|].
    rewrite (drop_S _ _ _ Hxl) /=.
    destruct m1 as [[[[[l1 y1] ζi] d1] g1] idx1].
    apply Hspec; [by rewrite /= (nth_lookup_Some _ _ _ _ Hxl)|]. rewrite uniq_bor_future_eq /=. rewrite Hfin.
    rewrite fmap_imap. apply imap_ext=> j x Hx.
    have Hp : ∀ n, false :: false :: replicate n true ++ [] = [false] ++ fcode n ++ [] by done.
    rewrite !Hp /blk_rfn.
    (* the entries below the elements after the split and the join are those after the absorb *)
    rewrite (blk_split_rel_roundtrip [] _ _ ζm1 ζm1 ζm2 [false] j H1 H2); [|done].
    rewrite blk_lookup_opt_col_filter.
    case_decide as Hc; rewrite col_path_elem in Hc.
    - rewrite decide_False; [|intros ->; apply Hc; by rewrite Hii]. simpl.
      destruct x as [x0 [x1 []]]. done.
    - have -> : j = ii by destruct (decide (j = ii)); [|exfalso; apply Hc; congruence].
      rewrite /= decide_True // decide_True //.
      destruct x as [x0 [x1 []]]. simpl. by rewrite (uniq_prvar_app_irrel (𝔄:=u64ₛ) x0 (phd (ptl xl))).
  Qed.
End slice_split.
