From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int value_ctx own slice uniq_bor place_resolve
  place_read place_write.
From lrust.typing Require Import uniq_util tyapply place_fat place_proj_cases place_puniq
  slice_uniq_place slice_elem_place slice_focus_place slice_absorb_place minirust_ops place_view.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * A column of a uniform slice place blocked ([design_docs/slice-unfold-design.md], §3.4)

[get] returns a unique borrow of the field [.0] of the element [i] of a [&mut [(u64, u64)]]:
the elements of the referent are unfolded ([P0 := StructLty PL (hmap OfTy +[u64t; u64t])]), the
element [i] is focused, its field [.0] is borrowed by the generic rule
([type_borrow_place_instr], at the hole [PSliceAt]), and the focused element is absorbed
([type_vplace_slice_absorb_instr]): the slice place is [SliceLty S1], [S1 := StructLty PL
+[UniqBlocked u64t α; OfTy u64t]], the field [.0] of every other element is a blocked leaf from
which nothing was lent. The place is then given up ([tctx_drop_vplace_uniq]): the final value of
the slice is its current value with the field [.0] of the element [i] at the final value of the
result.

[get_incr] also writes [a[k].1] while [a[i].0] is borrowed: the element [k] of the slice place
[SliceLty S1] is focused and unfocused by [type_vplace_slice_focus_blk_path_instr] and
[type_vplace_slice_unfocus_blk_instr] (the focused copy holds the receipts of an element, minted
by the [Skip]s of the focus).

[two_cols] borrows [a[i].0] and [a[j].1] at once (Rust accepts it: the fields are disjoint): after
the first absorb, the element [j] of [SliceLty S1] is focused, its field [.1] borrowed and absorbed
([SliceLty S2], [S2 := StructLty PL +[UniqBlocked u64t α; UniqBlocked u64t α]]); [y] is dropped
(resolved), so the final value of [a[j].1] is its current value. *)

Section slice_absorb.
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
  (** The field [.0] of the focused element [i] (a default value of the element). *)
  Notation Kel vi := (PSliceAt P0 (VariableLength (of_val vi)) (-[0%Z; 0%Z]: ~~ Pₛ) Kf0).
  (** The place [a[i].0] of the referent of the pointer [a]. *)
  Notation fst a i := ((PEIndex (VariableLength i) (syn_bsize Pₛ) ((PEVal a) .*{sliceₛ Pₛ}))
    .[struct_offset PL Pl 0]).

  Lemma Kel_uniq_vptr α (va vi: val) : pctx_vptr (PUniq α (Kel vi)) va = pe_ptr (fst va vi).
  Proof. done. Qed.

  (*
  ```
  fn get<'a>(a: &'a mut [(u64, u64)], i: usize) -> &'a mut u64 {
      &mut a[i].0
  }
  ```
  *)
  Definition get : expr := (
    Skip;;                                                           (* a as a place *)
    Seq Skip Skip;;                                                  (* the elements of *a unfolded *)
    Seq Skip Skip;;                                                  (* focus on a[i] *)
    let: "r" := &ᵘ (pe_ptr (fst "a" "i")) in                         (* &mut a[i].0 *)
    Seq Skip Skip;;                                                  (* absorb *)
    jump: "return" ["r"])%E.

  Definition ret_r : predl_trans' [uniq_borₛ u64ₛ] (uniq_borₛ u64ₛ) := λ post '-[r], post r.

  Definition get_spec : predl_trans' [uniq_borₛ (sliceₛ Pₛ); intₛ usize] (uniq_borₛ u64ₛ) :=
    λ post '-[a; i], λ mask π, (Z.to_nat i < length (uniq_bor_current a))%nat ∧
      ∀ r: ~~ (uniq_borₛ u64ₛ),
        uniq_bor_current r = phd (nth (Z.to_nat i) (uniq_bor_current a) -[0%Z; 0%Z]) →
        uniq_bor_future a π = imap (λ j (x: ~~ Pₛ), if decide (j = Z.to_nat i)
          then -[uniq_bor_future r π; phd (ptl x)] else x) (uniq_bor_current a) →
        post r mask π.

  Lemma get_type ϝ α (k va vi: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} u64t] } ret_r]
        +[va ◁ᵥ &uniq{α} (slice_ty Pt); vi ◁ᵥ int_ty usize]
        (subst "return" k (subst "a" va (subst "i" vi get))) get_spec.
  Proof.
    rewrite /get. pe_simpl_subst.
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
      (* a given up, r returned *)
      tyapply typed_body_tctx_incl.
      { apply (tctx_incl_frame_r +[_] +[]). apply tctx_drop_vplace_uniq; [solve_typing|done|done]. }
      ty_jump_ret.
    }
    intros post [a [i []]] mask π. simpl.
    intros [Hi Hspec]. rewrite /trans_upper /trans_tail /ret_r /=.
    set kk := match eval_path vi with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    split; [exact Hi|]. intros Hk m1 Hm1 Hfin.
    apply Hspec; [by rewrite Hm1 Hk|]. rewrite Hfin.
    rewrite fmap_imap. apply imap_ext=> j x Hx.
    have Hp : ∀ n, false :: false :: replicate n true ++ [] = [false] ++ fcode n ++ [] by done.
    rewrite !Hp /blk_rfn blk_lookup_opt_col_filter.
    case_decide as Hc; rewrite col_path_elem in Hc.
    - rewrite decide_False; [|intros ->; apply Hc; by rewrite Hk]. simpl.
      destruct x as [x0 [x1 []]]. done.
    - have -> : j = kk by destruct (decide (j = kk)); [|exfalso; apply Hc; congruence].
      rewrite /= decide_True // decide_True //.
      destruct m1 as [[[[[l1 y1] ζi] d1] g1] idx1]. rewrite uniq_bor_future_eq.
      destruct x as [x0 [x1 []]]. simpl. by rewrite (uniq_prvar_app_irrel (𝔄:=u64ₛ) x0 y1).
  Qed.

  (** The element place type of a slice place whose column [.0] is blocked at [α]. *)
  Notation S1 α := (pctx_plug Kf0 (UniqBlocked u64t α)).
  (** The field [.1] of the focused element [k] of the slice place of [S1 α]. *)
  Notation Kel1 α vk := (PSliceAt (S1 α) (VariableLength (of_val vk)) (-[0%Z; 0%Z]: ~~ Pₛ)
    (PField PL +[UniqBlocked u64t α] PHole +[])).
  (** The place [a[k].1] of the referent of the pointer [a]. *)
  Notation snd a k := ((PEIndex (VariableLength k) (syn_bsize Pₛ) ((PEVal a) .*{sliceₛ Pₛ}))
    .[struct_offset PL Pl 1]).

  Lemma Kel1_uniq_vexpr α (va vk: val) : pctx_vexpr (PUniq α (Kel1 α vk)) va = pe_addr (snd va vk).
  Proof. done. Qed.

  (** The list of pairs [xs] with the field [.1] of element [j] incremented (wrapping). *)
  Local Definition incr_at (xs: list (~~ Pₛ)) (j: nat) : list (~~ Pₛ) :=
    match xs !! j with
    | Some p => <[j := -[phd p; int_wrap u64 (phd (ptl p) + 1)]]> xs
    | None => xs
    end.

  (*
  ```
  fn get_incr<'a>(a: &'a mut [(u64, u64)], i: usize, k: usize) -> &'a mut u64 {
      let r = &mut a[i].0;
      a[k].1 = a[k].1.wrapping_add(1);   // a[k].1 += 1, without the overflow check
      r
  }
  ```
  (Rust accepts the write while [a[i].0] is borrowed: the column [.1] is not borrowed.)
  *)
  Definition get_incr : expr := (
    Skip;;                                                           (* a as a place *)
    Seq Skip Skip;;                                                  (* the elements of *a unfolded *)
    Seq Skip Skip;;                                                  (* focus on a[i] *)
    let: "r" := &ᵘ (pe_ptr (fst "a" "i")) in                         (* &mut a[i].0 *)
    Seq Skip Skip;;                                                  (* absorb *)
    skips 2 (Seq Skip Skip);;                                        (* focus on a[k] *)
    let: "t" := !ᶜ{MInt u64} (pe_addr (snd "a" "k")) in let: "one" := MLit (VInt 1) in
    let: "u" := BinOp (IntOp IAdd u64) "t" "one" in pe_addr (snd "a" "k") <-{MInt u64} "u";;
    Seq Skip Skip;;                                                  (* unfocus *)
    jump: "return" ["r"])%E.

  Definition get_incr_spec : predl_trans' [uniq_borₛ (sliceₛ Pₛ); intₛ usize; intₛ usize] (uniq_borₛ u64ₛ) :=
    λ post '-[a; i; k], λ mask π, (Z.to_nat i < length (uniq_bor_current a))%nat ∧
      (Z.to_nat k < length (uniq_bor_current a))%nat ∧
      ∀ r: ~~ (uniq_borₛ u64ₛ),
        uniq_bor_current r = phd (nth (Z.to_nat i) (uniq_bor_current a) -[0%Z; 0%Z]) →
        uniq_bor_future a π = imap (λ j (x: ~~ Pₛ), if decide (j = Z.to_nat i)
          then -[uniq_bor_future r π; phd (ptl x)] else x) (incr_at (uniq_bor_current a) (Z.to_nat k)) →
        post r mask π.

  Lemma get_incr_type ϝ α (kr va vi vk: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [kr ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} u64t] } ret_r]
        +[va ◁ᵥ &uniq{α} (slice_ty Pt); vi ◁ᵥ int_ty usize; vk ◁ᵥ int_ty usize]
        (subst "return" kr (subst "a" va (subst "i" vi (subst "k" vk get_incr)))) get_incr_spec.
  Proof.
    rewrite /get_incr. pe_simpl_subst.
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
      (* the element k focused, in the slice place whose column .0 is blocked *)
      tyseq (apply (type_vplace_slice_focus_blk_path_instr _ _ _ va (PUniq α PHole) PHole (S1 α) vk);
          [done|done|done|left; by eexists|done|solve_typing]).
      cbn [pctx_plug].
      (* a[k].1 = a[k].1.wrapping_add(1) *)
      tylet (rewrite -(Kel1_uniq_vexpr α); apply (type_read_place_instr _ _ _ va (PUniq α (Kel1 α vk)) (OfTy u64t) u64t static);
        [by constructor|apply _|solve_typing|solve_typing]).
      iIntros (vt); pe_simpl_subst.
      tylet (apply (type_val_int_instr u64); apply (bool_decide_unpack _); by vm_compute).
      iIntros (v1); pe_simpl_subst.
      tylet (apply (type_add_instr u64 vt v1)).
      iIntros (vu); pe_simpl_subst.
      tyseq (rewrite -(Kel1_uniq_vexpr α); eapply (type_write_place_instr _ _ _ va vu (PUniq α (Kel1 α vk)) (OfTy u64t) u64t);
        [by apply pctx_wty_same|apply resolve_just|solve_typing]).
      cbn [pctx_plug].
      (* unfocus *)
      tyseq (apply (type_vplace_slice_unfocus_blk_instr _ _ _ va (PUniq α PHole) PHole (S1 α) (VariableLength vk));
          [done|done|done|left; by eexists|solve_typing]).
      (* a given up, r returned *)
      tyapply typed_body_tctx_incl.
      { apply (tctx_incl_frame_r +[_] +[]). apply tctx_drop_vplace_uniq; [solve_typing|done|done]. }
      ty_jump_ret.
    }
    intros post [a [i [k []]]] mask π. simpl.
    intros (Hi & Hk & Hspec). rewrite /trans_upper /trans_tail /ret_r /=.
    set ii := match eval_path vi with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    set kk := match eval_path vk with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    split; [exact Hi|]. intros Hii m1 Hm1. split; [exact Hk|]. intros Hkk _ fb _ Hfin.
    apply Hspec; [by rewrite Hm1 Hii|].
    destruct a as [[[[[la ys] ξa] da] ga] ia]. cbn [uniq_bor_current uniq_bor_set_current] in *.
    rewrite uniq_bor_future_eq in Hfin. rewrite (uniq_prvar_app_irrel _ ys) in Hfin.
    rewrite uniq_bor_future_eq Hfin.
    destruct (lookup_lt_is_Some_2 ys (Z.to_nat k) Hk) as [p Hp].
    rewrite /incr_at Hp Hkk (nth_lookup_Some _ _ _ _ Hp) nth_list_insert; [|done].
    rewrite list_insert_insert. destruct p as [p0 [p1 []]]. cbn [phd ptl].
    rewrite fmap_imap. apply imap_ext=> j x Hx.
    have Hpa : ∀ n, false :: false :: replicate n true ++ [] = [false] ++ fcode n ++ [] by done.
    rewrite !Hpa /blk_rfn blk_lookup_opt_col_filter.
    case_decide as Hc; rewrite col_path_elem in Hc.
    - rewrite decide_False; [|intros ->; apply Hc; by rewrite Hii]. simpl.
      destruct x as [x0 [x1 []]]. done.
    - have -> : j = ii by destruct (decide (j = ii)); [|exfalso; apply Hc; congruence].
      rewrite /= decide_True // decide_True //.
      destruct m1 as [[[[[l1 y1] ζi] d1] g1] idx1]. rewrite uniq_bor_future_eq.
      destruct x as [x0 [x1 []]]. simpl. by rewrite (uniq_prvar_app_irrel (𝔄:=u64ₛ) x0 y1).
  Qed.

  (** The field [.1] of a pair whose field [.0] is blocked at [α]. *)
  Notation Kf1 α := (PField PL +[UniqBlocked u64t α] PHole +[]).

  Lemma Kel1_uniq_vptr α (va vj: val) : pctx_vptr (PUniq α (Kel1 α vj)) va = pe_ptr (snd va vj).
  Proof. done. Qed.

  (*
  ```
  fn two_cols<'a>(a: &'a mut [(u64, u64)], i: usize, j: usize) -> &'a mut u64 {
      let x = &mut a[i].0;
      let y = &mut a[j].1;   // accepted: the fields .0 and .1 are disjoint
      drop(y);
      x
  }
  ```
  *)
  Definition two_cols : expr := (
    Skip;;                                                           (* a as a place *)
    Seq Skip Skip;;                                                  (* the elements of *a unfolded *)
    Seq Skip Skip;;                                                  (* focus on a[i] *)
    let: "x" := &ᵘ (pe_ptr (fst "a" "i")) in                         (* &mut a[i].0 *)
    Seq Skip Skip;;                                                  (* absorb *)
    skips 2 (Seq Skip Skip);;                                        (* focus on a[j] *)
    let: "y" := &ᵘ (pe_ptr (snd "a" "j")) in                         (* &mut a[j].1 *)
    Seq Skip Skip;;                                                  (* absorb *)
    Skip;;                                                           (* y dropped *)
    jump: "return" ["x"])%E.

  Definition two_cols_spec : predl_trans' [uniq_borₛ (sliceₛ Pₛ); intₛ usize; intₛ usize] (uniq_borₛ u64ₛ) :=
    λ post '-[a; i; j], λ mask π, (Z.to_nat i < length (uniq_bor_current a))%nat ∧
      (Z.to_nat j < length (uniq_bor_current a))%nat ∧
      ∀ r: ~~ (uniq_borₛ u64ₛ),
        uniq_bor_current r = phd (nth (Z.to_nat i) (uniq_bor_current a) -[0%Z; 0%Z]) →
        uniq_bor_future a π = imap (λ k (x: ~~ Pₛ), if decide (k = Z.to_nat i)
          then -[uniq_bor_future r π; phd (ptl x)] else x) (uniq_bor_current a) →
        post r mask π.

  Lemma two_cols_type ϝ α (kr va vi vj: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [kr ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} u64t] } ret_r]
        +[va ◁ᵥ &uniq{α} (slice_ty Pt); vi ◁ᵥ int_ty usize; vj ◁ᵥ int_ty usize]
        (subst "return" kr (subst "a" va (subst "i" vi (subst "j" vj two_cols)))) two_cols_spec.
  Proof.
    rewrite /two_cols. pe_simpl_subst.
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
      iIntros (vx); pe_simpl_subst.
      cbn [pctx_plug].
      tyseq (apply (type_vplace_slice_absorb_instr _ _ _ va (PUniq α PHole) Kf0 u64t α (VariableLength vi));
          [done|done|done|done|left; by eexists|solve_typing]).
      (* the element j focused; &mut a[j].1, at α; the element j absorbed *)
      tyseq (apply (type_vplace_slice_focus_blk_path_instr _ _ _ va (PUniq α PHole) PHole (S1 α) vj);
          [done|done|done|left; by eexists|done|solve_typing]).
      cbn [pctx_plug].
      tylet (rewrite -(Kel1_uniq_vptr α); apply (type_borrow_place_instr _ _ _ va (PUniq α (Kel1 α vj)) α u64t);
          [done|solve_typing|simpl; solve_typing..]).
      iIntros (vy); pe_simpl_subst.
      cbn [pctx_plug].
      tyseq (apply (type_vplace_slice_absorb_instr _ _ _ va (PUniq α PHole) (Kf1 α) u64t α (VariableLength vj));
          [done|done|done|done|left; by eexists|solve_typing]).
      (* y dropped *)
      tyapply type_seq. { apply (type_resolve_val_instr vy (&uniq{α} u64t)). apply uniq_bor.uniq_resolve. solve_typing. }
      { solve_typing. } { reflexivity. }
      (* a given up, x returned *)
      tyapply typed_body_tctx_incl.
      { apply (tctx_incl_frame_r +[_] +[]). apply tctx_drop_vplace_uniq; [solve_typing|done|done]. }
      ty_jump_ret.
    }
    intros post [a [i [j []]]] mask π. simpl.
    intros (Hi & Hj & Hspec). rewrite /trans_upper /trans_tail /ret_r /=.
    set ii := match eval_path vi with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    set jj := match eval_path vj with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    split; [exact Hi|]. intros Hii m1 Hm1. split; [exact Hj|]. intros Hjj m0 Hm0 Hres Hfin.
    apply Hspec; [by rewrite Hm1 Hii|]. rewrite Hfin -Hii.
    destruct m1 as [[[[[l1 y1] ζ1] d1] g1] idx1]. destruct m0 as [[[[[l0 y0] ζ0] d0] g0] idx0].
    cbn [uniq_bor_ξi] in *. simpl in Hres.
    (* The blocking map: the entry of x at a[i].0, the entry of y at a[j].1. *)
    set ζm2 := blk_col_filter [false; true] [] _ _.
    have L0 : ∀ k, blk_lookup_opt ζm2 ([false] ++ fcode k ++ []) = if decide (k = ii) then Some ζ1 else None.
    { intros k. destruct (decide (k = ii)) as [->|Hne]; rewrite /ζm2 blk_lookup_opt_col_filter.
      all: case_decide as Hc; [destruct Hc as (j' & _ & Heq); simpl in Heq; congruence|].
      all: cbn [blk_lookup_opt]; case_decide as Heq; [simpl in Heq; congruence|].
      all: rewrite blk_lookup_opt_col_filter; case_decide as Hc'; rewrite col_path_elem in Hc'.
      - exfalso. by apply Hc'.
      - cbn [blk_lookup_opt]. by rewrite decide_True.
      - done.
      - exfalso. apply Hc'. intros [= Hk]. by apply Hne. }
    have L1 : ∀ k, blk_lookup_opt ζm2 ([false; true] ++ fcode k ++ []) = if decide (k = jj) then Some ζ0 else None.
    { intros k. destruct (decide (k = jj)) as [->|Hne]; rewrite /ζm2 blk_lookup_opt_col_filter.
      all: case_decide as Hc; rewrite col_path_elem in Hc.
      - exfalso. by apply Hc.
      - cbn [blk_lookup_opt]. by rewrite decide_True.
      - done.
      - exfalso. apply Hc. intros [= Hk]. by apply Hne. }
    rewrite fmap_imap. apply imap_ext=> k x Hx.
    have Hp0 : false :: false :: replicate k true ++ [] = [false] ++ fcode k ++ [] by done.
    have Hp1 : false :: true :: false :: replicate k true ++ [] = [false; true] ++ fcode k ++ [] by done.
    rewrite Hp0 Hp1 /blk_rfn L0 L1.
    destruct x as [x0 [x1 []]].
    (* y was resolved: its final value is its current value, a[j].1. *)
    have Hres' : (π (uniq_prvar (𝔄:=u64ₛ) y0 ζ0)).1 = y0 := Hres.
    have Hy : k = jj → (π (uniq_prvar (𝔄:=u64ₛ) x1 ζ0)).1 = x1.
    { intros ->. rewrite (uniq_prvar_app_irrel (𝔄:=u64ₛ) x1 y0) Hres'. cbn [uniq_bor_current] in Hm0.
      rewrite Hm0 (nth_lookup_Some _ _ _ _ Hx). done. }
    destruct (decide (k = ii)) as [Hki|Hki]; destruct (decide (k = jj)) as [Hkj|Hkj]; simpl.
    - by rewrite uniq_bor_future_eq (uniq_prvar_app_irrel (𝔄:=u64ₛ) x0 y1) Hy.
    - by rewrite uniq_bor_future_eq (uniq_prvar_app_irrel (𝔄:=u64ₛ) x0 y1).
    - by rewrite Hy.
    - done.
  Qed.

  (** The field [.0] of the focused element [i] of the slice place of the array [[(u64, u64); 4]]. *)
  Notation KelA vi := (PAsSlice 4 Pt (Kel vi)).
  (** The place [a[i].0] of the referent of the pointer [a] to the array. *)
  Notation fstA a i := ((PEIndex (VariableLength i) (syn_bsize Pₛ)
    (PEUnsize 4 ((PEVal a) .*{arrayₛ 4 Pₛ}))) .[struct_offset PL Pl 0]).

  Lemma KelA_uniq_vptr α (va vi: val) : pctx_vptr (PUniq α (KelA vi)) va = pe_ptr (fstA va vi).
  Proof. done. Qed.

  (*
  ```
  fn get_arr<'a>(a: &'a mut [(u64, u64); 4], i: usize) -> &'a mut u64 {
      &mut a[i].0
  }
  ```
  *)
  Definition get_arr : expr := (
    Skip;;                                                           (* a as a place *)
    Seq Skip Skip;;                                                  (* *a as the slice place of its elements *)
    Seq Skip Skip;;                                                  (* the elements unfolded *)
    Seq Skip Skip;;                                                  (* focus on a[i] *)
    let: "r" := &ᵘ (pe_ptr (fstA "a" "i")) in                        (* &mut a[i].0 *)
    Seq Skip Skip;;                                                  (* absorb *)
    jump: "return" ["r"])%E.

  Definition get_arr_spec : predl_trans' [uniq_borₛ (arrayₛ 4 Pₛ); intₛ usize] (uniq_borₛ u64ₛ) :=
    λ post '-[a; i], λ mask π, (Z.to_nat i < 4)%nat ∧
      ∀ r: ~~ (uniq_borₛ u64ₛ),
        uniq_bor_current r = phd (nth (Z.to_nat i) (array_to_list (uniq_bor_current a)) -[0%Z; 0%Z]) →
        array_to_list (𝔄:=Pₛ) (n:=4) (uniq_bor_future a π : ~~ (arrayₛ 4 Pₛ)) = imap (λ j (x: ~~ Pₛ), if decide (j = Z.to_nat i)
          then -[uniq_bor_future r π; phd (ptl x)] else x) (array_to_list (uniq_bor_current a)) →
        post r mask π.

  Lemma get_arr_type ϝ α (k va vi: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} u64t] } ret_r]
        +[va ◁ᵥ &uniq{α} (array_ty 4 Pt); vi ◁ᵥ int_ty usize]
        (subst "return" k (subst "a" va (subst "i" vi get_arr))) get_arr_spec.
  Proof.
    rewrite /get_arr. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      (* a as a place; its referent as the slice place of its elements, unfolded; a[i] focused *)
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ va α (array_ty 4 Pt)). }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_unfold_vplace_asslice_instr _ _ _ va 4 (PUniq α PHole) Pt); solve_typing).
      tyseq (apply (type_vplace_asslice_unfold_struct_instr _ _ _ va 4 PL (PUniq α PHole)
          (+[u64t; u64t] : typel Pl)); solve_typing).
      tyseq (apply (type_vplace_asslice_focus_path_instr _ _ _ va 4 (PUniq α PHole) PHole Pt P0 vi);
          [done|done|by intros|done|done|solve_typing]).
      cbn [pctx_plug].
      (* &mut a[i].0, at α; the element i absorbed *)
      tylet (rewrite -(KelA_uniq_vptr α); apply (type_borrow_place_instr _ _ _ va (PUniq α (KelA vi)) α u64t);
          [done|solve_typing|simpl; solve_typing..]).
      iIntros (vr); pe_simpl_subst.
      cbn [pctx_plug].
      tyseq (apply (type_vplace_asslice_absorb_instr _ _ _ va 4 (PUniq α PHole) Pt Kf0 u64t α
          (VariableLength vi)); [done|done|done|left; by eexists|solve_typing]).
      (* a given up, r returned *)
      tyapply typed_body_tctx_incl.
      { apply (tctx_incl_frame_r +[_] +[]). apply tctx_drop_vplace_uniq; [solve_typing|done|done]. }
      ty_jump_ret.
    }
    intros post [a [i []]] mask π. simpl.
    intros [Hi Hspec]. rewrite /trans_upper /trans_tail /ret_r /=.
    split.
    { refine (eq_ind _ (λ k, (Z.to_nat i < k)%nat) Hi _ _). symmetry. apply (length_array_to_list (𝔄:=Pₛ) (n:=4)). }
    set kk := match eval_path vi with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    intros Hk m1 Hm1 Hfin.
    destruct a as [[[[[la xsa] ξa] da] ga] idxa]. cbn [uniq_bor_current] in *.
    (* The refinement of the leaf [.0] of the element [j]: the final value of [r] at [i]. *)
    have Hel : ∀ (j: nat) (x0: ~~ u64ₛ), place_rfn_den (blk_rfn x0 (blk_col_filter [false] [false] (Some kk)
        [(false :: false :: replicate kk true ++ [false], uniq_bor_ξi (𝔄:=u64ₛ) m1)])
        (false :: false :: replicate j true ++ [false])) π =
      if decide (j = kk) then uniq_bor_future (𝔄:=u64ₛ) m1 π else x0.
    { intros j x0.
      have Hp : ∀ n, false :: false :: replicate n true ++ [false] = [false] ++ fcode n ++ [false] by done.
      rewrite !Hp /blk_rfn blk_lookup_opt_col_filter.
      case_decide as Hc; rewrite col_path_elem in Hc.
      - rewrite decide_False; [|intros ->; by apply Hc]. done.
      - have -> : j = kk by destruct (decide (j = kk)); [|exfalso; apply Hc; congruence].
        rewrite /= decide_True // decide_True //.
        destruct m1 as [[[[[l1 y1] ζi] d1] g1] idx1]. rewrite uniq_bor_future_eq.
        simpl. by rewrite (uniq_prvar_app_irrel (𝔄:=u64ₛ) x0 y1). }
    apply Hspec; [by rewrite Hm1 Hk|].
    destruct xsa as [[x00 [x01 []]] [[x10 [x11 []]] [[x20 [x21 []]] [[x30 [x31 []]] []]]]].
    rewrite Hfin /array_to_list /=.
    have H0 := Hel 0%nat x00. have H1 := Hel 1%nat x10. have H2 := Hel 2%nat x20. have H3 := Hel 3%nat x30.
    simpl in H0, H1, H2, H3. rewrite H0 H1 H2 H3 -Hk.
    by destruct (decide (0%nat = kk)), (decide (1%nat = kk)), (decide (2%nat = kk)), (decide (3%nat = kk)).
  Qed.

  (** ** Nested columns: [a[i].0.0] and [a[j].0.1] in [&mut [((u64, u64), u64)]] *)

  Local Definition QL := c_layout [syn_mty Pₛ; MInt u64].
  Local Definition Ql := [Pₛ; u64ₛ].
  Local Definition Qt := struct_ty QL +[struct_ty PL +[u64t; u64t]; u64t].
  Local Definition Qₛ := structₛ QL Ql.
  (** The element place type with the field [.0] unfolded (in the form the rules produce). *)
  Notation Q0 := (pctx_plug (PField QL +[] PHole +[OfTy u64t])
    (StructLty PL (hmap (λ _ ty, OfTy ty) (+[u64t; u64t] : typel Pl)))).
  (** The positions [.0.0] and [.0.1] of an element whose other fields are [lt0] and [lt1]. *)
  Notation Kq00 := (PField QL +[] (PField PL +[] PHole +[OfTy u64t]) +[OfTy u64t]).
  Notation Kq01 α := (PField QL +[] (PField PL +[UniqBlocked u64t α] PHole +[]) +[OfTy u64t]).
  Notation Q1 α := (pctx_plug Kq00 (UniqBlocked u64t α)).
  Local Definition wq : ~~ Qₛ := -[-[0%Z; 0%Z]; 0%Z].
  Notation Keq0 vi := (PSliceAt Q0 (VariableLength (of_val vi)) wq Kq00).
  Notation Keq1 α vj := (PSliceAt (Q1 α) (VariableLength (of_val vj)) wq (Kq01 α)).
  (** The places [a[i].0.0] and [a[j].0.1]. *)
  Notation fst0 a i := (((PEIndex (VariableLength i) (syn_bsize Qₛ) ((PEVal a) .*{sliceₛ Qₛ}))
    .[struct_offset QL Ql 0]) .[struct_offset PL Pl 0]).
  Notation fst1 a j := (((PEIndex (VariableLength j) (syn_bsize Qₛ) ((PEVal a) .*{sliceₛ Qₛ}))
    .[struct_offset QL Ql 0]) .[struct_offset PL Pl 1]).

  Lemma Keq0_uniq_vptr α (va vi: val) : pctx_vptr (PUniq α (Keq0 vi)) va = pe_ptr (fst0 va vi).
  Proof. done. Qed.
  Lemma Keq1_uniq_vptr α (va vj: val) : pctx_vptr (PUniq α (Keq1 α vj)) va = pe_ptr (fst1 va vj).
  Proof. done. Qed.

  (*
  ```
  fn nested_cols<'a>(a: &'a mut [((u64, u64), u64)], i: usize, j: usize) -> &'a mut u64 {
      let x = &mut a[i].0.0;
      let y = &mut a[j].0.1;   // accepted: the fields .0.0 and .0.1 are disjoint
      drop(y);
      x
  }
  ```
  *)
  Definition nested_cols : expr := (
    Skip;;                                                           (* a as a place *)
    Seq Skip Skip;;                                                  (* the elements of *a unfolded *)
    Seq Skip Skip;;                                                  (* their fields .0 unfolded *)
    Seq Skip Skip;;                                                  (* focus on a[i] *)
    let: "x" := &ᵘ (pe_ptr (fst0 "a" "i")) in                        (* &mut a[i].0.0 *)
    Seq Skip Skip;;                                                  (* absorb *)
    skips 2 (Seq Skip Skip);;                                        (* focus on a[j] *)
    let: "y" := &ᵘ (pe_ptr (fst1 "a" "j")) in                        (* &mut a[j].0.1 *)
    Seq Skip Skip;;                                                  (* absorb *)
    Skip;;                                                           (* y dropped *)
    jump: "return" ["x"])%E.

  Definition nested_cols_spec : predl_trans' [uniq_borₛ (sliceₛ Qₛ); intₛ usize; intₛ usize] (uniq_borₛ u64ₛ) :=
    λ post '-[a; i; j], λ mask π, (Z.to_nat i < length (uniq_bor_current a))%nat ∧
      (Z.to_nat j < length (uniq_bor_current a))%nat ∧ ∀ r: ~~ (uniq_borₛ u64ₛ),
        uniq_bor_current r = phd (phd (nth (Z.to_nat i) (uniq_bor_current a) wq)) →
        uniq_bor_future a π = imap (λ j (x: ~~ Qₛ), if decide (j = Z.to_nat i)
          then -[-[uniq_bor_future r π; phd (ptl (phd x))]; phd (ptl x)] else x) (uniq_bor_current a) →
        post r mask π.

  Lemma nested_cols_type ϝ α (kr va vi vj: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [kr ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} u64t] } ret_r]
        +[va ◁ᵥ &uniq{α} (slice_ty Qt); vi ◁ᵥ int_ty usize; vj ◁ᵥ int_ty usize]
        (subst "return" kr (subst "a" va (subst "i" vi (subst "j" vj nested_cols)))) nested_cols_spec.
  Proof.
    rewrite /nested_cols. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      (* a as a place; the elements of its referent unfolded, then their fields .0; a[i] focused *)
      tyapply type_seq. { apply (type_uniq_slice_to_vplace_instr _ _ _ va α Qt). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_vplace_slice_unfold_struct_instr _ _ _ va QL (PUniq α PHole)
          (+[struct_ty PL +[u64t; u64t]; u64t] : typel Ql)); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_unfold_struct_at_instr _ _ _ va PL (PField QL +[] PHole +[OfTy u64t])
          (PUniq α PHole) (+[u64t; u64t] : typel Pl)); [done|done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ va (PUniq α PHole) PHole Q0 vi);
          [done|done|by intros|done|done|done|solve_typing]).
      cbn [pctx_plug].
      (* &mut a[i].0.0, at α; the element i absorbed *)
      tylet (rewrite -(Keq0_uniq_vptr α); apply (type_borrow_place_instr _ _ _ va (PUniq α (Keq0 vi)) α u64t);
          [done|solve_typing|simpl; solve_typing..]).
      iIntros (vx); pe_simpl_subst.
      cbn [pctx_plug].
      tyseq (apply (type_vplace_slice_absorb_instr _ _ _ va (PUniq α PHole) Kq00 u64t α (VariableLength vi));
          [done|done|done|done|left; by eexists|solve_typing]).
      (* a[j] focused; &mut a[j].0.1, at α; the element j absorbed *)
      tyseq (apply (type_vplace_slice_focus_blk_path_instr _ _ _ va (PUniq α PHole) PHole (Q1 α) vj);
          [done|done|done|left; by eexists|done|solve_typing]).
      cbn [pctx_plug].
      tylet (rewrite -(Keq1_uniq_vptr α); apply (type_borrow_place_instr _ _ _ va (PUniq α (Keq1 α vj)) α u64t);
          [done|solve_typing|simpl; solve_typing..]).
      iIntros (vy); pe_simpl_subst.
      cbn [pctx_plug].
      tyseq (apply (type_vplace_slice_absorb_instr _ _ _ va (PUniq α PHole) (Kq01 α) u64t α (VariableLength vj));
          [done|done|done|done|left; by eexists|solve_typing]).
      (* y dropped *)
      tyapply type_seq. { apply (type_resolve_val_instr vy (&uniq{α} u64t)). apply uniq_bor.uniq_resolve. solve_typing. }
      { solve_typing. } { reflexivity. }
      (* a given up, x returned *)
      tyapply typed_body_tctx_incl.
      { apply (tctx_incl_frame_r +[_] +[]). apply tctx_drop_vplace_uniq; [solve_typing|done|done]. }
      ty_jump_ret.
    }
    intros post [a [i [j []]]] mask π. simpl.
    intros (Hi & Hj & Hspec). rewrite /trans_upper /trans_tail /ret_r /=.
    split; [exact Hi|]. intros Hki mx Hmx. split; [exact Hj|].
    set ki := match eval_path vi with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    set kj := match eval_path vj with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    intros Hkj my Hmy Hres Hfin.
    destruct mx as [[[[[l1 y1] ξx] d1] g1] idx1]. destruct my as [[[[[l2 y2] ξy] d2] g2] idx2].
    cbn [uniq_bor_ξi uniq_bor_current] in *.
    (* y was resolved: its final value is its current value. *)
    have Hres' : (π (uniq_prvar (𝔄:=u64ₛ) y2 ξy)).1 = y2 := Hres.
    apply Hspec; [by rewrite Hmx Hki|].
    rewrite Hfin fmap_imap. apply imap_ext=> j0 x Hx. rewrite /compose.
    have Hp0 : ∀ n, false :: false :: false :: replicate n true ++ [] = [false; false] ++ fcode n ++ [] by done.
    have Hp1 : ∀ n, false :: true :: false :: false :: replicate n true ++ [] =
      [false; true; false] ++ fcode n ++ [] by done.
    rewrite !Hp0 !Hp1 /blk_rfn !blk_lookup_opt_col_filter. cbn [blk_lookup_opt].
    rewrite !blk_lookup_opt_col_filter. cbn [blk_lookup_opt].
    destruct x as [[x00 [x01 []]] [x1 []]]. simpl.
    have Hc0 := col_path_elem [false; false] [] (Some ki) j0.
    have Hc1 := col_path_elem [false; true; false] [] (Some kj) j0.
    simpl in Hc0, Hc1.
    have Hn1 : ¬ col_path [false; true; false] [] (Some kj) (false :: false :: false :: replicate j0 true ++ []).
    { intros (j' & _ & Heq). simpl in Heq. congruence. }
    have Hn0 : ¬ col_path [false; false] [] (Some ki) (false :: true :: false :: false :: replicate j0 true ++ []).
    { intros (j' & _ & Heq). simpl in Heq. congruence. }
    have Hr : ∀ a0 b0, replicate a0 true ++ [] = replicate b0 true ++ [] → a0 = b0.
    { intros a0 b0. rewrite !app_nil_r. intros H. by rewrite -(length_replicate a0 true) H length_replicate. }
    have Hx' : nth j0 (uniq_bor_current a) wq = -[-[x00; x01]; x1] by apply nth_lookup_Some.
    have HY : j0 = kj → (π (uniq_prvar (𝔄:=u64ₛ) x01 ξy)).1 = x01.
    { intros ->. rewrite (uniq_prvar_app_irrel (𝔄:=u64ₛ) _ y2) Hres' Hmy Hx'. done. }
    rewrite -Hki.
    repeat case_decide; simplify_eq/=; try tauto;
      repeat match goal with H : _ :: _ = _ :: _ |- _ => injection H as H end;
      repeat match goal with H : replicate _ _ ++ _ = replicate _ _ ++ _ |- _ => apply Hr in H end;
      subst; try tauto; try congruence.
    all: try rewrite uniq_bor_future_eq /=.
    all: rewrite ?HY //; refine (f_equal (λ z, -[-[z; _]; _]) _); apply (uniq_prvar_app_irrel (𝔄:=u64ₛ)).
  Qed.
End slice_absorb.
