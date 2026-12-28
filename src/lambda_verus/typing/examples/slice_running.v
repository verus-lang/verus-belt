From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int value_ctx own slice uniq_bor place_resolve
  place_read place_write.
From lrust.typing Require Import uniq_util tyapply place_fat place_proj_cases place_puniq
  slice_uniq_place slice_elem_place slice_focus_place slice_absorb_place slice_unblock_place minirust_ops.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * The running example of [design_docs/slice-unfold-design.md] §3, with the swap and the unblocks

[run] borrows [a[i].0] at [κ1], increments [a[k].1] while the column [.0] is blocked, borrows
[a[j].1] at [κ2] and swaps the two borrowed fields through the borrows. At the end of [κ2] the
column [.1] is unblocked, at the end of [κ1] the column [.0]
([unblock_tctx_vplace_slice_col]): the element [j] gets the final value of the borrow of its
[.1], the element [i] that of the borrow of its [.0], the other elements keep their values. The
elements are folded back and [a] is returned. *)

Section slice_running.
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
  (** The element place type of a slice place whose column [.0] is blocked at [α]. *)
  Notation S1 α := (pctx_plug Kf0 (UniqBlocked u64t α)).
  (** The field [.1] of a pair whose field [.0] is blocked at [α]. *)
  Notation Kf1 α := (PField PL +[UniqBlocked u64t α] PHole +[]).
  (** The field [.1] of the focused element [k] of the slice place of [S1 α]. *)
  Notation Kel1 α vk := (PSliceAt (S1 α) (VariableLength (of_val vk)) (-[0%Z; 0%Z]: ~~ Pₛ) (Kf1 α)).
  (** The place [a[k].1] of the referent of the pointer [a]. *)
  Notation snd a k := ((PEIndex (VariableLength k) (syn_bsize Pₛ) ((PEVal a) .*{sliceₛ Pₛ}))
    .[struct_offset PL Pl 1]).
  (** The element place type of a slice place whose columns [.0] and [.1] are blocked. *)
  Notation S2 α β := (pctx_plug (Kf1 α) (UniqBlocked u64t β)).

  Lemma Kel_uniq_vptr α (va vi: val) : pctx_vptr (PUniq α (Kel vi)) va = pe_ptr (fst va vi).
  Proof. done. Qed.
  Lemma Kel1_uniq_vexpr α β (va vk: val) : pctx_vexpr (PUniq α (Kel1 β vk)) va = pe_addr (snd va vk).
  Proof. done. Qed.
  Lemma Kel1_uniq_vptr α β (va vj: val) : pctx_vptr (PUniq α (Kel1 β vj)) va = pe_ptr (snd va vj).
  Proof. done. Qed.

  (** The list of pairs [xs] with the field [.1] of element [j] incremented (wrapping). *)
  Local Definition incr_at (xs: list (~~ Pₛ)) (j: nat) : list (~~ Pₛ) :=
    match xs !! j with
    | Some p => <[j := -[phd p; int_wrap u64 (phd (ptl p) + 1)]]> xs
    | None => xs
    end.

  (** The result: [a[k].1] incremented, then [a[i].0] and [a[j].1] swapped. *)
  Local Definition run_res (xs: list (~~ Pₛ)) (i j k: nat) : list (~~ Pₛ) :=
    let b := incr_at xs k in
    imap (λ l (x: ~~ Pₛ),
      -[if decide (l = i) then phd (ptl (nth j b -[0%Z; 0%Z])) else phd x;
        if decide (l = j) then phd (nth i b -[0%Z; 0%Z]) else phd (ptl x)]) b.

  (*
  ```
  fn run<'a>(a: &'a mut [(u64, u64)], i: usize, j: usize, k: usize) -> &'a mut [(u64, u64)] {
      'κ1: {
          let x = &mut a[i].0;                 // (1)
          a[k].1 = a[k].1.wrapping_add(1);     // (2), (3): a[k].1 += 1, without the overflow check
          'κ2: {
              let y = &mut a[j].1;             // (4)
              let t = *x; *x = *y; *y = t;     // (5) std::mem::swap(x, y)
          }                                    // (6) the column .1 is unblocked
      }                                        // (6) the column .0 is unblocked
      a
  }
  ```
  *)
  Definition run : expr := (
    Skip;;                                                           (* a as a place *)
    Seq Skip Skip;;                                                  (* the elements of *a unfolded *)
    Seq Skip Skip;;                                                  (* focus on a[i] *)
    Newlft;;                                                         (* κ1 *)
    let: "x" := &ᵘ (pe_ptr (fst "a" "i")) in                         (* &mut a[i].0, at κ1 *)
    Seq Skip Skip;;                                                  (* absorb *)
    skips 2 (Seq Skip Skip);;                                        (* focus on a[k] *)
    let: "t" := !ᶜ{MInt u64} (pe_addr (snd "a" "k")) in let: "one" := MLit (VInt 1) in
    let: "u" := BinOp (IntOp IAdd u64) "t" "one" in pe_addr (snd "a" "k") <-{MInt u64} "u";;
    Seq Skip Skip;;                                                  (* unfocus *)
    Newlft;;                                                         (* κ2 *)
    skips 2 (Seq Skip Skip);;                                        (* focus on a[j] *)
    let: "y" := &ᵘ (pe_ptr (snd "a" "j")) in                         (* &mut a[j].1, at κ2 *)
    Seq Skip Skip;;                                                  (* absorb *)
    Skip;;                                                           (* x as a place *)
    Skip;;                                                           (* y as a place *)
    let: "vx" := !ᶜ{MInt u64} (pe_addr ((PEVal "x") .*{u64ₛ})) in   (* t = *x *)
    let: "vy" := !ᶜ{MInt u64} (pe_addr ((PEVal "y") .*{u64ₛ})) in
    pe_addr ((PEVal "x") .*{u64ₛ}) <-{MInt u64} "vy";;               (* *x = *y *)
    pe_addr ((PEVal "y") .*{u64ₛ}) <-{MInt u64} "vx";;               (* *y = t *)
    Skip;;                                                           (* drop y *)
    Skip;;                                                           (* drop x *)
    Endlft;;                                                         (* end κ2: unblock the column .1 *)
    Endlft;;                                                         (* end κ1: unblock the column .0 *)
    Seq Skip Skip;;                                                  (* the elements folded *)
    Skip;;                                                           (* a as a borrow *)
    jump: "return" ["a"])%E.

  Definition ret_a : predl_trans' [uniq_borₛ (sliceₛ Pₛ)] (uniq_borₛ (sliceₛ Pₛ)) :=
    λ post '-[a], post a.

  Definition run_spec : predl_trans' [uniq_borₛ (sliceₛ Pₛ); intₛ usize; intₛ usize; intₛ usize]
      (uniq_borₛ (sliceₛ Pₛ)) :=
    λ post '-[a; i; j; k], λ mask π, (Z.to_nat i < length (uniq_bor_current a))%nat ∧
      (Z.to_nat j < length (uniq_bor_current a))%nat ∧ (Z.to_nat k < length (uniq_bor_current a))%nat ∧
      ∀ a': ~~ (uniq_borₛ (sliceₛ Pₛ)),
        uniq_bor_current a' = run_res (uniq_bor_current a) (Z.to_nat i) (Z.to_nat j) (Z.to_nat k) →
        uniq_bor_future a π = uniq_bor_future a' π →
        post a' mask π.

  (** [tyseq], [tylet] for the steps after a local lifetime: their transformers mention the local
      lifetimes only in the place types of their contexts ([pctx_get], [pctx_vpath], …), which are
      computed away before the unification with the transformer of the body (an evariable made
      before the lifetimes). *)
  Local Tactic Notation "tyseq'" tactic3(t) :=
    tyapply type_seq; [t|solve_typing|cbn [pctx_get pctx_set pctx_wset pctx_bset pctx_xset pctx_vpath pctx_path]; reflexivity|].
  Local Tactic Notation "tylet'" tactic3(t) :=
    tyapply type_let; [t|solve_typing|cbn [pctx_get pctx_set pctx_wset pctx_bset pctx_xset pctx_vpath pctx_path]; reflexivity|].

  Lemma run_type ϝ α (kr va vi vj vk: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [kr ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} (slice_ty Pt)] } ret_a]
        +[va ◁ᵥ &uniq{α} (slice_ty Pt); vi ◁ᵥ int_ty usize; vj ◁ᵥ int_ty usize; vk ◁ᵥ int_ty usize]
        (subst "return" kr (subst "a" va (subst "i" vi (subst "j" vj (subst "k" vk run))))) run_spec.
  Proof.
    rewrite /run. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      (* a as a place; the elements of its referent unfolded; its element i focused *)
      tyapply type_seq. { apply (type_uniq_slice_to_vplace_instr _ _ _ va α Pt). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_vplace_slice_unfold_struct_instr _ _ _ va PL (PUniq α PHole)
          (+[u64t; u64t] : typel Pl)); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ va (PUniq α PHole) PHole P0 vi);
          [done|done|by intros|done|done|done|solve_typing]).
      cbn [pctx_plug].
      tyapply (type_newlft [α]). iIntros (κ1).
      (* (1) &mut a[i].0, at κ1; the element i absorbed *)
      tylet' (rewrite -(Kel_uniq_vptr α); apply (type_borrow_place_instr _ _ _ va (PUniq α (Kel vi)) κ1 u64t);
          [done|solve_typing|simpl; solve_typing..]).
      iIntros (vx); pe_simpl_subst.
      cbn [pctx_plug].
      tyseq' (apply (type_vplace_slice_absorb_instr _ _ _ va (PUniq α PHole) Kf0 u64t κ1 (VariableLength vi));
          [done|done|done|done|left; by eexists|solve_typing]).
      (* (2) a[k].1 = a[k].1.wrapping_add(1), in the element k focused *)
      tyseq' (apply (type_vplace_slice_focus_blk_path_instr _ _ _ va (PUniq α PHole) PHole (S1 κ1) vk);
          [done|done|done|left; by eexists|done|solve_typing]).
      cbn [pctx_plug].
      tylet' (rewrite -(Kel1_uniq_vexpr α κ1); eapply (type_read_place_instr _ _ _ va (PUniq α (Kel1 κ1 vk)) (OfTy u64t) u64t static);
        [by constructor|apply _|solve_typing|solve_typing]).
      iIntros (vt); pe_simpl_subst.
      tylet' (apply (type_val_int_instr u64); apply (bool_decide_unpack _); by vm_compute).
      iIntros (v1); pe_simpl_subst.
      tylet' (apply (type_add_instr u64 vt v1)).
      iIntros (vu); pe_simpl_subst.
      tyseq' (rewrite -(Kel1_uniq_vexpr α κ1); eapply (type_write_place_instr _ _ _ va vu (PUniq α (Kel1 κ1 vk)) (OfTy u64t) u64t);
        [by apply pctx_wty_same|apply resolve_just|solve_typing]).
      cbn [pctx_plug].
      tyseq' (apply (type_vplace_slice_unfocus_blk_instr _ _ _ va (PUniq α PHole) PHole (S1 κ1) (VariableLength vk));
          [done|done|done|left; by eexists|solve_typing]).
      tyapply (type_newlft [α]). iIntros (κ2).
      (* (4) &mut a[j].1, at κ2; the element j absorbed *)
      tyseq' (apply (type_vplace_slice_focus_blk_path_instr _ _ _ va (PUniq α PHole) PHole (S1 κ1) vj);
          [done|done|done|left; by eexists|done|solve_typing]).
      cbn [pctx_plug].
      tylet' (rewrite -(Kel1_uniq_vptr α κ1); apply (type_borrow_place_instr _ _ _ va (PUniq α (Kel1 κ1 vj)) κ2 u64t);
          [done|solve_typing|simpl; solve_typing..]).
      iIntros (vy); pe_simpl_subst.
      cbn [pctx_plug].
      tyseq' (apply (type_vplace_slice_absorb_instr _ _ _ va (PUniq α PHole) (Kf1 κ1) u64t κ2 (VariableLength vj));
          [done|done|done|done|left; by eexists|solve_typing]).
      (* (5) the swap through x and y *)
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vx κ1 u64t). }
      { solve_typing. } { reflexivity. }
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vy κ2 u64t). }
      { solve_typing. } { reflexivity. }
      tylet' (eapply (type_read_place_instr _ _ _ vx (PUniq κ1 PHole) (OfTy u64t) u64t static);
        [by constructor|apply _|solve_typing|solve_typing]).
      iIntros (wx); pe_simpl_subst.
      tylet' (eapply (type_read_place_instr _ _ _ vy (PUniq κ2 PHole) (OfTy u64t) u64t static);
        [by constructor|apply _|solve_typing|solve_typing]).
      iIntros (wy); pe_simpl_subst.
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vx wy (PUniq κ1 PHole) (OfTy u64t) u64t);
          [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vy wx (PUniq κ2 PHole) (OfTy u64t) u64t);
          [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      (* y and x as borrows, dropped *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_vplace_to_uniq. }
      tyapply type_seq.
      { apply (type_resolve_val_instr vy (&uniq{κ2} u64t)). apply uniq_bor.uniq_resolve. solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_vplace_to_uniq. }
      tyapply type_seq.
      { apply (type_resolve_val_instr vx (&uniq{κ1} u64t)). apply uniq_bor.uniq_resolve. solve_typing. }
      { solve_typing. } { reflexivity. }
      (* (6) end κ2: unblock the column .1; end κ1: unblock the column .0 *)
      tyapply (type_endlft _ _ _ _ κ2).
      { solve_typing. }
      { simpl. eapply unblock_tctx_impl; last first.
        { apply (unblock_tctx_vplace_slice_col _ (PUniq α PHole) (Kf1 κ1) u64t κ2);
            [done|done|by eexists|solve_typing|]. apply unblock_tctx_nil. }
        (* the relation without the local lifetime (only in the place type [Kf1 κ1]) *)
        intros π xl xl' H. cbn [pctx_get pctx_set pctx_path] in H. exact H. }
      tyapply (type_endlft _ _ _ _ κ1).
      { solve_typing. }
      { simpl. eapply unblock_tctx_impl; last first.
        { apply (unblock_tctx_vplace_slice_col _ (PUniq α PHole) Kf0 u64t κ1);
            [done|done|by eexists|solve_typing|]. apply unblock_tctx_nil. }
        intros π xl xl' H. exact H. }
      (* the elements folded; a as a borrow *)
      tyseq' (apply (type_vplace_slice_fold_struct_instr _ _ _ va PL (PUniq α PHole)
          (+[u64t; u64t] : typel Pl)); [done|solve_typing]).
      tyseq' (apply (type_vplace_slice_to_uniq_instr _ _ _ va α Pt); solve_typing).
      ty_jump_ret.
    }
    intros post [a [i [j [k []]]]] mask π. simpl.
    rewrite /trans_upper /trans_tail /ret_a /=.
    destruct a as [[[[[la ys] ξa] da] ga] idxa]. cbn [uniq_bor_current uniq_bor_set_current] in *.
    intros (Hi & Hj & Hk & Hspec). split; [exact Hi|].
    set ii := match eval_path vi with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    set jj := match eval_path vj with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    set kk := match eval_path vk with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    intros Hii m1 Hm1. split; [exact Hk|]. intros Hkk _ fb _.
    split; [rewrite !length_insert; exact Hj|].
    intros Hjj m0 Hm0 _ fb0 _ _ fb1 _ dy gy iy Hry dx gx ix Hrx [x1 []] (Hζ1 & (xs1 & Hl1 & Hx1 & Hz1) & _)
      [x2 []] (Hζ2 & (xs2 & Hl2 & Hx2 & Hz2) & _) df gf jf.
    destruct m1 as [[[[[l1 y1] ζ1] e1] h1] i1]. destruct m0 as [[[[[l0 y0] ζ0] e0] h0] i0].
    cbn [uniq_bor_current uniq_bor_ξi] in *.
    (* x and y were resolved: their final values are the values written into them *)
    have Hry' : (π (uniq_prvar (𝔄:=u64ₛ) y1 ζ0)).1 = y1 := Hry.
    have Hrx' : (π (uniq_prvar (𝔄:=u64ₛ) y0 ζ1)).1 = y0 := Hrx.
    (* the blocking map: the entry of x at a[i].0, the entry of y at a[j].1 *)
    set ζm2 := blk_col_filter [false; true] [] _ _ in Hζ1.
    have L0 : ∀ l, blk_lookup_opt ζm2 ([false] ++ fcode l ++ []) = if decide (l = ii) then Some ζ1 else None.
    { intros l. destruct (decide (l = ii)) as [->|Hne]; rewrite /ζm2 blk_lookup_opt_col_filter.
      all: case_decide as Hc; [destruct Hc as (j' & _ & Heq); simpl in Heq; congruence|].
      all: cbn [blk_lookup_opt]; case_decide as Heq; [simpl in Heq; congruence|].
      all: rewrite blk_lookup_opt_col_filter; case_decide as Hc'; rewrite col_path_elem in Hc'.
      - exfalso. by apply Hc'.
      - cbn [blk_lookup_opt]. by rewrite decide_True.
      - done.
      - exfalso. apply Hc'. intros [= Hk']. by apply Hne. }
    have L1 : ∀ l, blk_lookup_opt ζm2 ([false; true] ++ fcode l ++ []) = if decide (l = jj) then Some ζ0 else None.
    { intros l. destruct (decide (l = jj)) as [->|Hne]; rewrite /ζm2 blk_lookup_opt_col_filter.
      all: case_decide as Hc; rewrite col_path_elem in Hc.
      - exfalso. by apply Hc.
      - cbn [blk_lookup_opt]. by rewrite decide_True.
      - done.
      - exfalso. apply Hc. intros [= Hk']. by apply Hne. }
    (* the slice after the write of a[k].1 *)
    have Hkl : (kk < length ys)%nat by rewrite Hkk.
    destruct (lookup_lt_is_Some_2 ys kk Hkl) as [[p0 [p1 []]] Hp].
    revert Hm0 Hl1 Hx1 Hz1 Hx2 Hz2.
    rewrite (nth_lookup_Some _ _ _ _ Hp). cbn [phd ptl].
    rewrite nth_list_insert; [|done]. cbn [phd ptl]. rewrite list_insert_insert.
    set b := <[kk := -[p0; int_wrap u64 (p1 + 1)]]> ys.
    intros Hm0 Hl1 Hx1 Hz1 Hx2 Hz2.
    have Hm1' : y1 = phd (nth ii b -[0%Z; 0%Z]).
    { rewrite Hm1 /b. destruct (decide (ii = kk)) as [->|Hne].
      - by rewrite nth_list_insert // (nth_lookup_Some _ _ _ _ Hp).
      - by rewrite nth_list_insert_ne. }
    rewrite Hx1 in Hl2 Hz2 Hx2. cbn [uniq_bor_current] in Hl2. cbn [uniq_bor_current] in Hz2.
    cbn [uniq_bor_current] in Hx2.
    apply Hspec.
    - (* the current value *)
      rewrite Hx2. cbn [uniq_bor_current uniq_bor_set_current uniq_bor_set_meta].
      rewrite -Hii -Hjj -Hkk /run_res /incr_at Hp. cbn [phd ptl]. change (<[kk := -[p0; int_wrap u64 (p1 + 1)]]> ys) with b.
      apply list_eq=> l. rewrite !lookup_zip_with list_lookup_imap.
      destruct (b !! l) as [[x0 [x1' []]]|] eqn:Hbl; rewrite Hbl; [|reflexivity]. simpl.
      destruct (xs1 !! l) as [z1|] eqn:Hz1l; simpl; last first.
      { exfalso. apply lookup_ge_None in Hz1l. apply lookup_lt_Some in Hbl. rewrite Hl1 in Hz1l.
        exact (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ Hbl Hz1l)). }
      destruct (xs2 !! l) as [z2|] eqn:Hz2l; simpl; last first.
      { exfalso. apply lookup_ge_None in Hz2l. apply lookup_lt_Some in Hbl.
        rewrite Hl2 length_zip_with Hl1 Nat.min_id in Hz2l.
        exact (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ Hbl Hz2l)). }
      have E1 := Hz1 l _ z1 Hbl Hz1l.
      have E2 := Hz2 l _ z2 (ltac:(by rewrite lookup_zip_with Hbl Hz1l)) Hz2l.
      have Hp0 : false :: false :: replicate l true ++ [] = [false] ++ fcode l ++ [] by done.
      have Hp1 : false :: true :: false :: replicate l true ++ [] = [false; true] ++ fcode l ++ [] by done.
      rewrite Hp1 /blk_rfn L1 in E1. rewrite Hζ1 Hp0 /blk_rfn L0 in E2.
      f_equal. revert E1 E2.
      destruct (decide (l = ii)) as [Hli|Hli]; destruct (decide (l = jj)) as [Hlj|Hlj];
        intros E1 E2; simpl in E1, E2.
      + rewrite E1 E2 (uniq_prvar_app_irrel (𝔄:=u64ₛ) x1' y1) Hry' (uniq_prvar_app_irrel (𝔄:=u64ₛ) x0 y0) Hrx'.
        by rewrite Hm0 Hm1'.
      + rewrite E1 E2 (uniq_prvar_app_irrel (𝔄:=u64ₛ) x0 y0) Hrx'. by rewrite Hm0.
      + rewrite E1 E2 (uniq_prvar_app_irrel (𝔄:=u64ₛ) x1' y1) Hry'. by rewrite Hm1'.
      + by rewrite E1 E2.
    - (* the final value *)
      rewrite Hx2. cbn [uniq_bor_set_current uniq_bor_set_meta].
      rewrite !uniq_bor_future_eq. apply (uniq_prvar_app_irrel (𝔄:=sliceₛ Pₛ)).
  Qed.
End slice_running.
