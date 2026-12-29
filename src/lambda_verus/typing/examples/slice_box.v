From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int value_ctx own slice uniq_bor place_resolve
  place_read place_write.
From lrust.typing Require Import uniq_util tyapply place_fat place_proj_cases place_puniq
  slice_uniq_place slice_elem_place slice_focus_place slice_absorb_place slice_box_place minirust_ops
  place_view.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * Boxes inside the elements of a uniform slice place ([design_docs/slice-unfold-d8-design.md], §3)

[get_incr_box] reborrows the pointee of the box [a[i].0] of a [&mut [(Box<u64>, u64)]] and writes
[a[k].1] while it is borrowed: the elements of the referent are unfolded ([P0 := StructLty PL
(hmap OfTy +[bxt; u64t])]), the boxes of the column [.0] are unfolded at once
([type_vplace_slice_unfold_own_at_instr]: [P1 := pctx_plug Kf0 (OwnPtrLty _ (OfTy u64t))]), the
element [i] is focused, the pointee of its box borrowed by the generic rule
([type_borrow_place_instr], at the hole [PSliceAt _ _ _ (PField _ _ (POwn _ PHole) _)]), and the
focused element absorbed ([type_vplace_slice_absorb_instr] at the column position [Kb0], below
the box): the pointee of the box of every other element is a blocked leaf from which nothing was
lent. The element [k] is then focused ([type_vplace_slice_focus_blk_path_instr]), its field [.1]
read and written, and unfocused. The place is given up ([tctx_drop_vplace_uniq]): the final value
of the slice is its current value with [.1] of the element [k] incremented and the pointee of the
box of the element [i] at the final value of the result (the recorded bytes of that box are the
bytes of its final pointee, left abstract in the specification).

[get_incr_box2] is the same for [b: &mut Box<[(Box<u64>, u64)]>] (design b1): the slice place is
the pointee of the box below the borrow, in [Owned 1] mode, where the column box unfold and the
absorb hold as well.

Rust rejects [&mut *a[j].0] or [&a[j].0] while [*a[i].0] is borrowed (E0499, E0502): here the
pointee of the box of every element is blocked, so it is neither borrowed again nor folded. *)

Section slice_box.
  Context `{!typeG Σ}.

  Notation u64t := (int_ty u64).
  Notation u64ₛ := (intₛ u64).
  Notation bxt := (own_ty (ty_bsize u64t) u64t).
  Notation bxₛ := (boxₛ u64ₛ).
  Local Definition PL := c_layout [syn_mty bxₛ; MInt u64].
  Local Definition Pl := [bxₛ; u64ₛ].
  Local Definition Pt := struct_ty PL +[bxt; u64t].
  Local Definition Pₛ := structₛ PL Pl.
  Local Definition P0 : lty Pₛ := StructLty PL (hmap (λ _ ty, OfTy ty) (+[bxt; u64t] : typel Pl)).
  (** A default value of an element. *)
  Local Definition dflt : ~~ Pₛ := -[((inhabitant, []), 0%Z); 0%Z].

  (** The field [.0] of a pair. *)
  Notation Kf0 := (PField PL +[] PHole +[OfTy u64t]).
  (** The element place type with the box of the field [.0] unfolded. *)
  Notation P1 := (pctx_plug Kf0 (OwnPtrLty (ty_bsize u64t) (OfTy u64t))).
  (** The pointee of the box of the field [.0] of a pair. *)
  Notation Kb0 := (PField PL +[] (POwn (ty_bsize u64t) PHole) +[OfTy u64t]).
  (** The pointee of the box [.0] of the focused element [i]. *)
  Notation Kel vi := (PSliceAt P1 (VariableLength (of_val vi)) dflt Kb0).
  (** The place [*a[i].0] of the referent of the pointer [a]. *)
  Notation fstb a i := ((((PEIndex (VariableLength i) (syn_bsize Pₛ) ((PEVal a) .*{sliceₛ Pₛ}))
    .[struct_offset PL Pl 0]) .*{u64ₛ})).

  Lemma Kel_uniq_vptr α (va vi: val) : pctx_vptr (PUniq α (Kel vi)) va = pe_ptr (fstb va vi).
  Proof. done. Qed.

  (** The element place type of a slice place whose column [*.0] is blocked at [α]. *)
  Notation S1 α := (pctx_plug Kb0 (UniqBlocked u64t α)).
  (** The field [.1] of the focused element [k] of the slice place of [S1 α]. *)
  Notation Kel1 α vk := (PSliceAt (S1 α) (VariableLength (of_val vk)) dflt
    (PField PL +[OwnPtrLty (ty_bsize u64t) (UniqBlocked u64t α)] PHole +[])).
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

  (** The values of the pairs [xs] as Rust sees them: the pointee of the box [.0] and the field
      [.1]. *)
  Local Definition vals (xs: list (~~ Pₛ)) : list (Z * Z) := (λ x, ((phd x).2, phd (ptl x))) <$> xs.

  (*
  ```
  fn get_incr_box<'a>(a: &'a mut [(Box<u64>, u64)], i: usize, k: usize) -> &'a mut u64 {
      let r = &mut *a[i].0;
      a[k].1 = a[k].1.wrapping_add(1);   // a[k].1 += 1, without the overflow check
      r
  }
  ```
  (Rust accepts the write while [*a[i].0] is borrowed: the column [.1] is not borrowed.)
  *)
  Definition get_incr_box : expr := (
    Skip;;                                                           (* a as a place *)
    Seq Skip Skip;;                                                  (* the elements of *a unfolded *)
    Seq Skip Skip;;                                                  (* the boxes a[_].0 unfolded *)
    Seq Skip Skip;;                                                  (* focus on a[i] *)
    let: "r" := &ᵘ (pe_ptr (fstb "a" "i")) in                        (* &mut *a[i].0 *)
    Seq Skip Skip;;                                                  (* absorb *)
    skips 2 (Seq Skip Skip);;                                        (* focus on a[k] *)
    let: "t" := !ᶜ{MInt u64} (pe_addr (snd "a" "k")) in let: "one" := MLit (VInt 1) in
    let: "u" := BinOp (IntOp IAdd u64) "t" "one" in pe_addr (snd "a" "k") <-{MInt u64} "u";;
    Seq Skip Skip;;                                                  (* unfocus *)
    jump: "return" ["r"])%E.

  Definition ret_r : predl_trans' [uniq_borₛ u64ₛ] (uniq_borₛ u64ₛ) := λ post '-[r], post r.

  Definition get_incr_box_spec : predl_trans' [uniq_borₛ (sliceₛ Pₛ); intₛ usize; intₛ usize] (uniq_borₛ u64ₛ) :=
    λ post '-[a; i; k], λ mask π, (Z.to_nat i < length (uniq_bor_current a))%nat ∧
      (Z.to_nat k < length (uniq_bor_current a))%nat ∧
      ∀ r: ~~ (uniq_borₛ u64ₛ),
        uniq_bor_current r = (phd (nth (Z.to_nat i) (uniq_bor_current a) dflt)).2 →
        vals (uniq_bor_future a π) = imap (λ j (v: Z * Z), if decide (j = Z.to_nat i)
          then (uniq_bor_future r π, v.2) else v) (vals (incr_at (uniq_bor_current a) (Z.to_nat k))) →
        post r mask π.

  Lemma get_incr_box_type ϝ α (kr va vi vk: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [kr ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} u64t] } ret_r]
        +[va ◁ᵥ &uniq{α} (slice_ty Pt); vi ◁ᵥ int_ty usize; vk ◁ᵥ int_ty usize]
        (subst "return" kr (subst "a" va (subst "i" vi (subst "k" vk get_incr_box)))) get_incr_box_spec.
  Proof.
    rewrite /get_incr_box. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      (* a as a place; the elements of its referent unfolded; the boxes of the column .0
         unfolded; the element i focused *)
      tyapply type_seq. { apply (type_uniq_slice_to_vplace_instr _ _ _ va α Pt). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_vplace_slice_unfold_struct_instr _ _ _ va PL (PUniq α PHole)
          (+[bxt; u64t] : typel Pl)); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_unfold_own_at_instr _ _ _ va (ty_bsize u64t) Kf0 (PUniq α PHole) u64t);
          [by left|done|done|done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ va (PUniq α PHole) PHole P1 vi);
          [done|done|by intros|done|done|done|solve_typing]).
      cbn [pctx_plug].
      (* &mut *a[i].0, at α *)
      tylet (rewrite -(Kel_uniq_vptr α); apply (type_borrow_place_instr _ _ _ va (PUniq α (Kel vi)) α u64t);
          [done|solve_typing|simpl; solve_typing..]).
      iIntros (vr); pe_simpl_subst.
      cbn [pctx_plug].
      (* the element i absorbed *)
      tyseq (apply (type_vplace_slice_absorb_instr _ _ _ va (PUniq α PHole) Kb0 u64t α (VariableLength vi));
          [done|done|done|done|left; by eexists|solve_typing]).
      (* the element k focused, in the slice place whose column *.0 is blocked *)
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
    rewrite /vals -list_fmap_compose fmap_imap imap_fmap. apply imap_ext=> j x Hx.
    have Hpa : ∀ n, false :: false :: false :: replicate n true ++ [] = [false; false] ++ fcode n ++ [] by done.
    rewrite !Hpa /blk_rfn blk_lookup_opt_col_filter.
    case_decide as Hc; rewrite col_path_elem in Hc.
    - simpl. rewrite decide_False; [|intros ->; apply Hc; by rewrite Hii].
      destruct x as [[[xl xb] x0] [x1 []]]. simpl. done.
    - have -> : j = ii by destruct (decide (j = ii)); [|exfalso; apply Hc; congruence].
      rewrite /= decide_True // decide_True //.
      destruct m1 as [[[[[l1 y1] ζi] d1] g1] idx1]. rewrite uniq_bor_future_eq.
      destruct x as [[[xl xb] x0] [x1 []]]. simpl. by rewrite (uniq_prvar_app_irrel (𝔄:=u64ₛ) x0 y1).
  Qed.

  (** The root box below the borrow, the pointee of the box [.0] of the element [i] of its slice. *)
  Notation Kb α := (PUniq α (POwn 0 PHole)).
  Notation fstbb b i := ((((PEIndex (VariableLength i) (syn_bsize Pₛ)
    ((PEVal b) .*{boxₛ (sliceₛ Pₛ)} .*{sliceₛ Pₛ})) .[struct_offset PL Pl 0]) .*{u64ₛ})).
  Notation sndb b k := ((PEIndex (VariableLength k) (syn_bsize Pₛ)
    ((PEVal b) .*{boxₛ (sliceₛ Pₛ)} .*{sliceₛ Pₛ})) .[struct_offset PL Pl 1]).

  Lemma Kel_box_vptr α (vb vi: val) : pctx_vptr (PUniq α (POwn 0 (Kel vi))) vb = pe_ptr (fstbb vb vi).
  Proof. done. Qed.

  Lemma Kel1_box_vexpr α (vb vk: val) : pctx_vexpr (PUniq α (POwn 0 (Kel1 α vk))) vb = pe_addr (sndb vb vk).
  Proof. done. Qed.

  (*
  ```
  fn get_incr_box2<'a>(b: &'a mut Box<[(Box<u64>, u64)]>, i: usize, k: usize) -> &'a mut u64 {
      let r = &mut *b[i].0;
      b[k].1 = b[k].1.wrapping_add(1);
      r
  }
  ```
  *)
  Definition get_incr_box2 : expr := (
    Skip;;                                                           (* b as a place *)
    Seq Skip Skip;;                                                  (* the box *b unfolded *)
    Seq Skip Skip;;                                                  (* its pointee as a slice place *)
    Seq Skip Skip;;                                                  (* the elements unfolded *)
    Seq Skip Skip;;                                                  (* the boxes b[_].0 unfolded *)
    Seq Skip Skip;;                                                  (* focus on b[i] *)
    let: "r" := &ᵘ (pe_ptr (fstbb "b" "i")) in                       (* &mut *b[i].0 *)
    Seq Skip Skip;;                                                  (* absorb *)
    skips 2 (Seq Skip Skip);;                                        (* focus on b[k] *)
    let: "t" := !ᶜ{MInt u64} (pe_addr (sndb "b" "k")) in let: "one" := MLit (VInt 1) in
    let: "u" := BinOp (IntOp IAdd u64) "t" "one" in pe_addr (sndb "b" "k") <-{MInt u64} "u";;
    Seq Skip Skip;;                                                  (* unfocus *)
    jump: "return" ["r"])%E.

  Definition get_incr_box2_spec :
      predl_trans' [uniq_borₛ (boxₛ (sliceₛ Pₛ)); intₛ usize; intₛ usize] (uniq_borₛ u64ₛ) :=
    λ post '-[b; i; k], λ mask π, (Z.to_nat i < length (uniq_bor_current b).2)%nat ∧
      (Z.to_nat k < length (uniq_bor_current b).2)%nat ∧
      ∀ r: ~~ (uniq_borₛ u64ₛ),
        uniq_bor_current r = (phd (nth (Z.to_nat i) (uniq_bor_current b).2 dflt)).2 →
        vals (uniq_bor_future b π).2 = imap (λ j (v: Z * Z), if decide (j = Z.to_nat i)
          then (uniq_bor_future r π, v.2) else v) (vals (incr_at (uniq_bor_current b).2 (Z.to_nat k))) →
        post r mask π.

  Lemma get_incr_box2_type ϝ α (kr vb vi vk: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [kr ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} u64t] } ret_r]
        +[vb ◁ᵥ &uniq{α} (own_slice Pt); vi ◁ᵥ int_ty usize; vk ◁ᵥ int_ty usize]
        (subst "return" kr (subst "b" vb (subst "i" vi (subst "k" vk get_incr_box2)))) get_incr_box2_spec.
  Proof.
    rewrite /get_incr_box2. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vb α (own_slice Pt)). }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_unfold_vplace_own_any_instr _ _ _ vb (PUniq α PHole) 0 (slice_ty Pt));
          [by right|solve_typing]).
      tyseq (apply (type_vplace_ofty_to_slice_instr _ _ _ vb (Kb α) Pt); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_unfold_struct_instr _ _ _ vb PL (Kb α)
          (+[bxt; u64t] : typel Pl)); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_unfold_own_at_instr _ _ _ vb (ty_bsize u64t) Kf0 (Kb α) u64t);
          [by left|done|done|done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ vb (Kb α) PHole P1 vi);
          [done|done|by intros|done|done|done|solve_typing]).
      cbn [pctx_plug].
      tylet (rewrite -(Kel_box_vptr α vb vi);
        apply (type_borrow_place_instr _ _ _ vb (PUniq α (POwn 0 (Kel vi))) α u64t);
          [done|solve_typing|simpl; solve_typing..]).
      iIntros (vr); pe_simpl_subst.
      cbn [pctx_plug].
      tyseq (apply (type_vplace_slice_absorb_instr _ _ _ vb (Kb α) Kb0 u64t α (VariableLength vi));
          [done|done|done|done|right; done|solve_typing]).
      tyseq (apply (type_vplace_slice_focus_blk_path_instr _ _ _ vb (Kb α) PHole (S1 α) vk);
          [done|done|done|right; done|done|solve_typing]).
      cbn [pctx_plug].
      tylet (rewrite -(Kel1_box_vexpr α); apply (type_read_place_instr _ _ _ vb (PUniq α (POwn 0 (Kel1 α vk))) (OfTy u64t) u64t static);
        [by constructor|apply _|solve_typing|solve_typing]).
      iIntros (vt); pe_simpl_subst.
      tylet (apply (type_val_int_instr u64); apply (bool_decide_unpack _); by vm_compute).
      iIntros (v1); pe_simpl_subst.
      tylet (apply (type_add_instr u64 vt v1)).
      iIntros (vu); pe_simpl_subst.
      tyseq (rewrite -(Kel1_box_vexpr α); eapply (type_write_place_instr _ _ _ vb vu (PUniq α (POwn 0 (Kel1 α vk))) (OfTy u64t) u64t);
        [by apply pctx_wty_same|apply resolve_just|solve_typing]).
      cbn [pctx_plug].
      tyseq (apply (type_vplace_slice_unfocus_blk_instr _ _ _ vb (Kb α) PHole (S1 α) (VariableLength vk));
          [done|done|done|right; done|solve_typing]).
      tyapply typed_body_tctx_incl.
      { apply (tctx_incl_frame_r +[_] +[]). apply tctx_drop_vplace_uniq; [solve_typing|done|done]. }
      ty_jump_ret.
    }
    intros post [b [i [k []]]] mask π. simpl.
    intros (Hi & Hk & Hspec). rewrite /trans_upper /trans_tail /ret_r /=.
    set ii := match eval_path vi with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    set kk := match eval_path vk with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    split; [exact Hi|]. intros Hii m1 Hm1. split; [exact Hk|]. intros Hkk _ fb _ Hfin.
    apply Hspec; [by rewrite Hm1 Hii|].
    destruct b as [[[[[lb [[l0 bs0] ys]] ξb] db] gb] ib]. cbn [uniq_bor_current uniq_bor_set_current] in *.
    rewrite uniq_bor_future_eq in Hfin. rewrite (uniq_prvar_app_irrel (𝔄:=boxₛ (sliceₛ Pₛ)) _ ((l0, bs0), ys)) in Hfin.
    rewrite uniq_bor_future_eq Hfin /=.
    destruct (lookup_lt_is_Some_2 ys (Z.to_nat k) Hk) as [p Hp].
    rewrite /incr_at Hp Hkk (nth_lookup_Some _ _ _ _ Hp) nth_list_insert; [|done].
    rewrite list_insert_insert. destruct p as [p0 [p1 []]]. cbn [phd ptl].
    rewrite /vals -list_fmap_compose fmap_imap imap_fmap. apply imap_ext=> j x Hx.
    have Hpa : ∀ n, false :: false :: false :: replicate n true ++ [false] = [false; false] ++ fcode n ++ [false]
      by done.
    rewrite !Hpa /blk_rfn blk_lookup_opt_col_filter.
    case_decide as Hc; rewrite col_path_elem in Hc.
    - simpl. rewrite decide_False; [|intros ->; apply Hc; by rewrite Hii].
      destruct x as [[[xl xb] x0] [x1 []]]. simpl. done.
    - have -> : j = ii by destruct (decide (j = ii)); [|exfalso; apply Hc; congruence].
      rewrite /= decide_True // decide_True //.
      destruct m1 as [[[[[l1 y1] ζi] d1] g1] idx1]. rewrite uniq_bor_future_eq.
      destruct x as [[[xl xb] x0] [x1 []]]. simpl. by rewrite (uniq_prvar_app_irrel (𝔄:=u64ₛ) x0 y1).
  Qed.
End slice_box.
