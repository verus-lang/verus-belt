From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int bool value_ctx own slice uniq_bor place_resolve
  place_read place_write.
From lrust.typing Require Import uniq_util tyapply place_fat place_proj_cases place_puniq
  slice_uniq_place slice_elem_place slice_focus_place slice_absorb_place slice_absorb_dep slice_box_place slice_unblock_box slice_absorb_dep_box slice_share_place minirust_ops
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

[set_box] borrows the pointee of the box [a[i].0] at a local lifetime and writes through the
borrow; at the end of the lifetime the column is unblocked through the boxes
([unblock_tctx_vplace_slice_col_cpos]: the pointee of the box of every element is given back,
the bytes written into the box of the element [i]), the boxes and the elements are folded, and
[a] is returned.

[set_box2] is [set_box] for [b: &mut Box<[(Box<u64>, u64)]>]: the slice place is the pointee of
the box below the borrow, in [Owned] mode, and the column is unblocked through the boxes there
([unblock_tctx_vplace_slice_col_cpos_own]: the bytes of the slice do not change); the boxes, the
elements and the box [*b] are folded, and [b] is returned.

[get_whole_box] borrows the whole box [a[i].0] (design b1b): no rule for boxes is needed; since
[Box<u64>] is not prophecy-independent ([syn_pindep]), the absorb is that of decision 1
([type_vplace_slice_absorb_dep_instr]: the boxes of the other elements refined by fresh variables,
resolved to their current values).

[read_box] shares the pointee of the box [a[i].0] at the lifetime of [a] and reads it: the
share-absorb at the column position below the box ([type_vplace_slice_share_absorb_instr] at
[pctx_cpos]); [a] is given up with its shared column.

[get_set_box] shares the pointee of the box [a[i].0] at a local lifetime and reads it; at the end
of the lifetime the column is unblocked through the boxes ([unblock_tctx_vplace_slice_comp], with
[scunblk_slice] and [cunblk_own]), and the pointee of the box of the element [j] is written.

[pick_box] borrows [*v[i].0] on one path and [v[j].1] on the other, and joins the paths at one
continuation: on each path the other column is frozen ([type_vplace_slice_freeze_instr]), on the
second path at the column position below the boxes ([pctx_cpos]), so that both paths reach one
place type with both columns blocked.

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
          [by left|done|done|done|by intros; left|solve_typing]).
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

  (** ** The column unblocked through the boxes: [set_box] *)

  Local Lemma zip_with_fmap_imap {A B C D} (f: A → B → C) (h: C → D) (g: nat → A → D)
      (xs: list A) (zs: list B) :
    length zs = length xs → (∀ j x z, xs !! j = Some x → zs !! j = Some z → h (f x z) = g j x) →
    h <$> zip_with f xs zs = imap g xs.
  Proof.
    intros Hl H. apply list_eq=> j. rewrite list_lookup_fmap lookup_zip_with list_lookup_imap.
    destruct (xs !! j) as [x|] eqn:Hx; simpl; [|done].
    destruct (zs !! j) as [z|] eqn:Hz; simpl.
    - f_equal. by apply H.
    - exfalso. apply lookup_ge_None in Hz. apply lookup_lt_Some in Hx. lia.
  Qed.

  (*
  ```
  fn set_box<'a>(a: &'a mut [(Box<u64>, u64)], i: usize, v: u64) -> &'a mut [(Box<u64>, u64)] {
      { let r = &mut *a[i].0; *r = v; }
      a
  }
  ```
  (The lifetime of [r] ends inside the function; then [a] is used again: its referent is given
  back to the caller.)
  *)
  Definition set_box : expr := (
    Skip;;                                                           (* a as a place *)
    Seq Skip Skip;;                                                  (* the elements of *a unfolded *)
    Seq Skip Skip;;                                                  (* the boxes a[_].0 unfolded *)
    Seq Skip Skip;;                                                  (* focus on a[i] *)
    Newlft;;                                                         (* β *)
    let: "r" := &ᵘ (pe_ptr (fstb "a" "i")) in                        (* &mut *a[i].0, at β *)
    Seq Skip Skip;;                                                  (* absorb *)
    Skip;;                                                           (* r as a place *)
    pe_addr ((PEVal "r") .*{u64ₛ}) <-{MInt u64} "v";;                (* *r = v *)
    Skip;;                                                           (* drop r *)
    Endlft;;                                                         (* end β: unblock the column *.0 *)
    Seq Skip Skip;;                                                  (* the boxes folded *)
    Seq Skip Skip;;                                                  (* the elements folded *)
    Skip;;                                                           (* a as a borrow *)
    jump: "return" ["a"])%E.

  Definition ret_a : predl_trans' [uniq_borₛ (sliceₛ Pₛ)] (uniq_borₛ (sliceₛ Pₛ)) := λ post '-[a], post a.

  (** RustHorn's specification on the values as Rust sees them: the returned borrow has the
      current value of [a] with the pointee of the box of the element [i] at [v], and the final
      value of [a]. *)
  Definition set_box_spec : predl_trans' [uniq_borₛ (sliceₛ Pₛ); intₛ usize; u64ₛ] (uniq_borₛ (sliceₛ Pₛ)) :=
    λ post '-[a; i; v], λ mask π, (Z.to_nat i < length (uniq_bor_current a))%nat ∧
      ∀ a': ~~ (uniq_borₛ (sliceₛ Pₛ)),
        vals (uniq_bor_current a') = imap (λ j (x: Z * Z), if decide (j = Z.to_nat i)
          then (v, x.2) else x) (vals (uniq_bor_current a)) →
        uniq_bor_future a π = uniq_bor_future a' π →
        post a' mask π.

  Lemma set_box_type ϝ α (kr va vi vv: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [kr ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} (slice_ty Pt)] } ret_a]
        +[va ◁ᵥ &uniq{α} (slice_ty Pt); vi ◁ᵥ int_ty usize; vv ◁ᵥ u64t]
        (subst "return" kr (subst "a" va (subst "i" vi (subst "v" vv set_box)))) set_box_spec.
  Proof.
    rewrite /set_box. pe_simpl_subst.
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
      tyapply (type_newlft [α]). iIntros (β).
      (* &mut *a[i].0, at β; the element i absorbed below the box *)
      tylet (rewrite -(Kel_uniq_vptr α); apply (type_borrow_place_instr _ _ _ va (PUniq α (Kel vi)) β u64t);
          [done|solve_typing|simpl; solve_typing..]).
      iIntros (vr); pe_simpl_subst.
      cbn [pctx_plug].
      tyseq (apply (type_vplace_slice_absorb_instr _ _ _ va (PUniq α PHole) Kb0 u64t β (VariableLength vi));
          [done|done|done|done|left; by eexists|solve_typing]).
      (* r as a place, *r = v, r as a borrow, r dropped *)
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vr β u64t). }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vr vv (PUniq β PHole) (OfTy u64t) u64t);
          [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_vplace_to_uniq. }
      tyapply type_seq.
      { apply (type_resolve_val_instr vr (&uniq{β} u64t)). apply uniq_bor.uniq_resolve. solve_typing. }
      { solve_typing. } { reflexivity. }
      (* end β: unblock the column *.0 through the boxes *)
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { simpl. eapply unblock_tctx_impl; last first.
        { apply (unblock_tctx_vplace_slice_col_cpos _ (PUniq α PHole) Kb0 u64t β);
            [done|done|by eexists|solve_typing|]. apply unblock_tctx_nil. }
        intros π xl xl' H. exact H. }
      (* the boxes and the elements folded; a as a borrow *)
      tyseq (apply (type_vplace_slice_fold_own_at_instr _ _ _ va (ty_bsize u64t) Kf0 (PUniq α PHole) u64t);
          [done|done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_fold_struct_instr _ _ _ va PL (PUniq α PHole)
          (+[bxt; u64t] : typel Pl)); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_to_uniq_instr _ _ _ va α Pt); solve_typing).
      ty_jump_ret.
    }
    intros post [a [i [v []]]] mask π. simpl.
    rewrite /trans_upper /trans_tail /ret_a /=.
    destruct a as [[[[[la xsa] ξa] da] ga] idxa]. cbn [uniq_bor_current] in *.
    intros [Hi Hspec]. split; [exact Hi|].
    set kk := match eval_path vi with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    intros Hk m1 Hm1 _ fb _ d g idx Hres [x' []] (Hζ & (zs & Hl & Hx' & Hz) & _) d0 g0 idx0.
    destruct m1 as [[[[[l1 y1] ζ1] d1] g1] idx1]. cbn [uniq_bor_ξi uniq_bor_current] in *.
    (* r was resolved: its final value is v. *)
    have Hres' : (π (uniq_prvar (𝔄:=u64ₛ) v ζ1)).1 = v := Hres.
    destruct x' as [[[[[[l' xs'] ξ'] d'] g'] idx'] ζm']. simpl in Hx'. injection Hx' as -> -> -> -> -> ->.
    apply Hspec.
    - rewrite /vals imap_fmap. apply zip_with_fmap_imap; [done|]. intros j y z Hy Hzj.
      have Hzv := Hz j y z Hy Hzj. destruct y as [[[yl yb] y0] [y1' []]].
      have Hpa : ∀ n, false :: false :: false :: replicate n true ++ [] = [false; false] ++ fcode n ++ [] by done.
      rewrite !Hpa /blk_rfn blk_lookup_opt_col_filter in Hzv.
      case_decide as Hc; rewrite col_path_elem in Hc.
      + simpl. rewrite decide_False; [|intros ->; apply Hc; by rewrite Hk]. simpl in Hzv. by rewrite Hzv.
      + have Hj : j = kk by destruct (decide (j = kk)); [|exfalso; apply Hc; congruence].
        subst j. simpl. rewrite decide_True; [|by rewrite Hk].
        cbn [blk_lookup_opt] in Hzv. rewrite decide_True // in Hzv. simpl in Hzv.
        rewrite Hzv (uniq_prvar_app_irrel (𝔄:=u64ₛ) y0 v) Hres'. done.
    - rewrite !uniq_bor_future_eq. apply (uniq_prvar_app_irrel (𝔄:=sliceₛ Pₛ)).
  Qed.

  (** ** The column unblocked through the boxes in [Owned] mode: [set_box2] *)

  (*
  ```
  fn set_box2<'a>(b: &'a mut Box<[(Box<u64>, u64)]>, i: usize, v: u64) -> &'a mut Box<[(Box<u64>, u64)]> {
      { let r = &mut *b[i].0; *r = v; }
      b
  }
  ```
  *)
  Definition set_box2 : expr := (
    Skip;;                                                           (* b as a place *)
    Seq Skip Skip;;                                                  (* the box *b unfolded *)
    Seq Skip Skip;;                                                  (* its pointee as a slice place *)
    Seq Skip Skip;;                                                  (* the elements unfolded *)
    Seq Skip Skip;;                                                  (* the boxes b[_].0 unfolded *)
    Seq Skip Skip;;                                                  (* focus on b[i] *)
    Newlft;;                                                         (* β *)
    let: "r" := &ᵘ (pe_ptr (fstbb "b" "i")) in                       (* &mut *b[i].0, at β *)
    Seq Skip Skip;;                                                  (* absorb *)
    Skip;;                                                           (* r as a place *)
    pe_addr ((PEVal "r") .*{u64ₛ}) <-{MInt u64} "v";;                (* *r = v *)
    Skip;;                                                           (* drop r *)
    Endlft;;                                                         (* end β: unblock the column *.0 *)
    Seq Skip Skip;;                                                  (* the boxes folded *)
    Seq Skip Skip;;                                                  (* the elements folded *)
    Seq Skip Skip;;                                                  (* the pointee as a slice *)
    Seq Skip Skip;;                                                  (* the box folded *)
    jump: "return" ["b"])%E.

  Definition ret_b : predl_trans' [uniq_borₛ (boxₛ (sliceₛ Pₛ))] (uniq_borₛ (boxₛ (sliceₛ Pₛ))) :=
    λ post '-[b], post b.

  (** RustHorn's specification on the values as Rust sees them: the returned borrow has the
      current value of [b] with the pointee of the box of the element [i] at [v], and the final
      value of [b]. *)
  Definition set_box2_spec :
      predl_trans' [uniq_borₛ (boxₛ (sliceₛ Pₛ)); intₛ usize; u64ₛ] (uniq_borₛ (boxₛ (sliceₛ Pₛ))) :=
    λ post '-[b; i; v], λ mask π, (Z.to_nat i < length (uniq_bor_current b).2)%nat ∧
      ∀ b': ~~ (uniq_borₛ (boxₛ (sliceₛ Pₛ))),
        vals (uniq_bor_current b').2 = imap (λ j (x: Z * Z), if decide (j = Z.to_nat i)
          then (v, x.2) else x) (vals (uniq_bor_current b).2) →
        uniq_bor_future b π = uniq_bor_future b' π →
        post b' mask π.

  Lemma set_box2_type ϝ α (kr vb vi vv: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [kr ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} (own_slice Pt)] } ret_b]
        +[vb ◁ᵥ &uniq{α} (own_slice Pt); vi ◁ᵥ int_ty usize; vv ◁ᵥ u64t]
        (subst "return" kr (subst "b" vb (subst "i" vi (subst "v" vv set_box2)))) set_box2_spec.
  Proof.
    rewrite /set_box2. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      (* b as a place; the box unfolded; its pointee as a slice place; the elements unfolded; the
         boxes of the column .0 unfolded; the element i focused *)
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vb α (own_slice Pt)). }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_unfold_vplace_own_any_instr _ _ _ vb (PUniq α PHole) 0 (slice_ty Pt));
          [by right|solve_typing]).
      tyseq (apply (type_vplace_ofty_to_slice_instr _ _ _ vb (Kb α) Pt); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_unfold_struct_instr _ _ _ vb PL (Kb α)
          (+[bxt; u64t] : typel Pl)); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_unfold_own_at_instr _ _ _ vb (ty_bsize u64t) Kf0 (Kb α) u64t);
          [by left|done|done|done|by intros; left|solve_typing]).
      tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ vb (Kb α) PHole P1 vi);
          [done|done|by intros|done|done|done|solve_typing]).
      cbn [pctx_plug].
      tyapply (type_newlft [α]). iIntros (β).
      (* &mut *b[i].0, at β; the element i absorbed below the box, in Owned mode *)
      tylet (rewrite -(Kel_box_vptr α vb vi);
        apply (type_borrow_place_instr _ _ _ vb (PUniq α (POwn 0 (Kel vi))) β u64t);
          [done|solve_typing|simpl; solve_typing..]).
      iIntros (vr); pe_simpl_subst.
      cbn [pctx_plug].
      tyseq (apply (type_vplace_slice_absorb_instr _ _ _ vb (Kb α) Kb0 u64t β (VariableLength vi));
          [done|done|done|done|right; done|solve_typing]).
      (* r as a place, *r = v, r as a borrow, r dropped *)
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vr β u64t). }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vr vv (PUniq β PHole) (OfTy u64t) u64t);
          [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_vplace_to_uniq. }
      tyapply type_seq.
      { apply (type_resolve_val_instr vr (&uniq{β} u64t)). apply uniq_bor.uniq_resolve. solve_typing. }
      { solve_typing. } { reflexivity. }
      (* end β: unblock the column *.0 through the boxes, in Owned mode *)
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { simpl. eapply unblock_tctx_impl; last first.
        { apply (unblock_tctx_vplace_slice_col_cpos_own _ (Kb α) Kb0 u64t β);
            [done|done|done|done|solve_typing|]. apply unblock_tctx_nil. }
        intros π xl xl' H. exact H. }
      (* the boxes and the elements folded; the pointee as a slice; the box folded; b as a borrow *)
      tyseq (apply (type_vplace_slice_fold_own_at_instr _ _ _ vb (ty_bsize u64t) Kf0 (Kb α) u64t);
          [done|done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_fold_struct_instr _ _ _ vb PL (Kb α)
          (+[bxt; u64t] : typel Pl)); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_to_ofty_instr _ _ _ vb (Kb α) Pt); [done|solve_typing]).
      tyapply type_seq.
      { apply (type_fold_vplace_own_any_instr _ _ _ vb (PUniq α PHole) 0 (slice_ty Pt)).
        solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl.
      { apply tctx_vplace_to_uniq. }
      ty_jump_ret.
    }
    intros post [b [i [v []]]] mask π. simpl.
    rewrite /trans_upper /trans_tail /ret_b /=.
    intros [Hi Hspec]. split; [exact Hi|].
    set kk := match eval_path vi with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    intros Hk m1 Hm1 _ fb _ d g idx Hres [x' []] (Hζ & (zs & Hl & Hx' & Hz) & _) d0 g0 idx0.
    destruct m1 as [[[[[l1 y1] ζ1] d1] g1] idx1]. cbn [uniq_bor_ξi uniq_bor_current] in *.
    (* r was resolved: its final value is v. *)
    have Hres' : (π (uniq_prvar (𝔄:=u64ₛ) v ζ1)).1 = v := Hres.
    destruct b as [[[[[lb [[l0 bs0] ys]] ξb] db] gb] idxb]. cbn [uniq_bor_current] in *.
    destruct x' as [b' ζm']. simpl in Hx'. subst b'.
    apply Hspec.
    - rewrite /vals imap_fmap. apply zip_with_fmap_imap; [done|]. intros j y z Hy Hzj.
      have Hzv := Hz j y z Hy Hzj. destruct y as [[[yl yb] y0] [y1' []]].
      have Hpa : ∀ n, false :: false :: false :: replicate n true ++ [false] = [false; false] ++ fcode n ++ [false]
        by done.
      rewrite !Hpa /blk_rfn blk_lookup_opt_col_filter in Hzv.
      case_decide as Hc; rewrite col_path_elem in Hc.
      + simpl. rewrite decide_False; [|intros ->; apply Hc; by rewrite Hk]. simpl in Hzv. by rewrite Hzv.
      + have Hj : j = kk by destruct (decide (j = kk)); [|exfalso; apply Hc; congruence].
        subst j. simpl. rewrite decide_True; [|by rewrite Hk].
        cbn [blk_lookup_opt] in Hzv. rewrite decide_True // in Hzv. simpl in Hzv.
        rewrite Hzv (uniq_prvar_app_irrel (𝔄:=u64ₛ) y0 v) Hres'. done.
    - rewrite !uniq_bor_future_eq. apply (uniq_prvar_app_irrel (𝔄:=boxₛ (sliceₛ Pₛ))).
  Qed.

  (** ** The whole box of an element borrowed: [get_whole_box] *)

  (** The field [.0] of the focused element [i]. *)
  Notation Kelf vi := (PSliceAt P0 (VariableLength (of_val vi)) dflt Kf0).
  (** The place [a[i].0] of the referent of the pointer [a]. *)
  Notation fst0 a i := ((PEIndex (VariableLength i) (syn_bsize Pₛ) ((PEVal a) .*{sliceₛ Pₛ}))
    .[struct_offset PL Pl 0]).

  Lemma Kelf_uniq_vptr α (va vi: val) : pctx_vptr (PUniq α (Kelf vi)) va = pe_ptr (fst0 va vi).
  Proof. done. Qed.

  (*
  ```
  fn get_whole_box<'a>(a: &'a mut [(Box<u64>, u64)], i: usize) -> &'a mut Box<u64> {
      &mut a[i].0
  }
  ```
  *)
  Definition get_whole_box : expr := (
    Skip;;                                                           (* a as a place *)
    Seq Skip Skip;;                                                  (* the elements of *a unfolded *)
    Seq Skip Skip;;                                                  (* focus on a[i] *)
    let: "r" := &ᵘ (pe_ptr (fst0 "a" "i")) in                        (* &mut a[i].0 *)
    Seq Skip Skip;;                                                  (* absorb *)
    jump: "return" ["r"])%E.

  Definition ret_rb : predl_trans' [uniq_borₛ bxₛ] (uniq_borₛ bxₛ) := λ post '-[r], post r.

  (** RustHorn's specification: the result is a borrow of the box of the element [i]; the final
      value of the slice is its current value with that box at the final value of the result. *)
  Definition get_whole_box_spec : predl_trans' [uniq_borₛ (sliceₛ Pₛ); intₛ usize] (uniq_borₛ bxₛ) :=
    λ post '-[a; i], λ mask π, (Z.to_nat i < length (uniq_bor_current a))%nat ∧
      ∀ r: ~~ (uniq_borₛ bxₛ),
        uniq_bor_current r = phd (nth (Z.to_nat i) (uniq_bor_current a) dflt) →
        uniq_bor_future a π = imap (λ j (x: ~~ Pₛ), if decide (j = Z.to_nat i)
          then -[uniq_bor_future r π; phd (ptl x)] else vπ x π) (uniq_bor_current a) →
        post r mask π.

  Lemma get_whole_box_type ϝ α (kr va vi: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [kr ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} bxt] } ret_rb]
        +[va ◁ᵥ &uniq{α} (slice_ty Pt); vi ◁ᵥ int_ty usize]
        (subst "return" kr (subst "a" va (subst "i" vi get_whole_box))) get_whole_box_spec.
  Proof.
    rewrite /get_whole_box. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_slice_to_vplace_instr _ _ _ va α Pt). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_vplace_slice_unfold_struct_instr _ _ _ va PL (PUniq α PHole)
          (+[bxt; u64t] : typel Pl)); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ va (PUniq α PHole) PHole P0 vi);
          [done|done|by intros|done|done|done|solve_typing]).
      cbn [pctx_plug].
      (* &mut a[i].0: the whole box; [Box<u64>] is not prophecy-independent, so the absorb is
         the one of decision 1 (the other boxes refined by fresh resolved variables) *)
      tylet (rewrite -(Kelf_uniq_vptr α va vi);
        apply (type_borrow_place_instr _ _ _ va (PUniq α (Kelf vi)) α bxt);
          [done|solve_typing|simpl; solve_typing..]).
      iIntros (vr); pe_simpl_subst.
      cbn [pctx_plug].
      tyseq (apply (type_vplace_slice_absorb_dep_instr _ _ _ va (PUniq α PHole) Kf0 bxt α (VariableLength vi));
          [done|done|done|by eexists|solve_typing]).
      tyapply typed_body_tctx_incl.
      { apply (tctx_incl_frame_r +[_] +[]). apply tctx_drop_vplace_uniq; [solve_typing|done|done]. }
      ty_jump_ret.
    }
    intros post [a [i []]] mask π. simpl.
    intros [Hi Hspec]. rewrite /trans_upper /trans_tail /ret_rb /=.
    set kk := match eval_path vi with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    split; [exact Hi|]. intros Hk m1 Hm1 ξs Hξl Hobs Hfin.
    apply Hspec; [by rewrite Hm1 Hk|]. rewrite Hfin.
    rewrite fmap_imap. apply imap_ext=> j x Hx.
    have Hp : ∀ n, false :: false :: replicate n true ++ [] = [false] ++ fcode n ++ [] by done.
    rewrite !Hp. destruct (decide (j = kk)) as [->|Hj].
    - rewrite decide_True; [|done]. rewrite /blk_rfn blk_lookup_opt_col_entries_out; last first.
      { rewrite col_path_elem. by intros ?. }
      rewrite /= decide_True //.
      destruct m1 as [[[[[l1 y1] ζi] d1] g1] idx1]. rewrite uniq_bor_future_eq.
      destruct x as [x0 [x1 []]]. simpl. by rewrite (uniq_prvar_app_irrel (𝔄:=bxₛ) x0 y1).
    - rewrite decide_False; [|by rewrite -Hk].
      have [ξ Hξ] : is_Some (ξs !! j).
      { apply lookup_lt_is_Some_2. rewrite Hξl. by eapply lookup_lt_Some. }
      rewrite /blk_rfn (blk_lookup_opt_col_entries_in _ _ _ _ _ j ξ) //.
      have Hπ := Hobs j x Hj Hx. rewrite (list_lookup_total_correct _ _ _ Hξ) in Hπ.
      destruct x as [x0 [x1 []]]. simpl in *. by rewrite Hπ.
  Qed.

  (** ** The pointee of the box of an element shared: [read_box] *)

  (*
  ```
  fn read_box(a: &mut [(Box<u64>, u64)], i: usize) -> u64 {
      let x = &*a[i].0;
      *x
  }
  ```
  *)
  Definition read_box : expr := (
    Skip;;                                                           (* a as a place *)
    Seq Skip Skip;;                                                  (* the elements of *a unfolded *)
    Seq Skip Skip;;                                                  (* the boxes a[_].0 unfolded *)
    Seq Skip Skip;;                                                  (* focus on a[i] *)
    let: "x" := &ˢ (pe_ptr (fstb "a" "i")) in                        (* &*a[i].0 *)
    Seq Skip Skip;;                                                  (* share-absorb *)
    let: "r" := !ᶜ{MInt u64} "x" in                                  (* *x *)
    jump: "return" ["r"])%E.

  Definition ret_v : predl_trans' [u64ₛ] u64ₛ := λ post '-[r], post r.

  (** RustHorn's specification: the result is the pointee of the box of the element [i], and
      the final value of the slice is its current value. *)
  Definition read_box_spec : predl_trans' [uniq_borₛ (sliceₛ Pₛ); intₛ usize] u64ₛ :=
    λ post '-[a; i], λ mask π, (Z.to_nat i < length (uniq_bor_current a))%nat ∧
      (vals (uniq_bor_future a π) = vals (uniq_bor_current a) →
        post (phd (nth (Z.to_nat i) (uniq_bor_current a) dflt)).2 mask π).

  Lemma read_box_type ϝ α (kr va vi: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [kr ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ u64t] } ret_v]
        +[va ◁ᵥ &uniq{α} (slice_ty Pt); vi ◁ᵥ int_ty usize]
        (subst "return" kr (subst "a" va (subst "i" vi read_box))) read_box_spec.
  Proof.
    rewrite /read_box. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_slice_to_vplace_instr _ _ _ va α Pt). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_vplace_slice_unfold_struct_instr _ _ _ va PL (PUniq α PHole)
          (+[bxt; u64t] : typel Pl)); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_unfold_own_at_instr _ _ _ va (ty_bsize u64t) Kf0 (PUniq α PHole) u64t);
          [by left|done|done|done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ va (PUniq α PHole) PHole P1 vi);
          [done|done|by intros|done|done|done|solve_typing]).
      cbn [pctx_plug].
      (* &*a[i].0, at α; the element i absorbed: the column *.0 shared below the boxes *)
      tylet (rewrite -(Kel_uniq_vptr α); eapply (type_share_place_instr _ _ _ va (PUniq α (Kel vi)) α
          (OfTy u64t) u64t); [done|apply lty_sleaf_ofty; solve_typing|simpl; solve_typing..]).
      iIntros (vx); pe_simpl_subst.
      cbn [pctx_plug].
      tyseq (apply (type_vplace_slice_share_absorb_instr _ _ _ va (PUniq α PHole) Kb0 u64t α
          (VariableLength vi)); [done|done|done|left; by eexists|solve_typing..]).
      (* *x *)
      tylet (apply (type_load_shr_ty_copy_instr α u64t); [apply _|solve_typing|solve_typing]).
      iIntros (vr); pe_simpl_subst.
      (* a and x given up, r returned *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_; _]). apply (tctx_incl_frame_r +[_] +[]).
        apply tctx_drop_vplace_uniq; [solve_typing|done|done]. }
      tyapply typed_body_tctx_incl.
      { apply tctx_incl_resolve_head. }
      ty_jump_ret.
    }
    intros post [a [i []]] mask π. simpl.
    intros (Hi & Hspec). rewrite /trans_upper /trans_tail /ret_v /=.
    split; [exact Hi|]. intros Hii. rewrite /trans_lower /=. intros Hfin.
    destruct a as [[[[[la ys] ξa] da] ga] ia]. cbn [uniq_bor_current uniq_bor_set_current] in *.
    rewrite uniq_bor_future_eq in Hfin. rewrite (uniq_prvar_app_irrel _ ys) in Hfin.
    rewrite Hii. apply Hspec. rewrite uniq_bor_future_eq Hfin.
    rewrite /vals -list_fmap_compose fmap_imap. apply list_eq=> n.
    rewrite list_lookup_fmap list_lookup_imap.
    by destruct (ys !! n) as [[[[xl xb] x0] [x1 []]]|].
  Qed.
  (** ** A shared column below the boxes at a local lifetime, unblocked at its end: [get_set_box] *)

  Lemma Kel_uniq_vexpr α (va vi: val) : pctx_vexpr (PUniq α (Kel vi)) va = pe_addr (fstb va vi).
  Proof. done. Qed.

  (*
  ```
  fn get_set_box(a: &mut [(Box<u64>, u64)], i: usize, j: usize) -> u64 {
      let y = { let x = &*a[i].0; *x };   // the shared borrow, at a local lifetime 'β
      *a[j].0 = y;                        // after 'β: the pointees are not shared any more
      y
  }
  ```
  *)
  Definition get_set_box : expr := (
    Skip;;                                                           (* a as a place *)
    Seq Skip Skip;;                                                  (* the elements of *a unfolded *)
    Seq Skip Skip;;                                                  (* the boxes a[_].0 unfolded *)
    Seq Skip Skip;;                                                  (* focus on a[i] *)
    Newlft;;                                                         (* β *)
    let: "x" := &ˢ (pe_ptr (fstb "a" "i")) in                        (* &*a[i].0, at β *)
    Seq Skip Skip;;                                                  (* share-absorb *)
    let: "y" := !ᶜ{MInt u64} "x" in                                  (* *x *)
    Endlft;;                                                         (* end β: unblock the column *)
    Seq Skip Skip;;                                                  (* focus on a[j] *)
    pe_addr (fstb "a" "j") <-{MInt u64} "y";;                        (* *a[j].0 = y *)
    Seq Skip Skip;;                                                  (* unfocus *)
    jump: "return" ["y"])%E.

  (** RustHorn's specification: both indices in bounds; the result is the pointee of the box of
      the element [i], and the final value of the slice, as Rust sees it, is the current one with
      the pointee of the box of the element [j] set to it. *)
  Definition get_set_box_spec : predl_trans' [uniq_borₛ (sliceₛ Pₛ); intₛ usize; intₛ usize] u64ₛ :=
    λ post '-[a; i; j], λ mask π, (Z.to_nat i < length (uniq_bor_current a))%nat ∧
      (Z.to_nat j < length (uniq_bor_current a))%nat ∧
      (vals (uniq_bor_future a π) = <[Z.to_nat j := ((phd (nth (Z.to_nat i) (uniq_bor_current a) dflt)).2,
          phd (ptl (nth (Z.to_nat j) (uniq_bor_current a) dflt)))]> (vals (uniq_bor_current a)) →
        post (phd (nth (Z.to_nat i) (uniq_bor_current a) dflt)).2 mask π).

  Lemma get_set_box_type ϝ α (kr va vi vj: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [kr ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ u64t] } ret_v]
        +[va ◁ᵥ &uniq{α} (slice_ty Pt); vi ◁ᵥ int_ty usize; vj ◁ᵥ int_ty usize]
        (subst "return" kr (subst "a" va (subst "i" vi (subst "j" vj get_set_box)))) get_set_box_spec.
  Proof.
    rewrite /get_set_box. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_slice_to_vplace_instr _ _ _ va α Pt). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_vplace_slice_unfold_struct_instr _ _ _ va PL (PUniq α PHole)
          (+[bxt; u64t] : typel Pl)); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_unfold_own_at_instr _ _ _ va (ty_bsize u64t) Kf0 (PUniq α PHole) u64t);
          [by left|done|done|done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ va (PUniq α PHole) PHole P1 vi);
          [done|done|by intros|done|done|done|solve_typing]).
      cbn [pctx_plug].
      tyapply (type_newlft [α]). iIntros (β).
      (* &*a[i].0, at β; the element i absorbed: the column *.0 shared at β below the boxes *)
      tylet (rewrite -(Kel_uniq_vptr α); eapply (type_share_place_instr _ _ _ va (PUniq α (Kel vi)) β
          (OfTy u64t) u64t); [done|apply lty_sleaf_ofty; solve_typing|simpl; solve_typing..]).
      iIntros (vx); pe_simpl_subst.
      cbn [pctx_plug].
      tyseq (apply (type_vplace_slice_share_absorb_instr _ _ _ va (PUniq α PHole) Kb0 u64t β
          (VariableLength vi)); [done|done|done|left; by eexists|solve_typing..]).
      (* *x *)
      tylet (apply (type_load_shr_ty_copy_instr β u64t); [apply _|solve_typing|solve_typing]).
      iIntros (vy); pe_simpl_subst.
      tyapply typed_body_tctx_incl. { apply tctx_incl_resolve_head. }
      (* end β: unblock the column *.0 through the boxes *)
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { simpl. eapply unblock_tctx_impl; last first.
        { apply unblock_tctx_cons_just.
          apply (unblock_tctx_vplace_slice_comp _ β (PUniq α PHole)
            (SliceLty (pctx_plug Kb0 (ShrBlocked (OfTy u64t) β))) (SliceLty P1)).
          - apply scunblk_slice; [done|done|]. cbn [pctx_plug]. apply cunblk_struct.
            apply cunblks_cons; [apply cunblk_own; by apply cunblk_shr|].
            apply cunblks_cons; [by apply cunblk_leaf|]. apply cunblks_nil.
          - done.
          - done.
          - cbn. lia.
          - solve_typing.
          - apply unblock_tctx_just. }
        intros π xl xl' H. exact H. }
      (* *a[j].0 = y *)
      tyapply typed_body_tctx_incl. { apply (copy_val_tctx_incl u64t). }
      tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ va (PUniq α PHole) PHole P1 vj);
          [done|done|by intros|done|done|done|solve_typing]).
      cbn [pctx_plug].
      tyseq (rewrite -(Kel_uniq_vexpr α); eapply (type_write_place_instr _ _ _ va vy (PUniq α (Kel vj))
          (OfTy u64t) u64t); [by apply pctx_wty_same|apply resolve_just|solve_typing]).
      cbn [pctx_plug].
      tyseq (apply (type_vplace_slice_unfocus_instr _ _ _ va (PUniq α PHole) PHole P1 (VariableLength vj));
          [done|done|done|done|solve_typing]).
      (* a given up, y returned *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[]). apply tctx_drop_vplace_uniq; [solve_typing|done|done]. }
      ty_jump_ret.
    }
    intros post [a [i [j []]]] mask π. simpl.
    intros (Hi & Hj & Hspec). rewrite /trans_upper /trans_tail /ret_v /=.
    split; [exact Hi|]. intros Hii [y [w [j' []]]]. cbn. intros (Hy & -> & [= ->]). cbn.
    split; [exact Hj|]. intros Hjj _ fb _ Hfin.
    destruct a as [[[[[la ys] ξa] da] ga] ia]. cbn [uniq_bor_current uniq_bor_set_current] in *.
    rewrite uniq_bor_future_eq in Hfin. rewrite (uniq_prvar_app_irrel _ ys) in Hfin.
    rewrite Hii in Hy. rewrite Hjj in Hfin. subst y.
    destruct (lookup_lt_is_Some_2 ys (Z.to_nat j) Hj) as [p Hp]. destruct p as [[[pl pb] p0] [p1 []]].
    have Hn : nth (Z.to_nat j) ys dflt = -[((pl, pb), p0); p1] by apply nth_lookup_Some.
    rewrite Hn in Hfin Hspec. cbn [phd ptl] in *.
    rewrite nth_list_insert in Hfin; [|exact Hj]. cbn [phd ptl] in Hfin.
    rewrite list_insert_insert in Hfin.
    apply Hspec. rewrite uniq_bor_future_eq Hfin.
    rewrite /vals -list_fmap_compose fmap_imap. apply list_eq=> n.
    rewrite list_lookup_imap.
    destruct (decide (n = Z.to_nat j)) as [->|Hne].
    - rewrite list_lookup_insert; [|exact Hj]. rewrite list_lookup_insert; [done|by rewrite length_fmap].
    - rewrite list_lookup_insert_ne; [|done]. rewrite list_lookup_insert_ne; [|done].
      rewrite list_lookup_fmap. by destruct (ys !! n) as [[[[xl xb] x0] [x1 []]]|].
  Qed.


  (** ** The column freeze below the boxes: [pick_box] *)

  (** The field [.1] of the focused element [j] of the slice place of [P1]. *)
  Notation Kelf1 vj := (PSliceAt P1 (VariableLength (of_val vj)) dflt
    (PField PL +[OwnPtrLty (ty_bsize u64t) (OfTy u64t)] PHole +[])).

  Lemma Kelf1_uniq_vptr α (va vj: val) : pctx_vptr (PUniq α (Kelf1 vj)) va = pe_ptr (snd va vj).
  Proof. done. Qed.

  (** The element place type after the join: both columns blocked, the column [*.0] below the
      box. *)
  Notation S2 α := (StructLty PL +[OwnPtrLty (ty_bsize u64t) (UniqBlocked u64t α); UniqBlocked u64t α]).

  (*
  ```
  fn pick_box<'a>(v: &'a mut [(Box<u64>, u64)], c: bool, i: usize, j: usize) -> &'a mut u64 {
      let r = if c { &mut *v[i].0 } else { &mut v[j].1 };   // join at k
      r
  }
  ```
  *)
  Definition pick_box : expr := (
    Skip;;                                                           (* v as a place *)
    Seq Skip Skip;;                                                  (* the elements of *v unfolded *)
    Seq Skip Skip;;                                                  (* the boxes v[_].0 unfolded *)
    letcont: "k" ["r"] :=
      jump: "return" ["r"] in                                        (* v given up *)
    if: "c" then
      Seq Skip Skip;;                                                (* focus on v[i] *)
      let: "r" := &ᵘ (pe_ptr (fstb "v" "i")) in                      (* &mut *v[i].0 *)
      Seq Skip Skip;;                                                (* absorb *)
      skips 2 (Seq Skip Skip);;                                      (* column .1 frozen *)
      jump: "k" ["r"]
    else
      Seq Skip Skip;;                                                (* focus on v[j] *)
      let: "r" := &ᵘ (pe_ptr (snd "v" "j")) in                       (* &mut v[j].1 *)
      Seq Skip Skip;;                                                (* absorb *)
      skips 2 (Seq Skip Skip);;                                      (* column *.0 frozen, below the boxes *)
      jump: "k" ["r"])%E.

  (** RustHorn's specification on the values as Rust sees them: the index of the path is in
      bounds; the result starts at the chosen place, and the final slice is the current one with
      that place at its final value. *)
  Definition pick_box_spec : predl_trans' [uniq_borₛ (sliceₛ Pₛ); boolₛ; intₛ usize; intₛ usize]
      (uniq_borₛ u64ₛ) :=
    λ post '-[v; c; i; j], λ mask π,
      (if c then (Z.to_nat i < length (uniq_bor_current v))%nat
       else (Z.to_nat j < length (uniq_bor_current v))%nat) ∧
      ∀ r: ~~ (uniq_borₛ u64ₛ),
        (if c then uniq_bor_current r = (phd (nth (Z.to_nat i) (uniq_bor_current v) dflt)).2 ∧
           vals (uniq_bor_future v π) = imap (λ k (x: Z * Z), if decide (k = Z.to_nat i)
             then (uniq_bor_future r π, x.2) else x) (vals (uniq_bor_current v))
         else uniq_bor_current r = phd (ptl (nth (Z.to_nat j) (uniq_bor_current v) dflt)) ∧
           vals (uniq_bor_future v π) = imap (λ k (x: Z * Z), if decide (k = Z.to_nat j)
             then (x.1, uniq_bor_future r π) else x) (vals (uniq_bor_current v))) →
        post r mask π.

  Lemma pick_box_type ϝ α (kr va vc vi vj: val) :
    let I := InvCtx [] ϝ AtomicClosed in
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] I
        [kr ◁cont{[ϝ ⊑ₗ []], I, λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} u64t] } ret_r]
        +[va ◁ᵥ &uniq{α} (slice_ty Pt); vc ◁ᵥ bool_ty; vi ◁ᵥ int_ty usize; vj ◁ᵥ int_ty usize]
        (subst "return" kr (subst "v" va (subst "c" vc (subst "i" vi (subst "j" vj pick_box)))))
        pick_box_spec.
  Proof.
    intros I. rewrite /pick_box. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      (* v as a place; the elements of its referent unfolded; the boxes of the column .0 unfolded *)
      tyapply type_seq. { apply (type_uniq_slice_to_vplace_instr _ _ _ va α Pt). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_vplace_slice_unfold_struct_instr _ _ _ va PL (PUniq α PHole)
          (+[bxt; u64t] : typel Pl)); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_unfold_own_at_instr _ _ _ va (ty_bsize u64t) Kf0 (PUniq α PHole) u64t);
          [by left|done|done|done|done|solve_typing]).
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
      - (* v[i] focused; &mut *v[i].0 at α; absorbed below the box; the column .1 frozen *)
        tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ va (PUniq α PHole) PHole P1 vi);
            [done|done|by intros|done|done|done|solve_typing]).
        cbn [pctx_plug].
        tylet (rewrite -(Kel_uniq_vptr α); apply (type_borrow_place_instr _ _ _ va (PUniq α (Kel vi)) α u64t);
            [done|solve_typing|simpl; solve_typing..]).
        iIntros (vr); pe_simpl_subst.
        cbn [pctx_plug].
        tyseq (apply (type_vplace_slice_absorb_instr _ _ _ va (PUniq α PHole) Kb0 u64t α (VariableLength vi));
            [done|done|done|done|left; by eexists|solve_typing]).
        tyseq (apply (type_vplace_slice_freeze_instr _ _ _ va (PUniq α PHole)
            (PField PL +[OwnPtrLty (ty_bsize u64t) (UniqBlocked u64t α)] PHole +[]) u64t α);
            [done|done|done|done|left; by eexists|solve_typing|solve_typing]).
        tyexact (type_jump (𝔅l:=[uniq_borₛ u64ₛ; vplaceₛ (uniq_borₛ (sliceₛ Pₛ))]) _ _ _ [# vr]).
        { by apply elem_of_list_here. }
        { solve_typing. }
        { apply resolve_tctx_just. }
        { reflexivity. }
      - (* v[j] focused; &mut v[j].1 at α; absorbed; the column *.0 frozen below the boxes *)
        tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ va (PUniq α PHole) PHole P1 vj);
            [done|done|by intros|done|done|done|solve_typing]).
        cbn [pctx_plug].
        tylet (rewrite -(Kelf1_uniq_vptr α); apply (type_borrow_place_instr _ _ _ va (PUniq α (Kelf1 vj)) α u64t);
            [done|solve_typing|simpl; solve_typing..]).
        iIntros (vr); pe_simpl_subst.
        cbn [pctx_plug].
        tyseq (apply (type_vplace_slice_absorb_instr _ _ _ va (PUniq α PHole)
            (PField PL +[OwnPtrLty (ty_bsize u64t) (OfTy u64t)] PHole +[]) u64t α (VariableLength vj));
            [done|done|done|done|left; by eexists|solve_typing]).
        tyseq (apply (type_vplace_slice_freeze_instr _ _ _ va (PUniq α PHole)
            (PField PL +[] (POwn (ty_bsize u64t) PHole) +[UniqBlocked u64t α]) u64t α);
            [done|done|done|done|left; by eexists|solve_typing|solve_typing]).
        tyexact (type_jump (𝔅l:=[uniq_borₛ u64ₛ; vplaceₛ (uniq_borₛ (sliceₛ Pₛ))]) _ _ _ [# vr]).
        { by apply elem_of_list_here. }
        { solve_typing. }
        { apply resolve_tctx_just. }
        { reflexivity. }
    }
    intros post [v [c [i [j []]]]] mask π. simpl.
    intros [Hij Hspec]. rewrite /trans_upper /trans_tail /=.
    have Hp0 : ∀ n, false :: false :: false :: replicate n true ++ [] = [false; false] ++ fcode n ++ [] by done.
    have Hp1 : ∀ n, false :: true :: false :: replicate n true ++ [] = [false; true] ++ fcode n ++ [] by done.
    destruct c; simpl.
    - (* the column *.0 borrowed at the element i, the column .1 frozen *)
      set kk := match eval_path vi with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
      split; [exact Hij|]. intros Hk m1 Hm1 Hfin.
      apply Hspec. split; [by rewrite Hm1 Hk|]. rewrite Hfin.
      rewrite /vals -list_fmap_compose fmap_imap imap_fmap. apply imap_ext=> j0 x Hx. unfold compose.
      rewrite !Hp0 !Hp1 /blk_rfn.
      rewrite (blk_lookup_opt_col_filter_out [false; true] [] None _ ([false; true] ++ fcode j0 ++ []));
        [|by apply col_path_elem].
      rewrite (blk_lookup_opt_col_filter_in [false; true] [] None _ ([false; false] ++ fcode j0 ++ []));
        [|intros (j' & _ & Heq); simpl in Heq; congruence].
      rewrite blk_lookup_opt_col_filter.
      case_decide as Hc; rewrite col_path_elem in Hc.
      + rewrite decide_False; [|intros ->; apply Hc; by rewrite Hk]. simpl.
        destruct x as [[[xl xb] x0] [x1 []]]. done.
      + have -> : j0 = kk by destruct (decide (j0 = kk)); [|exfalso; apply Hc; congruence].
        rewrite /= decide_True // decide_True //.
        destruct m1 as [[[[[l1 y1] ζi] d1] g1] idx1]. rewrite uniq_bor_future_eq.
        destruct x as [[[xl xb] x0] [x1 []]]. simpl. by rewrite (uniq_prvar_app_irrel (𝔄:=u64ₛ) x0 y1).
    - (* the column .1 borrowed at the element j, the column *.0 frozen *)
      set kk := match eval_path vj with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
      split; [exact Hij|]. intros Hk m1 Hm1 Hfin.
      apply Hspec. split; [by rewrite Hm1 Hk|]. rewrite Hfin.
      rewrite /vals -list_fmap_compose fmap_imap imap_fmap. apply imap_ext=> j0 x Hx. unfold compose.
      rewrite !Hp0 !Hp1 /blk_rfn.
      rewrite (blk_lookup_opt_col_filter_out [false; false] [] None _ ([false; false] ++ fcode j0 ++ []));
        [|by apply col_path_elem].
      rewrite (blk_lookup_opt_col_filter_in [false; false] [] None _ ([false; true] ++ fcode j0 ++ []));
        [|intros (j' & _ & Heq); simpl in Heq; congruence].
      rewrite blk_lookup_opt_col_filter.
      case_decide as Hc; rewrite col_path_elem in Hc.
      + rewrite decide_False; [|intros ->; apply Hc; by rewrite Hk]. simpl.
        destruct x as [[[xl xb] x0] [x1 []]]. done.
      + have -> : j0 = kk by destruct (decide (j0 = kk)); [|exfalso; apply Hc; congruence].
        rewrite /= decide_True // decide_True //.
        destruct m1 as [[[[[l1 y1] ζi] d1] g1] idx1]. rewrite uniq_bor_future_eq.
        destruct x as [[[xl xb] x0] [x1 []]]. simpl. by rewrite (uniq_prvar_app_irrel (𝔄:=u64ₛ) x1 y1).
  Qed.
End slice_box.

(** * A box of a box inside the elements: the D3 (b) absorb below a box

[get_inner] borrows the pointee [Box<u64>] of the box [a[i].0: Box<Box<u64>>]: the boxes of the
column [.0] are unfolded, and since [Box<u64>] is not prophecy-independent ([syn_pindep]), the
absorb below the box is that of decision 1 ([type_vplace_slice_absorb_dep_instr] at the column
position [Kb0]): the pointee of the box of every other element is refined by a fresh variable,
resolved to its current value.

[get_inner2] is [get_inner] for [b: &mut Box<[(Box<Box<u64>>, u64)]>]: the slice place is the
pointee of the box below the borrow, and the absorb below the box of the column is the one in
[Owned] mode ([type_vplace_slice_absorb_dep_own_instr] at [Kb0]). *)

Section slice_box_box.
  Context `{!typeG Σ}.

  Notation u64t := (int_ty u64).
  Notation u64ₛ := (intₛ u64).
  Notation bxt := (own_ty (ty_bsize u64t) u64t).
  Notation bxₛ := (boxₛ u64ₛ).
  Notation bbt := (own_ty (ty_bsize bxt) bxt).
  Notation bbₛ := (boxₛ bxₛ).
  Local Definition QL := c_layout [syn_mty bbₛ; MInt u64].
  Local Definition Ql := [bbₛ; u64ₛ].
  Local Definition Qt := struct_ty QL +[bbt; u64t].
  Local Definition Qₛ := structₛ QL Ql.
  (** A default value of an element. *)
  Local Definition qdflt : ~~ Qₛ := -[((inhabitant, []), ((inhabitant, []), 0%Z)); 0%Z].

  (** The field [.0] of a pair. *)
  Notation Kf0 := (PField QL +[] PHole +[OfTy u64t]).
  (** The element place type with the outer box of the field [.0] unfolded. *)
  Notation Q1 := (pctx_plug Kf0 (OwnPtrLty (ty_bsize bxt) (OfTy bxt))).
  (** The pointee of the outer box of the field [.0] of a pair. *)
  Notation Kb0 := (PField QL +[] (POwn (ty_bsize bxt) PHole) +[OfTy u64t]).
  (** The pointee of the outer box [.0] of the focused element [i]. *)
  Notation Kel vi := (PSliceAt Q1 (VariableLength (of_val vi)) qdflt Kb0).
  (** The place [*a[i].0] of the referent of the pointer [a]. *)
  Notation fstb a i := ((((PEIndex (VariableLength i) (syn_bsize Qₛ) ((PEVal a) .*{sliceₛ Qₛ}))
    .[struct_offset QL Ql 0]) .*{bxₛ})).

  Lemma Kelq_uniq_vptr α (va vi: val) : pctx_vptr (PUniq α (Kel vi)) va = pe_ptr (fstb va vi).
  Proof. done. Qed.

  (** The values of the pairs [xs] as Rust sees them: the pointee of the inner box and the field
      [.1]. *)
  Local Definition qvals (xs: list (~~ Qₛ)) : list (Z * Z) :=
    (λ x, ((phd x).2.2, phd (ptl x))) <$> xs.

  (*
  ```
  fn get_inner<'a>(a: &'a mut [(Box<Box<u64>>, u64)], i: usize) -> &'a mut Box<u64> {
      &mut *a[i].0
  }
  ```
  *)
  Definition get_inner : expr := (
    Skip;;                                                           (* a as a place *)
    Seq Skip Skip;;                                                  (* the elements of *a unfolded *)
    Seq Skip Skip;;                                                  (* the boxes a[_].0 unfolded *)
    Seq Skip Skip;;                                                  (* focus on a[i] *)
    let: "r" := &ᵘ (pe_ptr (fstb "a" "i")) in                        (* &mut *a[i].0 *)
    Seq Skip Skip;;                                                  (* absorb *)
    jump: "return" ["r"])%E.

  Definition ret_ri : predl_trans' [uniq_borₛ bxₛ] (uniq_borₛ bxₛ) := λ post '-[r], post r.

  (** RustHorn's specification: the result is a borrow of the pointee of the box of the element
      [i]; the final value of the slice, as Rust sees it, is its current value with the pointee
      of that pointee at the final value of the result. *)
  Definition get_inner_spec : predl_trans' [uniq_borₛ (sliceₛ Qₛ); intₛ usize] (uniq_borₛ bxₛ) :=
    λ post '-[a; i], λ mask π, (Z.to_nat i < length (uniq_bor_current a))%nat ∧
      ∀ r: ~~ (uniq_borₛ bxₛ),
        uniq_bor_current r = (phd (nth (Z.to_nat i) (uniq_bor_current a) qdflt)).2 →
        qvals (uniq_bor_future a π) = imap (λ j (v: Z * Z), if decide (j = Z.to_nat i)
          then ((uniq_bor_future r π).2, v.2) else v) (qvals (uniq_bor_current a)) →
        post r mask π.

  Lemma get_inner_type ϝ α (kr va vi: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [kr ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} bxt] } ret_ri]
        +[va ◁ᵥ &uniq{α} (slice_ty Qt); vi ◁ᵥ int_ty usize]
        (subst "return" kr (subst "a" va (subst "i" vi get_inner))) get_inner_spec.
  Proof.
    rewrite /get_inner. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_slice_to_vplace_instr _ _ _ va α Qt). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_vplace_slice_unfold_struct_instr _ _ _ va QL (PUniq α PHole)
          (+[bbt; u64t] : typel Ql)); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_unfold_own_at_instr _ _ _ va (ty_bsize bxt) Kf0 (PUniq α PHole) bxt);
          [by left|done|done|done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ va (PUniq α PHole) PHole Q1 vi);
          [done|done|by intros|done|done|done|solve_typing]).
      cbn [pctx_plug].
      (* &mut *a[i].0, at α *)
      tylet (rewrite -(Kelq_uniq_vptr α); apply (type_borrow_place_instr _ _ _ va (PUniq α (Kel vi)) α bxt);
          [done|solve_typing|simpl; solve_typing..]).
      iIntros (vr); pe_simpl_subst.
      cbn [pctx_plug].
      (* the element i absorbed below the box; [Box<u64>] is not prophecy-independent *)
      tyseq (apply (type_vplace_slice_absorb_dep_instr _ _ _ va (PUniq α PHole) Kb0 bxt α (VariableLength vi));
          [done|done|done|by eexists|solve_typing]).
      tyapply typed_body_tctx_incl.
      { apply (tctx_incl_frame_r +[_] +[]). apply tctx_drop_vplace_uniq; [solve_typing|done|done]. }
      ty_jump_ret.
    }
    intros post [a [i []]] mask π. simpl.
    intros [Hi Hspec]. rewrite /trans_upper /trans_tail /ret_ri /=.
    set kk := match eval_path vi with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    split; [exact Hi|]. intros Hk m1 Hm1 ξs Hξl Hobs Hfin.
    apply Hspec; [by rewrite Hm1 Hk|]. rewrite Hfin.
    rewrite /qvals -list_fmap_compose fmap_imap imap_fmap. apply imap_ext=> j x Hx. unfold compose.
    have Hp : ∀ n, false :: false :: false :: replicate n true ++ [] = [false; false] ++ fcode n ++ [] by done.
    rewrite !Hp. destruct (decide (j = kk)) as [->|Hj].
    - rewrite decide_True; [|done]. rewrite /blk_rfn blk_lookup_opt_col_entries_out; last first.
      { rewrite col_path_elem. by intros ?. }
      cbn [blk_lookup_opt]. rewrite ?decide_True //=.
      destruct m1 as [[[[[l1 y1] ζi] d1] g1] idx1]. rewrite uniq_bor_future_eq.
      destruct x as [[[xl xb] y0] [x1 []]]. simpl. by rewrite (uniq_prvar_app_irrel (𝔄:=bxₛ) y0 y1).
    - rewrite decide_False; [|by rewrite -Hk].
      have [ξ Hξ] : is_Some (ξs !! j).
      { apply lookup_lt_is_Some_2. rewrite Hξl. by eapply lookup_lt_Some. }
      rewrite /blk_rfn (blk_lookup_opt_col_entries_in _ _ _ _ _ j ξ) //.
      have Hπ := Hobs j x Hj Hx. rewrite (list_lookup_total_correct _ _ _ Hξ) in Hπ.
      destruct x as [[[xl xb] [[yl yb] x0]] [x1 []]]. simpl in *. by rewrite Hπ.
  Qed.

  (** ** In [Owned] mode: [get_inner2] *)

  (** The pointee of the box [*b] below the borrow. *)
  Notation Kb α := (PUniq α (POwn 0 PHole)).
  (** The place [*b[i].0] of the pointee of the box of the referent of the pointer [b]. *)
  Notation fstbb b i := ((((PEIndex (VariableLength i) (syn_bsize Qₛ)
    ((PEVal b) .*{boxₛ (sliceₛ Qₛ)} .*{sliceₛ Qₛ})) .[struct_offset QL Ql 0]) .*{bxₛ})).

  Lemma Kelq_box_vptr α (vb vi: val) : pctx_vptr (PUniq α (POwn 0 (Kel vi))) vb = pe_ptr (fstbb vb vi).
  Proof. done. Qed.

  (*
  ```
  fn get_inner2<'a>(b: &'a mut Box<[(Box<Box<u64>>, u64)]>, i: usize) -> &'a mut Box<u64> {
      &mut *b[i].0
  }
  ```
  *)
  Definition get_inner2 : expr := (
    Skip;;                                                           (* b as a place *)
    Seq Skip Skip;;                                                  (* the box *b unfolded *)
    Seq Skip Skip;;                                                  (* its pointee as a slice place *)
    Seq Skip Skip;;                                                  (* the elements unfolded *)
    Seq Skip Skip;;                                                  (* the boxes b[_].0 unfolded *)
    Seq Skip Skip;;                                                  (* focus on b[i] *)
    let: "r" := &ᵘ (pe_ptr (fstbb "b" "i")) in                       (* &mut *b[i].0 *)
    Seq Skip Skip;;                                                  (* absorb *)
    jump: "return" ["r"])%E.

  (** RustHorn's specification, as [get_inner_spec] on the pointee of the box [*b]. *)
  Definition get_inner2_spec :
      predl_trans' [uniq_borₛ (boxₛ (sliceₛ Qₛ)); intₛ usize] (uniq_borₛ bxₛ) :=
    λ post '-[b; i], λ mask π, (Z.to_nat i < length (uniq_bor_current b).2)%nat ∧
      ∀ r: ~~ (uniq_borₛ bxₛ),
        uniq_bor_current r = (phd (nth (Z.to_nat i) (uniq_bor_current b).2 qdflt)).2 →
        qvals (uniq_bor_future b π).2 = imap (λ j (v: Z * Z), if decide (j = Z.to_nat i)
          then ((uniq_bor_future r π).2, v.2) else v) (qvals (uniq_bor_current b).2) →
        post r mask π.

  Lemma get_inner2_type ϝ α (kr vb vi: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [kr ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} bxt] } ret_ri]
        +[vb ◁ᵥ &uniq{α} (own_slice Qt); vi ◁ᵥ int_ty usize]
        (subst "return" kr (subst "b" vb (subst "i" vi get_inner2))) get_inner2_spec.
  Proof.
    rewrite /get_inner2. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vb α (own_slice Qt)). }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_unfold_vplace_own_any_instr _ _ _ vb (PUniq α PHole) 0 (slice_ty Qt));
          [by right|solve_typing]).
      tyseq (apply (type_vplace_ofty_to_slice_instr _ _ _ vb (Kb α) Qt); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_unfold_struct_instr _ _ _ vb QL (Kb α)
          (+[bbt; u64t] : typel Ql)); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_unfold_own_at_instr _ _ _ vb (ty_bsize bxt) Kf0 (Kb α) bxt);
          [by left|done|done|done|by intros; left|solve_typing]).
      tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ vb (Kb α) PHole Q1 vi);
          [done|done|by intros|done|done|done|solve_typing]).
      cbn [pctx_plug].
      (* &mut *b[i].0, at α *)
      tylet (rewrite -(Kelq_box_vptr α vb vi);
        apply (type_borrow_place_instr _ _ _ vb (PUniq α (POwn 0 (Kel vi))) α bxt);
          [done|solve_typing|simpl; solve_typing..]).
      iIntros (vr); pe_simpl_subst.
      cbn [pctx_plug].
      (* the element i absorbed below the box of the column, in [Owned] mode *)
      tyseq (apply (type_vplace_slice_absorb_dep_own_instr _ _ _ vb (Kb α) Kb0 bxt α (VariableLength vi));
          [done|done|done|done|solve_typing|solve_typing]).
      tyapply typed_body_tctx_incl.
      { apply (tctx_incl_frame_r +[_] +[]). apply tctx_drop_vplace_uniq; [solve_typing|done|done]. }
      ty_jump_ret.
    }
    intros post [b [i []]] mask π. simpl.
    intros [Hi Hspec]. rewrite /trans_upper /trans_tail /ret_ri /=.
    set kk := match eval_path vi with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    split; [exact Hi|]. intros Hk m1 Hm1 ξs Hξl Hobs Hfin.
    apply Hspec; [by rewrite Hm1 Hk|]. rewrite Hfin /=.
    rewrite /qvals -list_fmap_compose fmap_imap imap_fmap. apply imap_ext=> j x Hx. unfold compose.
    have Hp : ∀ n, false :: false :: false :: replicate n true ++ [false] = [false; false] ++ fcode n ++ [false]
      by done.
    rewrite !Hp. destruct (decide (j = kk)) as [->|Hj].
    - rewrite decide_True; [|done]. rewrite /blk_rfn blk_lookup_opt_col_entries_out; last first.
      { rewrite col_path_elem. by intros ?. }
      cbn [blk_lookup_opt]. rewrite ?decide_True //=.
      destruct m1 as [[[[[l1 y1] ζi] d1] g1] idx1]. rewrite uniq_bor_future_eq.
      destruct x as [[[xl xb] y0] [x1 []]]. simpl. by rewrite (uniq_prvar_app_irrel (𝔄:=bxₛ) y0 y1).
    - rewrite decide_False; [|by rewrite -Hk].
      have [ξ Hξ] : is_Some (ξs !! j).
      { apply lookup_lt_is_Some_2. rewrite Hξl. by eapply lookup_lt_Some. }
      rewrite /blk_rfn (blk_lookup_opt_col_entries_in _ _ _ _ _ j ξ) //.
      have Hπ := Hobs j x Hj Hx. rewrite (list_lookup_total_correct _ _ _ Hξ) in Hπ.
      destruct x as [[[xl xb] [[yl yb] x0]] [x1 []]]. simpl in *. by rewrite Hπ.
  Qed.
End slice_box_box.
