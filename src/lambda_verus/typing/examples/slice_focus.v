From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int value_ctx own slice
  place_own place_read place_write slice_own_place.
From lrust.typing Require Import uniq_util tyapply place_fat place_proj_cases uniq_bor
  slice_uniq_place slice_elem_place slice_focus_place minirust_ops.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * A focused element of a slice place ([design_docs/slice-unfold-design.md], §3.4)

The elements of a slice of pairs are unfolded into the structs of their fields
([SliceLty P0], [P0 := StructLty PL (hmap OfTy +[u64t; u64t])]); the element [k], at a run-time
index [k], is focused ([type_vplace_slice_focus_path_instr]: the slice place
[SliceAtLty P0 (VariableLength k) P0], whose element [k] is the hole of [PSliceAt]); the field
[.1] of that element is read and written by the generic rules, at the place [PEIndex] of the
element; the slice place is unfocused ([type_vplace_slice_unfocus_instr]) and the elements are
folded back.
- [incr_snd]: in a [Box<[(u64, u64)]>] (an owned place);
- [incr_snd_uniq]: in the referent of a [&mut [(u64, u64)]] ([Uniq] mode). *)

Section slice_focus.
  Context `{!typeG Σ}.

  Notation u64t := (int_ty u64).
  Notation u64ₛ := (intₛ u64).
  Local Definition PL := c_layout [MInt u64; MInt u64].
  Local Definition Pl := [u64ₛ; u64ₛ].
  Local Definition Pt := struct_ty PL +[u64t; u64t].
  Local Definition Pₛ := structₛ PL Pl.
  Local Definition P0 : lty Pₛ := StructLty PL (hmap (λ _ ty, OfTy ty) (+[u64t; u64t] : typel Pl)).

  (** The field [.1] of the focused element [k] (a default value of the element). *)
  Notation Kel vk := (PSliceAt P0 (VariableLength (of_val vk)) (-[0%Z; 0%Z]: ~~ Pₛ)
    (PField PL +[OfTy u64t] PHole +[])).
  (** The place [b[k].1] of the referent of the pointer [b]. *)
  Notation snd b k := ((PEIndex (VariableLength k) (syn_bsize Pₛ) ((PEVal b) .*{sliceₛ Pₛ}))
    .[struct_offset PL Pl 1]).

  Lemma Kel_own_vexpr (vb vk: val) : pctx_vexpr (POwn 0 (Kel vk)) vb = pe_addr (snd vb vk).
  Proof. done. Qed.
  Lemma Kel_uniq_vexpr α (va vk: val) : pctx_vexpr (PUniq α (Kel vk)) va = pe_addr (snd va vk).
  Proof. done. Qed.

  (** The list of pairs [xs] with the field [.1] of element [j] incremented (wrapping). *)
  Local Definition incr_at (xs: list (~~ Pₛ)) (j: nat) : list (~~ Pₛ) :=
    match xs !! j with
    | Some p => <[j := -[phd p; int_wrap u64 (phd (ptl p) + 1)]]> xs
    | None => xs
    end.

  (*
  ```
  fn incr_snd(mut b: Box<[(u64, u64)]>, k: usize) -> Box<[(u64, u64)]> {
      b[k].1 = b[k].1.wrapping_add(1);   // b[k].1 += 1, without the overflow check
      b
  }
  ```
  *)
  Definition incr_snd : expr := (
    Seq Skip Skip;;                                                  (* focus on b[k] *)
    let: "t" := !ᶜ{MInt u64} (pe_addr (snd "b" "k")) in let: "one" := MLit (VInt 1) in
    let: "u" := BinOp (IntOp IAdd u64) "t" "one" in pe_addr (snd "b" "k") <-{MInt u64} "u";;
    Seq Skip Skip;;                                                  (* unfocus *)
    jump: "return" ["b"])%E.

  Definition ret_b : predl_trans' [boxₛ (sliceₛ Pₛ)] (boxₛ (sliceₛ Pₛ)) := λ post '-[b], post b.

  Lemma incr_snd_type ϝ (k vb vk: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ own_slice Pt] } ret_b]
        +[vb ◁ᵥ own_slice Pt; vk ◁ᵥ int_ty usize]
        (subst "return" k (subst "b" vb (subst "k" vk incr_snd)))
        (λ post '-[((l, _), xs); i], λ mask π, ((Z.to_nat i < length xs)%nat ∧
          ∀ fb, post ((l, fb), incr_at xs (Z.to_nat i)) mask π)%type).
  Proof.
    rewrite /incr_snd. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      (* b as a place; its elements unfolded; its element k focused *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]); apply tctx_own_slice_to_oplace. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). by apply (tctx_unfold_oplace_slice_struct _ _ _ _ _ PHole). }
      tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ vb (POwn 0 PHole) PHole P0 vk);
          [done|done|by intros|done|done|done|solve_typing]).
      cbn [pctx_plug].
      (* b[k].1 = b[k].1.wrapping_add(1) *)
      tylet (rewrite -Kel_own_vexpr; apply (type_read_place_instr _ _ _ vb (POwn 0 (Kel vk)) (OfTy u64t) u64t static);
        [by constructor|apply _|solve_typing|solve_typing]).
      iIntros (vt); pe_simpl_subst.
      tylet (apply (type_val_int_instr u64); apply (bool_decide_unpack _); by vm_compute).
      iIntros (v1); pe_simpl_subst.
      tylet (apply (type_add_instr u64 vt v1)).
      iIntros (vu); pe_simpl_subst.
      tyseq (rewrite -Kel_own_vexpr; eapply (type_write_place_instr _ _ _ vb vu (POwn 0 (Kel vk)) (OfTy u64t) u64t);
        [by apply pctx_wty_same|apply resolve_just|solve_typing]).
      cbn [pctx_plug].
      (* unfocus, fold back, return b *)
      tyseq (apply (type_vplace_slice_unfocus_instr _ _ _ vb (POwn 0 PHole) PHole P0 (VariableLength vk));
          [done|done|done|done|solve_typing]).
      tyapply typed_body_tctx_incl.
      { by apply (tctx_fold_oplace_slice_struct _ _ _ _ _ PHole). }
      tyapply typed_body_tctx_incl. { apply tctx_oplace_slice_to_own. }
      ty_jump_ret.
    }
    intros post [[[l bs] xs] [i []]] mask π [Hi Hspec].
    rewrite /trans_upper /trans_tail /trans_lower /ret_b /=.
    split; [exact Hi|]. intros Hk _ fb _. rewrite Hk.
    rewrite /incr_at in Hspec.
    destruct (lookup_lt_is_Some_2 xs (Z.to_nat i) Hi) as [p Hp]. rewrite Hp in Hspec.
    rewrite nth_list_insert; [|done]. rewrite (nth_lookup_Some _ _ _ _ Hp) list_insert_insert.
    destruct p as [a [b []]]. apply Hspec.
  Qed.

  (*
  ```
  fn incr_snd_uniq(a: &mut [(u64, u64)], k: usize) {
      a[k].1 = a[k].1.wrapping_add(1);   // a[k].1 += 1, without the overflow check
  }
  ```
  (the borrow is returned, as a reborrow given back to the caller)
  *)
  Definition incr_snd_uniq : expr := (
    Skip;;                                                           (* a as a place *)
    Seq Skip Skip;;                                                  (* the elements of *a unfolded *)
    Seq Skip Skip;;                                                  (* focus on a[k] *)
    let: "t" := !ᶜ{MInt u64} (pe_addr (snd "a" "k")) in let: "one" := MLit (VInt 1) in
    let: "u" := BinOp (IntOp IAdd u64) "t" "one" in pe_addr (snd "a" "k") <-{MInt u64} "u";;
    Seq Skip Skip;;                                                  (* unfocus *)
    Seq Skip Skip;;                                                  (* folded back *)
    Skip;;                                                           (* a as a borrow *)
    jump: "return" ["a"])%E.

  Definition ret_a : predl_trans' [uniq_borₛ (sliceₛ Pₛ)] (uniq_borₛ (sliceₛ Pₛ)) :=
    λ post '-[a], post a.

  Lemma incr_snd_uniq_type ϝ α (k va vk: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} (slice_ty Pt)] } ret_a]
        +[va ◁ᵥ &uniq{α} (slice_ty Pt); vk ◁ᵥ int_ty usize]
        (subst "return" k (subst "a" va (subst "k" vk incr_snd_uniq)))
        (λ post '-[a; i], λ mask π, ((Z.to_nat i < length (uniq_bor_current a))%nat ∧
          ∀ d g idx, post (uniq_bor_set_meta (𝔄:=sliceₛ Pₛ)
            (uniq_bor_set_current a (incr_at (uniq_bor_current a) (Z.to_nat i))) d g idx) mask π)%type).
  Proof.
    rewrite /incr_snd_uniq. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      (* a as a place; the elements of its referent unfolded; its element k focused *)
      tyapply type_seq. { apply (type_uniq_slice_to_vplace_instr _ _ _ va α Pt). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_vplace_slice_unfold_struct_instr _ _ _ va PL (PUniq α PHole)
          (+[u64t; u64t] : typel Pl)); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ va (PUniq α PHole) PHole P0 vk);
          [done|done|by intros|done|done|done|solve_typing]).
      cbn [pctx_plug].
      (* a[k].1 = a[k].1.wrapping_add(1) *)
      tylet (rewrite -(Kel_uniq_vexpr α); apply (type_read_place_instr _ _ _ va (PUniq α (Kel vk)) (OfTy u64t) u64t static);
        [by constructor|apply _|solve_typing|solve_typing]).
      iIntros (vt); pe_simpl_subst.
      tylet (apply (type_val_int_instr u64); apply (bool_decide_unpack _); by vm_compute).
      iIntros (v1); pe_simpl_subst.
      tylet (apply (type_add_instr u64 vt v1)).
      iIntros (vu); pe_simpl_subst.
      tyseq (rewrite -(Kel_uniq_vexpr α); eapply (type_write_place_instr _ _ _ va vu (PUniq α (Kel vk)) (OfTy u64t) u64t);
        [by apply pctx_wty_same|apply resolve_just|solve_typing]).
      cbn [pctx_plug].
      (* unfocus, fold back, a as a borrow, return a *)
      tyseq (apply (type_vplace_slice_unfocus_instr _ _ _ va (PUniq α PHole) PHole P0 (VariableLength vk));
          [done|done|done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_fold_struct_instr _ _ _ va PL (PUniq α PHole)
          (+[u64t; u64t] : typel Pl)); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_to_uniq_instr _ _ _ va α Pt); solve_typing).
      ty_jump_ret.
    }
    intros post [a [i []]] mask π [Hi Hspec].
    rewrite /trans_upper /trans_tail /trans_lower /ret_a /=.
    split; [exact Hi|]. intros Hk _ fb _ d g idx. rewrite Hk.
    destruct a as [[[[[la ys] ξi] da] ga] ia].
    cbn [uniq_bor_current uniq_bor_set_current uniq_bor_set_meta] in *.
    rewrite /incr_at in Hspec.
    destruct (lookup_lt_is_Some_2 ys (Z.to_nat i) Hi) as [p Hp]. rewrite Hp in Hspec.
    rewrite nth_list_insert; [|done]. rewrite (nth_lookup_Some _ _ _ _ Hp) list_insert_insert.
    destruct p as [b0 [b1 []]]. apply Hspec.
  Qed.
End slice_focus.
