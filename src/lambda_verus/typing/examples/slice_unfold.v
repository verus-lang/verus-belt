From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int value_ctx own slice
  place_own place_read place_write slice_own_place.
From lrust.typing Require Import uniq_util tyapply place_fat place_proj_cases uniq_bor
  slice_uniq_place slice_elem_place.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * Unfolded elements of a slice place ([design_docs/slice-unfold-design.md])

A box of a slice of pairs [b: Box<[(u64, u64)]>] is the place [b ◁ₗown{0} SliceLty (OfTy Pt)]
of its elements ([tctx_own_slice_to_oplace]). All its elements are unfolded at once into the
structs of their fields ([tctx_unfold_oplace_slice_struct]): the uniform slice place
[SliceLty P0], [P0 := StructLty PL (hmap OfTy +[u64t; u64t])], and folded back
([tctx_fold_oplace_slice_struct]).
- [unfold_fold]: the elements are unfolded and folded back;
- [get_snd]: [b[i].1] is read in the unfolded slice place. The slice place is split at [i] and
  at [1] ([type_vplace_slice_split_path_elem_instr], [type_vplace_slice_split_const_elem_instr]),
  the part of one element is the array place of its element
  ([type_vplace_slice_subslice_to_array_elem_instr]), and the field [.1] of that element is read
  by the generic read rule. The slice place is then joined, the elements folded back, and the
  box returned.
- [unfold_fold_uniq]: the elements of the referent of a unique borrow [a: &mut [(u64, u64)]] are
  unfolded and folded back in [Uniq] mode ([type_vplace_slice_unfold_struct_instr],
  [type_vplace_slice_fold_struct_instr] at [K = PUniq α PHole]);
- [unfold_fold_nested]: in a [Box<[((u64, u64), u64)]>], the elements and the field [.0] of
  every element are unfolded and folded back ([tctx_unfold_oplace_slice_struct_at],
  [tctx_fold_oplace_slice_struct_at]). *)

Section slice_unfold.
  Context `{!typeG Σ}.

  Notation u64t := (int_ty u64).
  Notation u64ₛ := (intₛ u64).
  Local Definition PL := c_layout [MInt u64; MInt u64].
  Local Definition Pl := [u64ₛ; u64ₛ].
  Local Definition Pt := struct_ty PL +[u64t; u64t].
  Local Definition Pₛ := structₛ PL Pl.
  Local Definition P0 : lty Pₛ := StructLty PL (hmap (λ _ ty, OfTy ty) (+[u64t; u64t] : typel Pl)).

  (*
  ```
  fn unfold_fold(b: Box<[(u64, u64)]>) -> Box<[(u64, u64)]> {
      b   // the elements of b unfolded into their fields and folded back (ghost steps)
  }
  ```
  *)
  Definition unfold_fold : expr := (jump: "return" ["b"])%E.

  Definition ret_b : predl_trans' [boxₛ (sliceₛ Pₛ)] (boxₛ (sliceₛ Pₛ)) := λ post '-[b], post b.

  Lemma unfold_fold_type ϝ (k vb: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ own_slice Pt] } ret_b]
        +[vb ◁ᵥ own_slice Pt]
        (subst "return" k (subst "b" vb unfold_fold))
        (λ post '-[b], post b).
  Proof.
    rewrite /unfold_fold. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      (* b as a place; its elements unfolded and folded back *)
      tyapply typed_body_tctx_incl. { apply tctx_own_slice_to_oplace. }
      tyapply typed_body_tctx_incl. { by apply (tctx_unfold_oplace_slice_struct _ _ _ _ _ PHole). }
      tyapply typed_body_tctx_incl. { by apply (tctx_fold_oplace_slice_struct _ _ _ _ _ PHole). }
      tyapply typed_body_tctx_incl. { apply tctx_oplace_slice_to_own. }
      ty_jump_ret.
    }
    intros post [[[l bs] xs] []] mask π Hspec.
    rewrite /trans_upper /trans_tail /trans_lower /ret_b /=. exact Hspec.
  Qed.

  (** The slice steps: [b[..i]] and [b[i..]]; in [b[i..]], [b[i..i+1]] and [b[i+1..]]. *)
  Notation Ks1 vi := (PConcatR (SliceLty P0) PHole (VariableLength (of_val vi))).
  Notation Ks2 vi := (PConcatR (SliceLty P0)
    (PConcatL PHole (SliceLty P0) (ConstLength 1)) (VariableLength (of_val vi))).
  (** The field [b[i].1]. *)
  Notation Kel vi := (POwn 0 (PConcatR (SliceLty P0)
    (PConcatL (PElem (-[0%Z; 0%Z]: ~~ Pₛ) (PField PL +[OfTy u64t] PHole +[])) (SliceLty P0)
      (ConstLength 1)) (VariableLength (of_val vi)))).

  (** The place [b[i].1]. *)
  Notation snd b i := ((PEElem (PESubL (ConstLength 1)
    (PESubR (VariableLength i) (syn_bsize Pₛ) ((PEVal b) .*{sliceₛ Pₛ})))) .[struct_offset PL Pl 1]).

  Lemma Kel_vexpr (vb vi: val) : pctx_vexpr (Kel vi) vb = pe_addr (snd vb vi).
  Proof. done. Qed.

  (*
  ```
  fn get_snd(b: Box<[(u64, u64)]>, i: usize) -> (Box<[(u64, u64)]>, u64) {
      let r = b[i].1;   // read the field .1 of element i
      (b, r)
  }
  ```
  (the pair is returned as two values)
  *)
  Definition get_snd : expr := (
    Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;;                       (* its element i *)
    let: "r" := !ᶜ{MInt u64} (pe_addr (snd "b" "i")) in    (* let r = b[i].1 *)
    Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;;                       (* join the slice place *)
    jump: "return" ["b"; "r"])%E.

  (** The field [.1] of the element [j] of a list of pairs. *)
  Local Definition snd_at (xs: list (~~ Pₛ)) (j: nat) : Z :=
    default 0%Z ((λ p: ~~ Pₛ, phd (ptl p)) <$> xs !! j).

  Definition ret_bu : predl_trans' [boxₛ (sliceₛ Pₛ); u64ₛ] (Π! [boxₛ (sliceₛ Pₛ); u64ₛ]) :=
    λ post '-[a; z], post -[a; z].

  Lemma get_snd_type ϝ (k vb vi: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 2, +[vhd v ◁ᵥ own_slice Pt; vhd (vtl v) ◁ᵥ u64t] } ret_bu]
        +[vb ◁ᵥ own_slice Pt; vi ◁ᵥ int_ty usize]
        (subst "return" k (subst "b" vb (subst "i" vi get_snd)))
        (λ post '-[((l, _), xs); i], λ mask π, ((Z.to_nat i < length xs)%nat ∧
          ∀ fb, post -[((l, fb), xs); snd_at xs (Z.to_nat i)] mask π)%type).
  Proof.
    rewrite /get_snd. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      (* b as a place; its elements unfolded; its element i *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]); apply tctx_own_slice_to_oplace. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). by apply (tctx_unfold_oplace_slice_struct _ _ _ _ _ PHole). }
      tyseq (apply (type_vplace_slice_split_path_elem_instr _ _ _ vb (POwn 0 PHole) PHole P0 vi);
          [done|by intros|done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_split_const_elem_instr _ _ _ vb (POwn 0 PHole) (Ks1 vi) P0 1);
          [done|by intros|done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_subslice_to_array_elem_instr _ _ _ vb (POwn 0 PHole) (Ks2 vi) P0 1);
          [done|by intros|done|done|done|solve_typing]).
      cbn [pctx_plug happ].
      (* let r = b[i].1 *)
      tyapply type_let.
      { rewrite -Kel_vexpr.
        apply (type_read_place_instr _ _ _ vb (Kel vi) (OfTy u64t) u64t static);
          [by constructor|apply _|solve_typing|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vr). pe_simpl_subst.
      (* join, fold back, return (b, r) *)
      tyseq (apply (type_vplace_slice_array_to_subslice_elem_instr _ _ _ vb (POwn 0 PHole) (Ks2 vi) P0 1);
          [done|by intros|done|done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_join_const_elem_instr _ _ _ vb (POwn 0 PHole) (Ks1 vi) P0 1);
          [done|done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_join_path_elem_instr _ _ _ vb (POwn 0 PHole) PHole P0 vi);
          [done|done|done|solve_typing]).
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). by apply (tctx_fold_oplace_slice_struct _ _ _ _ _ PHole). }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]); apply tctx_oplace_slice_to_own. }
      ty_jump_ret with (apply resolve_tctx_cons_just; apply resolve_tctx_nil).
    }
    intros post [[[l bs] xs] [i []]] mask π [Hi Hspec].
    rewrite /trans_upper /trans_tail /trans_lower /ret_bu /=.
    split; [apply Nat.lt_le_incl; exact Hi|]. intros Hk. rewrite Hk.
    destruct (lookup_lt_is_Some_2 xs (Z.to_nat i) Hi) as [x Hx].
    rewrite (drop_S xs x (Z.to_nat i) Hx) /=.
    split; [lia|]. split; [done|]. split; [done|].
    rewrite /snd_at Hx /= in Hspec. apply Hspec.
  Qed.

  (*
  ```
  fn unfold_fold_uniq<'a>(a: &'a mut [(u64, u64)]) -> &'a mut [(u64, u64)] {
      a   // the elements of *a unfolded into their fields and folded back (ghost steps)
  }
  ```
  *)
  Definition unfold_fold_uniq : expr := (
    Skip;;                                 (* a as a place *)
    Seq Skip Skip;; Seq Skip Skip;;        (* the elements of *a unfolded and folded back *)
    Skip;;                                 (* a as a borrow *)
    jump: "return" ["a"])%E.

  Definition ret_a : predl_trans' [uniq_borₛ (sliceₛ Pₛ)] (uniq_borₛ (sliceₛ Pₛ)) :=
    λ post '-[a], post a.

  Lemma unfold_fold_uniq_type ϝ α (k va: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} (slice_ty Pt)] } ret_a]
        +[va ◁ᵥ &uniq{α} (slice_ty Pt)]
        (subst "return" k (subst "a" va unfold_fold_uniq))
        (λ post '-[a], λ mask π,
          (∀ d g idx, post (uniq_bor_set_meta (𝔄:=sliceₛ Pₛ) a d g idx) mask π)%type).
  Proof.
    rewrite /unfold_fold_uniq. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      (* a as a place; the elements of its referent unfolded and folded back *)
      tyapply type_seq. { apply (type_uniq_slice_to_vplace_instr _ _ _ va α Pt). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_vplace_slice_unfold_struct_instr _ _ _ va PL (PUniq α PHole)
          (+[u64t; u64t] : typel Pl)); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_fold_struct_instr _ _ _ va PL (PUniq α PHole)
          (+[u64t; u64t] : typel Pl)); [done|solve_typing]).
      (* a as a borrow *)
      tyseq (apply (type_vplace_slice_to_uniq_instr _ _ _ va α Pt); solve_typing).
      ty_jump_ret.
    }
    intros post [a []] mask π Hspec.
    rewrite /trans_upper /trans_tail /trans_lower /ret_a /=. exact Hspec.
  Qed.
  (** Nested positions inside the elements: [b: Box<[((u64, u64), u64)]>]. The elements are
      unfolded into the structs of their fields, then the field [.0] of every element into its
      fields ([tctx_unfold_oplace_slice_struct_at] at the position [PField QL +[] PHole
      +[OfTy u64t]] inside the element), and both are folded back. *)
  Local Definition QL := c_layout [syn_mty Pₛ; MInt u64].
  Local Definition Ql := [Pₛ; u64ₛ].
  Local Definition Qt := struct_ty QL +[struct_ty PL +[u64t; u64t]; u64t].
  Local Definition Qₛ := structₛ QL Ql.
  (* The element type is written in the form the rules produce (the inner struct as
     [struct_ty PL +[u64t; u64t]], not [Pt]), and the outer unfold and fold are given their
     fields: otherwise the unification of the rules with the place does not end in time. *)

  (*
  ```
  fn unfold_fold_nested(b: Box<[((u64, u64), u64)]>) -> Box<[((u64, u64), u64)]> {
      b   // the elements of b and their fields .0 unfolded and folded back (ghost steps)
  }
  ```
  *)
  Definition unfold_fold_nested : expr := (jump: "return" ["b"])%E.

  Definition ret_bq : predl_trans' [boxₛ (sliceₛ Qₛ)] (boxₛ (sliceₛ Qₛ)) := λ post '-[b], post b.

  Lemma unfold_fold_nested_type ϝ (k vb: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ own_slice Qt] } ret_bq]
        +[vb ◁ᵥ own_slice Qt]
        (subst "return" k (subst "b" vb unfold_fold_nested))
        (λ post '-[b], post b).
  Proof.
    rewrite /unfold_fold_nested. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      (* b as a place; its elements unfolded, then the field .0 of every element *)
      tyapply typed_body_tctx_incl. { apply tctx_own_slice_to_oplace. }
      tyapply typed_body_tctx_incl.
      { by apply (tctx_unfold_oplace_slice_struct _ _ _ _ QL PHole
          (+[struct_ty PL +[u64t; u64t]; u64t] : typel Ql)). }
      tyapply typed_body_tctx_incl.
      { by apply (tctx_unfold_oplace_slice_struct_at _ _ _ _ PL (PField QL +[] PHole +[OfTy u64t]) PHole
          (+[u64t; u64t] : typel Pl)). }
      (* folded back *)
      tyapply typed_body_tctx_incl.
      { by apply (tctx_fold_oplace_slice_struct_at _ _ _ _ PL (PField QL +[] PHole +[OfTy u64t]) PHole
          (+[u64t; u64t] : typel Pl)). }
      tyapply typed_body_tctx_incl.
      { by apply (tctx_fold_oplace_slice_struct _ _ _ _ QL PHole
          (+[struct_ty PL +[u64t; u64t]; u64t] : typel Ql)). }
      tyapply typed_body_tctx_incl. { apply tctx_oplace_slice_to_own. }
      ty_jump_ret.
    }
    intros post [[[l bs] xs] []] mask π Hspec.
    rewrite /trans_upper /trans_tail /trans_lower /ret_bq /=. exact Hspec.
  Qed.
End slice_unfold.
