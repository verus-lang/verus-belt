From iris.proofmode Require Import proofmode.
From lrust.typing Require Import unsize unsize_uniq.
From lrust.typing Require Export type programs cont int value_ctx own shr_bor uniq_bor array slice place_own place_pshr place_read place_write place_slice place_slice_uniq place_proj_cases. From lrust.typing Require Import tyapply.
From lrust.typing Require Import uniq_util.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * Owned indexing by a runtime index

A box of an array [[i32; 3]] is indexed by a runtime index [i] ([i < 3]): the array place is
viewed as a slice ([type_unfold_vplace_asslice_instr] at [K := POwn 12 PHole]), split at [i]
([type_vplace_asslice_split_path_instr]), its right part split at [1]
([type_vplace_asslice_split_const_instr]), and the left part of that, a slice of one element,
viewed as an array of one element ([type_vplace_asslice_subslice_to_array_instr]). The element is then the hole of the context [Kel]
(through [PAsSlice], [PConcatR], [PConcatL] and [PElem]), at the address
[x +ₗ i * #4] ([pctx_vexpr]), read and written with the generic place rules
([type_read_place_instr], [type_write_place_instr]). The place is then folded back in
reverse order. *)

Section slice_index.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Notation i32ₛ := (intₛ i32).
  Local Definition At := array_ty 3 i32t.
  Local Definition Aₛ := arrayₛ 3 i32ₛ.

  (** The slice steps: [x[..i]] and [x[i..]]; in [x[i..]], [x[i..i+1]] and [x[i+1..]]. *)
  Notation Ks1 vi := (PConcatR (SliceLty i32t) PHole (VariableLength (of_val vi))).
  Notation Ks2 vi := (PConcatR (SliceLty i32t)
    (PConcatL PHole (SliceLty i32t) (ConstLength 1)) (VariableLength (of_val vi))).
  (** The element [x[i]]: the only element of [x[i..i+1]]. *)
  Notation Kel vi := (POwn 12 (PAsSlice 3 i32t (PConcatR (SliceLty i32t)
    (PConcatL (PElem (𝔄:=i32ₛ) 0%Z PHole) (SliceLty i32t) (ConstLength 1)) (VariableLength (of_val vi))))).

  Lemma Kel_vexpr (vx vi: val) :
    pctx_vexpr (Kel vi) vx = (vx +ₗ vi * #(syn_bsize i32ₛ))%E.
  Proof. by rewrite /= eval_path_of_val. Qed.

  (*
  ```
  fn replace_at(mut x: Box<[i32; 3]>, i: usize, v: i32) -> (Box<[i32; 3]>, i32) {
      let r = x[i];   // read element i
      x[i] = v;       // write it
      (x, r)
  }
  ```
  (the pair is returned as two values)
  *)
  Definition replace_at : expr := (
    Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;;     (* its element i *)
    let: "r" := !ᶜ{MInt i32} ("x" +ₗ "i" * #(syn_bsize i32ₛ)) in    (* let r = x[i] *)
    ("x" +ₗ "i" * #(syn_bsize i32ₛ)) <-{MInt i32} "v";;              (* x[i] = v *)
    Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;;     (* fold the array place *)
    jump: "return" ["x"; "r"])%E.

  Definition ret_az : predl_trans' [boxₛ Aₛ; i32ₛ] (Π! [boxₛ Aₛ; i32ₛ]) :=
    λ post '-[a; z], post -[a; z].

  Lemma replace_at_type ϝ (k vx vi vv: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 2, +[vhd v ◁ᵥ own_ty 12 At; vhd (vtl v) ◁ᵥ i32t] } ret_az]
        +[vx ◁ᵥ own_ty 12 At; vi ◁ᵥ int_ty usize; vv ◁ᵥ i32t]
        (subst "return" k (subst "x" vx (subst "i" vi (subst "v" vv replace_at))))
        (λ post '-[((l, _), a); i; v], λ mask π, ((i < 3)%Z ∧ ∀ fb,
          post -[((l, fb), parray_set 3 a (<[Z.to_nat i := v]> (array_to_list a)));
                 array_to_list a !!! Z.to_nat i] mask π)%type).
  Proof.
    rewrite /replace_at. simpl_subst.
    tyapply typed_body_impl; last first. {
      (* x as an owned place; its element i *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]); apply tctx_own_to_oplace. }
      tyapply type_seq.
      { apply (type_unfold_vplace_asslice_instr _ _ _ vx 3 (POwn 12 PHole) i32t);
          solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_asslice_split_path_instr _ _ _ vx 3 (POwn 12 PHole) PHole i32t vi);
          [done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_asslice_split_const_instr _ _ _ vx 3 (POwn 12 PHole) (Ks1 vi) i32t 1);
          [done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_asslice_subslice_to_array_instr _ _ _ vx 3 (POwn 12 PHole) (Ks2 vi) i32t 1);
          [done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      simpl.
      (* let r = x[i] *)
      tyapply type_let.
      { rewrite -Kel_vexpr.
        apply (type_read_place_instr _ _ _ vx (Kel vi) (OfTy i32t) i32t static);
          [by constructor|apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vr). simpl_subst.
      (* x[i] = v *)
      tyapply type_seq.
      { rewrite -Kel_vexpr.
        eapply (type_write_place_instr _ _ _ vx vv (Kel vi) (OfTy i32t) i32t);
          [by apply pctx_wty_same|apply resolve_just|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* fold back, return (x, r) *)
      tyapply type_seq.
      { apply (type_vplace_asslice_array_to_subslice_instr _ _ _ vx 3 (POwn 12 PHole) (Ks2 vi) i32t 1);
          [done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_asslice_join_const_instr _ _ _ vx 3 (POwn 12 PHole) (Ks1 vi) i32t 1);
          [done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_asslice_join_path_instr _ _ _ vx 3 (POwn 12 PHole) PHole i32t vi);
          [done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_fold_vplace_asslice_instr _ _ _ vx 3 (POwn 12 PHole) i32t);
          solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]); apply tctx_oplace_to_own. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { apply resolve_tctx_just. }
      { reflexivity. }
    }
    intros post [[[l bs] a] [i [v []]]] mask π [Hi Hspec].
    rewrite /trans_upper /trans_tail /trans_lower /ret_az /=.
    destruct a as [a0 [a1 [a2 []]]]. simpl in *.
    split; [lia|]. intros ->.
    have Hi': (Z.to_nat i < 3)%nat by lia.
    destruct (Z.to_nat i) as [|[|[|?]]]; [..|lia]; simpl in *;
      (split; [lia|]); (split; [done|]); intros _ fb _; apply Hspec.
  Qed.

  (** ** Shared indexing

  A shared reference to an array [&[i32; 3]] is unsized to a shared slice [&[i32]]
  ([type_unsize_shr_instr]: a fat pointer), whose referent is viewed as the slice place
  [ShrLty (SliceLty i32t) α] ([tctx_ty_to_vplace], [tctx_vplace_unfold_shr],
  [tctx_change_vplace_shr]); the view is split at [i] ([tctx_vplace_shr_split_path]), its
  right part at [1], and the left part of that is an array of one element. The element is
  the hole of [Kshr] below the shared reference at the root, at the address
  [Proj 0 s +ₗ i * #4] ([pctx_vexpr] of a fat root), read with the generic place read rule;
  the view is then folded back and dropped. *)

  (** The element [s[i]] of the view of a shared slice [s]. *)
  Notation Kshr α vi := (PShr α (PConcatR (SliceLty i32t)
    (PConcatL (PElem (𝔄:=i32ₛ) 0%Z PHole) (SliceLty i32t) (ConstLength 1))
    (VariableLength (of_val vi)))).

  Lemma Kshr_vexpr α (vs vi: val) :
    pctx_vexpr (Kshr α vi) vs = (Proj 0 vs +ₗ vi * #(syn_bsize i32ₛ))%E.
  Proof. by rewrite /= eval_path_of_val. Qed.

  (*
  ```
  fn get_at(a: &[i32; 3], i: usize) -> i32 { let s: &[i32] = a; s[i] }
  ```
  *)
  Definition get_at : expr := (
    let: "s" := MkTuple ["a"; MLit (VInt 3)] in                         (* a as &[i32] *)
    let: "r" := !ᶜ{MInt i32} (Proj 0 "s" +ₗ "i" * #(syn_bsize i32ₛ)) in  (* s[i] *)
    jump: "return" ["r"])%E.

  Definition ret_z : predl_trans' [i32ₛ] i32ₛ := λ post '-[z], post z.

  Lemma get_at_type ϝ α (k va vi: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 1, +[vhd v ◁ᵥ i32t] } ret_z]
        +[va ◁ᵥ &shr{α} At; vi ◁ᵥ int_ty usize]
        (subst "return" k (subst "a" va (subst "i" vi get_at)))
        (λ post '-[(_, a); i], λ mask π,
          ((i < 3)%Z ∧ post (array_to_list a !!! Z.to_nat i) mask π : Prop)).
  Proof.
    rewrite /get_at. simpl_subst.
    tyapply typed_body_impl; last first. {
      (* a as &[i32] *)
      tyapply type_let.
      { apply (type_unsize_shr_instr α 3 i32t). }
      { solve_typing. } { reflexivity. }
      iIntros (vs). simpl_subst.
      (* s as a view; its element i *)
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_trans; [eapply (tctx_incl_frame_r +[_] +[_]); apply tctx_ty_to_vplace|].
        eapply tctx_incl_trans;
          [eapply (tctx_incl_frame_r +[_] +[_]); apply tctx_vplace_unfold_shr|].
        eapply tctx_incl_trans;
          [eapply (tctx_incl_frame_r +[_] +[_]);
           apply (tctx_change_vplace_shr _ _ _ _ PHole (OfTy (slice_ty i32t)) (SliceLty i32t));
           [done| |by intros|solve_lty_wf_to]|].
        { apply lty_num_receipts_le_of_eq; fun_ext=> e. by fun_ext=> mm. }
        eapply tctx_incl_trans;
          [apply (tctx_vplace_shr_split_path _ _ _ _ PHole i32t vi)|].
        eapply tctx_incl_trans;
          [apply (tctx_vplace_shr_split_const _ _ _ _
            (PConcatR (SliceLty i32t) PHole (VariableLength (of_val vi))) i32t 1)|].
        apply (tctx_vplace_shr_subslice_to_array _ _ _ _
          (PConcatR (SliceLty i32t) (PConcatL PHole (SliceLty i32t) (ConstLength 1))
            (VariableLength (of_val vi))) i32t 1). }
      simpl.
      (* s[i] *)
      tyapply type_let.
      { rewrite -(Kshr_vexpr α).
        apply (type_read_place_instr _ _ _ vs (Kshr α vi) (OfTy i32t) i32t static);
          [done|apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vr). simpl_subst.
      (* fold the view back, return s[i] *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_]).
        eapply tctx_incl_trans;
          [apply (tctx_vplace_shr_array_to_subslice _ _ _ _
            (PConcatR (SliceLty i32t) (PConcatL PHole (SliceLty i32t) (ConstLength 1))
              (VariableLength (of_val vi))) i32t 1)|].
        eapply tctx_incl_trans;
          [apply (tctx_vplace_shr_join_const _ _ _ _
            (PConcatR (SliceLty i32t) PHole (VariableLength (of_val vi))) i32t 1)|].
        apply (tctx_vplace_shr_join_path _ _ _ _ PHole i32t vi). }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { apply resolve_tctx_just. }
      { reflexivity. }
    }
    intros post [[l a] [i []]] mask π [Hi Hspec].
    rewrite /trans_upper /trans_tail /trans_lower /ret_z /=.
    destruct a as [a0 [a1 [a2 []]]]. simpl in *.
    split; [lia|]. intros ->.
    have Hi': (Z.to_nat i < 3)%nat by lia.
    destruct (Z.to_nat i) as [|[|[|?]]]; [..|lia]; simpl in *;
      (split; [lia|]); (split; [done|]); exact Hspec.
  Qed.

  (** ** Indexing below a unique borrow

  A unique borrow of an array [&mut [i32; 3]] as a place rooted at its value
  ([type_uniq_to_vplace_instr]), whose referent is unfolded into its slice place below the
  borrow ([type_unfold_vplace_asslice_instr]), split at [i], then at [1], and whose part
  [x[i..i+1]] is an array of one element (the rules below a unique borrow of
  [place_slice_uniq.v]). The element is the hole of [Kuniq], at [b +ₗ i * #4], read and
  written with the generic place rules; the place is folded back, and the borrow is
  returned. *)

  Notation Kuniq κ vi := (PUniq κ (PAsSlice 3 i32t (PConcatR (SliceLty i32t)
    (PConcatL (PElem (𝔄:=i32ₛ) 0%Z PHole) (SliceLty i32t) (ConstLength 1))
    (VariableLength (of_val vi))))).

  Lemma Kuniq_vexpr κ (vb vi: val) :
    pctx_vexpr (Kuniq κ vi) vb = (vb +ₗ vi * #(syn_bsize i32ₛ))%E.
  Proof. by rewrite /= eval_path_of_val. Qed.

  (*
  ```
  fn replace_at_mut<'a>(b: &'a mut [i32; 3], i: usize, v: i32) -> (&'a mut [i32; 3], i32) {
      let r = b[i]; b[i] = v; (b, r)
  }
  ```
  *)
  Definition replace_at_mut : expr := (
    Skip;;                                                         (* b as a place *)
    Seq Skip Skip;;                                                (* *b as a slice place *)
    Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;;                (* its element i *)
    let: "r" := !ᶜ{MInt i32} ("b" +ₗ "i" * #(syn_bsize i32ₛ)) in    (* let r = b[i] *)
    ("b" +ₗ "i" * #(syn_bsize i32ₛ)) <-{MInt i32} "v";;              (* b[i] = v *)
    Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;; (* fold back *)
    jump: "return" ["b"; "r"])%E.

  Definition ret_uz : predl_trans' [uniq_borₛ Aₛ; i32ₛ] (Π! [uniq_borₛ Aₛ; i32ₛ]) :=
    λ post '-[m; z], post -[m; z].

  Lemma replace_at_mut_type ϝ κ (k vb vi vv: val) :
    ⊢ typed_body [ϝ ⊑ₑ κ] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 2, +[vhd v ◁ᵥ &uniq{κ} At; vhd (vtl v) ◁ᵥ i32t] } ret_uz]
        +[vb ◁ᵥ &uniq{κ} At; vi ◁ᵥ int_ty usize; vv ◁ᵥ i32t]
        (subst "return" k (subst "b" vb (subst "i" vi (subst "v" vv replace_at_mut))))
        (λ post '-[m; i; v], λ mask π, ((i < 3)%Z ∧ ∀ r: ~~(uniq_borₛ Aₛ),
          array_to_list (uniq_bor_current r) =
            <[Z.to_nat i := v]> (array_to_list (uniq_bor_current (𝔄:=Aₛ) m)) →
          uniq_bor_future (𝔄:=Aₛ) m π = uniq_bor_future r π →
          post -[r; array_to_list (uniq_bor_current (𝔄:=Aₛ) m) !!! Z.to_nat i] mask π)%type).
  Proof.
    rewrite /replace_at_mut. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vb κ At). }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_unfold_vplace_asslice_instr _ _ _ vb 3 (PUniq κ PHole) i32t). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_asslice_split_path_instr _ _ _ vb 3 (PUniq κ PHole) PHole i32t vi);
          [done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_asslice_split_const_instr _ _ _ vb 3 (PUniq κ PHole) (Ks1 vi) i32t 1);
          [done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_asslice_subslice_to_array_instr _ _ _ vb 3 (PUniq κ PHole) (Ks2 vi) i32t 1);
          [done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* let r = b[i] *)
      tyapply type_let.
      { rewrite -(Kuniq_vexpr κ).
        apply (type_read_place_instr _ _ _ vb (Kuniq κ vi) (OfTy i32t) i32t static);
          [by constructor|apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vr). simpl_subst.
      (* b[i] = v *)
      tyapply type_seq.
      { rewrite -(Kuniq_vexpr κ).
        eapply (type_write_place_instr _ _ _ vb vv (Kuniq κ vi) (OfTy i32t) i32t);
          [by apply pctx_wty_same|apply resolve_just|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* fold back *)
      tyapply type_seq.
      { apply (type_vplace_asslice_array_to_subslice_instr _ _ _ vb 3 (PUniq κ PHole) (Ks2 vi) i32t 1);
          [done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_asslice_join_const_instr _ _ _ vb 3 (PUniq κ PHole) (Ks1 vi) i32t 1);
          [done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_asslice_join_path_instr _ _ _ vb 3 (PUniq κ PHole) PHole i32t vi);
          [done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_fold_vplace_asslice_instr _ _ _ vb 3 (PUniq κ PHole) i32t). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_vplace_to_uniq. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { apply resolve_tctx_just. }
      { reflexivity. }
    }
    intros post [m [i [v []]]] mask π. simpl.
    destruct m as [[[[[l [c0 [c1 [c2 []]]]] ξi] d0] g0] idx0]. intros [Hi Hspec].
    rewrite /trans_upper /trans_tail /trans_lower /ret_uz /=.
    split; [simpl; lia|]. intros ->. have Hi': (Z.to_nat i < 3)%nat by lia. revert Hspec.
    destruct (Z.to_nat i) as [|[|[|?]]]; [..|lia]; simpl; intros Hspec;
      (split; [lia|]); (split; [done|]); intros _ fb _ d g idx; (apply Hspec; [done|]);
      rewrite !uniq_bor_future_eq /=; apply (uniq_util.uniq_prvar_app_irrel (𝔄:=Aₛ)).
  Qed.
End slice_index.
