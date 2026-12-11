From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int value_ctx own array slice place_own place_read place_write place_slice. From lrust.typing Require Import tyapply.
From lrust.lang Require Import lang notation.
From lrust.typing Require Import place_proj_cases.
Set Default Proof Using "Type".

(** * Owned indexing at any hole

The split, join and subslice rules of the slice place of an array
([type_unfold_vplace_asslice_instr], [type_vplace_asslice_split_path_instr],
[type_vplace_asslice_split_const_instr], [type_vplace_asslice_subslice_to_array_instr] and back,
[place_proj_cases.v]) act on an array at the hole of any context [K] below no shared
reference, here owned ([K := POwn m K']) and with runtime indices:
- the slice place of an array that is itself an element of a slice place ([x[i][j]] on a
  [Box<[[i32; 3]; 4]>], read and written: [replace_at2_type]);
- the slice place of an array field of a struct ([s.b[i]] on a [Box<S>], written:
  [set_at_type]);
- the slice place of an array below a box that is an element of a slice place ([x[i][j]] on a
  [Box<[Box<[i32; 3]>; 2]>], read: [get_at2_type]; the inner box is unfolded in place,
  [tctx_unfold_oplace_own]).
The element is the hole of a context through both slice places, at the address computed by
[pctx_vexpr]; the generic place rules read and write it. *)

Section slice_nested.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Notation i32ₛ := (intₛ i32).
  Local Definition At := array_ty 3 i32t.
  Local Definition Aₛ := arrayₛ 3 i32ₛ.
  Local Definition AAt := array_ty 4 At.
  Local Definition AAₛ := arrayₛ 4 Aₛ.

  (** ** [x[i][j]] on a [Box<[[i32; 3]; 4]>] *)

  (** The slice steps of the outer slice ([x[..i]], [x[i..]]; in [x[i..]], [x[i..i+1]] and
      [x[i+1..]]), and the element [x[i]], with the context [K] inside [x[i]]. *)
  Notation Ko1 vi := (PConcatR (SliceLty At) PHole (VariableLength (of_val vi))).
  Notation Ko2 vi := (PConcatR (SliceLty At)
    (PConcatL PHole (SliceLty At) (ConstLength 1)) (VariableLength (of_val vi))).
  Notation Ko vi K := (PAsSlice 4 At (PConcatR (SliceLty At)
    (PConcatL (PElem (𝔄:=Aₛ) -[0%Z; 0%Z; 0%Z] K) (SliceLty At) (ConstLength 1))
    (VariableLength (of_val vi)))).
  (** The same in [x[i]], at the index [j]. *)
  Notation Ki1 vj := (PConcatR (SliceLty i32t) PHole (VariableLength (of_val vj))).
  Notation Ki2 vj := (PConcatR (SliceLty i32t)
    (PConcatL PHole (SliceLty i32t) (ConstLength 1)) (VariableLength (of_val vj))).
  Notation Kij vi vj := (POwn 48 (Ko vi (PAsSlice 3 i32t (PConcatR (SliceLty i32t)
    (PConcatL (PElem (𝔄:=i32ₛ) 0%Z PHole) (SliceLty i32t) (ConstLength 1))
    (VariableLength (of_val vj)))))).

  Lemma Kij_vexpr (vx vi vj: val) :
    pctx_vexpr (Kij vi vj) vx = (vx +ₗ vi * #(syn_bsize Aₛ) +ₗ vj * #(syn_bsize i32ₛ))%E.
  Proof. by rewrite /= !eval_path_of_val. Qed.

  (** The model of a [[[i32; 3]; 4]] as a list of lists. *)
  Local Definition a2l (a: ~~AAₛ) : list (list Z) := array_to_list <$> array_to_list a.

  (*
  ```
  fn replace_at2(mut x: Box<[[i32; 3]; 4]>, i: usize, j: usize, v: i32) -> (Box<[[i32; 3]; 4]>, i32) {
      let r = x[i][j];   // read element (i, j)
      x[i][j] = v;       // write it
      (x, r)
  }
  ```
  (the pair is returned as two values)
  *)
  Definition replace_at2 : expr := (
    Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;;               (* x[i] as a slice place *)
    Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;;               (* its element j *)
    let: "r" := !ᶜ{MInt i32} ("x" +ₗ "i" * #(syn_bsize Aₛ) +ₗ "j" * #(syn_bsize i32ₛ)) in
    ("x" +ₗ "i" * #(syn_bsize Aₛ) +ₗ "j" * #(syn_bsize i32ₛ)) <-{MInt i32} "v";;
    Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;;               (* fold x[i] back *)
    Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;;               (* fold x back *)
    jump: "return" ["x"; "r"])%E.

  Definition ret_az2 : predl_trans' [boxₛ AAₛ; i32ₛ] (Π! [boxₛ AAₛ; i32ₛ]) :=
    λ post '-[a; z], post -[a; z].

  Lemma replace_at2_type ϝ (k vx vi vj vv: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 2, +[vhd v ◁ᵥ own_ty 48 AAt; vhd (vtl v) ◁ᵥ i32t] } ret_az2]
        +[vx ◁ᵥ own_ty 48 AAt; vi ◁ᵥ int_ty usize; vj ◁ᵥ int_ty usize; vv ◁ᵥ i32t]
        (subst "return" k (subst "x" vx (subst "i" vi (subst "j" vj (subst "v" vv replace_at2)))))
        (λ post '-[((l, _), a); i; j; v], λ mask π, ((i < 4)%Z ∧ (j < 3)%Z ∧
          (∀ a' fb, a2l a' = <[Z.to_nat i := <[Z.to_nat j := v]> (a2l a !!! Z.to_nat i)]> (a2l a) →
            post -[((l, fb), a'); a2l a !!! Z.to_nat i !!! Z.to_nat j] mask π))%type).
  Proof.
    rewrite /replace_at2. simpl_subst.
    tyapply typed_body_impl; last first. {
      (* x as an owned place; its element i, as a slice; its element j *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]); apply tctx_own_to_oplace. }
      tyapply type_seq.
      { apply (type_unfold_vplace_asslice_instr _ _ _ vx 4 (POwn 48 PHole) At);
          solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_asslice_split_path_instr _ _ _ vx 4 (POwn 48 PHole) PHole At vi);
          [done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_asslice_split_const_instr _ _ _ vx 4 (POwn 48 PHole) (Ko1 vi) At 1);
          [done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_asslice_subslice_to_array_instr _ _ _ vx 4 (POwn 48 PHole) (Ko2 vi) At 1);
          [done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_unfold_vplace_asslice_instr _ _ _ vx 3 (POwn 48 (Ko vi PHole)) i32t);
          solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_asslice_split_path_instr _ _ _ vx 3 (POwn 48 (Ko vi PHole)) PHole i32t vj);
          [done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_asslice_split_const_instr _ _ _ vx 3 (POwn 48 (Ko vi PHole)) (Ki1 vj) i32t 1);
          [done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_asslice_subslice_to_array_instr _ _ _ vx 3 (POwn 48 (Ko vi PHole)) (Ki2 vj) i32t 1);
          [done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      simpl.
      (* let r = x[i][j] *)
      tyapply type_let.
      { rewrite -Kij_vexpr.
        apply (type_read_place_instr _ _ _ vx (Kij vi vj) (OfTy i32t) i32t static);
          [by constructor|apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vr). simpl_subst.
      (* x[i][j] = v *)
      tyapply type_seq.
      { rewrite -Kij_vexpr.
        eapply (type_write_place_instr _ _ _ vx vv (Kij vi vj) (OfTy i32t) i32t);
          [by apply pctx_wty_same|apply resolve_just|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* fold back, return (x, r) *)
      tyapply type_seq.
      { apply (type_vplace_asslice_array_to_subslice_instr _ _ _ vx 3 (POwn 48 (Ko vi PHole)) (Ki2 vj) i32t 1);
          [done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_asslice_join_const_instr _ _ _ vx 3 (POwn 48 (Ko vi PHole)) (Ki1 vj) i32t 1);
          [done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_asslice_join_path_instr _ _ _ vx 3 (POwn 48 (Ko vi PHole)) PHole i32t vj);
          [done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_fold_vplace_asslice_instr _ _ _ vx 3 (POwn 48 (Ko vi PHole)) i32t);
          solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_asslice_array_to_subslice_instr _ _ _ vx 4 (POwn 48 PHole) (Ko2 vi) At 1);
          [done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_asslice_join_const_instr _ _ _ vx 4 (POwn 48 PHole) (Ko1 vi) At 1);
          [done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_asslice_join_path_instr _ _ _ vx 4 (POwn 48 PHole) PHole At vi);
          [done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_fold_vplace_asslice_instr _ _ _ vx 4 (POwn 48 PHole) At);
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
    intros post [[[l bs] a] [i [j [v []]]]] mask π [Hi [Hj Hspec]].
    rewrite /trans_upper /trans_tail /trans_lower /ret_az2 /=.
    destruct a as [[a00 [a01 [a02 []]]] [[a10 [a11 [a12 []]]] [[a20 [a21 [a22 []]]]
      [[a30 [a31 [a32 []]]] []]]]]. simpl in *.
    split; [lia|]. intros ->.
    have Hi': (Z.to_nat i < 4)%nat by lia. have Hj': (Z.to_nat j < 3)%nat by lia.
    destruct (Z.to_nat i) as [|[|[|[|?]]]]; [..|lia]; simpl in *;
      (split; [lia|]); (split; [done|]); (split; [lia|]); intros ->;
      (destruct (Z.to_nat j) as [|[|[|?]]]; [..|lia]); simpl in *;
      (split; [lia|]); (split; [done|]); intros _ fb _; by apply Hspec.
  Qed.
  (** ** [s.b[i]] on a [Box<S>], [S] a struct with an array field *)

  (* [S]: a [repr(C)] struct of an [i32] and an [[i32; 3]] (offsets 0 and 4, 16 bytes). *)
  Local Definition Sl : syn_typel := [i32ₛ; Aₛ].
  Local Definition SL := c_layout [MInt i32; array_mty (MInt i32) 3].
  Local Definition St := struct_ty SL +[i32t; At].
  Local Definition Sₛ := structₛ SL Sl.

  (** The field [s.b], with the context [K] inside it. *)
  Notation Kb K := (PField SL +[OfTy i32t] K +[]).
  Notation Kbi vi := (POwn 16 (Kb (PAsSlice 3 i32t (PConcatR (SliceLty i32t)
    (PConcatL (PElem (𝔄:=i32ₛ) 0%Z PHole) (SliceLty i32t) (ConstLength 1))
    (VariableLength (of_val vi)))))).

  Lemma Kbi_vexpr (vs vi: val) :
    pctx_vexpr (Kbi vi) vs = (vs +ₗ #(struct_off SL Sl 1) +ₗ vi * #(syn_bsize i32ₛ))%E.
  Proof. by rewrite /= !eval_path_of_val. Qed.

  (*
  ```
  #[repr(C)] struct S { a: i32, b: [i32; 3] }
  fn set_at(mut s: Box<S>, i: usize) -> Box<S> { let a = s.a; s.b[i] = a; s }
  ```
  *)
  Definition set_at : expr := (
    let: "a" := !ᶜ{MInt i32} ("s" +ₗ #(struct_off SL Sl 0)) in                    (* s.a *)
    Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;;               (* s.b as a slice; s.b[i] *)
    ("s" +ₗ #(struct_off SL Sl 1) +ₗ "i" * #(syn_bsize i32ₛ)) <-{MInt i32} "a";;   (* s.b[i] = a *)
    Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;;               (* fold s.b back *)
    jump: "return" ["s"])%E.

  Definition ret_s : predl_trans' [boxₛ Sₛ] (boxₛ Sₛ) := λ post '-[r], post r.

  Lemma set_at_type ϝ (k vs vi: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 1, +[vhd v ◁ᵥ own_ty 16 St] } ret_s]
        +[vs ◁ᵥ own_ty 16 St; vi ◁ᵥ int_ty usize]
        (subst "return" k (subst "s" vs (subst "i" vi set_at)))
        (λ post '-[((l, _), -[a; b]); i], λ mask π, ((i < 3)%Z ∧ ∀ fb,
          post ((l, fb), -[a; parray_set 3 b (<[Z.to_nat i := a]> (array_to_list b))]) mask π)%type).
  Proof.
    rewrite /set_at. simpl_subst.
    tyapply typed_body_impl; last first. {
      (* s as an owned place, the struct unfolded *)
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_trans; [eapply (tctx_incl_frame_r +[_] +[_]); apply tctx_own_to_oplace|].
        eapply (tctx_incl_frame_r +[_] +[_]).
        apply (tctx_unfold_oplace_struct _ _ _ _ SL PHole +[i32t; At]). }
      (* s.a *)
      tyapply type_let.
      { apply (type_read_place_instr _ _ _ vs (POwn 16 (PField SL +[] PHole +[OfTy At]))
          (OfTy i32t) i32t static); [by constructor|apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (va). simpl_subst.
      (* s.b as a slice; its element i *)
      tyapply type_seq.
      { apply (type_unfold_vplace_asslice_instr _ _ _ vs 3 (POwn 16 (Kb PHole)) i32t);
          solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_asslice_split_path_instr _ _ _ vs 3 (POwn 16 (Kb PHole)) PHole i32t vi);
          [done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_asslice_split_const_instr _ _ _ vs 3 (POwn 16 (Kb PHole)) (Ki1 vi) i32t 1);
          [done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_asslice_subslice_to_array_instr _ _ _ vs 3 (POwn 16 (Kb PHole)) (Ki2 vi) i32t 1);
          [done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* s.b[i] = a *)
      tyapply type_seq.
      { rewrite -Kbi_vexpr.
        eapply (type_write_place_instr _ _ _ vs va (Kbi vi) (OfTy i32t) i32t);
          [by apply pctx_wty_same|apply resolve_just|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* fold back, return s *)
      tyapply type_seq.
      { apply (type_vplace_asslice_array_to_subslice_instr _ _ _ vs 3 (POwn 16 (Kb PHole)) (Ki2 vi) i32t 1);
          [done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_asslice_join_const_instr _ _ _ vs 3 (POwn 16 (Kb PHole)) (Ki1 vi) i32t 1);
          [done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_asslice_join_path_instr _ _ _ vs 3 (POwn 16 (Kb PHole)) PHole i32t vi);
          [done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_fold_vplace_asslice_instr _ _ _ vs 3 (POwn 16 (Kb PHole)) i32t);
          solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_trans;
          [eapply (tctx_incl_frame_r +[_] +[_]); apply (tctx_fold_oplace_struct _ _ _ _ SL PHole +[i32t; At])|].
        eapply (tctx_incl_frame_r +[_] +[_]); apply tctx_oplace_to_own. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { apply resolve_tctx_just. }
      { reflexivity. }
    }
    intros post [[[l bs] [a [b []]]] [i []]] mask π [Hi Hspec].
    rewrite /trans_upper /trans_tail /trans_lower /ret_s /=.
    destruct b as [b0 [b1 [b2 []]]]. simpl in *.
    split; [lia|]. intros ->.
    have Hi': (Z.to_nat i < 3)%nat by lia.
    destruct (Z.to_nat i) as [|[|[|?]]]; [..|lia]; simpl in *;
      (split; [lia|]); (split; [done|]); intros _ fb _; apply Hspec.
  Qed.
  (** ** [x[i][j]] on a [Box<[Box<[i32; 3]>; 2]>]: an array below a box in a slice *)

  Local Definition Bt := own_ty 12 At.
  Local Definition BAt := array_ty 2 Bt.
  Local Definition BAₛ := arrayₛ 2 (boxₛ Aₛ).

  (** The slice steps of the outer slice, and the element [x[i]] (a box), with the context [K]
      inside it. *)
  Notation Kb1 vi := (PConcatR (SliceLty Bt) PHole (VariableLength (of_val vi))).
  Notation Kb2 vi := (PConcatR (SliceLty Bt)
    (PConcatL PHole (SliceLty Bt) (ConstLength 1)) (VariableLength (of_val vi))).
  Notation Kbo vi K := (PAsSlice 2 Bt (PConcatR (SliceLty Bt)
    (PConcatL (PElem (𝔄:=boxₛ Aₛ) ((inhabitant, []), -[0%Z; 0%Z; 0%Z]) K) (SliceLty Bt) (ConstLength 1))
    (VariableLength (of_val vi)))).
  Notation Kbij vi vj := (POwn 16 (Kbo vi (POwn 12 (PAsSlice 3 i32t (PConcatR (SliceLty i32t)
    (PConcatL (PElem (𝔄:=i32ₛ) 0%Z PHole) (SliceLty i32t) (ConstLength 1))
    (VariableLength (of_val vj))))))).

  Lemma Kbij_vexpr (vx vi vj: val) :
    pctx_vexpr (Kbij vi vj) vx =
      (Load Na1Ord MPtr (vx +ₗ vi * #(syn_bsize (boxₛ Aₛ))) +ₗ vj * #(syn_bsize i32ₛ))%E.
  Proof. by rewrite /= !eval_path_of_val. Qed.

  (** The model of a [[Box<[i32; 3]>; 2]] as a list of lists. *)
  Local Definition b2l (a: ~~BAₛ) : list (list Z) :=
    (λ b: ~~(boxₛ Aₛ), array_to_list b.2) <$> array_to_list a.

  (*
  ```
  fn get_at2(x: Box<[Box<[i32; 3]>; 2]>, i: usize, j: usize) -> (Box<[Box<[i32; 3]>; 2]>, i32) {
      let r = x[i][j];   // through the box x[i]
      (x, r)
  }
  ```
  *)
  Definition get_at2 : expr := (
    Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;;               (* x[i] (a box) *)
    Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;;               (* its element j *)
    let: "r" := !ᶜ{MInt i32} (Load Na1Ord MPtr ("x" +ₗ "i" * #(syn_bsize (boxₛ Aₛ)))
      +ₗ "j" * #(syn_bsize i32ₛ)) in
    Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;;               (* fold x[i] back *)
    Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;;               (* fold x back *)
    jump: "return" ["x"; "r"])%E.

  Definition ret_bz : predl_trans' [boxₛ BAₛ; i32ₛ] (Π! [boxₛ BAₛ; i32ₛ]) :=
    λ post '-[a; z], post -[a; z].

  Lemma get_at2_type ϝ (k vx vi vj: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 2, +[vhd v ◁ᵥ own_ty 16 BAt; vhd (vtl v) ◁ᵥ i32t] } ret_bz]
        +[vx ◁ᵥ own_ty 16 BAt; vi ◁ᵥ int_ty usize; vj ◁ᵥ int_ty usize]
        (subst "return" k (subst "x" vx (subst "i" vi (subst "j" vj get_at2))))
        (λ post '-[((l, _), a); i; j], λ mask π, ((i < 2)%Z ∧ (j < 3)%Z ∧
          let ai := array_to_list a !!! Z.to_nat i in ∀ fbi fb,
          post -[((l, fb), parray_set 2 a (<[Z.to_nat i := ((bx_loc ai, fbi), bx_val ai)]>
              (array_to_list a))); b2l a !!! Z.to_nat i !!! Z.to_nat j] mask π)%type).
  Proof.
    rewrite /get_at2. simpl_subst.
    tyapply typed_body_impl; last first. {
      (* x as an owned place; its element i (a box), unfolded; its element j *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]); apply tctx_own_to_oplace. }
      tyapply type_seq.
      { apply (type_unfold_vplace_asslice_instr _ _ _ vx 2 (POwn 16 PHole) Bt);
          solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_asslice_split_path_instr _ _ _ vx 2 (POwn 16 PHole) PHole Bt vi);
          [done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_asslice_split_const_instr _ _ _ vx 2 (POwn 16 PHole) (Kb1 vi) Bt 1);
          [done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_asslice_subslice_to_array_instr _ _ _ vx 2 (POwn 16 PHole) (Kb2 vi) Bt 1);
          [done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]); apply (tctx_unfold_oplace_own _ _ _ _ (Kbo vi PHole) 12 At);
          [by left|done]. }
      tyapply type_seq.
      { apply (type_unfold_vplace_asslice_instr _ _ _ vx 3 (POwn 16 (Kbo vi (POwn 12 PHole))) i32t);
          solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_asslice_split_path_instr _ _ _ vx 3 (POwn 16 (Kbo vi (POwn 12 PHole))) PHole i32t vj);
          [done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_asslice_split_const_instr _ _ _ vx 3 (POwn 16 (Kbo vi (POwn 12 PHole))) (Ki1 vj) i32t 1);
          [done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_asslice_subslice_to_array_instr _ _ _ vx 3 (POwn 16 (Kbo vi (POwn 12 PHole))) (Ki2 vj) i32t 1);
          [done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      simpl.
      (* let r = x[i][j] *)
      tyapply type_let.
      { rewrite -Kbij_vexpr.
        apply (type_read_place_instr _ _ _ vx (Kbij vi vj) (OfTy i32t) i32t static);
          [by constructor|apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vr). simpl_subst.
      (* fold back, return (x, r) *)
      tyapply type_seq.
      { apply (type_vplace_asslice_array_to_subslice_instr _ _ _ vx 3 (POwn 16 (Kbo vi (POwn 12 PHole))) (Ki2 vj) i32t 1);
          [done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_asslice_join_const_instr _ _ _ vx 3 (POwn 16 (Kbo vi (POwn 12 PHole))) (Ki1 vj) i32t 1);
          [done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_asslice_join_path_instr _ _ _ vx 3 (POwn 16 (Kbo vi (POwn 12 PHole))) PHole i32t vj);
          [done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_fold_vplace_asslice_instr _ _ _ vx 3 (POwn 16 (Kbo vi (POwn 12 PHole))) i32t);
          solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]); apply (tctx_fold_oplace_own _ _ _ _ (Kbo vi PHole) 12 At). }
      tyapply type_seq.
      { apply (type_vplace_asslice_array_to_subslice_instr _ _ _ vx 2 (POwn 16 PHole) (Kb2 vi) Bt 1);
          [done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_asslice_join_const_instr _ _ _ vx 2 (POwn 16 PHole) (Kb1 vi) Bt 1);
          [done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_asslice_join_path_instr _ _ _ vx 2 (POwn 16 PHole) PHole Bt vi);
          [done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_fold_vplace_asslice_instr _ _ _ vx 2 (POwn 16 PHole) Bt);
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
    intros post [[[l bs] a] [i [j []]]] mask π [Hi [Hj Hspec]].
    rewrite /trans_upper /trans_tail /trans_lower /ret_bz /=.
    destruct a as [[[l0 b0] [a00 [a01 [a02 []]]]] [[[l1 b1] [a10 [a11 [a12 []]]]] []]]. simpl in *.
    split; [lia|]. intros ->.
    have Hi': (Z.to_nat i < 2)%nat by lia. have Hj': (Z.to_nat j < 3)%nat by lia.
    destruct (Z.to_nat i) as [|[|?]]; [..|lia]; simpl in *;
      (split; [lia|]); (split; [done|]); (split; [lia|]); intros ->;
      (destruct (Z.to_nat j) as [|[|[|?]]]; [..|lia]); simpl in *;
      (split; [lia|]); (split; [done|]); apply Hspec.
  Qed.
End slice_nested.
