From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int value_ctx own shr_bor uniq_bor slice
  tstruct tstruct_place place_own place_puniq place_resolve place_read place_write place_share
  place_slice slice_own_place place_fat.
From lrust.typing Require Import uniq_util place_shr. From lrust.typing Require Import tyapply.
From lrust.typing.examples Require Import tstruct.
From lrust.lang.lib Require Import new_delete.
From lrust.lang Require Import lang notation.
From lrust.typing Require Import place_proj_cases.
Set Default Proof Using "Type".

(** * Boxes of structs with a slice tail as places

For [struct S { len: usize, data: [i32] }] ([S_ty] of [examples/tstruct.v]), a box
[b: Box<S>] is the place [b ◁ₗown{0} GStructLty S_head true +[OfTy usize; SliceLty i32]] of its
head field and of the slice place of its tail ([tctx_own_to_oplace_gen], [tctx_unfold_oplace_tstruct],
[tctx_oplace_tstruct_tail_to_slice]; [design_docs/layout-meta-and-slices.md] §13.4). The field [b.len] is the hole of [Klen ld]
(address [Proj 0 b +ₗ #S_len_off]); the slice place of the tail is split at a runtime index [i]
and at [1] at the hole of [Ktl = POwn 0 (GPField S_head true +[OfTy usize] PHole +[])]
([type_vplace_slice_split_path_instr], [type_vplace_slice_split_const_instr],
[type_vplace_slice_subslice_to_array_instr]), and the
element [b.data[i]] is the hole of [Kel lh vi] (address [Proj 0 b +ₗ #S_data_off +ₗ i * #4]).
The generic place rules read, write, move, borrow and share these holes; the place is folded
back in reverse order and is the box again ([tctx_oplace_tstruct_slice_to_tail],
  [tctx_fold_oplace_tstruct], [tctx_oplace_to_own]).
- [replace_at]: [b.len] and [b.data[i]] are read and written; the box is returned;
- [set_mut]: [&mut b.len] at a local lifetime; [b.data[i]] is written while [b.len] is
  borrowed, then [b.len] through the borrow; the lifetime ends, [b.len] is unblocked, and the
  box is returned;
- [take_get_free]: [b.len] is moved out (leaving [Moved]) and written again; [&b.data[i]] at a
  local lifetime, read through; the lifetime ends, and the box is freed
  ([type_delete_own_tstruct_instr], with MiniRust's [ComputeSize] of [S]). *)

Section tstruct_place_example.
  Context `{!typeG Σ}.

  Local Lemma list_match_id {A} (M: list A) : match M with [] => [] | y :: ys => y :: ys end = M.
  Proof. by destruct M. Qed.

  Notation i32t := (int_ty i32).
  Notation i32ₛ := (intₛ i32).
  Notation usizet := (int_ty usize).
  Local Definition Sₛ := tstructₛ S_head ([intₛ usize] ++ [sliceₛ i32ₛ]).

  (** [Kd lh K]: the context [K] in the tail [data] of the place of [S], whose field [len] is
      [lh]; the slice steps of the tail (at the hole of [Ktl]): [data[..i]] and [data[i..]]; in [data[i..]],
      [data[i..i+1]] and [data[i+1..]]. *)
  Notation Kd lh K := (GPField S_head true +[lh] K +[]).
  Notation Ks1 vi := (PConcatR (SliceLty i32t) PHole (VariableLength (of_val vi))).
  Notation Ks2 vi := (PConcatR (SliceLty i32t)
    (PConcatL PHole (SliceLty i32t) (ConstLength 1)) (VariableLength (of_val vi))).
  (** The tail [b.data] of the box. *)
  Notation Ktl := (POwn 0 (Kd (OfTy usizet) (PHole (𝔅:=sliceₛ i32ₛ)))).
  (** The element [b.data[i]], and the field [b.len] whose sibling (the tail) is [ld]. *)
  Notation Kel lh vi := (POwn 0 (Kd lh (PConcatR (SliceLty i32t)
    (PConcatL (PElem (0%Z: ~~ i32ₛ) PHole) (SliceLty i32t) (ConstLength 1))
    (VariableLength (of_val vi))))).
  Notation Klen ld := (POwn 0 (GPField S_head true +[] (PHole (𝔅:=intₛ usize)) +[ld])).
  (** The tail split at [i] and [1]. *)
  Notation Dsplit vi := (ConcatLty (SliceLty i32t)
    (ConcatLty (ArrayLty 1 (OfTy i32t)) (SliceLty i32t) (ConstLength 1)) (VariableLength (of_val vi))).

  Lemma Klen_vexpr (ld: lty (sliceₛ i32ₛ)) (vb: val) :
    pctx_vexpr (Klen ld) vb = BinOp OffsetOp (Proj 0 vb) (MLit (VInt (Z.of_nat S_len_off))).
  Proof. by rewrite /= S_goffs_len. Qed.
  Lemma Kel_vexpr (lh: lty (intₛ usize)) (vb vi: val) :
    pctx_vexpr (Kel lh vi) vb = BinOp OffsetOp (BinOp OffsetOp (Proj 0 vb)
      (MLit (VInt (Z.of_nat S_data_off)))) (BinOp MultOp vi (MLit (VInt (Z.of_nat (syn_bsize i32ₛ))))).
  Proof. by rewrite /= S_goffs_data eval_path_of_val. Qed.

  Definition ret_bnz : predl_trans' [boxₛ Sₛ; intₛ usize; i32ₛ] (Π! [boxₛ Sₛ; intₛ usize; i32ₛ]) :=
    λ post '-[b; n; z], post -[b; n; z].

  (*
  ```
  fn replace_at(mut b: Box<S>, i: usize, v: i32, m: usize) -> (Box<S>, usize, i32) {
      let n = b.len; b.len = m;         // read and write the head field
      let r = b.data[i]; b.data[i] = v; // read and write element i of the tail
      (b, n, r)
  }
  ```
  *)
  Definition replace_at : expr := (
    Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;;                       (* data split at i and 1 *)
    let: "n" := !ᶜ{MInt usize} (tstruct_field "b" S_len_off) in
    tstruct_field "b" S_len_off <-{MInt usize} "m";;
    let: "r" := !ᶜ{MInt i32} (tstruct_elem "b" S_data_off "i" (syn_bsize i32ₛ)) in
    tstruct_elem "b" S_data_off "i" (syn_bsize i32ₛ) <-{MInt i32} "v";;
    Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;;                       (* fold the slice place *)
    jump: "return" ["b"; "n"; "r"])%E.

  Lemma replace_at_type ϝ (k vb vi vv vm: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 3, +[vhd v ◁ᵥ own_ty 0 S_ty; vhd (vtl v) ◁ᵥ usizet;
            vhd (vtl (vtl v)) ◁ᵥ i32t] } ret_bnz]
        +[vb ◁ᵥ own_ty 0 S_ty; vi ◁ᵥ usizet; vv ◁ᵥ i32t; vm ◁ᵥ usizet]
        (subst "return" k (subst "b" vb (subst "i" vi (subst "v" vv (subst "m" vm replace_at)))))
        (λ post '-[((l, _), x); i; v; m], λ mask π, (((Z.to_nat i < length (phd (ptl x)))%nat ∧ ∀ fb,
          post -[((l, fb), -[m; <[Z.to_nat i := v]> (phd (ptl x))]); phd x; phd (ptl x) !!! Z.to_nat i]
            mask π) : Prop)).
  Proof.
    rewrite /replace_at /tstruct_field /tstruct_elem. simpl_subst.
    tyapply typed_body_impl; last first. {
      (* b as a place; the element i of its tail *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]); (eapply tctx_incl_trans; [apply tctx_own_to_oplace_gen; by right|]; eapply tctx_incl_trans; [by apply (tctx_unfold_oplace_tstruct _ _ _ _ S_head PHole (+[usizet]: typel [intₛ usize]) i32t)|]; by apply (tctx_oplace_tstruct_tail_to_slice _ _ _ _ S_head PHole)). }
      (* the tail split at i and 1 *)
      tyapply type_seq.
      { apply (type_vplace_slice_split_path_instr _ _ _ vb Ktl PHole i32t vi);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_split_const_instr _ _ _ vb Ktl (Ks1 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_subslice_to_array_instr _ _ _ vb Ktl (Ks2 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      simpl.
      (* let n = b.len *)
      tyapply type_let.
      { rewrite -(Klen_vexpr (Dsplit vi)).
        apply (type_read_place_instr _ _ _ vb (Klen (Dsplit vi)) (OfTy usizet) usizet static);
          [by constructor|apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vn). simpl_subst.
      (* b.len = m *)
      tyapply type_seq.
      { rewrite -(Klen_vexpr (Dsplit vi)).
        eapply (type_write_place_instr _ _ _ vb vm (Klen (Dsplit vi)) (OfTy usizet) usizet);
          [by apply pctx_wty_same|apply resolve_just|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* let r = b.data[i] *)
      tyapply type_let.
      { rewrite -(Kel_vexpr (OfTy usizet)).
        apply (type_read_place_instr _ _ _ vb (Kel (OfTy usizet) vi) (OfTy i32t) i32t static);
          [by constructor|apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vr). simpl_subst.
      (* b.data[i] = v *)
      tyapply type_seq.
      { rewrite -(Kel_vexpr (OfTy usizet)).
        eapply (type_write_place_instr _ _ _ vb vv (Kel (OfTy usizet) vi) (OfTy i32t) i32t);
          [by apply pctx_wty_same|apply resolve_just|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* fold back, return (b, n, r) *)
      tyapply type_seq.
      { apply (type_vplace_slice_array_to_subslice_instr _ _ _ vb Ktl (Ks2 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_join_const_instr _ _ _ vb Ktl (Ks1 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_join_path_instr _ _ _ vb Ktl PHole i32t vi);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_; _] +[_; _]). eapply (tctx_incl_frame_r +[_] +[_]);
          (eapply tctx_incl_trans; [by apply (tctx_oplace_tstruct_slice_to_tail _ _ _ _ S_head PHole)|]; eapply tctx_incl_trans; [by apply (tctx_fold_oplace_tstruct _ _ _ _ S_head PHole (+[usizet]: typel [intₛ usize]) i32t)|]; apply tctx_oplace_to_own). }
      simpl. fold S_ty.
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { apply resolve_tctx_cons_just. apply resolve_tctx_nil. }
      { reflexivity. }
    }
    intros post [[[l bs] x] [i [v [m []]]]] mask π [Hi Hp].
    destruct x as [n [xs []]].
    rewrite /trans_upper /trans_tail /trans_lower /ret_bnz /=. simpl in Hi, Hp.
    split; [lia|]. intros Hk. rewrite Hk.
    destruct (lookup_lt_is_Some_2 xs (Z.to_nat i) Hi) as [x Hx].
    rewrite (drop_S xs x (Z.to_nat i) Hx) /=.
    split; [lia|]. split; [done|]. intros _ fb1 _ _ fb _.
    rewrite insert_take_drop // (list_lookup_total_correct _ _ _ Hx) in Hp.
    rewrite !list_match_id !take_drop drop_0. exact (Hp _).
  Qed.

  (*
  ```
  fn set_mut(mut b: Box<S>, i: usize, v: i32, m: usize) -> Box<S> {
      'β: { let e = &mut b.len; b.data[i] = v; *e = m; }  // the sibling is written while
                                                         // b.len is borrowed
      b
  }
  ```
  *)
  Definition ret_b : predl_trans' [boxₛ Sₛ] (boxₛ Sₛ) := λ post '-[b], post b.

  Definition set_mut : expr := (
    Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;;               (* data split at i and 1 *)
    Newlft;;                                                      (* β *)
    let: "e" := &ᵘ (tstruct_field "b" S_len_off) in               (* &mut b.len, at β *)
    tstruct_elem "b" S_data_off "i" (syn_bsize i32ₛ) <-{MInt i32} "v";;  (* b.data[i] = v *)
    Skip;;                                                        (* e as a place *)
    "e" <-{MInt usize} "m";;                                      (* *e = m *)
    Skip;;                                                        (* drop e *)
    Endlft;;                                                      (* end β: unblock b.len *)
    Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;;               (* fold the slice place *)
    jump: "return" ["b"])%E.

  Lemma set_mut_type ϝ (k vb vi vv vm: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ own_ty 0 S_ty] } ret_b]
        +[vb ◁ᵥ own_ty 0 S_ty; vi ◁ᵥ usizet; vv ◁ᵥ i32t; vm ◁ᵥ usizet]
        (subst "return" k (subst "b" vb (subst "i" vi (subst "v" vv (subst "m" vm set_mut)))))
        (λ post '-[((l, _), x); i; v; m], λ mask π, (((Z.to_nat i < length (phd (ptl x)))%nat ∧ ∀ fb,
          post ((l, fb), -[m; <[Z.to_nat i := v]> (phd (ptl x))]) mask π) : Prop)).
  Proof.
    rewrite /set_mut /tstruct_field /tstruct_elem. simpl_subst.
    tyapply typed_body_impl; last first. {
      (* b as a place; the element i of its tail *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]); (eapply tctx_incl_trans; [apply tctx_own_to_oplace_gen; by right|]; eapply tctx_incl_trans; [by apply (tctx_unfold_oplace_tstruct _ _ _ _ S_head PHole (+[usizet]: typel [intₛ usize]) i32t)|]; by apply (tctx_oplace_tstruct_tail_to_slice _ _ _ _ S_head PHole)). }
      (* the tail split at i and 1 *)
      tyapply type_seq.
      { apply (type_vplace_slice_split_path_instr _ _ _ vb Ktl PHole i32t vi);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_split_const_instr _ _ _ vb Ktl (Ks1 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_subslice_to_array_instr _ _ _ vb Ktl (Ks2 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      simpl.
      tyapply (type_newlft []). iIntros (β).
      (* &mut b.len, at β *)
      tyapply type_let.
      { rewrite -(Klen_vexpr (Dsplit vi)).
        apply (type_borrow_place_instr _ _ _ vb (Klen (Dsplit vi)) β usizet); [done|solve_typing..]. }
      { solve_typing. } { reflexivity. }
      iIntros (ve). simpl_subst.
      (* b.data[i] = v, while b.len is borrowed *)
      tyapply type_seq.
      { rewrite -(Kel_vexpr (UniqBlocked usizet β)).
        eapply (type_write_place_instr _ _ _ vb vv (Kel (UniqBlocked usizet β) vi) (OfTy i32t) i32t);
          [by apply pctx_wty_same|apply resolve_just|solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      (* *e = m, through e as a place; drop e *)
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ ve β usizet). }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ ve vm (PUniq β PHole) (OfTy usizet) usizet);
          [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_vplace_to_uniq. }
      tyapply type_seq.
      { apply (type_resolve_val_instr ve (&uniq{β} usizet)). apply uniq_bor.uniq_resolve. solve_typing. }
      { solve_typing. } { reflexivity. }
      (* end β: unblock b.len *)
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { simpl. eapply unblock_tctx_impl; last first.
        { apply (unblock_tctx_oplace _ 0 β (GPField S_head true +[] PHole +[Dsplit vi]) usizet);
            [solve_typing|]. apply unblock_tctx_nil. }
        intros π xl xl' H. exact H. }
      simpl.
      (* fold back, return b *)
      tyapply type_seq.
      { apply (type_vplace_slice_array_to_subslice_instr _ _ _ vb Ktl (Ks2 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_join_const_instr _ _ _ vb Ktl (Ks1 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_join_path_instr _ _ _ vb Ktl PHole i32t vi);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_; _] +[_; _]). eapply (tctx_incl_frame_r +[_] +[_]);
          (eapply tctx_incl_trans; [by apply (tctx_oplace_tstruct_slice_to_tail _ _ _ _ S_head PHole)|]; eapply tctx_incl_trans; [by apply (tctx_fold_oplace_tstruct _ _ _ _ S_head PHole (+[usizet]: typel [intₛ usize]) i32t)|]; apply tctx_oplace_to_own). }
      simpl. fold S_ty.
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { apply resolve_tctx_cons_just. apply resolve_tctx_nil. }
      { reflexivity. }
    }
    intros post [[[l bs] x] [i [v [m []]]]] mask π [Hi Hp].
    destruct x as [n [xs []]].
    (* [cbn], not [simpl]: [simpl] takes minutes on these terms. *)
    rewrite /trans_upper /trans_tail /trans_lower /ret_b. cbn. cbn in Hi, Hp.
    split; [lia|]. intros Hk. rewrite Hk.
    destruct (lookup_lt_is_Some_2 xs (Z.to_nat i) Hi) as [x Hx].
    rewrite (drop_S xs x (Z.to_nat i) Hx). cbn.
    split; [lia|]. split; [done|].
    intros [[[[[l1 w1] ζi] d1] g1] idx1] Hc1 _ fb _ _ fb0 _ d g idx Hres
      [[[[l' bs'] [n' [xs' []]]] ζm'] []] (Hw & _ & Hfin & _).
    rewrite /pctx_wset in Hw. cbn in Hw.
    have Hl' := f_equal (λ t, t.1.1) Hw. have Hxs' := f_equal (λ t, phd (ptl t.2)) Hw.
    cbn in Hl', Hxs'. subst l'.
    rewrite !list_match_id !take_drop in Hxs'. subst xs'. cbn in Hfin, Hres.
    have Hv : n' = m.
    { rewrite Hfin /oplace_blk_fin. cbn. rewrite -Hres. apply (uniq_util.uniq_prvar_app_irrel (𝔄:=intₛ usize)). }
    cbn. rewrite Hv -insert_take_drop //.
  Qed.

  (*
  ```
  fn take_get_free(mut b: Box<S>, i: usize, m: usize) -> (usize, i32) {
      let n = b.len;                      // moved out
      b.len = m;                          // written again
      let r = { let s = &b.data[i]; *s }; // a shared borrow of b.data[i] at γ
      drop(b);                            // the box is freed
      (n, r)
  }
  ```
  (the pair is returned as two values)
  *)
  Definition ret_nz : predl_trans' [intₛ usize; i32ₛ] (Π! [intₛ usize; i32ₛ]) :=
    λ post '-[n; z], post -[n; z].

  (** The head layout of [S], for MiniRust's [ComputeSize] in [delete]. *)
  Local Definition S_hlay := tstruct_lay S_head [intₛ usize].

  Definition take_get_free : expr := (
    Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;;                 (* data split at i and 1 *)
    let: "n" := !ᵐ{MInt usize} (tstruct_field "b" S_len_off) in     (* move b.len out *)
    tstruct_field "b" S_len_off <-{MInt usize} "m";;                (* b.len = m *)
    Newlft;;                                                        (* γ *)
    let: "s" := &ˢ (tstruct_elem "b" S_data_off "i" (syn_bsize i32ₛ)) in  (* &b.data[i], at γ *)
    let: "r" := Load Na1Ord (MInt i32) "s" in                       (* *s *)
    Endlft;;                                                        (* end γ: unblock b.data[i] *)
    Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;;                 (* fold the slice place *)
    new_delete.delete [UnOp (SizeOfOp (LSTail S_hlay
      (LSSlice (ty_bsize i32t) (ty_align i32t)))) (Proj 1 "b"); #(ty_align S_ty); Proj 0 "b"];;
    jump: "return" ["n"; "r"])%E.

  Lemma take_get_free_type ϝ (k vb vi vm: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 2, +[vhd v ◁ᵥ usizet; vhd (vtl v) ◁ᵥ i32t] } ret_nz]
        +[vb ◁ᵥ own_ty 0 S_ty; vi ◁ᵥ usizet; vm ◁ᵥ usizet]
        (subst "return" k (subst "b" vb (subst "i" vi (subst "m" vm take_get_free))))
        (λ post '-[(_, x); i; m], λ mask π, ((Z.to_nat i < length (phd (ptl x)))%nat ∧
          post -[phd x; phd (ptl x) !!! Z.to_nat i] mask π : Prop)).
  Proof.
    rewrite /take_get_free /tstruct_field /tstruct_elem.
    set (a := ty_align S_ty). simpl_subst. subst a.
    tyapply typed_body_impl; last first. {
      (* b as a place; the element i of its tail *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]); (eapply tctx_incl_trans; [apply tctx_own_to_oplace_gen; by right|]; eapply tctx_incl_trans; [by apply (tctx_unfold_oplace_tstruct _ _ _ _ S_head PHole (+[usizet]: typel [intₛ usize]) i32t)|]; by apply (tctx_oplace_tstruct_tail_to_slice _ _ _ _ S_head PHole)). }
      (* the tail split at i and 1 *)
      tyapply type_seq.
      { apply (type_vplace_slice_split_path_instr _ _ _ vb Ktl PHole i32t vi);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_split_const_instr _ _ _ vb Ktl (Ks1 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_subslice_to_array_instr _ _ _ vb Ktl (Ks2 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      simpl.
      (* move b.len out *)
      tyapply type_let.
      { rewrite -(Klen_vexpr (Dsplit vi)).
        apply (type_move_place_instr _ _ _ vb (Klen (Dsplit vi)) usizet). }
      { solve_typing. } { reflexivity. }
      iIntros (vn). simpl_subst.
      (* b.len = m *)
      tyapply type_seq.
      { rewrite -(Klen_vexpr (Dsplit vi)).
        eapply (type_write_place_instr _ _ _ vb vm (Klen (Dsplit vi)) (Moved usizet) usizet);
          [apply pctx_wty_moved; done|apply lty_wres_moved|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply (type_newlft []). iIntros (γ).
      (* &b.data[i], at γ *)
      tyapply type_let.
      { rewrite -(Kel_vexpr (OfTy usizet)).
        eapply (type_share_place_instr _ _ _ vb (Kel (OfTy usizet) vi) γ (OfTy i32t) i32t);
          [done|apply lty_sleaf_ofty; solve_typing|simpl; solve_typing..]. }
      { solve_typing. } { reflexivity. }
      iIntros (vs). simpl_subst.
      (* *s *)
      tyapply type_let.
      { apply (type_load_shr_ty_copy_instr γ i32t); [apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vr). simpl_subst.
      tyapply typed_body_tctx_incl. { apply tctx_incl_resolve_head. }
      (* end γ: unblock b.data[i] *)
      tyapply (type_endlft _ _ _ _ γ).
      { solve_typing. }
      { apply unblock_tctx_cons_just.
        apply (unblock_tctx_oplace_shr _ _ _ (Kd (OfTy usizet) (PConcatR (SliceLty i32t)
          (PConcatL (PElem (0%Z: ~~ i32ₛ) PHole) (SliceLty i32t) (ConstLength 1))
          (VariableLength (of_val vi)))) i32t).
        apply unblock_tctx_cons_just. apply unblock_tctx_nil. }
      (* fold back; drop b *)
      tyapply type_seq.
      { apply (type_vplace_slice_array_to_subslice_instr _ _ _ vb Ktl (Ks2 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_join_const_instr _ _ _ vb Ktl (Ks1 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_join_path_instr _ _ _ vb Ktl PHole i32t vi);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_; _] +[_; _]). eapply (tctx_incl_frame_r +[_] +[_]);
          (eapply tctx_incl_trans; [by apply (tctx_oplace_tstruct_slice_to_tail _ _ _ _ S_head PHole)|]; eapply tctx_incl_trans; [by apply (tctx_fold_oplace_tstruct _ _ _ _ S_head PHole (+[usizet]: typel [intₛ usize]) i32t)|]; apply tctx_oplace_to_own). }
      simpl. fold S_ty.
      tyapply type_seq.
      { eapply (type_delete_own_tstruct_instr 0 S_head (+[usizet]: typel [intₛ usize]) i32t vb).
        apply resolve_just. }
      { solve_typing. } { reflexivity. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { apply resolve_tctx_cons_just. apply resolve_tctx_nil. }
      { reflexivity. }
    }
    intros post [[[l bs] x] [i [m []]]] mask π [Hi Hp].
    destruct x as [n [xs []]].
    rewrite /trans_upper /trans_tail /trans_lower /ret_nz /=. simpl in Hi, Hp.
    split; [lia|]. intros Hk. rewrite Hk.
    destruct (lookup_lt_is_Some_2 xs (Z.to_nat i) Hi) as [x Hx].
    rewrite (drop_S xs x (Z.to_nat i) Hx) /=.
    split; [lia|]. split; [done|].
    intros _ fb _ [r [x' [n' []]]] (<- & -> & <- & _) _. simpl.
    by rewrite (list_lookup_total_correct _ _ _ Hx) in Hp.
  Qed.
End tstruct_place_example.
