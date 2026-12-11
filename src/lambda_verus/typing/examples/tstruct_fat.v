From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int value_ctx own shr_bor uniq_bor slice
  tstruct place_fat place_own place_puniq place_resolve place_read place_write place_share
  slice_uniq_place.
From lrust.typing Require Import uniq_util place_shr tyapply.
From lrust.typing.examples Require Import tstruct.
From lrust.lang Require Import lang notation.
From lrust.typing Require Import place_proj_cases.
Set Default Proof Using "Type".

(** * Whole-tail reborrows of boxes of structs with a slice tail

For [struct S { len: usize, data: [i32] }] ([S_ty] of [examples/tstruct.v]), a box [b: Box<S>]
is the place [b ◁ₗown{0} tstruct_fplace S_head +[usize] i32] of its head field and of its tail as
a leaf at a fat position ([tctx_own_to_oplace_gen], [tctx_unfold_oplace_tstruct]). The whole tail is borrowed
([type_borrow_place_instr]: [&mut b.data], the program is the fat pointer
[let: "f" := b in MkTuple [Proj 0 "f" +ₗ #S_data_off; Proj 1 "f"]], [pctx_vptr]: the root
pointer is evaluated once) or shared ([type_share_place_instr]:
[&b.data]); meanwhile [b.len] is read; after the lifetime the generic unblocking rule
([unblock_tctx_oplace]) gives back the tail, and the place is the box again
([tctx_fold_oplace_tstruct], [tctx_oplace_to_own]).
- [set_tail]: ['β: { let r = &mut b.data; let n = b.len; r[i] = v; } (b, n)];
- [len_tail]: ['β: { let s = &b.data; let n = b.len; s.len() }];
- [tail_shr]: [let t = &s.data; (s.len, t.len())] for [s: &S] ([type_share_place_instr] on a tail
  path below the root shared reference, [pctx_stail]). *)

Section tstruct_fat_example.
  Context `{!typeG Σ}.

  Local Lemma list_match_id {A} (M: list A) : match M with [] => [] | y :: ys => y :: ys end = M.
  Proof. by destruct M. Qed.

  Notation i32t := (int_ty i32).
  Notation i32ₛ := (intₛ i32).
  Notation usizet := (int_ty usize).
  Local Definition Sₛ := tstructₛ S_head ([intₛ usize] ++ [sliceₛ i32ₛ]).

  (** The tail [b.data] (whose sibling is [lh]) and the field [b.len] (whose sibling is [ld]). *)
  Notation Kdat lh := (GPField S_head true +[lh] (PHole (𝔅:=sliceₛ i32ₛ)) +[]).
  Notation Klen ld := (POwn 0 (GPField S_head true +[] (PHole (𝔅:=intₛ usize)) +[ld])).

  (** The fat pointer to the tail ([widen] of the root pointer, evaluated once). *)
  Lemma Kdat_vptr (lh: lty (intₛ usize)) (vb: val) :
    pctx_vptr (POwn 0 (Kdat lh)) vb =
      (let: "f" := vb in MkTuple [Proj 0 "f" +ₗ #S_data_off; Proj 1 "f"])%E.
  Proof. by rewrite /= /widen /struct_goff S_goffs_data. Qed.
  Lemma Klen_vexpr (ld: lty (sliceₛ i32ₛ)) (vb: val) :
    pctx_vexpr (Klen ld) vb = BinOp OffsetOp (Proj 0 vb) (MLit (VInt (Z.of_nat S_len_off))).
  Proof. by rewrite /= S_goffs_len. Qed.

  (** The element [r[i]] of the slice borrow [r] at [β]. *)
  Notation Ks1 vi := (PConcatR (SliceLty i32t) PHole (VariableLength (of_val vi))).
  Notation Ks2 vi := (PConcatR (SliceLty i32t)
    (PConcatL PHole (SliceLty i32t) (ConstLength 1)) (VariableLength (of_val vi))).
  Notation Kel β vi := (PUniq β (PConcatR (SliceLty i32t)
    (PConcatL (PElem (0%Z: ~~ i32ₛ) PHole) (SliceLty i32t) (ConstLength 1))
    (VariableLength (of_val vi)))).

  Lemma Kel_vexpr β (vs vi: val) :
    pctx_vexpr (Kel β vi) vs =
      BinOp OffsetOp (Proj 0 vs) (BinOp MultOp vi (MLit (VInt (Z.of_nat (syn_bsize i32ₛ))))).
  Proof. by rewrite /= eval_path_of_val. Qed.

  Definition ret_bn : predl_trans' [boxₛ Sₛ; intₛ usize] (Π! [boxₛ Sₛ; intₛ usize]) :=
    λ post '-[b; n], post -[b; n].

  (*
  ```
  fn set_tail(mut b: Box<S>, i: usize, v: i32) -> (Box<S>, usize) {
      let n = { let r: &mut [i32] = &mut b.data;   // a whole-tail reborrow
                let n = b.len;                     // the head is read meanwhile
                r[i] = v; n };
      (b, n)
  }
  ```
  *)
  Definition set_tail : expr := (
    Newlft;;                                                     (* β *)
    let: "r" := &ᵘ (let: "f" := "b" in MkTuple [Proj 0 "f" +ₗ #S_data_off; Proj 1 "f"]) in  (* &mut b.data *)
    let: "n" := !ᶜ{MInt usize} (Proj 0 "b" +ₗ #S_len_off) in    (* b.len *)
    Skip;;                                                       (* r as a place *)
    Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;;              (* its element i *)
    slice_elem "r" "i" (syn_bsize i32ₛ) <-{MInt i32} "v";;       (* r[i] = v *)
    Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;;              (* fold the slice place *)
    Skip;;                                                       (* r as a borrow *)
    Skip;;                                                       (* drop r *)
    Endlft;;                                                     (* end β: unblock b.data *)
    jump: "return" ["b"; "n"])%E.

  Lemma set_tail_type ϝ (k vb vi vv: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 2, +[vhd v ◁ᵥ own_ty 0 S_ty; vhd (vtl v) ◁ᵥ usizet] } ret_bn]
        +[vb ◁ᵥ own_ty 0 S_ty; vi ◁ᵥ usizet; vv ◁ᵥ i32t]
        (subst "return" k (subst "b" vb (subst "i" vi (subst "v" vv set_tail))))
        (λ post '-[((l, _), x); i; v], λ mask π, (((Z.to_nat i < length (phd (ptl x)))%nat ∧ ∀ fb,
          post -[((l, fb), -[phd x; <[Z.to_nat i := v]> (phd (ptl x))]); phd x] mask π) : Prop)).
  Proof.
    rewrite /set_tail /slice_elem. simpl_subst.
    tyapply typed_body_impl; last first. {
      (* b as a place, its tail a leaf *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]).
        (eapply tctx_incl_trans; [apply tctx_own_to_oplace_gen; by right|]; by apply (tctx_unfold_oplace_tstruct _ _ _ _ S_head PHole (+[usizet]: typel [intₛ usize]) i32t)). }
      tyapply (type_newlft []). iIntros (β).
      (* &mut b.data, at β *)
      tyapply type_let.
      { rewrite -(Kdat_vptr (OfTy usizet)).
        apply (type_borrow_place_instr _ _ _ vb (POwn 0 (Kdat (OfTy usizet))) β (slice_ty i32t));
          [done|solve_typing..]. }
      { solve_typing. } { reflexivity. }
      iIntros (vr). simpl_subst.
      (* let n = b.len, while b.data is borrowed *)
      tyapply type_let.
      { rewrite -(Klen_vexpr (UniqBlocked (slice_ty i32t) β)).
        eapply (typed_instr_tr_impl _ _ _ _ _ _ _
          (λ (post: predl [intₛ usize; oplaceₛ Sₛ]) (xl: plist (~~) [oplaceₛ Sₛ]),
            let '-[x] := xl in post -[phd x.1.2; x])); last first.
        { apply (type_read_place_instr _ _ _ vb (Klen (UniqBlocked (slice_ty i32t) β)) (OfTy usizet) usizet static);
            [by constructor|apply _|solve_typing]. }
        intros ? [? []] ?? H. exact H. }
      { solve_typing. } { reflexivity. }
      iIntros (vn). simpl_subst.
      (* r as a place; its element i *)
      tyapply type_seq. { apply (type_uniq_slice_to_vplace_instr _ _ _ vr β i32t). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_split_path_instr _ _ _ vr (PUniq β PHole) PHole i32t vi);
          [done|done|solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_split_const_instr _ _ _ vr (PUniq β PHole) (Ks1 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_subslice_to_array_instr _ _ _ vr (PUniq β PHole) (Ks2 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      (* r[i] = v *)
      tyapply type_seq.
      { rewrite -(Kel_vexpr β vr vi).
        eapply (type_write_place_instr _ _ _ vr vv (Kel β vi) (OfTy i32t) i32t);
          [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      (* fold the slice place back; r as a borrow *)
      tyapply type_seq.
      { apply (type_vplace_slice_array_to_subslice_instr _ _ _ vr (PUniq β PHole) (Ks2 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_join_const_instr _ _ _ vr (PUniq β PHole) (Ks1 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_join_path_instr _ _ _ vr (PUniq β PHole) PHole i32t vi);
          [done|done|solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_to_uniq_instr _ _ _ vr β i32t); solve_typing. }
      { solve_typing. } { reflexivity. }
      (* drop r *)
      tyapply type_seq.
      { apply (type_resolve_val_instr vr (&uniq{β} (slice_ty i32t))). apply uniq_bor.uniq_resolve. solve_typing. }
      { solve_typing. } { reflexivity. }
      (* end β: unblock b.data *)
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { apply unblock_tctx_cons_just. apply unblock_tctx_cons_just.
        apply (unblock_tctx_oplace _ 0 β (Kdat (OfTy usizet)) (slice_ty i32t)); [solve_typing|].
        apply unblock_tctx_nil. }
      (* fold back, return (b, n) *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_; _]).
        (eapply tctx_incl_trans; [by apply (tctx_fold_oplace_tstruct _ _ _ _ S_head PHole (+[usizet]: typel [intₛ usize]) i32t)|]; apply tctx_oplace_to_own). }
      simpl. fold S_ty.
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { apply resolve_tctx_cons_just. apply resolve_tctx_nil. }
      { reflexivity. }
    }
    intros post [[[l bs] x] [i [v []]]] mask π [Hi Hp].
    destruct x as [n [xs []]].
    rewrite /trans_upper /trans_tail /trans_lower /ret_bn /=. simpl in Hi, Hp.
    intros [[[[[l1 ys] ξ1] e1] f1] j1] Hm1. simpl in Hm1 |- *. subst ys. split; [lia|]. intros Hk. rewrite Hk.
    destruct (lookup_lt_is_Some_2 xs (Z.to_nat i) Hi) as [x Hx].
    rewrite (drop_S xs x (Z.to_nat i) Hx) /=.
    split; [lia|]. split; [done|]. intros _ fb _ d g idx Hres.
    intros [i' [n' [[[[l' bs'] [n'' [xs' []]]] ζm'] []]]] (Hi' & Hn & Hw & _ & Hfin & _).
    simpl in Hi', Hn, Hfin. subst i' n'. rewrite /pctx_wset /= in Hw. injection Hw; intros; subst.
    rewrite ?list_match_id ?take_drop in Hres.
    have -> : xs' = <[Z.to_nat i := v]> xs.
    { rewrite -(list_fmap_id xs') Hfin /oplace_blk_fin /=.
      rewrite insert_take_drop; [|done]. rewrite drop_0 in Hres.
      rewrite -{1}(list_fmap_id (take _ _ ++ _)) -Hres.
      apply (uniq_util.uniq_prvar_app_irrel (𝔄:=sliceₛ i32ₛ)). }
    apply Hp.
  Qed.
  (*
  ```
  fn len_tail(b: Box<S>) -> (Box<S>, usize, usize) {
      let (n, k) = { let s: &[i32] = &b.data;   // a whole-tail share
                     let n = b.len;             // the head is read meanwhile
                     (n, s.len()) };
      (b, n, k)
  }
  ```
  *)
  Definition ret_bnk : predl_trans' [boxₛ Sₛ; intₛ usize; intₛ usize]
      (Π! [boxₛ Sₛ; intₛ usize; intₛ usize]) := λ post '-[b; n; k], post -[b; n; k].

  Definition len_tail : expr := (
    Newlft;;                                                     (* β *)
    let: "s" := &ˢ (let: "f" := "b" in MkTuple [Proj 0 "f" +ₗ #S_data_off; Proj 1 "f"]) in  (* &b.data *)
    let: "n" := !ᶜ{MInt usize} (Proj 0 "b" +ₗ #S_len_off) in    (* b.len *)
    let: "k" := Proj 1 "s" in                                    (* s.len() *)
    Skip;;                                                       (* drop s *)
    Endlft;;                                                     (* end β: unblock b.data *)
    jump: "return" ["b"; "n"; "k"])%E.

  Lemma len_tail_type ϝ (k vb: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 3, +[vhd v ◁ᵥ own_ty 0 S_ty; vhd (vtl v) ◁ᵥ usizet;
            vhd (vtl (vtl v)) ◁ᵥ usizet] } ret_bnk]
        +[vb ◁ᵥ own_ty 0 S_ty]
        (subst "return" k (subst "b" vb len_tail))
        (λ post '-[((l, _), x)], λ mask π, (∀ fb,
          post -[((l, fb), x); phd x; Z.of_nat (length (phd (ptl x)))] mask π)%type).
  Proof.
    rewrite /len_tail. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl.
      { (eapply tctx_incl_trans; [apply tctx_own_to_oplace_gen; by right|]; by apply (tctx_unfold_oplace_tstruct _ _ _ _ S_head PHole (+[usizet]: typel [intₛ usize]) i32t)). }
      tyapply (type_newlft []). iIntros (β).
      (* &b.data, at β *)
      tyapply type_let.
      { rewrite -(Kdat_vptr (OfTy usizet)).
        eapply (type_share_place_instr _ _ _ vb (POwn 0 (Kdat (OfTy usizet))) β
          (OfTy (slice_ty i32t)) (slice_ty i32t));
          [done|apply lty_sleaf_ofty; solve_typing|simpl; solve_typing..]. }
      { solve_typing. } { reflexivity. }
      iIntros (vs). simpl_subst.
      (* let n = b.len, while b.data is shared *)
      tyapply type_let.
      { rewrite -(Klen_vexpr (ShrBlocked (OfTy (slice_ty i32t)) β)).
        eapply (typed_instr_tr_impl _ _ _ _ _ _ _
          (λ (post: predl [intₛ usize; oplaceₛ Sₛ]) (xl: plist (~~) [oplaceₛ Sₛ]),
            let '-[x] := xl in post -[phd x.1.2; x])); last first.
        { apply (type_read_place_instr _ _ _ vb (Klen (ShrBlocked (OfTy (slice_ty i32t)) β)) (OfTy usizet)
            usizet static); [by constructor|apply _|solve_typing]. }
        intros ? [? []] ?? H. exact H. }
      { solve_typing. } { reflexivity. }
      iIntros (vn). simpl_subst.
      (* s.len() *)
      tyapply type_let.
      { apply (type_slice_len_instr β i32t vs). }
      { solve_typing. } { reflexivity. }
      iIntros (vk). simpl_subst.
      (* drop s *)
      tyapply type_seq.
      { apply (type_resolve_val_instr vs (&shr{β} (slice_ty i32t))). apply resolve_just. }
      { solve_typing. } { reflexivity. }
      (* end β: unblock b.data *)
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { apply unblock_tctx_cons_just. apply unblock_tctx_cons_just.
        apply (unblock_tctx_oplace_shr _ 0 β (Kdat (OfTy usizet)) (slice_ty i32t)).
        apply unblock_tctx_nil. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_; _]).
        (eapply tctx_incl_trans; [by apply (tctx_fold_oplace_tstruct _ _ _ _ S_head PHole (+[usizet]: typel [intₛ usize]) i32t)|]; apply tctx_oplace_to_own). }
      simpl. fold S_ty.
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { apply resolve_tctx_nil. }
      { reflexivity. }
    }
    intros post [[[l bs] x] []] mask π Hp.
    rewrite /trans_upper /trans_tail /trans_lower /ret_bnk /=.
    intros _ [k' [n' [x'' []]]] (Hk & Hn & Hx & _). simpl in *. subst. apply Hp.
  Qed.

  (** The view of the referent of [s: &S] with the tail as a leaf, and its field [s.len]. *)
  Notation SpS := (GStructLty S_head true +[OfTy usizet; OfTy (slice_ty i32t)]).
  Notation KlenS α := (PShr α (GPField S_head true +[] (PHole (𝔅:=intₛ usize))
    +[OfTy (slice_ty i32t)])).

  Lemma KlenS_vexpr α (vs: val) :
    pctx_vexpr (KlenS α) vs = BinOp OffsetOp (Proj 0 vs) (MLit (VInt (Z.of_nat S_len_off))).
  Proof. by rewrite /= S_goffs_len. Qed.
  Lemma tail_shr_expr α (vs: val) :
    pctx_vptr (PShr α (Kdat (OfTy usizet))) vs = (let: "f" := vs in MkTuple [Proj 0 "f" +ₗ #S_data_off; Proj 1 "f"])%E.
  Proof. by rewrite /= /widen /struct_goff S_goffs_data. Qed.

  Definition ret_nk : predl_trans' [intₛ usize; intₛ usize] (Π! [intₛ usize; intₛ usize]) :=
    λ post '-[n; k], post -[n; k].

  (*
  ```
  fn tail_shr(s: &S) -> (usize, usize) {
      let t: &[i32] = &s.data;   // a whole-tail share below a shared reference
      (s.len, t.len())
  }
  ```
  *)
  Definition tail_shr : expr := (
    let: "t" := &ˢ (let: "f" := "s" in MkTuple [Proj 0 "f" +ₗ #S_data_off; Proj 1 "f"]) in  (* &s.data *)
    let: "n" := !ᶜ{MInt usize} (Proj 0 "s" +ₗ #S_len_off) in    (* s.len *)
    let: "k" := Proj 1 "t" in                                    (* t.len() *)
    Skip;;                                                       (* drop t *)
    jump: "return" ["n"; "k"])%E.

  Lemma tail_shr_type ϝ α (k vs: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 2, +[vhd v ◁ᵥ usizet; vhd (vtl v) ◁ᵥ usizet] } ret_nk]
        +[vs ◁ᵥ &shr{α} S_ty]
        (subst "return" k (subst "s" vs tail_shr))
        (λ post '-[(_, x)], λ mask π, post -[phd x; Z.of_nat (length (phd (ptl x)))] mask π).
  Proof.
    rewrite /tail_shr. simpl_subst.
    tyapply typed_body_impl; last first. {
      (* s as the view of a struct place, its tail a leaf *)
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_trans; [apply tctx_ty_to_vplace|].
        eapply tctx_incl_trans; [apply tctx_vplace_unfold_shr|].
        apply (tctx_change_vplace_shr _ _ vs α PHole (OfTy S_ty) SpS); [done|done|by intros|solve_lty_wf_to]. }
      (* &s.data, at α *)
      tyapply type_let.
      { rewrite -(tail_shr_expr α).
        apply (type_share_place_instr _ _ _ vs (PShr α (Kdat (OfTy usizet))) α
          (OfTy (slice_ty i32t)) (slice_ty i32t)); [done|by split|solve_typing|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vt). simpl_subst.
      (* s.len *)
      tyapply type_let.
      { rewrite -(KlenS_vexpr α).
        apply (type_read_place_instr _ _ _ vs (KlenS α) (OfTy usizet) usizet static);
          [by split|apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vn). simpl_subst.
      (* t.len() *)
      tyapply type_let.
      { apply (type_slice_len_instr α i32t vt). }
      { solve_typing. } { reflexivity. }
      iIntros (vk). simpl_subst.
      (* drop t, and s *)
      tyapply type_seq.
      { apply (type_resolve_val_instr vt (&shr{α} (slice_ty i32t))). apply resolve_just. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_; _]). apply tctx_drop_vplace_shr. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [[l x] []] mask π Hp.
    destruct x as [n [xs []]].
    rewrite /trans_upper /trans_tail /trans_lower /ret_nk /=. intros _. exact Hp.
  Qed.

End tstruct_fat_example.
