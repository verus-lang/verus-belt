From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int value_ctx own shr_bor uniq_bor slice
  tstruct place_fat place_own place_puniq place_resolve place_read place_write
  slice_uniq_place.
From lrust.typing Require Import uniq_util tyapply.
From lrust.typing.examples Require Import tstruct.
From lrust.lang Require Import lang notation.
From lrust.typing Require Import place_proj_cases.
Set Default Proof Using "Type".

(** * Whole-tail reborrows of unique borrows of structs with a slice tail

For [struct S { len: usize, data: [i32] }] ([S_ty] of [examples/tstruct.v]), a unique borrow
[s: &mut S] is the place [s ◁ₗ{κ} OfTy S_ty] ([type_uniq_to_vplace_instr]), whose referent is
unfolded into the place of its head field and of its tail as a leaf at a fat position (the body
of the borrow, [type_unfold_vplace_tstruct_instr]). The whole tail is borrowed by the unified
mutable borrow rule ([type_borrow_place_instr]: [&mut s.data], the program is the fat pointer
[let: "f" := s in MkTuple [Proj 0 "f" +ₗ #S_data_off; Proj 1 "f"]]: the root pointer is evaluated
once); meanwhile [s.len] is read; after the lifetime the
tail is unblocked ([unblock_tctx_vplace_deep], which also covers unsized leaves at fat
positions), the
referent folded back ([type_fold_vplace_tstruct_instr]) and the place is the borrow again
([tctx_vplace_to_uniq]).
- [set_tail_uniq]: ['β: { let r = &mut s.data; let n = s.len; r[i] = v; } (s, n)];
- [share_tail_uniq]: [&s.data] keeping [s] ([type_share_place_instr]). *)

Section tstruct_uniq_fat_example.
  Context `{!typeG Σ}.

  Local Lemma list_match_id {A} (M: list A) : match M with [] => [] | y :: ys => y :: ys end = M.
  Proof. by destruct M. Qed.

  Notation i32t := (int_ty i32).
  Notation i32ₛ := (intₛ i32).
  Notation usizet := (int_ty usize).
  Local Definition Sₛ := tstructₛ S_head ([intₛ usize] ++ [sliceₛ i32ₛ]).

  (** The tail [s.data] (whose sibling is [lh]) and the field [s.len] (whose sibling is [ld]). *)
  Notation Kdat κ lh := (PUniq κ (GPField S_head true +[lh] (PHole (𝔅:=sliceₛ i32ₛ)) +[])).
  Notation Klen κ ld := (PUniq κ (GPField S_head true +[] (PHole (𝔅:=intₛ usize)) +[ld])).

  Lemma Kdat_bexpr κ (lh: lty (intₛ usize)) (vs: val) :
    pctx_vptr (Kdat κ lh) vs = (let: "f" := vs in MkTuple [Proj 0 "f" +ₗ #S_data_off; Proj 1 "f"])%E.
  Proof. by rewrite /= /widen /struct_goff S_goffs_data. Qed.
  Lemma Klen_vexpr κ (ld: lty (sliceₛ i32ₛ)) (vs: val) :
    pctx_vexpr (Klen κ ld) vs = BinOp OffsetOp (Proj 0 vs) (MLit (VInt (Z.of_nat S_len_off))).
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

  Definition ret_sn : predl_trans' [uniq_borₛ Sₛ; intₛ usize] (Π! [uniq_borₛ Sₛ; intₛ usize]) :=
    λ post '-[s; n], post -[s; n].

  (*
  ```
  fn set_tail_uniq<'a>(s: &'a mut S, i: usize, v: i32) -> (&'a mut S, usize) {
      let n = { let r: &mut [i32] = &mut s.data;   // a whole-tail reborrow
                let n = s.len;                     // the head is read meanwhile
                r[i] = v; n };
      (s, n)
  }
  ```
  *)
  Definition set_tail_uniq : expr := (
    Skip;;                                                       (* s as a place *)
    ReBor;;                                                      (* unfold *s *)
    Newlft;;                                                     (* β *)
    let: "r" := &ᵘ (let: "f" := "s" in MkTuple [Proj 0 "f" +ₗ #S_data_off; Proj 1 "f"]) in  (* &mut s.data *)
    let: "n" := !ᶜ{MInt usize} (Proj 0 "s" +ₗ #S_len_off) in    (* s.len *)
    Skip;;                                                       (* r as a place *)
    Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;;              (* its element i *)
    slice_elem "r" "i" (syn_bsize i32ₛ) <-{MInt i32} "v";;       (* r[i] = v *)
    Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;;              (* fold the slice place *)
    Skip;;                                                       (* r as a borrow *)
    Skip;;                                                       (* drop r *)
    Endlft;;                                                     (* end β: unblock s.data *)
    ReBor;;                                                      (* fold *s *)
    jump: "return" ["s"; "n"])%E.

  Lemma set_tail_uniq_type ϝ κ (k vs vi vv: val) :
    ⊢ typed_body [ϝ ⊑ₑ κ] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 2, +[vhd v ◁ᵥ &uniq{κ} S_ty; vhd (vtl v) ◁ᵥ usizet] } ret_sn]
        +[vs ◁ᵥ &uniq{κ} S_ty; vi ◁ᵥ usizet; vv ◁ᵥ i32t]
        (subst "return" k (subst "s" vs (subst "i" vi (subst "v" vv set_tail_uniq))))
        (λ post '-[s; i; v], λ mask π,
          let x := uniq_bor_current (𝔄:=Sₛ) s in
          ((Z.to_nat i < length (phd (ptl x)))%nat ∧
          ∀ s': ~~ (uniq_borₛ Sₛ),
            uniq_bor_current s' = -[phd x; <[Z.to_nat i := v]> (phd (ptl x))] →
            uniq_bor_future s' π = uniq_bor_future s π →
            post -[s'; phd x] mask π) : Prop).
  Proof.
    rewrite /set_tail_uniq /slice_elem. simpl_subst.
    tyapply typed_body_impl; last first. {
      (* s as a place, its referent unfolded with the tail as a leaf *)
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vs κ S_ty). }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_unfold_vplace_tstruct_instr _ _ _ vs S_head (PUniq κ PHole)
          (+[usizet]: typel [intₛ usize]) i32t); [by eexists|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply (type_newlft [ϝ]). iIntros (β).
      (* &mut s.data, at β *)
      tyapply type_let.
      { rewrite -(Kdat_bexpr κ (OfTy usizet)).
        apply (type_borrow_place_instr _ _ _ vs (Kdat κ (OfTy usizet)) β (slice_ty i32t));
          [done|solve_typing..]. }
      { solve_typing. } { reflexivity. }
      iIntros (vr). simpl_subst.
      (* let n = s.len, while s.data is borrowed *)
      tyapply type_let.
      { rewrite -(Klen_vexpr κ (UniqBlocked (slice_ty i32t) β)).
        eapply (typed_instr_tr_impl _ _ _ _ _ _ _
          (λ (post: predl [intₛ usize; vplaceₛ (uniq_borₛ Sₛ)]) (xl: plist (~~) [vplaceₛ (uniq_borₛ Sₛ)]),
            let '-[x] := xl in post -[phd (uniq_bor_current (𝔄:=Sₛ) x.1); x])); last first.
        { apply (type_read_place_instr _ _ _ vs (Klen κ (UniqBlocked (slice_ty i32t) β)) (OfTy usizet) usizet static);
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
      (* end β: unblock s.data *)
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { apply unblock_tctx_cons_just. apply unblock_tctx_cons_just.
        apply (unblock_tctx_vplace_deep _ β (Kdat κ (OfTy usizet)) (slice_ty i32t)); [done|solve_typing|].
        apply unblock_tctx_nil. }
      (* fold *s back, s as a borrow, return (s, n) *)
      tyapply type_seq.
      { apply (type_fold_vplace_tstruct_instr _ _ _ vs S_head (PUniq κ PHole)
          (+[usizet]: typel [intₛ usize]) i32t); [by eexists|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_vplace_to_uniq. }
      simpl. fold S_ty.
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { apply resolve_tctx_cons_just. apply resolve_tctx_nil. }
      { reflexivity. }
    }
    intros post [s [i [v []]]] mask π. simpl.
    rewrite /trans_upper /trans_tail /trans_lower /ret_sn /=.
    destruct s as [[[[[ls xs] ξs] ds] gs] ids]. destruct xs as [n [ys []]]. simpl.
    intros [Hi Hpost] [[[[[l1 ys1] ξ1] e1] f1] j1] Hm1. simpl in Hm1 |- *. subst ys1.
    split; [lia|]. intros Hk. rewrite Hk.
    destruct (lookup_lt_is_Some_2 ys (Z.to_nat i) Hi) as [x Hx].
    rewrite (drop_S ys x (Z.to_nat i) Hx) /=.
    split; [lia|]. split; [done|]. intros _ fb _ d g idx Hres.
    intros [i' [n' [[x' ζ'] []]]] (Hi' & Hn & Hx' & Hζ & Hfin & _) d0 g0 idx0. simpl in *.
    destruct x' as [[[[[l' [n2 [zs []]]] ξ'] e'] f'] j']. simpl in *.
    rewrite /pctx_wset /= in Hx'. injection Hx'; intros; subst.
    rewrite !list_match_id !take_drop drop_0 in Hres.
    have Hzs : zs = <[Z.to_nat i := v]> ys.
    { rewrite -(list_fmap_id zs) Hfin /vplace_blk_fin /=.
      rewrite insert_take_drop; [|done].
      rewrite -{1}(list_fmap_id (take _ _ ++ _)) -Hres.
      apply (uniq_util.uniq_prvar_app_irrel (𝔄:=sliceₛ i32ₛ)). }
    apply Hpost; [by rewrite /= Hzs|]. rewrite /uniq_bor_future /=.
    unfold Sₛ, tstruct.Sₛ.
    exact (uniq_util.uniq_prvar_app_irrel (𝔄:=tstructₛ S_head ([intₛ usize] ++ [sliceₛ i32ₛ])) -[n'; zs] -[n'; ys] ξs π).
  Qed.

  (** [&s.data] for [s: &mut S]: the whole tail shared at [β], keeping [s]
      ([type_share_place_instr]; the program is the fat pointer to the tail). Its head stays
      readable and the tail is unblocked after [β] ([unblock_tctx_vplace_shr_deep]). *)
  Lemma share_tail_uniq ϝ κ β I (vs: val) :
    typed_instr [ϝ ⊑ₑ κ] [ϝ ⊑ₗ []; β ⊑ₗ [ϝ]] I
      +[vs ◁ₗ pctx_plug (Kdat κ (OfTy usizet)) (OfTy (slice_ty i32t))]
      (&ˢ (let: "f" := vs in MkTuple [Proj 0 "f" +ₗ #S_data_off; Proj 1 "f"]))
      (λ w, +[w ◁ᵥ &shr{β} (slice_ty i32t);
        vs ◁ₗ pctx_plug (Kdat κ (OfTy usizet)) (ShrBlocked (OfTy (slice_ty i32t)) β)])
      (λ post '-[x], post -[(pctx_vloc (Kdat κ (OfTy usizet)) (lty_size (OfTy (slice_ty i32t))) x.1,
        pctx_get (Kdat κ (OfTy usizet)) x.1); x]).
  Proof.
    rewrite -(Kdat_bexpr κ (OfTy usizet)).
    apply (type_share_place_instr _ _ _ vs (Kdat κ (OfTy usizet)) β (OfTy (slice_ty i32t))
      (slice_ty i32t) (ShrBlocked (OfTy (slice_ty i32t)) β));
      [done|by constructor; solve_typing|solve_typing|
       solve_typing].
  Qed.
End tstruct_uniq_fat_example.
