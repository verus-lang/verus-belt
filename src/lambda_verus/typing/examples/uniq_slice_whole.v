From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int value_ctx own shr_bor uniq_bor slice
  slice_uniq place_own place_puniq place_resolve place_read place_write slice_uniq_place.
From lrust.typing Require Import uniq_util tyapply.
From lrust.lang Require Import lang notation.
From lrust.typing Require Import place_proj_cases.
Set Default Proof Using "Type".

(** * Whole-slice reborrows of unique borrows of slices ([design_docs/deep-projection-rules.md])

A unique borrow of a slice [s: &mut [i32]] is the place [s ◁ₗ{κ} OfTy (slice_ty i32t)]
([type_uniq_to_vplace_instr], for any referent). Its whole referent is reborrowed
([type_borrow_place_instr] at the whole referent: [&mut *s], the program is the fat pointer [s]
itself); after
the lifetime, the reborrowed referent is unblocked ([unblock_tctx_vplace_uniq], for any
referent) and the place folded back to the borrow ([tctx_vplace_to_uniq]).
- [set_whole]: [{ let r = &mut *s; r[i] = v; } s]: the borrow has [v] at [i]. *)

Section uniq_slice_whole.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Notation i32ₛ := (intₛ i32).
  Local Definition St := slice_ty i32t.
  Local Definition Sₛ := sliceₛ i32ₛ.

  (** The slice steps of [r]: [r[..i]] and [r[i..]]; in [r[i..]], [r[i..i+1]] and [r[i+1..]]. *)
  Notation Ks1 vi := (PConcatR (SliceLty i32t) PHole (VariableLength (of_val vi))).
  Notation Ks2 vi := (PConcatR (SliceLty i32t)
    (PConcatL PHole (SliceLty i32t) (ConstLength 1)) (VariableLength (of_val vi))).
  (** The element [r[i]] of the slice borrow [r] at [β]. *)
  Notation Kel β vi := (PUniq β (PConcatR (SliceLty i32t)
    (PConcatL (PElem (0%Z: ~~ i32ₛ) PHole) (SliceLty i32t) (ConstLength 1))
    (VariableLength (of_val vi)))).

  Lemma Kel_vexpr β (vs vi: val) :
    pctx_vexpr (Kel β vi) vs =
      BinOp OffsetOp (Proj 0 vs) (BinOp MultOp vi (MLit (VInt (Z.of_nat (syn_bsize i32ₛ))))).
  Proof. by rewrite /= eval_path_of_val. Qed.

  Definition ret_s : predl_trans' [uniq_borₛ Sₛ] (Π! [uniq_borₛ Sₛ]) := λ post '-[a], post -[a].

  (*
  ```
  fn set_whole<'a>(s: &'a mut [i32], i: usize, v: i32) -> &'a mut [i32] {
      { let r: &mut [i32] = &mut *s; r[i] = v; }   // a write through a whole-slice reborrow
      s
  }
  ```
  *)
  Definition set_whole : expr := (
    Skip;;                                                       (* s as a place *)
    Newlft;;                                                     (* β *)
    let: "r" := &ᵘ "s" in                                        (* &mut *s, at β *)
    Skip;;                                                       (* r as a place *)
    Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;;              (* its element i *)
    slice_elem "r" "i" (syn_bsize i32ₛ) <-{MInt i32} "v";;       (* r[i] = v *)
    Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;;              (* fold the slice place *)
    Skip;;                                                       (* r as a borrow *)
    Skip;;                                                       (* drop r *)
    Endlft;;                                                     (* end β: unblock *s *)
    jump: "return" ["s"])%E.

  Lemma set_whole_type ϝ κ (k vs vi vv: val) :
    ⊢ typed_body [ϝ ⊑ₑ κ] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &uniq{κ} St] } ret_s]
        +[vs ◁ᵥ &uniq{κ} St; vi ◁ᵥ int_ty usize; vv ◁ᵥ i32t]
        (subst "return" k (subst "s" vs (subst "i" vi (subst "v" vv set_whole))))
        (λ post '-[s; i; v], λ mask π, ((Z.to_nat i < length (uniq_bor_current (𝔄:=Sₛ) s) ∧
          ∀ s': ~~ (uniq_borₛ Sₛ),
            uniq_bor_current s' = <[Z.to_nat i := v]> (uniq_bor_current (𝔄:=Sₛ) s) →
            uniq_bor_future s' π = uniq_bor_future s π →
            post -[s'] mask π) : Prop)).
  Proof.
    rewrite /set_whole /slice_elem. simpl_subst.
    tyapply typed_body_impl; last first. {
      (* s as a place: the whole slice at the root *)
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vs κ St). }
      { solve_typing. } { reflexivity. }
      tyapply (type_newlft [ϝ]). iIntros (β).
      (* &mut *s, at β *)
      tyapply type_let.
      { apply (type_borrow_place_instr _ _ _ vs (PUniq κ PHole) β St);
          [done|solve_typing|solve_typing|simpl; solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vr). simpl_subst.
      (* r as a place; its element i *)
      (* (the transformers of [type_vplace_slice_*_instr] mention the local [β] through
         [pctx_get (PUniq β PHole)]; [simpl] drops it before the transformer is unified) *)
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
      { apply (type_resolve_val_instr vr (&uniq{β} St)). apply uniq_bor.uniq_resolve. solve_typing. }
      { solve_typing. } { reflexivity. }
      (* end β: unblock *s *)
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { apply unblock_tctx_cons_just.
        apply (unblock_tctx_vplace_uniq _ _ κ (PUniq κ PHole) St); [done|solve_typing|].
        apply unblock_tctx_nil. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_]). apply tctx_vplace_to_uniq. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { apply resolve_tctx_cons_just. apply resolve_tctx_nil. }
      { reflexivity. }
    }
    intros post [s [i [v []]]] mask π. simpl.
    rewrite /trans_upper /trans_tail /trans_lower /ret_s /=.
    intros [Hi Hpost] m1 Hm1. unfold Sₛ in *. rewrite Hm1.
    split; [lia|]. intros Hk. rewrite Hk.
    have Hlt : (Z.to_nat i < length (uniq_bor_current s))%nat by lia.
    destruct (lookup_lt_is_Some_2 _ (Z.to_nat i) Hlt) as [x Hx].
    rewrite (drop_S _ x (Z.to_nat i) Hx) /=.
    split; [lia|]. split; [done|]. intros _ fb _ d0 g0 idx0 Hres.
    intros [i' [x' []]] (Hi' & Hx' & _ & Hfin & _) d1 g1 idx1. simpl in *.
    destruct s as [[[[[ls xs] ξs] ds] gs] ids]. destruct m1 as [[[[[l1 ys] ξ1] e1] f1] j1].
    destruct x' as [[[[[[l' zs] ξ'] e'] f'] j'] ζ']. simpl in *. injection Hx' as -> -> -> -> ->.
    subst ys.
    have Hzs : zs = <[Z.to_nat i := v]> xs.
    { rewrite -(list_fmap_id zs) Hfin /vplace_blk_fin /=.
      rewrite insert_take_drop; [|done]. rewrite drop_0 in Hres.
      rewrite (_: ∀ L: list Z, match take 1 L with [] => [] | x0 :: xs' => x0 :: xs' end = take 1 L)
        in Hres; [|by intros L; destruct (take 1 L)].
      rewrite take_drop take_drop in Hres.
      rewrite -{1}(list_fmap_id (take _ _ ++ _)) -Hres.
      apply (uniq_util.uniq_prvar_app_irrel (𝔄:=sliceₛ i32ₛ)). }
    apply Hpost; [done|]. rewrite /uniq_bor_future /=.
    apply (uniq_util.uniq_prvar_app_irrel (𝔄:=sliceₛ i32ₛ)).
  Qed.
End uniq_slice_whole.
