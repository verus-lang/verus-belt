From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int value_ctx own uniq_bor slice
  place_puniq place_resolve place_read place_write slice_uniq_place.
From lrust.typing Require Import uniq_util place_res_rslv. From lrust.typing Require Import tyapply.
From lrust.lang Require Import lang notation.
From lrust.typing Require Import place_proj_cases.
Set Default Proof Using "Type".

(** * Element borrows of slice borrows, from places

A unique borrow of a slice [&mut [T]] as a place rooted at its value
([type_uniq_slice_to_vplace_instr]), split at [i], then at [1], and whose part [s[i..i+1]] is an
array of one element (the root rules of [slice_uniq_place.v]). The element is the hole of
[Kel], at [Proj 0 s +ₗ i * #sz] ([slice_elem]), borrowed with the generic
[type_borrow_place_instr]: [&mut s[i]].
- [elem_mut]: the slice borrow is given up with the element borrowed
  ([tctx_drop_vplace_uniq]): [IndexMut::index_mut];
- [set_elem]: the element is borrowed at a local lifetime, written through, the lifetime
  ends, the element is unblocked and the slice place folded back into the slice borrow, which
  is returned;
- [touch_elem]: the same for [&mut [&mut i32]] (an element of a prophetic type);
- [elem_mut_m]: [elem_mut] for [&mut [&mut i32]]: the slice borrow is given up in a step with the
  element borrowed and the other elements (of a prophetic type) unblocked
  ([type_giveup_vplace_uniq_instr] at a slice root, through the views of slice places). *)

Section slice_borrow.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Notation i32ₛ := (intₛ i32).

  (** The slice steps: [s[..i]] and [s[i..]]; in [s[i..]], [s[i..i+1]] and [s[i+1..]]. *)
  Notation Ks1 ty vi := (PConcatR (SliceLty ty) PHole (VariableLength (of_val vi))).
  Notation Ks2 ty vi := (PConcatR (SliceLty ty)
    (PConcatL PHole (SliceLty ty) (ConstLength 1)) (VariableLength (of_val vi))).
  Notation Kel κ ty w vi := (PUniq κ (PConcatR (SliceLty ty)
    (PConcatL (PElem w PHole) (SliceLty ty) (ConstLength 1))
    (VariableLength (of_val vi)))).

  Lemma Kel_vexpr {𝔄} `{!Sized 𝔄} κ (ty: type 𝔄) w (vs vi: val) :
    pctx_vexpr (Kel κ ty w vi) vs =
      BinOp OffsetOp (Proj 0 vs) (BinOp MultOp vi (MLit (VInt (Z.of_nat (syn_bsize 𝔄))))).
  Proof. by rewrite /= eval_path_of_val. Qed.

  (*
  ```
  fn elem_mut<'a>(s: &'a mut [i32], i: usize) -> &'a mut i32 { &mut s[i] }
  ```
  *)
  Definition elem_mut : expr := (
    Skip;;                                                        (* s as a place *)
    Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;;               (* its element i *)
    let: "e" := &ᵘ (slice_elem "s" "i" (syn_bsize i32ₛ)) in        (* &mut s[i] *)
    jump: "return" ["e"])%E.

  Definition ret_e : predl_trans' [uniq_borₛ i32ₛ] (uniq_borₛ i32ₛ) := λ post '-[e], post e.

  (** For [i < len]: the element borrow [e] has the current value [s[i]], and the final value
      of [s] is that of [s] with [e]'s final value at [i]. *)
  Lemma elem_mut_type ϝ α (k vs vi: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} i32t] } ret_e]
        +[vs ◁ᵥ &uniq{α} (slice_ty i32t); vi ◁ᵥ int_ty usize]
        (subst "return" k (subst "s" vs (subst "i" vi elem_mut)))
        (λ post '-[s; i], λ mask π,
          (Z.to_nat i < length (uniq_bor_current (𝔄:=sliceₛ i32ₛ) s) ∧
          ∀ e: ~~(uniq_borₛ i32ₛ),
            uniq_bor_current e = uniq_bor_current (𝔄:=sliceₛ i32ₛ) s !!! Z.to_nat i →
            uniq_bor_future (𝔄:=sliceₛ i32ₛ) s π =
              <[Z.to_nat i := uniq_bor_future e π]> (uniq_bor_current (𝔄:=sliceₛ i32ₛ) s) →
            post e mask π)%type).
  Proof.
    rewrite /elem_mut /slice_elem. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_slice_to_vplace_instr _ _ _ vs α i32t). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_split_path_instr _ _ _ vs (PUniq α PHole) PHole i32t vi);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_split_const_instr _ _ _ vs (PUniq α PHole) (Ks1 i32t vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_subslice_to_array_instr _ _ _ vs (PUniq α PHole) (Ks2 i32t vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* &mut s[i], at α *)
      tyapply type_let.
      { rewrite -(Kel_vexpr (𝔄:=i32ₛ) α i32t 0%Z).
        apply (type_borrow_place_instr _ _ _ vs (Kel α i32t (0%Z: ~~ i32ₛ) vi) α i32t);
          [done|solve_typing|simpl; solve_typing..]. }
      { solve_typing. } { reflexivity. }
      iIntros (ve). simpl_subst.
      (* give up s with the element borrowed *)
      tyapply typed_body_tctx_incl.
      { apply (tctx_incl_frame_l +[_] +[] +[_]). apply tctx_drop_vplace_uniq;
          [solve_typing|done|]. simpl. split_and!; try done; by intros ???. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [s [i []]] mask π. simpl.
    destruct s as [[[[[l xs] ξi] d] g] idx].
    rewrite /trans_upper /trans_tail /trans_lower /ret_e /=. intros [Hi Hspec].
    split; [lia|]. intros Hk. rewrite Hk.
    have Hlt : (Z.to_nat i < length xs)%nat by lia.
    destruct (lookup_lt_is_Some_2 xs (Z.to_nat i) Hlt) as [x Hx].
    rewrite (drop_S xs x (Z.to_nat i) Hx) /=.
    split; [lia|]. split; [done|].
    intros m1 Hm1 Hfin. apply Hspec.
    { rewrite Hm1. symmetry. by apply list_lookup_total_correct. }
    rewrite Hfin insert_take_drop //.
    destruct m1 as [[[[[l1 y1] ζ1] d1] g1] idx1]. simpl in Hm1. subst y1.
    rewrite !fmap_app -!list_fmap_compose /= drop_0.
    erewrite !(list_fmap_ext _ id); [rewrite !list_fmap_id|done..]. f_equal. f_equal.
    generalize (drop (S (Z.to_nat i)) xs). intros ys. induction ys as [|y ys IH]; [done|]. by rewrite /= IH.
  Qed.

  (*
  ```
  fn set_elem<'a>(s: &'a mut [i32], i: usize, v: i32) -> &'a mut [i32] {
      'β: { let e = &mut s[i]; *e = v; }    // the element borrow ends
      s                                     // the slice borrow is used again
  }
  ```
  *)
  Definition set_elem : expr := (
    Skip;;                                                        (* s as a place *)
    Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;;               (* its element i *)
    Newlft;;                                                      (* β *)
    let: "e" := &ᵘ (slice_elem "s" "i" (syn_bsize i32ₛ)) in        (* &mut s[i], at β *)
    Skip;;                                                        (* e as a place *)
    "e" <-{MInt i32} "v";;                                         (* *e = v *)
    Skip;;                                                        (* drop e *)
    Endlft;;                                                      (* end β: unblock s[i] *)
    Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;;               (* fold the slice place *)
    Skip;;                                                        (* s as a borrow *)
    jump: "return" ["s"])%E.

  Definition ret_s : predl_trans' [uniq_borₛ (sliceₛ i32ₛ)] (uniq_borₛ (sliceₛ i32ₛ)) :=
    λ post '-[s], post s.

  (** For [i < len]: the returned borrow has the current value of [s] with [v] at [i], and
      the final value of [s]. *)
  Lemma set_elem_type ϝ α (k vs vi vv: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} (slice_ty i32t)] } ret_s]
        +[vs ◁ᵥ &uniq{α} (slice_ty i32t); vi ◁ᵥ int_ty usize; vv ◁ᵥ i32t]
        (subst "return" k (subst "s" vs (subst "i" vi (subst "v" vv set_elem))))
        (λ post '-[s; i; v], λ mask π,
          (Z.to_nat i < length (uniq_bor_current (𝔄:=sliceₛ i32ₛ) s) ∧
          ∀ s': ~~(uniq_borₛ (sliceₛ i32ₛ)),
            uniq_bor_current s' = <[Z.to_nat i := v]> (uniq_bor_current (𝔄:=sliceₛ i32ₛ) s) →
            uniq_bor_future (𝔄:=sliceₛ i32ₛ) s π = uniq_bor_future s' π →
            post s' mask π)%type).
  Proof.
    rewrite /set_elem /slice_elem. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_slice_to_vplace_instr _ _ _ vs α i32t). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_split_path_instr _ _ _ vs (PUniq α PHole) PHole i32t vi);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_split_const_instr _ _ _ vs (PUniq α PHole) (Ks1 i32t vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_subslice_to_array_instr _ _ _ vs (PUniq α PHole) (Ks2 i32t vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply (type_newlft [α]). iIntros (β).
      (* &mut s[i], at β *)
      tyapply type_let.
      { rewrite -(Kel_vexpr (𝔄:=i32ₛ) α i32t 0%Z).
        apply (type_borrow_place_instr _ _ _ vs (Kel α i32t (0%Z: ~~ i32ₛ) vi) β i32t);
          [done|solve_typing|simpl; solve_typing..]. }
      { solve_typing. } { reflexivity. }
      iIntros (ve). simpl_subst.
      (* *e = v, through e as a place; drop e *)
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ ve β i32t). }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ ve vv (PUniq β PHole) (OfTy i32t) i32t);
          [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_vplace_to_uniq. }
      tyapply type_seq.
      { apply (type_resolve_val_instr ve (&uniq{β} i32t)). apply uniq_bor.uniq_resolve. solve_typing. }
      { solve_typing. } { reflexivity. }
      (* end β: unblock s[i] *)
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { simpl. eapply unblock_tctx_impl; last first.
        { apply (unblock_tctx_vplace_deep _ _ (Kel α i32t (0%Z: ~~ i32ₛ) vi) i32t);
            [done|solve_typing|]. apply unblock_tctx_nil. }
        intros π xl xl' H. exact H. }
      (* fold the slice place back; s as a borrow *)
      tyapply type_seq.
      { apply (type_vplace_slice_array_to_subslice_instr _ _ _ vs (PUniq α PHole) (Ks2 i32t vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_join_const_instr _ _ _ vs (PUniq α PHole) (Ks1 i32t vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_join_path_instr _ _ _ vs (PUniq α PHole) PHole i32t vi);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_to_uniq_instr _ _ _ vs α i32t); solve_typing. }
      { solve_typing. } { reflexivity. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { apply resolve_tctx_cons_just. apply resolve_tctx_nil. }
      { reflexivity. }
    }
    intros post [s [i [v []]]] mask π. simpl.
    destruct s as [[[[[l xs] ξi] d] g] idx].
    rewrite /trans_upper /trans_tail /trans_lower /ret_s /=. intros [Hi Hspec].
    split; [lia|]. intros Hk. rewrite Hk.
    have Hlt : (Z.to_nat i < length xs)%nat by lia.
    destruct (lookup_lt_is_Some_2 xs (Z.to_nat i) Hlt) as [x Hx].
    rewrite (drop_S xs x (Z.to_nat i) Hx) /=.
    split; [lia|]. split; [done|].
    intros m1 Hm1. destruct m1 as [[[[[l1 y1] ζ1] d1] g1] idx1]. simpl in Hm1 |- *. subst y1.
    intros _ fb _ d0 g0 idx0 Hres [x' []] Hx'. simpl in Hx'. destruct Hx' as (Hx' & _ & Hfin & _).
    destruct x' as [[[[[[l' xs'] ξ'] d'] g'] idx'] ζm']. intros d2 g2 idx2.
    rewrite /pctx_wset /= in Hx'. simpl in Hfin. injection Hx' as -> Hxs' -> -> -> ->.
    rewrite (_: ∀ (l: list Z), match l with [] => [] | x :: xs' => x :: xs' end = l) in Hxs'; [|by intros []].
    rewrite !take_drop Hk /= in Hxs'.
    rewrite /vplace_blk_fin /= in Hfin.
    have He : hd 0%Z (take 1 (drop (Z.to_nat i) xs')) = v.
    { rewrite Hfin -Hres. apply (uniq_util.uniq_prvar_app_irrel (𝔄:=i32ₛ)). }
    rewrite He ?drop_0 in Hxs'. apply Hspec.
    - rewrite /= Hxs' (drop_S xs x (Z.to_nat i) Hx) /= insert_take_drop //.
    - rewrite !uniq_bor_future_eq. apply (uniq_util.uniq_prvar_app_irrel (𝔄:=sliceₛ i32ₛ)).
  Qed.

  (*
  ```
  fn touch_elem<'a>(s: &'a mut [&'a mut i32], i: usize) -> &'a mut [&'a mut i32] {
      'β: { let e = &mut s[i]; }    // a borrow of an element of a prophetic type
      s
  }
  ```
  *)
  Definition touch_elem : expr := (
    Skip;;                                                        (* s as a place *)
    Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;;               (* its element i *)
    Newlft;;                                                      (* β *)
    let: "e" := &ᵘ (slice_elem "s" "i" (syn_bsize (uniq_borₛ i32ₛ))) in   (* &mut s[i], at β *)
    Skip;;                                                        (* drop e *)
    Endlft;;                                                      (* end β: unblock s[i] *)
    Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;;               (* fold the slice place *)
    Skip;;                                                        (* s as a borrow *)
    jump: "return" ["s"])%E.

  Local Definition Mt α := (&uniq{α} i32t)%T.
  Local Definition Mₛ := uniq_borₛ i32ₛ.

  Definition ret_ms : predl_trans' [uniq_borₛ (sliceₛ Mₛ)] (uniq_borₛ (sliceₛ Mₛ)) :=
    λ post '-[s], post s.

  (** For [i < len]: the returned borrow has the current value of [s] (up to the denotations of
      its elements: the element is the one given back at the end of [β]), and the final value
      of [s]. *)
  Lemma touch_elem_type ϝ α (k vs vi: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} (slice_ty (Mt α))] } ret_ms]
        +[vs ◁ᵥ &uniq{α} (slice_ty (Mt α)); vi ◁ᵥ int_ty usize]
        (subst "return" k (subst "s" vs (subst "i" vi touch_elem)))
        (λ post '-[s; i], λ mask π,
          (Z.to_nat i < length (uniq_bor_current (𝔄:=sliceₛ Mₛ) s) ∧
          ∀ s': ~~(uniq_borₛ (sliceₛ Mₛ)),
            vπ (uniq_bor_current s') π = vπ (uniq_bor_current (𝔄:=sliceₛ Mₛ) s) π →
            uniq_bor_future (𝔄:=sliceₛ Mₛ) s π = uniq_bor_future s' π →
            post s' mask π)%type).
  Proof.
    rewrite /touch_elem /slice_elem. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_slice_to_vplace_instr _ _ _ vs α (Mt α)). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_split_path_instr _ _ _ vs (PUniq α PHole) PHole (Mt α) vi);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_split_const_instr _ _ _ vs (PUniq α PHole) (Ks1 (Mt α) vi) (Mt α) 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_subslice_to_array_instr _ _ _ vs (PUniq α PHole) (Ks2 (Mt α) vi) (Mt α) 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply (type_newlft [α]). iIntros (β).
      (* &mut s[i], at β *)
      tyapply type_let.
      { rewrite -(Kel_vexpr (𝔄:=Mₛ) α (Mt α) inhabitant).
        apply (type_borrow_place_instr _ _ _ vs (Kel α (Mt α) (inhabitant: ~~ Mₛ) vi) β (Mt α));
          [done|solve_typing|simpl; solve_typing..]. }
      { solve_typing. } { reflexivity. }
      iIntros (ve). simpl_subst.
      (* drop e *)
      tyapply type_seq.
      { apply (type_resolve_val_instr ve (&uniq{β} (Mt α))). apply uniq_bor.uniq_resolve. solve_typing. }
      { solve_typing. } { reflexivity. }
      (* end β: unblock s[i] *)
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { simpl. eapply unblock_tctx_impl; last first.
        { apply (unblock_tctx_vplace_deep _ _ (Kel α (Mt α) (inhabitant: ~~ Mₛ) vi) (Mt α));
            [done|solve_typing|]. apply unblock_tctx_nil. }
        intros π xl xl' H. exact H. }
      (* fold the slice place back; s as a borrow *)
      tyapply type_seq.
      { apply (type_vplace_slice_array_to_subslice_instr _ _ _ vs (PUniq α PHole) (Ks2 (Mt α) vi) (Mt α) 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_join_const_instr _ _ _ vs (PUniq α PHole) (Ks1 (Mt α) vi) (Mt α) 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_join_path_instr _ _ _ vs (PUniq α PHole) PHole (Mt α) vi);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_to_uniq_instr _ _ _ vs α (Mt α)); solve_typing. }
      { solve_typing. } { reflexivity. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { apply resolve_tctx_cons_just. apply resolve_tctx_nil. }
      { reflexivity. }
    }
    intros post [s [i []]] mask π. simpl.
    destruct s as [[[[[l xs] ξi] d] g] idx].
    rewrite /trans_upper /trans_tail /trans_lower /ret_ms /=. intros [Hi Hspec].
    split; [lia|]. intros Hk. rewrite Hk.
    have Hlt : (Z.to_nat i < length xs)%nat by lia.
    destruct (lookup_lt_is_Some_2 xs (Z.to_nat i) Hlt) as [x Hx].
    rewrite (drop_S xs x (Z.to_nat i) Hx) /=.
    split; [lia|]. split; [done|].
    intros m1 Hm1. destruct m1 as [[[[[l1 y1] ζ1] d1] g1] idx1]. simpl in Hm1. subst y1.
    intros Hres [x' []] Hx'. simpl in Hx'. destruct Hx' as (Hx' & _ & Hfin & _).
    destruct x' as [[[[[[l' xs'] ξ'] d'] g'] idx'] ζm']. intros d2 g2 idx2.
    rewrite /pctx_wset /= in Hx'. simpl in Hfin. injection Hx' as -> Hxs' -> -> -> ->.
    rewrite (_: ∀ (l: list (~~Mₛ)), match l with [] => [] | x :: xs' => x :: xs' end = l) in Hxs'; [|by intros []].
    rewrite !take_drop Hk /= ?drop_0 in Hxs'. rewrite /vplace_blk_fin /= in Hfin.
    have Hy : vπ (𝔄:=Mₛ) (hd inhabitant (take 1 (drop (Z.to_nat i) xs'))) π = vπ (𝔄:=Mₛ) x π.
    { rewrite Hk (drop_S _ _ _ Hx) /= in Hfin. simpl. rewrite Hfin. etrans; [|exact Hres]. apply (uniq_util.uniq_prvar_app_irrel (𝔄:=Mₛ)). }
    apply Hspec.
    - simpl. rewrite Hxs' (drop_S _ _ _ Hx) /= -insert_take_drop; [|lia]. rewrite list_fmap_insert /=. simpl in Hy. rewrite Hy.
      rewrite -(list_fmap_insert (λ y: ~~Mₛ, vπ y π)) list_insert_id //.
    - rewrite !uniq_bor_future_eq. apply (uniq_util.uniq_prvar_app_irrel (𝔄:=sliceₛ Mₛ)).
  Qed.

  (*
  ```
  fn elem_mut_m<'a>(s: &'a mut [&'a mut i32], i: usize) -> &'a mut &'a mut i32 { &mut s[i] }
  ```
  *)
  Definition elem_mut_m : expr := (
    Skip;;                                                        (* s as a place *)
    Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;;               (* its element i *)
    let: "e" := &ᵘ (slice_elem "s" "i" (syn_bsize (uniq_borₛ i32ₛ))) in   (* &mut s[i] *)
    (Skip;; #☠);;                                                 (* give up s *)
    jump: "return" ["e"])%E.

  Definition ret_em : predl_trans' [uniq_borₛ Mₛ] (uniq_borₛ Mₛ) := λ post '-[e], post e.

  (** As [elem_mut], for elements of a prophetic type: the slice borrow is given up with the
      element borrowed and the other elements unblocked ([type_giveup_vplace_uniq_instr] at a
      slice root, a step); its final value has the final value of [e] at [i], and the
      (denotations of the) current values of the other elements. *)
  Lemma elem_mut_m_type ϝ α (k vs vi: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} (Mt α)] } ret_em]
        +[vs ◁ᵥ &uniq{α} (slice_ty (Mt α)); vi ◁ᵥ int_ty usize]
        (subst "return" k (subst "s" vs (subst "i" vi elem_mut_m)))
        (λ post '-[s; i], λ mask π,
          (Z.to_nat i < length (uniq_bor_current (𝔄:=sliceₛ Mₛ) s) ∧
          ∀ e: ~~(uniq_borₛ Mₛ),
            uniq_bor_current e = uniq_bor_current (𝔄:=sliceₛ Mₛ) s !!! Z.to_nat i →
            uniq_bor_future (𝔄:=sliceₛ Mₛ) s π =
              <[Z.to_nat i := uniq_bor_future e π]> (vπ (uniq_bor_current (𝔄:=sliceₛ Mₛ) s) π) →
            post e mask π)%type).
  Proof.
    rewrite /elem_mut_m /slice_elem. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_slice_to_vplace_instr _ _ _ vs α (Mt α)). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_split_path_instr _ _ _ vs (PUniq α PHole) PHole (Mt α) vi);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_split_const_instr _ _ _ vs (PUniq α PHole) (Ks1 (Mt α) vi) (Mt α) 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_subslice_to_array_instr _ _ _ vs (PUniq α PHole) (Ks2 (Mt α) vi) (Mt α) 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* &mut s[i], at α *)
      tyapply type_let.
      { rewrite -(Kel_vexpr (𝔄:=Mₛ) α (Mt α) inhabitant).
        apply (type_borrow_place_instr _ _ _ vs (Kel α (Mt α) (inhabitant: ~~ Mₛ) vi) α (Mt α));
          [done|solve_typing|simpl; solve_typing..]. }
      { solve_typing. } { reflexivity. }
      iIntros (ve). simpl_subst.
      (* give up s with the element borrowed, in a step *)
      tyapply type_seq.
      { apply (type_giveup_vplace_uniq_instr _ _ _ vs α
          (ConcatLty (SliceLty (Mt α)) (ConcatLty (ArrayLty 1 (UniqBlocked (Mt α) α))
            (SliceLty (Mt α)) (ConstLength 1)) (VariableLength (of_val vi))));
          [solve_typing|solve_typing|done]. }
      { solve_typing. } { reflexivity. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [s [i []]] mask π. simpl.
    destruct s as [[[[[l xs] ξi] d] g] idx].
    rewrite /trans_upper /trans_tail /trans_lower /ret_em /=. intros [Hi Hspec].
    split; [lia|]. intros Hk. rewrite Hk.
    have Hlt : (Z.to_nat i < length xs)%nat by lia.
    destruct (lookup_lt_is_Some_2 xs (Z.to_nat i) Hlt) as [x Hx].
    rewrite (drop_S xs x (Z.to_nat i) Hx) /=.
    split; [lia|]. split; [done|].
    intros m1 Hm1 Hfin. apply Hspec.
    { rewrite Hm1. symmetry. by apply list_lookup_total_correct. }
    rewrite Hfin.
    destruct m1 as [[[[[l1 y1] ζ1] d1] g1] idx1]. simpl in Hm1. subst y1.
    rewrite insert_take_drop; [|rewrite length_fmap; lia].
    rewrite !fmap_app /= drop_0.
    rewrite -!fmap_take -!fmap_drop -!list_fmap_compose.
    apply (f_equal2 app); [|apply (f_equal2 cons)].
    - apply list_fmap_ext=> j y _. by destruct y as [[[[[??]?]?]?]?].
    - by rewrite uniq_bor_future_eq.
    - change (list_fmap _ _ ?f (?g <$> ?l)) with (f <$> (g <$> l)).
      rewrite -list_fmap_compose. apply list_fmap_ext=> j y _. by destruct y as [[[[[??]?]?]?]?].
  Qed.
End slice_borrow.
