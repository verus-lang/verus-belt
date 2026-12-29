From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int value_ctx own shr_bor uniq_bor array slice
  place_own place_proj_rules place_read.
From lrust.typing Require Import uniq_util tyapply place_res_ops.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * Slice patterns with elements from the end ([design_docs/subslice.md], [EndLength])

The patterns [[first, .., last]], [[.., last]] and [[a, rest @ .., b]] on a slice [[i32]]. MIR
elaborates [last] as [ConstantIndex { offset: 1, from_end: true }] and [rest] as
[Subslice { from: 1, to: 1, from_end: true }]: [PjConstIndex 1] elaborated from the end (the
context [Kidx i32t (EndLength 1) …]: the slice split at [len - 1], [pj_cindex_slice_end],
[pu_cindex_uslice_end]) and [PjSubslice 1 1 true] (the right part after the first element, split
again at [len - 1], its left part: [pj_subslice_slice_end]). [first] is
[ConstantIndex { offset: 0, from_end: false }] ([PjConstIndex 0], [pj_cindex_slice]).

- [read_shr_first], [read_shr_last]: [let &[first, .., last] = s] for [s: &[i32]] (MIR:
  [first = copy ( *s)[0 of 2]], [last = copy ( *s)[-1 of 2]]): reads below the shared
  reference ([type_read_proj_instr]);
- [share_shr_last]: [let [.., last] = s] (MIR: [last = &( *s)[-1 of 1]]): a shared borrow of the
  last element ([type_share_proj_instr]);
- [share_shr_rest]: [let [_, rest @ .., _] = s] (MIR: [rest = &( *s)[1:-1]]): a shared borrow
  of the middle part, of type [[i32]] ([type_share_proj_instr]; the left part of a split at
  [EndLength] below the shared reference, [pctx_rtail]); its value is the slice without its
  first and last elements;
- [share_box_last], [share_box_rest]: the same for [b: Box<[i32]>], the pointee of the box
  being shared and blocked as a whole;
- [read_uniq_last]: [let [.., last] = *s] for a root [s: &mut [i32]] (MIR:
  [last = copy ( *s)[-1 of 1]]): a read below the borrow ([pu_cindex_uslice_end]);
- [borrow_uniq_last]: [let [.., last] = p] for a local [p: &mut [i32]] (MIR:
  [last = &mut ( *p)[-1 of 1]]): a mutable borrow of the last element below the borrow
  ([type_borrow_proj_instr] with [pu_cindex_uslice_end]); the future of the borrowed slice is
  its value with the future of [last] at [len - 1];
- [share_uniq_rest]: [let [_, rest @ .., _] = &*p] for a local [p: &mut [i32]]: the middle
  part shared, the referent being shared and blocked as a whole.
- [read_res_last]: [let [.., last] = *p] for a resolved [p: &mut [i32; 3]] whose referent is the
  slice place of the array split before its last element: a read in the view of the referent
  of the resolved borrow, with a split at [EndLength] in its top region ([res_last_wf]).
- [read_res_whole]: [let x = *p] for the same [p] whose referent is split into two arrays at
  [EndLength 1]: the referent read as a whole ([res_split_wf]).
- [share_shr_left]: [&( *s)[..2]] for [s: &[i32]] whose view is split at the constant [2]: the
  left part shared below the shared reference (a left part at [ConstLength], [pctx_rtail]).
- [read_box_index]: [let x = ( *b)[i]] for [b: Box<[i32]>]: a copy of an element of the slice
  pointee of a box by a projection ([pu_index_oslice]).

The context of a from-end element is given explicitly to the rule ([K']): the elaboration
tactics ([solve_proj_ctx], [solve_proj_unf]) elaborate [PjConstIndex k] from the end when the
context of the goal is already the from-end one. *)

Section slice_patterns.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Notation i32ₛ := (intₛ i32).
  Notation St := (slice_ty i32t).
  (** The first element, the last element, and the middle part after the first element and
      before the last one. *)
  Notation Kfirst := (Kidx i32t (ConstLength 0) inhabitant PHole).
  Notation Klast := (Kidx i32t (EndLength 1) inhabitant PHole).
  Notation Krest := (PConcatR (SliceLty (OfTy i32t)) (PConcatL PHole (SliceLty (OfTy i32t)) (EndLength 1))
    (ConstLength 1)).

  Lemma read_shr_first ϝ β I (vs: val) :
    typed_instr [ϝ ⊑ₑ β] [ϝ ⊑ₗ []] I +[vs ◁ₗ ShrLty (OfTy St) β]
      (Skip;; !ᶜ{MInt i32} (pe_addr (proj_place (PShr β PHole) Kfirst vs)))
      (λ v, +[v ◁ᵥ i32t; vs ◁ₗ ShrLty (OfTy St) β])
      (λ post '-[x], λ mask π, (0 < length x.1.2)%nat ∧ post -[x.1.2 !!! 0%nat; x] mask π).
  Proof.
    eapply typed_instr_tr_eq.
    { tyexact (type_read_proj_instr _ _ _ vs (PShr β PHole) _ [PjConstIndex 0] St Kfirst);
        [solve_proj_rd|apply _|solve_typing|solve_proj_skips; done|rewrite /lty_num_skips /=; lia]. }
    intros post [[x ζm] []] mask π [Hi Hp]. simpl in *. split; [split; [lia|done]|]. intros x1 ->. done.
  Qed.

  Lemma read_shr_last ϝ β I (vs: val) :
    typed_instr [ϝ ⊑ₑ β] [ϝ ⊑ₗ []] I +[vs ◁ₗ ShrLty (OfTy St) β]
      (Skip;; !ᶜ{MInt i32} (pe_addr (proj_place (PShr β PHole) Klast vs)))
      (λ v, +[v ◁ᵥ i32t; vs ◁ₗ ShrLty (OfTy St) β])
      (λ post '-[x], λ mask π, (1 ≤ length x.1.2)%nat ∧
        post -[x.1.2 !!! (length x.1.2 - 1)%nat; x] mask π).
  Proof.
    eapply typed_instr_tr_eq.
    { tyexact (type_read_proj_instr _ _ _ vs (PShr β PHole) _ [PjConstIndex 1] St Klast);
        [solve_proj_rd|apply _|solve_typing|solve_proj_skips; done|rewrite /lty_num_skips /=; lia]. }
    intros post [[x ζm] []] mask π [Hi Hp]. simpl in *. split; [split; [lia|done]|]. intros x1 ->. done.
  Qed.

  Lemma share_shr_last ϝ β I (vs: val) :
    typed_instr [ϝ ⊑ₑ β] [ϝ ⊑ₗ []] I +[vs ◁ₗ ShrLty (OfTy St) β]
      (Skip;; &ˢ (pe_ptr (proj_place (PShr β PHole) Klast vs)))
      (λ v, +[v ◁ᵥ &shr{β} i32t; vs ◁ₗ ShrLty (OfTy St) β])
      (λ post '-[x], λ mask π, (1 ≤ length x.1.2)%nat ∧ ∀ l,
        post -[(l, x.1.2 !!! (length x.1.2 - 1)%nat); x] mask π).
  Proof.
    eapply typed_instr_tr_eq.
    { tyexact (type_share_proj_instr _ _ _ vs (PShr β PHole) β (OfTy St) (OfTy St)
        [PjConstIndex 1] St Klast); [solve_proj_ctx|done|done|
        by split|simpl; solve_typing|simpl; solve_typing|
        simpl; solve_typing|simpl; solve_typing|done]. }
    intros post [x []] mask π [Hn Hp]. split; [split; [simpl; lia|done]|]. apply Hp.
  Qed.

  Lemma share_shr_rest ϝ β I (vs: val) :
    typed_instr [ϝ ⊑ₑ β] [ϝ ⊑ₗ []] I +[vs ◁ₗ ShrLty (OfTy St) β]
      (Skip;; &ˢ (pe_ptr (proj_place (PShr β PHole) Krest vs)))
      (λ v, +[v ◁ᵥ &shr{β} St; vs ◁ₗ ShrLty (OfTy St) β])
      (λ post '-[x], λ mask π, (2 ≤ length x.1.2)%nat ∧ ∀ l,
        post -[(l, take (length x.1.2 - 1 - 1) (drop 1 x.1.2)); x] mask π).
  Proof.
    eapply typed_instr_tr_eq.
    { tyexact (type_share_proj_instr _ _ _ vs (PShr β PHole) β (OfTy St) (OfTy St)
        [PjSubslice 1 1 true] St Krest); [solve_proj_ctx|done|done|
        by split|simpl; solve_typing|simpl; solve_typing|
        simpl; solve_typing|simpl; solve_typing|done]. }
    intros post [x []] mask π [Hn Hp]. split; [split; [simpl; lia|done]|]. apply Hp.
  Qed.

  Lemma share_box_last ϝ α I (vb: val) :
    typed_instr [ϝ ⊑ₑ α] [ϝ ⊑ₗ []; α ⊑ₗ [ϝ]] I +[vb ◁ₗown{0} OfTy St]
      (Skip;; &ˢ (pe_ptr (proj_place (POwn 0 PHole) Klast vb)))
      (λ v, +[v ◁ᵥ &shr{α} i32t; vb ◁ₗown{0} ShrBlocked (OfTy St) α])
      (λ post '-[x], λ mask π, (1 ≤ length x.1.2)%nat ∧ ∀ l,
        post -[(l, x.1.2 !!! (length x.1.2 - 1)%nat); x] mask π).
  Proof.
    eapply typed_instr_tr_eq.
    { tyexact (type_share_proj_instr _ _ _ vb (POwn 0 PHole) α (OfTy St)
        (ShrBlocked (OfTy St) α) [PjConstIndex 1] St Klast);
        [solve_proj_ctx|done|done|apply lty_sleaf_ofty; solve_typing|
        simpl; solve_typing|simpl; solve_typing|
        simpl; solve_typing|simpl; solve_typing|done]. }
    intros post [x []] mask π [Hn Hp]. split; [split; [simpl; lia|done]|]. apply Hp.
  Qed.

  Lemma share_box_rest ϝ α I (vb: val) :
    typed_instr [ϝ ⊑ₑ α] [ϝ ⊑ₗ []; α ⊑ₗ [ϝ]] I +[vb ◁ₗown{0} OfTy St]
      (Skip;; &ˢ (pe_ptr (proj_place (POwn 0 PHole) Krest vb)))
      (λ v, +[v ◁ᵥ &shr{α} St; vb ◁ₗown{0} ShrBlocked (OfTy St) α])
      (λ post '-[x], λ mask π, (2 ≤ length x.1.2)%nat ∧ ∀ l,
        post -[(l, take (length x.1.2 - 1 - 1) (drop 1 x.1.2)); x] mask π).
  Proof.
    eapply typed_instr_tr_eq.
    { tyexact (type_share_proj_instr _ _ _ vb (POwn 0 PHole) α (OfTy St)
        (ShrBlocked (OfTy St) α) [PjSubslice 1 1 true] St Krest);
        [solve_proj_ctx|done|done|apply lty_sleaf_ofty; solve_typing|
        simpl; solve_typing|simpl; solve_typing|
        simpl; solve_typing|simpl; solve_typing|done]. }
    intros post [x []] mask π [Hn Hp]. split; [split; [simpl; lia|done]|]. apply Hp.
  Qed.

  Lemma read_uniq_last ϝ α I (vs: val) :
    typed_instr [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] I +[vs ◁ₗ{α} OfTy St]
      (skips 17 (!ᶜ{MInt i32} (pe_addr (proj_place (PUniq α PHole) Klast vs))))%E
      (λ v, +[v ◁ᵥ i32t; vs ◁ₗ{α} OfTy St])
      (λ post '-[x], λ mask π, (1 ≤ length (uniq_bor_current (𝔄:=sliceₛ i32ₛ) x.1))%nat ∧
        post -[uniq_bor_current (𝔄:=sliceₛ i32ₛ) x.1 !!!
          (length (uniq_bor_current (𝔄:=sliceₛ i32ₛ) x.1) - 1)%nat; x] mask π).
  Proof.
    eapply typed_instr_tr_eq.
    { tyexact (type_read_proj_instr _ _ _ vs (PUniq α PHole) _ [PjConstIndex 1] St Klast);
        [solve_proj_rd|apply _|solve_typing|solve_proj_skips; done|simpl; lia]. }
    intros post [[x ζm] []] mask π [Hi Hp]. simpl in *. split; [split; [lia|done]|]. intros x1 ->. done.
  Qed.

  Lemma borrow_uniq_last ϝ κ α I (vp: val) :
    typed_instr [ϝ ⊑ₑ κ] [ϝ ⊑ₗ []; α ⊑ₗ [ϝ]] I
      +[vp ◁ₗown{8} UniqLty (OfTy St) κ]
      (skips 14 (&ᵘ (pe_ptr (proj_place (POwn 8 (PUniq κ PHole)) Klast vp))))%E
      (λ v, +[v ◁ᵥ &uniq{α} i32t; vp ◁ₗown{8} UniqLty (UniqBlocked St α) κ])
      (λ post '-[x], λ mask π,
        (1 ≤ length (uniq_bor_current (𝔄:=sliceₛ i32ₛ) x.1.2))%nat ∧
        ∀ (mw: ~~ (uniq_borₛ (sliceₛ i32ₛ))) (me: ~~ (uniq_borₛ i32ₛ)),
          uniq_bor_current mw = uniq_bor_current (𝔄:=sliceₛ i32ₛ) x.1.2 →
          uniq_bor_current me = uniq_bor_current (𝔄:=sliceₛ i32ₛ) x.1.2 !!!
            (length (uniq_bor_current (𝔄:=sliceₛ i32ₛ) x.1.2) - 1)%nat →
          uniq_bor_future mw π = prfn_den (lty_rfn (pctx_plug Klast (UniqBlocked i32t α))
            (uniq_bor_current (𝔄:=sliceₛ i32ₛ) x.1.2)
            [(pctx_vpath (PUniq α Klast), uniq_bor_ξi me)] []) π →
          post -[me; (x.1, (pctx_vpath (𝔅:=sliceₛ i32ₛ) (POwn 8 (PUniq κ PHole)), uniq_bor_ξi mw)
            :: x.2)] mask π).
  Proof.
    eapply typed_instr_tr_eq.
    { tyexact (type_borrow_proj_instr _ _ _ vp (POwn 8 (PUniq κ PHole)) α [PjConstIndex 1] St Klast);
        [solve_proj_unf|done|done|solve_proj_side|solve_typing|solve_typing|
         solve_typing|solve_proj_side|solve_typing|solve_typing|solve_typing|solve_proj_skips; done|simpl; lia]. }
    intros post [x []] mask π [Hn Hp]. split; [simpl; lia|]. intros mw me ?? Hf. by apply Hp.
  Qed.

  Lemma share_uniq_rest ϝ κ α I (vp: val) :
    typed_instr [ϝ ⊑ₑ κ; κ ⊑ₑ α] [ϝ ⊑ₗ []; α ⊑ₗ [ϝ]] I
      +[vp ◁ₗown{0} UniqLty (OfTy St) κ]
      (Skip;; &ˢ (pe_ptr (proj_place (POwn 0 (PUniq κ PHole)) Krest vp)))
      (λ v, +[v ◁ᵥ &shr{α} St; vp ◁ₗown{0} UniqLty (ShrBlocked (OfTy St) α) κ])
      (λ post '-[x], λ mask π, (2 ≤ length (uniq_bor_current (𝔄:=sliceₛ i32ₛ) x.1.2))%nat ∧ ∀ l,
        post -[(l, take (length (uniq_bor_current (𝔄:=sliceₛ i32ₛ) x.1.2) - 1 - 1)
          (drop 1 (uniq_bor_current (𝔄:=sliceₛ i32ₛ) x.1.2))); x] mask π).
  Proof.
    eapply typed_instr_tr_eq.
    { tyexact (type_share_proj_instr _ _ _ vp (POwn 0 (PUniq κ PHole)) α (OfTy St)
        (ShrBlocked (OfTy St) α) [PjSubslice 1 1 true] St Krest);
        [solve_proj_ctx|done|done|apply lty_sleaf_ofty; solve_typing|
        simpl; solve_typing|simpl; solve_typing|
        simpl; solve_typing|simpl; solve_typing|done]. }
    intros post [x []] mask π [Hn Hp]. split; [split; [simpl; lia|done]|]. apply Hp.
  Qed.
  (** [let [.., last] = *p] for a resolved [p: &mut [i32; 3]] whose referent is the slice place
      of the array split before its last element ([EndLength 1] at the top region of the
      referent of a resolved unique borrow): the last element is read in the view of the
      referent ([type_read_place_instr]). *)
  Notation Kres_last κ := (PResUniq κ (PAsSlice 3 i32t Klast)).

  Lemma res_last_wf κ : lty_wf (pctx_plug (Kres_last κ) (OfTy i32t)).
  Proof. cbn. split_and!; try done; try exact I; naive_solver. Qed.

  Lemma read_res_last κ I p :
    typed_instr [] [κ ⊑ₗ []] I +[p ◁ₗ pctx_plug (Kres_last κ) (OfTy i32t)]
      (!ᶜ{MInt i32} (pctx_vexpr (Kres_last κ) p))
      (λ v, +[v ◁ᵥ i32t; p ◁ₗ pctx_plug (Kres_last κ) (OfTy i32t)])
      (λ post '-[x], post -[pctx_get (Kres_last κ) x.1; x]).
  Proof.
    apply (type_read_place_instr _ _ _ p (Kres_last κ) (OfTy i32t) i32t static);
      [apply lty_rleaf_ofty|apply _|solve_typing|simpl; solve_typing].
  Qed.
  (** [let x = *p] for the same resolved [p: &mut [i32; 3]] whose referent is the slice place of
      the array split before its last element, as arrays: the referent read as a whole
      ([lty_rleaf_comp], [scrleaf_concat] at [EndLength 1]: the bytes of the right part, at an
      offset that is not static, are known in the view, as it has no exclusive bytes). *)
  Notation Xres := (AsSliceLty 3 i32t
    (ConcatLty (ArrayLty 2 (OfTy i32t)) (ArrayLty 1 (OfTy i32t)) (EndLength 1))).

  Notation Kres κ := (PResUniq κ (PHole (𝔅:=arrayₛ 3 i32ₛ))).

  Lemma res_split_wf κ : lty_wf (pctx_plug (Kres κ) Xres).
  Proof. cbn. split_and!; try done; try exact I; naive_solver. Qed.

  Lemma read_res_whole κ I p :
    typed_instr [] [κ ⊑ₗ []] I +[p ◁ₗ pctx_plug (Kres κ) Xres]
      (!ᶜ{ty_mty (array_ty 3 i32t)} (pctx_vexpr (Kres κ) p))
      (λ v, +[v ◁ᵥ array_ty 3 i32t; p ◁ₗ pctx_plug (Kres κ) Xres])
      (λ post '-[x], post -[pctx_get (Kres κ) x.1; x]).
  Proof.
    apply (type_read_place_instr _ _ _ p (Kres κ) Xres (array_ty 3 i32t) (lty_rlft Xres));
      [|apply _|solve_typing|simpl; solve_typing].
    apply (lty_rleaf_comp Xres); [done|]. apply crleaf_asslice; [apply _|done|].
    apply scrleaf_concat; [done|apply scrleaf_array, crleaf_ofty; apply _|].
    apply scrleaf_array, crleaf_ofty; apply _.
  Qed.
  (** [&( *s)[..2]] for [s: &[i32]] whose view is split at the constant [2]
      ([tctx_vplace_shr_split_const]): the left part, of type [[i32]], shared below the shared
      reference ([type_share_place_instr]; a left part at [ConstLength] on the parts of split
      slices, [pctx_rtail]). Its pointer is the address of the referent with the length [2]. *)
  Notation Kleft := (PConcatL PHole (SliceLty (OfTy i32t)) (ConstLength 2)).

  Lemma share_shr_left β I (vs: val) :
    typed_instr [] [β ⊑ₗ []] I +[vs ◁ₗ pctx_plug (PShr β Kleft) (SliceLty (OfTy i32t))]
      (skips (lty_num_skips (SliceLty (OfTy i32t))) (&ˢ (pctx_vptr (PShr β Kleft) vs)))%E
      (λ v, +[v ◁ᵥ &shr{β} St; vs ◁ₗ pctx_plug (PShr β Kleft) (SliceLty (OfTy i32t))])
      (λ post '-[x], post -[(pctx_vloc (PShr β Kleft) (lty_size (SliceLty (OfTy i32t))) x.1,
        pctx_get (PShr β Kleft) x.1); x]).
  Proof.
    apply (type_share_place_instr _ _ _ vs (PShr β Kleft) β (SliceLty (OfTy i32t)) St (SliceLty (OfTy i32t)));
      [done|by split|simpl; solve_typing|simpl; solve_typing].
  Qed.
  (** [let x = ( *b)[i]] for [b: Box<[i32]>] (MIR: [x = copy ( *b)[i]]): a copy of an element of
      the slice pointee of a box by a projection ([type_read_proj_instr] with
      [pu_index_oslice]: the pointee unfolded to the slice place of its elements, split at [i]
      and [1], read, and folded back). *)
  Lemma read_box_index I (vb vi: val) :
    typed_instr [] [] I +[vb ◁ₗown{0} OfTy St; vi ◁ᵥ int_ty usize]
      (skips 13 (!ᶜ{MInt i32} (pe_addr (proj_place (POwn 0 PHole)
        (Kidx i32t (VariableLength vi) inhabitant PHole) vb))))%E
      (λ v, +[v ◁ᵥ i32t; vb ◁ₗown{0} OfTy St; vi ◁ᵥ int_ty usize])
      (λ post '-[x; i], λ mask π, Z.to_nat i < length x.1.2 ∧
        post -[x.1.2 !!! Z.to_nat i; x; i] mask π).
  Proof.
    eapply typed_instr_tr_eq.
    { tyexact (type_read_proj_instr _ _ _ vb (POwn 0 PHole) _ [PjIndex vi] St
        (Kidx i32t (VariableLength vi) inhabitant PHole));
        [solve_proj_rd|apply _|solve_typing|solve_proj_skips; done|simpl; lia]. }
    intros post [[x ζm] [i []]] mask π [Hi Hp]. simpl in *. split; [split; [lia|done]|].
    intros x1 ->. done.
  Qed.
End slice_patterns.
