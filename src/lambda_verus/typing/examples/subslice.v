From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int value_ctx own shr_bor uniq_bor array slice
  place_own place_proj_rules.
From lrust.typing Require Import uniq_util tyapply.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * Sub-arrays at a projection ([PjSubslice], [design_docs/subslice.md])

- [read_rest]: [let [_, rest @ ..] = *x] for [x: Box<[i32; 4]>] (MIR: [rest = copy ( *x)[1..4]],
  [PjSubslice 1 4 false]): a read of the sub-array of type [[i32; 3]] ([type_read_proj_instr]);
  its value is the elements [1..4] of the array;
- [borrow_mid]: [let [_, mid @ .., _] = p] for a local [p: &mut [i32; 4]] (MIR:
  [mid = &mut ( *p)[1..3]], [PjSubslice 1 3 false]): a mutable borrow of the sub-array of type
  [[i32; 2]] below the borrow ([type_borrow_proj_instr]); its current value is the elements
  [1..3], and the future of the borrowed array is its value with the future of [mid] at
  [1..3] (the refinement of the place, [lty_rfn]);
- [share_mid]: [let [_, mid @ .., _] = s] for [s: &[i32; 4]] (MIR: [mid = &( *s)[1..3]]): a
  shared borrow of the sub-array of type [[i32; 2]] below the shared reference
  ([type_share_proj_instr]); its value is the elements [1..3];
- [share_rest]: [fn tail(s: &[i32]) -> &[i32]] with [rest = &( *s)[1:]] (MIR:
  [PjSubslice 1 0 true]): a shared borrow of the rest of the slice of type [[i32]] below the
  shared reference ([type_share_proj_instr], [pj_subslice_slice]); its value is the slice
  without its first element;
- [share_box_rest], [share_uniq_rest]: the same for [b: Box<[i32]>] and a local [p: &mut [i32]],
  the pointee of the box or the referent being shared and blocked as a whole.

The elaboration (the array as the slice place of its elements, split at [1] and at [1 + k], the
part of [k] elements seen as an array, [AsArrayLty]: [pu_subslice_uarr] below no shared
reference, [pj_subslice_array] below one) is found by [solve_proj_rd], [solve_proj_unf] and
[solve_proj_ctx]. The element type of [sub_wit] is given explicitly: inferring it from
[parray_set] makes the elaboration of the statement unify [~~ (arrayₛ k ?𝔄)] with
[plist ~~ (replicate k i32ₛ)], which exhausts the memory. *)

Section subslice.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Notation i32ₛ := (intₛ i32).
  Local Definition A4 := array_ty 4 i32t.
  Local Definition A4ₛ := arrayₛ 4 i32ₛ.

  Lemma read_rest ϝ I (vx: val) :
    typed_instr [] [ϝ ⊑ₗ []] I +[vx ◁ₗown{16} OfTy A4]
      (skips 21 (!ᶜ{ty_mty (array_ty 3 i32t)} (pe_addr (proj_place (POwn 16 PHole)
        (PAsSlice 4 i32t (Ksub i32t 1 3 (sub_wit (𝔄:=i32ₛ) 3) PHole)) vx)))%E)
      (λ v, +[v ◁ᵥ array_ty 3 i32t; vx ◁ₗown{16} OfTy A4])
      (λ post '-[x], λ mask π,
        post -[parray_set 3 (sub_wit (𝔄:=i32ₛ) 3) (take 3 (drop 1 (array_to_list (𝔄:=i32ₛ) x.1.2))); x] mask π).
  Proof.
    eapply typed_instr_tr_eq.
    { eapply (type_read_proj_instr _ _ _ vx (POwn 16 PHole) _ [PjSubslice 1 4 false] (array_ty 4 i32t));
        [solve_proj_rd|apply _|solve_typing|solve_proj_skips; done|simpl; lia]. }
    intros post [[x1 x2] []] mask π Hp. split; [split; [simpl; lia|done]|]. intros x1' Hm. cbn in Hm. subst x1'. exact Hp.
  Qed.

  Lemma borrow_mid ϝ κ α I (vp: val) :
    typed_instr [ϝ ⊑ₑ κ] [ϝ ⊑ₗ []; α ⊑ₗ [ϝ]] I
      +[vp ◁ₗown{8} UniqLty (OfTy A4) κ]
      (skips 16 (&ᵘ (pe_ptr (proj_place (POwn 8 (PUniq κ PHole))
        (PAsSlice 4 i32t (Ksub i32t 1 2 (sub_wit (𝔄:=i32ₛ) 2) PHole)) vp)))%E)
      (λ v, +[v ◁ᵥ &uniq{α} (array_ty 2 i32t); vp ◁ₗown{8} UniqLty (UniqBlocked A4 α) κ])
      (λ post '-[x], λ mask π,
        ∀ (mw: ~~ (uniq_borₛ A4ₛ)) (me: ~~ (uniq_borₛ (arrayₛ 2 i32ₛ))),
          uniq_bor_current mw = uniq_bor_current (𝔄:=A4ₛ) x.1.2 →
          uniq_bor_current me = parray_set 2 (sub_wit (𝔄:=i32ₛ) 2)
            (take 2 (drop 1 (array_to_list (𝔄:=i32ₛ) (uniq_bor_current (𝔄:=A4ₛ) x.1.2)))) →
          uniq_bor_future mw π = prfn_den (lty_rfn
            (pctx_plug (PAsSlice 4 i32t (Ksub i32t 1 2 (sub_wit (𝔄:=i32ₛ) 2) PHole)) (UniqBlocked (array_ty 2 i32t) α))
            (uniq_bor_current (𝔄:=A4ₛ) x.1.2)
            [(pctx_vpath (PUniq α (PAsSlice 4 i32t (Ksub i32t 1 2 (sub_wit (𝔄:=i32ₛ) 2) PHole))), uniq_bor_ξi me)] []) π →
          post -[me; (x.1, (pctx_vpath (𝔅:=A4ₛ) (POwn 8 (PUniq κ PHole)), uniq_bor_ξi mw) :: x.2)] mask π).
  Proof.
    eapply typed_instr_tr_eq.
    { eapply (type_borrow_proj_instr _ _ _ vp (POwn 8 (PUniq κ PHole)) α [PjSubslice 1 3 false] (array_ty 4 i32t));
        [solve_proj_unf|done|done|solve_proj_side|solve_typing|solve_typing|
         solve_typing|solve_proj_side|solve_typing|solve_typing|solve_typing|solve_proj_skips; done|simpl; lia]. }
    intros post [x []] mask π Hp. simpl. split; [lia|]. intros mw me ?? Hf. by apply Hp.
  Qed.

  (** [&( *s)[1..3]] for a shared reference [s: &[i32; 4]] at the root of a view
      ([s ◁ₗ ShrLty (OfTy A4) β]; MIR: [mid = &( *s)[1..3]] for [let [_, mid @ .., _] = s],
      [PjSubslice 1 3 false]): a shared borrow of the sub-array of type [[i32; 2]] below the
      shared reference ([type_share_proj_instr], [pj_subslice_array]); its value is the
      elements [1..3]. *)
  Lemma share_mid ϝ β I (vs: val) :
    typed_instr [ϝ ⊑ₑ β] [ϝ ⊑ₗ []] I +[vs ◁ₗ ShrLty (OfTy A4) β]
      (Skip;; &ˢ (pe_ptr (proj_place (PShr β PHole)
        (PAsSlice 4 i32t (Ksub i32t 1 2 (sub_wit (𝔄:=i32ₛ) 2) PHole)) vs)))
      (λ v, +[v ◁ᵥ &shr{β} (array_ty 2 i32t); vs ◁ₗ ShrLty (OfTy A4) β])
      (λ post '-[x], λ mask π, ∀ l,
        post -[(l, parray_set 2 (sub_wit (𝔄:=i32ₛ) 2)
          (take 2 (drop 1 (array_to_list (𝔄:=i32ₛ) x.1.2)))); x] mask π).
  Proof.
    eapply typed_instr_tr_eq.
    { eapply (type_share_proj_instr _ _ _ vs (PShr β PHole) β (OfTy A4) (OfTy A4)
        [PjSubslice 1 3 false] (array_ty 4 i32t)); [solve_proj_ctx|done|done|
        by split|simpl; solve_typing|simpl; solve_typing|
        simpl; solve_typing|simpl; solve_typing|done]. }
    intros post [x []] mask π Hp. split; [split; [simpl; lia|done]|]. apply Hp.
  Qed.

  (** The rest of [let [_, rest @ ..] = s] for [s: &[i32]] in the view of the referent: the
      slice split after its first element ([tctx_vplace_shr_split_const]), its rest a leaf of the
      slice type ([tctx_vplace_shr_slice_to_ofty], a leaf part, [design_docs/subslice.md] §7.3);
      and back ([tctx_vplace_shr_ofty_to_slice], [tctx_vplace_shr_join_const]). *)
  Lemma view_rest β (vs: val) :
    tctx_incl [] [] +[vs ◁ₗ ShrLty (SliceLty (OfTy i32t)) β]
      +[vs ◁ₗ ShrLty (ConcatLty (SliceLty (OfTy i32t)) (OfTy (slice_ty i32t)) (ConstLength 1)) β]
      (λ post '-[a], λ mask π, (1 ≤ length a.1.2)%nat ∧ post -[a] mask π).
  Proof.
    eapply tctx_incl_impl.
    { eapply tctx_incl_trans; [apply (tctx_vplace_shr_split_const _ _ _ _ PHole i32t 1)|].
      apply (tctx_vplace_shr_slice_to_ofty _ _ _ _ (PConcatR (SliceLty (OfTy i32t)) PHole (ConstLength 1)) i32t). }
    - intros post [a []] mask π Hp. exact Hp.
    - intros post post' Hpost [a []] mask π. simpl. by rewrite Hpost.
  Qed.

  Lemma view_rest_back β (vs: val) :
    tctx_incl [] [] +[vs ◁ₗ ShrLty (ConcatLty (SliceLty (OfTy i32t)) (OfTy (slice_ty i32t)) (ConstLength 1)) β]
      +[vs ◁ₗ ShrLty (SliceLty (OfTy i32t)) β] (λ post '-[a], post -[a]).
  Proof.
    eapply tctx_incl_impl.
    { eapply tctx_incl_trans;
        [apply (tctx_vplace_shr_ofty_to_slice _ _ _ _ (PConcatR (SliceLty (OfTy i32t)) PHole (ConstLength 1)) i32t); done|].
      apply (tctx_vplace_shr_join_const _ _ _ _ PHole i32t 1). }
    - intros post [a []] mask π Hp. exact Hp.
    - intros post post' Hpost [a []] mask π. simpl. by rewrite Hpost.
  Qed.

  (** [fn tail(s: &[i32]) -> &[i32] { let [_, rest @ ..] = s; rest }] (MIR:
      [rest = &( *s)[1:]], [PjSubslice 1 0 true]) for a shared reference [s] at the root of a
      view ([s ◁ₗ ShrLty (OfTy [i32]) β]): a shared borrow of the rest of the slice after its
      first element, of type [[i32]] below the shared reference ([type_share_proj_instr],
      [pj_subslice_slice]); its value is the slice without its first element, which must
      exist. *)
  Lemma share_rest ϝ β I (vs: val) :
    typed_instr [ϝ ⊑ₑ β] [ϝ ⊑ₗ []] I +[vs ◁ₗ ShrLty (OfTy (slice_ty i32t)) β]
      (Skip;; &ˢ (pe_ptr (proj_place (PShr β PHole)
        (PConcatR (SliceLty (OfTy i32t)) PHole (ConstLength 1)) vs)))
      (λ v, +[v ◁ᵥ &shr{β} (slice_ty i32t); vs ◁ₗ ShrLty (OfTy (slice_ty i32t)) β])
      (λ post '-[x], λ mask π, (1 ≤ length x.1.2)%nat ∧ ∀ l,
        post -[(l, drop 1 x.1.2); x] mask π).
  Proof.
    eapply typed_instr_tr_eq.
    { eapply (type_share_proj_instr _ _ _ vs (PShr β PHole) β (OfTy (slice_ty i32t))
        (OfTy (slice_ty i32t)) [PjSubslice 1 0 true] (slice_ty i32t)); [solve_proj_ctx|done|done|
        by split|simpl; solve_typing|simpl; solve_typing|
        simpl; solve_typing|simpl; solve_typing|done]. }
    intros post [x []] mask π [Hn Hp]. split; [split; [exact Hn|done]|]. apply Hp.
  Qed.

  (** [&( *b)[1..]] for [b: Box<[i32]>] (MIR: [rest = &( *b)[1:]], [PjSubslice 1 0 true]):
      the whole pointee of the box is shared and blocked ([ShrBlocked], [type_share_proj_instr]),
      and the rest of the slice is shared from its view ([pj_subslice_slice]). *)
  Lemma share_box_rest ϝ α I (vb: val) :
    typed_instr [ϝ ⊑ₑ α] [ϝ ⊑ₗ []; α ⊑ₗ [ϝ]] I +[vb ◁ₗown{0} OfTy (slice_ty i32t)]
      (Skip;; &ˢ (pe_ptr (proj_place (POwn 0 PHole)
        (PConcatR (SliceLty (OfTy i32t)) PHole (ConstLength 1)) vb)))
      (λ v, +[v ◁ᵥ &shr{α} (slice_ty i32t); vb ◁ₗown{0} ShrBlocked (OfTy (slice_ty i32t)) α])
      (λ post '-[x], λ mask π, (1 ≤ length x.1.2)%nat ∧ ∀ l,
        post -[(l, drop 1 x.1.2); x] mask π).
  Proof.
    eapply typed_instr_tr_eq.
    { eapply (type_share_proj_instr _ _ _ vb (POwn 0 PHole) α (OfTy (slice_ty i32t))
        (ShrBlocked (OfTy (slice_ty i32t)) α) [PjSubslice 1 0 true] (slice_ty i32t));
        [solve_proj_ctx|done|done|apply lty_sleaf_ofty; solve_typing|
        simpl; solve_typing|simpl; solve_typing|
        simpl; solve_typing|simpl; solve_typing|done]. }
    intros post [x []] mask π [Hn Hp]. split; [split; [exact Hn|done]|]. apply Hp.
  Qed.

  (** [&( *p)[1..]] for a local [p: &mut [i32]]: the same at the whole referent of the unique
      borrow. *)
  Lemma share_uniq_rest ϝ κ α I (vp: val) :
    typed_instr [ϝ ⊑ₑ κ; κ ⊑ₑ α] [ϝ ⊑ₗ []; α ⊑ₗ [ϝ]] I
      +[vp ◁ₗown{0} UniqLty (OfTy (slice_ty i32t)) κ]
      (Skip;; &ˢ (pe_ptr (proj_place (POwn 0 (PUniq κ PHole))
        (PConcatR (SliceLty (OfTy i32t)) PHole (ConstLength 1)) vp)))
      (λ v, +[v ◁ᵥ &shr{α} (slice_ty i32t);
        vp ◁ₗown{0} UniqLty (ShrBlocked (OfTy (slice_ty i32t)) α) κ])
      (λ post '-[x], λ mask π, (1 ≤ length (uniq_bor_current (𝔄:=sliceₛ i32ₛ) x.1.2))%nat ∧ ∀ l,
        post -[(l, drop 1 (uniq_bor_current (𝔄:=sliceₛ i32ₛ) x.1.2)); x] mask π).
  Proof.
    eapply typed_instr_tr_eq.
    { eapply (type_share_proj_instr _ _ _ vp (POwn 0 (PUniq κ PHole)) α (OfTy (slice_ty i32t))
        (ShrBlocked (OfTy (slice_ty i32t)) α) [PjSubslice 1 0 true] (slice_ty i32t));
        [solve_proj_ctx|done|done|apply lty_sleaf_ofty; solve_typing|
        simpl; solve_typing|simpl; solve_typing|
        simpl; solve_typing|simpl; solve_typing|done]. }
    intros post [x []] mask π [Hn Hp]. split; [split; [exact Hn|done]|]. apply Hp.
  Qed.
End subslice.
