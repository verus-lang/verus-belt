From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit value_ctx own shr_bor uniq_util uniq_bor place_own place_share place_share_comp place_puniq slice_ty.
From lrust.typing Require Import place_fat place_read place_res_ops bytes_comb tyapply.
From lrust.typing.examples Require Import tstruct.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * Sharing a slice place at a fat position as a whole

A slice split after its first element, which is shared at [β]
([ConcatLty (ArrayLty 1 (ShrBlocked (OfTy i32) β)) (SliceLty (OfTy i32)) (ConstLength 1)]: the right
part has no known length):
- the pointee of [b: Box<[i32]>]: [&*b] at [α ⊑ β] ([type_share_place_comp_instr]): the pointee
  becomes [ShrBlocked _ α] ([lty_scnt]: one step, for the slice of folded elements); the shared reference is
  the fat pointer to the pointee; after [α], the pointee is given back
  ([unblock_tctx_vplace_shr_deep]);
- the referent of [x: &mut [i32]]: [&*x], in the body of the borrow ([vroot_bacc_cpd_fat]);
  after [α], the referent is given back;
- on a tail path below the last pointer step, where the facts of that pointer align the slice
  ([pctx_vptrs_ltail_aligned]): the slice tail of [b: Box<S>] and of [x: &mut S] for
  [struct S { len: usize, data: [i32] }] ([&b.data], [&x.data]), and the pointee of the nested
  box of [b: Box<Box<[i32]>>] ([&**b]). *)

Section compound_fat.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Notation i32ₛ := (intₛ i32).

  Local Notation E := ([]: elctx).

  Local Notation Xs β := (ConcatLty (ArrayLty 1 (ShrBlocked (OfTy i32t) β)) (SliceLty (OfTy i32t))
    (ConstLength 1)).
  Local Notation Xs' α β := (ShrBlocked (Xs β) α).

  (** ** [b: Box<[i32]>] *)

  Local Notation KB := (POwn 0 (PHole (𝔅:=sliceₛ i32ₛ))).

  (** [&*b]. *)
  Lemma share_whole_box_slice α β I p :
    typed_instr E [α ⊑ₗ [β]; β ⊑ₗ []] I +[p ◁ₗ pctx_plug KB (Xs β)]
      (skips (lty_scnt (Xs β)) (&ˢ (pctx_vptr KB p))%E)
      (λ v, +[v ◁ᵥ &shr{α} (lty_fold (Xs β)); p ◁ₗ pctx_plug KB (Xs' α β)])
      (λ post '-[x], post -[(pctx_vloc KB (lty_size (Xs β)) x.1, pctx_get KB x.1); x]).
  Proof.
    eapply typed_instr_tr_impl;
      [|apply (type_share_place_comp_instr E _ I p KB (Xs β) α); [apply scomp_slice| |]].
    { intros post [x []] mask π Hp y Hy. rewrite /shr_comp_val /= in Hy. by subst. }
    - by right.
    - done.
    - done.
    - by vm_compute.
    - solve_lty_shrok.
    - simpl. solve_typing.
    - simpl. solve_typing.
  Qed.

  (** After [α]: the pointee is given back. *)
  Lemma unblock_whole_box_slice α β p :
    unblock_tctx E [β ⊑ₗ []] α +[p ◁ₗ pctx_plug KB (Xs' α β)] +[p ◁ₗ pctx_plug KB (Xs β)]
      (λ π '(x -:: _), λ '(x' -:: _), x' = x ∧ True).
  Proof.
    apply (unblock_tctx_vplace_shr_deep p α KB (Xs β) +[] +[] E [β ⊑ₗ []] (λ _ _ _, True));
      [simpl; solve_typing|apply unblock_tctx_nil].
  Qed.

  (** ** [x: &mut [i32]] *)

  Local Notation KU κ := (PUniq κ (PHole (𝔅:=sliceₛ i32ₛ))).

  (** [&*x]. *)
  Lemma share_whole_uniq_slice α β κ I p :
    typed_instr E [α ⊑ₗ [β]; β ⊑ₗ [κ]; κ ⊑ₗ []] I +[p ◁ₗ pctx_plug (KU κ) (Xs β)]
      (skips (lty_scnt (Xs β)) (&ˢ (pctx_vptr (KU κ) p))%E)
      (λ v, +[v ◁ᵥ &shr{α} (lty_fold (Xs β)); p ◁ₗ pctx_plug (KU κ) (Xs' α β)])
      (λ post '-[x], post -[(pctx_vloc (KU κ) (lty_size (Xs β)) x.1, pctx_get (KU κ) x.1); x]).
  Proof.
    eapply typed_instr_tr_impl;
      [|apply (type_share_place_comp_instr E _ I p (KU κ) (Xs β) α); [apply scomp_slice| |]].
    { intros post [x []] mask π Hp y Hy. rewrite /shr_comp_val /= in Hy. by subst. }
    - by left.
    - done.
    - done.
    - by vm_compute.
    - solve_lty_shrok.
    - simpl. solve_typing.
    - simpl. solve_typing.
  Qed.

  (** After [α]: the referent is given back. *)
  Lemma unblock_whole_uniq_slice α β κ p :
    unblock_tctx E [β ⊑ₗ [κ]; κ ⊑ₗ []] α +[p ◁ₗ pctx_plug (KU κ) (Xs' α β)]
      +[p ◁ₗ pctx_plug (KU κ) (Xs β)] (λ π '(x -:: _), λ '(x' -:: _), x' = x ∧ True).
  Proof.
    apply (unblock_tctx_vplace_shr_deep p α (KU κ) (Xs β) +[] +[] E [β ⊑ₗ [κ]; κ ⊑ₗ []]
      (λ _ _ _, True)); [simpl; solve_typing|apply unblock_tctx_nil].
  Qed.
  (** ** [b: Box<S>] for [struct S { len: usize, data: [i32] }] ([S_head] of
      [examples/tstruct.v]): the slice tail *)

  Local Notation usizet := (int_ty usize).
  Local Notation KT := (POwn 0 (GPField S_head true +[OfTy usizet] (PHole (𝔅:=sliceₛ i32ₛ)) +[])).

  (** [&b.data], the tail split after its first element, which is shared: the tail of the
      struct is aligned by the facts of the box. *)
  Lemma share_box_tail_slice α β I p :
    typed_instr E [α ⊑ₗ [β]; β ⊑ₗ []] I +[p ◁ₗ pctx_plug KT (Xs β)]
      (skips (lty_scnt (Xs β)) (&ˢ (pctx_vptr KT p))%E)
      (λ v, +[v ◁ᵥ &shr{α} (lty_fold (Xs β)); p ◁ₗ pctx_plug KT (Xs' α β)])
      (λ post '-[x], post -[(pctx_vloc KT (lty_size (Xs β)) x.1, pctx_get KT x.1); x]).
  Proof.
    eapply typed_instr_tr_impl;
      [|apply (type_share_place_comp_instr E _ I p KT (Xs β) α); [apply scomp_slice| |]].
    { intros post [x []] mask π Hp y Hy. rewrite /shr_comp_val /= in Hy. by subst. }
    - by right.
    - done.
    - done.
    - by vm_compute.
    - solve_lty_shrok.
    - simpl. solve_typing.
    - simpl. solve_typing.
  Qed.

  (** After [α]: the tail is given back. *)
  Lemma unblock_box_tail_slice α β p :
    unblock_tctx E [β ⊑ₗ []] α +[p ◁ₗ pctx_plug KT (Xs' α β)] +[p ◁ₗ pctx_plug KT (Xs β)]
      (λ π '(x -:: _), λ '(x' -:: _), x' = x ∧ True).
  Proof.
    apply (unblock_tctx_vplace_shr_deep p α KT (Xs β) +[] +[] E [β ⊑ₗ []] (λ _ _ _, True));
      [simpl; solve_typing|apply unblock_tctx_nil].
  Qed.

  (** ** [b: Box<Box<[i32]>>]: the pointee of the nested box *)

  Local Notation KN := (POwn 0 (POwn 0 (PHole (𝔅:=sliceₛ i32ₛ)))).

  (** [&**b]: the pointee is aligned by the facts of the nested box. *)
  Lemma share_box_box_slice α β I p :
    typed_instr E [α ⊑ₗ [β]; β ⊑ₗ []] I +[p ◁ₗ pctx_plug KN (Xs β)]
      (skips (lty_scnt (Xs β)) (&ˢ (pctx_vptr KN p))%E)
      (λ v, +[v ◁ᵥ &shr{α} (lty_fold (Xs β)); p ◁ₗ pctx_plug KN (Xs' α β)])
      (λ post '-[x], post -[(pctx_vloc KN (lty_size (Xs β)) x.1, pctx_get KN x.1); x]).
  Proof.
    eapply typed_instr_tr_impl;
      [|apply (type_share_place_comp_instr E _ I p KN (Xs β) α); [apply scomp_slice| |]].
    { intros post [x []] mask π Hp y Hy. rewrite /shr_comp_val /= in Hy. by subst. }
    - by right.
    - done.
    - done.
    - by vm_compute.
    - solve_lty_shrok.
    - simpl. solve_typing.
    - simpl. solve_typing.
  Qed.

  (** After [α]: the pointee is given back. *)
  Lemma unblock_box_box_slice α β p :
    unblock_tctx E [β ⊑ₗ []] α +[p ◁ₗ pctx_plug KN (Xs' α β)] +[p ◁ₗ pctx_plug KN (Xs β)]
      (λ π '(x -:: _), λ '(x' -:: _), x' = x ∧ True).
  Proof.
    apply (unblock_tctx_vplace_shr_deep p α KN (Xs β) +[] +[] E [β ⊑ₗ []] (λ _ _ _, True));
      [simpl; solve_typing|apply unblock_tctx_nil].
  Qed.

  (** ** [x: &mut S]: the slice tail of the referent *)

  Local Notation KUT κ := (PUniq κ (GPField S_head true +[OfTy usizet] (PHole (𝔅:=sliceₛ i32ₛ)) +[])).

  (** [&x.data]: the tail is aligned by the facts of the body of the borrow. *)
  Lemma share_uniq_tail_slice α β κ I p :
    typed_instr E [α ⊑ₗ [β]; β ⊑ₗ [κ]; κ ⊑ₗ []] I +[p ◁ₗ pctx_plug (KUT κ) (Xs β)]
      (skips (lty_scnt (Xs β)) (&ˢ (pctx_vptr (KUT κ) p))%E)
      (λ v, +[v ◁ᵥ &shr{α} (lty_fold (Xs β)); p ◁ₗ pctx_plug (KUT κ) (Xs' α β)])
      (λ post '-[x], post -[(pctx_vloc (KUT κ) (lty_size (Xs β)) x.1, pctx_get (KUT κ) x.1); x]).
  Proof.
    eapply typed_instr_tr_impl;
      [|apply (type_share_place_comp_instr E _ I p (KUT κ) (Xs β) α); [apply scomp_slice| |]].
    { intros post [x []] mask π Hp y Hy. rewrite /shr_comp_val /= in Hy. by subst. }
    - by right.
    - done.
    - done.
    - by vm_compute.
    - solve_lty_shrok.
    - simpl. solve_typing.
    - simpl. solve_typing.
  Qed.
  (** ** A struct with a slice tail shared as a whole: [S { len: usize, data: [i32] }] *)

  (** The place of [S] with its tail split as above. *)
  Local Notation Sp β := (GStructLty S_head true (+[OfTy usizet] h++ +[Xs β])).
  Local Notation KS := (POwn 0 (PHole (𝔅:=tstructₛ S_head ([intₛ usize] ++ [sliceₛ i32ₛ])))).

  (** [&*b] for [b: Box<S>] ([type_share_place_comp_instr]): the pointee becomes
      [ShrBlocked (Sp β) α]; the struct is aligned by its padding. *)
  Lemma share_whole_box_tstruct α β I p :
    typed_instr E [α ⊑ₗ [β]; β ⊑ₗ []] I +[p ◁ₗ pctx_plug KS (Sp β)]
      (skips (lty_scnt (Sp β)) (&ˢ (pctx_vptr KS p))%E)
      (λ v, +[v ◁ᵥ &shr{α} (lty_fold (Sp β)); p ◁ₗ pctx_plug KS (ShrBlocked (Sp β) α)])
      (λ post '-[x], post -[(pctx_vloc KS (lty_size (Sp β)) x.1, pctx_get KS x.1); x]).
  Proof.
    eapply typed_instr_tr_impl;
      [|apply (type_share_place_comp_instr E _ I p KS (Sp β) α);
        [apply (scomp_tstruct _ _ _ S_head KS +[OfTy usizet] (Xs β))| |]].
    { intros post [x []] mask π Hp y Hy. rewrite /shr_comp_val /= in Hy. by subst. }
    - by right.
    - done.
    - simpl. solve_lty_shrok.
    - simpl. solve_typing.
    - simpl. solve_typing.
  Qed.

  (** After [α]: the pointee is given back. *)
  Lemma unblock_whole_box_tstruct α β p :
    unblock_tctx E [β ⊑ₗ []] α +[p ◁ₗ pctx_plug KS (ShrBlocked (Sp β) α)] +[p ◁ₗ pctx_plug KS (Sp β)]
      (λ π '(x -:: _), λ '(x' -:: _), x' = x ∧ True).
  Proof.
    apply (unblock_tctx_vplace_shr_deep p α KS (Sp β) +[] +[] E [β ⊑ₗ []] (λ _ _ _, True));
      [simpl; solve_typing|apply unblock_tctx_nil].
  Qed.

  Local Notation KUS κ := (PUniq κ (PHole (𝔅:=tstructₛ S_head ([intₛ usize] ++ [sliceₛ i32ₛ])))).

  (** [&*x] for [x: &mut S]: the referent shared as a whole in the body of the borrow. *)
  Lemma share_whole_uniq_tstruct α β κ I p :
    typed_instr E [α ⊑ₗ [β]; β ⊑ₗ [κ]; κ ⊑ₗ []] I +[p ◁ₗ pctx_plug (KUS κ) (Sp β)]
      (skips (lty_scnt (Sp β)) (&ˢ (pctx_vptr (KUS κ) p))%E)
      (λ v, +[v ◁ᵥ &shr{α} (lty_fold (Sp β)); p ◁ₗ pctx_plug (KUS κ) (ShrBlocked (Sp β) α)])
      (λ post '-[x], post -[(pctx_vloc (KUS κ) (lty_size (Sp β)) x.1, pctx_get (KUS κ) x.1); x]).
  Proof.
    eapply typed_instr_tr_impl;
      [|apply (type_share_place_comp_instr E _ I p (KUS κ) (Sp β) α);
        [apply (scomp_tstruct _ _ _ S_head (KUS κ) +[OfTy usizet] (Xs β))| |]].
    { intros post [x []] mask π Hp y Hy. rewrite /shr_comp_val /= in Hy. by subst. }
    - by left.
    - done.
    - simpl. solve_lty_shrok.
    - simpl. solve_typing.
    - simpl. solve_typing.
  Qed.

  (** After [α]: the referent is given back. *)
  Lemma unblock_whole_uniq_tstruct α β κ p :
    unblock_tctx E [β ⊑ₗ [κ]; κ ⊑ₗ []] α +[p ◁ₗ pctx_plug (KUS κ) (ShrBlocked (Sp β) α)]
      +[p ◁ₗ pctx_plug (KUS κ) (Sp β)] (λ π '(x -:: _), λ '(x' -:: _), x' = x ∧ True).
  Proof.
    apply (unblock_tctx_vplace_shr_deep p α (KUS κ) (Sp β) +[] +[] E [β ⊑ₗ [κ]; κ ⊑ₗ []]
      (λ _ _ _, True)); [simpl; solve_typing|apply unblock_tctx_nil].
  Qed.
  (** ** [x: Box<T>] for [struct T { v: Box<[i32]>, n: i32 }]: a box with a slice pointee in a
      place shared as a whole *)

  (* [T], laid out by [repr(C)]. *)
  Local Definition TL := c_layout [syn_mty (boxₛ (sliceₛ i32ₛ)); MInt i32].
  Local Notation Tp β := (StructLty TL +[OwnPtrLty 0 (Xs β); OfTy i32t]).
  Local Notation KT' := (POwn 24 (PHole (𝔅:=structₛ TL [boxₛ (sliceₛ i32ₛ); i32ₛ]))).

  (** [&*x] with [x.v] unfolded and [( *x.v)[0]] shared at [β]: the struct is shared as a whole
      by the exact rule ([lty_sleaf_comp]); the pointee of [x.v] is aligned by the facts of its
      box. *)
  Lemma share_whole_box_field_slice α β I p :
    typed_instr E [α ⊑ₗ [β]; β ⊑ₗ []] I +[p ◁ₗ pctx_plug KT' (Tp β)]
      (skips (lty_num_skips (Tp β)) (&ˢ (pctx_vptr KT' p))%E)
      (λ v, +[v ◁ᵥ &shr{α} (lty_fold (Tp β)); p ◁ₗ pctx_plug KT' (ShrBlocked (Tp β) α)])
      (λ post '-[x], post -[(pctx_vloc KT' (lty_size (Tp β)) x.1, pctx_get KT' x.1); x]).
  Proof.
    tyexact (type_share_place_instr _ _ _ p KT' α (Tp β) (lty_fold (Tp β)) (ShrBlocked (Tp β) α));
      [done| |simpl; solve_typing..].
    cbn [pctx_sleaf]. apply lty_sleaf_comp; [done|done|by vm_compute|solve_typing|].
    split; [cbn; split_and!; try done; by right|cbn [lty_shr_bor_ok]; split_and?; try exact I; solve_typing].
  Qed.

  (** After [α]: the struct is given back. *)
  Lemma unblock_whole_box_field_slice α β p :
    unblock_tctx E [β ⊑ₗ []] α +[p ◁ₗ pctx_plug KT' (ShrBlocked (Tp β) α)]
      +[p ◁ₗ pctx_plug KT' (Tp β)] (λ π '(x -:: _), λ '(x' -:: _), x' = x ∧ True).
  Proof.
    tyexact (unblock_tctx_vplace_shr_deep p α KT' (Tp β) +[] +[] E [β ⊑ₗ []] (λ _ _ _, True));
      [simpl; solve_typing|apply unblock_tctx_nil].
  Qed.
End compound_fat.
