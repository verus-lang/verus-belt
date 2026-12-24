From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit uninit value_ctx own shr_bor
  place_own place_sum drop_box elaborated_drop.
From lrust.typing Require Import tyapply.
From lrust.lang Require Import lang notation new_delete.
Set Default Proof Using "Type".

(** * Elaborated drops ([typing/elaborated_drop.v])

- [drop_P_type]: the drop of a local
  [struct P { x: Box<i32>, y: Option<Box<i32>>, z: i32 }]: [x] is an opened box (its [i32]
  pointee is dead, then the box is freed by [drop_box_fn]), [y] an opened enum (nothing to do
  for [None]; for [Some], its box is dropped in place, below the sum, by the drop glue of
  [Box<i32>]), [z] is dead. If a drop unwinds, the remaining fields are dropped in cleanup
  mode, then the unwind continuation runs.
- [drop_pair_type]: the ladder of two parts dropped by a drop glue with the implied bounds
  (the drop function of [Box<MaybeUninit<i32>>]).
- [drop_box_ref_type]: a local [Box<&'a i32>] dropped by a dangling drop glue, with nothing
  known about ['a].
- [drop_some_box_type]: [Some(b)] of a known variant: the box [b] is freed in place in the
  payload of the sum place. *)

Section elaborated_drop_examples.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Local Definition boxt := box_ty i32t.
  (* [Option<Box<i32>>], at the tagged layout. *)
  Local Definition Ol : syn_typel := [()%ST; boxₛ (intₛ i32)].
  Local Definition OL := tagged_layout [zst_mty; ptr_mty MKThin].
  Local Definition optt := (enum_ty OL +[(); boxt])%T.
  Local Definition optₛ := (enumₛ OL Ol)%ST.
  Local Definition some_w : plist (~~) Ol := -[(); (((1%positive, 0%Z), []), 0%Z)].
  (* [P]. *)
  Local Definition PL := c_layout [ptr_mty MKThin; syn_mty optₛ; MInt i32].
  Local Definition Pt := struct_ty PL +[boxt; optt; i32t].
  Local Definition Pₛ := (structₛ PL [boxₛ (intₛ i32); optₛ; intₛ i32])%ST.

  Local Definition ret_u {𝔄} : predl_trans' [𝔄] unitₛ := λ post '-[_], post ().

  Local Definition P_lt : lty Pₛ :=
    StructLty PL +[OwnPtrLty 4 (OfTy i32t); OfTy optt; OfTy i32t].
  Local Definition P_tree : edt Pₛ :=
    EOpenStruct (L:=PL) +[EOpenBox (drop_box_fn (syn_ulm (intₛ i32))) EDead;
      EOpenEnum (EL:=OL) +[EDead; EStatic true (drop_box_forget_fn i32t)]; EDead].

  Lemma P_tree_ok E L : edt_ok E L P_tree P_lt.
  Proof.
    apply edt_ok_struct. repeat apply edt_oks_cons; [| | |apply edt_oks_nil].
    - apply edt_ok_box; (done || apply drop_box_fn_type || by apply edt_ok_dead).
    - apply (edt_ok_enum _ _ _ _ _ some_w). intros i. inv_fin i; [by apply edt_ok_dead|].
      intros i. inv_fin i; [|intros i; inv_fin i].
      apply edt_ok_static_dangle; (apply typed_val_drop_glue_dangle, drop_box_forget_fn_type || apply _).
    - by apply edt_ok_dead.
  Qed.

  Lemma drop_P_type ϝ n (kn ku vx: val) :
    let I := InvCtx [] ϝ AtomicClosed in
    let T' := λ _: vec val 0, +[vx ◁ₗown{n} Moved Pt] in
    ⊢ typed_body [] [ϝ ⊑ₗ []] I [kn ◁cont{[ϝ ⊑ₗ []], I, T'} ret_u; ku ◁cont{[ϝ ⊑ₗ []], I, T'} ret_u]
        +[vx ◁ₗown{n} P_lt] (elaborated_drop P_tree vx kn ku)
        (λ post '-[_], λ mask π, post () mask π).
  Proof.
    intros I T'. tyapply typed_body_impl; last first.
    { tyexact (type_elaborated_drop [] [ϝ ⊑ₗ []] [] ϝ _ vx n P_lt P_tree +[] kn ku ret_u ret_u).
      - solve_typing.
      - apply lctx_ictx_alive_nil. solve_typing.
      - apply P_tree_ok.
      - by apply elem_of_list_here.
      - intros _. by apply elem_of_list_further, elem_of_list_here. }
    intros post [x []] mask π Hπ y. by split.
  Qed.

  (** Two leaves dropped by a drop glue with the implied bounds. *)
  Local Notation lm4 := (ulm_sz 4 4).
  Local Definition bu := box_ty (uninit lm4).
  Local Definition QL := c_layout [ptr_mty MKThin; ptr_mty MKThin].
  Local Definition Qt := struct_ty QL +[bu; bu].
  Local Definition Qₛ := (structₛ QL [boxₛ (uninit_lmₛ lm4); boxₛ (uninit_lmₛ lm4)])%ST.

  Lemma drop_pair_type ϝ n (kn ku vx: val) :
    let I := InvCtx [] ϝ AtomicClosed in
    let T' := λ _: vec val 0, +[vx ◁ₗown{n} Moved Qt] in
    ⊢ typed_body [] [ϝ ⊑ₗ []] I [kn ◁cont{[ϝ ⊑ₗ []], I, T'} ret_u; ku ◁cont{[ϝ ⊑ₗ []], I, T'} ret_u]
        +[vx ◁ₗown{n} StructLty QL +[OfTy bu; OfTy bu]]
        (elaborated_drop (EOpenStruct (L:=QL)
          (𝔄l:=[boxₛ (uninit_lmₛ lm4); boxₛ (uninit_lmₛ lm4)]) +[EStatic false (drop_box_fn lm4);
          EStatic false (drop_box_fn lm4)]) vx kn ku)
        (λ post '-[_], λ mask π, post () mask π).
  Proof.
    intros I T'. tyapply typed_body_impl; last first.
    { tyexact (type_elaborated_drop [] [ϝ ⊑ₗ []] [] ϝ _ vx n
        (StructLty QL +[OfTy bu; OfTy bu]) _ +[] kn ku ret_u ret_u).
      - solve_typing.
      - apply lctx_ictx_alive_nil. solve_typing.
      - apply edt_ok_struct. repeat apply edt_oks_cons; [| |apply edt_oks_nil];
          (apply edt_ok_static_live; (apply _ || apply typed_val_drop_glue, drop_box_fn_nounwind_type ||
            apply elctx_sat_nil || apply lctx_lft_alive_static)).
      - by apply elem_of_list_here.
      - intros _. by apply elem_of_list_further, elem_of_list_here. }
    intros post [x []] mask π Hπ y. by split.
  Qed.

  (** A dangling drop glue: nothing is known about [α] ([E = []]). *)
  Lemma drop_box_ref_type ϝ α n (kn ku vx: val) :
    let I := InvCtx [] ϝ AtomicClosed in
    let T' := λ _: vec val 0, +[vx ◁ₗown{n} Moved (box_ty (&shr{α} i32t))] in
    ⊢ typed_body [] [ϝ ⊑ₗ []] I [kn ◁cont{[ϝ ⊑ₗ []], I, T'} ret_u; ku ◁cont{[ϝ ⊑ₗ []], I, T'} ret_u]
        +[vx ◁ₗown{n} OfTy (box_ty (&shr{α} i32t))]
        (elaborated_drop (EStatic (𝔄:=boxₛ (at_thin_ptrₛ (intₛ i32))) true
          (drop_box_forget_fn (&shr{α} i32t))) vx kn ku)
        (λ post '-[_], λ mask π, post () mask π).
  Proof.
    intros I T'. tyapply typed_body_impl; last first.
    { tyexact (type_elaborated_drop [] [ϝ ⊑ₗ []] [] ϝ _ vx n
        (OfTy (box_ty (&shr{α} i32t))) _ +[] kn ku ret_u ret_u).
      - solve_typing.
      - apply lctx_ictx_alive_nil. solve_typing.
      - apply edt_ok_static_dangle; (apply typed_val_drop_glue_dangle, drop_box_forget_fn_type || apply _).
      - by apply elem_of_list_here.
      - intros _. by apply elem_of_list_further, elem_of_list_here. }
    intros post [x []] mask π Hπ y. by split.
  Qed.

  (** [Some(b)], of a known variant: the box [b] is freed in place, below the sum. *)
  Lemma drop_some_box_type ϝ n (kn ku vx: val) :
    let I := InvCtx [] ϝ AtomicClosed in
    let T' := λ _: vec val 0, +[vx ◁ₗown{n} Moved optt] in
    ⊢ typed_body [] [ϝ ⊑ₗ []] I [kn ◁cont{[ϝ ⊑ₗ []], I, T'} ret_u; ku ◁cont{[ϝ ⊑ₗ []], I, T'} ret_u]
        +[vx ◁ₗown{n} SumLty OL +[(); boxt]%T 1%fin (OwnPtrLty 4 (OfTy i32t))]
        (elaborated_drop (EVariant (EL:=OL) (𝔄l:=Ol) 1%fin
          (EOpenBox (drop_box_fn (syn_ulm (intₛ i32))) EDead)) vx kn ku)
        (λ post '-[_], λ mask π, post () mask π).
  Proof.
    intros I T'. tyapply typed_body_impl; last first.
    { tyexact (type_elaborated_drop [] [ϝ ⊑ₗ []] [] ϝ _ vx n
        (SumLty OL +[(); boxt]%T 1%fin (OwnPtrLty 4 (OfTy i32t))) _ +[] kn ku ret_u ret_u).
      - solve_typing.
      - apply lctx_ictx_alive_nil. solve_typing.
      - apply (edt_ok_variant _ _ _ +[(); boxt]%T 1%fin (some_w -!! 1%fin)).
        apply edt_ok_box; (done || apply drop_box_fn_type || by apply edt_ok_dead).
      - by apply elem_of_list_here.
      - intros _. by apply elem_of_list_further, elem_of_list_here. }
    intros post [x []] mask π Hπ y. by split.
  Qed.
End elaborated_drop_examples.
