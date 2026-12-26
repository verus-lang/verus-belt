From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit sum value_ctx own shr_bor uniq_util uniq_bor place_own place_share place_share_comp.
From lrust.typing Require Import place_fat place_read place_pshr lty_wf place_proj_base place_shrblk_conv tyapply.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * Folding and unfolding under [ShrBlocked], and a structured view of a shared reference
    ([design_docs/shrblocked-lty.md] §4.1, §4.2)

- [x: Box<(i32, i32)>] shared as a whole at [α], [ShrBlocked (StructLty …) α]: folded into the
  shared-blocked leaf [ShrBlocked (OfTy (i32, i32)) α] ([type_shrblk_fold_struct_instr]) and
  unfolded again ([type_shrblk_unfold_struct_instr]); likewise [x: Box<[i32; 2]>] as the slice
  place of its elements ([type_shrblk_fold_array_instr], [type_shrblk_unfold_array_instr]).
  Each is a ghost instruction ([Seq Skip Skip]).
- A shared reference [r: &Option<i32>] at [Some], viewed as
  [ShrLty (SumLty … Some (OfTy i32)) β] ([tctx_shr_to_view]; the variant is the precondition):
  its payload is read through the view ([type_read_place_instr] at [PShr β (PSum … PHole)]),
  without a case analysis. *)

Section shrblk_conv.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).

  (* [(i32, i32)], laid out by [repr(C)]. *)
  Local Definition PL := c_layout [MInt i32; MInt i32].
  Local Definition Pt := struct_ty PL +[i32t; i32t].
  Local Definition OL := c_layout [syn_mty (structₛ PL [intₛ i32; intₛ i32]); MInt u8].

  Local Notation E := ([]: elctx).

  (** The shared-blocked struct of the fields of [*x], [x: Box<(i32, i32)>], folded into the
      shared-blocked leaf of its type. *)
  Lemma shrblk_struct_fold α I p :
    let K := POwn 8 (PHole (𝔅:=structₛ PL [intₛ i32; intₛ i32])) in
    typed_ctx_instr E [α ⊑ₗ []] I
      +[p ◁ₗ pctx_plug K (ShrBlocked (StructLty PL +[OfTy i32t; OfTy i32t]) α)] (Seq Skip Skip)
      [α ⊑ₗ []] I (const +[p ◁ₗ pctx_plug K (ShrBlocked (OfTy Pt) α)]) (λ post '-[x], post -[x]).
  Proof.
    intros K. apply (type_shrblk_fold_struct_instr _ _ _ p PL K +[i32t; i32t] α);
      [done|solve_typing].
  Qed.

  (** The same inside the referent of [x: &mut ((i32, i32), u8)]: the struct [( *x).0], shared as
      a whole, is folded below the unique borrow (its hole is not the whole referent,
      [pctx_uend K = None]). *)
  Lemma shrblk_struct_fold_below_uniq α κ I p :
    let K := PUniq κ (GPField OL false +[] (PHole (𝔅:=structₛ PL [intₛ i32; intₛ i32]))
      +[OfTy (int_ty u8)]) in
    typed_ctx_instr E [α ⊑ₗ [κ]; κ ⊑ₗ []] I
      +[p ◁ₗ pctx_plug K (ShrBlocked (StructLty PL +[OfTy i32t; OfTy i32t]) α)] (Seq Skip Skip)
      [α ⊑ₗ [κ]; κ ⊑ₗ []] I (const +[p ◁ₗ pctx_plug K (ShrBlocked (OfTy Pt) α)])
      (λ post '-[x], post -[x]).
  Proof.
    intros K. apply (type_shrblk_fold_struct_instr _ _ _ p PL K +[i32t; i32t] α);
      [done|solve_typing].
  Qed.

  (** And unfolded again. *)
  Lemma shrblk_struct_unfold α I p :
    let K := POwn 8 (PHole (𝔅:=structₛ PL [intₛ i32; intₛ i32])) in
    typed_ctx_instr E [α ⊑ₗ []] I +[p ◁ₗ pctx_plug K (ShrBlocked (OfTy Pt) α)] (Seq Skip Skip)
      [α ⊑ₗ []] I
      (const +[p ◁ₗ pctx_plug K (ShrBlocked (StructLty PL +[OfTy i32t; OfTy i32t]) α)])
      (λ post '-[x], post -[x]).
  Proof.
    intros K. apply (type_shrblk_unfold_struct_instr _ _ _ p PL K +[i32t; i32t] α);
      [done|by vm_compute|solve_typing].
  Qed.

  (** The shared-blocked slice place of the elements of [*x], [x: Box<[i32; 2]>], folded into
      the shared-blocked leaf of [[i32; 2]], and unfolded again. *)
  Lemma shrblk_array_fold α I p :
    let K := POwn 8 (PHole (𝔅:=arrayₛ 2 (intₛ i32))) in
    typed_ctx_instr E [α ⊑ₗ []] I
      +[p ◁ₗ pctx_plug K (ShrBlocked (AsSliceLty 2 i32t (SliceLty (OfTy i32t))) α)] (Seq Skip Skip)
      [α ⊑ₗ []] I (const +[p ◁ₗ pctx_plug K (ShrBlocked (OfTy (array_ty 2 i32t)) α)])
      (λ post '-[x], post -[x]).
  Proof.
    intros K. apply (type_shrblk_fold_array_instr _ _ _ p 2 K i32t α);
      [done|solve_typing].
  Qed.

  Lemma shrblk_array_unfold α I p :
    let K := POwn 8 (PHole (𝔅:=arrayₛ 2 (intₛ i32))) in
    typed_ctx_instr E [α ⊑ₗ []] I
      +[p ◁ₗ pctx_plug K (ShrBlocked (OfTy (array_ty 2 i32t)) α)] (Seq Skip Skip)
      [α ⊑ₗ []] I (const +[p ◁ₗ pctx_plug K (ShrBlocked (AsSliceLty 2 i32t (SliceLty (OfTy i32t))) α)])
      (λ post '-[x], post -[x]).
  Proof.
    intros K. apply (type_shrblk_unfold_array_instr _ _ _ p 2 K i32t α);
      [done|solve_typing].
  Qed.

  (* [Option<i32>], at the tagged layout. *)
  Local Definition EL := tagged_layout [zst_mty; MInt i32].
  Local Definition El : syn_typel := [unitₛ; intₛ i32].
  Local Definition opt_i32 := (enum_ty EL +[(); i32t])%T.

  (** [*r] for [r: &Option<i32>] at [Some] (e.g. [&*x] for [x: Box<Option<i32>>] matched at
      [Some] and shared as a whole, [share_whole_enum] of [compound_share.v]): the reference is
      viewed as [ShrLty (SumLty …) β], and the payload is read through the view. *)
  Lemma read_payload_shr_view β I (r: path) :
    let lt := SumLty EL +[(); i32t]%T 1%fin (OfTy i32t) in
    let K := PShr β (PSum EL +[(); i32t]%T 1%fin 0%Z PHole) in
    typed_instr E [β ⊑ₗ []] I +[r ◁ᵥ &shr{β} opt_i32] (!ᶜ{ty_mty i32t} (pctx_vexpr K r))
      (λ v, +[v ◁ᵥ i32t; r ◁ₗ ShrLty lt β])
      (λ post '-[x], λ mask π, ∃ z, x.2 = pinj (Xl:=[unitₛ; intₛ i32]) 1%fin z ∧ post -[z; (x, [])] mask π).
  Proof.
    intros lt K. eapply typed_instr_tr_eq.
    { eapply typed_instr_incl_l; [apply (tctx_shr_to_view _ _ r β lt)|].
      - done.
      - apply lty_wf_to_all=> s Hs. by apply (lty_wfg_unfold_sum s opt_i32).
      - apply (type_read_place_instr _ _ _ r K (OfTy i32t) i32t static);
          [by split|apply _|solve_typing|solve_typing]. }
    intros post [[l y] []] mask π (z & Hy & Hp). simpl in *. subst y. split.
    - done.
    - exact Hp.
  Qed.

End shrblk_conv.
