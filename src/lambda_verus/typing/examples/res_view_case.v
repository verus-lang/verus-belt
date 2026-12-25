From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit sum value_ctx own shr_bor uniq_util uniq_bor place_own place_res place_read place_res_case.
From lrust.typing Require Import tyapply.
From lrust.typing Require Import bool.
From lrust.typing.examples Require Import niche.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * A runtime case on enums inside resolved referents ([typing/place_res_case.v])

The referent of a resolved unique borrow [r: &mut Either<i32, i32>] (at the root,
[ResUniqLty _ κ]) is matched, and the branches read different payload fields of the view
([type_read_place_instr], [pctx_rleaf] below [PResUniq]):
- [match *r { Left(x) => x, Right(y) => y }], the referent an [OfTy] enum
  ([type_case_vplace_res_view]);
- the same for [r: &mut &Either<i32, i32>], [match **r], below the shared reference in the
  view;
- the same with the referent an enum at any variant ([SumAnyLty], as left by a join before the
  resolution, [lty_res_uniq_cpd]; [type_case_vplace_res_view_sumany], tagged layout:
  [sumany_discr_tagged]);
- [match *r] for a local [r] (an owned root, [type_case_oplace_res_view]);
- [match **r] for [r: &mut &mut Either<i32, i32>], at the whole referent of the nested unique
  borrow in the view;
- [match ( *r).a] for [r: &mut U], [union U { a: Either<i32, i32>, b: i32 }], below the union
  unfolded at [a] in the view;
- [match *r] for [r: &mut Option<bool>] at the niche layout [optb_layout] ([examples/niche.v]),
  the referent an enum at any variant: the discriminator reads the byte of the payload of
  [Some], through the guard of its bytes in the view ([type_case_vplace_res_view_sumany],
  [sumany_discr]: the payloads own their bytes). *)

Section res_view_case.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Local Definition El : syn_typel := [intₛ i32; intₛ i32].
  Local Definition EL := tagged_layout (syn_mty <$> El).
  Local Definition etₛ := (enumₛ EL El)%ST.
  Local Definition tyl : typel El := +[i32t; i32t].
  Local Definition et := enum_ty EL tyl.
  Local Definition lts : hlist lty El := +[OfTy i32t; OfTy i32t].

  Definition ret_z : predl_trans' [intₛ i32] (intₛ i32) := λ post '-[z], post z.

  (** The payload of the variant [i] of the enum at the place [p]. *)
  Notation pay p i := (p .as[i] .[enum_offset EL El i]).

  (** The case on the enum at the place [p], reading the payload of the variant [0] or [1]. *)
  Definition res_case (m: mty) (p: place_expr) (kr: val) : expr := (
    case: GetDiscr m (pe_addr p) of
      [ let: "y" := !ᶜ{ty_mty i32t} (pe_addr (pay p 0)) in
        jump: kr ["y"];
        let: "y" := !ᶜ{ty_mty i32t} (pe_addr (pay p 1)) in
        jump: kr ["y"] ])%E.

  (** [match *r] for the resolved [r: &mut Either<i32, i32>]. *)
  Lemma res_case_type κ I (kr vr: val) :
    ⊢ typed_body [] [κ ⊑ₗ []] I
        [kr ◁cont{[κ ⊑ₗ []], I, λ v: vec val 1, +[vhd v ◁ᵥ i32t] } ret_z]
        +[vr ◁ₗ pctx_plug (PResUniq κ PHole) (OfTy et)]
        (res_case (syn_mty etₛ) ((PEVal vr) .*{etₛ}) kr)
        (λ post '-[_], λ mask π, ∀ y, post y mask π)%type.
  Proof.
    rewrite /res_case.
    tyapply typed_body_impl; last first. {
    iApply (type_case_vplace_res_view _ _ _ _ vr κ PHole tyl +[] _ _ -[_; _]);
      [simpl; solve_typing|].
    iSplitL; [|iSplitL; [|done]].
    - (* Left(x): read the payload of variant 0 *)
      tyapply type_let.
      { apply (type_read_place_instr _ _ _ vr (PResUniq κ (PSum EL tyl 0%fin 0%Z PHole))
          (OfTy i32t) i32t static); [constructor|apply _|solve_typing|simpl; solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      iIntros (vy). pe_simpl_subst.
      tyexact (type_jump (𝔅l:=[intₛ i32]) _ _ _ [# vy]).
      { by apply elem_of_list_here. } { solve_typing. } { apply resolve_tctx_just. }
      { simpl. reflexivity. }
    - (* Right(y): read the payload of variant 1 *)
      tyapply type_let.
      { apply (type_read_place_instr _ _ _ vr (PResUniq κ (PSum EL tyl 1%fin 0%Z PHole))
          (OfTy i32t) i32t static); [constructor|apply _|solve_typing|simpl; solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      iIntros (vy). pe_simpl_subst.
      tyexact (type_jump (𝔅l:=[intₛ i32]) _ _ _ [# vy]).
      { by apply elem_of_list_here. } { solve_typing. } { apply resolve_tctx_just. }
      { simpl. reflexivity. } }
    intros post [x []] mask π Hπ. simpl. case_match.
    inv_fin i; [|intros i; inv_fin i; [|intros i; inv_fin i]]; simpl; intros; apply Hπ.
  Qed.

  (** [match **r] for the resolved [r: &mut &Either<i32, i32>] (the shared referent unfolded):
      the discriminant and the payloads are read below the shared reference in the view. *)
  Lemma res_shr_case_type κ κ' I (kr vr: val) :
    ⊢ typed_body [] [κ ⊑ₗ []; κ' ⊑ₗ []] I
        [kr ◁cont{[κ ⊑ₗ []; κ' ⊑ₗ []], I, λ v: vec val 1, +[vhd v ◁ᵥ i32t] } ret_z]
        +[vr ◁ₗ pctx_plug (PResUniq κ (PShr κ' PHole)) (OfTy et)]
        (res_case (syn_mty etₛ) ((PEVal vr) .*{at_thin_ptrₛ etₛ} .*{etₛ}) kr)
        (λ post '-[_], λ mask π, ∀ y, post y mask π)%type.
  Proof.
    rewrite /res_case.
    tyapply typed_body_impl; last first. {
    iApply (type_case_vplace_res_view _ _ _ _ vr κ (PShr κ' PHole) tyl +[] _ _ -[_; _]);
      [simpl; solve_typing|].
    iSplitL; [|iSplitL; [|done]].
    - tyapply type_let.
      { apply (type_read_place_instr _ _ _ vr (PResUniq κ (PShr κ' (PSum EL tyl 0%fin 0%Z PHole)))
          (OfTy i32t) i32t static); [split; [by split|done]|apply _|solve_typing|simpl; solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      iIntros (vy). pe_simpl_subst.
      tyexact (type_jump (𝔅l:=[intₛ i32]) _ _ _ [# vy]).
      { by apply elem_of_list_here. } { solve_typing. } { apply resolve_tctx_just. }
      { simpl. reflexivity. }
    - tyapply type_let.
      { apply (type_read_place_instr _ _ _ vr (PResUniq κ (PShr κ' (PSum EL tyl 1%fin 0%Z PHole)))
          (OfTy i32t) i32t static); [split; [by split|done]|apply _|solve_typing|simpl; solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      iIntros (vy). pe_simpl_subst.
      tyexact (type_jump (𝔅l:=[intₛ i32]) _ _ _ [# vy]).
      { by apply elem_of_list_here. } { solve_typing. } { apply resolve_tctx_just. }
      { simpl. reflexivity. } }
    intros post [x []] mask π Hπ. simpl. case_match.
    inv_fin i; [|intros i; inv_fin i; [|intros i; inv_fin i]]; simpl; intros; apply Hπ.
  Qed.

  (** [match *r] for the resolved [r: &mut Either<i32, i32>] whose referent is an enum at any
      variant. *)
  Lemma res_sumany_case_type κ I (kr vr: val) :
    ⊢ typed_body [] [κ ⊑ₗ []] I
        [kr ◁cont{[κ ⊑ₗ []], I, λ v: vec val 1, +[vhd v ◁ᵥ i32t] } ret_z]
        +[vr ◁ₗ pctx_plug (PResUniq κ PHole) (SumAnyLty EL lts)]
        (res_case (syn_mty etₛ) ((PEVal vr) .*{etₛ}) kr)
        (λ post '-[_], λ mask π, ∀ y, post y mask π)%type.
  Proof.
    rewrite /res_case.
    tyapply typed_body_impl; last first. {
    iApply (type_case_vplace_res_view_sumany _ _ _ _ vr κ PHole lts +[] _ _ -[_; _]);
      [apply sumany_discr_tagged|simpl; solve_typing|].
    iSplitL; [|iSplitL; [|done]].
    - tyapply type_let.
      { apply (type_read_place_instr _ _ _ vr (PResUniq κ (PSum EL (sumany_tyl lts) 0%fin 0%Z PHole))
          (OfTy i32t) i32t static); [constructor|apply _|solve_typing|simpl; solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      iIntros (vy). pe_simpl_subst.
      tyexact (type_jump (𝔅l:=[intₛ i32]) _ _ _ [# vy]).
      { by apply elem_of_list_here. } { solve_typing. } { apply resolve_tctx_just. }
      { simpl. reflexivity. }
    - tyapply type_let.
      { apply (type_read_place_instr _ _ _ vr (PResUniq κ (PSum EL (sumany_tyl lts) 1%fin 0%Z PHole))
          (OfTy i32t) i32t static); [constructor|apply _|solve_typing|simpl; solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      iIntros (vy). pe_simpl_subst.
      tyexact (type_jump (𝔅l:=[intₛ i32]) _ _ _ [# vy]).
      { by apply elem_of_list_here. } { solve_typing. } { apply resolve_tctx_just. }
      { simpl. reflexivity. } }
    intros post [x []] mask π Hπ. simpl. case_match.
    inv_fin i; [|intros i; inv_fin i; [|intros i; inv_fin i]]; simpl; intros; apply Hπ.
  Qed.
  (** [match *r] for a local [r: &mut Either<i32, i32>] (an owned root, [◁ₗown{n}]) whose
      referent is resolved ([type_case_oplace_res_view], [K1 = PHole]). *)
  Lemma res_own_case_type κ n I (kr vr: val) :
    ⊢ typed_body [] [κ ⊑ₗ []] I
        [kr ◁cont{[κ ⊑ₗ []], I, λ v: vec val 1, +[vhd v ◁ᵥ i32t] } ret_z]
        +[vr ◁ₗown{n} ResUniqLty (OfTy et) κ]
        (res_case (syn_mty etₛ) ((PEAt vr) .*{etₛ}) kr)
        (λ post '-[_], λ mask π, ∀ y, post y mask π)%type.
  Proof.
    rewrite /res_case.
    tyapply typed_body_impl; last first. {
    iApply (type_case_oplace_res_view _ _ _ _ vr n PHole κ PHole tyl +[] _ _ -[_; _]);
      [simpl; solve_typing|].
    iSplitL; [|iSplitL; [|done]].
    - tyapply type_let.
      { apply (type_read_place_instr _ _ _ vr (PLocal n (PResUniq κ (PSum EL tyl 0%fin 0%Z PHole)))
          (OfTy i32t) i32t static); [constructor|apply _|solve_typing|simpl; solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      iIntros (vy). pe_simpl_subst.
      tyexact (type_jump (𝔅l:=[intₛ i32]) _ _ _ [# vy]).
      { by apply elem_of_list_here. } { solve_typing. } { apply resolve_tctx_just. }
      { simpl. reflexivity. }
    - tyapply type_let.
      { apply (type_read_place_instr _ _ _ vr (PLocal n (PResUniq κ (PSum EL tyl 1%fin 0%Z PHole)))
          (OfTy i32t) i32t static); [constructor|apply _|solve_typing|simpl; solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      iIntros (vy). pe_simpl_subst.
      tyexact (type_jump (𝔅l:=[intₛ i32]) _ _ _ [# vy]).
      { by apply elem_of_list_here. } { solve_typing. } { apply resolve_tctx_just. }
      { simpl. reflexivity. } }
    intros post [x []] mask π Hπ. simpl. case_match.
    inv_fin i; [|intros i; inv_fin i; [|intros i; inv_fin i]]; simpl; intros; apply Hπ.
  Qed.

  (** [match **r] for the resolved [r: &mut &mut Either<i32, i32>]: the case is at the whole
      referent of the nested unique borrow in the view ([pctx_uend (PUniq κ' PHole) = Some κ']). *)
  Lemma res_uniq_case_type κ κ' I (kr vr: val) :
    ⊢ typed_body [] [κ ⊑ₗ []; κ' ⊑ₗ []] I
        [kr ◁cont{[κ ⊑ₗ []; κ' ⊑ₗ []], I, λ v: vec val 1, +[vhd v ◁ᵥ i32t] } ret_z]
        +[vr ◁ₗ pctx_plug (PResUniq κ (PUniq κ' PHole)) (OfTy et)]
        (res_case (syn_mty etₛ) ((PEVal vr) .*{uniq_borₛ etₛ} .*{etₛ}) kr)
        (λ post '-[_], λ mask π, ∀ y, post y mask π)%type.
  Proof.
    rewrite /res_case.
    tyapply typed_body_impl; last first. {
    iApply (type_case_vplace_res_view _ _ _ _ vr κ (PUniq κ' PHole) tyl +[] _ _ -[_; _]);
      [simpl; solve_typing|].
    iSplitL; [|iSplitL; [|done]].
    - tyapply type_let.
      { apply (type_read_place_instr _ _ _ vr (PResUniq κ (PUniq κ' (PSum EL tyl 0%fin 0%Z PHole)))
          (OfTy i32t) i32t static); [constructor|apply _|solve_typing|simpl; solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      iIntros (vy). pe_simpl_subst.
      tyexact (type_jump (𝔅l:=[intₛ i32]) _ _ _ [# vy]).
      { by apply elem_of_list_here. } { solve_typing. } { apply resolve_tctx_just. }
      { simpl. reflexivity. }
    - tyapply type_let.
      { apply (type_read_place_instr _ _ _ vr (PResUniq κ (PUniq κ' (PSum EL tyl 1%fin 0%Z PHole)))
          (OfTy i32t) i32t static); [constructor|apply _|solve_typing|simpl; solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      iIntros (vy). pe_simpl_subst.
      tyexact (type_jump (𝔅l:=[intₛ i32]) _ _ _ [# vy]).
      { by apply elem_of_list_here. } { solve_typing. } { apply resolve_tctx_just. }
      { simpl. reflexivity. } }
    intros post [x []] mask π Hπ. simpl. case_match.
    inv_fin i; [|intros i; inv_fin i; [|intros i; inv_fin i]]; simpl; intros; apply Hπ.
  Qed.

  (** The union [U { a: Either<i32, i32>, b: i32 }] ([repr(C)]), unfolded at its field [a]. *)
  Local Definition Ul : syn_typel := [etₛ; intₛ i32].
  Local Definition UL := c_union_layout (syn_mty <$> Ul).
  Local Definition utyl : typel Ul := +[et; i32t].
  Local Notation Fa K := (PUnionF UL utyl (+[None; None] : hlist (λ 𝔄, option (lty 𝔄)) Ul)
    0%fin (pinj (F:=λ 𝔄, ~~𝔄) (Xl:=El) 0%fin (0%Z: ~~ (intₛ i32)) : ~~ etₛ) K).

  (** [match ( *r).a] for the resolved [r: &mut U] whose referent is the union unfolded at [a]:
      the case is below the unfolded union in the view. *)
  Lemma res_union_case_type κ I (kr vr: val) :
    ⊢ typed_body [] [κ ⊑ₗ []] I
        [kr ◁cont{[κ ⊑ₗ []], I, λ v: vec val 1, +[vhd v ◁ᵥ i32t] } ret_z]
        +[vr ◁ₗ pctx_plug (PResUniq κ (Fa PHole)) (OfTy et)]
        (res_case (syn_mty etₛ) ((PEVal vr) .*{unionₛ UL Ul} .[union_offset UL Ul 0]) kr)
        (λ post '-[_], λ mask π, ∀ y, post y mask π)%type.
  Proof.
    rewrite /res_case.
    tyapply typed_body_impl; last first. {
    iApply (type_case_vplace_res_view _ _ _ _ vr κ (Fa PHole) tyl +[] _ _ -[_; _]);
      [simpl; solve_typing|].
    iSplitL; [|iSplitL; [|done]].
    - tyapply type_let.
      { apply (type_read_place_instr _ _ _ vr (PResUniq κ (Fa (PSum EL tyl 0%fin 0%Z PHole)))
          (OfTy i32t) i32t static); [constructor|apply _|solve_typing|simpl; solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      iIntros (vy). pe_simpl_subst.
      tyexact (type_jump (𝔅l:=[intₛ i32]) _ _ _ [# vy]).
      { by apply elem_of_list_here. } { solve_typing. } { apply resolve_tctx_just. }
      { simpl. reflexivity. }
    - tyapply type_let.
      { apply (type_read_place_instr _ _ _ vr (PResUniq κ (Fa (PSum EL tyl 1%fin 0%Z PHole)))
          (OfTy i32t) i32t static); [constructor|apply _|solve_typing|simpl; solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      iIntros (vy). pe_simpl_subst.
      tyexact (type_jump (𝔅l:=[intₛ i32]) _ _ _ [# vy]).
      { by apply elem_of_list_here. } { solve_typing. } { apply resolve_tctx_just. }
      { simpl. reflexivity. } }
    intros post [x []] mask π Hπ. simpl. case_match.
    inv_fin i; [|intros i; inv_fin i; [|intros i; inv_fin i]]; simpl; intros; apply Hπ.
  Qed.

  (** [Option<bool>] at the niche layout [optb_layout]: [None] is the byte [2], which the
      discriminator reads in the payload of [Some]. *)
  Local Definition Ol : syn_typel := [unitₛ; boolₛ].
  Local Definition oₛ := (enumₛ optb_layout Ol)%ST.
  Local Definition olts : hlist lty Ol := +[OfTy ()%T; OfTy bool_ty].

  Definition ret_nb : predl_trans' [] boolₛ := λ post '-[], post false.
  Definition ret_b : predl_trans' [boolₛ] boolₛ := λ post '-[b], post b.

  (** The case on the enum at the place [p]: [None] jumps to [kn], [Some] reads its payload and
      jumps to [ks]. *)
  Definition res_niche_case (m: mty) (p: place_expr) (kn ks: val) : expr := (
    case: GetDiscr m (pe_addr p) of
      [ jump: kn [];
        let: "y" := !ᶜ{ty_mty bool_ty} (pe_addr (p .as[1] .[enum_offset optb_layout Ol 1])) in
        jump: ks ["y"] ])%E.

  (** [match *r { None => false, Some(b) => b }] for the resolved [r: &mut Option<bool>] whose
      referent is an enum at any variant. *)
  Lemma res_niche_case_type κ I (kn ks vr: val) :
    ⊢ typed_body [] [κ ⊑ₗ []] I
        [kn ◁cont{[κ ⊑ₗ []], I, λ v: vec val 0, +[] } ret_nb;
         ks ◁cont{[κ ⊑ₗ []], I, λ v: vec val 1, +[vhd v ◁ᵥ bool_ty] } ret_b]
        +[vr ◁ₗ pctx_plug (PResUniq κ PHole) (SumAnyLty optb_layout olts)]
        (res_niche_case (syn_mty oₛ) ((PEVal vr) .*{oₛ}) kn ks)
        (λ post '-[_], λ mask π, ∀ y, post y mask π)%type.
  Proof.
    rewrite /res_niche_case.
    tyapply typed_body_impl; last first. {
    iApply (type_case_vplace_res_view_sumany _ _ _ _ vr κ PHole olts +[] _ _ -[_; _]);
      [|simpl; solve_typing|].
    { intros j. right. inv_fin j; [done|]. intros j. inv_fin j; [done|]. intros j. inv_fin j. }
    iSplitL; [|iSplitL; [|done]].
    - (* None *)
      tyexact (type_jump (𝔅l:=[]) _ _ _ [#]).
      { by apply elem_of_list_here. } { solve_typing. } { apply resolve_tctx_just. }
      { simpl. reflexivity. }
    - (* Some(b): the payload read in the view *)
      tyapply type_let.
      { apply (type_read_place_instr _ _ _ vr
          (PResUniq κ (PSum optb_layout (sumany_tyl olts) 1%fin false PHole))
          (OfTy bool_ty) bool_ty static); [constructor|apply _|solve_typing|simpl; solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      iIntros (vy). pe_simpl_subst.
      tyexact (type_jump (𝔅l:=[boolₛ]) _ _ _ [# vy]).
      { by apply elem_of_list_further, elem_of_list_here. } { solve_typing. }
      { apply resolve_tctx_just. } { simpl. reflexivity. } }
    intros post [x []] mask π Hπ. simpl. case_match.
    inv_fin i; [|intros i; inv_fin i; [|intros i; inv_fin i]]; simpl; intros; apply Hπ.
  Qed.

End res_view_case.
