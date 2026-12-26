From iris.proofmode Require Import proofmode.
From lrust.typing Require Import lft_contexts bytes_layout type_context programs.
From lrust.typing Require Export type struct slice_ty place_own place_puniq place_res place_view.
From lrust.typing Require Import value_ctx.
Set Default Proof Using "Type".

(** * Arrays (constant indices)

[array_ty n ty : type (arrayₛ n 𝔄)] is the array [[T; n]] (see
[design_docs/minirust-layout.md], "Arrays (constant indices)"): the struct of [n] fields of
type [ty] ([hreplicate n ty]) at the array layout [array_lay n 𝔄] (element [i] at offset
[array_offset n 𝔄 i = i * syn_bsize 𝔄], [array_offset_eq]). Its value is the [plist] of the
elements.

The place type of an unfolded array is the struct place [StructLty (array_lay n 𝔄) lts]
([ArrayFieldsLty]), and the place step to element [i] is the struct zipper step
[PField (array_lay n 𝔄) lb K la] ([PFieldIndex]) with [i] elements [lb] before it: the index is
[length lb], so it is in bounds by construction. Every place rule is generic in the place
context, so all of them work through [PFieldIndex]; the unfolding and folding rules below are
those of structs at the array layout. *)

Implicit Type 𝔄 𝔅: syn_type.

(** The place type of an unfolded array, and the step to an element. *)
Notation ArrayFieldsLty n 𝔄 lts := (StructLty (array_lay n 𝔄) lts) (only parsing).
Notation PFieldIndex n 𝔄 lb K la := (PField (array_lay n 𝔄) lb K la) (only parsing).

Section array.
  Context `{!typeG Σ}.

  (** Unfolding and folding an array place: an owned place, a place below a unique borrow,
      a resolved place. *)
  Lemma tctx_unfold_oplace_array {𝔄 𝔅} `{!Sized 𝔄} E L p m n `{!ArrayLen n} (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxOwnedPath K}
      (ty: type 𝔄) :
    tctx_incl E L +[p ◁ₗown{m} pctx_plug K (OfTy (array_ty n ty))]
      +[p ◁ₗown{m} pctx_plug K (ArrayFieldsLty n 𝔄 (hmap (λ _ ty, OfTy ty) (hreplicate n ty)))]
      (λ post '-[x], post -[x]).
  Proof. apply (tctx_unfold_oplace_struct E L p m (array_lay n 𝔄) K). Qed.

  Lemma tctx_fold_oplace_array {𝔄 𝔅} E L p m n `{!ArrayLen n} (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxOwnedPath K}
      (ty: type 𝔄) :
    tctx_incl E L +[p ◁ₗown{m} pctx_plug K (ArrayFieldsLty n 𝔄 (hmap (λ _ ty, OfTy ty) (hreplicate n ty)))]
      +[p ◁ₗown{m} pctx_plug K (OfTy (array_ty n ty))]
      (λ post '-[x], post -[x]).
  Proof. apply (tctx_fold_oplace_struct E L p m (array_lay n 𝔄) K). Qed.

  Lemma type_unfold_vplace_array_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p n `{!ArrayLen n} (K: pctx (arrayₛ n 𝔄) 𝔅)
      `{!PctxNoRes K} `{!PctxVRoot K} (ty: type 𝔄) :
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (OfTy (array_ty n ty))] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (ArrayFieldsLty n 𝔄 (hmap (λ _ ty, OfTy ty) (hreplicate n ty)))])
      (λ post '-[x], post -[x]).
  Proof. apply (type_unfold_vplace_struct_instr E L I p (array_lay n 𝔄) K). Qed.

  Lemma type_fold_vplace_array_instr {𝔄 𝔅} E L I p n `{!ArrayLen n} (K: pctx (arrayₛ n 𝔄) 𝔅)
      `{!PctxNoRes K} `{!PctxVRoot K} (ty: type 𝔄) :
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (ArrayFieldsLty n 𝔄 (hmap (λ _ ty, OfTy ty) (hreplicate n ty)))]
      (Seq Skip Skip) (const +[p ◁ₗ pctx_plug K (OfTy (array_ty n ty))])
      (λ post '-[x], post -[x]).
  Proof. apply (type_fold_vplace_struct_instr E L I p (array_lay n 𝔄) K). Qed.

End array.

(** * Array repeat

The array repeat [[v; n]] ([array_repeat n p], a derived form: [p] is evaluated once and
bound, then a tuple of [n] copies is built) has two rules:
- for an element of a [Copy] type, any length [n]: the value is the array of [n] copies
  ([preplicate n x]); for [n = 0] the value of [p] is dropped without a drop or a resolution
  (it is [Copy], so there is nothing to resolve);
- for an element of any type, the length [1]: the array of the one value. (Rust requires
  [Copy] (or a constant operand) for a length greater than [1]; a non-[Copy] repeat of length
  [0] drops its operand, which is not covered.)
The input value is consumed (as the fields of [type_mk_struct_val_instr]); a [Copy] value can
be duplicated before ([copy_val_tctx_incl]). *)
Section array_repeat.
  Context `{!typeG Σ}.

  Local Lemma fields_val_own_replicate {𝔄} n (ty: type 𝔄) `{!Copy ty} x w d tid :
    ty.(ty_val) x = Some w →
    ⧖d -∗ ty.(ty_gho_own) x d d tid -∗
    fields_val_own (hreplicate n ty) tid (preplicate n x) (replicate n w).
  Proof.
    iIntros (Hw) "#⧖ #Gho". iInduction n as [|n] "IH"; [done|]. simpl. iFrame "IH".
    iApply (val_own_intro_sep _ _ _ _ w d); [done|done|]. by iFrame "⧖ Gho".
  Qed.

  Local Lemma wp_array_repeat n p E Φ :
    WP p @ E {{ v, ∃ w, ⌜v = MLitV w⌝ ∗ ▷ WP MkTuple (replicate n (MLit w)) @ E {{ Φ }} }} -∗
    WP array_repeat n p @ E {{ Φ }}.
  Proof.
    iIntros "Wp". rewrite /array_repeat.
    have ->: App (Rec BAnon [BNamed "_r"] (MkTuple (replicate n (Var "_r")))) [p] =
      fill_item (AppRCtx (RecV BAnon [BNamed "_r"] (MkTuple (replicate n (Var "_r")))) [] []) p
      by done.
    iApply wp_bind. iApply (wp_wand with "Wp"). iIntros (v) "(%w & -> & Wp)". simpl.
    eapply (tac_wp_pure []); [apply (pure_array_repeat_bind n w)|done|tc_solve|].
    simpl. done.
  Qed.

  (** The array of [n] copies of a value of a [Copy] type. *)
  Lemma type_array_repeat_copy_instr {𝔄} n `{!ArrayLen n} (ty: type 𝔄) p E L I :
    Copy ty →
    typed_instr E L I +[p ◁ᵥ ty] (array_repeat n p) (λ v, +[v ◁ᵥ array_ty n ty])
      (λ post '-[x], post -[preplicate n x]).
  Proof.
    intros Hcopy. assert (NoCell 𝔄) by exact (copy_nocell ty).
    iIntros (tid post mask iκs [x []]) "_ _ _ _ _ _ $$ [p _] Obs".
    iApply wp_array_repeat. iApply (wp_val with "p"). iIntros (w d _ Hw) "#⧖ #Gho".
    iExists w. iSplit; [done|]. iIntros "!>".
    iMod (val_own_struct (array_lay n 𝔄) (hreplicate n ty) (preplicate n x) tid (replicate n w)
      with "[]") as "Own"; [by iApply fields_val_own_replicate|].
    rewrite -fmap_replicate.
    eapply (tac_wp_pure []); [apply (pure_mk_tuple (replicate n w))|done|tc_solve|simpl; iApply wp_value].
    iExists -[preplicate n x]. iFrame "Obs". iSplit; [|done]. iExists _.
    iSplit; [by rewrite eval_path_of_val|]. done.
  Qed.

  (** The array of one value, of any type. *)
  Lemma type_array_repeat_one_instr {𝔄} (ty: type 𝔄) p E L I :
    typed_instr E L I +[p ◁ᵥ ty] (array_repeat 1 p) (λ v, +[v ◁ᵥ array_ty 1 ty])
      (λ post '-[x], post -[-[x]]).
  Proof.
    iIntros (tid post mask iκs [x []]) "_ _ _ _ _ _ $$ [p _] Obs".
    iApply wp_array_repeat. iApply (wp_val_own with "p"). iIntros (w) "Own".
    iExists w. iSplit; [done|]. iIntros "!>".
    iMod (val_own_struct (array_lay 1 𝔄) (hreplicate 1 ty) -[x] tid [w] with "[Own]") as "Own".
    { simpl. by iFrame. }
    eapply (tac_wp_pure []); [apply (pure_mk_tuple [w])|done|tc_solve|simpl; iApply wp_value].
    iExists -[-[x]]. iFrame "Obs". iSplit; [|done]. iExists _.
    iSplit; [by rewrite eval_path_of_val|]. done.
  Qed.
End array_repeat.
