From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit value_ctx own shr_bor uniq_util uniq_bor place_own place_share place_res.
From lrust.typing Require Import place_fat place_read place_res_ops bytes_comb tyapply slice_ty.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * Reading and sharing a compound place as a whole in a view
([design_docs/compound-read-share.md], §5.11)

The referent of a resolved unique borrow [p: &mut (i32, i32)], kept as a view of the pair
([ResUniqLty (StructLty PL +[_; _]) κ]):
- [*p] read as a whole ([type_read_place_instr], [lty_rleaf_comp] below the resolved borrow);
- [&*p] at [α ⊑ κ, β] while its first field is shared at [β] ([type_share_place_instr],
  [pctx_vcsleaf]); the place does not change;
- the same for [p: &mut S], [struct S { b: Box<(i32, i32)>, n: i32 }], with [( *p).b] unfolded
  and the first field of its pointee shared at [β] (a view through an unfolded box,
  [vcleaf_box]), and for [S { b: Box<[i32]>, n: i32 }] with the slice pointee split into
  parts ([vcleaf_sbox]);
- the pointee [*( *p).b] itself read and shared as a whole (a hole behind the box);
- [**p] read as a whole for [p: &mut &mut (i32, i32)] (a hole behind a nested unique borrow)
  and for [p: &mut &(i32, i32)] with the shared referent unfolded (a hole behind a shared
  reference). *)

Section compound_view.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Local Definition PL := c_layout [MInt i32; MInt i32].
  Local Definition Pt := struct_ty PL +[i32t; i32t].

  (** [*p] for the resolved [p: &mut (i32, i32)]. *)
  Lemma read_view_whole κ I p :
    let K := PResUniq κ (PHole (𝔅:=structₛ PL [intₛ i32; intₛ i32])) in
    let lt := StructLty PL +[OfTy i32t; OfTy i32t] in
    typed_instr [] [κ ⊑ₗ []] I +[p ◁ₗ pctx_plug K lt] (!ᶜ{ty_mty Pt} (pctx_vexpr K p))
      (λ v, +[v ◁ᵥ Pt; p ◁ₗ pctx_plug K lt])
      (λ post '-[x], post -[pctx_get K x.1; x]).
  Proof.
    intros K lt. apply (type_read_place_instr _ _ _ p K lt Pt (lty_rlft lt)); [|apply _|].
    - split; [|done]. apply (lty_rleaf_comp lt); [done|]. apply crleaf_struct; [done|].
      apply crleafs_cons; [apply crleaf_ofty; apply _|].
      apply crleafs_cons; [apply crleaf_ofty; apply _|]. apply crleafs_nil.
    - simpl. solve_typing.
  Qed.

  (** [&*p] for the resolved [p: &mut (i32, i32)] whose first field is shared at [β]. *)
  Lemma share_view_whole α β κ I p :
    let K := PResUniq κ (PHole (𝔅:=structₛ PL [intₛ i32; intₛ i32])) in
    let lt := StructLty PL +[ShrBlocked (OfTy i32t) β; OfTy i32t] in
    typed_instr [] [α ⊑ₗ [β; κ]; β ⊑ₗ []; κ ⊑ₗ []] I +[p ◁ₗ pctx_plug K lt]
      (skips (lty_num_skips lt) (&ˢ (pctx_vptr K p))%E)
      (λ v, +[v ◁ᵥ &shr{α} Pt; p ◁ₗ pctx_plug K lt])
      (λ post '-[x], post -[(pctx_vloc K (lty_size lt) x.1, pctx_get K x.1); x]).
  Proof.
    intros K lt. apply (type_share_place_instr _ _ _ p K α lt Pt lt);
      [done| |simpl; solve_typing..].
    split; [|done]. right. split_and!; [done| |simpl; solve_typing|done].
    apply vcleaf_struct; [done|]. apply vcleafs_cons; [by apply vcleaf_shrblk|].
    apply vcleafs_cons; [apply vcleaf_ofty|]. apply vcleafs_nil.
  Qed.

  Local Definition BL := c_layout [syn_mty (boxₛ (structₛ PL [intₛ i32; intₛ i32])); MInt i32].
  Local Definition Bt := struct_ty BL +[own_ty 8 Pt; i32t].

  (** [&*p] for the resolved [p: &mut S], [S { b: Box<(i32, i32)>, n: i32 }], with [( *p).b]
      unfolded and the first field of its pointee shared at [β]: shared as a whole at the value
      of the referent. *)
  Lemma share_view_whole_box α β κ I p :
    let K := PResUniq κ (PHole (𝔅:=structₛ BL [boxₛ (structₛ PL [intₛ i32; intₛ i32]); intₛ i32])) in
    let lt := StructLty BL +[OwnPtrLty 8 (StructLty PL +[ShrBlocked (OfTy i32t) β; OfTy i32t]);
      OfTy i32t] in
    typed_instr [] [α ⊑ₗ [β; κ]; β ⊑ₗ []; κ ⊑ₗ []] I +[p ◁ₗ pctx_plug K lt]
      (skips (lty_num_skips lt) (&ˢ (pctx_vptr K p))%E)
      (λ v, +[v ◁ᵥ &shr{α} Bt; p ◁ₗ pctx_plug K lt])
      (λ post '-[x], post -[(pctx_vloc K (lty_size lt) x.1, pctx_get K x.1); x]).
  Proof.
    intros K lt. tyexact (type_share_place_instr _ _ _ p K α lt Bt lt);
      [done| |simpl; solve_typing..].
    split; [|done]. right. split_and!; [done| |simpl; solve_typing|done].
    apply vcleaf_struct; [done|]. apply vcleafs_cons.
    { apply vcleaf_box; [done|]. apply vcleaf_struct; [done|].
      apply vcleafs_cons; [by apply vcleaf_shrblk|].
      apply vcleafs_cons; [apply vcleaf_ofty|]. apply vcleafs_nil. }
    apply vcleafs_cons; [apply vcleaf_ofty|]. apply vcleafs_nil.
  Qed.

  Local Definition SL := c_layout [syn_mty (boxₛ (sliceₛ (intₛ i32))); MInt i32].
  Local Definition St := struct_ty SL +[own_ty 0 (slice_ty i32t); i32t].

  (** [&*p] for the resolved [p: &mut S], [S { b: Box<[i32]>, n: i32 }], with [( *p).b]
      unfolded into its two elements (split after the first one) and the first element shared
      at [β]: shared as a whole at the value of the referent ([vcleaf_sbox]). *)
  Lemma share_view_whole_sbox α β κ I p :
    let K := PResUniq κ (PHole (𝔅:=structₛ SL [boxₛ (sliceₛ (intₛ i32)); intₛ i32])) in
    let lt := StructLty SL +[OwnPtrLty 0 (ConcatLty (ArrayLty 1 (ShrBlocked (OfTy i32t) β))
      (ArrayLty 1 (OfTy i32t)) (ConstLength 1)); OfTy i32t] in
    typed_instr [] [α ⊑ₗ [β; κ]; β ⊑ₗ []; κ ⊑ₗ []] I +[p ◁ₗ pctx_plug K lt]
      (skips (lty_num_skips lt) (&ˢ (pctx_vptr K p))%E)
      (λ v, +[v ◁ᵥ &shr{α} St; p ◁ₗ pctx_plug K lt])
      (λ post '-[x], post -[(pctx_vloc K (lty_size lt) x.1, pctx_get K x.1); x]).
  Proof.
    intros K lt. tyexact (type_share_place_instr _ _ _ p K α lt St lt);
      [done| |simpl; solve_typing..].
    split; [|done]. right. split_and!; [done| |simpl; solve_typing|done].
    apply vcleaf_struct; [done|]. apply vcleafs_cons.
    { apply vcleaf_sbox; [done|]. apply svcleaf_concat; [done| |].
      - apply svcleaf_array. by apply vcleaf_shrblk.
      - apply svcleaf_array. apply vcleaf_ofty. }
    apply vcleafs_cons; [apply vcleaf_ofty|]. apply vcleafs_nil.
  Qed.

  (** [*( *p).b] for the resolved [p: &mut S], with [( *p).b] unfolded and the first field of
      its pointee shared at [β]: the pointee is read as a whole behind the box, at [β]. *)
  Lemma read_view_box κ β I p :
    let K := PResUniq κ (GPField BL false +[] (POwn 8 (PHole (𝔅:=structₛ PL [intₛ i32; intₛ i32])))
      +[OfTy i32t]) in
    let lt := StructLty PL +[ShrBlocked (OfTy i32t) β; OfTy i32t] in
    typed_instr [] [β ⊑ₗ []; κ ⊑ₗ []] I +[p ◁ₗ pctx_plug K lt] (!ᶜ{ty_mty Pt} (pctx_vexpr K p))
      (λ v, +[v ◁ᵥ Pt; p ◁ₗ pctx_plug K lt])
      (λ post '-[x], post -[pctx_get K x.1; x]).
  Proof.
    intros K lt. tyexact (type_read_place_instr _ _ _ p K lt Pt (lty_rlft lt)); [|apply _|].
    - split; [|done]. apply (lty_rleaf_comp lt); [done|]. apply crleaf_struct; [done|].
      apply crleafs_cons; [apply crleaf_shrblk; [apply _|done]|].
      apply crleafs_cons; [apply crleaf_ofty; apply _|]. apply crleafs_nil.
    - simpl. solve_typing.
  Qed.

  (** [&*( *p).b] for the same place, at [α ⊑ κ, β]: shared as a whole behind the box. *)
  Lemma share_view_box α β κ I p :
    let K := PResUniq κ (GPField BL false +[] (POwn 8 (PHole (𝔅:=structₛ PL [intₛ i32; intₛ i32])))
      +[OfTy i32t]) in
    let lt := StructLty PL +[ShrBlocked (OfTy i32t) β; OfTy i32t] in
    typed_instr [] [α ⊑ₗ [β; κ]; β ⊑ₗ []; κ ⊑ₗ []] I +[p ◁ₗ pctx_plug K lt]
      (skips (lty_num_skips lt) (&ˢ (pctx_vptr K p))%E)
      (λ v, +[v ◁ᵥ &shr{α} Pt; p ◁ₗ pctx_plug K lt])
      (λ post '-[x], post -[(pctx_vloc K (lty_size lt) x.1, pctx_get K x.1); x]).
  Proof.
    intros K lt. tyexact (type_share_place_instr _ _ _ p K α lt Pt lt);
      [done| |simpl; solve_typing..].
    split; [|done]. right. split_and!; [done| |simpl; solve_typing|done].
    apply vcleaf_struct; [done|]. apply vcleafs_cons; [by apply vcleaf_shrblk|].
    apply vcleafs_cons; [apply vcleaf_ofty|]. apply vcleafs_nil.
  Qed.

  (** [**p] for the resolved [p: &mut &mut (i32, i32)] whose first field is shared at [β]:
      read as a whole below the nested unique borrow, at [β]. *)
  Lemma read_view_uniq κ κ' β I p :
    let K := PResUniq κ (PUniq κ' (PHole (𝔅:=structₛ PL [intₛ i32; intₛ i32]))) in
    let lt := StructLty PL +[ShrBlocked (OfTy i32t) β; OfTy i32t] in
    typed_instr [] [β ⊑ₗ []; κ' ⊑ₗ []; κ ⊑ₗ []] I +[p ◁ₗ pctx_plug K lt]
      (!ᶜ{ty_mty Pt} (pctx_vexpr K p))
      (λ v, +[v ◁ᵥ Pt; p ◁ₗ pctx_plug K lt])
      (λ post '-[x], post -[pctx_get K x.1; x]).
  Proof.
    intros K lt. tyexact (type_read_place_instr _ _ _ p K lt Pt (lty_rlft lt)); [|apply _|].
    - split; [|done]. apply (lty_rleaf_comp lt); [done|]. apply crleaf_struct; [done|].
      apply crleafs_cons; [apply crleaf_shrblk; [apply _|done]|].
      apply crleafs_cons; [apply crleaf_ofty; apply _|]. apply crleafs_nil.
    - simpl. solve_typing.
  Qed.

  (** [**p] for the resolved [p: &mut &(i32, i32)] with the shared referent unfolded: read
      below the shared reference, at its folded type. *)
  Lemma read_view_shr κ κ' I p :
    let K := PResUniq κ (PShr κ' (PHole (𝔅:=structₛ PL [intₛ i32; intₛ i32]))) in
    let lt := StructLty PL +[OfTy i32t; OfTy i32t] in
    typed_instr [] [κ' ⊑ₗ []; κ ⊑ₗ []] I +[p ◁ₗ pctx_plug K lt]
      (!ᶜ{ty_mty Pt} (pctx_vexpr K p))
      (λ v, +[v ◁ᵥ Pt; p ◁ₗ pctx_plug K lt])
      (λ post '-[x], post -[pctx_get K x.1; x]).
  Proof.
    intros K lt. tyexact (type_read_place_instr _ _ _ p K lt Pt static); [|apply _|].
    - done.
    - simpl. solve_typing.
  Qed.
End compound_view.
