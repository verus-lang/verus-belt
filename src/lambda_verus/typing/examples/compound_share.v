From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit sum value_ctx own shr_bor uniq_util uniq_bor place_own place_share place_share_comp pcell.
From lrust.typing Require Import place_fat place_read place_res_ops bytes_comb tyapply.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * Sharing a struct as a whole while a field is shared ([design_docs/shrblocked-lty.md], §3)

[type_share_place_instr] with a compound hole ([lty_sleaf_comp], [lty_shrok]): the place [lt]
becomes [ShrBlocked lt α]; its shared-blocked fields (at [β ⊒ α]) are shared again from their
shared views.
- [&*x] for [x: Box<(u8, u32)>] ([repr(C)]: three padding bytes after the [u8]) whose field
  [x.1] is shared at [β];
- [&*x] for [x: Box<(i32, i32)>] (no padding) whose field [x.0] is shared at [β];
- [&*x] for the pair [x: Box<(PCell<i32>, PointsTo<i32>)>] of [PCell::new] ([pcell_pair_ty]:
  a cell of 4 bytes) whose permission field is shared at [β]: the move right
  of the cell and the guards of the bytes combine ([shr_view_struct]); [PCell::borrow] takes
  shared references to the two fields, which are fields of the result
  ([type_shr_ty_field_instr], as in [pcell_example.v]);
- [&( *x).0] for [x: &mut ((i32, i32), u8)] whose field [x.0.0] is shared at [β]: below the
  unique borrow, in [Owned 0] mode (a receipt and a credit from each of the steps).

- [&*x] for [x: Box<((i32, i32), i32)>] whose field [x.0], a struct, is shared as a whole at
  [β].

Each share takes [lty_num_skips lt] steps (one for each unblocked field and struct node). The
lifetimes: [α ⊑ β]. After [α], [ShrBlocked lt α] becomes [lt] ([unblock_tctx_vplace_shr_deep]);
while [α] is alive, [*x] is read from the shared view of the place ([lty_rleaf_shrblk]).

Reading a struct as a whole while a field is shared ([type_read_place_instr] with
[lty_rleaf_comp]): [*x] for [x: Box<(i32, i32)>] whose field [x.0] is shared, and [( *x).0]
for [x: &mut ((i32, i32), u8)] whose field [x.0.0] is shared. *)

Section compound_share.
  Context `{!typeG Σ}.

  Notation u8t := (int_ty u8).
  Notation u32t := (int_ty u32).
  Notation i32t := (int_ty i32).

  (* [(u8, u32)], laid out by [repr(C)]. *)
  Local Definition QL := c_layout [MInt u8; MInt u32].
  Local Definition Qt := struct_ty QL +[u8t; u32t].
  (* [(i32, i32)], laid out by [repr(C)]. *)
  Local Definition PL := c_layout [MInt i32; MInt i32].
  Local Definition Pt := struct_ty PL +[i32t; i32t].

  Local Notation E := ([]: elctx).
  Local Notation L α β := ([α ⊑ₗ [β]; β ⊑ₗ []]: llctx).

  (** [&*x] for [x: Box<(u8, u32)>] whose second field is shared at [β]. *)
  Lemma share_whole_padded α β I p :
    let K := POwn 8 (PHole (𝔅:=structₛ QL [intₛ u8; intₛ u32])) in
    let lt := StructLty QL +[OfTy u8t; ShrBlocked (OfTy u32t) β] in
    let lt' := ShrBlocked lt α in
    typed_instr E (L α β) I +[p ◁ₗ pctx_plug K lt] (skips 2 (&ˢ (pctx_vptr K p))%E)
      (λ v, +[v ◁ᵥ &shr{α} Qt; p ◁ₗ pctx_plug K lt'])
      (λ post '-[x], post -[(pctx_vloc K (lty_size lt) x.1, pctx_get K x.1); x]).
  Proof.
    intros K lt lt'. apply (type_share_place_instr _ _ _ p K α lt (lty_fold lt) lt');
      [done| |simpl; solve_typing..].
    subst K lt lt'. cbn [pctx_sleaf]. apply lty_sleaf_comp; [done|done|done|solve_typing|solve_lty_shrok].
  Qed.

  (** [&*x] for [x: Box<(i32, i32)>] whose first field is shared at [β]. *)
  Lemma share_whole_unpadded α β I p :
    let K := POwn 8 (PHole (𝔅:=structₛ PL [intₛ i32; intₛ i32])) in
    let lt := StructLty PL +[ShrBlocked (OfTy i32t) β; OfTy i32t] in
    let lt' := ShrBlocked lt α in
    typed_instr E (L α β) I +[p ◁ₗ pctx_plug K lt] (skips 2 (&ˢ (pctx_vptr K p))%E)
      (λ v, +[v ◁ᵥ &shr{α} Pt; p ◁ₗ pctx_plug K lt'])
      (λ post '-[x], post -[(pctx_vloc K (lty_size lt) x.1, pctx_get K x.1); x]).
  Proof.
    intros K lt lt'. apply (type_share_place_instr _ _ _ p K α lt (lty_fold lt) lt');
      [done| |simpl; solve_typing..].
    subst K lt lt'. cbn [pctx_sleaf]. apply lty_sleaf_comp; [done|done|done|solve_typing|solve_lty_shrok].
  Qed.
  (* The pair of [PCell::new] ([pcell_pair_ty]). *)
  Local Definition PPL := pcell_pair_layout (syn_mty (intₛ i32)).
  Local Definition PPl : syn_typel :=
    [pcellₛ (syn_wlm (intₛ i32)); trackedₛ (pcellₛ (syn_wlm (intₛ i32)) * intₛ i32)%ST].

  (** [&*x] for the pair of [PCell::new] whose permission field is shared at [β]. *)
  Lemma share_whole_pcell_pair α β I p :
    let K := POwn 4 (PHole (𝔅:=structₛ PPL PPl)) in
    let lt := StructLty PPL +[OfTy (pcell_ty (syn_wlm (intₛ i32))); ShrBlocked (OfTy (cell_points_to_ty i32t)) β] in
    let lt' := ShrBlocked lt α in
    typed_instr E (L α β) I +[p ◁ₗ pctx_plug K lt] (skips 2 (&ˢ (pctx_vptr K p))%E)
      (λ v, +[v ◁ᵥ &shr{α} (pcell_pair_ty i32t); p ◁ₗ pctx_plug K lt'])
      (λ post '-[x], post -[(pctx_vloc K (lty_size lt) x.1, pctx_get K x.1); x]).
  Proof.
    intros K lt lt'. apply (type_share_place_instr _ _ _ p K α lt (lty_fold lt) lt');
      [done| |simpl; solve_typing..].
    subst K lt lt'. cbn [pctx_sleaf]. apply lty_sleaf_comp; [done|done|done|solve_typing|solve_lty_shrok].
  Qed.
  (* [((i32, i32), u8)], laid out by [repr(C)]. *)
  Local Definition OL := c_layout [syn_mty (structₛ PL [intₛ i32; intₛ i32]); MInt u8].

  Local Notation Lu α β κ := ([α ⊑ₗ [β]; β ⊑ₗ [κ]; κ ⊑ₗ []]: llctx).

  (** [&( *x).0] for [x: &mut ((i32, i32), u8)] whose field [x.0.0] is shared at [β]: the
      struct [x.0] is in [Owned 0] mode below the unique borrow, so each of the two steps
      gives a receipt and a credit. *)
  Lemma share_whole_below_uniq α β κ I p :
    let K := PUniq κ (GPField OL false +[] (PHole (𝔅:=structₛ PL [intₛ i32; intₛ i32]))
      +[OfTy (int_ty u8)]) in
    let lt := StructLty PL +[ShrBlocked (OfTy i32t) β; OfTy i32t] in
    let lt' := ShrBlocked lt α in
    typed_instr E (Lu α β κ) I +[p ◁ₗ pctx_plug K lt] (skips 2 (&ˢ (pctx_vptr K p))%E)
      (λ v, +[v ◁ᵥ &shr{α} Pt; p ◁ₗ pctx_plug K lt'])
      (λ post '-[x], post -[(pctx_vloc K (lty_size lt) x.1, pctx_get K x.1); x]).
  Proof.
    intros K lt lt'. apply (type_share_place_instr _ _ _ p K α lt (lty_fold lt) lt');
      [done| |simpl; solve_typing..].
    subst K lt lt'. cbn [pctx_sleaf pctx_holeb]. apply lty_sleaf_comp; [done|done|done|solve_typing|solve_lty_shrok].
  Qed.

  (** [*x] for [x: Box<(i32, i32)>] whose first field is shared at [β]: the whole struct is
      read ([lty_rleaf_comp]); the place does not change. *)
  Lemma read_whole_box β I p :
    let K := POwn 8 (PHole (𝔅:=structₛ PL [intₛ i32; intₛ i32])) in
    let lt := StructLty PL +[ShrBlocked (OfTy i32t) β; OfTy i32t] in
    typed_instr E [β ⊑ₗ []] I +[p ◁ₗ pctx_plug K lt] (!ᶜ{ty_mty Pt} (pctx_vexpr K p))
      (λ v, +[v ◁ᵥ Pt; p ◁ₗ pctx_plug K lt])
      (λ post '-[x], post -[pctx_get K x.1; x]).
  Proof.
    intros K lt. apply (type_read_place_instr _ _ _ p K lt Pt (lty_rlft lt)); [|apply _|solve_typing|].
    - apply (lty_rleaf_comp lt); [done|]. apply crleaf_struct.
      apply crleafs_cons; [apply crleaf_shrblk; [apply _|done]|].
      apply crleafs_cons; [apply crleaf_ofty; apply _|]. apply crleafs_nil.
    - simpl. solve_typing.
  Qed.

  (** [( *x).0] for [x: &mut ((i32, i32), u8)] whose field [x.0.0] is shared at [β]: the
      struct [x.0] is read whole below the unique borrow. *)
  Lemma read_whole_below_uniq β κ I p :
    let K := PUniq κ (GPField OL false +[] (PHole (𝔅:=structₛ PL [intₛ i32; intₛ i32]))
      +[OfTy (int_ty u8)]) in
    let lt := StructLty PL +[ShrBlocked (OfTy i32t) β; OfTy i32t] in
    typed_instr E [β ⊑ₗ [κ]; κ ⊑ₗ []] I +[p ◁ₗ pctx_plug K lt] (!ᶜ{ty_mty Pt} (pctx_vexpr K p))
      (λ v, +[v ◁ᵥ Pt; p ◁ₗ pctx_plug K lt])
      (λ post '-[x], post -[pctx_get K x.1; x]).
  Proof.
    intros K lt. apply (type_read_place_instr _ _ _ p K lt Pt (lty_rlft lt)); [|apply _|solve_typing|].
    - cbn [pctx_rleaf pctx_holeb]. apply (lty_rleaf_comp lt); [done|]. apply crleaf_struct.
      apply crleafs_cons; [apply crleaf_shrblk; [apply _|done]|].
      apply crleafs_cons; [apply crleaf_ofty; apply _|]. apply crleafs_nil.
    - simpl. solve_typing.
  Qed.
  (* [((i32, i32), i32)], laid out by [repr(C)]. *)
  Local Definition NL := c_layout [syn_mty (structₛ PL [intₛ i32; intₛ i32]); MInt i32].
  Local Definition Nt := struct_ty NL +[Pt; i32t].

  (** [&*x] for [x: Box<((i32, i32), i32)>] whose field [x.0] (a struct) was shared as a whole
      at [β] ([ShrBlocked] of a struct inside the place): it is shared again from its shared
      view; the place becomes [ShrBlocked lt α]. *)
  Lemma share_whole_nested α β I p :
    let K := POwn 12 (PHole (𝔅:=structₛ NL [structₛ PL [intₛ i32; intₛ i32]; intₛ i32])) in
    let lt := StructLty NL +[ShrBlocked (StructLty PL +[OfTy i32t; OfTy i32t]) β; OfTy i32t] in
    typed_instr E (L α β) I +[p ◁ₗ pctx_plug K lt] (skips (lty_num_skips lt) (&ˢ (pctx_vptr K p))%E)
      (λ v, +[v ◁ᵥ &shr{α} Nt; p ◁ₗ pctx_plug K (ShrBlocked lt α)])
      (λ post '-[x], post -[(pctx_vloc K (lty_size lt) x.1, pctx_get K x.1); x]).
  Proof.
    intros K lt. apply (type_share_place_instr _ _ _ p K α lt (lty_fold lt) (ShrBlocked lt α));
      [done| |simpl; solve_typing..].
    subst K lt. cbn [pctx_sleaf].
    apply lty_sleaf_comp; [done|done|done|solve_typing|solve_lty_shrok].
  Qed.

  (** After [α]: [*x] for [x: Box<(i32, i32)>], shared as a whole at [α] while its first field
      is shared at [β], is given back (the field stays shared at [β]). *)
  Lemma unblock_whole_box α β p :
    let K := POwn 8 (PHole (𝔅:=structₛ PL [intₛ i32; intₛ i32])) in
    let lt := StructLty PL +[ShrBlocked (OfTy i32t) β; OfTy i32t] in
    unblock_tctx E [β ⊑ₗ []] α +[p ◁ₗ pctx_plug K (ShrBlocked lt α)] +[p ◁ₗ pctx_plug K lt]
      (λ π '(x -:: _), λ '(x' -:: _), x' = x ∧ True).
  Proof.
    intros K lt.
    apply (unblock_tctx_vplace_shr_deep p α K lt +[] +[] E [β ⊑ₗ []] (λ _ _ _, True));
      [simpl; solve_typing|apply unblock_tctx_nil].
  Qed.

  (** [*x] for [x: Box<(i32, i32)>] shared as a whole at [α]: read from its shared view
      ([lty_rleaf_shrblk]), while [α] is alive; the place does not change. *)
  Lemma read_shared_whole_box α β I p :
    let K := POwn 8 (PHole (𝔅:=structₛ PL [intₛ i32; intₛ i32])) in
    let lt := ShrBlocked (StructLty PL +[ShrBlocked (OfTy i32t) β; OfTy i32t]) α in
    typed_instr E (L α β) I +[p ◁ₗ pctx_plug K lt] (!ᶜ{ty_mty Pt} (pctx_vexpr K p))
      (λ v, +[v ◁ᵥ Pt; p ◁ₗ pctx_plug K lt])
      (λ post '-[x], post -[pctx_get K x.1; x]).
  Proof.
    intros K lt. apply (type_read_place_instr _ _ _ p K lt Pt α); [|apply _|solve_typing|].
    - apply (lty_rleaf_shrblk (StructLty PL +[ShrBlocked (OfTy i32t) β; OfTy i32t]) α);
        solve_lty_shrin.
    - simpl. solve_typing.
  Qed.
  (** [&*x] at [γ ⊑ α] for [x: Box<(i32, i32)>] shared as a whole at [α]: shared again from its
      shared view ([lty_sleaf_shrblk]); the place does not change. *)
  Lemma share_again_whole_box α β γ I p :
    let K := POwn 8 (PHole (𝔅:=structₛ PL [intₛ i32; intₛ i32])) in
    let lt := ShrBlocked (StructLty PL +[ShrBlocked (OfTy i32t) β; OfTy i32t]) α in
    typed_instr E [γ ⊑ₗ [α]; α ⊑ₗ [β]; β ⊑ₗ []] I +[p ◁ₗ pctx_plug K lt]
      (skips (lty_num_skips lt) (&ˢ (pctx_vptr K p))%E)
      (λ v, +[v ◁ᵥ &shr{γ} Pt; p ◁ₗ pctx_plug K lt])
      (λ post '-[x], post -[(pctx_vloc K (lty_size lt) x.1, pctx_get K x.1); x]).
  Proof.
    intros K lt. apply (type_share_place_instr _ _ _ p K γ lt Pt lt);
      [done| |simpl; solve_typing..].
    subst K lt. cbn [pctx_sleaf].
    apply (lty_sleaf_shrblk _ _ _ _ (StructLty PL +[ShrBlocked (OfTy i32t) β; OfTy i32t]) α);
      [solve_typing|solve_lty_shrin].
  Qed.

  (* [Option<i32>], at the tagged layout. *)
  Local Definition EL := tagged_layout [zst_mty; MInt i32].
  Local Definition El : syn_typel := [unitₛ; intₛ i32].

  (** [&*x] for [x: Box<Option<i32>>], matched at [Some] ([SumLty]), whose payload is shared at
      [β]: the enum is shared as a whole (its rest, the tag, is lent to [α]). *)
  Lemma share_whole_enum α β I p :
    let K := POwn 8 (PHole (𝔅:=enumₛ EL El)) in
    let lt := SumLty EL +[(); i32t]%T 1%fin (ShrBlocked (OfTy i32t) β) in
    typed_instr E (L α β) I +[p ◁ₗ pctx_plug K lt] (skips (lty_num_skips lt) (&ˢ (pctx_vptr K p))%E)
      (λ v, +[v ◁ᵥ &shr{α} (lty_fold lt); p ◁ₗ pctx_plug K (ShrBlocked lt α)])
      (λ post '-[x], post -[(pctx_vloc K (lty_size lt) x.1, pctx_get K x.1); x]).
  Proof.
    intros K lt. apply (type_share_place_instr _ _ _ p K α lt (lty_fold lt) (ShrBlocked lt α));
      [done| |simpl; solve_typing..].
    subst K lt. cbn [pctx_sleaf].
    apply lty_sleaf_comp; [done|done|by vm_compute|solve_typing| ].
    split; [cbn [lty_shrinb]; split; [by vm_compute|]; split; [done|]; intros [=]|].
    cbn [lty_shr_bor_ok]. solve_typing.
  Qed.

  (* [S { r: &'κ i32, x: i32 }], laid out by [repr(C)]. *)
  Local Definition RL := c_layout [syn_mty (at_thin_ptrₛ (intₛ i32)); MInt i32].

  (** [&*x] for [x: Box<S>], [S { r: &'κ i32, x: i32 }], whose field [x.r] is viewed as a
      shared reference place ([ShrLty (OfTy i32) κ], after a projection below it): the struct is
      shared as a whole at [α ⊑ κ]. *)
  Lemma share_whole_shr_field α κ I p :
    let K := POwn 16 (PHole (𝔅:=structₛ RL [at_thin_ptrₛ (intₛ i32); intₛ i32])) in
    let lt := StructLty RL +[ShrLty (OfTy i32t) κ; OfTy i32t] in
    typed_instr E [α ⊑ₗ [κ]; κ ⊑ₗ []] I +[p ◁ₗ pctx_plug K lt]
      (skips (lty_num_skips lt) (&ˢ (pctx_vptr K p))%E)
      (λ v, +[v ◁ᵥ &shr{α} (lty_fold lt); p ◁ₗ pctx_plug K (ShrBlocked lt α)])
      (λ post '-[x], post -[(pctx_vloc K (lty_size lt) x.1, pctx_get K x.1); x]).
  Proof.
    intros K lt. apply (type_share_place_instr _ _ _ p K α lt (lty_fold lt) (ShrBlocked lt α));
      [done| |simpl; solve_typing..].
    subst K lt. cbn [pctx_sleaf].
    apply lty_sleaf_comp; [done|done|by vm_compute|solve_typing| ].
    split; [cbn [lty_shrinb]; split_and!; try done; by vm_compute|].
    cbn [lty_shr_bor_ok]. split_and!; try done; solve_typing.
  Qed.

  (* [S { m: &'κ mut i32, x: i32 }], laid out by [repr(C)]. *)
  Local Definition ML := c_layout [syn_mty (uniq_borₛ (intₛ i32)); MInt i32].

  (** [&*x] for [x: Box<S>], [S { m: &'κ mut i32, x: i32 }], whose field [x.m] is unfolded
      ([UniqLty (OfTy i32) κ]): the struct is shared as a whole at [α ⊑ κ]
      ([type_share_place_comp_instr]); the body of [x.m] is shared as [&uniq{κ} i32], so the
      shared value has its depths and index ([prfn_sval]). *)
  Lemma share_whole_uniq_field α κ I p :
    let K := POwn 16 (PHole (𝔅:=structₛ ML [uniq_borₛ (intₛ i32); intₛ i32])) in
    let lt := StructLty ML +[UniqLty (OfTy i32t) κ; OfTy i32t] in
    typed_instr E [α ⊑ₗ [κ]; κ ⊑ₗ []] I +[p ◁ₗ pctx_plug K lt]
      (skips (lty_scnt lt) (&ˢ (pctx_vptr K p))%E)
      (λ v, +[v ◁ᵥ &shr{α} (lty_fold lt); p ◁ₗ pctx_plug K (ShrBlocked lt α)])
      (λ post '-[x], λ mask π, ∀ y, prfn_sval (lty_rfn lt (pctx_get K x.1) x.2 (pctx_vpath K)) y →
        post -[(pctx_vloc K (lty_size lt) x.1, y); x] mask π).
  Proof.
    intros K lt.
    have HS : Sized (structₛ ML [uniq_borₛ (intₛ i32); intₛ i32]) by vm_compute.
    apply (type_share_place_comp_instr _ _ _ p K lt α);
      [apply (@scomp_sized _ _ _ _ _ _ _ HS); [done|done| | ]|simpl; solve_typing..].
    - subst lt. cbn [lty_shrinb]. split_and!; try done; try by vm_compute. by left.
    - subst lt. cbn [lty_shr_bor_ok]. split_and!; try done; solve_typing.
  Qed.

  (** The same while [*x.m] is shared at [β] ([&*x.m], at [β ⊑ κ]: [UniqLty (ShrBlocked (OfTy
      i32) β) κ], [shr_blocked_uniq]): the struct is shared as a whole at [α ⊑ β], from the
      shared view of the referent and the guard of the token of [x.m] that it keeps. *)
  Lemma share_whole_uniq_field_shared α β κ I p :
    let K := POwn 16 (PHole (𝔅:=structₛ ML [uniq_borₛ (intₛ i32); intₛ i32])) in
    let lt := StructLty ML +[UniqLty (ShrBlocked (OfTy i32t) β) κ; OfTy i32t] in
    typed_instr E [α ⊑ₗ [β]; β ⊑ₗ [κ]; κ ⊑ₗ []] I +[p ◁ₗ pctx_plug K lt]
      (skips (lty_scnt lt) (&ˢ (pctx_vptr K p))%E)
      (λ v, +[v ◁ᵥ &shr{α} (lty_fold lt); p ◁ₗ pctx_plug K (ShrBlocked lt α)])
      (λ post '-[x], λ mask π, ∀ y, prfn_sval (lty_rfn lt (pctx_get K x.1) x.2 (pctx_vpath K)) y →
        post -[(pctx_vloc K (lty_size lt) x.1, y); x] mask π).
  Proof.
    intros K lt.
    have HS : Sized (structₛ ML [uniq_borₛ (intₛ i32); intₛ i32]) by vm_compute.
    apply (type_share_place_comp_instr _ _ _ p K lt α);
      [apply (@scomp_sized _ _ _ _ _ _ _ HS); [done|done| | ]|simpl; solve_typing..].
    - subst lt. cbn [lty_shrinb]. split_and!; try done; try by vm_compute. by left.
    - subst lt. cbn [lty_shr_bor_ok]. split_and!; try done; solve_typing.
  Qed.
  (* [S2 { m: &'κ mut (i32, i32), x: i32 }], laid out by [repr(C)]. *)
  Local Definition MPL := c_layout [syn_mty (uniq_borₛ (structₛ PL [intₛ i32; intₛ i32])); MInt i32].

  (** [&*x] for [x: Box<S2>], [S2 { m: &'κ mut (i32, i32), x: i32 }], while [*x.m] is unfolded
      and shared as a whole at [β ⊑ κ] (in the body of [x.m]: [UniqLty (ShrBlocked (StructLty …)
      β) κ]): the struct is shared as a whole at [α ⊑ β]; the shared view of [*x.m] is copied
      out of the body of [x.m], whose observer is unreserved and whose token is lent to [α]
      ([uniq_cpd_share]). *)
  Lemma share_whole_uniq_cpd_field α β κ I p :
    let K := POwn 16 (PHole (𝔅:=structₛ MPL [uniq_borₛ (structₛ PL [intₛ i32; intₛ i32]); intₛ i32])) in
    let lt := StructLty MPL +[UniqLty (ShrBlocked (StructLty PL +[OfTy i32t; OfTy i32t]) β) κ;
      OfTy i32t] in
    typed_instr E [α ⊑ₗ [β]; β ⊑ₗ [κ]; κ ⊑ₗ []] I +[p ◁ₗ pctx_plug K lt]
      (skips (lty_scnt lt) (&ˢ (pctx_vptr K p))%E)
      (λ v, +[v ◁ᵥ &shr{α} (lty_fold lt); p ◁ₗ pctx_plug K (ShrBlocked lt α)])
      (λ post '-[x], λ mask π, ∀ y, prfn_sval (lty_rfn lt (pctx_get K x.1) x.2 (pctx_vpath K)) y →
        post -[(pctx_vloc K (lty_size lt) x.1, y); x] mask π).
  Proof.
    intros K lt.
    have HS : Sized (structₛ MPL [uniq_borₛ (structₛ PL [intₛ i32; intₛ i32]); intₛ i32])
      by vm_compute.
    apply (type_share_place_comp_instr _ _ _ p K lt α);
      [apply (@scomp_sized _ _ _ _ _ _ _ HS); [done|done| | ]|simpl; solve_typing..].
    - subst lt. cbn [lty_shrinb]. split_and!; try done; try by vm_compute.
      right. split_and!; try done; by vm_compute.
    - subst lt. cbn [lty_shr_bor_ok]. split_and!; try done; solve_typing.
  Qed.

  (* [R { b: Box<(i32, i32)>, n: i32 }] and [S3 { m: &'κ mut R, x: i32 }], laid out by
     [repr(C)]. *)
  Local Definition BRL := c_layout [syn_mty (boxₛ (structₛ PL [intₛ i32; intₛ i32])); MInt i32].
  Local Definition MBRL := c_layout [syn_mty (uniq_borₛ (structₛ BRL
    [boxₛ (structₛ PL [intₛ i32; intₛ i32]); intₛ i32])); MInt i32].

  (** [&*x] for [x: Box<S3>], [S3 { m: &'κ mut R, x: i32 }], [R { b: Box<(i32, i32)>, n: i32 }],
      while [*x.m] is unfolded, with its box [( *x.m).b] unfolded too, and shared as a whole at
      [β ⊑ κ]: the struct is shared as a whole at [α ⊑ β], as in [share_whole_uniq_cpd_field]
      ([uniq_cpd_share]; the refinement of the referent, box included, is not prophetic,
      [lty_rfn_ushrin_rsv]). *)
  Lemma share_whole_uniq_cpd_box_field α β κ I p :
    let K := POwn 16 (PHole (𝔅:=structₛ MBRL [uniq_borₛ (structₛ BRL
      [boxₛ (structₛ PL [intₛ i32; intₛ i32]); intₛ i32]); intₛ i32])) in
    let lt := StructLty MBRL +[UniqLty (ShrBlocked (StructLty BRL
      +[OwnPtrLty 8 (StructLty PL +[OfTy i32t; OfTy i32t]); OfTy i32t]) β) κ; OfTy i32t] in
    typed_instr E [α ⊑ₗ [β]; β ⊑ₗ [κ]; κ ⊑ₗ []] I +[p ◁ₗ pctx_plug K lt]
      (skips (lty_scnt lt) (&ˢ (pctx_vptr K p))%E)
      (λ v, +[v ◁ᵥ &shr{α} (lty_fold lt); p ◁ₗ pctx_plug K (ShrBlocked lt α)])
      (λ post '-[x], λ mask π, ∀ y, prfn_sval (lty_rfn lt (pctx_get K x.1) x.2 (pctx_vpath K)) y →
        post -[(pctx_vloc K (lty_size lt) x.1, y); x] mask π).
  Proof.
    intros K lt.
    have HS : Sized (structₛ MBRL [uniq_borₛ (structₛ BRL
      [boxₛ (structₛ PL [intₛ i32; intₛ i32]); intₛ i32]); intₛ i32]) by vm_compute.
    tyexact (type_share_place_comp_instr _ _ _ p K lt α);
      [apply (@scomp_sized _ _ _ _ _ _ _ HS); [done|done| | ]|simpl; solve_typing..].
    - subst lt. cbn [lty_shrinb]. split_and!; try done; try by vm_compute.
      right. split_and!; try done; try by vm_compute. left. by vm_compute.
    - subst lt. cbn [lty_shr_bor_ok]. split_and!; try done; solve_typing.
  Qed.

  (** [&*x] for [x: Box<S>], [S { m: &'κ mut i32, x: i32 }], whose field [x.m] has been
      resolved ([OfRes (&uniq{κ} i32)], [resolve_keep]): the struct is shared as a whole at
      [α ⊑ κ]; the resolved field is shared by the sharing law of the resolved ownership
      ([ty_share_res]). *)
  Lemma share_whole_res_field α κ I p :
    let K := POwn 16 (PHole (𝔅:=structₛ ML [uniq_borₛ (intₛ i32); intₛ i32])) in
    let lt := StructLty ML +[OfRes (&uniq{κ} i32t); OfTy i32t] in
    let lt' := ShrBlocked lt α in
    typed_instr E [α ⊑ₗ [κ]; κ ⊑ₗ []] I +[p ◁ₗ pctx_plug K lt] (skips 3 (&ˢ (pctx_vptr K p))%E)
      (λ v, +[v ◁ᵥ &shr{α} (lty_fold lt); p ◁ₗ pctx_plug K lt'])
      (λ post '-[x], post -[(pctx_vloc K (lty_size lt) x.1, pctx_get K x.1); x]).
  Proof.
    intros K lt lt'. apply (type_share_place_instr _ _ _ p K α lt (lty_fold lt) lt').
    - by vm_compute.
    - apply lty_sleaf_comp; [done|done|by vm_compute|solve_typing| ].
      split; [cbn [lty_shrinb]; split_and!; try done; by vm_compute|].
      cbn [lty_shr_bor_ok]. split_and!; try done; cbn [lty_shr_bor_ok]; solve_typing.
    - solve_typing.
    - solve_typing.
  Qed.
  (** The same struct with [x.m] unfolded and resolved ([ResUniqLty (OfTy i32) κ], the
      resolution keeping the place readable): the struct is shared as a whole at [α ⊑ κ]; the
      resolved borrow is shared from what its node keeps of its body ([res_upers]), so the
      shared value has the depths and index of the body ([prfn_sval]). *)
  Lemma share_whole_resuniq_field α κ I p :
    let K := POwn 16 (PHole (𝔅:=structₛ ML [uniq_borₛ (intₛ i32); intₛ i32])) in
    let lt := StructLty ML +[ResUniqLty (OfTy i32t) κ; OfTy i32t] in
    typed_instr E [α ⊑ₗ [κ]; κ ⊑ₗ []] I +[p ◁ₗ pctx_plug K lt]
      (skips (lty_scnt lt) (&ˢ (pctx_vptr K p))%E)
      (λ v, +[v ◁ᵥ &shr{α} (lty_fold lt); p ◁ₗ pctx_plug K (ShrBlocked lt α)])
      (λ post '-[x], λ mask π, ∀ y, prfn_sval (lty_rfn lt (pctx_get K x.1) x.2 (pctx_vpath K)) y →
        post -[(pctx_vloc K (lty_size lt) x.1, y); x] mask π).
  Proof.
    intros K lt.
    have HS : Sized (structₛ ML [uniq_borₛ (intₛ i32); intₛ i32]) by vm_compute.
    apply (type_share_place_comp_instr _ _ _ p K lt α);
      [apply (@scomp_sized _ _ _ _ _ _ _ HS); [done|done| | ]|simpl; solve_typing..].
    - subst lt. cbn [lty_shrinb]. split_and!; try done; try (by left); by vm_compute.
    - subst lt. cbn [lty_shr_bor_ok]. split_and!; try done; solve_typing.
  Qed.

  (** [&*x] for [x: Box<S2>], [S2 { m: &'κ mut (i32, i32), x: i32 }], with [*x.m] unfolded, its
      second field shared at [β], and [x.m] resolved ([ResUniqLty (StructLty …) κ]): the struct
      is shared as a whole at [α ⊑ β]; the resolved borrow is shared from the view of its
      referent and the observation of its resolution that its node keeps ([res_upers]). *)
  Lemma share_whole_resuniq_cpd_field α β κ I p :
    let K := POwn 16 (PHole (𝔅:=structₛ MPL [uniq_borₛ (structₛ PL [intₛ i32; intₛ i32]); intₛ i32])) in
    let lt := StructLty MPL +[ResUniqLty (StructLty PL +[OfTy i32t; ShrBlocked (OfTy i32t) β]) κ;
      OfTy i32t] in
    typed_instr E [α ⊑ₗ [β]; β ⊑ₗ [κ]; κ ⊑ₗ []] I +[p ◁ₗ pctx_plug K lt]
      (skips (lty_scnt lt) (&ˢ (pctx_vptr K p))%E)
      (λ v, +[v ◁ᵥ &shr{α} (lty_fold lt); p ◁ₗ pctx_plug K (ShrBlocked lt α)])
      (λ post '-[x], λ mask π, ∀ y, prfn_sval (lty_rfn lt (pctx_get K x.1) x.2 (pctx_vpath K)) y →
        post -[(pctx_vloc K (lty_size lt) x.1, y); x] mask π).
  Proof.
    intros K lt.
    have HS : Sized (structₛ MPL [uniq_borₛ (structₛ PL [intₛ i32; intₛ i32]); intₛ i32])
      by vm_compute.
    apply (type_share_place_comp_instr _ _ _ p K lt α);
      [apply (@scomp_sized _ _ _ _ _ _ _ HS); [done|done| | ]|simpl; solve_typing..].
    - subst lt. cbn [lty_shrinb]. split_and!; try done; try by vm_compute.
      right. split_and!; try done; by vm_compute.
    - subst lt. cbn [lty_shr_bor_ok lty_ruleaf lty_rlft]. split_and!; try done; solve_typing.
  Qed.

  (* [S3 { b: Box<(i32, i32)>, n: i32 }] and [S4 { m: &'κ mut S3, x: i32 }], laid out by
     [repr(C)]. *)
  Local Definition BL := c_layout [syn_mty (boxₛ (structₛ PL [intₛ i32; intₛ i32])); MInt i32].
  Local Definition MBL := c_layout
    [syn_mty (uniq_borₛ (structₛ BL [boxₛ (structₛ PL [intₛ i32; intₛ i32]); intₛ i32])); MInt i32].

  (** [&*x] for [x: Box<S4>] with [*( *x.m).b] unfolded, its second field shared at [β], and
      [x.m] resolved ([ResUniqLty (StructLty BL +[OwnPtrLty …; …]) κ], a box in the resolved
      compound referent, [lty_vcl]): the struct is shared as a whole at [α ⊑ β]; the resolved
      borrow is shared from the view of its referent, through the view of the box. *)
  Lemma share_whole_resuniq_cpd_box α β κ I p :
    let K := POwn 16 (PHole (𝔅:=structₛ MBL
      [uniq_borₛ (structₛ BL [boxₛ (structₛ PL [intₛ i32; intₛ i32]); intₛ i32]); intₛ i32])) in
    let lt := StructLty MBL +[ResUniqLty (StructLty BL
      +[OwnPtrLty 8 (StructLty PL +[OfTy i32t; ShrBlocked (OfTy i32t) β]); OfTy i32t]) κ;
      OfTy i32t] in
    typed_instr E [α ⊑ₗ [β]; β ⊑ₗ [κ]; κ ⊑ₗ []] I +[p ◁ₗ pctx_plug K lt]
      (skips (lty_scnt lt) (&ˢ (pctx_vptr K p))%E)
      (λ v, +[v ◁ᵥ &shr{α} (lty_fold lt); p ◁ₗ pctx_plug K (ShrBlocked lt α)])
      (λ post '-[x], λ mask π, ∀ y, prfn_sval (lty_rfn lt (pctx_get K x.1) x.2 (pctx_vpath K)) y →
        post -[(pctx_vloc K (lty_size lt) x.1, y); x] mask π).
  Proof.
    intros K lt.
    have HS : Sized (structₛ MBL
      [uniq_borₛ (structₛ BL [boxₛ (structₛ PL [intₛ i32; intₛ i32]); intₛ i32]); intₛ i32])
      by vm_compute.
    apply (type_share_place_comp_instr _ _ _ p K lt α);
      [apply (@scomp_sized _ _ _ _ _ _ _ HS); [done|done| | ]|simpl; solve_typing..].
    - subst lt. cbn [lty_shrinb]. split_and!; try done; try by vm_compute.
      right. split_and!; try done; try by vm_compute. by left.
    - subst lt. cbn [lty_shr_bor_ok lty_ruleaf lty_rlft]. split_and!; try done; solve_typing.
  Qed.
End compound_share.
