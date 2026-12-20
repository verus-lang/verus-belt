From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit sum value_ctx own shr_bor uniq_util uniq_bor
  struct union place_own place_share place_share_comp place_proj_rules.
From lrust.typing Require Import place_fat place_read place_res_ops bytes_comb bytes_layout tyapply.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * Sharing boxes and unions inside compound places as a whole
    ([design_docs/shrblocked-lty.md] §5.2, S3)

A shared place with an unfolded box ([OwnPtrLty]) or an unfolded union ([UnionLty]) is
shared by [type_share_place_comp_instr]: the new reference is at a shared value related to the
value of the place by [prfn_sval]. The shared value of a box has the location and the bytes of
the refinement (the current bytes of the pointee), that of a union the chunks of the refinement
(which agree with the current bytes of the field) and a shared value of the field. Without unique borrows and unions ([lty_shrin]) the exact
rules apply to places with unfolded boxes.
- [&*x] for [x: Box<Box<(i32, i32)>>] with [*x] unfolded and [( **x).0] shared at [β]: the
  value of the reference is the value of the box;
- [&*x] for [x: Box<S>], [S { b: Box<(i32, i32)>, n: i32 }], with [x.b] unfolded;
- the same with [( *x.b).0] shared at [β], by the exact rule ([lty_sleaf_comp]);
- [( **x).0] for [x: Box<Box<(i32, i32)>>] with [*x] shared as a whole at [α]: a read through
  the shared view of the place ([type_read_proj_ushrblk_instr]), whose value is the field of
  the spec value;
- [&*x] for [x: Box<U>], [U { a: u32, b: [u8; 4] }], unfolded at [a] with [a] shared at [β]:
  the shared value has the chunks of the place and [a] at its value;
- the same for a union field of a struct, and for a struct with such a field in the shared-blocked
  referent of a live unique borrow ([lty_ucpd]). *)

Section compound_box_union.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Notation u32t := (int_ty u32).
  Notation u8t := (int_ty u8).

  (* [(i32, i32)], laid out by [repr(C)]. *)
  Local Definition PL := c_layout [MInt i32; MInt i32].
  Local Definition Pt := struct_ty PL +[i32t; i32t].

  Local Notation E := ([]: elctx).

  (** [&*x] for [x: Box<Box<(i32, i32)>>] with [*x] unfolded and [( **x).0] shared at [β]. *)
  Lemma share_whole_box α β I p :
    let K := POwn 8 (PHole (𝔅:=boxₛ (structₛ PL [intₛ i32; intₛ i32]))) in
    let lt := OwnPtrLty 8 (StructLty PL +[ShrBlocked (OfTy i32t) β; OfTy i32t]) in
    typed_instr E [α ⊑ₗ [β]; β ⊑ₗ []] I +[p ◁ₗ pctx_plug K lt]
      (skips (lty_scnt lt) (&ˢ (pctx_vptr K p))%E)
      (λ v, +[v ◁ᵥ &shr{α} (own_ty 8 Pt); p ◁ₗ pctx_plug K (ShrBlocked lt α)])
      (λ post '-[x], post -[(pctx_vloc K (lty_size lt) x.1, pctx_get K x.1); x]).
  Proof.
    intros K lt.
    have HS : Sized (boxₛ (structₛ PL [intₛ i32; intₛ i32])) by vm_compute.
    eapply typed_instr_tr_eq.
    { apply (type_share_place_comp_instr _ _ _ p K lt α);
        [apply (@scomp_sized _ _ _ _ _ _ _ HS); [done|done| | ]|simpl; solve_typing..].
      - subst lt. cbn [lty_shrinb]. split_and!; try done; first [by vm_compute|left; by vm_compute].
      - subst lt. cbn [lty_shr_bor_ok]. split_and!; try done; solve_typing. }
    intros post [[[l0 [[l' bs] [a [b []]]]] ζm] []] mask π Hp y Hy.
    rewrite /shr_comp_val (syn_kind_sized _ HS) in Hy. subst K lt.
    destruct (proj1 (prfn_sval_box _ _ _ y) Hy) as (Hl & Hs).
    destruct y as [[l'' bs'] [a' [b' []]]]. simpl in *. destruct Hs as (Ha & Hb & _).
    injection Ha as <-. injection Hb as <-. injection Hl as <- <-. done.
  Qed.
  (* [S { b: Box<(i32, i32)>, n: i32 }], laid out by [repr(C)]. *)
  Local Definition SL := c_layout [syn_mty (boxₛ (structₛ PL [intₛ i32; intₛ i32])); MInt i32].

  (** [&*x] for [x: Box<S>], [S { b: Box<(i32, i32)>, n: i32 }], with [x.b] unfolded: the
      struct is shared as a whole; the value of the reference has the box at its location and
      with its pointee. *)
  Lemma share_whole_box_field α I p :
    let K := POwn 16 (PHole (𝔅:=structₛ SL [boxₛ (structₛ PL [intₛ i32; intₛ i32]); intₛ i32])) in
    let lt := StructLty SL +[OwnPtrLty 8 (OfTy Pt); OfTy i32t] in
    typed_instr E [α ⊑ₗ []] I +[p ◁ₗ pctx_plug K lt]
      (skips (lty_scnt lt) (&ˢ (pctx_vptr K p))%E)
      (λ v, +[v ◁ᵥ &shr{α} (lty_fold lt); p ◁ₗ pctx_plug K (ShrBlocked lt α)])
      (λ post '-[x], λ mask π, ∀ y, prfn_sval (lty_rfn lt (pctx_get K x.1) x.2 (pctx_vpath K)) y →
        post -[(pctx_vloc K (lty_size lt) x.1, y); x] mask π).
  Proof.
    intros K lt.
    have HS : Sized (structₛ SL [boxₛ (structₛ PL [intₛ i32; intₛ i32]); intₛ i32]) by vm_compute.
    apply (type_share_place_comp_instr _ _ _ p K lt α);
      [apply (@scomp_sized _ _ _ _ _ _ _ HS); [done|done| | ]|simpl; solve_typing..].
    - subst lt. cbn [lty_shrinb]. split_and!; try done; first [by vm_compute|left; by vm_compute].
    - subst lt. cbn [lty_shr_bor_ok]. split_and!; try done; solve_typing.
  Qed.

  (** The same with [( *x.b).0] shared at [β]: the place has no unique borrow and no union
      ([lty_shrin]), so the exact rule shares it ([type_share_place_instr], [lty_sleaf_comp]);
      the value of the reference is the value of the place. *)
  Lemma share_whole_box_field_exact α β I p :
    let K := POwn 16 (PHole (𝔅:=structₛ SL [boxₛ (structₛ PL [intₛ i32; intₛ i32]); intₛ i32])) in
    let lt := StructLty SL +[OwnPtrLty 8 (StructLty PL +[ShrBlocked (OfTy i32t) β; OfTy i32t]);
      OfTy i32t] in
    let lt' := ShrBlocked lt α in
    typed_instr E [α ⊑ₗ [β]; β ⊑ₗ []] I +[p ◁ₗ pctx_plug K lt] (skips 5 (&ˢ (pctx_vptr K p))%E)
      (λ v, +[v ◁ᵥ &shr{α} (lty_fold lt); p ◁ₗ pctx_plug K lt'])
      (λ post '-[x], post -[(pctx_vloc K (lty_size lt) x.1, pctx_get K x.1); x]).
  Proof.
    intros K lt lt'. tyexact (type_share_place_instr _ _ _ p K α lt (lty_fold lt) lt');
      [done| |simpl; solve_typing..].
    subst K lt lt'. cbn [pctx_sleaf]. apply lty_sleaf_comp; [done|done|by vm_compute|solve_typing|].
    split; [cbn [lty_shrinb]; split_and!; try done; first [by vm_compute|left; by vm_compute]|].
    cbn [lty_shr_bor_ok]. split_and!; try done; solve_typing.
  Qed.

  (** [( **x).0] for [x: Box<Box<(i32, i32)>>] with [*x] (unfolded) shared as a whole at [α]: a
      read through the shared view of the place, at [β ⊑ α]; the value read is the field of the
      pointee of the spec value. *)
  Lemma read_shared_box_field α β I (vx: val) :
    let K := POwn 8 (PHole (𝔅:=boxₛ (structₛ PL [intₛ i32; intₛ i32]))) in
    let lt := OwnPtrLty 8 (StructLty PL +[OfTy i32t; OfTy i32t]) in
    let K' := POwn 8 (GPField PL false +[] PHole +[OfTy i32t]) in
    typed_instr E [β ⊑ₗ [α]; α ⊑ₗ []] I +[vx ◁ₗ pctx_plug K (ShrBlocked lt α)]
      (skips 1 (!ᶜ{ty_mty i32t} (pe_addr (proj_place K K' vx)))%E)
      (λ v, +[v ◁ᵥ i32t; vx ◁ₗ pctx_plug K (ShrBlocked lt α)])
      (λ post '-[x], post -[phd (pctx_get K x.1).2; x]).
  Proof.
    intros K lt K'.
    have HS : Sized (boxₛ (structₛ PL [intₛ i32; intₛ i32])) by vm_compute.
    eapply typed_instr_tr_eq.
    { eapply (type_read_proj_ushrblk_instr (Sized0:=HS) _ _ _ vx K lt α β [PjDeref; PjField 0]);
        [|done|solve_typing|apply lctx_lft_alive_static|apply _|solve_typing| |done].
      - eapply pj_own. apply (pj_field PL false +[] i32t +[i32t]); [apply pj_nil|solve_field_sized].
      - simpl. solve_typing. }
    intros post [[[l0 [[l' bs] [a [b []]]]] ζm] []] mask π Hp y Hy. subst K lt.
    destruct (proj1 (prfn_sval_box _ _ _ y) Hy) as (Hl & Hs).
    destruct y as [[l'' bs'] [a' [b' []]]]. simpl in *. destruct Hs as (Ha & Hb & _).
    injection Ha as <-. split; [done|]. done.
  Qed.

  (* [U { a: u32, b: [u8; 4] }], at the [repr(C)] union layout ([examples/union.v]). *)
  Local Definition Bl : syn_typel := [intₛ u8; intₛ u8; intₛ u8; intₛ u8].
  Local Definition BL := c_layout (syn_mty <$> Bl).
  Local Definition Bt := struct_ty BL +[u8t; u8t; u8t; u8t].
  Local Definition Ul : syn_typel := [intₛ u32; structₛ BL Bl].
  Local Definition UL := c_union_layout (syn_mty <$> Ul).

  (** [&*x] for [x: Box<U>], [U { a: u32, b: [u8; 4] }], unfolded at [a] with [a] shared at
      [β]: the union is shared as a whole at [α ⊑ β]; the shared value has the chunks of the
      place and [a] at its value. *)
  Lemma share_whole_union α β I p :
    let K := POwn 4 (PHole (𝔅:=unionₛ UL Ul)) in
    let lt := UnionLty UL +[u32t; Bt]
      (+[Some (ShrBlocked (OfTy u32t) β); None] : hlist (λ 𝔄, option (lty 𝔄)) Ul) in
    typed_instr E [α ⊑ₗ [β]; β ⊑ₗ []] I +[p ◁ₗ pctx_plug K lt]
      (skips (lty_scnt lt) (&ˢ (pctx_vptr K p))%E)
      (λ v, +[v ◁ᵥ &shr{α} (lty_fold lt); p ◁ₗ pctx_plug K (ShrBlocked lt α)])
      (λ post '-[x], λ mask π, ∀ a, (pctx_get K x.1).2 -!! 0%fin = Some a →
        post -[(pctx_vloc K (lty_size lt) x.1,
          (((pctx_get K x.1).1, ponly (Xl:=Ul) 0%fin (Some a)) : ~~(unionₛ UL Ul))); x] mask π).
  Proof.
    intros K lt.
    have HS : Sized (unionₛ UL Ul) by vm_compute.
    eapply typed_instr_tr_eq.
    { apply (type_share_place_comp_instr _ _ _ p K lt α);
        [apply (@scomp_sized _ _ _ _ _ _ _ HS); [done|done| | ]|simpl; solve_typing..].
      - subst lt. cbn [lty_shrinb]. split_and!; try done.
      - subst lt. cbn [lty_shr_bor_ok]. cbn. split_and!; try done. solve_typing. }
    intros post [[[l0 [rc ys]] ζm] []] mask π Hp y Hy.
    rewrite /shr_comp_val (syn_kind_sized _ HS) in Hy. subst K lt.
    cbn [pctx_get lty_rfn fst snd] in *.
    destruct ys as [o0 [o1 []]]. move: Hy. case_decide as Hpat; intros Hy; last first.
    { (* Not owned: the refinement is a constant, with no shared value. *)
      by rewrite /prfn_dummy prfn_sval_inl in Hy. }
    destruct o0 as [a|]; [|done]. destruct o1; [done|].
    have Hy' : prfn_sval (prfn_union (UL:=UL) (𝔄l:=Ul) 0%fin rc
      (lty_rfn (ShrBlocked (OfTy u32t) β) a ζm _)) y := Hy.
    destruct (proj1 (prfn_sval_union _ _ _ y) Hy') as (z & Hz & ->).
    apply prfn_sval_in in Hz as ->. by apply Hp.
  Qed.

  (* [S { u: U, n: i32 }] and [M { m: &'κ mut S, x: i32 }], laid out by [repr(C)]. *)
  Local Definition SUL := c_layout [syn_mty (unionₛ UL Ul); MInt i32].
  Local Definition MSUL := c_layout [syn_mty (uniq_borₛ (structₛ SUL [unionₛ UL Ul; intₛ i32]));
    MInt i32].

  (** [&*x] for [x: Box<S>], [S { u: U, n: i32 }], with [x.u] unfolded at [a] and [a] shared at
      [β]: the struct is shared as a whole at [α ⊑ β]; the shared value has the chunks of [x.u]
      and the values of [a] and [n]. *)
  Lemma share_whole_union_field α β I p :
    let K := POwn 8 (PHole (𝔅:=structₛ SUL [unionₛ UL Ul; intₛ i32])) in
    let lt := StructLty SUL +[UnionLty UL +[u32t; Bt]
      (+[Some (ShrBlocked (OfTy u32t) β); None] : hlist (λ 𝔄, option (lty 𝔄)) Ul); OfTy i32t] in
    typed_instr E [α ⊑ₗ [β]; β ⊑ₗ []] I +[p ◁ₗ pctx_plug K lt]
      (skips (lty_scnt lt) (&ˢ (pctx_vptr K p))%E)
      (λ v, +[v ◁ᵥ &shr{α} (lty_fold lt); p ◁ₗ pctx_plug K (ShrBlocked lt α)])
      (λ post '-[x], λ mask π, ∀ a, (phd (pctx_get K x.1)).2 -!! 0%fin = Some a →
        post -[(pctx_vloc K (lty_size lt) x.1,
          -[(((phd (pctx_get K x.1)).1, ponly (Xl:=Ul) 0%fin (Some a)) : ~~(unionₛ UL Ul));
            phd (ptl (pctx_get K x.1))]); x] mask π).
  Proof.
    intros K lt.
    have HS : Sized (structₛ SUL [unionₛ UL Ul; intₛ i32]) by vm_compute.
    eapply typed_instr_tr_eq.
    { apply (type_share_place_comp_instr _ _ _ p K lt α);
        [apply (@scomp_sized _ _ _ _ _ _ _ HS); [done|done| | ]|simpl; solve_typing..].
      - subst lt. cbn [lty_shrinb]. split_and!; try done; try by vm_compute.
      - subst lt. cbn [lty_shr_bor_ok]. cbn. split_and!; try done; solve_typing. }
    intros post [[[l0 [[rc ys] [n []]]] ζm] []] mask π Hp y Hy.
    rewrite /shr_comp_val (syn_kind_sized _ HS) in Hy. subst K lt.
    cbn [pctx_get lty_rfn fst snd phd ptl] in *.
    rewrite (prfn_sval_struct _ false) in Hy. destruct y as [yu [yn []]].
    cbn [fields_sval phd ptl] in Hy. destruct Hy as [Hu [Hn _]]. apply prfn_sval_in in Hn as ->.
    destruct ys as [o0 [o1 []]]. move: Hu. case_decide as Hpat; intros Hu; last first.
    { by rewrite /prfn_dummy prfn_sval_inl in Hu. }
    destruct o0 as [a|]; [|done]. destruct o1; [done|].
    have Hu' : prfn_sval (prfn_union (UL:=UL) (𝔄l:=Ul) 0%fin rc
      (lty_rfn (ShrBlocked (OfTy u32t) β) a ζm _)) yu := Hu.
    destruct (proj1 (prfn_sval_union _ _ _ yu) Hu') as (z & Hz & ->).
    apply prfn_sval_in in Hz as ->. by apply Hp.
  Qed.


  (** [&*x] for [x: Box<M>], [M { m: &'κ mut S, x: i32 }], while [*x.m] is unfolded with [( *x.m).u]
      unfolded at [a], and shared as a whole at [β ⊑ κ]: the struct is shared as a whole at
      [α ⊑ β] ([uniq_cpd_share]; the refinement of the referent, union included, is not
      prophetic, [lty_rfn_ushrin_rsv]). *)
  Lemma share_whole_uniq_cpd_union_field α β κ I p :
    let K := POwn 16 (PHole (𝔅:=structₛ MSUL [uniq_borₛ (structₛ SUL [unionₛ UL Ul; intₛ i32]);
      intₛ i32])) in
    let lt := StructLty MSUL +[UniqLty (ShrBlocked (StructLty SUL
      +[UnionLty UL +[u32t; Bt]
        (+[Some (OfTy u32t); None] : hlist (λ 𝔄, option (lty 𝔄)) Ul); OfTy i32t]) β) κ; OfTy i32t] in
    typed_instr E [α ⊑ₗ [β]; β ⊑ₗ [κ]; κ ⊑ₗ []] I +[p ◁ₗ pctx_plug K lt]
      (skips (lty_scnt lt) (&ˢ (pctx_vptr K p))%E)
      (λ v, +[v ◁ᵥ &shr{α} (lty_fold lt); p ◁ₗ pctx_plug K (ShrBlocked lt α)])
      (λ post '-[x], λ mask π, ∀ y, prfn_sval (lty_rfn lt (pctx_get K x.1) x.2 (pctx_vpath K)) y →
        post -[(pctx_vloc K (lty_size lt) x.1, y); x] mask π).
  Proof.
    intros K lt.
    have HS : Sized (structₛ MSUL [uniq_borₛ (structₛ SUL [unionₛ UL Ul; intₛ i32]); intₛ i32])
      by vm_compute.
    tyexact (type_share_place_comp_instr _ _ _ p K lt α);
      [apply (@scomp_sized _ _ _ _ _ _ _ HS); [done|done| | ]|simpl; solve_typing..].
    - subst lt. cbn [lty_shrinb]. split_and!; try done; try by vm_compute.
      right. split_and!; try done; by vm_compute.
    - subst lt. cbn [lty_shr_bor_ok]. split_and!; try done; solve_typing.
  Qed.

End compound_box_union.
