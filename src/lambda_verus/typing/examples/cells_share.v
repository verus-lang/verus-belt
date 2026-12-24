From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit sum value_ctx own shr_bor uniq_util uniq_bor place_own place_share place_share_comp pcell pcell_borrow.
From lrust.typing Require Import place_fat place_read place_pshr lty_wf place_shrblk_conv tyapply place_res place_res_ops.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * Sharing structs with fields that may have cells as a whole ([typing/bytes_comb.v])

The frozen bytes of a zero-sized cell hold no move right ([gcell_mr]), so the guards of the
frozen bytes of disjoint ranges combine for every type: a struct is shared as a whole while a
field is shared whatever the types of its fields, provided they are sized.

- [share_generic]: [struct S<T> { a: T, b: u32 }] for a sized type [T] (the field [a] has the
  type [ty] of [T]), in a box [x]: [&*x] while [x.a] is shared at [β]
  ([type_share_place_instr], [lty_sleaf_comp]);
- [share_union_generic]: [union U<T> { a: ManuallyDrop<T>, b: u32 }] in a box [x], unfolded at
  [a]: [&*x] while [x.a] is shared at [β] (a union shared as a whole while a field that may
  have cells is shared);
- [share_view_union_generic]: the same union as the referent of a resolved [p: &mut U<T>]:
  [&*p] while [( *p).a] is shared at [β], in the view of the borrow ([lty_vcleaf]);
- [share_view_union_struct_generic]: [union V<T> { a: ManuallyDrop<(T, u32)>, b: u32 }] as the
  referent of a resolved [p: &mut V<T>]: [&*p] while [( *p).a.0] is shared at [β] (a compound
  field that may have cells);
- [unfold_generic]: the shared-blocked leaf of [S<T>] unfolded into its fields
  ([type_shrblk_unfold_struct_instr]), as for [&x.a] after [&*x];
- [share_zst_cells]: [&*x] for [x: Box<(PCell<()>, PCell<()>)>] while [x.0] is shared at [β];
- [zst_borrow], [zst_borrow_mut], [zst_replace]: [PCell::borrow], [PCell::borrow_mut] and the
  store through the permission ([PCell::replace] of the contents) of a [PCell<()>]
  ([type_pcell_borrow_instr], [type_pcell_borrow_mut_instr], [type_pcell_store_sc_instr]). *)

Section cells_share.
  Context `{!typeG Σ}.

  Notation u32t := (int_ty u32).

  Local Notation E := ([]: elctx).
  Local Notation L α β := ([α ⊑ₗ [β]; β ⊑ₗ []]: llctx).

  Section generic.
    Context {𝔄} `{Hsz: !Sized 𝔄} (ty: type 𝔄).

    (* [S<T>], laid out by [repr(C)]. *)
    Local Definition Sl : syn_typel := [𝔄; intₛ u32].
    Local Definition SL := c_layout [syn_mty 𝔄; MInt u32].
    Local Definition Sₛ := structₛ SL Sl.
    Local Definition St := struct_ty SL +[ty; u32t].

    Local Lemma Sl_sized : forallb syn_sized Sl.
    Proof using Hsz. rewrite /Sl /=. apply andb_True. by split. Qed.

    (** [&*x] for [x: Box<S<T>>] whose field [x.a] is shared at [β]. *)
    Lemma share_generic α β I p n :
      let K := POwn n (PHole (𝔅:=Sₛ)) in
      let lt := StructLty SL +[ShrBlocked (OfTy ty) β; OfTy u32t] in
      typed_instr E (L α β) I +[p ◁ₗ pctx_plug K lt] (skips 2 (&ˢ (pctx_vptr K p))%E)
        (λ v, +[v ◁ᵥ &shr{α} St; p ◁ₗ pctx_plug K (ShrBlocked lt α)])
        (λ post '-[x], post -[(pctx_vloc K (lty_size lt) x.1, pctx_get K x.1); x]).
    Proof using Hsz.
      intros K lt. apply (type_share_place_instr _ _ _ p K α lt (lty_fold lt) (ShrBlocked lt α));
        [done| |simpl; solve_typing..].
      subst K lt. cbn [pctx_sleaf]. apply lty_sleaf_comp; [done|done|done|solve_typing|].
      split; [|cbn [lty_shr_bor_ok]; split_and?; try exact I; solve_typing].
      apply lty_shrin_struct. split; [exact Sl_sized|]. cbn. naive_solver.
    Qed.

    (* [union U<T> { a: ManuallyDrop<T>, b: u32 }] ([ManuallyDrop] has no counterpart here),
       laid out by [repr(C)]. *)
    Local Definition Ul : syn_typel := [𝔄; intₛ u32].
    Local Definition UL := c_union_layout (syn_mty <$> Ul).
    Local Definition Uₛ := unionₛ UL Ul.

    (** [&*x] for [x: Box<U<T>>] unfolded at [a], whose field [x.a] is shared at [β]
        ([let r = unsafe { &x.a }; let s = &*x;]). *)
    Lemma share_union_generic α β I p n :
      let K := POwn n (PHole (𝔅:=Uₛ)) in
      let lt := UnionLty UL +[ty; u32t] +[Some (ShrBlocked (OfTy ty) β); None] in
      typed_instr E (L α β) I +[p ◁ₗ pctx_plug K lt] (skips (lty_num_skips lt) (&ˢ (pctx_vptr K p))%E)
        (λ v, +[v ◁ᵥ &shr{α} (lty_fold lt); p ◁ₗ pctx_plug K (ShrBlocked lt α)])
        (λ post '-[x], post -[(pctx_vloc K (lty_size lt) x.1, pctx_get K x.1); x]).
    Proof using Hsz.
      intros K lt. apply (type_share_place_instr _ _ _ p K α lt (lty_fold lt) (ShrBlocked lt α));
        [done| |simpl; solve_typing..].
      subst K lt. cbn [pctx_sleaf]. apply lty_sleaf_comp; [done|done|done|solve_typing|].
      split; [|cbn; split_and?; try exact I; solve_typing].
      cbn. split_and!; try done; by intros [=].
    Qed.

    (** [&*p] for the resolved [p: &mut U<T>] unfolded at [a], whose field [( *p).a] is shared
        at [β] ([let r = unsafe { &( *p).a }; let s = &*p;], the view of the resolved borrow,
        [pctx_vcsleaf]: a union shared as a whole in a view while a field that may have cells
        is shared). *)
    Lemma share_view_union_generic α β κ I p :
      let K := PResUniq κ (PHole (𝔅:=Uₛ)) in
      let lt := UnionLty UL +[ty; u32t] +[Some (ShrBlocked (OfTy ty) β); None] in
      typed_instr E [α ⊑ₗ [β; κ]; β ⊑ₗ []; κ ⊑ₗ []] I +[p ◁ₗ pctx_plug K lt]
        (skips (lty_num_skips lt) (&ˢ (pctx_vptr K p))%E)
        (λ v, +[v ◁ᵥ &shr{α} (lty_fold lt); p ◁ₗ pctx_plug K lt])
        (λ post '-[x], post -[(pctx_vloc K (lty_size lt) x.1, pctx_get K x.1); x]).
    Proof using Hsz.
      intros K lt. apply (type_share_place_instr _ _ _ p K α lt (lty_fold lt) lt);
        [done| |simpl; solve_typing..].
      split; [|done]. right. split_and!; [done| |simpl; solve_typing|done].
      apply vcleaf_union. apply uvcleafs_some; [done|by apply vcleaf_shrblk|].
      apply uvcleafs_none, uvcleafs_nil.
    Qed.

    (* [union V<T> { a: ManuallyDrop<(T, u32)>, b: u32 }], laid out by [repr(C)]. *)
    Local Definition Vl : syn_typel := [Sₛ; intₛ u32].
    Local Definition VL := c_union_layout (syn_mty <$> Vl).
    Local Definition Vₛ := unionₛ VL Vl.

    (** [&*p] for the resolved [p: &mut V<T>] unfolded at [a], whose field [( *p).a.0] is
        shared at [β] ([let r = unsafe { &( *p).a.0 }; let s = &*p;]: a union shared as a whole
        in a view while a part of a compound field that may have cells is shared). *)
    Lemma share_view_union_struct_generic α β κ I p :
      let K := PResUniq κ (PHole (𝔅:=Vₛ)) in
      let lt := UnionLty VL +[St; u32t]
        +[Some (StructLty SL +[ShrBlocked (OfTy ty) β; OfTy u32t]); None] in
      typed_instr E [α ⊑ₗ [β; κ]; β ⊑ₗ []; κ ⊑ₗ []] I +[p ◁ₗ pctx_plug K lt]
        (skips (lty_num_skips lt) (&ˢ (pctx_vptr K p))%E)
        (λ v, +[v ◁ᵥ &shr{α} (lty_fold lt); p ◁ₗ pctx_plug K lt])
        (λ post '-[x], post -[(pctx_vloc K (lty_size lt) x.1, pctx_get K x.1); x]).
    Proof using Hsz.
      intros K lt. apply (type_share_place_instr _ _ _ p K α lt (lty_fold lt) lt);
        [done| |simpl; solve_typing..].
      split; [|done]. right. split_and!; [done| |simpl; solve_typing|done].
      apply vcleaf_union. apply uvcleafs_some; [|apply vcleaf_struct; [exact Sl_sized|]|].
      - cbn. rewrite !andb_True. naive_solver.
      - apply vcleafs_cons; [by apply vcleaf_shrblk|].
        apply vcleafs_cons; [apply vcleaf_ofty|apply vcleafs_nil].
      - apply uvcleafs_none, uvcleafs_nil.
    Qed.

    (** The shared-blocked leaf of [S<T>] in a box, unfolded into its fields. *)
    Lemma unfold_generic α I p n :
      let K := POwn n (PHole (𝔅:=Sₛ)) in
      typed_ctx_instr E [α ⊑ₗ []] I +[p ◁ₗ pctx_plug K (ShrBlocked (OfTy St) α)] (Seq Skip Skip)
        [α ⊑ₗ []] I
        (const +[p ◁ₗ pctx_plug K (ShrBlocked (StructLty SL +[OfTy ty; OfTy u32t]) α)])
        (λ post '-[x], post -[x]).
    Proof using Hsz.
      intros K. apply (type_shrblk_unfold_struct_instr _ _ _ p SL K +[ty; u32t] α);
        [done|exact Sl_sized|solve_typing].
    Qed.
  End generic.

  (* [PCell<()>] and the pair [(PCell<()>, PCell<()>)], laid out by [repr(C)]. *)
  Local Definition zcm : wf_lm := syn_wlm unitₛ.
  Local Definition zcellt := pcell_ty zcm.
  Local Definition ZL := c_layout [syn_mty (pcellₛ zcm); syn_mty (pcellₛ zcm)].
  Local Definition Zl : syn_typel := [pcellₛ zcm; pcellₛ zcm].
  Local Definition Zt := struct_ty ZL +[zcellt; zcellt].

  (** [&*x] for [x: Box<(PCell<()>, PCell<()>)>] whose field [x.0] is shared at [β]. *)
  Lemma share_zst_cells α β I p :
    let K := POwn 0 (PHole (𝔅:=structₛ ZL Zl)) in
    let lt := StructLty ZL +[ShrBlocked (OfTy zcellt) β; OfTy zcellt] in
    typed_instr E (L α β) I +[p ◁ₗ pctx_plug K lt] (skips 2 (&ˢ (pctx_vptr K p))%E)
      (λ v, +[v ◁ᵥ &shr{α} Zt; p ◁ₗ pctx_plug K (ShrBlocked lt α)])
      (λ post '-[x], post -[(pctx_vloc K (lty_size lt) x.1, pctx_get K x.1); x]).
  Proof.
    intros K lt. apply (type_share_place_instr _ _ _ p K α lt (lty_fold lt) (ShrBlocked lt α));
      [done| |simpl; solve_typing..].
    subst K lt. cbn [pctx_sleaf]. apply lty_sleaf_comp; [done|done|done|solve_typing|solve_lty_shrok].
  Qed.

  (** [PCell::borrow] of a [PCell<()>]. *)
  Lemma zst_borrow κ p q I :
    typed_instr E [κ ⊑ₗ []] I
      +[p ◁ᵥ &shr{κ} zcellt; q ◁ᵥ &shr{κ} (cell_points_to_ty unit_ty)]
      (PCellBorrow [p; q]) (λ v, +[v ◁ᵥ &shr{κ} unit_ty])
      (λ post '-[(l, g); (_, (g', x))], λ mask π, g = g' ∧ post -[(l, x)] mask π).
  Proof. exact (type_pcell_borrow_instr κ unit_ty p q E [κ ⊑ₗ []] I ltac:(solve_typing)). Qed.

  (** [PCell::borrow_mut] of a [PCell<()>]. *)
  Lemma zst_borrow_mut κ p q I :
    typed_instr E [κ ⊑ₗ []] I
      +[p ◁ᵥ &shr{κ} zcellt; q ◁ᵥ &uniq{κ} (cell_points_to_ty unit_ty)]
      (PCellBorrowMut [p; q]) (λ v, +[v ◁ᵥ &uniq{κ} unit_ty])
      (λ post '-[(l, g); bor], λ mask π,
        let '(_, (g', x), _, _, _, _) := bor in g = g' ∧
        ∀ bor': ~~(uniq_borₛ unitₛ), uniq_bor_current bor' = x →
          uniq_bor_future bor' π = (uniq_bor_future bor π).2 →
          (uniq_bor_future bor π).1 = g → uniq_bor_thin_ptr bor' = l → post -[bor'] mask π).
  Proof. exact (type_pcell_borrow_mut_instr κ unit_ty p q E [κ ⊑ₗ []] I ltac:(solve_typing)). Qed.

  (** The contents of a [PCell<()>] replaced through its permission. *)
  Lemma zst_replace κ p q r I :
    typed_instr E [κ ⊑ₗ []] I
      +[p ◁ᵥ &shr{κ} zcellt; q ◁ᵥ &uniq{κ} (cell_points_to_ty unit_ty); r ◁ᵥ unit_ty]
      (Store ScOrd (ty_mty unit_ty) p r) (λ _, +[])
      (λ post '-[(_, g); bor; y], λ mask π,
        let '(_, (g', _), _, _, _, _) := bor in g = g' ∧
        (uniq_bor_future bor π = (g, vπ y π) → post -[] mask π)).
  Proof. exact (type_pcell_store_sc_instr κ unit_ty p q r E [κ ⊑ₗ []] I ltac:(solve_typing)). Qed.
End cells_share.
