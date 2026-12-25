From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit value_ctx function struct union union_val
  own shr_bor uniq_bor uniq_util place_own place_puniq place_read place_share place_res.
From lrust.typing Require Import place_fat place_res_ops bytes_comb tyapply.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * Copy reads and shares of unfolded unions while inner fields are shared
    ([design_docs/union-counting.md] §5.9 N9.3, D17)

[type_read_place_instr] with a compound hole ([lty_rleaf_comp], [crleaf_union]) at an unfolded
union, read as a whole at its folded type while the lifetimes of its shared-blocked leaves are
alive; and, in the view of a resolved unique borrow, [type_share_place_instr] with
[pctx_vcsleaf] ([vcleaf_union]). The types: [V { x: (u16, u16), y: u32 }] and
[U { a: V, b: u32 }] ([repr(C)] union layouts, all fields overlapping), with [u.a.x.0] shared at
[α] (the inner union [NVα α]):
- [read_ua_own], [read_u_own] (in a box [u: Box<U>]): [let c = u.a] (one level) and
  [let c = *u] (two levels: the outer union containing the unfolded inner one);
- [read_ua_uniq] ([p: &mut U]): [let c = ( *p).a];
- [read_ua_uniq_box], [read_u_uniq_box] ([p: &mut Box<U>]): [let c = ( **p).a] and
  [let c = **p];
- [share_u_view], [read_u_view] (the view of a resolved [p: &mut U]): [&*p] and [*p];
  [share_ua_view], [read_ua_view]: [&( *p).a] and [( *p).a]. *)

Section union_copy_read.
  Context `{!typeG Σ}.

  Notation u16t := (int_ty u16).
  Notation u32t := (int_ty u32).
  Local Definition Xl : syn_typel := [intₛ u16; intₛ u16].
  Local Definition XL := c_layout (syn_mty <$> Xl).
  Local Definition Xₛ := structₛ XL Xl.
  Local Definition Xt := struct_ty XL +[u16t; u16t].
  Local Definition Vl : syn_typel := [Xₛ; intₛ u32].
  Local Definition VL := c_union_layout (syn_mty <$> Vl).
  Local Definition Vₛ := unionₛ VL Vl.
  Local Definition Vtable := union_ty VL +[Xt; u32t].
  Local Definition Ul : syn_typel := [Vₛ; intₛ u32].
  Local Definition UL := c_union_layout (syn_mty <$> Ul).
  Local Definition Uₛ := unionₛ UL Ul.
  Local Definition Ut := union_ty UL +[Vtable; u32t].

  (** The outer field [a] (index 0) with the sibling [b] valid. *)
  Local Notation Fa K := (PUnionF UL +[Vtable; u32t]
    (+[None; Some (OfTy u32t)] : hlist (λ 𝔄, option (lty 𝔄)) Ul)
    0%fin (([], -[None; None]) : ~~ Vₛ) K).
  Local Notation Px lt0 lt1 := (StructLty XL +[lt0; lt1]).
  Local Notation NV lx ly := (UnionLty VL +[Xt; u32t] (+[lx; ly] : hlist (λ 𝔄, option (lty 𝔄)) Vl)).
  Local Notation NU la lb := (UnionLty UL +[Vtable; u32t] (+[la; lb] : hlist (λ 𝔄, option (lty 𝔄)) Ul)).
  (** The inner union with [x.0] shared at [α]; the outer union containing it. *)
  Local Notation NVα α := (NV (Some (Px (ShrBlocked (OfTy u16t) α) (OfTy u16t))) (Some (OfTy u32t))).
  Local Notation NUα α := (NU (Some (NVα α)) (Some (OfTy u32t))).

  Local Lemma crleaf_NVα α : lty_crleaf Vₛ (NVα α).
  Proof.
    apply crleaf_union; [apply _|]. apply ucrleafs_some.
    { apply crleaf_struct.
      apply crleafs_cons; [apply crleaf_shrblk; [apply _|solve_lty_shrin]|].
      apply crleafs_cons; [apply crleaf_ofty; apply _|]. apply crleafs_nil. }
    apply ucrleafs_some; [apply crleaf_ofty; apply _|apply ucrleafs_nil].
  Qed.

  Local Lemma crleaf_NUα α : lty_crleaf Uₛ (NUα α).
  Proof.
    apply crleaf_union; [apply _|]. apply ucrleafs_some; [apply crleaf_NVα|].
    apply ucrleafs_some; [apply crleaf_ofty; apply _|apply ucrleafs_nil].
  Qed.

  Local Lemma vcleaf_NVα α : lty_vcleaf Vₛ (NVα α).
  Proof.
    apply vcleaf_union. apply uvcleafs_some; [by vm_compute| |].
    { apply vcleaf_struct; [done|].
      apply vcleafs_cons; [apply vcleaf_shrblk; solve_lty_shrin|].
      apply vcleafs_cons; [apply vcleaf_ofty|]. apply vcleafs_nil. }
    apply uvcleafs_some; [by vm_compute|apply vcleaf_ofty|apply uvcleafs_nil].
  Qed.

  Local Lemma vcleaf_NUα α : lty_vcleaf Uₛ (NUα α).
  Proof.
    apply vcleaf_union. apply uvcleafs_some; [by vm_compute|apply vcleaf_NVα|].
    apply uvcleafs_some; [by vm_compute|apply vcleaf_ofty|apply uvcleafs_nil].
  Qed.

  (** ** In a box [u: Box<U>] *)

  (** [let c = u.a]. *)
  Lemma read_ua_own α I p :
    let K := POwn 4 (Fa (PHole (𝔅:=Vₛ))) in
    typed_instr [] [α ⊑ₗ []] I +[p ◁ₗ pctx_plug K (NVα α)] (!ᶜ{ty_mty Vtable} (pctx_vexpr K p))
      (λ v, +[v ◁ᵥ Vtable; p ◁ₗ pctx_plug K (NVα α)])
      (λ post '-[x], post -[pctx_get K x.1; x]).
  Proof.
    intros K. apply (type_read_place_instr _ _ _ p K (NVα α) Vtable (lty_rlft (NVα α))); [|apply _|solve_typing|].
    - apply (lty_rleaf_comp (NVα α)); [done|apply crleaf_NVα].
    - simpl. solve_typing.
  Qed.

  (** [let c = *u]. *)
  Lemma read_u_own α I p :
    let K := POwn 4 (PHole (𝔅:=Uₛ)) in
    typed_instr [] [α ⊑ₗ []] I +[p ◁ₗ pctx_plug K (NUα α)] (!ᶜ{ty_mty Ut} (pctx_vexpr K p))
      (λ v, +[v ◁ᵥ Ut; p ◁ₗ pctx_plug K (NUα α)])
      (λ post '-[x], post -[pctx_get K x.1; x]).
  Proof.
    intros K. apply (type_read_place_instr _ _ _ p K (NUα α) Ut (lty_rlft (NUα α))); [|apply _|solve_typing|].
    - apply (lty_rleaf_comp (NUα α)); [done|apply crleaf_NUα].
    - simpl. solve_typing.
  Qed.

  (** ** Below a unique borrow *)

  (** [let c = ( *p).a] for [p: &mut U]. *)
  Lemma read_ua_uniq α κ I p :
    let K := PUniq κ (Fa (PHole (𝔅:=Vₛ))) in
    typed_instr [] [α ⊑ₗ []; κ ⊑ₗ []] I +[p ◁ₗ pctx_plug K (NVα α)] (!ᶜ{ty_mty Vtable} (pctx_vexpr K p))
      (λ v, +[v ◁ᵥ Vtable; p ◁ₗ pctx_plug K (NVα α)])
      (λ post '-[x], post -[pctx_get K x.1; x]).
  Proof.
    intros K. apply (type_read_place_instr _ _ _ p K (NVα α) Vtable (lty_rlft (NVα α))); [|apply _|solve_typing|].
    - apply (lty_rleaf_comp (NVα α)); [done|apply crleaf_NVα].
    - simpl. solve_typing.
  Qed.

  (** [let c = ( **p).a] for [p: &mut Box<U>]. *)
  Lemma read_ua_uniq_box α κ I p :
    let K := PUniq κ (POwn 4 (Fa (PHole (𝔅:=Vₛ)))) in
    typed_instr [] [α ⊑ₗ []; κ ⊑ₗ []] I +[p ◁ₗ pctx_plug K (NVα α)] (!ᶜ{ty_mty Vtable} (pctx_vexpr K p))
      (λ v, +[v ◁ᵥ Vtable; p ◁ₗ pctx_plug K (NVα α)])
      (λ post '-[x], post -[pctx_get K x.1; x]).
  Proof.
    intros K. apply (type_read_place_instr _ _ _ p K (NVα α) Vtable (lty_rlft (NVα α))); [|apply _|solve_typing|].
    - apply (lty_rleaf_comp (NVα α)); [done|apply crleaf_NVα].
    - simpl. solve_typing.
  Qed.

  (** [let c = **p] for [p: &mut Box<U>]. *)
  Lemma read_u_uniq_box α κ I p :
    let K := PUniq κ (POwn 4 (PHole (𝔅:=Uₛ))) in
    typed_instr [] [α ⊑ₗ []; κ ⊑ₗ []] I +[p ◁ₗ pctx_plug K (NUα α)] (!ᶜ{ty_mty Ut} (pctx_vexpr K p))
      (λ v, +[v ◁ᵥ Ut; p ◁ₗ pctx_plug K (NUα α)])
      (λ post '-[x], post -[pctx_get K x.1; x]).
  Proof.
    intros K. apply (type_read_place_instr _ _ _ p K (NUα α) Ut (lty_rlft (NUα α))); [|apply _|solve_typing|].
    - apply (lty_rleaf_comp (NUα α)); [done|apply crleaf_NUα].
    - simpl. solve_typing.
  Qed.

  (** ** In the view of a resolved [p: &mut U] *)

  (** [&*p] at [β ⊑ κ, α]. *)
  Lemma share_u_view α β κ I p :
    let K := PResUniq κ (PHole (𝔅:=Uₛ)) in
    typed_instr [] [β ⊑ₗ [α; κ]; α ⊑ₗ []; κ ⊑ₗ []] I +[p ◁ₗ pctx_plug K (NUα α)]
      (skips (lty_num_skips (NUα α)) (&ˢ (pctx_vptr K p))%E)
      (λ v, +[v ◁ᵥ &shr{β} Ut; p ◁ₗ pctx_plug K (NUα α)])
      (λ post '-[x], post -[(pctx_vloc K (lty_size (NUα α)) x.1, pctx_get K x.1); x]).
  Proof.
    intros K. apply (type_share_place_instr _ _ _ p K β (NUα α) Ut (NUα α));
      [done| |simpl; solve_typing..].
    split; [|done]. right. split_and!; [done|apply vcleaf_NUα|simpl; solve_typing|done].
  Qed.

  (** [let c = *p]. *)
  Lemma read_u_view α κ I p :
    let K := PResUniq κ (PHole (𝔅:=Uₛ)) in
    typed_instr [] [α ⊑ₗ []; κ ⊑ₗ []] I +[p ◁ₗ pctx_plug K (NUα α)] (!ᶜ{ty_mty Ut} (pctx_vexpr K p))
      (λ v, +[v ◁ᵥ Ut; p ◁ₗ pctx_plug K (NUα α)])
      (λ post '-[x], post -[pctx_get K x.1; x]).
  Proof.
    intros K. apply (type_read_place_instr _ _ _ p K (NUα α) Ut (lty_rlft (NUα α))); [|apply _|solve_typing|].
    - apply (lty_rleaf_comp (NUα α)); [done|apply crleaf_NUα].
    - simpl. solve_typing.
  Qed.

  (** [&( *p).a] at [β ⊑ κ, α]. *)
  Lemma share_ua_view α β κ I p :
    let K := PResUniq κ (Fa (PHole (𝔅:=Vₛ))) in
    typed_instr [] [β ⊑ₗ [α; κ]; α ⊑ₗ []; κ ⊑ₗ []] I +[p ◁ₗ pctx_plug K (NVα α)]
      (skips (lty_num_skips (NVα α)) (&ˢ (pctx_vptr K p))%E)
      (λ v, +[v ◁ᵥ &shr{β} Vtable; p ◁ₗ pctx_plug K (NVα α)])
      (λ post '-[x], post -[(pctx_vloc K (lty_size (NVα α)) x.1, pctx_get K x.1); x]).
  Proof.
    intros K. apply (type_share_place_instr _ _ _ p K β (NVα α) Vtable (NVα α));
      [done| |simpl; solve_typing..].
    split; [|done]. right. split_and!; [done|apply vcleaf_NVα|simpl; solve_typing|done].
  Qed.

  (** [let c = ( *p).a]. *)
  Lemma read_ua_view α κ I p :
    let K := PResUniq κ (Fa (PHole (𝔅:=Vₛ))) in
    typed_instr [] [α ⊑ₗ []; κ ⊑ₗ []] I +[p ◁ₗ pctx_plug K (NVα α)] (!ᶜ{ty_mty Vtable} (pctx_vexpr K p))
      (λ v, +[v ◁ᵥ Vtable; p ◁ₗ pctx_plug K (NVα α)])
      (λ post '-[x], post -[pctx_get K x.1; x]).
  Proof.
    intros K. apply (type_read_place_instr _ _ _ p K (NVα α) Vtable (lty_rlft (NVα α))); [|apply _|solve_typing|].
    - apply (lty_rleaf_comp (NVα α)); [done|apply crleaf_NVα].
    - simpl. solve_typing.
  Qed.
End union_copy_read.
