From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit sum value_ctx own shr_bor uniq_util uniq_bor
  struct place_own place_share place_share_comp place_proj_rules.
From lrust.typing Require Import place_fat place_read place_res_ops bytes_comb bytes_layout tyapply.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * Relational shares and reads through a shared-blocked compound place

A compound place shared as a whole at a related value ([type_share_place_comp_instr]: with
nested unique borrows, unfolded boxes or unions) is shared again, and read, through the shared
view that its node keeps, at the shared value of the node ([prfn_sval] of its refinement):
- [&*x] again at [γ ⊑ α], for [x: Box<S>], [S { m: &'κ mut i32, n: i32 }] with [x.m] unfolded,
  after [&*x] at [α] ([type_share_proj_ushrblk_instr], no projection);
- [( *x).n] read through the same place ([type_read_proj_ushrblk_instr]): the value read is
  the field of the spec value;
- [&( **x).0] at [β ⊑ α] for [x: Box<Box<(i32, i32)>>] with [*x] unfolded and shared as a
  whole at [α]: the new reference is at the field of the pointee of the spec value, at its
  location ([type_share_proj_ushrblk_exact_instr]: the shared values of the place agree with
  its value along the projection, [lty_sagree]);
- [&( *x).n] and [*( *x).m] through the place of the first item, by the exact rules
  ([type_share_proj_ushrblk_exact_instr], [type_read_proj_ushrblk_exact_instr]): the shared
  values agree with the value at the field beside the unique borrow and through the borrow
  (its location and current value);
- after [α], a field shared at [α] inside the pointee of an unfolded box is unblocked through
  the box node ([lty_cunblk], [cunblk_own]). *)

Section shrblk_relational.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Local Notation E := ([]: elctx).

  Local Definition PL := c_layout [MInt i32; MInt i32].
  Local Definition ML := c_layout [syn_mty (uniq_borₛ (intₛ i32)); MInt i32].

  Lemma reshare_whole_uniq_field γ α κ I (vx: val) :
    let K := POwn 16 (PHole (𝔅:=structₛ ML [uniq_borₛ (intₛ i32); intₛ i32])) in
    let lt := StructLty ML +[UniqLty (OfTy i32t) κ; OfTy i32t] in
    typed_instr E [γ ⊑ₗ [α]; α ⊑ₗ [κ]; κ ⊑ₗ []] I +[vx ◁ₗ pctx_plug K (ShrBlocked lt α)]
      (skips 1 (&ˢ (pe_ptr (proj_place K PHole vx))))%E
      (λ v, +[v ◁ᵥ &shr{γ} (lty_fold lt); vx ◁ₗ pctx_plug K (ShrBlocked lt α)])
      (λ post '-[x], λ mask π, ∀ y, prfn_sval (lty_rfn lt (pctx_get K x.1) x.2 (pctx_vpath K)) y →
        post -[(pctx_vloc K (lty_size lt) x.1, y); x] mask π).
  Proof.
    intros K lt.
    have HS : Sized (structₛ ML [uniq_borₛ (intₛ i32); intₛ i32]) by vm_compute.
    eapply typed_instr_tr_eq.
    { eapply (type_share_proj_ushrblk_instr (Sized0:=HS) _ _ _ vx K lt α γ []);
        [apply pj_nil|done|done|solve_typing|apply lctx_lft_alive_static|solve_typing|
         simpl; solve_typing|done]. }
    intros post [x []] mask π Hp y Hy. split; [done|]. by apply Hp.
  Qed.

  Lemma read_shared_uniq_field α β κ I (vx: val) :
    let K := POwn 16 (PHole (𝔅:=structₛ ML [uniq_borₛ (intₛ i32); intₛ i32])) in
    let lt := StructLty ML +[UniqLty (OfTy i32t) κ; OfTy i32t] in
    let K' := GPField ML false +[OfTy (uniq_ty κ i32t)] PHole +[] in
    typed_instr E [β ⊑ₗ [α]; α ⊑ₗ [κ]; κ ⊑ₗ []] I +[vx ◁ₗ pctx_plug K (ShrBlocked lt α)]
      (skips 1 (!ᶜ{ty_mty i32t} (pe_addr (proj_place K K' vx)))%E)
      (λ v, +[v ◁ᵥ i32t; vx ◁ₗ pctx_plug K (ShrBlocked lt α)])
      (λ post '-[x], post -[phd (ptl (pctx_get K x.1)); x]).
  Proof.
    intros K lt K'.
    have HS : Sized (structₛ ML [uniq_borₛ (intₛ i32); intₛ i32]) by vm_compute.
    eapply typed_instr_tr_eq.
    { eapply (type_read_proj_ushrblk_instr (Sized0:=HS) _ _ _ vx K lt α β [PjField 1]);
        [|done|solve_typing|apply lctx_lft_alive_static|apply _|solve_typing| |done].
      - apply (pj_field ML false +[uniq_ty κ i32t] i32t +[]); [apply pj_nil|solve_field_sized].
      - simpl. solve_typing. }
    intros post [[[l0 [u [n []]]] ζm] []] mask π Hp y Hy. subst K lt.
    apply prfn_sval_struct in Hy. destruct y as [u' [n' []]]. simpl in *.
    destruct Hy as (_ & Hn & _). by injection Hn as ->.
  Qed.

  Lemma share_shared_box_field α β I (vx: val) :
    let K := POwn 8 (PHole (𝔅:=boxₛ (structₛ PL [intₛ i32; intₛ i32]))) in
    let lt := OwnPtrLty 8 (StructLty PL +[OfTy i32t; OfTy i32t]) in
    let K' := POwn 8 (GPField PL false +[] PHole +[OfTy i32t]) in
    typed_instr E [β ⊑ₗ [α]; α ⊑ₗ []] I +[vx ◁ₗ pctx_plug K (ShrBlocked lt α)]
      (skips 1 (&ˢ (pe_ptr (proj_place K K' vx))))%E
      (λ v, +[v ◁ᵥ &shr{β} i32t; vx ◁ₗ pctx_plug K (ShrBlocked lt α)])
      (λ post '-[x], post -[(pctx_vloc (PShr β K') (lty_size (OfTy i32t))
        (pctx_vloc K (lty_size (ShrBlocked lt α)) x.1, pctx_get K x.1),
        phd (pctx_get K x.1).2); x]).
  Proof.
    intros K lt K'.
    have HS : Sized (boxₛ (structₛ PL [intₛ i32; intₛ i32])) by vm_compute.
    eapply typed_instr_tr_eq.
    { eapply (type_share_proj_ushrblk_exact_instr (Sized0:=HS) _ _ _ vx K lt α β
        [PjDeref; PjField 0]);
        [| |done|done|solve_typing|apply lctx_lft_alive_static| | |done].
      - eapply pj_own. apply (pj_field PL false +[] i32t +[i32t]); [apply pj_nil|solve_field_sized].
      - (* The box and its pointee are exactly shared. *)
        subst lt. apply lty_sagree_shrin; [|by vm_compute].
        cbn [lty_shrinb]. split_and!; try done; first [by vm_compute|left; by vm_compute].
      - simpl. solve_typing.
      - simpl. solve_typing. }
    intros post [x []] mask π Hp. by split.
  Qed.

  (** [&( *x).n] at [γ ⊑ α] through the place of [reshare_whole_uniq_field] ([x.m] an unfolded
      unique borrow, the whole shared at [α]): the shared values of the place agree with its
      value at [n] ([lty_sagree]), so the new reference is at the field [n] of the value of the
      place ([type_share_proj_ushrblk_exact_instr]). *)
  Lemma share_shared_uniq_field γ α κ I (vx: val) :
    let K := POwn 16 (PHole (𝔅:=structₛ ML [uniq_borₛ (intₛ i32); intₛ i32])) in
    let lt := StructLty ML +[UniqLty (OfTy i32t) κ; OfTy i32t] in
    let K' := GPField ML false +[OfTy (uniq_ty κ i32t)] PHole +[] in
    typed_instr E [γ ⊑ₗ [α]; α ⊑ₗ [κ]; κ ⊑ₗ []] I +[vx ◁ₗ pctx_plug K (ShrBlocked lt α)]
      (skips 1 (&ˢ (pe_ptr (proj_place K K' vx))))%E
      (λ v, +[v ◁ᵥ &shr{γ} i32t; vx ◁ₗ pctx_plug K (ShrBlocked lt α)])
      (λ post '-[x], post -[(pctx_vloc (PShr γ K') (lty_size (OfTy i32t))
        (pctx_vloc K (lty_size (ShrBlocked lt α)) x.1, pctx_get K x.1),
        phd (ptl (pctx_get K x.1))); x]).
  Proof.
    intros K lt K'.
    have HS : Sized (structₛ ML [uniq_borₛ (intₛ i32); intₛ i32]) by vm_compute.
    eapply typed_instr_tr_eq.
    { eapply (type_share_proj_ushrblk_exact_instr (Sized0:=HS) _ _ _ vx K lt α γ [PjField 1]);
        [| |done|done|solve_typing|apply lctx_lft_alive_static| | |done].
      - apply (pj_field ML false +[uniq_ty κ i32t] i32t +[]); [apply pj_nil|solve_field_sized].
      - intros [u [n []]] ζm q y Hy. subst lt.
        apply prfn_sval_struct in Hy. destruct y as [u' [n' []]]. simpl in *.
        destruct Hy as (_ & Hn & _). by injection Hn as ->.
      - simpl. solve_typing.
      - simpl. solve_typing. }
    intros post [x []] mask π Hp. by split.
  Qed.

  (** [*( *x).m] read at [β ⊑ α] through the same place, through the unfolded unique borrow:
      the shared values have the location and the current value of the borrow, so the value
      read is the current value of [x.m] ([type_read_proj_ushrblk_exact_instr]). *)
  Lemma read_shared_uniq_deref α β κ I (vx: val) :
    let K := POwn 16 (PHole (𝔅:=structₛ ML [uniq_borₛ (intₛ i32); intₛ i32])) in
    let lt := StructLty ML +[UniqLty (OfTy i32t) κ; OfTy i32t] in
    let K' := GPField ML false +[] (PUniq κ PHole) +[OfTy i32t] in
    typed_instr E [β ⊑ₗ [α]; α ⊑ₗ [κ]; κ ⊑ₗ []] I +[vx ◁ₗ pctx_plug K (ShrBlocked lt α)]
      (skips 1 (!ᶜ{ty_mty i32t} (pe_addr (proj_place K K' vx)))%E)
      (λ v, +[v ◁ᵥ i32t; vx ◁ₗ pctx_plug K (ShrBlocked lt α)])
      (λ post '-[x], post -[uniq_bor_current (𝔄:=intₛ i32) (phd (pctx_get K x.1)); x]).
  Proof.
    intros K lt K'.
    have HS : Sized (structₛ ML [uniq_borₛ (intₛ i32); intₛ i32]) by vm_compute.
    eapply typed_instr_tr_eq.
    { eapply (type_read_proj_ushrblk_exact_instr (Sized0:=HS) _ _ _ vx K lt α β
        [PjField 0; PjDeref]);
        [| |done|solve_typing|apply lctx_lft_alive_static|apply _|solve_typing| |done].
      - apply (pj_field ML false +[] (uniq_ty κ i32t) +[i32t]); [apply pj_uniq, pj_nil|solve_field_sized].
      - intros [[[[[[l0 c] ξ] d] g] i] [n []]] ζm q y Hy. subst lt.
        apply prfn_sval_struct in Hy. destruct y as [[[[[[l1 c1] ξ1] d1] g1] i1] [n' []]].
        simpl in *. destruct Hy as ((-> & Hc & _) & _). by injection Hc as ->.
      - simpl. solve_typing. }
    intros post [x []] mask π Hp. by split.
  Qed.

  (** After [α], the field of the pointee of the unfolded box [*x], [x: Box<Box<(i32, i32)>>],
      shared at [α], is unblocked through the box node ([unblock_tctx_vplace_comp],
      [cunblk_own]). *)
  Lemma unblock_box_field α (p: path) :
    ∃ f, unblock_tctx E [α ⊑ₗ []] α
      +[p ◁ₗown{8} pctx_plug PHole (OwnPtrLty 8 (StructLty PL +[ShrBlocked (OfTy i32t) α; OfTy i32t]))]
      +[p ◁ₗown{8} pctx_plug PHole (OwnPtrLty 8 (StructLty PL +[OfTy i32t; OfTy i32t]))] f.
  Proof.
    eexists. apply (unblock_tctx_vplace_comp p α (POwn 8 PHole)
      (OwnPtrLty 8 (StructLty PL +[ShrBlocked (OfTy i32t) α; OfTy i32t]))
      (OwnPtrLty 8 (StructLty PL +[OfTy i32t; OfTy i32t]))); [|by left|apply unblock_tctx_nil].
    apply cunblk_own, cunblk_struct. constructor; [apply cunblk_shr; done|].
    constructor; [by apply cunblk_leaf|constructor].
  Qed.
End shrblk_relational.
