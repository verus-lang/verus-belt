From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit value_ctx own shr_bor uniq_util uniq_bor place_own place_puniq place_resolve place_pshr place_res place_res_rslv place_res_ops place_read place_share. From lrust.typing Require Import tyapply.
From lrust.typing Require Import place_fat.
From lrust.lang Require Import lang notation new_delete.
Set Default Proof Using "Type".

(** * Three paths of the place rules through resolved places

- [read_res_leaf]: reading a resolved leaf [OfRes ty] directly ([lty_rleaf_res] of
  [type_read_place_instr]), without converting it back to [OfTy ty];
- [read_res_shr]: reading through a shared view inside the view of a resolved unique
  borrow (a [PShr] step below [PResUniq]);
- [share_res_box]: sharing below a resolved unique borrow inside an owned place
  ([type_share_place_instr] at [POwn n (PResUniq κ PHole)]). *)

Section untested_paths.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  (* [P]: a [repr(C)] struct of two [i32]. *)
  Local Definition Pl : syn_typel := [intₛ i32; intₛ i32].
  Local Definition PL := c_layout [MInt i32; MInt i32].
  Local Definition Pₛ := structₛ PL Pl.
  Local Definition Pt := struct_ty PL +[i32t; i32t].

  Definition ret_z : predl_trans' [intₛ i32] (intₛ i32) := λ post '-[a], post a.

  (*
  ```
  fn read_res_leaf(x: Box<(i32, i32)>) -> i32 {
      /* resolve *x */
      let a = ( *x).0;
      a                           // x is forgotten
  }
  ```
  The pointee of [x] is unfolded and resolved ([lty_res_struct] of two [lty_res_ofty]) to
  [StructLty PL +[OfRes i32; OfRes i32]]; its first leaf is read as it is
  ([lty_rleaf_res], [ResOwn i32]).
  *)
  Definition read_res_leaf : expr := (
    (Skip;; Skip;; Skip;; #☠);;                                         (* resolve *x *)
    let: "a" := !ᶜ{MInt i32} ("x" +ₗ #(struct_off PL Pl 0)) in   (* ( *x).0 *)
    jump: "return" ["a"])%E.

  Definition read_res_leaf_spec : predl_trans' [boxₛ Pₛ] (intₛ i32) :=
    λ post '-[(_, z)], post (phd z).

  Lemma read_res_leaf_type ϝ (k vx: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ i32t] } ret_z]
        +[vx ◁ᵥ own_ty (struct_size PL Pl) Pt]
        (subst "return" k (subst "x" vx read_res_leaf)) read_res_leaf_spec.
  Proof.
    rewrite /read_res_leaf. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_trans; [apply tctx_own_to_oplace|].
        apply (tctx_unfold_oplace_struct _ _ _ _ PL PHole +[i32t; i32t]). }
      (* resolve *x *)
      tyapply type_seq.
      { eapply (type_resolve_place_instr _ _ _ vx (POwn (struct_size PL Pl) PHole)
          (StructLty PL +[OfTy i32t; OfTy i32t]));
          [apply lty_res_struct;
            apply fields_res_cons; [apply lty_res_ofty; apply resolve_keep_just|];
            apply fields_res_cons; [apply lty_res_ofty; apply resolve_keep_just|];
            apply fields_res_nil|by intros []|solve_lty_wf_to|done]. }
      { solve_typing. } { reflexivity. }
      (* ( *x).0: a resolved leaf, read as it is *)
      tyapply type_let.
      { apply (type_read_place_instr _ _ _ vx
          (POwn (struct_size PL Pl) (PField PL +[] PHole +[OfRes i32t]))
          (OfRes i32t) i32t static); [by constructor|apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (va). simpl_subst.
      tyapply typed_body_tctx_incl. { apply (tctx_incl_resolve_lower +[_] +[_]). }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [[lx [z1 [z2 []]]] []] mask π. simpl.
    rewrite /trans_upper /trans_tail /ret_z /=. intros Hp _. exact Hp.
  Qed.

  Definition ret_shr : predl_trans' [at_locₛ Pₛ] (at_locₛ Pₛ) := λ post '-[r], post r.

  (*
  ```
  fn share_res_box<'a>(b: Box<&'a mut P>) -> &'a P {
      /* resolve *b */
      &**b                        // b is forgotten
  }
  ```
  [*b] is unfolded and resolved ([lty_res_uniq_leaf]) to [ResUniqLty (OfTy P) 'a], below
  the (unresolved) box; its referent is shared at ['a] ([type_share_place_instr] at
  [POwn n (PResUniq 'a PHole)], [pctx_vsleaf]), learning `fin( *b) == cur( *b)`.
  *)
  Definition share_res_box : expr := (
    ReBor;;                                                      (* unfold *b *)
    (Skip;; Skip;; #☠);;                                                (* resolve *b *)
    let: "r" := &ˢ (Load Na1Ord MPtr "b") in                     (* &**b *)
    jump: "return" ["r"])%E.

  Definition share_res_box_spec : predl_trans' [boxₛ (uniq_borₛ Pₛ)] (at_locₛ Pₛ) :=
    λ post '-[(_, m)], λ mask π, ∀ r: ~~ (at_locₛ Pₛ),
      r.2 = uniq_bor_current (𝔄:=Pₛ) m →
      uniq_bor_future (𝔄:=Pₛ) m π = vπ (uniq_bor_current (𝔄:=Pₛ) m) π →
      post r mask π.

  Lemma share_res_box_type ϝ α (k vb: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &shr{α} Pt] } ret_shr]
        +[vb ◁ᵥ own_ty PTR_SIZE (&uniq{α} Pt)]
        (subst "return" k (subst "b" vb share_res_box)) share_res_box_spec.
  Proof.
    rewrite /share_res_box. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl; [apply tctx_own_to_oplace|].
      (* unfold *b *)
      tyapply type_seq.
      { apply (type_unfold_oplace_uniq_instr _ _ _ vb PTR_SIZE PHole Pt α). solve_typing. }
      { solve_typing. } { reflexivity. }
      (* resolve *b *)
      tyapply type_seq.
      { eapply (type_resolve_place_instr _ _ _ vb (POwn PTR_SIZE PHole) (UniqLty (OfTy Pt) α));
          [apply lty_res_uniq_leaf; solve_typing|by intros []|
           solve_lty_wf_to|done]. }
      { solve_typing. } { reflexivity. }
      (* &**b, below the resolved borrow *)
      tyapply type_let.
      { eapply (type_share_place_instr _ _ _ vb (POwn PTR_SIZE (PResUniq α PHole)) α
          (OfTy Pt) Pt); [done|split; [constructor|done]|simpl; solve_typing..]. }
      { solve_typing. } { reflexivity. }
      iIntros (vr). simpl_subst.
      tyapply typed_body_tctx_incl. { apply (tctx_incl_resolve_lower +[_] +[_]). }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [[lb m] []] mask π. simpl.
    destruct m as [[[[[l [z1 [z2 []]]] ξi] d] g] idx]. simpl.
    intros Hspec. rewrite /trans_upper /trans_tail /ret_shr /=.
    intros Hres. apply Hspec; [done|]. by rewrite uniq_bor_future_eq.
  Qed.


  Definition ret_shr_z : predl_trans' [at_locₛ (intₛ i32)] (at_locₛ (intₛ i32)) :=
    λ post '-[r], post r.

  (*
  The same, with the borrow partially resolved (one leaf of its referent blocked), and a
  field of the referent shared:

  ```
  fn share_res_box_partial<'a>(b: Box<&'a mut P>) -> &'a i32 {
      let r = &mut ( **b).0;      // at a local lifetime
      /* resolve *b */            // ( **b).0 is blocked
      let s = &( **b).1;          // below the resolved borrow, at 'a
      s                           // r and b are forgotten
  }
  ```
  [*b] is resolved by [lty_res_uniq_cpd] to
  [ResUniqLty (StructLty PL +[UniqBlocked i32 γ; OfTy i32]) 'a]; the second field is shared at
  ['a] ([type_share_place_instr] at [POwn n (PResUniq 'a (PField PL +[UniqBlocked i32 γ] PHole
  +[]))]).
  *)
  Definition share_res_box_partial : expr := (
    ReBor;; ReBor;;                                              (* unfold *b, **b as a pair *)
    Newlft;;
    let: "r" := &ᵘ ((Load Na1Ord MPtr "b") +ₗ #(struct_off PL Pl 0)) in  (* &mut ( **b).0 *)
    (Skip;; Skip;; #☠);;                                                (* resolve *b *)
    let: "s" := &ˢ ((Load Na1Ord MPtr "b") +ₗ #(struct_off PL Pl 1)) in  (* &( **b).1 *)
    Endlft;;
    jump: "return" ["s"])%E.

  Definition share_res_box_partial_spec :
      predl_trans' [boxₛ (uniq_borₛ Pₛ)] (at_locₛ (intₛ i32)) :=
    λ post '-[(_, m)], λ mask π, ∀ s: ~~ (at_locₛ (intₛ i32)),
      s.2 = phd (ptl (uniq_bor_current (𝔄:=Pₛ) m)) → post s mask π.

  Lemma share_res_box_partial_type ϝ α (k vb: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &shr{α} i32t] } ret_shr_z]
        +[vb ◁ᵥ own_ty PTR_SIZE (&uniq{α} Pt)]
        (subst "return" k (subst "b" vb share_res_box_partial)) share_res_box_partial_spec.
  Proof.
    rewrite /share_res_box_partial. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl; [apply tctx_own_to_oplace|].
      (* unfold *b, **b as a pair *)
      tyapply type_seq.
      { apply (type_unfold_oplace_uniq_instr _ _ _ vb PTR_SIZE PHole Pt α). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_unfold_oplace_struct_instr _ _ _ vb PTR_SIZE PL (PUniq α PHole)
          +[i32t; i32t]). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply (type_newlft [α]). iIntros (γ).
      (* r = &mut ( **b).0, at γ *)
      tyapply type_let.
      { apply (type_borrow_place_instr _ _ _ vb
          (POwn PTR_SIZE (PUniq α (PField PL +[] PHole +[OfTy i32t]))) γ i32t);
          [done|simpl; solve_typing..]. }
      { solve_typing. } { reflexivity. }
      iIntros (vr). simpl_subst.
      (* resolve *b *)
      tyapply type_seq.
      { (* (the observation, stated without the local lifetime) *)
        eapply (type_resolve_place_instr _ _ _ vb (POwn PTR_SIZE PHole)
          (UniqLty (StructLty PL +[UniqBlocked i32t γ; OfTy i32t]) α) _ _
          (λ x ζm q π, (π (uniq_prvar (uniq_bor_current x) (uniq_bor_ξi x))).1 =
            prfn_den (lty_rfn (StructLty PL +[UniqBlocked i32t static; OfTy i32t])
              (uniq_bor_current x) ζm (false :: q)) π));
          [eapply lty_res_impl;
            [apply lty_res_uniq_cpd; [solve_typing|solve_typing|done|done]|done]|
           by intros []|solve_lty_wf_to|done]. }
      { solve_typing. } { reflexivity. }
      (* &( **b).1, below the resolved borrow *)
      tyapply type_let.
      { eapply typed_instr_tr_impl; [|eapply (type_share_place_instr _ _ _ vb
          (POwn PTR_SIZE (PResUniq α (PField PL +[UniqBlocked i32t γ] PHole +[]))) α
          (OfTy i32t) i32t); [done|split; [constructor|done]|simpl; solve_typing..]].
        (* (the transformer, stated without the local lifetime) *)
        instantiate (1 := λ post '-[x], post -[(pctx_vloc
          (POwn PTR_SIZE (PResUniq α (PField PL +[UniqBlocked i32t static] PHole +[])))
          (lty_size (OfTy i32t)) x.1,
          phd (ptl (uniq_bor_current (𝔄:=Pₛ) x.1.2))); x]).
        by intros post [x []] mask π. }
      { solve_typing. } { reflexivity. }
      iIntros (vs). simpl_subst.
      (* forget r and b, end γ *)
      tyapply typed_body_tctx_incl. { apply (tctx_incl_resolve_lower +[_] +[_; _]). }
      tyapply (type_endlft _ _ _ _ γ).
      { solve_typing. }
      { apply unblock_tctx_cons_just, unblock_tctx_nil. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [[lb m] []] mask π. simpl. intros Hspec.
    rewrite /trans_upper /trans_tail /ret_shr_z /=.
    intros m1 _ _ [s []] [<- _]. by apply Hspec.
  Qed.

  (*
  ```
  fn read_res_shr<'a, 'b>(x: Box<&'a mut &'b P>) -> i32 {
      /* resolve *x */
      let a = ( ***x).0;
      a                           // x is forgotten
  }
  ```
  `*x`, `**x` (as a shared view) and its referent `***x` (as a pair) are unfolded below the
  unique borrow; `*x`, whose referent is a shared place, is resolved ([lty_res_uniq_shr]);
  the first field of the referent of the shared reference is read in the view of the
  resolved borrow: the path [POwn n (PResUniq 'a (PShr 'b (PField PL +[] PHole +[i32])))],
  a [PShr] step below [PResUniq] ([wp_view_racc]).
  *)
  Definition read_res_shr : expr := (
    ReBor;; ReBor;; ReBor;;                   (* unfold *x, **x, ***x *)
    (Skip;; Skip;; #☠);;                                                (* resolve *x *)
    let: "a" := !ᶜ{MInt i32}
      (Load Na1Ord MPtr (Load Na1Ord MPtr "x") +ₗ #(struct_off PL Pl 0)) in  (* ( ***x).0 *)
    jump: "return" ["a"])%E.

  Definition read_res_shr_spec :
      predl_trans' [boxₛ (uniq_borₛ (at_locₛ Pₛ))] (intₛ i32) :=
    λ post '-[(_, m)], λ mask π,
      let c := uniq_bor_current (𝔄:=at_locₛ Pₛ) m in
      uniq_bor_future (𝔄:=at_locₛ Pₛ) m π = vπ c π →
      post (phd c.2) mask π.

  Lemma read_res_shr_type ϝ α β (k vx: val) :
    ⊢ typed_body [ϝ ⊑ₑ α; α ⊑ₑ β] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ i32t] } ret_z]
        +[vx ◁ᵥ own_ty PTR_SIZE (&uniq{α} (&shr{β} Pt))]
        (subst "return" k (subst "x" vx read_res_shr)) read_res_shr_spec.
  Proof.
    rewrite /read_res_shr. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl; [apply tctx_own_to_oplace|].
      (* unfold *x, **x, ***x *)
      tyapply type_seq.
      { apply (type_unfold_oplace_uniq_instr _ _ _ vx PTR_SIZE PHole (&shr{β} Pt) α).
        solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_unfold_oplace_shr_instr _ _ _ vx PTR_SIZE (PUniq α PHole) β Pt).
        solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_change_oplace_shr_instr _ _ _ vx PTR_SIZE (PUniq α PHole) β PHole
          (OfTy Pt) (StructLty PL +[OfTy i32t; OfTy i32t]));
          [solve_typing|done|done|by intros|solve_lty_wf_to]. }
      { solve_typing. } { reflexivity. }
      (* resolve *x *)
      tyapply type_seq.
      { eapply (type_resolve_place_instr _ _ _ vx (POwn PTR_SIZE PHole)
          (UniqLty (ShrLty (StructLty PL +[OfTy i32t; OfTy i32t]) β) α));
          [apply lty_res_uniq_shr; solve_typing|
           by intros []|solve_lty_wf_to|done]. }
      { solve_typing. } { reflexivity. }
      (* ( ***x).0: below a shared reference in the view of the resolved borrow *)
      tyapply type_let.
      { apply (type_read_place_instr _ _ _ vx
          (POwn PTR_SIZE (PResUniq α (PShr β (PField PL +[] PHole +[OfTy i32t]))))
          (OfTy i32t) i32t static); [split; [by split|done]|apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (va). simpl_subst.
      tyapply typed_body_tctx_incl. { apply (tctx_incl_resolve_lower +[_] +[_]). }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [[lx m] []] mask π. simpl.
    intros Hspec. rewrite /trans_upper /trans_tail /ret_z /=.
    intros Hres. apply Hspec.
    destruct m as [[[[[l [lp [p1 [p2 []]]]] ξi] d] g] idx]. simpl in *.
    rewrite uniq_bor_future_eq. exact Hres.
  Qed.

  (*
  ```
  fn read_res_uniq_shr<'a, 'b>(p: &'a mut &'b P) -> i32 {
      /* resolve p */
      let a = ( **p).0;
      a                           // p is forgotten
  }
  ```
  The same with a bare unique borrow (a place rooted at its value): `*p` is unfolded to a
  shared view and its referent `**p` to a pair; `p` is resolved at its root
  ([vroot_res_uniq_shr]) and `( **p).0` is read at
  [PResUniq 'a (PShr 'b (PField PL +[] PHole +[i32]))].
  *)
  Definition read_res_uniq_shr : expr := (
    Skip;;                                   (* p as a place *)
    ReBor;; ReBor;;                          (* unfold *p, **p *)
    (Skip;; #☠);;                            (* resolve p *)
    let: "a" := !ᶜ{MInt i32}
      (Load Na1Ord MPtr "p" +ₗ #(struct_off PL Pl 0)) in        (* ( **p).0 *)
    jump: "return" ["a"])%E.

  Definition read_res_uniq_shr_spec :
      predl_trans' [uniq_borₛ (at_locₛ Pₛ)] (intₛ i32) :=
    λ post '-[m], λ mask π,
      let c := uniq_bor_current (𝔄:=at_locₛ Pₛ) m in
      uniq_bor_future (𝔄:=at_locₛ Pₛ) m π = vπ c π →
      post (phd c.2) mask π.

  Lemma read_res_uniq_shr_type ϝ α β (k vp: val) :
    ⊢ typed_body [ϝ ⊑ₑ α; α ⊑ₑ β] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ i32t] } ret_z]
        +[vp ◁ᵥ &uniq{α} (&shr{β} Pt)]
        (subst "return" k (subst "p" vp read_res_uniq_shr)) read_res_uniq_shr_spec.
  Proof.
    rewrite /read_res_uniq_shr. simpl_subst.
    tyapply typed_body_impl; last first. {
      (* p as a place rooted at its value *)
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vp α (&shr{β} Pt)). }
      { solve_typing. } { reflexivity. }
      (* unfold *p, **p *)
      tyapply type_seq.
      { apply (type_unfold_vplace_shr_instr _ _ _ vp (PUniq α PHole) β Pt). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_change_vplace_shr_instr _ _ _ vp (PUniq α PHole) β PHole
          (OfTy Pt) (StructLty PL +[OfTy i32t; OfTy i32t]));
          [solve_typing|done|done|by intros|solve_lty_wf_to]. }
      { solve_typing. } { reflexivity. }
      (* resolve p at its root *)
      tyapply type_seq.
      { eapply (type_resolve_vroot_instr _ _ _ vp
          (UniqLty (ShrLty (StructLty PL +[OfTy i32t; OfTy i32t]) β) α));
          [apply vroot_res_uniq_shr; solve_typing|solve_lty_wf_to|done]. }
      { solve_typing. } { reflexivity. }
      (* ( **p).0: below a shared reference in the view of the resolved borrow *)
      tyapply type_let.
      { apply (type_read_place_instr _ _ _ vp
          (PResUniq α (PShr β (PField PL +[] PHole +[OfTy i32t])))
          (OfTy i32t) i32t static); [split; [by split|done]|apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (va). simpl_subst.
      tyapply typed_body_tctx_incl. { apply (tctx_incl_resolve_lower +[_] +[_]). }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [m []] mask π. simpl.
    intros Hspec. rewrite /trans_upper /trans_tail /ret_z /=.
    intros Hres. apply Hspec.
    destruct m as [[[[[l [lp [p1 [p2 []]]]] ξi] d] g] idx]. simpl in *.
    rewrite uniq_bor_future_eq. exact Hres.
  Qed.
End untested_paths.
