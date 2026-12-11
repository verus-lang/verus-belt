From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit value_ctx function struct union union_val
  own shr_bor uniq_bor uniq_util place_own place_puniq place_resolve place_read place_write place_share
  place_share_comp place_proj_base place_opened pcell place_union.
From lrust.typing Require Import tyapply place_fat.
From lrust.prophecy Require Import pbrel.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * Unions with cell fields: shares and borrows next to a cell, a cell moved out below a
    unique borrow ([typing/place_union.v], [design_docs/union-counting.md] §5.3, §5.8)

- [cell_next]: the union [CK { c: ManuallyDrop<PCell<i32>>, k: u32 }] in a box [u], laid out
  with [c] at [[0, 4)] and [k] at [[4, 8)] (so the cell field is apart from [k]): (U) at both
  fields, [x = &u.c] (a shared cell field) and the copy read [u.k] next to it; the end of [x];
  [u] folded back.
- [cell_nested]: the union [SB { s: S, b: u32 }] with [S { c: PCell<i32>, k: u32 }] in a box
  [u], laid out with [s] at [[0, 8)] and [b] at [[8, 12)] (a cell nested in the field [s]):
  [x = &u.s.c; y = &u.b; end y; z = &mut u.s.k; end x; end z]: (U), the struct [u.s] unfolded,
  shares of the cell part of [s] and of [b] at independent lifetimes, (I) of [b] at the node
  (the borrow of the plain part [u.s.k] of the cell-carrying field needs [b] invalid), the
  borrow, and the ends; [u.s] and [u] folded back.
- [open_cu] … [close_cu]: [u: &mut CU] for [union CU { a: ManuallyDrop<PCell<i32>>, b: u32 }]
  with only [a] valid, instruction by instruction: the referent is opened, (U) at [a], the cell
  is moved out of the union field below the unique borrow ([PctxMoveOk] by [PctxUExcl]: [b]
  has no place), written back, the union folded (F) and the referent closed. *)

Section union_counting_cells.
  Context `{!typeG Σ}.

  Notation u32t := (int_ty u32).
  Local Definition cellₛ := pcellₛ (syn_wlm (intₛ i32)).
  Local Definition cellt := pcell_ty (syn_wlm (intₛ i32)).

  Definition ret_box {𝔄} : predl_trans' [boxₛ 𝔄] (boxₛ 𝔄) := λ post '-[u], post u.

  (** ** A shared cell field next to a valid field *)

  Local Definition CKl : syn_typel := [cellₛ; intₛ u32].
  Local Definition CKL : union_layout := UnionL (0 :: 4 :: nil)%nat ((0, 8) :: nil)%nat 8 4.
  Local Definition CKₛ := unionₛ CKL CKl.
  Local Definition CKt := union_ty CKL +[cellt; u32t].

  Local Notation Fc o := (PUnionF CKL +[cellt; u32t] (+[None; o] : hlist (λ 𝔄, option (lty 𝔄)) CKl)
    0%fin (1%positive : ~~ cellₛ) PHole).
  Local Notation Fk o := (PUnionF CKL +[cellt; u32t] (+[o; None] : hlist (λ 𝔄, option (lty 𝔄)) CKl)
    1%fin (0%Z : ~~ (intₛ u32)) PHole).

  Local Lemma uapart_ck : uapart CKL CKl [true; true].
  Proof.
    intros i j. inv_fin i; [|intros i; inv_fin i; [intros _ _ _ Hc; by exfalso; apply Hc|intros i; inv_fin i]].
    inv_fin j; [by intros Hne|]. intros j. inv_fin j; [|intros j; inv_fin j].
    intros _ _ _ _. left. vm_compute. lia.
  Qed.

  (*
  ```
  fn cell_next(u: Box<CK>) -> Box<CK> {   // requires c and k valid
      let x = &u.c;                        // α
      let r = u.k;
      end x;
      u
  }
  ```
  *)
  Definition cell_next : expr := (
    (Skip;; Skip);;                                              (* u at c, k *)
    Newlft;;                                                     (* α *)
    let: "x" := &ˢ ("u" +ₗ #(union_off CKL CKl 0)) in          (* &u.c at α *)
    let: "r" := !ᶜ{MInt u32} ("u" +ₗ #(union_off CKL CKl 1)) in (* u.k *)
    Endlft;;                                                     (* end α *)
    (Skip;; Skip);;                                              (* fold u *)
    jump: "return" ["u"])%E.

  Lemma cell_next_type ϝ (k vu: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ own_ty 4 CKt] } ret_box]
        +[vu ◁ᵥ own_ty 4 CKt]
        (subst "return" k (subst "u" vu cell_next))
        (λ post '-[u], λ mask π, upat_p u.2.2 = [true; true] ∧ ∀ u', post u' mask π)%type.
  Proof.
    rewrite /cell_next. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl; [apply tctx_own_to_oplace|].
      (* (U) at c, k *)
      tyapply type_seq.
      { apply (type_unfold_oplace_union_instr (UL:=CKL) _ _ _ vu 4 PHole +[cellt; u32t] [true; true]);
          [apply uapart_ck|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply (type_newlft [ϝ]). iIntros (α).
      (* &u.c at α *)
      tyapply type_let.
      { apply (type_share_place_instr _ _ _ vu (POwn 4 (Fc (Some (OfTy u32t)))) α
          (OfTy cellt) cellt); [done|apply lty_sleaf_ofty; solve_typing|simpl; solve_typing..]. }
      { solve_typing. } { reflexivity. }
      iIntros (vx). simpl_subst.
      (* u.k, next to the shared cell field *)
      tyapply type_let.
      { eapply (typed_instr_tr_impl _ _ _ _ _ _ _ (λ (post: predl [intₛ u32; oplaceₛ CKₛ])
          '(-[x]: plist (~~) [oplaceₛ CKₛ]), post -[pctx_get (POwn 4 (Fk None)) x.1; x])); last first.
        { apply (type_read_place_instr _ _ _ vu (POwn 4 (Fk (Some (ShrBlocked (OfTy cellt) α))))
            (OfTy u32t) u32t static); [by constructor|apply _|solve_typing]. }
        done. }
      { solve_typing. } { reflexivity. }
      iIntros (vr). simpl_subst.
      (* end α *)
      tyapply (type_endlft _ _ _ _ α).
      { solve_typing. }
      { simpl. eapply unblock_tctx_impl; last first.
        { apply unblock_tctx_cons_just.
          eapply (unblock_tctx_oplace_shr vu 4 α (Fc (Some (OfTy u32t))) cellt).
          apply unblock_tctx_cons_just. apply unblock_tctx_nil. }
        intros π xl xl' H. exact H. }
      (* fold u *)
      tyapply type_seq.
      { apply (type_fold_oplace_union_instr (UL:=CKL) _ _ _ vu 4 PHole +[cellt; u32t]
          (+[Some cellt; Some u32t] : hlist (λ 𝔄, option (type 𝔄)) CKl)). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_oplace_to_own. }
      (* the read value and the dead shared reference are dropped *)
      tyapply typed_body_tctx_incl.
      { apply (tctx_incl_tail _ _ +[]). eapply tctx_incl_trans; apply tctx_incl_resolve_head. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [[lb u] []] mask π.
    rewrite /trans_upper /trans_tail /trans_lower /ret_box. cbn - [union_merge syn_val syn_fval syn_fbytes_ok].
    intros [Hpat Hp]. split; [done|].
    repeat (intros ? || case_match); apply Hp.
  Qed.

  (** ** A cell nested in a union field *)

  Local Definition Sl : syn_typel := [cellₛ; intₛ u32].
  Local Definition SL := c_layout (syn_mty <$> Sl).
  Local Definition Sₛ := structₛ SL Sl.
  Local Definition St := struct_ty SL +[cellt; u32t].
  Local Definition SBl : syn_typel := [Sₛ; intₛ u32].
  Local Definition SBL : union_layout := UnionL (0 :: 8 :: nil)%nat ((0, 12) :: nil)%nat 12 4.
  Local Definition SBₛ := unionₛ SBL SBl.
  Local Definition SBt := union_ty SBL +[St; u32t].

  (** The field [s] (index 0) of [u] with the sibling [o] (the place of [b]), and the field [b]
      (index 1) with the sibling [o] (the place of [s]). *)
  Local Notation Fs o K := (PUnionF SBL +[St; u32t] (+[None; o] : hlist (λ 𝔄, option (lty 𝔄)) SBl)
    0%fin (-[1%positive; 0%Z] : ~~ Sₛ) K).
  Local Notation Fb o := (PUnionF SBL +[St; u32t] (+[o; None] : hlist (λ 𝔄, option (lty 𝔄)) SBl)
    1%fin (0%Z : ~~ (intₛ u32)) PHole).
  (** The fields [s.c] and [s.k], with the sibling [o]. *)
  Local Notation F0 o := (PField SL +[] PHole +[o]).
  Local Notation F1 o := (PField SL +[o] PHole +[]).
  Local Notation Ps lt0 lt1 := (StructLty SL +[lt0; lt1]).

  Local Lemma uapart_sb : uapart SBL SBl [true; true].
  Proof.
    intros i j. inv_fin i; [|intros i; inv_fin i; [intros _ _ _ Hc; by exfalso; apply Hc|intros i; inv_fin i]].
    inv_fin j; [by intros Hne|]. intros j. inv_fin j; [|intros j; inv_fin j].
    intros _ _ _ _. left. vm_compute. lia.
  Qed.

  (*
  ```
  fn cell_nested(u: Box<SB>) -> Box<SB> {   // requires s and b valid
      let x = &u.s.c;                        // α
      { let y = &u.b; }                      // β ends
      let z = &mut u.s.k;                    // γ
      end x; end z;
      u
  }
  ```
  *)
  Definition cell_nested : expr := (
    (Skip;; Skip);;                                              (* u at s, b *)
    (Skip;; Skip);;                                              (* u.s at its fields *)
    Newlft;;                                                     (* γ *)
    Newlft;;                                                     (* α *)
    let: "x" := &ˢ (("u" +ₗ #(union_off SBL SBl 0)) +ₗ #(struct_off SL Sl 0)) in (* &u.s.c at α *)
    Newlft;;                                                     (* β *)
    let: "y" := &ˢ ("u" +ₗ #(union_off SBL SBl 1)) in          (* &u.b at β *)
    Endlft;;                                                     (* end β *)
    (Skip;; Skip);;                                              (* invalidate u.b *)
    let: "z" := &ᵘ (("u" +ₗ #(union_off SBL SBl 0)) +ₗ #(struct_off SL Sl 1)) in (* &mut u.s.k at γ *)
    Skip;;                                                       (* resolve z *)
    Endlft;;                                                     (* end α *)
    Endlft;;                                                     (* end γ *)
    (Skip;; Skip);;                                              (* fold u.s *)
    (Skip;; Skip);;                                              (* fold u *)
    jump: "return" ["u"])%E.

  Lemma cell_nested_type ϝ (k vu: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ own_ty 4 SBt] } ret_box]
        +[vu ◁ᵥ own_ty 4 SBt]
        (subst "return" k (subst "u" vu cell_nested))
        (λ post '-[u], λ mask π, upat_p u.2.2 = [true; true] ∧ ∀ u', post u' mask π)%type.
  Proof.
    rewrite /cell_nested. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl; [apply tctx_own_to_oplace|].
      (* (U) at s, b *)
      tyapply type_seq.
      { apply (type_unfold_oplace_union_instr (UL:=SBL) _ _ _ vu 4 PHole +[St; u32t] [true; true]);
          [apply uapart_sb|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* u.s at its fields *)
      tyapply type_seq.
      { apply (type_unfold_oplace_struct_instr _ _ _ vu 4 SL (Fs (Some (OfTy u32t)) PHole) +[cellt; u32t]).
        solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply (type_newlft [ϝ]). iIntros (γ).
      tyapply (type_newlft [ϝ]). iIntros (α).
      (* &u.s.c at α *)
      tyapply type_let.
      { apply (type_share_place_instr _ _ _ vu (POwn 4 (Fs (Some (OfTy u32t)) (F0 (OfTy u32t)))) α
          (OfTy cellt) cellt); [done|apply lty_sleaf_ofty; solve_typing|simpl; solve_typing..]. }
      { solve_typing. } { reflexivity. }
      iIntros (vx). simpl_subst.
      tyapply (type_newlft [ϝ]). iIntros (β).
      (* &u.b at β *)
      tyapply type_let.
      { eapply (typed_instr_tr_impl _ _ _ _ _ _ _ (λ (post: predl [at_locₛ (intₛ u32); oplaceₛ SBₛ])
          '(-[x]: plist (~~) [oplaceₛ SBₛ]), post -[(pctx_vloc (POwn 4 (Fb None))
          (lty_size (OfTy u32t)) x.1, pctx_get (POwn 4 (Fb None)) x.1); x])); last first.
        { apply (type_share_place_instr _ _ _ vu (POwn 4 (Fb (Some (Ps (ShrBlocked (OfTy cellt) α) (OfTy u32t))))) β
            (OfTy u32t) u32t); [done|apply lty_sleaf_ofty; solve_typing|simpl; solve_typing..]. }
        done. }
      { solve_typing. } { reflexivity. }
      iIntros (vy). simpl_subst.
      (* end β *)
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { simpl. eapply unblock_tctx_impl; last first.
        { apply unblock_tctx_cons_just.
          eapply (unblock_tctx_oplace_shr vu 4 β (Fb (Some (Ps (ShrBlocked (OfTy cellt) α) (OfTy u32t)))) u32t).
          apply unblock_tctx_cons_just. apply unblock_tctx_nil. }
        intros π xl xl' H. exact H. }
      (* (I) at u.b *)
      tyapply type_seq.
      { apply (type_union_invalidate_node_oplace_instr (UL:=SBL) _ _ _ vu 4 PHole +[St; u32t]
          (+[Some (Ps (ShrBlocked (OfTy cellt) α) (OfTy u32t)); Some (OfTy u32t)]) 1%fin);
          [done|done|apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* &mut u.s.k at γ *)
      tyapply type_let.
      { eapply (typed_instr_tr_impl _ _ _ _ _ _ _ (λ (post: predl [uniq_borₛ (intₛ u32); oplaceₛ SBₛ])
          '(-[x]: plist (~~) [oplaceₛ SBₛ]), λ mask π, ∀ m1: ~~ (uniq_borₛ (intₛ u32)),
          uniq_bor_current m1 = pctx_get (POwn 4 (Fs None (F1 (OfTy cellt)))) x.1 →
          post -[m1; (x.1, (pctx_vpath (POwn 4 (Fs None (F1 (OfTy cellt)))), uniq_bor_ξi m1) :: x.2)] mask π));
          last first.
        { apply (type_borrow_place_instr _ _ _ vu (POwn 4 (Fs None (F1 (ShrBlocked (OfTy cellt) α)))) γ u32t);
            [done|solve_typing|simpl; solve_typing..]. }
        done. }
      { solve_typing. } { reflexivity. }
      iIntros (vz). simpl_subst.
      tyapply type_seq.
      { apply (type_resolve_val_instr vz (&uniq{γ} u32t)). apply uniq_bor.uniq_resolve.
        solve_typing. }
      { solve_typing. } { reflexivity. }
      (* end α *)
      tyapply (type_endlft _ _ _ _ α).
      { solve_typing. }
      { simpl. eapply unblock_tctx_impl; last first.
        { eapply (unblock_tctx_oplace_shr vu 4 α (Fs None (F0 (UniqBlocked u32t γ))) cellt).
          apply unblock_tctx_cons_just. apply unblock_tctx_cons_just. apply unblock_tctx_nil. }
        intros π xl xl' H. exact H. }
      (* end γ *)
      tyapply (type_endlft _ _ _ _ γ).
      { solve_typing. }
      { simpl. eapply unblock_tctx_impl; last first.
        { apply (unblock_tctx_oplace_deep _ _ _ (Fs None (F1 (OfTy cellt))) u32t); [done|solve_typing|].
          apply unblock_tctx_cons_just. apply unblock_tctx_cons_just. apply unblock_tctx_nil. }
        intros π xl xl' H. exact H. }
      (* fold u.s, u *)
      tyapply type_seq.
      { apply (type_fold_oplace_struct_instr _ _ _ vu 4 SL (Fs None PHole) +[cellt; u32t]).
        solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_fold_oplace_union_instr (UL:=SBL) _ _ _ vu 4 PHole +[St; u32t]
          (+[Some St; None] : hlist (λ 𝔄, option (type 𝔄)) SBl)). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_oplace_to_own. }
      (* the dead shared references are dropped *)
      tyapply typed_body_tctx_incl.
      { apply (tctx_incl_tail _ _ +[]). eapply tctx_incl_trans; apply tctx_incl_resolve_head. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [[lb u] []] mask π.
    rewrite /trans_upper /trans_tail /trans_lower /ret_box. cbn - [union_merge syn_val syn_fval syn_fbytes_ok].
    intros [Hpat Hp]. split; [done|].
    repeat (intros ? || case_match); apply Hp.
  Qed.

  (** ** A cell moved out of a union field below a unique borrow, and written back *)

  Local Definition CUl : syn_typel := [cellₛ; intₛ u32].
  Local Definition CUL := c_union_layout (syn_mty <$> CUl).
  Local Definition CUₛ := unionₛ CUL CUl.
  Local Definition CUt := union_ty CUL +[cellt; u32t].

  Local Notation E := ([]: elctx).
  (** The local lifetime [κ] of the borrow, before and while the referent is open. *)
  Local Notation L0 κ := ([κ ⊑ₗ{0%nat} []]: llctx).
  Local Notation L1 κ := ([κ ⊑ₗ{1%nat} []]: llctx).
  Local Notation κl κ := ([(κ, [])]: list (lft * list lft)).
  Local Notation Unone := (+[None; None] : hlist (λ 𝔄, option (lty 𝔄)) CUl).

  (** The referent, the contents of the opened referent, and its field [a]. *)
  Local Notation Kw κ := (PUniq κ PHole).
  Local Notation Kw1 κ := (PUniq κ (POpened CUt κ (κl κ) PHole)).
  Local Notation Ka κ :=
    (PUniq κ (POpened CUt κ (κl κ) (PUnionF CUL +[cellt; u32t] Unone 0%fin (1%positive: ~~ cellₛ) PHole))).

  Lemma open_cu κ I p :
    typed_ctx_instr E (L0 κ) I +[p ◁ₗ pctx_plug (Kw κ) (OfTy CUt)] (Seq Skip Skip) (L1 κ) I
      (const +[p ◁ₗ pctx_plug (Kw κ) (OpenedLty (OfTy CUt) CUt κ (κl κ))]) (λ post '-[x], post -[x]).
  Proof.
    apply (type_open_vplace_instr _ _ _ _ p (Kw κ) (OfTy CUt) κ (κl κ)); [done|done| | | |].
    - eapply (lctx_lft_alive_count_local' _ _ _ _ 0 0); [done|apply lctx_lft_alive_count_nil|done|done].
    - simpl. solve_typing.
    - solve_typing.
    - solve_lty_wf_to.
  Qed.

  (** (U) at [a], the only valid field. *)
  Lemma unfold_cu κ I p :
    typed_instr E (L1 κ) I +[p ◁ₗ pctx_plug (Kw1 κ) (OfTy CUt)] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug (Kw1 κ) (UnionLty CUL +[cellt; u32t] (uleaves +[cellt; u32t] [true; false]))])
      (λ post '-[x], λ mask π, upat_p (pctx_get (Kw1 κ) x.1).2 = [true; false] ∧ post -[x] mask π).
  Proof.
    apply (type_unfold_vplace_union_instr _ _ _ p (Kw1 κ) +[cellt; u32t] [true; false]);
      [|solve_typing].
    apply (uapart_one CUL CUl _ 0%fin)=> j. inv_fin j; [done|].
    intros j. inv_fin j; [by intros [=]|]. intros j. inv_fin j.
  Qed.

  (** The cell is moved out of [a] ([PctxMoveOk] holds by [PctxUExcl]: [b] has no place). *)
  Lemma move_cu κ I p :
    typed_instr E (L1 κ) I +[p ◁ₗ pctx_plug (Ka κ) (OfTy cellt)] (!ᵐ{(ty_mty cellt)} (pctx_vexpr (Ka κ) p))
      (λ v, +[v ◁ᵥ cellt; p ◁ₗ pctx_plug (Ka κ) (Moved cellt)])
      (λ post '-[x], post -[pctx_get (Ka κ) x.1; x]).
  Proof. apply (type_move_place_instr _ _ _ p (Ka κ) cellt). Qed.

  (** The cell is written back into [a]. *)
  Lemma reinit_cu κ I p pb :
    typed_instr E (L1 κ) I +[p ◁ₗ pctx_plug (Ka κ) (Moved cellt); pb ◁ᵥ cellt]
      (pctx_vexpr (Ka κ) p <-{(ty_mty cellt)} pb)
      (λ _, +[p ◁ₗ pctx_plug (Ka κ) (OfTy cellt)])
      (λ post '-[x; b], λ mask π, True → ∀ fb, syn_sbytes b fb →
        post -[(pctx_bset (Ka κ) (pctx_set (Ka κ) x.1 b) 0 fb, x.2)] mask π).
  Proof.
    apply (type_write_place_instr _ _ _ p pb (Ka κ) (Moved cellt) cellt (Ka κ) (pctx_set (Ka κ))
      (λ _ _, True)); [by apply pctx_wty_moved|apply lty_wres_moved|solve_typing].
  Qed.

  (** (F): the union is folded back. *)
  Lemma fold_cu κ I p :
    typed_instr E (L1 κ) I
      +[p ◁ₗ pctx_plug (Kw1 κ) (UnionLty CUL +[cellt; u32t] (uleaves +[cellt; u32t] [true; false]))]
      (Seq Skip Skip) (const +[p ◁ₗ pctx_plug (Kw1 κ) (OfTy CUt)]) (λ post '-[x], post -[x]).
  Proof.
    apply (type_fold_vplace_union_instr (UL:=CUL) _ _ _ p (Kw1 κ) +[cellt; u32t]
      (+[Some cellt; None] : hlist (λ 𝔄, option (type 𝔄)) CUl)). solve_typing.
  Qed.

  Lemma close_cu κ I p :
    typed_ctx_instr E (L1 κ) I +[p ◁ₗ pctx_plug (Kw κ) (OpenedLty (OfTy CUt) CUt κ (κl κ))]
      (Seq Skip Skip) (L0 κ) I (const +[p ◁ₗ pctx_plug (Kw κ) (OfTy CUt)]) (λ post '-[x], post -[x]).
  Proof.
    apply (type_close_vplace_instr _ _ _ _ p (Kw κ) (OfTy CUt) CUt κ (κl κ)); [done|done|done| | |].
    - by eapply (llctx_release_cons _ _ 0); [|apply llctx_release_nil].
    - solve_typing.
    - solve_lty_wf_to.
  Qed.
End union_counting_cells.
