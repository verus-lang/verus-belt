From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.lang.lib Require Import new_delete.
From lrust.typing Require Import lft_contexts bytes_layout type_context programs value_ctx place_resolve gmb_cells freeable_util
  place_forget_gen.
From lrust.typing Require Export type own uninit uninit_lm uniq_drop function fn_ptr unit cont.
From lrust.typing Require Import tyapply.
From guarding Require Import guard tactics.
From lrust.lifetime Require Import lifetime_full.
Set Default Proof Using "Type".

(** * Boxes of uninitialized memory, and their drop functions

A box of the pointee type [ty] whose block has the size of [ty] ([box_ty ty],
[typing/uniq_drop.v]; for an unsized pointee the block has the size of the value, [own_blk]). A
box of uninitialized
memory of any layout metadata ([box_ty (uninit lm)]) is freed by
[type_delete_own_uninit_instr]: the size and the alignment of its block are MiniRust's
[ComputeSize] and [ComputeAlign] of the layout of [lm] at the metadata of the pointer
([box_size_expr], [box_align_expr]). [drop_box_fn lm] frees such
a box through a droppable borrow of it ([drop_box_fn_ty lm]). *)

(** ** Freeing a box of uninitialized memory *)

(** The size and the alignment of the pointee of a box of uninitialized memory of the layout
    metadata [lm], from the metadata of the pointer [e] (MiniRust's [ComputeSize] and
    [ComputeAlign], [ls_size_align_lm]; for the layout of a trait object, those in the vtable,
    which uninitialized memory owns), and its address. *)
(** (Notations, so that the closedness of a program that uses them is computed,
    [solve_closed].) *)
Notation box_size_expr lm e :=
  (UnOp (SizeOfOp (lm_strategy (proj1_sig lm))) (UnOp MetaOp e%E))%E.
Notation box_align_expr lm e :=
  (UnOp (AlignOfOp (lm_strategy (proj1_sig lm))) (UnOp MetaOp e%E))%E.
Notation box_addr_expr e := (UnOp ThinPtrOp e%E).

Lemma un_op_meta_ptr_value l pm : un_op_eval MetaOp (ptr_value l pm) = Some (pm_mval pm).
Proof. by destruct pm. Qed.
Lemma un_op_thin_ptr_value l pm : un_op_eval ThinPtrOp (ptr_value l pm) = Some (VPtr l).
Proof. by destruct pm. Qed.

Section uninit_box.
  Context `{!typeG Σ}.

  (** The block of a box of [box_ty ty] is the size of its value. *)
  Lemma own_blk_box_ty {𝔄} (ty: type 𝔄) x : own_blk (ty_bsize ty) ty x = ty_vsize ty x.
  Proof.
    rewrite /own_blk. destruct (syn_sized 𝔄) eqn:Hs; [|done].
    have ? : Sized 𝔄 by rewrite /Sized Hs. by rewrite ty_vsize_sized.
  Qed.

  (** Freeing a box of uninitialized memory of any layout metadata: the size and the alignment
      of the block are computed from the metadata of the pointer (for the layout of a trait
      object, from the vtable). *)
  Lemma type_delete_own_uninit_instr E L I (lm: wf_ulm) p :
    typed_instr E L I +[p ◁ᵥ box_ty (uninit lm)]
      (new_delete.delete [box_size_expr lm p; box_align_expr lm p; box_addr_expr p])%E
      (λ _, +[]) (λ post '-[_], post -[]).
  Proof.
    iIntros (tid post mask iκs [[[l bs0] m] []]) "_ _ _ _ _ _ L I [p _] Obs".
    wp_bind p. iApply (wp_val with "p"). iIntros (w d Hp Hw) "#⧖ Own".
    rewrite -ty_val_eq in Hw. apply syn_val_box_gen in Hw as (-> & Hl & Hn).
    cbn [fst snd] in Hn, Hp |- *.
    destruct d as [|d]; [done|]. iEval (rewrite /=) in "Own".
    iDestruct "Own" as "(Bytes & [Free [%Hvv _]] & >#Vtable)".
    iDestruct (vbytes_frz_own with "Bytes") as "Bytes".
    iDestruct (vbytes_own_uninit_bytes with "Bytes") as (bs) "(Hbs & %Hlen & %Hal)".
    have Hvr : ptr_valid_range l (mty_size (lm_vmty (`lm) (syn_pmeta m))).
    { rewrite /ty_vvalid in Hvv. destruct (syn_sized _); [done|apply Hvv]. }
    have Hv := lm_vmty_invalid_size _ _ _ Hvr.
    have Hk : lm_kind (`lm) = pm_kind (syn_pmeta m) by rewrite syn_kind_pmeta.
    have Hpow : is_pow2 (mty_align (ty_vmty (uninit lm) m)) by apply mty_align_pow2, ty_vmty_wf.
    iEval (rewrite (own_blk_box_ty (uninit lm)) own_al_vmty freeable_sz_full) in "Free".
    wp_bind (UnOp MetaOp _).
    eapply (tac_wp_pure []); [apply pure_un_op; [apply un_op_meta_ptr_value|done]|done|tc_solve|].
    simpl. iApply wp_value. wp_bind (UnOp (SizeOfOp _) _).
    (* The size and the alignment of the block: computed from the metadata, or read from the
       vtable. *)
    iAssert (□ ∀ (op: lay_strategy → un_op) (f: nat * nat → nat),
      ⌜(op = SizeOfOp ∧ f = fst) ∨ (op = AlignOfOp ∧ f = snd)⌝ -∗
      WP UnOp (op (lm_strategy (`lm))) (MLit (pm_mval (syn_pmeta m)))
      {{ v, ⌜v = MLitV (VInt (Z.of_nat (f (mty_size (lm_vmty (`lm) (syn_pmeta m)),
        mty_align (lm_vmty (`lm) (syn_pmeta m))))))⌝ }})%I as "#Wop".
    { iIntros "!>" (op f Hop). destruct (lm_hasdyn (`lm)) eqn:Hnd.
      - have Hwf := wf_ulm_wf lm. destruct lm as [lm0 Hwf0]. cbn [proj1_sig] in *.
        destruct lm0 as [| | |k|u]; try done.
        + (* a struct with a tail: its tail is not a trait object *)
          exfalso. cbn [lm_wf lm_hasdyn] in Hwf, Hnd. destruct Hwf as (_ & Hf & _).
          by rewrite Hnd orb_true_r in Hf.
        + destruct m as [vtable mt]. cbn [lm_strategy].
          rewrite /syn_vtable_own /= /vtable_own /=. iDestruct "Vtable" as "[(%Hwfm & %ps & Hvtable) _]".
          rewrite /= /vtable_mty (_ : mty_wfb mt = true); [|by apply Is_true_true_1, mty_wfb_correct].
          destruct Hop as [[-> ->]|[-> ->]].
          * iApply (wp_vtable_size with "Hvtable"). iIntros "!> _". iPureIntro. by destruct u.
          * iApply (wp_vtable_align with "Hvtable"). iIntros "!> _". iPureIntro. by destruct u.
      - have Hsz := ls_size_align_lm no_vtables _ _ Hk Hnd Hv.
        destruct Hop as [[-> ->]|[-> ->]].
        + eapply (tac_wp_pure []); [apply pure_un_op; [by rewrite /un_op_eval Hsz|done]|done|tc_solve|].
          simpl. by iApply wp_value.
        + eapply (tac_wp_pure []); [apply pure_un_op; [by rewrite /un_op_eval Hsz|done]|done|tc_solve|].
          simpl. iApply wp_value. by rewrite lm_vmty_align. }
    iApply (wp_wand with "[]"); [iApply ("Wop" $! SizeOfOp fst); iPureIntro; by left|]. iIntros (v) "->". simpl.
    wp_bind (UnOp (AlignOfOp _) _). wp_bind (UnOp MetaOp _). wp_bind p.
    iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->".
    eapply (tac_wp_pure []); [apply pure_un_op; [apply un_op_meta_ptr_value|done]|done|tc_solve|].
    simpl. iApply wp_value.
    iApply (wp_wand with "[]"); [iApply ("Wop" $! AlignOfOp snd); iPureIntro; by right|]. iIntros (v) "->". simpl.
    wp_bind (UnOp ThinPtrOp _). wp_bind p. iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->".
    eapply (tac_wp_pure []); [apply pure_un_op; [apply un_op_thin_ptr_value|done]|done|tc_solve|].
    simpl. iApply wp_value.
    iApply (wp_delete_bytes bs with "[Hbs Free]"); [solve_ndisj|by rewrite Hlen|exact Hpow|..].
    { iFrame "Hbs". rewrite Hlen. iDestruct "Free" as "[$|%Hz]"; iRight; iPureIntro; done. }
    iIntros "!> _". iExists -[]. iFrame "L I". iSplit; [done|]. done.
  Qed.
End uninit_box.

(** ** Types of drop functions

[drop_fn_ty ty]: the type of a drop function of [ty] that does not need the lifetimes of
[ty] to be alive (Rust's [#[may_dangle] T]): the only live lifetime is the lifetime [κ] of the
droppable borrow [&uniq_droppable{κ} ty] ([typing/uniq_drop.v]). [drop_fn_live_ty ty]: the
type of a drop function that may use them (the implied bounds give [κ ⊑ ty_lft ty]). Both do
not unwind. [drop_glue_dangle_fn_ty ty] and [drop_glue_fn_ty ty] are the same types of drop
functions that may unwind ([fn↯], [drop_unwind_spec]: a postcondition for each path); a drop
function that does not unwind has them ([drop_fn_ty_glue], [drop_fn_live_ty_glue]). *)
Section drop_fn_types.
  Context `{!typeG Σ}.

  Definition drop_spec {𝔄} : fn_spec [uniq_dropₛ 𝔄] unitₛ unitₛ :=
    λ _ post _ '-[_], λ mask π, post () mask π.

  Definition drop_fn_ty {𝔄} (ty: type 𝔄) : type (exec_funₛ unitₛ) :=
    (fn<κ>(live [κ]; ∅; &uniq_droppable{κ} ty) → ())%T drop_spec.

  Definition drop_fn_live_ty {𝔄} (ty: type 𝔄) : type (exec_funₛ unitₛ) :=
    (fn<κ>(∅; &uniq_droppable{κ} ty) → ())%T drop_spec.

  (** A dangling drop function is a drop function with the implied bounds. *)
  Lemma drop_fn_ty_live {𝔄} (ty: type 𝔄) E L :
    subtype E L (drop_fn_ty ty) (drop_fn_live_ty ty) idₛ.
  Proof.
    apply fn_subtype_E; [done|]. intros κ ϝ. rewrite /fp_E /tyl_outlives_E /=.
    apply elctx_sat_lft_incl; [|solve_typing]. apply lctx_lft_incl_external. set_solver.
  Qed.

  (** A pointer to a dangling drop function is a pointer to a drop function with the implied
      bounds ([fn_ptr_subtype]). *)
  Lemma drop_fn_ptr_live {𝔄} (ty: type 𝔄) E L :
    subtype E L (fn_ptr_ty (drop_fn_ty ty)) (fn_ptr_ty (drop_fn_live_ty ty)) idₛ.
  Proof. apply fn_ptr_subtype_id, drop_fn_ty_live. Qed.

  Definition drop_unwind_spec {𝔄} : fn_spec [uniq_dropₛ 𝔄] unitₛ unitₛ :=
    λ _ post post_u _, λ mask π, post () mask π ∧ post_u mask π.

  Definition drop_glue_fn_ty {𝔄} (ty: type 𝔄) : type (exec_funₛ unitₛ) :=
    (fn↯<κ>(∅; &uniq_droppable{κ} ty) → ())%T drop_unwind_spec.

  Definition drop_glue_dangle_fn_ty {𝔄} (ty: type 𝔄) : type (exec_funₛ unitₛ) :=
    (fn↯<κ>(live [κ]; ∅; &uniq_droppable{κ} ty) → ())%T drop_unwind_spec.

  Lemma drop_fn_ty_glue {𝔄} (ty: type 𝔄) E L :
    subtype E L (drop_fn_ty ty) (drop_glue_dangle_fn_ty ty) idₛ.
  Proof. apply fn_unwind_subtype. intros ?? post_u [? []] ??. rewrite /drop_unwind_spec /drop_spec. by intros [? _]. Qed.

  Lemma drop_fn_live_ty_glue {𝔄} (ty: type 𝔄) E L :
    subtype E L (drop_fn_live_ty ty) (drop_glue_fn_ty ty) idₛ.
  Proof. apply fn_unwind_subtype. intros ?? post_u [? []] ??. rewrite /drop_unwind_spec /drop_spec. by intros [? _]. Qed.

  Lemma typed_val_drop_glue_dangle {𝔄} (ty: type 𝔄) f a :
    typed_val f (drop_fn_ty ty) a → typed_val f (drop_glue_dangle_fn_ty ty) a.
  Proof. apply typed_val_fn_unwind. intros ?? post_u [? []] ??. rewrite /drop_unwind_spec /drop_spec. by intros [? _]. Qed.

  Lemma typed_val_drop_glue {𝔄} (ty: type 𝔄) f a :
    typed_val f (drop_fn_live_ty ty) a → typed_val f (drop_glue_fn_ty ty) a.
  Proof. apply typed_val_fn_unwind. intros ?? post_u [? []] ??. rewrite /drop_unwind_spec /drop_spec. by intros [? _]. Qed.
End drop_fn_types.

(** ** Drop functions of boxes

[drop_box_fn_ty lm]: the type of a function that drops a box of uninitialized memory of the
layout metadata [lm] through a droppable borrow of it ([&uniq_droppable{κ} (box_ty (uninit
lm))], [typing/uniq_drop.v]): the lender gets back the bytes of the box pointer, not
the box. It may unwind ([fn↯]). [drop_box_fn lm] moves the box out of the borrow and frees
it; it does not unwind ([drop_box_fn_nounwind_type]), so it has [drop_box_fn_ty lm]
([drop_box_fn_type]). *)
Section drop_box_fn.
  Context `{!typeG Σ}.

  Definition drop_box_spec (lm: wf_ulm) : fn_spec [uniq_dropₛ (boxₛ (uninit_lmₛ lm))] unitₛ unitₛ :=
    λ _ post post_u '-[_], λ mask π, post () mask π ∧ post_u mask π.

  Definition drop_box_fn_ty (lm: wf_ulm) : type (exec_funₛ unitₛ) :=
    (fn↯<κ>(∅; &uniq_droppable{κ} (box_ty (uninit lm))) → ())%T (drop_box_spec lm).

  Definition drop_box_fn (lm: wf_ulm) : val :=
    fn: ["b"] :=
      let: "bx" := Load Na1Ord (ty_mty (box_ty (uninit lm))) "b" in
      new_delete.delete [box_size_expr lm "bx"; box_align_expr lm "bx"; box_addr_expr "bx"];;
      let: "r" := MkTuple [] in
      return: ["r"].

  Lemma drop_box_fn_nounwind_type lm :
    typed_val (drop_box_fn lm) (drop_fn_live_ty (box_ty (uninit lm))) (drop_box_fn lm, ()).
  Proof.
    unfold drop_box_fn. unlock.
    opose proof (@type_fn _ _ _ [uniq_dropₛ (boxₛ (uninit_lmₛ lm))] unitₛ unitₛ false ()
      (λ κ, FP ∅ +[&uniq_droppable{κ} (box_ty (uninit lm))]%T ()%T AtomicClosed)
      drop_spec _ [BNamed "b"] _ _ _) as H.
    unlock in H. apply H. clear H.
    intros κ ϝ k ku wl. destruct wl as [vb []]. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_let.
      { apply (type_udrop_move_instr _ _ _ κ (box_ty (uninit lm)) vb); first [by left|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vbx). pe_simpl_subst.
      tyapply type_seq. { apply (type_delete_own_uninit_instr _ _ _ lm vbx). }
      { solve_typing. } { reflexivity. }
      tyapply type_let. { apply type_val_unit_instr. } { solve_typing. } { reflexivity. }
      iIntros (vr). simpl_subst.
      tyexact type_jump.
      { apply fn_cctx_ret. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [b []] mask π. simpl.
    rewrite /fn_spec_opt /trans_upper /trans_tail /tr_ret /drop_spec /=. auto.
  Qed.

  Lemma drop_box_fn_type lm : typed_val (drop_box_fn lm) (drop_box_fn_ty lm) (drop_box_fn lm, ()).
  Proof.
    eapply typed_val_fn_unwind; [|apply drop_box_fn_nounwind_type].
    intros ? post post_u [? []] ??. rewrite /drop_box_spec /drop_spec. by intros [? _].
  Qed.
End drop_box_fn.

(** ** Freeing a box and forgetting its pointee

[drop_box_forget_fn ty] frees a box of [ty] and forgets its pointee ([drop_box_forget_fn_type]):
the drop of [Box<T>] for a [T] without drop glue (e.g. [&'a i32]), with [T]'s lifetimes
dangling. *)
Section drop_fn.
  Context `{!typeG Σ}.

  Definition drop_box_forget_fn {𝔄} (ty: type 𝔄) : val :=
    fn: ["b"] :=
      let: "bx" := Load Na1Ord (ty_mty (box_ty ty)) "b" in
      (#☠;; new_delete.delete [ #(Z.of_nat (ty_bsize ty)); #(Z.of_nat (ty_align ty)); "bx"]);;
      let: "r" := MkTuple [] in
      return: ["r"].

  Lemma drop_box_forget_fn_type {𝔄} `{!Sized 𝔄} (ty: type 𝔄) :
    typed_val (drop_box_forget_fn ty) (drop_fn_ty (box_ty ty)) (drop_box_forget_fn ty, ()).
  Proof.
    unfold drop_box_forget_fn. unlock.
    opose proof (@type_fn _ _ _ [uniq_dropₛ (boxₛ 𝔄)] unitₛ unitₛ false ()
      (λ κ, FPlive ∅ [κ] +[&uniq_droppable{κ} (box_ty ty)]%T ()%T AtomicClosed)
      drop_spec _ [BNamed "b"] _ _ _) as H.
    unlock in H. apply H. clear H.
    intros κ ϝ k ku wl. destruct wl as [vb []]. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_let.
      { apply (type_udrop_move_instr _ _ _ κ (box_ty ty) vb); first [by left|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vbx). pe_simpl_subst.
      tyapply typed_body_tctx_incl. { apply tctx_own_to_oplace. }
      tyapply type_seq.
      { apply (type_drop_oplace_instr _ _ _ vbx (ty_bsize ty) _ (OfTy ty) (const (const True)));
          [|by rewrite /lty_size /ty_bsize -ty_mty_eq|done|
           by rewrite /lty_align /ty_align -ty_mty_eq|apply lty_resolve_just].
        have Hs : syn_sized 𝔄 = true by apply Is_true_eq_true, sized.
        by rewrite /lty_freeb /lty_sized /= Hs syn_vsized_sized'. }
      { solve_typing. } { reflexivity. }
      tyapply type_let. { apply type_val_unit_instr. } { solve_typing. } { reflexivity. }
      iIntros (vr). simpl_subst.
      tyexact type_jump.
      { apply fn_cctx_ret. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [b []] mask π. simpl.
    rewrite /fn_spec_opt /trans_upper /trans_tail /tr_ret /drop_spec /=. auto.
  Qed.
End drop_fn.

(** [drop_box_glue_fn ty fT]: the drop glue of a box of [ty] from a drop function [fT] of [ty]:
    it moves the box out of the droppable borrow, drops the pointee through a droppable borrow
    of it at a local lifetime ([fT]), and frees the box. It has the dangling type
    [drop_fn_ty (box_ty ty)] if [fT] has [drop_fn_ty ty] ([drop_box_glue_fn_type]), and
    [drop_fn_live_ty (box_ty ty)] if [fT] has [drop_fn_live_ty ty]
    ([drop_box_glue_fn_live_type]). *)
Section drop_box_glue.
  Context `{!typeG Σ}.

  Local Lemma lty_freeb_moved {𝔄} `{!Sized 𝔄} (ty: type 𝔄) : lty_freeb (Moved ty) = true.
  Proof.
    have Hs : syn_sized 𝔄 = true by apply Is_true_eq_true, sized.
    by rewrite /lty_freeb /lty_sized /= Hs.
  Qed.

  Definition drop_box_glue_fn {𝔄} (ty: type 𝔄) (fT: val) : val :=
    fn: ["b"] :=
      let: "bx" := Load Na1Ord (ty_mty (box_ty ty)) "b" in
      Newlft;;
      let: "p" := &ᵘ (pe_ptr ((PEVal "bx") .*{𝔄})) in
      let: "f" := fT in
      letcall: "u" := "f" ["p"] in
      Endlft;;
      (#☠;; new_delete.delete [ #(Z.of_nat (ty_bsize ty)); #(Z.of_nat (ty_align ty)); "bx"]);;
      return: ["u"].

  Lemma drop_box_glue_fn_type {𝔄} `{!Sized 𝔄} (ty: type 𝔄) fT tr :
    typed_val fT (drop_fn_ty ty) (fT, tr) →
    typed_val (drop_box_glue_fn ty fT) (drop_fn_ty (box_ty ty)) (drop_box_glue_fn ty fT, ()).
  Proof.
    intros HfT. unfold drop_box_glue_fn. unlock.
    opose proof (@type_fn _ _ _ [uniq_dropₛ (boxₛ 𝔄)] unitₛ unitₛ false ()
      (λ κ, FPlive ∅ [κ] +[&uniq_droppable{κ} (box_ty ty)]%T ()%T AtomicClosed)
      drop_spec _ [BNamed "b"] _ _ _) as H.
    unlock in H. apply H. clear H.
    intros κ ϝ k ku wl. destruct wl as [vb []]. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_let.
      { apply (type_udrop_move_instr _ _ _ κ (box_ty ty) vb); first [by left|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vbx). pe_simpl_subst.
      tyapply typed_body_tctx_incl. { apply tctx_own_to_oplace. }
      tyapply (type_newlft [ϝ]). iIntros (κ').
      tyapply type_let.
      { apply (type_borrow_droppable_place_instr _ _ _ vbx false (ty_bsize ty) PHole κ' ty). }
      { solve_typing. } { reflexivity. }
      iIntros (vp). simpl_subst.
      tyapply type_let. { apply HfT. } { solve_typing. } { reflexivity. }
      iIntros (vf). simpl_subst.
      iApply (type_letcall κ' (λ κ, FPlive ∅ [κ] +[&uniq_droppable{κ} ty]%T ()%T AtomicClosed)
        drop_spec vf [vp: expr]).
      { solve_typing. } { apply lctx_ictx_alive_nil. solve_typing. }
      { solve_typing. } { solve_typing. }
      iIntros (vu). simpl_subst.
      tyapply (type_endlft _ _ _ _ κ').
      { solve_typing. }
      { apply unblock_tctx_cons_just.
        apply (unblock_tctx_oplace_drop _ _ _ PHole ty). apply unblock_tctx_nil. }
      tyapply type_seq.
      { apply (type_drop_oplace_instr _ _ _ vbx (ty_bsize ty) _ (Moved ty) (const (const True)));
          [apply lty_freeb_moved|by rewrite /lty_size ty_bsize_eq|done|
           by rewrite /lty_align -(ty_align_eq ty)|apply lty_resolve_just]. }
      { solve_typing. } { reflexivity. }
      tyexact type_jump.
      { apply fn_cctx_ret. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [b []] mask π. simpl.
    rewrite /fn_spec_opt /trans_upper /trans_tail /tr_ret /drop_spec /=.
    intros Hp _ [[] [x' []]] _ _. done.
  Qed.

  Lemma drop_box_glue_fn_live_type {𝔄} `{!Sized 𝔄} (ty: type 𝔄) fT tr :
    typed_val fT (drop_fn_live_ty ty) (fT, tr) →
    typed_val (drop_box_glue_fn ty fT) (drop_fn_live_ty (box_ty ty)) (drop_box_glue_fn ty fT, ()).
  Proof.
    intros HfT. unfold drop_box_glue_fn. unlock.
    opose proof (@type_fn _ _ _ [uniq_dropₛ (boxₛ 𝔄)] unitₛ unitₛ false ()
      (λ κ, FP ∅ +[&uniq_droppable{κ} (box_ty ty)]%T ()%T AtomicClosed)
      drop_spec _ [BNamed "b"] _ _ _) as H.
    unlock in H. apply H. clear H.
    intros κ ϝ k ku wl. destruct wl as [vb []]. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_let.
      { apply (type_udrop_move_instr _ _ _ κ (box_ty ty) vb); first [by left|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vbx). pe_simpl_subst.
      tyapply typed_body_tctx_incl. { apply tctx_own_to_oplace. }
      tyapply (type_newlft [ϝ]). iIntros (κ').
      tyapply type_let.
      { apply (type_borrow_droppable_place_instr _ _ _ vbx false (ty_bsize ty) PHole κ' ty). }
      { solve_typing. } { reflexivity. }
      iIntros (vp). simpl_subst.
      tyapply type_let. { apply HfT. } { solve_typing. } { reflexivity. }
      iIntros (vf). simpl_subst.
      iApply (type_letcall κ' (λ κ, FP ∅ +[&uniq_droppable{κ} ty]%T ()%T AtomicClosed)
        drop_spec vf [vp: expr]).
      { solve_typing. } { apply lctx_ictx_alive_nil. solve_typing. }
      { solve_typing. }
      { intros ϝ0. rewrite /fp_E /tyl_E /tyl_outlives_E /=. rewrite ?app_nil_r.
        apply elctx_sat_app; [apply elctx_sat_app|].
        - apply elctx_sat_submseteq. do 2 apply submseteq_cons.
          by apply submseteq_inserts_r, submseteq_inserts_r.
        - apply (ty_outlives_E_elctx_sat _ _ ty κ' ϝ); [|solve_typing].
          do 2 apply submseteq_cons. by apply submseteq_inserts_l, submseteq_cons.
        - apply elctx_sat_lft_incl; [solve_typing|].
          apply (ty_outlives_E_elctx_sat _ _ ty ϝ0 ϝ); [|solve_typing].
          do 2 apply submseteq_cons. by apply submseteq_inserts_l, submseteq_cons. }
      iIntros (vu). simpl_subst.
      tyapply (type_endlft _ _ _ _ κ').
      { solve_typing. }
      { apply unblock_tctx_cons_just.
        apply (unblock_tctx_oplace_drop _ _ _ PHole ty). apply unblock_tctx_nil. }
      tyapply type_seq.
      { apply (type_drop_oplace_instr _ _ _ vbx (ty_bsize ty) _ (Moved ty) (const (const True)));
          [apply lty_freeb_moved|by rewrite /lty_size ty_bsize_eq|done|
           by rewrite /lty_align -(ty_align_eq ty)|apply lty_resolve_just]. }
      { solve_typing. } { reflexivity. }
      tyexact type_jump.
      { apply fn_cctx_ret. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [b []] mask π. simpl.
    rewrite /fn_spec_opt /trans_upper /trans_tail /tr_ret /drop_spec /=.
    intros Hp _ [[] [x' []]] _ _. done.
  Qed.
End drop_box_glue.
