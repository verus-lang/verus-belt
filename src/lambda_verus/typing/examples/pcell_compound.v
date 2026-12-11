From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit uninit value_ctx own shr_bor uniq_util uniq_bor place_own place_shr place_share place_share_comp place_resolve place_write subtype pcell pcell_borrow.
From lrust.typing Require Import tyapply place_fat bytes_comb.
From lrust.lang Require Import lang notation new_delete.
Set Default Proof Using "Type".

(** * Sharing the pair of [PCell::new] as a whole while its permission is shared

As [pcell_example.v], but the permission field of the pair is shared first, at [β], and the
pair is then shared as a whole at [α ⊑ β] ([type_share_place_instr] with a compound hole,
[lty_shrok]; it becomes [ShrBlocked _ α]; two steps: one for the cell field and one for the
struct node).
The contents are borrowed through the fields of the result ([type_shr_ty_field_instr],
[type_pcell_borrow_instr]) and read. Ending [α] gives back the
pair ([unblock_tctx_vplace_comp]); ending [β] gives back the permission field; the pair is
folded and dropped. *)

Section pcell_compound.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).

  (*
  ```
  fn pcell_compound() -> i32 {
      let pair = PCell::new(17);
      let p = &pair.1;            // 'β
      let r = &pair;              // 'α
      let intref = r.0.borrow(Tracked(&r.1));
      *intref
  }
  ```
  *)
  Local Definition PPL := pcell_pair_layout (syn_mty (intₛ i32)).
  Local Definition PPl : syn_typel := [pcellₛ (syn_wlm (intₛ i32)); trackedₛ (pcellₛ (syn_wlm (intₛ i32)) * intₛ i32)%ST].
  Local Definition pairt := pcell_pair_ty i32t.
  Local Notation cellt := (pcell_ty (syn_wlm (intₛ i32))).
  Local Notation permt := (cell_points_to_ty i32t).

  Definition pcell_compound_b : expr := (
    let: "p" := (Alloc #4 #4) in
    let: "seventeen" := MLit (VInt 17) in
    "p" <-{MInt i32} "seventeen";;
    let: "pair" := PCellFromOwn ["p"] in
    Newlft;;                                                      (* β *)
    let: "pp" := &ˢ ("pair" +ₗ #(struct_off PPL PPl 1)) in      (* &pair.1, at β *)
    Newlft;;                                                      (* α *)
    let: "r" := (Skip;; Skip;; &ˢ "pair") in                      (* &pair, at α *)
    let: "pcell_ref" := ("r" +ₗ #(struct_off PPL PPl 0)) in      (* &r.0 *)
    let: "perm_ref" := ("r" +ₗ #(struct_off PPL PPl 1)) in       (* &r.1 *)
    let: "intref" := PCellBorrow ["pcell_ref"; "perm_ref"] in
    let: "x" := Load Na1Ord (MInt i32) "intref" in               (* *intref *)
    Endlft;;                                                      (* end α *)
    Endlft;;                                                      (* end β *)
    (#☠;; delete [ #4; #4; "pair"]);;
    jump: "return" ["x"])%E.

  Definition ret_z : predl_trans' [intₛ i32] (intₛ i32) := λ post '-[z], post z.

  Lemma pcell_compound_type ϝ (k: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 1, +[vhd v ◁ᵥ i32t] } ret_z]
        +[] (subst "return" k pcell_compound_b)
        (λ post '-[], λ mask π, post 17%Z mask π).
  Proof.
    rewrite /pcell_compound_b. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply (type_new_bytes 4 4); [lia|by exists 2%nat|]. iIntros (vp). simpl_subst.
      tyapply type_let.
      { apply (type_val_int_instr i32). apply (bool_decide_unpack _); by vm_compute. }
      { solve_typing. } { reflexivity. }
      iIntros (v17). simpl_subst.
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_trans; [apply tctx_incl_swap|]. eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_own_to_oplace. }
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vp v17 (POwn 4 PHole) (OfTy (↯{4} 4)) i32t);
          [by apply pctx_wty_strong|apply uninit_resolve|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl. { apply tctx_oplace_to_own. }
      tyapply type_let.
      { apply (type_pcell_from_own_instr 4 i32t). }
      { solve_typing. } { reflexivity. }
      iIntros (vpair). simpl_subst.
      tyapply (type_newlft []). iIntros (β).
      (* the pair as the place of its fields *)
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_trans; [apply tctx_own_to_oplace|].
        apply (tctx_unfold_oplace_struct _ _ vpair 4 PPL PHole +[cellt; permt]). }
      (* &pair.1, at β *)
      tyapply type_let.
      { eapply (type_share_place_instr _ _ _ vpair (POwn 4 (GPField PPL false +[OfTy cellt] PHole +[]))
          β (OfTy permt) permt (ShrBlocked (OfTy permt) β));
          [done|apply lty_sleaf_ofty; solve_typing|simpl; solve_typing..]. }
      { solve_typing. } { reflexivity. }
      iIntros (vpp). simpl_subst.
      tyapply (type_newlft [β]). iIntros (α).
      (* &pair, at α: the pair becomes shared-blocked at α *)
      tyapply typed_body_tctx_incl. { apply tctx_incl_swap. }
      tyapply type_let.
      { eapply (type_share_place_instr _ _ _ vpair (POwn 4 PHole) α
          (StructLty PPL +[OfTy cellt; ShrBlocked (OfTy permt) β]) (lty_fold (StructLty PPL +[OfTy cellt; ShrBlocked (OfTy permt) β]))
          (ShrBlocked (StructLty PPL +[OfTy cellt; ShrBlocked (OfTy permt) β]) α));
          [done| |simpl; solve_typing..].
        cbn [pctx_sleaf]. apply lty_sleaf_comp; [done|done|done|solve_typing|solve_lty_shrok]. }
      { solve_typing. }
      (* the transformer, without [β] (in [lty_size]) *)
      { rewrite /lty_size. reflexivity. }
      iIntros (vr). simpl_subst.
      tyapply typed_body_tctx_incl.
      { apply (copy_val_tctx_incl _ _ _ _ _ (Copy0:=shr_ty_copy α pairt)). }
      tyapply type_let.
      { apply (type_shr_ty_field_instr α PPL +[] cellt +[permt]). }
      { solve_typing. } { reflexivity. }
      iIntros (vpc). simpl_subst.
      tyapply type_let.
      { apply (type_shr_ty_field_instr α PPL +[cellt] permt +[]). }
      { solve_typing. } { reflexivity. }
      iIntros (vpt). simpl_subst.
      tyapply type_let.
      { apply (type_pcell_borrow_instr α i32t vpc vpt). solve_typing. }
      { solve_typing. } { reflexivity. }
      iIntros (vi). simpl_subst.
      tyapply type_let.
      { apply (type_load_shr_ty_copy_instr α i32t); [apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vx). simpl_subst.
      tyapply typed_body_tctx_incl. { apply tctx_incl_resolve_head. }
      (* end α: the pair is given back *)
      tyapply (type_endlft _ _ _ _ α).
      { solve_typing. }
      { apply unblock_tctx_cons_just.
        apply (unblock_tctx_vplace_comp _ α (POwn _ PHole)
          (ShrBlocked (StructLty PPL +[OfTy cellt; ShrBlocked (OfTy permt) β]) α)
          (StructLty PPL +[OfTy cellt; ShrBlocked (OfTy permt) β])).
        { apply cunblk_shr. solve_lty_shrin. }
        { by left. }
        apply unblock_tctx_cons_just. apply unblock_tctx_nil. }
      (* end β: the permission field is given back *)
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { apply unblock_tctx_cons_just.
        apply (unblock_tctx_oplace_shr _ _ β (GPField PPL false +[OfTy cellt] PHole +[]) permt).
        apply unblock_tctx_cons_just. apply unblock_tctx_nil. }
      (* fold the pair, and drop it *)
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_trans; [apply tctx_incl_swap|]. eapply (tctx_incl_frame_r +[_] +[_]).
        apply (tctx_fold_oplace_struct _ _ vpair 4 PPL PHole +[cellt; permt]). }
      tyapply type_seq.
      { apply (type_drop_oplace_instr _ _ _ vpair 4 4 (OfTy pairt) (const (const True)));
          [done|done|done|done|apply lty_resolve_just]. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_trans; [apply tctx_incl_swap|]. apply tctx_incl_resolve_head. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [] mask π Hspec. rewrite /trans_upper /trans_tail /ret_z /=.
    intros l _ _ g. split; [done|]. intros [x1 [x2 [x3 []]]] (<- & _ & _ & _). simpl.
    intros [a1 [a2 [a3 []]]] (<- & _ & _ & _) _. done.
  Qed.
End pcell_compound.
