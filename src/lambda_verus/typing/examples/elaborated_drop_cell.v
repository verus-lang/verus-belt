From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit uninit value_ctx own
  place_own drop_box elaborated_drop pcell.
From lrust.typing Require Import tyapply.
From lrust.lang Require Import lang notation new_delete.
Set Default Proof Using "Type".

(** * An elaborated drop with a cell ([typing/elaborated_drop.v])

```
struct C { c: PCell<i32>, b: Box<i32> }
```
[drop_C_type]: the drop of a local [C]. The field [c] is dropped by the drop glue of
[PCell<i32>], [drop_cell_fn], which does nothing: the droppable borrow of [c] is given up with
the cell in its body, and the unblock of [c] forgets the cell ([unblock_tctx_oplace_drop]).
[b] is an opened box: its [i32] pointee is dead, then the box is freed by [drop_box_fn]. *)

Section elaborated_drop_cell_examples.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Local Definition cellₛ := pcellₛ (syn_wlm (intₛ i32)).
  Local Definition cellt := pcell_ty (syn_wlm (intₛ i32)).
  Local Definition boxt := box_ty i32t.
  Local Definition CL := c_layout [syn_mty cellₛ; ptr_mty MKThin].
  Local Definition Ct := struct_ty CL +[cellt; boxt].

  Local Definition ret_u {𝔄} : predl_trans' [𝔄] unitₛ := λ post '-[_], post ().

  (** The drop glue of [PCell<i32>]: nothing to do. *)
  Definition drop_cell_fn : val :=
    fn: ["b"] :=
      let: "r" := MkTuple [] in
      return: ["r"].

  Lemma drop_cell_fn_type : typed_val drop_cell_fn (drop_fn_ty cellt) (drop_cell_fn, ()).
  Proof.
    unfold drop_cell_fn. unlock.
    opose proof (@type_fn _ _ _ [uniq_dropₛ cellₛ] unitₛ unitₛ false ()
      (λ κ, FPlive ∅ [κ] +[&uniq_droppable{κ} cellt]%T ()%T AtomicClosed)
      drop_spec _ [BNamed "b"] _ _ _) as H.
    unlock in H. apply H. clear H.
    intros κ ϝ k ku wl. destruct wl as [vb []]. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl. { apply tctx_incl_resolve_head. }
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

  Local Definition C_lt : lty (structₛ CL [cellₛ; boxₛ (intₛ i32)]) :=
    StructLty CL +[OfTy cellt; OwnPtrLty 4 (OfTy i32t)].
  Local Definition C_tree : edt (structₛ CL [cellₛ; boxₛ (intₛ i32)]) :=
    EOpenStruct (L:=CL) +[EStatic true drop_cell_fn;
      EOpenBox (drop_box_fn (syn_ulm (intₛ i32))) EDead].

  Lemma C_tree_ok E L : edt_ok E L C_tree C_lt.
  Proof.
    apply edt_ok_struct. repeat apply edt_oks_cons; [| |apply edt_oks_nil].
    - apply edt_ok_static_dangle; (apply typed_val_drop_glue_dangle, drop_cell_fn_type || apply _).
    - apply edt_ok_box; (done || apply drop_box_fn_type || by apply edt_ok_dead).
  Qed.

  Lemma drop_C_type ϝ n (kn ku vx: val) :
    let I := InvCtx [] ϝ AtomicClosed in
    let T' := λ _: vec val 0, +[vx ◁ₗown{n} Moved Ct] in
    ⊢ typed_body [] [ϝ ⊑ₗ []] I [kn ◁cont{[ϝ ⊑ₗ []], I, T'} ret_u; ku ◁cont{[ϝ ⊑ₗ []], I, T'} ret_u]
        +[vx ◁ₗown{n} C_lt] (elaborated_drop C_tree vx kn ku)
        (λ post '-[_], λ mask π, post () mask π).
  Proof.
    intros I T'. tyapply typed_body_impl; last first.
    { tyexact (type_elaborated_drop [] [ϝ ⊑ₗ []] [] ϝ _ vx n C_lt C_tree +[] kn ku ret_u ret_u).
      - solve_typing.
      - apply lctx_ictx_alive_nil. solve_typing.
      - apply C_tree_ok.
      - by apply elem_of_list_here.
      - intros _. by apply elem_of_list_further, elem_of_list_here. }
    intros post [x []] mask π Hπ y. by split.
  Qed.
End elaborated_drop_cell_examples.
