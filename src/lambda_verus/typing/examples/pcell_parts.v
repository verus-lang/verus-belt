From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit sum uninit value_ctx own shr_bor uniq_util uniq_bor place_own place_shr place_share place_resolve place_write place_sum subtype pcell pcell_borrow. From lrust.typing Require Import tyapply.
From lrust.typing Require Import place_deep.
From lrust.typing Require Import place_fat.
From lrust.lang Require Import lang notation new_delete.
Set Default Proof Using "Type".

(** * Values with cells built from parts

A cell moved out of its box is a value of [PCell<i32>] whose cell is in transit
([val_cells], [typing/gmb_cells.v]). It is a part of a struct built with [MkTuple]
([type_mk_struct_val_instr]) and of a variant built with [MkVariant]
([type_mk_variant_val_instr]): the cells in transit of the whole value are those of its
parts. The whole value is stored into a box, and the cell is used: moved out of the pair
and destroyed ([PCell::into_inner]), or borrowed through the payload of the variant
([PCell::borrow]). *)

Section pcell_parts.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Local Definition cellt := pcell_ty (syn_wlm (intₛ i32)).
  (* [C]: a [repr(C)] struct of an [i32] and a [PCell<i32>]. *)
  Local Definition Cl : syn_typel := [intₛ i32; pcellₛ (syn_wlm (intₛ i32))].
  Local Definition CL := c_layout [MInt i32; syn_mty (pcellₛ (syn_wlm (intₛ i32)))].
  Local Definition pairₛ := structₛ CL Cl.
  Local Definition Ct := struct_ty CL +[i32t; cellt].

  (*
  ```
  fn pcell_pair() -> i32 {
      let (c, Tracked(perm)) = PCell::new(17);  // c: Box<PCell<i32>>
      let v = *c;                                // move the cell out of c
      let pair = (5, v);                         // a pair built from parts
      let r: Box<(i32, PCell<i32>)> = Box::new(pair);
      let mut s: Box<PCell<i32>> = Box::new_uninit();
      *s = r.1;                                  // move the cell out of the pair
      *s.into_inner(Tracked(perm))
  }
  ```
  *)
  Definition pcell_pair : expr := (
    let: "c" := (Alloc #4 #4) in
    let: "seventeen" := MLit (VInt 17) in
    "c" <-{MInt i32} "seventeen";;
    let: "perm" := PCellNew ["c"] in                            (* c: a cell *)
    let: "v" := !ᵐ{MInt i32} "c" in                     (* move *c out *)
    (#☠;; delete [ #4; #4; "c"]);;                            (* drop c (moved out) *)
    let: "five" := MLit (VInt 5) in
    let: "pair" := MkTuple ["five"; "v"] in                     (* (5, v) *)
    let: "r" := (Alloc #8 #4) in
    "r" <-{syn_mty pairₛ} "pair";;                        (* *r = pair *)
    let: "s" := (Alloc #4 #4) in
    let: "w" := !ᵐ{MInt i32} ("r" +ₗ #(struct_off CL Cl 1)) in  (* move r.1 out *)
    "s" <-{MInt i32} "w";;                                (* *s = w *)
    ((#☠;; (#☠;; #☠));; delete [ #8; #4; "r"]);;               (* drop r *)
    let: "b" := PCellIntoInner ["s"; "perm"] in                 (* s.into_inner(perm) *)
    let: "x" := Load Na1Ord (MInt i32) "b" in           (* *b *)
    (#☠;; delete [ #4; #4; "b"]);;                            (* drop b *)
    jump: "return" ["x"])%E.

  Definition ret_z : predl_trans' [intₛ i32] (intₛ i32) := λ post '-[z], post z.

  Lemma pcell_pair_type ϝ (k: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 1, +[vhd v ◁ᵥ i32t] } ret_z]
        +[] (subst "return" k pcell_pair)
        (λ post '-[], λ mask π, post 17%Z mask π).
  Proof.
    rewrite /pcell_pair. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply (type_new_bytes 4 4); [lia|by exists 2%nat|]. iIntros (vc). simpl_subst.
      tyapply type_let.
      { apply (type_val_int_instr i32). apply (bool_decide_unpack _); by vm_compute. }
      { solve_typing. } { reflexivity. }
      iIntros (v17). simpl_subst.
      (* *c = 17 *)
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_trans; [apply tctx_incl_swap|]. eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_own_to_oplace. }
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vc v17 (POwn 4 PHole) (OfTy (↯{4} 4)) i32t);
          [by apply pctx_wty_strong|apply uninit_resolve|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl. { apply tctx_oplace_to_own. }
      (* PCell::new *)
      tyapply type_let.
      { apply (type_pcell_new_instr 4 i32t). }
      { solve_typing. } { reflexivity. }
      iIntros (vperm). simpl_subst.
      (* move *c out: the cell is in transit *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_own_to_oplace. }
      tyapply type_let.
      { apply (type_move_place_instr _ _ _ vc (POwn 4 PHole) cellt). }
      { solve_typing. } { reflexivity. }
      iIntros (vv). simpl_subst.
      (* drop c *)
      tyapply type_seq.
      { apply (type_drop_oplace_instr _ _ _ vc 4 4 (Moved cellt) (const (const True)));
          [done|done|done|done|apply lty_resolve_just]. }
      { solve_typing. } { reflexivity. }
      (* (5, v) *)
      tyapply type_let.
      { apply (type_val_int_instr i32). apply (bool_decide_unpack _); by vm_compute. }
      { solve_typing. } { reflexivity. }
      iIntros (v5). simpl_subst.
      tyapply type_let.
      { by apply (type_mk_struct_val_instr CL +[i32t; cellt] -[(v5: path); (vv: path)]). }
      { solve_typing. } { reflexivity. }
      iIntros (vpair). simpl_subst.
      (* r: a box, uninitialized; *r = pair *)
      tyapply (type_new_bytes 8 4); [lia|by exists 2%nat|]. iIntros (vr). simpl_subst.
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_own_to_oplace. }
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vr vpair (POwn 8 PHole) (OfTy (↯{4} 8)) Ct);
          [by apply pctx_wty_strong|apply uninit_resolve|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* s: a box, uninitialized; move r.1 into it *)
      tyapply (type_new_bytes 4 4); [lia|by exists 2%nat|]. iIntros (vs). simpl_subst.
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_]). eapply (tctx_incl_frame_r +[_] +[_]).
        apply (tctx_unfold_oplace_struct _ _ _ _ CL PHole +[i32t; cellt]). }
      tyapply type_let.
      { apply (type_move_place_instr _ _ _ vr (POwn 8 (PField CL +[OfTy i32t] PHole +[])) cellt). }
      { solve_typing. } { reflexivity. }
      iIntros (vw). simpl_subst.
      (* *s = w *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_; _]). eapply (tctx_incl_frame_r +[_] +[_]).
        apply tctx_own_to_oplace. }
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vs vw (POwn 4 PHole) (OfTy (↯{4} 4)) cellt);
          [by apply pctx_wty_strong|apply uninit_resolve|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* drop r *)
      tyapply type_seq.
      { apply (type_drop_oplace_instr _ _ _ vr 8 8 (StructLty CL +[OfTy i32t; Moved cellt])
          (const (const True))); [done|done|done|done|apply lty_resolve_just]. }
      { solve_typing. } { reflexivity. }
      (* s.into_inner(perm) *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_oplace_to_own. }
      tyapply type_let.
      { apply (type_pcell_into_inner_instr 4 i32t vs vperm). }
      { solve_typing. } { reflexivity. }
      iIntros (vb). simpl_subst.
      (* *b *)
      tyapply type_let.
      { apply (type_load_own_ty_copy_instr 4 i32t vb). apply _. }
      { solve_typing. } { reflexivity. }
      iIntros (vx). simpl_subst.
      (* drop b *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_own_to_oplace. }
      tyapply type_seq.
      { apply (type_drop_oplace_instr _ _ _ vb 4 4 (OfTy i32t) (const (const True)));
          [done|done|done|done|apply lty_resolve_just]. }
      { solve_typing. } { reflexivity. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [] mask π Hspec. rewrite /trans_upper /trans_tail /ret_z /=.
    intros. rewrite /trans_lower /=. intros. split; [done|]. auto.
  Qed.

  (* [D]: a [repr(C)] struct of a [PCell<i32>] and its permission. *)
  Local Definition Dl : syn_typel := [pcellₛ (syn_wlm (intₛ i32)); trackedₛ (pcellₛ (syn_wlm (intₛ i32)) * intₛ i32)%ST].
  Local Definition DL := c_layout [syn_mty (pcellₛ (syn_wlm (intₛ i32)));
    syn_mty (trackedₛ (pcellₛ (syn_wlm (intₛ i32)) * intₛ i32))].
  Local Definition pairt := struct_ty DL +[pcell_ty (syn_wlm (intₛ i32)); cell_points_to_ty i32t].
  Local Definition pair'ₛ := structₛ DL Dl.
  (* [Option<D>], at the tagged layout. *)
  Local Definition Ol : syn_typel := [unitₛ; pair'ₛ].
  Local Definition OL := tagged_layout [zst_mty; syn_mty pair'ₛ].
  Local Definition optt := (enum_ty OL +[(); pairt])%T.
  Local Definition optₛ := (enumₛ OL Ol)%ST.

  (** A branch that the specification rules out. *)
  Local Lemma typed_body_false {𝔄l 𝔅} E L I (C: cctx 𝔅) (T: tctx 𝔄l) e :
    ⊢ typed_body E L I C T e (λ _ _ _ _, False%type).
  Proof.
    iIntros (?????) "_ _ _ #PROPH _ _ _ _ _ _ Obs".
    iMod (proph_obs_false with "PROPH Obs") as "[]"; [solve_ndisj|by intros ??].
  Qed.

  (*
  ```
  fn pcell_variant() -> i32 {
      let (c, Tracked(perm)) = PCell::new(17);  // c: Box<PCell<i32>>
      let cp = ( *c, perm);                      // the cell, moved out of c, with its permission
      let o: Box<Option<(PCell<i32>, PointsTo<i32>)>> = Box::new(Some(cp));
      match &*o {
          None => unreachable!(),
          Some(r) => *r.0.borrow(Tracked(&r.1)),
      }
  }
  ```
  *)
  Definition pcell_variant : expr := (
    let: "c" := (Alloc #4 #4) in
    let: "seventeen" := MLit (VInt 17) in
    "c" <-{MInt i32} "seventeen";;
    let: "perm" := PCellNew ["c"] in                            (* c: a cell *)
    let: "v" := !ᵐ{MInt i32} "c" in                     (* move *c out *)
    (#☠;; delete [ #4; #4; "c"]);;                            (* drop c (moved out) *)
    let: "cp" := MkTuple ["v"; "perm"] in                       (* (v, perm) *)
    let: "opt" := MkVariant 1 "cp" in                           (* Some(cp) *)
    let: "o" := (Alloc #8 #4) in
    "o" <-{syn_mty optₛ} "opt";;                          (* *o = opt *)
    case: (GetDiscr (syn_mty optₛ) "o") of
    [ jump: "return" ["o"];                                     (* None: unreachable *)
      Newlft;;                                                  (* Some(r) *)
      let: "r" := &ˢ ("o" +ₗ #(enum_off OL Ol 1)) in      (* r: &(PCell, PointsTo) *)
      let: "pcell_ref" := ("r" +ₗ #(struct_off DL Dl 0)) in   (* &r.0 *)
      let: "perm_ref" := ("r" +ₗ #(struct_off DL Dl 1)) in    (* &r.1 *)
      let: "intref" := PCellBorrow ["pcell_ref"; "perm_ref"] in
      let: "x" := Load Na1Ord (MInt i32) "intref" in     (* *intref *)
      Endlft;;
      (#☠;; delete [ #8; #4; "o"]);;                          (* drop o *)
      jump: "return" ["x"]])%E.

  Lemma pcell_variant_type ϝ (k: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 1, +[vhd v ◁ᵥ i32t] } ret_z]
        +[] (subst "return" k pcell_variant)
        (λ post '-[], λ mask π, post 17%Z mask π).
  Proof.
    rewrite /pcell_variant. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply (type_new_bytes 4 4); [lia|by exists 2%nat|]. iIntros (vc). simpl_subst.
      tyapply type_let.
      { apply (type_val_int_instr i32). apply (bool_decide_unpack _); by vm_compute. }
      { solve_typing. } { reflexivity. }
      iIntros (v17). simpl_subst.
      (* *c = 17 *)
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_trans; [apply tctx_incl_swap|]. eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_own_to_oplace. }
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vc v17 (POwn 4 PHole) (OfTy (↯{4} 4)) i32t);
          [by apply pctx_wty_strong|apply uninit_resolve|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl. { apply tctx_oplace_to_own. }
      (* PCell::new *)
      tyapply type_let.
      { apply (type_pcell_new_instr 4 i32t). }
      { solve_typing. } { reflexivity. }
      iIntros (vperm). simpl_subst.
      (* move *c out: the cell is in transit *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_own_to_oplace. }
      tyapply type_let.
      { apply (type_move_place_instr _ _ _ vc (POwn 4 PHole) cellt). }
      { solve_typing. } { reflexivity. }
      iIntros (vv). simpl_subst.
      (* drop c *)
      tyapply type_seq.
      { apply (type_drop_oplace_instr _ _ _ vc 4 4 (Moved cellt) (const (const True)));
          [done|done|done|done|apply lty_resolve_just]. }
      { solve_typing. } { reflexivity. }
      (* Some((v, perm)) *)
      tyapply type_let.
      { by apply (type_mk_struct_val_instr DL +[cellt; cell_points_to_ty i32t] -[(vv: path); (vperm: path)]). }
      { solve_typing. } { reflexivity. }
      iIntros (vcp). simpl_subst.
      tyapply type_let.
      { apply (type_mk_variant_val_instr (EL:=OL) +[(); pairt]%T 1%fin). done. }
      { solve_typing. } { reflexivity. }
      iIntros (vopt). simpl_subst.
      (* o: a box, uninitialized; *o = opt *)
      tyapply (type_new_bytes 8 4); [lia|by exists 2%nat|]. iIntros (vo). simpl_subst.
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_own_to_oplace. }
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vo vopt (POwn 8 PHole) (OfTy (↯{4} 8)) optt);
          [by apply pctx_wty_strong|apply uninit_resolve|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* match *o *)
      iApply (type_case_vplace_deep _ _ _ _ vo (POwn 8 PHole) +[(); pairt]%T _ _ _
        -[λ _ _ _ _, False%type; _]); [simpl; solve_typing|].
      iSplitL; [iApply typed_body_false|iSplitL; [|done]]. simpl.
      (* Some(r): share the payload *)
      tyapply (type_newlft []). iIntros (κ).
      tyapply type_let.
      { eapply (type_share_place_instr _ _ _ vo
          (POwn 8 (PSum OL +[(); pairt]%T 1%fin -[1%positive; (1%positive, 0%Z)] PHole)) κ (OfTy pairt) pairt);
          [done|apply lty_sleaf_ofty; solve_typing|simpl; solve_typing..]. }
      { solve_typing. } { reflexivity. }
      iIntros (vr). simpl_subst.
      tyapply typed_body_tctx_incl.
      { apply (copy_val_tctx_incl _ _ _ _ _ (Copy0:=shr_ty_copy κ pairt)). }
      tyapply type_let.
      { apply (type_shr_ty_field_instr κ DL +[] (pcell_ty (syn_wlm (intₛ i32)))
          +[cell_points_to_ty i32t]). }
      { solve_typing. } { reflexivity. }
      iIntros (vpc). simpl_subst.
      tyapply type_let.
      { apply (type_shr_ty_field_instr κ DL +[pcell_ty (syn_wlm (intₛ i32))]
          (cell_points_to_ty i32t) +[]). }
      { solve_typing. } { reflexivity. }
      iIntros (vpt). simpl_subst.
      (* borrow the contents, and read them *)
      tyapply type_let.
      { apply (type_pcell_borrow_instr κ i32t vpc vpt). solve_typing. }
      { solve_typing. } { reflexivity. }
      iIntros (vi). simpl_subst.
      tyapply type_let.
      { apply (type_load_shr_ty_copy_instr κ i32t); [apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vx). simpl_subst.
      tyapply typed_body_tctx_incl. { apply tctx_incl_resolve_head. }
      (* end κ: unblock the payload; drop o *)
      tyapply (type_endlft _ _ _ _ κ).
      { solve_typing. }
      { apply unblock_tctx_cons_just.
        apply (unblock_tctx_oplace_shr _ _ _ (PSum OL +[(); pairt]%T 1%fin -[1%positive; (1%positive, 0%Z)] PHole) pairt).
        apply unblock_tctx_nil. }
      tyapply type_seq.
      { apply (type_drop_oplace_instr _ _ _ vo 8 8 (SumLty OL +[(); pairt]%T 1%fin (OfTy pairt))
          (const (const True))); [done|done|done|done|apply lty_resolve_just]. }
      { solve_typing. } { reflexivity. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [] mask π Hspec. rewrite /trans_upper /trans_tail /ret_z /=.
    intros. rewrite /trans_lower /=. intros. split; [done|]. intros [x' [y' []]] [<- _] _. done.
  Qed.
End pcell_parts.
