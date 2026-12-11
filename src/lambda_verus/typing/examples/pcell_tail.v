From iris.proofmode Require Import proofmode.
From lrust.typing Require Import unsize unsize_uniq.
From lrust.typing Require Export type programs cont int unit value_ctx shr_bor slice tstruct
  pcell pcell_borrow vplace place_pshr place_share.
From lrust.typing Require Import tyapply uniq_util.
From lrust.typing Require Import place_fat.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * [PCell<S>] for a struct [S] with an unsized tail

[struct S { head: i32, data: [i32] }] ([S_ty]), unsized through its tail: the unified rules
of [PCell] ([typing/pcell.v], §15 of [design_docs/layout-meta-and-slices.md]) apply to it as
to every [T: ?Sized]; the id of the cell encodes the length of the tail ([cell_id]).
- [roundtrip_type]: a box of [S<[i32; 3]>] is unsized to a box of [S], made into a box of a
  cell and its permission ([type_pcell_new_instr]), and back ([type_pcell_into_inner_instr]).
- [head_type]: [c.borrow(perm).head] for [c: &PCell<S>] and [perm: &PointsTo<S>]
  ([type_pcell_borrow_instr]); the referent of [&S] is viewed as the struct place of its field
  and of the slice place of its tail ([tctx_change_vplace_shr]), and [&s.head] is a shared
  borrow below the shared reference ([type_share_place_instr] at [Khead]). *)

Section pcell_tail_example.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).

  Definition S_head : struct_layout := c_hlayout [MInt i32].
  Local Definition Sₛ := tstructₛ S_head ([intₛ i32] ++ [sliceₛ (intₛ i32)]).
  Definition S_ty : type Sₛ := tstruct_ty S_head (+[i32t] h++ +[slice_ty i32t]).
  Definition S3_ty : type (tstructₛ S_head ([intₛ i32] ++ [arrayₛ 3 (intₛ i32)])) :=
    tstruct_ty S_head (+[i32t] h++ +[array_ty 3 i32t]).

  Definition S_head_off : nat := tstruct_off S_head [intₛ i32] 0.

  (** The struct place of [S]: the field [head] and the slice place of [data]; [Khead]: the
      field [head] of the view of a shared reference to [S]. *)
  Notation Sp := (GStructLty S_head true +[OfTy i32t; SliceLty i32t]).
  Notation Khead α := (PShr α (GPField S_head true +[] (PHole (𝔅:=intₛ i32)) +[SliceLty i32t])).

  Lemma S_goffs_head : tstruct_goffs S_head [intₛ i32; sliceₛ (intₛ i32)] !! 0%nat = Some S_head_off.
  Proof.
    change [intₛ i32; sliceₛ (intₛ i32)] with ([intₛ i32] ++ [sliceₛ (intₛ i32)]).
    rewrite tstruct_goffs_snoc lookup_app_l; [|rewrite length_tstruct_offs /=; lia].
    destruct (lookup_lt_is_Some_2 (tstruct_lay S_head [intₛ i32]).(sl_offs) 0) as [o Ho];
      [rewrite length_tstruct_offs /=; lia|].
    by rewrite /S_head_off /tstruct_off Ho.
  Qed.

  Lemma Khead_vexpr α (vs: val) :
    pctx_vexpr (Khead α) vs = BinOp OffsetOp (Proj 0 vs) (MLit (VInt (Z.of_nat S_head_off))).
  Proof. by rewrite /= /S_head_off /tstruct_off /=. Qed.

  Definition ret_box : predl_trans' [boxₛ Sₛ] (Π! [boxₛ Sₛ]) := λ post '-[b], post -[b].

  (*
  ```
  fn roundtrip(b: Box<S<[i32; 3]>>) -> Box<S> {
    let s: Box<S> = b;
    let (c, Tracked(perm)) = PCell::new(s);   // c: Box<PCell<S>>
    PCell::into_inner(c, perm)
  }
  ```
  *)
  Definition roundtrip : expr := (
    let: "s" := MkTuple ["b"; MLit (VInt 3)] in                (* b as Box<S> *)
    let: "perm" := PCellNew ["s"] in                             (* "s" is now the cell *)
    let: "t" := PCellIntoInner ["s"; "perm"] in
    jump: "return" ["t"])%E.

  Lemma roundtrip_type ϝ (k vb: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ own_ty 0 S_ty] } ret_box]
        +[vb ◁ᵥ own_ty (ty_bsize S3_ty) S3_ty]
        (subst "return" k (subst "b" vb roundtrip))
        (λ post '-[((l, _), xs)], λ mask π, ∀ fb, post -[((l, fb), tstruct_of_inst xs)] mask π)%type.
  Proof.
    rewrite /roundtrip. set (n := ty_bsize S3_ty). simpl_subst. subst n.
    tyapply typed_body_impl; last first. {
      tyapply type_let.
      { apply (type_unsize_own_gen_instr (ty_bsize S3_ty) S3_ty S_ty 3 tstruct_of_inst). done. }
      { solve_typing. } { reflexivity. }
      iIntros (s). simpl_subst.
      (* PCell::new *)
      tyapply type_let.
      { apply (type_pcell_new_instr 0 S_ty). }
      { solve_typing. } { reflexivity. }
      iIntros (perm). simpl_subst.
      (* PCell::into_inner *)
      tyapply type_let.
      { apply (type_pcell_into_inner_instr 0 S_ty). }
      { solve_typing. } { reflexivity. }
      iIntros (t). simpl_subst.
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [[[l bs] xs] []] mask π. simpl.
    rewrite /trans_upper /trans_tail /ret_box /=. intros Hp g fb0 _ _. split; [done|].
    intros fb _. apply Hp.
  Qed.

  (*
  ```
  fn head<'a>(c: &'a PCell<S>, perm: &'a PointsTo<S>) -> i32 { c.borrow(perm).head }
  ```
  *)
  Definition head : expr := (
    let: "s" := PCellBorrow ["c"; "perm"] in                    (* &S *)
    let: "ph" := &ˢ (tstruct_field "s" S_head_off) in            (* &s.head *)
    let: "h" := Load Na1Ord (MInt i32) "ph" in                   (* s.head *)
    Skip;;                                                       (* drop ph *)
    jump: "return" ["h"])%E.

  Definition ret_z : predl_trans' [intₛ i32] (Π! [intₛ i32]) := λ post '-[z], post -[z].

  Lemma head_type ϝ α (k vc vp: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ i32t] } ret_z]
        +[vc ◁ᵥ &shr{α} (pcell_ty (syn_wlm Sₛ));
          vp ◁ᵥ &shr{α} (cell_points_to_ty S_ty)]
        (subst "return" k (subst "c" vc (subst "perm" vp head)))
        (λ post '-[(_, g); (_, (g', x))], λ mask π, g = g' ∧ post -[phd (psepl x)] mask π)%type.
  Proof.
    rewrite /head /tstruct_field. simpl_subst.
    tyapply typed_body_impl; last first. {
      (* c.borrow(perm) *)
      tyapply type_let.
      { apply (type_pcell_borrow_instr α S_ty vc vp). solve_typing. }
      { solve_typing. } { reflexivity. }
      iIntros (s). simpl_subst.
      (* s as the view of a struct place *)
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_trans; [apply tctx_ty_to_vplace|].
        eapply tctx_incl_trans; [apply tctx_vplace_unfold_shr|].
        apply (tctx_change_vplace_shr _ _ s α PHole (OfTy S_ty) Sp); [done|done|by intros|solve_lty_wf_to]. }
      (* &s.head *)
      tyapply type_let.
      { rewrite -(Khead_vexpr α).
        eapply (type_share_place_instr _ _ _ s (Khead α) α (OfTy i32t) i32t);
          [done|by split|simpl; solve_typing..]. }
      { solve_typing. } { reflexivity. }
      iIntros (ph). simpl_subst.
      (* s.head *)
      tyapply type_let.
      { apply (type_load_shr_ty_copy_instr α i32t); [apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (h). simpl_subst.
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_; _]). apply tctx_drop_vplace_shr. }
      tyapply type_seq. { apply (type_resolve_val_instr ph (&shr{α} i32t)). apply resolve_just. }
      { solve_typing. } { reflexivity. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [[l g] [[l' [g' x]] []]] mask π. simpl.
    rewrite /trans_upper /trans_tail /ret_z /=. intros [-> Hp]. split; [done|]. rewrite /trans_lower /=. intros _. destruct x. exact Hp.
  Qed.
End pcell_tail_example.
