From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit value_ctx function struct union union_val
  own shr_bor uniq_bor uniq_util place_own place_puniq place_resolve place_read place_write
  place_pshr place_union place_forget.
From lrust.typing Require Import tyapply subtype pcell.
From lrust.prophecy Require Import pbrel.
From lrust.lang Require Import lang notation new_delete.
Set Default Proof Using "Type".

(** * Unions ([typing/union.v], [typing/place_union.v], [design_docs/union-places.md])

The union [U { a: u32, b: [u8; 4] }] (the array as a struct of four [u8]s), at the [repr(C)]
union layout (one chunk). An unfolded union [UnionLty UL tyl lts] has one optional child
per field; (U) unfolds the leaf of a union into the leaves of its valid fields, (F) folds a
union of leaves, (IL) invalidates a field of the leaf, and the field [i] of an unfolded union
is reached by the context step [PUnionF UL tyl os i w K] ([os]: the valid siblings).
- [mk] builds [U { a: x }] with [MkUnion] ([type_mk_union_instr]): the result has its chunks
  the bytes of [x] and only its field [a] valid.
- [write_read]: [u.a = x; u.a] in a box: the leaf write [type_write_union_field_instr], (U) at
  [a], the generic read, (F).
- [transmute]: [u.a = x; u.b] in a box (a read of the other field): the leaf write, (V) at
  [b] ([type_union_validate_leaf_oplace_instr]), (U) at [a] and [b], the generic read, (F).
- [set_b]: [u.b = y] in a box (switching the valid field): the leaf write.
- [take_a]: a move out of the valid field [a] (as [ManuallyDrop::take]): (IL) at [b], (U) at
  [a], the generic move, and the union (with the moved-out field) forgotten before the box is
  freed.
- [reborrow_a]: [&mut u.a] at a local lifetime: (IL), (U), the generic borrow, end of the
  lifetime, unblock, (F).
- [set_a_mut]: [u.a = x] for [u: &mut U] with [a] valid: (IL), (U), the generic write and (F)
  below the unique borrow.
- [set_su_a_mut]: [s.u.a = x] for [s: &mut S], [S { n: u32, u: U }]: the same inside the region
  of the borrow (the union is a field of the referent).
- [get_a_mut]: [&mut u.a] returned from [u: &mut U] with [a] valid: (IL), (U), the generic
  borrow, and the borrow given up with the field blocked ([tctx_drop_vplace_uniq]): the final
  chunks of [u] are its chunks with the final bytes of the reborrow overlaid at the field
  ([uover]).
- [get_su_a_mut]: [&mut s.u.a] returned from [s: &mut S]: the same inside the region.
- [set_b_mut]: [u.b = y] for [u: &mut U] (switching the valid field below the borrow):
  [type_write_union_field_instr].
- [get_a]: [u.a] for [u: &U] with only [a] valid: the view of the referent unfolded at [a]
  (at the exact pattern of the valid fields), the generic read below the shared reference.
- [union_shr_subtype], [union_box_shorten]: field-wise subtyping ([union_subtype]) of
  [union R<'a> { r: &'a u32, n: u32 }]: [R<'α> <: R<'β>] when [α] outlives [β], here for a
  box of [R<'α>] in a type context.
- [union_cell_shr_subtype]: the same with a cell field, for
  [union CR<'a> { c: PCell<i32>, r: &'a u8 }]. *)

Section union_example.
  Context `{!typeG Σ}.

  (** The valid fields of a cell-free union are apart ([uapart]). *)
  Local Ltac solve_uapart :=
    let i := fresh "i" in let j := fresh "j" in let Hc := fresh "Hc" in
    intros i j ? ? ? Hc; exfalso; apply Hc; repeat (inv_fin i; [done|intros i]); inv_fin i.

  Notation u32t := (int_ty u32).
  Notation u8t := (int_ty u8).
  Local Definition Bl : syn_typel := [intₛ u8; intₛ u8; intₛ u8; intₛ u8].
  Local Definition BL := c_layout (syn_mty <$> Bl).
  Local Definition Bₛ := structₛ BL Bl.
  Local Definition Bt := struct_ty BL +[u8t; u8t; u8t; u8t].
  Local Definition Ul : syn_typel := [intₛ u32; Bₛ].
  Local Definition UL := c_union_layout (syn_mty <$> Ul).
  Local Definition Uₛ := unionₛ UL Ul.
  Local Definition Ut := union_ty UL +[u32t; Bt].

  (*
  ```
  fn mk(x: u32) -> U { U { a: x } }
  ```
  *)
  Local Definition mk_f : val :=
    fn: ["x"] :=
      let: "u" := MkUnion (syn_mty Uₛ) 0 "x" in
      return: ["u"].

  Local Definition mk_spec : fn_spec [intₛ u32] Uₛ () :=
    λ _ post _ '-[x], post (ucanon UL Ul 0%fin x, ponly (Xl:=Ul) 0%fin (Some x)).

  Lemma mk_type : typed_val mk_f ((fn(∅; u32t) → Ut) mk_spec) (mk_f, ()).
  Proof.
    unfold mk_f. unlock.
    opose proof (@type_fn _ _ _ [intₛ u32] Uₛ () false ()
      (λ _: (), FP ∅ +[u32t] Ut AtomicClosed) mk_spec _
      [BNamed "x"] _ _ _) as H.
    unlock in H. apply H. clear H.
    intros [] ϝ k ku wl. destruct wl as [vx []]. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_let.
      { apply (type_mk_union_instr UL +[u32t; Bt] 0%fin vx). apply _. }
      { solve_typing. } { reflexivity. }
      iIntros (vu). simpl_subst.
      tyexact type_jump.
      + apply fn_cctx_ret.
      + solve_typing.
      + apply resolve_tctx_nil.
      + reflexivity.
    }
    intros post [x []] mask π. rewrite /fn_spec_opt /mk_spec /=.
    rewrite /trans_upper /trans_tail /=. done.
  Qed.

  (** No valid sibling, and the fields valid in a union of leaves where only [a] is valid. *)
  Local Notation Unone := (+[None; None] : hlist (λ 𝔄, option (lty 𝔄)) Ul).
  Local Notation Ua := (+[Some u32t; None] : hlist (λ 𝔄, option (type 𝔄)) Ul).
  (** The field [a] (index 0) of the union in a box [u] (an owned place [u ◁ₗown{4} …]), with
      no valid sibling and the default value [0] of the context step. *)
  Local Notation Ka := (POwn 4 (PUnionF UL +[u32t; Bt] Unone 0%fin (0%Z: ~~ (intₛ u32)) PHole)).
  (** The same below a unique borrow [u: &mut U]. *)
  Local Notation Kua α := (PUniq α (PUnionF UL +[u32t; Bt] Unone 0%fin (0%Z: ~~ (intₛ u32)) PHole)).

  Local Lemma uniq_bor_future_set_current {𝔄} (b: ~~(uniq_borₛ 𝔄)) c π :
    uniq_bor_future (uniq_bor_set_current b c) π = uniq_bor_future b π.
  Proof. destruct b as [[[[[??]?]?]?]?]. rewrite /uniq_bor_future /=. apply uniq_prvar_app_irrel. Qed.

  Definition ret_u32 : predl_trans' [intₛ u32] (intₛ u32) := λ post '-[z], post z.
  Definition ret_u : predl_trans' [boxₛ Uₛ] (boxₛ Uₛ) := λ post '-[u], post u.
  Definition ret_unit : predl_trans' [] ()%ST := λ post '-[], post ().

  (*
  ```
  fn write_read(mut u: Box<U>, x: u32) -> u32 { u.a = x; let v = u.a; drop(u); v }
  ```
  *)
  Definition write_read : expr := (
    ("u" +ₗ #(union_off UL Ul 0)) <-{MInt u32} "x";;            (* u.a = x *)
    (Skip;; Skip);;                                              (* u at a *)
    let: "v" := !ᶜ{MInt u32} ("u" +ₗ #(union_off UL Ul 0)) in  (* let v = u.a *)
    (Skip;; Skip);;                                              (* fold u *)
    (#☠;; delete [ #4; #4; "u"]);;                               (* drop u *)
    jump: "return" ["v"])%E.

  Lemma write_read_type ϝ (k vu vx: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 1, +[vhd v ◁ᵥ u32t] } ret_u32]
        +[vu ◁ᵥ own_ty 4 Ut; vx ◁ᵥ u32t]
        (subst "return" k (subst "u" vu (subst "x" vx write_read)))
        (λ post '-[_; x], post x).
  Proof.
    rewrite /write_read. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_own_to_oplace. }
      (* u.a = x *)
      tyapply type_seq.
      { apply (type_write_union_field_instr (UL:=UL) _ _ _ vu vx (POwn 4 PHole) +[u32t; Bt] 0%fin);
          solve_typing. }
      { solve_typing. } { reflexivity. }
      (* (U) at a *)
      tyapply type_seq.
      { apply (type_unfold_oplace_union_instr (UL:=UL) _ _ _ vu 4 PHole +[u32t; Bt] [true; false]);
          [solve_uapart|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* let v = u.a *)
      tyapply type_let.
      { apply (type_read_place_instr _ _ _ vu Ka (OfTy u32t) u32t static);
          [by constructor|apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vv). simpl_subst.
      (* (F) *)
      tyapply type_seq.
      { apply (type_fold_oplace_union_instr (UL:=UL) _ _ _ vu 4 PHole +[u32t; Bt] Ua);
          solve_typing. }
      { solve_typing. } { reflexivity. }
      (* drop u *)
      tyapply type_seq.
      { apply (type_drop_oplace_instr _ _ _ vu 4 4 (OfTy Ut) (const (const True)));
          [done|done|done|done|apply lty_resolve_just]. }
      { solve_typing. } { reflexivity. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [[l u] [x []]] mask π.
    rewrite /trans_upper /trans_tail /trans_lower /ret_u32. cbn - [union_merge syn_val syn_fval syn_fbytes_ok].
    intros Hp. split; [by apply uothers_nocell_of_l|]. intros fb _ _. split; [done|]. done.
  Qed.

  (** The siblings of field [b] where [a] is valid, and the valid fields [a] and [b]. *)
  Local Notation Uabn := (+[Some (OfTy u32t); None] : hlist (λ 𝔄, option (lty 𝔄)) Ul).
  Local Notation Uab := (+[Some u32t; Some Bt] : hlist (λ 𝔄, option (type 𝔄)) Ul).
  Local Notation Kb := (POwn 4 (PUnionF UL +[u32t; Bt] Uabn 1%fin
    (-[0%Z; 0%Z; 0%Z; 0%Z] : ~~ Bₛ) PHole)).

  (*
  ```
  fn transmute(mut u: Box<U>, x: u32) -> [u8; 4] { u.a = x; let v = unsafe { u.b }; drop(u); v }
  ```
  A read of the field [b] after a write of [a] (a transmute): [b] is validated at the chunks
  written by [a] (V), the union unfolded at [a] and [b] (U), [b] read, (F). The value read is
  any value of [b] valid at the chunks ([uvalid_at]: its bytes decode to it); there is one (a
  precondition: MiniRust's read is undefined if the bytes do not decode).
  *)
  Definition transmute : expr := (
    ("u" +ₗ #(union_off UL Ul 0)) <-{MInt u32} "x";;            (* u.a = x *)
    (Skip;; Skip);;                                              (* validate u.b *)
    (Skip;; Skip);;                                              (* u at a, b *)
    let: "v" := !ᶜ{ty_mty Bt} ("u" +ₗ #(union_off UL Ul 1)) in  (* let v = u.b *)
    (Skip;; Skip);;                                              (* fold u *)
    (#☠;; delete [ #4; #4; "u"]);;                               (* drop u *)
    jump: "return" ["v"])%E.

  Definition ret_b : predl_trans' [Bₛ] Bₛ := λ post '-[z], post z.

  Lemma transmute_type ϝ (k vu vx: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 1, +[vhd v ◁ᵥ Bt] } ret_b]
        +[vu ◁ᵥ own_ty 4 Ut; vx ◁ᵥ u32t]
        (subst "return" k (subst "u" vu (subst "x" vx transmute)))
        (λ post '-[((_, _), u); x], λ mask π, ∀ fb, syn_fbytes_ok x fb →
          let y : ~~Uₛ := (union_merge UL Ul u.1 0%fin fb, ponly (Xl:=Ul) 0%fin (Some x)) in
          (∃ z, uvalid_at y 1%fin z) ∧ ∀ z, uvalid_at y 1%fin z → post z mask π)%type.
  Proof.
    rewrite /transmute. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_own_to_oplace. }
      (* u.a = x *)
      tyapply type_seq.
      { apply (type_write_union_field_instr (UL:=UL) _ _ _ vu vx (POwn 4 PHole) +[u32t; Bt] 0%fin);
          solve_typing. }
      { solve_typing. } { reflexivity. }
      (* (V) at b *)
      tyapply type_seq.
      { apply (type_union_validate_leaf_oplace_instr (UL:=UL) _ _ _ vu 4 PHole +[u32t; Bt] 1%fin);
          [apply _|by iIntros|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* (U) at a, b *)
      tyapply type_seq.
      { apply (type_unfold_oplace_union_instr (UL:=UL) _ _ _ vu 4 PHole +[u32t; Bt] [true; true]);
          [solve_uapart|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* let v = u.b *)
      tyapply type_let.
      { apply (type_read_place_instr _ _ _ vu Kb (OfTy Bt) Bt static);
          [by constructor|apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vv). simpl_subst.
      (* (F) *)
      tyapply type_seq.
      { apply (type_fold_oplace_union_instr (UL:=UL) _ _ _ vu 4 PHole +[u32t; Bt] Uab);
          solve_typing. }
      { solve_typing. } { reflexivity. }
      (* drop u *)
      tyapply type_seq.
      { apply (type_drop_oplace_instr _ _ _ vu 4 4 (OfTy Ut) (const (const True)));
          [done|done|done|done|apply lty_resolve_just]. }
      { solve_typing. } { reflexivity. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [[l u] [x []]] mask π.
    rewrite /trans_upper /trans_tail /trans_lower /ret_b. cbn - [union_merge syn_val syn_fval syn_fbytes_ok uvalid_at].
    intros Hp. split; [by apply uothers_nocell_of_l|]. intros fb Hfb _.
    destruct l as [??]. destruct (Hp fb Hfb) as [Hex Hall]. split; [done|].
    intros z Hz. split; [done|]. intros _. by apply Hall.
  Qed.

  (*
  ```
  fn set_b(mut u: Box<U>, y: [u8; 4]) -> Box<U> { u.b = y; u }
  ```
  Field [b] becomes the valid field, whatever was valid before.
  *)
  Definition set_b : expr := (
    ("u" +ₗ #(union_off UL Ul 1)) <-{(ty_mty Bt)} "y";;         (* u.b = y *)
    jump: "return" ["u"])%E.

  Lemma set_b_type ϝ (k vu vy: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ own_ty 4 Ut] } ret_u]
        +[vu ◁ᵥ own_ty 4 Ut; vy ◁ᵥ Bt]
        (subst "return" k (subst "u" vu (subst "y" vy set_b)))
        (λ post '-[((l, _), u); y], λ mask π, ∀ fb, syn_fbytes_ok y fb →
          ∀ fbu, post ((l, fbu), ((union_merge UL Ul u.1 1%fin fb, ponly (Xl:=Ul) 1%fin (Some y)) : ~~Uₛ)) mask π)%type.
  Proof.
    rewrite /set_b. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_own_to_oplace. }
      (* u.b = y *)
      tyapply type_seq.
      { apply (type_write_union_field_instr (UL:=UL) _ _ _ vu vy (POwn 4 PHole) +[u32t; Bt] 1%fin);
          solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_oplace_to_own. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [[[l bs] u] [y []]] mask π.
    rewrite /trans_upper /trans_tail /trans_lower /ret_u. cbn - [union_merge syn_val syn_fval syn_fbytes_ok].
    intros H. split; [by apply uothers_nocell_of_l|]. intros fb Hw _. by apply H.
  Qed.

  (*
  ```
  fn take_a(u: Box<U>) -> u32 { let v = unsafe { ptr::read(&u.a) }; drop(u); v }
  ```
  A move out of the valid field [a] (requires [a] valid): [b] is invalidated (IL), the union
  unfolded at [a] (U), [a] moved out, and the union (with the moved-out field) forgotten.
  *)
  Definition take_a : expr := (
    (Skip;; Skip);;                                              (* invalidate u.b *)
    (Skip;; Skip);;                                              (* u at a *)
    let: "v" := !ᵐ{MInt u32} ("u" +ₗ #(union_off UL Ul 0)) in  (* move u.a out *)
    (Skip;; Skip);;                                              (* forget u *)
    (#☠;; delete [ #4; #4; "u"]);;                               (* drop u *)
    jump: "return" ["v"])%E.

  Lemma take_a_type ϝ (k vu: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 1, +[vhd v ◁ᵥ u32t] } ret_u32]
        +[vu ◁ᵥ own_ty 4 Ut]
        (subst "return" k (subst "u" vu take_a))
        (λ post '-[(_, u)], λ mask π, ∃ a, u.2 -!! 0%fin = Some a ∧ post a mask π)%type.
  Proof.
    rewrite /take_a. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl; [apply tctx_own_to_oplace|].
      (* (IL) at b *)
      tyapply type_seq.
      { apply (type_union_invalidate_leaf_oplace_instr (UL:=UL) _ _ _ vu 4 PHole +[u32t; Bt] 1%fin);
          [apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* (U) at a *)
      tyapply type_seq.
      { apply (type_unfold_oplace_union_instr (UL:=UL) _ _ _ vu 4 PHole +[u32t; Bt] [true; false]);
          [solve_uapart|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* move u.a out *)
      tyapply type_let.
      { apply (type_move_place_instr _ _ _ vu Ka u32t). }
      { solve_typing. } { reflexivity. }
      iIntros (vv). simpl_subst.
      (* forget the union *)
      tyapply type_seq.
      { have HS : Sized Uₛ by vm_compute.
        apply (type_forget_place_instr (Sized0:=HS) _ _ _ vu (POwn 4 PHole)
          (UnionLty UL +[u32t; Bt] +[Some (Moved u32t); None])).
        cbn. tauto. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_drop_oplace_instr _ _ _ vu 4 4 (Moved Ut) (const (const True)));
          [done|done|done|done|apply lty_resolve_just]. }
      { solve_typing. } { reflexivity. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [[l [cs [o0 [o1 []]]]] []] mask π.
    rewrite /trans_upper /trans_tail /trans_lower /ret_u32. cbn - [union_merge syn_val syn_fval syn_fbytes_ok].
    intros (a & Ha & Hp). simpl in Ha. subst o0. split; [done|]. intros y. done.
  Qed.

  (*
  ```
  fn reborrow_a(mut u: Box<U>) -> Box<U> { { let r = &mut u.a; } u }
  ```
  (requires [a] valid) [b] is invalidated (IL) and the union unfolded at [a] (U); a reborrow of
  the field at a local lifetime [β], which ends; the field is unblocked and the union folded
  back (F).
  *)
  Definition reborrow_a : expr := (
    (Skip;; Skip);;                                              (* invalidate u.b *)
    (Skip;; Skip);;                                              (* u at a *)
    Newlft;;
    let: "r" := &ᵘ ("u" +ₗ #(union_off UL Ul 0)) in            (* r = &mut u.a *)
    Skip;;                                                       (* resolve r *)
    Endlft;;
    (Skip;; Skip);;                                              (* fold u *)
    jump: "return" ["u"])%E.

  Lemma reborrow_a_type ϝ (k vu: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ own_ty 4 Ut] } ret_u]
        +[vu ◁ᵥ own_ty 4 Ut]
        (subst "return" k (subst "u" vu reborrow_a))
        (λ post '-[(l, u)], λ mask π, is_Some (u.2 -!! 0%fin) ∧ ∀ u', post u' mask π)%type.
  Proof.
    rewrite /reborrow_a. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl; [apply tctx_own_to_oplace|].
      tyapply type_seq.
      { apply (type_union_invalidate_leaf_oplace_instr (UL:=UL) _ _ _ vu 4 PHole +[u32t; Bt] 1%fin);
          [apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_unfold_oplace_union_instr (UL:=UL) _ _ _ vu 4 PHole +[u32t; Bt] [true; false]);
          [solve_uapart|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply (type_newlft []). iIntros (β).
      tyapply type_let.
      { apply (type_borrow_place_instr _ _ _ vu Ka β u32t);
          [done|solve_typing|simpl; solve_typing..]. }
      { solve_typing. } { reflexivity. }
      iIntros (vr). simpl_subst.
      tyapply type_seq.
      { apply (type_resolve_val_instr vr (&uniq{β} u32t)). apply uniq_bor.uniq_resolve.
        solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { simpl. eapply unblock_tctx_impl; last first.
        { apply (unblock_tctx_oplace_deep _ _ _ (PUnionF UL +[u32t; Bt] Unone 0%fin (0%Z: ~~ (intₛ u32)) PHole)
            u32t); [done|solve_typing|]. apply unblock_tctx_nil. }
        intros π xl xl' H. exact H. }
      tyapply type_seq.
      { apply (type_fold_oplace_union_instr (UL:=UL) _ _ _ vu 4 PHole +[u32t; Bt] Ua);
          solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl; [apply tctx_oplace_to_own|].
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [[l u] []] mask π.
    rewrite /trans_upper /trans_tail /trans_lower /ret_u. cbn - [union_merge syn_val syn_fval syn_fbytes_ok].
    destruct u as [cs [o0 [o1 []]]]. intros [[a Ha] Hp]. simpl in Ha. subst o0.
    split; [done|]. intros m1 _ _ [x' []] _. apply Hp.
  Qed.

  (*
  ```
  fn set_a_mut(u: &mut U, x: u32) { u.a = x }
  ```
  (requires [a] valid) Below the unique borrow: [b] is invalidated (IL: the state of the borrow
  changes), the referent unfolded at [a] (U), the field written, and the referent folded back (F).
  *)
  Definition set_a_mut : expr := (
    Skip;;                                                       (* u as a place *)
    (Skip;; Skip);;                                              (* invalidate ( *u).b *)
    (Skip;; Skip);;                                              (* *u at a *)
    ("u" +ₗ #(union_off UL Ul 0)) <-{MInt u32} "x";;            (* u.a = x *)
    (Skip;; Skip);;                                              (* fold *u *)
    jump: "return" [])%E.

  Lemma set_a_mut_type ϝ α (k vu vx: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 0, +[] } ret_unit]
        +[vu ◁ᵥ &uniq{α} Ut; vx ◁ᵥ u32t]
        (subst "return" k (subst "u" vu (subst "x" vx set_a_mut)))
        (λ post '-[m; x], λ mask π, is_Some ((uniq_bor_current (𝔄:=Uₛ) m).2 -!! 0%fin) ∧
          ∀ fb, syn_fbytes_ok x fb →
          uniq_bor_future (𝔄:=Uₛ) m π =
            (union_merge UL Ul (uniq_bor_current m).1 0%fin fb, ponly (Xl:=Ul) 0%fin (Some x)) →
          post tt mask π)%type.
  Proof.
    rewrite /set_a_mut. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vu α Ut). }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_union_invalidate_leaf_vplace_instr (UL:=UL) _ _ _ vu (PUniq α PHole) +[u32t; Bt] 1%fin);
          [apply _|simpl; solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_unfold_vplace_union_instr (UL:=UL) _ _ _ vu (PUniq α PHole) +[u32t; Bt] [true; false]);
          [solve_uapart|simpl; solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vu vx (Kua α) (OfTy u32t) u32t);
          [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_fold_vplace_union_instr (UL:=UL) _ _ _ vu (PUniq α PHole) +[u32t; Bt] Ua);
          simpl; solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl.
      { apply tctx_drop_vplace_uniq; [solve_typing|done|done]. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [m [x []]] mask π.
    rewrite /trans_upper /trans_tail /trans_lower /ret_unit. cbn - [union_merge syn_val syn_fval syn_fbytes_ok].
    destruct m as [[[[[l [cs [o0 [o1 []]]]] ξi] d] g] idx].
    intros [[a Ha] Hp]. simpl in Ha. subst o0. rewrite !uniq_bor_current_set.
    split; [done|]. intros _ fb Hfb Hf. rewrite !uniq_bor_future_set_current in Hf.
    rewrite !uniq_bor_current_set /union_put in Hf. cbn - [union_merge_at union_off list_inserts] in Hf.
    rewrite !Nat.add_0_r in Hf. apply (Hp fb); [apply syn_vfbytes_ok_sized; [done|apply Hfb]|]. etrans; [|etrans; [exact Hf|reflexivity]]. rewrite !uniq_bor_future_eq /uniq_prvar /uniq_cell_tyi.
    match goal with |- (π (PrVar (_ ↾ ?p) _)).1 = (π (PrVar (_ ↾ ?q) _)).1 => by rewrite (proof_irrel p q) end.
  Qed.

  (*
  ```
  struct S { n: u32, u: U }
  fn set_su_a_mut(s: &mut S, x: u32) { s.u.a = x }
  ```
  (requires [a] valid) A union inside the region of a unique borrow, not at its whole referent
  ([design_docs/union-cells-and-byte-prophecies.md] §7, example 5): the referent is unfolded
  (a struct), [u.b] invalidated (IL), the field [u] unfolded at [a] (U, inside the region, at
  offset 4), written, and folded back (F). The final value of [s] has the chunks of the folded union.
  *)
  Local Definition Sl : syn_typel := [intₛ u32; Uₛ].
  Local Definition SL := c_layout (syn_mty <$> Sl).
  Local Definition Sₛ := structₛ SL Sl.
  Local Definition St := struct_ty SL +[u32t; Ut].
  Local Notation Ksu α := (PUniq α (PField SL +[OfTy u32t] PHole +[])).
  Local Notation Ksua α := (PUniq α (PField SL +[OfTy u32t]
    (PUnionF UL +[u32t; Bt] Unone 0%fin (0%Z: ~~ (intₛ u32)) PHole) +[])).

  Definition set_su_a_mut : expr := (
    Skip;;                                                       (* s as a place *)
    (Skip;; Skip);;                                              (* *s *)
    (Skip;; Skip);;                                              (* invalidate ( *s).u.b *)
    (Skip;; Skip);;                                              (* ( *s).u at a *)
    (("s" +ₗ #(struct_off SL Sl 1)) +ₗ #(union_off UL Ul 0)) <-{MInt u32} "x";; (* s.u.a = x *)
    (Skip;; Skip);;                                              (* fold ( *s).u *)
    jump: "return" [])%E.

  Lemma set_su_a_mut_type ϝ α (k vs vx: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 0, +[] } ret_unit]
        +[vs ◁ᵥ &uniq{α} St; vx ◁ᵥ u32t]
        (subst "return" k (subst "s" vs (subst "x" vx set_su_a_mut)))
        (λ post '-[m; x], λ mask π,
          is_Some ((phd (ptl (uniq_bor_current (𝔄:=Sₛ) m))).2 -!! 0%fin) ∧
          ∀ fb, syn_fbytes_ok x fb →
          uniq_bor_future (𝔄:=Sₛ) m π =
            -[phd (uniq_bor_current (𝔄:=Sₛ) m);
              (union_merge UL Ul (phd (ptl (uniq_bor_current (𝔄:=Sₛ) m))).1 0%fin fb,
               ponly (Xl:=Ul) 0%fin (Some x))] →
          post tt mask π)%type.
  Proof.
    rewrite /set_su_a_mut. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vs α St). }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_unfold_vplace_struct_instr _ _ _ vs SL (PUniq α PHole) +[u32t; Ut]).
        simpl. solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_union_invalidate_leaf_vplace_instr (UL:=UL) _ _ _ vs (Ksu α) +[u32t; Bt] 1%fin);
          [apply _|simpl; solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_unfold_vplace_union_instr (UL:=UL) _ _ _ vs (Ksu α) +[u32t; Bt] [true; false]);
          [solve_uapart|simpl; solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vs vx (Ksua α) (OfTy u32t) u32t);
          [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_fold_vplace_union_instr (UL:=UL) _ _ _ vs (Ksu α) +[u32t; Bt] Ua);
          simpl; solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl.
      { apply tctx_drop_vplace_uniq; [solve_typing|done|done]. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [m [x []]] mask π.
    destruct m as [[[[[l [x1 [[cs [o0 [o1 []]]] []]]] ξi] d] g] idx].
    rewrite /trans_upper /trans_tail /trans_lower /ret_unit.
    cbn - [union_merge union_merge_at union_off list_inserts syn_val syn_fval syn_fbytes_ok].
    intros [[a Ha] Hp]. simpl in Ha. subst o0.
    split; [done|]. intros _ fb Hfb Hf. eapply (Hp fb); [apply syn_vfbytes_ok_sized; [done|apply Hfb]|].
    etrans; [|etrans; [exact Hf|]].
    - match goal with |- (π (PrVar (_ ↾ ?p) _)).1 = (π (PrVar (_ ↾ ?q) _)).1 => by rewrite (proof_irrel p q) end.
    - rewrite /union_put. cbn - [union_merge_at union_off list_inserts]. rewrite !Nat.add_0_r. reflexivity.
  Qed.

  (*
  ```
  fn get_a_mut(u: &mut U) -> &mut u32 { &mut u.a }
  ```
  (requires [a] valid) A reborrow of the field of a borrowed union, which outlives the borrow
  ([design_docs/union-cells-and-byte-prophecies.md], §7, example 4): (IL) and (U) below the unique
  borrow, the generic borrow at [α], and the borrow is given up with the field blocked
  ([tctx_drop_vplace_uniq]). The final chunks of [u] are its chunks with the final bytes of the
  reborrow overlaid at field [a] ([uover], [bfit]: at the size of [u32]).
  *)
  Definition get_a_mut : expr := (
    Skip;;                                                       (* u as a place *)
    (Skip;; Skip);;                                              (* invalidate ( *u).b *)
    (Skip;; Skip);;                                              (* *u at a *)
    let: "r" := &ᵘ ("u" +ₗ #(union_off UL Ul 0)) in            (* &mut ( *u).a *)
    jump: "return" ["r"])%E.

  Definition ret_uniq_u32 : predl_trans' [uniq_borₛ (intₛ u32)] (uniq_borₛ (intₛ u32)) :=
    λ post '-[r], post r.

  Definition get_a_mut_spec : predl_trans' [uniq_borₛ Uₛ] (uniq_borₛ (intₛ u32)) :=
    λ post '-[m], λ mask π, is_Some ((uniq_bor_current (𝔄:=Uₛ) m).2 -!! 0%fin) ∧
      ∀ r: ~~ (uniq_borₛ (intₛ u32)),
      (uniq_bor_current m).2 -!! 0%fin = Some (uniq_bor_current r) →
      uniq_bor_future (𝔄:=Uₛ) m π =
        (uover (union_chs UL Ul) (uniq_bor_current m).1 (union_off UL Ul 0)
           (Some <$> bfit (intₛ u32) (uniq_bor_fbytes r π)),
         ponly (Xl:=Ul) 0%fin (Some (uniq_bor_future r π))) →
      post r mask π.

  Lemma get_a_mut_type ϝ α (k vu: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} u32t] } ret_uniq_u32]
        +[vu ◁ᵥ &uniq{α} Ut]
        (subst "return" k (subst "u" vu get_a_mut)) get_a_mut_spec.
  Proof.
    rewrite /get_a_mut. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vu α Ut). }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_union_invalidate_leaf_vplace_instr (UL:=UL) _ _ _ vu (PUniq α PHole) +[u32t; Bt] 1%fin);
          [apply _|simpl; solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_unfold_vplace_union_instr (UL:=UL) _ _ _ vu (PUniq α PHole) +[u32t; Bt] [true; false]);
          [solve_uapart|simpl; solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_let.
      { apply (type_borrow_place_instr _ _ _ vu (Kua α) α u32t);
          [done|solve_typing|simpl; solve_typing..]. }
      { solve_typing. } { simpl. reflexivity. }
      iIntros (vr). simpl_subst.
      tyapply typed_body_tctx_incl.
      { apply (tctx_incl_frame_l +[_] +[] +[_]). apply tctx_drop_vplace_uniq; [solve_typing|done|done]. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [m []] mask π.
    rewrite /trans_upper /trans_tail /ret_uniq_u32 /get_a_mut_spec.
    destruct m as [[[[[l [cs [o0 [o1 []]]]] ξi] d] g] idx].
    cbn - [union_merge syn_val syn_fval syn_fbytes_ok].
    intros [[y Hy] Hp]. simpl in Hy. subst o0.
    split; [done|]. intros m1 Hm1 Hfut.
    destruct m1 as [[[[[l1 y1] ζi] d1] g1] idx1]. cbn [uniq_bor_current uniq_bor_ξi] in Hm1, Hfut.
    have Hfut' : (π (uniq_prvar (𝔄:=Uₛ) (cs, -[Some y; None]) ξi)).1 =
      prfn_den (𝔄:=Uₛ) (prfn_union (UL:=UL) (𝔄l:=Ul) 0%fin cs (inl (PlaceGhost (y: ~~ (intₛ u32)) ζi))) π := Hfut.
    clear Hfut.
    rewrite prfn_den_union prfn_bmask_inl /= in Hfut'.
    rewrite (fit_place_ghostb (y: ~~ (intₛ u32)) ζi _ π) // in Hfut'.
    have Hy : y1 = y by rewrite Hm1.
    subst y1. apply Hp; [done|]. etrans; [|etrans; [exact Hfut'|reflexivity]].
    rewrite /uniq_prvar /uniq_cell_tyi.
    match goal with |- (π (PrVar (_ ↾ ?p) _)).1 = (π (PrVar (_ ↾ ?q) _)).1 => by rewrite (proof_irrel p q) end.
  Qed.

  (*
  ```
  fn get_su_a_mut(s: &mut S) -> &mut u32 { &mut s.u.a }
  ```
  (requires [a] valid) As [get_a_mut], with the union a field of the referent: the referent is
  unfolded (a struct), the field [u] unfolded at [a] ((IL) and (U), inside the region), the field
  borrowed, and the borrow given up with the field blocked ([tctx_drop_vplace_uniq]: the final
  bytes of the reborrow overlaid at the offset of [u.a] in the chunks of [u]).
  *)
  Definition get_su_a_mut : expr := (
    Skip;;                                                       (* s as a place *)
    (Skip;; Skip);;                                              (* *s *)
    (Skip;; Skip);;                                              (* invalidate ( *s).u.b *)
    (Skip;; Skip);;                                              (* ( *s).u at a *)
    let: "r" := &ᵘ (("s" +ₗ #(struct_off SL Sl 1)) +ₗ #(union_off UL Ul 0)) in (* &mut s.u.a *)
    jump: "return" ["r"])%E.

  Definition get_su_a_mut_spec : predl_trans' [uniq_borₛ Sₛ] (uniq_borₛ (intₛ u32)) :=
    λ post '-[m], λ mask π, is_Some ((phd (ptl (uniq_bor_current (𝔄:=Sₛ) m))).2 -!! 0%fin) ∧
      ∀ r: ~~ (uniq_borₛ (intₛ u32)),
      (phd (ptl (uniq_bor_current m))).2 -!! 0%fin = Some (uniq_bor_current r) →
      uniq_bor_future (𝔄:=Sₛ) m π =
        -[phd (uniq_bor_current (𝔄:=Sₛ) m);
          (uover (union_chs UL Ul) (phd (ptl (uniq_bor_current (𝔄:=Sₛ) m))).1
             (union_off UL Ul 0) (Some <$> bfit (intₛ u32) (uniq_bor_fbytes r π)),
           ponly (Xl:=Ul) 0%fin (Some (uniq_bor_future r π)))] →
      post r mask π.

  Lemma get_su_a_mut_type ϝ α (k vs: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} u32t] } ret_uniq_u32]
        +[vs ◁ᵥ &uniq{α} St]
        (subst "return" k (subst "s" vs get_su_a_mut)) get_su_a_mut_spec.
  Proof.
    rewrite /get_su_a_mut. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vs α St). }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_unfold_vplace_struct_instr _ _ _ vs SL (PUniq α PHole) +[u32t; Ut]).
        simpl. solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_union_invalidate_leaf_vplace_instr (UL:=UL) _ _ _ vs (Ksu α) +[u32t; Bt] 1%fin);
          [apply _|simpl; solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_unfold_vplace_union_instr (UL:=UL) _ _ _ vs (Ksu α) +[u32t; Bt] [true; false]);
          [solve_uapart|simpl; solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_let.
      { apply (type_borrow_place_instr _ _ _ vs (Ksua α) α u32t);
          [done|solve_typing|simpl; solve_typing..]. }
      { solve_typing. } { simpl. reflexivity. }
      iIntros (vr). simpl_subst.
      tyapply typed_body_tctx_incl.
      { apply (tctx_incl_frame_l +[_] +[] +[_]). apply tctx_drop_vplace_uniq; [solve_typing|done|]. simpl. split_and!; done. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [m []] mask π.
    destruct m as [[[[[l [x1 [[cs [o0 [o1 []]]] []]]] ξi] d] g] idx].
    rewrite /trans_upper /trans_tail /ret_uniq_u32 /get_su_a_mut_spec.
    intros [[y Hy] Hp]. simpl in Hy. subst o0.
    split; [done|]. intros m1 Hm1 Hfut.
    destruct m1 as [[[[[l1 y1] ζi] d1] g1] idx1]. cbn [uniq_bor_current] in Hm1.
    set ru := prfn_union (UL:=UL) (𝔄l:=Ul) 0%fin cs (inl (PlaceGhost (y: ~~ (intₛ u32)) ζi)).
    have Hfut' : (π (uniq_prvar (𝔄:=Sₛ) -[x1; (cs, -[Some y; None])] ξi)).1 =
      prfn_den (𝔄:=Sₛ) (inr (inl (PlaceIn x1) -:: ru -:: -[])) π := Hfut.
    clear Hfut.
    rewrite /Sₛ in Hfut'. cbn [prfn_den pmap head tail default Sl] in Hfut'.
    rewrite /ru prfn_den_union prfn_bmask_inl /= ?prfn_den_inl in Hfut'.
    rewrite (fit_place_ghostb (y: ~~ (intₛ u32)) ζi _ π) // in Hfut'.
    have Hy : y1 = y by rewrite Hm1. rewrite Hy. clear Hm1 Hy.
    apply Hp; [done|]. etrans; [|etrans; [exact Hfut'|reflexivity]].
    rewrite uniq_bor_future_eq /uniq_prvar /uniq_cell_tyi.
    match goal with |- (π (PrVar (_ ↾ ?p) _)).1 = (π (PrVar (_ ↾ ?q) _)).1 => by rewrite (proof_irrel p q) end.
  Qed.

  (*
  ```
  fn set_b_mut(u: &mut U, y: [u8; 4]) { u.b = y }
  ```
  Below the unique borrow, making [b] the valid field ([type_write_union_field_instr]).
  *)
  Definition set_b_mut : expr := (
    Skip;;                                                       (* u as a place *)
    ("u" +ₗ #(union_off UL Ul 1)) <-{(ty_mty Bt)} "y";;         (* u.b = y *)
    jump: "return" [])%E.

  Lemma set_b_mut_type ϝ α (k vu vy: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 0, +[] } ret_unit]
        +[vu ◁ᵥ &uniq{α} Ut; vy ◁ᵥ Bt]
        (subst "return" k (subst "u" vu (subst "y" vy set_b_mut)))
        (λ post '-[m; y], λ mask π,
          ∀ fb, syn_fbytes_ok y fb →
          uniq_bor_future (𝔄:=Uₛ) m π =
            (union_merge UL Ul (uniq_bor_current m).1 1%fin fb, ponly (Xl:=Ul) 1%fin (Some y)) →
          post tt mask π)%type.
  Proof.
    rewrite /set_b_mut. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vu α Ut). }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_write_union_field_instr (UL:=UL) _ _ _ vu vy (PUniq α PHole) +[u32t; Bt] 1%fin);
          simpl; solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl.
      { apply tctx_drop_vplace_uniq; [solve_typing|done|done]. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [m [y []]] mask π.
    rewrite /trans_upper /trans_tail /trans_lower /ret_unit. cbn - [union_merge syn_val syn_fval syn_fbytes_ok].
    intros Hp. split; [by apply uothers_nocell_of_l|]. intros fb Hfb _ Hf. apply (Hp fb Hfb).
    rewrite !uniq_bor_future_set_current !uniq_bor_current_set in Hf.
    rewrite Hf. by destruct y as [?[?[?[?[]]]]].
  Qed.

  (*
  ```
  fn get_a(u: &U) -> u32 { u.a }
  ```
  (requires [a] valid and [b] invalid) The view of the referent is unfolded at [a] (the exact
  pattern of the valid fields), and [a] read by a guarded typed load.
  *)
  Definition get_a : expr := (
    let: "v" := !ᶜ{MInt u32} ("u" +ₗ #(union_off UL Ul 0)) in  (* u.a *)
    jump: "return" ["v"])%E.

  Lemma get_a_type ϝ α (k vu: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 1, +[vhd v ◁ᵥ u32t] } ret_u32]
        +[vu ◁ᵥ &shr{α} Ut]
        (subst "return" k (subst "u" vu get_a))
        (λ post '-[(_, u)], λ mask π, ∃ a, u.2 -!! 0%fin = Some a ∧ post a mask π)%type.
  Proof.
    rewrite /get_a. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_trans; [apply tctx_ty_to_vplace|].
        eapply tctx_incl_trans; [apply tctx_vplace_unfold_shr|].
        apply (tctx_unfold_vplace_shr_union (UL:=UL) _ _ vu α PHole +[u32t; Bt] [true; false]). }
      tyapply type_let.
      { apply (type_read_place_instr _ _ _ vu (PShr α (PUnionF UL +[u32t; Bt] Unone 0%fin (0%Z: ~~ (intₛ u32)) PHole))
          (OfTy u32t) u32t static); [by split|apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vv). simpl_subst.
      tyapply typed_body_tctx_incl. { eapply tctx_incl_tail. apply tctx_drop_vplace_shr. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [[l [cs [o0 [o1 []]]]] []] mask π.
    rewrite /trans_upper /trans_tail /ret_u32. cbn - [union_merge syn_val syn_fval syn_fbytes_ok].
    intros (a & Ha & Hp). simpl in Ha. subst o0. split; [|done].
    intros j. inv_fin j; [by eexists|]. intros j. inv_fin j; [done|]. intros j. inv_fin j.
  Qed.
End union_example.

Section union_subtype_example.
  Context `{!typeG Σ}.

  Notation u32t := (int_ty u32).
  Local Definition Rl : syn_typel := [at_locₛ (intₛ u32); intₛ u32].
  Local Definition RL := c_union_layout (syn_mty <$> Rl).
  Local Definition Rt κ := union_ty RL +[&shr{κ} u32t; u32t]%T.
  (** The field maps: the reference field is mapped as a pointer, the integer is unchanged. *)
  Local Definition Rf : plist2 (λ 𝔄 𝔅, 𝔄 →ₛ 𝔅) Rl Rl := at_loc_mapₛ idₛ -:: idₛ -:: -[].

  (** [R<'α> <: R<'β>]: the reference field by [shr_ty_subtype], the integer field by
      reflexivity; the MiniRust types of the fields agree by computation. *)
  Lemma union_shr_subtype E L α β :
    lctx_lft_incl E L β α →
    subtype E L (Rt α) (Rt β) (union_mapₛ RL Rf).
  Proof.
    intros Hαβ. apply union_subtype; [done|]. unfold Rf, Rl.
    refine (subtypel_cons _ _ _ _ _ _ _ _ _ _); [apply shr_ty_subtype; [done|apply subtype_refl]|].
    refine (subtypel_cons _ _ _ _ _ _ _ _ (subtype_refl _) _). constructor.
  Qed.

  (** A box of [R<'α>] retyped as a box of [R<'β>]: the chunks and the entries are
      unchanged. *)
  Lemma union_box_shorten {𝔄l} E L α β n p (T: tctx 𝔄l) :
    lctx_lft_incl E L β α →
    tctx_incl E L (p ◁ᵥ own_ty n (Rt α) +:: T) (p ◁ᵥ own_ty n (Rt β) +:: T)
      (λ post '(a -:: al),
        post (box_mapₛ (union_mapₛ RL Rf) ~~$ₛ a -:: al)).
  Proof. intros. by apply tctx_subtype_own_ty, union_shr_subtype. Qed.

  (** With a cell field: [union CR<'a> { c: PCell<i32>, r: &'a u8 }], [CR<'α> <: CR<'β>]. The
      cell field is mapped by the identity. *)
  Local Definition cellₛ := pcellₛ (syn_wlm (intₛ i32)).
  Local Definition CRl : syn_typel := [cellₛ; at_locₛ (intₛ u8)].
  Local Definition CRL := c_union_layout (syn_mty <$> CRl).
  Local Definition CRt κ := union_ty CRL +[pcell_ty (syn_wlm (intₛ i32)); &shr{κ} (int_ty u8)]%T.
  Local Definition CRf : plist2 (λ 𝔄 𝔅, 𝔄 →ₛ 𝔅) CRl CRl := idₛ -:: at_loc_mapₛ idₛ -:: -[].

  Lemma union_cell_shr_subtype E L α β :
    lctx_lft_incl E L β α →
    subtype E L (CRt α) (CRt β) (union_mapₛ CRL CRf).
  Proof.
    intros Hαβ. apply union_subtype; [done|]. unfold CRf, CRl.
    refine (subtypel_cons _ _ _ _ _ _ _ _ (subtype_refl _) _).
    refine (subtypel_cons _ _ _ _ _ _ _ _ _ _); [apply shr_ty_subtype; [done|apply subtype_refl]|].
    constructor.
  Qed.
End union_subtype_example.
