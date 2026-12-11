From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit uninit value_ctx own shr_bor uniq_util
  place_own place_shr place_share place_resolve place_read place_write subtype pcell pcell_borrow union
  place_union place_forget union_val.
From lrust.typing Require Import place_fat place_pshr.
From lrust.typing Require Import tyapply.
From lrust.lang Require Import lang notation new_delete.
Set Default Proof Using "Type".

(** * Cells in unions ([design_docs/union-cells-and-byte-prophecies.md], §7, example 1)

A cell moved through a union [union CU { a: ManuallyDrop<PCell<i32>>, b: u32 }]: the cell is
written into the field [a] of the union leaf ([type_write_union_field_instr], a typed store of
the cell in transit; the union's fancy value has the cell entry [a]); the whole union is moved
into another box (a typed move of a union with a cell entry, [gcont_open]); it is unfolded at
its valid field [a] (U) and the cell is moved out of it into a third box; the union, with the
moved-out field, is then forgotten. In [mk_cell_union], the union value is built by [MkUnion]
from the cell in transit ([type_mk_union_cell_instr]) and stored into the uninitialized box. *)

Section union_cells.
  Context `{!typeG Σ}.

  Notation u32t := (int_ty u32).
  Local Definition cellₛ := pcellₛ (syn_wlm (intₛ i32)).
  Local Definition cellt := pcell_ty (syn_wlm (intₛ i32)).
  Local Definition CUl : syn_typel := [cellₛ; intₛ u32].
  Local Definition CUL := c_union_layout (syn_mty <$> CUl).
  Local Definition CUₛ := unionₛ CUL CUl.
  Local Definition CUt := union_ty CUL +[cellt; u32t].

  Local Notation Unone := (+[None; None] : hlist (λ 𝔄, option (lty 𝔄)) CUl).
  Local Notation Ka := (POwn 4 (PUnionF CUL +[cellt; u32t] Unone 0%fin (1%positive: ~~ cellₛ) PHole)).

  (*
  ```
  fn cell_union(mut u: Box<CU>, c: Box<PCell<i32>>, mut v: Box<MaybeUninit<CU>>,
                mut s: Box<MaybeUninit<PCell<i32>>>) -> Box<PCell<i32>> {
      u.a = *c;          // a typed move of the cell, a field write of the union leaf
      *v = *u;           // a typed move of the union
      *s = v.a;          // U at a, a typed move of the cell out, the union forgotten
      drop(c); drop(u); drop(v); s
  }
  ```
  *)
  Definition cell_union : expr := (
    let: "w" := !ᵐ{MInt i32} "c" in                             (* move *c out *)
    ("u" +ₗ #(union_off CUL CUl 0)) <-{MInt i32} "w";;          (* u.a = w *)
    let: "x" := !ᵐ{syn_mty CUₛ} "u" in                          (* move *u out *)
    "v" <-{syn_mty CUₛ} "x";;                                    (* *v = x *)
    (Skip;; Skip);;                                              (* v at a *)
    let: "y" := !ᵐ{MInt i32} ("v" +ₗ #(union_off CUL CUl 0)) in (* move v.a out *)
    "s" <-{MInt i32} "y";;                                       (* *s = y *)
    (Skip;; Skip);;                                              (* forget v *)
    (#☠;; delete [ #4; #4; "c"]);;                               (* drop c (moved out) *)
    (#☠;; delete [ #4; #4; "u"]);;                               (* drop u (moved out) *)
    (#☠;; delete [ #4; #4; "v"]);;                               (* drop v (forgotten) *)
    jump: "return" ["s"])%E.

  Definition ret_cell : predl_trans' [boxₛ cellₛ] (boxₛ cellₛ) := λ post '-[c], post c.

  Lemma cell_union_type ϝ (k vu vc vv vs: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ own_ty 4 cellt] } ret_cell]
        +[vu ◁ᵥ own_ty 4 CUt; vc ◁ᵥ own_ty 4 cellt; vv ◁ᵥ own_ty 4 (↯{4} 4); vs ◁ᵥ own_ty 4 (↯{4} 4)]
        (subst "return" k (subst "u" vu (subst "c" vc (subst "v" vv (subst "s" vs cell_union)))))
        (λ post '-[(_, u); (_, g); _; ((ls, _), _)], λ mask π,
          u.2 -!! 0%fin = None ∧ ∀ fb, post ((ls, fb), g) mask π)%type.
  Proof.
    rewrite /cell_union. simpl_subst.
    tyapply typed_body_impl; last first. {
      (* move *c out: the cell is in transit *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_]). eapply (tctx_incl_frame_r +[_] +[_]).
        apply tctx_own_to_oplace. }
      tyapply type_let.
      { apply (type_move_place_instr _ _ _ vc (POwn 4 PHole) cellt). }
      { solve_typing. } { reflexivity. }
      iIntros (vw). simpl_subst.
      (* u.a = w: a field write of the cell into the union leaf (the old entries are leaked) *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_; _]). eapply (tctx_incl_frame_r +[_] +[_]).
        apply tctx_own_to_oplace. }
      tyapply type_seq.
      { apply (type_write_union_field_instr (UL:=CUL) _ _ _ vu vw (POwn 4 PHole) +[cellt; u32t] 0%fin).
        solve_typing. }
      { solve_typing. } { reflexivity. }
      (* move *u out: a typed move of a union with a cell entry *)
      tyapply type_let.
      { apply (type_move_place_instr _ _ _ vu (POwn 4 PHole) CUt). }
      { solve_typing. } { reflexivity. }
      iIntros (vx). simpl_subst.
      (* *v = x *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_; _; _]). eapply (tctx_incl_frame_r +[_] +[_]).
        apply tctx_own_to_oplace. }
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vv vx (POwn 4 PHole) (OfTy (↯{4} 4)) CUt);
          [by apply pctx_wty_strong|apply uninit_resolve|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* (U): unfold v at a (the cell entry; no other valid entry) *)
      tyapply type_seq.
      { apply (type_unfold_oplace_union_instr (UL:=CUL) _ _ _ vv 4 PHole +[cellt; u32t] [true; false]);
          [apply (uapart_one CUL CUl _ 0%fin)=> j; inv_fin j; [done|];
           intros j; inv_fin j; [by intros [=]|]; intros j; inv_fin j|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* move v.a out *)
      tyapply type_let.
      { apply (type_move_place_instr _ _ _ vv Ka cellt). }
      { solve_typing. } { reflexivity. }
      iIntros (vy). simpl_subst.
      (* *s = y *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_; _; _; _]). eapply (tctx_incl_frame_r +[_] +[_]).
        apply tctx_own_to_oplace. }
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vs vy (POwn 4 PHole) (OfTy (↯{4} 4)) cellt);
          [by apply pctx_wty_strong|apply uninit_resolve|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* forget v *)
      tyapply type_seq.
      { have HS : Sized CUₛ by vm_compute.
        apply (type_forget_place_instr (Sized0:=HS) _ _ _ vv (POwn 4 PHole)
          (UnionLty CUL +[cellt; u32t] +[Some (Moved cellt); None])).
        cbn. tauto. }
      { solve_typing. } { reflexivity. }
      (* drop c, u, v *)
      tyapply type_seq.
      { apply (type_drop_oplace_instr _ _ _ vc 4 4 (Moved cellt) (const (const True)));
          [done|done|done|done|apply lty_resolve_just]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_drop_oplace_instr _ _ _ vu 4 4 (Moved CUt) (const (const True)));
          [done|done|done|done|apply lty_resolve_just]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_drop_oplace_instr _ _ _ vv 4 4 (Moved CUt) (const (const True)));
          [done|done|done|done|apply lty_resolve_just]. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl. { apply tctx_oplace_to_own. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [[[lu bu] u] [[[lc bc] g] [[[lv bv] x] [[[ls bsy] y] []]]]] mask π.
    rewrite /trans_upper /trans_tail /trans_lower /ret_cell. cbn - [union_merge syn_val syn_fval syn_fbytes_ok ucanon_f].
    intros [_ Hp]. split.
    { (* the valid entries of u other than a have no cells *)
      intros j Hne _.
      have Hj : fin_to_nat j = 1%nat.
      { have := fin_to_nat_lt j. have : fin_to_nat j ≠ 0%nat by intros H; apply Hne, fin_to_nat_inj.
        rewrite /CUl /=. lia. }
      have -> : j = 1%fin by apply fin_to_nat_inj. done. }
    intros fb _ _ _ fb0 _. split; [done|]. intros. apply Hp.
  Qed.

  (*
  ```
  fn mk_cell_union(c: Box<PCell<i32>>, mut v: Box<MaybeUninit<CU>>,
                   mut s: Box<MaybeUninit<PCell<i32>>>) -> Box<PCell<i32>> {
      let u = CU { a: *c };  // a typed move of the cell, MkUnion with the cell in transit
      *v = u;                // a typed store of the union
      *s = v.a;              // U at a, a typed move of the cell out, the union forgotten
      drop(c); drop(v); s
  }
  ```
  *)
  Definition mk_cell_union : expr := (
    let: "w" := !ᵐ{MInt i32} "c" in                             (* move *c out *)
    let: "u" := MkUnion (syn_mty CUₛ) 0 "w" in                  (* CU { a: w } *)
    "v" <-{syn_mty CUₛ} "u";;                                    (* *v = u *)
    (Skip;; Skip);;                                              (* v at a *)
    let: "y" := !ᵐ{MInt i32} ("v" +ₗ #(union_off CUL CUl 0)) in (* move v.a out *)
    "s" <-{MInt i32} "y";;                                       (* *s = y *)
    (Skip;; Skip);;                                              (* forget v *)
    (#☠;; delete [ #4; #4; "c"]);;                               (* drop c (moved out) *)
    (#☠;; delete [ #4; #4; "v"]);;                               (* drop v (forgotten) *)
    jump: "return" ["s"])%E.

  Lemma mk_cell_union_type ϝ (k vc vv vs: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ own_ty 4 cellt] } ret_cell]
        +[vc ◁ᵥ own_ty 4 cellt; vv ◁ᵥ own_ty 4 (↯{4} 4); vs ◁ᵥ own_ty 4 (↯{4} 4)]
        (subst "return" k (subst "c" vc (subst "v" vv (subst "s" vs mk_cell_union))))
        (λ post '-[(_, g); _; ((ls, _), _)], λ mask π, ∀ fb, post ((ls, fb), g) mask π)%type.
  Proof.
    rewrite /mk_cell_union. simpl_subst.
    tyapply typed_body_impl; last first. {
      (* move *c out: the cell is in transit *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_own_to_oplace. }
      tyapply type_let.
      { apply (type_move_place_instr _ _ _ vc (POwn 4 PHole) cellt). }
      { solve_typing. } { reflexivity. }
      iIntros (vw). simpl_subst.
      (* CU { a: w }: the cell travels with the union value *)
      tyapply type_let.
      { apply (type_mk_union_cell_instr CUL +[cellt; u32t] 0%fin vw). }
      { solve_typing. } { reflexivity. }
      iIntros (vu). simpl_subst.
      (* *v = u *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_; _]). eapply (tctx_incl_frame_r +[_] +[_]).
        apply tctx_own_to_oplace. }
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vv vu (POwn 4 PHole) (OfTy (↯{4} 4)) CUt);
          [by apply pctx_wty_strong|apply uninit_resolve|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* (U): unfold v at a (the cell entry; no other valid entry) *)
      tyapply type_seq.
      { apply (type_unfold_oplace_union_instr (UL:=CUL) _ _ _ vv 4 PHole +[cellt; u32t] [true; false]);
          [apply (uapart_one CUL CUl _ 0%fin)=> j; inv_fin j; [done|];
           intros j; inv_fin j; [by intros [=]|]; intros j; inv_fin j|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* move v.a out *)
      tyapply type_let.
      { apply (type_move_place_instr _ _ _ vv Ka cellt). }
      { solve_typing. } { reflexivity. }
      iIntros (vy). simpl_subst.
      (* *s = y *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_; _; _]). eapply (tctx_incl_frame_r +[_] +[_]).
        apply tctx_own_to_oplace. }
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vs vy (POwn 4 PHole) (OfTy (↯{4} 4)) cellt);
          [by apply pctx_wty_strong|apply uninit_resolve|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* forget v *)
      tyapply type_seq.
      { have HS : Sized CUₛ by vm_compute.
        apply (type_forget_place_instr (Sized0:=HS) _ _ _ vv (POwn 4 PHole)
          (UnionLty CUL +[cellt; u32t] +[Some (Moved cellt); None])).
        cbn. tauto. }
      { solve_typing. } { reflexivity. }
      (* drop c, v *)
      tyapply type_seq.
      { apply (type_drop_oplace_instr _ _ _ vc 4 4 (Moved cellt) (const (const True)));
          [done|done|done|done|apply lty_resolve_just]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_drop_oplace_instr _ _ _ vv 4 4 (Moved CUt) (const (const True)));
          [done|done|done|done|apply lty_resolve_just]. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl. { apply tctx_oplace_to_own. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [[[lc bc] g] [[[lv bv] x] [[[ls bsy] y] []]]] mask π.
    rewrite /trans_upper /trans_tail /trans_lower /ret_cell. cbn - [union_merge syn_val syn_fval syn_fbytes_ok ucanon_f].
    intros Hp _ fb _. split; [done|]. intros. apply Hp.
  Qed.

  (*
  ```
  fn shr_cell(r: &'α CU, perm: &'α PointsTo<i32>) -> &'α i32 {
      PCell::borrow(&r.a, perm)    // the shared view unfolded at a (only a valid, with the cell), a shared cell field
  }
  ```
  *)
  Definition shr_cell : expr := (
    let: "c" := &ˢ ("r" +ₗ #(union_off CUL CUl 0)) in           (* &r.a *)
    let: "b" := PCellBorrow ["c"; "perm"] in                     (* PCell::borrow *)
    jump: "return" ["b"])%E.

  Local Definition permt := cell_points_to_ty (int_ty i32).
  Definition ret_shr : predl_trans' [at_locₛ (intₛ i32)] (at_locₛ (intₛ i32)) := λ post '-[b], post b.

  Lemma shr_cell_type ϝ α (k vr vq: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &shr{α} (int_ty i32)] } ret_shr]
        +[vr ◁ᵥ &shr{α} CUt; vq ◁ᵥ &shr{α} permt]
        (subst "return" k (subst "r" vr (subst "perm" vq shr_cell)))
        (λ post '-[(l, u); (_, (g', z))], λ mask π,
          u.2 -!! 0%fin = Some g' ∧ post (l +ₗ union_off CUL CUl 0, z) mask π)%type.
  Proof.
    rewrite /shr_cell. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]).
        eapply tctx_incl_trans; [apply tctx_ty_to_vplace|].
        eapply tctx_incl_trans; [apply tctx_vplace_unfold_shr|].
        apply (tctx_unfold_vplace_shr_union (UL:=CUL) _ _ vr α PHole +[cellt; u32t] [true; false]). }
      tyapply type_let.
      { eapply (type_share_place_instr _ _ _ vr (PShr α (PUnionF CUL +[cellt; u32t] Unone 0%fin
          (1%positive: ~~ cellₛ) PHole)) α (OfTy cellt) cellt);
          [done|by split|simpl; solve_typing..]. }
      { solve_typing. } { reflexivity. }
      iIntros (vc). simpl_subst.
      tyapply type_let.
      { apply (type_pcell_borrow_instr α (int_ty i32) vc vq). solve_typing. }
      { solve_typing. } { reflexivity. }
      iIntros (vb). simpl_subst.
      tyapply typed_body_tctx_incl. { eapply tctx_incl_tail. apply tctx_drop_vplace_shr. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [[l [cs [o0 [o1 []]]]] [[lq [g' z]] []]] mask π.
    rewrite /trans_upper /trans_tail /trans_lower /ret_shr. cbn - [union_merge syn_val syn_fval syn_fbytes_ok].
    intros (Hg & Hp). simpl in Hg. subst o0. split; [|split; [done|exact Hp]].
    intros j. inv_fin j; [by eexists|]. intros j. inv_fin j; [done|]. intros j. inv_fin j.
  Qed.

  (** A [MaybeUninit<PCell<i32>>]-like union [union MU { uninit: (), value: ManuallyDrop<PCell<i32>> }]
      (§7, example 3): a cell is written into the field [value] of the uninitialized union
      ([MaybeUninit::write]: a field write of the union leaf, [type_write_union_field_instr]),
      then taken out again ([assume_init_read]: U at [value], a typed move; the union is
      forgotten). *)
  Local Definition MUl : syn_typel := [unitₛ; cellₛ].
  Local Definition MUL := c_union_layout (syn_mty <$> MUl).
  Local Definition MUₛ := unionₛ MUL MUl.
  Local Definition MUt := union_ty MUL +[unit_ty; cellt].
  Local Notation MUnone := (+[None; None] : hlist (λ 𝔄, option (lty 𝔄)) MUl).

  (*
  ```
  fn maybe_uninit(mut m: Box<MaybeUninit<PCell<i32>>>, c: Box<PCell<i32>>,
                  mut s: Box<MaybeUninit<PCell<i32>>>) -> Box<PCell<i32>> {
      m.write(take(c));               // a field write of the cell into value
      *s = m.assume_init_read();      // U at value, a typed move, the union forgotten
      drop(c); drop(m); s
  }
  ```
  *)
  Definition maybe_uninit : expr := (
    let: "w" := !ᵐ{MInt i32} "c" in                             (* move *c out *)
    ("m" +ₗ #(union_off MUL MUl 1)) <-{MInt i32} "w";;          (* m.value = w *)
    (Skip;; Skip);;                                              (* m at value *)
    let: "y" := !ᵐ{MInt i32} ("m" +ₗ #(union_off MUL MUl 1)) in (* move m.value out *)
    "s" <-{MInt i32} "y";;                                       (* *s = y *)
    (Skip;; Skip);;                                              (* forget m *)
    (#☠;; delete [ #4; #4; "c"]);;                               (* drop c (moved out) *)
    (#☠;; delete [ #4; #4; "m"]);;                               (* drop m (forgotten) *)
    jump: "return" ["s"])%E.

  Lemma maybe_uninit_type ϝ (k vm vc vs: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ own_ty 4 cellt] } ret_cell]
        +[vm ◁ᵥ own_ty 4 MUt; vc ◁ᵥ own_ty 4 cellt; vs ◁ᵥ own_ty 4 (↯{4} 4)]
        (subst "return" k (subst "m" vm (subst "c" vc (subst "s" vs maybe_uninit))))
        (λ post '-[(_, m); (_, g); ((ls, _), _)], λ mask π,
          m.2 -!! 1%fin = None ∧ ∀ fb, post ((ls, fb), g) mask π)%type.
  Proof.
    rewrite /maybe_uninit. simpl_subst.
    tyapply typed_body_impl; last first. {
      (* move *c out *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_]). eapply (tctx_incl_frame_r +[_] +[_]).
        apply tctx_own_to_oplace. }
      tyapply type_let.
      { apply (type_move_place_instr _ _ _ vc (POwn 4 PHole) cellt). }
      { solve_typing. } { reflexivity. }
      iIntros (vw). simpl_subst.
      (* m.value = w: a field write of the cell into the union leaf (the old entries are leaked) *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_; _]). eapply (tctx_incl_frame_r +[_] +[_]).
        apply tctx_own_to_oplace. }
      tyapply type_seq.
      { apply (type_write_union_field_instr (UL:=MUL) _ _ _ vm vw (POwn 4 PHole) +[unit_ty; cellt] 1%fin).
        solve_typing. }
      { solve_typing. } { reflexivity. }
      (* (U): unfold m at value *)
      tyapply type_seq.
      { apply (type_unfold_oplace_union_instr (UL:=MUL) _ _ _ vm 4 PHole +[unit_ty; cellt] [false; true]);
          [apply (uapart_one MUL MUl _ 1%fin)=> j; inv_fin j; [by intros [=]|];
           intros j; inv_fin j; [done|]; intros j; inv_fin j|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* move m.value out *)
      tyapply type_let.
      { apply (type_move_place_instr _ _ _ vm (POwn 4 (PUnionF MUL +[unit_ty; cellt] MUnone 1%fin
          (1%positive: ~~ cellₛ) PHole)) cellt). }
      { solve_typing. } { reflexivity. }
      iIntros (vy). simpl_subst.
      (* *s = y *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_; _; _]). eapply (tctx_incl_frame_r +[_] +[_]).
        apply tctx_own_to_oplace. }
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vs vy (POwn 4 PHole) (OfTy (↯{4} 4)) cellt);
          [by apply pctx_wty_strong|apply uninit_resolve|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* forget m *)
      tyapply type_seq.
      { have HS : Sized MUₛ by vm_compute.
        apply (type_forget_place_instr (Sized0:=HS) _ _ _ vm (POwn 4 PHole)
          (UnionLty MUL +[unit_ty; cellt] +[None; Some (Moved cellt)])).
        cbn. tauto. }
      { solve_typing. } { reflexivity. }
      (* drop c, m *)
      tyapply type_seq.
      { apply (type_drop_oplace_instr _ _ _ vc 4 4 (Moved cellt) (const (const True)));
          [done|done|done|done|apply lty_resolve_just]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_drop_oplace_instr _ _ _ vm 4 4 (Moved MUt) (const (const True)));
          [done|done|done|done|apply lty_resolve_just]. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl. { apply tctx_oplace_to_own. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [[[lm bm] m] [[[lc bc] g] [[[ls bsy] y] []]]] mask π.
    rewrite /trans_upper /trans_tail /trans_lower /ret_cell. cbn - [union_merge syn_val syn_fval syn_fbytes_ok ucanon_f].
    intros [_ Hp]. split.
    { (* the valid entries of m other than value have no cells *)
      intros j Hne _.
      have -> : j = 0%fin.
      { apply fin_to_nat_inj. have := fin_to_nat_lt j.
        have : fin_to_nat j ≠ 1%nat by intros H; apply Hne, fin_to_nat_inj.
        rewrite /MUl /=. lia. }
      by vm_compute. }
    intros fb _ _. split; [done|]. intros. apply Hp.
  Qed.
End union_cells.
