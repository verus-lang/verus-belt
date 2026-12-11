From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int uninit value_ctx own uniq_bor place_own place_opened place_write place_forget place_forget_gen slice_ty uninit_lm.
From lrust.typing Require Import tyapply.
From lrust.lang Require Import lang notation new_delete.
Set Default Proof Using "Type".

(** * Forgetting places ([typing/place_forget.v])

  A compound place is forgotten into a moved-out leaf of its folded type
  ([type_forget_place_instr]) or, on an owned path, into an uninitialized leaf of its size
  ([type_forget_oplace_uninit_instr]); its ghost ownership (the pointees of its boxes
  included) is leaked. An unsized place at a fat position, a slice leaf or a slice place,
  becomes uninitialized memory of the layout of a slice, at its length
  ([type_forget_oplace_uninit_gen_instr]). *)

Section place_forget.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  (* [P]: a [repr(C)] struct of two [i32]. *)
  Local Definition Pl : syn_typel := [intₛ i32; intₛ i32].
  Local Definition PL := c_layout [MInt i32; MInt i32].
  Local Definition Pt := struct_ty PL +[i32t; i32t].
  (* [B]: a [repr(C)] struct of a [Box<i32>] and an [i32]. *)
  Local Definition boxt := own_ty 4 i32t.
  Local Definition BL := c_layout [MPtr; MInt i32].
  Local Definition Bt := struct_ty BL +[boxt; i32t].

  Local Notation E := ([]: elctx).

  (** A struct one of whose fields has been moved out, in a box, becomes a moved-out leaf. *)
  Lemma forget_struct L I p :
    typed_instr E L I +[p ◁ₗown{8} StructLty PL +[OfTy i32t; Moved i32t]] (Seq Skip Skip)
      (const +[p ◁ₗown{8} Moved Pt])
      (λ post '-[x], λ mask π, ∀ y, post -[((x.1.1, y), x.2)] mask π).
  Proof.
    apply (type_forget_place_instr _ _ _ p (POwn 8 PHole) (StructLty PL +[OfTy i32t; Moved i32t])).
    solve_lty_forget.
  Qed.

  (** The same struct becomes uninitialized memory of its size and alignment. *)
  Lemma forget_struct_uninit L I p :
    typed_instr E L I +[p ◁ₗown{8} StructLty PL +[OfTy i32t; Moved i32t]] (Seq Skip Skip)
      (const +[p ◁ₗown{8} OfTy (↯{4} 8)])
      (λ post '-[x], λ mask π, ∀ bs, length bs = 8%nat →
        post -[(((x.1.1.1, list_inserts 0 (inr <$> bs) x.1.1.2), ()), x.2)] mask π).
  Proof.
    apply (type_forget_oplace_uninit_instr _ _ _ p 8 PHole (StructLty PL +[OfTy i32t; Moved i32t]));
      [done|solve_lty_forget].
  Qed.

  (** A struct with an unfolded box: the pointee of the box is leaked, the bytes of the
      pointer are kept. *)
  Lemma forget_struct_box L I p :
    typed_instr E L I +[p ◁ₗown{16} StructLty BL +[OwnPtrLty 4 (OfTy i32t); OfTy i32t]]
      (Seq Skip Skip) (const +[p ◁ₗown{16} Moved Bt])
      (λ post '-[x], λ mask π, ∀ y, post -[((x.1.1, y), x.2)] mask π).
  Proof.
    apply (type_forget_place_instr _ _ _ p (POwn 16 PHole)
      (StructLty BL +[OwnPtrLty 4 (OfTy i32t); OfTy i32t])).
    solve_lty_forget.
  Qed.

  (** The same struct becomes uninitialized memory of its size and alignment (those of a
      pointer and an [i32], left symbolic). *)
  Local Notation Bₛ := (structₛ BL [boxₛ (intₛ i32); intₛ i32]).
  Lemma forget_struct_box_uninit L I p :
    typed_instr E L I +[p ◁ₗown{16} StructLty BL +[OwnPtrLty 4 (OfTy i32t); OfTy i32t]]
      (Seq Skip Skip) (const +[p ◁ₗown{16} OfTy (↯{syn_align Bₛ} (syn_bsize Bₛ))])
      (λ post '-[x], λ mask π, ∀ bs, length bs = syn_bsize Bₛ →
        post -[(((x.1.1.1, list_inserts 0 (inr <$> bs) x.1.1.2), ()), x.2)] mask π).
  Proof.
    apply (type_forget_oplace_uninit_instr _ _ _ p 16 PHole
      (StructLty BL +[OwnPtrLty 4 (OfTy i32t); OfTy i32t])); [done|solve_lty_forget].
  Qed.

  (** An opened field below a unique borrow: [q: &mut (P, i32)] with [q.0] opened and its
      contents unfolded, one of its fields moved out. The contents are forgotten into a
      moved-out leaf, which can then be re-initialized and the field closed
      ([design_docs/opened-leaves.md]). (They cannot become uninitialized: the type of the
      contents of an opened node is that of its folded type.) *)
  Local Definition QL := c_layout [syn_mty (structₛ PL Pl); MInt i32].
  Local Notation κl κ := ([(κ, [])]: list (lft * list lft)).
  Local Notation Ko κ := (PUniq κ (PField QL +[] (POpened Pt κ (κl κ) PHole) +[OfTy i32t])).
  Lemma forget_opened_field κ L I p :
    typed_instr E L I +[p ◁ₗ pctx_plug (Ko κ) (StructLty PL +[OfTy i32t; Moved i32t])]
      (Seq Skip Skip) (const +[p ◁ₗ pctx_plug (Ko κ) (Moved Pt)])
      (λ post '-[x], λ mask π, ∀ y, post -[(pctx_set (Ko κ) x.1 y, x.2)] mask π).
  Proof.
    apply (type_forget_place_instr _ _ _ p (Ko κ) (StructLty PL +[OfTy i32t; Moved i32t])).
    solve_lty_forget.
  Qed.

  (*
  ```
  fn reset(mut x: Box<P>, y: P) -> Box<P> {
      // x.1 has been moved out
      forget( *x);  // *x is moved-out
      *x = y;       // re-initialize it
      x
  }
  ```
  *)
  Local Definition Pₛ := structₛ PL Pl.
  Definition reset_b : expr := (
    (Skip;; Skip);;                    (* forget *x *)
    "x" <-{ty_mty Pt} "y";;            (* *x = y *)
    jump: "return" ["x"])%E.

  Definition ret_box : predl_trans' [boxₛ Pₛ] (boxₛ Pₛ) := λ post '-[r], post r.

  Lemma reset_type ϝ (k vx vy: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ own_ty 8 Pt] } ret_box]
        +[vx ◁ₗown{8} StructLty PL +[OfTy i32t; Moved i32t]; vy ◁ᵥ Pt]
        (subst "return" k (subst "x" vx (subst "y" vy reset_b)))
        (λ post '-[(((l, _), _), _); b], λ mask π, (∀ fb, post ((l, fb), b) mask π)%type).
  Proof.
    rewrite /reset_b. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq.
      { apply (type_forget_place_instr _ _ _ vx (POwn 8 PHole) (StructLty PL +[OfTy i32t; Moved i32t])).
        solve_lty_forget. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vx vy (POwn 8 PHole) (Moved Pt) Pt);
          [by apply pctx_wty_moved|apply lty_wres_moved|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl. { apply tctx_oplace_to_own. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [[[[l bs] x] ζm] [b []]] mask π Hspec.
    rewrite /trans_upper /trans_tail /trans_lower /ret_box /=. intros y _ fb _. apply Hspec.
  Qed.
  (** A box of a slice, as a leaf and as a slice place, becomes uninitialized memory of the
      layout of a slice of [i32], at its length. *)
  Lemma forget_slice_uninit L I p :
    typed_instr E L I +[p ◁ₗown{0} OfTy (slice_ty i32t)] (Seq Skip Skip)
      (const +[p ◁ₗown{0} OfTy (uninit (syn_ulm (sliceₛ (intₛ i32))))])
      (λ post '-[x], λ mask π, ∀ bs, length bs = syn_vbsize (𝔄:=sliceₛ (intₛ i32)) x.1.2 →
        post -[(((x.1.1.1, list_inserts 0 (inr <$> bs) x.1.1.2),
          uninit_of (𝔅:=sliceₛ (intₛ i32)) x.1.2), x.2)] mask π).
  Proof.
    apply (type_forget_oplace_uninit_gen_instr _ _ _ p 0 PHole (OfTy (slice_ty i32t)));
      [done|done|by right].
  Qed.

  Lemma forget_slice_place_uninit L I p :
    typed_instr E L I +[p ◁ₗown{0} SliceLty i32t] (Seq Skip Skip)
      (const +[p ◁ₗown{0} OfTy (uninit (syn_ulm (sliceₛ (intₛ i32))))])
      (λ post '-[x], λ mask π, ∀ bs, length bs = syn_vbsize (𝔄:=sliceₛ (intₛ i32)) x.1.2 →
        post -[(((x.1.1.1, list_inserts 0 (inr <$> bs) x.1.1.2),
          uninit_of (𝔅:=sliceₛ (intₛ i32)) x.1.2), x.2)] mask π).
  Proof.
    apply (type_forget_oplace_uninit_gen_instr _ _ _ p 0 PHole (SliceLty i32t));
      [done|done|by right].
  Qed.
End place_forget.
