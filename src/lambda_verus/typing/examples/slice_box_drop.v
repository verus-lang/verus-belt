From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int uninit value_ctx own slice uniq_bor place_resolve
  place_read place_write place_opened subtype.
From lrust.typing Require Import uniq_util tyapply place_fat place_proj_cases place_puniq
  slice_uniq_place slice_elem_place slice_focus_place minirust_ops.
From lrust.lang Require Import lang notation new_delete.
Set Default Proof Using "Type".

(** * Drop-and-replace of a box in an element of a uniform slice place
([design_docs/slice-unfold-d8-design.md], §3.3, b3)

[replace_box] assigns [v[i].0 = Box::new(3)] for [v: &mut [(Box<u64>, u64)]]. MIR drops the old
box in place, then writes the new one; both happen in the focus form ([SliceAtLty]): the element
[i] is focused, its field [.0] is opened below the unique borrow ([type_open_vplace_instr], at the
lifetime [ϝ] of the function), the old box is moved out (a moved-out leaf below the opened node) and freed,
the new box is written into the moved-out leaf, and the field is closed again; then the element
is unfocused. No rule specific to slices is needed besides the focus. *)

Section slice_box_drop.
  Context `{!typeG Σ}.

  Notation u64t := (int_ty u64).
  Notation u64ₛ := (intₛ u64).
  Notation bxt := (own_ty (ty_bsize u64t) u64t).
  Notation bxₛ := (boxₛ u64ₛ).
  Local Definition PL := c_layout [syn_mty bxₛ; MInt u64].
  Local Definition Pl := [bxₛ; u64ₛ].
  Local Definition Pt := struct_ty PL +[bxt; u64t].
  Local Definition Pₛ := structₛ PL Pl.
  Local Definition P0 : lty Pₛ := StructLty PL (hmap (λ _ ty, OfTy ty) (+[bxt; u64t] : typel Pl)).
  (** A default value of an element. *)
  Local Definition dflt : ~~ Pₛ := -[((inhabitant, []), 0%Z); 0%Z].

  Local Notation κl κ := ([(κ, [])]: list (lft * list lft)).
  (** The field [.0] of the focused element [i]. *)
  Notation Kel vi := (PSliceAt P0 (VariableLength (of_val vi)) dflt (PField PL +[] PHole +[OfTy u64t])).
  (** The contents of the opened field [.0] of the focused element [i]. *)
  Notation Kelo vi κ := (PSliceAt P0 (VariableLength (of_val vi)) dflt
    (PField PL +[] (POpened bxt κ (κl κ) PHole) +[OfTy u64t])).
  (** The place [v[i].0] of the referent of the pointer [v]. *)
  Notation fst0 v i := ((PEIndex (VariableLength i) (syn_bsize Pₛ) ((PEVal v) .*{sliceₛ Pₛ}))
    .[struct_offset PL Pl 0]).

  Lemma Kelo_uniq_vexpr α κ (va vi: val) : pctx_vexpr (PUniq α (Kelo vi κ)) va = pe_addr (fst0 va vi).
  Proof. done. Qed.

  (** The values of the pairs [xs] as Rust sees them: the pointee of the box [.0] and the field
      [.1]. *)
  Local Definition vals (xs: list (~~ Pₛ)) : list (Z * Z) := (λ x, ((phd x).2, phd (ptl x))) <$> xs.

  (*
  ```
  fn replace_box<'a>(v: &'a mut [(Box<u64>, u64)], i: usize) -> &'a mut [(Box<u64>, u64)] {
      v[i].0 = Box::new(3);   // MIR: _t = Box::new(3); drop(( *v)[i].0); ( *v)[i].0 = move _t
      v
  }
  ```
  *)
  Definition replace_box : expr := (
    Skip;;                                                           (* v as a place *)
    Seq Skip Skip;;                                                  (* the elements of *v unfolded *)
    let: "t" := Alloc #8 #8 in                                       (* Box::new(3): allocate *)
    let: "three" := MLit (VInt 3) in
    pe_addr (PEAt "t") <-{MInt u64} "three";;            (* Box::new(3): initialize *)
    Seq Skip Skip;;                                                  (* focus on v[i] *)
    Seq Skip Skip;;                                                  (* v[i].0 opened *)
    let: "o" := !ᵐ{syn_mty bxₛ} (pe_addr (fst0 "v" "i")) in         (* drop(( *v)[i].0): moved out *)
    (#☠;; delete [ #8; #8; "o"]);;                                   (* ... and freed *)
    pe_addr (fst0 "v" "i") <-{syn_mty bxₛ} "t";;                      (* ( *v)[i].0 = move t *)
    Seq Skip Skip;;                                                  (* v[i].0 closed *)
    Seq Skip Skip;;                                                  (* unfocus *)
    Seq Skip Skip;;                                                  (* the elements folded *)
    Skip;;                                                           (* v as a borrow *)
    jump: "return" ["v"])%E.

  Definition ret_v : predl_trans' [uniq_borₛ (sliceₛ Pₛ)] (uniq_borₛ (sliceₛ Pₛ)) := λ post '-[a], post a.

  (** RustHorn's specification on the values as Rust sees them: the returned borrow has the
      current value of [v] with the pointee of the box of the element [i] at [3], and the final
      value of [v]. *)
  Definition replace_box_spec : predl_trans' [uniq_borₛ (sliceₛ Pₛ); intₛ usize] (uniq_borₛ (sliceₛ Pₛ)) :=
    λ post '-[a; i], λ mask π, (Z.to_nat i < length (uniq_bor_current a))%nat ∧
      ∀ a': ~~ (uniq_borₛ (sliceₛ Pₛ)),
        vals (uniq_bor_current a') = imap (λ j (x: Z * Z), if decide (j = Z.to_nat i)
          then (3%Z, x.2) else x) (vals (uniq_bor_current a)) →
        uniq_bor_future a π = uniq_bor_future a' π →
        post a' mask π.

  Lemma replace_box_type ϝ α (kr va vi: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [kr ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} (slice_ty Pt)] } ret_v]
        +[va ◁ᵥ &uniq{α} (slice_ty Pt); vi ◁ᵥ int_ty usize]
        (subst "return" kr (subst "v" va (subst "i" vi replace_box))) replace_box_spec.
  Proof.
    rewrite /replace_box. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_slice_to_vplace_instr _ _ _ va α Pt). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_vplace_slice_unfold_struct_instr _ _ _ va PL (PUniq α PHole)
          (+[bxt; u64t] : typel Pl)); [done|solve_typing]).
      (* Box::new(3) *)
      tyapply (type_new_bytes 8 8); [lia|by exists 3%nat|apply int_in_range_isize_small; lia|done|].
      iIntros (vt). pe_simpl_subst.
      tylet (apply (type_val_int_instr u64); apply (bool_decide_unpack _); by vm_compute).
      iIntros (v3); pe_simpl_subst.
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_]). eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_own_to_oplace. }
      tyseq (eapply (type_write_place_instr _ _ _ vt v3 (PLocal 8 PHole) (OfTy (↯{8} 8)) u64t);
          [by apply pctx_wty_strong|apply resolve_just|solve_typing]).
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] _). apply tctx_oplace_to_own. }
      (* v[i] focused *)
      tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ va (PUniq α PHole) PHole P0 vi);
          [done|done|by intros|done|done|done|solve_typing]).
      cbn [pctx_plug].
      (* v[i].0 opened, at the lifetime ϝ of the function *)
      tyapply type_seq_with_inv.
      { apply (type_open_vplace_instr _ _ _ _ va (PUniq α (Kel vi)) (OfTy bxt) ϝ (κl ϝ)); [done|done| | | |].
        - eapply (lctx_lft_alive_count_local' _ _ _ _ 0 0); [done|apply lctx_lft_alive_count_nil|done|done].
        - solve_typing.
        - solve_typing.
        - solve_lty_wf_to. }
      { solve_typing. } { reflexivity. }
      (* drop(( *v)[i].0): the old box moved out below the opened node, then freed *)
      tylet (rewrite -(Kelo_uniq_vexpr α ϝ va vi);
        apply (type_move_place_instr _ _ _ va (PUniq α (Kelo vi ϝ)) bxt); solve_typing).
      iIntros (vo). pe_simpl_subst.
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] _). apply tctx_own_to_oplace. }
      tyseq (apply (type_drop_oplace_instr _ _ _ vo 8 8 (OfTy u64t) (const (const True)));
          [done|done|done|done|apply lty_resolve_just]).
      (* ( *v)[i].0 = move t *)
      tyseq (rewrite -(Kelo_uniq_vexpr α ϝ va vi);
        eapply (type_write_place_instr _ _ _ va vt (PUniq α (Kelo vi ϝ)) (Moved bxt) bxt);
          [by apply pctx_wty_moved|apply lty_wres_moved|solve_typing]).
      (* v[i].0 closed *)
      tyapply type_seq_with_inv.
      { apply (type_close_vplace_instr _ _ _ _ va (PUniq α (Kel vi)) (OfTy bxt) bxt ϝ (κl ϝ));
          [done|done|done| | |].
        - by eapply (llctx_release_cons _ _ 0); [|apply llctx_release_nil].
        - solve_typing.
        - solve_lty_wf_to. }
      { solve_typing. } { reflexivity. }
      (* unfocus; the elements folded; v as a borrow *)
      tyseq (apply (type_vplace_slice_unfocus_instr _ _ _ va (PUniq α PHole) PHole P0 (VariableLength vi));
          [done|done|done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_fold_struct_instr _ _ _ va PL (PUniq α PHole)
          (+[bxt; u64t] : typel Pl)); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_to_uniq_instr _ _ _ va α Pt); solve_typing).
      ty_jump_ret.
    }
    intros post [a [i []]] mask π. simpl.
    rewrite /trans_upper /trans_tail /trans_lower /ret_v /=.
    destruct a as [[[[[la xsa] ξa] da] ga] idxa]. cbn [uniq_bor_current] in *.
    intros [Hi Hspec] l _ _ fb _. split; [exact Hi|].
    set kk := match eval_path vi with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    intros Hk _ _ fb0 _ d g idx. apply Hspec.
    - cbn [uniq_bor_current uniq_bor_set_current uniq_bor_set_meta].
      have Hkl : (kk < length xsa)%nat by rewrite Hk.
      rewrite nth_list_insert; [|done]. rewrite list_insert_insert /vals list_fmap_insert.
      apply list_eq=> j. rewrite list_lookup_imap list_lookup_fmap.
      destruct (decide (j = kk)) as [->|Hj].
      + rewrite list_lookup_insert; [|by rewrite length_fmap].
        destruct (lookup_lt_is_Some_2 xsa kk Hkl) as [x Hx]. rewrite Hx /= decide_True; [|done].
        rewrite (nth_lookup_Some _ _ _ _ Hx). destruct x as [x0 [x1 []]]. done.
      + rewrite list_lookup_insert_ne; [|done]. rewrite list_lookup_fmap.
        rewrite -option_fmap_compose. apply option_fmap_ext=> x /=. rewrite decide_False; [done|by rewrite -Hk].
    - rewrite !uniq_bor_future_eq. apply (uniq_prvar_app_irrel (𝔄:=sliceₛ Pₛ)).
  Qed.
End slice_box_drop.
