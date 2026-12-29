From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int value_ctx own slice uniq_bor place_resolve
  place_read place_write.
From lrust.typing Require Import uniq_util tyapply place_fat place_proj_cases place_puniq place_view
  place_res_rslv slice_uniq_place slice_elem_place slice_focus_place slice_absorb_place minirust_ops.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * Unique borrows inside the elements of a uniform slice place

[incr_ref] writes through the unique borrow [a[i].0] of [a: &mut [(&mut u64, u64)]]: the element
[i] focused, its field [.0] unfolded in the focused element only ([type_unfold_vplace_uniq_instr]
at the hole of the focus), the referent read and written, the borrow folded back and the element
unfocused; [a] is given up.

[bump_other] does the same for the element [k] while [a[i].1] is borrowed: the column [.1]
blocked by the absorb, the element [k] focused by the [_blk] focus, [a[k].0] unfolded, written
through and folded back in the focused element. Neither needs a new rule. *)

Section slice_uniq_elem.
  Context `{!typeG Σ}.

  Notation u64t := (int_ty u64).
  Notation u64ₛ := (intₛ u64).
  Local Definition ML := c_layout [syn_mty (uniq_borₛ u64ₛ); MInt u64].
  Local Definition Ml := [uniq_borₛ u64ₛ; u64ₛ].
  Local Definition Mt β := struct_ty ML (+[(&uniq{β} u64t)%T; u64t] : typel Ml).
  Local Definition Mₛ := structₛ ML Ml.
  Local Definition M0 β : lty Mₛ := StructLty ML (hmap (λ _ ty, OfTy ty) (+[(&uniq{β} u64t)%T; u64t] : typel Ml)).

  (** The field [.0] of a pair. *)
  Notation Kf0 := (PField ML +[] PHole +[OfTy u64t]).
  (** The field [.0] of the focused element [i] (a default value of the element). *)
  Notation Kel β vi wd := (PSliceAt (M0 β) (VariableLength (of_val vi)) (wd: ~~ Mₛ) Kf0).
  (** The referent of the field [.0] of the focused element [i]. *)
  Notation Kref β vi wd := (PSliceAt (M0 β) (VariableLength (of_val vi)) (wd: ~~ Mₛ)
    (PField ML +[] (PUniq β PHole) +[OfTy u64t])).
  Notation fst a i := ((PEIndex (VariableLength i) (syn_bsize Mₛ) ((PEVal a) .*{sliceₛ Mₛ}))
    .[struct_offset ML Ml 0]).
  Notation rf a i := ((fst a i) .*{u64ₛ}).

  Lemma Kref_uniq_vexpr α β (va vi: val) wd :
    pctx_vexpr (PUniq α (Kref β vi wd)) va = pe_addr (rf va vi).
  Proof. done. Qed.

  (*
  ```
  fn incr_ref<'a, 'b>(a: &'a mut [(&'b mut u64, u64)], i: usize) -> u64 {
      *a[i].0 = ( *a[i].0 ).wrapping_add(1);   // *a[i].0 += 1, without the overflow check
      *a[i].0
  }
  ```
  (The index is evaluated once.)
  *)
  Definition incr_ref : expr := (
    Skip;;                                                           (* a as a place *)
    Seq Skip Skip;;                                                  (* the elements of *a unfolded *)
    Seq Skip Skip;;                                                  (* focus on a[i] *)
    Seq Skip Skip;;                                                  (* a[i].0 unfolded *)
    let: "t" := !ᶜ{MInt u64} (pe_addr (rf "a" "i")) in let: "one" := MLit (VInt 1) in
    let: "u" := BinOp (IntOp IAdd u64) "t" "one" in pe_addr (rf "a" "i") <-{MInt u64} "u";;
    let: "w" := !ᶜ{MInt u64} (pe_addr (rf "a" "i")) in               (* *a[i].0 *)
    Seq Skip Skip;;                                                  (* a[i].0 folded *)
    Seq Skip Skip;;                                                  (* unfocus *)
    (Skip;; #☠);;                                                    (* give up a *)
    jump: "return" ["w"])%E.

  Definition ret_w : predl_trans' [u64ₛ] u64ₛ := λ post '-[w], post w.

  (** RustHorn's specification: the result is the incremented referent [v'] of [a[i].0], and the
      final value of [a] is its current value with the current value of [a[i].0] set to [v'] (its
      final value unchanged). *)
  Definition incr_ref_spec (wd: ~~ Mₛ) : predl_trans' [uniq_borₛ (sliceₛ Mₛ); intₛ usize] u64ₛ :=
    λ post '-[a; i], λ mask π, (Z.to_nat i < length (uniq_bor_current a))%nat ∧
      let r : ~~ (uniq_borₛ u64ₛ) := phd (nth (Z.to_nat i) (uniq_bor_current a) wd) in
      let n : ~~ u64ₛ := phd (ptl (nth (Z.to_nat i) (uniq_bor_current a) wd)) in
      let v' := int_wrap u64 (uniq_bor_current r + 1) in
      (uniq_bor_future a π = <[Z.to_nat i := -[(v', (vπ r π).2); vπ n π]]>
          ((λ y: ~~ Mₛ, vπ y π) <$> uniq_bor_current a) →
        post v' mask π).

  Lemma incr_ref_type ϝ α β (kr va vi: val) (wd: ~~ Mₛ) :
    ⊢ typed_body [ϝ ⊑ₑ α; α ⊑ₑ β] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [kr ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 1, +[vhd v ◁ᵥ u64t] } ret_w]
        +[va ◁ᵥ &uniq{α} (slice_ty (Mt β)); vi ◁ᵥ int_ty usize]
        (subst "return" kr (subst "a" va (subst "i" vi incr_ref))) (incr_ref_spec wd).
  Proof.
    rewrite /incr_ref. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_slice_to_vplace_instr _ _ _ va α (Mt β)). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_vplace_slice_unfold_struct_instr _ _ _ va ML (PUniq α PHole)
          (+[(&uniq{β} u64t)%T; u64t] : typel Ml)); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ va (PUniq α PHole) PHole (M0 β) vi);
          [done|done|by intros|done|done|done|solve_typing]).
      cbn [pctx_plug].
      tyseq (apply (type_unfold_vplace_uniq_instr _ _ _ va (PUniq α (Kel β vi wd)) u64t β); solve_typing).
      cbn [pctx_plug].
      tylet (rewrite -(Kref_uniq_vexpr α β va vi wd); apply (type_read_place_instr _ _ _ va (PUniq α (Kref β vi wd))
          (OfTy u64t) u64t static); [by constructor|apply _|solve_typing|solve_typing]).
      iIntros (vt); pe_simpl_subst.
      tylet (apply (type_val_int_instr u64); apply (bool_decide_unpack _); by vm_compute).
      iIntros (v1); pe_simpl_subst.
      tylet (apply (type_add_instr u64 vt v1)).
      iIntros (vu); pe_simpl_subst.
      tyseq (rewrite -(Kref_uniq_vexpr α β va vi wd); eapply (type_write_place_instr _ _ _ va vu (PUniq α (Kref β vi wd))
          (OfTy u64t) u64t); [by apply pctx_wty_same|apply resolve_just|solve_typing]).
      cbn [pctx_plug].
      tylet (rewrite -(Kref_uniq_vexpr α β va vi wd); apply (type_read_place_instr _ _ _ va (PUniq α (Kref β vi wd))
          (OfTy u64t) u64t static); [by constructor|apply _|solve_typing|solve_typing]).
      iIntros (vw); pe_simpl_subst.
      tyseq (apply (type_fold_vplace_uniq_instr _ _ _ va (PUniq α (Kel β vi wd)) u64t β); solve_typing).
      cbn [pctx_plug].
      tyseq (apply (type_vplace_slice_unfocus_instr _ _ _ va (PUniq α PHole) PHole (M0 β) (VariableLength vi));
          [done|done|done|done|solve_typing]).
      tyseq (apply (type_giveup_vplace_uniq_instr _ _ _ va α (SliceLty (M0 β)));
          [solve_typing|simpl; solve_typing|done]).
      ty_jump_ret.
    }
    intros post [a [i []]] mask π. simpl.
    intros [Hi Hspec]. rewrite /trans_upper /trans_tail /ret_w /=.
    set ii := match eval_path vi with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    split; [exact Hi|]. intros Hii _ fb _ d g idx Hfin.
    destruct a as [[[[[la ys] ξa] da] ga] ia]. cbn [uniq_bor_current uniq_bor_set_current] in *.
    destruct (lookup_lt_is_Some_2 ys (Z.to_nat i) Hi) as [[[[[[[lr cr] ξr] dr] gr] ir] [n []]] Hp].
    have Hn : nth (Z.to_nat i) ys wd = -[(lr, cr, ξr, dr, gr, ir); n] by apply nth_lookup_Some.
    rewrite Hii in Hfin |- *. rewrite Hn in Hspec Hfin |- *. cbn [phd ptl] in *.
    rewrite !nth_list_insert in Hfin |- *; [|rewrite ?length_insert; exact Hi..].
    cbn [phd ptl uniq_bor_set_current uniq_bor_current uniq_bor_set_meta] in *.
    rewrite !list_insert_insert in Hfin.
    apply Hspec. rewrite uniq_bor_future_eq in Hfin. rewrite (uniq_prvar_app_irrel _ ys) in Hfin.
    rewrite uniq_bor_future_eq Hfin.
    apply list_eq=> k. rewrite list_lookup_fmap list_lookup_imap.
    destruct (decide (k = Z.to_nat i)) as [->|Hk].
    - rewrite list_lookup_insert ?length_fmap //. rewrite list_lookup_insert ?length_fmap //.
      simpl. apply (f_equal (λ z: Z, Some -[(int_wrap u64 (cr + 1), z); n])).
      exact (uniq_prvar_fst_irrel (𝔄:=u64ₛ) (int_wrap u64 (cr + 1)) cr ξr π).
    - rewrite !list_lookup_insert_ne // list_lookup_fmap.
      destruct (ys !! k) as [[[[[[[l0 c0] ξ0] ?] ?] ?] [m0 []]]|] eqn:Hyk; rewrite ?Hyk; simpl; [|reflexivity].
      apply (f_equal (λ z: Z, Some -[(c0, z); m0])). exact (uniq_prvar_fst_irrel (𝔄:=u64ₛ) _ _ ξ0 π).
  Qed.

  (** ** A blocked column next to a column of unique borrows: [bump_other] *)

  (** The field [.1] of a pair. *)
  Notation Kf1 β := (PField ML +[OfTy (uniq_ty β u64t)] PHole +[]).
  Notation Kel1 β vi wd := (PSliceAt (M0 β) (VariableLength (of_val vi)) (wd: ~~ Mₛ) (Kf1 β)).
  Notation snd a i := ((PEIndex (VariableLength i) (syn_bsize Mₛ) ((PEVal a) .*{sliceₛ Mₛ}))
    .[struct_offset ML Ml 1]).
  (** The element type with the column [.1] blocked at [α]. *)
  Notation S1 α β := (pctx_plug (Kf1 β) (UniqBlocked u64t α)).
  (** The referent of the field [.0] of the focused element [k] there. *)
  Notation Kref1 α β vk wd := (PSliceAt (S1 α β) (VariableLength (of_val vk)) (wd: ~~ Mₛ)
    (PField ML +[] (PUniq β PHole) +[UniqBlocked u64t α])).
  Notation Kel0 α β vk wd := (PSliceAt (S1 α β) (VariableLength (of_val vk)) (wd: ~~ Mₛ)
    (PField ML +[] PHole +[UniqBlocked u64t α])).

  Lemma Kel1_uniq_vptr α β (va vi: val) wd : pctx_vptr (PUniq α (Kel1 β vi wd)) va = pe_ptr (snd va vi).
  Proof. done. Qed.
  Lemma Kref1_uniq_vexpr α β (va vk: val) wd :
    pctx_vexpr (PUniq α (Kref1 α β vk wd)) va = pe_addr (rf va vk).
  Proof. done. Qed.

  (*
  ```
  fn bump_other<'a, 'b>(a: &'a mut [(&'b mut u64, u64)], i: usize, k: usize) -> &'a mut u64 {
      let y = &mut a[i].1;
      *a[k].0 = ( *a[k].0 ).wrapping_add(1);   // *a[k].0 += 1, while a[i].1 is borrowed
      y
  }
  ```
  *)
  Definition bump_other : expr := (
    Skip;;                                                           (* a as a place *)
    Seq Skip Skip;;                                                  (* the elements of *a unfolded *)
    Seq Skip Skip;;                                                  (* focus on a[i] *)
    let: "y" := &ᵘ (pe_ptr (snd "a" "i")) in                         (* &mut a[i].1 *)
    Seq Skip Skip;;                                                  (* absorb *)
    skips 2 (Seq Skip Skip);;                                        (* focus on a[k] *)
    Seq Skip Skip;;                                                  (* a[k].0 unfolded *)
    let: "t" := !ᶜ{MInt u64} (pe_addr (rf "a" "k")) in let: "one" := MLit (VInt 1) in
    let: "u" := BinOp (IntOp IAdd u64) "t" "one" in pe_addr (rf "a" "k") <-{MInt u64} "u";;
    Seq Skip Skip;;                                                  (* a[k].0 folded *)
    Seq Skip Skip;;                                                  (* unfocus *)
    (Skip;; #☠);;                                                    (* give up a *)
    jump: "return" ["y"])%E.

  Definition ret_y : predl_trans' [uniq_borₛ u64ₛ] (uniq_borₛ u64ₛ) := λ post '-[y], post y.

  (** The list of pairs [xs] with the current value of the referent of [.0] of element [k]
      incremented (wrapping). *)
  Local Definition incr_ref_at (xs: list (~~ Mₛ)) (k: nat) : list (~~ Mₛ) :=
    match xs !! k with
    | Some p => <[k := -[uniq_bor_set_current (𝔄:=u64ₛ) (phd p)
        (int_wrap u64 (uniq_bor_current (𝔄:=u64ₛ) (phd p) + 1)); phd (ptl p)]]> xs
    | None => xs
    end.

  (** RustHorn's specification: the result is a borrow [y] of [a[i].1]; the final value of [a] is
      its current value with the current value of [a[k].0] incremented and [a[i].1] at the final
      value of [y]. *)
  Definition bump_other_spec (wd: ~~ Mₛ) :
      predl_trans' [uniq_borₛ (sliceₛ Mₛ); intₛ usize; intₛ usize] (uniq_borₛ u64ₛ) :=
    λ post '-[a; i; k], λ mask π, (Z.to_nat i < length (uniq_bor_current a))%nat ∧
      (Z.to_nat k < length (uniq_bor_current a))%nat ∧
      ∀ y: ~~ (uniq_borₛ u64ₛ),
        uniq_bor_current y = phd (ptl (nth (Z.to_nat i) (uniq_bor_current a) wd)) →
        uniq_bor_future a π = imap (λ j (x: ~~ Mₛ), -[vπ (𝔄:=uniq_borₛ u64ₛ) (phd x) π; if decide (j = Z.to_nat i)
          then uniq_bor_future y π else phd (ptl x)]) (incr_ref_at (uniq_bor_current a) (Z.to_nat k)) →
        post y mask π.

  Lemma bump_other_type ϝ α β (kr va vi vk: val) (wd: ~~ Mₛ) :
    ⊢ typed_body [ϝ ⊑ₑ α; α ⊑ₑ β] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [kr ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} u64t] } ret_y]
        +[va ◁ᵥ &uniq{α} (slice_ty (Mt β)); vi ◁ᵥ int_ty usize; vk ◁ᵥ int_ty usize]
        (subst "return" kr (subst "a" va (subst "i" vi (subst "k" vk bump_other))))
        (bump_other_spec wd).
  Proof.
    rewrite /bump_other. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_slice_to_vplace_instr _ _ _ va α (Mt β)). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_vplace_slice_unfold_struct_instr _ _ _ va ML (PUniq α PHole)
          (+[(&uniq{β} u64t)%T; u64t] : typel Ml)); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ va (PUniq α PHole) PHole (M0 β) vi);
          [done|done|by intros|done|done|done|solve_typing]).
      cbn [pctx_plug].
      tylet (rewrite -(Kel1_uniq_vptr α β va vi wd); apply (type_borrow_place_instr _ _ _ va (PUniq α (Kel1 β vi wd)) α u64t);
          [done|solve_typing|simpl; solve_typing..]).
      iIntros (vy); pe_simpl_subst.
      cbn [pctx_plug].
      tyseq (apply (type_vplace_slice_absorb_instr _ _ _ va (PUniq α PHole) (Kf1 β) u64t α (VariableLength vi));
          [done|done|done|done|left; by eexists|solve_typing]).
      tyseq (apply (type_vplace_slice_focus_blk_path_instr _ _ _ va (PUniq α PHole) PHole (S1 α β) vk);
          [done|done|done|left; by eexists|done|solve_typing]).
      cbn [pctx_plug].
      tyseq (apply (type_unfold_vplace_uniq_instr _ _ _ va (PUniq α (Kel0 α β vk wd)) u64t β); solve_typing).
      cbn [pctx_plug].
      tylet (rewrite -(Kref1_uniq_vexpr α β va vk wd); apply (type_read_place_instr _ _ _ va (PUniq α (Kref1 α β vk wd))
          (OfTy u64t) u64t static); [by constructor|apply _|solve_typing|solve_typing]).
      iIntros (vt); pe_simpl_subst.
      tylet (apply (type_val_int_instr u64); apply (bool_decide_unpack _); by vm_compute).
      iIntros (v1); pe_simpl_subst.
      tylet (apply (type_add_instr u64 vt v1)).
      iIntros (vu); pe_simpl_subst.
      tyseq (rewrite -(Kref1_uniq_vexpr α β va vk wd); eapply (type_write_place_instr _ _ _ va vu (PUniq α (Kref1 α β vk wd))
          (OfTy u64t) u64t); [by apply pctx_wty_same|apply resolve_just|solve_typing]).
      cbn [pctx_plug].
      tyseq (apply (type_fold_vplace_uniq_instr _ _ _ va (PUniq α (Kel0 α β vk wd)) u64t β); solve_typing).
      cbn [pctx_plug].
      tyseq (apply (type_vplace_slice_unfocus_blk_instr _ _ _ va (PUniq α PHole) PHole (S1 α β) (VariableLength vk));
          [done|done|done|left; by eexists|solve_typing]).
      tyseq (apply (type_giveup_vplace_uniq_instr _ _ _ va α (SliceLty (S1 α β)));
          [solve_typing|simpl; solve_typing|done]).
      ty_jump_ret.
    }
    intros post [a [i [k []]]] mask π. simpl.
    intros (Hi & Hk & Hspec). rewrite /trans_upper /trans_tail /ret_y /=.
    set ii := match eval_path vi with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    set kk := match eval_path vk with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    split; [exact Hi|]. intros Hii m1 Hm1. split; [exact Hk|]. intros Hkk _ fb _ d g idx Hfin.
    apply Hspec; [by rewrite Hm1 Hii|].
    destruct a as [[[[[la ys] ξa] da] ga] ia]. cbn [uniq_bor_current uniq_bor_set_current] in *.
    destruct (lookup_lt_is_Some_2 ys (Z.to_nat k) Hk) as [[[[[[[lr cr] ξr] dr] gr] ir] [n []]] Hp].
    have Hn : nth (Z.to_nat k) ys wd = -[(lr, cr, ξr, dr, gr, ir); n] by apply nth_lookup_Some.
    rewrite Hkk Hn in Hfin. cbn [phd ptl] in Hfin.
    rewrite !nth_list_insert in Hfin; [|rewrite ?length_insert; exact Hk..].
    cbn [phd ptl uniq_bor_set_current uniq_bor_current uniq_bor_set_meta] in Hfin.
    rewrite !list_insert_insert in Hfin.
    rewrite uniq_bor_future_eq in Hfin. rewrite (uniq_prvar_app_irrel _ ys) in Hfin.
    rewrite uniq_bor_future_eq Hfin /incr_ref_at Hp.
    rewrite imap_list_insert list_fmap_insert fmap_imap imap_list_insert.
    have Hpa : ∀ n, false :: true :: false :: replicate n true ++ [] = [false; true] ++ fcode n ++ [] by done.
    destruct m1 as [[[[[l1 y1] ζi] d1] g1] idx1].
    f_equal; [|apply imap_ext=> j x _].
    - rewrite !Hpa /blk_rfn blk_lookup_opt_col_filter.
      case_decide as Hc; rewrite col_path_elem in Hc.
      + rewrite decide_False; [|intros Hj; apply Hc; by rewrite Hii -Hj]. done.
      + have Hik : Z.to_nat k = ii by destruct (decide (Z.to_nat k = ii)); [|exfalso; apply Hc; congruence].
        rewrite Hik /= decide_True // decide_True; [|done].
        rewrite uniq_bor_future_eq. simpl. by rewrite (uniq_prvar_app_irrel (𝔄:=u64ₛ) n y1).
    - rewrite !Hpa /blk_rfn blk_lookup_opt_col_filter.
      case_decide as Hc; rewrite col_path_elem in Hc.
      + rewrite decide_False; [|intros ->; apply Hc; by rewrite Hii]. simpl.
        destruct x as [x0 [x1 []]]. done.
      + have -> : j = ii by destruct (decide (j = ii)); [|exfalso; apply Hc; congruence].
        rewrite /= decide_True // decide_True //.
        rewrite uniq_bor_future_eq.
        destruct x as [x0 [x1 []]]. simpl. by rewrite (uniq_prvar_app_irrel (𝔄:=u64ₛ) x1 y1).
  Qed.
End slice_uniq_elem.
