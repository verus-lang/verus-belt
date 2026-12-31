From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int value_ctx own slice uniq_bor union place_resolve
  place_read place_write.
From lrust.typing Require Import uniq_util tyapply place_fat place_proj_cases place_puniq place_view
  place_union place_union_node slice_uniq_place slice_elem_place slice_focus_place slice_absorb_place
  slice_union_col slice_union_absorb place_res_view minirust_ops.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * A unique borrow through a union field of a slice element, absorbed

[get_x_incr] borrows the field [x] of the union [a[i].0] for [a: &mut [(U, u32)]] and writes
[a[k].1] while the borrow lives (design u1, with the borrow returned): the elements unfolded, the
unions of the column [.0] unfolded at the mask "[x] valid" ([type_vplace_slice_union_unfold_at_instr],
an obligation on every element), the element [i] focused, [x] borrowed at the hole of the focus,
the borrow absorbed through the union field ([type_vplace_slice_absorb_union_instr]: each other
element's union gives up the bytes of its [x] to the blocked leaf), the element [k] focused in the
slice place with the blocked column, [.1] written, unfocused, [a] given up, the borrow returned. *)

Section slice_union_absorb.
  Context `{!typeG Σ}.

  Notation u32t := (int_ty u32).
  Notation u32ₛ := (intₛ u32).
  Notation u8t := (int_ty u8).
  Local Definition Bl : syn_typel := [intₛ u8; intₛ u8; intₛ u8; intₛ u8].
  Local Definition BL := c_layout (syn_mty <$> Bl).
  Local Definition Bₛ := structₛ BL Bl.
  Local Definition Bt := struct_ty BL +[u8t; u8t; u8t; u8t].
  (* [union U { x: u32, y: [u8; 4] }] (the array as a struct of four bytes). *)
  Local Definition Ul : syn_typel := [u32ₛ; Bₛ].
  Local Definition UL := c_union_layout (syn_mty <$> Ul).
  Local Definition Uₛ := unionₛ UL Ul.
  Local Definition Utl : typel Ul := +[u32t; Bt].
  Local Definition Ut := union_ty UL Utl.
  (* The element [(U, u32)]. *)
  Local Definition El : syn_typel := [Uₛ; u32ₛ].
  Local Definition EL := c_layout (syn_mty <$> El).
  Local Definition Eₛ := structₛ EL El.
  Local Definition Et := struct_ty EL +[Ut; u32t].
  Local Definition E0 : lty Eₛ := StructLty EL (hmap (λ _ ty, OfTy ty) (+[Ut; u32t] : typel El)).
  (** The mask "[x] valid". *)
  Local Definition vmx : list bool := [true; false].
  Local Definition Uxs := uleaves Utl vmx.
  (** The element whose union is unfolded at [vmx]. *)
  Local Definition E1 : lty Eₛ := StructLty EL +[UnionLty UL Utl Uxs; OfTy u32t].

  Local Definition wU : ~~ Uₛ := ([], -[None; None]).
  Local Definition wE : ~~ Eₛ := -[wU; 0%Z].

  (** The field [.0] of an element, and its field [x]. *)
  Notation Kf0 := (PField EL +[] PHole +[OfTy u32t]).
  Notation Kx := (PField EL +[] (PUnionF UL Utl Uxs (0%fin : fin 2) 0%Z PHole) +[OfTy u32t]).
  (** The field [.0.x] of the focused element [i]. *)
  Notation Kel vi := (PSliceAt E1 (VariableLength (of_val vi)) wE Kx).
  (** The place [a[i].0.x] of the referent of the pointer [a]. *)
  Notation fstx a i := (((PEIndex (VariableLength i) (syn_bsize Eₛ) ((PEVal a) .*{sliceₛ Eₛ}))
    .[struct_offset EL El 0]) .[union_offset UL Ul 0]).

  Lemma Kel_uniq_vptr α (va vi: val) : pctx_vptr (PUniq α (Kel vi)) va = pe_ptr (fstx va vi).
  Proof. done. Qed.

  Lemma E1_plug : E1 = pctx_plug Kx (OfTy u32t).
  Proof. done. Qed.

  Lemma uapart_vmx : uapart UL Ul vmx.
  Proof.
    apply (uapart_one UL Ul vmx (0%fin : fin 2)). intros j. inv_fin j; [done|]. intros j. inv_fin j; [done|].
    intros j. inv_fin j.
  Qed.

  (** The element place type whose column [.0.x] is blocked at [α]. *)
  Notation Ux α := (hlist_set Uxs (0%fin : fin 2) (Some (UniqBlocked u32t α))).
  Notation S1 α := (pctx_plug Kx (UniqBlocked u32t α)).
  (** The field [.1] of the focused element [k] of the slice place of [S1 α]. *)
  Notation Kel1 α vk := (PSliceAt (S1 α) (VariableLength (of_val vk)) wE
    (PField EL +[UnionLty UL Utl (Ux α)] PHole +[])).
  (** The place [a[k].1] of the referent of the pointer [a]. *)
  Notation sndk a k := ((PEIndex (VariableLength k) (syn_bsize Eₛ) ((PEVal a) .*{sliceₛ Eₛ}))
    .[struct_offset EL El 1]).

  Lemma Kel1_uniq_vexpr α (va vk: val) : pctx_vexpr (PUniq α (Kel1 α vk)) va = pe_addr (sndk va vk).
  Proof. done. Qed.

  Local Lemma uchunks_ghost rc (v: ~~ u32ₛ) ζi π :
    prfn_uchunks (UL:=UL) (𝔅l:=Ul) rc
      (-[Some (inl (PlaceGhost v ζi)); None] : plist (λ 𝔅, option (prfn 𝔅)) Ul) π =
    uover (union_chs UL Ul) rc (union_offset UL Ul 0) (Some <$> bfit u32ₛ ((π (uniq_prvar v ζi)).2.1)).
  Proof.
    rewrite /prfn_uchunks. cbn [popt_fold_offset tail Ul]. rewrite prfn_bmask_inl.
    cbn [place_rfn_bmask PlaceGhost]. by rewrite fit_place_ghostb.
  Qed.

  Definition ret_r : predl_trans' [uniq_borₛ u32ₛ] (uniq_borₛ u32ₛ) := λ post '-[r], post r.

  (** The element [k] with its field [.1] incremented (wrapping). *)
  Local Definition incr_at (xs: list (~~ Eₛ)) (k: nat) : list (~~ Eₛ) :=
    match xs !! k with
    | Some p => <[k := -[phd p; int_wrap u32 (phd (ptl p) + 1)]]> xs
    | None => xs
    end.

  (** RustHorn's specification: every element has only [x] valid; the final value of [a] has the
      final value of the borrow in [x] of the element [i] (and its final bytes in the bytes of
      the union) and [.1] of the element [k] incremented. *)
  Definition get_x_incr_spec : predl_trans' [uniq_borₛ (sliceₛ Eₛ); intₛ usize; intₛ usize] (uniq_borₛ u32ₛ) :=
    λ post '-[a; i; k], λ mask π, (Z.to_nat i < length (uniq_bor_current a))%nat ∧
      (Z.to_nat k < length (uniq_bor_current a))%nat ∧
      Forall (λ x: ~~ Eₛ, upat_p (phd x).2 = vmx) (uniq_bor_current a) ∧
      ∀ r: ~~ (uniq_borₛ u32ₛ),
        uniq_bor_current r = pctx_get Kx (nth (Z.to_nat i) (uniq_bor_current a) wE) →
        uniq_bor_future a π = imap (λ j (x: ~~ Eₛ), if decide (j = Z.to_nat i)
          then -[(uover (union_chs UL Ul) (phd x).1 (union_offset UL Ul 0)
                    (Some <$> bfit u32ₛ (uniq_bor_fbytes r π)), -[Some (uniq_bor_future r π); None]);
                  phd (ptl x)]
          else x) (incr_at (uniq_bor_current a) (Z.to_nat k)) →
        post r mask π.

  (*
  ```
  fn get_x_incr<'a>(a: &'a mut [(U, u32)], i: usize, k: usize) -> &'a mut u32 {
      let r = unsafe { &mut a[i].0.x };
      a[k].1 = a[k].1.wrapping_add(1);   // a[k].1 += 1, without the overflow check
      r
  }
  ```
  (Rust accepts the write while [a[i].0.x] is borrowed: the column [.1] is not borrowed.)
  *)
  Definition get_x_incr : expr := (
    Skip;;                                                           (* a as a place *)
    Seq Skip Skip;;                                                  (* the elements of *a unfolded *)
    Seq Skip Skip;;                                                  (* the unions of the column .0 unfolded *)
    Seq Skip Skip;;                                                  (* focus on a[i] *)
    let: "r" := &ᵘ (pe_ptr (fstx "a" "i")) in                        (* &mut a[i].0.x *)
    Seq Skip Skip;;                                                  (* absorb *)
    skips 2 (Seq Skip Skip);;                                        (* focus on a[k] *)
    let: "t" := !ᶜ{MInt u32} (pe_addr (sndk "a" "k")) in let: "one" := MLit (VInt 1) in
    let: "u" := BinOp (IntOp IAdd u32) "t" "one" in pe_addr (sndk "a" "k") <-{MInt u32} "u";;
    Seq Skip Skip;;                                                  (* unfocus *)
    jump: "return" ["r"])%E.
  Lemma get_x_incr_type ϝ α (kr va vi vk: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [kr ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} u32t] } ret_r]
        +[va ◁ᵥ &uniq{α} (slice_ty Et); vi ◁ᵥ int_ty usize; vk ◁ᵥ int_ty usize]
        (subst "return" kr (subst "a" va (subst "i" vi (subst "k" vk get_x_incr)))) get_x_incr_spec.
  Proof.
    rewrite /get_x_incr. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      (* a as a place; the elements of its referent unfolded *)
      tyapply type_seq. { apply (type_uniq_slice_to_vplace_instr _ _ _ va α Et). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_vplace_slice_unfold_struct_instr _ _ _ va EL (PUniq α PHole)
          (+[Ut; u32t] : typel El)); [done|solve_typing]).
      (* the unions of the column .0 unfolded at "x valid" *)
      tyseq (apply (type_vplace_slice_union_unfold_at_instr (UL:=UL) _ _ _ va Kf0 (PUniq α PHole) Utl vmx);
          [apply uapart_vmx|done|done|done|solve_typing]).
      (* the element i focused *)
      tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ va (PUniq α PHole) PHole E1 vi);
          [done|done|by intros|done|done|done|solve_typing]).
      cbn [pctx_plug]. rewrite {2}E1_plug.
      (* &mut a[i].0.x, at α *)
      tylet (rewrite -(Kel_uniq_vptr α); apply (type_borrow_place_instr _ _ _ va (PUniq α (Kel vi)) α u32t);
          [done|solve_typing|simpl; solve_typing..]).
      iIntros (vr); pe_simpl_subst.
      (* the element i absorbed through the union field *)
      tyseq (apply (type_vplace_slice_absorb_union_instr _ _ _ va (PUniq α PHole) Kx u32t α (VariableLength vi));
          [done|done|done|done|left; by eexists|solve_typing]).
      (* the element k focused, in the slice place whose column .0.x is blocked *)
      tyseq (apply (type_vplace_slice_focus_blk_path_instr _ _ _ va (PUniq α PHole) PHole (S1 α) vk);
          [done|done|done|left; by eexists|done|solve_typing]).
      cbn [pctx_plug].
      (* a[k].1 = a[k].1.wrapping_add(1) *)
      tylet (rewrite -(Kel1_uniq_vexpr α); apply (type_read_place_instr _ _ _ va (PUniq α (Kel1 α vk)) (OfTy u32t) u32t static);
        [by constructor|apply _|solve_typing|solve_typing]).
      iIntros (vt); pe_simpl_subst.
      tylet (apply (type_val_int_instr u32); apply (bool_decide_unpack _); by vm_compute).
      iIntros (v1); pe_simpl_subst.
      tylet (apply (type_add_instr u32 vt v1)).
      iIntros (vu); pe_simpl_subst.
      tyseq (rewrite -(Kel1_uniq_vexpr α); eapply (type_write_place_instr _ _ _ va vu (PUniq α (Kel1 α vk)) (OfTy u32t) u32t);
        [by apply pctx_wty_same|apply resolve_just|solve_typing]).
      cbn [pctx_plug].
      (* unfocus *)
      tyseq (apply (type_vplace_slice_unfocus_blk_instr _ _ _ va (PUniq α PHole) PHole (S1 α) (VariableLength vk));
          [done|done|done|left; by eexists|solve_typing]).
      (* a given up, r returned *)
      tyapply typed_body_tctx_incl.
      { apply (tctx_incl_frame_r +[_] +[]). apply tctx_drop_vplace_uniq; [solve_typing|done|done]. }
      ty_jump_ret.
    }
    intros post [a [i [k []]]] mask π. simpl.
    intros (Hi & Hk & Hm & Hspec). rewrite /trans_upper /trans_tail /ret_r /=.
    set ii := match eval_path vi with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    set kk := match eval_path vk with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    split; [exact Hm|]. split; [exact Hi|]. intros Hii m1 Hm1. split; [exact Hk|].
    intros Hkk _ fb _ Hfin.
    apply Hspec; [by rewrite Hm1 Hii|].
    destruct a as [[[[[la ys] ξa] da] ga] ia]. cbn [uniq_bor_current uniq_bor_set_current] in *.
    rewrite uniq_bor_future_eq in Hfin. rewrite (uniq_prvar_app_irrel _ ys) in Hfin.
    rewrite uniq_bor_future_eq Hfin.
    destruct (lookup_lt_is_Some_2 ys (Z.to_nat k) Hk) as [p Hp].
    rewrite /incr_at Hp Hkk (nth_lookup_Some _ _ _ _ Hp) nth_list_insert; [|done].
    rewrite list_insert_insert. destruct p as [p0 [p1 []]]. cbn [phd ptl].
    have Hm' : Forall (λ x: ~~ Eₛ, upat_p (phd x).2 = vmx) (<[Z.to_nat k := -[p0; int_wrap u32 (p1 + 1)]]> ys).
    { apply Forall_insert; [exact Hm|]. exact (Forall_lookup_1 _ _ _ _ Hm Hp). }
    rewrite fmap_imap. apply imap_ext=> j x Hx.
    have Hxm := Forall_lookup_1 _ _ _ _ Hm' Hx.
    destruct x as [[rc [o0 [o1 []]]] [x1 []]].
    destruct o0 as [v0|], o1 as [v1|]; try (by inversion Hxm).
    have Hpa : ∀ n, false :: false :: false :: replicate n true ++ [] = [false; false] ++ fcode n ++ [] by done.
    rewrite !Hpa /blk_rfn blk_lookup_opt_col_filter.
    case_decide as Hc; rewrite col_path_elem in Hc.
    - rewrite decide_False; [|intros ->; apply Hc; by rewrite Hii]. simpl.
      rewrite (_ : prfn_uchunks (UL:=UL) rc _ π = rc); [done|].
      exact (prfn_uchunks_uin (UL:=UL) (𝔅l:=Ul) rc (-[Some v0; None] : plist (λ 𝔅, option (~~𝔅)) Ul) π).
    - have Hj : j = ii by destruct (decide (j = ii)); [|exfalso; apply Hc; congruence].
      subst j.
      have Hph : phd (nth ii ys wE) = (rc, -[Some v0; None]).
      { destruct (decide (ii = Z.to_nat k)) as [Hik|Hne].
        - rewrite Hik list_lookup_insert in Hx; [|by apply lookup_lt_Some in Hp]. injection Hx as Hp0 _.
          by rewrite Hik (nth_lookup_Some _ _ _ _ Hp) /= Hp0.
        - rewrite list_lookup_insert_ne in Hx; [|done]. by rewrite (nth_lookup_Some _ _ _ _ Hx). }
      rewrite /= decide_True // decide_True //.
      destruct m1 as [[[[[l1 y1] ζi] d1] g1] idx1]. cbn [uniq_bor_current] in Hm1.
      rewrite Hph /union_get /= in Hm1. subst y1.
      rewrite uniq_bor_future_eq /uniq_bor_fbytes /=.
      rewrite uchunks_ghost. done.
  Qed.
End slice_union_absorb.
