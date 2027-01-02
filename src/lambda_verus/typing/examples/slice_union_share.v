From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int value_ctx own slice uniq_bor union place_resolve
  place_read place_write.
From lrust.typing Require Import uniq_util tyapply place_fat place_proj_cases place_puniq place_view
  place_union place_union_node slice_uniq_place slice_elem_place slice_focus_place slice_absorb_place
  slice_union_col slice_union_absorb slice_share_place slice_union_share place_res_view minirust_ops place_ghost.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * A shared borrow through a union field of a slice element, absorbed

[get_x_sum] shares the field [x] of the union [a[i].0] for [a: &mut [(U, u32)]] and writes [a[k].1]
while the share lives: the elements unfolded, the unions of the column [.0] unfolded at the mask
"[x] valid" ([type_vplace_slice_union_unfold_at_instr]), the element [i] focused, [x] shared at
the hole of the focus, the share absorbed through the union field
([type_vplace_slice_share_absorb_union_instr]: each other element's [x] is shared at its backend,
the storage of its union), the element [k] focused in the slice place with the shared column,
[.1] written and read, [*x] read, unfocused, [a] given up (a shared column needs no unblock). *)

Section slice_union_share.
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

  (** The element place type whose column [.0.x] is shared at [α]. *)
  Notation Ux α := (hlist_set Uxs (0%fin : fin 2) (Some (ShrBlocked (OfTy u32t) α))).
  Notation Sh α := (pctx_plug Kx (ShrBlocked (OfTy u32t) α)).
  (** The field [.1] of the focused element [k] of the slice place of [Sh α]. *)
  Notation Kel1 α vk := (PSliceAt (Sh α) (VariableLength (of_val vk)) wE
    (PField EL +[UnionLty UL Utl (Ux α)] PHole +[])).
  (** The place [a[k].1] of the referent of the pointer [a]. *)
  Notation sndk a k := ((PEIndex (VariableLength k) (syn_bsize Eₛ) ((PEVal a) .*{sliceₛ Eₛ}))
    .[struct_offset EL El 1]).

  Lemma Kel1_uniq_vexpr α (va vk: val) : pctx_vexpr (PUniq α (Kel1 α vk)) va = pe_addr (sndk va vk).
  Proof. done. Qed.

  (** The element [k] with its field [.1] incremented (wrapping). *)
  Local Definition incr_at (xs: list (~~ Eₛ)) (k: nat) : list (~~ Eₛ) :=
    match xs !! k with
    | Some p => <[k := -[phd p; int_wrap u32 (phd (ptl p) + 1)]]> xs
    | None => xs
    end.

  (*
  ```
  fn get_x_sum(a: &mut [(U, u32)], i: usize, k: usize) -> u32 {
      let x = unsafe { &a[i].0.x };
      a[k].1 = a[k].1.wrapping_add(1);   // a[k].1 += 1, without the overflow check
      x.wrapping_add(a[k].1)             // *x + a[k].1, without the overflow check
  }
  ```
  (Rust accepts the write while [a[i].0.x] is shared: the column [.1] is not borrowed.)
  *)
  Definition get_x_sum : expr := (
    Skip;;                                                           (* a as a place *)
    Seq Skip Skip;;                                                  (* the elements of *a unfolded *)
    Seq Skip Skip;;                                                  (* the unions of the column .0 unfolded *)
    Seq Skip Skip;;                                                  (* focus on a[i] *)
    let: "x" := &ˢ (pe_ptr (fstx "a" "i")) in                        (* &a[i].0.x *)
    Seq Skip Skip;;                                                  (* share-absorb *)
    skips 1 (Seq Skip Skip);;                                        (* focus on a[k] *)
    let: "t" := !ᶜ{MInt u32} (pe_addr (sndk "a" "k")) in let: "one" := MLit (VInt 1) in
    let: "u" := BinOp (IntOp IAdd u32) "t" "one" in pe_addr (sndk "a" "k") <-{MInt u32} "u";;
    let: "s" := !ᶜ{MInt u32} "x" in                                  (* *x *)
    let: "b" := !ᶜ{MInt u32} (pe_addr (sndk "a" "k")) in             (* a[k].1 *)
    Seq Skip Skip;;                                                  (* unfocus *)
    let: "r" := BinOp (IntOp IAdd u32) "s" "b" in
    jump: "return" ["r"])%E.

  Definition ret_r : predl_trans' [u32ₛ] u32ₛ := λ post '-[r], post r.

  (** RustHorn's specification: both indices in bounds and every element has only [x] valid; the
      result is [x] of the element [i] plus [.1] of the element [k] after the increment, and the
      final slice is the current one with [.1] of the element [k] incremented. *)
  Definition get_x_sum_spec : predl_trans' [uniq_borₛ (sliceₛ Eₛ); intₛ usize; intₛ usize] u32ₛ :=
    λ post '-[a; i; k], λ mask π, (Z.to_nat i < length (uniq_bor_current a))%nat ∧
      (Z.to_nat k < length (uniq_bor_current a))%nat ∧
      Forall (λ x: ~~ Eₛ, upat_p (phd x).2 = vmx) (uniq_bor_current a) ∧
      (uniq_bor_future a π = incr_at (uniq_bor_current a) (Z.to_nat k) →
        post (int_wrap u32 (pctx_get Kx (nth (Z.to_nat i) (uniq_bor_current a) wE) +
          phd (ptl (nth (Z.to_nat k) (incr_at (uniq_bor_current a) (Z.to_nat k)) wE)))) mask π).

  Lemma get_x_sum_type ϝ α (kr va vi vk: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [kr ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ u32t] } ret_r]
        +[va ◁ᵥ &uniq{α} (slice_ty Et); vi ◁ᵥ int_ty usize; vk ◁ᵥ int_ty usize]
        (subst "return" kr (subst "a" va (subst "i" vi (subst "k" vk get_x_sum)))) get_x_sum_spec.
  Proof.
    rewrite /get_x_sum. pe_simpl_subst.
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
      (* &a[i].0.x, at α *)
      tylet (rewrite -(Kel_uniq_vptr α); eapply (type_share_place_instr _ _ _ va (PUniq α (Kel vi)) α
          (OfTy u32t) u32t); [done|apply lty_sleaf_ofty; solve_typing|simpl; solve_typing..]).
      iIntros (vx); pe_simpl_subst.
      cbn [pctx_plug].
      (* the element i absorbed: the column .0.x shared *)
      tyseq (apply (type_vplace_slice_share_absorb_union_instr _ _ _ va (PUniq α PHole) Kx u32t α
          (VariableLength vi)); [done|done|done|left; by eexists|solve_typing..]).
      (* the element k focused, in the slice place whose column .0.x is shared *)
      tyseq (apply (type_vplace_slice_focus_blk_path_instr _ _ _ va (PUniq α PHole) PHole (Sh α) vk);
          [done|done|done|left; by eexists|done|solve_typing]).
      cbn [pctx_plug].
      (* a[k].1 = a[k].1.wrapping_add(1) *)
      tylet (rewrite -(Kel1_uniq_vexpr α); apply (type_read_place_instr _ _ _ va (PUniq α (Kel1 α vk))
          (OfTy u32t) u32t static); [by constructor|apply _|solve_typing|solve_typing]).
      iIntros (vt); pe_simpl_subst.
      tylet (apply (type_val_int_instr u32); apply (bool_decide_unpack _); by vm_compute).
      iIntros (v1); pe_simpl_subst.
      tylet (apply (type_add_instr u32 vt v1)).
      iIntros (vu); pe_simpl_subst.
      tyseq (rewrite -(Kel1_uniq_vexpr α); eapply (type_write_place_instr _ _ _ va vu (PUniq α (Kel1 α vk))
          (OfTy u32t) u32t); [by apply pctx_wty_same|apply resolve_just|solve_typing]).
      cbn [pctx_plug].
      (* *x *)
      tylet (apply (type_load_shr_ty_copy_instr α u32t); [apply _|solve_typing|solve_typing]).
      iIntros (vs); pe_simpl_subst.
      (* a[k].1 read *)
      tylet (rewrite -(Kel1_uniq_vexpr α); apply (type_read_place_instr _ _ _ va (PUniq α (Kel1 α vk))
          (OfTy u32t) u32t static); [by constructor|apply _|solve_typing|solve_typing]).
      iIntros (vb); pe_simpl_subst.
      tyseq (apply (type_vplace_slice_unfocus_blk_instr _ _ _ va (PUniq α PHole) PHole (Sh α)
          (VariableLength vk)); [done|done|done|left; by eexists|solve_typing]).
      tylet (apply (type_add_instr u32 vs vb)).
      iIntros (vr); pe_simpl_subst.
      (* a and x given up, r returned *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_]). apply (tctx_incl_frame_r +[_] +[]).
        apply tctx_drop_vplace_uniq; [solve_typing|done|done]. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_]). apply tctx_incl_resolve_head. }
      ty_jump_ret.
    }
    intros post [a [i [k []]]] mask π. simpl.
    intros (Hi & Hk & Hm & Hspec). rewrite /trans_upper /trans_tail /ret_r /=.
    set ii := match eval_path vi with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    set kk := match eval_path vk with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    split; [exact Hm|]. split; [exact Hi|]. intros Hii. split; [exact Hk|]. intros Hkk _ fb _.
    rewrite /trans_lower /=. intros Hfin.
    destruct a as [[[[[la ys] ξa] da] ga] ia]. cbn [uniq_bor_current uniq_bor_set_current] in *.
    rewrite uniq_bor_future_eq in Hfin. rewrite (uniq_prvar_app_irrel _ ys) in Hfin.
    destruct (lookup_lt_is_Some_2 ys (Z.to_nat k) Hk) as [p Hp].
    rewrite /incr_at Hp in Hspec. rewrite Hii Hkk in Hfin |- *.
    destruct p as [p0 [p1 []]].
    have Hn : nth (Z.to_nat k) ys wE = -[p0; p1] by apply nth_lookup_Some.
    rewrite Hn in Hfin |- *. cbn [phd ptl] in *.
    rewrite list_insert_insert in Hfin |- *.
    rewrite nth_list_insert in Hfin Hspec |- *; [|exact Hk].
    cbn [phd ptl] in *.
    rewrite nth_list_insert; [|exact Hk]. cbn [phd ptl].
    apply Hspec. rewrite uniq_bor_future_eq Hfin.
    have Hm' : Forall (λ x: ~~ Eₛ, upat_p (phd x).2 = vmx) (<[Z.to_nat k := -[p0; int_wrap u32 (p1 + 1)]]> ys).
    { apply Forall_insert; [exact Hm|]. exact (Forall_lookup_1 _ _ _ _ Hm Hp). }
    apply list_eq=> j. rewrite list_lookup_fmap list_lookup_imap.
    destruct (_ !! j) as [x|] eqn:Hx; [|done]. simpl. f_equal.
    have Hxm := Forall_lookup_1 _ _ _ _ Hm' Hx.
    destruct x as [[rc [o0 [o1 []]]] [x1 []]].
    destruct o0 as [v0|], o1 as [v1|]; try (by inversion Hxm).
    case_decide as Hd; [|by exfalso; apply Hd]. cbn.
    have Hu := prfn_uchunks_uin (UL:=UL) (𝔅l:=Ul) rc (-[Some v0; None] : plist (λ 𝔅, option (~~𝔅)) Ul) π.
    cbn in Hu. by rewrite Hu.
  Qed.
End slice_union_share.
