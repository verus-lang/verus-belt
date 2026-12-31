From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int value_ctx own slice uniq_bor union place_resolve
  place_read place_write.
From lrust.typing Require Import uniq_util tyapply place_fat place_proj_cases place_puniq place_view
  place_union place_union_node slice_uniq_place slice_elem_place slice_focus_place slice_absorb_place
  slice_union_col slice_union_absorb slice_union_unblock_own place_res_view place_res_rslv minirust_ops.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * A unique borrow through a union field of an element of a slice in a box, at a local lifetime

[incr_x_box] is [incr_x] of [slice_union_unblock.v] for [b: &mut Box<[(U, u32)]>]: the slice place
is the pointee of the box below the borrow, in [Owned] mode. The box unfolded, its pointee as a
slice place, the elements unfolded, the unions of the column [.0] unfolded at the mask "[x]
valid", the element [i] focused, [x] borrowed at a local lifetime [β], the borrow absorbed
through the union field in [Owned] mode ([type_vplace_slice_absorb_union_instr] at
[pctx_ltail]), the element [k] focused in the slice place with the blocked column, [.1] written,
unfocused, [*p] incremented, [p] resolved; at the end of [β] the column unblocked through the
union fields in [Owned] mode ([unblock_tctx_vplace_slice_col_union_own]: each element's union
gets the bytes of its [x] back, and so do the bytes recorded for the slice in the box), the
unions and the elements folded back, [b] given up. *)

Section slice_union_unblock_own.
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
  (** The pointee of the box referent of a unique borrow. *)
  Notation Kb α := (PUniq α (POwn 0 PHole)).
  (** The field [.0.x] of the focused element [i]. *)
  Notation Kel vi := (PSliceAt E1 (VariableLength (of_val vi)) wE Kx).
  (** The place [( **b)[i].0.x] of the pointer [b]. *)
  Notation fstx b i := (((PEIndex (VariableLength i) (syn_bsize Eₛ)
    ((PEVal b) .*{boxₛ (sliceₛ Eₛ)} .*{sliceₛ Eₛ})) .[struct_offset EL El 0]) .[union_offset UL Ul 0]).

  Lemma Kel_box_vptr α (vb vi: val) : pctx_vptr (PUniq α (POwn 0 (Kel vi))) vb = pe_ptr (fstx vb vi).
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
  (** The place [( **b)[k].1] of the pointer [b]. *)
  Notation sndk b k := ((PEIndex (VariableLength k) (syn_bsize Eₛ)
    ((PEVal b) .*{boxₛ (sliceₛ Eₛ)} .*{sliceₛ Eₛ})) .[struct_offset EL El 1]).

  Lemma Kel1_box_vexpr α β (vb vk: val) : pctx_vexpr (PUniq α (POwn 0 (Kel1 β vk))) vb = pe_addr (sndk vb vk).
  Proof. done. Qed.

  (** The values of an element as Rust sees them: [x] of the union, and [.1]. *)
  Local Definition vals (x: ~~ Eₛ) : option Z * Z := (phd (phd x).2, phd (ptl x)).

  (** The element [j] after the body: [x] of the element [i] and [.1] of the element [k]
      incremented (wrapping). *)
  Local Definition incr_vals (i k j: nat) (v: option Z * Z) : option Z * Z :=
    (if decide (j = i) then (λ z, int_wrap u32 (z + 1)) <$> v.1 else v.1,
     if decide (j = k) then int_wrap u32 (v.2 + 1) else v.2).

  (*
  ```
  fn incr_x_box<'a>(b: &'a mut Box<[(U, u32)]>, i: usize, k: usize) {
      'β: {
          let p = unsafe { &mut b[i].0.x };
          b[k].1 = b[k].1.wrapping_add(1);   // b[k].1 += 1, without the overflow check
          *p = ( *p ).wrapping_add(1);
      }
  }
  ```
  (Rust accepts the write while [b[i].0.x] is borrowed: the column [.1] is not borrowed.)
  *)
  Definition incr_x_box : expr := (
    Skip;;                                                           (* b as a place *)
    Seq Skip Skip;;                                                  (* the box *b unfolded *)
    Seq Skip Skip;;                                                  (* its pointee as a slice place *)
    Seq Skip Skip;;                                                  (* the elements unfolded *)
    Seq Skip Skip;;                                                  (* the unions of the column .0 unfolded *)
    Seq Skip Skip;;                                                  (* focus on ( **b)[i] *)
    Newlft;;                                                         (* β *)
    let: "p" := &ᵘ (pe_ptr (fstx "b" "i")) in                        (* &mut b[i].0.x, at β *)
    Seq Skip Skip;;                                                  (* absorb *)
    skips 2 (Seq Skip Skip);;                                        (* focus on ( **b)[k] *)
    let: "t" := !ᶜ{MInt u32} (pe_addr (sndk "b" "k")) in let: "one" := MLit (VInt 1) in
    let: "u" := BinOp (IntOp IAdd u32) "t" "one" in pe_addr (sndk "b" "k") <-{MInt u32} "u";;
    Seq Skip Skip;;                                                  (* unfocus *)
    Skip;;                                                           (* p as a place *)
    let: "s" := !ᶜ{MInt u32} (pe_addr ((PEVal "p") .*{u32ₛ})) in let: "one2" := MLit (VInt 1) in
    let: "w" := BinOp (IntOp IAdd u32) "s" "one2" in pe_addr ((PEVal "p") .*{u32ₛ}) <-{MInt u32} "w";;
    Skip;;                                                           (* drop p *)
    Endlft;;                                                         (* end β: unblock the column .0.x *)
    Seq Skip Skip;;                                                  (* the unions folded *)
    Seq Skip Skip;;                                                  (* the elements folded *)
    (Skip;; #☠);;                                                    (* give up b *)
    jump: "return" [])%E.

  (** The values of an element after a write at [.0.x]. *)
  Lemma vals_wset (y: ~~ Eₛ) (z1: ~~ u32ₛ) fb π :
    is_Some (phd (phd y).2) → vals (vπ (pctx_wset Kx y z1 fb) π) = (Some z1, phd (ptl y)).
  Proof. destruct y as [[rc [o0 [o1 []]]] [n []]]. destruct o0 as [v0|]; [|by intros []]. done. Qed.

  Definition ret_unit : predl_trans' [] (Π! []) := λ post '-[], post -[].

  (** RustHorn's specification on the values as Rust sees them: every element has only [x] valid;
      the final slice in the box is the current one with [x] of the element [i] and [.1] of the
      element [k] incremented. *)
  Definition incr_x_box_spec :
      predl_trans' [uniq_borₛ (boxₛ (sliceₛ Eₛ)); intₛ usize; intₛ usize] (Π! []) :=
    λ post '-[b; i; k], λ mask π, (Z.to_nat i < length (uniq_bor_current b).2)%nat ∧
      (Z.to_nat k < length (uniq_bor_current b).2)%nat ∧
      Forall (λ x: ~~ Eₛ, upat_p (phd x).2 = vmx) (uniq_bor_current b).2 ∧
      (vals <$> (uniq_bor_future b π).2 =
          imap (incr_vals (Z.to_nat i) (Z.to_nat k)) (vals <$> (uniq_bor_current b).2) →
        post -[] mask π).

  Lemma incr_x_box_type ϝ α (kr vb vi vk: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [kr ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 0, +[] } ret_unit]
        +[vb ◁ᵥ &uniq{α} (own_slice Et); vi ◁ᵥ int_ty usize; vk ◁ᵥ int_ty usize]
        (subst "return" kr (subst "b" vb (subst "i" vi (subst "k" vk incr_x_box)))) incr_x_box_spec.
  Proof.
    rewrite /incr_x_box. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      (* b as a place; the box unfolded; its pointee as a slice place; the elements unfolded *)
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vb α (own_slice Et)). }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_unfold_vplace_own_any_instr _ _ _ vb (PUniq α PHole) 0 (slice_ty Et));
          [by right|solve_typing]).
      tyseq (apply (type_vplace_ofty_to_slice_instr _ _ _ vb (Kb α) Et); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_unfold_struct_instr _ _ _ vb EL (Kb α)
          (+[Ut; u32t] : typel El)); [done|solve_typing]).
      (* the unions of the column .0 unfolded at "x valid" *)
      tyseq (apply (type_vplace_slice_union_unfold_at_instr (UL:=UL) _ _ _ vb Kf0 (Kb α) Utl vmx);
          [apply uapart_vmx|done|done|done|solve_typing]).
      (* the element i focused *)
      tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ vb (Kb α) PHole E1 vi);
          [done|done|by intros|done|done|done|solve_typing]).
      cbn [pctx_plug]. rewrite {2}E1_plug.
      tyapply (type_newlft [α]). iIntros (β).
      (* &mut b[i].0.x, at β *)
      tylet (rewrite -(Kel_box_vptr α); apply (type_borrow_place_instr _ _ _ vb (PUniq α (POwn 0 (Kel vi))) β u32t);
          [done|solve_typing|simpl; solve_typing..]).
      iIntros (vp); pe_simpl_subst.
      (* the element i absorbed through the union field, in [Owned] mode *)
      tyseq (apply (type_vplace_slice_absorb_union_instr _ _ _ vb (Kb α) Kx u32t β (VariableLength vi));
          [done|done|done|done|by right|solve_typing]).
      (* the element k focused, in the slice place whose column .0.x is blocked *)
      tyseq (apply (type_vplace_slice_focus_blk_path_instr _ _ _ vb (Kb α) PHole (S1 β) vk);
          [done|done|done|right; done|done|solve_typing]).
      cbn [pctx_plug].
      (* b[k].1 = b[k].1.wrapping_add(1) *)
      (* (the transformer of the read mentions β in [pctx_get]: closed by [simpl; reflexivity]) *)
      tyapply type_let; [rewrite -(Kel1_box_vexpr α β); apply (type_read_place_instr _ _ _ vb (PUniq α (POwn 0 (Kel1 β vk)))
          (OfTy u32t) u32t static); [by constructor|apply _|solve_typing|solve_typing]|solve_typing|simpl; reflexivity|].
      iIntros (vt); pe_simpl_subst.
      tylet (apply (type_val_int_instr u32); apply (bool_decide_unpack _); by vm_compute).
      iIntros (v1); pe_simpl_subst.
      tylet (apply (type_add_instr u32 vt v1)).
      iIntros (vu); pe_simpl_subst.
      tyapply type_seq; [rewrite -(Kel1_box_vexpr α β); eapply (type_write_place_instr _ _ _ vb vu
          (PUniq α (POwn 0 (Kel1 β vk))) (OfTy u32t) u32t);
        [by apply pctx_wty_same|apply resolve_just|cbn; solve_typing]|solve_typing|
        cbn [pctx_bset pctx_set pctx_get pctx_hole_offset pctx_in_region]; reflexivity|].
      cbn [pctx_plug].
      (* unfocus *)
      tyseq (apply (type_vplace_slice_unfocus_blk_instr _ _ _ vb (Kb α) PHole (S1 β) (VariableLength vk));
          [done|done|done|right; done|solve_typing]).
      (* p as a place, *p = ( *p ).wrapping_add(1), p as a borrow, p dropped *)
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vp β u32t). }
      { solve_typing. } { reflexivity. }
      have HR : pctx_rleaf (PUniq β PHole) (OfTy u32t) u32t static by constructor.
      tyapply type_let; [apply (type_read_place_instr _ _ _ vp (PUniq β PHole) (OfTy u32t) u32t static);
        [exact HR|apply _|solve_typing|solve_typing]|solve_typing|simpl; reflexivity|].
      iIntros (vs); pe_simpl_subst.
      tylet (apply (type_val_int_instr u32); apply (bool_decide_unpack _); by vm_compute).
      iIntros (v2); pe_simpl_subst.
      tylet (apply (type_add_instr u32 vs v2)).
      iIntros (vw); pe_simpl_subst.
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vp vw (PUniq β PHole) (OfTy u32t) u32t);
          [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_vplace_to_uniq. }
      tyapply type_seq.
      { apply (type_resolve_val_instr vp (&uniq{β} u32t)). apply uniq_bor.uniq_resolve. solve_typing. }
      { solve_typing. } { reflexivity. }
      (* end β: unblock the column .0.x through the union fields, in [Owned] mode *)
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { simpl. eapply unblock_tctx_impl; last first.
        { apply (unblock_tctx_vplace_slice_col_union_own _ (Kb α) Kx u32t β);
            [done|done|done|solve_typing|]. apply unblock_tctx_nil. }
        intros π xl xl' H. exact H. }
      (* the unions and the elements folded; b given up *)
      rewrite -E1_plug.
      tyseq (apply (type_vplace_slice_union_fold_at_instr (UL:=UL) _ _ _ vb Kf0 (Kb α) Utl (usel Utl vmx));
          [done|done|done|solve_typing]).
      rewrite uftys_usel.
      tyseq (apply (type_vplace_slice_fold_struct_instr _ _ _ vb EL (Kb α)
          (+[Ut; u32t] : typel El)); [done|solve_typing]).
      tyseq (apply (type_giveup_vplace_uniq_instr _ _ _ vb α (OwnPtrLty 0 (SliceLty (OfTy Et))));
          [solve_typing|simpl; solve_typing|done]).
      ty_jump_ret.
    }
    intros post [b [i [k []]]] mask π.
    intros (Hi & Hk & Hm & Hspec). rewrite /trans_upper /trans_tail /ret_unit.
    cbn [compose id trans_upper trans_tail psepl psepr papp].
    set ii := match eval_path vi with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    set kk := match eval_path vk with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    split; [exact Hm|]. split; [exact Hi|]. intros Hii m1 Hm1. split; [exact Hk|].
    intros Hkk _ fb _ _ fb0 _ d g idx Hres [x' []] (Hζ & (zs & Hl & Hx' & Hz) & _) Hfin.
    change (ii = Z.to_nat i) in Hii. change (kk = Z.to_nat k) in Hkk.
    apply Hspec.
    destruct b as [[[[[lb [[bl bbs] ys]] ξb] db] gb] ib].
    destruct m1 as [[[[[l1 y1] ζ1] d1] g1] idx1].
    cbn [uniq_bor_ξi uniq_bor_current uniq_bor_set_current uniq_bor_set_meta Datatypes.fst Datatypes.snd] in *.
    destruct x' as [x1 ζm']. cbn [Datatypes.fst Datatypes.snd] in Hx', Hfin |- *. subst x1.
    apply (f_equal Datatypes.snd) in Hfin.
    rewrite uniq_bor_future_eq in Hfin.
    rewrite (uniq_prvar_app_irrel _ ((bl, bbs, ys) : ~~ (boxₛ (sliceₛ Eₛ)))) in Hfin.
    rewrite uniq_bor_future_eq Hfin.
    cbn [lty_rfn prfn_den Datatypes.snd Datatypes.fst uniq_bor_current uniq_bor_set_current pctx_set pctx_get
      pctx_bset pctx_plug psepl psepr papp phd ptl].
    change (px_len (VariableLength vk) 0) with kk in Hz. change (px_len (VariableLength vk) 0) with kk.
    change (px_len (VariableLength vi) 0) with ii in Hz. change (px_len (VariableLength vi) 0) with ii in Hm1.
    rewrite Hkk in Hz |- *.
    destruct (lookup_lt_is_Some_2 ys (Z.to_nat k) Hk) as [p Hp].
    rewrite (nth_lookup_Some _ _ _ _ Hp) nth_list_insert in Hz |- *; [|done..].
    rewrite list_insert_insert in Hz |- *. destruct p as [p0 [p1 []]]. cbn [phd ptl] in Hz |- *.
    cbn [pctx_get uniq_bor_current Datatypes.snd Datatypes.fst] in Hl.
    cbn [pctx_get uniq_bor_current Datatypes.snd Datatypes.fst] in Hz.
    cbn [pctx_get uniq_bor_current Datatypes.snd Datatypes.fst] in Hm1.
    have Hres' : (π (uniq_prvar (𝔄:=u32ₛ) (int_wrap u32 (y1 + 1)) ζ1)).1 = int_wrap u32 (y1 + 1) := Hres.
    have Hden : ∀ L: list (~~ Eₛ), (λ r' : prfn Eₛ, prfn_den r' π) <$> imap (λ _ x, inl (PlaceIn x)) L =
      (λ x, vπ x π) <$> L.
    { intros L. apply list_eq=> j'. rewrite !list_lookup_fmap list_lookup_imap. by destruct (L !! j'). }
    rewrite Hden.
    apply list_eq=> j. rewrite !list_lookup_fmap lookup_zip_with list_lookup_imap list_lookup_fmap.
    destruct (ys !! j) as [y|] eqn:Hy; rewrite ?Hy; last first.
    { rewrite list_lookup_insert_ne; [by rewrite Hy|]. intros Hj. rewrite Hj Hy in Hp. done. }
    have Hym := Forall_lookup_1 _ _ _ _ Hm Hy.
    destruct y as [[rc [o0 [o1 []]]] [n []]]. destruct o0 as [v0|], o1 as [v1|]; try (by inversion Hym).
    set n2 := if decide (j = Z.to_nat k) then int_wrap u32 (n + 1) else n.
    have Hy2 : <[Z.to_nat k:=-[p0; int_wrap u32 (p1 + 1)]]> ys !! j = Some -[(rc, -[Some v0; None]); n2].
    { rewrite /n2. case_decide as Hj.
      - subst j. rewrite Hp in Hy. injection Hy as -> ->. by rewrite list_lookup_insert.
      - rewrite list_lookup_insert_ne; [done|]. intros ?. apply Hj. congruence. }
    rewrite Hy2.
    destruct (zs !! j) as [z|] eqn:Hzj; rewrite ?Hzj; last first.
    { exfalso. apply lookup_ge_None in Hzj. apply lookup_lt_Some in Hy. rewrite Hl !length_insert in Hzj. have := Nat.lt_le_trans _ _ _ Hy Hzj. lia. }
    cbn [mbind option_bind fmap option_fmap option_map].
    rewrite vals_wset; [|by eexists].
    have Hzv := Hz j _ z Hy2 Hzj.
    rewrite /vals /incr_vals. cbn [phd ptl Datatypes.fst Datatypes.snd]. simpl. f_equal. f_equal.
    have Hpa : ∀ n, false :: false :: false :: replicate n true ++ [false] =
      [false; false] ++ fcode n ++ [false] by done.
    simpl in Hzv. rewrite !Hpa /blk_rfn blk_lookup_opt_col_filter in Hzv.
    case_decide as Hc; rewrite col_path_elem in Hc.
    - rewrite decide_False; [|intros ->; apply Hc; by rewrite Hii]. simpl in Hzv. by rewrite Hzv.
    - have Hj : j = ii by destruct (decide (j = ii)); [|exfalso; apply Hc; congruence].
      subst j. rewrite decide_True; [|by rewrite Hii].
      cbn [blk_lookup_opt] in Hzv. rewrite decide_True // in Hzv. simpl in Hzv.
      rewrite Hzv (uniq_prvar_app_irrel (𝔄:=u32ₛ) v0 (int_wrap u32 (y1 + 1))) Hres'.
      rewrite (nth_lookup_Some _ _ _ _ Hy) in Hm1. simpl in Hm1. by subst y1.
  Qed.
End slice_union_unblock_own.
