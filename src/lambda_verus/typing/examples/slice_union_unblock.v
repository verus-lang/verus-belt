From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int value_ctx own slice uniq_bor union place_resolve
  place_read place_write.
From lrust.typing Require Import uniq_util tyapply place_fat place_proj_cases place_puniq place_view
  place_union place_union_node slice_uniq_place slice_elem_place slice_focus_place slice_absorb_place
  slice_union_col slice_union_absorb slice_union_unblock place_res_view minirust_ops.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * A unique borrow through a union field of a slice element, at a local lifetime

[incr_x] borrows the field [x] of the union [a[i].0] for [a: &mut [(U, u32)]] at a local lifetime
[β], writes [a[k].1] while the borrow lives and increments the borrowed field (design u1 at a
local lifetime): the elements unfolded, the unions of the column [.0] unfolded at the mask "[x]
valid" ([type_vplace_slice_union_unfold_at_instr]), the element [i] focused, [x] borrowed at the
hole of the focus, the borrow absorbed through the union field
([type_vplace_slice_absorb_union_instr]), the element [k] focused in the slice place with the
blocked column, [.1] written, unfocused, [*p] incremented, [p] resolved; at the end of [β] the
column unblocked through the union fields ([unblock_tctx_vplace_slice_col_union]: each element's
union gets the bytes of its [x] back), the unions and the elements folded back.

Rust rejects [let p = &mut a[i].0.x; let q = &a[j].0.y; *p += 1;] (design r6): [a[j].0.y]
overlaps the borrowed column [.0.x] (the field [y] of the union [a[j].0] shares its bytes with
[x]), and the place types have no rule that reads the column [.0.y] while [.0.x] is blocked: the
union of each element has only [x] valid, and the blocked leaf holds the bytes of [x]. *)

Section slice_union_unblock.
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

  Lemma Kel1_uniq_vexpr α β (va vk: val) : pctx_vexpr (PUniq α (Kel1 β vk)) va = pe_addr (sndk va vk).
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
  fn incr_x<'a>(a: &'a mut [(U, u32)], i: usize, k: usize) -> &'a mut [(U, u32)] {
      'β: {
          let p = unsafe { &mut a[i].0.x };
          a[k].1 = a[k].1.wrapping_add(1);   // a[k].1 += 1, without the overflow check
          *p = ( *p ).wrapping_add(1);
      }
      a
  }
  ```
  (Rust accepts the write while [a[i].0.x] is borrowed: the column [.1] is not borrowed.)
  *)
  Definition incr_x : expr := (
    Skip;;                                                           (* a as a place *)
    Seq Skip Skip;;                                                  (* the elements of *a unfolded *)
    Seq Skip Skip;;                                                  (* the unions of the column .0 unfolded *)
    Seq Skip Skip;;                                                  (* focus on a[i] *)
    Newlft;;                                                         (* β *)
    let: "p" := &ᵘ (pe_ptr (fstx "a" "i")) in                        (* &mut a[i].0.x, at β *)
    Seq Skip Skip;;                                                  (* absorb *)
    skips 2 (Seq Skip Skip);;                                        (* focus on a[k] *)
    let: "t" := !ᶜ{MInt u32} (pe_addr (sndk "a" "k")) in let: "one" := MLit (VInt 1) in
    let: "u" := BinOp (IntOp IAdd u32) "t" "one" in pe_addr (sndk "a" "k") <-{MInt u32} "u";;
    Seq Skip Skip;;                                                  (* unfocus *)
    Skip;;                                                           (* p as a place *)
    let: "s" := !ᶜ{MInt u32} (pe_addr ((PEVal "p") .*{u32ₛ})) in let: "one2" := MLit (VInt 1) in
    let: "w" := BinOp (IntOp IAdd u32) "s" "one2" in pe_addr ((PEVal "p") .*{u32ₛ}) <-{MInt u32} "w";;
    Skip;;                                                           (* drop p *)
    Endlft;;                                                         (* end β: unblock the column .0.x *)
    Seq Skip Skip;;                                                  (* the unions folded *)
    Seq Skip Skip;;                                                  (* the elements folded *)
    Skip;;                                                           (* a as a borrow *)
    jump: "return" ["a"])%E.

  Definition ret_a : predl_trans' [uniq_borₛ (sliceₛ Eₛ)] (uniq_borₛ (sliceₛ Eₛ)) :=
    λ post '-[a], post a.

  (** RustHorn's specification on the values as Rust sees them: every element has only [x] valid;
      the returned borrow has the current value of [a] with [x] of the element [i] and [.1] of the
      element [k] incremented, and the final value of [a]. *)
  Definition incr_x_spec : predl_trans' [uniq_borₛ (sliceₛ Eₛ); intₛ usize; intₛ usize] (uniq_borₛ (sliceₛ Eₛ)) :=
    λ post '-[a; i; k], λ mask π, (Z.to_nat i < length (uniq_bor_current a))%nat ∧
      (Z.to_nat k < length (uniq_bor_current a))%nat ∧
      Forall (λ x: ~~ Eₛ, upat_p (phd x).2 = vmx) (uniq_bor_current a) ∧
      ∀ a': ~~ (uniq_borₛ (sliceₛ Eₛ)),
        vals <$> uniq_bor_current a' =
          imap (incr_vals (Z.to_nat i) (Z.to_nat k)) (vals <$> uniq_bor_current a) →
        uniq_bor_future a π = uniq_bor_future a' π →
        post a' mask π.

  Lemma incr_x_type ϝ α (kr va vi vk: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [kr ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} (slice_ty Et)] } ret_a]
        +[va ◁ᵥ &uniq{α} (slice_ty Et); vi ◁ᵥ int_ty usize; vk ◁ᵥ int_ty usize]
        (subst "return" kr (subst "a" va (subst "i" vi (subst "k" vk incr_x)))) incr_x_spec.
  Proof.
    rewrite /incr_x. pe_simpl_subst.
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
      tyapply (type_newlft [α]). iIntros (β).
      (* &mut a[i].0.x, at β *)
      tylet (rewrite -(Kel_uniq_vptr α); apply (type_borrow_place_instr _ _ _ va (PUniq α (Kel vi)) β u32t);
          [done|solve_typing|simpl; solve_typing..]).
      iIntros (vp); pe_simpl_subst.
      (* the element i absorbed through the union field *)
      tyseq (apply (type_vplace_slice_absorb_union_instr _ _ _ va (PUniq α PHole) Kx u32t β (VariableLength vi));
          [done|done|done|done|left; by eexists|solve_typing]).
      (* the element k focused, in the slice place whose column .0.x is blocked *)
      tyseq (apply (type_vplace_slice_focus_blk_path_instr _ _ _ va (PUniq α PHole) PHole (S1 β) vk);
          [done|done|done|left; by eexists|done|solve_typing]).
      cbn [pctx_plug].
      (* a[k].1 = a[k].1.wrapping_add(1) *)
      (* (the transformer of the read mentions β in [pctx_get]: closed by [simpl; reflexivity]) *)
      tyapply type_let; [rewrite -(Kel1_uniq_vexpr α β); apply (type_read_place_instr _ _ _ va (PUniq α (Kel1 β vk)) (OfTy u32t) u32t static);
        [by constructor|apply _|solve_typing|solve_typing]|solve_typing|simpl; reflexivity|].
      iIntros (vt); pe_simpl_subst.
      tylet (apply (type_val_int_instr u32); apply (bool_decide_unpack _); by vm_compute).
      iIntros (v1); pe_simpl_subst.
      tylet (apply (type_add_instr u32 vt v1)).
      iIntros (vu); pe_simpl_subst.
      tyapply type_seq; [rewrite -(Kel1_uniq_vexpr α β); eapply (type_write_place_instr _ _ _ va vu (PUniq α (Kel1 β vk)) (OfTy u32t) u32t);
        [by apply pctx_wty_same|apply resolve_just|cbn; solve_typing]|solve_typing|simpl; reflexivity|].
      cbn [pctx_plug].
      (* unfocus *)
      tyseq (apply (type_vplace_slice_unfocus_blk_instr _ _ _ va (PUniq α PHole) PHole (S1 β) (VariableLength vk));
          [done|done|done|left; by eexists|solve_typing]).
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
      (* end β: unblock the column .0.x through the union fields *)
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { simpl. eapply unblock_tctx_impl; last first.
        { apply (unblock_tctx_vplace_slice_col_union _ (PUniq α PHole) Kx u32t β);
            [done|done|by eexists|solve_typing|]. apply unblock_tctx_nil. }
        intros π xl xl' H. exact H. }
      (* the unions and the elements folded; a as a borrow *)
      rewrite -E1_plug.
      tyseq (apply (type_vplace_slice_union_fold_at_instr (UL:=UL) _ _ _ va Kf0 (PUniq α PHole) Utl (usel Utl vmx));
          [done|done|done|solve_typing]).
      rewrite uftys_usel.
      tyseq (apply (type_vplace_slice_fold_struct_instr _ _ _ va EL (PUniq α PHole)
          (+[Ut; u32t] : typel El)); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_to_uniq_instr _ _ _ va α Et); solve_typing).
      ty_jump_ret.
    }
    intros post [a [i [k []]]] mask π. simpl.
    rewrite /trans_upper /trans_tail /ret_a /=.
    destruct a as [[[[[la ys] ξa] da] ga] ia]. cbn [uniq_bor_current uniq_bor_set_current] in *.
    intros (Hi & Hk & Hm & Hspec).
    split; [exact Hm|]. split; [exact Hi|].
    set ii := match eval_path vi with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    set kk := match eval_path vk with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    intros Hii m1 Hm1. split; [exact Hk|].
    intros Hkk _ fb _ _ fb0 _ d g idx Hres [x' []] (Hζ & (zs & Hl & Hx' & Hz) & _) d0 g0 idx0.
    destruct m1 as [[[[[l1 y1] ζ1] d1] g1] idx1].
    cbn [uniq_bor_ξi uniq_bor_current uniq_bor_set_current uniq_bor_set_meta] in *.
    destruct x' as [[[[[[l' xs'] ξ'] d'] g'] idx'] ζm']. simpl in Hx'. injection Hx' as -> -> -> -> -> ->.
    apply Hspec; last first.
    { rewrite !uniq_bor_future_eq. apply (uniq_prvar_app_irrel (𝔄:=sliceₛ Eₛ)). }
    (* p was resolved: its final value is its current value incremented *)
    have Hres' : (π (uniq_prvar (𝔄:=u32ₛ) (int_wrap u32 (y1 + 1)) ζ1)).1 = int_wrap u32 (y1 + 1) := Hres.
    destruct (lookup_lt_is_Some_2 ys (Z.to_nat k) Hk) as [p Hp].
    have Hkl : (Z.to_nat k < length ys)%nat by exact Hk.
    rewrite Hkk in Hz |- *.
    rewrite (nth_lookup_Some _ _ _ _ Hp) nth_list_insert in Hz |- *; [|done..].
    rewrite list_insert_insert in Hz |- *. destruct p as [p0 [p1 []]]. cbn [phd ptl] in Hz |- *.
    cbn [uniq_bor_current uniq_bor_set_meta Datatypes.fst].
    apply list_eq=> j. rewrite list_lookup_fmap lookup_zip_with list_lookup_imap list_lookup_fmap.
    destruct (ys !! j) as [y|] eqn:Hy; last first.
    { rewrite list_lookup_insert_ne; [by rewrite Hy|]. intros Hj. rewrite Hj Hy in Hp. done. }
    have Hym := Forall_lookup_1 _ _ _ _ Hm Hy.
    destruct y as [[rc [o0 [o1 []]]] [n []]]. destruct o0 as [v0|], o1 as [v1|]; try (by inversion Hym).
    set n2 := if decide (j = Z.to_nat k) then int_wrap u32 (n + 1) else n.
    have Hy2 : <[Z.to_nat k:=-[p0; int_wrap u32 (p1 + 1)]]> ys !! j = Some -[(rc, -[Some v0; None]); n2].
    { rewrite /n2. case_decide as Hj.
      - subst j. rewrite Hp in Hy. injection Hy as -> ->. by rewrite list_lookup_insert.
      - rewrite list_lookup_insert_ne; [done|]. intros ?. apply Hj. congruence. }
    rewrite Hy2 /=.
    destruct (zs !! j) as [z|] eqn:Hzj; last first.
    { exfalso. apply lookup_ge_None in Hzj. apply lookup_lt_Some in Hy. rewrite Hl !length_insert in Hzj. have := Nat.lt_le_trans _ _ _ Hy Hzj. lia. }
    simpl. f_equal.
    have Hzv := Hz j _ z Hy2 Hzj.
    rewrite /vals /incr_vals /=. rewrite Hy /= /n2. f_equal. f_equal.
    have Hpa : ∀ n, false :: false :: false :: replicate n true ++ [] = [false; false] ++ fcode n ++ [] by done.
    rewrite !Hpa /blk_rfn blk_lookup_opt_col_filter in Hzv.
    case_decide as Hc; rewrite col_path_elem in Hc.
    - rewrite decide_False; [|intros ->; apply Hc; by rewrite Hii]. simpl in Hzv. by rewrite Hzv.
    - have Hj : j = ii by destruct (decide (j = ii)); [|exfalso; apply Hc; congruence].
      subst j. rewrite decide_True; [|by rewrite Hii].
      cbn [blk_lookup_opt] in Hzv. rewrite decide_True // in Hzv. simpl in Hzv.
      rewrite Hzv (uniq_prvar_app_irrel (𝔄:=u32ₛ) v0 (int_wrap u32 (y1 + 1))) Hres'.
      rewrite (nth_lookup_Some _ _ _ _ Hy) in Hm1. simpl in Hm1. by subst y1.
  Qed.
End slice_union_unblock.
