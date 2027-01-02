From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit sum union value_ctx own slice uniq_util uniq_bor
  place_own place_puniq place_resolve place_read place_write place_union place_deep place_sum
  place_sum_any place_sum_any_deep.
From lrust.typing Require Import tyapply place_fat place_proj_cases place_view slice_uniq_place slice_elem_place
  slice_focus_place place_res_rslv minirust_ops.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * A join of an enum at any variant below a union field of a focused slice element
    ([design_docs/vexcl-design.md], §4, example 2)

[pick_at] is [match v[i].0.a { Some(ref mut x) => r = x, None => r = other }; v[i].1 = 5;
*r = ( *r ).wrapping_add(1)] for [v: &mut [(U, u32)]], [union U { a: Option<u32>, b: u64 }]:
the element [i] is focused, [b] invalidated (IL) and the union unfolded at [a] (U) at the focused
element, the discriminant of [v[i].0.a] read ([type_case_vplace_deep] at the union field of the
element), and both joins ([type_sum_sumany_vplace_instr] at [Some], where the payload is
borrowed, and [type_sum_sumany_vplace_skips_instr] at [None]) are at the union field of the
focused element. The continuation writes [v[i].1] (the sibling of the union whose field is the
enum at any variant), gives [v] up with the element focused ([tctx_drop_vplace_uniq]) and
increments [*r]. *)

Section union_sum_join_slice.
  Context `{!typeG Σ}.

  Notation u32t := (int_ty u32).
  Notation u32ₛ := (intₛ u32).
  Notation u64t := (int_ty u64).
  Notation u64ₛ := (intₛ u64).
  Local Definition Ol : syn_typel := [unitₛ; u32ₛ].
  Local Definition OL := tagged_layout (syn_mty <$> Ol).
  Local Definition otyl : typel Ol := +[(); u32t]%T.
  Local Definition Ot := enum_ty OL otyl.
  Local Definition Oₛ := (enumₛ OL Ol)%ST.
  Local Definition Ul : syn_typel := [Oₛ; u64ₛ].
  Local Definition UL := c_union_layout (syn_mty <$> Ul).
  Local Definition Uₛ := unionₛ UL Ul.
  Local Definition Utl : typel Ul := +[Ot; u64t].
  Local Definition Ut := union_ty UL Utl.
  Local Definition wO : ~~ Oₛ := pinj (Xl:=Ol) 0%fin ().
  (* The element [(U, u32)]. *)
  Local Definition El : syn_typel := [Uₛ; u32ₛ].
  Local Definition EL := c_layout (syn_mty <$> El).
  Local Definition Eₛ := structₛ EL El.
  Local Definition Et := struct_ty EL +[Ut; u32t].
  Local Definition E0 : lty Eₛ := StructLty EL (hmap (λ _ ty, OfTy ty) (+[Ut; u32t] : typel El)).
  Local Definition wU : ~~ Uₛ := ([], -[None; None]).
  Local Definition wE : ~~ Eₛ := -[wU; 0%Z].

  Local Notation Unone := (+[None; None] : hlist (λ 𝔄, option (lty 𝔄)) Ul).
  Local Notation lts1 α := (+[OfTy ()%T; UniqBlocked u32t α] : hlist lty Ol).
  Local Notation Ua1 α := (hlist_set Unone 0%fin (Some (SumAnyLty OL (lts1 α)))).

  (** The focused element [i]: its field [.0], the field [a] of the union, its payload at [Some],
      and the field [.1] after the join. *)
  Notation Kel0 vi := (PSliceAt E0 (VariableLength (of_val vi)) wE (PField EL +[] PHole +[OfTy u32t])).
  Notation Kela vi := (PSliceAt E0 (VariableLength (of_val vi)) wE
    (PField EL +[] (PUnionF UL Utl Unone 0%fin wO PHole) +[OfTy u32t])).
  Notation Kpay vi := (PSliceAt E0 (VariableLength (of_val vi)) wE
    (PField EL +[] (PUnionF UL Utl Unone 0%fin wO (PSum OL otyl 1%fin 0%Z PHole)) +[OfTy u32t])).
  Notation Kel1 α vi := (PSliceAt E0 (VariableLength (of_val vi)) wE
    (PField EL +[UnionLty UL Utl (Ua1 α)] PHole +[])).
  Notation el v i := (PEIndex (VariableLength i) (syn_bsize Eₛ) ((PEVal v) .*{sliceₛ Eₛ})).

  (** The focused element after the join. *)
  Local Notation E1 α := (StructLty EL +[UnionLty UL Utl (Ua1 α); OfTy u32t]).

  Local Lemma uapart_a : uapart UL Ul [true; false].
  Proof.
    apply (uapart_one UL Ul [true; false] (0%fin : fin 2)). intros j. inv_fin j; [done|]. intros j.
    inv_fin j; [done|]. intros j. inv_fin j.
  Qed.

  Local Lemma wf_to_a α vi (i: fin 2) :
    lty_wf_to (pctx_pos (PUniq α (Kela vi))) (SumLty OL otyl i (lts1 α +!! i)) (SumAnyLty OL (lts1 α)).
  Proof.
    apply lty_wf_to_sum_sumany_uk; [done|by right; left|intros j; apply _| |].
    - intros j. inv_fin j; [done|intros j; inv_fin j; [done|intros j; inv_fin j]].
    - intros j _. inv_fin j; [|intros j; inv_fin j; [|intros j; inv_fin j]];
        simpl; split_and!; try done; first [apply _|apply TCForall_Forall; apply _].
  Qed.

  Definition ret_unit : predl_trans' [] (Π! []) := λ post '-[], post -[].

  (** The values of an element as Rust sees them: the valid fields of the union, and [.1]. *)
  Local Notation Vt := (plist (λ 𝔄, option (~~ 𝔄)) Ul * Z)%type.
  Local Definition vals (x: ~~ Eₛ) : Vt := ((phd x).2, phd (ptl x)).

  (** RustHorn's specification on the values as Rust sees them: [v[i].0.a] is valid; the final
      [v] is the current one with [v[i].0] at [a = None] or [a = Some(x + 1)] (only [a] valid) and
      [v[i].1 = 5]; at [None] [other] is incremented. *)
  Definition pick_at_spec : predl_trans' [uniq_borₛ (sliceₛ Eₛ); intₛ usize; uniq_borₛ u32ₛ] (Π! []) :=
    λ post '-[v; i; o], λ mask π,
      (Z.to_nat i < length (uniq_bor_current v))%nat ∧
      is_Some ((phd (nth (Z.to_nat i) (uniq_bor_current v) wE)).2 -!! 0%fin) ∧
      ((phd (nth (Z.to_nat i) (uniq_bor_current v) wE)).2 -!! 0%fin = Some (pinj (Xl:=Ol) 0%fin ()) →
        vals <$> uniq_bor_future v π =
          <[Z.to_nat i := ((-[Some (pinj (Xl:=Ol) 0%fin ()); None], 5%Z) : Vt)]> (vals <$> uniq_bor_current v) →
        uniq_bor_future o π = int_wrap u32 (uniq_bor_current o + 1) → post -[] mask π) ∧
      (∀ a, (phd (nth (Z.to_nat i) (uniq_bor_current v) wE)).2 -!! 0%fin = Some (pinj (Xl:=Ol) 1%fin a) →
        vals <$> uniq_bor_future v π =
          <[Z.to_nat i := ((-[Some (pinj (Xl:=Ol) 1%fin (int_wrap u32 (a + 1))); None], 5%Z) : Vt)]>
            (vals <$> uniq_bor_current v) →
        uniq_bor_future o π = uniq_bor_current o → post -[] mask π).

  (** The values of the elements of the slice place after the join and the write of [.1]. *)
  Local Lemma vals_den α vi ii (ys: list (~~ Eₛ)) cs (j: fin 2) (a: ~~ (Ol !!ₗ j)) ζm π :
    px_len (VariableLength (of_val vi)) 0 = ii → (ii < length ys)%nat →
    vals <$> prfn_den (lty_rfn (SliceAtLty E0 (VariableLength (of_val vi)) (E1 α))
      (<[ii := -[(cs, -[Some (pinj (Xl:=Ol) j a); None]); 5%Z]]> ys) ζm []) π =
    <[ii := ((-[Some (pinj (Xl:=Ol) j (prfn_den (lty_rfn (lts1 α +!! j) a ζm
        (false :: fcode 0 ++ fcode 0 ++ fcode ii ++ [])) π)); None], 5%Z) : Vt)]> (vals <$> ys).
  Proof.
    intros Hii Hl. cbn [lty_rfn prfn_den]. rewrite Hii.
    apply list_eq=> k. rewrite !list_lookup_fmap list_lookup_imap.
    destruct (decide (k = ii)) as [->|Hk].
    - rewrite list_lookup_insert; [|by rewrite ?length_insert ?length_fmap]. rewrite list_lookup_insert; [|by rewrite ?length_insert ?length_fmap].
      cbn [fmap option_fmap option_map]. case_decide as Hd; [|done]. f_equal. clear Hii Hd.
      revert a. inv_fin j; [|intros j; inv_fin j; [|intros j; inv_fin j]]; intros a; reflexivity.
    - rewrite !list_lookup_insert_ne //. rewrite list_lookup_fmap.
      destruct (ys !! k) as [[[cs' [o0 [o1 []]]] [n []]]|]; [|done].
      cbn [fmap option_fmap option_map]. f_equal.
      destruct o0 as [[[]|[?|[]]]|], o1; reflexivity.
  Qed.

  (** The current value of [v] after the write of [v[i].1]. *)
  Local Lemma cur_write α vi (m: ~~ (uniq_borₛ (sliceₛ Eₛ))) fb :
    let ii := px_len (VariableLength (of_val vi)) 0 in
    (ii < length (uniq_bor_current m))%nat →
    uniq_bor_current (pctx_bset (PUniq α (Kel1 α vi)) (pctx_set (PUniq α (Kel1 α vi)) m 5%Z) 0 fb) =
      <[ii := -[phd (nth ii (uniq_bor_current m) wE); 5%Z]]> (uniq_bor_current m).
  Proof.
    intros ii Hl. destruct m as [[[[[l ys] ξ] d] g] idx]. cbn [uniq_bor_current] in Hl.
    rewrite /ii in Hl |- *. cbn in Hl |- *.
    set k := (match eval_path vi with Some #(VInt z) => Z.to_nat z | _ => 0%nat end) in Hl |- *.
    rewrite nth_list_insert; [|done]. rewrite list_insert_insert. f_equal.
    destruct (nth k ys wE) as [x1 [x2 []]] eqn:Hn. rewrite ?Hn. reflexivity.
  Qed.

  Local Lemma fut_irrel {𝔄} l (x x': ~~𝔄) ξ d g idx l' d' g' idx' π :
    uniq_bor_future (l, x, ξ, d, g, idx) π = uniq_bor_future (l', x', ξ, d', g', idx') π.
  Proof. rewrite !uniq_bor_future_eq. apply uniq_prvar_app_irrel. Qed.

  (** The future value of [v] after the write of [v[i].1]. *)
  Local Lemma fut_write α vi (m: ~~ (uniq_borₛ (sliceₛ Eₛ))) fb π :
    uniq_bor_future (pctx_bset (PUniq α (Kel1 α vi)) (pctx_set (PUniq α (Kel1 α vi)) m 5%Z) 0 fb) π =
      uniq_bor_future m π.
  Proof.
    destruct m as [[[[[l ys] ξ] d] g] idx]. rewrite /uniq_bor_future /=.
    match goal with |- (π (PrVar (_ ↾ ?p) _)).1 = (π (PrVar (_ ↾ ?q) _)).1 => by rewrite (proof_irrel p q) end.
  Qed.

  (*
  ```
  fn pick_at<'a>(v: &'a mut [(U, u32)], i: usize, other: &'a mut u32) {
      let r: &mut u32;
      unsafe {
          match v[i].0.a { Some(ref mut x) => r = x, None => r = other }   // join at k
          v[i].1 = 5;
      }
      *r = ( *r ).wrapping_add(1);
  }
  ```
  (requires [v[i].0.a] valid)
  *)
  Definition pick_at : expr := (
    Skip;;                                                           (* v as a place *)
    Seq Skip Skip;;                                                  (* the elements of *v unfolded *)
    Seq Skip Skip;;                                                  (* focus on v[i] *)
    (Skip;; Skip);;                                                  (* invalidate v[i].0.b *)
    (Skip;; Skip);;                                                  (* v[i].0 at a *)
    letcont: "k" ["r"] :=
      let: "five" := MLit (VInt 5) in
      pe_addr ((el "v" "i") .[struct_offset EL El 1]) <-{MInt u32} "five";;       (* v[i].1 = 5 *)
      Skip;;                                                         (* r as a place *)
      let: "s" := !ᶜ{MInt u32} (pe_addr ((PEVal "r") .*{u32ₛ})) in let: "one" := MLit (VInt 1) in
      let: "w" := BinOp (IntOp IAdd u32) "s" "one" in pe_addr ((PEVal "r") .*{u32ₛ}) <-{MInt u32} "w";;
      Skip;;                                                         (* resolve r *)
      jump: "return" [] in
    case: GetDiscr (syn_mty Oₛ) (pe_addr ((el "v" "i") .[struct_offset EL El 0] .[union_offset UL Ul 0])) of
      [ skips 3 (Seq Skip Skip);;                                    (* None: join, paying the receipts *)
        jump: "k" ["other"];
        let: "x" := &ᵘ (pe_ptr ((el "v" "i") .[struct_offset EL El 0] .[union_offset UL Ul 0]
          .as[1] .[enum_offset OL Ol 1])) in
        Skip;;                                                       (* Some: other resolved *)
        Seq Skip Skip;;                                              (* join *)
        jump: "k" ["x"] ])%E.

  (** The specification of the continuation of [pick_at]: [v[i].1] written, [v] given up, [*r]
      incremented. *)
  Definition k_at_spec α (vi: val) : predl_trans' [uniq_borₛ u32ₛ; vplaceₛ (uniq_borₛ (sliceₛ Eₛ))] (Π! []) :=
    λ post '-[r; x], λ mask π, ∀ fb, syn_sbytes (5%Z: ~~ u32ₛ) fb →
      uniq_bor_future (pctx_bset (PUniq α (Kel1 α vi)) (pctx_set (PUniq α (Kel1 α vi))
        (x.1: ~~ (uniq_borₛ (sliceₛ Eₛ))) 5%Z) 0 fb) π =
        prfn_den (lty_rfn (SliceAtLty E0 (VariableLength (of_val vi)) (E1 α))
          (uniq_bor_current (pctx_bset (PUniq α (Kel1 α vi)) (pctx_set (PUniq α (Kel1 α vi))
            (x.1: ~~ (uniq_borₛ (sliceₛ Eₛ))) 5%Z) 0 fb)) x.2 []) π →
      uniq_bor_future r π = int_wrap u32 (uniq_bor_current r + 1) →
      post -[] mask π.
  Global Arguments k_at_spec : simpl never.

  Lemma pick_at_type ϝ α (kr va vi vo: val) :
    let I := InvCtx [] ϝ AtomicClosed in
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] I
        [kr ◁cont{[ϝ ⊑ₗ []], I, λ v: vec val 0, +[] } ret_unit]
        +[va ◁ᵥ &uniq{α} (slice_ty Et); vi ◁ᵥ int_ty usize; vo ◁ᵥ &uniq{α} u32t]
        (subst "return" kr (subst "v" va (subst "i" vi (subst "other" vo pick_at))))
        pick_at_spec.
  Proof.
    intros I. rewrite /pick_at. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_slice_to_vplace_instr _ _ _ va α Et). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_vplace_slice_unfold_struct_instr _ _ _ va EL (PUniq α PHole)
          (+[Ut; u32t] : typel El)); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ va (PUniq α PHole) PHole E0 vi);
          [done|done|by intros|done|done|done|solve_typing]).
      cbn [pctx_plug].
      tyseq (apply (type_union_invalidate_leaf_vplace_instr (UL:=UL) _ _ _ va (PUniq α (Kel0 vi)) Utl 1%fin);
          [apply _|simpl; solve_typing]).
      tyseq (apply (type_unfold_vplace_union_instr (UL:=UL) _ _ _ va (PUniq α (Kel0 vi)) Utl [true; false]);
          [apply uapart_a|simpl; solve_typing]).
      iApply (type_cont_norec [BNamed "r"]
        (λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} u32t; va ◁ₗ pctx_plug (PUniq α (Kela vi)) (SumAnyLty OL (lts1 α))])
        (k_at_spec α vi) [ϝ ⊑ₗ []] I).
      2: { iIntros (k v). inv_vec v=> vr. pe_simpl_subst.
        tyapply typed_body_impl; last first.
        { tylet (apply (type_val_int_instr u32); apply (bool_decide_unpack _); by vm_compute).
          iIntros (v5); pe_simpl_subst.
          tyapply type_seq.
          { eapply (type_write_place_instr _ _ _ va v5 (PUniq α (Kel1 α vi)) (OfTy u32t) u32t);
              [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]. }
          { solve_typing. } { cbn [pctx_bset pctx_set pctx_get pctx_hole_offset pctx_in_region]; reflexivity. }
          tyapply typed_body_tctx_incl.
          { eapply (tctx_incl_frame_r +[_] +[] +[_]). apply tctx_drop_vplace_uniq; [solve_typing|done|done]. }
          tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vr α u32t). }
          { solve_typing. } { reflexivity. }
          have HR : pctx_rleaf (PUniq α PHole) (OfTy u32t) u32t static by constructor.
          tyapply type_let; [apply (type_read_place_instr _ _ _ vr (PUniq α PHole) (OfTy u32t) u32t static);
            [exact HR|apply _|solve_typing|solve_typing]|solve_typing|simpl; reflexivity|].
          iIntros (vs); pe_simpl_subst.
          tylet (apply (type_val_int_instr u32); apply (bool_decide_unpack _); by vm_compute).
          iIntros (v1); pe_simpl_subst.
          tylet (apply (type_add_instr u32 vs v1)).
          iIntros (vw); pe_simpl_subst.
          tyapply type_seq.
          { eapply (type_write_place_instr _ _ _ vr vw (PUniq α PHole) (OfTy u32t) u32t);
              [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]. }
          { solve_typing. } { simpl. reflexivity. }
          tyapply typed_body_tctx_incl. { apply tctx_vplace_to_uniq. }
          tyapply type_seq.
          { apply (type_resolve_val_instr vr (&uniq{α} u32t)). apply uniq_bor.uniq_resolve. solve_typing. }
          { solve_typing. } { reflexivity. }
          ty_jump_ret. }
        intros post [r [x []]] mask π Hπ. rewrite /k_at_spec in Hπ. rewrite /trans_upper /trans_tail /ret_unit.
        cbn - [pctx_bset pctx_set]. intros _ fb Hfb Hx _ fb' _ d g idx Hres. apply (Hπ fb Hfb); [exact Hx|].
        destruct r as [[[[[l y] ξ] d'] g'] idx']. rewrite uniq_bor_future_eq.
        rewrite (uniq_prvar_app_irrel y (int_wrap u32 (y + 1))). exact Hres. }
      iIntros (k). pe_simpl_subst.
      iApply (type_case_vplace_deep _ _ _ _ va (PUniq α (Kela vi)) otyl +[vo ◁ᵥ &uniq{α} u32t] _ _ -[_; _]);
        [simpl; solve_typing|].
      iSplitL; [|iSplitL; [|done]].
      - tyapply type_seq.
        { apply (type_sum_sumany_vplace_skips_instr _ _ _ va (PUniq α (Kela vi)) otyl 0%fin (lts1 α) 3);
            [simpl; solve_typing|reflexivity|apply wf_to_a|simpl; lia|].
          apply lty_blk_ok_incl. simpl. constructor; [solve_typing|constructor]. }
        { solve_typing. } { simpl. reflexivity. }
        tyexact (type_jump (𝔅l:=[uniq_borₛ u32ₛ; vplaceₛ (uniq_borₛ (sliceₛ Eₛ))]) _ _ _ [# vo]).
        { by apply elem_of_list_here. }
        { solve_typing. }
        { apply resolve_tctx_just. }
        { reflexivity. }
      - tyapply type_let.
        { apply (type_borrow_place_instr _ _ _ va (PUniq α (Kpay vi)) α u32t); [done|solve_typing|simpl; solve_typing..]. }
        { solve_typing. } { simpl. reflexivity. }
        iIntros (vx). pe_simpl_subst.
        tyapply type_seq.
        { apply (type_resolve_val_instr vo (&uniq{α} u32t)). apply uniq_bor.uniq_resolve. solve_typing. }
        { solve_typing. } { reflexivity. }
        tyapply type_seq.
        { apply (type_sum_sumany_vplace_instr _ _ _ va (PUniq α (Kela vi)) otyl 1%fin (lts1 α));
            [simpl; solve_typing|reflexivity|apply wf_to_a|by fun_ext=> e; fun_ext=> mm; simpl; lia|
             simpl; set_solver|done]. }
        { solve_typing. } { simpl. reflexivity. }
        tyexact (type_jump (𝔅l:=[uniq_borₛ u32ₛ; vplaceₛ (uniq_borₛ (sliceₛ Eₛ))]) _ _ _ [# vx]).
        { by apply elem_of_list_here. }
        { solve_typing. }
        { apply resolve_tctx_just. }
        { reflexivity. }
    }
    intros post [v [i [o []]]] mask π (Hi & Hs & HN & HS).
    rewrite /trans_upper /trans_tail. cbn - [pctx_bset].
    set ii := match eval_path vi with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    split; [exact Hi|]. intros Hii.
    destruct v as [[[[[lv ys] ξv] dv] gv] iv]. cbn [uniq_bor_current uniq_bor_set_current] in *.
    destruct (lookup_lt_is_Some_2 ys (Z.to_nat i) Hi) as [[[cs [o0 [o1 []]]] [n []]] Hp].
    rewrite (nth_lookup_Some _ _ _ _ Hp) in Hs HN HS. rewrite Hii (nth_lookup_Some _ _ _ _ Hp).
    destruct Hs as [a0 Ha0]. cbn in Ha0. subst o0.
    rewrite nth_list_insert; [|done]. cbn - [pctx_bset]. split; [done|].
    destruct a0 as [[]|[a|[]]].
    - rewrite /k_at_spec. cbn - [uniq_bor_future lty_rfn prfn_den pctx_bset pctx_set]. intros fb Hfb Hx Ho. apply HN; [done| |exact Ho].
      rewrite fut_write in Hx. cbn [fst snd] in Hx.
      rewrite (fut_irrel lv ys (<[Z.to_nat i:=-[(cs, -[Some (inl ()); None]); n]]> ys) ξv dv gv iv lv dv gv iv) Hx.
      rewrite cur_write; [|cbn [uniq_bor_current]; rewrite length_insert; change (ii < length ys)%nat; rewrite Hii; exact Hi].
      cbn [uniq_bor_current]. change (px_len (VariableLength (of_val vi)) 0) with ii.
      rewrite Hii nth_list_insert; [|exact Hi]. rewrite list_insert_insert. cbn [phd].
      rewrite (vals_den α vi (Z.to_nat i) ys cs 0%fin ()); [|exact Hii|exact Hi].
      reflexivity.
    - simpl. rewrite /k_at_spec. cbn - [uniq_bor_future lty_rfn prfn_den pctx_bset pctx_set].
      destruct o as [[[[[lo yo] ξo] dO] go] idxo]. intros m1 Hm1 Ho fb Hfb Hx Hr. apply (HS a); [done| |exact Ho].
      destruct m1 as [[[[[l1 y1] ξ1] d1] g1] idx1]. cbn [uniq_bor_current uniq_bor_ξi] in Hm1. cbn [uniq_bor_current uniq_bor_ξi] in Hx.
      rewrite nth_list_insert in Hm1; [|exact Hi]. cbn in Hm1. subst y1.
      rewrite fut_write in Hx. cbn [fst snd] in Hx.
      rewrite (fut_irrel lv ys (<[Z.to_nat i:=-[(cs, -[Some (inr (inl a)); None]); n]]> ys) ξv dv gv iv lv dv gv iv) Hx.
      rewrite cur_write; [|cbn [uniq_bor_current]; rewrite length_insert; change (ii < length ys)%nat; rewrite Hii; exact Hi].
      cbn [uniq_bor_current]. change (px_len (VariableLength (of_val vi)) 0) with ii.
      rewrite Hii nth_list_insert; [|exact Hi]. rewrite list_insert_insert. cbn [phd].
      rewrite (vals_den α vi (Z.to_nat i) ys cs 1%fin a); [|exact Hii|exact Hi].
      rewrite (lty_rfn_ublk_entry _ _ _ _ _ ξ1); [|cbn; by rewrite decide_True].
      rewrite uniq_bor_future_eq in Hr. simpl in Hr. cbn - [uniq_prvar]. by rewrite Hr.
  Qed.
End union_sum_join_slice.
