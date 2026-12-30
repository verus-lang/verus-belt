From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int value_ctx own slice uniq_bor place_resolve
  place_read place_write.
From lrust.typing Require Import uniq_util tyapply place_fat place_proj_cases place_puniq
  slice_uniq_place slice_elem_place slice_focus_place slice_absorb_place slice_share_place
  minirust_ops place_view place_ghost function.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * A shared column of a uniform slice place ([design_docs/slice-unfold-design.md], §3.4 rule 4)

[f] shares the field [.0] of the element [i] of a [&mut [(u64, u64)]] and, while it is shared,
increments the field [.1] of the element [j]: the elements of the referent are unfolded ([P0 :=
StructLty PL (hmap OfTy +[u64t; u64t])]), the element [i] is focused, its field [.0] is shared
by the generic rule ([type_share_place_instr], at the hole [PSliceAt]), and the focused element
is absorbed by the share-absorb ([type_vplace_slice_share_absorb_instr]): the slice place is
[SliceLty (Sh α)], [Sh α := StructLty PL +[ShrBlocked (OfTy u64t) α; OfTy u64t]], the field [.0]
of every other element is shared at [α] too. The element [j] is then focused in that slice place
([type_vplace_slice_focus_blk_path_instr], whose [Skip]s mint the receipt of the shared column of
the focused copy), its field [.1] read and written, [*x] read through the shared reference,
[v[j].1] read again (the index [j] is evaluated once: the focus checks it), and the element
unfocused. The place is given up ([tctx_drop_vplace_uniq]; a shared column needs no unblock
before it): the final value of the slice is its current value with [.1] of the element [j]
incremented.

[get_set] shares [v[i].0] at a local lifetime [β] and reads it; at the end of [β] the shared
column is unblocked at once ([unblock_tctx_vplace_slice_comp], through [scunblk_slice]): the
elements are [P0] again, and [v[j].0] is written through the stage-3 focus. *)

Section slice_share.
  Context `{!typeG Σ}.

  Notation u64t := (int_ty u64).
  Notation u64ₛ := (intₛ u64).
  Local Definition PL := c_layout [MInt u64; MInt u64].
  Local Definition Pl := [u64ₛ; u64ₛ].
  Local Definition Pt := struct_ty PL +[u64t; u64t].
  Local Definition Pₛ := structₛ PL Pl.
  Local Definition P0 : lty Pₛ := StructLty PL (hmap (λ _ ty, OfTy ty) (+[u64t; u64t] : typel Pl)).

  (** The field [.0] of a pair. *)
  Notation Kf0 := (PField PL +[] PHole +[OfTy u64t]).
  (** The field [.0] of the focused element [i] (a default value of the element). *)
  Notation Kel vi := (PSliceAt P0 (VariableLength (of_val vi)) (-[0%Z; 0%Z]: ~~ Pₛ) Kf0).
  (** The place [a[i].0] of the referent of the pointer [a]. *)
  Notation fst a i := ((PEIndex (VariableLength i) (syn_bsize Pₛ) ((PEVal a) .*{sliceₛ Pₛ}))
    .[struct_offset PL Pl 0]).

  Lemma Kel_uniq_vptr α (va vi: val) : pctx_vptr (PUniq α (Kel vi)) va = pe_ptr (fst va vi).
  Proof. done. Qed.

  (** The element place type of a slice place whose column [.0] is shared at [α]. *)
  Notation Sh α := (pctx_plug Kf0 (ShrBlocked (OfTy u64t) α)).
  (** The field [.1] of the focused element [k] of the slice place of [Sh α]. *)
  Notation Kel1 α vk := (PSliceAt (Sh α) (VariableLength (of_val vk)) (-[0%Z; 0%Z]: ~~ Pₛ)
    (PField PL +[ShrBlocked (OfTy u64t) α] PHole +[])).
  (** The place [a[k].1] of the referent of the pointer [a]. *)
  Notation snd a k := ((PEIndex (VariableLength k) (syn_bsize Pₛ) ((PEVal a) .*{sliceₛ Pₛ}))
    .[struct_offset PL Pl 1]).

  Lemma Kel1_uniq_vexpr α (va vk: val) : pctx_vexpr (PUniq α (Kel1 α vk)) va = pe_addr (snd va vk).
  Proof. done. Qed.

  (** The list of pairs [xs] with the field [.1] of element [j] incremented (wrapping). *)
  Local Definition incr_at (xs: list (~~ Pₛ)) (j: nat) : list (~~ Pₛ) :=
    match xs !! j with
    | Some p => <[j := -[phd p; int_wrap u64 (phd (ptl p) + 1)]]> xs
    | None => xs
    end.

  (*
  ```
  fn f(v: &mut [(u64, u64)], i: usize, j: usize) -> u64 {
      let x = &v[i].0;
      v[j].1 = v[j].1.wrapping_add(1);   // v[j].1 += 1, without the overflow check
      x.wrapping_add(v[j].1)             // *x + v[j].1, without the overflow check
  }
  ```
  (Rust accepts the write while [v[i].0] is shared: the column [.1] is not borrowed.)
  *)
  Definition f : expr := (
    Skip;;                                                           (* v as a place *)
    Seq Skip Skip;;                                                  (* the elements of *v unfolded *)
    Seq Skip Skip;;                                                  (* focus on v[i] *)
    let: "x" := &ˢ (pe_ptr (fst "v" "i")) in                         (* &v[i].0 *)
    Seq Skip Skip;;                                                  (* share-absorb *)
    skips 1 (Seq Skip Skip);;                                        (* focus on v[j] *)
    let: "t" := !ᶜ{MInt u64} (pe_addr (snd "v" "j")) in let: "one" := MLit (VInt 1) in
    let: "u" := BinOp (IntOp IAdd u64) "t" "one" in pe_addr (snd "v" "j") <-{MInt u64} "u";;
    let: "a" := !ᶜ{MInt u64} "x" in                                  (* *x *)
    let: "b" := !ᶜ{MInt u64} (pe_addr (snd "v" "j")) in              (* v[j].1 *)
    Seq Skip Skip;;                                                  (* unfocus *)
    let: "r" := BinOp (IntOp IAdd u64) "a" "b" in
    jump: "return" ["r"])%E.

  Definition ret_r : predl_trans' [u64ₛ] u64ₛ := λ post '-[r], post r.

  (** RustHorn's specification: both indices in bounds; the result is [v[i].0 + v[j].1] after
      the increment, and the final slice is the current one with [.1] of the element [j]
      incremented. *)
  Definition f_spec : predl_trans' [uniq_borₛ (sliceₛ Pₛ); intₛ usize; intₛ usize] u64ₛ :=
    λ post '-[v; i; j], λ mask π, (Z.to_nat i < length (uniq_bor_current v))%nat ∧
      (Z.to_nat j < length (uniq_bor_current v))%nat ∧
      (uniq_bor_future v π = incr_at (uniq_bor_current v) (Z.to_nat j) →
        post (int_wrap u64 (phd (nth (Z.to_nat i) (uniq_bor_current v) -[0%Z; 0%Z]) +
          phd (ptl (nth (Z.to_nat j) (incr_at (uniq_bor_current v) (Z.to_nat j)) -[0%Z; 0%Z])))) mask π).

  Lemma f_type ϝ α (kr vv vi vj: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [kr ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ u64t] } ret_r]
        +[vv ◁ᵥ &uniq{α} (slice_ty Pt); vi ◁ᵥ int_ty usize; vj ◁ᵥ int_ty usize]
        (subst "return" kr (subst "v" vv (subst "i" vi (subst "j" vj f)))) f_spec.
  Proof.
    rewrite /f. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      (* v as a place; the elements of its referent unfolded; its element i focused *)
      tyapply type_seq. { apply (type_uniq_slice_to_vplace_instr _ _ _ vv α Pt). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_vplace_slice_unfold_struct_instr _ _ _ vv PL (PUniq α PHole)
          (+[u64t; u64t] : typel Pl)); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ vv (PUniq α PHole) PHole P0 vi);
          [done|done|by intros|done|done|done|solve_typing]).
      cbn [pctx_plug].
      (* &v[i].0, at α *)
      tylet (rewrite -(Kel_uniq_vptr α); eapply (type_share_place_instr _ _ _ vv (PUniq α (Kel vi)) α
          (OfTy u64t) u64t); [done|apply lty_sleaf_ofty; solve_typing|simpl; solve_typing..]).
      iIntros (vx); pe_simpl_subst.
      cbn [pctx_plug].
      (* the element i absorbed: the column .0 shared *)
      tyseq (apply (type_vplace_slice_share_absorb_instr _ _ _ vv (PUniq α PHole) Kf0 u64t α
          (VariableLength vi)); [done|done|done|left; by eexists|solve_typing..]).
      (* the element j focused, in the slice place whose column .0 is shared *)
      tyseq (apply (type_vplace_slice_focus_blk_path_instr _ _ _ vv (PUniq α PHole) PHole (Sh α) vj);
          [done|done|done|left; by eexists|done|solve_typing]).
      cbn [pctx_plug].
      (* v[j].1 = v[j].1.wrapping_add(1) *)
      tylet (rewrite -(Kel1_uniq_vexpr α); apply (type_read_place_instr _ _ _ vv (PUniq α (Kel1 α vj))
          (OfTy u64t) u64t static); [by constructor|apply _|solve_typing|solve_typing]).
      iIntros (vt); pe_simpl_subst.
      tylet (apply (type_val_int_instr u64); apply (bool_decide_unpack _); by vm_compute).
      iIntros (v1); pe_simpl_subst.
      tylet (apply (type_add_instr u64 vt v1)).
      iIntros (vu); pe_simpl_subst.
      tyseq (rewrite -(Kel1_uniq_vexpr α); eapply (type_write_place_instr _ _ _ vv vu (PUniq α (Kel1 α vj))
          (OfTy u64t) u64t); [by apply pctx_wty_same|apply resolve_just|solve_typing]).
      cbn [pctx_plug].
      (* *x *)
      tylet (apply (type_load_shr_ty_copy_instr α u64t); [apply _|solve_typing|solve_typing]).
      iIntros (va); pe_simpl_subst.
      (* v[j].1 read *)
      tylet (rewrite -(Kel1_uniq_vexpr α); apply (type_read_place_instr _ _ _ vv (PUniq α (Kel1 α vj))
          (OfTy u64t) u64t static); [by constructor|apply _|solve_typing|solve_typing]).
      iIntros (vb); pe_simpl_subst.
      tyseq (apply (type_vplace_slice_unfocus_blk_instr _ _ _ vv (PUniq α PHole) PHole (Sh α)
          (VariableLength vj)); [done|done|done|left; by eexists|solve_typing]).
      tylet (apply (type_add_instr u64 va vb)).
      iIntros (vr); pe_simpl_subst.
      (* v and x given up, r returned *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_]). apply (tctx_incl_frame_r +[_] +[]).
        apply tctx_drop_vplace_uniq; [solve_typing|done|done]. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_]). apply tctx_incl_resolve_head. }
      ty_jump_ret.
    }
    intros post [v [i [j []]]] mask π. simpl.
    intros (Hi & Hj & Hspec). rewrite /trans_upper /trans_tail /ret_r /=.
    set ii := match eval_path vi with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    set jj := match eval_path vj with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    split; [exact Hi|]. intros Hii. split; [exact Hj|]. intros Hjj _ fb _.
    rewrite /trans_lower /=. intros Hfin.
    destruct v as [[[[[lv ys] ξv] dv] gv] iv]. cbn [uniq_bor_current uniq_bor_set_current] in *.
    rewrite uniq_bor_future_eq in Hfin. rewrite (uniq_prvar_app_irrel _ ys) in Hfin.
    destruct (lookup_lt_is_Some_2 ys (Z.to_nat j) Hj) as [p Hp].
    rewrite /incr_at Hp in Hspec. rewrite Hii Hjj in Hfin |- *.
    destruct p as [p0 [p1 []]].
    have Hn : nth (Z.to_nat j) ys -[0%Z; 0%Z] = -[p0; p1] by apply nth_lookup_Some.
    rewrite Hn in Hfin |- *. cbn [phd ptl] in *.
    rewrite list_insert_insert in Hfin |- *.
    rewrite nth_list_insert in Hfin Hspec |- *; [|exact Hj].
    cbn [phd ptl] in *.
    rewrite nth_list_insert; [|exact Hj]. cbn [phd ptl].
    apply Hspec. rewrite uniq_bor_future_eq Hfin.
    apply list_eq=> n. rewrite list_lookup_fmap list_lookup_imap.
    by destruct (_ !! n) as [[x0 [x1 []]]|].
  Qed.
  (** ** A shared column at a local lifetime, unblocked at its end: [get_set] *)

  Lemma Kel_uniq_vexpr α (va vi: val) : pctx_vexpr (PUniq α (Kel vi)) va = pe_addr (fst va vi).
  Proof. done. Qed.

  (*
  ```
  fn get_set(v: &mut [(u64, u64)], i: usize, j: usize) -> u64 {
      let y = { let x = &v[i].0; *x };   // the shared borrow, at a local lifetime 'β
      v[j].0 = y;                        // after 'β: the column .0 is not shared any more
      y
  }
  ```
  *)
  Definition get_set : expr := (
    Skip;;                                                           (* v as a place *)
    Seq Skip Skip;;                                                  (* the elements of *v unfolded *)
    Seq Skip Skip;;                                                  (* focus on v[i] *)
    Newlft;;                                                         (* β *)
    let: "x" := &ˢ (pe_ptr (fst "v" "i")) in                         (* &v[i].0, at β *)
    Seq Skip Skip;;                                                  (* share-absorb *)
    let: "y" := !ᶜ{MInt u64} "x" in                                  (* *x *)
    Endlft;;                                                         (* end β: unblock the column *)
    Seq Skip Skip;;                                                  (* focus on v[j] *)
    pe_addr (fst "v" "j") <-{MInt u64} "y";;                         (* v[j].0 = y *)
    Seq Skip Skip;;                                                  (* unfocus *)
    jump: "return" ["y"])%E.

  (** RustHorn's specification: both indices in bounds; the result is [v[i].0], and the final
      slice is the current one with [.0] of the element [j] set to it. *)
  Definition get_set_spec : predl_trans' [uniq_borₛ (sliceₛ Pₛ); intₛ usize; intₛ usize] u64ₛ :=
    λ post '-[v; i; j], λ mask π, (Z.to_nat i < length (uniq_bor_current v))%nat ∧
      (Z.to_nat j < length (uniq_bor_current v))%nat ∧
      (uniq_bor_future v π = <[Z.to_nat j := -[phd (nth (Z.to_nat i) (uniq_bor_current v) -[0%Z; 0%Z]);
          phd (ptl (nth (Z.to_nat j) (uniq_bor_current v) -[0%Z; 0%Z]))]]> (uniq_bor_current v) →
        post (phd (nth (Z.to_nat i) (uniq_bor_current v) -[0%Z; 0%Z])) mask π).

  Lemma get_set_type ϝ α (kr vv vi vj: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [kr ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ u64t] } ret_r]
        +[vv ◁ᵥ &uniq{α} (slice_ty Pt); vi ◁ᵥ int_ty usize; vj ◁ᵥ int_ty usize]
        (subst "return" kr (subst "v" vv (subst "i" vi (subst "j" vj get_set)))) get_set_spec.
  Proof.
    rewrite /get_set. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      (* v as a place; the elements of its referent unfolded; its element i focused *)
      tyapply type_seq. { apply (type_uniq_slice_to_vplace_instr _ _ _ vv α Pt). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_vplace_slice_unfold_struct_instr _ _ _ vv PL (PUniq α PHole)
          (+[u64t; u64t] : typel Pl)); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ vv (PUniq α PHole) PHole P0 vi);
          [done|done|by intros|done|done|done|solve_typing]).
      cbn [pctx_plug].
      tyapply (type_newlft [α]). iIntros (β).
      (* &v[i].0, at β; the element i absorbed: the column .0 shared at β *)
      tylet (rewrite -(Kel_uniq_vptr α); eapply (type_share_place_instr _ _ _ vv (PUniq α (Kel vi)) β
          (OfTy u64t) u64t); [done|apply lty_sleaf_ofty; solve_typing|simpl; solve_typing..]).
      iIntros (vx); pe_simpl_subst.
      cbn [pctx_plug].
      tyseq (apply (type_vplace_slice_share_absorb_instr _ _ _ vv (PUniq α PHole) Kf0 u64t β
          (VariableLength vi)); [done|done|done|left; by eexists|solve_typing..]).
      (* *x *)
      tylet (apply (type_load_shr_ty_copy_instr β u64t); [apply _|solve_typing|solve_typing]).
      iIntros (vy); pe_simpl_subst.
      tyapply typed_body_tctx_incl. { apply tctx_incl_resolve_head. }
      (* end β: unblock the column .0 *)
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { simpl. eapply unblock_tctx_impl; last first.
        { apply unblock_tctx_cons_just.
          apply (unblock_tctx_vplace_slice_comp _ β (PUniq α PHole) (SliceLty (Sh β)) (SliceLty P0)).
          - apply scunblk_slice; [done|done|]. rewrite /P0 /=. apply cunblk_struct.
            apply cunblks_cons; [by apply cunblk_shr|]. apply cunblks_cons; [by apply cunblk_leaf|].
            apply cunblks_nil.
          - done.
          - done.
          - cbn. lia.
          - solve_typing.
          - apply unblock_tctx_just. }
        intros π xl xl' H. exact H. }
      (* v[j].0 = y *)
      tyapply typed_body_tctx_incl. { apply (copy_val_tctx_incl u64t). }
      tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ vv (PUniq α PHole) PHole P0 vj);
          [done|done|by intros|done|done|done|solve_typing]).
      cbn [pctx_plug].
      tyseq (rewrite -(Kel_uniq_vexpr α); eapply (type_write_place_instr _ _ _ vv vy (PUniq α (Kel vj))
          (OfTy u64t) u64t); [by apply pctx_wty_same|apply resolve_just|solve_typing]).
      cbn [pctx_plug].
      tyseq (apply (type_vplace_slice_unfocus_instr _ _ _ vv (PUniq α PHole) PHole P0 (VariableLength vj));
          [done|done|done|done|solve_typing]).
      (* v given up, y returned *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[]). apply tctx_drop_vplace_uniq; [solve_typing|done|done]. }
      ty_jump_ret.
    }
    intros post [v [i [j []]]] mask π. simpl.
    intros (Hi & Hj & Hspec). rewrite /trans_upper /trans_tail /ret_r /=.
    set ii := match eval_path vi with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    set jj := match eval_path vj with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    split; [exact Hi|]. intros Hii [y [w [j' []]]]. cbn. intros (Hy & -> & [= ->]). cbn.
    split; [exact Hj|]. intros Hjj _ fb _ Hfin.
    destruct v as [[[[[lv ys] ξv] dv] gv] iv]. cbn [uniq_bor_current uniq_bor_set_current] in *.
    rewrite uniq_bor_future_eq in Hfin. rewrite (uniq_prvar_app_irrel _ ys) in Hfin.
    destruct (lookup_lt_is_Some_2 ys (Z.to_nat j) Hj) as [p Hp]. destruct p as [p0 [p1 []]].
    have Hn : nth (Z.to_nat j) ys -[0%Z; 0%Z] = -[p0; p1] by apply nth_lookup_Some.
    rewrite Hii in Hy. rewrite Hjj in Hfin. rewrite Hn in Hfin Hspec. cbn [phd ptl] in *.
    rewrite nth_list_insert in Hfin; [|exact Hj]. cbn [phd ptl] in Hfin.
    rewrite list_insert_insert in Hfin. subst y.
    apply Hspec. rewrite uniq_bor_future_eq Hfin.
    apply list_eq=> n. rewrite list_lookup_fmap list_lookup_imap.
    by destruct (_ !! n) as [[x0 [x1 []]]|].
  Qed.
End slice_share.

(** * A shared column of a field that is not [Copy]: [share_box]

[share_box] shares the field [.0] (a [Box<u64>]) of the element [i] of a [&mut [(Box<u64>, u64)]]
and, while it is shared, increments the field [.1] of the element [j]: as [f], with the
share-absorb of a leaf of any type ([type_vplace_slice_share_absorb_gen_instr]), whose [Skip]s
([max_usize] of them, one per element at most) pay the share of the box of each other element.
The shared reference is returned. [get_set_box] shares the box at a local lifetime [β], reads its
pointee through the shared reference, and after [β] (the compound unblock of the shared column,
[unblock_tctx_vplace_slice_comp]) writes it into the field [.1] of the element [j]. *)

Section share_box.
  Context `{!typeG Σ}.

  Notation u64t := (int_ty u64).
  Notation u64ₛ := (intₛ u64).
  Notation bxt := (own_ty (ty_bsize u64t) u64t).
  Notation bxₛ := (boxₛ u64ₛ).
  Local Definition BL := c_layout [syn_mty bxₛ; MInt u64].
  Local Definition Bl := [bxₛ; u64ₛ].
  Local Definition Bt := struct_ty BL +[bxt; u64t].
  Local Definition Bₛ := structₛ BL Bl.
  Local Definition B0 : lty Bₛ := StructLty BL (hmap (λ _ ty, OfTy ty) (+[bxt; u64t] : typel Bl)).
  Local Definition bdflt : ~~ Bₛ := -[((inhabitant, []), 0%Z); 0%Z].

  (** The field [.0] of a pair. *)
  Notation Kf0 := (PField BL +[] PHole +[OfTy u64t]).
  (** The field [.0] of the focused element [i]. *)
  Notation Kel vi := (PSliceAt B0 (VariableLength (of_val vi)) bdflt Kf0).
  (** The place [a[i].0] of the referent of the pointer [a]. *)
  Notation fst a i := ((PEIndex (VariableLength i) (syn_bsize Bₛ) ((PEVal a) .*{sliceₛ Bₛ}))
    .[struct_offset BL Bl 0]).

  Lemma Kelb_uniq_vptr α (va vi: val) : pctx_vptr (PUniq α (Kel vi)) va = pe_ptr (fst va vi).
  Proof. done. Qed.

  (** The element place type of a slice place whose column [.0] is shared at [α]. *)
  Notation Sh α := (pctx_plug Kf0 (ShrBlocked (OfTy bxt) α)).
  (** The field [.1] of the focused element [k] of the slice place of [Sh α]. *)
  Notation Kel1 α vk := (PSliceAt (Sh α) (VariableLength (of_val vk)) bdflt
    (PField BL +[ShrBlocked (OfTy bxt) α] PHole +[])).
  (** The place [a[k].1] of the referent of the pointer [a]. *)
  Notation snd a k := ((PEIndex (VariableLength k) (syn_bsize Bₛ) ((PEVal a) .*{sliceₛ Bₛ}))
    .[struct_offset BL Bl 1]).

  Lemma Kelb1_uniq_vexpr α (va vk: val) : pctx_vexpr (PUniq α (Kel1 α vk)) va = pe_addr (snd va vk).
  Proof. done. Qed.

  (** The list of pairs [xs] with the field [.1] of element [j] incremented (wrapping). *)
  Local Definition bincr_at (xs: list (~~ Bₛ)) (j: nat) : list (~~ Bₛ) :=
    match xs !! j with
    | Some p => <[j := -[phd p; int_wrap u64 (phd (ptl p) + 1)]]> xs
    | None => xs
    end.

  (*
  ```
  fn share_box<'a>(v: &'a mut [(Box<u64>, u64)], i: usize, j: usize) -> &'a Box<u64> {
      let x = &v[i].0;
      v[j].1 = v[j].1.wrapping_add(1);   // v[j].1 += 1, without the overflow check
      x
  }
  ```
  (Rust accepts the write while [v[i].0] is shared: the column [.1] is not borrowed.)
  *)
  Definition share_box : expr := (
    Skip;;                                                           (* v as a place *)
    Seq Skip Skip;;                                                  (* the elements of *v unfolded *)
    Seq Skip Skip;;                                                  (* focus on v[i] *)
    let: "x" := &ˢ (pe_ptr (fst "v" "i")) in                         (* &v[i].0 *)
    skips max_usize (Seq Skip Skip);;                                (* share-absorb *)
    skips 1 (Seq Skip Skip);;                                        (* focus on v[j] *)
    let: "t" := !ᶜ{MInt u64} (pe_addr (snd "v" "j")) in let: "one" := MLit (VInt 1) in
    let: "u" := BinOp (IntOp IAdd u64) "t" "one" in pe_addr (snd "v" "j") <-{MInt u64} "u";;
    Seq Skip Skip;;                                                  (* unfocus *)
    jump: "return" ["x"])%E.

  Definition ret_x : predl_trans' [at_thin_ptrₛ bxₛ] (at_thin_ptrₛ bxₛ) := λ post '-[r], post r.

  (** RustHorn's specification: both indices in bounds; the result is a shared reference to
      [v[i].0], and the final slice is the current one with [.1] of the element [j]
      incremented. *)
  Definition share_box_spec : predl_trans' [uniq_borₛ (sliceₛ Bₛ); intₛ usize; intₛ usize] (at_thin_ptrₛ bxₛ) :=
    λ post '-[v; i; j], λ mask π, (Z.to_nat i < length (uniq_bor_current v))%nat ∧
      (Z.to_nat j < length (uniq_bor_current v))%nat ∧
      (uniq_bor_future v π = bincr_at (uniq_bor_current v) (Z.to_nat j) →
        ∀ l, post (l, phd (nth (Z.to_nat i) (uniq_bor_current v) bdflt)) mask π).

  Lemma share_box_type ϝ α (kr vv vi vj: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [kr ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &shr{α} bxt] } ret_x]
        +[vv ◁ᵥ &uniq{α} (slice_ty Bt); vi ◁ᵥ int_ty usize; vj ◁ᵥ int_ty usize]
        (subst "return" kr (subst "v" vv (subst "i" vi (subst "j" vj share_box)))) share_box_spec.
  Proof.
    rewrite /share_box. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      (* v as a place; the elements of its referent unfolded; its element i focused *)
      tyapply type_seq. { apply (type_uniq_slice_to_vplace_instr _ _ _ vv α Bt). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_vplace_slice_unfold_struct_instr _ _ _ vv BL (PUniq α PHole)
          (+[bxt; u64t] : typel Bl)); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ vv (PUniq α PHole) PHole B0 vi);
          [done|done|by intros|done|done|done|solve_typing]).
      cbn [pctx_plug].
      (* &v[i].0, at α *)
      tylet (rewrite -(Kelb_uniq_vptr α); eapply (type_share_place_instr _ _ _ vv (PUniq α (Kel vi)) α
          (OfTy bxt) bxt); [done|apply lty_sleaf_ofty; solve_typing|simpl; solve_typing..]).
      iIntros (vx); pe_simpl_subst.
      cbn [pctx_plug].
      (* the element i absorbed: the column .0 shared, the box of every other element shared *)
      tyseq (apply (type_vplace_slice_share_absorb_gen_instr _ _ _ vv (PUniq α PHole) Kf0 bxt α
          (VariableLength vi)); [done|done|done|left; by eexists|solve_typing|solve_typing|solve_typing]).
      (* the element j focused, in the slice place whose column .0 is shared *)
      tyseq (apply (type_vplace_slice_focus_blk_path_instr _ _ _ vv (PUniq α PHole) PHole (Sh α) vj);
          [done|done|done|left; by eexists|done|solve_typing]).
      cbn [pctx_plug].
      (* v[j].1 = v[j].1.wrapping_add(1) *)
      tylet (rewrite -(Kelb1_uniq_vexpr α); apply (type_read_place_instr _ _ _ vv (PUniq α (Kel1 α vj))
          (OfTy u64t) u64t static); [by constructor|apply _|solve_typing|solve_typing]).
      iIntros (vt); pe_simpl_subst.
      tylet (apply (type_val_int_instr u64); apply (bool_decide_unpack _); by vm_compute).
      iIntros (v1); pe_simpl_subst.
      tylet (apply (type_add_instr u64 vt v1)).
      iIntros (vu); pe_simpl_subst.
      tyseq (rewrite -(Kelb1_uniq_vexpr α); eapply (type_write_place_instr _ _ _ vv vu (PUniq α (Kel1 α vj))
          (OfTy u64t) u64t); [by apply pctx_wty_same|apply resolve_just|solve_typing]).
      cbn [pctx_plug].
      tyseq (apply (type_vplace_slice_unfocus_blk_instr _ _ _ vv (PUniq α PHole) PHole (Sh α)
          (VariableLength vj)); [done|done|done|left; by eexists|solve_typing]).
      (* v given up, x returned *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[]). apply tctx_drop_vplace_uniq; [solve_typing|done|done]. }
      ty_jump_ret.
    }
    intros post [v [i [j []]]] mask π. simpl.
    intros (Hi & Hj & Hspec). rewrite /trans_upper /trans_tail /ret_x /=.
    set ii := match eval_path vi with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    set jj := match eval_path vj with Some #(VInt z) => Z.to_nat z | _ => 0%nat end.
    split; [exact Hi|]. intros Hii.
    split; [exact Hj|]. intros Hjj _ fb _.
    rewrite /trans_lower /=. intros Hfin.
    destruct v as [[[[[lv ys] ξv] dv] gv] iv]. cbn [uniq_bor_current uniq_bor_set_current] in *.
    rewrite uniq_bor_future_eq in Hfin. rewrite (uniq_prvar_app_irrel _ ys) in Hfin.
    destruct (lookup_lt_is_Some_2 ys (Z.to_nat j) Hj) as [p Hp].
    rewrite /bincr_at Hp in Hspec. rewrite Hii Hjj in Hfin |- *.
    destruct p as [p0 [p1 []]].
    have Hn : nth (Z.to_nat j) ys bdflt = -[p0; p1] by apply nth_lookup_Some.
    rewrite Hn in Hfin |- *. cbn [phd ptl] in *.
    rewrite list_insert_insert in Hfin.
    rewrite nth_list_insert in Hfin; [|exact Hj]. cbn [phd ptl] in Hfin.
    apply Hspec. rewrite uniq_bor_future_eq Hfin.
    apply list_eq=> n. rewrite list_lookup_fmap list_lookup_imap.
    by destruct (_ !! n) as [[[[xl xb] x0] [x1 []]]|].
  Qed.

  (** The field [.1] of the focused element [k] of the slice place of [B0]. *)
  Notation Kel1b vk := (PSliceAt B0 (VariableLength (of_val vk)) bdflt
    (PField BL +[OfTy bxt] PHole +[])).

  Lemma Kel1b_uniq_vexpr α (va vk: val) : pctx_vexpr (PUniq α (Kel1b vk)) va = pe_addr (snd va vk).
  Proof. done. Qed.

  (** The pointee of the box referent of a shared reference [x]. *)
  Lemma Kbx_shr_vexpr β (vx: val) :
    pctx_vexpr (PShr β (POwn (ty_bsize u64t) (PHole (𝔅:=u64ₛ)))) vx =
      pe_addr ((ptr_root_place bxₛ vx) .*{u64ₛ}).
  Proof. done. Qed.

  (*
  ```
  fn get_set_box<'a>(v: &'a mut [(Box<u64>, u64)], i: usize, j: usize) -> u64 {
      let y = { let x = &v[i].0; **x };   // the shared borrow of the box, at a local lifetime 'β
      v[j].1 = y;                          // after 'β: the column .0 is not shared any more
      y
  }
  ```
  *)
  Definition get_set_box : expr := (
    Skip;;                                                           (* v as a place *)
    Seq Skip Skip;;                                                  (* the elements of *v unfolded *)
    Seq Skip Skip;;                                                  (* focus on v[i] *)
    Newlft;;                                                         (* β *)
    let: "x" := &ˢ (pe_ptr (fst "v" "i")) in                         (* &v[i].0, at β *)
    skips max_usize (Seq Skip Skip);;                                (* share-absorb *)
    Seq Skip Skip;;                                                  (* the box *x unfolded *)
    let: "y" := !ᶜ{MInt u64} (pe_addr (((PEVal "x") .*{bxₛ}) .*{u64ₛ})) in (* **x *)
    Seq Skip Skip;;                                                  (* the box *x folded *)
    Endlft;;                                                         (* end β: unblock the column *)
    Seq Skip Skip;;                                                  (* focus on v[j] *)
    pe_addr (snd "v" "j") <-{MInt u64} "y";;                         (* v[j].1 = y *)
    Seq Skip Skip;;                                                  (* unfocus *)
    jump: "return" ["y"])%E.

  Definition ret_y : predl_trans' [u64ₛ] u64ₛ := λ post '-[r], post r.

  (** RustHorn's specification: both indices in bounds; the result is the pointee of the box
      [v[i].0], and the final slice is the current one with [.1] of the element [j] set to it. *)
  Definition get_set_box_spec : predl_trans' [uniq_borₛ (sliceₛ Bₛ); intₛ usize; intₛ usize] u64ₛ :=
    λ post '-[v; i; j], λ mask π, (Z.to_nat i < length (uniq_bor_current v))%nat ∧
      (Z.to_nat j < length (uniq_bor_current v))%nat ∧
      (uniq_bor_future v π = <[Z.to_nat j := -[phd (nth (Z.to_nat j) (uniq_bor_current v) bdflt);
          (phd (nth (Z.to_nat i) (uniq_bor_current v) bdflt)).2]]> (uniq_bor_current v) →
        post (phd (nth (Z.to_nat i) (uniq_bor_current v) bdflt)).2 mask π).

  Lemma get_set_box_type ϝ α (kr vv vi vj: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [kr ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ u64t] } ret_y]
        +[vv ◁ᵥ &uniq{α} (slice_ty Bt); vi ◁ᵥ int_ty usize; vj ◁ᵥ int_ty usize]
        (subst "return" kr (subst "v" vv (subst "i" vi (subst "j" vj get_set_box)))) get_set_box_spec.
  Proof.
    rewrite /get_set_box. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      (* v as a place; the elements of its referent unfolded; its element i focused *)
      tyapply type_seq. { apply (type_uniq_slice_to_vplace_instr _ _ _ vv α Bt). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_vplace_slice_unfold_struct_instr _ _ _ vv BL (PUniq α PHole)
          (+[bxt; u64t] : typel Bl)); [done|solve_typing]).
      tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ vv (PUniq α PHole) PHole B0 vi);
          [done|done|by intros|done|done|done|solve_typing]).
      cbn [pctx_plug].
      tyapply (type_newlft [α]). iIntros (β).
      (* &v[i].0, at β *)
      tylet (rewrite -(Kelb_uniq_vptr α); eapply (type_share_place_instr _ _ _ vv (PUniq α (Kel vi)) β
          (OfTy bxt) bxt); [done|apply lty_sleaf_ofty; solve_typing|simpl; solve_typing..]).
      iIntros (vx); pe_simpl_subst.
      cbn [pctx_plug].
      (* the element i absorbed: the column .0 shared at β, the box of every other element shared *)
      tyseq (apply (type_vplace_slice_share_absorb_gen_instr _ _ _ vv (PUniq α PHole) Kf0 bxt β
          (VariableLength vi)); [done|done|done|left; by eexists|solve_typing|solve_typing|solve_typing]).
      (* **x: x as the view of its referent, the box unfolded, its pointee read, the box folded *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_]).
        eapply tctx_incl_trans; [eapply (tctx_incl_frame_r +[_] +[_]); apply tctx_ty_to_vplace|].
        eapply (tctx_incl_frame_r +[_] +[_]); apply tctx_vplace_unfold_shr. }
      tyseq (apply (type_unfold_vplace_own_any_instr _ _ _ vx (PShr β PHole) (ty_bsize u64t) u64t);
          [by left|solve_typing]).
      tyapply type_let.
      { rewrite -(Kbx_shr_vexpr β vx).
        apply (type_read_place_instr _ _ _ vx (PShr β (POwn (ty_bsize u64t) PHole)) (OfTy u64t) u64t static);
          [first [done|by split|by constructor]|apply _|solve_typing|solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      iIntros (vy); pe_simpl_subst.
      tyseq (apply (type_fold_vplace_own_any_instr _ _ _ vx (PShr β PHole) (ty_bsize u64t) u64t); solve_typing).
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_trans; [eapply (tctx_incl_frame_r +[_] +[_]); apply tctx_vplace_fold_shr|].
        eapply tctx_incl_trans; [eapply (tctx_incl_frame_r +[_] +[_]); apply tctx_vplace_to_ty|].
        apply tctx_incl_resolve_head. }
      (* end β: unblock the column .0 *)
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { simpl. eapply unblock_tctx_impl; last first.
        { apply unblock_tctx_cons_just.
          apply (unblock_tctx_vplace_slice_comp _ β (PUniq α PHole) (SliceLty (Sh β)) (SliceLty B0)).
          - apply scunblk_slice; [done|done|]. rewrite /B0 /=. apply cunblk_struct.
            apply cunblks_cons; [by apply cunblk_shr|]. apply cunblks_cons; [by apply cunblk_leaf|].
            apply cunblks_nil.
          - done.
          - done.
          - cbn. lia.
          - solve_typing.
          - apply unblock_tctx_just. }
        intros π xl xl' H. exact H. }
      (* v[j].1 = y *)
      tyapply typed_body_tctx_incl. { apply (copy_val_tctx_incl u64t). }
      tyseq (apply (type_vplace_slice_focus_path_instr _ _ _ vv (PUniq α PHole) PHole B0 vj);
          [done|done|by intros|done|done|done|solve_typing]).
      cbn [pctx_plug].
      tyseq (rewrite -(Kel1b_uniq_vexpr α); eapply (type_write_place_instr _ _ _ vv vy (PUniq α (Kel1b vj))
          (OfTy u64t) u64t); [by apply pctx_wty_same|apply resolve_just|solve_typing]).
      cbn [pctx_plug].
      tyseq (apply (type_vplace_slice_unfocus_instr _ _ _ vv (PUniq α PHole) PHole B0 (VariableLength vj));
          [done|done|done|done|solve_typing]).
      (* v given up, y returned *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[]). apply tctx_drop_vplace_uniq; [solve_typing|done|done]. }
      ty_jump_ret.
    }
    intros post [v [i [j []]]] mask π. simpl.
    intros (Hi & Hj & Hspec). rewrite /trans_upper /trans_tail /ret_y /=.
    split; [exact Hi|]. intros Hii [y [w [j' []]]]. cbn. intros (Hy & -> & [= ->]). cbn.
    split; [exact Hj|]. intros Hjj _ fb _ Hfin.
    destruct v as [[[[[lv ys] ξv] dv] gv] iv]. cbn [uniq_bor_current uniq_bor_set_current] in *.
    rewrite uniq_bor_future_eq in Hfin. rewrite (uniq_prvar_app_irrel _ ys) in Hfin.
    destruct (lookup_lt_is_Some_2 ys (Z.to_nat j) Hj) as [p Hp]. destruct p as [p0 [p1 []]].
    have Hn : nth (Z.to_nat j) ys bdflt = -[p0; p1] by apply nth_lookup_Some.
    rewrite Hii in Hy. rewrite Hjj in Hfin. rewrite Hn in Hfin Hspec. cbn [phd ptl] in *.
    rewrite nth_list_insert in Hfin; [|exact Hj]. cbn [phd ptl] in Hfin.
    rewrite list_insert_insert in Hfin. subst y.
    apply Hspec. rewrite uniq_bor_future_eq Hfin.
    apply list_eq=> n. rewrite list_lookup_fmap list_lookup_imap.
    by destruct (_ !! n) as [[[[xl xb] x0] [x1 []]]|].
  Qed.

End share_box.
