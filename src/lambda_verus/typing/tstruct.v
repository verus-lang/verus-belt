From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Import lft_contexts bytes_layout type_context programs value_ctx int gmb_cells freeable_util place_resolve.
From lrust.lang.lib Require Import new_delete.
From lrust.typing Require Export type own slice_ty slice tstruct_ty shr_bor.
From guarding Require Import guard tactics.
From lrust.lifetime Require Import lifetime_full.
Set Default Proof Using "Type".

(** * Rules of structs whose last field is a slice

Value-level helpers for [S = tstruct_ty H (tyl h++ +[slice_ty ty])] (e.g. [struct S { len:
usize, data: [i32] }]; [design_docs/layout-meta-and-slices.md], §11.6): the addresses of a
head field and of an element of the tail ([tstruct_field], [tstruct_elem]), and the freeing of a box of [S] ([type_delete_own_tstruct_instr]). The
unsizing of [S<[T; n]>] (the struct [tstruct_ty H (tyl h++ +[array_ty n ty])]) to [S<[T]>] is in
[typing/unsize.v]. A pointer to [S] is fat, with the length of the tail ([syn_pmeta]); the
pointer to the tail keeps it (MiniRust: an unsized field keeps the metadata of its root).

The fields and the elements of the tail are accessed as places (there are no value rules of
the fields and of the tail, below a shared reference or in a box;
[design_docs/layout-meta-and-slices.md], §13.4): a box of [S] is the place [tstruct_place] of its head fields and of
the slice place of its tail ([typing/tstruct_place.v]), and the referent of [&S] is viewed as
that place below the shared reference ([tctx_change_vplace_shr], [typing/place_pshr.v]); the
generic place rules read, write, move, borrow and share their holes (examples:
[typing/examples/tstruct.v], [typing/examples/tstruct_place.v]). The rules of unique borrows of
[S] are the generic place rules below unique borrows, with the tail rules of
[typing/place_fat.v] (example: [typing/examples/tstruct_uniq.v]). *)

Implicit Type 𝔄 𝔅: syn_type.

(** The address of the field at offset [o] of the struct pointed to by the fat pointer [p]. *)
Definition tstruct_field (p: expr) (o: nat) : expr :=
  BinOp OffsetOp (Proj 0 p) (MLit (VInt (Z.of_nat o))).

(** * Boxes of structs whose last field is a slice

A box of [S] owns its whole block (the block size of a box of an unsized type is the size of
its value, [own_blk]). It is obtained from a box of [S<[T; n]>] by unsizing
([type_unsize_own_gen_instr], [typing/unsize.v]); its fields and the elements of its tail are
accessed as a place ([typing/tstruct_place.v]). It is freed with the size computed at runtime
by MiniRust's [ComputeSize] (rounded up to its alignment; [type_delete_own_tstruct_instr]). *)

(** The address of the element at the index [q] of the tail at offset [o]. *)
Definition tstruct_elem (p: expr) (o: nat) (q: expr) (sz: nat) : expr :=
  BinOp OffsetOp (BinOp OffsetOp (Proj 0 p) (MLit (VInt (Z.of_nat o))))
    (BinOp MultOp q (MLit (VInt (Z.of_nat sz)))).

Section tstruct_own.
  Context `{!typeG Σ}.

  Lemma own_blk_tstruct {𝔄l 𝔅} n H (tyl: typel 𝔄l) (ty: type 𝔅) x :
    own_blk n (tstruct_ty H (tyl h++ +[slice_ty ty])) x =
      ty_vsize (tstruct_ty H (tyl h++ +[slice_ty ty])) x.
  Proof. apply own_blk_unsized, syn_unsized_tstruct_slice. Qed.

  (** The size of the sized instance [S<[T; n]>]: MiniRust's [ComputeSize] of a struct with a
      slice tail, the end of the tail (at its offset) rounded up to the full alignment. *)
  Lemma tstruct_inst_bsize {𝔄l 𝔅} `{!Sized 𝔅} H n `{!ArrayLen n} (tyl: typel 𝔄l) (ty: type 𝔅) :
    ty_bsize (tstruct_ty H (tyl h++ +[array_ty n ty])) =
      align_up (hl_tail_off (tstruct_lay H 𝔄l) (ty_align ty) + n * ty_bsize ty)
        (hl_full_align (tstruct_lay H 𝔄l) (ty_align ty)).
  Proof.
    rewrite !ty_bsize_eq ty_align_eq /syn_bsize syn_mty_tstruct_sized; [|done].
    rewrite syn_mty_array /tail_sized_layout /sl_mty mty_size_array mty_align_array //.
  Qed.



  (** The size of a value of [S] is that of its sized instance at the length of its tail. *)
  Lemma tstruct_ty_vsize_inst {𝔄l 𝔅} `{!Sized 𝔅} H (tyl: typel 𝔄l) (ty: type 𝔅) x
      `{!ArrayLen (length (plast x))} :
    ty_vsize (tstruct_ty H (tyl h++ +[slice_ty ty])) x =
      ty_bsize (tstruct_ty H (tyl h++ +[array_ty (length (plast x)) ty])).
  Proof.
    rewrite -{1}(tstruct_of_to_inst x) /ty_vsize /ty_bsize.
    by rewrite (tstruct_ty_vmty_inst H (length (plast x))).
  Qed.

  (** MiniRust's [ComputeSize] for the layout of [S], at the length [n] of the tail: the size of
      [S<[T; n]>]. *)
  Lemma tstruct_size_of_eval {𝔄l 𝔅} `{!Sized 𝔅} H (tyl: typel 𝔄l) (ty: type 𝔅) n `{!ArrayLen n} :
    un_op_eval (SizeOfOp (LSTail (tstruct_lay H 𝔄l) (LSSlice (ty_bsize ty) (ty_align ty))))
      (VInt (Z.of_nat n)) = Some (VInt (Z.of_nat (ty_bsize (tstruct_ty H (tyl h++ +[array_ty n ty]))))).
  Proof.
    rewrite tstruct_inst_bsize /un_op_eval /ls_size_align decide_True; [|lia].
    by rewrite Nat2Z.id.
  Qed.

  (** Freeing a box of [S]: its fields are resolved, and its block is freed. The size of
      the block is computed at runtime from the length of the tail (the metadata of the
      pointer), as MiniRust's [ComputeSize] for the layout of [S] (the head layout, then the
      slice); it is the size of the sized instance [S<[T; n]>] ([tstruct_inst_bsize]). *)
  Lemma type_delete_own_tstruct_instr {𝔄l 𝔅} `{!Sized 𝔅} n H (tyl: typel 𝔄l) (ty: type 𝔅) p Φ E L I :
    resolve E L (tstruct_ty H (tyl h++ +[slice_ty ty])) Φ →
    typed_instr E L I +[p ◁ᵥ own_ty n (tstruct_ty H (tyl h++ +[slice_ty ty]))]
      (new_delete.delete [UnOp (SizeOfOp (LSTail (tstruct_lay H 𝔄l) (LSSlice (ty_bsize ty) (ty_align ty)))) (Proj 1 p);
        #(ty_align (tstruct_ty H (tyl h++ +[slice_ty ty]))); Proj 0 p])%E
      (λ _, +[]) (λ post '-[a], λ mask π, Φ a.2 π → post -[] mask π).
  Proof.
    intros Rslv.
    iIntros (tid post mask iκs [[[l bs0] x] []]) "#LFT #LCNT #TIME #PROPH #UNIQ #E L I [p _] Obs".
    iDestruct (invctx_interp_gcells with "I") as "[#GC I]".
    wp_bind p. iApply (wp_val with "p"). iIntros (w d Hp Hw) "#⧖ Own".
    have Hw0 := Hw. rewrite -ty_val_eq in Hw. apply syn_val_box_gen in Hw as (-> & Hl & Hn).
    cbn [fst snd] in Hn, Hp, Hw0 |- *. rewrite syn_pmeta_tstruct_slice in Hn Hp Hw0 |- *. simpl in Hn |- *.
    destruct d as [|d]; [done|]. iEval (rewrite /=) in "Own".
    iDestruct "Own" as "(Bytes & [Free _] & Gho)".
    have ? : ArrayLen (length (plast x)) := array_len_of_range _ Hn.
    iApply (wp_persistent_time_receipt with "TIME ⧖"); [solve_ndisj|]. iIntros "£ _".
    iDestruct (lc_weaken (1 + (1 + d * (S d + 1))) with "£") as "(£1 & £2 & £)";
      [rewrite /advance_credits; nia|].
    iMod (lc_fupd_elim_later with "£1 Gho") as "Gho".
    iMod (llctx_interp_make_guarded with "L") as (γ) "[H1 [H2 [#Ghalf #Halfback]]]";
      [solve_ndisj|].
    iDestruct (Rslv _ (⊤∖↑advN) with "LFT LCNT PROPH UNIQ TIME E Ghalf H1 Gho") as "Upd";
      [solve_ndisj|].
    iMod "Upd". iMod (lc_step_fupdN_elim_later with "£ Upd") as "Upd".
    iMod "Upd" as "[Obs' H1]".
    iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
    have Hal0 : own_al (tstruct_ty H (tyl h++ +[slice_ty ty])) x =
      ty_align (tstruct_ty H (tyl h++ +[slice_ty ty])).
    { apply own_al_nodyn. by rewrite -(syn_kind_pmeta x) syn_pmeta_tstruct_slice. }
    iEval (rewrite Hal0) in "Free".
    iEval (rewrite own_blk_tstruct tstruct_ty_vsize_inst freeable_sz_full) in "Free".
    iDestruct (vbytes_frz_own with "Bytes") as "Bytes".
    iEval (rewrite -{1}(tstruct_of_to_inst x) vbytes_own_tstruct_inst) in "Bytes".
    iDestruct (bytes_own_aligned with "Bytes") as %Hal.
    iMod (bytes_own_forget with "GC £2 Bytes") as (bs) "[Hbs %Hlen]"; [solve_ndisj|].
    rewrite -(tstruct_ty_align_inst H (length (plast x))) in Hal.
    have Hpow : is_pow2 (ty_align (tstruct_ty H (tyl h++ +[slice_ty ty]))).
    { rewrite (tstruct_ty_align_inst H (length (plast x))). apply (mty_align_pow2 _ (ty_mty_wf _)). }
    wp_bind (Proj _ _).
    eapply (tac_wp_pure []); [apply (pure_proj 1 [VPtr l; VInt (Z.of_nat (length (plast x)))] (VInt (Z.of_nat (length (plast x)))))|done|tc_solve|].
    simpl. iApply wp_value. wp_bind (UnOp _ _).
    eapply (tac_wp_pure []); [apply pure_un_op, (tstruct_size_of_eval H tyl ty)|done|tc_solve|].
    simpl. iApply wp_value.
    wp_bind p. iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->".
    wp_bind (Proj _ _).
    eapply (tac_wp_pure []); [apply (pure_proj 0 [VPtr l; VInt (Z.of_nat (length (plast x)))] (VPtr l))|done|tc_solve|].
    simpl. iApply wp_value.
    iApply (wp_delete_bytes bs with "[Hbs Free]");
      [solve_ndisj| |exact Hpow|..].
    { by rewrite Hlen. }
    { iFrame "Hbs". rewrite Hlen. done. }
    iIntros "!> _". iExists -[]. iFrame "L I". iSplit; [done|].
    iCombine "Obs Obs'" as "Obs". iApply (proph_obs_impl with "Obs")=>/= ?[Imp ?]. by apply Imp.
  Qed.
End tstruct_own.
