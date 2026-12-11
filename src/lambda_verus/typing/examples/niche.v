From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int bool unit sum value_ctx own shr_bor uniq_util uniq_bor place_own place_puniq place_resolve place_pshr place_read place_share place_sum. From lrust.typing Require Import tyapply.
From lrust.typing Require Import place_deep.
From lrust.lang Require Import lang notation new_delete.
Set Default Proof Using "Type".

(** * Niches ([design_docs/minirust-layout.md], §2.4)

Enums whose discriminator reads the bytes of a payload, at values that no valid payload has:
- [Option<Box<i32>>] and [Option<&i32>] at [null_niche_layout] (the size of a pointer;
  [None] is the null address, and the discriminator reads the address of the pointer at
  [usize]);
- [Option<bool>] at a layout of size 1 where [None] is the byte [2].
For each, a [match] on the enum owned in a box ([type_case_vplace_deep]: [GetDiscr] reads the
owned bytes of the enum, [wp_get_discr_cbytes]) and through a shared reference
([type_case_oplace_pshr]: guarded loads of its frozen bytes). *)

(** The layout of [Option<bool>]: the byte [2] is [None]. *)
Definition optb_layout : enum_layout :=
  EnumL [(0%nat, [(0%nat, u8, 2)]); (0%nat, [])] (DBranch 0 u8 (DKnown 1) [((2, 3), DKnown 0)])
    1 1.

Lemma optb_layout_wf : el_wf optb_layout [zst_mty; MBool].
Proof. split; [done|]. apply mty_wfb_correct. by vm_compute. Qed.
(** It is valid for the possible bytes of [()] and [bool] (by computation). *)
Lemma optb_layout_valid : discr_valid optb_layout [PBTuple [] 0; PBBool].
Proof. apply (bool_decide_unpack _). by vm_compute. Qed.

(** The null niche: the size and the alignment of a (thin) pointer. *)
Lemma null_niche_mtys 𝔄 `{!Sized 𝔄} : syn_mty <$> [unitₛ; at_locₛ 𝔄] = [MTuple [] 0 1; MPtr].
Proof. by rewrite !fmap_cons fmap_nil syn_mty_at_loc_sized. Qed.
Lemma null_niche_pbs 𝔄 `{!Sized 𝔄} : syn_pbytes <$> [unitₛ; at_locₛ 𝔄] = [PBTuple [] 0; PBPtr].
Proof.
  rewrite !fmap_cons fmap_nil. change (syn_pbytes (at_locₛ 𝔄)) with (mty_pbytes (ptr_mty (syn_kind 𝔄))).
  by rewrite syn_kind_sized.
Qed.

Lemma null_niche_bsize 𝔄 `{!Sized 𝔄} : syn_bsize (enumₛ null_niche_layout [unitₛ; at_locₛ 𝔄]) = PTR_SIZE.
Proof.
  rewrite syn_bsize_enum /enum_size /enum_ly null_niche_mtys null_niche_pbs enum_lay_wf_eq //.
  apply null_niche_wf. apply null_niche_valid.
Qed.
Lemma null_niche_align 𝔄 `{!Sized 𝔄} : syn_align (enumₛ null_niche_layout [unitₛ; at_locₛ 𝔄]) = PTR_ALIGN.
Proof.
  rewrite syn_align_enum /enum_ly null_niche_mtys null_niche_pbs enum_lay_wf_eq //.
  apply null_niche_wf. apply null_niche_valid.
Qed.

(** The same for a box payload ([Option<Box<T>>]). *)
Lemma null_niche_mtys_box 𝔄 `{!Sized 𝔄} : syn_mty <$> [unitₛ; boxₛ 𝔄] = [MTuple [] 0 1; MPtr].
Proof. by rewrite !fmap_cons fmap_nil syn_mty_box_sized. Qed.
Lemma null_niche_pbs_box 𝔄 `{!Sized 𝔄} : syn_pbytes <$> [unitₛ; boxₛ 𝔄] = [PBTuple [] 0; PBPtr].
Proof.
  rewrite !fmap_cons fmap_nil. change (syn_pbytes (boxₛ 𝔄)) with (mty_pbytes (ptr_mty (syn_kind 𝔄))).
  by rewrite syn_kind_sized.
Qed.

Lemma null_niche_bsize_box 𝔄 `{!Sized 𝔄} : syn_bsize (enumₛ null_niche_layout [unitₛ; boxₛ 𝔄]) = PTR_SIZE.
Proof.
  rewrite syn_bsize_enum /enum_size /enum_ly null_niche_mtys_box null_niche_pbs_box enum_lay_wf_eq //.
  apply null_niche_wf. apply null_niche_valid.
Qed.
Lemma null_niche_align_box 𝔄 `{!Sized 𝔄} : syn_align (enumₛ null_niche_layout [unitₛ; boxₛ 𝔄]) = PTR_ALIGN.
Proof.
  rewrite syn_align_enum /enum_ly null_niche_mtys_box null_niche_pbs_box enum_lay_wf_eq //.
  apply null_niche_wf. apply null_niche_valid.
Qed.

Lemma optb_bsize : syn_bsize (enumₛ optb_layout [unitₛ; boolₛ]) = 1%nat.
Proof. rewrite syn_bsize_enum /enum_size /enum_ly enum_lay_wf_eq //. apply optb_layout_wf. apply optb_layout_valid. Qed.
Lemma optb_align : syn_align (enumₛ optb_layout [unitₛ; boolₛ]) = 1%nat.
Proof. rewrite syn_align_enum /enum_ly enum_lay_wf_eq //. apply optb_layout_wf. apply optb_layout_valid. Qed.

Section niche.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Notation NL := null_niche_layout.

  Local Definition optb := (enum_ty optb_layout +[(); bool_ty])%T.
  Local Definition optbₛ := (enumₛ optb_layout [unitₛ; boolₛ])%ST.
  Local Definition optbox := (enum_ty NL +[(); own_ty 4 i32t])%T.
  Local Definition optref α := (enum_ty NL +[(); &shr{α} i32t])%T.
  Local Definition optboxₛ := (enumₛ NL [unitₛ; boxₛ (intₛ i32)])%ST.
  Local Definition optpₛ := (enumₛ NL [unitₛ; at_locₛ (intₛ i32)])%ST.

  Definition ret_z : predl_trans' [intₛ i32] (intₛ i32) := λ post '-[z], post z.

  (** [match *o { None => 0, Some(_) => 1 }], and drop [o]: [o] is a box of [sz] bytes at
      the alignment [al] of an enum of MiniRust type [m]. *)
  Definition is_some_own (m: mty) (sz al: Z) : expr := (
    case: (GetDiscr m "o") of
    [ (#☠;; delete [ #sz; #al; "o"]);;
      let: "z" := MLit (VInt 0) in
      jump: "return" ["z"];
      (#☠;; delete [ #sz; #al; "o"]);;
      let: "z" := MLit (VInt 1) in
      jump: "return" ["z"]])%E.

  (** [match **b { None => 0, Some(_) => 1 }] for [b: Box<&T>], and drop [b]. *)
  Definition is_some_shr (m: mty) : expr := (
    ReBor;;
    case: (GetDiscr m (Load Na1Ord MPtr "b")) of
    [ (#☠;; delete [ #(Z.of_nat PTR_SIZE); #(Z.of_nat PTR_ALIGN); "b"]);;
      let: "z" := MLit (VInt 0) in
      jump: "return" ["z"];
      (#☠;; delete [ #(Z.of_nat PTR_SIZE); #(Z.of_nat PTR_ALIGN); "b"]);;
      let: "z" := MLit (VInt 1) in
      jump: "return" ["z"]])%E.

  Definition is_some_spec {EL 𝔄} : predl_trans' [boxₛ (enumₛ EL [unitₛ; 𝔄])] (intₛ i32) :=
    λ post '-[(_, m)], λ mask π,
      (m = pinj (Xl:=[unitₛ; 𝔄]) 0%fin () → post 0%Z mask π) ∧
      (∀ v, m = pinj (Xl:=[unitₛ; 𝔄]) 1%fin v → post 1%Z mask π).

  Definition is_some_shr_spec {EL 𝔄} :
      predl_trans' [boxₛ (at_locₛ (enumₛ EL [unitₛ; 𝔄]))] (intₛ i32) :=
    λ post '-[(_, m)], λ mask π,
      (m.2 = pinj (Xl:=[unitₛ; 𝔄]) 0%fin () → post 0%Z mask π) ∧
      (∀ v, m.2 = pinj (Xl:=[unitₛ; 𝔄]) 1%fin v → post 1%Z mask π).

  Lemma in_range_0 : int_in_range i32 0.
  Proof. apply (bool_decide_unpack _); by vm_compute. Qed.
  Lemma in_range_1 : int_in_range i32 1.
  Proof. apply (bool_decide_unpack _); by vm_compute. Qed.

  (** ** [Option<bool>] *)


  (** Owned: [GetDiscr] reads the byte of the box, in the payload of [Some] (the niche [2] is [None]). *)
  Lemma optb_is_some_own_type ϝ (k vo: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 1, +[vhd v ◁ᵥ i32t] } ret_z]
        +[vo ◁ᵥ own_ty 1 optb]
        (subst "return" k (subst "o" vo (is_some_own (syn_mty optbₛ) 1 1)))
        (is_some_spec (EL:=optb_layout)).
  Proof.
    rewrite /is_some_own. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl; [apply tctx_own_to_oplace|].
      iApply (type_case_vplace_deep _ _ _ _ vo (POwn 1 PHole) +[(); bool_ty]%T _ _ _ -[_; _]); [simpl; solve_typing|].
      iSplitL; [|iSplitL; [|done]].
      - (* None *)
        tyapply type_seq.
        { apply (type_drop_oplace_instr _ _ _ vo 1 1
            (SumLty optb_layout +[(); bool_ty]%T 0%fin (OfTy ())) (const (const True)));
            [done|by rewrite /lty_size optb_bsize|done|by rewrite /lty_align optb_align|
             apply lty_resolve_just]. }
        { solve_typing. } { simpl. reflexivity. }
        tyapply type_let. { apply (type_val_int_instr i32 0), in_range_0. }
        { solve_typing. } { reflexivity. }
        iIntros (vz). simpl_subst.
        tyexact type_jump.
        { rewrite elem_of_list_singleton. reflexivity. }
        { solve_typing. }
        { solve_typing. }
        { reflexivity. }
      - (* Some(_) *)
        tyapply type_seq.
        { apply (type_drop_oplace_instr _ _ _ vo 1 1
            (SumLty optb_layout +[(); bool_ty]%T 1%fin (OfTy bool_ty)) (const (const True)));
            [done|by rewrite /lty_size optb_bsize|done|by rewrite /lty_align optb_align|
             apply lty_resolve_just]. }
        { solve_typing. } { simpl. reflexivity. }
        tyapply type_let. { apply (type_val_int_instr i32 1), in_range_1. }
        { solve_typing. } { reflexivity. }
        iIntros (vz). simpl_subst.
        tyexact type_jump.
        { rewrite elem_of_list_singleton. reflexivity. }
        { solve_typing. }
        { solve_typing. }
        { reflexivity. }
    }
    intros post [[[l bs] m] []] mask π. simpl.
    intros [Hnone Hsome]. destruct m as [[]|[v|[]]];
      rewrite /trans_upper /trans_tail /ret_z /=; intros _; [by apply Hnone|by eapply Hsome].
  Qed.

  (** Through a shared reference: a guarded load of the frozen byte. *)
  Lemma optb_is_some_shr_type ϝ α (k vb: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 1, +[vhd v ◁ᵥ i32t] } ret_z]
        +[vb ◁ᵥ own_ty PTR_SIZE (&shr{α} optb)]
        (subst "return" k (subst "b" vb (is_some_shr (syn_mty optbₛ))))
        (is_some_shr_spec (EL:=optb_layout)).
  Proof.
    rewrite /is_some_shr. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl; [apply tctx_own_to_oplace|].
      tyapply type_seq.
      { apply (type_unfold_oplace_shr_instr _ _ _ vb PTR_SIZE PHole α optb). solve_typing. }
      { solve_typing. } { reflexivity. }
      iApply (type_case_oplace_pshr _ _ _ _ vb PTR_SIZE PHole α PHole +[(); bool_ty]%T _ _ _
        -[_; _]); [solve_typing|solve_typing|].
      iSplitL; [|iSplitL; [|done]].
      - (* None *)
        tyapply type_seq.
        { apply (type_drop_oplace_deep_instr _ _ _ vb PTR_SIZE (Z.of_nat PTR_SIZE)
            (ShrLty (SumLty optb_layout +[(); bool_ty]%T 0%fin (OfTy ())) α)); [done|done|done|done|].
          apply lty_rslv_shr. }
        { solve_typing. } { simpl. reflexivity. }
        tyapply type_let. { apply (type_val_int_instr i32 0), in_range_0. }
        { solve_typing. } { reflexivity. }
        iIntros (vz). simpl_subst.
        tyexact type_jump.
        { rewrite elem_of_list_singleton. reflexivity. }
        { solve_typing. }
        { solve_typing. }
        { reflexivity. }
      - (* Some(_) *)
        tyapply type_seq.
        { apply (type_drop_oplace_deep_instr _ _ _ vb PTR_SIZE (Z.of_nat PTR_SIZE)
            (ShrLty (SumLty optb_layout +[(); bool_ty]%T 1%fin (OfTy bool_ty)) α)); [done|done|done|done|].
          apply lty_rslv_shr. }
        { solve_typing. } { simpl. reflexivity. }
        tyapply type_let. { apply (type_val_int_instr i32 1), in_range_1. }
        { solve_typing. } { reflexivity. }
        iIntros (vz). simpl_subst.
        tyexact type_jump.
        { rewrite elem_of_list_singleton. reflexivity. }
        { solve_typing. }
        { solve_typing. }
        { reflexivity. }
    }
    intros post [[[lb bs] [l1 m]] []] mask π. simpl.
    intros [Hnone Hsome]. destruct m as [[]|[v|[]]]; simpl; intros _;
      [by eapply Hnone|by eapply Hsome].
  Qed.

  (** ** [Option<Box<i32>>], at the null niche *)

  (** Owned: [GetDiscr] reads the address of the pointer at [usize] ([None] is null). The inner box of [Some] is leaked. *)
  Lemma optbox_is_some_own_type ϝ (k vo: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 1, +[vhd v ◁ᵥ i32t] } ret_z]
        +[vo ◁ᵥ own_ty PTR_SIZE optbox]
        (subst "return" k (subst "o" vo (is_some_own (syn_mty optboxₛ) (Z.of_nat PTR_SIZE) (Z.of_nat PTR_ALIGN))))
        (is_some_spec (EL:=NL)).
  Proof.
    rewrite /is_some_own. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl; [apply tctx_own_to_oplace|].
      iApply (type_case_vplace_deep _ _ _ _ vo (POwn PTR_SIZE PHole) +[(); own_ty 4 i32t]%T _ _ _ -[_; _]); [simpl; solve_typing|].
      iSplitL; [|iSplitL; [|done]].
      - (* None *)
        tyapply type_seq.
        { apply (type_drop_oplace_instr _ _ _ vo PTR_SIZE (Z.of_nat PTR_SIZE)
            (SumLty NL +[(); own_ty 4 i32t]%T 0%fin (OfTy ())) (const (const True)));
            [done|by rewrite /lty_size null_niche_bsize_box|done|by rewrite /lty_align null_niche_align_box|
             apply lty_resolve_just]. }
        { solve_typing. } { simpl. reflexivity. }
        tyapply type_let. { apply (type_val_int_instr i32 0), in_range_0. }
        { solve_typing. } { reflexivity. }
        iIntros (vz). simpl_subst.
        tyexact type_jump.
        { rewrite elem_of_list_singleton. reflexivity. }
        { solve_typing. }
        { solve_typing. }
        { reflexivity. }
      - (* Some(_) *)
        tyapply type_seq.
        { apply (type_drop_oplace_instr _ _ _ vo PTR_SIZE (Z.of_nat PTR_SIZE)
            (SumLty NL +[(); own_ty 4 i32t]%T 1%fin (OfTy (own_ty 4 i32t))) (const (const True)));
            [done|by rewrite /lty_size null_niche_bsize_box|done|by rewrite /lty_align null_niche_align_box|
             apply lty_resolve_just]. }
        { solve_typing. } { simpl. reflexivity. }
        tyapply type_let. { apply (type_val_int_instr i32 1), in_range_1. }
        { solve_typing. } { reflexivity. }
        iIntros (vz). simpl_subst.
        tyexact type_jump.
        { rewrite elem_of_list_singleton. reflexivity. }
        { solve_typing. }
        { solve_typing. }
        { reflexivity. }
    }
    intros post [[[l bs] m] []] mask π. simpl.
    intros [Hnone Hsome]. destruct m as [[]|[v|[]]];
      rewrite /trans_upper /trans_tail /ret_z /=; intros _; [by apply Hnone|by eapply Hsome].
  Qed.

  (** Through a shared reference. *)
  Lemma optbox_is_some_shr_type ϝ α (k vb: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 1, +[vhd v ◁ᵥ i32t] } ret_z]
        +[vb ◁ᵥ own_ty PTR_SIZE (&shr{α} optbox)]
        (subst "return" k (subst "b" vb (is_some_shr (syn_mty optboxₛ))))
        (is_some_shr_spec (EL:=NL)).
  Proof.
    rewrite /is_some_shr. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl; [apply tctx_own_to_oplace|].
      tyapply type_seq.
      { apply (type_unfold_oplace_shr_instr _ _ _ vb PTR_SIZE PHole α optbox). solve_typing. }
      { solve_typing. } { reflexivity. }
      iApply (type_case_oplace_pshr _ _ _ _ vb PTR_SIZE PHole α PHole +[(); own_ty 4 i32t]%T _ _ _
        -[_; _]); [solve_typing|solve_typing|].
      iSplitL; [|iSplitL; [|done]].
      - (* None *)
        tyapply type_seq.
        { apply (type_drop_oplace_deep_instr _ _ _ vb PTR_SIZE (Z.of_nat PTR_SIZE)
            (ShrLty (SumLty NL +[(); own_ty 4 i32t]%T 0%fin (OfTy ())) α)); [done|done|done|done|].
          apply lty_rslv_shr. }
        { solve_typing. } { simpl. reflexivity. }
        tyapply type_let. { apply (type_val_int_instr i32 0), in_range_0. }
        { solve_typing. } { reflexivity. }
        iIntros (vz). simpl_subst.
        tyexact type_jump.
        { rewrite elem_of_list_singleton. reflexivity. }
        { solve_typing. }
        { solve_typing. }
        { reflexivity. }
      - (* Some(_) *)
        tyapply type_seq.
        { apply (type_drop_oplace_deep_instr _ _ _ vb PTR_SIZE (Z.of_nat PTR_SIZE)
            (ShrLty (SumLty NL +[(); own_ty 4 i32t]%T 1%fin (OfTy (own_ty 4 i32t))) α)); [done|done|done|done|].
          apply lty_rslv_shr. }
        { solve_typing. } { simpl. reflexivity. }
        tyapply type_let. { apply (type_val_int_instr i32 1), in_range_1. }
        { solve_typing. } { reflexivity. }
        iIntros (vz). simpl_subst.
        tyexact type_jump.
        { rewrite elem_of_list_singleton. reflexivity. }
        { solve_typing. }
        { solve_typing. }
        { reflexivity. }
    }
    intros post [[[lb bs] [l1 m]] []] mask π. simpl.
    intros [Hnone Hsome]. destruct m as [[]|[v|[]]]; simpl; intros _;
      [by eapply Hnone|by eapply Hsome].
  Qed.

  (** ** [Option<&i32>], at the null niche *)

  (** Owned. *)
  Lemma optref_is_some_own_type ϝ α (k vo: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 1, +[vhd v ◁ᵥ i32t] } ret_z]
        +[vo ◁ᵥ own_ty PTR_SIZE (optref α)]
        (subst "return" k (subst "o" vo (is_some_own (syn_mty optpₛ) (Z.of_nat PTR_SIZE) (Z.of_nat PTR_ALIGN))))
        (is_some_spec (EL:=NL)).
  Proof.
    rewrite /is_some_own. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl; [apply tctx_own_to_oplace|].
      iApply (type_case_vplace_deep _ _ _ _ vo (POwn PTR_SIZE PHole) +[(); &shr{α} i32t]%T _ _ _ -[_; _]); [simpl; solve_typing|].
      iSplitL; [|iSplitL; [|done]].
      - (* None *)
        tyapply type_seq.
        { apply (type_drop_oplace_instr _ _ _ vo PTR_SIZE (Z.of_nat PTR_SIZE)
            (SumLty NL +[(); &shr{α} i32t]%T 0%fin (OfTy ())) (const (const True)));
            [done|by rewrite /lty_size null_niche_bsize|done|by rewrite /lty_align null_niche_align|
             apply lty_resolve_just]. }
        { solve_typing. } { simpl. reflexivity. }
        tyapply type_let. { apply (type_val_int_instr i32 0), in_range_0. }
        { solve_typing. } { reflexivity. }
        iIntros (vz). simpl_subst.
        tyexact type_jump.
        { rewrite elem_of_list_singleton. reflexivity. }
        { solve_typing. }
        { solve_typing. }
        { reflexivity. }
      - (* Some(_) *)
        tyapply type_seq.
        { apply (type_drop_oplace_instr _ _ _ vo PTR_SIZE (Z.of_nat PTR_SIZE)
            (SumLty NL +[(); &shr{α} i32t]%T 1%fin (OfTy (&shr{α} i32t))) (const (const True)));
            [done|by rewrite /lty_size null_niche_bsize|done|by rewrite /lty_align null_niche_align|
             apply lty_resolve_just]. }
        { solve_typing. } { simpl. reflexivity. }
        tyapply type_let. { apply (type_val_int_instr i32 1), in_range_1. }
        { solve_typing. } { reflexivity. }
        iIntros (vz). simpl_subst.
        tyexact type_jump.
        { rewrite elem_of_list_singleton. reflexivity. }
        { solve_typing. }
        { solve_typing. }
        { reflexivity. }
    }
    intros post [[[l bs] m] []] mask π. simpl.
    intros [Hnone Hsome]. destruct m as [[]|[v|[]]];
      rewrite /trans_upper /trans_tail /ret_z /=; intros _; [by apply Hnone|by eapply Hsome].
  Qed.

  (** Through a shared reference (at the lifetime of the reference in the payload). *)
  Lemma optref_is_some_shr_type ϝ α (k vb: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 1, +[vhd v ◁ᵥ i32t] } ret_z]
        +[vb ◁ᵥ own_ty PTR_SIZE (&shr{α} (optref α))]
        (subst "return" k (subst "b" vb (is_some_shr (syn_mty optpₛ))))
        (is_some_shr_spec (EL:=NL)).
  Proof.
    rewrite /is_some_shr. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl; [apply tctx_own_to_oplace|].
      tyapply type_seq.
      { apply (type_unfold_oplace_shr_instr _ _ _ vb PTR_SIZE PHole α (optref α)). solve_typing. }
      { solve_typing. } { reflexivity. }
      iApply (type_case_oplace_pshr _ _ _ _ vb PTR_SIZE PHole α PHole +[(); &shr{α} i32t]%T _ _ _
        -[_; _]); [solve_typing|solve_typing|].
      iSplitL; [|iSplitL; [|done]].
      - (* None *)
        tyapply type_seq.
        { apply (type_drop_oplace_deep_instr _ _ _ vb PTR_SIZE (Z.of_nat PTR_SIZE)
            (ShrLty (SumLty NL +[(); &shr{α} i32t]%T 0%fin (OfTy ())) α)); [done|done|done|done|].
          apply lty_rslv_shr. }
        { solve_typing. } { simpl. reflexivity. }
        tyapply type_let. { apply (type_val_int_instr i32 0), in_range_0. }
        { solve_typing. } { reflexivity. }
        iIntros (vz). simpl_subst.
        tyexact type_jump.
        { rewrite elem_of_list_singleton. reflexivity. }
        { solve_typing. }
        { solve_typing. }
        { reflexivity. }
      - (* Some(_) *)
        tyapply type_seq.
        { apply (type_drop_oplace_deep_instr _ _ _ vb PTR_SIZE (Z.of_nat PTR_SIZE)
            (ShrLty (SumLty NL +[(); &shr{α} i32t]%T 1%fin (OfTy (&shr{α} i32t))) α)); [done|done|done|done|].
          apply lty_rslv_shr. }
        { solve_typing. } { simpl. reflexivity. }
        tyapply type_let. { apply (type_val_int_instr i32 1), in_range_1. }
        { solve_typing. } { reflexivity. }
        iIntros (vz). simpl_subst.
        tyexact type_jump.
        { rewrite elem_of_list_singleton. reflexivity. }
        { solve_typing. }
        { solve_typing. }
        { reflexivity. }
    }
    intros post [[[lb bs] [l1 m]] []] mask π. simpl.
    intros [Hnone Hsome]. destruct m as [[]|[v|[]]]; simpl; intros _;
      [by eapply Hnone|by eapply Hsome].
  Qed.
End niche.
