(** Tests of typed [Load]s and [Store]s of the
    pointee of a box that owns bytes ([own_ty], see [typing/own.v]), for a [repr(C)]
    struct of two integers and for [Option<i32>]. *)
From lrust.typing Require Import int unit struct sum own bytes_layout. From lrust.typing Require Import tyapply.
Set Default Proof Using "Type".

Section own_ty_tests.
  Context `{!typeG Σ}.

  (** ** [Box<(i32, i32)>], as a [repr(C)] struct *)
  Local Definition pair_ty := (struct_ty (c_layout [MInt i32; MInt i32]) +[int_ty i32; int_ty i32])%T.

  (** The layout: two [i32] fields at offsets 0 and 4 (alignment 4). *)
  Lemma pair_ty_mty : (ty_mty pair_ty) = MTuple [(0%nat, MInt i32); (4%nat, MInt i32)] 8 4.
  Proof. rewrite -ty_mty_eq /= /struct_mty struct_lay_c; [done|repeat constructor]. Qed.

  Lemma pair_ty_val a b :
    int_in_range i32 a → int_in_range i32 b →
    pair_ty.(ty_val) -[a; b] = Some (VTuple [VInt a; VInt b]).
  Proof. intros. rewrite -ty_val_eq /=. by rewrite !decide_True. Qed.

  (** Load the pair, store the swapped pair, and load it again. *)
  (** Re-establishes the ownership of a box whose contents have trivial ownership (the
      proof mode unfolds it when it is introduced). *)
  Local Ltac rebuild d g tid :=
    iDestruct "Own" as "(B & (F & % & Vp) & _)";
    iDestruct (own_ty_gho_intro _ _ _ _ _ d g tid with "B F Vp []") as "Own";
    [solve [done|iNext; repeat iSplit; done]..|].

  (** Load the pair, store the swapped pair, and load it again. *)
  Lemma test_box_pair_swap n l fbs a b d g tid E :
    ↑naN ⊆ E → int_in_range i32 a → int_in_range i32 b →
    {{{ (own_ty n pair_ty).(ty_gho_own) ((l, fbs), -[a; b]) (S d) g tid }}}
      Load Na1Ord (ty_mty pair_ty) #l ;;
      Store Na1Ord (ty_mty pair_ty) #l (MLit (VTuple [VInt b; VInt a])) ;;
      Load Na1Ord (ty_mty pair_ty) #l @ E
    {{{ RET MLitV (VTuple [VInt b; VInt a]);
        (own_ty n pair_ty).(ty_gho_own)
          ((l, inr <$> encode_value (ty_mty pair_ty) (VTuple [VInt b; VInt a])), -[b; a]) (S d) g tid }}}.
  Proof.
    iIntros (? Ha Hb Φ) "Own HΦ". rebuild d g tid.
    wp_bind_nosimpl (Load _ _ _).
    iApply (wp_own_ty_load n pair_ty l fbs -[a; b] _ (S d) g tid with "Own");
      [by apply pair_ty_val|solve_check_value_triv|].
    iIntros "!> Own". wp_seq. rebuild d g tid.
    wp_bind_nosimpl (Store _ _ _ _).
    iApply (wp_own_ty_store n pair_ty l fbs -[a; b] -[b; a] _ d g tid with "[$Own]");
      [done|by apply pair_ty_val|iNext; by iSplit|].
    iIntros "!> [Own _]". wp_seq. rebuild d g tid.
    iApply (wp_own_ty_load n pair_ty l _ -[b; a] _ (S d) g tid with "Own");
      [by apply pair_ty_val|solve_check_value_triv|].
    iIntros "!> Own". iDestruct "Own" as "(B & (F & % & #Vp) & _)". iApply "HΦ". iFrame "B F Vp". iSplit; [done|]. iNext. repeat iSplit; done.
  Qed.

  (** ** [Box<Option<i32>>], at the tagged layout *)
  Local Definition OL := tagged_layout [zst_mty; MInt i32].
  Local Definition opt_ty := (enum_ty OL +[(); int_ty i32])%T.

  (** The layout: a one-byte tag at offset 0 and the [i32] at offset 4 (its alignment);
      size 8, alignment 4. *)
  Lemma opt_ty_mty : (ty_mty opt_ty) =
    MEnum [(MTuple [] 0 1, 4%nat, [(0%nat, u8, 0%Z)]); (MInt i32, 4%nat, [(0%nat, u8, 1%Z)])]
      (DBranch 0 u8 DInvalid [((0, 1), DKnown 0); ((1, 2), DKnown 1)]%Z) 8 4.
  Proof.
    rewrite -ty_mty_eq /= /enum_mty enum_lay_tagged; [done| |done].
    exact (syn_mty_wf_list [unitₛ; intₛ i32]).
  Qed.

  Definition some_i32 (z: Z) : ~~(enumₛ OL [unitₛ; intₛ i32]) := inr (inl z).
  Definition none_i32 : ~~(enumₛ OL [unitₛ; intₛ i32]) := inl ().

  Lemma opt_ty_val_some z :
    int_in_range i32 z → opt_ty.(ty_val) (some_i32 z) = Some (VVariant 1 (VInt z)).
  Proof. intros. rewrite -ty_val_eq /=. by rewrite decide_True. Qed.
  Lemma opt_ty_val_none : opt_ty.(ty_val) none_i32 = Some (VVariant 0 (VTuple [])).
  Proof. by rewrite -ty_val_eq. Qed.

  Lemma opt_ty_bsize : ty_bsize opt_ty = 8%nat.
  Proof. by rewrite /ty_bsize opt_ty_mty. Qed.

  Lemma opt_ty_align : ty_align opt_ty = 4%nat.
  Proof. by rewrite /ty_align opt_ty_mty. Qed.

  (** [let b = Box::new(Some(5)); let v = *b; *b = None; drop(b); v] *)
  Lemma test_box_option (tid: thread_id) E :
    ↑naN ⊆ E →
    {{{ True }}}
      let: "b" := (let: "l" := Alloc #(ty_bsize opt_ty) #(ty_align opt_ty) in
                   Store Na1Ord (ty_mty opt_ty) "l" (MLit (VVariant 1 (VInt 5))) ;; "l") in
      let: "v" := Load Na1Ord (ty_mty opt_ty) "b" in
      Store Na1Ord (ty_mty opt_ty) "b" (MLit (VVariant 0 (VTuple []))) ;;
      Free #(ty_bsize opt_ty) #(ty_align opt_ty) "b" ;;
      "v" @ E
    {{{ RET MLitV (VVariant 1 (VInt 5)); True }}}.
  Proof.
    iIntros (? Φ) "_ HΦ".
    have Hin : int_in_range i32 5 by apply (bool_decide_unpack _); vm_compute.
    wp_bind (let: "l" := _ in _)%E.
    iApply (wp_own_ty_new opt_ty (some_i32 5) _ 0 0 tid with "[]");
      [done|by apply opt_ty_val_some|rewrite opt_ty_bsize; lia|rewrite opt_ty_bsize; apply int_in_range_isize_small; lia|done|].
    iIntros "!>" (l) "Own". wp_let. rebuild 0%nat 0%nat tid.
    wp_bind (Load _ _ _).
    iApply (wp_own_ty_load _ opt_ty l _ (some_i32 5) _ 1 0 tid with "Own");
      [by apply opt_ty_val_some|solve_check_value_triv|].
    iIntros "!> Own". wp_let. rebuild 0%nat 0%nat tid.
    wp_bind (Store _ _ _ _).
    iApply (wp_own_ty_store _ opt_ty l _ (some_i32 5) none_i32 _ 0 0 tid with "[$Own]");
      [done|apply opt_ty_val_none|done|].
    iIntros "!> [Own _]". wp_seq. rebuild 0%nat 0%nat tid.
    wp_bind (Free _ _ _).
    iApply (wp_own_ty_delete opt_ty l _ none_i32 0 0 tid with "Own");
      [done|rewrite opt_ty_bsize; lia|].
    iIntros "!> _". wp_seq. by iApply "HΦ".
  Qed.
End own_ty_tests.
