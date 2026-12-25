(** Sanity tests for the MiniRust layer: typed stores followed by typed loads
    of an integer, a pointer, a tuple and an enum, and a byte-level copy
    followed by a load. *)
From lrust.lang Require Import proofmode notation adequacy.
Set Default Proof Using "Type".

(** A pair [(i32, *const T)] at its [repr(C)] layout (the offset of the pointer is symbolic:
    [PTR_ALIGN] is sealed). *)
Definition pair_mty : mty := sl_mty (c_layout [MInt i32; MPtr (PTRaw MKThin)]) [MInt i32; MPtr (PTRaw MKThin)].
(** [Option<i32>], with a one-byte tag at offset 0 and the payload at offset 4. *)
Definition opt_discr : discr := DBranch 0 u8 DInvalid [((0, 1), DKnown 0); ((1, 2), DKnown 1)].
Definition opt_mty : mty :=
  MEnum [(MTuple [] 0 1, 4%nat, [(0%nat, u8, 0)]); (MInt i32, 4%nat, [(0%nat, u8, 1)])] opt_discr 8 4.

Lemma pair_mty_wf : mty_wf pair_mty.
Proof. apply c_layout_wf. repeat constructor. Qed.

(** The well-formedness of an enum without pointers is checked by computation. *)
Lemma opt_mty_wf : mty_wf opt_mty.
Proof. apply mty_wfb_correct. by vm_compute. Qed.

Section tests.
  Context `{!lrustGS Σ}.

  Lemma wp_store_load E l m bs v :
    ↑naN ⊆ E → thin_ptr_aligned l (mty_align m) → mty_wf m → val_wf m v → length bs = mty_size m →
    (∀ σ, check_value σ m v) →
    {{{ ▷ l ↦b bs }}}
      Store Na1Ord m (#l) (MLit v) ;; Load Na1Ord m (#l) @ E
    {{{ RET MLitV v; l ↦b encode_value m v }}}.
  Proof.
    iIntros (? Hal Hm Hv Hlen Hc Φ) "Hl HΦ".
    wp_bind (Store _ _ _ _). iApply (wp_store_na with "Hl"); [done..|].
    iIntros "!> Hl". wp_seq.
    iApply (wp_load_na with "Hl"); [done|by apply decode_encode_value|done|].
    iIntros "!> Hl". by iApply "HΦ".
  Qed.

  Lemma test_int E l bs :
    ↑naN ⊆ E → thin_ptr_aligned l 4 → length bs = 4%nat →
    {{{ ▷ l ↦b bs }}}
      Store Na1Ord (MInt i32) (#l) (MLit (VInt (-5))) ;; Load Na1Ord (MInt i32) (#l) @ E
    {{{ RET MLitV (VInt (-5)); l ↦b encode_value (MInt i32) (VInt (-5)) }}}.
  Proof.
    intros. apply wp_store_load; [done|done|constructor|constructor|done|solve_check_value_triv].
    apply (bool_decide_unpack _); by vm_compute.
  Qed.

  Lemma test_ptr E l bs l' :
    ↑naN ⊆ E → thin_ptr_aligned l PTR_ALIGN → length bs = PTR_SIZE → ptr_valid l' →
    {{{ ▷ l ↦b bs }}}
      Store Na1Ord (MPtr (PTRaw MKThin)) (#l) (MLit (VPtr l')) ;; Load Na1Ord (MPtr (PTRaw MKThin)) (#l) @ E
    {{{ RET MLitV (VPtr l'); l ↦b encode_value (MPtr (PTRaw MKThin)) (VPtr l') }}}.
  Proof. intros. apply wp_store_load; [done|done|constructor|by constructor|done|solve_check_value_triv]. Qed.

  Lemma test_tuple E l bs l' :
    ↑naN ⊆ E → thin_ptr_aligned l (mty_align pair_mty) → length bs = mty_size pair_mty → ptr_valid l' →
    {{{ ▷ l ↦b bs }}}
      Store Na1Ord pair_mty (#l) (MLit (VTuple [VInt 7; VPtr l'])) ;;
      Load Na1Ord pair_mty (#l) @ E
    {{{ RET MLitV (VTuple [VInt 7; VPtr l']);
        l ↦b encode_value pair_mty (VTuple [VInt 7; VPtr l']) }}}.
  Proof.
    intros. apply wp_store_load; [done|done|apply pair_mty_wf| |done|intros σ; simpl; repeat split].
    repeat constructor; [apply (bool_decide_unpack _); by vm_compute|..]; match goal with H : ptr_valid _ |- _ => destruct H; simpl in *; lia end.
  Qed.

  Lemma test_enum E l bs :
    ↑naN ⊆ E → thin_ptr_aligned l 4 → length bs = 8%nat →
    {{{ ▷ l ↦b bs }}}
      Store Na1Ord opt_mty (#l) (MLit (VVariant 1 (VInt 42))) ;;
      Load Na1Ord opt_mty (#l) @ E
    {{{ RET MLitV (VVariant 1 (VInt 42));
        l ↦b encode_value opt_mty (VVariant 1 (VInt 42)) }}}.
  Proof.
    intros. apply wp_store_load; [done|done|apply opt_mty_wf| |done|solve_check_value_triv].
    econstructor; [lia|done|]. constructor. apply (bool_decide_unpack _); by vm_compute.
  Qed.

  (** Store a variant, and read its discriminant ([GetDiscr] reads only the tag byte). *)
  Lemma test_get_discr E l bs :
    ↑naN ⊆ E → thin_ptr_aligned l 4 → length bs = 8%nat →
    {{{ ▷ l ↦b bs }}}
      Store Na1Ord opt_mty (#l) (MLit (VVariant 1 (VInt 42))) ;;
      GetDiscr opt_mty (#l) @ E
    {{{ RET MLitV (VInt 1); l ↦b encode_value opt_mty (VVariant 1 (VInt 42)) }}}.
  Proof.
    iIntros (? Hal Hlen Φ) "Hl HΦ".
    have Hwf : val_wf opt_mty (VVariant 1 (VInt 42)).
    { econstructor; [lia|done|]. constructor. apply (bool_decide_unpack _); by vm_compute. }
    wp_bind (Store _ _ _ _). iApply (wp_store_na with "Hl"); [done..|].
    iIntros "!> Hl". wp_seq.
    iDestruct (heap_mapsto_bytes_in_alloc with "Hl") as "[Hl #Hw]".
    { intros Heq. apply (f_equal length) in Heq. vm_compute in Heq. lia. }
    iApply (wp_get_discr _ _ _ _ _ _ [(0%nat, encode_value opt_mty (VVariant 1 (VInt 42)))]
      with "Hw [Hl]"); [apply opt_mty_wf|done|by vm_compute| |].
    - by rewrite /chunks_own /= shift_thin_ptr_0 right_id.
    - iIntros "Hl". iApply "HΦ". by rewrite /chunks_own /= shift_thin_ptr_0 right_id.
  Qed.

  (** Store a tuple at [l1], copy its bytes to [l2], and load it from [l2]. *)
  Lemma test_memcopy E l1 l2 bs1 bs2 l' :
    ↑naN ⊆ E → thin_ptr_aligned l1 (mty_align pair_mty) → thin_ptr_aligned l2 (mty_align pair_mty) →
    length bs1 = mty_size pair_mty → length bs2 = mty_size pair_mty → ptr_valid l' →
    {{{ ▷ l1 ↦b bs1 ∗ ▷ l2 ↦b bs2 }}}
      Store Na1Ord pair_mty (#l1) (MLit (VTuple [VInt 7; VPtr l'])) ;;
      MemCopy Na1Ord pair_mty (#l2) (#l1) ;;
      Load Na1Ord pair_mty (#l2) @ E
    {{{ RET MLitV (VTuple [VInt 7; VPtr l']);
        l1 ↦b encode_value pair_mty (VTuple [VInt 7; VPtr l']) ∗
        l2 ↦b encode_value pair_mty (VTuple [VInt 7; VPtr l']) }}}.
  Proof.
    iIntros (? Hal1 Hal2 Hlen1 Hlen2 Hl' Φ) "[Hl1 Hl2] HΦ".
    have Hwf : val_wf pair_mty (VTuple [VInt 7; VPtr l']).
    { repeat constructor; [apply (bool_decide_unpack _); by vm_compute|..]; match goal with H : ptr_valid _ |- _ => destruct H; simpl in *; lia end. }
    have Hdec := decode_encode_value _ _ pair_mty_wf Hwf.
    have Hlen := length_encode_value pair_mty (VTuple [VInt 7; VPtr l']).
    remember (encode_value pair_mty (VTuple [VInt 7; VPtr l'])) as enc eqn:Henc.
    wp_bind (Store _ _ _ _). iApply (wp_store_na with "Hl1"); [done..|].
    iIntros "!> Hl1". rewrite -Henc. wp_seq.
    wp_bind (MemCopy _ _ _ _). iApply (wp_memcopy with "[$Hl2 $Hl1]"); [done..|].
    iIntros "!> [Hl2 Hl1]". wp_seq.
    iApply (wp_load_na with "Hl2"); [done|done|intros σ; simpl; repeat split|].
    iIntros "!> Hl2". iApply "HΦ". iFrame.
  Qed.
End tests.

(** The [repr(C)] layout of [(i32, u8, i32)]: offsets 0, 4, 8, size 12, alignment 4; it is
    well formed, so a struct with this layout has it ([struct_lay_wf_eq]). *)
Lemma c_layout_test : c_layout [MInt i32; MInt u8; MInt i32] = SL [0; 4; 8]%nat 12 4.
Proof. reflexivity. Qed.

Lemma c_layout_test_wf : sl_wf (c_layout [MInt i32; MInt u8; MInt i32]) [MInt i32; MInt u8; MInt i32].
Proof. split; [done|]. apply mty_wfb_correct. by vm_compute. Qed.

(** An explicit layout that reorders the fields of [(u8, i32)]: the [i32] first. *)
Lemma explicit_layout_wf : sl_wf (SL [4; 0]%nat 8 4) [MInt u8; MInt i32].
Proof. split; [done|]. apply mty_wfb_correct. by vm_compute. Qed.

(** ** Arrays ([design_docs/minirust-layout.md], "Arrays (constant indices)") *)

(** [[i32; 3]]: the elements at 0, 4, 8, size 12, alignment 4. *)
Definition arr3_mty : mty := array_mty (MInt i32) 3.

Lemma arr3_mty_eq : arr3_mty = MTuple [(0%nat, MInt i32); (4%nat, MInt i32); (8%nat, MInt i32)] 12 4.
Proof. reflexivity. Qed.

Lemma arr3_mty_wf : mty_wf arr3_mty.
Proof. apply array_mty_wf. constructor. Qed.

(** The encoding is the concatenation of the encodings of the elements. *)
Lemma arr3_encode :
  encode_value arr3_mty (VTuple [VInt 1; VInt 2; VInt 3]) =
    encode_int i32 1 ++ encode_int i32 2 ++ encode_int i32 3.
Proof. by vm_compute. Qed.

Lemma arr3_decode :
  decode_value arr3_mty (encode_int i32 1 ++ encode_int i32 2 ++ encode_int i32 3) =
    Some (VTuple [VInt 1; VInt 2; VInt 3]).
Proof. by vm_compute. Qed.

(** A zero-sized array keeps the alignment of its element. *)
Lemma arr0_align : mty_align (array_mty (MInt i32) 0) = 4%nat.
Proof. done. Qed.

(** An array of pointers has a symbolic stride ([PTR_SIZE] is sealed). *)
Lemma arrp_size : mty_size (array_mty (MPtr (PTRaw MKThin)) 2) = (2 * PTR_SIZE)%nat.
Proof. done. Qed.

(** The valid reads of an array are those of its elements: the byte of the second
    [bool] of [[bool; 2]] is in [[0, 2)], so [Option<[bool; 2]>] can use the niche 2 there. *)
Lemma arrb_vread : mty_vread (array_mty MBool 2) 1 u8 = Some (0, 2).
Proof. by vm_compute. Qed.

Definition optab_layout : enum_layout :=
  EnumL [(0%nat, [(1%nat, u8, 2)]); (0%nat, [])] (DBranch 1 u8 (DKnown 1) [((2, 3), DKnown 0)])
    2 1.

Lemma optab_wf : el_wf optab_layout [MTuple [] 0 1; array_mty MBool 2].
Proof. split; [done|]. apply mty_wfb_correct. by vm_compute. Qed.

Lemma optab_decode_none :
  decode_value (el_mty optab_layout [MTuple [] 0 1; array_mty MBool 2]) [Uninit; Init 2 None] =
    Some (VVariant 0 (VTuple [])).
Proof. by vm_compute. Qed.

(** ** Niches ([design_docs/minirust-layout.md], §L4) *)

(** [Option<bool>] with the niche 2: size 1; [None] is the byte 2, [Some b] is the byte of
    [b]; the discriminator reads the byte (in the payload of [Some]). *)
Definition optb_layout : enum_layout :=
  EnumL [(0%nat, [(0%nat, u8, 2)]); (0%nat, [])] (DBranch 0 u8 (DKnown 1) [((2, 3), DKnown 0)])
    1 1.
Definition optb_mty : mty := el_mty optb_layout [MTuple [] 0 1; MBool].

Lemma optb_wf : el_wf optb_layout [MTuple [] 0 1; MBool].
Proof. split; [done|]. apply mty_wfb_correct. by vm_compute. Qed.

Lemma optb_none : encode_value optb_mty (VVariant 0 (VTuple [])) = [Init 2 None].
Proof. by vm_compute. Qed.

Lemma optb_some b : encode_value optb_mty (VVariant 1 (VBool b)) = encode_bool b.
Proof. by destruct b; vm_compute. Qed.

Lemma optb_decode_none : decode_value optb_mty [Init 2 None] = Some (VVariant 0 (VTuple [])).
Proof. by vm_compute. Qed.

Lemma optb_decode_some b : decode_value optb_mty (encode_bool b) = Some (VVariant 1 (VBool b)).
Proof. by destruct b; vm_compute. Qed.

(** The byte 3 is not a value of [Option<bool>]. *)
Lemma optb_decode_invalid : decode_value optb_mty [Init 3 None] = None.
Proof. by vm_compute. Qed.

(** A discriminator that reads a payload byte at a niche that is not uniform is rejected:
    here the child of the byte [1] (a valid [bool]) differs from that of [0]. *)
Lemma optb_bad_not_wf :
  ¬ el_wf (EnumL [(0%nat, [(0%nat, u8, 2)]); (0%nat, [])]
    (DBranch 0 u8 (DKnown 1) [((1, 3), DKnown 0)]) 1 1) [MTuple [] 0 1; MBool].
Proof. intros [_ Hwf%mty_wfb_correct]. by vm_compute in Hwf. Qed.

(** ** Possible bytes ([pbytes]) *)

(** The valid reads of a MiniRust type are those of its description. *)
Lemma optb_pbytes : mty_pbytes optb_mty =
  PBEnum (DBranch 0 u8 (DKnown 1) [((2, 3), DKnown 0)]) [(0%nat, PBTuple [] 0); (0%nat, PBBool)] 1.
Proof. done. Qed.

(** The niche [2] of [Option<bool>] is checked against the possible bytes of the payloads
    ([discr_valid]): it is valid for a [bool], but not for a byte in a cell ([PBAny 1]),
    whose contents may be anything. *)
Lemma optb_discr_valid : discr_valid optb_layout [PBTuple [] 0; PBBool].
Proof. apply (bool_decide_unpack _). by vm_compute. Qed.
Lemma optb_cell_not_valid : ¬ discr_valid optb_layout [PBTuple [] 0; PBAny 1].
Proof. intros H. apply (bool_decide_pack _) in H. by vm_compute in H. Qed.

(** The byte [2] is a possible byte of [Option<bool>]: the discriminator reads [None]. *)
Lemma optb_pb_sem : pb_sem (mty_pbytes optb_mty) [Init 2 None].
Proof. apply pb_sem_enum. split; [done|]. exists 0%nat, 0%nat, (PBTuple [] 0). vm_compute. naive_solver. Qed.

(** The null niche ([null_niche_layout]): [Option<&T>] at the size of a pointer. *)
Definition optp_mty : mty := el_mty null_niche_layout [MTuple [] 0 1; MPtr (PTRaw MKThin)].

Lemma optp_mty_wf : mty_wf optp_mty.
Proof. by apply null_niche_wf. Qed.

Lemma optp_size : mty_size optp_mty = PTR_SIZE.
Proof. done. Qed.

Lemma optp_decode_some l :
  ptr_valid l → decode_value optp_mty (encode_value optp_mty (VVariant 1 (VPtr l))) =
    Some (VVariant 1 (VPtr l)).
Proof. intros. apply decode_encode_value; [apply optp_mty_wf|]. by econstructor; [|done|constructor]. Qed.

Lemma optp_decode_none :
  decode_value optp_mty (encode_value optp_mty (VVariant 0 (VTuple []))) =
    Some (VVariant 0 (VTuple [])).
Proof.
  apply decode_encode_value; [apply optp_mty_wf|]. econstructor; [lia|done|]. by constructor.
Qed.

(** [None] is the null address: [PTR_SIZE] zero bytes. *)
Lemma optp_none_bytes :
  encode_value optp_mty (VVariant 0 (VTuple [])) = encode_int usize 0.
Proof.
  rewrite /optp_mty /el_mty /= /write_tagger /fill_fields /=.
  apply list_eq. intros i. destruct (decide (i < PTR_SIZE)%nat).
  - rewrite list_lookup_inserts; rewrite ?length_encode_int ?length_replicate /=; [|lia..].
    by rewrite Nat.sub_0_r.
  - rewrite list_lookup_inserts_ge; rewrite ?length_encode_int /=; [|lia].
    rewrite !lookup_ge_None_2 //; rewrite ?length_encode_int ?length_replicate /=; lia.
Qed.

Section niche_tests.
  Context `{!lrustGS Σ}.

  (** Store [Some true] at [Option<bool>], and read its discriminant: [GetDiscr] reads the
      byte of the [bool] (a niche read). *)
  Lemma test_get_discr_optb E l bs :
    ↑naN ⊆ E → length bs = 1%nat →
    {{{ ▷ l ↦b bs }}}
      Store Na1Ord optb_mty (#l) (MLit (VVariant 1 (VBool true))) ;;
      GetDiscr optb_mty (#l) @ E
    {{{ RET MLitV (VInt 1); l ↦b encode_value optb_mty (VVariant 1 (VBool true)) }}}.
  Proof.
    iIntros (? Hlen Φ) "Hl HΦ".
    have Hal : thin_ptr_aligned l 1 by apply Z.divide_1_l.
    have Hwf : val_wf optb_mty (VVariant 1 (VBool true)).
    { econstructor; [lia|done|]. constructor. }
    wp_bind (Store _ _ _ _). iApply (wp_store_na with "Hl"); [done..|].
    iIntros "!> Hl". wp_seq.
    iDestruct (heap_mapsto_bytes_in_alloc with "Hl") as "[Hl #Hw]".
    { intros Heq. apply (f_equal length) in Heq. vm_compute in Heq. lia. }
    iApply (wp_get_discr _ _ _ _ _ _ [(0%nat, encode_value optb_mty (VVariant 1 (VBool true)))]
      with "Hw [Hl]"); [apply optb_wf|done|by vm_compute| |].
    - by rewrite /chunks_own /= shift_thin_ptr_0 right_id.
    - iIntros "Hl". iApply "HΦ". by rewrite /chunks_own /= shift_thin_ptr_0 right_id.
  Qed.

  (** Store [Some l'] at [Option<&T>], and read its discriminant: [GetDiscr] reads the
      address of the pointer at [usize], which is not null. *)
  Lemma test_get_discr_null E l bs l' :
    ↑naN ⊆ E → thin_ptr_aligned l PTR_ALIGN → length bs = PTR_SIZE → ptr_valid l' →
    {{{ ▷ l ↦b bs }}}
      Store Na1Ord optp_mty (#l) (MLit (VVariant 1 (VPtr l'))) ;;
      GetDiscr optp_mty (#l) @ E
    {{{ RET MLitV (VInt 1); l ↦b encode_value optp_mty (VVariant 1 (VPtr l')) }}}.
  Proof.
    iIntros (? Hal Hlen Hl' Φ) "Hl HΦ".
    have Hwf : val_wf optp_mty (VVariant 1 (VPtr l')).
    { econstructor; [lia|done|]. by constructor. }
    set enc := encode_value optp_mty (VVariant 1 (VPtr l')).
    have Hd : decode_discr (el_discr null_niche_layout) enc = Some 1.
    { have := optp_decode_some l' Hl'. rewrite -/enc /optp_mty /el_mty decode_value_enum.
      case_decide; [|done]. destruct (decode_discr _ enc) as [t|]; simpl; [|done].
      case_decide; [|done]. destruct (_ !! Z.to_nat t); simpl; [|done].
      by intros (? & _ & [= -> _])%fmap_Some_1. }
    have Hlenc : length enc = PTR_SIZE by rewrite /enc length_encode_value.
    wp_bind (Store _ _ _ _). iApply (wp_store_na with "Hl"); [done..|].
    iIntros "!> Hl". wp_seq.
    iDestruct (heap_mapsto_bytes_in_alloc _ enc with "Hl") as "[Hl #Hw]".
    { intros Heq. rewrite Heq /= in Hlenc. have := PTR_SIZE_pos. lia. }
    iApply (wp_get_discr _ _ _ _ _ _ [(0%nat, enc)] 1 with "Hw [Hl]"); [apply optp_mty_wf|done| | |].
    - rewrite -Hd. apply discr_eval_agree. intros offset it Hr. simpl in Hr.
      apply elem_of_list_singleton in Hr as [= -> ->]. rewrite /= decide_True; [|simpl; lia].
      done.
    - by rewrite /chunks_own /= shift_thin_ptr_0 right_id.
    - iIntros "Hl". iApply "HΦ". by rewrite /chunks_own /= shift_thin_ptr_0 right_id.
  Qed.
End niche_tests.

(** ** MiniRust's operators ([minirust_ops.v]), by computation *)

(** Wrapping: [i8::MAX + 1 = i8::MIN], [0u8 - 1 = 255], [(-1i32) as u16 = 65535]. *)
Example test_add_wrap : int_wrap i8 <$> int_bin_op_eval IAdd i8 127 1 = Some (-128).
Proof. by vm_compute. Qed.
Example test_sub_wrap : int_wrap u8 <$> int_bin_op_eval ISub u8 0 1 = Some 255.
Proof. by vm_compute. Qed.
Example test_cast : un_op_eval (IntCastOp u16) (VInt (-1)) = Some (VInt 65535).
Proof. by vm_compute. Qed.

(** UB: unchecked overflow, division by zero, [i8::MIN / -1], an inexact [DivExact], an
    unchecked shift by the bit width. *)
Example test_add_unchecked_ub : int_bin_op_eval IAddUnchecked i8 127 1 = None.
Proof. by vm_compute. Qed.
Example test_div_zero : int_bin_op_eval IDiv i32 7 0 = None.
Proof. by vm_compute. Qed.
Example test_div_overflow : int_bin_op_eval IDiv i8 (-128) (-1) = None.
Proof. by vm_compute. Qed.
Example test_div_exact_ub : int_bin_op_eval IDivExact i32 7 2 = None.
Proof. by vm_compute. Qed.
Example test_shl_unchecked_ub : int_bin_op_eval IShlUnchecked u8 1 8 = None.
Proof. by vm_compute. Qed.

(** Division and remainder truncate towards zero: [-7 / 2 = -3], [-7 % 2 = -1]. *)
Example test_div : int_bin_op_eval IDiv i32 (-7) 2 = Some (-3).
Proof. by vm_compute. Qed.
Example test_rem : int_bin_op_eval IRem i32 (-7) 2 = Some (-1).
Proof. by vm_compute. Qed.

(** Shifts: the wrapping shift takes the amount modulo the bit width ([1u8 << 9 = 2]); [>>]
    is arithmetic on signed integers ([-8i8 >> 1 = -4]). *)
Example test_shl : int_wrap u8 <$> int_bin_op_eval IShl u8 1 9 = Some 2.
Proof. by vm_compute. Qed.
Example test_shr : int_wrap i8 <$> int_bin_op_eval IShr i8 (-8) 1 = Some (-4).
Proof. by vm_compute. Qed.

(** Bit operations: [!0u8 = 255], [-1i8 & 0x0f = 15], [ctpop(-1i16) = 16]. *)
Example test_bitnot : un_op_eval (IntUnOp IBitNot u8) (VInt 0) = Some (VInt 255).
Proof. by vm_compute. Qed.
Example test_bitand : int_wrap i8 <$> int_bin_op_eval IBitAnd i8 (-1) 15 = Some 15.
Proof. by vm_compute. Qed.
Example test_count_ones : un_op_eval (IntUnOp ICountOnes i16) (VInt (-1)) = Some (VInt 16).
Proof. by vm_compute. Qed.

(** Overflowing arithmetic: [200u8 + 100 = (44, true)]. *)
Example test_overflow : int_overflow_result OAdd u8 200 100 = VTuple [VInt 44; VBool true].
Proof. by vm_compute. Qed.

(** Transmutes: [-1i8] as [u8] is [255]; [true] as [u8] is [1]; [2u8] is not a [bool]. *)
Example test_transmute : un_op_eval (TransmuteOp (MInt i8) (MInt u8)) (VInt (-1)) = Some (VInt 255).
Proof. by vm_compute. Qed.
Example test_transmute_bool : un_op_eval (TransmuteOp MBool (MInt u8)) (VBool true) = Some (VInt 1).
Proof. by vm_compute. Qed.
Example test_transmute_ub : un_op_eval (TransmuteOp (MInt u8) MBool) (VInt 2) = None.
Proof. by vm_compute. Qed.
(** The operand must be a value of the source type: [300] is not a [u8]. *)
Example test_transmute_ill_formed : un_op_eval (TransmuteOp (MInt u8) (MInt i8)) (VInt 300) = None.
Proof. by vm_compute. Qed.

(** The size of a slice of 3 [i32]s, and of a struct [(u8, [u16])] with 2 elements in its
    tail (the tail at offset 2, the size rounded up to the alignment 2). *)
Example test_size_slice : un_op_eval (SizeOfOp (LSSlice 4 4)) (VInt 3) = Some (VInt 12).
Proof. by vm_compute. Qed.
Example test_size_tail :
  un_op_eval (SizeOfOp (LSTail (SL [0%nat] 1 1) (LSSlice 2 2))) (VInt 2) = Some (VInt 6).
Proof. by vm_compute. Qed.

(** ** Unions

A union of a pair [(u8, u16)] (size 4, alignment 2, with a padding byte at 1) and a [u8], at a
layout with two chunks: the padding byte of the pair, which is outside the [u8] field too, is
in no chunk. *)
Definition uni_fields : list mty := [MTuple [(0%nat, MInt u8); (2%nat, MInt u16)] 4 2; MInt u8].
Definition uni_layout : union_layout := UnionL [0%nat; 0%nat] [(0%nat, 1%nat); (2%nat, 2%nat)] 4 2.
Definition uni_mty : mty := union_mty uni_layout uni_fields.

(** The layout is well formed and covers its fields, so it is the effective layout. *)
Lemma uni_layout_wf : ul_wf uni_layout uni_fields.
Proof. apply (bool_decide_unpack _). by vm_compute. Qed.

Lemma uni_mty_eq : uni_mty = MUnion (zip [0%nat; 0%nat] uni_fields) [(0%nat, 1%nat); (2%nat, 2%nat)] 4 2.
Proof. rewrite /uni_mty /union_mty union_lay_wf_eq //. apply uni_layout_wf. Qed.

(** The round trip at the union type keeps the chunks. *)
Example test_union_roundtrip :
  decode_value uni_mty (encode_value uni_mty (VUnion [[Init 3 None]; [Uninit; Init 9 None]])) =
  Some (VUnion [[Init 3 None]; [Uninit; Init 9 None]]).
Proof. rewrite uni_mty_eq. by vm_compute. Qed.

(** Bytes outside the chunks are lost by a decoding (the padding byte 1). *)
Example test_union_decode :
  decode_value uni_mty [Init 1 None; Init 2 None; Init 3 None; Init 4 None] =
  Some (VUnion [[Init 1 None]; [Init 3 None; Init 4 None]]).
Proof. rewrite uni_mty_eq. by vm_compute. Qed.

(** The field [(1, 2)] decodes from the bytes of the union value, padding included. *)
Example test_union_field :
  decode_value (MTuple [(0%nat, MInt u8); (2%nat, MInt u16)] 4 2)
    (encode_value uni_mty (VUnion [[Init 1 None]; [Init 2 None; Init 0 None]])) =
  Some (VTuple [VInt 1; VInt 2]).
Proof. rewrite uni_mty_eq. by vm_compute. Qed.

Section union_tests.
  Context `{!lrustGS Σ}.

  (** [MkUnion] of the [u8] field: the other chunk is [Uninit]. *)
  Lemma test_mk_union E :
    ⊢ WP MkUnion uni_mty 1 (MLit (VInt 7)) @ E
      {{ v, ⌜v = MLitV (VUnion [[Init 7 None]; [Uninit; Uninit]])⌝ }}.
  Proof.
    rewrite uni_mty_eq. wp_pure _.
    { split; [done|]. constructor. apply (bool_decide_unpack _). by vm_compute. }
    iPureIntro. by vm_compute.
  Qed.
End union_tests.

(** Pointer comparisons (MiniRust's [compare_ptr]): by address, ignoring the provenance;
    wide pointers lexicographically by the address and the length. *)
Section ptr_cmp_tests.
  Context `{!lrustGS Σ}.

  Local Lemma ptr_valid_small b a : 0 < a < 2 ^ 31 → ptr_valid (b, a).
  Proof.
    intros. have := int_in_range_isize_small a ltac:(lia). have := int_modulus_pos usize.
    rewrite /ptr_valid /ptr_valid_range /int_in_range /int_modulus /isize /usize /=.
    intros Hm Ha. have := Z.div_lt _ 2 Hm ltac:(lia). lia.
  Qed.

  (** Pointers into different blocks at the same address are equal (in a reachable state,
      at most one of them is live: allocations are disjoint). *)
  Lemma test_ptr_eq_blocks E :
    ⊢ WP BinOp EqOp (MLit (VPtr (2%positive, 16))) (MLit (VPtr (3%positive, 16))) @ E
      {{ v, ⌜v = MLitV (VBool true)⌝ }}.
  Proof. wp_pure _; [split; apply ptr_valid_small; lia|]. done. Qed.

  Lemma test_ptr_lt_blocks E :
    ⊢ WP BinOp LtOp (MLit (VPtr (3%positive, 8))) (MLit (VPtr (2%positive, 16))) @ E
      {{ v, ⌜v = MLitV (VBool true)⌝ }}.
  Proof. wp_pure _; [split; apply ptr_valid_small; lia|]. done. Qed.

  Lemma test_wptr_cmp E :
    ⊢ WP BinOp CmpOp (MLit (VWPtr (2%positive, 8) (VMLen 3)))
        (MLit (VWPtr (2%positive, 8) (VMLen 5))) @ E
      {{ v, ⌜v = MLitV (VInt (-1))⌝ }}.
  Proof. wp_pure _; [split; apply ptr_valid_small; lia|]. done. Qed.
End ptr_cmp_tests.

(** Pointers without provenance ([addr_ptr], MiniRust's [PointerWithoutProvenance]). *)
Section no_provenance_tests.
  Context `{!lrustGS Σ}.

  (** A zero-sized access through a pointer without provenance succeeds: no byte is read or
      written (MiniRust's [check_ptr] for size 0). *)
  Lemma test_zst_no_provenance E :
    ↑naN ⊆ E →
    ⊢ WP Store Na1Ord (MTuple [] 0 1) (#(addr_ptr 8)) (MLit (VTuple [])) ;;
        Load Na1Ord (MTuple [] 0 1) (#(addr_ptr 8)) @ E
      {{ v, ⌜v = MLitV (VTuple [])⌝ }}.
  Proof.
    iIntros (?). iApply (wp_store_load _ _ _ [] with "[]"); [done|apply thin_ptr_aligned_1| | |done|solve_check_value_triv|..].
    - apply mty_wfb_correct. by vm_compute.
    - apply VTuple_wf. constructor.
    - by rewrite heap_mapsto_bytes_nil.
    - by iIntros "!> _".
  Qed.

  (** An integer of the size of a pointer transmuted to a pointer: the pointer without
      provenance at its address. *)
  Lemma test_int_to_ptr E :
    ⊢ WP UnOp (TransmuteOp (MInt usize) (MPtr (PTRaw MKThin))) (MLit (VInt 16)) @ E
      {{ v, ⌜v = MLitV (VPtr (addr_ptr 16))⌝ }}.
  Proof.
    have Hd : decode_ptr (encode_int usize 16) = Some (addr_ptr 16).
    { rewrite /decode_ptr length_encode_int decide_True //.
      have HM : 256 ≤ int_modulus usize.
      { rewrite /int_modulus. rewrite -{1}(Z.pow_1_r 256). apply Z.pow_le_mono_r; [lia|].
        have := PTR_SIZE_pos. simpl. lia. }
      rewrite {1}/encode_int mapM_byte_of_Init; [|apply le_digits_range].
      cbn [mbind option_bind]. rewrite le_value_digits; [|apply Z.mod_pos_bound; lia].
      rewrite Z.mod_small; [|lia]. case_decide; [done|].
      by destruct (le_digits _ _). }
    have Hw : decode_value (MInt usize) (encode_value (MInt usize) (VInt 16)) = Some (VInt 16).
    { rewrite /= decode_encode_int_wrap //; [|apply PTR_SIZE_pos]. rewrite int_wrap_id //.
      have HM : 256 ≤ int_modulus usize.
      { rewrite /int_modulus. rewrite -{1}(Z.pow_1_r 256). apply Z.pow_le_mono_r; [lia|].
        have := PTR_SIZE_pos. simpl. lia. }
      rewrite /int_in_range /=. lia. }
    iStartProof. eapply (tac_wp_pure []); [apply pure_un_op; [rewrite /= decide_True; [by rewrite /decode_pval /= Hd|split; [done|exact Hw]]|done]|done|tc_solve|].
    simpl. iApply wp_value. done.
  Qed.
End no_provenance_tests.

(** Provenance fragments carry their position (MiniRust's [ProvenanceFrag]): bytes of a
    pointer whose fragments are not at their positions (e.g. two bytes of a pointer
    swapped) decode to a pointer without provenance. *)
Lemma test_ptr_provenance_position z b i bs : i ≠ 0%nat → ptr_provenance (Init z (Some (b, i)) :: bs) = None.
Proof. intros Hi. rewrite /ptr_provenance. case_decide as H; [|done]. simpl in H. by injection H. Qed.

Lemma test_encode_ptr_position l i : (i < PTR_SIZE)%nat → l.1 ≠ no_provenance →
  byte_provenance <$> encode_ptr l !! i = Some (Some (l.1, i)).
Proof.
  intros Hi Hl. rewrite -list_lookup_fmap byte_provenance_encode_ptr list_lookup_fmap lookup_seq_lt //=.
  by rewrite /ptr_frag /provenance_of decide_False.
Qed.

(** Function pointers ([design_docs/function-pointers.md]): the function heap. *)
Section fn_ptr_tests.
  Context `{!lrustGS Σ}.

  Definition id_closure : val := RecV BAnon [BNamed "x"] (Var "x").

  (** [*ᶠ (&ᶠ f)] is the closure [f]. *)
  Lemma test_fn_alloc_load E :
    ⊢ WP (let: "p" := &ᶠ (of_val id_closure) in *ᶠ "p") @ E {{ v, ⌜v = id_closure⌝ }}.
  Proof.
    rewrite /id_closure /=. wp_bind (FnAlloc _). iApply wp_fn_alloc; [done|].
    iIntros "!>" (l) "[_ Hf]". wp_let. iApply (wp_fn_load with "Hf"). by iIntros "!> _".
  Qed.

  (** Two allocations of the same closure are different function pointers. *)
  Lemma test_fn_alloc_ne E :
    ⊢ WP (let: "p" := &ᶠ (of_val id_closure) in
          let: "q" := &ᶠ (of_val id_closure) in "p" = "q") @ E
      {{ v, ⌜v = MLitV (VBool false)⌝ }}.
  Proof.
    rewrite /id_closure /=. wp_bind (FnAlloc _). iApply wp_fn_alloc; [done|].
    iIntros "!>" (l1) "[_ #Hf1]". wp_let. wp_bind (FnAlloc _).
    iApply (wp_fn_alloc_ne with "Hf1"). iIntros "!>" (l2) "[[_ %Hne] #Hf2]". wp_let.
    iApply (wp_fn_eq_thin_ptr with "Hf1 Hf2"). iIntros "!>". iPureIntro.
    rewrite bool_decide_false //. intros ->. done.
    Unshelve. all: apply _.
  Qed.
End fn_ptr_tests.

(** [FnLoad] needs the exact pointer of a function allocation (MiniRust's [fn_from_ptr]). *)
Lemma test_fn_load_no_provenance σ a e' σ' efs :
  fns_ok σ → ¬ head_step (FnLoad (MLit (VPtr (addr_ptr a)))) σ [] e' σ' efs.
Proof.
  intros Hok. inversion 1. subst.
  match goal with H : st_fns _ !! _ = Some _ |- _ => by destruct (Hok _ _ _ H) end.
Qed.

Lemma test_fn_load_offset σ l f e' σ' efs :
  σ.(st_fns) !! l.1 = Some (l.2, f) → ¬ head_step (FnLoad (MLit (VPtr (l +ₗ 1)))) σ [] e' σ' efs.
Proof.
  intros Hl. inversion 1. subst. simpl in *.
  match goal with H : st_fns _ !! _ = Some _ |- _ => rewrite Hl in H; injection H; lia end.
Qed.

(** A function block has no bytes: a [Load] of non-zero size through a function pointer is
    stuck. *)
Lemma test_fn_load_bytes σ l f o e' σ' efs :
  fns_ok σ → σ.(st_fns) !! l.1 = Some (l.2, f) →
  ¬ head_step (Load o (MInt i32) (MLit (VPtr l))) σ [] e' σ' efs.
Proof.
  intros Hok Hl. destruct (Hok _ _ _ Hl) as (_ & _ & Hnb & _).
  inversion 1; subst;
    match goal with H : mem_range _ _ _ ?bs, Hlen : length ?bs = _ |- _ =>
      destruct bs as [|b bs]; [done|]; destruct H as [(ls & Hb & _) _] end;
    by rewrite (surjective_pairing l) Hnb in Hb.
Qed.

(** [Abort] (MiniRust's [Abort] intrinsic): a thread at [Abort] is not stuck (it is not UB), and
    the machine stops there: a configuration with a thread at [Abort], in any evaluation
    context, is final, and so is the only configuration of a run from [Abort]. *)
Definition abort_add : expr := BinOp (IntOp IAdd i32) Abort (MLit (VInt 1)).

Lemma test_abort_not_stuck σ : reducible abort_add σ.
Proof.
  do 4 eexists. eapply (Ectx_step [BinOpLCtx (IntOp IAdd i32) (MLit (VInt 1))] Abort Abort);
    [done..|]. apply AbortS.
Qed.

Lemma test_abort_final σ ρ : ¬ machine_step ([MLit unitV; abort_add], σ) ρ.
Proof.
  intros [Hab _]. apply Hab. exists [BinOpLCtx (IntOp IAdd i32) (MLit (VInt 1))].
  set_solver.
Qed.

Lemma test_abort_run σ ρ : rtc machine_step ([Abort], σ) ρ → ρ = ([Abort], σ).
Proof.
  inversion 1 as [|??? [Hab _]]; [done|]. exfalso. apply Hab. exists []. set_solver.
Qed.

Section abort_tests.
  Context `{!lrustGS Σ}.

  (** [Abort] in an evaluation context satisfies every postcondition. *)
  Lemma test_abort_wp E : ⊢ WP abort_add @ E {{ _, False }}.
  Proof. rewrite /abort_add. wp_bind Abort. iApply wp_abort. Qed.
End abort_tests.

(** Vtables ([design_docs/vtables.md]): a vtable is an entry of the function heap, read by the
    operators [SizeOfOp LSDyn], [AlignOfOp LSDyn] and [VtableMethodOp i] (MiniRust's [ComputeSize],
    [ComputeAlign] and [VTableMethodLookup]). *)
Section vtable_tests.
  Context `{!lrustGS Σ}.

  (** The size and the alignment of a new vtable. *)
  Lemma test_vtable_alloc_size_align E :
    ⊢ WP (let: "f" := &ᶠ (of_val id_closure) in
          let: "v" := VtableAlloc 8 4 (MkTuple ["f"]) in
          MkTuple [UnOp (SizeOfOp LSDyn) "v"; UnOp (AlignOfOp LSDyn) "v"]) @ E
      {{ v, ⌜v = MLitV (VTuple [VInt 8; VInt 4])⌝ }}.
  Proof.
    rewrite /id_closure /=. wp_bind (FnAlloc _). iApply wp_fn_alloc; [done|].
    iIntros "!>" (l) "[_ _]". wp_let. wp_bind (VtableAlloc _ _ _).
    eapply (tac_wp_pure [VtableAllocCtx _ _]); [apply (pure_mk_tuple [VPtr l])|done|tc_solve|]. simpl.
    iApply (wp_vtable_alloc _ 8 4 [l]); [by exists 2%nat|by exists 2%nat|done|].
    iIntros "!>" (v) "[_ #Hv]". wp_let.
    wp_bind (UnOp (SizeOfOp LSDyn) _). iApply (wp_vtable_size with "Hv"). iIntros "!> _".
    wp_bind (UnOp (AlignOfOp LSDyn) _). iApply (wp_vtable_align with "Hv"). iIntros "!> _". simpl.
    eapply (tac_wp_pure []); [apply (pure_mk_tuple [VInt 8; VInt 4])|done|tc_solve|].
    simpl. by iApply wp_value.
    Unshelve. all: apply _.
  Qed.

  (** The method of a vtable is the function pointer it was made with: its closure. *)
  Lemma test_vtable_alloc_method E :
    ⊢ WP (let: "f" := &ᶠ (of_val id_closure) in
          let: "v" := VtableAlloc 0 1 (MkTuple ["f"]) in
          *ᶠ (UnOp (VtableMethodOp 0) "v")) @ E {{ v, ⌜v = id_closure⌝ }}.
  Proof.
    rewrite /id_closure /=. wp_bind (FnAlloc _). iApply wp_fn_alloc; [done|].
    iIntros "!>" (l) "[_ Hf]". wp_let. wp_bind (VtableAlloc _ _ _).
    eapply (tac_wp_pure [VtableAllocCtx _ _]); [apply (pure_mk_tuple [VPtr l])|done|tc_solve|]. simpl.
    iApply (wp_vtable_alloc _ 0 1 [l]); [by exists 0%nat|by exists 0%nat|done|].
    iIntros "!>" (v) "[_ Hv]". wp_let.
    wp_bind (UnOp _ _). iApply (wp_vtable_method with "Hv"); [done|]. iIntros "!> _".
    iApply (wp_fn_load with "Hf"). by iIntros "!> _".
    Unshelve. all: apply _.
  Qed.
End vtable_tests.

(** A vtable lookup needs the exact pointer of a vtable (MiniRust's [vtable_from_ptr]). *)
Lemma test_vtable_op_no_provenance σ a e' σ' efs :
  fns_ok σ → ¬ head_step (UnOp (SizeOfOp LSDyn) (MLit (VPtr (addr_ptr a)))) σ [] e' σ' efs.
Proof.
  intros Hok. inversion 1; subst; [done|].
  match goal with H : vtable_op_eval _ _ _ = Some _ |- _ => rename H into Hv end.
  rewrite /= /vtable_lookup in Hv. repeat case_match; try done.
  match goal with Hl : st_fns _ !! _ = Some _ |- _ => by destruct (Hok _ _ _ Hl) end.
Qed.

Lemma test_vtable_op_offset σ l vtable e' σ' efs :
  σ.(st_fns) !! l.1 = Some (l.2, FEVtable vtable) →
  ¬ head_step (UnOp (SizeOfOp LSDyn) (MLit (VPtr (l +ₗ 1)))) σ [] e' σ' efs.
Proof.
  intros Hl. inversion 1; subst; [done|].
  match goal with H : vtable_op_eval _ _ _ = Some _ |- _ => rename H into Hv end.
  rewrite /= /vtable_lookup /= Hl decide_False /= in Hv; [done|lia].
Qed.

(** A vtable is not a function, and a function is not a vtable: [FnLoad] of a vtable pointer
    and [SizeOfOp LSDyn] of a function pointer are stuck. *)
Lemma test_fn_load_vtable σ l vtable e' σ' efs :
  σ.(st_fns) !! l.1 = Some (l.2, FEVtable vtable) → ¬ head_step (FnLoad (MLit (VPtr l))) σ [] e' σ' efs.
Proof. intros Hl. inversion 1; subst. congruence. Qed.

Lemma test_vtable_size_fn σ l f e' σ' efs :
  σ.(st_fns) !! l.1 = Some (l.2, FEFn f) →
  ¬ head_step (UnOp (SizeOfOp LSDyn) (MLit (VPtr l))) σ [] e' σ' efs.
Proof.
  intros Hl. inversion 1; subst; [done|].
  match goal with H : vtable_op_eval _ _ _ = Some _ |- _ => rename H into Hv end.
  by rewrite /= /vtable_lookup Hl in Hv.
Qed.
