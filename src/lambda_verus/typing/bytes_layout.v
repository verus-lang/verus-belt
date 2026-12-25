From lrust.typing Require Export type.
From lrust.prophecy Require Import pbrel.
From guarding Require Import guard.
Set Default Proof Using "Type".

(** * Byte layouts of syntactic types

[syn_bytes x bs]: the bytes [bs] represent the value [x] of the syntactic type [𝔄]: [x]
has a MiniRust value, and [bs] decode to it at [syn_mty 𝔄]. A type's [ty_bytes] is the
[syn_bytes] of its syntactic type ([ty_bytes_syn]), since [ty_mty] and [ty_val] are
determined by the syntactic type. The lemmas below split the bytes of a value along its
layout: the rest of the bytes and the payload of a variant of an enum,
the fields of a struct; and they characterize the bytes of a pointer and of an integer. *)

Implicit Type 𝔄 𝔅: syn_type.

Definition syn_bytes {𝔄} (x: ~~𝔄) (bs: list abyte) : Prop :=
  ∃ v, syn_val x = Some v ∧ decode_value (syn_mty 𝔄) bs = Some v.

Lemma ty_bytes_syn `{!typeG Σ} {𝔄} (ty: type 𝔄) x bs : ty_bytes ty x bs ↔ syn_bytes x bs.
Proof. by rewrite /ty_bytes /syn_bytes -ty_mty_eq -ty_val_eq. Qed.

(** ** Pointers

A pointer has a MiniRust value if its address is valid ([ptr_valid]), and so is its
metadata ([pm_valid] of [typing/type.v]: the length of a slice is in the range of [usize]).
The semantic types of pointers record both ([ty_vvalid]), which gives it
([syn_val_at_thin_ptr_valid] takes any valid range). A
pointer to a sized type is thin: its value is [VPtr l] ([syn_val_at_thin_ptr]). *)
Lemma ptr_val_Some l pm v : ptr_val l pm = Some v ↔ v = ptr_value l pm ∧ ptr_valid l ∧ pm_valid pm.
Proof. rewrite /ptr_val. destruct pm; repeat case_decide; naive_solver. Qed.

(** The MiniRust type of a pointer to [𝔄] is a pointer type of the metadata kind of [𝔄]
    ([at_thin_ptr_pt], [syn_pointee]); its size, alignment, possible bytes and decoding are those
    of [ptr_mty (syn_kind 𝔄)] ([mty_size_erase], [mty_pbytes_erase], [decode_value_erase]). *)
Lemma syn_mty_at_thin_ptr 𝔄 : mty_erase (syn_mty (at_thin_ptrₛ 𝔄)) = ptr_mty (syn_kind 𝔄).
Proof. by rewrite /= pt_kind_at_thin_ptr. Qed.
Lemma syn_mty_uniq_drop 𝔄 : mty_erase (syn_mty (uniq_dropₛ 𝔄)) = ptr_mty (syn_kind 𝔄).
Proof. by rewrite /= ls_kind_pointee -syn_kind_meta. Qed.
Lemma syn_mty_uniq_bor 𝔄 : mty_erase (syn_mty (uniq_borₛ 𝔄)) = ptr_mty (syn_kind 𝔄).
Proof. by rewrite /= ls_kind_pointee -syn_kind_meta. Qed.
Lemma syn_mty_at_thin_ptr_sized 𝔄 `{!Sized 𝔄} : mty_erase (syn_mty (at_thin_ptrₛ 𝔄)) = ptr_mty MKThin.
Proof. by rewrite syn_mty_at_thin_ptr syn_kind_sized. Qed.

Lemma syn_bsize_at_thin_ptr 𝔄 : syn_bsize (at_thin_ptrₛ 𝔄) = mty_size (ptr_mty (syn_kind 𝔄)).
Proof. by rewrite -syn_mty_at_thin_ptr mty_size_erase. Qed.
Lemma syn_bsize_uniq_drop 𝔄 : syn_bsize (uniq_dropₛ 𝔄) = mty_size (ptr_mty (syn_kind 𝔄)).
Proof. by rewrite -syn_mty_uniq_drop mty_size_erase. Qed.
Lemma syn_bsize_uniq_bor 𝔄 : syn_bsize (uniq_borₛ 𝔄) = mty_size (ptr_mty (syn_kind 𝔄)).
Proof. by rewrite -syn_mty_uniq_bor mty_size_erase. Qed.
Lemma syn_pbytes_at_thin_ptr 𝔄 : syn_pbytes (at_thin_ptrₛ 𝔄) = mty_pbytes (ptr_mty (syn_kind 𝔄)).
Proof. by rewrite -syn_mty_at_thin_ptr mty_pbytes_erase. Qed.
Lemma syn_pbytes_uniq_drop 𝔄 : syn_pbytes (uniq_dropₛ 𝔄) = mty_pbytes (ptr_mty (syn_kind 𝔄)).
Proof. by rewrite -syn_mty_uniq_drop mty_pbytes_erase. Qed.
Lemma syn_pbytes_uniq_bor 𝔄 : syn_pbytes (uniq_borₛ 𝔄) = mty_pbytes (ptr_mty (syn_kind 𝔄)).
Proof. by rewrite -syn_mty_uniq_bor mty_pbytes_erase. Qed.

Lemma syn_align_at_thin_ptr 𝔄 : syn_align (at_thin_ptrₛ 𝔄) = PTR_ALIGN.
Proof. rewrite /syn_align -mty_align_erase syn_mty_at_thin_ptr. by destruct (syn_kind 𝔄). Qed.
Lemma syn_align_uniq_bor 𝔄 : syn_align (uniq_borₛ 𝔄) = PTR_ALIGN.
Proof. rewrite /syn_align -mty_align_erase syn_mty_uniq_bor. by destruct (syn_kind 𝔄). Qed.
Lemma syn_align_uniq_drop 𝔄 : syn_align (uniq_dropₛ 𝔄) = PTR_ALIGN.
Proof. rewrite /syn_align -mty_align_erase syn_mty_uniq_drop. by destruct (syn_kind 𝔄). Qed.

Lemma syn_val_at_thin_ptr_gen {𝔄} (x: ~~ (at_thin_ptrₛ 𝔄)) v :
  syn_val x = Some v ↔ v = ptr_value x.1 (syn_pmeta x.2) ∧ ptr_valid x.1 ∧ pm_valid (syn_pmeta x.2).
Proof. apply ptr_val_Some. Qed.

Lemma syn_val_uniq_drop_gen {𝔄} (x: ~~ (uniq_dropₛ 𝔄)) v :
  syn_val x = Some v ↔ v = ptr_value x.1 (syn_pmeta x.2) ∧ ptr_valid x.1 ∧ pm_valid (syn_pmeta x.2).
Proof. apply ptr_val_Some. Qed.

Lemma syn_val_at_thin_ptr {𝔄} `{!Sized 𝔄} (x: ~~ (at_thin_ptrₛ 𝔄)) v :
  syn_val x = Some v ↔ v = VPtr x.1 ∧ ptr_valid x.1.
Proof. rewrite syn_val_at_thin_ptr_gen syn_pmeta_sized //=. naive_solver. Qed.

Lemma syn_val_vtable_ptr (x: ~~ vtable_ptrₛ) v : syn_val x = Some v ↔ v = VPtr x.1 ∧ ptr_valid x.1.
Proof. rewrite /= /ptr_val. case_decide; naive_solver. Qed.

Lemma syn_val_at_thin_ptr_valid {𝔄} `{!Sized 𝔄} (x: ~~ (at_thin_ptrₛ 𝔄)) n :
  ptr_valid_range x.1 n → syn_val x = Some (VPtr x.1).
Proof. intros. apply syn_val_at_thin_ptr. split; [done|]. by eapply ptr_valid_range_valid. Qed.

(** A box has the MiniRust value of the pointer to its pointee (the bytes of the pointee do
    not matter). *)
Lemma syn_val_box_thin_ptr {𝔄} `{!Sized 𝔄} (x: ~~ (boxₛ 𝔄)) v :
  syn_val x = Some v ↔ v = VPtr x.1.1 ∧ ptr_valid x.1.1.
Proof. apply (syn_val_at_thin_ptr (bx_lv x)). Qed.

Lemma syn_val_box_gen {𝔄} (x: ~~ (boxₛ 𝔄)) v :
  syn_val x = Some v ↔ v = ptr_value x.1.1 (syn_pmeta x.2) ∧ ptr_valid x.1.1 ∧ pm_valid (syn_pmeta x.2).
Proof. apply (syn_val_at_thin_ptr_gen (bx_lv x)). Qed.

Lemma syn_val_box_valid {𝔄} `{!Sized 𝔄} (x: ~~ (boxₛ 𝔄)) n :
  ptr_valid_range x.1.1 n → syn_val x = Some (VPtr x.1.1).
Proof. apply (syn_val_at_thin_ptr_valid (bx_lv x)). Qed.

Lemma syn_val_uniq_bor_gen {𝔄} (l: thin_ptr) x ξi d g idx v :
  syn_val (𝔄:=uniq_borₛ 𝔄) (l, x, ξi, d, g, idx) = Some v ↔
    v = ptr_value l (syn_pmeta x) ∧ ptr_valid l ∧ pm_valid (syn_pmeta x).
Proof. apply ptr_val_Some. Qed.

Lemma syn_val_uniq_bor {𝔄} `{!Sized 𝔄} (l: thin_ptr) x ξi d g idx v :
  syn_val (𝔄:=uniq_borₛ 𝔄) (l, x, ξi, d, g, idx) = Some v ↔ v = VPtr l ∧ ptr_valid l.
Proof. rewrite syn_val_uniq_bor_gen syn_pmeta_sized //=. naive_solver. Qed.

Lemma syn_val_uniq_bor_valid {𝔄} `{!Sized 𝔄} (l: thin_ptr) x ξi d g idx n :
  ptr_valid_range l n → syn_val (𝔄:=uniq_borₛ 𝔄) (l, x, ξi, d, g, idx) = Some (VPtr l).
Proof. intros. apply syn_val_uniq_bor. split; [done|]. by eapply ptr_valid_range_valid. Qed.

Lemma syn_val_thin_ptr (l: thin_ptr) v :
  syn_val (𝔄:=thin_ptrₛ) l = Some v ↔ v = VPtr l ∧ ptr_valid l.
Proof. rewrite /=. case_decide; split; naive_solver. Qed.

Lemma syn_val_thin_ptr_valid (l: thin_ptr) n : ptr_valid_range l n → syn_val (𝔄:=thin_ptrₛ) l = Some (VPtr l).
Proof. intros. apply syn_val_thin_ptr. split; [done|]. by eapply ptr_valid_range_valid. Qed.

(** Inverting [H: ty_val x = Some w] for a pointer [x] (of a type of [at_thin_ptrₛ 𝔄],
    [uniq_borₛ 𝔄] or [thin_ptrₛ]): [w = VPtr x.1], with the validity of the pointer as [Hvr].
    Otherwise [simpl in H; simplify_eq]. *)
Ltac inv_ptr_val H :=
  let Hp := fresh "Hvr" in
  first [ apply syn_val_at_thin_ptr in H as [H Hp]; simpl in H, Hp
        | apply syn_val_box_thin_ptr in H as [H Hp]; simpl in H, Hp
        | apply syn_val_uniq_bor in H as [H Hp]
        | apply syn_val_thin_ptr in H as [H Hp]
        | simpl in H ]; simplify_eq.

(** A sub-range of a valid range is valid. *)
Lemma ptr_valid_range_shift l n (o m : nat) :
  ptr_valid_range l n → (o + m ≤ n)%nat → ptr_valid_range (l +ₗ o) m.
Proof. apply ptr_valid_range_sub. Qed.

(** ** Integers *)

(** The bytes of a pointer. *)
Definition ptr_bytes (l: thin_ptr) (bs: list abyte) : Prop := decode_value (ptr_mty MKThin) bs = Some (VPtr l).

(** The bytes of a pointer to [l] with the metadata [pm]: a thin pointer ([ptr_bytes]) or a
    wide pointer (MiniRust's wide pointer of a slice: the address and the length; of a trait
    object: the address and the vtable pointer). They are those of a pointer to a value of metadata [pm] ([syn_bytes_uniq_bor_gen],
    [syn_bytes_at_thin_ptr_gen]). *)
Definition ptr_vbytes (l: thin_ptr) (pm: ptr_meta) (bs: list abyte) : Prop :=
  decode_value (ptr_mty (pm_kind pm)) bs = Some (ptr_value l pm).

Lemma ptr_vbytes_length l pm bs : ptr_vbytes l pm bs → length bs = mty_size (ptr_mty (pm_kind pm)).
Proof. intros H. by apply decode_value_length in H. Qed.

Lemma ptr_vbytes_valid l pm bs : ptr_vbytes l pm bs → ptr_valid l ∧ pm_valid pm.
Proof.
  intros H. apply decode_value_wf in H; [|apply ptr_mty_wf].
  destruct pm as [|n|vtable m]; simpl in H; inversion H; subst; done.
Qed.

Lemma syn_bytes_uniq_bor_gen {𝔄} (l: thin_ptr) x ξi d g idx bs :
  syn_bytes (𝔄:=uniq_borₛ 𝔄) (l, x, ξi, d, g, idx) bs ↔ ptr_vbytes l (syn_pmeta x) bs.
Proof.
  rewrite /syn_bytes syn_decode_uniq_bor. split.
  - intros (v & Hv & Hd). apply syn_val_uniq_bor_gen in Hv as (-> & _ & _).
    by rewrite /ptr_vbytes syn_kind_pmeta.
  - intros Hb. have [??] := ptr_vbytes_valid _ _ _ Hb. exists (ptr_value l (syn_pmeta x)).
    split; [by apply syn_val_uniq_bor_gen|]. move: Hb. by rewrite /ptr_vbytes syn_kind_pmeta.
Qed.

Lemma syn_bytes_at_thin_ptr_gen {𝔄} (x: ~~ (at_thin_ptrₛ 𝔄)) bs :
  syn_bytes x bs ↔ ptr_vbytes x.1 (syn_pmeta x.2) bs.
Proof.
  rewrite /syn_bytes syn_decode_at_thin_ptr. split.
  - intros (v & Hv & Hd). apply syn_val_at_thin_ptr_gen in Hv as (-> & _ & _).
    by rewrite /ptr_vbytes syn_kind_pmeta.
  - intros Hb. have [??] := ptr_vbytes_valid _ _ _ Hb. exists (ptr_value x.1 (syn_pmeta x.2)).
    split; [by apply syn_val_at_thin_ptr_gen|]. move: Hb. by rewrite /ptr_vbytes syn_kind_pmeta.
Qed.

Lemma syn_mty_box 𝔄 : mty_erase (syn_mty (boxₛ 𝔄)) = ptr_mty (syn_kind 𝔄).
Proof. by rewrite /= ls_kind_pointee -syn_kind_meta. Qed.
Lemma syn_mty_box_sized 𝔄 `{!Sized 𝔄} : mty_erase (syn_mty (boxₛ 𝔄)) = ptr_mty MKThin.
Proof. rewrite (syn_mty_box 𝔄). by rewrite syn_kind_sized. Qed.
Lemma syn_bsize_box 𝔄 : syn_bsize (boxₛ 𝔄) = mty_size (ptr_mty (syn_kind 𝔄)).
Proof. by rewrite -syn_mty_box mty_size_erase. Qed.
Lemma syn_pbytes_box 𝔄 : syn_pbytes (boxₛ 𝔄) = mty_pbytes (ptr_mty (syn_kind 𝔄)).
Proof. by rewrite -syn_mty_box mty_pbytes_erase. Qed.
Lemma syn_align_box 𝔄 : syn_align (boxₛ 𝔄) = PTR_ALIGN.
Proof. done. Qed.
Lemma syn_bytes_box_gen {𝔄} (x: ~~ (boxₛ 𝔄)) bs :
  syn_bytes x bs ↔ ptr_vbytes (bx_thin_ptr x) (syn_pmeta (bx_val x)) bs.
Proof.
  move: (syn_bytes_at_thin_ptr_gen (bx_lv x) bs).
  rewrite /syn_bytes syn_decode_box syn_decode_at_thin_ptr. move=> H; exact H.
Qed.

(** ** Enums: the payload of the variant at its offset, and the rest of the bytes (the
    taggers and the padding), from which the discriminator reads the variant. The layout
    of [enumₛ EL 𝔄l] is [enum_ly EL 𝔄l] ([EL] if it is well formed, [typing/lstate.v]). *)
Definition enum_vars (EL: enum_layout) (𝔄l: syn_typel) : list (mty * nat * tagger) :=
  zip_with (λ m v, (m, v.1, v.2)) (syn_mty <$> 𝔄l) (enum_ly EL 𝔄l).(el_vars).
Definition enum_size (EL: enum_layout) (𝔄l: syn_typel) : nat := (enum_ly EL 𝔄l).(el_size).
Definition enum_discr (EL: enum_layout) (𝔄l: syn_typel) : discr := (enum_ly EL 𝔄l).(el_discr).
(** The offset of the payload of variant [i]. *)
Definition enum_offset (EL: enum_layout) (𝔄l: syn_typel) (i: nat) : nat :=
  default 0%nat (fst <$> (enum_ly EL 𝔄l).(el_vars) !! i).
Global Arguments enum_offset : simpl never.

Lemma syn_mty_enum EL 𝔄l :
  syn_mty (enumₛ EL 𝔄l) =
    MEnum (enum_vars EL 𝔄l) (enum_discr EL 𝔄l) (enum_size EL 𝔄l) (enum_ly EL 𝔄l).(el_align).
Proof. done. Qed.

Lemma syn_bsize_enum EL 𝔄l : syn_bsize (enumₛ EL 𝔄l) = enum_size EL 𝔄l.
Proof. done. Qed.

Lemma enum_vars_lookup EL 𝔄l (i: fin (length 𝔄l)) :
  ∃ tg, enum_vars EL 𝔄l !! fin_to_nat i = Some (syn_mty (𝔄l !!ₗ i), enum_offset EL 𝔄l i, tg).
Proof.
  have Hlen := length_enum_lay EL (syn_mty <$> 𝔄l) (syn_pbytes <$> 𝔄l) (syn_mty_wf_list 𝔄l).
  destruct (lookup_lt_is_Some_2 (enum_ly EL 𝔄l).(el_vars) i) as [[o tg] Hv].
  { rewrite /enum_ly Hlen length_fmap. apply fin_to_nat_lt. }
  exists tg. rewrite /enum_vars /enum_offset lookup_zip_with list_lookup_fmap llookup_lookup /= Hv //.
Qed.

(** The payloads with their possible bytes, at their offsets. *)
Lemma el_vars_pb_lookup EL 𝔄l (i: fin (length 𝔄l)) :
  ∃ tg, el_vars_pb (enum_ly EL 𝔄l) (syn_pbytes <$> 𝔄l) !! fin_to_nat i =
    Some (syn_pbytes (𝔄l !!ₗ i), enum_offset EL 𝔄l i, tg).
Proof.
  have Hlen := length_enum_lay EL (syn_mty <$> 𝔄l) (syn_pbytes <$> 𝔄l) (syn_mty_wf_list 𝔄l).
  destruct (lookup_lt_is_Some_2 (enum_ly EL 𝔄l).(el_vars) i) as [[o tg] Hv].
  { rewrite /enum_ly Hlen length_fmap. apply fin_to_nat_lt. }
  exists tg. rewrite /el_vars_pb /enum_offset lookup_zip_with list_lookup_fmap llookup_lookup /= Hv //.
Qed.

(** The layout of an enum is valid for the possible bytes of its payloads ([discr_valid]):
    a read of the discriminator that meets a payload is at a valid read of its possible
    bytes, and so meets no cell (see [design_docs/minirust-layout.md], §L4.5, and
    [design_docs/layout-meta-and-slices.md], §1.4): the discriminator reads plain bytes
    ([discr_valid_payload]). *)
Lemma enum_ly_valid EL 𝔄l : discr_valid (enum_ly EL 𝔄l) (syn_pbytes <$> 𝔄l).
Proof. apply enum_lay_valid. by rewrite !length_fmap. Qed.

Lemma enum_layout_ok_syn EL 𝔄l :
  enum_layout_ok (enum_vars EL 𝔄l) (enum_discr EL 𝔄l) (enum_size EL 𝔄l).
Proof. have := syn_mty_wf (enumₛ EL 𝔄l). rewrite syn_mty_enum. by intros [? _]%mty_wf_enum_inv. Qed.

Lemma syn_align_enum EL 𝔄l : syn_align (enumₛ EL 𝔄l) = (enum_ly EL 𝔄l).(el_align).
Proof. done. Qed.

Lemma enum_align_ok_syn EL 𝔄l :
  enum_align_ok (enum_vars EL 𝔄l) (enum_discr EL 𝔄l) (enum_size EL 𝔄l) (enum_ly EL 𝔄l).(el_align).
Proof.
  have := syn_mty_wf (enumₛ EL 𝔄l). rewrite syn_mty_enum. by intros (_ & _ & ?)%mty_wf_enum_inv.
Qed.

(** The payload of a variant is at a multiple of its alignment, which divides that of the
    enum: the payload of an aligned enum is aligned. *)
Lemma enum_offset_aligned EL 𝔄l (i: fin (length 𝔄l)) :
  Nat.divide (syn_align (𝔄l !!ₗ i)) (enum_offset EL 𝔄l i) ∧
  Nat.divide (syn_align (𝔄l !!ₗ i)) (syn_align (enumₛ EL 𝔄l)).
Proof.
  destruct (enum_vars_lookup EL 𝔄l i) as [tg Hv].
  destruct (enum_align_ok_syn EL 𝔄l) as (_ & _ & Hp & _).
  by destruct (Forall_lookup_1 _ _ _ _ Hp Hv) as (? & ? & _).
Qed.

Lemma thin_ptr_aligned_enum_payload EL 𝔄l (i: fin (length 𝔄l)) l :
  thin_ptr_aligned l (syn_align (enumₛ EL 𝔄l)) →
  thin_ptr_aligned (l +ₗ enum_offset EL 𝔄l i) (syn_align (𝔄l !!ₗ i)).
Proof. intros. destruct (enum_offset_aligned EL 𝔄l i). by eapply thin_ptr_aligned_field. Qed.

Lemma enum_offset_bound EL 𝔄l (i: fin (length 𝔄l)) :
  (enum_offset EL 𝔄l i + syn_bsize (𝔄l !!ₗ i) ≤ enum_size EL 𝔄l)%nat.
Proof.
  destruct (enum_vars_lookup EL 𝔄l i) as [tg Hv]. destruct (enum_layout_ok_syn EL 𝔄l) as [Hb _].
  by destruct (Forall_lookup_1 _ _ _ _ Hb Hv).
Qed.

Lemma list_slice_app_le {A} offset k (l1 l2: list A) :
  (offset + k ≤ length l1)%nat → list_slice offset k (l1 ++ l2) = list_slice offset k l1.
Proof.
  intros. rewrite /list_slice drop_app_le; [|lia]. rewrite take_app_le; [done|].
  rewrite length_drop. lia.
Qed.

Lemma list_slice_app_ge {A} offset k (l1 l2: list A) :
  (length l1 ≤ offset)%nat → list_slice offset k (l1 ++ l2) = list_slice (offset - length l1) k l2.
Proof. intros. by rewrite /list_slice drop_app_ge. Qed.

(** A read in the payload. *)
Lemma bytes_reader_payload (b1 pb b2: list abyte) offset it :
  (length b1 ≤ offset)%nat → (offset - length b1 + int_size it ≤ length pb)%nat →
  bytes_reader (b1 ++ pb ++ b2) offset it = bytes_reader pb (offset - length b1) it.
Proof.
  intros ??. rewrite /bytes_reader list_slice_app_ge // list_slice_app_le //.
Qed.

(** The reads of the discriminator at the valid reads of the payload of variant [i] give
    integers in their ranges, wherever they are defined on the bytes [bs]
    ([enum_reads_valid]), and they are defined ([enum_reads_def]). *)
Definition enum_reads_valid EL 𝔄l (i: fin (length 𝔄l)) (bs: list abyte) : Prop :=
  ∀ offset it lo hi z, (offset, it) ∈ discr_reads (enum_discr EL 𝔄l) → (enum_offset EL 𝔄l i ≤ offset)%nat →
    pb_read (syn_pbytes (𝔄l !!ₗ i)) (offset - enum_offset EL 𝔄l i) it = Some (lo, hi) →
    bytes_reader bs offset it = Some z → (lo ≤ z < hi)%Z.
Definition enum_reads_def EL 𝔄l (i: fin (length 𝔄l)) (bs: list abyte) : Prop :=
  ∀ offset it lo hi, (offset, it) ∈ discr_reads (enum_discr EL 𝔄l) → (enum_offset EL 𝔄l i ≤ offset)%nat →
    pb_read (syn_pbytes (𝔄l !!ₗ i)) (offset - enum_offset EL 𝔄l i) it = Some (lo, hi) →
    ∃ z, bytes_reader bs offset it = Some z ∧ (lo ≤ z < hi)%Z.

(** The rest of the bytes of variant [i]: the bytes [b1] before the payload and [b2] after
    it, from which, with some payload valid at the reads of the discriminator, the
    discriminator reads [i]. Then it reads [i] with any payload that is valid there
    ([enum_rest_discr]: the discriminator is uniform, [discr_uniform]). *)
Definition enum_rest_ok EL 𝔄l (i: fin (length 𝔄l)) (b1 b2: list abyte) : Prop :=
  length b1 = enum_offset EL 𝔄l i ∧
  (length b1 + syn_bsize (𝔄l !!ₗ i) + length b2 = enum_size EL 𝔄l)%nat ∧
  ∃ pb, length pb = syn_bsize (𝔄l !!ₗ i) ∧ enum_reads_valid EL 𝔄l i (b1 ++ pb ++ b2) ∧
    decode_discr (enum_discr EL 𝔄l) (b1 ++ pb ++ b2) = Some (Z.of_nat i).

Lemma enum_rest_discr EL 𝔄l (i: fin (length 𝔄l)) b1 b2 pb :
  enum_rest_ok EL 𝔄l i b1 b2 → length pb = syn_bsize (𝔄l !!ₗ i) →
  enum_reads_def EL 𝔄l i (b1 ++ pb ++ b2) →
  decode_discr (enum_discr EL 𝔄l) (b1 ++ pb ++ b2) = Some (Z.of_nat i).
Proof.
  intros (H1 & H2 & pb0 & Hl0 & Hv0 & Hd0) Hl Hdef.
  destruct (el_vars_pb_lookup EL 𝔄l i) as [tg Hv]. destruct (enum_ly_valid EL 𝔄l) as [Hu _].
  eapply (decode_discr_payload_pb _ _ _ _ _ _ _ _ _ _ Hu Hv); [| |exact Hd0].
  - intros j Hj. rewrite syn_pbytes_size in Hj. destruct (decide (j < length b1)%nat).
    + by rewrite !lookup_app_l.
    + rewrite (lookup_app_r b1 (pb0 ++ b2)); [|lia]. rewrite (lookup_app_r b1 (pb ++ b2)); [|lia].
      rewrite (lookup_app_r pb0); [|lia]. rewrite (lookup_app_r pb); [|lia]. by rewrite Hl0 Hl.
  - intros offset it lo hi z Hr Ho Hvr Hz. split; [by eapply Hv0|]. by apply Hdef.
Qed.

(** ** Bytes valid at the reads of a description

    [pb_reads_ok p bs]: at every valid read of [p] ([pb_read]), the bytes [bs] give an integer
    in its range. The bytes of a value have this property for the possible bytes of its type
    ([pb_reads_ok_decode]); a payload with this property lets the discriminator of an enum
    read the variant ([enum_reads_def_payload]). It composes along tuples
    ([pb_reads_ok_tuple]) and holds for any bytes of a description without valid reads (enums,
    unions, cells, padding). *)
Definition pb_reads_ok (p: pbytes) (bs: list abyte) : Prop :=
  ∀ offset it lo hi, pb_read p offset it = Some (lo, hi) →
    ∃ z, bytes_reader bs offset it = Some z ∧ (lo ≤ z < hi)%Z.

Lemma pb_reads_ok_sem p bs : pb_sem p bs → pb_reads_ok p bs.
Proof. intros Hs offset it lo hi Hr. by eapply pb_read_sound. Qed.

Lemma pb_reads_ok_le p p' bs : pb_read_le p p' → pb_reads_ok p' bs → pb_reads_ok p bs.
Proof. intros Hle Hok offset it lo hi Hr. by apply Hok, Hle. Qed.

(** The bytes of a value of [syn_mty 𝔄]. *)
Lemma pb_reads_ok_decode 𝔄 bs v :
  decode_value (syn_mty 𝔄) bs = Some v → pb_reads_ok (syn_pbytes 𝔄) bs.
Proof.
  intros Hd. eapply pb_reads_ok_le; [apply syn_pbytes_le_mty|].
  apply pb_reads_ok_sem. by eapply mty_pbytes_sound.
Qed.

Lemma bytes_reader_length bs offset it z :
  bytes_reader bs offset it = Some z → (0 < int_size it)%nat →
  (offset + int_size it ≤ length bs)%nat.
Proof.
  rewrite /bytes_reader /decode_int. case_decide as Hl; [|done]. intros _ Hpos.
  rewrite /list_slice length_take length_drop in Hl. lia.
Qed.

(** The fields of a tuple. *)
Lemma pb_reads_ok_tuple fs sz bs :
  Forall (λ f, pb_reads_ok f.2 (list_slice f.1 (pb_size f.2) bs)) fs →
  pb_reads_ok (PBTuple fs sz) bs.
Proof.
  intros Hfs offset it lo hi (k & o & f & Hk & Hin & Hr)%pb_read_tuple.
  destruct (Forall_lookup_1 _ _ _ _ Hfs Hk _ _ _ _ Hr) as (z & Hz & Hlo). simpl in Hz.
  exists z. split; [|done]. rewrite /bytes_reader list_slice_slice' in Hz; [|lia].
  by rewrite /bytes_reader (_ : (o + (offset - o) = offset)%nat) in Hz; [|lia].
Qed.

(** A payload valid at its reads, in the bytes of an enum: the reads of the discriminator
    in the payload are defined. *)
Lemma enum_reads_def_payload EL 𝔄l (i: fin (length 𝔄l)) b1 pb b2 :
  length b1 = enum_offset EL 𝔄l i → pb_reads_ok (syn_pbytes (𝔄l !!ₗ i)) pb →
  enum_reads_def EL 𝔄l i (b1 ++ pb ++ b2).
Proof.
  intros Hb1 Hok offset it lo hi _ Hoffset Hr.
  destruct (Hok _ _ _ _ Hr) as (z & Hz & Hlo). exists z. split; [|done].
  have Hpos := pb_read_pos _ _ _ _ Hr.
  have Hlen := bytes_reader_length _ _ _ _ Hz Hpos.
  rewrite bytes_reader_payload; [|lia|lia]. by rewrite Hb1.
Qed.

(** ** Reading the discriminant of an enum ([GetDiscr]) from its (fancy) bytes: the reads
    of the discriminator are on plain bytes. *)

(** Some reader gives [i]. *)
Lemma enum_discr_reader EL 𝔄l (i: fin (length 𝔄l)) :
  ∃ rd, discr_eval rd (enum_discr EL 𝔄l) = Some (Z.of_nat (fin_to_nat i)).
Proof.
  destruct (enum_vars_lookup EL 𝔄l i) as [tg Hv]. destruct (enum_layout_ok_syn EL 𝔄l) as (_ & _ & Hok).
  have Hd := discr_ok_lookup _ _ _ _ _ _ Hok Hv.
  exists (λ offset it,
    fst <$> variant_reader_pb (mty_pbytes (syn_mty (𝔄l !!ₗ i)), enum_offset EL 𝔄l i, tg) offset it).
  eapply discr_eval_r_sound; [|exact Hd]. intros offset it lo hi Hr. exists lo. rewrite Hr /=.
  split; [done|]. split; [lia|]. move: Hr. rewrite /variant_reader_pb.
  destruct (tagger_reader _ _ _); [intros [= <- <-]; lia|]. case_decide; [|done].
  by intros ?%mty_vread_nonempty.
Qed.

Lemma fbs_slice_plain (fbs: list (positive + abyte)) offset n :
  (offset + n ≤ length fbs)%nat →
  (∀ j fb, (offset ≤ j < offset + n)%nat → fbs !! j = Some fb → is_plain fb) →
  list_slice offset n fbs = inr <$> list_slice offset n (fb_erase <$> fbs).
Proof.
  intros Hlen Hpl. apply list_eq. intros j. rewrite list_lookup_fmap !lookup_list_slice.
  case_decide; [|done]. rewrite list_lookup_fmap.
  destruct (fbs !! (offset + j)%nat) as [fb|] eqn:Hfb; simpl; [|done].
  destruct (Hpl (offset + j)%nat fb) as [b ->]; [lia|done|done].
Qed.

Section get_discr_enum.
  Context `{!typeG Σ}.

  (** A read of a discriminator whose reads are on plain bytes. *)
  Lemma gfbytes_read_acc l fbs offset it z :
    bytes_reader (fb_erase <$> fbs) offset it = Some z →
    gfbytes l fbs -∗ ∃ bs, ⌜decode_value (MInt it) bs = Some (VInt z)⌝ ∗ (l +ₗ offset) ↦b bs ∗
      ((l +ₗ offset) ↦b bs -∗ gfbytes l fbs).
  Proof.
    iIntros (Hz) "H". have Hpl := bytes_reader_erase_plain _ _ _ _ Hz.
    destruct (decide (int_size it = 0%nat)) as [H0|H0].
    { (* an empty read *) iExists []. rewrite heap_mapsto_bytes_nil. iSplit; [|by iFrame].
      iPureIntro. move: Hz. rewrite /bytes_reader H0 /list_slice /= => -> //. }
    have Hlen : (offset + int_size it ≤ length fbs)%nat.
    { destruct (Hpl (offset + int_size it - 1)%nat) as [b Hb]; [lia|].
      apply lookup_lt_Some in Hb. lia. }
    have Hsl : list_slice offset (int_size it) fbs =
      inr <$> list_slice offset (int_size it) (fb_erase <$> fbs).
    { apply fbs_slice_plain; [done|]. intros j fb Hj Hfb. destruct (Hpl j Hj) as [b Hb].
      rewrite Hfb in Hb. injection Hb as ->. by eexists. }
    iDestruct (gfbytes_slice l fbs offset (int_size it) with "H") as "(H1 & H2 & H3)"; [done|].
    rewrite Hsl gfbytes_bytes. iExists _. iFrame "H2". iSplit; [iPureIntro; rewrite /bytes_reader in Hz; by rewrite /= Hz|].
    iIntros "H2". iApply (gfbytes_slice l fbs offset (int_size it)); [done|]. iFrame "H1 H3".
    by rewrite Hsl gfbytes_bytes.
  Qed.

  (** A read of positive size: the bytes are not empty, so they give the allocation witness. *)
  Lemma gfbytes_read_wit l fbs offset it z :
    (0 < int_size it)%nat → bytes_reader (fb_erase <$> fbs) offset it = Some z →
    gfbytes l fbs ⊢ gfbytes l fbs ∗ thin_ptr_in_alloc l.
  Proof.
    intros Hp Hz. apply gfbytes_in_alloc. intros ->.
    destruct (bytes_reader_erase_plain _ _ _ _ Hz offset) as [b Hb]; [lia|].
    by rewrite lookup_nil in Hb.
  Qed.

  (** Owned fancy bytes of an enum. *)
  Lemma wp_get_discr_fbytes E EL 𝔄l l fbs t Φ :
    thin_ptr_aligned l (syn_align (enumₛ EL 𝔄l)) →
    decode_discr (enum_discr EL 𝔄l) (fb_erase <$> fbs) = Some t →
    gfbytes l fbs -∗ (gfbytes l fbs -∗ Φ (MLitV (VInt t))) -∗
    WP GetDiscr (syn_mty (enumₛ EL 𝔄l)) (MLit (VPtr l)) @ E {{ Φ }}.
  Proof.
    iIntros (Hal Hd) "H HΦ". have Hwf := syn_mty_wf (enumₛ EL 𝔄l). rewrite syn_mty_enum in Hwf |- *.
    rewrite syn_align_enum in Hal.
    iApply (wp_get_discr_gen _ _ _ _ _ _ (bytes_reader (fb_erase <$> fbs))
      (λ offset it, thin_ptr_aligned (l +ₗ offset) (mty_align (MInt it)) ∧ (0 < int_size it)%nat)
      (λ _, gfbytes l fbs) _ (discr_depth _) with "[] H [HΦ]");
      [done|exact Hd|done| | |by iIntros (k)].
    { intros offset it Hr. split; [by apply (discr_aligned_enum _ _ _ _ _ Hwf Hal)|].
      by eapply discr_reads_pos_enum. }
    iIntros "!>" (offset it z k [Hoffset Hpos] Hz) "H".
    iDestruct (gfbytes_read_wit with "H") as "[H #Hw]"; [done|done|].
    iDestruct (gfbytes_read_acc with "H") as (bs) "(%Hbs & Hbs & Cl)"; [done|].
    iApply (wp_load_na_inb with "[$Hw $Hbs]"); [done|done| |solve_check_value_triv|].
    { intros ->. apply decode_value_length in Hbs. simpl in Hbs. lia. }
    iIntros "!> Hbs". iSplit; [done|]. by iApply "Cl".
  Qed.

  (** Through a guard of the fancy bytes [fbs] of an enum, fixed outside the guard (below a
      shared reference): the discriminator may read any number of times, each read opening
      the guard anew (with the credits of a time receipt), and reads the plain bytes of
      [fbs]. After the step of [GetDiscr]. *)
  Lemma wp_discr_expr_fbytes_frozen E EL 𝔄l (i: fin (length 𝔄l)) l G P fbs (φ: Prop) dg n Φ :
    ↑advN ∪ ↑timeN ⊆ E → ↑naN ⊆ E ∖ ↑advN → (2 * dg ≤ advance_credits n)%nat →
    (φ → thin_ptr_aligned l (syn_align (enumₛ EL 𝔄l))) →
    (φ → decode_discr (enum_discr EL 𝔄l) (fb_erase <$> fbs) = Some (Z.of_nat (fin_to_nat i))) →
    time_ctx -∗ ⧖n -∗ (G &&{↑naN; dg}&&> P) -∗
    □ (P -∗ ⌜φ⌝ ∗ gfbytes l fbs ∗ (gfbytes l fbs -∗ P)) -∗
    G -∗ (G -∗ Φ (MLitV (VInt (Z.of_nat (fin_to_nat i))))) -∗
    WP discr_expr (enum_discr EL 𝔄l) l @ E {{ Φ }}.
  Proof.
    iIntros (??? Hal Hd) "#TIME #⧖ #Guard #HP G HΦ".
    iApply (wp_discr_expr_frozen _ _ _ G P (bytes_reader (fb_erase <$> fbs)) φ
      with "TIME ⧖ Guard [] G HΦ"); [done|done|done| | |apply enum_discr_reader|done|].
    { intros Hφ. have Hwf := syn_mty_wf (enumₛ EL 𝔄l). rewrite syn_mty_enum in Hwf.
      have := Hal Hφ. rewrite syn_align_enum. by eapply discr_aligned_enum. }
    { have Hwf := syn_mty_wf (enumₛ EL 𝔄l). rewrite syn_mty_enum in Hwf.
      by eapply discr_reads_pos_enum. }
    iIntros "!> HPx". iDestruct ("HP" with "HPx") as (Hφ) "[H Cl]". iSplit; [done|].
    iIntros (offset it z Hp Hz). iDestruct (gfbytes_read_wit with "H") as "[H $]"; [done|done|].
    iDestruct (gfbytes_read_acc with "H") as (bs) "(% & Hbs & Cl')";
      [done|]. iExists bs. iFrame "Hbs". iSplit; [done|]. iIntros "Hbs". iApply "Cl".
    by iApply "Cl'".
  Qed.
End get_discr_enum.

(** * Fancy bytes (see [design_docs/pcell-multibyte-cells.md])

[syn_fbytes R x fbs]: the fancy bytes [fbs] (each a byte-cell or an abstract byte)
represent the value [x], with the static registry [R]: they have the size of [𝔄], and
represent the fancy value of [x] ([syn_fval x], where a cell [pcellₛ lm] is its group) at
[syn_mty 𝔄] ([frepr]). For a value with a MiniRust value ([syn_val x = Some v]), and so
for every value of a type without cells ([syn_nocell 𝔄]), these are the plain bytes of
[syn_bytes] ([syn_fbytes_val], [syn_fbytes_nocell]). The lemmas below split fancy bytes
along the layout, as those above do for plain bytes: structs ([syn_fbytes_struct]) and
enums ([syn_fbytes_enum]; the rest of the bytes is plain). *)

(** ** Representations at the MiniRust types of tuples and enums *)
Section frepr_layout.
  Implicit Types (fbs : list (positive + AbstractByte)) (R : gmap positive (mty * list positive)).

  Lemma plain_fbytes fbs :
    (∀ i fb, fbs !! i = Some fb → is_plain fb) → ∃ bs, fbs = inr <$> bs.
  Proof.
    induction fbs as [|fb fbs IH]; intros Hpl; [by exists []|].
    destruct (Hpl 0%nat fb) as [b ->]; [done|]. destruct IH as [bs ->].
    { intros i fb' ?. by apply (Hpl (S i)). }
    by exists (b :: bs).
  Qed.

  Lemma frepr_tuple_iff R fs sz al fbs fvs :
    frepr R (MTuple fs sz al) fbs (FVTuple fvs) ↔
    length fbs = sz ∧ length fvs = length fs ∧
    (∀ k f fv, fs !! k = Some f → fvs !! k = Some fv →
       frepr R f.2 (list_slice f.1 (mty_size f.2) fbs) fv) ∧
    (∀ i fb, fbs !! i = Some fb → ¬ in_field fs i → is_plain fb).
  Proof.
    split.
    - intros Hrep. destruct (frepr_tuple_inv _ _ _ _ _ _ Hrep) as (? & ? & ?).
      split_and!; [done|done| |done]. intros. by eapply frepr_field.
    - intros (? & ? & ? & ?). by apply frepr_tuple.
  Qed.

  Lemma frepr_enum_iff R vars dc sz al fbs t d :
    frepr R (MEnum vars dc sz al) fbs (FVVariant t d) ↔
    length fbs = sz ∧ decode_discr dc (fb_erase <$> fbs) = Some t ∧
    (0 ≤ t)%Z ∧ reads_plain dc fbs ∧ ∃ vm o tg, vars !! Z.to_nat t = Some (vm, o, tg) ∧
      frepr R vm (list_slice o (mty_size vm) fbs) d ∧
      (∀ i fb, fbs !! i = Some fb → ¬ (o ≤ i < o + mty_size vm)%nat → is_plain fb).
  Proof.
    split.
    - intros Hrep. destruct (frepr_enum_inv _ _ _ _ _ _ _ _ Hrep)
        as (? & ? & ? & ? & vm & o & tg & Hvm & ?).
      split_and!; [done|done|done|done|]. exists vm, o, tg. split_and!; [done| |done].
      by eapply frepr_payload.
    - intros (? & ? & ? & ? & vm & o & tg & ? & ? & ?). by eapply frepr_enum.
  Qed.


End frepr_layout.

(** ** Fancy values of syntactic types *)

Lemma syn_fval_pinj {EL 𝔄l} (i: fin (length 𝔄l)) (y: ~~(𝔄l !!ₗ i)) :
  syn_fval (𝔄:=enumₛ EL 𝔄l) (pinj i y) = FVVariant (Z.of_nat (fin_to_nat i)) <$> syn_fval y.
Proof. by rewrite /= psum_map1_pinj to_xsum_pinj. Qed.

(** ** Fancy bytes of syntactic types ([syn_fbytes], [prophecy/syn_type.v]) *)

Lemma ty_fbytes_syn `{!typeG Σ} {𝔄} (ty: type 𝔄) R x fbs :
  ty_fbytes R ty x fbs ↔ syn_fbytes R x fbs.
Proof. rewrite /ty_fbytes /syn_fbytes ty_bsize_eq -ty_mty_eq. by setoid_rewrite <-ty_fval_eq. Qed.

(** The discriminator reads the variant from the fancy bytes of an enum. *)
Lemma ty_fbytes_discr `{!typeG Σ} {EL 𝔄l} (ty: type (enumₛ EL 𝔄l)) R (i: fin (length 𝔄l)) y fbs :
  ty_fbytes R ty (pinj i y) fbs →
  decode_discr (enum_discr EL 𝔄l) (fb_erase <$> fbs) = Some (Z.of_nat (fin_to_nat i)).
Proof.
  rewrite ty_fbytes_syn. intros (_ & fv & Hfv & Hrep).
  rewrite syn_fval_pinj in Hfv. apply fmap_Some in Hfv as (fy & _ & ->).
  rewrite syn_mty_enum in Hrep. by apply frepr_enum_iff in Hrep as (_ & ? & _).
Qed.

Lemma syn_fbytes_length {𝔄} R (x: ~~𝔄) fbs : syn_fbytes R x fbs → length fbs = syn_bsize 𝔄.
Proof. by intros [? _]. Qed.

(** Plain bytes are fancy bytes. *)
Lemma syn_fbytes_bytes {𝔄} R (x: ~~𝔄) bs : syn_bytes x bs → syn_fbytes R x (inr <$> bs).
Proof.
  intros (v & Hv & Hd). split; [rewrite length_fmap; by eapply decode_value_length|].
  exists (fv_lift v). split; [by apply syn_fval_val|]. by apply frepr_plain.
Qed.

(** The reduction lemmas: the fancy bytes of a value with a MiniRust value, or of a value of
    a type without cells, are plain bytes. *)
Lemma syn_fbytes_val {𝔄} R (x: ~~𝔄) fbs v :
  syn_val x = Some v → syn_fbytes R x fbs ↔ ∃ bs, fbs = inr <$> bs ∧ syn_bytes x bs.
Proof.
  intros Hv. split.
  - intros (_ & fv & Hfv & Hrep). rewrite (syn_fval_val _ _ Hv) in Hfv. injection Hfv as <-.
    destruct (frepr_lift _ _ _ _ Hrep) as (bs & -> & Hd). exists bs. split; [done|].
    by exists v.
  - intros (bs & -> & Hbs). by apply syn_fbytes_bytes.
Qed.

Lemma syn_fbytes_nocell {𝔄} R (x: ~~𝔄) fbs :
  syn_nocell 𝔄 → syn_fbytes R x fbs ↔ ∃ bs, fbs = inr <$> bs ∧ syn_bytes x bs.
Proof.
  intros Hnc. destruct (syn_val x) as [v|] eqn:Hv; [by eapply syn_fbytes_val|]. split.
  - intros (_ & fv & Hfv & _). by rewrite syn_fval_nocell // Hv in Hfv.
  - intros (bs & _ & (v & Hv' & _)). congruence.
Qed.

(** *** Zero-sized values, uninitialized bytes *)

Lemma syn_fbytes_uninit n a R (x: ~~(uninitₛ n a)) fbs :
  syn_fbytes R x fbs ↔ length fbs = n ∧ ∃ bs, fbs = inr <$> bs.
Proof.
  rewrite /syn_fbytes /syn_bsize /=. split.
  - intros (Hl & fv & [= <-] & Hr). apply frepr_tuple_iff in Hr as (_ & _ & _ & Hp).
    split; [done|]. apply plain_fbytes. intros i fb Hi. apply (Hp i fb Hi).
    by intros (f & Hf%elem_of_nil & _).
  - intros [Hl [bs ->]]. split; [done|]. eexists. split; [done|].
    apply frepr_tuple_iff. split_and!; [done|done| |].
    + intros k f fv Hk. by rewrite lookup_nil in Hk.
    + intros i fb Hi _. rewrite list_lookup_fmap in Hi.
      destruct (bs !! i); simplify_eq/=. by eexists.
Qed.

(** ** The cells of syntactic values ([mcells], [typing/gcont.v]) *)

Lemma mcells_enum_pinj {EL 𝔄l} (i: fin (length 𝔄l)) (y: ~~(𝔄l !!ₗ i)) fv :
  syn_fval (𝔄:=enumₛ EL 𝔄l) (pinj i y) = Some fv → ∃ fv', syn_fval y = Some fv' ∧
  mcells (syn_mty (enumₛ EL 𝔄l)) fv =
    mshift (enum_offset EL 𝔄l i) (mcells (syn_mty (𝔄l !!ₗ i)) fv').
Proof.
  rewrite syn_fval_pinj syn_mty_enum. intros (fv' & Hfv' & ->)%fmap_Some.
  exists fv'. split; [done|]. destruct (enum_vars_lookup EL 𝔄l i) as [tg Hv].
  rewrite mcells_enum Nat2Z.id Hv. done.
Qed.

(** ** Byte-preserving maps ([syn_bincl], [prophecy/syn_type.v]) *)

(** [syn_bincl_same] (same MiniRust type and fancy value, e.g. zero-sized types) is in
    [prophecy/syn_type.v]. *)

(** [syn_pmeta_pres f]: the pointers to [x] and to [f x] are of the same kind and have the
    same metadata (e.g. for maps between sized types, [syn_pmeta_pres_sized]). *)
Definition syn_pmeta_pres {𝔄 𝔅} (f: 𝔄 →ₛ 𝔅) : Prop :=
  syn_kind 𝔄 = syn_kind 𝔅 ∧ ∀ x, syn_pmeta (f ~~$ₛ x) = syn_pmeta x.

Lemma syn_pmeta_pres_sized {𝔄 𝔅} `{!Sized 𝔄, !Sized 𝔅} (f: 𝔄 →ₛ 𝔅) : syn_pmeta_pres f.
Proof. split; [by rewrite !syn_kind_sized|]. intros. by rewrite !syn_pmeta_sized. Qed.

(** A map between two syntactic types without cells whose MiniRust types are equal up to
    their pointer types ([mty_erase]) and that preserves the fancy value preserves the bytes
    (e.g. on pointers to different pointees). *)
Lemma syn_bincl_erase {𝔄 𝔅} (f: 𝔄 →ₛ 𝔅) :
  syn_nocell 𝔄 → syn_nocell 𝔅 → mty_erase (syn_mty 𝔄) = mty_erase (syn_mty 𝔅) →
  pb_read_eq (syn_pbytes 𝔄) (syn_pbytes 𝔅) →
  (∀ x, syn_fval (f ~~$ₛ x) = syn_fval x) → syn_bincl f.
Proof.
  intros HA HB Hm Hp Hv.
  have Hval : ∀ x, syn_val (f ~~$ₛ x) = syn_val x.
  { intros x. move: (Hv x). rewrite !syn_fval_nocell //.
    destruct (syn_val (f ~~$ₛ x)), (syn_val x); simpl; try done.
    by intros [= ->%fv_lift_inj]. }
  have Hsz : syn_bsize 𝔄 = syn_bsize 𝔅 by rewrite /syn_bsize -mty_size_erase Hm mty_size_erase.
  split; [done|]. split.
  - intros x R fbs. rewrite !syn_fbytes_nocell // /syn_bytes Hval.
    have Hd : ∀ bs, decode_value (syn_mty 𝔄) bs = decode_value (syn_mty 𝔅) bs.
    { intros bs. by rewrite -(decode_value_erase (syn_mty 𝔄)) Hm decode_value_erase. }
    by setoid_rewrite Hd.
  - split; [|split; [by rewrite /syn_align -mty_align_erase Hm mty_align_erase|done]].
    intros x R fbs fv fv' _ Hx Hx'. rewrite syn_fval_nocell // in Hx.
    rewrite syn_fval_nocell // in Hx'.
    apply fmap_Some in Hx as (? & _ & ->). apply fmap_Some in Hx' as (? & _ & ->).
    by rewrite !mcells_lift.
Qed.

Lemma syn_bincl_at_thin_ptr_map {𝔄 𝔅} (f: 𝔄 →ₛ 𝔅) : syn_pmeta_pres f → syn_bincl (at_thin_ptr_mapₛ f).
Proof.
  intros [Hk Hp]. apply syn_bincl_erase; [done|done|by rewrite !syn_mty_at_thin_ptr Hk|
    by rewrite !syn_pbytes_at_thin_ptr Hk; intros ??|].
  intros [??]. by rewrite /= Hp.
Qed.

Lemma syn_bincl_box_map {𝔄 𝔅} (f: 𝔄 →ₛ 𝔅) : syn_pmeta_pres f → syn_bincl (box_mapₛ f).
Proof.
  intros [Hk Hp]. apply syn_bincl_erase; [done|done|by rewrite !syn_mty_box Hk|
    by rewrite !syn_pbytes_box Hk; intros ??|].
  intros [??]. by rewrite /= Hp.
Qed.


(** * Structs: the layout of [structₛ L 𝔄l] is [struct_lay L (syn_mty <$> 𝔄l)] *)

Definition struct_size (L: struct_layout) (𝔄l: syn_typel) : nat :=
  (struct_lay L (syn_mty <$> 𝔄l)).(sl_size).
(** The fields of the MiniRust type, with their offsets. *)
Definition struct_fields (L: struct_layout) (𝔄l: syn_typel) : list (nat * mty) :=
  zip (struct_offsets L 𝔄l) (syn_mty <$> 𝔄l).

(** The offset of field [j]. *)
Definition struct_offset (L: struct_layout) (𝔄l: syn_typel) (j: nat) : nat :=
  default 0%nat (struct_offsets L 𝔄l !! j).
Global Arguments struct_offset : simpl never.

Lemma syn_mty_struct L 𝔄l :
  syn_mty (structₛ L 𝔄l) =
    MTuple (struct_fields L 𝔄l) (struct_size L 𝔄l) (struct_lay L (syn_mty <$> 𝔄l)).(sl_align).
Proof. done. Qed.

Lemma syn_bsize_struct L 𝔄l : syn_bsize (structₛ L 𝔄l) = struct_size L 𝔄l.
Proof. done. Qed.

Lemma syn_align_struct L 𝔄l :
  syn_align (structₛ L 𝔄l) = (struct_lay L (syn_mty <$> 𝔄l)).(sl_align).
Proof. done. Qed.

Lemma length_struct_offsets L 𝔄l : length (struct_offsets L 𝔄l) = length 𝔄l.
Proof. rewrite /struct_offsets length_struct_lay ?length_fmap //. apply syn_mty_wf_list. Qed.

Lemma struct_offset_lookup L 𝔄l j :
  (j < length 𝔄l)%nat → struct_offsets L 𝔄l !! j = Some (struct_offset L 𝔄l j).
Proof.
  intros Hj. rewrite /struct_offset. destruct (struct_offsets L 𝔄l !! j) eqn:Hl; [done|].
  apply lookup_ge_None in Hl. rewrite length_struct_offsets in Hl. lia.
Qed.

Lemma struct_fields_bounds L 𝔄l :
  Forall (λ f, f.1 + mty_size f.2 ≤ struct_size L 𝔄l)%nat (struct_fields L 𝔄l).
Proof.
  have Hwf := syn_mty_wf (structₛ L 𝔄l). rewrite syn_mty_struct in Hwf.
  by apply mty_wf_tuple_inv in Hwf as (_ & ? & _).
Qed.

(** The field [length 𝔄lb] lies within the struct. *)
Lemma struct_offset_bound L 𝔄lb 𝔄 𝔄la :
  (struct_offset L (𝔄lb ++ 𝔄 :: 𝔄la) (length 𝔄lb) + syn_bsize 𝔄 ≤
    struct_size L (𝔄lb ++ 𝔄 :: 𝔄la))%nat.
Proof.
  have Hb := struct_fields_bounds L (𝔄lb ++ 𝔄 :: 𝔄la).
  have Hj : struct_fields L (𝔄lb ++ 𝔄 :: 𝔄la) !! length 𝔄lb =
    Some (struct_offset L (𝔄lb ++ 𝔄 :: 𝔄la) (length 𝔄lb), syn_mty 𝔄).
  { rewrite /struct_fields lookup_zip_with struct_offset_lookup; [|rewrite length_app /=; lia].
    by rewrite list_lookup_fmap list_lookup_middle. }
  by apply (Forall_lookup_1 _ _ _ _ Hb) in Hj.
Qed.

Lemma struct_fields_disjoint L 𝔄l : fields_disjoint (struct_fields L 𝔄l).
Proof.
  have Hwf := syn_mty_wf (structₛ L 𝔄l). rewrite syn_mty_struct in Hwf.
  by apply mty_wf_tuple_inv in Hwf as (? & _ & _).
Qed.

(** Each field is at a multiple of its alignment, which divides that of the struct: the
    fields of an aligned struct are aligned. *)
Lemma struct_offset_aligned L 𝔄l j 𝔄 :
  𝔄l !! j = Some 𝔄 →
  Nat.divide (syn_align 𝔄) (struct_offset L 𝔄l j) ∧
  Nat.divide (syn_align 𝔄) (syn_align (structₛ L 𝔄l)).
Proof.
  intros Hj. have Hwf := syn_mty_wf (structₛ L 𝔄l). rewrite syn_mty_struct in Hwf.
  apply mty_wf_tuple_inv in Hwf as (_ & _ & _ & _ & _ & Hfa).
  have Hf : struct_fields L 𝔄l !! j = Some (struct_offset L 𝔄l j, syn_mty 𝔄).
  { rewrite /struct_fields lookup_zip_with struct_offset_lookup;
      [|by eapply lookup_lt_Some]. by rewrite /= list_lookup_fmap Hj. }
  exact (Forall_lookup_1 _ _ _ _ Hfa Hf).
Qed.

Lemma thin_ptr_aligned_struct_field L 𝔄l j 𝔄 l :
  𝔄l !! j = Some 𝔄 → thin_ptr_aligned l (syn_align (structₛ L 𝔄l)) →
  thin_ptr_aligned (l +ₗ struct_offset L 𝔄l j) (syn_align 𝔄).
Proof. intros Hj ?. destruct (struct_offset_aligned L 𝔄l j 𝔄 Hj). by eapply thin_ptr_aligned_field. Qed.

(** Maps preserving the layouts (sizes and alignments) of the fields preserve the layout. *)
Lemma struct_lay_layout L 𝔄l 𝔅l :
  syn_layout <$> 𝔄l = syn_layout <$> 𝔅l →
  struct_lay L (syn_mty <$> 𝔄l) = struct_lay L (syn_mty <$> 𝔅l).
Proof.
  intros [Hs Ha]%syn_layouts_eq.
  by apply struct_lay_layouts; [apply syn_mty_wf_list|apply syn_mty_wf_list| |].
Qed.

Lemma struct_offsets_layout L 𝔄l 𝔅l :
  syn_layout <$> 𝔄l = syn_layout <$> 𝔅l → struct_offsets L 𝔄l = struct_offsets L 𝔅l.
Proof. intros. by rewrite /struct_offsets (struct_lay_layout L 𝔄l 𝔅l). Qed.

Lemma struct_size_layout L 𝔄l 𝔅l :
  syn_layout <$> 𝔄l = syn_layout <$> 𝔅l → struct_size L 𝔄l = struct_size L 𝔅l.
Proof. intros. by rewrite /struct_size (struct_lay_layout L 𝔄l 𝔅l). Qed.

Lemma struct_offset_layout L 𝔄l 𝔅l j :
  syn_layout <$> 𝔄l = syn_layout <$> 𝔅l → struct_offset L 𝔄l j = struct_offset L 𝔅l j.
Proof. intros. by rewrite /struct_offset (struct_offsets_layout L 𝔄l 𝔅l). Qed.

Lemma syn_layout_struct L 𝔄l 𝔅l :
  syn_layout <$> 𝔄l = syn_layout <$> 𝔅l →
  syn_layout (structₛ L 𝔄l) = syn_layout (structₛ L 𝔅l).
Proof.
  intros. rewrite /syn_layout syn_bsize_struct syn_align_struct (struct_size_layout L 𝔄l 𝔅l) //.
  by rewrite (struct_lay_layout L 𝔄l 𝔅l).
Qed.

(** * Structs with an unsized last field ([gstructₛ L true 𝔄l], [design_docs/layout-meta-and-slices.md], §13)

The offsets of the fields of [gstructₛ L u 𝔄l] are [struct_goffsets] ([typing/lstate.v]). *)
(** The offset of field [j] ([struct_offset] for [u = false]). *)
Definition struct_goffset (L: struct_layout) (u: bool) (𝔄l: syn_typel) (pm: ptr_meta) (j: nat) : nat :=
  if u then default 0%nat (tstruct_goffsets L 𝔄l pm !! j) else struct_offset L 𝔄l j.

(** A tail whose pointers carry no vtable has its static alignment. *)
Lemma tail_align_nodyn 𝔗 pm : syn_kind 𝔗 ≠ MKVtable → tail_align 𝔗 pm = syn_align 𝔗.
Proof. rewrite /tail_align. by destruct (syn_kind 𝔗). Qed.

(** The alignment of a tail at the metadata of its value is that of its value-dependent
    MiniRust type. *)
Lemma tail_align_vmty {𝔗} (y: ~~𝔗) : tail_align 𝔗 (syn_pmeta y) = mty_align (syn_vmty y).
Proof.
  rewrite /tail_align. destruct (syn_kind 𝔗) eqn:Hk; [| |done];
    (rewrite syn_vmty_align; [done|apply syn_kind_nodyn; by rewrite Hk]).
Qed.

(** The alignment of a tail is that of its value-dependent MiniRust type. *)
Lemma tail_align_lm 𝔗 pm : tail_align 𝔗 pm = mty_align (lm_vmty (syn_meta 𝔗) pm).
Proof.
  rewrite /tail_align. destruct (syn_kind 𝔗) eqn:Hk; [| |done];
    (rewrite lm_vmty_align; [by rewrite /syn_align /syn_mty lm_align_mty|];
     apply syn_kind_nodyn; by rewrite Hk).
Qed.

(** The static alignment of a tail divides its alignment at every metadata. *)
Lemma tail_align_divide 𝔗 pm : Nat.divide (syn_align 𝔗) (tail_align 𝔗 pm).
Proof.
  rewrite tail_align_lm /syn_align /syn_mty -lm_align_mty. apply lm_align_divide_vmty.
Qed.

Lemma tail_align_pos 𝔗 pm : (0 < tail_align 𝔗 pm)%nat.
Proof. rewrite tail_align_lm. apply mty_align_pos, lm_wf_vmty, syn_meta_wf. Qed.

Lemma tail_align_hasdyn 𝔗 pm : lm_hasdyn (syn_meta 𝔗) = false → tail_align 𝔗 pm = syn_align 𝔗.
Proof.
  intros Hd. by rewrite tail_align_lm lm_vmty_align // /syn_align /syn_mty lm_align_mty.
Qed.

Lemma tail_align_slice 𝔅 pm : tail_align (sliceₛ 𝔅) pm = syn_align (sliceₛ 𝔅).
Proof. done. Qed.

Lemma tstruct_goffsets_snoc L 𝔄l 𝔗 pm :
  tstruct_goffsets L (𝔄l ++ [𝔗]) pm =
    (struct_hlay L (syn_mty <$> 𝔄l)).(sl_offsets) ++
      [hl_tail_offset (struct_hlay L (syn_mty <$> 𝔄l)) (tail_align 𝔗 pm)].
Proof. by rewrite /tstruct_goffsets last_snoc removelast_last. Qed.

(** The offsets of the fields of a sized struct, and of a struct whose tail has no vtable, do
    not depend on the metadata. *)
Lemma struct_goffsets_sized L 𝔄l pm pm' : struct_goffsets L false 𝔄l pm = struct_goffsets L false 𝔄l pm'.
Proof. done. Qed.
Lemma struct_goffset_sized L 𝔄l pm pm' j : struct_goffset L false 𝔄l pm j = struct_goffset L false 𝔄l pm' j.
Proof. done. Qed.

Lemma tstruct_goffsets_nodyn L 𝔄l pm pm' :
  default MKThin (syn_kind <$> last 𝔄l) ≠ MKVtable → tstruct_goffsets L 𝔄l pm = tstruct_goffsets L 𝔄l pm'.
Proof.
  rewrite /tstruct_goffsets. destruct (last 𝔄l) as [𝔗|]; [|done]. simpl. intros Hk.
  by rewrite !tail_align_nodyn.
Qed.

Lemma struct_goffsets_nodyn L u 𝔄l pm pm' :
  syn_kind (gstructₛ L u 𝔄l) ≠ MKVtable → struct_goffsets L u 𝔄l pm = struct_goffsets L u 𝔄l pm'.
Proof.
  destruct u; [|done]. intros Hk. apply tstruct_goffsets_nodyn. move: Hk. cbn [syn_kind].
  by rewrite -fmap_last.
Qed.

Lemma struct_goffset_nodyn L u 𝔄l pm pm' j :
  syn_kind (gstructₛ L u 𝔄l) ≠ MKVtable → struct_goffset L u 𝔄l pm j = struct_goffset L u 𝔄l pm' j.
Proof.
  intros Hk. destruct u; [|done]. rewrite /struct_goffset.
  have := struct_goffsets_nodyn L true 𝔄l pm pm' Hk. rewrite /struct_goffsets. by intros ->.
Qed.

(** A slice tail has its static alignment at every metadata. *)
Lemma struct_goffsets_slice L u 𝔄l 𝔅 pm pm' :
  struct_goffsets L u (𝔄l ++ [sliceₛ 𝔅]) pm = struct_goffsets L u (𝔄l ++ [sliceₛ 𝔅]) pm'.
Proof. destruct u; [|done]. by rewrite /= !tstruct_goffsets_snoc. Qed.

Lemma struct_goffset_slice L u 𝔄l 𝔅 pm pm' j :
  struct_goffset L u (𝔄l ++ [sliceₛ 𝔅]) pm j = struct_goffset L u (𝔄l ++ [sliceₛ 𝔅]) pm' j.
Proof.
  destruct u; [|done]. rewrite /struct_goffset.
  have := struct_goffsets_slice L true 𝔄l 𝔅 pm pm'. rewrite /struct_goffsets. by intros ->.
Qed.

Lemma length_struct_goffsets L u 𝔄l pm : length (struct_goffsets L u 𝔄l pm) = length 𝔄l.
Proof.
  destruct u; [|apply length_struct_offsets]. simpl.
  destruct (last 𝔄l) as [𝔗|] eqn:E; last first.
  { apply last_None in E as ->. done. }
  apply last_Some in E as [𝔄l' ->]. rewrite tstruct_goffsets_snoc length_app /= length_app /=.
  destruct (struct_hlay_wf L (syn_mty <$> 𝔄l') (syn_mty_wf_list _)) as [Hl _].
  by rewrite Hl length_fmap.
Qed.

Lemma struct_goffset_lookup L u 𝔄l pm j :
  (j < length 𝔄l)%nat → struct_goffsets L u 𝔄l pm !! j = Some (struct_goffset L u 𝔄l pm j).
Proof.
  destruct u; [|apply struct_offset_lookup]. intros Hj. rewrite /struct_goffset /=.
  destruct (tstruct_goffsets L 𝔄l pm !! j) eqn:Hl; [done|].
  apply lookup_ge_None in Hl. have := length_struct_goffsets L true 𝔄l pm. simpl. lia.
Qed.

(** * Arrays (constant indices)

An array [[𝔄; n]] is the struct of [n] fields of type [𝔄] at the array layout
([array_layout] of [lang/minirust.v]: element [i] at [i * syn_bsize 𝔄], size
[n * syn_bsize 𝔄], the alignment of [𝔄]); see [design_docs/minirust-layout.md], "Arrays
(constant indices)". Its value is the [plist] of the elements. *)
Notation array_lay n 𝔄 := (array_layout n (syn_bsize 𝔄) (syn_align 𝔄)).
Notation arrayₛ n 𝔄 := (structₛ (array_lay n 𝔄) (replicate n 𝔄%ST)).

(** The offset of element [i] (it computes to the offset that the place rules use for the
    [i]-th field of the zipper, for literal [n] and [i]). *)
Definition array_offset (n: nat) (𝔄: syn_type) (i: nat) : nat := struct_offset (array_lay n 𝔄) (replicate n 𝔄) i.
Global Arguments array_offset : simpl never.

Lemma struct_lay_array_syn n 𝔄 :
  struct_lay (array_lay n 𝔄) (syn_mty <$> replicate n 𝔄) = array_lay n 𝔄.
Proof. rewrite fmap_replicate. apply struct_lay_array, syn_mty_wf. Qed.

Lemma syn_mty_array n 𝔄 : syn_mty (arrayₛ n 𝔄) = array_mty (syn_mty 𝔄) n.
Proof. rewrite /= fmap_replicate. apply array_mty_struct, syn_mty_wf. Qed.

Lemma syn_bsize_array n 𝔄 : syn_bsize (arrayₛ n 𝔄) = (n * syn_bsize 𝔄)%nat.
Proof. by rewrite /syn_bsize syn_mty_array. Qed.

Lemma syn_align_array n 𝔄 : syn_align (arrayₛ n 𝔄) = syn_align 𝔄.
Proof. by rewrite /syn_align syn_mty_array. Qed.

Lemma struct_offsets_array n 𝔄 : struct_offsets (array_lay n 𝔄) (replicate n 𝔄) = array_offsets n (syn_bsize 𝔄).
Proof. by rewrite /struct_offsets struct_lay_array_syn. Qed.

(** The offset of element [i] is [i] times the stride. *)
Lemma array_offset_eq n 𝔄 i : (i < n)%nat → array_offset n 𝔄 i = (i * syn_bsize 𝔄)%nat.
Proof. intros. by rewrite /array_offset /struct_offset struct_offsets_array lookup_array_offsets. Qed.

(** The fancy bytes of a field of a struct: those of its untagged fancy value ([fv_top]: the
    fancy value of a struct has the untagged values of its fields, [syn_fval]). For a field
    of a sized type, or in a well-formed registry, these are its fancy bytes
    ([syn_tfbytes_iff]). *)
Definition syn_tfbytes {𝔄} R (x: ~~𝔄) (fbs: list (positive + abyte)) : Prop :=
  length fbs = syn_bsize 𝔄 ∧ ∃ fv, syn_fval x = Some fv ∧ frepr R (syn_mty 𝔄) fbs (fv_top fv).

Lemma syn_fval_top_sized {𝔄} (x: ~~𝔄) fv : syn_sized 𝔄 → syn_fval x = Some fv → fv_top fv = fv.
Proof. intros Hs. apply syn_fval_top. by rewrite syn_kind_sized. Qed.

(** The untagged fancy values of fields of sized types are their fancy values. *)
Lemma fields_fval_top {𝔄l} (xs: plist (λ 𝔄, ~~𝔄) 𝔄l) (fvs: list FValue) :
  Forall (λ 𝔄, syn_sized 𝔄) 𝔄l → mapM id (plist_to_list (pmap (λ _ x, syn_fval x) xs)) = Some fvs →
  fv_top <$> fvs = fvs.
Proof.
  revert xs fvs. induction 𝔄l as [|𝔄 𝔄l IH]; intros xs fvs Hs Hm; apply mapM_Some in Hm.
  - by inversion Hm.
  - destruct xs as [x xs]. simpl in Hm. apply Forall2_cons_inv_l in Hm as (fv & fvs' & Hx & Hm & ->).
    apply Forall_cons in Hs as [Hs0 Hs]. rewrite fmap_cons (syn_fval_top_sized x fv) //. f_equal.
    apply (IH xs); [done|]. by apply mapM_Some.
Qed.

(** The fancy value of a field of a struct is untagged, or the field has an unsized type. *)
Lemma fields_fval_top_or {𝔄l} (xs: plist (λ 𝔄, ~~𝔄) 𝔄l) (fvs: list FValue) :
  mapM id (plist_to_list (pmap (λ _ x, syn_fval x) xs)) = Some fvs →
  Forall2 (λ 𝔄 fv, fv_top fv = fv ∨ ¬ syn_sized 𝔄) 𝔄l fvs.
Proof.
  revert xs fvs. induction 𝔄l as [|𝔄 𝔄l IH]; intros xs fvs Hm; apply mapM_Some in Hm.
  - inversion Hm. constructor.
  - destruct xs as [x xs]. simpl in Hm. apply Forall2_cons_inv_l in Hm as (fv & fvs' & Hx & Hm & ->).
    constructor; [|apply (IH xs); by apply mapM_Some].
    destruct (syn_fval_top_or x fv Hx) as [|Hk]; [by left|right].
    rewrite syn_kind_pmeta in Hk. intros Hs. by rewrite syn_kind_sized in Hk.
Qed.

(** A represented fancy value of a struct has untagged fields (in a well-formed registry: a
    field of an unsized type has a MiniRust type without values). *)
Lemma frepr_struct_top R L 𝔄l (xs: ~~(structₛ L 𝔄l)) fvs fbs :
  reg_wf R → mapM id (plist_to_list (pmap (λ _ x, syn_fval x) xs)) = Some fvs →
  frepr R (syn_mty (structₛ L 𝔄l)) fbs (FVTuple (fv_top <$> fvs)) → fv_top <$> fvs = fvs.
Proof.
  intros HR Hm Hr. rewrite syn_mty_struct in Hr.
  apply frepr_tuple_iff in Hr as (_ & Hlf & Hfs & _).
  have Hor := fields_fval_top_or xs fvs Hm.
  apply list_eq. intros k. rewrite list_lookup_fmap.
  destruct (fvs !! k) as [fv|] eqn:Hk; [|done]. simpl. f_equal.
  destruct (Forall2_lookup_r _ _ _ _ _ Hor Hk) as (𝔄 & H𝔄 & [?|Hs]); [done|].
  exfalso. destruct (syn_mty_unsized 𝔄 Hs) as [a Ha].
  have Hf : struct_fields L 𝔄l !! k = Some (struct_offset L 𝔄l k, syn_mty 𝔄).
  { rewrite /struct_fields lookup_zip_with list_lookup_fmap H𝔄 /=.
    destruct (struct_offsets L 𝔄l !! k) eqn:Ho; simpl.
    - rewrite /struct_offset Ho. done.
    - exfalso. apply lookup_ge_None in Ho. apply lookup_lt_Some in H𝔄.
      rewrite length_struct_offsets in Ho. lia. }
  have := Hfs k _ (fv_top fv) Hf. rewrite list_lookup_fmap Hk /= Ha. intros Hr.
  by eapply frepr_never_false, Hr.
Qed.

(** Fancy values without trait-object tags are untagged. *)
Lemma fv_top_nodyn_list fvs : forallb fv_nodyn fvs → fv_top <$> fvs = fvs.
Proof.
  induction fvs as [|fv fvs IH]; [done|]. simpl. intros [Hfv Hfvs]%andb_True.
  f_equal; [by destruct fv|by apply IH].
Qed.

Lemma syn_tfbytes_of {𝔄} R (x: ~~𝔄) fbs : syn_fbytes R x fbs → syn_tfbytes R x fbs.
Proof.
  intros (Hl & fv & Hfv & Hr). split; [done|]. exists fv. split; [done|].
  have Hnd := frepr_nodyn _ _ _ _ Hr. by destruct fv.
Qed.

(** The untagged fancy value of a value is represented iff its fancy value is, in a
    well-formed registry or at a sized type: a value tagged as a trait object has an unsized
    type, whose MiniRust type has no values. *)
Lemma frepr_syn_top {𝔄} R (x: ~~𝔄) fv fbs :
  reg_wf R ∨ syn_sized 𝔄 → syn_fval x = Some fv →
  frepr R (syn_mty 𝔄) fbs (fv_top fv) ↔ frepr R (syn_mty 𝔄) fbs fv.
Proof.
  intros HRs Hx. destruct (syn_fval_top_or x fv Hx) as [->|Hk]; [done|].
  rewrite syn_kind_pmeta in Hk.
  have Hs : ¬ syn_sized 𝔄 by intros Hs; rewrite syn_kind_sized in Hk.
  destruct HRs as [HR|]; [|done]. destruct (syn_mty_unsized 𝔄 Hs) as [a ->].
  split; intros Hr; exfalso; by eapply frepr_never_false.
Qed.

Lemma syn_tfbytes_iff {𝔄} R (x: ~~𝔄) fbs :
  reg_wf R ∨ syn_sized 𝔄 → syn_tfbytes R x fbs ↔ syn_fbytes R x fbs.
Proof.
  intros HRs. split; [|apply syn_tfbytes_of].
  intros (Hl & fv & Hfv & Hr). split; [done|]. exists fv. split; [done|].
  by apply (frepr_syn_top R x fv fbs HRs Hfv).
Qed.

(** The fancy bytes of the fields of a struct at the offsets [offsets]. *)
Fixpoint fields_fbytes (R: gmap positive (mty * list positive)) (𝔄l: syn_typel) :
    list nat → plist (~~) 𝔄l → list (positive + abyte) → Prop :=
  match 𝔄l with
  | [] => λ _ _ _, True
  | 𝔄 :: 𝔄l' => λ offsets xs fbs,
      match offsets with
      | [] => False
      | o :: offsets' => syn_tfbytes R (phd xs) (list_slice o (syn_bsize 𝔄) fbs) ∧
          fields_fbytes R 𝔄l' offsets' (ptl xs) fbs
      end
  end.

Lemma fields_frepr_iff R 𝔄l offsets (xs : plist (~~) 𝔄l) fbs :
  length offsets = length 𝔄l →
  Forall (λ f, f.1 + mty_size f.2 ≤ length fbs)%nat (zip offsets (syn_mty <$> 𝔄l)) →
  (∃ fvs, mapM id (plist_to_list (pmap (λ _ x, syn_fval x) xs)) = Some fvs ∧
     ∀ k f fv, zip offsets (syn_mty <$> 𝔄l) !! k = Some f → fvs !! k = Some fv →
       frepr R f.2 (list_slice f.1 (mty_size f.2) fbs) (fv_top fv)) ↔
  fields_fbytes R 𝔄l offsets xs fbs.
Proof.
  revert offsets. induction 𝔄l as [|𝔄 𝔄l IH]; intros [|o offsets] Hlen Hb; simpl in *; try lia.
  - split; [done|]. intros _. exists []. split; [done|]. intros ???. by rewrite lookup_nil.
  - destruct xs as [x xs]. simpl. inversion Hb as [|? ? Hb0 Hbs]; subst. simpl in Hb0.
    rewrite -(IH xs offsets); [|lia|done]. split.
    + intros (fvs & Hfvs & Hfs).
      destruct (syn_fval x) as [fv|] eqn:Hfv; [|done]. simpl in Hfvs.
      destruct (mapM id _) as [fvs'|] eqn:Hfvs'; [|done]. simpl in Hfvs. injection Hfvs as <-.
      split.
      * split; [rewrite /list_slice length_take length_drop; rewrite /syn_bsize; lia|].
        exists fv. split; [done|]. by apply (Hfs 0%nat (o, syn_mty 𝔄) fv).
      * exists fvs'. split; [done|]. intros k f fv' Hk Hfv'. by apply (Hfs (S k)).
    + intros [(_ & fv & Hfv & Hrep) (fvs & Hfvs & Hfs)].
      exists (fv :: fvs). rewrite Hfv /= Hfvs /=. split; [done|].
      intros [|k] f fv'; simpl; intros Hk Hfv'; simplify_eq; [done|]. by apply (Hfs k).
Qed.

(** The fancy bytes of a struct: the plain bytes outside its fields, and the fancy bytes of
    the fields at their offsets. *)
Lemma syn_fbytes_struct R L 𝔄l (xs : ~~(structₛ L 𝔄l)) fbs :
  syn_fbytes R xs fbs ↔
  length fbs = struct_size L 𝔄l ∧
  (∀ i fb, fbs !! i = Some fb → ¬ in_field (struct_fields L 𝔄l) i → is_plain fb) ∧
  fields_fbytes R 𝔄l (struct_offsets L 𝔄l) xs fbs.
Proof.
  rewrite /syn_fbytes syn_bsize_struct syn_mty_struct.
  change (syn_fval (𝔄:=structₛ L 𝔄l) xs) with
    ((λ fvs, FVTuple (fv_top <$> fvs)) <$> mapM id (plist_to_list (pmap (λ _ x0, syn_fval x0) xs))).
  have Hlo := length_struct_offsets L 𝔄l. have Hb := struct_fields_bounds L 𝔄l.
  have Hlf : length (struct_fields L 𝔄l) = length 𝔄l.
  { rewrite /struct_fields length_zip_with length_fmap. lia. }
  split.
  - intros (Hlen & fv & Hfv & Hrep). apply fmap_Some in Hfv as (fvs & Hfvs & ->).
    apply frepr_tuple_iff in Hrep as (_ & _ & Hfs & Hpad).
    split_and!; [done|done|]. apply fields_frepr_iff; [done| |].
    { eapply Forall_impl; [exact Hb|]. simpl. lia. }
    exists fvs. split; [done|]. intros k f fv Hk Hfv. apply (Hfs k f (fv_top fv)); [done|].
    by rewrite list_lookup_fmap Hfv.
  - intros (Hlen & Hpad & Hfs). apply fields_frepr_iff in Hfs as (fvs & Hfvs & Hfs); [|done|];
      last by (eapply Forall_impl; [exact Hb|]; simpl; lia).
    split; [done|]. exists (FVTuple (fv_top <$> fvs)). rewrite Hfvs. split; [done|].
    apply frepr_tuple_iff. split_and!; [done| | |done].
    + rewrite length_fmap. apply mapM_Some in Hfvs. apply Forall2_length in Hfvs.
      by rewrite -Hfvs length_plist_to_list.
    + intros k f fv' Hk Hl. apply list_lookup_fmap_Some in Hl as (fv & Hfv & ->). by apply (Hfs k f fv).
Qed.

Lemma in_field_ranges fs fs' i :
  field_ranges fs = field_ranges fs' → in_field fs i ↔ in_field fs' i.
Proof.
  intros Heq. rewrite /in_field. split.
  - intros ([o m] & (k & Hk)%elem_of_list_lookup & Hi).
    have Hk' : field_ranges fs !! k = Some (o, mty_size m) by rewrite /field_ranges list_lookup_fmap Hk.
    rewrite Heq /field_ranges list_lookup_fmap in Hk'.
    apply fmap_Some in Hk' as ([o' m'] & Hk'' & [= -> Hs]).
    exists (o', m'). split; [by eapply elem_of_list_lookup_2|]. simpl in *. lia.
  - intros ([o m] & (k & Hk)%elem_of_list_lookup & Hi).
    have Hk' : field_ranges fs' !! k = Some (o, mty_size m) by rewrite /field_ranges list_lookup_fmap Hk.
    rewrite -Heq /field_ranges list_lookup_fmap in Hk'.
    apply fmap_Some in Hk' as ([o' m'] & Hk'' & [= -> Hs]).
    exists (o', m'). split; [by eapply elem_of_list_lookup_2|]. simpl in *. lia.
Qed.

Lemma layout_plist2_bincl {𝔄l 𝔅l} (fl: plist2 (λ 𝔄 𝔅, 𝔄 →ₛ 𝔅) 𝔄l 𝔅l) :
  (∀ i, syn_bincl (fl -2!! i)) → syn_layout <$> 𝔄l = syn_layout <$> 𝔅l.
Proof.
  revert 𝔅l fl. induction 𝔄l as [|𝔄 𝔄l IH]; intros [|𝔅 𝔅l] fl Hb; [done|done|done|].
  destruct fl as [f fl]. simpl. f_equal.
  - destruct (Hb 0%fin) as (Hs & _ & _ & Ha & _). by rewrite /syn_layout Hs Ha.
  - apply (IH _ fl). intros i. apply (Hb (FS i)).
Qed.

(** The sizes and the valid reads of the possible bytes of the components agree. *)
Lemma pbytes_plist2_bincl {𝔄l 𝔅l} (fl: plist2 (λ 𝔄 𝔅, 𝔄 →ₛ 𝔅) 𝔄l 𝔅l) :
  (∀ i, syn_bincl (fl -2!! i)) →
  Forall2 (λ p p', pb_size p = pb_size p' ∧ pb_read_eq p p') (syn_pbytes <$> 𝔄l) (syn_pbytes <$> 𝔅l).
Proof.
  revert 𝔅l fl. induction 𝔄l as [|𝔄 𝔄l IH]; intros [|𝔅 𝔅l] fl Hb; [done|done|done|].
  destruct fl as [f fl]. simpl. constructor.
  - destruct (Hb 0%fin) as (Hs & _ & _ & _ & Hv). by rewrite !syn_pbytes_size.
  - apply (IH _ fl). intros i. apply (Hb (FS i)).
Qed.

Lemma fields_fbytes_map R L {𝔄l 𝔅l} (fl: plist2 (λ 𝔄 𝔅, 𝔄 →ₛ 𝔅) 𝔄l 𝔅l) offsets xs fbs :
  Forall (λ 𝔄, syn_sized 𝔄) 𝔄l → Forall (λ 𝔅, syn_sized 𝔅) 𝔅l →
  (∀ i, syn_bincl (fl -2!! i)) →
  fields_fbytes R 𝔄l offsets xs fbs ↔ fields_fbytes R 𝔅l offsets (struct_mapₛ L fl ~~$ₛ xs) fbs.
Proof.
  revert 𝔅l fl offsets. induction 𝔄l as [|𝔄 𝔄l IH]; intros [|𝔅 𝔅l] fl offsets HsA HsB Hb;
    [done|done|done|].
  apply Forall_cons in HsA as [HsA0 HsA]. apply Forall_cons in HsB as [HsB0 HsB].
  destruct fl as [f fl], xs as [x xs], offsets as [|o offsets]; [done|]. simpl.
  have Hb0 : syn_bincl f := Hb 0%fin. destruct Hb0 as [Hs [Hf _]].
  rewrite -Hs !syn_tfbytes_iff; [|by right..]. rewrite (Hf x).
  f_equiv. apply IH; [done|done|]. intros i. apply (Hb (FS i)).
Qed.

Lemma mcells_tuple_cons o m offsets ms sz al fv fvs :
  mcells (MTuple (zip (o :: offsets) (m :: ms)) sz al) (FVTuple (fv :: fvs)) =
  mshift o (mcells m fv) ++ mcells (MTuple (zip offsets ms) sz al) (FVTuple fvs).
Proof. by rewrite !mcells_tuple imap_cons. Qed.

Lemma fields_mcells_map R L {𝔄l 𝔅l} (fl: plist2 (λ 𝔄 𝔅, 𝔄 →ₛ 𝔅) 𝔄l 𝔅l) offsets xs fbs fvs fvs' sz al :
  Forall (λ 𝔄, syn_sized 𝔄) 𝔄l →
  (∀ i, syn_bincl (fl -2!! i)) → fields_fbytes R 𝔄l offsets xs fbs →
  mapM id (plist_to_list (pmap (λ _ x, syn_fval x) xs)) = Some fvs →
  mapM id (plist_to_list (pmap (λ _ x, syn_fval x) (struct_mapₛ L fl ~~$ₛ xs))) = Some fvs' →
  mcells (MTuple (zip offsets (syn_mty <$> 𝔄l)) sz al) (FVTuple fvs) =
  mcells (MTuple (zip offsets (syn_mty <$> 𝔅l)) sz al) (FVTuple fvs').
Proof.
  revert 𝔅l fl offsets fvs fvs'. induction 𝔄l as [|𝔄 𝔄l IH];
    intros [|𝔅 𝔅l] fl offsets fvs fvs' HsA Hb Hfb Hfvs Hfvs'; [|done|done|].
  { simpl in Hfvs, Hfvs'. injection Hfvs as <-. injection Hfvs' as <-.
    by rewrite !mcells_tuple. }
  destruct fl as [f fl], xs as [x xs], offsets as [|o offsets]; [done|]. simpl in Hfb, Hfvs, Hfvs'.
  destruct Hfb as [Hfb0 Hfb]. apply Forall_cons in HsA as [HsA0 HsA].
  apply syn_tfbytes_iff in Hfb0; [|by right].
  destruct (syn_fval x) as [fv|] eqn:Hfv; [|done]. simpl in Hfvs.
  destruct (mapM id _) as [fvt|] eqn:Hfvt; [|done]. injection Hfvs as <-.
  destruct (syn_fval (f ~~$ₛ x)) as [fv'|] eqn:Hfv'; [|done]. simpl in Hfvs'.
  destruct (mapM id (plist_to_list (pmap _ (struct_mapₛ L fl ~~$ₛ xs)))) as [fvt'|] eqn:Hfvt';
    [|done]. injection Hfvs' as <-.
  rewrite !fmap_cons !mcells_tuple_cons. have Hb0 : syn_bincl f := Hb 0%fin. destruct Hb0 as (_ & _ & Hc & _).
  rewrite (Hc x R _ fv fv' Hfb0) //. f_equal. eapply IH; [done| |done..]. intros i. apply (Hb (FS i)).
Qed.

Lemma syn_bincl_struct_map L {𝔄l 𝔅l} (fl: plist2 (λ 𝔄 𝔅, 𝔄 →ₛ 𝔅) 𝔄l 𝔅l) :
  Forall (λ 𝔄, syn_sized 𝔄) 𝔄l → Forall (λ 𝔅, syn_sized 𝔅) 𝔅l →
  (∀ i, syn_bincl (fl -2!! i)) → syn_bincl (struct_mapₛ L fl).
Proof.
  intros HsA HsB Hb. have Hlay := struct_lay_layout L _ _ (layout_plist2_bincl fl Hb).
  have Hoffsets : struct_offsets L 𝔄l = struct_offsets L 𝔅l by rewrite /struct_offsets Hlay.
  have Hsz : struct_size L 𝔄l = struct_size L 𝔅l by rewrite /struct_size Hlay.
  have Hrng : field_ranges (struct_fields L 𝔄l) = field_ranges (struct_fields L 𝔅l).
  { rewrite /struct_fields !field_ranges_zip Hoffsets.
    by destruct (proj1 (syn_layouts_eq _ _) (layout_plist2_bincl fl Hb)) as [-> _]. }
  split; [by rewrite !syn_bsize_struct|].
  split; [|split; [|split; [by rewrite !syn_align_struct Hlay|]]].
  - intros xs R fbs. rewrite !syn_fbytes_struct -Hsz -Hoffsets (fields_fbytes_map R L fl) //.
    setoid_rewrite (in_field_ranges _ _ _ Hrng). done.
  - intros xs R fbs fv fv' Hfb Hx Hx'. apply syn_fbytes_struct in Hfb as (_ & _ & Hfb).
    change (syn_fval (𝔄:=structₛ L 𝔄l) xs) with
      ((λ fvs, FVTuple (fv_top <$> fvs)) <$> mapM id (plist_to_list (pmap (λ _ x0, syn_fval x0) xs))) in Hx.
    change (syn_fval (𝔄:=structₛ L 𝔅l) (struct_mapₛ L fl ~~$ₛ xs)) with
      ((λ fvs, FVTuple (fv_top <$> fvs)) <$>
        mapM id (plist_to_list (pmap (λ _ x0, syn_fval x0) (struct_mapₛ L fl ~~$ₛ xs))))
      in Hx'.
    apply fmap_Some in Hx as (fvs & Hfvs & ->). apply fmap_Some in Hx' as (fvs' & Hfvs' & ->).
    rewrite (fields_fval_top xs fvs) // (fields_fval_top (struct_mapₛ L fl ~~$ₛ xs) fvs') //.
    rewrite !syn_mty_struct /struct_fields -Hoffsets -Hsz -Hlay.
    by eapply fields_mcells_map.
  - change (pb_read_eq (PBTuple (zip (struct_offsets L 𝔄l) (syn_pbytes <$> 𝔄l)) (struct_size L 𝔄l))
      (PBTuple (zip (struct_offsets L 𝔅l) (syn_pbytes <$> 𝔅l)) (struct_size L 𝔅l))).
    rewrite -Hoffsets. apply pb_read_eq_tuple. by apply (pbytes_plist2_bincl fl).
Qed.

Lemma syn_bincl_struct_relay {𝔄l} L L' : L = L' → syn_bincl (struct_relayₛ (𝔄l:=𝔄l) L L').
Proof. intros <-. apply syn_bincl_same; [done|by intros ??|]. by intros ?. Qed.

(** * Possible bytes ([syn_pbytes], [prophecy/syn_type.v]) *)

(** The fancy bytes of a value, with the cells erased, are possible bytes of its type. *)
Lemma syn_pbytes_sound {𝔄} R (x: ~~𝔄) fbs :
  syn_fbytes R x fbs → pb_sem (syn_pbytes 𝔄) (fb_erase <$> fbs).
Proof.
  move: 𝔄 x fbs. fix FIX 1. move=> 𝔄 x fbs Hfb.
  have Hlen : length (fb_erase <$> fbs) = syn_bsize 𝔄 by rewrite length_fmap; apply Hfb.
  destruct 𝔄;
    try (clear FIX; exact Hlen);
    try (clear FIX; destruct (proj1 (syn_fbytes_nocell R x fbs I) Hfb) as (bs & -> & v & _ & Hd);
      rewrite fb_erase_plain; exact (mty_pbytes_sound _ _ _ Hd)).
  - clear FIX Hfb. move: Hlen. rewrite /syn_bsize /syn_pbytes /syn_mty /= -wf_lm_cell.
    destruct (proj1_sig _); simpl; rewrite ?mty_size_erase; try done.
  - clear FIX Hfb. move: Hlen. rewrite /syn_bsize /syn_pbytes /syn_mty /= -wf_ulm_uninit.
    by destruct (proj1_sig _).
  - assert (∀ L', syn_fbytes R (𝔄:=structₛ L' l) x fbs →
      pb_sem (syn_pbytes (structₛ L' l)) (fb_erase <$> fbs)) as Hst.
    { clear Hfb Hlen. intros s' Hfb.
      have Hlen : length (fb_erase <$> fbs) = syn_bsize (structₛ s' l)
        by rewrite length_fmap; apply Hfb.
      apply syn_fbytes_struct in Hfb as (_ & _ & Hfs).
      change (pb_sem (PBTuple (zip (struct_offsets s' l) (syn_pbytes <$> l)) (struct_size s' l))
        (fb_erase <$> fbs)).
      apply pb_sem_tuple. split; [exact Hlen|]. clear Hlen.
      move: (struct_offsets s' l) x Hfs. induction l as [|𝔄 l IH]; intros [|o offsets] x Hfs;
        simpl in *; try done; try by constructor.
      destruct Hfs as [H0 Hfs]. constructor; [|by apply (IH offsets (ptl x))].
      change (pb_sem (syn_pbytes 𝔄) (list_slice o (pb_size (syn_pbytes 𝔄)) (fb_erase <$> fbs))).
      rewrite syn_pbytes_size /list_slice -fmap_drop -fmap_take.
      destruct (decide (syn_sized 𝔄)) as [Hs|Hs].
      { apply (FIX _ (phd x)). by apply syn_tfbytes_iff; [right|]. }
      (* an unsized field: any bytes of its size *)
      clear FIX. destruct H0 as [Hl0 _].
      have [n Hn] : ∃ n, syn_pbytes 𝔄 = PBAny n.
      { move: Hs. rewrite /syn_pbytes /syn_sized. destruct (syn_meta 𝔄); [done|..]; eauto. }
      have Hsz := syn_pbytes_size 𝔄. rewrite Hn /= in Hsz. rewrite Hn /= length_fmap Hsz.
      exact Hl0. }
    clear FIX. destruct b; [|by apply Hst].
    destruct (decide (syn_sized (tstructₛ s l))) as [Hs|Hs];
      [|exfalso; by eapply (syn_fbytes_unsized R x fbs Hs); [right|]].
    destruct (syn_meta_tstruct_sized _ _ Hs) as [L' HL].
    rewrite /syn_pbytes HL. apply Hst.
    apply (syn_fbytes_meta_eq R (𝔄:=tstructₛ s l) (𝔅:=structₛ L' l) x x fbs HL); [|done].
    cbn [syn_fval]. by rewrite (syn_pmeta_sized x Hs).
  - assert (∀ (i: fin (length l)) (y: ~~(l !!ₗ i)) fbs,
      syn_fbytes R y fbs → pb_sem (syn_pbytes (l !!ₗ i)) (fb_erase <$> fbs)) as Hall.
    { clear x fbs Hfb Hlen. induction l as [|𝔄0 l IH]; intros i; [inv_fin i|].
      inv_fin i; [apply FIX|apply IH]. }
    clear FIX.
    replace x with (of_xsum (to_xsum x)) in Hfb; last by rewrite semi_iso'.
    destruct (to_xsum x) as [i y]. simpl in Hfb.
    destruct Hfb as (Hl & fv & Hfv & Hrep). rewrite syn_fval_pinj in Hfv.
    apply fmap_Some in Hfv as (fy & Hfy & ->). rewrite syn_mty_enum in Hrep.
    apply frepr_enum_iff in Hrep as (_ & Hd & _ & _ & vm & o & tg & Hvm & Hp & _).
    destruct (enum_vars_lookup e l i) as [tg' Hv]. rewrite Nat2Z.id Hv in Hvm.
    injection Hvm as <- <- <-.
    change (pb_sem (PBEnum (enum_discr e l) (zip (enum_ly e l).(el_vars).*1 (syn_pbytes <$> l))
      (enum_size e l)) (fb_erase <$> fbs)).
    apply pb_sem_enum. split; [exact Hlen|].
    exists i, (enum_offset e l i), (syn_pbytes (l !!ₗ i)). split_and!.
    + destruct (el_vars_pb_lookup e l i) as [tg'' Hv'].
      move: Hv'. rewrite /el_vars_pb !lookup_zip_with !list_lookup_fmap llookup_lookup /=.
      by destruct ((enum_ly e l).(el_vars) !! _) as [[??]|]; simpl; [intros [= -> _]|].
    + done.
    + rewrite syn_pbytes_size /list_slice -fmap_drop -fmap_take. apply (Hall i y).
      split; [rewrite /list_slice length_take length_drop Hl syn_bsize_enum; have := enum_offset_bound e l i; lia|].
      by exists fy.
  - clear FIX. exfalso. apply (syn_fbytes_unsized R x fbs); [apply syn_sized_slice|by right|exact Hfb].
Qed.

(** *** Enums: the rest of the bytes is plain, and so are the bytes of the payload at the
    reads of the discriminator ([enum_ly_valid]). *)

(** The bytes of the payload at the reads of the discriminator are plain: a read in the
    payload is at a valid read of its possible bytes, which are defined. *)
Lemma discr_valid_payload {EL 𝔄l} R (i: fin (length 𝔄l)) (y: ~~(𝔄l !!ₗ i)) fp offset it j :
  syn_fbytes R y fp → (offset, it) ∈ discr_reads (enum_discr EL 𝔄l) →
  (offset ≤ j < offset + int_size it)%nat →
  (enum_offset EL 𝔄l i ≤ j < enum_offset EL 𝔄l i + syn_bsize (𝔄l !!ₗ i))%nat →
  ∃ b, fp !! (j - enum_offset EL 𝔄l i)%nat = Some (inr b).
Proof.
  intros Hfp Hr Hj Hjp. destruct (enum_ly_valid EL 𝔄l) as [Hu _].
  destruct (el_vars_pb_lookup EL 𝔄l i) as [tg Hv].
  destruct (discr_uniform_pb_read _ _ _ _ _ _ Hu Hr (elem_of_list_lookup_2 _ _ _ Hv))
    as [Hdisj|[Ho [[lo hi] Hrd]]]; simpl in *.
  { rewrite syn_pbytes_size in Hdisj. lia. }
  have Hb := syn_pbytes_sound R y fp Hfp.
  destruct (pb_read_sound _ _ _ _ _ _ Hb Hrd) as (z & Hz & _).
  apply (bytes_reader_erase_plain _ _ _ _ Hz). lia.
Qed.

Lemma syn_fbytes_enum {EL 𝔄l} R (i: fin (length 𝔄l)) (y: ~~(𝔄l !!ₗ i)) fbs :
  syn_fbytes (𝔄:=enumₛ EL 𝔄l) R (pinj i y) fbs ↔
  ∃ b1 fp b2, fbs = (inr <$> b1) ++ fp ++ (inr <$> b2) ∧ enum_rest_ok EL 𝔄l i b1 b2 ∧
    syn_fbytes R y fp.
Proof.
  have Hb := enum_offset_bound EL 𝔄l i. destruct (enum_vars_lookup EL 𝔄l i) as [tg Hv].
  have Hwfi := syn_mty_wf (𝔄l !!ₗ i).
  rewrite /syn_fbytes syn_fval_pinj syn_bsize_enum syn_mty_enum.
  set o := enum_offset EL 𝔄l i in Hb Hv |- *. set n := syn_bsize (𝔄l !!ₗ i) in Hb |- *. split.
  - intros (Hlen & fv & Hfv & Hrep).
    destruct (syn_fval y) as [fy|] eqn:Hfy; [|done]. simpl in Hfv. injection Hfv as <-.
    apply frepr_enum_iff in Hrep as (_ & Hd & _ & _ & vm & o' & tg' & Hvm & Hp & Hpad).
    rewrite Nat2Z.id Hv in Hvm. injection Hvm as <- <- <-.
    change (mty_size (syn_mty (𝔄l !!ₗ i))) with n in Hp. change (mty_size (syn_mty (𝔄l !!ₗ i))) with n in Hpad.
    destruct (plain_fbytes (take o fbs)) as [b1 Hb1].
    { intros j fb. rewrite lookup_take_Some. intros [Hj ?]. apply (Hpad _ fb Hj). lia. }
    destruct (plain_fbytes (drop (o + n) fbs)) as [b2 Hb2].
    { intros j fb. rewrite lookup_drop. intros Hj. apply (Hpad _ fb Hj). lia. }
    have Hsplit : fbs = take o fbs ++ list_slice o n fbs ++ drop (o + n) fbs.
    { by rewrite /list_slice -{1}(take_drop o fbs) -{1}(take_drop n (drop o fbs)) drop_drop. }
    have Hl1 : length b1 = o.
    { rewrite -(length_fmap (@inr positive abyte) b1) -Hb1 length_take. lia. }
    have Hl2 : length b2 = (enum_size EL 𝔄l - (o + n))%nat.
    { rewrite -(length_fmap (@inr positive abyte) b2) -Hb2 length_drop. lia. }
    have Hls : length (list_slice o n fbs) = n.
    { rewrite /list_slice length_take length_drop. lia. }
    exists b1, (list_slice o n fbs), b2. split; [by rewrite -Hb1 -Hb2|]. split.
    + split_and!; [done|lia|]. exists (fb_erase <$> list_slice o n fbs).
      split; [by rewrite length_fmap|]. split.
      * intros offset it lo hi z _ Ho Hvr%syn_pbytes_le_mty Hz. have Hbd := mty_vread_bound _ _ _ _ Hwfi Hvr.
        change (enum_offset EL 𝔄l i) with o in Ho, Hvr, Hbd.
        change (mty_size (syn_mty (𝔄l !!ₗ i))) with n in Hbd.
        rewrite bytes_reader_payload in Hz; [|lia|rewrite length_fmap; lia].
        rewrite Hl1 in Hz.
        destruct (frepr_vread _ _ _ _ _ _ _ _ Hwfi Hp Hvr) as (z' & Hz' & ?);
          [by apply (bytes_reader_erase_plain _ _ _ _ Hz)|].
        rewrite Hz' in Hz. by injection Hz as ->.
      * rewrite -Hd [in fb_erase <$> fbs]Hsplit Hb1 Hb2 !fmap_app !fb_erase_plain. done.
    + split; [done|]. by exists fy.
  - intros (b1 & fp & b2 & -> & Hr & Hfp).
    have Hr' := Hr. destruct Hr as (H1 & H2 & _). have Hfp' := Hfp.
    destruct Hfp as (Hlp & fy & Hfy & Hp).
    split; [rewrite !length_app !length_fmap; lia|].
    rewrite Hfy. eexists. split; [done|]. apply frepr_enum_iff.
    split; [rewrite !length_app !length_fmap; lia|].
    split.
    { rewrite !fmap_app !fb_erase_plain.
      apply enum_rest_discr; [done|by rewrite length_fmap|].
      intros offset it lo hi Hr Ho Hvr%syn_pbytes_le_mty. have Hbd := mty_vread_bound _ _ _ _ Hwfi Hvr.
      change (enum_offset EL 𝔄l i) with o in Ho, Hvr, Hbd, H1.
      change (mty_size (syn_mty (𝔄l !!ₗ i))) with n in Hbd.
      rewrite bytes_reader_payload; [|lia|rewrite length_fmap; lia]. rewrite H1.
      apply (frepr_vread _ _ _ _ _ _ _ _ Hwfi Hp Hvr). intros j Hj.
      rewrite (_ : j = (o + j) - o)%nat; [|lia].
      apply (discr_valid_payload (EL:=EL) R i y fp offset it); [done|done|lia|lia]. }
    split; [lia|]. split.
    { intros offset it j fb Hr Hj Hfb. destruct (decide (j < o)%nat).
      - rewrite lookup_app_l in Hfb; [|rewrite length_fmap; lia].
        rewrite list_lookup_fmap in Hfb. destruct (b1 !! _); simplify_eq/=. by eexists.
      - rewrite lookup_app_r in Hfb; [|rewrite length_fmap; lia].
        rewrite length_fmap H1 in Hfb. destruct (decide (j < o + n)%nat).
        + rewrite lookup_app_l in Hfb; [|lia].
          destruct (discr_valid_payload (EL:=EL) R i y fp offset it j) as [b Hbb]; [done|done|lia|lia|].
          rewrite Hbb in Hfb. injection Hfb as <-. by eexists.
        + rewrite lookup_app_r in Hfb; [|lia]. rewrite list_lookup_fmap in Hfb.
          destruct (b2 !! _); simplify_eq/=. by eexists. }
    exists (syn_mty (𝔄l !!ₗ i)), o, tg. rewrite Nat2Z.id Hv. split; [done|].
    change (mty_size (syn_mty (𝔄l !!ₗ i))) with n. split.
    + have ->: o = length ((inr <$> b1) : list (positive + abyte)) by rewrite length_fmap H1.
      rewrite /list_slice drop_app_length.
      by rewrite -Hlp take_app_length.
    + intros j fb Hj Hn. destruct (decide (j < o)%nat).
      * rewrite lookup_app_l in Hj; [|rewrite length_fmap; lia].
        rewrite list_lookup_fmap in Hj. destruct (b1 !! _); simplify_eq/=. by eexists.
      * rewrite lookup_app_r in Hj; [|rewrite length_fmap; lia].
        rewrite lookup_app_r in Hj; [|rewrite length_fmap; lia].
        rewrite list_lookup_fmap in Hj. destruct (b2 !! _); simplify_eq/=. by eexists.
Qed.


(** * Slices of the bytes of a node

The pins of a byte state ([prfn_bpins_t]) and the chunks of an unfolded union read the bytes
of a child at its offset ([fslice]): a sized child at its offset and size, an unsized tail
from its offset on. *)

(** The bytes of a child of type [𝔅] at the offset [o] of the bytes [bs] of its node. *)
Definition fslice (o: nat) (𝔅: syn_type) (bs: list fbyte) : list fbyte :=
  list_slice o (syn_bsize 𝔅) bs.


Lemma enum_offsets_nth EL 𝔄l (i: nat) : nth i (enum_offsets EL 𝔄l) 0%nat = enum_offset EL 𝔄l i.
Proof.
  rewrite /enum_offsets /enum_offset. revert i. generalize (el_vars (enum_ly EL 𝔄l)) as vs.
  induction vs as [|v vs IH]; intros [|j]; try done. apply IH.
Qed.

Section offset_maps.
  Context {A: Type} {F G: A → Type}.

  (** The conjunctions of [psum_map_offset], [popt_map_offset] and [pmap_offset]. *)
  Fixpoint psum_all_offset (P: ∀ X, nat → F X → Prop) {Xl} (offsets: list nat) : psum F Xl → Prop :=
    match Xl with
    | [] => λ _, True
    | _ :: _ => λ s, match s with
        | inl a => P _ (default 0%nat (head offsets)) a
        | inr s' => psum_all_offset P (tail offsets) s'
        end
    end.
  Fixpoint popt_all_offset (P: ∀ X, nat → F X → Prop) {Xl} (offsets: list nat) :
      plist (λ X, option (F X)) Xl → Prop :=
    match Xl with
    | [] => λ _, True
    | _ :: _ => λ '(o -:: xl'),
        match o with Some a => P _ (default 0%nat (head offsets)) a | None => True end ∧
        popt_all_offset P (tail offsets) xl'
    end.
  Fixpoint pall_offset (P: ∀ X, nat → F X → Prop) {Xl} (offsets: list nat) : plist F Xl → Prop :=
    match Xl with
    | [] => λ _, True
    | _ :: _ => λ '(x -:: xl'), P _ (default 0%nat (head offsets)) x ∧ pall_offset P (tail offsets) xl'
    end.

  Lemma psum_all_offset_pinj (P: ∀ X, nat → F X → Prop) {Xl: list A} offsets i x :
    psum_all_offset P offsets (@pinj _ F Xl i x) ↔ P _ (nth (fin_to_nat i) offsets 0%nat) x.
  Proof.
    revert offsets. induction Xl as [|X Xl IH]; intros offsets; [inv_fin i|].
    revert x. inv_fin i; [by destruct offsets|]. intros j x. simpl.
    rewrite IH. destruct offsets; [|done].
    have Hn: ∀ n, nth n (@nil nat) 0%nat = 0%nat by intros [].
    change (tail (@nil nat)) with (@nil nat). rewrite Hn. done.
  Qed.

End offset_maps.

(** The chunks [rc] of a union with the bytes at [o, o + length fb) replaced by [fb]
    ([design_docs/union-cells-and-byte-prophecies.md], §6.3). *)
Definition union_merge_at (chs: list (nat * nat)) (rc: list (list fbyte)) (o: nat)
    (fb: list fbyte) : list (list fbyte) :=
  zip_with (λ ch c, imap (λ j b,
      if decide (o ≤ ch.1 + j < o + length fb)%nat then default b (fb !! (ch.1 + j - o)%nat)
      else b) c) chs rc.

(** The chunks [rc] of a union with field [i] at the bytes [fb]. *)
Definition union_merge (UL: union_layout) (𝔄l: syn_typel) (rc: list (list fbyte))
    (i: fin (length 𝔄l)) (fb: list fbyte) : list (list fbyte) :=
  union_merge_at (union_chs UL 𝔄l) rc (union_offset UL 𝔄l i) fb.

Global Arguments union_merge_at : simpl never.
Global Arguments union_merge : simpl never.

Lemma union_merge_at_fchunks chs bs o fb :
  (o + length fb ≤ length bs)%nat →
  union_merge_at chs (fchunks chs bs) o fb = fchunks chs (list_inserts o fb bs).
Proof.
  intros Hl. rewrite /union_merge_at /fchunks.
  induction chs as [|[o' n] chs IH]; [done|]. simpl. f_equal; [|done].
  apply list_eq=> j. rewrite list_lookup_imap /list_slice /=.
  destruct (decide (j < n)) as [Hj|Hj]; last first.
  { rewrite !lookup_take_ge; [done|lia|lia]. }
  rewrite !lookup_take // !lookup_drop.
  destruct (decide (o' + j < length bs)) as [Hb|Hb]; last first.
  { rewrite !lookup_ge_None_2 //; rewrite ?length_inserts; lia. }
  destruct (lookup_lt_is_Some_2 bs (o' + j)) as [b Hb']; [done|]. rewrite Hb' /=.
  destruct (decide (o ≤ o' + j < o + length fb)) as [Hin|Hin].
  - rewrite list_lookup_inserts //.
    destruct (lookup_lt_is_Some_2 fb (o' + j - o)) as [b' ->]; [lia|]. done.
  - destruct (decide (o' + j < o)).
    + by rewrite list_lookup_inserts_lt.
    + rewrite list_lookup_inserts_ge; [done|lia].
Qed.

(** Some fancy bytes of the value [x] (at some well-formed registry). *)
Definition syn_fbytes_ok {𝔄} (x: ~~𝔄) (fbs: list fbyte) : Prop :=
  ∃ R, reg_wf R ∧ syn_fbytes R x fbs.

(** ** The fancy bytes of a value at its value-dependent MiniRust type

[syn_vfbytes_ok x fbs]: [fbs] are fancy bytes of the value [x] at its value-dependent MiniRust
type [syn_vmty x] (at some well-formed registry), [syn_vbsize x] bytes. These are the bytes of
the pointee of a box ([bx_fbs], [design_docs/box-bytes.md]); [vbytes_frz ty l x fbs]
([typing/own.v]) gives them ([syn_vfbytes_ok_vmty]). For a sized type they are
[syn_fbytes_ok] ([syn_vfbytes_ok_sized]). *)
Definition syn_vfbytes_ok {𝔄} (x: ~~𝔄) (fbs: list fbyte) : Prop :=
  ∃ R, reg_wf R ∧ length fbs = syn_vbsize x ∧
    ∃ fv, syn_fval x = Some fv ∧ frepr R (syn_vmty x) fbs (fv_top fv).

(** A value represented at its value-dependent MiniRust type has the size [syn_vbsize] (a
    slice of unsized elements has no representation). *)
Lemma syn_vbsize_vmty {𝔄} R (x: ~~𝔄) fbs fv :
  reg_wf R → frepr R (syn_vmty x) fbs fv → syn_vbsize x = mty_size (syn_vmty x).
Proof.
  intros HR Hr. destruct (decide (syn_sized 𝔄)) as [Hs|Hs].
  { by rewrite syn_vbsize_sized // syn_vmty_sized. }
  destruct (syn_unsized _ Hs) as [[𝔅 ->]|[[m ->]|[(L & 𝔄l & ->)|[[m ->]|[𝔐 ->]]]]]; [|done|done|done|done].
  destruct (decide (syn_sized 𝔅)) as [H𝔅|H𝔅].
  - by rewrite syn_vmty_slice // mty_size_array.
  - exfalso. move: Hr. rewrite /syn_vmty /syn_sized /= in H𝔅 |- *.
    destruct (syn_meta 𝔅); try done; intros Hr; simpl in Hr; by eapply frepr_never_false.
Qed.

Lemma syn_vfbytes_ok_vmty {𝔄} (x: ~~𝔄) fbs :
  syn_vfbytes_ok x fbs ↔ ∃ R, reg_wf R ∧ length fbs = mty_size (syn_vmty x) ∧
    ∃ fv, syn_fval x = Some fv ∧ frepr R (syn_vmty x) fbs (fv_top fv).
Proof.
  split; intros (R & HR & Hl & fv & Hx & Hr); exists R; (split; [done|]);
    (split; [|by exists fv]); rewrite Hl; [|symmetry]; by eapply syn_vbsize_vmty.
Qed.

Lemma syn_vfbytes_ok_sized {𝔄} (x: ~~𝔄) fbs :
  syn_sized 𝔄 → syn_vfbytes_ok x fbs ↔ syn_fbytes_ok x fbs.
Proof.
  intros Hs. have Hk : syn_kind 𝔄 ≠ MKVtable by rewrite syn_kind_sized.
  rewrite /syn_vfbytes_ok /syn_fbytes_ok /syn_fbytes syn_vbsize_sized // syn_vmty_sized //.
  split; intros (R & HR & Hl & fv & Hfv & Hr); exists R; (split; [done|]); (split; [done|]);
    exists fv; (split; [done|]); [by rewrite (syn_fval_top x fv) in Hr|by rewrite (syn_fval_top x fv)].
Qed.

(** The fancy bytes of a value are those of its image by a byte inclusion. *)
Lemma syn_vfbytes_ok_bincl {𝔄 𝔅} (f: 𝔄 →ₛ 𝔅) (x: ~~𝔄) fbs :
  syn_sized 𝔄 → syn_sized 𝔅 → syn_bincl f → syn_vfbytes_ok x fbs ↔ syn_vfbytes_ok (f ~~$ₛ x) fbs.
Proof.
  intros H𝔄 H𝔅 (_ & Hb & _). rewrite !syn_vfbytes_ok_sized // /syn_fbytes_ok.
  by setoid_rewrite Hb.
Qed.

(** The canonical bytes of a value that has a MiniRust value: the plain bytes of its encoding
    (the bytes that a typed store writes). *)
Definition syn_venc {𝔄} (x: ~~𝔄) : option (list fbyte) :=
  (λ w, inr <$> encode_value (syn_mty 𝔄) w) <$> syn_val x.

(** The chunks of the bytes of a union, with field [i] changed. *)
Lemma union_merge_fchunks UL 𝔄l (i: fin (length 𝔄l)) (b1 b2 fp fb: list fbyte) :
  length b1 = union_offset UL 𝔄l i → length fb = length fp →
  union_merge UL 𝔄l (union_fchunks UL 𝔄l (b1 ++ fp ++ b2)) i fb =
    union_fchunks UL 𝔄l (b1 ++ fb ++ b2).
Proof.
  intros Hb1 Hfb. rewrite /union_merge /union_fchunks union_merge_at_fchunks.
  - rewrite -Hb1 list_inserts_mid //.
  - rewrite !length_app. lia.
Qed.

(** * Byte states ([design_docs/btree-removal.md])

  The byte state of a region ([btree], [typing/lstate.v]) has the fancy bytes of the region
  (up to the next pointer) and the marks of its reserved leaves. Slicing a byte state keeps
  the slice of the bytes and erases the marks. *)

Definition bt_norm (t: btree) : btree := bt_leaf (bt_bytes t).
Definition bt_slice (o n: nat) (t: btree) : btree := bt_leaf (list_slice o n (bt_bytes t)).
Definition tslice (o: nat) (𝔅: syn_type) (t: btree) : btree := bt_slice o (syn_bsize 𝔅) t.

(** The byte states of nodes: fields at offsets over padding, a payload between two rests,
    two byte states side by side, and a concatenation. *)
Definition bt_fill (offsets: list nat) (ts: list btree) (base: list fbyte) : btree :=
  BT (fill_fields (zip offsets (bt_bytes <$> ts)) base)
    (fill_fields (zip offsets (bt_marks <$> ts)) (replicate (length base) None)).
Definition bt_mid (b1: list fbyte) (t: btree) (b2: list fbyte) : btree :=
  BT (b1 ++ bt_bytes t ++ b2)
    (replicate (length b1) None ++ bt_marks t ++ replicate (length b2) None).
Definition bt_app (t1 t2: btree) : btree :=
  BT (bt_bytes t1 ++ bt_bytes t2) (bt_marks t1 ++ bt_marks t2).
Definition bt_concat (ts: list btree) : btree :=
  BT (concat (bt_bytes <$> ts)) (concat (bt_marks <$> ts)).

Lemma list_inserts_replicate_none {A} o k n :
  list_inserts o (replicate k (@None A)) (replicate n None) = replicate n None.
Proof.
  apply list_eq=> j. destruct (decide (j < n)) as [Hj|Hj]; last first.
  { rewrite (proj1 (lookup_replicate_None _ _ _)); [|lia].
    apply lookup_ge_None_2. rewrite length_inserts length_replicate. lia. }
  rewrite lookup_replicate_2 //. destruct (decide (o ≤ j < o + k)) as [Hin|Hout].
  - rewrite list_lookup_inserts; [|rewrite length_replicate; lia|by rewrite length_replicate].
    rewrite lookup_replicate_2 //. lia.
  - destruct (decide (j < o)).
    + rewrite list_lookup_inserts_lt // lookup_replicate_2 //.
    + rewrite list_lookup_inserts_ge ?length_replicate; [|lia]. by rewrite lookup_replicate_2.
Qed.

Lemma fill_fields_none {A} (ins: list (nat * list (option A))) n :
  Forall (λ e, e.2 = replicate (length e.2) None) ins →
  fill_fields ins (replicate n None) = replicate n None.
Proof.
  induction 1 as [|[o mk] ins Hmk _ IH]; [done|]. simpl in *.
  by rewrite IH Hmk list_inserts_replicate_none.
Qed.

Section btree.
  Implicit Types (t: btree).

  (** The marks of the byte states of nodes. *)
  Lemma length_bt_marks t : length (bt_marks t) = length (bt_bytes t).
  Proof. rewrite /bt_marks length_take length_app length_replicate. lia. Qed.
  Lemma bt_marks_BT b m : length m = length b → bt_marks (BT b m) = m.
  Proof. intros H. rewrite /bt_marks /= -H take_app_length //. Qed.
  Lemma bt_marks_leaf bs : bt_marks (bt_leaf bs) = replicate (length bs) None.
  Proof. apply bt_marks_BT, length_replicate. Qed.
  Lemma bt_marks_fill offsets ts base :
    bt_marks (bt_fill offsets ts base) = fill_fields (zip offsets (bt_marks <$> ts)) (replicate (length base) None).
  Proof. apply bt_marks_BT. by rewrite !length_fill_fields length_replicate. Qed.
  Lemma bt_marks_mid b1 t b2 :
    bt_marks (bt_mid b1 t b2) = replicate (length b1) None ++ bt_marks t ++ replicate (length b2) None.
  Proof. apply bt_marks_BT. by rewrite /= !length_app !length_replicate length_bt_marks. Qed.
  Lemma bt_marks_app t1 t2 : bt_marks (bt_app t1 t2) = bt_marks t1 ++ bt_marks t2.
  Proof. apply bt_marks_BT. by rewrite /= !length_app !length_bt_marks. Qed.
  Lemma length_concat_marks ts : length (concat (bt_marks <$> ts)) = length (concat (bt_bytes <$> ts)).
  Proof. induction ts as [|t ts IH]; [done|]. by rewrite /= !length_app IH length_bt_marks. Qed.
  Lemma bt_marks_concat ts : bt_marks (bt_concat ts) = concat (bt_marks <$> ts).
  Proof. apply bt_marks_BT, length_concat_marks. Qed.

  (** A payload between two rests. *)
  Lemma bt_slice_mid b1 t b2 :
    bt_slice (length b1) (length (bt_bytes t)) (bt_mid b1 t b2) = bt_norm t.
  Proof. by rewrite /bt_slice /bt_mid /bt_norm /= /list_slice drop_app_length take_app_length. Qed.

  (** Two byte states side by side. *)
  Lemma bt_slice_app_l o n t1 t2 : (o + n ≤ length (bt_bytes t1))%nat →
    bt_slice o n (bt_app t1 t2) = bt_slice o n t1.
  Proof.
    intros Hl. rewrite /bt_slice /=. f_equal.
    rewrite /list_slice drop_app_le; [|lia]. rewrite take_app_le //. rewrite length_drop. lia.
  Qed.
  Lemma bt_slice_app_r o n t1 t2 : (length (bt_bytes t1) ≤ o)%nat →
    bt_slice o n (bt_app t1 t2) = bt_slice (o - length (bt_bytes t1)) n t2.
  Proof. intros Hl. rewrite /bt_slice /=. f_equal. by rewrite /list_slice drop_app_ge. Qed.

  (** A concatenation of byte states of the same length. *)
  Lemma bt_concat_cons t ts : bt_concat (t :: ts) = bt_app t (bt_concat ts).
  Proof. rewrite /bt_concat /bt_app /= bt_marks_concat //. Qed.

  Lemma bt_concat_app ts1 ts2 : bt_concat (ts1 ++ ts2) = bt_app (bt_concat ts1) (bt_concat ts2).
  Proof. rewrite /bt_concat /bt_app /= !bt_marks_concat !fmap_app !concat_app //. Qed.

  Lemma bt_slice_concat_uniform n ts j t :
    Forall (λ t, length (bt_bytes t) = n) ts → ts !! j = Some t →
    bt_slice (j * n) n (bt_concat ts) = bt_norm t.
  Proof.
    intros Hl. revert j. induction Hl as [|t' ts Ht' _ IH]; intros j Hj; [done|].
    rewrite bt_concat_cons. destruct j as [|j].
    - injection Hj as <-. rewrite bt_slice_app_l; [|lia].
      rewrite Nat.mul_0_l -Ht' /bt_slice /bt_norm /list_slice drop_0 take_ge //.
    - rewrite bt_slice_app_r; [|lia]. simpl in Hj.
      rewrite (_: (S j * n - length (bt_bytes t'))%nat = (j * n)%nat); [|lia]. by apply IH.
  Qed.

  (** Fields at their offsets, over the padding. *)
  Lemma bt_slice_fill_zip (fs: list (nat * mty)) (offsets: list nat) (ts: list btree) base j o m t :
    fs.*1 = offsets → fields_disjoint fs → Forall (λ f, f.1 + mty_size f.2 ≤ length base)%nat fs →
    Forall2 (λ f t, length (bt_bytes t) = mty_size f.2) fs ts →
    fs !! j = Some (o, m) → ts !! j = Some t →
    bt_slice o (mty_size m) (bt_fill offsets ts base) = bt_norm t.
  Proof.
    intros Hoffsets Hdisj Hb Hlen Hj Ht.
    have Hle := Forall2_lookup_lr _ _ _ _ _ _ Hlen Hj Ht. simpl in Hle.
    have Hoj : offsets !! j = Some o by rewrite -Hoffsets list_lookup_fmap Hj.
    rewrite /bt_slice /bt_norm. f_equal. rewrite /bt_fill /= -Hle.
    apply (list_slice_fill_fields _ _ j).
    - by rewrite lookup_zip_with Hoj list_lookup_fmap Ht.
    - intros k' o' e' Hk' Hk. rewrite lookup_zip_with -Hoffsets !list_lookup_fmap in Hk.
      destruct (fs !! k') as [[o2 m2]|] eqn:Hf2; [|by simpl in Hk].
      destruct (ts !! k') as [t2|] eqn:Ht2; [|by simpl in Hk]. simpl in Hk. injection Hk as <- <-.
      rewrite (Forall2_lookup_lr _ _ _ _ _ _ Hlen Hf2 Ht2) Hle.
      simpl. have := Hdisj k' j o2 m2 o m Hk' Hf2 Hj. lia.
    - rewrite Hle. by apply (Forall_lookup_1 _ _ _ _ Hb Hj).
  Qed.

  (** The byte states of nodes of leaves are leaves. *)
  Lemma bt_fill_leaves offsets (fbss: list (list fbyte)) base :
    bt_fill offsets (bt_leaf <$> fbss) base = bt_leaf (fill_fields (zip offsets fbss) base).
  Proof.
    have Hm : fill_fields (zip offsets (bt_marks <$> (bt_leaf <$> fbss))) (replicate (length base) None) =
        replicate (length (fill_fields (zip offsets fbss) base)) None.
    { rewrite length_fill_fields. apply fill_fields_none. apply Forall_lookup=> k [o mk] Hk.
      rewrite lookup_zip_with !list_lookup_fmap in Hk.
      destruct (offsets !! k), (fbss !! k); simplify_eq/=. by rewrite bt_marks_leaf length_replicate. }
    rewrite /bt_fill -list_fmap_compose. rewrite Hm. rewrite /bt_leaf. f_equal.
    f_equal. f_equal. rewrite -{2}(list_fmap_id fbss). by apply list_fmap_ext.
  Qed.
  Lemma bt_mid_leaf b1 bs b2 : bt_mid b1 (bt_leaf bs) b2 = bt_leaf (b1 ++ bs ++ b2).
  Proof. rewrite /bt_mid bt_marks_leaf /bt_leaf /= -!replicate_add !length_app. done. Qed.
  Lemma bt_concat_leaves (fbss: list (list fbyte)) :
    bt_concat (bt_leaf <$> fbss) = bt_leaf (concat fbss).
  Proof.
    rewrite /bt_concat /bt_leaf -!list_fmap_compose list_fmap_id. f_equal.
    induction fbss as [|fb fbss IH]; [done|].
    rewrite /= IH length_app replicate_add. f_equal. apply bt_marks_leaf.
  Qed.
End btree.

(** The length of the bytes of a node of a refinement: the size of a sized type, the number
    of elements times their size for a slice of sized elements (or of no elements), the size
    of the value for a structured struct. *)
Definition prfn_blen {𝔄} (r: prfn 𝔄) (bs: list fbyte) : Prop :=
  match 𝔄 return prfn 𝔄 → Prop with
  | sliceₛ 𝔅 => λ r, match r with
      | inr es => syn_sized 𝔅 ∨ es = [] → length bs = (length es * syn_bsize 𝔅)%nat
      | inl _ => True
      end
  | gstructₛ L u 𝔄l => λ r, match r with
      | inr _ => length bs = syn_vbsize (prfn_wit r)
      | inl _ => syn_sized (gstructₛ L u 𝔄l) → length bs = syn_bsize (gstructₛ L u 𝔄l)
      end
  | _ => λ _, syn_sized 𝔄 → length bs = syn_bsize 𝔄
  end r.

Lemma prfn_blen_sized {𝔄} (r: prfn 𝔄) bs : syn_sized 𝔄 → prfn_blen r bs → length bs = syn_bsize 𝔄.
Proof.
  destruct 𝔄; try (intros ? H; by apply H); [|by intros Hs; apply syn_sized_slice in Hs].
  intros Hs. destruct r as [lr|rs]; [by intros H; apply H|]. intros ->. by apply syn_vbsize_sized.
Qed.

Lemma prfn_blen_inl {𝔄} (lr: place_rfn 𝔄) bs :
  (syn_sized 𝔄 → length bs = syn_bsize 𝔄) → prfn_blen (inl lr) bs.
Proof. destruct 𝔄; done. Qed.

(** The length of the bytes of a structured struct. *)
Lemma prfn_blen_struct {L u 𝔄l} (rs: plist (λ 𝔅, prfn 𝔅) 𝔄l) bs :
  prfn_blen (𝔄:=gstructₛ L u 𝔄l) (inr rs) bs ↔ length bs = syn_vbsize (prfn_wit (𝔄:=gstructₛ L u 𝔄l) (inr rs)).
Proof. done. Qed.

(** * The pins of a byte state ([design_docs/union-cells-and-byte-prophecies.md], §13.4)

  [prfn_bpins_t r t π]: at each prophetic leaf ([PlaceProph x₀ f fb]) of the refinement [r]
  of a region, the slice of the bytes of [t] at the leaf is [fb π]. In a node of a unique
  borrow ([ltype_bown]), the unblocked leaves are at their current values ([lty_rok]), so the
  prophetic leaves are the blocked leaves, whose byte states are pinned to their byte
  prophecies ([uniq_blocked_owned_b]). The children are read at their offsets; a region ends
  at a pointer (the pointee of a box has its own byte state, [own_bnode]), and a struct with
  an unsized tail has no pins. *)
Definition place_rfn_bpin_at {𝔄} (lr: place_rfn 𝔄) (bs: list fbyte) (π: proph_asn) : Prop :=
  match lr with PlaceProph _ _ fb => bs = fb π | PlaceIn _ => True end.

Fixpoint prfn_bpins_t {𝔄} : prfn 𝔄 → btree → proph_asn → Prop :=
  match 𝔄 return prfn 𝔄 → btree → proph_asn → Prop with
  | enumₛ EL 𝔅l => λ r t π, match r with
      | inl lr => place_rfn_bpin_at lr (bt_bytes t) π
      | inr s => psum_all_offset (λ X o r', prfn_bpins_t (𝔄:=X) r' (tslice o X t) π) (enum_offsets EL 𝔅l) s
      end
  | unionₛ UL 𝔅l => λ r t π, match r with
      | inl lr => place_rfn_bpin_at lr (bt_bytes t) π
      | inr s => popt_all_offset (λ X o r', prfn_bpins_t (𝔄:=X) r' (tslice o X t) π) (union_offsets UL 𝔅l) s.2
      end
  | gstructₛ L u 𝔅l => λ r t π, match r with
      | inl lr => place_rfn_bpin_at lr (bt_bytes t) π
      | inr rs => if u then True else
          pall_offset (λ X o r', prfn_bpins_t (𝔄:=X) r' (tslice o X t) π) (struct_goffsets L u 𝔅l PMThin) rs
      end
  | sliceₛ 𝔅 => λ r t π, match r with
      | inl lr => place_rfn_bpin_at lr (bt_bytes t) π
      | inr es => syn_sized 𝔅 → ∀ j e, es !! j = Some e →
          prfn_bpins_t e (tslice (j * syn_bsize 𝔅) 𝔅 t) π
      end
  | _ => λ r t π, match r with inl lr => place_rfn_bpin_at lr (bt_bytes t) π | inr _ => True end
  end.

Lemma prfn_bpins_t_inl {𝔄} (lr: place_rfn 𝔄) t π :
  prfn_bpins_t (inl lr) t π = place_rfn_bpin_at lr (bt_bytes t) π.
Proof. by destruct 𝔄. Qed.

Lemma prfn_bpins_t_in {𝔄} (x: ~~𝔄) t π : prfn_bpins_t (inl (PlaceIn x)) t π.
Proof. by rewrite prfn_bpins_t_inl. Qed.

(** The facts of the byte state of the body of a unique borrow whose core is a compound place
    ([cpd_body]): its dependencies and its pins. *)
Definition prfn_bok {𝔄} (r: prfn 𝔄) (tπ: proph btree) : Prop :=
  prfn_bdep r tπ ∧ ∀ π, prfn_bpins_t r (tπ π) π.

Lemma prfn_bok_in {𝔄} (x: ~~𝔄) tπ t : (∀ π, tπ π = t) → prfn_bok (inl (PlaceIn x)) tπ.
Proof. intros Hb. split; [by eapply prfn_bdep_const|]. intros π. apply prfn_bpins_t_in. Qed.

Lemma prfn_bok_const {𝔄} (r: prfn 𝔄) tπ t :
  (∀ π, tπ π = t) → (∀ π, prfn_bpins_t r t π) → prfn_bok r tπ.
Proof. intros Hb Hp. split; [by eapply prfn_bdep_const|]. intros π; rewrite Hb; apply Hp. Qed.

Lemma prfn_bpins_t_fields_in {𝔄l} L (xs: plist (~~) 𝔄l) t π :
  prfn_bpins_t (prfn_fields_in L xs) t π.
Proof.
  rewrite /prfn_fields_in /=. generalize (struct_offsets L 𝔄l) as offsets.
  induction 𝔄l as [|𝔄 𝔄l IH]; intros offsets; [done|]. destruct xs as [x xs].
  split; [apply prfn_bpins_t_in|apply IH].
Qed.

(** The pins only see the bytes. *)
Lemma prfn_bpins_t_norm {𝔄} (r: prfn 𝔄) t π : prfn_bpins_t r (bt_norm t) π ↔ prfn_bpins_t r t π.
Proof. destruct 𝔄; destruct r; reflexivity. Qed.

(** The place refinement of a refinement, for the leaf view of the body of a unique borrow
    whose core is a compound place ([leaf_contents] in [typing/uniq_util.v]). *)
Definition prfn_place_b {𝔄} (r: prfn 𝔄) : place_rfn 𝔄 :=
  match r with inl lr => lr | inr _ => PlaceProph (prfn_wit r) (prfn_den r) (λ _, []) end.

Lemma prfn_place_b_den {𝔄} (r: prfn 𝔄) : place_rfn_den (prfn_place_b r) = prfn_den r.
Proof. destruct r; [by rewrite prfn_den_inl|done]. Qed.

(** As [prfn_place_b], at the denotation [vπ]. *)
Definition prfn_place_v {𝔄} (r: prfn 𝔄) (vπ: proph 𝔄) : place_rfn 𝔄 :=
  match r with inl lr => lr | inr _ => PlaceProph (prfn_wit r) vπ (λ _, []) end.

(** [vπ] is the denotation of the refinement [r] (the value of the controller of the body of
    a unique borrow, [uniq_gbody]). *)
Definition prfn_den_ok {𝔄} (r: prfn 𝔄) (vπ: proph 𝔄) : Prop := ∀ π, vπ π = prfn_den r π.

Lemma prfn_den_ok_inl {𝔄} (lr: place_rfn 𝔄) vπ :
  prfn_den_ok (inl lr) vπ ↔ ∀ π, vπ π = place_rfn_den lr π.
Proof. by rewrite /prfn_den_ok prfn_den_inl. Qed.

Lemma prfn_den_ok_inl_1 {𝔄} (lr: place_rfn 𝔄) vπ :
  prfn_den_ok (inl lr) vπ → ∀ π, vπ π = place_rfn_den lr π.
Proof. apply prfn_den_ok_inl. Qed.

Lemma prfn_place_v_ok {𝔄} (r: prfn 𝔄) vπ :
  prfn_den_ok r vπ → place_rfn_den (prfn_place_v r vπ) = vπ.
Proof. intros Hd. destruct r as [lr|]; [|done]. fun_ext=> π. by rewrite Hd prfn_den_inl. Qed.

(** Two byte states with the same bytes. *)
Definition bt_agree (tπ tπ': proph btree) : Prop := ∀ π, bt_bytes (tπ' π) = bt_bytes (tπ π).

Lemma bt_agree_refl tπ : bt_agree tπ tπ.
Proof. done. Qed.

(** * Shared values

  [prfn_sval r y]: [y] is a value of the refinement [r] as it is in memory, for a refinement
  without prophetic leaves: its leaves are current values ([PlaceIn y]); the nested unique
  borrows with a structured refinement have the location, the referent ([prfn_sval] again) and
  the prophecy variable of [r], at any depths and index (the refinement of a unique borrow does
  not keep them, [typing/ltype.v]); the unfolded boxes have the location and the bytes of [r]
  (the current bytes of the pointee, [design_docs/exact-bytes.md] §2.1) and a shared value of
  the pointee; the unfolded unions have the chunks of [r] (which agree with the current bytes
  of the fields) and a shared value of each valid field (and the same valid fields). It is the value of a place shared as a whole
  ([ShrBlocked lt α], [design_docs/shrblocked-lty.md] §2.4); without nested unique borrows with
  a structured refinement it is the witness of [r] ([prfn_sval_nu],
  [lty_rfn_sval_exact] of [typing/lty_wf.v]). *)
Fixpoint prfn_sval {𝔄} : prfn 𝔄 → ~~𝔄 → Prop :=
  match 𝔄 return prfn 𝔄 → ~~𝔄 → Prop with
  | uniq_borₛ 𝔅 => λ r y, match r with
      | inl lr => lr = PlaceIn y
      | inr (l', r', ξi) => match y with
          (l, y0, ξ, _, _, _) => l = l' ∧ prfn_sval r' y0 ∧ ξ = ξi end
      end
  | boxₛ 𝔅 => λ r y, match r with
      | inl lr => lr = PlaceIn y
      | inr (l', bs, r') => y.1 = (l', bs) ∧ prfn_sval r' y.2
      end
  | enumₛ _ 𝔅l => λ r y, match r with
      | inl lr => lr = PlaceIn y
      | inr s =>
          (fix go (𝔅l: list syn_type) :
              psum (λ 𝔅, prfn 𝔅) 𝔅l → psum (~~) 𝔅l → Prop :=
             match 𝔅l return psum (λ 𝔅, prfn 𝔅) 𝔅l → psum (~~) 𝔅l → Prop with
             | [] => λ _ _, False
             | 𝔅 :: 𝔅l' => λ s y, match s, y with
                 | inl r', inl y' => prfn_sval r' y'
                 | inr s', inr y' => go 𝔅l' s' y'
                 | _, _ => False
                 end
             end) 𝔅l s y
      end
  | unionₛ UL 𝔅l => λ r y, match r with
      | inl lr => lr = PlaceIn y
      | inr s => y.1 = s.1 ∧
          (fix go (𝔅l: list syn_type) :
              plist (λ 𝔅, option (prfn 𝔅)) 𝔅l → plist (λ 𝔅, option (~~𝔅)) 𝔅l → Prop :=
             match 𝔅l return plist (λ 𝔅, option (prfn 𝔅)) 𝔅l → plist (λ 𝔅, option (~~𝔅)) 𝔅l → Prop with
             | [] => λ _ _, True
             | 𝔅 :: 𝔅l' => λ rs ys,
                 match phd rs, phd ys with
                 | Some r', Some z => prfn_sval r' z
                 | None, None => True
                 | _, _ => False
                 end ∧ go 𝔅l' (ptl rs) (ptl ys)
             end) 𝔅l s.2 y.2
      end
  | gstructₛ _ _ 𝔅l => λ r y, match r with
      | inl lr => lr = PlaceIn y
      | inr rs =>
          (fix go (𝔅l: list syn_type) : plist (λ 𝔅, prfn 𝔅) 𝔅l → plist (~~) 𝔅l → Prop :=
             match 𝔅l return plist (λ 𝔅, prfn 𝔅) 𝔅l → plist (~~) 𝔅l → Prop with
             | [] => λ _ _, True
             | 𝔅 :: 𝔅l' => λ rs ys, prfn_sval (phd rs) (phd ys) ∧ go 𝔅l' (ptl rs) (ptl ys)
             end) 𝔅l rs y
      end
  | sliceₛ 𝔅 => λ r y, match r with
      | inl lr => lr = PlaceIn y
      | inr es => Forall2 (λ r' y', prfn_sval r' y') es y
      end
  | _ => λ r y, match r with inl lr => lr = PlaceIn y | inr e => match e with end end
  end.

Lemma prfn_sval_inl {𝔄} (lr: place_rfn 𝔄) y : prfn_sval (inl lr) y ↔ lr = PlaceIn y.
Proof. by destruct 𝔄. Qed.

Lemma prfn_sval_in {𝔄} (x y: ~~𝔄) : prfn_sval (inl (PlaceIn x)) y ↔ y = x.
Proof. rewrite prfn_sval_inl. split; [by intros [= ->]|by intros ->]. Qed.

Lemma prfn_sval_in_refl {𝔄} (x: ~~𝔄) : prfn_sval (inl (PlaceIn x)) x.
Proof. by apply prfn_sval_in. Qed.

(** The fields of a struct. *)
Fixpoint fields_sval {𝔄l} : plist (λ 𝔅, prfn 𝔅) 𝔄l → plist (~~) 𝔄l → Prop :=
  match 𝔄l return plist (λ 𝔅, prfn 𝔅) 𝔄l → plist (~~) 𝔄l → Prop with
  | [] => λ _ _, True
  | 𝔅 :: 𝔅l' => λ rs ys, prfn_sval (phd rs) (phd ys) ∧ fields_sval (ptl rs) (ptl ys)
  end.

Lemma prfn_sval_struct {𝔄l} L u (rs: plist (λ 𝔅, prfn 𝔅) 𝔄l) ys :
  prfn_sval (𝔄:=gstructₛ L u 𝔄l) (inr rs) ys ↔ fields_sval rs ys.
Proof.
  revert rs ys. induction 𝔄l as [|𝔄 𝔄l IH]; intros rs ys; [done|].
  destruct rs as [r rs], ys as [y ys]. simpl. split; intros [? ?]; split; try done; by apply IH.
Qed.

Lemma prfn_sval_sum {EL 𝔄l} i (r: prfn (𝔄l !!ₗ i)) (y: ~~(enumₛ EL 𝔄l)) :
  prfn_sval (prfn_sum (EL:=EL) i r) y ↔ ∃ y', y = pinj i y' ∧ prfn_sval r y'.
Proof.
  rewrite /prfn_sum /=. revert i r y. induction 𝔄l as [|𝔅 𝔄l IH]; intros i; [inv_fin i|].
  inv_fin i.
  - intros r [y'|y']; simpl; [|naive_solver]. split; [by exists y'|]. by intros (? & [= <-] & ?).
  - intros j r [y'|y']; simpl; [naive_solver|].
    etrans; [apply IH|]. split.
    + intros (y'' & -> & ?). by exists y''.
    + intros (y'' & [= ->] & ?). by exists y''.
Qed.

(** A box: its location and bytes, and a shared value of its pointee. *)
Lemma prfn_sval_box {𝔅} l' bs (r: prfn 𝔅) (y: ~~(boxₛ 𝔅)) :
  prfn_sval (𝔄:=boxₛ 𝔅) (inr (l', bs, r)) y ↔ y.1 = (l', bs) ∧ prfn_sval r y.2.
Proof. done. Qed.

(** A union unfolded at field [i]: its chunks, and the shared value of its field. *)
Lemma prfn_sval_union {UL 𝔄l} i rc (r: prfn (𝔄l !!ₗ i)) (y: ~~(unionₛ UL 𝔄l)) :
  prfn_sval (prfn_union (UL:=UL) i rc r) y ↔ ∃ z, prfn_sval r z ∧ y = (rc, ponly i (Some z)).
Proof.
  rewrite /prfn_union /=. destruct y as [c ys]. simpl.
  have Hnone : ∀ 𝔅l (ws: plist (λ 𝔅, option (~~𝔅)) 𝔅l),
    (fix go (𝔅l: list syn_type) :
      plist (λ 𝔅, option (prfn 𝔅)) 𝔅l → plist (λ 𝔅, option (~~𝔅)) 𝔅l → Prop :=
     match 𝔅l return plist (λ 𝔅, option (prfn 𝔅)) 𝔅l → plist (λ 𝔅, option (~~𝔅)) 𝔅l → Prop with
     | [] => λ _ _, True
     | 𝔅 :: 𝔅l' => λ rs ys,
         match phd rs, phd ys with
         | Some r', Some z => prfn_sval r' z
         | None, None => True
         | _, _ => False
         end ∧ go 𝔅l' (ptl rs) (ptl ys)
     end) 𝔅l (pnone 𝔅l) ws ↔ ws = pnone 𝔅l.
  { intros 𝔅l. induction 𝔅l as [|𝔅 𝔅l IH]; intros ws; [by destruct ws|].
    destruct ws as [[z|] ws]; simpl; rewrite ?IH; naive_solver. }
  have Hgo : (fix go (𝔅l: list syn_type) :
      plist (λ 𝔅, option (prfn 𝔅)) 𝔅l → plist (λ 𝔅, option (~~𝔅)) 𝔅l → Prop :=
     match 𝔅l return plist (λ 𝔅, option (prfn 𝔅)) 𝔅l → plist (λ 𝔅, option (~~𝔅)) 𝔅l → Prop with
     | [] => λ _ _, True
     | 𝔅 :: 𝔅l' => λ rs ys,
         match phd rs, phd ys with
         | Some r', Some z => prfn_sval r' z
         | None, None => True
         | _, _ => False
         end ∧ go 𝔅l' (ptl rs) (ptl ys)
     end) 𝔄l (ponly (F:=λ 𝔅, (place_rfn 𝔅 + prfn_struct 𝔅)%type) i (Some r)) ys ↔
    ∃ z, ys = ponly i (Some z) ∧ prfn_sval r z.
  { revert i r ys. induction 𝔄l as [|𝔅 𝔄l IH]; intros i; [inv_fin i|].
    inv_fin i.
    - intros r [[z|] ys]; simpl; rewrite Hnone; [|naive_solver]. split.
      + intros [? ->]. by exists z.
      + intros (z' & [= -> ->] & ?). done.
    - intros j r [[z|] ys]; simpl; rewrite ?IH; [naive_solver|]. split.
      + intros [_ (z & -> & ?)]. by exists z.
      + intros (z & [= ->] & ?). split; [done|]. by exists z. }
  rewrite Hgo. split.
  - intros (-> & z & -> & ?). by exists z.
  - intros (z & ? & [= -> ->]). split; [done|]. by exists z.
Qed.

Lemma prfn_sval_slice {𝔄} (es: list (prfn 𝔄)) ys :
  prfn_sval (𝔄:=sliceₛ 𝔄) (inr es) ys ↔ Forall2 (λ r' y', prfn_sval r' y') es ys.
Proof. done. Qed.

Lemma bmask_merge_none o m acc : bmask_merge o (replicate m None) acc = acc.
Proof.
  apply list_eq=> j. rewrite /bmask_merge list_lookup_imap.
  destruct (acc !! j); [|done]. simpl. case_decide; [|done].
  destruct (replicate m None !! (j - o)%nat) as [[b|]|] eqn:E; [|done|done].
  by apply lookup_replicate in E as [? _].
Qed.

(** A refinement with a shared value has no prophetic leaf, so its mask is empty. *)
Lemma prfn_sval_bmask {𝔄} (r: prfn 𝔄) y n π :
  prfn_sval r y → prfn_bmask r n π = replicate n None.
Proof.
  move: 𝔄 r y n. fix FIX 1. move=> 𝔄 r y n.
  destruct r as [lr|r]; [rewrite prfn_sval_inl; intros ->; by destruct 𝔄|].
  destruct 𝔄; simpl; try (destruct r; fail); try done.
  - intros Hs. apply fill_fields_none.
    match goal with |- context [struct_goffsets ?L ?u ?l ?pm] => generalize (struct_goffsets L u l pm) as offsets end.
    intros offsets. revert offsets r y Hs.
    elim: l=> [|𝔅 𝔅l IH] offsets rs ys /=; [by destruct rs; rewrite zip_with_nil_r|].
    destruct rs as [r' rs], ys as [y ys]. intros [Hs Hss]. destruct offsets as [|o offsets]; [constructor|].
    simpl. constructor; [|by eapply IH]. simpl. erewrite FIX; [|done]. by rewrite length_replicate.
  - revert r y. generalize (enum_offsets e l) as offsets.
    elim: l=> [|𝔅 𝔅l IH] offsets s y /=; [by destruct s|].
    destruct s as [r'|s], y as [y'|y']; try done; intros Hs.
    + rewrite /bmask_at (FIX _ r' y') //. apply list_inserts_replicate_none.
    + by eapply IH.
  - change (list (prfn 𝔄)) in r. intros Hs. apply fill_fields_none.
    apply Forall_lookup=> j [o mk]. rewrite list_lookup_imap.
    destruct (r !! j) as [e|] eqn:He; [|done]. intros [= <- <-]. simpl.
    destruct (Forall2_lookup_l _ _ _ _ _ Hs He) as (y' & _ & Hr).
    erewrite FIX; [|done]. by rewrite length_replicate.
  - destruct r as [rc s]. destruct y as [c ys]. intros (_ & Hs).
    simpl in Hs |- *. revert s ys Hs. generalize (union_offsets u l) as offsets.
    generalize (replicate n (@None fbyte)) as acc.
    elim: l=> [|𝔅 𝔅l IH] acc offsets s ys /=; [done|].
    destruct s as [[r'|] s], ys as [[z|] ys]; simpl; intros [Hz Hs]; try done.
    + rewrite (FIX _ r' z) // bmask_merge_none. by eapply IH.
    + by eapply IH.
Qed.

(** The denotation of a refinement is the prophecy of its shared value. *)
Lemma prfn_sval_den {𝔄} (r: prfn 𝔄) y : prfn_sval r y → ∀ π, prfn_den r π = vπ y π.
Proof.
  move: 𝔄 r y. fix FIX 1. move=> 𝔄 r y.
  destruct r as [lr|r]; [rewrite prfn_sval_inl prfn_den_inl; intros -> π; by destruct 𝔄|].
  destruct 𝔄; simpl; try (destruct r; fail); try done.
  - destruct r as [[l' r'] ξi]. destruct y as [[[[[l y0] ξ] d'] g'] idx].
    intros (-> & Hs & ->) π. simpl. f_equal; [by apply FIX|].
    rewrite /uniq_prvar /uniq_cell_tyi.
    match goal with |- (π (PrVar (_ ↾ ?h1) _)).1 = (π (PrVar (_ ↾ ?h2) _)).1 =>
      generalize h1 h2; intros h1' h2'; by rewrite (proof_irrel h1' h2') end.
  - revert r y. elim: l=> [|𝔅 𝔅l IH] rs ys /=; [intros _ π; by destruct ys, rs|].
    destruct rs as [r' rs], ys as [y ys]. intros [Hs Hss] π. simpl. f_equal; [by apply FIX|].
    by apply IH.
  - revert r y. elim: l=> [|𝔅 𝔅l IH] s y /=; [by destruct s|].
    destruct s as [r'|s], y as [y'|y']; try done; intros Hs π; simpl; f_equal;
      [by apply FIX|by apply IH].
  - intros Hs π. induction Hs as [|r' y' es ys Hr _ IH]; [done|].
    simpl. f_equal; [by apply FIX|by apply IH].
  - destruct r as [rc s]. destruct y as [c ys]. intros [Hc Hs0] π. simpl in Hc |- *. subst c.
    f_equal.
    { rewrite /prfn_uchunks. revert s ys Hs0. generalize rc as acc.
      generalize (union_offsets u l) as offsets. generalize (union_chs u l) as chs.
      elim: l=> [|𝔅 𝔅l IH] chs offsets acc s ys /=; [done|].
      destruct s as [[r'|] s], ys as [[z|] ys]; simpl; intros [Hz Hs]; try done.
      - rewrite (prfn_sval_bmask r' z) // uover_none. by eapply IH.
      - by eapply IH. }
    revert s ys Hs0. elim: l=> [|𝔅 𝔅l IH] s ys /=; [by destruct s, ys|].
    destruct s as [[r'|] s], ys as [[z|] ys]; simpl; intros [Hz Hs]; try done; f_equal;
      try (f_equal; by apply FIX); by apply IH.
  - destruct r as [[l' bs] r']. destruct y as [[l bs'] y']. simpl. intros ([= -> ->] & Hs) π.
    rewrite /prfn_breg (prfn_sval_bmask r' y') // bover_none. simpl. f_equal. by apply FIX.
Qed.

(** [prfn_nu r]: no nested unique borrow of [r] has a structured refinement. The shared value
    of such a refinement is its witness ([prfn_sval_nu]; the shared value of an unfolded union
    has its chunks and its valid entries). *)
Fixpoint prfn_nu {𝔄} : prfn 𝔄 → Prop :=
  match 𝔄 return prfn 𝔄 → Prop with
  | uniq_borₛ 𝔅 => λ r, match r with inl _ => True | inr _ => False end
  | boxₛ 𝔅 => λ r, match r with inl _ => True | inr (_, _, r') => prfn_nu r' end
  | unionₛ _ 𝔅l => λ r, match r with
      | inl _ => True
      | inr s =>
          (fix go (𝔅l: list syn_type) : plist (λ 𝔅, option (prfn 𝔅)) 𝔅l → Prop :=
             match 𝔅l return plist (λ 𝔅, option (prfn 𝔅)) 𝔅l → Prop with
             | [] => λ _, True
             | 𝔅 :: 𝔅l' => λ rs, match phd rs with Some r' => prfn_nu r' | None => True end ∧
                 go 𝔅l' (ptl rs)
             end) 𝔅l s.2
      end
  | enumₛ _ 𝔅l => λ r, match r with inl _ => True | inr s => psum_all (λ _ r', prfn_nu r') s end
  | gstructₛ _ _ 𝔅l => λ r, match r with
      | inl _ => True
      | inr rs =>
          (fix go (𝔅l: list syn_type) : plist (λ 𝔅, prfn 𝔅) 𝔅l → Prop :=
             match 𝔅l return plist (λ 𝔅, prfn 𝔅) 𝔅l → Prop with
             | [] => λ _, True
             | 𝔅 :: 𝔅l' => λ rs, prfn_nu (phd rs) ∧ go 𝔅l' (ptl rs)
             end) 𝔅l rs
      end
  | sliceₛ 𝔅 => λ r, match r with inl _ => True | inr es => Forall (λ r', prfn_nu r') es end
  | _ => λ _, True
  end.

Lemma prfn_nu_inl {𝔄} (lr: place_rfn 𝔄) : prfn_nu (inl lr).
Proof. by destruct 𝔄. Qed.

Lemma prfn_nu_struct {𝔄l} L u (rs: plist (λ 𝔅, prfn 𝔅) 𝔄l) :
  prfn_nu (𝔄:=gstructₛ L u 𝔄l) (inr rs) ↔ pforall (λ _ r, prfn_nu r) rs.
Proof.
  induction 𝔄l as [|𝔄 𝔄l IH]; [done|]. destruct rs as [r rs]. simpl.
  split; intros [? Hr]; split; try done; by apply IH.
Qed.

Lemma prfn_nu_sum {EL 𝔄l} i (r: prfn (𝔄l !!ₗ i)) : prfn_nu (prfn_sum (EL:=EL) i r) ↔ prfn_nu r.
Proof. rewrite /prfn_sum /=. by rewrite (psum_all_pinj_eq (λ _ r', prfn_nu r')). Qed.

Lemma prfn_nu_union {UL 𝔄l} rc (rs: plist (λ 𝔅, option (prfn 𝔅)) 𝔄l) :
  prfn_nu (𝔄:=unionₛ UL 𝔄l) (inr (rc, rs)) ↔ ∀ j r, rs -!! j = Some r → prfn_nu r.
Proof.
  revert rs. induction 𝔄l as [|𝔅 𝔄l IH]; intros rs; [split; [intros _ j; inv_fin j|done]|].
  destruct rs as [o rs]. specialize (IH rs).
  change (prfn_nu (𝔄:=unionₛ UL (𝔅 :: 𝔄l)) (inr (rc, o -:: rs))) with
    (match o with Some r' => prfn_nu r' | None => True end ∧ prfn_nu (𝔄:=unionₛ UL 𝔄l) (inr (rc, rs))).
  rewrite IH. split.
  - intros [Ho Hs] j. inv_fin j; [by intros r [= ->]|]. intros j. apply Hs.
  - intros H. split; [destruct o as [r|]; [by apply (H 0%fin)|done]|]. intros j. apply (H (FS j)).
Qed.

(** The shared value of a refinement without structured unique borrows is its witness. *)
Lemma prfn_sval_nu {𝔄} (r: prfn 𝔄) y : prfn_nu r → prfn_sval r y → y = prfn_wit r.
Proof.
  move: 𝔄 r y. fix FIX 1. move=> 𝔄 r y.
  destruct r as [lr|r]; [rewrite prfn_wit_inl prfn_sval_inl; by intros _ ->|].
  destruct 𝔄; simpl; try (destruct r; fail); try done.
  - revert r y. elim: l=> [|𝔅 𝔅l IH] rs ys /=; [intros _ _; by destruct ys, rs|].
    destruct rs as [r' rs], ys as [y ys]. intros [Hn Hns] [Hs Hss]. f_equal; [by apply FIX|].
    by apply IH.
  - revert r y. elim: l=> [|𝔅 𝔅l IH] s y /=; [by destruct s|].
    destruct s as [r'|s], y as [y'|y']; try done; intros Hn Hs.
    + simpl. f_equal. by apply FIX.
    + simpl. f_equal. exact (IH s y' Hn Hs).
  - intros Hn Hs. induction Hs as [|r' y' es ys Hr _ IH]; [done|]. inversion Hn; subst.
    simpl. f_equal; [by apply FIX|by apply IH].
  - destruct r as [rc s]. destruct y as [c ys]. simpl. intros Hn [-> Hs]. f_equal.
    revert s ys Hn Hs. elim: l=> [|𝔅 𝔅l IH] s ys /=; [by destruct ys, s|].
    destruct s as [[r'|] s], ys as [[z|] ys]; simpl; intros [Hn Hns] [Hz Hs]; try done; f_equal;
      [f_equal; by apply FIX|by apply IH|by apply IH].
  - destruct r as [[l' bs] r']. destruct y as [[l bs'] y']. simpl. intros Hn ([= -> ->] & Hs).
    f_equal. by apply FIX.
Qed.

(** * The marks of a region ([design_docs/exact-bytes.md], §8.17)

  A byte tree may mark bytes with their current values ([bt_marks]), which the bytes recorded
  for the region keep (the second pin of [own_bnode]). No leaf of the place types has marks.
  [bmark_ok mk bs]: the bytes [bs] agree with the marks [mk]. *)

Definition bmark_ok (mk: list (option fbyte)) (bs: list fbyte) : Prop := bover mk bs = bs.

Lemma bmark_ok_none n bs : bmark_ok (replicate n None) bs.
Proof. apply bover_none. Qed.

(** [union_merge] is not unfolded by conversion (it computes the union layout). *)
Global Opaque union_merge.
