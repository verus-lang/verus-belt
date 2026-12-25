From iris.proofmode Require Import proofmode.
From lrust.typing Require Import lft_contexts bytes_layout gmb_cells freeable_util base_type.
From lrust.typing Require Export type struct own slice_ty tstruct_fields.
From guarding Require Import guard tactics.
From lrust.lifetime Require Import lifetime_full.
Set Default Proof Using "Type".

(** * Structs whose last field is unsized

[tstruct_ty L (tyl h++ +[tyt]) : type (tstructₛ L (𝔄l ++ [𝔗]))] ([gstruct_ty L true] of
[typing/struct.v]) is a struct with the head fields [tyl], laid out by the head layout [L],
and the last field [tyt], its tail (see [design_docs/layout-meta-and-slices.md], §11 and §13,
MiniRust's [Type::Tuple] with an [unsized_field]). Its value is the [plist] of its fields: the
head is [psepl x] and the tail [plast x]; a pointer to it has the metadata of its tail
([syn_pmeta_tstruct]). The ghost parts are those of the fields.

The struct with a sized tail, [S<T'>], is [tstruct_ty L (tyl h++ +[ty'])]:
its layout puts the tail at the offset of the unsized tail ([tail_sized_layout]). A value of
[S<[T]>] is laid out as [S<[T; n]>] for its length [n]: its bytes are those of the sized
instance ([vbytes_own_tstruct_inst] and the [vbytes_frz]/[vbytes_grd] forms), for the
conversions [tstruct_of_inst]/[tstruct_to_inst] of the values (which change the last
component only). *)

Implicit Type 𝔄 𝔅 𝔗: syn_type.

(** ** Layouts *)

(** The effective head layout of [tstructₛ L (𝔄l ++ [𝔗])], the offset of head field [k], and
    the offset of a tail of alignment [a]. *)
Notation tstruct_lay L 𝔄l := (struct_hlay L (syn_mty <$> 𝔄l)).
Definition tstruct_offset (L: struct_layout) (𝔄l: syn_typel) (k: nat) : nat :=
  default 0%nat ((tstruct_lay L 𝔄l).(sl_offsets) !! k).
Definition tstruct_toffset (L: struct_layout) (𝔄l: syn_typel) (a: nat) : nat :=
  hl_tail_offset (tstruct_lay L 𝔄l) a.
Global Arguments tstruct_offset : simpl never.
Global Arguments tstruct_toffset : simpl never.

Lemma tstruct_lay_wf L 𝔄l : sl_hwf (tstruct_lay L 𝔄l) (syn_mty <$> 𝔄l).
Proof. apply struct_hlay_wf, syn_mty_wf_list. Qed.

Lemma length_tstruct_offsets L 𝔄l : length (tstruct_lay L 𝔄l).(sl_offsets) = length 𝔄l.
Proof. destruct (tstruct_lay_wf L 𝔄l) as [Hl _]. by rewrite Hl length_fmap. Qed.

Lemma syn_unsized_tstruct L 𝔄l 𝔗 : ¬ syn_sized 𝔗 → ¬ syn_sized (tstructₛ L (𝔄l ++ [𝔗])).
Proof. by rewrite syn_sized_tstruct. Qed.
Global Instance tstruct_sized L 𝔄l 𝔗 : Sized 𝔗 → Sized (tstructₛ L (𝔄l ++ [𝔗])).
Proof. by rewrite /Sized syn_sized_tstruct. Qed.

Lemma syn_unsized_tstruct_slice L 𝔄l 𝔅 : ¬ syn_sized (tstructₛ L (𝔄l ++ [sliceₛ 𝔅])).
Proof. apply syn_unsized_tstruct, syn_sized_slice. Qed.

(** The MiniRust type of a struct with a sized tail: the head, and the tail at the tail
    offset. *)
Lemma syn_mty_tstruct_sized L 𝔄l 𝔗 : syn_sized 𝔗 →
  syn_mty (tstructₛ L (𝔄l ++ [𝔗])) =
    sl_mty (tail_sized_layout (tstruct_lay L 𝔄l) (syn_mty 𝔗)) ((syn_mty <$> 𝔄l) ++ [syn_mty 𝔗]).
Proof.
  intros Hs. have Hd := syn_sized_nodyn _ Hs. apply Is_true_true_1 in Hs.
  rewrite {1}/syn_mty syn_meta_tstruct // Hs.
  change (lm_mty (syn_meta (structₛ ?L' ?l))) with (struct_mty L' (syn_mty <$> l)).
  rewrite /struct_mty fmap_app.
  rewrite struct_lay_tail //; [apply tstruct_lay_wf|apply syn_mty_wf].
Qed.

Lemma syn_align_tstruct L 𝔄l 𝔗 :
  lm_hasdyn (syn_meta 𝔗) = false →
  syn_align (tstructₛ L (𝔄l ++ [𝔗])) = hl_full_align (tstruct_lay L 𝔄l) (syn_align 𝔗).
Proof.
  intros Hd. destruct (syn_sized 𝔗) eqn:Hs.
  - by rewrite /syn_align syn_mty_tstruct_sized ?Hs.
  - rewrite /syn_align {1}/syn_mty syn_meta_tstruct // Hs /=. by rewrite lm_align_mty.
Qed.

(** ** Values *)

(** The value of the unsized struct of a value of its sized instance, and back: the last
    component is converted. *)
(** The last component of a [plist] changed by [f]. *)
Definition plast_map {A} {F: A → Type} {Xl X Y} (f: F X → F Y) (xl: plist F (Xl ++ [X]))
    : plist F (Xl ++ [Y]) :=
  psnoc (psepl xl) (f (plast xl)).

Definition tstruct_of_inst {𝔄l 𝔅 n} : plist (~~) (𝔄l ++ [arrayₛ n 𝔅]) → plist (~~) (𝔄l ++ [sliceₛ 𝔅]) :=
  plast_map (X:=arrayₛ n 𝔅) (Y:=sliceₛ 𝔅) array_to_list.
Definition tstruct_to_inst {𝔄l 𝔅} (x: plist (~~) (𝔄l ++ [sliceₛ 𝔅]))
    : plist (~~) (𝔄l ++ [arrayₛ (length (plast x)) 𝔅]) :=
  psnoc (X:=arrayₛ (length (plast x)) 𝔅) (psepl x) (list_to_array (plast x)).

Lemma tstruct_of_to_inst {𝔄l 𝔅} (x: plist (~~) (𝔄l ++ [sliceₛ 𝔅])) :
  tstruct_of_inst (tstruct_to_inst x) = x.
Proof.
  rewrite /tstruct_of_inst /plast_map /tstruct_to_inst psepl_psnoc plast_psnoc array_to_list_to_array.
  apply psnoc_sep.
Qed.

Lemma plast_tstruct_of_inst {𝔄l 𝔅 n} (xs: plist (~~) (𝔄l ++ [arrayₛ n 𝔅])) :
  plast (tstruct_of_inst xs) = array_to_list (plast xs).
Proof. apply plast_psnoc. Qed.
Lemma psepl_tstruct_of_inst {𝔄l 𝔅 n} (xs: plist (~~) (𝔄l ++ [arrayₛ n 𝔅])) :
  psepl (tstruct_of_inst xs) = psepl xs.
Proof. apply psepl_psnoc. Qed.

Lemma length_tstruct_of_inst {𝔄l 𝔅 n} (xs: plist (~~) (𝔄l ++ [arrayₛ n 𝔅])) :
  length (plast (tstruct_of_inst xs)) = n.
Proof. rewrite plast_tstruct_of_inst. apply length_array_to_list. Qed.

(** The value-dependent MiniRust type of a struct with a slice tail is the MiniRust type of
    its sized instance at the length of the tail. *)
Lemma syn_vmty_tstruct_slice {L 𝔄l 𝔅} `{!Sized 𝔅} (x: ~~(tstructₛ L (𝔄l ++ [sliceₛ 𝔅]))) :
  syn_vmty x = syn_mty (tstructₛ L (𝔄l ++ [arrayₛ (length (plast x)) 𝔅])).
Proof.
  rewrite syn_vmty_tstruct; [|by apply syn_kind_nodyn]. rewrite syn_mty_tstruct_sized; [|done].
  by rewrite syn_vmty_slice // -syn_mty_array.
Qed.

Lemma plist_to_list_pmap_app {𝔄l 𝔅l} {U} (f: ∀ 𝔅: syn_type, ~~𝔅 → U) (xs: plist (~~) (𝔄l ++ 𝔅l)) :
  plist_to_list (pmap (G:=λ _, U) f xs) =
    plist_to_list (pmap (G:=λ _, U) f (psepl xs)) ++ plist_to_list (pmap (G:=λ _, U) f (psepr xs)).
Proof. induction 𝔄l as [|𝔄 𝔄l IH]; [done|]. destruct xs as [x xs]. by rewrite /= IH. Qed.

Lemma mapM_id_snoc {A} (os: list (option A)) o :
  mapM id (os ++ [o]) =
    match mapM id os, o with Some vs, Some v => Some (vs ++ [v]) | _, _ => None end.
Proof.
  induction os as [|o' os IH]; simpl; [by destruct o|]. rewrite IH.
  destruct o' as [v'|]; simpl; [|done]. by destruct (mapM id os), o.
Qed.

(** The fancy value of a struct with a tail: those of the head fields and of the tail. *)
Lemma syn_fval_tstruct_eq {L 𝔄l 𝔗} (x: ~~(tstructₛ L (𝔄l ++ [𝔗]))) :
  syn_fval x =
    match mapM id (plist_to_list (pmap (λ _ x0, syn_fval x0) (psepl x))), syn_fval (plast x) with
    | Some fvs, Some fv => Some (FVTuple (fvs ++ [fv]))
    | _, _ => None
    end.
Proof.
  change (syn_fval x) with (FVTuple <$> mapM id (plist_to_list (pmap (λ _ x0, syn_fval x0) x))).
  rewrite plist_to_list_pmap_app.
  have -> : psepr (Yl:=[𝔗]) x = (plast x -:: -[]) by rewrite /plast; destruct (psepr x) as [? []].
  cbn [pmap plist_to_list]. rewrite mapM_id_snoc. by destruct (mapM _ _), (syn_fval (plast x)).
Qed.

Lemma syn_fval_tstruct_of_inst {L 𝔄l 𝔅 n} (xs: ~~(tstructₛ L (𝔄l ++ [arrayₛ n 𝔅]))) :
  syn_fval (𝔄:=tstructₛ L (𝔄l ++ [sliceₛ 𝔅])) (tstruct_of_inst xs) = syn_fval xs.
Proof.
  rewrite !syn_fval_tstruct_eq psepl_tstruct_of_inst plast_tstruct_of_inst.
  by rewrite (syn_fval_array_to_list (plast xs)).
Qed.

Lemma syn_pmeta_tstruct_slice {L 𝔄l 𝔅} (x: ~~(tstructₛ L (𝔄l ++ [sliceₛ 𝔅]))) :
  syn_pmeta x = PMLen (length (plast x)).
Proof. by rewrite syn_pmeta_tstruct. Qed.

Lemma syn_align_tstruct_inst L 𝔄l 𝔅 n `{!Sized 𝔅} :
  syn_align (tstructₛ L (𝔄l ++ [sliceₛ 𝔅])) = syn_align (tstructₛ L (𝔄l ++ [arrayₛ n 𝔅])).
Proof.
  have H1 : lm_hasdyn (syn_meta (sliceₛ 𝔅)) = false by apply syn_kind_nodyn.
  have H2 : lm_hasdyn (syn_meta (arrayₛ n 𝔅)) = false.
  { apply syn_sized_nodyn. by rewrite /syn_sized /= /struct_meta. }
  rewrite !syn_align_tstruct // syn_align_slice // syn_align_array //.
Qed.

(** ** Bytes *)

Section tstruct_bytes.
  Context `{!typeG Σ}.

  Lemma tstruct_ty_vmty_inst {𝔄l 𝔅} `{!Sized 𝔅} H n `{!ArrayLen n} (tyl: typel 𝔄l)
      (ty: type 𝔅) (xs: ~~(tstructₛ H (𝔄l ++ [arrayₛ n 𝔅]))) :
    ty_vmty (tstruct_ty H (tyl h++ +[slice_ty ty])) (tstruct_of_inst xs) =
      ty_mty (tstruct_ty H (tyl h++ +[array_ty n ty])).
  Proof.
    by rewrite -ty_vmty_eq -ty_mty_eq syn_vmty_tstruct_slice length_tstruct_of_inst.
  Qed.

  Lemma tstruct_ty_align_inst {𝔄l 𝔅} `{!Sized 𝔅} H n `{!ArrayLen n} (tyl: typel 𝔄l) (ty: type 𝔅) :
    ty_align (tstruct_ty H (tyl h++ +[slice_ty ty])) =
      ty_align (tstruct_ty H (tyl h++ +[array_ty n ty])).
  Proof. rewrite !ty_align_eq. by apply syn_align_tstruct_inst. Qed.

  Lemma vbytes_frz_tstruct_inst {𝔄l 𝔅} `{!Sized 𝔅} H n `{!ArrayLen n} (tyl: typel 𝔄l)
      (ty: type 𝔅) l (xs: ~~(tstructₛ H (𝔄l ++ [arrayₛ n 𝔅]))) fbs :
    vbytes_frz (tstruct_ty H (tyl h++ +[slice_ty ty])) l (tstruct_of_inst xs) fbs ⊣⊢
      bytes_frz (tstruct_ty H (tyl h++ +[array_ty n ty])) l xs fbs.
  Proof.
    have Hk : syn_kind (tstructₛ H (𝔄l ++ [sliceₛ 𝔅])) ≠ MKVtable by rewrite /= fmap_app last_snoc.
    rewrite vbytes_frz_nodyn // /bytes_frz. setoid_rewrite ty_vfbytes_nodyn; [|done].
    rewrite /ty_fbytes /ty_vsize /ty_bsize tstruct_ty_vmty_inst -!ty_fval_eq
      syn_fval_tstruct_of_inst //.
  Qed.

  (** The bytes of a struct with a slice tail are those of its sized instance. *)
  Lemma vbytes_own_tstruct_inst {𝔄l 𝔅} `{!Sized 𝔅} H n `{!ArrayLen n} (tyl: typel 𝔄l)
      (ty: type 𝔅) l (xs: ~~(tstructₛ H (𝔄l ++ [arrayₛ n 𝔅]))) :
    vbytes_own (tstruct_ty H (tyl h++ +[slice_ty ty])) l (tstruct_of_inst xs) ⊣⊢
      bytes_own (tstruct_ty H (tyl h++ +[array_ty n ty])) l xs.
  Proof. rewrite vbytes_own_frz bytes_own_frz. by setoid_rewrite vbytes_frz_tstruct_inst. Qed.

End tstruct_bytes.

(** A struct with a sized tail has the bytes of the struct with the tail at the tail
    offset. *)
Section tstruct_sized.
  Context `{!typeG Σ}.

  Lemma syn_meta_tstruct_sized_eq L 𝔄l 𝔗 : syn_sized 𝔗 →
    syn_meta (tstructₛ L (𝔄l ++ [𝔗])) =
      syn_meta (structₛ (tail_sized_layout (tstruct_lay L 𝔄l) (syn_mty 𝔗)) (𝔄l ++ [𝔗])).
  Proof.
    intros Hs. have Hd := syn_sized_nodyn _ Hs. apply Is_true_true_1 in Hs.
    by rewrite syn_meta_tstruct // Hs.
  Qed.

End tstruct_sized.

Lemma struct_offsets_tail_sized L 𝔄l 𝔗 :
  struct_offsets (tail_sized_layout (tstruct_lay L 𝔄l) (syn_mty 𝔗)) (𝔄l ++ [𝔗]) =
    (tstruct_lay L 𝔄l).(sl_offsets) ++ [tstruct_toffset L 𝔄l (syn_align 𝔗)].
Proof. rewrite /struct_offsets fmap_app struct_lay_tail //; [apply tstruct_lay_wf|apply syn_mty_wf]. Qed.

(** The bytes of a struct with a slice tail of length [n] outside the tail: its head fields
    and its padding (and its alignment). *)
Section tstruct_split.
  Context `{!typeG Σ}.

  Lemma tyl_lfts_app {𝔄l 𝔅l} (tyl: typel 𝔄l) (tyl': typel 𝔅l) :
    tyl_lfts (tyl h++ tyl') = tyl_lfts tyl ++ tyl_lfts tyl'.
  Proof. induction tyl as [|??? tyl IH]; [done|]. by rewrite /tyl_lfts /= -app_assoc -/(tyl_lfts _) IH. Qed.

  Lemma tstruct_tail_aligned L 𝔄l 𝔅 n l :
    thin_ptr_aligned l (syn_align (structₛ (tail_sized_layout (tstruct_lay L 𝔄l) (syn_mty (arrayₛ n 𝔅)))
      (𝔄l ++ [arrayₛ n 𝔅]))) →
    thin_ptr_aligned (l +ₗ tstruct_toffset L 𝔄l (syn_align 𝔅)) (syn_align 𝔅).
  Proof.
    intros Hal.
    have := thin_ptr_aligned_struct_field _ (𝔄l ++ [arrayₛ n 𝔅]) (length 𝔄l) (arrayₛ n 𝔅) l
      ltac:(by rewrite list_lookup_middle) Hal.
    rewrite /struct_offset struct_offsets_tail_sized lookup_app_r length_tstruct_offsets ?Nat.sub_diag //=.
    by rewrite syn_align_array.
  Qed.

End tstruct_split.
