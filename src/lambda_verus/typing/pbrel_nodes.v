From iris.prelude Require Import prelude.
From lrust.typing Require Import type struct union sum own bytes_layout uniq_util slice_ty tstruct_ty.
From lrust.prophecy Require Import pbrel.
Set Default Proof Using "Type".

(** * The byte relation [pbrel] on the byte nodes of the place types

Pure lemmas: related bytes of the parts compose to related bytes of the whole, in the byte
layouts of the byte nodes of [typing/ltype.v] ([ptr_bcell], [struct_tree], [sum_bnode],
[union_cnode], [elems_tree]), and the pins of their byte states. *)

Implicit Type 𝔄 𝔅: syn_type.

(** ** Pointers *)

Lemma pbrel_box_ptr {𝔄} (v: boxₛ 𝔄) bs :
  ptr_vbytes v.1.1 (sem_pmeta v.2) bs → pbrel v (inr <$> bs).
Proof. intros H. exists bs. split; [done|]. by rewrite -(sem_kind_pmeta v.2). Qed.

Lemma pbrel_uniq_bor_ptr {𝔄} (v: uniq_borₛ 𝔄) l' bs :
  ptr_vbytes l' (sem_pmeta v.1) bs → pbrel v (inr <$> bs).
Proof. intros H. exists l', bs. split; [done|]. by rewrite -(sem_kind_pmeta v.1). Qed.

Lemma pbrel_length {𝔄} `{!Sized 𝔄} (v: 𝔄) fbs : pbrel v fbs → length fbs = syn_bsize 𝔄.
Proof. by apply pbrel_slength. Qed.

(** ** Structs *)

(** The fields [v] are related to the lists [fbss], one by one. *)
Fixpoint pbrels {𝔄l: syn_typel} : plist proph_interp_of_syn_type 𝔄l → list (list fbyte) → Prop :=
  match 𝔄l return plist proph_interp_of_syn_type 𝔄l → list (list fbyte) → Prop with
  | [] => λ _ fbss, fbss = []
  | 𝔄 :: 𝔄l' => λ v fbss, match fbss with
      | fbs :: fbss' => pbrel (phd v) fbs ∧ @pbrels 𝔄l' (ptl v) fbss'
      | [] => False end
  end.

Lemma pbrels_length {𝔄l} (v: plist proph_interp_of_syn_type 𝔄l) fbss :
  pbrels v fbss → length fbss = length 𝔄l.
Proof.
  revert fbss. induction 𝔄l as [|𝔄 𝔄l IH]; intros [|fbs fbss]; simpl; try done.
  intros [_ H]. by rewrite (IH (ptl v) fbss H).
Qed.

Lemma pbrels_sized {𝔄l} (v: plist proph_interp_of_syn_type 𝔄l) fbss :
  Forall (λ 𝔄, Sized 𝔄) 𝔄l → pbrels v fbss →
  Forall2 (λ 𝔄 fbs, length fbs = syn_bsize 𝔄) 𝔄l fbss.
Proof.
  revert fbss. induction 𝔄l as [|𝔄 𝔄l IH]; intros [|fbs fbss]; simpl; try done.
  intros [Hs Hsl]%Forall_cons [H1 H2]. constructor; [by eapply (@pbrel_length 𝔄 Hs)|].
  by apply (IH (ptl v)).
Qed.

(** The fields of [pfields] from their slices. *)
Lemma pfields_lookup {𝔄l} (fs: list (nat * mty)) fbs (v: plist proph_interp_of_syn_type 𝔄l) fbss :
  pbrels v fbss → length fs = length 𝔄l →
  (∀ j f fb, fs !! j = Some f → fbss !! j = Some fb → list_slice f.1 (mty_size f.2) fbs = fb) →
  pfields (@pbrel) fs fbs v.
Proof.
  revert fs fbss. induction 𝔄l as [|𝔄 𝔄l IH]; intros fs fbss Hr Hl Hf.
  - by destruct fs.
  - destruct fs as [|f fs]; [done|]. destruct fbss as [|fb fbss]; [done|]. destruct Hr as [H1 H2].
    simpl. split.
    + by rewrite (Hf 0%nat f fb).
    + apply (IH _ fs fbss); [done|simpl in Hl; lia|]. intros j. apply (Hf (S j)).
Qed.

(** The slices of [fill_fields] at disjoint fields within the base. *)
Lemma list_slice_fill_zip {A} (fs: list (nat * mty)) (offsets: list nat) (es: list (list A)) base j o m e :
  fs.*1 = offsets → fields_disjoint fs → Forall (λ f, f.1 + mty_size f.2 ≤ length base)%nat fs →
  Forall2 (λ f e, length e = mty_size f.2) fs es →
  fs !! j = Some (o, m) → es !! j = Some e →
  list_slice o (mty_size m) (fill_fields (zip offsets es) base) = e.
Proof.
  intros Hoffsets Hdisj Hb Hlen Hj He. have Hle := Forall2_lookup_lr _ _ _ _ _ _ Hlen Hj He.
  simpl in Hle. rewrite -Hle. apply (list_slice_fill_fields _ _ j).
  - rewrite lookup_zip_with -Hoffsets list_lookup_fmap Hj He. done.
  - intros k' o' e' Hk' Hk. rewrite lookup_zip_with -Hoffsets list_lookup_fmap in Hk.
    destruct (fs !! k') as [[o2 m2]|] eqn:Hf2; [|done]. simpl in Hk.
    destruct (es !! k') as [e2|] eqn:He2; [|done]. simpl in Hk. injection Hk as <- <-.
    rewrite (Forall2_lookup_lr _ _ _ _ _ _ Hlen Hf2 He2) Hle.
    simpl. have := Hdisj k' j o2 m2 o m Hk' Hf2 Hj. lia.
  - rewrite Hle. by apply (Forall_lookup_1 _ _ _ _ Hb Hj).
Qed.

(** The padding of [fill_fields] over plain bytes is plain. *)
Lemma pad_plain_fill (fs: list (nat * mty)) (offsets: list nat) (es: list (list fbyte)) bs :
  fs.*1 = offsets → Forall2 (λ f e, length e = mty_size f.2) fs es →
  pad_plain fs (fill_fields (zip offsets es) (inr <$> bs)).
Proof.
  intros Hoffsets Hlen i fb Hi Hni. rewrite lookup_fill_fields_out in Hi.
  - rewrite list_lookup_fmap in Hi. destruct (bs !! i); simplify_eq/=. by eexists.
  - intros k o e Hk. rewrite lookup_zip_with -Hoffsets list_lookup_fmap in Hk.
    destruct (fs !! k) as [[o' m]|] eqn:Hf; [|done]. simpl in Hk.
    destruct (es !! k) as [e'|] eqn:He; [|done]. simpl in Hk. injection Hk as <- <-.
    rewrite (Forall2_lookup_lr _ _ _ _ _ _ Hlen Hf He) /=.
    destruct (decide (i < o' ∨ o' + mty_size m ≤ i)%nat) as [|Hn]; [done|].
    exfalso. apply Hni. exists (o', m). split; [by eapply elem_of_list_lookup_2|simpl; lia].
Qed.

Lemma pbrel_struct_fill_len L 𝔄l (v: structₛ L 𝔄l) (fbss: list (list fbyte)) (bs: list abyte) :
  length bs = struct_size L 𝔄l →
  Forall2 (λ 𝔄 fbs, length fbs = syn_bsize 𝔄) 𝔄l fbss → pbrels v fbss →
  pbrel v (fill_fields (zip (struct_offsets L 𝔄l) fbss) (inr <$> bs)).
Proof.
  intros Hbs Hlen Hr. apply pbrel_gstruct.
  change (lm_vmty (syn_meta (structₛ L 𝔄l)) (sem_pmeta v)) with (syn_mty (structₛ L 𝔄l)).
  rewrite syn_mty_struct.
  have Hoffsets : (struct_fields L 𝔄l).*1 = struct_offsets L 𝔄l.
  { rewrite /struct_fields fst_zip; [done|]. rewrite length_fmap length_struct_offsets. lia. }
  have Hf2 : Forall2 (λ f e, length e = mty_size f.2) (struct_fields L 𝔄l) fbss.
  { rewrite /struct_fields. apply Forall2_lookup. intros k.
    have Hlo := length_struct_offsets L 𝔄l. have Hlf := Forall2_length _ _ _ Hlen.
    rewrite lookup_zip_with list_lookup_fmap.
    destruct (𝔄l !! k) as [𝔄|] eqn:Ha.
    + have [o' Ho] : is_Some (struct_offsets L 𝔄l !! k).
      { apply lookup_lt_is_Some_2. apply lookup_lt_Some in Ha. lia. }
      destruct (Forall2_lookup_l _ _ _ _ _ Hlen Ha) as (fb' & Hf & Hl).
      rewrite Ho Hf /=. by constructor.
    + have Ho : struct_offsets L 𝔄l !! k = None by apply lookup_ge_None; apply lookup_ge_None in Ha; lia.
      have Hf : fbss !! k = None by apply lookup_ge_None; apply lookup_ge_None in Ha; lia.
      rewrite Ho Hf. constructor. }
  split; [by rewrite length_fill_fields length_fmap|]. split; [by apply pad_plain_fill|].
  apply (pfields_lookup _ _ _ fbss); [done|by rewrite /struct_fields length_zip_with length_fmap length_struct_offsets; lia|].
  intros j [o m] fb Hj Hfb. apply (list_slice_fill_zip (struct_fields L 𝔄l) _ fbss _ j); try done.
  - apply struct_fields_disjoint.
  - rewrite length_fmap Hbs. apply struct_fields_bounds.
Qed.

Lemma pbrel_struct_fill L 𝔄l (v: structₛ L 𝔄l) (fbss: list (list fbyte)) (bs: list abyte) :
  Forall (λ 𝔄, Sized 𝔄) 𝔄l → length bs = struct_size L 𝔄l → pbrels v fbss →
  pbrel v (fill_fields (zip (struct_offsets L 𝔄l) fbss) (inr <$> bs)).
Proof. intros Hs Hbs Hr. apply pbrel_struct_fill_len; [done| |done]. by apply (pbrels_sized v). Qed.

(** ** Slices and arrays: the concatenation of the elements *)

Lemma length_concat_uniform {A} n (ls: list (list A)) :
  Forall (λ l, length l = n) ls → length (concat ls) = (length ls * n)%nat.
Proof. induction 1 as [|l ls Hl _ IH]; [done|]. rewrite /= length_app IH Hl. lia. Qed.

Lemma list_slice_concat_uniform {A} n (ls: list (list A)) j l :
  Forall (λ l, length l = n) ls → ls !! j = Some l → list_slice (j * n) n (concat ls) = l.
Proof.
  intros Hls. revert j. induction Hls as [|l0 ls Hl0 Hls IH]; intros j Hj; [done|].
  destruct j as [|j]; simpl in Hj |- *.
  - injection Hj as ->. rewrite list_slice_app_le; [|lia].
    rewrite /list_slice drop_0 -Hl0 take_ge //.
  - rewrite list_slice_app_ge; [|lia]. rewrite Hl0. have ->: (n + j * n - n = j * n)%nat by lia.
    by apply IH.
Qed.

Lemma Forall2_pbrel_length {𝔄} `{!Sized 𝔄} (vs: list 𝔄) fbss :
  Forall2 pbrel vs fbss → Forall (λ l, length l = syn_bsize 𝔄) fbss.
Proof. induction 1; constructor; [by eapply pbrel_length|done]. Qed.

Lemma pbrels_parray {𝔄} n (v: plist proph_interp_of_syn_type (replicate n 𝔄)) fbss :
  Forall2 pbrel (parray_to_list v) fbss → pbrels v fbss.
Proof.
  revert fbss. induction n as [|n IH]; intros fbss Hr.
  - by inversion Hr.
  - destruct v as [y v]. rewrite parray_to_list_cons in Hr.
    apply Forall2_cons_inv_l in Hr as (fb & fbss' & Hy & Hr & ->). split; [done|]. by apply IH.
Qed.

Lemma pbrel_array_concat {𝔄} `{!Sized 𝔄} n (v: arrayₛ n 𝔄) fbss :
  Forall2 pbrel (parray_to_list v) fbss → pbrel v (concat fbss).
Proof.
  intros Hr. pose proof (Forall2_pbrel_length _ fbss Hr) as Hl.
  have Hlen := Forall2_length _ _ _ Hr. rewrite length_parray_to_list in Hlen.
  apply pbrel_gstruct.
  change (lm_vmty (syn_meta (arrayₛ n 𝔄)) (sem_pmeta v)) with (syn_mty (arrayₛ n 𝔄)).
  rewrite syn_mty_struct. split.
  { rewrite -syn_bsize_struct syn_bsize_array (length_concat_uniform _ _ Hl) Hlen. done. }
  split.
  { intros i fb Hi Hni. exfalso. apply Hni.
    have Hil : (i < n * syn_bsize 𝔄)%nat.
    { apply lookup_lt_Some in Hi. rewrite (length_concat_uniform _ _ Hl) in Hi. lia. }
    have Hsz : syn_bsize 𝔄 ≠ 0%nat by lia.
    have Hj : (i / syn_bsize 𝔄 < n)%nat by apply Nat.div_lt_upper_bound; lia.
    exists ((i / syn_bsize 𝔄) * syn_bsize 𝔄, syn_mty 𝔄)%nat. split.
    - apply elem_of_list_lookup. exists (i / syn_bsize 𝔄)%nat.
      rewrite /struct_fields lookup_zip_with struct_offsets_array lookup_array_offsets // /=.
      rewrite list_lookup_fmap lookup_replicate_2 //.
    - simpl. have := Nat.div_mod i (syn_bsize 𝔄) Hsz. have := Nat.mod_upper_bound i (syn_bsize 𝔄) Hsz.
      change (mty_size (syn_mty 𝔄)) with (syn_bsize 𝔄). lia. }
  apply (pfields_lookup _ _ _ fbss); [by apply pbrels_parray| |].
  { by rewrite /struct_fields length_zip_with length_fmap length_struct_offsets; lia. }
  intros j [o m] fb Hj Hfb. have Hjn : (j < n)%nat by apply lookup_lt_Some in Hfb; lia.
  rewrite /struct_fields lookup_zip_with struct_offsets_array lookup_array_offsets // /= in Hj.
  rewrite list_lookup_fmap lookup_replicate_2 // /= in Hj. injection Hj as <- <-.
  by apply list_slice_concat_uniform.
Qed.

Lemma concat_chunks {A} s n (l: list A) :
  length l = (n * s)%nat → concat ((λ j, list_slice (j * s) s l) <$> seq 0 n) = l.
Proof.
  revert l. induction n as [|n IH]; intros l Hl; [by destruct l|].
  rewrite -cons_seq fmap_cons -fmap_S_seq -list_fmap_compose /=.
  rewrite (_: (λ j, list_slice (j * s) s l) ∘ S = (λ j, list_slice (j * s) s (drop s l)));
    last first.
  { fun_ext=> j. by rewrite /= /list_slice drop_drop. }
  rewrite IH; [|rewrite length_drop; simpl in Hl; lia].
  rewrite /list_slice drop_0. apply take_drop.
Qed.

Lemma pbrel_array_of_slice {𝔄} `{!Sized 𝔄} n (v: arrayₛ n 𝔄) fbs :
  pbrel (parray_to_list v : sliceₛ 𝔄) fbs → pbrel v fbs.
Proof.
  intros [Hl Hr]. rewrite length_parray_to_list in Hl.
  rewrite -(concat_chunks (syn_bsize 𝔄) n fbs) //. apply pbrel_array_concat.
  apply Forall2_same_length_lookup. split.
  { by rewrite length_fmap length_seq length_parray_to_list. }
  intros j x c Hx Hc. rewrite list_lookup_fmap lookup_seq_lt in Hc;
    [|apply lookup_lt_Some in Hx; by rewrite length_parray_to_list in Hx].
  simpl in Hc. injection Hc as <-. by apply Hr.
Qed.



(** ** Enums: the rest of the bytes around the payload *)

Lemma pvariant_pinj {𝔄l: syn_typel} (P: ∀ 𝔄: syn_type, 𝔄 → list fbyte → Prop) vars d k fbs
    (i: fin (length 𝔄l)) (y: 𝔄l !!ₗ i) :
  decode_discr d (fb_erase <$> fbs) = Some (Z.of_nat (k + i)) →
  (∃ vm o tg, vars !! (k + i)%nat = Some (vm, o, tg) ∧ rest_plain o (mty_size vm) fbs ∧
    P _ y (list_slice o (mty_size vm) fbs)) →
  pvariant P vars d k fbs (pinj (F:=proph_interp_of_syn_type) i y).
Proof.
  revert k. induction 𝔄l as [|𝔄 𝔄l IH]; intros k; [inv_fin i|].
  inv_fin i.
  - simpl. rewrite Nat.add_0_r. intros Hd Hp. by split.
  - intros j y Hd Hp. simpl. apply IH; by rewrite Nat.add_succ_comm.
Qed.

Lemma pb_sem_length p bs : pb_sem p bs → length bs = pb_size p.
Proof.
  destruct p; simpl; try (by intros [? _]); try done.
  - intros (z & Hz & _). move: Hz. rewrite /decode_int. by case_decide.
  - intros [b Hb]. move: Hb. rewrite /decode_bool. by destruct bs as [|? [|]].
  - intros (l & Hl & _). by apply decode_ptr_Some in Hl as [? _].
Qed.

Lemma rest_plain_app (b1: list abyte) (fp: list fbyte) (b2: list abyte) n :
  length fp = n → rest_plain (length b1) n ((inr <$> b1) ++ fp ++ (inr <$> b2)).
Proof.
  intros Hl i fb Hi Hn. apply lookup_app_Some in Hi as [Hi|[Hle Hi]].
  - rewrite list_lookup_fmap in Hi. destruct (b1 !! i); simplify_eq/=. by eexists.
  - rewrite length_fmap in Hle Hi. apply lookup_app_Some in Hi as [Hi|[Hle' Hi]].
    + exfalso. apply lookup_lt_Some in Hi. lia.
    + rewrite list_lookup_fmap in Hi. destruct (b2 !! _); simplify_eq/=. by eexists.
Qed.

Lemma pbrel_enum_fill_pb EL (𝔄l: syn_typel) (i: fin (length 𝔄l)) (y: 𝔄l !!ₗ i) b1 b2 fp :
  enum_rest_ok EL 𝔄l i b1 b2 → pbrel y fp → pb_sem (syn_pbytes (𝔄l !!ₗ i)) (fb_erase <$> fp) →
  pbrel (pinj i y : enumₛ EL 𝔄l) ((inr <$> b1) ++ fp ++ (inr <$> b2)).
Proof.
  intros Hrest Hy Hpb. have Hrest' := Hrest. destruct Hrest' as (H1 & H2 & _).
  have Hlp : length fp = syn_bsize (𝔄l !!ₗ i).
  { rewrite -syn_pbytes_size -(length_fmap fb_erase). by apply pb_sem_length. }
  apply pbrel_enum.
  change (lm_mty (syn_meta (enumₛ EL 𝔄l))) with (syn_mty (enumₛ EL 𝔄l)). rewrite syn_mty_enum.
  split; [rewrite !length_app !length_fmap; lia|].
  apply (pvariant_pinj _ _ _ 0%nat).
  - rewrite !fmap_app !fb_erase_plain /=. apply enum_rest_discr; [done|by rewrite length_fmap|].
    intros offset it lo hi Hr Ho Hrd.
    destruct (pb_read_sound _ _ _ _ _ _ Hpb Hrd) as (z & Hz & Hzr). exists z. split; [|done].
    have Hl : length (list_slice (offset - enum_offset EL 𝔄l i) (int_size it) (fb_erase <$> fp)) = int_size it.
    { move: Hz. rewrite /bytes_reader /decode_int. by case_decide. }
    rewrite /list_slice length_take length_drop in Hl. apply Nat.min_l_iff in Hl.
    have := pb_read_pos _ _ _ _ Hrd. rewrite length_fmap in Hl.
    intros Hpos. rewrite bytes_reader_payload; [|lia|rewrite length_fmap; lia]. by rewrite H1.
  - destruct (enum_vars_lookup EL 𝔄l i) as [tg Hv]. do 3 eexists. split; [exact Hv|].
    split. { rewrite -H1. apply rest_plain_app. done. }
    rewrite -H1 list_slice_app_ge; [|by rewrite length_fmap]. rewrite length_fmap Nat.sub_diag.
    change (mty_size (syn_mty (𝔄l !!ₗ i))) with (syn_bsize (𝔄l !!ₗ i)).
    by rewrite -Hlp /list_slice drop_0 take_app_length.
Qed.

(** ** The possible bytes of related bytes

The fancy bytes related to a value, with the cells erased, are possible bytes of its type. *)

Lemma pvariant_inv {𝔄l: syn_typel} (P: ∀ 𝔄: syn_type, 𝔄 → list fbyte → Prop) vars d k fbs
    (v: psum proph_interp_of_syn_type 𝔄l) :
  pvariant P vars d k fbs v →
  ∃ (i: fin (length 𝔄l)) (y: 𝔄l !!ₗ i) vm o tg,
    decode_discr d (fb_erase <$> fbs) = Some (Z.of_nat (k + i)) ∧
    vars !! (k + i)%nat = Some (vm, o, tg) ∧ P _ y (list_slice o (mty_size vm) fbs).
Proof.
  revert k. induction 𝔄l as [|𝔄 𝔄l IH]; intros k; [done|]. destruct v as [a|v'].
  - intros (Hd & vm & o & tg & Hv & _ & Hp). exists 0%fin, a, vm, o, tg. simpl.
    rewrite Nat.add_0_r. done.
  - intros (i & y & vm & o & tg & Hd & Hv & Hp)%IH. exists (FS i), y, vm, o, tg. simpl.
    rewrite -Nat.add_succ_comm. done.
Qed.

Lemma pbrel_pb_sem {𝔄} (v: 𝔄) fbs :
  pbrel v fbs → length fbs = syn_bsize 𝔄 →
  pb_sem (syn_pbytes 𝔄) (fb_erase <$> fbs).
Proof.
  move: 𝔄 v fbs. fix FIX 1. move=> 𝔄 v fbs Hr Hlen.
  have Hlen' : length (fb_erase <$> fbs) = syn_bsize 𝔄 by rewrite length_fmap.
  destruct 𝔄;
    try (clear FIX; exact Hlen');
    rewrite ?syn_pbytes_at_thin_ptr ?syn_pbytes_uniq_bor ?syn_pbytes_box ?syn_pbytes_uniq_drop;
    try (clear FIX; destruct Hr as (bs & -> & Hd); rewrite fb_erase_plain;
      exact (mty_pbytes_sound _ _ _ Hd));
    try (clear FIX; destruct Hr as (? & bs & -> & Hd); rewrite fb_erase_plain;
      exact (mty_pbytes_sound _ _ _ Hd));
    try (clear FIX; split; [exact Hlen'|done]).
  - clear FIX. move: Hlen'. rewrite /syn_bsize /syn_pbytes /syn_mty /= -(wf_lm_cell w).
    destruct (proj1_sig _); simpl; rewrite ?mty_size_erase; try done.
  - clear FIX. move: Hlen'. rewrite /syn_bsize /syn_pbytes /syn_mty /= -wf_ulm_uninit.
    by destruct (proj1_sig _).
  - (* structs *)
    assert (∀ L' (x: structₛ L' l), pbrel x fbs → length fbs = syn_bsize (structₛ L' l) →
      pb_sem (syn_pbytes (structₛ L' l)) (fb_erase <$> fbs)) as Hst.
    { clear v Hr Hlen Hlen'. intros L' x Hr Hlen. apply pbrel_gstruct in Hr.
      change (lm_vmty (syn_meta (structₛ L' l)) (sem_pmeta x)) with (syn_mty (structₛ L' l)) in Hr.
      rewrite syn_mty_struct in Hr. destruct Hr as (_ & _ & Hfs).
      change (pb_sem (PBTuple (zip (struct_offsets L' l) (syn_pbytes <$> l)) (struct_size L' l))
        (fb_erase <$> fbs)).
      apply pb_sem_tuple. split; [by rewrite length_fmap -syn_bsize_struct|].
      have Hb := struct_fields_bounds L' l. rewrite -syn_bsize_struct -Hlen /struct_fields in Hb.
      rewrite /struct_fields in Hfs. clear Hlen.
      move: (struct_offsets L' l) x Hfs Hb. induction l as [|𝔄 l IH]; intros [|o offsets] x Hfs Hb;
        simpl in *; try done; try by constructor.
      destruct Hfs as [H0 Hfs]. apply Forall_cons in Hb as [Hb0 Hb].
      constructor; [|by apply (IH offsets (ptl x))].
      change (pb_sem (syn_pbytes 𝔄) (list_slice o (pb_size (syn_pbytes 𝔄)) (fb_erase <$> fbs))).
      rewrite syn_pbytes_size /list_slice -fmap_drop -fmap_take. apply (FIX _ (phd x)); [done|].
      simpl in Hb0. rewrite length_take length_drop. change (mty_size (syn_mty 𝔄)) with (syn_bsize 𝔄) in Hb0.
      lia. }
    clear FIX. destruct b; [|by apply (Hst s v)].
    destruct (decide (syn_sized (tstructₛ s l))) as [Hs|Hs]; last first.
    { move: Hlen'. rewrite /syn_bsize /syn_pbytes /syn_mty. move: Hs. rewrite /syn_sized.
      by destruct (syn_meta (tstructₛ s l)). }
    destruct (syn_meta_tstruct_sized _ _ Hs) as [L' HL].
    rewrite /syn_pbytes HL. apply (Hst L' v); [|by rewrite Hlen /syn_bsize /syn_mty HL].
    apply pbrel_gstruct in Hr. rewrite HL lm_vmty_sized in Hr; [|done].
    apply pbrel_gstruct. rewrite lm_vmty_sized; [|done]. exact Hr.
  - (* enums *)
    assert (∀ (i: fin (length l)) (y: l !!ₗ i) fbs, pbrel y fbs →
      length fbs = syn_bsize (l !!ₗ i) → pb_sem (syn_pbytes (l !!ₗ i)) (fb_erase <$> fbs)) as Hall.
    { clear v fbs Hr Hlen Hlen'. induction l as [|𝔄0 l IH]; intros i; [inv_fin i|].
      inv_fin i; [apply FIX|apply IH]. }
    clear FIX.
    apply pbrel_enum in Hr.
    change (lm_mty (syn_meta (enumₛ e l))) with (syn_mty (enumₛ e l)) in Hr.
    rewrite syn_mty_enum in Hr. destruct Hr as [_ Hv].
    apply pvariant_inv in Hv as (i & y & vm & o & tg & Hd & Hvm & Hy). simpl in Hd, Hvm.
    destruct (enum_vars_lookup e l i) as [tg' Hv]. rewrite Hv in Hvm. injection Hvm as <- <- <-.
    change (pb_sem (PBEnum (enum_discr e l) (zip (enum_ly e l).(el_vars).*1 (syn_pbytes <$> l))
      (enum_size e l)) (fb_erase <$> fbs)).
    apply pb_sem_enum. split; [exact Hlen'|].
    exists i, (enum_offset e l i), (syn_pbytes (l !!ₗ i)). split_and!.
    + destruct (el_vars_pb_lookup e l i) as [tg'' Hv'].
      move: Hv'. rewrite /el_vars_pb !lookup_zip_with !list_lookup_fmap llookup_lookup /=.
      by destruct ((enum_ly e l).(el_vars) !! _) as [[??]|]; simpl; [intros [= -> _]|].
    + done.
    + rewrite syn_pbytes_size /list_slice -fmap_drop -fmap_take. apply (Hall i y); [exact Hy|].
      rewrite length_take length_drop Hlen syn_bsize_enum. have := enum_offset_bound e l i. lia.
  - clear FIX. move: Hlen'. rewrite /syn_bsize /syn_pbytes /syn_mty /= /slice_meta.
    by destruct (syn_meta 𝔄).
Qed.

Lemma pbrel_enum_fill EL (𝔄l: syn_typel) (i: fin (length 𝔄l)) (y: 𝔄l !!ₗ i) b1 b2 fp :
  Sized (𝔄l !!ₗ i) → enum_rest_ok EL 𝔄l i b1 b2 → pbrel y fp →
  pbrel (pinj i y : enumₛ EL 𝔄l) ((inr <$> b1) ++ fp ++ (inr <$> b2)).
Proof.
  intros Hs Hrest Hy. apply pbrel_enum_fill_pb; [done|done|].
  apply (pbrel_pb_sem y); [done|]. by apply (@pbrel_length _ Hs y).
Qed.

(** ** Structs with a tail (and structs in general) *)

(** The generic lemma: a struct whose value-dependent MiniRust type is the tuple [fs]. *)
Lemma pbrel_gstruct_fill L u (𝔄l: syn_typel) (v: gstructₛ L u 𝔄l) fs sz al offsets fbss bs :
  lm_vmty (syn_meta (gstructₛ L u 𝔄l)) (sem_pmeta v) = MTuple fs sz al →
  fs.*1 = offsets → length bs = sz →
  Forall2 (λ f fbs, length fbs = mty_size f.2) fs fbss → pbrels v fbss →
  pbrel v (fill_fields (zip offsets fbss) (inr <$> bs)).
Proof.
  intros Hm Hoffsets Hbs Hlen Hr.
  have Hwf : mty_wf (MTuple fs sz al) by rewrite -Hm; apply lm_wf_vmty, syn_meta_wf.
  apply mty_wf_tuple_inv in Hwf as (Hdisj & Hb & _).
  apply pbrel_gstruct. rewrite Hm. split; [by rewrite length_fill_fields length_fmap|].
  split; [by apply pad_plain_fill|].
  apply (pfields_lookup _ _ _ fbss); [done|by rewrite (Forall2_length _ _ _ Hlen) (pbrels_length v)|].
  intros j [o m] fb Hj Hfb. apply (list_slice_fill_zip fs offsets fbss _ j); try done.
  by rewrite length_fmap Hbs.
Qed.

Lemma Forall2_zip_fst {A B C} (P: A → C → Prop) (offsets: list B) (ms: list A) (ls: list C) :
  length offsets = length ms → Forall2 P ms ls → Forall2 (λ f l, P f.2 l) (zip offsets ms) ls.
Proof.
  intros Hl H. revert offsets Hl. induction H as [|m l ms ls Hm H IH]; intros [|o offsets] Hl;
    simpl in Hl; try lia; [constructor|]. constructor; [done|]. apply IH. lia.
Qed.

(** The value-dependent MiniRust type of a struct with a tail, at a semantic value. *)
Lemma lm_vmty_tstruct L (𝔄l: syn_typel) 𝔗 pm :
  lm_hasdyn (syn_meta 𝔗) = false →
  lm_vmty (syn_meta (tstructₛ L (𝔄l ++ [𝔗]))) pm =
    sl_mty (tail_sized_layout (struct_hlay L (syn_mty <$> 𝔄l)) (lm_vmty (syn_meta 𝔗) pm))
      ((syn_mty <$> 𝔄l) ++ [lm_vmty (syn_meta 𝔗) pm]).
Proof.
  intros Hd. rewrite syn_meta_tstruct //. destruct (syn_sized 𝔗) eqn:Hs; [|done].
  rewrite (lm_vmty_sized (syn_meta 𝔗)); [|by rewrite /syn_sized in Hs; rewrite Hs].
  rewrite /= /struct_mty. rewrite fmap_app.
  apply (f_equal (λ L', sl_mty L' _)), struct_lay_tail; [apply struct_hlay_wf|].
  - apply syn_mty_wf_list.
  - apply syn_mty_wf.
Qed.

Lemma pbrels_snoc {𝔄l: syn_typel} {𝔗} (v: plist proph_interp_of_syn_type (𝔄l ++ [𝔗])) fbss fbst :
  Forall (λ 𝔄, Sized 𝔄) 𝔄l → pbrels v (fbss ++ [fbst]) →
  Forall2 (λ 𝔄 fbs, length fbs = syn_bsize 𝔄) 𝔄l fbss ∧ pbrel (plast v) fbst.
Proof.
  revert fbss. induction 𝔄l as [|𝔄 𝔄l IH]; intros fbss Hs Hr.
  - destruct v as [y []]. destruct fbss as [|f fbss]; simpl in Hr.
    + destruct Hr as [Hy _]. split; [constructor|done].
    + destruct Hr as [_ Hr]. by destruct fbss.
  - apply Forall_cons in Hs as [Hs0 Hs]. destruct v as [y v].
    destruct fbss as [|fb fbss].
    + destruct Hr as [_ Hr]. destruct 𝔄l; simpl in Hr; done.
    + destruct Hr as [Hy Hr]. destruct (IH v fbss Hs Hr) as [H1 H2]. split; [|done].
      constructor; [by apply (@pbrel_length _ Hs0 y)|done].
Qed.

(** A struct with a tail [𝔗]: the head fields (sized) and the tail at the offsets
    [tstruct_goffsets], over the padding [bs] (of the size of the value-dependent MiniRust type
    of the struct); the bytes of the tail have the size of its value-dependent MiniRust type. *)
Lemma pbrel_tstruct_fill L (𝔄l: syn_typel) 𝔗 (v: tstructₛ L (𝔄l ++ [𝔗])) fbss fbst bs :
  lm_hasdyn (syn_meta 𝔗) = false → Forall (λ 𝔄, Sized 𝔄) 𝔄l →
  length bs = mty_size (lm_vmty (syn_meta (tstructₛ L (𝔄l ++ [𝔗]))) (sem_pmeta v)) →
  length fbst = mty_size (lm_vmty (syn_meta 𝔗) (sem_pmeta (plast v))) →
  pbrels v (fbss ++ [fbst]) →
  pbrel v (fill_fields (zip (tstruct_goffsets L (𝔄l ++ [𝔗])) (fbss ++ [fbst])) (inr <$> bs)).
Proof.
  intros Hd Hs Hbs Hlt Hr. have [Hlh _] := pbrels_snoc v fbss fbst Hs Hr.
  set H := struct_hlay L (syn_mty <$> 𝔄l).
  set mt := lm_vmty (syn_meta 𝔗) (sem_pmeta (plast v)).
  have HlH : length H.(sl_offsets) = length (syn_mty <$> 𝔄l).
  { by destruct (struct_hlay_wf L (syn_mty <$> 𝔄l) (syn_mty_wf_list _)) as [? _]. }
  have Hm : lm_vmty (syn_meta (tstructₛ L (𝔄l ++ [𝔗]))) (sem_pmeta v) =
    MTuple (zip (H.(sl_offsets) ++ [hl_tail_offset H (mty_align mt)]) ((syn_mty <$> 𝔄l) ++ [mt]))
      (tail_sized_layout H mt).(sl_size) (tail_sized_layout H mt).(sl_align).
  { by rewrite (sem_pmeta_tstruct v) lm_vmty_tstruct. }
  apply (pbrel_gstruct_fill _ _ _ _ _ _ _ _ _ _ Hm).
  - rewrite fst_zip; [|rewrite !length_app HlH /=; lia].
    rewrite tstruct_goffsets_snoc. rewrite /mt lm_vmty_align // /syn_align /syn_mty lm_align_mty.
    done.
  - by rewrite Hbs Hm.
  - apply (Forall2_zip_fst (λ m (fbs: list fbyte), length fbs = mty_size m)); [rewrite !length_app HlH /=; lia|]. apply Forall2_app.
    + clear -Hlh. induction Hlh; constructor; done.
    + by constructor.
  - done.
Qed.

Lemma pfields_snoc_tail {𝔄l: syn_typel} {𝔗 𝔗': syn_type} (h: plist proph_interp_of_syn_type 𝔄l)
    (t: 𝔗) (t': 𝔗') fs fbs :
  (∀ b, pbrel t' b → pbrel t b) →
  pfields (@pbrel) fs fbs (psnoc h t' : plist proph_interp_of_syn_type (𝔄l ++ [𝔗'])) →
  pfields (@pbrel) fs fbs (psnoc h t : plist proph_interp_of_syn_type (𝔄l ++ [𝔗])).
Proof.
  intros Ht. revert fs. induction 𝔄l as [|𝔄 𝔄l IH]; intros fs.
  - destruct h. destruct fs as [|f fs]; simpl; [done|]. intros [? ?]. split; [by apply Ht|done].
  - destruct h as [a h]. destruct fs as [|f fs]; simpl; [done|]. intros [? ?].
    split; [done|by apply IH].
Qed.

(** Changing the tail of a struct with a tail, at the same value-dependent MiniRust type of
    the tail, along an implication of [pbrel] (e.g. a slice tail unsized from an array,
    [typing/unsize_uniq.v]). *)
Lemma pbrel_tstruct_tail L (𝔄l: syn_typel) (𝔗 𝔗': syn_type) (h: plist proph_interp_of_syn_type 𝔄l)
    (t: 𝔗) (t': 𝔗') fbs :
  lm_hasdyn (syn_meta 𝔗) = false → lm_hasdyn (syn_meta 𝔗') = false →
  lm_vmty (syn_meta 𝔗') (sem_pmeta t') = lm_vmty (syn_meta 𝔗) (sem_pmeta t) →
  (∀ b, pbrel t' b → pbrel t b) →
  pbrel (psnoc h t' : tstructₛ L (𝔄l ++ [𝔗'])) fbs → pbrel (psnoc h t : tstructₛ L (𝔄l ++ [𝔗])) fbs.
Proof.
  intros Hd Hd' Hm Ht. rewrite !pbrel_gstruct !sem_pmeta_tstruct !plast_psnoc !lm_vmty_tstruct // Hm.
  destruct (sl_mty _ _); try done. intros (? & ? & ?). split_and!; [done|done|].
  by eapply pfields_snoc_tail.
Qed.

(** ** The slices of the byte states of the nodes ([typing/bytes_layout.v])

The byte state of a node is that of its children at their offsets: a child whose bytes have
the size of its type, at its offset, is read back by [tslice] (up to its marks, [bt_norm]). *)

Lemma tslice_mid {𝔅} (b1 b2: list fbyte) t :
  length (bt_bytes t) = syn_bsize 𝔅 → tslice (length b1) 𝔅 (bt_mid b1 t b2) = bt_norm t.
Proof. rewrite /tslice. intros <-. apply bt_slice_mid. Qed.

Lemma struct_fields_Forall2 {B} L 𝔄l (bss: list B) (len: B → nat) :
  Forall2 (λ 𝔄 b, len b = syn_bsize 𝔄) 𝔄l bss →
  Forall2 (λ f b, len b = mty_size f.2) (struct_fields L 𝔄l) bss.
Proof.
  intros Hlen. rewrite /struct_fields. apply Forall2_lookup. intros k.
  have Hlo := length_struct_offsets L 𝔄l. have Hlf := Forall2_length _ _ _ Hlen.
  rewrite lookup_zip_with list_lookup_fmap.
  destruct (𝔄l !! k) as [𝔄|] eqn:Ha.
  + have [o' Ho'] : is_Some (struct_offsets L 𝔄l !! k).
    { apply lookup_lt_is_Some_2. apply lookup_lt_Some in Ha. lia. }
    destruct (Forall2_lookup_l _ _ _ _ _ Hlen Ha) as (fb' & Hf & Hl).
    rewrite Ho' Hf /=. by constructor.
  + have Ho' : struct_offsets L 𝔄l !! k = None by apply lookup_ge_None; apply lookup_ge_None in Ha; lia.
    have Hf : bss !! k = None by apply lookup_ge_None; apply lookup_ge_None in Ha; lia.
    rewrite Ho' Hf. constructor.
Qed.

Lemma tslice_struct_fill L 𝔄l (ts: list btree) (bs: list abyte) j 𝔅 o t :
  length bs = struct_size L 𝔄l → Forall2 (λ 𝔄 t, length (bt_bytes t) = syn_bsize 𝔄) 𝔄l ts →
  𝔄l !! j = Some 𝔅 → struct_offsets L 𝔄l !! j = Some o → ts !! j = Some t →
  tslice o 𝔅 (bt_fill (struct_offsets L 𝔄l) ts (inr <$> bs)) = bt_norm t.
Proof.
  intros Hbs Hlen H𝔅 Ho Ht. rewrite /tslice.
  have Hoffsets : (struct_fields L 𝔄l).*1 = struct_offsets L 𝔄l.
  { rewrite /struct_fields fst_zip; [done|]. rewrite length_fmap length_struct_offsets. lia. }
  have Hf2 := struct_fields_Forall2 L 𝔄l ts (λ t, length (bt_bytes t)) Hlen.
  apply (bt_slice_fill_zip (struct_fields L 𝔄l) _ ts _ j o (syn_mty 𝔅)); try done.
  - apply struct_fields_disjoint.
  - rewrite length_fmap Hbs. apply struct_fields_bounds.
  - by rewrite /struct_fields lookup_zip_with Ho list_lookup_fmap H𝔅.
Qed.

(** The bytes of a value related by [pbrel] have the size of its value-dependent MiniRust type,
    and the type is not a trait object (shown for the tails of structs: sized types and
    slices of sized elements). *)
Definition pbrel_vlen_ok (𝔄: syn_type) : Prop :=
  lm_hasdyn (syn_meta 𝔄) = false ∧
  ∀ (v: 𝔄) fbs, pbrel v fbs → length fbs = mty_size (lm_vmty (syn_meta 𝔄) (sem_pmeta v)).

Lemma pbrel_vlen_ok_slice 𝔅 : syn_sized 𝔅 → pbrel_vlen_ok (sliceₛ 𝔅).
Proof.
  intros Hs. split; [by apply syn_kind_nodyn|]. intros v fbs [Hl _]. rewrite Hl. move: Hs.
  rewrite /syn_bsize /syn_mty /syn_sized /=.
  destruct (syn_meta 𝔅); try done; intros _; by rewrite mty_size_array.
Qed.

Lemma pforall_parray_to_list {A} {F: A → Type} {X n} (P: ∀ X, F X → Prop)
    (xs: plist F (replicate n X)) :
  pforall P xs ↔ Forall (P X) (parray_to_list xs).
Proof.
  induction n as [|n IH]; [destruct xs; split; [constructor|done]|]. destruct xs as [x xs].
  rewrite parray_to_list_cons Forall_cons -IH. done.
Qed.

(** * The node laws of the pins of a byte state ([prfn_bpins_t]) *)

Fixpoint pall_list {A B} {F: A → Type} (P: ∀ X, F X → B → Prop) (d: B) {Xl} :
    plist F Xl → list B → Prop :=
  match Xl with
  | [] => λ _ _, True
  | _ :: _ => λ '(x -:: xl) bs, P _ x (default d (head bs)) ∧ pall_list P d xl (tail bs)
  end.

Lemma pall_offset_list {A B} {F: A → Type} (P: ∀ X, nat → F X → Prop) (Q: ∀ X, F X → B → Prop)
    (d: B) {Xl} (offsets: list nat) (bss: list B) (xs: plist F Xl) :
  length offsets = length Xl → length bss = length Xl →
  (∀ j X o b (x: F X), Xl !! j = Some X → offsets !! j = Some o → bss !! j = Some b →
     P X o x ↔ Q X x b) →
  pall_offset P offsets xs ↔ pall_list Q d xs bss.
Proof.
  revert offsets bss. induction Xl as [|X Xl IH]; intros offsets bss Ho Hb H; [done|].
  destruct xs as [x xs], offsets as [|o offsets], bss as [|b bss]; try done.
  simpl in *. f_equiv.
  - by apply (H 0%nat).
  - apply IH; [lia|lia|]. intros j. apply (H (S j)).
Qed.

Lemma prfn_bpins_t_struct_fill L 𝔄l (rs: plist (λ 𝔅, prfn 𝔅) 𝔄l) (ts: list btree)
    (bs: list abyte) π :
  length bs = struct_size L 𝔄l → Forall2 (λ 𝔄 t, length (bt_bytes t) = syn_bsize 𝔄) 𝔄l ts →
  prfn_bpins_t (𝔄:=structₛ L 𝔄l) (inr rs) (bt_fill (struct_offsets L 𝔄l) ts (inr <$> bs)) π ↔
    pall_list (λ X r t, prfn_bpins_t r t π) (bt_leaf []) rs ts.
Proof.
  intros Hbs Hlen. simpl. apply pall_offset_list.
  { apply length_struct_offsets. }
  { symmetry. by apply Forall2_length in Hlen. }
  intros j 𝔅 o t r H𝔅 Ho Hfb. erewrite tslice_struct_fill; try done. apply prfn_bpins_t_norm.
Qed.

Lemma prfn_bpins_t_sum_fill {EL 𝔄l} i (r: prfn (𝔄l !!ₗ i)) (b1 b2: list abyte) t π :
  length b1 = enum_offset EL 𝔄l i → length (bt_bytes t) = syn_bsize (𝔄l !!ₗ i) →
  prfn_bpins_t (prfn_sum (EL:=EL) i r) (bt_mid (inr <$> b1) t (inr <$> b2)) π ↔ prfn_bpins_t r t π.
Proof.
  intros Hb1 Hfp. rewrite /prfn_sum /= psum_all_offset_pinj enum_offsets_nth -Hb1.
  rewrite -(length_fmap (inr : abyte → fbyte) b1) tslice_mid // prfn_bpins_t_norm //.
Qed.

Lemma prfn_bpins_t_slice_concat {𝔅} (es: list (prfn 𝔅)) ts π :
  Forall (λ t, length (bt_bytes t) = syn_bsize 𝔅) ts → length ts = length es →
  Forall2 (λ e t, prfn_bpins_t e t π) es ts →
  prfn_bpins_t (𝔄:=sliceₛ 𝔅) (inr es) (bt_concat ts) π.
Proof.
  intros Hl Hlen HF _ j e Hj. destruct (Forall2_lookup_l _ _ _ _ _ HF Hj) as (t & Hf & Hp).
  rewrite /tslice (bt_slice_concat_uniform _ _ _ _ Hl Hf) prfn_bpins_t_norm. done.
Qed.

Lemma prfn_bpins_t_slice_app {𝔅} (es1 es2: list (prfn 𝔅)) t1 t2 π :
  (syn_sized 𝔅 → length (bt_bytes t1) = (length es1 * syn_bsize 𝔅)%nat) →
  prfn_bpins_t (𝔄:=sliceₛ 𝔅) (inr es1) t1 π → prfn_bpins_t (𝔄:=sliceₛ 𝔅) (inr es2) t2 π →
  prfn_bpins_t (𝔄:=sliceₛ 𝔅) (inr (es1 ++ es2)) (bt_app t1 t2) π.
Proof.
  intros Hl H1 H2 Hs j e Hj. specialize (Hl Hs). rewrite /tslice.
  destruct (decide (j < length es1)) as [Hlt|Hge].
  - rewrite lookup_app_l in Hj; [|done]. rewrite bt_slice_app_l; [|rewrite Hl; nia].
    by apply H1.
  - rewrite lookup_app_r in Hj; [|lia]. rewrite bt_slice_app_r; [|rewrite Hl; nia].
    have -> : (j * syn_bsize 𝔅 - length (bt_bytes t1) = (j - length es1) * syn_bsize 𝔅)%nat.
    { rewrite Hl. nia. }
    by apply H2.
Qed.

Lemma prfn_bpins_t_asslice {𝔅} n (rs: plist (λ 𝔅, prfn 𝔅) (replicate n 𝔅)) t π :
  syn_sized 𝔅 → prfn_bpins_t (𝔄:=sliceₛ 𝔅) (inr (parray_to_list rs)) t π →
  prfn_bpins_t (𝔄:=arrayₛ n 𝔅) (inr rs) t π.
Proof.
  intros Hs H. specialize (H Hs). rewrite /= struct_offsets_array /array_offsets.
  have G: ∀ k (rs: plist (λ 𝔅, prfn 𝔅) (replicate n 𝔅)),
    (∀ j e, parray_to_list rs !! j = Some e → prfn_bpins_t e (tslice ((k + j) * syn_bsize 𝔅) 𝔅 t) π) →
    pall_offset (λ X o (r': prfn X), prfn_bpins_t r' (tslice o X t) π)
      ((λ i, i * syn_bsize 𝔅)%nat <$> seq k n) rs.
  { clear rs H. induction n as [|n IH]; intros k rs' Hrs; [by destruct rs'|]. destruct rs' as [r rs'].
    rewrite parray_to_list_cons in Hrs. simpl. split.
    - have := Hrs 0%nat r eq_refl. by rewrite Nat.add_0_r.
    - apply IH. intros j e Hj. have := Hrs (S j) e Hj. by rewrite Nat.add_succ_r. }
  apply G. intros j e Hj. by apply H.
Qed.
