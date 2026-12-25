(** * Fancy MiniRust values

The values held by cells (see [design_docs/pcell-multibyte-cells.md]; there is no physical
cell heap: the cells are instances of guarded mutable borrows: the registry [R] and its byte-cells only name the
positions of the cells in fancy bytes, for [frepr] in [gcont], [typing/gcont.v]). A _fancy
value_ ([FValue]) is a MiniRust [Value] that may embed cells: [FVCell g] stands for the
current value of the cell [g]. A registry [R : gmap gid (mty * list positive)] records for
each cell its MiniRust type [m_g] (with its pointer types erased, [mty_erase]) and its
byte-cells [cs_g] (one per byte).

- [frepr R m fbs fv]: the _fancy bytes_ [fbs] (each a byte-cell or an abstract byte)
  represent [fv] at the MiniRust type [m]: a cell [FVCell g] must sit at a position whose
  sub-type erases to [m_g] (a tuple field, an enum payload or the whole value: alignment
  requirement A), and occupy exactly the byte-cells [cs_g]; the other parts are plain bytes
  that decode as [decode_value] does.
- [fv_sub], [fv_upd]: sub-values and their replacement; [fb_mix]: fancy bytes with new
  plain bytes. *)
From lrust.lang Require Export minirust.
From stdpp Require Import ssreflect.
Set Default Proof Using "Type".

(** ** Fancy values *)
Inductive FValue : Set :=
| FVInt (z : Z)
| FVBool (b : bool)
| FVPtr (l : thin_ptr)
| FVWPtr (l : thin_ptr) (m : ptr_vmeta)
| FVTuple (fvs : list FValue)
| FVVariant (tag : Z) (data : FValue)
| FVCell (g : positive)
(** A union: its fancy chunks [fcs] (the chunks of its fancy bytes, byte-cells included), and
    its _cell entries_ [ces]: the field index and the fancy value of each valid entry whose
    value embeds cells ([design_docs/union-cells-and-byte-prophecies.md], §3.1). *)
| FVUnion (fcs : list (list (positive + AbstractByte))) (ces : list (nat * FValue))
(** A trait object ([design_docs/vtables.md], §4): the fancy value [fv] of its concrete value,
    tagged with the metadata of its pointers (the vtable pointer [vtable] and the MiniRust type [m]
    of the concrete value), so that the fancy value of a trait object determines its metadata.
    It has no representation as such ([frepr]): the bytes of a trait object are those of [fv],
    and the pointers to it relate their bytes to [fv] ([fv_top]). *)
| FVDyn (vtable : thin_ptr) (m : mty) (fv : FValue).

Lemma FValue_ind' (P : FValue → Prop) :
  (∀ z, P (FVInt z)) → (∀ b, P (FVBool b)) → (∀ l, P (FVPtr l)) → (∀ l m, P (FVWPtr l m)) →
  (∀ fvs, Forall P fvs → P (FVTuple fvs)) →
  (∀ t d, P d → P (FVVariant t d)) → (∀ g, P (FVCell g)) →
  (∀ cs ces, Forall (λ e, P e.2) ces → P (FVUnion cs ces)) →
  (∀ vtable m fv, P fv → P (FVDyn vtable m fv)) →
  ∀ fv, P fv.
Proof.
  intros Hi Hb Hp Hw Ht Hv Hc Hu Hd.
  refine (fix FIX fv := match fv with
    | FVInt z => Hi z | FVBool b => Hb b | FVPtr l => Hp l | FVWPtr l m => Hw l m
    | FVTuple fvs => Ht fvs ((fix go fvs := match fvs return Forall P fvs with
        | [] => @List.Forall_nil _ P | fv :: fvs => @List.Forall_cons _ P fv fvs (FIX fv) (go fvs) end) fvs)
    | FVVariant t d => Hv t d (FIX d)
    | FVCell g => Hc g
    | FVUnion cs ces => Hu cs ces ((fix go ces := match ces return Forall (λ e, P e.2) ces with
        | [] => @List.Forall_nil _ _ | e :: ces => @List.Forall_cons _ (λ e, P e.2) e ces (FIX e.2) (go ces) end) ces)
    | FVDyn vtable m fv => Hd vtable m fv (FIX fv)
    end).
Qed.

Global Instance FValue_inhabited : Inhabited FValue := populate (FVTuple []).

(** A value without cells. *)
Fixpoint fv_lift (v : Value) : FValue :=
  match v with
  | VInt z => FVInt z
  | VBool b => FVBool b
  | VPtr l => FVPtr l
  | VWPtr l m => FVWPtr l m
  | VTuple vs => FVTuple (map fv_lift vs)
  | VVariant t d => FVVariant t (fv_lift d)
  | VUnion cs => FVUnion (map (map inr) cs) []
  end.

(** The groups that a fancy value embeds. *)
Fixpoint fv_cells (fv : FValue) : list positive :=
  match fv with
  | FVTuple fvs => concat (map fv_cells fvs)
  | FVVariant _ d => fv_cells d
  | FVCell g => [g]
  | FVUnion _ ces => concat (map (λ e, fv_cells e.2) ces)
  | FVDyn _ _ fv => fv_cells fv
  | _ => []
  end.

(** The MiniRust value of a fancy value without cells (the inverse of [fv_lift]). *)
Fixpoint fv_unlift (fv : FValue) : option Value :=
  match fv with
  | FVInt z => Some (VInt z)
  | FVBool b => Some (VBool b)
  | FVPtr l => Some (VPtr l)
  | FVWPtr l m => Some (VWPtr l m)
  | FVTuple fvs => VTuple <$> mapM fv_unlift fvs
  | FVVariant t d => VVariant t <$> fv_unlift d
  | FVCell _ => None
  | FVUnion cs [] => VUnion <$> mapM (mapM (λ fb : positive + AbstractByte,
      match fb with inl _ => None | inr b => Some b end)) cs
  | FVUnion _ _ => None
  | FVDyn _ _ _ => None
  end.

(** A fancy value without the tag of a trait object at any depth: the represented fancy values
    ([frepr_nodyn]), and so the values in transit ([gtransit] of [typing/gmb_cells.v]). *)
Fixpoint fv_nodyn (fv : FValue) : bool :=
  match fv with
  | FVTuple fvs => forallb fv_nodyn fvs
  | FVVariant _ d => fv_nodyn d
  | FVUnion _ ces => forallb (λ e, fv_nodyn e.2) ces
  | FVDyn _ _ _ => false
  | _ => true
  end.

Lemma fv_nodyn_lift v : fv_nodyn (fv_lift v).
Proof.
  induction v as [z|b|l|l pm|vs IH|t d IH|cs] using Value_ind'; simpl; try done.
  apply forallb_True, Forall_forall. intros fv Hin.
  apply elem_of_list_In, in_map_iff in Hin as (v & <- & Hv).
  by apply (proj1 (Forall_forall _ _) IH v), elem_of_list_In.
Qed.

(** The fancy value of the bytes of a pointee: without the tag of a trait object. *)
Definition fv_top (fv : FValue) : FValue := if fv is FVDyn _ _ fv' then fv' else fv.

(** The fancy value [fv] of a pointee whose pointers have the metadata [pm]: tagged with the
    metadata if it is that of a trait object. *)
Definition fv_tag (pm : ptr_meta) (fv : FValue) : FValue :=
  if pm is PMVtable vtable m then FVDyn vtable m fv else fv.

Lemma fv_top_lift v : fv_top (fv_lift v) = fv_lift v.
Proof. by destruct v. Qed.
Lemma fv_top_tag_lift pm v : fv_top (fv_tag pm (fv_lift v)) = fv_lift v.
Proof. destruct pm; [apply fv_top_lift..|done]. Qed.

Lemma fv_unlift_lift v : fv_unlift (fv_lift v) = Some v.
Proof.
  induction v as [z|b|l|l pm|vs IH|t d IH|cs] using Value_ind'; simpl; try done.
  - assert (mapM fv_unlift (map fv_lift vs) = Some vs) as ->; [|done].
    induction IH as [|v vs Hv _ IH']; [done|]. by rewrite /= Hv /= IH'.
  - by rewrite IH.
  - assert (∀ c : list AbstractByte, mapM (λ fb : positive + AbstractByte,
      match fb with inl _ => None | inr b => Some b end) (map inr c) = Some c) as Hc.
    { induction c as [|b c IHc]; [done|]. by rewrite /= IHc. }
    assert (mapM (mapM (λ fb : positive + AbstractByte,
      match fb with inl _ => None | inr b => Some b end)) (map (map inr) cs) = Some cs) as ->; [|done].
    induction cs as [|c cs IHcs]; [done|]. by rewrite /= Hc /= IHcs.
Qed.

Lemma fv_unlift_Some fv v : fv_unlift fv = Some v → fv = fv_lift v.
Proof.
  revert v. induction fv as [z|b|l|l pm|fvs IH|t d IH|g|cs ces IH|vtable m fv IH] using FValue_ind'; intros v; simpl;
    try (by intros [= <-]); try done.
  - intros (vs & Hvs & ->)%fmap_Some_1. simpl. f_equal. apply mapM_Some in Hvs.
    induction Hvs as [|fv w fvs ws Hw _ IH']; [done|]. inversion IH; subst. simpl.
    f_equal; [by apply H1|by apply IH'].
  - intros (w & Hw & ->)%fmap_Some_1. by rewrite /= (IH w Hw).
  - destruct ces; [|done]. intros (cs' & Hcs & ->)%fmap_Some_1. simpl. f_equal. clear IH.
    apply mapM_Some in Hcs. induction Hcs as [|c c' cs cs' Hc _ IHcs]; [done|]. simpl.
    rewrite IHcs. f_equal. apply mapM_Some in Hc.
    induction Hc as [|fb b c c' Hb _ IHc]; [done|]. simpl. rewrite IHc. f_equal.
    by destruct fb as [|b']; simplify_eq.
Qed.

Lemma fv_cells_lift v : fv_cells (fv_lift v) = [].
Proof.
  induction v as [| | | |vs IH|t d IH|cs] using Value_ind'; simpl; try done.
  induction IH as [|v vs Hv _ IH']; [done|]. by rewrite /= Hv IH'.
Qed.

Lemma fv_cells_tuple fvs k fv g :
  fvs !! k = Some fv → g ∈ fv_cells fv → g ∈ fv_cells (FVTuple fvs).
Proof.
  intros Hk Hg. rewrite /= elem_of_list_In in_concat. exists (fv_cells fv).
  split; [|by apply elem_of_list_In]. apply in_map, elem_of_list_In. by eapply elem_of_list_lookup_2.
Qed.

Lemma fv_lift_inj v v' : fv_lift v = fv_lift v' → v = v'.
Proof.
  revert v'. induction v as [z|b|l|l pm|vs IH|t d IH|cs] using Value_ind';
    intros [z'|b'|l'|l'' pm'|vs'|t' d'|cs'] Heq; simplify_eq/=; try done.
  - f_equal. revert vs' Heq. induction IH as [|v vs Hv _ IHvs]; intros [|v' vs'] Heq;
      simplify_eq/=; [done|]. f_equal; [by apply Hv|by apply IHvs].
  - f_equal. by apply IH.
Qed.

(** The MiniRust value [v] agrees with the fancy value [fv] at [m] outside the cells of [fv]:
    a cell agrees with any value, a tuple field by field, a variant by its tag and its
    payload, a union with any value; any other fancy value is that of [v]. *)
Fixpoint fv_agree (m : mty) (fv : FValue) (v : Value) {struct m} : Prop :=
  match fv with
  | FVCell _ => True
  | _ =>
    match m, fv, v with
    | MTuple fs _ _, FVTuple fvs, VTuple vs =>
        length fvs = length vs ∧
        (fix go fs fvs vs := match fs, fvs, vs with
          | (_, f) :: fs, fv :: fvs, w :: vs => fv_agree f fv w ∧ go fs fvs vs
          | _, _, _ => True end) fs fvs vs
    | MEnum vars _ _ _, FVVariant t fw, VVariant t' w =>
        t = t' ∧
        (fix go vars i := match vars, i with
          | (vm, _, _) :: _, O => fv_agree vm fw w
          | _ :: vars, S i => go vars i
          | [], _ => True end) vars (Z.to_nat t)
    | MUnion _ _ _ _, _, _ => True
    | _, _, _ => fv = fv_lift v
    end
  end.

Lemma fv_agree_tuple fs sz al fvs vs :
  fv_agree (MTuple fs sz al) (FVTuple fvs) (VTuple vs) ↔
    length fvs = length vs ∧
    ∀ i o f fv w, fs !! i = Some (o, f) → fvs !! i = Some fv → vs !! i = Some w →
      fv_agree f fv w.
Proof.
  simpl. apply and_iff_compat_l. revert fvs vs.
  induction fs as [|[o f] fs IH]; intros [|fv fvs] [|w vs]; simpl; try naive_solver.
  rewrite IH. split.
  - intros [Hw Hr] [|i] o' f' fv' w' Hf Hfv Hv; simplify_eq/=; [done|]. by eapply Hr.
  - intros H. split; [by apply (H 0%nat o f fv w)|]. intros i o' f' fv' w' ???.
    by apply (H (S i) o' f' fv' w').
Qed.

Lemma fv_agree_enum vars d sz al t fw t' w :
  fv_agree (MEnum vars d sz al) (FVVariant t fw) (VVariant t' w) ↔
    t = t' ∧ match vars !! Z.to_nat t with Some (vm, _, _) => fv_agree vm fw w | None => True end.
Proof.
  simpl. apply and_iff_compat_l. generalize (Z.to_nat t) as i.
  induction vars as [|[[vm o] tg] vars IH]; intros [|i]; simpl; [done..|]. apply IH.
Qed.

(** A value agrees with its own fancy value. *)
Lemma fv_agree_refl m v : fv_agree m (fv_lift v) v.
Proof.
  revert v. induction m as [it| |pt|fs sz al IH|vars d sz al IH|fs chs sz al IH] using mty_ind';
    intros v; destruct v as [| | | |vs|t w|]; simpl; try done.
  - split; [by rewrite length_map|]. clear sz al. revert vs.
    induction IH as [|[o f] fs Hf _ IHfs]; intros [|w vs]; simpl; try done. split; [apply Hf|].
    apply IHfs.
  - split; [done|]. clear d sz al. generalize (Z.to_nat t) as i.
    induction IH as [|[[vm o] tg] vars Hv _ IHv]; intros [|i]; simpl; [done..|apply Hv|apply IHv].
Qed.

(** The chunks of a list of (fancy) bytes: the slices at the chunk ranges. For plain bytes
    this is MiniRust's [union_chunks] ([fchunks_plain]). *)
Definition fchunks {A} (chs : list (nat * nat)) (bs : list A) : list (list A) :=
  (λ ch, list_slice ch.1 ch.2 bs) <$> chs.

Lemma fchunks_plain (chs : list (nat * nat)) (bs : list AbstractByte) :
  fchunks chs ((inr : AbstractByte → positive + AbstractByte) <$> bs) = map (map inr) (union_chunks chs bs).
Proof.
  rewrite /fchunks /union_chunks. induction chs as [|ch chs IH]; [done|].
  rewrite !fmap_cons IH /=. f_equal. rewrite /list_slice -fmap_drop -fmap_take //.
Qed.

(** ** Fancy bytes and their representation *)
Section frepr.
  Implicit Types (fbs : list (positive + AbstractByte)) (bs : list (AbstractByte)).
  Implicit Types (R : gmap positive (mty * list positive)).

  Definition is_plain (fb : positive + AbstractByte) : Prop := ∃ b, fb = inr b.

  (** The plain bytes of fancy bytes, with the byte-cells as [Uninit]. *)
  Definition fb_erase (fb : positive + AbstractByte) : AbstractByte :=
    match fb with inl _ => Uninit | inr b => b end.

  (** The position [i] is in one of the fields [fs]. *)
  Definition in_field (fs : list (nat * mty)) (i : nat) : Prop :=
    ∃ f, f ∈ fs ∧ (f.1 ≤ i < f.1 + mty_size f.2)%nat.

  Global Instance in_field_dec fs i : Decision (in_field fs i).
  Proof.
    rewrite /in_field.
    destruct (decide (Exists (λ f : nat * mty, (f.1 ≤ i < f.1 + mty_size f.2)%nat) fs)) as [H|H].
    - left. by apply Exists_exists in H.
    - right. intros Hx. apply H. by apply Exists_exists.
  Defined.

  (** The reads of a discriminator are on plain bytes (the discriminator of an enum reads no
      cell, [enum_ly_valid] in [typing/bytes_layout.v]). *)
  Definition reads_plain (d : discr) (fbs : list (positive + AbstractByte)) : Prop :=
    ∀ offset it j fb, (offset, it) ∈ discr_reads d → (offset ≤ j < offset + int_size it)%nat →
      fbs !! j = Some fb → is_plain fb.

  Inductive frepr R : mty → list (positive + AbstractByte) → FValue → Prop :=
  | frepr_cell m g cs : R !! g = Some (mty_erase m, cs) → frepr R m (inl <$> cs) (FVCell g)
  | frepr_plain m bs v : decode_value m bs = Some v → frepr R m (inr <$> bs) (fv_lift v)
  | frepr_tuple fs sz al fbs fvs :
      length fbs = sz → length fvs = length fs →
      (∀ k f fv, fs !! k = Some f → fvs !! k = Some fv →
         frepr R f.2 (list_slice f.1 (mty_size f.2) fbs) fv) →
      (∀ i fb, fbs !! i = Some fb → ¬ in_field fs i → is_plain fb) →
      frepr R (MTuple fs sz al) fbs (FVTuple fvs)
  | frepr_enum vars d sz al fbs t vm o tg w :
      length fbs = sz →
      decode_discr d (fb_erase <$> fbs) = Some t → (0 ≤ t)%Z →
      vars !! Z.to_nat t = Some (vm, o, tg) →
      frepr R vm (list_slice o (mty_size vm) fbs) w →
      (∀ i fb, fbs !! i = Some fb → ¬ (o ≤ i < o + mty_size vm)%nat → is_plain fb) →
      reads_plain d fbs →
      frepr R (MEnum vars d sz al) fbs (FVVariant t w)
  (** A union: its fancy chunks, and its cell entries [ces] as the fields [ufs] of a tuple
      (pairwise disjoint, each with cells, and whose used bytes lie in the chunks, so that a
      typed move keeps their values); the bytes outside them are plain
      ([design_docs/union-cells-and-byte-prophecies.md], §3.2). *)
  | frepr_union fs chs sz al fbs ces ufs :
      length fbs = sz →
      NoDup ces.*1 →
      Forall2 (λ e f, fs !! e.1 = Some f) ces ufs →
      fields_disjoint ufs →
      (∀ j e f, ces !! j = Some e → ufs !! j = Some f →
         fv_cells e.2 ≠ [] ∧ ranges_sub (shift_ranges f.1 (mty_used f.2)) chs) →
      (∀ j e f, ces !! j = Some e → ufs !! j = Some f →
         frepr R f.2 (list_slice f.1 (mty_size f.2) fbs) e.2) →
      (∀ i fb, fbs !! i = Some fb → ¬ in_field ufs i → is_plain fb) →
      frepr R (MUnion fs chs sz al) fbs (FVUnion (fchunks chs fbs) ces).

  Lemma frepr_mono R R' m fbs fv : R ⊆ R' → frepr R m fbs fv → frepr R' m fbs fv.
  Proof.
    intros Hsub. induction 1; econstructor; eauto. by eapply lookup_weaken.
  Qed.

  Lemma frepr_nodyn R m fbs fv : frepr R m fbs fv → fv_nodyn fv.
  Proof.
    induction 1 as [|m bs v|fs sz al fbs fvs _ Hl _ IH _|vars d sz al fbs t vm o tg w _ _ _ _ _ IH _ _
      |fs chs sz al fbs ces ufs _ _ Hf _ _ _ IH _]; simpl; try done.
    - apply fv_nodyn_lift.
    - apply forallb_True, Forall_lookup. intros k fv Hk.
      destruct (lookup_lt_is_Some_2 fs k) as [f Hf]; [rewrite -Hl; by eapply lookup_lt_Some|].
      by eapply IH.
    - apply forallb_True, Forall_lookup. intros j e Hj.
      destruct (Forall2_lookup_l _ _ _ _ _ Hf Hj) as (f & Hf' & _). by eapply IH.
  Qed.

End frepr.

(** ** Sub-values and their replacement

A sub-value of a fancy value [fv] at MiniRust type [m] sits at a tuple field, an enum
payload (of the current variant) or the whole value, at a byte offset [o] and with a
MiniRust type [m'] (alignment requirement A). *)
Inductive fv_sub : mty → FValue → nat → mty → FValue → Prop :=
| fv_sub_here m fv : fv_sub m fv 0 m fv
| fv_sub_field fs sz al fvs k offset fm fvk o m' fv' :
    fs !! k = Some (offset, fm) → fvs !! k = Some fvk → fv_sub fm fvk o m' fv' →
    fv_sub (MTuple fs sz al) (FVTuple fvs) (offset + o) m' fv'
| fv_sub_payload vars d sz al t w vm offset tg o m' fv' :
    vars !! Z.to_nat t = Some (vm, offset, tg) → fv_sub vm w o m' fv' →
    fv_sub (MEnum vars d sz al) (FVVariant t w) (offset + o) m' fv'.

(** [fv_upd m fv o m' fv' fvn]: [fvn] is [fv] with the sub-value at [o] (of type [m'])
    replaced by [fv']. *)
Inductive fv_upd : mty → FValue → nat → mty → FValue → FValue → Prop :=
| fv_upd_here m fv fv' : fv_upd m fv 0 m fv' fv'
| fv_upd_field fs sz al fvs k offset fm fvk o m' fv' fvk' :
    fs !! k = Some (offset, fm) → fvs !! k = Some fvk → fv_upd fm fvk o m' fv' fvk' →
    fv_upd (MTuple fs sz al) (FVTuple fvs) (offset + o) m' fv' (FVTuple (<[k := fvk']> fvs))
| fv_upd_payload vars d sz al t w vm offset tg o m' fv' w' :
    vars !! Z.to_nat t = Some (vm, offset, tg) → fv_upd vm w o m' fv' w' →
    fv_upd (MEnum vars d sz al) (FVVariant t w) (offset + o) m' fv' (FVVariant t w').

Lemma fv_sub_bound m fv o m' fv' :
  fv_sub m fv o m' fv' → mty_wf m → (o + mty_size m' ≤ mty_size m)%nat.
Proof.
  induction 1 as [|fs sz al fvs k offset fm fvk o m' fv' Hk Hfvk Hsub IH
    |vars d sz al t w vm offset tg o m' fv' Hvm Hsub IH]; intros Hwf; [lia| |].
  - inversion Hwf as [| | |? ? ? Hdisj Hin Hwfs| |]; simplify_eq.
    have := Forall_lookup_1 _ _ _ _ Hin Hk. have := IH (Forall_lookup_1 _ _ _ _ Hwfs Hk).
    simpl. lia.
  - apply mty_wf_enum_inv in Hwf as ([Hvars _] & Hwfs & _).
    destruct (Forall_lookup_1 _ _ _ _ Hvars Hvm) as [Hsz _].
    have := IH (Forall_lookup_1 _ _ _ _ Hwfs Hvm). simpl in *. lia.
Qed.

Lemma fv_upd_sub m fv o m' fv' fvn : fv_upd m fv o m' fv' fvn → ∃ fvo, fv_sub m fv o m' fvo.
Proof. induction 1 as [| |]; naive_solver eauto using fv_sub. Qed.

Lemma fv_upd_bound m fv o m' fv' fvn :
  fv_upd m fv o m' fv' fvn → mty_wf m → (o + mty_size m' ≤ mty_size m)%nat.
Proof. intros [fvo Hsub]%fv_upd_sub. by eapply fv_sub_bound. Qed.

Lemma list_lookup_map {A B} (f : A → B) (l : list A) k : map f l !! k = f <$> l !! k.
Proof. revert k. induction l as [|x l IH]; intros [|k]; simpl; auto. Qed.

Lemma fv_lift_tuple_inv v fvs : fv_lift v = FVTuple fvs → ∃ vs, v = VTuple vs ∧ fvs = map fv_lift vs.
Proof. destruct v; simpl; try done. intros [= <-]. eauto. Qed.
Lemma fv_lift_variant_inv v t d : fv_lift v = FVVariant t d → ∃ dv, v = VVariant t dv ∧ d = fv_lift dv.
Proof. destruct v; simpl; try done. intros [= <- <-]. eauto. Qed.

(** Slices and insertions. *)
Lemma lookup_list_slice {A} o n (l : list A) i :
  list_slice o n l !! i = if decide (i < n)%nat then l !! (o + i)%nat else None.
Proof.
  rewrite /list_slice. case_decide.
  - by rewrite lookup_take // lookup_drop.
  - rewrite lookup_take_ge //. lia.
Qed.

Lemma list_slice_slice {A} o n offset N (l : list A) :
  (o + n ≤ N)%nat → list_slice o n (list_slice offset N l) = list_slice (offset + o) n l.
Proof.
  intros Hn. apply list_eq. intros i. rewrite !lookup_list_slice.
  repeat case_decide; try done; try lia. f_equal. lia.
Qed.

Lemma list_slice_inserts_out {A} o n o' (e l : list A) :
  (o' + length e ≤ o ∨ o + n ≤ o')%nat →
  list_slice o n (list_inserts o' e l) = list_slice o n l.
Proof.
  intros Ho. apply list_eq. intros i. rewrite !lookup_list_slice. case_decide; [|done].
  destruct Ho; [rewrite list_lookup_inserts_ge //; lia|rewrite list_lookup_inserts_lt //; lia].
Qed.

Lemma list_slice_inserts_in {A} o n o' (e l : list A) :
  (o + n ≤ length l)%nat → (o' + length e ≤ n)%nat →
  list_slice o n (list_inserts (o + o') e l) = list_inserts o' e (list_slice o n l).
Proof.
  intros Hl He. apply list_eq. intros i. rewrite lookup_list_slice.
  destruct (decide (i < o')%nat).
  { rewrite (list_lookup_inserts_lt _ o' _ i) // lookup_list_slice. case_decide; [|done].
    rewrite list_lookup_inserts_lt //. lia. }
  destruct (decide (i < o' + length e)%nat).
  { rewrite decide_True; [|lia].
    rewrite (list_lookup_inserts _ (o + o') e (o + i)); [|lia|lia].
    rewrite (list_lookup_inserts _ o' e i); [|lia|rewrite /list_slice length_take length_drop; lia].
    f_equal. lia. }
  rewrite (list_lookup_inserts_ge _ o' _ i); [|lia]. rewrite lookup_list_slice. case_decide; [|done].
  rewrite list_lookup_inserts_ge //. lia.
Qed.

Section frepr_ops.
  Implicit Types (fbs : list (positive + AbstractByte)) (bs : list (AbstractByte)).
  Implicit Types (R : gmap positive (mty * list positive)).

  (** The registry gives each group [g] the _canonical_ byte-cells: one per byte of its
      type, each labelled [g] (so the labels of fancy bytes are determined by the fancy value,
      [frepr_canon]). No group has an uninhabited type [never_mty a] (the static MiniRust
      type of an unsized type): so no fancy bytes represent anything at [never_mty a]
      ([frepr_never_false]), also for a cell whose value-dependent type is unsized
      ([pcellₛ lm] with [lm] unsized, [typing/pcell.v]). *)
  Definition reg_wf R : Prop :=
    ∀ g m cs, R !! g = Some (m, cs) → cs = replicate (mty_size m) g ∧ ∀ a, m ≠ never_mty a.

  Lemma reg_wf_length R g m cs : reg_wf R → R !! g = Some (m, cs) → length cs = mty_size m.
  Proof. intros HR Hg. rewrite (proj1 (HR _ _ _ Hg)). apply length_replicate. Qed.

  (** Only a cell is represented at [never_mty]. *)
  Lemma frepr_never a R fbs fv : frepr R (never_mty a) fbs fv → ∃ g, fv = FVCell g.
  Proof.
    inversion 1; subst; [by eexists| |].
    - match goal with H : decode_value _ _ = Some _ |- _ => by rewrite decode_never in H end.
    - match goal with H : [] !! _ = Some _ |- _ => done end.
  Qed.

  (** Nothing is represented at [never_mty] in a well-formed registry. *)
  Lemma frepr_never_false a R fbs fv : reg_wf R → ¬ frepr R (never_mty a) fbs fv.
  Proof.
    intros HR Hrep. destruct (frepr_never _ _ _ _ Hrep) as [g ->].
    inversion Hrep as [m g' cs Hg|m bs v _ Hv| | |]; subst.
    - rewrite mty_erase_never in Hg. by apply (proj2 (HR _ _ _ Hg) a).
    - by destruct v.
  Qed.

  Lemma frepr_length R m fbs fv : reg_wf R → frepr R m fbs fv → length fbs = mty_size m.
  Proof.
    intros HR. induction 1 as [m g cs Hg|m bs v Hdec|fs sz al fbs fvs Hlen|vars d sz al fbs t vm o tg w Hlen
      |fs chs sz al fbs ces ufs Hlen]; simpl; try done.
    - rewrite length_fmap (reg_wf_length _ _ _ _ HR Hg). apply mty_size_erase.
    - rewrite length_fmap. by eapply decode_value_length.
  Qed.

  (** ** The representation is invariant under the erasure of the pointer types

  The registry records the erased types of the cells ([frepr_cell]), so the representation at
  [m] is that at [mty_erase m]. *)
  Lemma mty_used_erase m : mty_used (mty_erase m) = mty_used m.
  Proof.
    induction m as [| |pt|fs sz al IH|vars d sz al IH|fs chs sz al IH] using mty_ind'; try done.
    - rewrite mty_erase_tuple !mty_used_tuple /fields_erase.
      induction IH as [|[o f] fs Hf _ IH']; [done|]. by rewrite /= Hf IH'.
    - rewrite mty_erase_enum !mty_used_enum /vars_erase. f_equal.
      induction IH as [|[[vm o] tg] vars Hv _ IH']; [done|]. by rewrite /= Hv IH'.
  Qed.

  Lemma in_field_erase fs i : in_field (fields_erase fs) i ↔ in_field fs i.
  Proof.
    rewrite /in_field /fields_erase. split.
    - intros (f & (f0 & -> & Hf0)%elem_of_list_fmap & Hi). exists f0. split; [done|].
      by rewrite /= mty_size_erase in Hi.
    - intros (f & Hf & Hi). exists (f.1, mty_erase f.2). split; [by apply (elem_of_list_fmap_1 (λ f : nat * mty, (f.1, mty_erase f.2)))|].
      by rewrite /= mty_size_erase.
  Qed.

  Lemma frepr_erase_1 R m fbs fv : frepr R m fbs fv → frepr R (mty_erase m) fbs fv.
  Proof.
    induction 1 as [m g cs Hg|m bs v Hdec|fs sz al fbs fvs Hlen Hlenf Hfs IH Hpad
      |vars d sz al fbs t vm o tg w Hlen Hd Ht0 Hvm Hw IH Hpad Hrp
      |fs chs sz al fbs ces ufs Hlen Hnd Hufs Hdisj Hce Hfs IH Hpad].
    - constructor. by rewrite mty_erase_idem.
    - constructor. by rewrite decode_value_erase.
    - rewrite mty_erase_tuple. constructor; [done|by rewrite /fields_erase length_fmap| |].
      + intros k f fv Hk Hfv. rewrite /fields_erase list_lookup_fmap in Hk.
        destruct (fs !! k) as [f0|] eqn:Hk0; [|done]. injection Hk as <-.
        rewrite /= mty_size_erase. by apply (IH k f0 fv).
      + intros i fb Hi Hni. apply (Hpad i fb Hi). by rewrite -in_field_erase.
    - rewrite mty_erase_enum. eapply (frepr_enum _ _ _ _ _ _ _ (mty_erase vm)); try done.
      + by rewrite /vars_erase list_lookup_fmap Hvm.
      + by rewrite mty_size_erase.
      + intros i fb Hi Hni. apply (Hpad i fb Hi). by rewrite -(mty_size_erase vm).
    - rewrite mty_erase_union. apply (frepr_union _ _ _ _ _ _ _ (fields_erase ufs)); try done.
      + rewrite /fields_erase Forall2_fmap_r. eapply Forall2_impl; [exact Hufs|].
        intros e f Hf. by rewrite list_lookup_fmap Hf.
      + by apply fields_disjoint_erase.
      + intros j e f Hj Hf. rewrite /fields_erase list_lookup_fmap in Hf.
        destruct (ufs !! j) as [f0|] eqn:Hf0; [|done]. injection Hf as <-.
        rewrite /= mty_used_erase. by apply (Hce j e f0).
      + intros j e f Hj Hf. rewrite /fields_erase list_lookup_fmap in Hf.
        destruct (ufs !! j) as [f0|] eqn:Hf0; [|done]. injection Hf as <-.
        rewrite /= mty_size_erase. by apply (IH j e f0).
      + intros i fb Hi Hni. apply (Hpad i fb Hi). by rewrite -in_field_erase.
  Qed.

  Lemma frepr_erase_2 R m fbs fv : frepr R (mty_erase m) fbs fv → frepr R m fbs fv.
  Proof.
    intros Hr. remember (mty_erase m) as m' eqn:Hm'. revert m Hm'.
    induction Hr as [m' g cs Hg|m' bs v Hdec|fs sz al fbs fvs Hlen Hlenf Hfs IH Hpad
      |vars d sz al fbs t vm o tg w Hlen Hd Ht0 Hvm Hw IH Hpad Hrp
      |fs chs sz al fbs ces ufs Hlen Hnd Hufs Hdisj Hce Hfs IH Hpad]; intros m0 Hm0; subst.
    - constructor. by rewrite mty_erase_idem in Hg.
    - constructor. by rewrite -decode_value_erase.
    - destruct m0 as [| |pt|fs0 sz0 al0|vars0 d0 sz0 al0|fs0 chs0 sz0 al0]; try discriminate.
      rewrite mty_erase_tuple in Hm0. injection Hm0; intros; subst.
      constructor; [done|by rewrite /fields_erase length_fmap in Hlenf| |].
      + intros k f fv Hk Hfv. have Hk' : fields_erase fs0 !! k = Some (f.1, mty_erase f.2).
        { by rewrite /fields_erase list_lookup_fmap Hk. }
        have := IH k _ fv Hk' Hfv f.2 eq_refl. by rewrite /= mty_size_erase.
      + intros i fb Hi Hni. apply (Hpad i fb Hi). by rewrite in_field_erase.
    - destruct m0 as [| |pt|fs0 sz0 al0|vars0 d0 sz0 al0|fs0 chs0 sz0 al0]; try discriminate.
      rewrite mty_erase_enum in Hm0. injection Hm0; intros; subst.
      rewrite /vars_erase list_lookup_fmap in Hvm.
      destruct (vars0 !! Z.to_nat t) as [[[vm0 o0] tg0]|] eqn:Hk; [|done]. simplify_eq/=.
      eapply (frepr_enum _ _ _ _ _ _ _ vm0); try done.
      + rewrite mty_size_erase in IH. by apply IH.
      + intros i fb Hi Hni. apply (Hpad i fb Hi). by rewrite mty_size_erase.
    - destruct m0 as [| |pt|fs0 sz0 al0|vars0 d0 sz0 al0|fs0 chs0 sz0 al0]; try discriminate.
      rewrite mty_erase_union in Hm0. injection Hm0; intros; subst.
      have [ufs0 [Hu Hufs0]] : ∃ ufs0, ufs = fields_erase ufs0 ∧
        Forall2 (λ e f, fs0 !! e.1 = Some f) ces ufs0.
      { clear -Hufs. induction Hufs as [|e f ces ufs Hf _ IH']; [by exists []|].
        destruct IH' as (ufs0 & -> & H). rewrite /fields_erase list_lookup_fmap in Hf.
        destruct (fs0 !! e.1) as [f0|] eqn:He; [|done]. injection Hf as <-.
        exists (f0 :: ufs0). split; [done|]. by constructor. }
      subst ufs. apply (frepr_union _ _ _ _ _ _ _ ufs0); try done.
      + by apply fields_disjoint_erase.
      + intros j e f Hj Hf. have := Hce j e (f.1, mty_erase f.2) Hj.
        rewrite /fields_erase list_lookup_fmap Hf /= mty_used_erase. naive_solver.
      + intros j e f Hj Hf. have Hf' : fields_erase ufs0 !! j = Some (f.1, mty_erase f.2).
        { by rewrite /fields_erase list_lookup_fmap Hf. }
        have := IH j e _ Hj Hf' f.2 eq_refl. by rewrite /= mty_size_erase.
      + intros i fb Hi Hni. apply (Hpad i fb Hi). by rewrite in_field_erase.
  Qed.

  Lemma frepr_erase R m fbs fv : frepr R (mty_erase m) fbs fv ↔ frepr R m fbs fv.
  Proof. split; [apply frepr_erase_2|apply frepr_erase_1]. Qed.

  (** A represented fancy value is not tagged. *)
  Lemma frepr_top R m fbs fv : frepr R m fbs fv → fv_top fv = fv.
  Proof. destruct 1; try done. apply fv_top_lift. Qed.
  Lemma frepr_top_intro R m fbs fv : frepr R m fbs fv → frepr R m fbs (fv_top fv).
  Proof. intros H. by rewrite (frepr_top _ _ _ _ H). Qed.

  Lemma frepr_plain_of_nocells R m fbs fv :
    frepr R m fbs fv → fv_cells fv = [] → ∀ fb, fb ∈ fbs → is_plain fb.
  Proof.
    induction 1 as [m g cs Hg|m bs v Hdec|fs sz al fbs fvs Hlen Hlenf Hfs IH Hpad
      |vars d sz al fbs t vm o tg w Hlen Hd Ht0 Hvm Hw IH Hpad
      |fs chs sz al fbs ces ufs Hlen Hnd Hufs Hdisj Hce Hfs IH Hpad]; simpl; try done.
    - intros _ fb (b & -> & _)%elem_of_list_fmap. by eexists.
    - intros Hc fb (i & Hi)%elem_of_list_lookup.
      destruct (decide (in_field fs i)) as [(f & Hf & Hfi)|]; [|by eapply Hpad].
      apply elem_of_list_lookup in Hf as [k Hk].
      destruct (fvs !! k) as [fvk|] eqn:Hfvk; [|apply lookup_ge_None in Hfvk; apply lookup_lt_Some in Hk; lia].
      apply (IH k f fvk Hk Hfvk).
      + apply elem_of_nil_inv. intros g Hg. have : g ∈ fv_cells (FVTuple fvs) by eapply fv_cells_tuple.
        rewrite /= Hc. apply not_elem_of_nil.
      + apply elem_of_list_lookup. exists (i - f.1)%nat. rewrite lookup_list_slice decide_True; [|lia].
        rewrite -Hi. f_equal. lia.
    - intros Hc fb (i & Hi)%elem_of_list_lookup.
      destruct (decide (o ≤ i < o + mty_size vm)%nat); [|by eapply Hpad].
      apply IH; [done|]. apply elem_of_list_lookup. exists (i - o)%nat.
      rewrite lookup_list_slice decide_True; [|lia]. rewrite -Hi. f_equal. lia.
    - intros Hc fb (i & Hi)%elem_of_list_lookup. destruct ces as [|e ces].
      + inversion Hufs; subst. apply (Hpad i fb Hi). by intros (f & ?%elem_of_nil & _).
      + exfalso. inversion Hufs as [|? f ? ufs' Hf _]; subst.
        destruct (Hce 0%nat e f eq_refl eq_refl) as [Hne _]. simpl in Hc.
        by apply app_eq_nil in Hc as [? _].
  Qed.

  Lemma map_map_inr_inj (cs cs' : list (list AbstractByte)) :
    map (map (inr : AbstractByte → positive + AbstractByte)) cs = map (map inr) cs' → cs = cs'.
  Proof.
    intros Heq. by simplify_eq.
  Qed.

  Lemma plain_inr fbs : (∀ fb, fb ∈ fbs → is_plain fb) → ∃ bs, fbs = inr <$> bs.
  Proof.
    induction fbs as [|fb fbs IH]; intros Hpl; [by exists []|].
    destruct (Hpl fb) as [b ->]; [by left|]. destruct IH as [bs ->].
    { intros fb' ?. apply Hpl. by right. }
    by exists (b :: bs).
  Qed.

  Lemma fb_erase_plain (bs : list AbstractByte) : fb_erase <$> (inr <$> bs) = bs.
  Proof. rewrite -list_fmap_compose. apply list_fmap_id. Qed.

  (** A representation of a value without cells is plain bytes that decode to it. *)
  Lemma frepr_lift R m fbs v :
    frepr R m fbs (fv_lift v) → ∃ bs, fbs = inr <$> bs ∧ decode_value m bs = Some v.
  Proof.
    intros Hrep.
    have Hpl := frepr_plain_of_nocells _ _ _ _ Hrep (fv_cells_lift v).
    assert (∃ bs, fbs = inr <$> bs) as [bs ->].
    { clear Hrep. induction fbs as [|fb fbs IH]; [by exists []|].
      destruct (Hpl fb) as [b ->]; [by left|]. destruct IH as [bs ->].
      { intros fb' ?. apply Hpl. by right. }
      by exists (b :: bs). }
    exists bs. split; [done|]. clear Hpl.
    remember (inr <$> bs) as fbs eqn:Hfbs. remember (fv_lift v) as fv eqn:Hfv.
    revert bs v Hfbs Hfv.
    induction Hrep as [m g cs Hg|m bs0 v0 Hdec|fs sz al fbs fvs Hlen Hlenf Hfs IH Hpad
      |vars d sz al fbs t vm o tg w Hlen Hd Ht0 Hvm Hw IH Hpad
      |fs chs sz al fbs ces ufs Hlen]; intros bs v Hfbs Hfv.
    - by destruct v.
    - apply (inj (fmap inr)) in Hfbs as ->. by apply fv_lift_inj in Hfv as ->.
    - destruct (fv_lift_tuple_inv _ _ (eq_sym Hfv)) as (vs & -> & ->).
      rewrite decode_value_tuple -Hlen Hfbs length_fmap decide_True //.
      apply fmap_Some_2, mapM_Some, Forall2_lookup. intros k.
      rewrite length_map in Hlenf.
      destruct (fs !! k) as [f|] eqn:Hf, (vs !! k) as [vk|] eqn:Hvk; simpl; try constructor.
      + apply (IH k f (fv_lift vk) Hf); [by rewrite list_lookup_map Hvk|by rewrite Hfbs /list_slice fmap_take fmap_drop|done].
      + apply lookup_ge_None in Hvk. apply lookup_lt_Some in Hf. lia.
      + apply lookup_ge_None in Hf. apply lookup_lt_Some in Hvk. lia.
    - destruct (fv_lift_variant_inv _ _ _ (eq_sym Hfv)) as (dv & -> & ->).
      rewrite decode_value_enum -Hlen Hfbs length_fmap decide_True //.
      rewrite Hfbs fb_erase_plain in Hd. rewrite Hd /= decide_True // Hvm /=.
      rewrite (IH _ dv) //. by rewrite Hfbs /list_slice fmap_take fmap_drop.
    - destruct v as [| | | | | |cs]; simplify_eq/=.
      rewrite length_fmap decide_True // fchunks_plain in Hfv *.
      by rewrite (map_map_inr_inj _ _ Hfv).
  Qed.

  (** The representation of a union, in the form of [frepr_union] (also for plain bytes). *)
  Lemma frepr_union_inv R fs chs sz al fbs fcs ces :
    frepr R (MUnion fs chs sz al) fbs (FVUnion fcs ces) →
    fcs = fchunks chs fbs ∧ length fbs = sz ∧ ∃ ufs,
      NoDup ces.*1 ∧ Forall2 (λ e f, fs !! e.1 = Some f) ces ufs ∧ fields_disjoint ufs ∧
      (∀ j e f, ces !! j = Some e → ufs !! j = Some f →
         fv_cells e.2 ≠ [] ∧ ranges_sub (shift_ranges f.1 (mty_used f.2)) chs) ∧
      (∀ j e f, ces !! j = Some e → ufs !! j = Some f →
         frepr R f.2 (list_slice f.1 (mty_size f.2) fbs) e.2) ∧
      (∀ i fb, fbs !! i = Some fb → ¬ in_field ufs i → is_plain fb).
  Proof.
    intros Hrep. inversion Hrep as [|m bs v Hdec Hm Hbs Hv| | |? ? ? ? ? ? ufs Hl Hnd Hufs Hdisj Hce Hfs Hpad];
      simplify_eq; [|split; [done|split; [done|]]; exists ufs; exact (conj Hnd (conj Hufs (conj Hdisj (conj Hce (conj Hfs Hpad)))))].
    destruct v as [| | | | | |cs]; simplify_eq/=. move: Hdec. rewrite /=.
    case_decide; [|done]. intros [= <-]. split; [by rewrite fchunks_plain|].
    split; [by rewrite length_fmap|]. exists []. split_and!; [constructor|constructor| |by intros ?? []|by intros ?? []|].
    - intros ??????? Hi. by rewrite lookup_nil in Hi.
    - intros i fb Hi _. apply list_lookup_fmap_Some in Hi as (b & _ & ->). by eexists.
  Qed.

  (** The representation of a field, or of the payload of a variant. *)
  Lemma frepr_field R fs sz al fbs fvs k f fv :
    frepr R (MTuple fs sz al) fbs (FVTuple fvs) → fs !! k = Some f → fvs !! k = Some fv →
    frepr R f.2 (list_slice f.1 (mty_size f.2) fbs) fv.
  Proof.
    intros Hrep Hf Hfv. inversion Hrep as [|m bs v Hdec Hm Hbs Hv| | |]; simplify_eq; [|eauto].
    destruct (fv_lift_tuple_inv _ _ Hv) as (vs & -> & ->).
    rewrite list_lookup_map in Hfv. destruct (vs !! k) as [vk|] eqn:Hvk; [|done].
    simpl in Hfv. injection Hfv as <-.
    move: Hdec. rewrite decode_value_tuple. case_decide; [|done].
    intros (vs' & Hvs & [= <-])%fmap_Some_1. apply mapM_Some in Hvs.
    have Hd := Forall2_lookup_lr _ _ _ _ _ _ Hvs Hf Hvk.
    rewrite /list_slice -fmap_drop -fmap_take. by apply frepr_plain.
  Qed.

  Lemma frepr_payload R vars d sz al fbs t w vm o tg :
    frepr R (MEnum vars d sz al) fbs (FVVariant t w) → vars !! Z.to_nat t = Some (vm, o, tg) →
    frepr R vm (list_slice o (mty_size vm) fbs) w.
  Proof.
    intros Hrep Hvm. inversion Hrep as [|m bs v Hdec Hm Hbs Hv| | |]; simplify_eq.
    - destruct (fv_lift_variant_inv _ _ _ Hv) as (dv & -> & ->).
      move: Hdec. rewrite decode_value_enum. case_decide; [|done].
      destruct (decode_discr d bs) as [t'|]; simpl; [|done].
      case_decide; [|done]. destruct (vars !! Z.to_nat t') as [vv|] eqn:Hvm'; simpl; [|done].
      intros (d' & Hd & [= <- <-])%fmap_Some_1. rewrite Hvm in Hvm'. simplify_eq/=.
      rewrite /list_slice -fmap_drop -fmap_take. by apply frepr_plain.
    - by simplify_eq.
  Qed.

  Lemma frepr_sub R m fbs fv o m' fv' :
    reg_wf R → frepr R m fbs fv → fv_sub m fv o m' fv' → mty_wf m →
    frepr R m' (list_slice o (mty_size m') fbs) fv'.
  Proof.
    intros HR Hrep Hsub. revert fbs Hrep.
    induction Hsub as [m fv|fs sz al fvs k offset fm fvk o m' fv' Hk Hfvk Hsub IH
      |vars d sz al t w vm offset tg o m' fv' Hvm Hsub IH]; intros fbs Hrep Hwf.
    - rewrite /list_slice drop_0 take_ge //. by erewrite frepr_length.
    - inversion Hwf as [| | |? ? ? Hdisj Hin Hwfs| |]; simplify_eq.
      have Hf := frepr_field _ _ _ _ _ _ k _ _ Hrep Hk Hfvk.
      have Hwffm := Forall_lookup_1 _ _ _ _ Hwfs Hk. simpl in Hwffm.
      have Hb := fv_sub_bound _ _ _ _ _ Hsub Hwffm.
      rewrite -(list_slice_slice _ _ _ (mty_size fm)) //. by apply IH.
    - apply mty_wf_enum_inv in Hwf as (_ & Hwfs & _).
      have Hwfvm := Forall_lookup_1 _ _ _ _ Hwfs Hvm.
      have Hp := frepr_payload _ _ _ _ _ _ _ _ _ _ _ Hrep Hvm.
      have Hb := fv_sub_bound _ _ _ _ _ Hsub Hwfvm.
      rewrite -(list_slice_slice _ _ _ (mty_size vm)) //. by apply IH.
  Qed.

  Lemma frepr_tuple_inv R fs sz al fbs fvs :
    frepr R (MTuple fs sz al) fbs (FVTuple fvs) →
    length fbs = sz ∧ length fvs = length fs ∧
    (∀ i fb, fbs !! i = Some fb → ¬ in_field fs i → is_plain fb).
  Proof.
    intros Hrep. inversion Hrep as [|m bs v Hdec Hm Hbs Hv|? ? ? ? ? Hlen Hlenf Hfs Hpad| |]; simplify_eq; [|done].
    destruct (fv_lift_tuple_inv _ _ Hv) as (vs & -> & ->).
    move: (Hdec). rewrite decode_value_tuple. case_decide as Hlen; [|done].
    intros (vs' & Hvs & [= <-])%fmap_Some_1. apply mapM_Some in Hvs.
    split_and!.
    - by rewrite length_fmap.
    - rewrite length_map. symmetry. by eapply Forall2_length.
    - intros i fb Hi _. rewrite list_lookup_fmap in Hi. destruct (bs !! i); simplify_eq/=. by eexists.
  Qed.

  Lemma frepr_enum_inv R vars d sz al fbs t w :
    frepr R (MEnum vars d sz al) fbs (FVVariant t w) →
    length fbs = sz ∧ decode_discr d (fb_erase <$> fbs) = Some t ∧ (0 ≤ t)%Z ∧
    reads_plain d fbs ∧
    ∃ vm o tg, vars !! Z.to_nat t = Some (vm, o, tg) ∧
    (∀ i fb, fbs !! i = Some fb → ¬ (o ≤ i < o + mty_size vm)%nat → is_plain fb).
  Proof.
    intros Hrep. inversion Hrep as [|m bs v Hdec Hm Hbs Hv| | |]; simplify_eq; [|naive_solver].
    destruct (fv_lift_variant_inv _ _ _ Hv) as (dv & -> & ->).
    move: (Hdec). rewrite decode_value_enum. case_decide as Hlen; [|done].
    destruct (decode_discr d bs) as [t'|] eqn:Ht; simpl; [|done].
    case_decide; [|done]. destruct (vars !! Z.to_nat t') as [[[vm o] tg]|] eqn:Hvm; simpl; [|done].
    intros (d' & Hd & [= <- <-])%fmap_Some_1. split_and!.
    - by rewrite length_fmap.
    - by rewrite fb_erase_plain.
    - done.
    - intros ???? _ _ Hi. rewrite list_lookup_fmap in Hi. destruct (bs !! _); simplify_eq/=.
      by eexists.
    - exists vm, o, tg. split; [done|]. intros i fb Hi _. rewrite list_lookup_fmap in Hi.
      destruct (bs !! i); simplify_eq/=. by eexists.
  Qed.

  Lemma list_inserts_all {A} (e l : list A) : length e = length l → list_inserts 0 e l = e.
  Proof.
    intros Hlen. apply list_eq. intros i.
    destruct (decide (i < length e)%nat).
    - rewrite list_lookup_inserts; [|lia|lia]. f_equal. lia.
    - rewrite list_lookup_inserts_ge; [|lia]. rewrite !lookup_ge_None_2 //; lia.
  Qed.

  Lemma take_inserts_ge {A} n o (e l : list A) : (n ≤ o)%nat → take n (list_inserts o e l) = take n l.
  Proof.
    intros Hn. apply list_eq. intros i. destruct (decide (i < n)%nat).
    - rewrite !lookup_take // list_lookup_inserts_lt //. lia.
    - rewrite !lookup_take_ge //; lia.
  Qed.

  Lemma fmap_list_inserts {A B} (f : A → B) o (e l : list A) :
    f <$> list_inserts o e l = list_inserts o (f <$> e) (f <$> l).
  Proof.
    apply list_eq. intros i. rewrite list_lookup_fmap.
    destruct (decide (i < o)%nat); [rewrite !list_lookup_inserts_lt // list_lookup_fmap //|].
    destruct (decide (i < o + length e)%nat).
    - destruct (decide (i < length l)%nat).
      + rewrite !list_lookup_inserts; rewrite ?length_fmap; try lia. by rewrite list_lookup_fmap.
      + rewrite !lookup_ge_None_2 //; rewrite ?length_inserts ?length_fmap; lia.
    - rewrite !list_lookup_inserts_ge; rewrite ?length_fmap; try lia. by rewrite list_lookup_fmap.
  Qed.

  (** The soundness of the valid reads, for fancy bytes: the plain bytes of a value at a
      valid read give an integer in its range. *)
  Lemma frepr_vread R m fbs fv offset it lo hi :
    mty_wf m → frepr R m fbs fv → mty_vread m offset it = Some (lo, hi) →
    (∀ j, (offset ≤ j < offset + int_size it)%nat → ∃ b, fbs !! j = Some (inr b)) →
    ∃ z, bytes_reader (fb_erase <$> fbs) offset it = Some z ∧ (lo ≤ z < hi)%Z.
  Proof.
    intros Hwf Hrep. revert offset Hwf.
    induction Hrep as [m g cs Hg|m bs v Hdec|fs sz al fbs fvs Hlen Hlenf Hfs IH Hpad
      |vars d sz al fbs t vm o tg w Hlen Hd Ht0 Hvm Hw IH Hpad Hrp|]; intros offset Hwf Hr Hpl.
    - exfalso. have Hp := mty_vread_pos _ _ _ _ Hr.
      destruct (Hpl offset) as [b Hb]; [lia|]. rewrite list_lookup_fmap in Hb.
      by destruct (cs !! offset).
    - rewrite fb_erase_plain. by eapply decode_vread.
    - apply mty_vread_tuple in Hr as (k & o & f & Hk & Hin & Hr).
      apply mty_wf_tuple_inv in Hwf as (_ & Hbd & Hwfs & _).
      have Hb := Forall_lookup_1 _ _ _ _ Hbd Hk. simpl in Hb.
      destruct (lookup_lt_is_Some_2 fvs k) as [fvk Hfvk];
        [rewrite Hlenf; by eapply lookup_lt_Some|].
      destruct (IH k (o, f) fvk Hk Hfvk (offset - o)%nat (Forall_lookup_1 _ _ _ _ Hwfs Hk) Hr)
        as (z & Hz & Hlo).
      { intros j Hj. rewrite lookup_list_slice decide_True /=; [|lia].
        apply Hpl. lia. }
      exists z. split; [|done]. simpl in Hz.
      rewrite /list_slice fmap_take fmap_drop -/(list_slice o (mty_size f) _) in Hz.
      rewrite bytes_reader_slice in Hz; [done|lia|].
      have := mty_vread_bound _ _ _ _ (Forall_lookup_1 _ _ _ _ Hwfs Hk) Hr. simpl. lia.
    - done.
    - done.
  Qed.

  (** A read that succeeds reads plain bytes. *)
  Lemma bytes_reader_erase_plain fbs offset it z :
    bytes_reader (fb_erase <$> fbs) offset it = Some z →
    ∀ j, (offset ≤ j < offset + int_size it)%nat → ∃ b, fbs !! j = Some (inr b).
  Proof.
    rewrite /bytes_reader. intros Hz j Hj.
    have Hlen : length (list_slice offset (int_size it) (fb_erase <$> fbs)) = int_size it.
    { move: Hz. rewrite /decode_int. by case_decide. }
    have Hdef := decode_int_defined _ _ _ Hz.
    destruct (lookup_lt_is_Some_2 (list_slice offset (int_size it) (fb_erase <$> fbs)) (j - offset))
      as [ab Hab]; [lia|].
    have Hab' := Hab. rewrite lookup_list_slice decide_True in Hab'; [|lia].
    rewrite list_lookup_fmap (_ : (offset + (j - offset) = j)%nat) in Hab'; [|lia].
    destruct (fbs !! j) as [[c|b]|] eqn:Hfb; simpl in Hab'; injection Hab' as <- || done.
    - exfalso. apply (Forall_lookup_1 _ _ _ _ Hdef Hab). done.
    - by exists b.
  Qed.

  (** The discriminator reads plain bytes: it gives the same discriminant on bytes that agree
      with them. *)
  Lemma decode_discr_plain_eq d fbs bs :
    reads_plain d fbs → length fbs = length bs →
    (∀ j b, fbs !! j = Some (inr b) → bs !! j = Some b) →
    decode_discr d (fb_erase <$> fbs) = decode_discr d bs.
  Proof.
    intros Hrp Hlen Hag. apply discr_eval_agree. intros offset it Hr. rewrite /bytes_reader. f_equal.
    apply list_eq. intros i. rewrite !lookup_list_slice. case_decide; [|done].
    rewrite list_lookup_fmap. destruct (fbs !! (offset + i)%nat) as [fb|] eqn:Hfb; simpl.
    - destruct (Hrp offset it (offset + i)%nat fb Hr) as [b ->]; [lia|done|]. simpl. by rewrite (Hag _ b).
    - symmetry. apply lookup_ge_None. apply lookup_ge_None in Hfb. lia.
  Qed.

  (** The reads of the discriminator of a well-formed enum are within its size. *)
  Lemma discr_reads_bound vars d sz al offset it :
    mty_wf (MEnum vars d sz al) → (offset, it) ∈ discr_reads d → (offset + int_size it ≤ sz)%nat.
  Proof. intros Hwf. apply mty_wf_enum_inv in Hwf as [(_ & Hu & _) _]. by eapply discr_uniform_pb_reads. Qed.

  (** The discriminant of fancy bytes does not depend on the payload of a variant, if the new
      payload is valid and plain at the reads of the discriminator
      ([decode_discr_payload]). *)
  Lemma decode_discr_payload_fancy R R' vars d sz al k vm o tg fbs fbs' w w' t :
    mty_wf (MEnum vars d sz al) → vars !! k = Some (vm, o, tg) →
    (∀ i, ¬ (o ≤ i < o + mty_size vm)%nat → fbs !! i = fbs' !! i) →
    length fbs' = sz → reads_plain d fbs' →
    frepr R vm (list_slice o (mty_size vm) fbs) w →
    frepr R' vm (list_slice o (mty_size vm) fbs') w' →
    decode_discr d (fb_erase <$> fbs) = Some t → decode_discr d (fb_erase <$> fbs') = Some t.
  Proof.
    intros Hwf Hk Hrest Hlen' Hrp' Hw Hw'.
    have Hwfvm : mty_wf vm.
    { have Hwf' := Hwf. apply mty_wf_enum_inv in Hwf' as [_ [Hwfs _]].
      exact (Forall_lookup_1 _ _ _ _ Hwfs Hk). }
    eapply decode_discr_payload; [done|done| |].
    { intros i Hi. rewrite !list_lookup_fmap Hrest //. }
    intros offset it lo hi z Hr Ho Hv Hz. have Hb := mty_vread_bound _ _ _ _ Hwfvm Hv.
    have Hrb := discr_reads_bound _ _ _ _ _ _ Hwf Hr.
    have Hpl := bytes_reader_erase_plain _ _ _ _ Hz.
    destruct (frepr_vread _ _ _ _ _ _ _ _ Hwfvm Hw Hv) as (z0 & Hz0 & Hlo0).
    { intros j Hj. rewrite lookup_list_slice decide_True; [|lia]. apply Hpl. lia. }
    destruct (frepr_vread _ _ _ _ _ _ _ _ Hwfvm Hw' Hv) as (z1 & Hz1 & Hlo1).
    { intros j Hj. rewrite lookup_list_slice decide_True; [|lia].
      destruct (lookup_lt_is_Some_2 fbs' (o + j)%nat) as [fb Hfb]; [lia|].
      destruct (Hrp' offset it (o + j)%nat fb Hr) as [b ->]; [lia|done|]. by exists b. }
    rewrite /list_slice fmap_take fmap_drop -/(list_slice o (mty_size vm) _)
      bytes_reader_slice // in Hz0.
    rewrite /list_slice fmap_take fmap_drop -/(list_slice o (mty_size vm) _)
      bytes_reader_slice // in Hz1.
    rewrite Hz in Hz0. injection Hz0 as <-. split; [done|]. by exists z1.
  Qed.

  (** Fancy bytes and plain bytes that agree outside the payload of a variant [k], where the
      fancy payload is valid and the plain payload decodes. *)
  Lemma decode_discr_payload_open R vars d sz al k vm o tg fbs bs w v t :
    mty_wf (MEnum vars d sz al) → vars !! k = Some (vm, o, tg) →
    frepr R vm (list_slice o (mty_size vm) fbs) w →
    decode_value vm (list_slice o (mty_size vm) bs) = Some v →
    (∀ i, ¬ (o ≤ i < o + mty_size vm)%nat → (fb_erase <$> fbs) !! i = bs !! i) →
    decode_discr d (fb_erase <$> fbs) = Some t → decode_discr d bs = Some t.
  Proof.
    intros Hwf Hk Hw Hv Hrest.
    have Hwfvm : mty_wf vm.
    { have Hwf' := Hwf. apply mty_wf_enum_inv in Hwf' as [_ [Hwfs _]].
      exact (Forall_lookup_1 _ _ _ _ Hwfs Hk). }
    eapply decode_discr_payload; [done|done|done|].
    intros offset it lo hi z Hr Ho Hvr Hz. have Hb := mty_vread_bound _ _ _ _ Hwfvm Hvr.
    have Hpl := bytes_reader_erase_plain _ _ _ _ Hz.
    destruct (frepr_vread _ _ _ _ _ _ _ _ Hwfvm Hw Hvr) as (z0 & Hz0 & Hlo0).
    { intros j Hj. rewrite lookup_list_slice decide_True; [|lia]. apply Hpl. lia. }
    destruct (decode_vread _ _ _ _ _ _ _ Hwfvm Hv Hvr) as (z1 & Hz1 & Hlo1).
    rewrite /list_slice fmap_take fmap_drop -/(list_slice o (mty_size vm) _)
      bytes_reader_slice // in Hz0.
    rewrite bytes_reader_slice // in Hz1.
    rewrite Hz in Hz0. injection Hz0 as <-. split; [done|]. by exists z1.
  Qed.

  (** Replacing a plain sub-value with the plain bytes [bs] of a value [v]. *)
  Lemma frepr_upd R m fbs fv o m' fvn bs v :
    reg_wf R → frepr R m fbs fv → fv_upd m fv o m' (fv_lift v) fvn → mty_wf m →
    decode_value m' bs = Some v →
    frepr R m (list_inserts o (inr <$> bs) fbs) fvn.
  Proof.
    intros HR Hrep Hupd. remember (fv_lift v) as fl eqn:Hfl. revert fbs Hrep.
    induction Hupd as [m fv fv'|fs sz al fvs k offset fm fvk o m' fv' fvk' Hk Hfvk Hupd IH
      |vars d sz al t w vm offset tg o m' fv' w' Hvm Hupd IH]; intros fbs Hrep Hwf Hdec.
    - subst. rewrite list_inserts_all; [by apply frepr_plain|].
      rewrite length_fmap (decode_value_length _ _ _ Hdec). by erewrite frepr_length.
    - inversion Hwf as [| | |? ? ? Hdisj Hin Hwfs| |]; simplify_eq.
      destruct (frepr_tuple_inv _ _ _ _ _ _ Hrep) as (Hlen & Hlenf & Hpad).
      have Hwffm := Forall_lookup_1 _ _ _ _ Hwfs Hk. simpl in Hwffm.
      have Hb := fv_upd_bound _ _ _ _ _ _ Hupd Hwffm.
      have Hin_k := Forall_lookup_1 _ _ _ _ Hin Hk. simpl in Hin_k.
      have HlenX : length (inr <$> bs : list (positive + AbstractByte)) = mty_size m'.
      { by rewrite length_fmap (decode_value_length _ _ _ Hdec). }
      apply frepr_tuple.
      + by rewrite length_inserts.
      + by rewrite length_insert.
      + intros j f fvj Hf Hfvj. destruct (decide (j = k)) as [->|Hne].
        * rewrite Hk in Hf. simplify_eq. rewrite list_lookup_insert in Hfvj; [|by eapply lookup_lt_Some].
          simplify_eq/=. rewrite list_slice_inserts_in; [|lia|lia].
          apply IH; [done| |done|done]. by eapply (frepr_field _ _ _ _ _ _ k (offset, fm)).
        * rewrite list_lookup_insert_ne in Hfvj; [|done].
          rewrite list_slice_inserts_out; [by eapply frepr_field|].
          destruct (Hdisj j k f.1 f.2 offset fm) as [?|?]; [done|by destruct f|done|lia|lia].
      + intros i fb Hi Hnf. rewrite list_lookup_inserts_Some in Hi.
        destruct Hi as [[_ Hi]|(Hr & _ & _)]; [by eapply Hpad|].
        exfalso. apply Hnf. exists (offset, fm). split; [by eapply elem_of_list_lookup_2|]. simpl. lia.
    - have Hwf' := Hwf. apply mty_wf_enum_inv in Hwf' as ([Hvars _] & Hwfs & _).
      have Hwfvm := Forall_lookup_1 _ _ _ _ Hwfs Hvm.
      have [Hsz _] := Forall_lookup_1 _ _ _ _ Hvars Hvm. simpl in Hsz.
      destruct (frepr_enum_inv _ _ _ _ _ _ _ _ Hrep)
        as (Hlen & Hd & Ht0 & Hrp & vm' & o' & tg' & Hvm' & Hpad).
      rewrite Hvm in Hvm'. simplify_eq.
      have Hb := fv_upd_bound _ _ _ _ _ _ Hupd Hwfvm.
      have HlenX : length (inr <$> bs : list (positive + AbstractByte)) = mty_size m'.
      { by rewrite length_fmap (decode_value_length _ _ _ Hdec). }
      have Hp := frepr_payload _ _ _ _ _ _ _ _ _ _ _ Hrep Hvm.
      have Hp' : frepr R vm' (list_slice o' (mty_size vm') (list_inserts (o' + o) (inr <$> bs) fbs)) w'.
      { rewrite list_slice_inserts_in; [|lia|lia]. by apply IH. }
      have Hrp' : reads_plain d (list_inserts (o' + o) (inr <$> bs) fbs).
      { intros offset it j fb Hr Hj Hfb. rewrite list_lookup_inserts_Some in Hfb.
        destruct Hfb as [[_ Hfb]|(_ & _ & Hfb)]; [by eapply Hrp|].
        rewrite list_lookup_fmap in Hfb. destruct (bs !! _); simplify_eq/=. by eexists. }
      eapply (frepr_enum R vars d _ al _ t vm' o' tg'); try done.
      + by rewrite length_inserts.
      + eapply (decode_discr_payload_fancy R R vars d _ al (Z.to_nat t) vm' o' tg' fbs);
          [done|done| |by rewrite length_inserts|done|done|done|done].
        intros i Hi. destruct (decide (i < o' + o)%nat).
        * rewrite list_lookup_inserts_lt //.
        * rewrite list_lookup_inserts_ge //. rewrite length_fmap in HlenX |- *. lia.
      + intros i fb Hi Hge. rewrite list_lookup_inserts_Some in Hi.
        destruct Hi as [[_ Hi]|(Hr & _ & _)]; [by eapply Hpad|]. lia.
  Qed.

  Lemma elem_of_list_slice {A} (x : A) o n (l : list A) : x ∈ list_slice o n l → x ∈ l.
  Proof.
    intros (i & Hi)%elem_of_list_lookup. rewrite lookup_list_slice in Hi.
    case_decide; [|done]. by eapply elem_of_list_lookup_2.
  Qed.

  Lemma fv_cells_tuple_inv fvs g :
    g ∈ fv_cells (FVTuple fvs) → ∃ k fv, fvs !! k = Some fv ∧ g ∈ fv_cells fv.
  Proof.
    rewrite /= elem_of_list_In in_concat. intros (l & Hl & Hg).
    apply in_map_iff in Hl as (fv & <- & Hfv). apply elem_of_list_In in Hfv.
    apply elem_of_list_lookup_1 in Hfv as [k Hk]. exists k, fv. split; [done|].
    by apply elem_of_list_In.
  Qed.

  Lemma fv_cells_union_inv cs ces g :
    g ∈ fv_cells (FVUnion cs ces) → ∃ j e, ces !! j = Some e ∧ g ∈ fv_cells e.2.
  Proof.
    rewrite /= elem_of_list_In in_concat. intros (l & Hl & Hg).
    apply in_map_iff in Hl as (e & <- & He). apply elem_of_list_In in He.
    apply elem_of_list_lookup_1 in He as [j Hj]. exists j, e. split; [done|].
    by apply elem_of_list_In.
  Qed.

  Lemma fv_cells_union cs ces j e g :
    ces !! j = Some e → g ∈ fv_cells e.2 → g ∈ fv_cells (FVUnion cs ces).
  Proof.
    intros Hj Hg. rewrite /= elem_of_list_In in_concat. exists (fv_cells e.2).
    split; [|by apply elem_of_list_In]. apply (in_map (λ e, fv_cells e.2)), elem_of_list_In.
    by eapply elem_of_list_lookup_2.
  Qed.

  (** The byte-cells of a group embedded in a fancy value are among its fancy bytes. *)
  Lemma frepr_cells_in R m fbs fv g :
    frepr R m fbs fv → g ∈ fv_cells fv →
    ∃ m' cs, R !! g = Some (m', cs) ∧ ∀ c, c ∈ cs → inl c ∈ fbs.
  Proof.
    induction 1 as [m g' cs Hg'|m bs v Hdec|fs sz al fbs fvs Hlen Hlenf Hfs IH Hpad
      |vars d sz al fbs t vm o tg w Hlen Hd Ht0 Hvm Hw IH Hpad
      |fs chs sz al fbs ces ufs Hlen Hnd Hufs Hdisj Hce Hfs IH Hpad]; intros Hg.
    - apply elem_of_list_singleton in Hg as ->. exists (mty_erase m), cs. split; [done|].
      intros c Hc. apply elem_of_list_fmap. eauto.
    - rewrite fv_cells_lift in Hg. by apply not_elem_of_nil in Hg.
    - destruct (fv_cells_tuple_inv _ _ Hg) as (k & fvk & Hk & Hgk).
      destruct (fs !! k) as [f|] eqn:Hf; [|apply lookup_ge_None in Hf; apply lookup_lt_Some in Hk; lia].
      destruct (IH k f fvk Hf Hk Hgk) as (m' & cs & HR & Hin). exists m', cs. split; [done|].
      intros c Hc. eapply elem_of_list_slice. by apply Hin.
    - destruct (IH Hg) as (m' & cs & HR & Hin). exists m', cs. split; [done|].
      intros c Hc. eapply elem_of_list_slice. by apply Hin.
    - destruct (fv_cells_union_inv _ _ _ Hg) as (j & e & Hj & Hge).
      destruct (Forall2_lookup_l _ _ _ _ _ Hufs Hj) as (f & Hf & _).
      destruct (IH j e f Hj Hf Hge) as (m' & cs & HR & Hin). exists m', cs. split; [done|].
      intros c Hc. eapply elem_of_list_slice. by apply Hin.
  Qed.
End frepr_ops.

(** ** More on sub-values *)
Lemma fv_sub_wf m fv o m' fv' : fv_sub m fv o m' fv' → mty_wf m → mty_wf m'.
Proof.
  induction 1 as [|fs sz al fvs k offset fm fvk o m' fv' Hk Hfvk Hsub IH
    |vars d sz al t w vm offset tg o m' fv' Hvm Hsub IH]; intros Hwf; [done| |].
  - inversion Hwf as [| | |? ? ? Hdisj Hin Hwfs| |]; simplify_eq. apply IH.
    exact (Forall_lookup_1 _ _ _ _ Hwfs Hk).
  - apply mty_wf_enum_inv in Hwf as (_ & Hwfs & _). apply IH.
    exact (Forall_lookup_1 _ _ _ _ Hwfs Hvm).
Qed.

(** A sub-value is at a multiple of its alignment, which divides that of the value (the
    alignment conditions of [mty_wf]). *)
Lemma fv_sub_aligned m fv o m' fv' :
  fv_sub m fv o m' fv' → mty_wf m →
  Nat.divide (mty_align m') o ∧ Nat.divide (mty_align m') (mty_align m).
Proof.
  induction 1 as [m fv|fs sz al fvs k offset fm fvk o m' fv' Hk Hfvk Hsub IH
    |vars d sz al t w vm offset tg o m' fv' Hvm Hsub IH]; intros Hwf.
  - split; [apply Nat.divide_0_r|apply Nat.divide_refl].
  - apply mty_wf_tuple_inv in Hwf as (_ & _ & Hwfs & _ & _ & Hfa).
    destruct (Forall_lookup_1 _ _ _ _ Hfa Hk) as [Ho Ha]. simpl in Ho, Ha.
    destruct IH as [IHo IHa]; [exact (Forall_lookup_1 _ _ _ _ Hwfs Hk)|].
    split; [apply Nat.divide_add_r; [by etrans|done]|by etrans].
  - apply mty_wf_enum_inv in Hwf as (_ & Hwfs & _ & _ & Hpa & _).
    destruct (Forall_lookup_1 _ _ _ _ Hpa Hvm) as (Ho & Ha & _). simpl in Ho, Ha.
    destruct IH as [IHo IHa]; [exact (Forall_lookup_1 _ _ _ _ Hwfs Hvm)|].
    split; [apply Nat.divide_add_r; [by etrans|done]|by etrans].
Qed.

(** A represented fancy value without cells is a plain value (with fancy chunks, a fancy
    union value without cells need not be a lift, unless it is represented: its chunks are then
    plain). *)
Lemma fv_nocells_lift R m fbs fv : frepr R m fbs fv → fv_cells fv = [] → ∃ v, fv = fv_lift v.
Proof.
  induction 1 as [m g cs Hg|m bs v Hdec|fs sz al fbs fvs Hlen Hlenf Hfs IH Hpad
    |vars d sz al fbs t vm o tg w Hlen Hd Ht0 Hvm Hw IH Hpad
    |fs chs sz al fbs ces ufs Hlen Hnd Hufs Hdisj Hce Hfs IH Hpad]; simpl; intros Hc.
  - done.
  - by exists v.
  - assert (∃ vs, fvs = map fv_lift vs) as [vs ->]; [|by exists (VTuple vs)].
    assert (∀ k fv, fvs !! k = Some fv → ∃ f, fs !! k = Some f) as Hf.
    { intros k fv Hk. apply lookup_lt_is_Some_2. rewrite -Hlenf. by eapply lookup_lt_Some. }
    clear Hlen Hlenf Hpad Hfs. revert fs Hf IH. induction fvs as [|fv fvs IHl]; intros fs Hf IH; [by exists []|].
    simpl in Hc. apply app_eq_nil in Hc as [Hc1 Hc2].
    destruct (Hf 0%nat fv eq_refl) as [f Hf0]. destruct fs as [|f' fs]; [done|].
    destruct (IH 0%nat f' fv eq_refl eq_refl Hc1) as [v ->].
    destruct (IHl Hc2 fs) as [vs ->].
    { intros k fv' Hk. by apply (Hf (S k) fv'). }
    { intros k f0 fv0 Hk Hk'. by apply (IH (S k) f0 fv0). }
    by exists (v :: vs).
  - destruct (IH Hc) as [v ->]. by exists (VVariant t v).
  - destruct ces as [|e ces].
    + inversion Hufs; subst. exists (VUnion (union_chunks chs (fb_erase <$> fbs))).
      simpl. f_equal. rewrite -fchunks_plain. f_equal.
      apply list_eq. intros i. rewrite !list_lookup_fmap.
      destruct (fbs !! i) as [fb|] eqn:Hi; [|done]. simpl.
      destruct (Hpad i fb Hi) as [b ->]; [by intros (f & ?%elem_of_nil & _)|done].
    + exfalso. inversion Hufs as [|? f ? ufs' Hf _]; subst.
      destruct (Hce 0%nat e f eq_refl eq_refl) as [Hne _]. simpl in Hc.
      by apply app_eq_nil in Hc as [? _].
Qed.

Section frepr_more.
  Implicit Types (fbs : list (positive + AbstractByte)) (bs : list (AbstractByte)).
  Implicit Types (R : gmap positive (mty * list positive)).

  (** A plain sub-value is represented by plain bytes. *)
  Lemma frepr_sub_plain R m fbs fv o m' fvs :
    reg_wf R → frepr R m fbs fv → fv_sub m fv o m' fvs → mty_wf m → fv_cells fvs = [] →
    ∃ bs v, list_slice o (mty_size m') fbs = inr <$> bs ∧ decode_value m' bs = Some v ∧
      fvs = fv_lift v.
  Proof.
    intros HR Hrep Hsub Hwf Hc.
    have Hr := frepr_sub _ _ _ _ _ _ _ HR Hrep Hsub Hwf.
    destruct (fv_nocells_lift _ _ _ _ Hr Hc) as [v ->].
    destruct (frepr_lift _ _ _ _ Hr) as (bs & Hbs & Hd). eauto.
  Qed.

  (** ** Fancy bytes with new plain bytes

  [fb_mix fbs bs'] keeps the byte-cells of [fbs] and takes its plain bytes from [bs'] (the
  bytes of a value with cells after a typed move: the cells keep their positions, and the
  other bytes are those that the [Store] wrote). *)
  Definition fb_mix (fbs : list (positive + AbstractByte)) (bs' : list AbstractByte) :=
    zip_with (λ fb b, match fb with inl c => inl c | inr _ => inr b end) fbs bs'.

  Lemma fb_mix_length fbs bs' : length bs' = length fbs → length (fb_mix fbs bs') = length fbs.
  Proof. intros. rewrite /fb_mix length_zip_with. lia. Qed.

  Lemma fb_mix_lookup fbs bs' i fb b :
    fbs !! i = Some fb → bs' !! i = Some b →
    fb_mix fbs bs' !! i = Some (match fb with inl c => inl c | inr _ => inr b end).
  Proof. intros Hfb Hb. by rewrite /fb_mix lookup_zip_with Hfb Hb. Qed.

  Lemma fb_mix_cells cs bs' : length bs' = length cs → fb_mix (inl <$> cs) bs' = inl <$> cs.
  Proof.
    revert bs'. induction cs as [|c cs IH]; intros [|b bs'] Hlen; simpl in *; try done; try lia.
    f_equal. apply IH. lia.
  Qed.

  Lemma fb_mix_plain bs bs' : length bs' = length bs → fb_mix (inr <$> bs) bs' = inr <$> bs'.
  Proof.
    revert bs'. induction bs as [|b bs IH]; intros [|b' bs'] Hlen; simpl in *; try done; try lia.
    rewrite /fb_mix /= -/(fb_mix (inr <$> bs) bs'). f_equal. apply IH. lia.
  Qed.

  (** The plain bytes of [fb_mix fbs bs'] are those of [bs']. *)
  Lemma fb_mix_lookup_inr fbs bs' i b : fb_mix fbs bs' !! i = Some (inr b) → bs' !! i = Some b.
  Proof.
    rewrite /fb_mix lookup_zip_with_Some. intros ([g|b0] & b' & Heq & _ & Hb'); by simplify_eq.
  Qed.

  Lemma fb_mix_app fbs1 fbs2 bs1 bs2 :
    length bs1 = length fbs1 → fb_mix (fbs1 ++ fbs2) (bs1 ++ bs2) = fb_mix fbs1 bs1 ++ fb_mix fbs2 bs2.
  Proof. intros. rewrite /fb_mix zip_with_app //. Qed.

  (** Plain bytes around fancy bytes with new plain bytes. *)
  Lemma fb_mix_mid_lookup_inr b1 fbs p b2 i b :
    length p = length fbs → ((inr <$> b1) ++ fb_mix fbs p ++ (inr <$> b2)) !! i = Some (inr b) →
    (b1 ++ p ++ b2) !! i = Some b.
  Proof.
    intros Hl. rewrite -{1}(fb_mix_plain b1 b1) // -{1}(fb_mix_plain b2 b2) //.
    rewrite -fb_mix_app; [|done]. rewrite -fb_mix_app; [|by rewrite length_fmap].
    apply fb_mix_lookup_inr.
  Qed.

  (** Bytes that keep the plain bytes of represented fancy bytes decode to a value that
      agrees with the fancy value (e.g. the bytes of a typed move, after its cells have been
      moved out). *)
  Lemma frepr_fv_agree R m fbs fv bs v :
    frepr R m fbs fv → (∀ i b, fbs !! i = Some (inr b) → bs !! i = Some b) →
    decode_value m bs = Some v → fv_agree m fv v.
  Proof.
    intros Hrep. revert bs v.
    induction Hrep as [m g cs Hg|m bs0 v0 Hdec|fs sz al fbs fvs Hlen Hlenf Hfs IH Hpad
      |vars d sz al fbs t vm o tg w Hlen Hdc Ht0 Hvm Hw IH Hpad Hrp
      |fs chs sz al fbs ces ufs]; intros bs v Hag Hd.
    - by destruct m.
    - have Hbs : bs = bs0.
      { apply list_eq. intros i. destruct (bs0 !! i) as [b|] eqn:Hb.
        - apply Hag. by rewrite list_lookup_fmap Hb.
        - apply lookup_ge_None in Hb. apply lookup_ge_None.
          rewrite (decode_value_length _ _ _ Hd) -(decode_value_length _ _ _ Hdec). lia. }
      subst bs. rewrite Hdec in Hd. injection Hd as <-. apply fv_agree_refl.
    - move: Hd. rewrite decode_value_tuple. case_decide as Hlb; [|done].
      intros (vs & Hvs & ->)%fmap_Some_1. apply mapM_Some in Hvs.
      apply fv_agree_tuple. split.
      { rewrite Hlenf. by eapply Forall2_length. }
      intros i o f fv w Hf Hfv Hw. eapply (IH i (o, f) fv Hf Hfv (list_slice o (mty_size f) bs)).
      + intros j b. cbn [fst snd]. rewrite !lookup_list_slice. case_decide; [apply Hag|done].
      + by destruct (Forall2_lookup_l _ _ _ _ _ Hvs Hf) as (w' & Hw' & Hd'); simplify_eq.
    - move: Hd. rewrite decode_value_enum. case_decide as Hlb; [|done].
      rewrite -(decode_discr_plain_eq d fbs bs) //; [|lia]. rewrite Hdc /=.
      rewrite decide_True //. rewrite Hvm /=. intros (w' & Hw' & ->)%fmap_Some_1.
      apply (proj2 (fv_agree_enum vars d sz al t w t w')). split; [done|]. rewrite Hvm. eapply (IH (list_slice o (mty_size vm) bs)); [|done].
      intros j b. rewrite !lookup_list_slice. case_decide; [apply Hag|done].
    - done.
  Qed.
End frepr_more.

(** ** The canonical fancy bytes of a fancy value

[fv_fbytes m fv] are the fancy bytes that a typed store of [fv] at [m] writes: a cell
[FVCell g] is its byte-cells, all labelled [g] (the canonical labels of [reg_wf]); a value
without cells is its encoding; a tuple and a variant are encoded field by field (padding
[Uninit]); a union is its fancy chunks, over the labels of its cell entries at their fields
([Uninit] elsewhere). The represented fancy bytes of [fv] have its labels
([frepr_canon]), and the plain bytes of [fv_fbytes m fv] are those of the encoding of the
value that bytes of [fv] decode to ([frepr_encode]). *)
Section fv_fbytes.
  Implicit Types (fbs : list (positive + AbstractByte)) (bs : list (AbstractByte)).
  Implicit Types (R : gmap positive (mty * list positive)).

  (** The writes of a tagger, as fancy bytes. *)
  Definition fwrite_tagger (tg : tagger) (base : list (positive + AbstractByte)) :=
    fill_fields ((λ e, (e.1.1, inr <$> encode_int e.1.2 e.2)) <$> tg) base.

  Fixpoint fv_fbytes (m : mty) (fv : FValue) {struct fv} : list (positive + AbstractByte) :=
    match fv, m with
    | FVCell g, _ => replicate (mty_size m) (inl g)
    | FVTuple fvs, MTuple fs sz _ =>
        (fix go fs fvs {struct fvs} := match fs, fvs with
          | (offset, fm) :: fs, fv :: fvs => list_inserts offset (fv_fbytes fm fv) (go fs fvs)
          | _, _ => replicate sz (inr Uninit) end) fs fvs
    | FVVariant t d, MEnum vars _ sz _ =>
        (fix pick vars n := match vars, n with
          | [], _ => replicate sz (inr Uninit)
          | (vm, o, tg) :: _, O =>
              fwrite_tagger tg (list_inserts o (fv_fbytes vm d) (replicate sz (inr Uninit)))
          | _ :: vars, S n => pick vars n end) vars (Z.to_nat t)
    | FVUnion fcs ces, MUnion fs chs sz _ =>
        fill_fields (zip chs.*1 fcs)
          ((fix go ces := match ces with
            | [] => replicate sz (inr Uninit)
            | (k, fve) :: ces =>
                match fs !! k with
                | Some (o, fm) =>
                    list_inserts o (fb_mix (fv_fbytes fm fve) (replicate (mty_size fm) Uninit)) (go ces)
                | None => go ces
                end
            end) ces)
    | _, _ => inr <$> encode_value m (default (VTuple []) (fv_unlift fv))
    end.

  (** The labels of the cell entries of a union, at their fields. *)
  Definition uentries_fb (fs : list (nat * mty)) (ces : list (nat * FValue))
      : list (nat * list (positive + AbstractByte)) :=
    omap (λ e, (λ f : nat * mty, (f.1, fb_mix (fv_fbytes f.2 e.2) (replicate (mty_size f.2) Uninit)))
      <$> fs !! e.1) ces.

  Lemma fv_fbytes_cell m g : fv_fbytes m (FVCell g) = replicate (mty_size m) (inl g).
  Proof. by destruct m. Qed.

  Lemma fv_fbytes_tuple fs sz al fvs :
    fv_fbytes (MTuple fs sz al) (FVTuple fvs) =
    fill_fields (zip_with (λ f fv, (f.1, fv_fbytes f.2 fv)) fs fvs) (replicate sz (inr Uninit)).
  Proof.
    simpl. revert fvs. induction fs as [|[o f] fs IH]; intros [|fv fvs]; simpl; try done.
    by rewrite IH.
  Qed.

  Lemma fv_fbytes_enum vars d sz al t w :
    fv_fbytes (MEnum vars d sz al) (FVVariant t w) =
    match vars !! Z.to_nat t with
    | Some (vm, o, tg) => fwrite_tagger tg (list_inserts o (fv_fbytes vm w) (replicate sz (inr Uninit)))
    | None => replicate sz (inr Uninit)
    end.
  Proof.
    simpl. generalize (Z.to_nat t). induction vars as [|[[vm o] tg] vars IH]; intros [|n]; simpl; auto.
  Qed.

  Lemma fv_fbytes_union fs chs sz al fcs ces :
    fv_fbytes (MUnion fs chs sz al) (FVUnion fcs ces) =
    fill_fields (zip chs.*1 fcs) (fill_fields (uentries_fb fs ces) (replicate sz (inr Uninit))).
  Proof.
    simpl. f_equal. induction ces as [|[k fve] ces IH]; [done|].
    rewrite /uentries_fb /=. destruct (fs !! k) as [[o fm]|]; simpl; by rewrite IH.
  Qed.

  (** The other cases: the encoding of the MiniRust value. *)
  Lemma fv_fbytes_other m fv :
    match fv, m with
    | FVCell _, _ | FVTuple _, MTuple _ _ _ | FVVariant _ _, MEnum _ _ _ _
    | FVUnion _ _, MUnion _ _ _ _ => False
    | _, _ => True end →
    fv_fbytes m fv = inr <$> encode_value m (default (VTuple []) (fv_unlift fv)).
  Proof. destruct fv, m; simpl; done. Qed.

  Lemma length_fv_fbytes m fv : length (fv_fbytes m fv) = mty_size m.
  Proof.
    destruct fv as [z|b|l|l pm|fvs|t d|g|fcs ces|vtable m' fv'];
      try (by rewrite fv_fbytes_cell length_replicate);
      destruct m as [it| |pt|fs sz al|vars dc sz al|fs chs sz al];
      try (rewrite fv_fbytes_other; [by rewrite length_fmap length_encode_value|done]).
    - by rewrite fv_fbytes_tuple length_fill_fields length_replicate.
    - rewrite fv_fbytes_enum. destruct (vars !! _) as [[[vm o] tg]|];
        rewrite /fwrite_tagger ?length_fill_fields ?length_inserts length_replicate //.
    - by rewrite fv_fbytes_union !length_fill_fields length_replicate.
  Qed.

  Lemma fmap_fill_fields {A B} (f : A → B) (ins : list (nat * list A)) (base : list A) :
    f <$> fill_fields ins base =
      fill_fields ((λ p : nat * list A, (p.1, f <$> p.2)) <$> ins) (f <$> base).
  Proof. induction ins as [|[o e] ins IH]; [done|]. by rewrite /= fmap_list_inserts IH. Qed.

  (** A value without cells: the encoding of its MiniRust value. *)
  Lemma fv_fbytes_lift m v : fv_fbytes m (fv_lift v) = inr <$> encode_value m v.
  Proof.
    revert m. induction v as [z|b|l|l pm|vs IH|t d IH|cs] using Value_ind'; intros m;
      destruct m as [it| |pt|fs sz al|vars dc sz al|fs chs sz al];
      try (rewrite fv_fbytes_other; [by rewrite fv_unlift_lift|done]).
    - cbn [fv_lift]. rewrite fv_fbytes_tuple encode_value_tuple fmap_fill_fields fmap_replicate.
      f_equal. revert vs IH. induction fs as [|f fs IHf]; intros [|v vs] IH; [done..|].
      apply Forall_cons in IH as [Hv IH]. simpl. f_equal; [by rewrite Hv|]. by apply IHf.
    - cbn [fv_lift]. rewrite fv_fbytes_enum encode_value_enum.
      destruct (vars !! _) as [[[vm o] tg]|]; [|by rewrite fmap_replicate].
      rewrite /fwrite_tagger /write_tagger fmap_fill_fields fmap_list_inserts fmap_replicate IH.
      f_equal. rewrite -list_fmap_compose. done.
    - cbn [fv_lift]. rewrite fv_fbytes_union /= fmap_fill_fields fmap_replicate. f_equal.
      clear. revert cs. induction chs as [|ch chs IH]; intros [|c cs]; [done..|].
      simpl. f_equal. apply IH.
  Qed.

  (** The labels of fancy bytes. *)
  Definition fb_label (fb : positive + AbstractByte) : option positive :=
    match fb with inl g => Some g | inr _ => None end.

  Lemma fb_label_inr bs : fb_label <$> ((inr : AbstractByte → positive + AbstractByte) <$> bs) =
    replicate (length bs) None.
  Proof. induction bs as [|b bs IH]; [done|]. by rewrite !fmap_cons IH. Qed.

  (** [fb_mix] depends only on the labels of its first argument. *)
  Lemma fb_mix_label fbs fbs' bs :
    fb_label <$> fbs = fb_label <$> fbs' → fb_mix fbs bs = fb_mix fbs' bs.
  Proof.
    revert fbs' bs. induction fbs as [|fb fbs IH]; intros [|fb' fbs'] bs Hl;
      rewrite ?fmap_nil ?fmap_cons in Hl; try done.
    injection Hl as Hl1 Hl2. destruct bs as [|b bs]; [done|].
    rewrite /fb_mix /= -/(fb_mix fbs bs) -/(fb_mix fbs' bs). f_equal; [|by apply IH].
    by destruct fb, fb'; simplify_eq/=.
  Qed.

  (** Fancy bytes are their labels mixed with plain bytes that agree with them. *)
  Lemma fb_mix_agree fbs fbs' bs :
    fb_label <$> fbs = fb_label <$> fbs' → length bs = length fbs →
    (∀ i b, fbs !! i = Some (inr b) → bs !! i = Some b) → fbs = fb_mix fbs' bs.
  Proof.
    revert fbs' bs. induction fbs as [|fb fbs IH]; intros [|fb' fbs'] [|b bs] Hl Hlen Hag;
      rewrite ?fmap_nil ?fmap_cons in Hl; simpl in Hlen; try done; try lia.
    injection Hl as Hl1 Hl2. rewrite /fb_mix /= -/(fb_mix fbs' bs). f_equal.
    - destruct fb as [g|b0], fb' as [g'|b0']; simplify_eq/=; [done|].
      have := Hag 0%nat b0 eq_refl. simpl. by intros [= ->].
    - apply IH; [done|lia|]. intros i b' Hi. by apply (Hag (S i)).
  Qed.

  Lemma fb_label_fb_mix fbs bs :
    length bs = length fbs → fb_label <$> fb_mix fbs bs = fb_label <$> fbs.
  Proof.
    revert bs. induction fbs as [|fb fbs IH]; intros [|b bs] Hl; simpl in Hl; try done; try lia.
    rewrite /fb_mix /= -/(fb_mix fbs bs). f_equal; [by destruct fb|]. apply IH. lia.
  Qed.

  (** *** Lookups in [fill_fields] *)
  Lemma lookup_fill_fields_cases {A} (ins : list (nat * list A)) (base : list A) i x :
    fill_fields ins base !! i = Some x →
    (base !! i = Some x ∧ ∀ k o e, ins !! k = Some (o, e) → (i < o ∨ o + length e ≤ i)%nat) ∨
    ∃ k o e, ins !! k = Some (o, e) ∧ (o ≤ i < o + length e)%nat ∧ e !! (i - o)%nat = Some x.
  Proof.
    induction ins as [|[o e] ins IH]; simpl.
    { intros Hx. left. split; [done|]. intros ???. by rewrite lookup_nil. }
    intros Hx. destruct (decide (o ≤ i < o + length e)%nat) as [Hi|Hi].
    - right. exists 0%nat, o, e. split; [done|]. split; [lia|].
      have Hlt := lookup_lt_Some _ _ _ Hx. rewrite length_inserts in Hlt.
      rewrite list_lookup_inserts in Hx; [done|lia|lia].
    - assert (fill_fields ins base !! i = Some x) as Hx'.
      { destruct (decide (i < o)%nat);
          [rewrite list_lookup_inserts_lt in Hx|rewrite list_lookup_inserts_ge in Hx]; [done|lia|done|lia]. }
      destruct (IH Hx') as [[Hb Hout]|(k & o' & e' & Hk & Hr & He)].
      + left. split; [done|]. intros [|k] o2 e2; simpl; [intros [= -> ->]; lia|apply Hout].
      + right. by exists (S k), o', e'.
  Qed.

  (** The fields [fs] filled with [Y f y] for the values [ys]. *)
  Lemma lookup_fill_zip_in {A B} (fs : list (nat * mty)) (ys : list B) (Y : nat * mty → B → list A)
      (base : list A) k f y i :
    fields_disjoint fs → (∀ k f y, fs !! k = Some f → ys !! k = Some y → length (Y f y) = mty_size f.2) →
    fs !! k = Some f → ys !! k = Some y → (f.1 ≤ i < f.1 + mty_size f.2)%nat → (i < length base)%nat →
    fill_fields (zip_with (λ f y, (f.1, Y f y)) fs ys) base !! i = Y f y !! (i - f.1)%nat.
  Proof.
    intros Hdisj HY Hk Hy Hi Hb. apply (lookup_fill_fields_in _ _ k).
    - by rewrite lookup_zip_with Hk /= Hy.
    - intros k' o' e' Hne (f' & y' & [= -> ->] & Hk' & Hy')%lookup_zip_with_Some.
      rewrite (HY k' f' y') // (HY k f y) //. destruct f as [o m], f' as [o2 m2].
      destruct (Hdisj k' k o2 m2 o m); simpl in *; [done|done|done|lia|lia].
    - by rewrite (HY k f y).
    - done.
  Qed.

  Lemma lookup_fill_zip_out {A B} (fs : list (nat * mty)) (ys : list B) (Y : nat * mty → B → list A)
      (base : list A) i :
    (∀ k f y, fs !! k = Some f → ys !! k = Some y → length (Y f y) = mty_size f.2) →
    ¬ in_field fs i → fill_fields (zip_with (λ f y, (f.1, Y f y)) fs ys) base !! i = base !! i.
  Proof.
    intros HY Hi. apply lookup_fill_fields_out.
    intros k o e (f & y & [= -> ->] & Hk & Hy)%lookup_zip_with_Some. rewrite (HY k f y) //.
    destruct (decide (f.1 ≤ i < f.1 + mty_size f.2)%nat); [|lia].
    exfalso. apply Hi. exists f. split; [by eapply elem_of_list_lookup_2|done].
  Qed.

  (** The chunks of [xs], filled over a base: [xs] on the chunks. *)
  Lemma lookup_fill_chunks_in {A} (chs : list (nat * nat)) (xs base : list A) i :
    ranges_disjoint chs → Forall (λ c, c.1 + c.2 ≤ length xs)%nat chs → length base = length xs →
    in_ranges chs i → fill_fields (zip chs.*1 (fchunks chs xs)) base !! i = xs !! i.
  Proof.
    intros Hdisj Hin Hlen ([o n] & Hr & Hj)%Exists_exists.
    apply elem_of_list_lookup in Hr as [k Hk]. rewrite /in_range /= in Hj.
    have Hb := Forall_lookup_1 _ _ _ _ Hin Hk. simpl in Hb.
    have Hl : length (list_slice o n xs) = n.
    { rewrite /list_slice length_take length_drop. lia. }
    rewrite (lookup_fill_fields_in _ _ k o (list_slice o n xs)).
    - rewrite /list_slice lookup_take; [|lia]. rewrite lookup_drop. f_equal. lia.
    - by rewrite /fchunks lookup_zip_with list_lookup_fmap Hk /= list_lookup_fmap Hk.
    - intros k' o' e' Hk' He'. rewrite lookup_zip_with_Some in He'.
      destruct He' as (o'' & e'' & [= -> ->] & Ho' & He'). rewrite list_lookup_fmap in Ho'.
      rewrite /fchunks list_lookup_fmap in He'.
      destruct (chs !! k') as [[o2 n2]|] eqn:Hk2; simplify_eq/=.
      have Hb2 := Forall_lookup_1 _ _ _ _ Hin Hk2. simpl in Hb2.
      rewrite /list_slice !length_take !length_drop.
      destruct (Hdisj k' k o'' n2 o n) as [?|?]; [done|done|done|lia|lia].
    - lia.
    - lia.
  Qed.

  Lemma lookup_fill_chunks_out {A} (chs : list (nat * nat)) (xs base : list A) i :
    Forall (λ c, c.1 + c.2 ≤ length xs)%nat chs → ¬ in_ranges chs i →
    fill_fields (zip chs.*1 (fchunks chs xs)) base !! i = base !! i.
  Proof.
    intros Hin Hi. apply lookup_fill_fields_out. intros k o e He.
    rewrite lookup_zip_with_Some in He. destruct He as (o' & e' & [= -> ->] & Ho & He).
    rewrite list_lookup_fmap in Ho. apply fmap_Some in Ho as ([o2 n2] & Hk & ->).
    rewrite /fchunks list_lookup_fmap Hk in He. injection He as <-. simpl.
    have Hb := Forall_lookup_1 _ _ _ _ Hin Hk. simpl in Hb.
    rewrite /list_slice length_take length_drop.
    destruct (decide (o2 ≤ i < o2 + n2)%nat); [|lia]. exfalso. apply Hi.
    apply Exists_exists. exists (o2, n2). split; [by eapply elem_of_list_lookup_2|done].
  Qed.

  (** The entries of a union as fields. *)
  Lemma uentries_fb_zip fs ces ufs :
    Forall2 (λ e f, fs !! e.1 = Some f) ces ufs →
    uentries_fb fs ces = zip_with (λ f e, (f.1, fb_mix (fv_fbytes f.2 e.2) (replicate (mty_size f.2) Uninit))) ufs ces.
  Proof. induction 1 as [|e f ces ufs Hf _ IH]; [done|]. by rewrite /uentries_fb /= Hf /= -IH. Qed.

  (** The plain bytes of the entries of a union are [Uninit]. *)
  Lemma uentries_fb_plain fs ces sz i b :
    fill_fields (uentries_fb fs ces) (replicate sz (inr Uninit)) !! i = Some (inr b) → b = Uninit.
  Proof.
    intros [[Hb _]|(k & o & e & Hk & _ & He)]%lookup_fill_fields_cases.
    - by apply lookup_replicate in Hb as [[= ->] _].
    - rewrite /uentries_fb in Hk. apply elem_of_list_lookup_2, elem_of_list_omap in Hk as (e' & _ & He').
      apply fmap_Some in He' as (f & _ & [= -> ->]).
      rewrite /fb_mix lookup_zip_with_Some in He. destruct He as (fb & b' & Hfb & _ & Hb').
      apply lookup_replicate in Hb' as [-> _]. by destruct fb; simplify_eq.
  Qed.

  (** *** The labels of represented fancy bytes are the canonical ones *)
  Lemma frepr_labels R m fbs fv :
    reg_wf R → mty_wf m → frepr R m fbs fv → fb_label <$> fbs = fb_label <$> fv_fbytes m fv.
  Proof.
    intros HR Hwf Hrep. revert Hwf.
    induction Hrep as [m g cs Hg|m bs v Hdec|fs sz al fbs fvs Hlen Hlenf Hfs IH Hpad
      |vars d sz al fbs t vm o tg w Hlen Hd Ht0 Hvm Hw IH Hpad Hrp
      |fs chs sz al fbs ces ufs Hlen Hnd Hufs Hdisj Hce Hfs IH Hpad]; intros Hwf.
    - rewrite fv_fbytes_cell (proj1 (HR _ _ _ Hg)) mty_size_erase -list_fmap_compose !fmap_replicate //.
    - rewrite fv_fbytes_lift !fb_label_inr length_encode_value.
      by rewrite (decode_value_length _ _ _ Hdec).
    - destruct (mty_wf_tuple_inv _ _ _ Hwf) as (Hdisj & Hin & Hwfs & _).
      rewrite fv_fbytes_tuple. apply list_eq. intros i. rewrite !list_lookup_fmap.
      have HY : ∀ k f y, fs !! k = Some f → fvs !! k = Some y →
        length (fv_fbytes f.2 y) = mty_size f.2 by intros; apply length_fv_fbytes.
      destruct (decide (i < sz)%nat) as [Hisz|Hisz]; last first.
      { rewrite !lookup_ge_None_2 // ?length_fill_fields ?length_replicate; lia. }
      destruct (decide (in_field fs i)) as [(f & Hf & Hi)|Hi].
      + apply elem_of_list_lookup in Hf as [k Hk].
        destruct (lookup_lt_is_Some_2 fvs k) as [fvk Hfvk].
        { rewrite Hlenf. by eapply lookup_lt_Some. }
        rewrite (lookup_fill_zip_in _ _ _ _ k f fvk) //; [|by rewrite length_replicate].
        rewrite -!list_lookup_fmap -(IH k f fvk Hk Hfvk (Forall_lookup_1 _ _ _ _ Hwfs Hk)).
        rewrite !list_lookup_fmap lookup_list_slice decide_True; [|lia].
        by rewrite (_ : (f.1 + (i - f.1) = i)%nat); [|lia].
      + rewrite lookup_fill_zip_out // lookup_replicate_2 //.
        destruct (lookup_lt_is_Some_2 fbs i) as [fb Hfb]; [lia|]. rewrite Hfb.
        by destruct (Hpad i fb Hfb Hi) as [b ->].
    - destruct (mty_wf_enum_inv _ _ _ _ Hwf) as ((Hvars & _ & _) & Hwfs & _).
      destruct (Forall_lookup_1 _ _ _ _ Hvars Hvm) as [Hsz Htw]. simpl in Hsz, Htw.
      destruct Htw as [Htg Htgd].
      rewrite fv_fbytes_enum Hvm. apply list_eq. intros i. rewrite !list_lookup_fmap.
      destruct (decide (i < sz)%nat) as [Hisz|Hisz]; last first.
      { rewrite !lookup_ge_None_2 // /fwrite_tagger ?length_fill_fields ?length_inserts ?length_replicate; lia. }
      destruct (decide (o ≤ i < o + mty_size vm)%nat) as [Hi|Hi].
      + rewrite /fwrite_tagger lookup_fill_fields_out; last first.
        { intros k o' e (en & Hen & [= -> ->])%list_lookup_fmap_Some.
          rewrite length_fmap length_encode_int.
          have := Forall_lookup_1 _ _ _ _ Htg Hen. simpl. lia. }
        rewrite list_lookup_inserts; [|rewrite length_fv_fbytes; lia|rewrite length_replicate; lia].
        rewrite -!list_lookup_fmap -(IH (Forall_lookup_1 _ _ _ _ Hwfs Hvm)).
        rewrite !list_lookup_fmap lookup_list_slice decide_True; [|lia].
        by rewrite (_ : (o + (i - o) = i)%nat); [|lia].
      + destruct (lookup_lt_is_Some_2 fbs i) as [fb Hfb]; [lia|]. rewrite Hfb.
        destruct (Hpad i fb Hfb Hi) as [b ->]. simpl.
        destruct (lookup_lt_is_Some_2 (fwrite_tagger tg (list_inserts o (fv_fbytes vm w)
          (replicate sz (inr Uninit)))) i) as [x Hx].
        { rewrite /fwrite_tagger length_fill_fields length_inserts length_replicate. lia. }
        rewrite Hx. apply lookup_fill_fields_cases in Hx as [[Hx _]|(k & o' & e & Hk & _ & He)].
        * assert (replicate sz (inr Uninit) !! i = Some x) as Hx'.
          { destruct (decide (i < o)%nat);
              [rewrite list_lookup_inserts_lt in Hx|rewrite list_lookup_inserts_ge in Hx];
              rewrite ?length_fv_fbytes; [done|lia|done|lia]. }
          by apply lookup_replicate in Hx' as [-> _].
        * apply list_lookup_fmap_Some in Hk as (en & _ & [= -> ->]).
          apply list_lookup_fmap_Some in He as (b' & _ & ->). done.
    - destruct (mty_wf_union_inv _ _ _ _ Hwf) as ((Hfsb & Hchd & Hchb) & Hwfs & _).
      rewrite fv_fbytes_union (uentries_fb_zip _ _ ufs) //.
      apply list_eq. intros i. rewrite !list_lookup_fmap.
      have Hchb' : Forall (λ c, c.1 + c.2 ≤ length fbs)%nat chs by rewrite Hlen.
      destruct (decide (i < sz)%nat) as [Hisz|Hisz]; last first.
      { rewrite !lookup_ge_None_2 // ?length_fill_fields ?length_replicate; lia. }
      destruct (decide (in_ranges chs i)) as [Hc|Hc].
      { rewrite lookup_fill_chunks_in //. by rewrite !length_fill_fields length_replicate. }
      rewrite lookup_fill_chunks_out //.
      have Hufb : ∀ j f, ufs !! j = Some f → (f.1 + mty_size f.2 ≤ sz)%nat.
      { intros j f Hj. destruct (Forall2_lookup_r _ _ _ _ _ Hufs Hj) as (e & _ & He).
        exact (Forall_lookup_1 _ _ _ _ Hfsb He). }
      have HY : ∀ j f (e : nat * FValue), ufs !! j = Some f → ces !! j = Some e →
        length (fb_mix (fv_fbytes f.2 e.2) (replicate (mty_size f.2) Uninit)) = mty_size f.2.
      { intros. rewrite fb_mix_length ?length_fv_fbytes ?length_replicate //. }
      destruct (decide (in_field ufs i)) as [(f & Hf & Hi)|Hi].
      + apply elem_of_list_lookup in Hf as [j Hj].
        destruct (Forall2_lookup_r _ _ _ _ _ Hufs Hj) as (e & He & Hef).
        rewrite (lookup_fill_zip_in ufs ces _ _ j f e) //; [|by rewrite length_replicate].
        rewrite -!list_lookup_fmap fb_label_fb_mix; [|by rewrite length_fv_fbytes length_replicate].
        rewrite -(IH j e f He Hj (Forall_lookup_1 _ _ _ _ Hwfs Hef)).
        rewrite !list_lookup_fmap lookup_list_slice decide_True; [|lia].
        by rewrite (_ : (f.1 + (i - f.1) = i)%nat); [|lia].
      + rewrite lookup_fill_zip_out // lookup_replicate_2 //.
        destruct (lookup_lt_is_Some_2 fbs i) as [fb Hfb]; [lia|]. rewrite Hfb.
        by destruct (Hpad i fb Hfb Hi) as [b ->].
  Qed.

  (** Represented fancy bytes are the canonical labels with any plain bytes that agree with
      them. *)
  Lemma frepr_canon R m fbs fv bs :
    reg_wf R → mty_wf m → frepr R m fbs fv → length bs = length fbs →
    (∀ i b, fbs !! i = Some (inr b) → bs !! i = Some b) → fbs = fb_mix (fv_fbytes m fv) bs.
  Proof. intros HR Hwf Hrep. apply fb_mix_agree. by eapply frepr_labels. Qed.

  (** The plain bytes of the canonical fancy bytes are those of the encoding of the value
      that bytes of [fv] decode to (bytes that agree with represented fancy bytes). *)
  Lemma frepr_encode R m fbs fv bs w :
    reg_wf R → mty_wf m → frepr R m fbs fv → length bs = length fbs →
    (∀ i b, fbs !! i = Some (inr b) → bs !! i = Some b) → decode_value m bs = Some w →
    ∀ i b, fv_fbytes m fv !! i = Some (inr b) → encode_value m w !! i = Some b.
  Proof.
    intros HR Hwf Hrep. revert bs w Hwf.
    induction Hrep as [m g cs Hg|m bs0 v Hdec|fs sz al fbs fvs Hlen Hlenf Hfs IH Hpad
      |vars d sz al fbs t vm o tg w0 Hlen Hd Ht0 Hvm Hw IH Hpad Hrp
      |fs chs sz al fbs ces ufs Hlen Hnd Hufs Hdisj Hce Hfs IH Hpad]; intros bs w Hwf Hlb Hag Hdw i b Hi.
    - rewrite fv_fbytes_cell in Hi. by apply lookup_replicate in Hi as [? _].
    - have Hbs : bs = bs0.
      { apply list_eq. intros j. destruct (bs0 !! j) as [b0|] eqn:Hj.
        - apply Hag. by rewrite list_lookup_fmap Hj.
        - apply lookup_ge_None in Hj. rewrite length_fmap in Hlb.
          apply lookup_ge_None. lia. }
      subst bs. rewrite Hdec in Hdw. injection Hdw as <-.
      rewrite fv_fbytes_lift list_lookup_fmap in Hi.
      destruct (encode_value m v !! i); by simplify_eq/=.
    - destruct (mty_wf_tuple_inv _ _ _ Hwf) as (Hdisj & Hin & Hwfs & _).
      move: Hdw. rewrite decode_value_tuple. case_decide as Hlbs; [|done].
      intros (ws & Hws & ->)%fmap_Some_1. apply mapM_Some in Hws.
      have Hlw := Forall2_length _ _ _ Hws.
      rewrite fv_fbytes_tuple in Hi. rewrite encode_value_tuple.
      have HY : ∀ k f y, fs !! k = Some f → fvs !! k = Some y →
        length (fv_fbytes f.2 y) = mty_size f.2 by intros; apply length_fv_fbytes.
      have HYe : ∀ k f y, fs !! k = Some f → ws !! k = Some y →
        length (encode_value f.2 y) = mty_size f.2 by intros; apply length_encode_value.
      have Hisz : (i < sz)%nat.
      { apply lookup_lt_Some in Hi. by rewrite length_fill_fields length_replicate in Hi. }
      destruct (decide (in_field fs i)) as [(f & Hf & Hfi)|Hni].
      + apply elem_of_list_lookup in Hf as [k Hk].
        destruct (lookup_lt_is_Some_2 fvs k) as [fvk Hfvk].
        { rewrite Hlenf. by eapply lookup_lt_Some. }
        destruct (lookup_lt_is_Some_2 ws k) as [wk Hwk].
        { rewrite -Hlw. by eapply lookup_lt_Some. }
        have Hfb := Forall_lookup_1 _ _ _ _ Hin Hk. simpl in Hfb.
        rewrite (lookup_fill_zip_in _ _ _ _ k f fvk) // in Hi; [|by rewrite length_replicate].
        rewrite (lookup_fill_zip_in _ _ (λ f y, encode_value f.2 y) _ k f wk) //;
          [|by rewrite length_replicate].
        apply (IH k f fvk Hk Hfvk (list_slice f.1 (mty_size f.2) bs) wk
          (Forall_lookup_1 _ _ _ _ Hwfs Hk)); [| |exact (Forall2_lookup_lr _ _ _ _ _ _ Hws Hk Hwk)|done].
        * rewrite /list_slice !length_take !length_drop. lia.
        * intros j b'. rewrite !lookup_list_slice. case_decide; [apply Hag|done].
      + rewrite lookup_fill_zip_out // in Hi. rewrite lookup_fill_zip_out //.
        apply lookup_replicate in Hi as [[= <-] _]. by rewrite lookup_replicate_2.
    - destruct (mty_wf_enum_inv _ _ _ _ Hwf) as ((Hvars & _ & _) & Hwfs & _).
      destruct (Forall_lookup_1 _ _ _ _ Hvars Hvm) as [Hsz Htw]. simpl in Hsz, Htw.
      destruct Htw as [Htg Htgd].
      rewrite decode_value_enum in Hdw. case_decide as Hlbs; [|done].
      rewrite -(decode_discr_plain_eq d fbs bs) // in Hdw; try lia. rewrite Hd /= in Hdw.
      case_decide; [|done]. rewrite Hvm /= in Hdw. apply fmap_Some_1 in Hdw as (wp & Hwp & ->).
      rewrite fv_fbytes_enum Hvm in Hi. rewrite encode_value_enum Hvm.
      have Hisz : (i < sz)%nat.
      { apply lookup_lt_Some in Hi. by rewrite /fwrite_tagger length_fill_fields length_inserts length_replicate in Hi. }
      rewrite /fwrite_tagger in Hi. rewrite /write_tagger.
      apply lookup_fill_fields_cases in Hi as [[Hi Hout]|(k & o' & e & Hk & Hr & He)].
      + rewrite lookup_fill_fields_out; last first.
        { intros k1 o1 e1 (en & Hen & [= -> ->])%list_lookup_fmap_Some.
          destruct (Hout k1 en.1.1 (inr <$> encode_int en.1.2 en.2 : list (positive + AbstractByte)))
            as [?|Hge]; [by rewrite list_lookup_fmap Hen|by left|].
          right. by rewrite length_fmap in Hge. }
        destruct (decide (o ≤ i < o + mty_size vm)%nat).
        * rewrite list_lookup_inserts in Hi; [|rewrite length_fv_fbytes; lia|rewrite length_replicate; lia].
          rewrite list_lookup_inserts; [|rewrite length_encode_value; lia|rewrite length_replicate; lia].
          apply (IH (list_slice o (mty_size vm) bs) wp (Forall_lookup_1 _ _ _ _ Hwfs Hvm)); [| |done|done].
          -- rewrite /list_slice !length_take !length_drop. lia.
          -- intros j b'. rewrite !lookup_list_slice. case_decide; [apply Hag|done].
        * assert (replicate sz (inr Uninit) !! i = Some (inr (A:=positive) b)) as Hi'.
          { destruct (decide (i < o)%nat);
              [rewrite list_lookup_inserts_lt in Hi|rewrite list_lookup_inserts_ge in Hi];
              rewrite ?length_fv_fbytes; [done|lia|done|lia]. }
          apply lookup_replicate in Hi' as [[= <-] _].
          destruct (decide (i < o)%nat);
            [rewrite list_lookup_inserts_lt|rewrite list_lookup_inserts_ge];
            rewrite ?length_encode_value ?lookup_replicate_2 //; lia.
      + apply list_lookup_fmap_Some in Hk as (en & Hen & [= -> ->]).
        rewrite length_fmap in Hr. apply list_lookup_fmap_Some in He as (b' & Hb' & [= <-]).
        rewrite (lookup_fill_fields_in _ _ k en.1.1 (encode_int en.1.2 en.2)) //.
        * by rewrite list_lookup_fmap Hen.
        * intros k' o2 e2 Hne (en' & Hen' & [= -> ->])%list_lookup_fmap_Some.
          rewrite !length_encode_int.
          destruct (Htgd k' k en'.1.1 (int_size en'.1.2) en.1.1 (int_size en.1.2)); [done| | |lia|lia].
          -- by rewrite /tagger_ranges list_lookup_fmap Hen'.
          -- by rewrite /tagger_ranges list_lookup_fmap Hen.
        * by rewrite length_inserts length_replicate.
    - destruct (mty_wf_union_inv _ _ _ _ Hwf) as ((Hfsb & Hchd & Hchb) & Hwfs & _).
      move: Hdw. rewrite /= decide_True; [|lia]. intros [= <-].
      rewrite fv_fbytes_union in Hi. cbn [encode_value].
      have Hisz : (i < sz)%nat.
      { apply lookup_lt_Some in Hi. by rewrite !length_fill_fields length_replicate in Hi. }
      destruct (decide (in_ranges chs i)) as [Hc|Hc].
      + rewrite lookup_fill_chunks_in // in Hi; [|by rewrite Hlen|by rewrite !length_fill_fields length_replicate].
        apply Hag in Hi. rewrite -Hi.
        apply (lookup_fill_chunks_in chs bs); [done|by rewrite Hlb Hlen|by rewrite length_replicate; lia|done].
      + rewrite lookup_fill_chunks_out // in Hi; [|by rewrite Hlen].
        apply uentries_fb_plain in Hi as ->.
        rewrite (lookup_fill_chunks_out chs bs) //; [by rewrite lookup_replicate_2|by rewrite Hlb Hlen].
  Qed.

  (** *** The union of one field ([MkUnion]) *)

  (** The cell entries of the union of field [i] with the fancy value [fv]. *)
  Definition ucell_of (i : nat) (fv : FValue) : list (nat * FValue) :=
    if decide (fv_cells fv = []) then [] else [(i, fv)].

  Lemma union_chunks_lookup chs bs bs' j :
    union_chunks chs bs = union_chunks chs bs' → in_ranges chs j → bs !! j = bs' !! j.
  Proof.
    intros Heq ([o n] & Hr & Hj)%Exists_exists. apply elem_of_list_lookup in Hr as [k Hk].
    rewrite /in_range /= in Hj.
    have Hk' : union_chunks chs bs !! k = union_chunks chs bs' !! k by rewrite Heq.
    rewrite /union_chunks !list_lookup_fmap Hk /= in Hk'. injection Hk' as Hs.
    have Hq : list_slice o n bs !! (j - o)%nat = list_slice o n bs' !! (j - o)%nat by rewrite Hs.
    rewrite !lookup_list_slice !decide_True in Hq; [|lia..].
    by rewrite (_ : (o + (j - o) = j)%nat) in Hq; [|lia].
  Qed.

  Lemma fchunks_ext {A} chs (xs ys : list A) :
    (∀ j, in_ranges chs j → xs !! j = ys !! j) → fchunks chs xs = fchunks chs ys.
  Proof.
    intros Hj. apply list_eq. intros k. rewrite /fchunks !list_lookup_fmap.
    destruct (chs !! k) as [[o n]|] eqn:Hk; [|done]. simpl. f_equal.
    apply list_eq. intros q. rewrite !lookup_list_slice. case_decide; [|done]. apply Hj.
    apply Exists_exists. exists (o, n). split; [by eapply elem_of_list_lookup_2|]. rewrite /in_range /=. lia.
  Qed.

  (** The field of bytes with the chunks of the union of field [o, fm] with value [w] decodes
      to [w], if the chunks cover the used bytes of the field. *)
  Lemma union_field_decode chs sz o fm bs' w :
    mty_wf fm → val_wf fm w → ranges_sub (shift_ranges o (mty_used fm)) chs →
    (o + mty_size fm ≤ sz)%nat → length bs' = sz →
    union_chunks chs bs' = union_chunks chs (list_inserts o (encode_value fm w) (replicate sz Uninit)) →
    decode_value fm (list_slice o (mty_size fm) bs') = Some w.
  Proof.
    intros Hwf Hw Hcov Hb Hl Hch. etrans; [|by apply decode_encode_value]. apply decode_used.
    { rewrite length_encode_value /list_slice length_take length_drop. lia. }
    intros j Hj. have Hjs := mty_used_bound _ _ Hwf Hj.
    rewrite lookup_list_slice decide_True //.
    rewrite (union_chunks_lookup _ _ _ _ Hch); last first.
    { apply (ranges_sub_spec (shift_ranges o (mty_used fm))); [done|]. apply in_ranges_shift. by exists j. }
    rewrite list_lookup_inserts; [|rewrite length_encode_value; lia|rewrite length_replicate; lia].
    by rewrite (_ : (o + j - o = j)%nat); [|lia].
  Qed.

  (** The chunks of the fancy bytes of the union of field [o, fm]: the canonical fancy bytes
      of the field, over [Uninit]. *)
  Lemma fchunks_mk_union R chs sz o fm fv bs' w :
    reg_wf R → mty_wf fm → (o + mty_size fm ≤ sz)%nat → length bs' = sz →
    union_chunks chs bs' = union_chunks chs (list_inserts o (encode_value fm w) (replicate sz Uninit)) →
    decode_value fm (list_slice o (mty_size fm) bs') = Some w →
    frepr R fm (fb_mix (fv_fbytes fm fv) (list_slice o (mty_size fm) bs')) fv →
    fchunks chs ((inr <$> take o bs') ++ fb_mix (fv_fbytes fm fv) (list_slice o (mty_size fm) bs') ++
      (inr <$> drop (o + mty_size fm) bs')) =
    fchunks chs (list_inserts o (fv_fbytes fm fv) (replicate sz (inr Uninit))).
  Proof.
    intros HR Hwf Hb Hl Hch Hd Hrep. apply fchunks_ext. intros j Hj.
    set p := list_slice o (mty_size fm) bs'.
    have Hlp : length p = mty_size fm by rewrite /p /list_slice length_take length_drop; lia.
    have HlF := length_fv_fbytes fm fv.
    have Hlm : length (fb_mix (fv_fbytes fm fv) p) = mty_size fm by rewrite fb_mix_length; lia.
    have Hc := union_chunks_lookup _ _ _ j Hch Hj.
    have Hrepl : ∀ j', bs' !! j' = replicate sz Uninit !! j' →
      inr <$> bs' !! j' = replicate sz (inr (A:=positive) Uninit) !! j'.
    { intros j' Hj'. by rewrite Hj' -list_lookup_fmap fmap_replicate. }
    destruct (decide (j < o)%nat).
    - rewrite lookup_app_l; [|rewrite length_fmap length_take; lia].
      rewrite list_lookup_fmap lookup_take // list_lookup_inserts_lt //.
      apply Hrepl. by rewrite Hc list_lookup_inserts_lt.
    - destruct (decide (j < o + mty_size fm)%nat).
      + rewrite lookup_app_r; [|rewrite length_fmap length_take; lia].
        rewrite length_fmap length_take Nat.min_l; [|lia].
        rewrite lookup_app_l; [|lia].
        rewrite list_lookup_inserts; [|lia|rewrite length_replicate; lia].
        destruct (lookup_lt_is_Some_2 (fv_fbytes fm fv) (j - o)) as [x Hx]; [lia|].
        destruct (lookup_lt_is_Some_2 p (j - o)) as [b' Hb']; [lia|].
        rewrite (fb_mix_lookup _ _ _ x b') // Hx.
        destruct x as [g|b]; [done|]. f_equal. f_equal.
        have He := frepr_encode R fm _ fv p w HR Hwf Hrep (eq_trans Hlp (eq_sym Hlm)) (fb_mix_lookup_inr _ _) Hd _ _ Hx.
        rewrite /p lookup_list_slice decide_True in Hb'; [|lia].
        rewrite (_ : (o + (j - o) = j)%nat) in Hb'; [|lia]. rewrite Hc in Hb'.
        rewrite list_lookup_inserts in Hb'; [|rewrite length_encode_value; lia|rewrite length_replicate; lia].
        rewrite He in Hb'. by injection Hb'.
      + rewrite lookup_app_r; [|rewrite length_fmap length_take; lia].
        rewrite lookup_app_r; [|rewrite length_fmap length_take; lia].
        rewrite list_lookup_fmap lookup_drop length_fmap length_take Nat.min_l; [|lia].
        rewrite list_lookup_inserts_ge; [|rewrite HlF; lia].
        rewrite Hlm (_ : (o + mty_size fm + (j - o - mty_size fm) = j)%nat); [|lia].
        apply Hrepl. rewrite Hc list_lookup_inserts_ge //. rewrite length_encode_value. lia.
  Qed.
End fv_fbytes.
