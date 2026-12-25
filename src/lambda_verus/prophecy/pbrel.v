From iris.prelude Require Import prelude.
From lrust.lang Require Import minirust fvalue.
From lrust.prophecy Require Import syn_type.
From lrust.util Require Import basic fancy_lists.
Set Default Proof Using "Type".

(** * Byte prophecies: the relation of a prophetic value to fancy bytes

[pbrel v fbs] ([design_docs/byte-prophecies.md], §4): the fancy bytes [fbs] can be the bytes of
a value whose prophetic value is [v : 𝔄]. It is defined by structural recursion on the
syntactic type, along the value-dependent MiniRust type of [v] ([lm_vmty (syn_meta 𝔄)
(sem_pmeta v)]):
- an integer, a boolean, a location, a raw pointer, a shared reference ([at_thin_ptrₛ]), a
  droppable unique borrow ([uniq_dropₛ]), a stand-alone vtable pointer ([vtable_ptrₛ]) or a box
  ([boxₛ]): plain bytes that decode to the MiniRust value of [v] (the pointer bytes of a
  box or a shared reference are determined by [v], since its location is part of it; the
  provenance of the bytes of an integer is free); the relation of a box is shallow: the
  bytes of its pointee ([bx_fbs]) are not related to the pointee;
- a unique borrow ([uniq_borₛ]): plain bytes that decode to a pointer at some location
  (its location is not part of its prophetic value), with the metadata of [v];
- a cell ([pcellₛ lm]): byte-cells, as many as the bytes of its contents;
- uninitialized memory [uninit_lmₛ lm]: plain bytes, as many as the bytes of its
  value-dependent MiniRust type ([n] for [uninitₛ n a]); a union: bytes of its size, plain outside the fields of
  its [Some] entries of types with cells ([ucfields]), whose chunks are those of its value,
  and with each [Some] entry related to the bytes of its field (see the cells in unions,
  [design_docs/union-cells-and-byte-prophecies.md], §2.2);
- a struct: the length of its MiniRust type, the fields at their offsets ([pfields]), and
  plain padding ([pad_plain]);
- an enum: the length, the discriminant of the variant of [v], its payload at its offset
  ([pvariant]), and plain bytes outside the payload ([rest_plain]);
- a slice: the elements at the multiples of the size of the element;
- [exec_funₛ]: plain bytes that decode to a pointer; every other type is zero-sized: no
  bytes.

So [pbrel] pins every byte that [frepr] pins: the bytes related to a value of a type
without cells ([syn_nocell]) are plain ([pbrel_nocell_plain]).

The generic lemma [pbrel_repr]: the fancy bytes that represent the fancy value of [x] (in a
well-formed registry) are related to every prophetic value of [x]. It is the constraint of
the byte component of the prophecy variable of a unique borrow ([pc_cstr] in
[typing/uniq_cmra.v]). *)

Implicit Type 𝔄 𝔅: syn_type.

(** The struct fields and the variants of [pbrel] (a struct: the field list [fs] of its
    MiniRust type, an enum: its variants [vars] and its discriminator [d], with the index [k]
    of the first variant of [𝔄l]); [pbrel_gstruct] and [pbrel_enum] unfold [pbrel] to them. *)
(** The bytes of [fbs] outside the payload at [o] of size [n] are plain (the rest of an
    enum), and outside the fields [fs] (the padding of a struct). *)
Definition rest_plain (o n: nat) (fbs: list fbyte) : Prop :=
  ∀ i fb, fbs !! i = Some fb → ¬ (o ≤ i < o + n)%nat → is_plain fb.
Definition pad_plain (fs: list (nat * mty)) (fbs: list fbyte) : Prop :=
  ∀ i fb, fbs !! i = Some fb → ¬ in_field fs i → is_plain fb.

Fixpoint pfields {𝔄l: list syn_type} (P: ∀ 𝔄: syn_type, 𝔄 → list fbyte → Prop)
    (fs: list (nat * mty)) (fbs: list fbyte) : plist proph_interp_of_syn_type 𝔄l → Prop :=
  match 𝔄l return plist proph_interp_of_syn_type 𝔄l → Prop with
  | [] => λ _, fs = []
  | 𝔄 :: 𝔄l' => λ v, match fs with
      | f :: fs' => P 𝔄 (phd v) (list_slice f.1 (mty_size f.2) fbs) ∧ @pfields 𝔄l' P fs' fbs (ptl v)
      | [] => False end
  end.

Fixpoint pvariant {𝔄l: list syn_type} (P: ∀ 𝔄: syn_type, 𝔄 → list fbyte → Prop)
    (vars: list (mty * nat * tagger)) (d: discr) (k: nat) (fbs: list fbyte) : psum proph_interp_of_syn_type 𝔄l → Prop :=
  match 𝔄l return psum proph_interp_of_syn_type 𝔄l → Prop with
  | [] => λ _, False
  | 𝔄 :: 𝔄l' => λ v, match v with
      | inl a => decode_discr d (fb_erase <$> fbs) = Some (Z.of_nat k) ∧
          ∃ vm o tg, vars !! k = Some (vm, o, tg) ∧ rest_plain o (mty_size vm) fbs ∧
            P 𝔄 a (list_slice o (mty_size vm) fbs)
      | inr v' => @pvariant 𝔄l' P vars d (S k) fbs v' end
  end.

(** The entries of a union and the bytes of their fields: a [Some] entry is related to the
    bytes at the offset [os] of its field ([design_docs/byte-prophecies.md], §4.1;
    [pbrel_union] unfolds [pbrel] to it). *)
Fixpoint uentries {𝔄l: list syn_type} (P: ∀ 𝔄: syn_type, 𝔄 → list fbyte → Prop)
    (os: list nat) (fbs: list fbyte)
    : plist (λ 𝔄, option (proph_interp_of_syn_type 𝔄)) 𝔄l → Prop :=
  match 𝔄l return plist (λ 𝔄, option (proph_interp_of_syn_type 𝔄)) 𝔄l → Prop with
  | [] => λ _, True
  | 𝔄 :: 𝔄l' => λ v,
      (∀ y, phd v = Some y → P 𝔄 y (list_slice (nth 0 os 0%nat) (syn_bsize 𝔄) fbs)) ∧
      @uentries 𝔄l' P (tail os) fbs (ptl v)
  end.

(** The fields of the [Some] entries of a union whose types may have cells (not
    [syn_nocell]), at the offsets [os]: the bytes of a union are plain outside them (the
    relaxed union case of [pbrel], [design_docs/union-cells-and-byte-prophecies.md], §2.2). *)
Fixpoint ucfields {F : syn_type → Type} (𝔄l : syn_typel) (os : list nat)
    : plist (λ 𝔄, option (F 𝔄)) 𝔄l → list (nat * mty) :=
  match 𝔄l return plist (λ 𝔄, option (F 𝔄)) 𝔄l → list (nat * mty) with
  | [] => λ _, []
  | 𝔄 :: 𝔄l' => λ v,
      (if phd v is Some _ then if syn_nocell 𝔄 then [] else [(nth 0 os 0%nat, syn_mty 𝔄)] else []) ++
      @ucfields F 𝔄l' (tail os) (ptl v)
  end.

Lemma nth_S_tail {A} (os: list A) j d : nth (S j) os d = nth j (tail os) d.
Proof. destruct os as [|a os]; [by destruct j|done]. Qed.

Lemma ucfields_nocell {F : syn_type → Type} 𝔄l os (v : plist (λ 𝔄, option (F 𝔄)) 𝔄l) :
  forallb syn_nocell 𝔄l → ucfields 𝔄l os v = [].
Proof.
  induction 𝔄l as [|𝔄 𝔄l IH] in os, v |- *; [done|]. destruct v as [o v].
  move=> /= /andb_True[H Hl]. rewrite IH //. destruct o; [|done]. by destruct (syn_nocell 𝔄).
Qed.

Lemma ucfields_in {F : syn_type → Type} 𝔄l os (v : plist (λ 𝔄, option (F 𝔄)) 𝔄l)
    (i : fin (length 𝔄l)) y :
  v -!! i = Some y → syn_nocell (𝔄l !!ₗ i) = false →
  (nth (fin_to_nat i) os 0%nat, syn_mty (𝔄l !!ₗ i)) ∈ ucfields 𝔄l os v.
Proof.
  induction 𝔄l as [|𝔄 𝔄l IH] in os, v, i, y |- *; [inv_fin i|]. destruct v as [o v].
  revert y. inv_fin i.
  - simpl. intros y -> Hn. rewrite Hn. by left.
  - intros j y Hj Hn. simpl. apply elem_of_app. right. rewrite nth_S_tail. by apply (IH _ _ _ y).
Qed.

(** The fancy bytes [fbs] are plain and decode to [w] at [m]. *)
Definition fbs_decode (m: mty) (fbs: list fbyte) (w: Value) : Prop :=
  ∃ bs, fbs = inr <$> bs ∧ decode_value m bs = Some w.

Fixpoint pbrel {𝔄} : 𝔄 → list fbyte → Prop :=
  match 𝔄 return 𝔄 → list fbyte → Prop with
  | intₛ it => λ z fbs, fbs_decode (MInt it) fbs (VInt z)
  | boolₛ => λ b fbs, fbs_decode MBool fbs (VBool b)
  | thin_ptrₛ => λ l fbs, fbs_decode (ptr_mty MKThin) fbs (VPtr l)
  | exec_funₛ _ => λ _ fbs, ∃ w, fbs_decode (ptr_mty MKThin) fbs w
  | at_thin_ptrₛ 𝔅 | uniq_dropₛ 𝔅 => λ v fbs, fbs_decode (ptr_mty (syn_kind 𝔅)) fbs (ptr_value v.1 (sem_pmeta v.2))
  | boxₛ 𝔅 => λ v fbs, fbs_decode (ptr_mty (syn_kind 𝔅)) fbs (ptr_value v.1.1 (sem_pmeta v.2))
  | uniq_borₛ 𝔅 => λ v fbs, ∃ l, fbs_decode (ptr_mty (syn_kind 𝔅)) fbs (ptr_value l (sem_pmeta v.1))
  | rptrₛ k => λ v fbs, fbs_decode (ptr_mty k) fbs (ptr_value v.1 v.2)
  | vtable_ptrₛ => λ v fbs, fbs_decode (MPtr PTVTablePtr) fbs (ptr_value v.1 PMThin)
  | uninit_lmₛ lm => λ x fbs, ∃ bs, fbs = inr <$> bs ∧
      length bs = mty_size (lm_vmty (`lm) (ulm_pmeta (lm_kind (`lm)) x))
  | pcellₛ lm => λ g fbs, ∃ cs, fbs = inl <$> cs ∧
      length cs = mty_size (lm_vmty (`lm) (pcell_pmeta (lm_kind (`lm)) g))
  | sliceₛ 𝔅 => λ vs fbs, length fbs = (length vs * syn_bsize 𝔅)%nat ∧
      ∀ j v, vs !! j = Some v → pbrel v (list_slice (j * syn_bsize 𝔅) (syn_bsize 𝔅) fbs)
  | gstructₛ L u 𝔄l => λ v fbs,
      match lm_vmty (syn_meta (gstructₛ L u 𝔄l)) (sem_pmeta (𝔄:=gstructₛ L u 𝔄l) v) with
      | MTuple fs sz _ => length fbs = sz ∧ pad_plain fs fbs ∧
          (fix go (𝔄l: list syn_type) (fs: list (nat * mty)) {struct 𝔄l} : plist proph_interp_of_syn_type 𝔄l → Prop :=
             match 𝔄l return plist proph_interp_of_syn_type 𝔄l → Prop with
             | [] => λ _, fs = []
             | 𝔄 :: 𝔄l' => λ v, match fs with
                 | f :: fs' => pbrel (phd v) (list_slice f.1 (mty_size f.2) fbs) ∧ go 𝔄l' fs' (ptl v)
                 | [] => False end
             end) 𝔄l fs v
      | _ => False
      end
  | enumₛ EL 𝔄l => λ v fbs,
      match lm_mty (syn_meta (enumₛ EL 𝔄l)) with
      | MEnum vars d sz _ => length fbs = sz ∧
          (fix go (𝔄l: list syn_type) (k: nat) {struct 𝔄l} : psum proph_interp_of_syn_type 𝔄l → Prop :=
             match 𝔄l return psum proph_interp_of_syn_type 𝔄l → Prop with
             | [] => λ _, False
             | 𝔄 :: 𝔄l' => λ v, match v with
                 | inl a => decode_discr d (fb_erase <$> fbs) = Some (Z.of_nat k) ∧
                     ∃ vm o tg, vars !! k = Some (vm, o, tg) ∧ rest_plain o (mty_size vm) fbs ∧
                       pbrel a (list_slice o (mty_size vm) fbs)
                 | inr v' => go 𝔄l' (S k) v' end
             end) 𝔄l 0%nat v
      | _ => False
      end
  | unionₛ UL 𝔄l => λ v fbs,
      length fbs = syn_bsize (unionₛ UL 𝔄l) ∧
      (∀ i fb, fbs !! i = Some fb → ¬ in_field (ucfields 𝔄l (union_offsets UL 𝔄l) v.2) i → is_plain fb) ∧
      v.1 = union_fchunks UL 𝔄l fbs ∧
      (fix go (𝔅l: list syn_type) (os: list nat) {struct 𝔅l}
           : plist (λ 𝔅, option (proph_interp_of_syn_type 𝔅)) 𝔅l → Prop :=
         match 𝔅l return plist (λ 𝔅, option (proph_interp_of_syn_type 𝔅)) 𝔅l → Prop with
         | [] => λ _, True
         | 𝔅 :: 𝔅l' => λ v,
             (∀ y, phd v = Some y → pbrel y (list_slice (nth 0 os 0%nat) (syn_bsize 𝔅) fbs)) ∧
             go 𝔅l' (tail os) (ptl v)
         end) 𝔄l (union_offsets UL 𝔄l) v.2
  (* A trait object: the bytes of its concrete value, of which the model only fixes the
     number. *)
  | dynₛ _ => λ v fbs, length fbs = mty_size (vtable_mty v.1.2)
  | _ => λ _ fbs, fbs = []
  end.

Lemma pbrel_gstruct L u 𝔄l (v: gstructₛ L u 𝔄l) fbs :
  pbrel v fbs ↔ match lm_vmty (syn_meta (gstructₛ L u 𝔄l)) (sem_pmeta v) with
      | MTuple fs sz _ => length fbs = sz ∧ pad_plain fs fbs ∧ pfields (@pbrel) fs fbs v
      | _ => False end.
Proof.
  cbn [pbrel]. destruct (lm_vmty _ _) as [| | |fs0 ? ?| |]; try done. do 2 apply and_iff_compat_l.
  generalize v. generalize fs0. clear. induction 𝔄l as [|𝔄 𝔄l IH]; intros fs v; [done|].
  destruct fs; simpl; [done|]. by rewrite IH.
Qed.
Lemma pbrel_enum EL 𝔄l (v: enumₛ EL 𝔄l) fbs :
  pbrel v fbs ↔ match lm_mty (syn_meta (enumₛ EL 𝔄l)) with
      | MEnum vars d sz _ => length fbs = sz ∧ pvariant (@pbrel) vars d 0 fbs v
      | _ => False end.
Proof.
  cbn [pbrel]. destruct (lm_mty _); try done. apply and_iff_compat_l.
  generalize v. generalize 0%nat. clear. induction 𝔄l as [|𝔄 𝔄l IH]; intros k v; [done|].
  destruct v; simpl; [done|]. by rewrite IH.
Qed.

Lemma pbrel_union UL 𝔄l (v: unionₛ UL 𝔄l) fbs :
  pbrel v fbs ↔ length fbs = syn_bsize (unionₛ UL 𝔄l) ∧
    (∀ i fb, fbs !! i = Some fb → ¬ in_field (ucfields 𝔄l (union_offsets UL 𝔄l) v.2) i → is_plain fb) ∧
    v.1 = union_fchunks UL 𝔄l fbs ∧ uentries (@pbrel) (union_offsets UL 𝔄l) fbs v.2.
Proof.
  cbn [pbrel]. do 3 apply and_iff_compat_l.
  generalize v.2. generalize (union_offsets UL 𝔄l). clear.
  induction 𝔄l as [|𝔄 𝔄l IH]; intros os v; [done|]. simpl. by rewrite IH.
Qed.

(** The entry [i] of the entries of a union, and the entries of a union with a single entry
    (or none). *)
Lemma uentries_lookup {𝔄l} (P: ∀ 𝔄: syn_type, 𝔄 → list fbyte → Prop) os fbs
    (v: plist (λ 𝔄, option (proph_interp_of_syn_type 𝔄)) 𝔄l)
    (i: fin (length 𝔄l)) y :
  uentries P os fbs v → v -!! i = Some y →
  P _ y (list_slice (nth (fin_to_nat i) os 0%nat) (syn_bsize (𝔄l !!ₗ i)) fbs).
Proof.
  induction 𝔄l as [|𝔄 𝔄l IH] in os, v, i, y |- *; [inv_fin i|].
  destruct v as [o v]. revert y. inv_fin i; [by intros y [H _]; apply H|].
  intros j y Hu Hy. rewrite /= nth_S_tail. by apply (IH (tail os) v j y (proj2 Hu)).
Qed.

Lemma uentries_pnone {𝔄l} (P: ∀ 𝔄: syn_type, 𝔄 → list fbyte → Prop) os fbs :
  uentries P os fbs (pnone (F:=λ 𝔄, proph_interp_of_syn_type 𝔄) 𝔄l).
Proof. induction 𝔄l as [|𝔄 𝔄l IH] in os |- *; [done|]. split; [done|apply IH]. Qed.

Lemma uentries_ponly {𝔄l} (P: ∀ 𝔄: syn_type, 𝔄 → list fbyte → Prop) os fbs
    (i: fin (length 𝔄l)) (y: proph_interp_of_syn_type (𝔄l !!ₗ i)) :
  P _ y (list_slice (nth (fin_to_nat i) os 0%nat) (syn_bsize (𝔄l !!ₗ i)) fbs) →
  uentries P os fbs (ponly (F:=λ 𝔄, proph_interp_of_syn_type 𝔄) i (Some y)).
Proof.
  intros Hy. induction 𝔄l as [|𝔄 𝔄l IH] in os, i, y, Hy |- *; [inv_fin i|].
  revert y Hy. inv_fin i.
  - intros y Hy. split; [by intros ? [= <-]|apply uentries_pnone].
  - intros j y Hy. split; [done|]. apply IH. by rewrite nth_S_tail in Hy.
Qed.

Lemma uentries_intro {𝔄l} (P: ∀ 𝔄: syn_type, 𝔄 → list fbyte → Prop) os fbs
    (v: plist (λ 𝔄, option (proph_interp_of_syn_type 𝔄)) 𝔄l) :
  (∀ (i: fin (length 𝔄l)) y, v -!! i = Some y →
     P _ y (list_slice (nth (fin_to_nat i) os 0%nat) (syn_bsize (𝔄l !!ₗ i)) fbs)) →
  uentries P os fbs v.
Proof.
  induction 𝔄l as [|𝔄 𝔄l IH] in os, v |- *; [done|]. destruct v as [o v]. intros Hall.
  split; [by apply (Hall 0%fin)|]. apply IH=> i y Hy.
  rewrite -nth_S_tail. by apply (Hall (FS i)).
Qed.

(** ** The generic lemma

The MiniRust types [ms] of the fields of a struct value [x] in its value-dependent MiniRust
type: each is that of the field, or [never_mty] (an unsized field of a struct without a
tail, which has no value). *)
Local Fixpoint fields_vmty_ok {𝔄l: syn_typel} (ms: list mty) : plist (~~) 𝔄l → Prop :=
  match 𝔄l return plist (~~) 𝔄l → Prop with
  | [] => λ _, ms = []
  | 𝔄 :: 𝔄l' => λ x, match ms with
      | m :: ms' => (m = syn_vmty (phd x) ∨ ∃ a, m = never_mty a) ∧ fields_vmty_ok ms' (ptl x)
      | [] => False end
  end.

Lemma syn_mty_vmty_or_never {𝔄} (x: ~~𝔄) : syn_mty 𝔄 = syn_vmty x ∨ ∃ a, syn_mty 𝔄 = never_mty a.
Proof.
  destruct (syn_sized 𝔄) eqn:Hs; [left; rewrite syn_vmty_sized; [done|by rewrite Hs]|].
  right. apply syn_mty_unsized. intros Hc. by rewrite Hs in Hc.
Qed.

Lemma fields_vmty_ok_syn {𝔄l} (x: plist (~~) 𝔄l) : fields_vmty_ok (syn_mty <$> 𝔄l) x.
Proof.
  induction 𝔄l as [|𝔄 𝔄l IH]; [done|]. destruct x as [y x]. split; [|apply IH].
  apply syn_mty_vmty_or_never.
Qed.

Lemma fields_vmty_ok_snoc {𝔄l 𝔗} (x: plist (~~) (𝔄l ++ [𝔗])) :
  fields_vmty_ok ((syn_mty <$> 𝔄l) ++ [syn_vmty (plast x)]) x.
Proof.
  induction 𝔄l as [|𝔄 𝔄l IH]; [destruct x as [y []]; by split; [left|]|].
  destruct x as [y x]. split; [apply syn_mty_vmty_or_never|apply (IH x)].
Qed.

(** The value-dependent MiniRust type of a struct: a tuple of the value-dependent types of its
    fields, unless its tail is a trait object (an invalid type, [never_mty]). *)
Lemma gstruct_vmty L u 𝔄l (x: ~~(gstructₛ L u 𝔄l)) :
  (∃ a, syn_vmty x = never_mty a) ∨
  ∃ offsets ms sz al, syn_vmty x = MTuple (zip offsets ms) sz al ∧ fields_vmty_ok ms x.
Proof.
  destruct u.
  - revert x. induction 𝔄l as [|𝔗 𝔄l _] using rev_ind; intros x.
    + right. do 4 eexists. split; [|done]. rewrite /syn_vmty /= /struct_mty /sl_mty. done.
    + destruct (lm_hasdyn (syn_meta 𝔗)) eqn:Hd.
      * left. exists 1%nat. rewrite /syn_vmty /= /gtail_meta fmap_app /= last_snoc.
        destruct (syn_meta 𝔗); simpl in Hd |- *; try done; by rewrite Hd.
      * right. rewrite syn_vmty_tstruct // /sl_mty. do 4 eexists. split; [done|].
        apply fields_vmty_ok_snoc.
  - right. rewrite /syn_vmty /= /struct_mty /sl_mty. do 4 eexists. split; [done|].
    apply fields_vmty_ok_syn.
Qed.

Lemma ptr_val_Some l pm w : ptr_val l pm = Some w → w = ptr_value l pm.
Proof.
  rewrite /ptr_val. case_decide; [|done]. destruct pm; [by intros [= <-]| |];
    case_decide; [by intros [= <-]|done|by intros [= <-]|done].
Qed.

Lemma syn_fval_enum_Some EL 𝔄l (x: ~~(enumₛ EL 𝔄l)) fv :
  syn_fval x = Some fv → ∃ i w, fv = FVVariant (Z.of_nat i) w.
Proof. simpl. destruct (to_xsum _) as [j [w|]]; simpl; [intros [= <-]; eauto|done]. Qed.

Lemma syn_fval_enum_inr EL 𝔄 𝔄l (x: ~~(enumₛ EL 𝔄l)) i w :
  syn_fval (𝔄:=enumₛ EL (𝔄 :: 𝔄l)) (inr x) = Some (FVVariant (Z.of_nat i) w) →
  ∃ i', i = S i' ∧ syn_fval (𝔄:=enumₛ EL 𝔄l) x = Some (FVVariant (Z.of_nat i') w).
Proof.
  simpl. destruct (to_xsum _) as [j [w'|]]; simpl; [|done]. intros [= Hj <-].
  exists (fin_to_nat j). split; [lia|done].
Qed.

Local Ltac pbrel_plain Hx Hr :=
  cbn [syn_fval] in Hx; apply fmap_Some in Hx as (?w & ?Hw & ->); rewrite fv_top_lift in Hr;
  apply frepr_lift in Hr as (?bs & -> & ?Hd).

Local Ltac pbrel_zst Hw Hd bs :=
  injection Hw as <-; apply decode_value_length in Hd; destruct bs; [done|by simpl in Hd].

Lemma plookup_pmap {A} {F G: A → Type} (f: ∀ X, F X → G X) {Xl: list A} (xl: plist F Xl) i :
  pmap f xl -!! i = f _ (xl -!! i).
Proof.
  induction Xl as [|X Xl IH] in xl, i |- *; [inv_fin i|]. destruct xl as [x xl].
  inv_fin i; [done|]. intros j. apply IH.
Qed.

Lemma pbrel_repr {𝔄} R (x: ~~𝔄) fv fbs π :
  reg_wf R → syn_fval x = Some fv → frepr R (syn_vmty x) fbs (fv_top fv) → pbrel (vπ x π) fbs.
Proof.
  intros HR. move: 𝔄 x fv fbs. fix FIX 1. intros 𝔄. destruct 𝔄; intros x fv fbs Hx Hr.
  36: { (* trait objects *)
    clear FIX. cbn [syn_fval] in Hx. injection Hx as <-. cbn [fv_top] in Hr.
    by apply frepr_length in Hr. }
  31: { (* slices *)
    cbn [syn_fval] in Hx. apply fmap_Some in Hx as (fvs & Hfvs & ->). cbn [fv_top] in Hr.
    destruct (syn_sized 𝔄) eqn:Hs; last first.
    { exfalso. rewrite /syn_vmty /syn_sized /= in Hr Hs. destruct (syn_meta 𝔄); simpl in Hr; try done;
        by eapply frepr_never_false. }
    rewrite syn_vmty_slice in Hr; [|by rewrite Hs].
    apply mapM_Some in Hfvs.
    destruct (frepr_tuple_inv _ _ _ _ _ _ Hr) as (Hlen & _). cbn [pbrel vπ]. split.
    { rewrite Hlen length_fmap. apply (mty_size_array (syn_mty 𝔄) (length x)). }
    intros j v (y & Hy & ->)%list_lookup_fmap_Some.
    destruct (Forall2_lookup_l _ _ _ _ _ Hfvs Hy) as (fvj & Hfvj & Hyj).
    have Hj : (j < length x)%nat by eapply lookup_lt_Some.
    apply (FIX _ y fvj); [done|]. apply frepr_top_intro. rewrite syn_vmty_sized; [|by rewrite Hs].
    apply (frepr_field _ _ _ _ _ _ j (j * syn_bsize 𝔄, syn_mty 𝔄)%nat _ Hr); [|done].
    by apply lookup_array_fields. }
  30: { (* enums *)
    destruct (syn_fval_enum_Some _ _ _ _ Hx) as (i & w & ->). cbn [fv_top] in Hr.
    apply pbrel_enum. change (lm_mty (syn_meta (enumₛ e l))) with (syn_vmty x) in *.
    revert Hr. rewrite /syn_vmty /= /enum_meta /= /enum_mty /el_mty.
    set EL' := enum_lay _ _ _. intros Hr.
    destruct (frepr_enum_inv _ _ _ _ _ _ _ _ Hr) as (Hlen & Hd & _ & _ & vm & o & tg & Hvm & Hrest).
    have Hp := frepr_payload _ _ _ _ _ _ _ _ _ _ _ Hr.
    split; [done|]. rewrite Nat2Z.id in Hvm Hp.
    have Hms : ∀ j m o tg, zip_with (λ m v, (m, v.1, v.2)) ((λ 𝔄, lm_mty (syn_meta 𝔄)) <$> l) EL'.(el_vars) !! (0 + j)%nat = Some (m, o, tg) →
      (syn_mty <$> l) !! j = Some m.
    { intros j m o' tg'. rewrite /= lookup_zip_with !list_lookup_fmap.
      destruct (l !! j) as [𝔅|]; simpl; [|done].
      destruct (EL'.(el_vars) !! j); simpl; [|done]. by intros [= <- _ _]. }
    clear Hr Hlen. set vars := zip_with _ _ _ in Hd Hp Hvm Hms Hrest |- *.
    have Hrp : ∀ m n t, vars !! (0 + i)%nat = Some (m, n, t) → rest_plain n (mty_size m) fbs.
    { intros m n t. rewrite /= Hvm. by intros [= <- <- _]. }
    clear Hrest. set d := el_discr EL' in Hd |- *.
    clearbody vars d. clear EL'.
    cut (∀ (x: ~~(enumₛ e l)) k i, syn_fval x = Some (FVVariant (Z.of_nat i) w) →
      decode_discr d (fb_erase <$> fbs) = Some (Z.of_nat (k + i)) →
      (∀ m n t, vars !! (k + i)%nat = Some (m, n, t) → frepr R m (list_slice n (mty_size m) fbs) w) →
      (∀ m n t, vars !! (k + i)%nat = Some (m, n, t) → rest_plain n (mty_size m) fbs) →
      is_Some (vars !! (k + i)%nat) →
      (∀ j m o tg, vars !! (k + j)%nat = Some (m, o, tg) → (syn_mty <$> l) !! j = Some m) →
      pvariant (@pbrel) vars d k fbs (vπ x π)).
    { intros Hc. apply (Hc x 0%nat i); [done|done|done|done|by eexists|done]. }
    clear Hx Hd Hvm Hp Hms Hrp x i.
    induction l as [|𝔄 l IH]; intros x k i Hx Hd Hp Hrp Hsome Hms; [done|].
    destruct x as [y|x'].
    - simpl in Hx. destruct (syn_fval y) as [w'|] eqn:Hy; [|done]. simpl in Hx. injection Hx as Hi <-.
      have Hi0 : i = 0%nat by lia. subst i.
      rewrite Nat.add_0_r in Hd Hp Hrp Hsome. destruct Hsome as [[[m n] t] Hm].
      simpl. split; [done|]. exists m, n, t. split; [done|]. split; [by apply (Hrp _ _ t)|].
      have Hm' := Hms 0%nat m n t. rewrite Nat.add_0_r in Hm'. specialize (Hm' Hm).
      simpl in Hm'. injection Hm' as <-. specialize (Hp _ _ _ Hm).
      destruct (syn_mty_vmty_or_never y) as [E|[a E]]; rewrite E in Hp |- *.
      + apply (FIX _ y w'); [done|by apply frepr_top_intro].
      + exfalso. by eapply frepr_never_false.
    - apply syn_fval_enum_inr in Hx as (i' & -> & Hx').
      apply (IH x' (S k) i'); [done|by rewrite Nat.add_succ_comm|by rewrite Nat.add_succ_comm|by rewrite Nat.add_succ_comm|by rewrite Nat.add_succ_comm|].
      intros j m o2 tg2 Hj. apply (Hms (S j) m o2 tg2). by rewrite Nat.add_succ_r. }
  29: { (* structs *)
    cbn [syn_fval] in Hx. apply fmap_Some in Hx as (fvs & Hfvs & ->). cbn [fv_top] in Hr.
    apply pbrel_gstruct. rewrite sem_pmeta_vπ.
    change (lm_vmty (syn_meta (gstructₛ s b l)) (syn_pmeta x)) with (syn_vmty x).
    destruct (gstruct_vmty _ _ _ x) as [[a Hm]|(offsets & ms & sz & al & Hm & Hok)].
    { exfalso. rewrite Hm in Hr. by eapply frepr_never_false. }
    rewrite Hm. rewrite Hm in Hr.
    destruct (frepr_tuple_inv _ _ _ _ _ _ Hr) as (Hlen & Hlf & Hpad). split; [done|]. split; [done|].
    have Hf := frepr_field _ _ _ _ _ _ _ _ _ Hr. clear Hm Hr Hlen Hpad. cbn [vπ].
    revert x offsets ms fvs Hok Hfvs Hlf Hf.
    induction l as [|𝔄 l IH]; intros x offsets ms fvs Hok Hfvs Hlf Hf.
    - simpl in Hok. subst ms. by destruct offsets.
    - destruct x as [y x], ms as [|m ms]; [done|]. destruct Hok as [Hm Hok].
      simpl in Hfvs. destruct (syn_fval y) as [fv0|] eqn:Hy; [|done]. simpl in Hfvs.
      destruct (mapM id _) as [fvs'|] eqn:Hfvs'; [|done]. simpl in Hfvs. injection Hfvs as <-.
      destruct offsets as [|o offsets]; [done|]. simpl. split.
      + have Hr := Hf 0%nat (o, m) fv0 eq_refl eq_refl. simpl in Hr.
        destruct Hm as [->|[a ->]]; [apply (FIX _ y fv0); [done|by apply frepr_top_intro]|].
        exfalso. by eapply frepr_never_false.
      + apply (IH x offsets ms fvs'); [done|done|simpl in Hlf; lia|].
        intros k f fv Hk Hfk. by apply (Hf (S k)). }
  30: { (* unions, with cells: [union_frepr_chunks], [union_frepr_plain],
          [union_frepr_field] *)
    assert (∀ (i: fin (length l)) (y: ~~(l !!ₗ i)) fv fbs, syn_fval y = Some fv →
      frepr R (syn_vmty y) fbs (fv_top fv) → pbrel (vπ y π) fbs) as Hall.
    { clear x Hx Hr fv fbs. induction l as [|𝔄0 l IH]; intros i; [inv_fin i|].
      inv_fin i; [intros y fv fbs; by apply (FIX _ y)|by apply IH]. }
    clear FIX. rewrite syn_vmty_sized in Hr; [|done]. rewrite (syn_fval_top x fv) in Hr; [|discriminate|done].
    destruct (union_frepr_chunks _ _ _ _ _ _ Hx Hr) as (Hch & Hlen & ces & Hfv).
    apply pbrel_union. split_and!.
    - by rewrite Hlen.
    - intros p fb Hp Hnin.
      destruct (union_frepr_plain _ _ _ _ _ _ _ _ Hx Hr Hp) as [?|(i & y & fvy & Hy & Hfy & Hc & Hpi)];
        [done|]. exfalso. apply Hnin. exists (union_offset u l i, syn_mty (l !!ₗ i)). split; [|done].
      apply (ucfields_in _ _ _ i (vπ y π)).
      + cbn [vπ snd]. by rewrite plookup_pmap Hy.
      + destruct (syn_nocell (l !!ₗ i)) eqn:Hn; [|done]. exfalso. apply Hc.
        move: Hfy. rewrite syn_fval_nocell; [|by rewrite Hn]. intros (w & _ & ->)%fmap_Some_1.
        apply fv_cells_lift.
    - done.
    - apply uentries_intro. intros i y' Hy'. cbn [vπ snd] in Hy'. rewrite plookup_pmap in Hy'.
      move: Hy'. destruct (_ -!! _) as [y|] eqn:Hy; [|done]. intros [= <-].
      destruct (union_frepr_field _ _ _ _ _ _ _ _ Hx Hr Hy) as (fvy & Hfy & Hry & _).
      apply (Hall i y fvy); [done|]. apply frepr_top_intro.
      destruct (syn_mty_vmty_or_never y) as [E|[a E]]; [by rewrite -E|].
      exfalso. rewrite E in Hry. by eapply frepr_never_false. }
  21: { (* cells *)
    clear FIX. cbn [syn_fval] in Hx. injection Hx as <-. cbn [fv_top] in Hr.
    inversion Hr as [m g cs Hg Hm Hfbs| m bs v Hd Hm Hfbs Hv| | |]; subst.
    - exists cs. split; [done|]. by rewrite (reg_wf_length _ _ _ _ HR Hg) mty_size_erase.
    - by destruct v. }
  22: { (* uninitialized memory *)
    clear FIX. cbn [syn_fval] in Hx. injection Hx as <-. rewrite /ulm_fval fv_top_tag_lift in Hr.
    apply frepr_lift in Hr as (bs & -> & Hd). exists bs. split; [done|].
    by apply decode_value_length in Hd. }
  all: clear FIX; pbrel_plain Hx Hr; cbn [syn_val] in Hw.
  all: [> (* int *) revert Hw; case_decide; intros [= <-]; by exists bs
    | (* bool *) injection Hw as <-; by exists bs
    | pbrel_zst Hw Hd bs | pbrel_zst Hw Hd bs | pbrel_zst Hw Hd bs | pbrel_zst Hw Hd bs | pbrel_zst Hw Hd bs | pbrel_zst Hw Hd bs | pbrel_zst Hw Hd bs | pbrel_zst Hw Hd bs | pbrel_zst Hw Hd bs | pbrel_zst Hw Hd bs
    | (* at_thin_ptr *) apply ptr_val_Some in Hw as ->; exists bs; split; [done|];
        by rewrite -syn_decode_at_thin_ptr /= sem_pmeta_vπ
    | (* uniq_bor *) destruct x as [[[[[l x0] ξi] d] g] idx]; apply ptr_val_Some in Hw as ->;
        exists l, bs; split; [done|]; by rewrite -syn_decode_uniq_bor /= sem_pmeta_vπ
    | pbrel_zst Hw Hd bs | pbrel_zst Hw Hd bs | pbrel_zst Hw Hd bs | pbrel_zst Hw Hd bs | pbrel_zst Hw Hd bs | pbrel_zst Hw Hd bs | pbrel_zst Hw Hd bs
    | (* thin_ptr *) revert Hw; case_decide; intros [= <-]; by exists bs
    | pbrel_zst Hw Hd bs
    | (* exec_fun *) done
    | pbrel_zst Hw Hd bs | pbrel_zst Hw Hd bs
    | (* rptr *) revert Hw; case_decide; [|done]; intros ->%ptr_val_Some; by exists bs
    | (* box *) apply ptr_val_Some in Hw as ->; exists bs; split; [done|];
        by rewrite -syn_decode_box /= sem_pmeta_vπ
    | pbrel_zst Hw Hd bs | (* vtable_ptr *) apply ptr_val_Some in Hw as ->; by exists bs
    | (* uniq_drop *) apply ptr_val_Some in Hw as ->; exists bs; split; [done|];
        by rewrite -syn_decode_uniq_drop /= sem_pmeta_vπ
    | pbrel_zst Hw Hd bs].
Qed.

(** The same for the fancy bytes of a value of a sized type ([syn_fbytes]). *)
Lemma pbrel_fbytes {𝔄} R (x: ~~𝔄) fbs π :
  reg_wf R → syn_fbytes R x fbs → pbrel (vπ x π) fbs.
Proof.
  intros HR (_ & fv & Hfv & Hr). destruct (syn_sized 𝔄) eqn:Hs.
  - apply (pbrel_repr R x fv); [done|done|]. apply frepr_top_intro.
    rewrite syn_vmty_sized; [done|by rewrite Hs].
  - destruct (syn_mty_unsized 𝔄) as [a Ha]; [intros Hc; by rewrite Hs in Hc|]. rewrite Ha in Hr.
    by apply frepr_never_false in Hr.
Qed.

(** ** Plainness

The bytes related to a value of a type without cells ([syn_nocell]) are plain. *)
Definition fbs_plain (fbs: list fbyte) : Prop := ∀ fb, fb ∈ fbs → is_plain fb.

Lemma fbs_plain_fmap bs : fbs_plain (inr <$> bs).
Proof. intros fb (b & -> & _)%elem_of_list_fmap. by eexists. Qed.

Lemma fbs_plain_inr fbs : fbs_plain fbs → ∃ bs, fbs = inr <$> bs.
Proof. apply plain_inr. Qed.

Lemma fbs_plain_slice fbs o n i fb :
  fbs_plain (list_slice o n fbs) → fbs !! i = Some fb → (o ≤ i < o + n)%nat → is_plain fb.
Proof.
  intros Hpl Hi Hr. apply Hpl, elem_of_list_lookup. exists (i - o)%nat.
  rewrite lookup_list_slice decide_True; [|lia]. rewrite -Hi. f_equal. lia.
Qed.

Lemma pbrel_nocell_plain {𝔄} (v: 𝔄) fbs : syn_nocell 𝔄 → pbrel v fbs → fbs_plain fbs.
Proof.
  move: 𝔄 v fbs. fix FIX 1. intros 𝔄 v fbs Hnc Hr.
  destruct 𝔄;
    try (clear FIX; by destruct Hr as (bs & -> & _); apply fbs_plain_fmap);
    try (clear FIX; by destruct Hr as (? & bs & -> & _); apply fbs_plain_fmap);
    try (clear FIX; by cbn [pbrel] in Hr; subst fbs; intros ? []%elem_of_nil);
    try (clear FIX; done).
  - (* structs *)
    apply pbrel_gstruct in Hr. move: Hr. destruct (lm_vmty _ _) as [| | |fs sz al| |]; try (by intros []).
    intros (_ & Hpad & Hfs).
    assert (Forall (λ f, fbs_plain (list_slice f.1 (mty_size f.2) fbs)) fs) as Hall.
    { simpl in Hnc. clear Hpad. revert Hnc fs v Hfs. induction l as [|𝔄 l IH]; intros Hnc fs v Hfs.
      - simpl in Hfs. by subst.
      - destruct fs as [|f fs]; [done|]. destruct Hfs as [H0 Hfs].
        apply andb_True in Hnc as [Hn0 Hnc].
        constructor; [by apply (FIX _ (phd v))|]. by apply (IH Hnc fs (ptl v)). }
    clear FIX. intros fb (i & Hi)%elem_of_list_lookup.
    destruct (decide (in_field fs i)) as [(f & Hf & Hfi)|]; [|by eapply Hpad].
    apply (fbs_plain_slice fbs f.1 (mty_size f.2) i); [|done|done]. by apply (proj1 (Forall_forall _ _) Hall f Hf).
  - (* enums *)
    apply pbrel_enum in Hr. move: Hr. destruct (lm_mty _) as [| | | |vars d sz al|]; try (by intros []).
    intros [_ Hv]. simpl in Hnc. revert Hnc v Hv. generalize 0%nat.
    induction l as [|𝔄 l IH]; intros k Hnc v Hv; [done|].
    apply andb_True in Hnc as [Hn0 Hnc]. destruct v as [a|v'].
    + destruct Hv as (_ & vm & o & tg & _ & Hrest & Ha).
      have Hpl := FIX _ a _ Hn0 Ha. clear FIX IH.
      intros fb (i & Hi)%elem_of_list_lookup.
      destruct (decide (o ≤ i < o + mty_size vm)%nat); [by eapply fbs_plain_slice|by eapply Hrest].
    + by apply (IH (S k) Hnc v').
  - (* unions: no field with cells *)
    clear FIX. apply pbrel_union in Hr as (_ & Hpl & _). intros fb (i & Hi)%elem_of_list_lookup.
    apply (Hpl i fb Hi). rewrite ucfields_nocell //. by intros (f & ?%elem_of_nil & _).
Qed.

(** An integer is related to the plain bytes of its encoding (the witness of inhabitedness
    of the byte constraint of an integer type, [cbrel_inh_int] of [typing/uniq_util.v]). *)
Lemma pbrel_int it z : int_in_range it z → pbrel (𝔄:=intₛ it) z (inr <$> encode_int it z).
Proof.
  intros Hz. exists (encode_int it z). split; [done|]. by rewrite /= decode_encode_int.
Qed.

(** ** The length of related bytes of a sized type *)

Lemma lm_vmty_sized lm pm : lm_sized lm → lm_vmty lm pm = lm_mty lm.
Proof. by destruct lm. Qed.

Lemma pbrel_slength {𝔄} (v: 𝔄) fbs : syn_sized 𝔄 → pbrel v fbs → length fbs = syn_bsize 𝔄.
Proof.
  intros Hs. rewrite /syn_sized in Hs.
  rewrite /syn_bsize /syn_mty.
  destruct 𝔄; cbn [pbrel];
    try (by intros ->); try (by intros (bs & -> & ?%decode_value_length); rewrite length_fmap);
    try (by intros (? & bs & -> & ?%decode_value_length); rewrite length_fmap);
    try (by intros (bs & -> & Hl%decode_value_length);
      rewrite length_fmap Hl /=; try rewrite /pt_size;
      rewrite ?pt_kind_at_thin_ptr ?minirust_ops.ls_kind_pointee -?syn_kind_meta);
    try (by intros (? & bs & -> & Hl%decode_value_length);
      rewrite length_fmap Hl /=; try rewrite /pt_size;
      rewrite ?minirust_ops.ls_kind_pointee -?syn_kind_meta).
  - intros (cs & -> & Hl). rewrite length_fmap Hl. by rewrite lm_vmty_sized.
  - intros (bs & -> & Hl). rewrite length_fmap Hl. by rewrite lm_vmty_sized.
  - rewrite (lm_vmty_sized _ _ Hs). destruct (lm_mty _); try done. by intros [-> _].
  - destruct (lm_mty _); try done. by intros [-> _].
  - exfalso. move: Hs. cbn [syn_meta]. rewrite /slice_meta. by destruct (syn_meta 𝔄).
  - by intros [Hl _].
Qed.
