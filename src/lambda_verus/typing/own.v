From lrust.typing Require Export type.
From lrust.typing Require Import freeable_util bytes_layout gmb_cells.
From guarding Require Import guard tactics.
From lrust.lifetime Require Import lifetime_full.
Set Default Proof Using "Type".

(** * Owning pointers to bytes

[own_ty n ty] is an owning pointer whose pointee lives in the byte region of the
heap (see [lang/heap.v]): it owns the bytes that represent the value of the pointee at its
value-dependent MiniRust type ([vbytes_own ty l x], [bytes_own ty l x] for a sized type), and
the freeable token of these bytes in the block of the box ([own_blk]: [n] bytes for a sized
pointee) (see [design_docs/minirust-memory-model.md]).

The bytes are the _contents_ [gcont l (ty_mty ty) (ty_fval x)]
([typing/gcont.v], [design_docs/guarded-mutable-borrows-plan.md]): the plain bytes of the
fancy bytes of the fancy value of [x], and the move rights of the cells that it embeds
(which are GMB instances, [typing/gmb_cells.v]); the bytes at the positions of a cell are the
contents of the cell. A value of a type without cells ([NoCell]), or with a MiniRust value,
owns plain bytes [l ↦b bs] with [ty_bytes ty x bs] ([bytes_own_nocell],
[bytes_own_to_bytes]); the fancy bytes of any value can be turned into plain bytes by
dropping its cells ([bytes_own_forget], which needs the registry of the cells). The fancy
bytes split along the layout of structs ([bytes_own_struct]).

The pointee is read and written with the typed [Load] and [Store] of [ty_mty ty]:
[wp_own_ty_load], [wp_own_ty_store], [wp_own_ty_new] and
[wp_own_ty_delete]. *)

Implicit Type 𝔄 𝔅: syn_type.

(** ** Pure helpers on [fill_fields] *)

Lemma lookup_zip_fst_slices {A} (fs: list (nat * mty)) (xs: list A) k o e :
  zip fs.*1 ((λ f, list_slice f.1 (mty_size f.2) xs) <$> fs) !! k = Some (o, e) ↔
  ∃ f, fs !! k = Some f ∧ o = f.1 ∧ e = list_slice f.1 (mty_size f.2) xs.
Proof.
  rewrite lookup_zip_with !list_lookup_fmap. destruct (fs !! k) as [f|]; simpl.
  - split; [intros [= <- <-]; by eexists|]. by intros (? & [= <-] & -> & ->).
  - split; [done|]. by intros (? & ? & _).
Qed.

(** The fancy bytes of a tuple are its fields filled over any base that agrees with them
    outside the fields. *)
Lemma fill_fields_slices {A} (fs: list (nat * mty)) (xs base: list A) :
  fields_disjoint fs → Forall (λ f, f.1 + mty_size f.2 ≤ length xs)%nat fs →
  length base = length xs → (∀ i, ¬ in_field fs i → base !! i = xs !! i) →
  fill_fields (zip fs.*1 ((λ f, list_slice f.1 (mty_size f.2) xs) <$> fs)) base = xs.
Proof.
  intros Hdisj Hin Hlb Hout. set ins := zip fs.*1 _.
  have Hle : ∀ f, f ∈ fs → (f.1 + mty_size f.2 ≤ length xs)%nat.
  { intros f Hf. by eapply Forall_forall in Hin. }
  have Hls : ∀ f, f ∈ fs → length (list_slice f.1 (mty_size f.2) xs) = mty_size f.2.
  { intros f Hf. have := Hle f Hf. rewrite /list_slice length_take length_drop. lia. }
  apply list_eq. intros i. destruct (decide (in_field fs i)) as [(f & Hf & Hi)|Hn].
  - destruct (elem_of_list_lookup_1 _ _ Hf) as [k Hk].
    have Hf' := Hls f Hf. have Hl := Hle f Hf.
    rewrite (lookup_fill_fields_in ins base k f.1 (list_slice f.1 (mty_size f.2) xs)).
    + rewrite /list_slice lookup_take; [|lia]. rewrite lookup_drop. f_equal. lia.
    + apply lookup_zip_fst_slices. by eexists.
    + intros k' o' e' Hk' (f' & Hk'' & -> & ->)%lookup_zip_fst_slices.
      rewrite Hf' (Hls f'); [|by eapply elem_of_list_lookup_2].
      destruct f as [o m], f' as [o2 m2]; simpl in *.
      destruct (Hdisj k' k o2 m2 o m) as [?|?]; [done|done|done|lia|lia].
    + rewrite Hf'. lia.
    + lia.
  - rewrite lookup_fill_fields_out; [by apply Hout|].
    intros k o e (f & Hk & -> & ->)%lookup_zip_fst_slices.
    have Hf : f ∈ fs by eapply elem_of_list_lookup_2.
    rewrite Hls //. destruct (decide (f.1 ≤ i < f.1 + mty_size f.2)%nat); [|lia].
    exfalso. apply Hn. by exists f.
Qed.

Lemma zip_fst_zip_with {A B} (fs: list (nat * mty)) (fvs: list A) (ys: list B) :
  length fvs = length fs →
  zip fs.*1 ys = zip_with (λ (p : (nat * mty) * A) y, (p.1.1, y)) (zip fs fvs) ys.
Proof.
  revert fvs ys. induction fs as [|f fs IH]; intros [|fv fvs] [|y ys] Hl; simplify_eq/=; [done..|].
  f_equal. by apply IH.
Qed.

Section own_ty.
  Context `{!typeG Σ}.

  (** ** The contents of tuples, for any layout *)

  (** The bytes of a tuple outside its fields (with any contents). *)
  Definition pad_own (l : thin_ptr) (fs : list (nat * mty)) (sz : nat) : iProp Σ :=
    ∃ bs : list abyte, ⌜length bs = sz⌝ ∗
      [∗ list] i ↦ b ∈ bs, if decide (in_field fs i) then emp else (l +ₗ i) ↦b [b].

  Global Instance pad_own_timeless l fs sz : Timeless (pad_own l fs sz).
  Proof. apply bi.exist_timeless=> bs. apply _. Qed.

  (** The bytes [bs] of a tuple outside its fields. *)
  Definition pad_own_at (l: thin_ptr) (fs: list (nat * mty)) (sz: nat) (bs: list abyte) : iProp Σ :=
    ⌜length bs = sz⌝ ∗
      [∗ list] i ↦ b ∈ bs, if decide (in_field fs i) then emp else (l +ₗ i) ↦b [b].


  (** Byte chunks at the fields [fs] and the padding make the bytes of the tuple, whose slices
      at the fields are the chunks. *)
  Lemma bytes_fields_pad_sl l (fs: list (nat * mty)) (bss: list (list abyte)) sz :
    fields_disjoint fs → Forall (λ f, f.1 + mty_size f.2 ≤ sz)%nat fs →
    (∀ j f bs, fs !! j = Some f → bss !! j = Some bs → length bs = mty_size f.2) →
    ([∗ list] f; bs ∈ fs; bss, (l +ₗ Z.of_nat f.1) ↦b bs) ∗ pad_own l fs sz ⊢
    ∃ bs, l ↦b bs ∗ ⌜length bs = sz ∧
      ∀ j f bsj, fs !! j = Some f → bss !! j = Some bsj → list_slice f.1 (mty_size f.2) bs = bsj⌝.
  Proof.
    iIntros (Hdisj Hin Hlj) "[Fs (%bs0 & %Hl0 & Hp)]".
    set ins := zip_with (λ (f: nat * mty) (bs: list abyte), (f.1, bs)) fs bss.
    set bs := fill_fields ins bs0.
    have Hlbs : length bs = sz by rewrite length_fill_fields.
    have Hins : ∀ j f bsj, fs !! j = Some f → bss !! j = Some bsj → ins !! j = Some (f.1, bsj).
    { intros j f bsj Hf Hb. by rewrite /ins lookup_zip_with Hf /= Hb. }
    have Hslice : ∀ j f bsj, fs !! j = Some f → bss !! j = Some bsj →
      list_slice f.1 (mty_size f.2) bs = bsj.
    { intros j f bsj Hf Hb. rewrite -(Hlj j f bsj Hf Hb).
      apply (list_slice_fill_fields ins _ j); [by apply Hins| |].
      - intros j' o' e' Hj' (f' & bsj' & [= -> ->] & Hf' & Hb')%lookup_zip_with_Some.
        rewrite (Hlj j' f' bsj' Hf' Hb') (Hlj j f bsj Hf Hb).
        destruct f as [o fm], f' as [o2 fm2]; simpl in *.
        destruct (Hdisj j' j o2 fm2 o fm) as [?|?]; [done|done|done|lia|lia].
      - rewrite (Hlj j f bsj Hf Hb) Hl0. exact (Forall_lookup_1 _ _ _ _ Hin Hf). }
    have Hpadbs : ∀ i, ¬ in_field fs i → bs !! i = bs0 !! i.
    { intros i Hi. rewrite lookup_fill_fields_out //.
      intros j o e (f & bsj & [= -> ->] & Hf & Hb)%lookup_zip_with_Some.
      rewrite (Hlj j f bsj Hf Hb).
      destruct (decide (f.1 ≤ i < f.1 + mty_size f.2)%nat); [|lia].
      exfalso. apply Hi. exists f. split; [by eapply elem_of_list_lookup_2|done]. }
    iExists bs. iSplit; [|done].
    rewrite heap_mapsto_bytes_pos (big_sepL_fields _ bs fs) //; last first.
    { rewrite Hlbs. eapply Forall_impl; [exact Hin|]. simpl. lia. }
    iSplitL "Fs".
    - iApply (big_sepL2_to_sepL_l with "Fs"). intros j f bsj Hf Hb.
      rewrite (Hslice j f bsj Hf Hb) heap_mapsto_bytes_pos.
      apply big_sepL_mono=> ?? _. by rewrite shift_thin_ptr_assoc_nat.
    - iApply (big_sepL_same_length with "Hp"); [by rewrite Hlbs|].
      intros i b b' Hb Hb'. case_decide as Hi; [done|].
      rewrite Hpadbs // Hb' in Hb. by injection Hb as <-.
  Qed.

  Lemma bytes_fields_pad l (fs: list (nat * mty)) (bss: list (list abyte)) sz :
    fields_disjoint fs → Forall (λ f, f.1 + mty_size f.2 ≤ sz)%nat fs →
    (∀ j f bs, fs !! j = Some f → bss !! j = Some bs → length bs = mty_size f.2) →
    ([∗ list] f; bs ∈ fs; bss, (l +ₗ Z.of_nat f.1) ↦b bs) ∗ pad_own l fs sz ⊢
    ∃ bs, l ↦b bs ∗ ⌜length bs = sz⌝.
  Proof.
    iIntros (Hdisj Hin Hlj) "H".
    iDestruct (bytes_fields_pad_sl with "H") as (bs) "[Hbs [%Hl _]]"; [done..|].
    iExists bs. by iFrame.
  Qed.

  (** ** Tuples at exact fancy bytes *)

  Lemma big_sepL_exist_l2 {A B} (Φ : A → B → iProp Σ) (xs : list A) :
    ([∗ list] x ∈ xs, ∃ y, Φ x y) ⊣⊢ ∃ ys, [∗ list] x; y ∈ xs; ys, Φ x y.
  Proof.
    induction xs as [|x xs IH]; simpl.
    - iSplit; [iIntros "_"; by iExists []|by iIntros "_"].
    - rewrite IH. iSplit.
      + iIntros "[(%y & H) (%ys & Hs)]". iExists (y :: ys). by iFrame.
      + iIntros "(%ys & H)". destruct ys as [|y ys]; [done|]. iDestruct "H" as "[H Hs]".
        iSplitL "H"; [by iExists y|by iExists ys].
  Qed.

  (** Exact contents at offsets of [l] have a common registry. *)
  Lemma gconts_c_union l (ps : list ((nat * mty) * FValue)) (fbss : list (list fbyte)) :
    ([∗ list] p; fbs ∈ ps; fbss, gcont_c p.1.2 (l +ₗ Z.of_nat p.1.1) p.2 fbs) ⊢
    ∃ R, ⌜reg_wf R ∧ length fbss = length ps ∧
      ∀ k p fbs, ps !! k = Some p → fbss !! k = Some fbs → frepr R p.1.2 fbs p.2⌝ ∗
      ([∗ list] p; fbs ∈ ps; fbss, gfbytes (l +ₗ Z.of_nat p.1.1) fbs) ∗
      ([∗ list] p ∈ ps, gcells (l +ₗ Z.of_nat p.1.1) p.1.2 p.2).
  Proof.
    revert fbss. induction ps as [|p ps IH]; intros fbss.
    - iIntros "H". iDestruct (big_sepL2_nil_inv_l with "H") as %->.
      iExists ∅. iSplit; [|by iSplit]. iPureIntro.
      split_and!; [by intros ???|done|]. intros ???. by rewrite lookup_nil.
    - iIntros "H". iDestruct (big_sepL2_cons_inv_l with "H") as (fbs1 fbss' ->) "[(%R1 & F1 & [%H1 %HR1] & C1) Hs]".
      iDestruct (IH with "Hs") as (R2) "([%HR2 [%Hlen %Hreps]] & Fs & Cs)".
      iDestruct (gcells_agree_list R1 R2 with "C1 Cs") as %Hd; [done|done|done| |].
      { intros k p' Hk. destruct (lookup_lt_is_Some_2 fbss' k) as [fbs' Hfbs'].
        { rewrite Hlen. by eapply lookup_lt_Some. }
        exists fbs'. by eapply Hreps. }
      destruct (frepr_union_l _ _ _ _ _ H1 HR1 HR2) as (R & H1' & HR & Htr).
      iExists R. rewrite big_sepL2_cons big_sepL_cons. iFrame.
      iPureIntro. split_and!; [done|simpl; lia|].
      intros [|k] p' fbs; simpl; intros Hk Hf; simplify_eq; [done|].
      apply Htr; [by eapply Hreps|]. intros g Hg Hg'. by eapply Hd.
  Qed.

  (** The exact contents of a tuple: those of its fields at their offsets, over the bytes
      outside the fields. *)
  Lemma gcont_c_tuple l fs sz al fvs fbs :
    mty_wf (MTuple fs sz al) → length fvs = length fs →
    gcont_c (MTuple fs sz al) l (FVTuple fvs) fbs ⊣⊢
      ∃ fbss bs, ⌜fbs = fill_fields (zip fs.*1 fbss) (inr <$> bs) ∧ length fbss = length fs⌝ ∗
        ([∗ list] p; fbsj ∈ zip fs fvs; fbss, gcont_c p.1.2 (l +ₗ Z.of_nat p.1.1) p.2 fbsj) ∗
        pad_own_at l fs sz bs.
  Proof.
    intros Hwf Hlen. destruct (mty_wf_tuple_inv _ _ _ Hwf) as (Hdisj & Hin & Hwfs & _).
    have Hlz : length (zip fs fvs) = length fs by rewrite length_zip_with; lia.
    have Hzip : ∀ j p, zip fs fvs !! j = Some p → fs !! j = Some p.1 ∧ fvs !! j = Some p.2.
    { intros j p (f & fvj & -> & ? & ?)%lookup_zip_with_Some. done. }
    rewrite /gcont_c /pad_own_at. iSplit.
    - iIntros "(%R & Hfb & [%Hrep %HR] & C)".
      apply frepr_tuple_iff in Hrep as (Hlfbs & _ & Hfs & Hpad).
      rewrite gcells_tuple_zip //.
      have Hin' : Forall (λ f, f.1 + mty_size f.2 ≤ length fbs)%nat fs.
      { eapply Forall_impl; [exact Hin|]. simpl. lia. }
      rewrite /gfbytes (big_sepL_fields _ fbs fs) //.
      iDestruct "Hfb" as "[Hf Hp]".
      iExists ((λ f, list_slice f.1 (mty_size f.2) fbs) <$> fs), (fb_erase <$> fbs).
      iSplit.
      { iPureIntro. split; [|by rewrite length_fmap]. symmetry. apply fill_fields_slices; [done|done|by rewrite !length_fmap|].
        intros i Hi. rewrite !list_lookup_fmap. destruct (fbs !! i) as [fb|] eqn:Hfb; [|done].
        simpl. by destruct (Hpad i fb Hfb Hi) as [b ->]. }
      iSplitR "Hp".
      + have -> : (λ f : nat * mty, list_slice f.1 (mty_size f.2) fbs) <$> fs =
          (λ p : (nat * mty) * FValue, list_slice p.1.1 (mty_size p.1.2) fbs) <$> zip fs fvs.
        { rewrite -{1}(fst_zip fs fvs); [|lia]. by rewrite -list_fmap_compose. }
        rewrite big_sepL2_fmap_r. iApply big_sepL_sepL2_diag.
        rewrite -(big_sepL_zip_fst (λ _ f, [∗ list] j ↦ x ∈ list_slice f.1 (mty_size f.2) fbs,
          gfb (l +ₗ (f.1 + j)%nat) x)%I fs fvs); [|lia].
        iCombine "Hf C" as "H". rewrite -big_sepL_sep.
        iApply (big_sepL_impl with "H"). iIntros "!>" (k p Hk) "[F C]".
        destruct (Hzip _ _ Hk) as [Hf Hfv].
        iExists R. iSplitL "F".
        { iApply (big_sepL_impl with "F"). iIntros "!>" (j x _) "H". by rewrite shift_thin_ptr_assoc_nat. }
        iFrame "C". iPureIntro. split; [by apply (Hfs k p.1 p.2)|done].
      + rewrite length_fmap. iSplit; [done|].
        rewrite big_sepL_fmap. iApply (big_sepL_impl with "Hp"). iIntros "!>" (i fb Hi) "H".
        case_decide as Hc; [done|]. by destruct (Hpad i fb Hi Hc) as [b ->].
    - iIntros "(%fbss & %bs & [-> %Hlf0] & Hs & %Hlbs & Hp)".
      iDestruct (gconts_c_union with "Hs") as (R) "([%HR [%Hlf %Hreps]] & Fs & Cs)".
      rewrite Hlz in Hlf.
      rewrite (zip_fst_zip_with fs fvs fbss) //.
      set ins := zip_with (λ (p : (nat * mty) * FValue) fbs, (p.1.1, fbs)) (zip fs fvs) fbss.
      set fbs := fill_fields ins (inr <$> bs).
      have Hlfbs : length fbs = sz by rewrite length_fill_fields length_fmap.
      have Hins : ∀ j p fbsj, zip fs fvs !! j = Some p → fbss !! j = Some fbsj →
        ins !! j = Some (p.1.1, fbsj).
      { intros j p fbsj Hp Hf. by rewrite /ins lookup_zip_with Hp /= Hf. }
      have Hlj : ∀ j p fbsj, zip fs fvs !! j = Some p → fbss !! j = Some fbsj →
        length fbsj = mty_size p.1.2.
      { intros j p fbsj Hp Hf. eapply frepr_length; [done|]. by eapply Hreps. }
      have Hslice : ∀ j p fbsj, zip fs fvs !! j = Some p → fbss !! j = Some fbsj →
        list_slice p.1.1 (mty_size p.1.2) fbs = fbsj.
      { intros j p fbsj Hp Hf. rewrite -(Hlj j p fbsj Hp Hf).
        apply (list_slice_fill_fields ins _ j); [by apply Hins| |].
        - intros j' o' e' Hj' (p' & fbsj' & [= -> ->] & Hp' & Hf')%lookup_zip_with_Some.
          destruct (Hzip _ _ Hp) as [Hfj _]. destruct (Hzip _ _ Hp') as [Hfj' _].
          rewrite (Hlj j' p' fbsj' Hp' Hf') (Hlj j p fbsj Hp Hf).
          destruct p as [[o fm] fvj], p' as [[o2 fm2] fvj']; simpl in *.
          destruct (Hdisj j' j o2 fm2 o fm) as [?|?]; [done|done|done|lia|lia].
        - rewrite (Hlj j p fbsj Hp Hf) length_fmap Hlbs. destruct (Hzip _ _ Hp) as [Hfj _].
          exact (Forall_lookup_1 _ _ _ _ Hin Hfj). }
      have Hpadfbs : ∀ i, ¬ in_field fs i → fbs !! i = inr <$> bs !! i.
      { intros i Hi. rewrite lookup_fill_fields_out ?list_lookup_fmap //.
        intros j o e (p & fbsj & [= -> ->] & Hp & Hf)%lookup_zip_with_Some.
        destruct (Hzip _ _ Hp) as [Hfj _]. rewrite (Hlj j p fbsj Hp Hf).
        destruct (decide (p.1.1 ≤ i < p.1.1 + mty_size p.1.2)%nat); [|lia].
        exfalso. apply Hi. exists p.1. split; [by eapply elem_of_list_lookup_2|done]. }
      iExists R. iSplitL "Fs Hp"; [|iSplit].
      + rewrite /gfbytes (big_sepL_fields _ fbs fs) //; last first.
        { rewrite Hlfbs. eapply Forall_impl; [exact Hin|]. simpl. lia. }
        iSplitL "Fs".
        * rewrite -(big_sepL_zip_fst (λ _ f, [∗ list] j ↦ x ∈ list_slice f.1 (mty_size f.2) fbs,
            gfb (l +ₗ (f.1 + j)%nat) x)%I fs fvs); [|lia].
          iApply (big_sepL2_to_sepL_l with "Fs"). intros j p fbsj Hp Hf.
          rewrite (Hslice j p fbsj Hp Hf). apply big_sepL_mono=> ?? _. by rewrite shift_thin_ptr_assoc_nat.
        * iApply (big_sepL_same_length with "Hp"); [by rewrite Hlfbs|].
          intros i b fb Hb Hfb. case_decide as Hi; [done|].
          rewrite Hpadfbs // Hfb in Hb. by injection Hb as <-.
      + iPureIntro. split; [|done]. apply frepr_tuple_iff. split_and!; [done|lia| |].
        * intros k f fv Hf Hfv.
          have Hp : zip fs fvs !! k = Some (f, fv) by rewrite lookup_zip_with Hf /= Hfv.
          destruct (lookup_lt_is_Some_2 fbss k) as [fbsk Hfbsk].
          { rewrite Hlf. by eapply lookup_lt_Some. }
          rewrite (Hslice k _ fbsk Hp Hfbsk). by apply (Hreps k (f, fv)).
        * intros i fb Hi Hnf. rewrite Hpadfbs // in Hi.
          destruct (bs !! i); simplify_eq/=. by eexists.
      + by rewrite gcells_tuple_zip.
  Qed.

  (** The contents of a tuple: those of its fields, at their offsets, and the bytes outside
      the fields. *)
  Lemma gcont_tuple l fs sz al fvs :
    mty_wf (MTuple fs sz al) → length fvs = length fs →
    gcont l (MTuple fs sz al) (FVTuple fvs) ⊣⊢
      ([∗ list] p ∈ zip fs fvs, gcont (l +ₗ Z.of_nat p.1.1) p.1.2 p.2) ∗ pad_own l fs sz.
  Proof.
    intros Hwf Hlen. rewrite gcont_c_ex /gmb_c.
    setoid_rewrite (gcont_c_tuple l fs sz al fvs); [|done..].
    setoid_rewrite gcont_c_ex. rewrite /gmb_c big_sepL_exist_l2 /pad_own. iSplit.
    - iIntros "(%fbs & %fbss & %bs & _ & Hs & P)". iSplitL "Hs"; [by iExists fbss|by iExists bs].
    - iIntros "[(%fbss & Hs) (%bs & P)]". iDestruct (big_sepL2_length with "Hs") as %Hl.
      rewrite length_zip_with in Hl.
      iExists _, fbss, bs. iFrame. iPureIntro. split; [done|lia].
  Qed.

  (** The fancy bytes at [l] represent [x]: they are the contents ([gcont], [typing/gcont.v])
      of the fancy value of [x] at the MiniRust type of [ty], and [l] is aligned to the
      alignment of [ty] (a typed access at [l] is not UB, [thin_ptr_aligned]). It is sealed:
      unifying it with other predicates would unfold the contents and the representation.
      The lemmas that build it from its parts take the alignment as a hypothesis, which
      [bytes_own_aligned] gives. *)
  Definition bytes_own_def {𝔄} (ty: type 𝔄) (l: thin_ptr) (x: ~~𝔄) : iProp Σ :=
    ∃ fv, ⌜ty.(ty_fval) x = Some fv⌝ ∗ ⌜thin_ptr_aligned l (ty_align ty)⌝ ∗ gcont l (ty_mty ty) fv.
  Local Definition bytes_own_aux : seal (@bytes_own_def). Proof. by eexists. Qed.
  Definition bytes_own := bytes_own_aux.(unseal).
  Definition bytes_own_unseal : @bytes_own = @bytes_own_def := bytes_own_aux.(seal_eq).
  Global Arguments bytes_own {_} _ _ _.

  Global Instance bytes_own_timeless {𝔄} (ty: type 𝔄) l x : Timeless (bytes_own ty l x).
  Proof. rewrite bytes_own_unseal. apply _. Qed.

  (** The location of owned bytes is aligned. *)
  Lemma bytes_own_aligned {𝔄} (ty: type 𝔄) l x :
    bytes_own ty l x -∗ ⌜thin_ptr_aligned l (ty_align ty)⌝.
  Proof. rewrite bytes_own_unseal. by iIntros "(%fv & _ & $ & _)". Qed.

  (** The contents of a value. *)
  Lemma bytes_own_gcont {𝔄} (ty: type 𝔄) l x fv :
    thin_ptr_aligned l (ty_align ty) → ty.(ty_fval) x = Some fv →
    bytes_own ty l x ⊣⊢ gcont l (ty_mty ty) fv.
  Proof.
    intros Hal Hfv. rewrite bytes_own_unseal /bytes_own_def. iSplit.
    - iIntros "(%fv' & %Hfv' & _ & C)". rewrite Hfv in Hfv'. by injection Hfv' as <-.
    - iIntros "C". iExists fv. by iFrame.
  Qed.

  Lemma bytes_own_fval {𝔄} (ty: type 𝔄) l x : bytes_own ty l x -∗ ⌜is_Some (ty.(ty_fval) x)⌝.
  Proof. rewrite bytes_own_unseal. iIntros "(%fv & %Hfv & _)". by iExists fv. Qed.

  (** No bytes represent a value of an unsized type, which has no MiniRust type
      ([never_mty]); an unsized value is owned at its value-dependent MiniRust type
      ([vbytes_own], see [design_docs/layout-meta-and-slices.md]). *)
  Lemma bytes_own_unsized {𝔄} (ty: type 𝔄) l x : ¬ syn_sized 𝔄 → bytes_own ty l x -∗ False.
  Proof.
    intros Hs. rewrite bytes_own_unseal. iIntros "(%fv & %Hfv & _ & %R & %fbs & _ & [%Hrep %HR] & _)".
    destruct (syn_mty_unsized _ Hs) as [a Ha]. rewrite -ty_mty_eq Ha in Hrep.
    exfalso. by eapply frepr_never_false.
  Qed.

  (** The fancy bytes of the contents represent the value. *)
  Lemma bytes_own_fbytes {𝔄} (ty: type 𝔄) l x :
    thin_ptr_aligned l (ty_align ty) →
    bytes_own ty l x ⊣⊢ ∃ R fbs fv, gfbytes l fbs ∗
      ⌜ty_fbytes R ty x fbs ∧ reg_wf R ∧ ty.(ty_fval) x = Some fv⌝ ∗ gcells l (ty_mty ty) fv.
  Proof.
    intros Hal. rewrite bytes_own_unseal /bytes_own_def. iSplit.
    - iIntros "(%fv & %Hfv & _ & %R & %fbs & Hfb & [%Hrep %HR] & C)". iExists R, fbs, fv. iFrame.
      iPureIntro. split_and!; [|done|done]. split; [by erewrite frepr_length|eauto].
    - iIntros "(%R & %fbs & %fv & Hfb & ([_ (%fv' & %Hfv' & %Hrep)] & %HR & %Hfv) & C)".
      rewrite Hfv in Hfv'. injection Hfv' as <-. iExists fv. iSplit; [done|]. iSplit; [done|].
      iExists R, fbs. by iFrame.
  Qed.

  Lemma ty_fval_val' {𝔄} (ty: type 𝔄) x v : ty.(ty_val) x = Some v → ty.(ty_fval) x = Some (fv_lift v).
  Proof. rewrite -ty_val_eq -ty_fval_eq. apply syn_fval_val. Qed.

  (** Plain bytes, at an aligned location. *)
  Lemma bytes_own_of_bytes {𝔄} (ty: type 𝔄) l x bs :
    thin_ptr_aligned l (ty_align ty) → ty_bytes ty x bs → l ↦b bs -∗ bytes_own ty l x.
  Proof.
    iIntros (Hal (v & Hv & Hd)) "Hbs".
    rewrite (bytes_own_gcont _ _ _ (fv_lift v)) //; [|by apply ty_fval_val'].
    by iApply gcont_of_bytes.
  Qed.

  (** The reduction lemmas: the fancy bytes of a value with a MiniRust value, or of a value
      of a type without cells, are plain bytes. *)
  Lemma bytes_own_to_bytes {𝔄} (ty: type 𝔄) l x v :
    ty.(ty_val) x = Some v → bytes_own ty l x -∗ ∃ bs, l ↦b bs ∗ ⌜ty_bytes ty x bs⌝.
  Proof.
    iIntros (Hv) "Bytes". iDestruct (bytes_own_aligned with "Bytes") as %Hal.
    rewrite (bytes_own_gcont _ _ _ (fv_lift v)) //; [|by apply ty_fval_val'].
    iDestruct (gcont_lift_bytes with "Bytes") as (bs) "[Hbs %Hd]". iExists bs. iFrame.
    iPureIntro. by exists v.
  Qed.

  Lemma bytes_own_nocell_bytes {𝔄} `{!NoCell 𝔄} (ty: type 𝔄) l x :
    bytes_own ty l x -∗ ∃ bs, l ↦b bs ∗ ⌜ty_bytes ty x bs⌝.
  Proof.
    iIntros "Bytes". iDestruct (bytes_own_fval with "Bytes") as %[fv Hfv].
    move: (Hfv). rewrite ty_fval_nocell // => /fmap_Some [v [Hv _]].
    by iApply (bytes_own_to_bytes with "Bytes").
  Qed.

  Lemma bytes_own_nocell {𝔄} `{!NoCell 𝔄} (ty: type 𝔄) l x :
    thin_ptr_aligned l (ty_align ty) → bytes_own ty l x ⊣⊢ ∃ bs, l ↦b bs ∗ ⌜ty_bytes ty x bs⌝.
  Proof.
    intros Hal. iSplit; [iApply bytes_own_nocell_bytes|].
    iIntros "(%bs & Hbs & %Hbs)". by iApply bytes_own_of_bytes.
  Qed.

  (** A value of a type without cells whose bytes are owned has a MiniRust value. *)
  Lemma bytes_own_val {𝔄} `{!NoCell 𝔄} (ty: type 𝔄) l x :
    bytes_own ty l x -∗ ⌜is_Some (ty.(ty_val) x)⌝.
  Proof.
    iIntros "B". iDestruct (bytes_own_nocell_bytes with "B") as "(%bs & _ & %Hbs)".
    iPureIntro. by eapply ty_bytes_val.
  Qed.

  (** Dropping the cells of the bytes (e.g. to overwrite or deallocate them): they are
      moved out ([gcont_forget]), which needs the registry and a credit. *)
  Lemma bytes_own_forget {𝔄} (ty: type 𝔄) l x E :
    lazyE ∪ ↑gcellsN ⊆ E →
    gcells_ctx -∗ £ 1 -∗ bytes_own ty l x ={E}=∗ ∃ bs, l ↦b bs ∗ ⌜length bs = ty_bsize ty⌝.
  Proof.
    iIntros (?) "#GC Lc Bytes". rewrite bytes_own_unseal. iDestruct "Bytes" as (fv _ _) "C".
    iApply (gcont_forget with "GC Lc C"); [done|apply ty_mty_wf].
  Qed.

  (** The bytes of the fields of a struct, at the offsets [offsets]. *)
  Fixpoint fields_bytes_own {𝔄l} (l: thin_ptr) (offsets: list nat) (tyl: typel 𝔄l) {struct tyl} :
      plist (~~) 𝔄l → iProp Σ :=
    match tyl in hlist _ 𝔄l return plist (~~) 𝔄l → iProp Σ with
    | +[] => λ _, True
    | ty +:: tyl' => λ xs,
        match offsets with
        | [] => False
        | o :: offsets' => bytes_own ty (l +ₗ o) (phd xs) ∗ fields_bytes_own l offsets' tyl' (ptl xs)
        end
    end%I.

  Lemma big_sepL_zip_fmap_r {A B} (Φ: A * B → iProp Σ) (f: B → B) (l: list A) (k: list B) :
    ([∗ list] p ∈ zip l (f <$> k), Φ p) ⊣⊢ [∗ list] p ∈ zip l k, Φ (p.1, f p.2).
  Proof.
    revert k. induction l as [|a l IH]; intros [|b k]; [done..|]. simpl. by rewrite IH.
  Qed.

  Lemma fields_bytes_own_gcont {𝔄l} l offsets (tyl: typel 𝔄l) (xs: plist (~~) 𝔄l) :
    length offsets = length 𝔄l →
    fields_bytes_own l offsets tyl xs ⊣⊢
      ∃ fvs, ⌜mapM id (plist_to_list (pmap (λ _ x, syn_fval x) xs)) = Some fvs⌝ ∗
        ⌜Forall (λ p, thin_ptr_aligned (l +ₗ Z.of_nat p.1) (mty_align p.2))
          (zip offsets (syn_mty <$> 𝔄l))⌝ ∗
        [∗ list] p ∈ zip (zip offsets (syn_mty <$> 𝔄l)) fvs, gcont (l +ₗ Z.of_nat p.1.1) p.1.2 (fv_top p.2).
  Proof.
    revert offsets. induction tyl as [|𝔄 𝔄l ty tyl IH]; intros [|o offsets] Hlen; simpl in *; try lia.
    - iSplit; [iIntros "_"; iExists []; by iSplit|by iIntros].
    - destruct xs as [x xs]. simpl. rewrite IH; [|lia]. iSplit.
      + iIntros "[B (%fvs & %Hfvs & %Hal & Hs)]". rewrite bytes_own_unseal.
        iDestruct "B" as (fv Hfv Hal0) "C".
        rewrite /ty_align -ty_fval_eq -ty_mty_eq in Hfv Hal0 |- *.
        iExists (fv :: fvs). rewrite Hfv Hfvs /=. iSplit; [done|]. iSplit; [by iPureIntro; constructor|].
        rewrite (gcont_syn_top _ x fv Hfv). iFrame.
      + iIntros "(%fvs & %Hfvs & %Hal & Hs)". apply Forall_cons in Hal as [Hal0 Hal].
        destruct (syn_fval x) as [fv|] eqn:Hfv; [|done]. simpl in Hfvs.
        destruct (mapM id _) as [fvs'|] eqn:Hfvs'; [|done]. injection Hfvs as <-.
        rewrite big_sepL_cons. iDestruct "Hs" as "[C Hs]". iSplitL "C".
        * rewrite bytes_own_unseal. iExists fv. rewrite /ty_align -ty_fval_eq -ty_mty_eq.
          rewrite /= (gcont_syn_top _ x fv Hfv). by iFrame.
        * iExists fvs'. by iFrame.
  Qed.

  (** The bytes of a struct: those of its fields, at their offsets, and the bytes outside the
      fields (at an aligned location: the fields are then aligned). *)
  Lemma bytes_own_struct {𝔄l} L (ty: type (structₛ L 𝔄l)) (tyl: typel 𝔄l) l xs :
    thin_ptr_aligned l (syn_align (structₛ L 𝔄l)) →
    bytes_own ty l xs ⊣⊢
      fields_bytes_own l (struct_offsets L 𝔄l) tyl xs ∗
      pad_own l (struct_fields L 𝔄l) (struct_size L 𝔄l).
  Proof.
    intros Hal. rewrite fields_bytes_own_gcont; [|apply length_struct_offsets].
    rewrite bytes_own_unseal /bytes_own_def /ty_align -!ty_fval_eq -!ty_mty_eq syn_mty_struct.
    change (syn_fval (𝔄:=structₛ L 𝔄l) xs) with
      ((λ fvs, FVTuple (fv_top <$> fvs)) <$> mapM id (plist_to_list (pmap (λ _ x0, syn_fval x0) xs))).
    have Hwf := syn_mty_wf (structₛ L 𝔄l). rewrite syn_mty_struct in Hwf.
    have Hfal : Forall (λ p, thin_ptr_aligned (l +ₗ Z.of_nat p.1) (mty_align p.2)) (struct_fields L 𝔄l).
    { apply mty_wf_tuple_inv in Hwf as (_ & _ & _ & _ & _ & Hfa).
      eapply Forall_impl; [exact Hfa|]. intros f [Ho Ha]. by eapply thin_ptr_aligned_field. }
    have Hlf : length (struct_fields L 𝔄l) = length 𝔄l.
    { rewrite /struct_fields length_zip_with length_fmap length_struct_offsets. lia. }
    iSplit.
    - iIntros "(%fv & %Hfv & _ & C)". apply fmap_Some in Hfv as (fvs & Hfvs & ->).
      rewrite gcont_tuple //; last first.
      { rewrite length_fmap Hlf. apply mapM_Some, Forall2_length in Hfvs.
        by rewrite -Hfvs length_plist_to_list. }
      iDestruct "C" as "[Cs $]". iExists fvs. rewrite big_sepL_zip_fmap_r. by iFrame.
    - iIntros "[(%fvs & %Hfvs & _ & Cs) Pad]". iExists (FVTuple (fv_top <$> fvs)). rewrite Hfvs.
      iSplit; [done|]. iSplit; [done|]. rewrite gcont_tuple //.
      + rewrite big_sepL_zip_fmap_r. by iFrame.
      + rewrite length_fmap Hlf. apply mapM_Some, Forall2_length in Hfvs.
        by rewrite -Hfvs length_plist_to_list.
  Qed.

  (** The rest of the bytes of a struct outside its fields: the padding, and the alignment
      of its location (which gives that of its fields). *)
  Definition struct_pad (L: struct_layout) (𝔄l: syn_typel) (l: thin_ptr) : iProp Σ :=
    pad_own l (struct_fields L 𝔄l) (struct_size L 𝔄l) ∗
    ⌜thin_ptr_aligned l (syn_align (structₛ L 𝔄l))⌝.

  Global Instance struct_pad_timeless L 𝔄l l : Timeless (struct_pad L 𝔄l l).
  Proof. apply _. Qed.

  (** The padding of [gstructₛ L u 𝔄l] at the metadata [pm] of a pointer to it: for [u =
      true], the bytes outside the fields of the value-dependent MiniRust type ([lm_vmty]: the
      trailing padding depends on the metadata of the tail), and the alignment
      ([design_docs/layout-meta-and-slices.md], §13.2). *)
  Definition mty_tfields (m: mty) : list (nat * mty) := if m is MTuple fs _ _ then fs else [].
  Definition struct_vpad (L: struct_layout) (u: bool) (𝔄l: syn_typel) (pm: ptr_meta) (l: thin_ptr)
      : iProp Σ :=
    (if u then
      pad_own l (mty_tfields (lm_vmty (syn_meta (gstructₛ L true 𝔄l)) pm))
        (mty_size (lm_vmty (syn_meta (gstructₛ L true 𝔄l)) pm)) ∗
      ⌜thin_ptr_aligned l (syn_align (gstructₛ L true 𝔄l))⌝
    else struct_pad L 𝔄l l)%I.

  Global Instance struct_vpad_timeless L u 𝔄l pm l : Timeless (struct_vpad L u 𝔄l pm l).
  Proof. destruct u; apply _. Qed.

  Lemma bytes_own_struct_pad {𝔄l} L (ty: type (structₛ L 𝔄l)) (tyl: typel 𝔄l) l xs :
    bytes_own ty l xs ⊣⊢ fields_bytes_own l (struct_offsets L 𝔄l) tyl xs ∗ struct_pad L 𝔄l l.
  Proof.
    iSplit.
    - iIntros "B". iDestruct (bytes_own_aligned with "B") as %Hal.
      rewrite ty_align_eq in Hal. rewrite (bytes_own_struct L _ tyl) //.
      iDestruct "B" as "[$ $]". done.
    - iIntros "[F [P %Hal]]". rewrite (bytes_own_struct L _ tyl) //. iFrame.
  Qed.

  (** Zero-sized values of alignment 1: their fancy bytes are empty. *)
  Lemma bytes_own_zst_emp {𝔄} (ty: type 𝔄) l x :
    ty_bsize ty = 0 → ty_align ty = 1 → is_Some (ty.(ty_val) x) → ⊢ bytes_own ty l x.
  Proof.
    intros Hz Ha [v Hv]. iApply (bytes_own_of_bytes _ _ _ []).
    - rewrite Ha. apply thin_ptr_aligned_1.
    - exists v. split; [done|].
      have Hwf := ty_val_wf _ _ _ Hv.
      have Hdec := decode_encode_value _ _ (ty_mty_wf ty) Hwf.
      have Hlen := length_encode_value ((ty_mty ty)) v.
      rewrite /ty_bsize in Hz. rewrite Hz in Hlen.
      apply nil_length_inv in Hlen. by rewrite Hlen in Hdec.
    - by rewrite heap_mapsto_bytes_nil.
  Qed.

  Lemma bytes_own_zst_true {𝔄} (ty: type 𝔄) l x :
    ty_bsize ty = 0 → ty_align ty = 1 → is_Some (ty.(ty_val) x) → bytes_own ty l x ⊣⊢ True.
  Proof.
    intros. iSplit; [by iIntros|]. iIntros "_". by iApply bytes_own_zst_emp.
  Qed.

End own_ty.

(** ** Frozen bytes: the bytes of a shared value

Below a shared reference, the bytes of a value outside its cells cannot change. A guard of
the bytes of a shared value ([bytes_grd], and [bytes_shr] at a lifetime) is thus a guard of
the bytes at _fixed_ fancy bytes [fbs] ([bytes_frz]), with [fbs] outside the guard: each
opening of the guard gives the same plain bytes (the contents of the cells, which are owned
by their instances, may change). This is what lets the discriminant of an enum below a
shared reference be read with several loads ([GetDiscr], [wp_discr_expr_fbytes_frozen]). A
guard of [bytes_own] is not one of [bytes_frz] (closing it with other bytes would not give
back [bytes_frz]): the shared bytes are created from borrows (which
freezes [fbs] in the borrow) or owned bytes ([bytes_grd_refl]). *)
Section bytes_frz.
  Context `{!typeG Σ}.

  Definition bytes_frz {𝔄} (ty: type 𝔄) (l: thin_ptr) (x: ~~𝔄) (fbs: list (positive + abyte))
      : iProp Σ :=
    ⌜thin_ptr_aligned l (ty_align ty)⌝ ∗
    ∃ R fv, gfbytes l fbs ∗ ⌜ty_fbytes R ty x fbs ∧ reg_wf R ∧ ty.(ty_fval) x = Some fv⌝ ∗
      gcells l (ty_mty ty) fv.

  Global Instance bytes_frz_timeless {𝔄} (ty: type 𝔄) l x fbs :
    Timeless (bytes_frz ty l x fbs).
  Proof. apply _. Qed.

  Lemma bytes_own_frz {𝔄} (ty: type 𝔄) l x : bytes_own ty l x ⊣⊢ ∃ fbs, bytes_frz ty l x fbs.
  Proof.
    iSplit.
    - iIntros "B". iDestruct (bytes_own_aligned with "B") as %Hal.
      rewrite bytes_own_fbytes // /bytes_frz.
      iDestruct "B" as "(%R & %fbs & %fv & H)". iExists fbs. iSplit; [done|]. iExists R, fv. iFrame.
    - iIntros "(%fbs & %Hal & %R & %fv & H)". rewrite bytes_own_fbytes //. iExists R, fbs, fv.
      iFrame.
  Qed.

  Lemma bytes_frz_length {𝔄} (ty: type 𝔄) l x fbs :
    bytes_frz ty l x fbs -∗ ⌜length fbs = syn_bsize 𝔄⌝.
  Proof. iIntros "[_ (%R & %fv & _ & ([%Hl _] & _) & _)]". by rewrite -(ty_bsize_eq ty). Qed.

  Lemma bytes_frz_own {𝔄} (ty: type 𝔄) l x fbs : bytes_frz ty l x fbs -∗ bytes_own ty l x.
  Proof. rewrite bytes_own_frz. iIntros "H". by iExists fbs. Qed.

  Lemma bytes_frz_aligned {𝔄} (ty: type 𝔄) l x fbs :
    bytes_frz ty l x fbs -∗ ⌜thin_ptr_aligned l (ty_align ty)⌝.
  Proof. by iIntros "[$ _]". Qed.

  (** The frozen bytes at a type with the same alignment and the same fancy bytes. *)
  Lemma bytes_frz_iff {𝔄 𝔅} (ty: type 𝔄) (ty': type 𝔅) l x x' fbs :
    ty_align ty = ty_align ty' →
    (∀ R, ty_fbytes R ty x fbs ↔ ty_fbytes R ty' x' fbs) →
    (∀ R fv fv', ty_fbytes R ty x fbs → ty.(ty_fval) x = Some fv →
       ty'.(ty_fval) x' = Some fv' → mcells (ty_mty ty) fv = mcells (ty_mty ty') fv') →
    bytes_frz ty l x fbs ⊣⊢ bytes_frz ty' l x' fbs.
  Proof.
    intros Ha Hb Hc. rewrite /bytes_frz Ha. iSplit.
    - iIntros "[$ (%R & %fv & Hfb & (%Hfb & %HR & %Hfv) & C)]".
      have Hfb' := proj1 (Hb R) Hfb. destruct Hfb' as [? (fv' & Hfv' & ?)].
      iExists R, fv'. iFrame "Hfb". iSplit; [iPureIntro; split_and!; [by apply Hb|done|done]|].
      by rewrite !gcells_mcells (Hc R fv fv').
    - iIntros "[$ (%R & %fv' & Hfb & (%Hfb' & %HR & %Hfv') & C)]".
      have Hfb := proj2 (Hb R) Hfb'. have Hfb0 := Hfb. destruct Hfb0 as [? (fv & Hfv & ?)].
      iExists R, fv. iFrame "Hfb". iSplit; [iPureIntro; split_and!; [by apply Hb|done|done]|].
      by rewrite !gcells_mcells (Hc R fv fv').
  Qed.

  Lemma bytes_frz_same {𝔄} (ty ty': type 𝔄) l x fbs :
    bytes_frz ty l x fbs ⊣⊢ bytes_frz ty' l x fbs.
  Proof.
    apply bytes_frz_iff; [by rewrite /ty_align (ty_mty_same ty ty')|intros; apply ty_fbytes_same|].
    intros R fv fv' _ Hfv Hfv'. rewrite (ty_fval_same ty ty') Hfv' in Hfv.
    injection Hfv as ->. by rewrite (ty_mty_same ty ty').
  Qed.

  (** The bytes of a value with a MiniRust value are plain: they are those of [fbs]. *)
  Lemma bytes_frz_plain {𝔄} (ty: type 𝔄) l x v fbs :
    ty.(ty_val) x = Some v →
    bytes_frz ty l x fbs ⊣⊢ l ↦b (fb_erase <$> fbs) ∗
      ⌜fbs = inr <$> (fb_erase <$> fbs) ∧ ty_bytes ty x (fb_erase <$> fbs) ∧
        thin_ptr_aligned l (ty_align ty)⌝.
  Proof.
    intros Hv. have Hfv := ty_fval_val' _ _ _ Hv. rewrite /bytes_frz. iSplit.
    - iIntros "[%Hal (%R & %fv & Hfb & ((_ & %fv' & %Hfv' & %Hrep) & %HR & _) & _)]".
      rewrite Hfv in Hfv'. injection Hfv' as <-.
      destruct (frepr_lift _ _ _ _ Hrep) as (bs & -> & Hd). rewrite fb_erase_plain gfbytes_bytes.
      iFrame. iPureIntro. split; [done|]. split; [by exists v|done].
    - iIntros "[Hbs (%Hfbs & (%v' & %Hv' & %Hd) & %Hal)]". rewrite Hv in Hv'. injection Hv' as <-.
      iSplit; [done|].
      iExists ∅, (fv_lift v). iEval (rewrite {1}Hfbs gfbytes_bytes). iFrame "Hbs".
      iSplit; [|iApply gcells_lift]. iPureIntro. split_and!; [|by intros ???|done]. split.
      + rewrite /ty_bsize -(decode_value_length _ _ _ Hd) -(length_fmap fb_erase fbs). done.
      + exists (fv_lift v). split; [done|]. rewrite Hfbs. by constructor.
  Qed.

  (** The frozen bytes are the exact contents of a cell instance at the same fancy bytes. *)
  Lemma bytes_frz_gcont_c {𝔄} (ty: type 𝔄) l x fv fbs :
    thin_ptr_aligned l (ty_align ty) → ty.(ty_fval) x = Some fv →
    bytes_frz ty l x fbs ⊣⊢ gcont_c (ty_mty ty) l fv fbs.
  Proof.
    intros Hal Hfv. rewrite /bytes_frz /gcont_c. iSplit.
    - iIntros "[_ (%R & %fv' & Hfb & ((_ & %fv'' & %Hfv'' & %Hrep) & %HR & %Hfv') & C)]".
      rewrite Hfv in Hfv' Hfv''. injection Hfv' as <-. injection Hfv'' as <-.
      iExists R. by iFrame.
    - iIntros "(%R & Hfb & [%Hrep %HR] & C)". iSplit; [done|]. iExists R, fv. iFrame. iPureIntro.
      split_and!; [|done|done]. split; [rewrite /ty_bsize; by eapply frepr_length|by exists fv].
  Qed.

  Lemma bytes_frz_val {𝔄} `{!NoCell 𝔄} (ty: type 𝔄) l x fbs :
    bytes_frz ty l x fbs -∗ ⌜is_Some (ty.(ty_val) x)⌝.
  Proof. iIntros "B". iApply bytes_own_val. by iApply bytes_frz_own. Qed.

  (** The bytes of a sub-value (a field or a payload, [fv_sub]) are a slice of [fbs]; the
      sub-value is aligned. *)
  Lemma bytes_frz_sub {𝔄 𝔅} (ty: type 𝔄) (ty': type 𝔅) l x x' fbs o fv fv' :
    ty.(ty_fval) x = Some fv → ty'.(ty_fval) x' = Some fv' →
    fv_sub (ty_mty ty) fv o (ty_mty ty') fv' →
    bytes_frz ty l x fbs -∗ bytes_frz ty' (l +ₗ o) x' (list_slice o (ty_bsize ty') fbs) ∗
      (bytes_frz ty' (l +ₗ o) x' (list_slice o (ty_bsize ty') fbs) -∗ bytes_frz ty l x fbs).
  Proof.
    intros Hfv Hfv' Hsub. rewrite /bytes_frz.
    iIntros "[%Hal (%R & %fv0 & Hfb & ((%Hlen & %fv1 & %Hfv1 & %Hrep) & %HR & %Hfv0) & C)]".
    rewrite Hfv in Hfv0 Hfv1. injection Hfv0 as <-. injection Hfv1 as <-.
    have Hb := fv_sub_bound _ _ _ _ _ Hsub (ty_mty_wf ty).
    destruct (fv_sub_aligned _ _ _ _ _ Hsub (ty_mty_wf ty)) as [Hao Haa].
    rewrite /ty_bsize in Hlen |- *.
    iEval (rewrite (gfbytes_slice l fbs o (mty_size (ty_mty ty'))); [|lia]) in "Hfb".
    iDestruct "Hfb" as "(F1 & Fs & F2)".
    iDestruct (gcells_sub with "C") as "[Cs Cl]"; [done|].
    iSplitL "Fs Cs".
    - iSplit; [iPureIntro; by eapply thin_ptr_aligned_field|].
      iExists R, fv'. iFrame. iPureIntro. split_and!; [|done|done]. split.
      + rewrite /ty_bsize /list_slice length_take length_drop. lia.
      + exists fv'. split; [done|]. by eapply frepr_sub; [|done|done|apply ty_mty_wf].
    - iIntros "[_ (%R' & %fv2 & Fs & (_ & _ & %Hfv2) & Cs)]". rewrite Hfv' in Hfv2.
      injection Hfv2 as <-. iSplit; [done|]. iExists R, fv.
      iEval (rewrite (gfbytes_slice l fbs o (mty_size (ty_mty ty'))); [|lia]). iFrame "F1 Fs F2".
      iSplit; [iPureIntro; split_and!; [split; [done|by exists fv]|done|done]|].
      by iApply "Cl".
  Qed.

  (** A guard of the frozen bytes (the alignment of the location is inside the guard: it is
      known once the guard is opened, e.g. by a guarded read, [wp_load_na_guarded_gen]),
      at a valid range of addresses ([ptr_valid_range], outside the guard: the pointers to
      shared values and their parts are valid). *)
  Definition bytes_grd {𝔄} (G: iProp Σ) (E: coPset) (n: nat) (ty: type 𝔄) (l: thin_ptr) (x: ~~𝔄)
      : iProp Σ :=
    ⌜ptr_valid_range l (ty_bsize ty)⌝ ∗ ∃ fbs, G &&{E; n}&&> bytes_frz ty l x fbs.

  Lemma bytes_grd_valid {𝔄} G E n (ty: type 𝔄) l x :
    bytes_grd G E n ty l x -∗ ⌜ptr_valid_range l (ty_bsize ty)⌝.
  Proof. by iIntros "[$ _]". Qed.

  Global Instance bytes_grd_persistent {𝔄} G E n (ty: type 𝔄) l x :
    Persistent (bytes_grd G E n ty l x).
  Proof. apply _. Qed.

  (** The alignment of guarded bytes, by opening the guard. *)
  Lemma bytes_grd_aligned {𝔄} G E F n (ty: type 𝔄) l x :
    E ⊆ F →
    bytes_grd G E n ty l x -∗ G -∗ £n ={F}=∗ G ∗ ⌜thin_ptr_aligned l (ty_align ty)⌝.
  Proof.
    iIntros (?) "(_ & %fbs & #Gd) G £".
    iMod (guards_extract_persistent_later G _ ⌜thin_ptr_aligned l (ty_align ty)⌝%I with "Gd G []")
      as "Upd"; [done|by iIntros "[$ _]"|].
    iMod (lc_fupd_elim_laterN with "£ Upd") as "Upd". by iMod "Upd".
  Qed.

  (** A guard of [P] is one of a part [Q] of [P] (given back with [P]). *)
  Lemma guards_weaken_rhs_wand G E n (P Q: iProp Σ) :
    (G &&{E; n}&&> P) -∗ □ (P -∗ Q ∗ (Q -∗ P)) -∗ (G &&{E; n}&&> Q).
  Proof.
    iIntros "#G #W". iApply (guards_transitive_left with "G"). by iApply guards_weaken.
  Qed.

  Lemma bytes_grd_later_mono {𝔄} G E n n' (ty: type 𝔄) l x :
    n ≤ n' → bytes_grd G E n ty l x -∗ bytes_grd G E n' ty l x.
  Proof.
    iIntros (?) "($ & %fbs & #G)". iExists fbs. by iApply (lguards_weaken_later with "G").
  Qed.

  Lemma bytes_grd_trans_r {𝔄} G G' E n (ty: type 𝔄) l x :
    (G' &&{E}&&> G) -∗ bytes_grd G E n ty l x -∗ bytes_grd G' E n ty l x.
  Proof.
    iIntros "#G' ($ & %fbs & #G)". iExists fbs. iApply (guards_transitive_right with "G' G").
  Qed.

  (** A guard of the frozen bytes [fbs] (at given fancy bytes), at a valid range of addresses. *)
  Definition bytes_xgrd {𝔄} (G: iProp Σ) (E: coPset) (n: nat) (ty: type 𝔄) (l: thin_ptr) (x: ~~𝔄)
      (fbs: list fbyte) : iProp Σ :=
    ⌜ptr_valid_range l (ty_bsize ty)⌝ ∗ (G &&{E; n}&&> bytes_frz ty l x fbs).

  Global Instance bytes_xgrd_persistent {𝔄} G E n (ty: type 𝔄) l x fbs :
    Persistent (bytes_xgrd G E n ty l x fbs).
  Proof. apply _. Qed.

  Lemma bytes_xgrd_grd {𝔄} G E n (ty: type 𝔄) l x fbs :
    bytes_xgrd G E n ty l x fbs ⊢ bytes_grd G E n ty l x.
  Proof. rewrite /bytes_xgrd /bytes_grd. iIntros "[$ G]". by iExists fbs. Qed.

  Lemma bytes_xgrd_grd_mono {𝔄} G E n n' (ty: type 𝔄) l x fbs :
    n ≤ n' → bytes_xgrd G E n ty l x fbs ⊢ bytes_grd G E n' ty l x.
  Proof. iIntros (?) "G". iApply bytes_grd_later_mono; [done|]. by iApply bytes_xgrd_grd. Qed.

  Lemma bytes_xgrd_later_mono {𝔄} G E n n' (ty: type 𝔄) l x fbs :
    n ≤ n' → bytes_xgrd G E n ty l x fbs -∗ bytes_xgrd G E n' ty l x fbs.
  Proof. rewrite /bytes_xgrd. iIntros (?) "($ & #G)". by iApply (lguards_weaken_later with "G"). Qed.

  Lemma bytes_xgrd_trans_r {𝔄} G G' E n (ty: type 𝔄) l x fbs :
    (G' &&{E}&&> G) -∗ bytes_xgrd G E n ty l x fbs -∗ bytes_xgrd G' E n ty l x fbs.
  Proof. rewrite /bytes_xgrd. iIntros "#G' ($ & #G)". iApply (guards_transitive_right with "G' G"). Qed.

  Lemma bytes_xgrd_same {𝔄} G E n (ty ty': type 𝔄) l x fbs :
    bytes_xgrd G E n ty l x fbs ⊣⊢ bytes_xgrd G E n ty' l x fbs.
  Proof. by rewrite /bytes_xgrd /ty_bsize (ty_mty_same ty ty') (bytes_frz_same ty ty'). Qed.

  (** Owned bytes are their own guard (once their fancy bytes are fixed). *)
  Lemma bytes_grd_refl {𝔄} E n (ty: type 𝔄) l x fbs :
    ptr_valid_range l (ty_bsize ty) → ⊢ bytes_grd (bytes_frz ty l x fbs) E n ty l x.
  Proof. iIntros (?). iSplit; [done|]. iExists fbs. iApply guards_refl. Qed.

  Lemma bytes_grd_iff {𝔄 𝔅} G E n (ty: type 𝔄) (ty': type 𝔅) l x x' :
    ty_bsize ty = ty_bsize ty' →
    (∀ fbs, bytes_frz ty l x fbs ⊣⊢ bytes_frz ty' l x' fbs) →
    bytes_grd G E n ty l x ⊣⊢ bytes_grd G E n ty' l x'.
  Proof. intros Hs H. rewrite /bytes_grd Hs. by setoid_rewrite H. Qed.

  (** The plain bytes of a value with a MiniRust value, fixed outside the guard, and the
      alignment (for the guarded reads [wp_load_na_guarded_gen]). *)
  Lemma bytes_grd_view {𝔄} G E n (ty: type 𝔄) l x v :
    ty.(ty_val) x = Some v →
    bytes_grd G E n ty l x -∗
      ∃ bs, G &&{E; n}&&> (l ↦b bs ∗ ⌜ty_bytes ty x bs ∧ thin_ptr_aligned l (ty_align ty)⌝).
  Proof.
    iIntros (Hv) "(_ & %fbs & #G)". iExists (fb_erase <$> fbs).
    iApply (guards_weaken_rhs_wand with "G"). iIntros "!> Fz".
    rewrite (bytes_frz_plain _ _ _ _ _ Hv). iDestruct "Fz" as "[Hbs (%Hfbs & %Hb & %Hal)]".
    iFrame "Hbs". iSplit; [done|]. iIntros "[Hbs _]". by iFrame.
  Qed.

  Lemma bytes_grd_sub {𝔄 𝔅} G E n (ty: type 𝔄) (ty': type 𝔅) l x x' o :
    (o + ty_bsize ty' ≤ ty_bsize ty)%nat →
    (∀ fv, ty.(ty_fval) x = Some fv → ∃ fv', ty'.(ty_fval) x' = Some fv' ∧
      fv_sub (ty_mty ty) fv o (ty_mty ty') fv') →
    bytes_grd G E n ty l x -∗ bytes_grd G E n ty' (l +ₗ o) x'.
  Proof.
    iIntros (Ho Hsub) "(%Hv & %fbs & #G)". iSplit; [iPureIntro; by eapply ptr_valid_range_shift|].
    iExists (list_slice o (ty_bsize ty') fbs).
    iApply (guards_weaken_rhs_wand with "G"). iIntros "!> Fz".
    iDestruct "Fz" as "[%Hal (%R & %fv & Hfb & (%Hfb & %HR & %Hfv) & C)]".
    destruct (Hsub fv Hfv) as (fv' & Hfv' & Hs).
    iApply (bytes_frz_sub with "[Hfb C]"); [done|done|done|]. iSplit; [done|]. iExists R, fv.
    by iFrame.
  Qed.

  (** A field of a struct. *)
  Lemma plist_to_list_pmap_mid {𝔄lb 𝔄 𝔄la} {U} (f: ∀ 𝔅: syn_type, ~~𝔅 → U)
      (xs: plist (~~) (𝔄lb ++ 𝔄 :: 𝔄la)) :
    plist_to_list (pmap (G:=λ _, U) f xs) !! length 𝔄lb = Some (f 𝔄 (phd (psepr xs))).
  Proof. induction 𝔄lb as [|𝔅 𝔄lb IH]; destruct xs as [x xs]; simpl; [done|]. apply IH. Qed.

  Lemma syn_fval_struct_field {𝔄lb 𝔄 𝔄la} L (xs: ~~(structₛ L (𝔄lb ++ 𝔄 :: 𝔄la))) fv :
    syn_fval xs = Some fv → ∃ fv', syn_fval (phd (psepr xs)) = Some fv' ∧
      fv_sub (syn_mty (structₛ L (𝔄lb ++ 𝔄 :: 𝔄la))) fv
        (struct_offset L (𝔄lb ++ 𝔄 :: 𝔄la) (length 𝔄lb)) (syn_mty 𝔄) (fv_top fv').
  Proof.
    change (syn_fval (𝔄:=structₛ L (𝔄lb ++ 𝔄 :: 𝔄la)) xs) with
      ((λ fvs, FVTuple (fv_top <$> fvs)) <$> mapM id (plist_to_list (pmap (λ _ x0, syn_fval x0) xs))).
    intros (fvs & Hfvs & ->)%fmap_Some. apply mapM_Some in Hfvs.
    have Hk := plist_to_list_pmap_mid (λ _ x0, syn_fval x0) xs.
    destruct (Forall2_lookup_l _ _ _ _ _ Hfvs Hk) as (fv' & Hfv' & Hx). simpl in Hx.
    exists fv'. split; [done|].
    rewrite -(Nat.add_0_r (struct_offset _ _ _)) syn_mty_struct.
    apply (fv_sub_field _ _ _ _ (length 𝔄lb) _ (syn_mty 𝔄) (fv_top fv'));
      [|by rewrite list_lookup_fmap Hfv'|constructor].
    rewrite /struct_fields lookup_zip_with struct_offset_lookup; [|rewrite length_app /=; lia].
    rewrite list_lookup_fmap lookup_app_r // Nat.sub_diag /=. done.
  Qed.

  (** A struct with a field of an unsized type has no frozen bytes. *)
  Lemma bytes_frz_struct_unsized_field {𝔄lb 𝔄 𝔄la} L (ty: type (structₛ L (𝔄lb ++ 𝔄 :: 𝔄la)))
      l xs fbs :
    ¬ syn_sized 𝔄 → bytes_frz ty l xs fbs -∗ False.
  Proof.
    intros Hs. rewrite /bytes_frz.
    iIntros "[_ (%R & %fv0 & _ & ((_ & %fv1 & %Hfv1 & %Hrep) & %HR & _) & _)]". iPureIntro.
    rewrite -ty_fval_eq in Hfv1. rewrite -ty_mty_eq in Hrep.
    destruct (syn_fval_struct_field _ _ _ Hfv1) as (fv' & _ & Hsub).
    have Hr := frepr_sub _ _ _ _ _ _ _ HR Hrep Hsub (syn_mty_wf _).
    destruct (syn_mty_unsized 𝔄 Hs) as [a Ha]. rewrite Ha in Hr. by eapply frepr_never_false.
  Qed.

  Lemma bytes_grd_struct_field {𝔄lb 𝔄 𝔄la} G E n L
      (ty: type (structₛ L (𝔄lb ++ 𝔄 :: 𝔄la))) (tyf: type 𝔄) l xs :
    bytes_grd G E n ty l xs -∗
    bytes_grd G E n tyf (l +ₗ struct_offset L (𝔄lb ++ 𝔄 :: 𝔄la) (length 𝔄lb)) (phd (psepr xs)).
  Proof.
    destruct (decide (syn_sized 𝔄)) as [Hs|Hs].
    - apply bytes_grd_sub; [rewrite !ty_bsize_eq; apply struct_offset_bound|].
      intros fv Hfv. rewrite -ty_fval_eq in Hfv.
      destruct (syn_fval_struct_field _ _ _ Hfv) as (fv' & Hfv' & Hsub).
      rewrite (syn_fval_top_sized (phd (psepr xs)) fv') in Hsub; [|done|done].
      exists fv'. by rewrite -!ty_fval_eq -!ty_mty_eq.
    - (* an unsized field: the struct has no bytes *)
      iIntros "(%Hv & %fbs & #G)". iSplit.
      { iPureIntro. eapply ptr_valid_range_shift; [done|]. rewrite !ty_bsize_eq.
        apply struct_offset_bound. }
      iExists []. iApply (guards_weaken_rhs_wand with "G"). iIntros "!> Fz".
      by iDestruct (bytes_frz_struct_unsized_field with "Fz") as "[]".
  Qed.
End bytes_frz.

(** The shared bytes, at a lifetime. *)
Notation bytes_shr κ n ty l x := (bytes_grd (llft_alive κ) (↑NllftG) n ty l x).

(** ** The bytes of a pointee

A pointer owns the bytes of its pointee at the value-dependent MiniRust type [ty_vmty ty x]
(see [design_docs/layout-meta-and-slices.md], §4.2): the bytes of the array of the elements
of a slice, [ty_vsize ty x] bytes. [vbytes_own], [vbytes_frz] and [vbytes_grd] are
[bytes_own], [bytes_frz] and [bytes_grd] at [ty_vmty]; for a sized type they are the same
([vbytes_own_sized], [vbytes_frz_sized], [vbytes_grd_sized]). The places only hold sized
values, so they keep [bytes_own]. *)
Section vbytes.
  Context `{!typeG Σ}.

  Definition ty_vfbytes {𝔄} (R: gmap positive (mty * list positive)) (ty: type 𝔄) (x: ~~𝔄)
      (fbs: list (positive + abyte)) : Prop :=
    length fbs = ty_vsize ty x ∧
    ∃ fv, ty.(ty_fval) x = Some fv ∧ frepr R (ty_vmty ty x) fbs (fv_top fv).

  Definition vbytes_own {𝔄} (ty: type 𝔄) (l: thin_ptr) (x: ~~𝔄) : iProp Σ :=
    ∃ fv, ⌜ty.(ty_fval) x = Some fv⌝ ∗ ⌜thin_ptr_aligned l (mty_align (ty_vmty ty x))⌝ ∗
      gcont l (ty_vmty ty x) (fv_top fv).

  Definition vbytes_frz {𝔄} (ty: type 𝔄) (l: thin_ptr) (x: ~~𝔄) (fbs: list (positive + abyte))
      : iProp Σ :=
    ⌜thin_ptr_aligned l (mty_align (ty_vmty ty x))⌝ ∗
    ∃ R fv, gfbytes l fbs ∗ ⌜ty_vfbytes R ty x fbs ∧ reg_wf R ∧ ty.(ty_fval) x = Some fv⌝ ∗
      gcells l (ty_vmty ty x) (fv_top fv).

  Definition vbytes_grd {𝔄} (G: iProp Σ) (E: coPset) (n: nat) (ty: type 𝔄) (l: thin_ptr) (x: ~~𝔄)
      : iProp Σ :=
    ⌜ty_vvalid ty l x⌝ ∗ ∃ fbs, G &&{E; n}&&> vbytes_frz ty l x fbs.

  (** The frozen bytes of a value of a [Freeze] type are plain, so live. *)
  Lemma vbytes_frz_alive {𝔄} (ty: type 𝔄) σ l x fbs :
    syn_freeze 𝔄 → heap_ctx σ -∗ vbytes_frz ty l x fbs -∗
      ⌜∀ i : Z, (0 ≤ i < Z.of_nat (ty_vsize ty x))%Z → thin_ptr_alive σ (l +ₗ i)⌝.
  Proof.
    iIntros (Hf) "σ (_ & %R & %fv & Fb & %Hfb & _)".
    destruct Hfb as ([Hlen (fv' & Hfv' & Hrep)] & _ & _).
    rewrite -ty_fval_eq in Hfv'. have Hc := syn_freeze_cells x fv' Hf Hfv'.
    have Hc' : fv_cells (fv_top fv') = [] by destruct fv'.
    destruct (plain_inr fbs (frepr_plain_of_nocells _ _ _ _ Hrep Hc')) as [bs ->].
    rewrite gfbytes_bytes. iDestruct (heap_ctx_bytes_alive with "σ Fb") as %Ha.
    iPureIntro. intros i Hi. apply Ha. rewrite length_fmap in Hlen. lia.
  Qed.

  Global Instance vbytes_own_timeless {𝔄} (ty: type 𝔄) l x : Timeless (vbytes_own ty l x).
  Proof. apply _. Qed.
  Global Instance vbytes_frz_timeless {𝔄} (ty: type 𝔄) l x fbs : Timeless (vbytes_frz ty l x fbs).
  Proof. apply _. Qed.
  Global Instance vbytes_grd_persistent {𝔄} G E n (ty: type 𝔄) l x :
    Persistent (vbytes_grd G E n ty l x).
  Proof. apply _. Qed.

  (** The fancy value of a type other than a trait object has no tag ([fv_top]). *)
  Lemma ty_fval_top {𝔄} (ty: type 𝔄) x fv :
    syn_kind 𝔄 ≠ MKVtable → ty.(ty_fval) x = Some fv → fv_top fv = fv.
  Proof. rewrite -ty_fval_eq. apply syn_fval_top. Qed.

  Lemma ty_fval_top_sized {𝔄} `{!Sized 𝔄} (ty: type 𝔄) x fv :
    ty.(ty_fval) x = Some fv → fv_top fv = fv.
  Proof. apply ty_fval_top. by rewrite syn_kind_sized. Qed.

  (** For a type other than a trait object, the bytes of a pointee represent its fancy value. *)
  Lemma ty_vfbytes_nodyn {𝔄} R (ty: type 𝔄) x fbs :
    syn_kind 𝔄 ≠ MKVtable →
    ty_vfbytes R ty x fbs ↔
      length fbs = ty_vsize ty x ∧ ∃ fv, ty.(ty_fval) x = Some fv ∧ frepr R (ty_vmty ty x) fbs fv.
  Proof.
    intros Hk. rewrite /ty_vfbytes.
    split; intros [? (fv & Hfv & Hr)]; (split; [done|]); exists fv; split; [done| |done|];
      [by rewrite (ty_fval_top ty x fv) in Hr|by rewrite (ty_fval_top ty x fv)].
  Qed.

  Lemma vbytes_frz_nodyn {𝔄} (ty: type 𝔄) l x fbs :
    syn_kind 𝔄 ≠ MKVtable →
    vbytes_frz ty l x fbs ⊣⊢ ⌜thin_ptr_aligned l (mty_align (ty_vmty ty x))⌝ ∗
      ∃ R fv, gfbytes l fbs ∗ ⌜ty_vfbytes R ty x fbs ∧ reg_wf R ∧ ty.(ty_fval) x = Some fv⌝ ∗
        gcells l (ty_vmty ty x) fv.
  Proof.
    intros Hk. rewrite /vbytes_frz.
    iSplit; iIntros "[$ (%R & %fv & Hfb & %H & C)]"; destruct H as (? & ? & Hfv); iExists R, fv;
      rewrite (ty_fval_top ty x fv) //; by iFrame.
  Qed.

  Lemma ty_vfbytes_sized {𝔄} `{!Sized 𝔄} R (ty: type 𝔄) x fbs :
    ty_vfbytes R ty x fbs ↔ ty_fbytes R ty x fbs.
  Proof.
    rewrite /ty_vfbytes /ty_fbytes ty_vsize_sized ty_vmty_sized.
    split; intros [? (fv & Hfv & Hr)]; (split; [done|]); exists fv; split; [done| |done|];
      [by rewrite (ty_fval_top_sized ty x fv) in Hr|by rewrite (ty_fval_top_sized ty x fv)].
  Qed.

  Lemma vbytes_own_sized {𝔄} `{!Sized 𝔄} (ty: type 𝔄) l x : vbytes_own ty l x ⊣⊢ bytes_own ty l x.
  Proof.
    rewrite /vbytes_own bytes_own_unseal /bytes_own_def ty_vmty_sized.
    iSplit; iIntros "(%fv & %Hfv & %Hal & C)"; iExists fv; rewrite (ty_fval_top_sized ty x fv) //;
      iFrame "C"; iPureIntro; by split.
  Qed.

  Lemma vbytes_frz_sized {𝔄} `{!Sized 𝔄} (ty: type 𝔄) l x fbs :
    vbytes_frz ty l x fbs ⊣⊢ bytes_frz ty l x fbs.
  Proof.
    rewrite /vbytes_frz /bytes_frz ty_vmty_sized. setoid_rewrite ty_vfbytes_sized.
    iSplit; iIntros "[$ (%R & %fv & Hfb & (%Hb & %HR & %Hfv) & C)]"; iExists R, fv; iFrame "Hfb";
      rewrite (ty_fval_top_sized ty x fv) //; iFrame "C"; iPureIntro; by split_and!.
  Qed.

  Lemma vbytes_grd_sized {𝔄} `{!Sized 𝔄} G E n (ty: type 𝔄) l x :
    vbytes_grd G E n ty l x ⊣⊢ bytes_grd G E n ty l x.
  Proof. rewrite /vbytes_grd /bytes_grd ty_vvalid_sized. by setoid_rewrite vbytes_frz_sized. Qed.

  Lemma vbytes_own_aligned {𝔄} (ty: type 𝔄) l x :
    vbytes_own ty l x -∗ ⌜thin_ptr_aligned l (mty_align (ty_vmty ty x))⌝.
  Proof. by iIntros "(%fv & _ & $ & _)". Qed.

  Lemma vbytes_own_frz {𝔄} (ty: type 𝔄) l x : vbytes_own ty l x ⊣⊢ ∃ fbs, vbytes_frz ty l x fbs.
  Proof.
    rewrite /vbytes_own /vbytes_frz /gcont. iSplit.
    - iIntros "(%fv & %Hfv & %Hal & %R & %fbs & Hfb & [%Hrep %HR] & C)". iExists fbs.
      iSplit; [done|]. iExists R, fv. iFrame. iPureIntro. split_and!; [|done|done].
      split; [by erewrite frepr_length|eauto].
    - iIntros "(%fbs & %Hal & %R & %fv & Hfb & ([_ (%fv' & %Hfv' & %Hrep)] & %HR & %Hfv) & C)".
      rewrite Hfv in Hfv'. injection Hfv' as <-. iExists fv. iSplit; [done|]. iSplit; [done|].
      iExists R, fbs. by iFrame.
  Qed.

  Lemma vbytes_frz_own {𝔄} (ty: type 𝔄) l x fbs : vbytes_frz ty l x fbs -∗ vbytes_own ty l x.
  Proof. rewrite vbytes_own_frz. iIntros "H". by iExists fbs. Qed.

  (** The frozen bytes are the exact contents ([gcont_c]) of the fancy value, at the
      value-dependent MiniRust type. *)
  Lemma vbytes_frz_gcont_c {𝔄} (ty: type 𝔄) l x fv fbs :
    thin_ptr_aligned l (mty_align (ty_vmty ty x)) → ty.(ty_fval) x = Some fv →
    vbytes_frz ty l x fbs ⊣⊢ gcont_c (ty_vmty ty x) l (fv_top fv) fbs.
  Proof.
    intros Hal Hfv. rewrite /vbytes_frz /gcont_c. iSplit.
    - iIntros "[_ (%R & %fv' & Hfb & ((_ & %fv'' & %Hfv'' & %Hrep) & %HR & %Hfv') & C)]".
      rewrite Hfv in Hfv' Hfv''. injection Hfv' as <-. injection Hfv'' as <-.
      iExists R. by iFrame.
    - iIntros "(%R & Hfb & [%Hrep %HR] & C)". iSplit; [done|]. iExists R, fv. iFrame. iPureIntro.
      split_and!; [|done|done]. split; [rewrite /ty_vsize; by eapply frepr_length|by exists fv].
  Qed.

  (** Values with the same fancy value have the same value-dependent MiniRust type (a
      slice: the same length). *)
  Lemma ty_vmty_fval {𝔄} (ty: type 𝔄) x x' fv :
    ty.(ty_fval) x = Some fv → ty.(ty_fval) x' = Some fv → ty_vmty ty x = ty_vmty ty x'.
  Proof.
    rewrite -!ty_fval_eq -!ty_vmty_eq /syn_vmty. intros H1 H2. by rewrite (syn_fval_pmeta x x' fv).
  Qed.

  (** Values with the same fancy value have the same metadata. *)
  Lemma ty_pmeta_fval {𝔄} (ty: type 𝔄) x x' fv :
    ty.(ty_fval) x = Some fv → ty.(ty_fval) x' = Some fv → syn_pmeta x = syn_pmeta x'.
  Proof.
    rewrite -!ty_fval_eq. apply syn_fval_pmeta.
  Qed.

  Lemma vbytes_own_fval {𝔄} (ty: type 𝔄) l x x' :
    ty.(ty_fval) x = ty.(ty_fval) x' → vbytes_own ty l x ⊣⊢ vbytes_own ty l x'.
  Proof.
    intros Hx. rewrite /vbytes_own. iSplit; iIntros "(%fv & %Hfv & Hal & C)"; iExists fv.
    - rewrite -(ty_vmty_fval ty x x' fv) //; [|by rewrite -Hx]. iFrame. by rewrite -Hx.
    - rewrite (ty_vmty_fval ty x x' fv) //; [|by rewrite Hx]. iFrame. by rewrite Hx.
  Qed.

  Lemma vbytes_frz_same {𝔄} (ty ty': type 𝔄) l x fbs :
    vbytes_frz ty l x fbs ⊣⊢ vbytes_frz ty' l x fbs.
  Proof.
    by rewrite /vbytes_frz /ty_vfbytes /ty_vsize (ty_vmty_same ty ty') (ty_fval_same ty ty').
  Qed.

  Lemma vbytes_grd_same {𝔄} G E n (ty ty': type 𝔄) l x :
    vbytes_grd G E n ty l x ⊣⊢ vbytes_grd G E n ty' l x.
  Proof. rewrite /vbytes_grd (ty_vvalid_same ty ty'). by setoid_rewrite (vbytes_frz_same ty ty'). Qed.

  Lemma vbytes_grd_aligned {𝔄} G E F n (ty: type 𝔄) l x :
    E ⊆ F →
    vbytes_grd G E n ty l x -∗ G -∗ £n ={F}=∗ G ∗ ⌜thin_ptr_aligned l (mty_align (ty_vmty ty x))⌝.
  Proof.
    iIntros (?) "(_ & %fbs & #Gd) G £".
    iMod (guards_extract_persistent_later G _ ⌜thin_ptr_aligned l (mty_align (ty_vmty ty x))⌝%I
      with "Gd G []")
      as "Upd"; [done|by iIntros "[$ _]"|].
    iMod (lc_fupd_elim_laterN with "£ Upd") as "Upd". by iMod "Upd".
  Qed.

  Lemma vbytes_grd_valid {𝔄} G E n (ty: type 𝔄) l x :
    vbytes_grd G E n ty l x -∗ ⌜ty_vvalid ty l x⌝.
  Proof. by iIntros "[$ _]". Qed.

  Lemma vbytes_grd_later_mono {𝔄} G E n n' (ty: type 𝔄) l x :
    n ≤ n' → vbytes_grd G E n ty l x -∗ vbytes_grd G E n' ty l x.
  Proof.
    iIntros (?) "($ & %fbs & #G)". iExists fbs. by iApply (lguards_weaken_later with "G").
  Qed.

  Lemma vbytes_grd_trans {𝔄} G G' E m n (ty: type 𝔄) l x :
    (G' &&{E; m}&&> G) -∗ vbytes_grd G E n ty l x -∗ vbytes_grd G' E (m + n) ty l x.
  Proof.
    iIntros "#G' ($ & %fbs & #G)". iExists fbs. iApply (guards_transitive_additive with "G' G").
  Qed.

  Lemma vbytes_grd_trans_r {𝔄} G G' E n (ty: type 𝔄) l x :
    (G' &&{E}&&> G) -∗ vbytes_grd G E n ty l x -∗ vbytes_grd G' E n ty l x.
  Proof.
    iIntros "#G' ($ & %fbs & #G)". iExists fbs. iApply (guards_transitive_right with "G' G").
  Qed.

  (** A guard of the frozen bytes [fbs] at the value-dependent MiniRust type. *)
  Definition vbytes_xgrd {𝔄} (G: iProp Σ) (E: coPset) (n: nat) (ty: type 𝔄) (l: thin_ptr) (x: ~~𝔄)
      (fbs: list fbyte) : iProp Σ :=
    ⌜ty_vvalid ty l x⌝ ∗ (G &&{E; n}&&> vbytes_frz ty l x fbs).

  Global Instance vbytes_xgrd_persistent {𝔄} G E n (ty: type 𝔄) l x fbs :
    Persistent (vbytes_xgrd G E n ty l x fbs).
  Proof. apply _. Qed.

  Lemma vbytes_xgrd_grd {𝔄} G E n (ty: type 𝔄) l x fbs :
    vbytes_xgrd G E n ty l x fbs ⊢ vbytes_grd G E n ty l x.
  Proof. rewrite /vbytes_xgrd /vbytes_grd. iIntros "[$ G]". by iExists fbs. Qed.

  Lemma vbytes_xgrd_sized {𝔄} `{!Sized 𝔄} G E n (ty: type 𝔄) l x fbs :
    vbytes_xgrd G E n ty l x fbs ⊣⊢ bytes_xgrd G E n ty l x fbs.
  Proof. by rewrite /vbytes_xgrd /bytes_xgrd ty_vvalid_sized vbytes_frz_sized. Qed.

  Lemma vbytes_xgrd_grd_mono {𝔄} G E n n' (ty: type 𝔄) l x fbs :
    n ≤ n' → vbytes_xgrd G E n ty l x fbs ⊢ vbytes_grd G E n' ty l x.
  Proof. iIntros (?) "G". iApply vbytes_grd_later_mono; [done|]. by iApply vbytes_xgrd_grd. Qed.

  Lemma vbytes_xgrd_later_mono {𝔄} G E n n' (ty: type 𝔄) l x fbs :
    n ≤ n' → vbytes_xgrd G E n ty l x fbs -∗ vbytes_xgrd G E n' ty l x fbs.
  Proof. rewrite /vbytes_xgrd. iIntros (?) "($ & #G)". by iApply (lguards_weaken_later with "G"). Qed.

  Lemma vbytes_xgrd_trans_r {𝔄} G G' E n (ty: type 𝔄) l x fbs :
    (G' &&{E}&&> G) -∗ vbytes_xgrd G E n ty l x fbs -∗ vbytes_xgrd G' E n ty l x fbs.
  Proof. rewrite /vbytes_xgrd. iIntros "#G' ($ & #G)". iApply (guards_transitive_right with "G' G"). Qed.

  (** The guard of value-dependent bytes from a borrow of exact bytes. *)
  Lemma vbytes_frz_shr_bor {𝔄} E κ (ty: type 𝔄) l x fbs :
    ↑Nllft ⊆ E → ty_vvalid ty l x →
    llft_ctx -∗ &{κ} (vbytes_frz ty l x fbs) ={E}=∗ vbytes_grd (@[κ]) (↑NllftG) 1 ty l x.
  Proof.
    iIntros (??) "#LFT Bor". iSplitR; [done|].
    iMod (llftl_bor_guard with "LFT Bor") as "#G"; [done|].
    iModIntro. by iExists fbs.
  Qed.

  (** Exact bytes of a value are fancy bytes of it at its value-dependent MiniRust type. *)
  Lemma vbytes_frz_vfbytes_ok {𝔄} (ty: type 𝔄) l x fbs :
    vbytes_frz ty l x fbs -∗ ⌜syn_vfbytes_ok x fbs⌝.
  Proof.
    iIntros "[_ (%R & %fv & _ & ((%Hl & %fv' & %Hfv & %Hr) & %HR & _) & _)]". iPureIntro.
    apply syn_vfbytes_ok_vmty. exists R. split; [done|]. rewrite (ty_vmty_eq ty).
    split; [done|]. exists fv'. by rewrite (ty_fval_eq ty).
  Qed.
End vbytes.

(** The shared bytes of a pointee, at a lifetime. *)
Notation vbytes_shr κ n ty l x := (vbytes_grd (llft_alive κ) (↑NllftG) n ty l x).

Section own_ty_def.
  Context `{!typeG Σ}.

  (** The size of the block of a box ([design_docs/layout-meta-and-slices.md]): the
      parameter [n] for a sized pointee, and the size of the value for a slice, so that a
      box of a slice owns its whole block, whose size depends on the length of the slice. *)
  Definition own_blk {𝔄} (n: nat) (ty: type 𝔄) (x: ~~𝔄) : nat :=
    if syn_sized 𝔄 then n else ty_vsize ty x.

  Lemma own_blk_sized {𝔄} `{Hs: !Sized 𝔄} n (ty: type 𝔄) x : own_blk n ty x = n.
  Proof. move: Hs. rewrite /own_blk /Sized. destruct (syn_sized 𝔄); [done|intros []]. Qed.

  Lemma own_blk_unsized {𝔄} n (ty: type 𝔄) x : ¬ syn_sized 𝔄 → own_blk n ty x = ty_vsize ty x.
  Proof. rewrite /own_blk. destruct (syn_sized 𝔄); [intros H; by destruct H|done]. Qed.

  Lemma own_blk_same {𝔄} n (ty ty': type 𝔄) x : own_blk n ty x = own_blk n ty' x.
  Proof. by rewrite /own_blk /ty_vsize (ty_vmty_same ty ty'). Qed.

  (** The value-dependent block of a pointee only depends on its metadata (as its size and
      validity, [ty_vsize_pmeta], [ty_vvalid_pmeta]). *)
  Lemma own_blk_pmeta {𝔄} n (ty: type 𝔄) x x' :
    syn_pmeta x = syn_pmeta x' → own_blk n ty x = own_blk n ty x'.
  Proof. intros H. by rewrite /own_blk (ty_vsize_pmeta ty x x'). Qed.

  (** The alignment of the allocation of the block of a box: the alignment of the type for a
      sized pointee, and the value-dependent one (the alignment of the vtable, for a trait
      object) otherwise; it is always the value-dependent alignment ([own_al_vmty]). *)
  Definition own_al {𝔄} (ty: type 𝔄) (x: ~~𝔄) : nat :=
    if syn_sized 𝔄 then ty_align ty else mty_align (ty_vmty ty x).

  Lemma own_al_sized {𝔄} `{Hs: !Sized 𝔄} (ty: type 𝔄) x : own_al ty x = ty_align ty.
  Proof. move: Hs. rewrite /own_al /Sized. destruct (syn_sized 𝔄); [done|intros []]. Qed.

  Lemma own_al_vmty {𝔄} (ty: type 𝔄) x : own_al ty x = mty_align (ty_vmty ty x).
  Proof.
    rewrite /own_al. destruct (syn_sized 𝔄) eqn:Hs; [|done].
    have ?: Sized 𝔄 by rewrite /Sized Hs. by rewrite ty_vmty_sized.
  Qed.

  Lemma own_al_same {𝔄} (ty ty': type 𝔄) x : own_al ty x = own_al ty' x.
  Proof. by rewrite !own_al_vmty (ty_vmty_same ty ty'). Qed.

  Lemma own_al_pmeta {𝔄} (ty: type 𝔄) x x' :
    syn_pmeta x = syn_pmeta x' → own_al ty x = own_al ty x'.
  Proof. intros H. by rewrite !own_al_vmty /ty_vmty H. Qed.

  (** Without trait objects, the alignment of a value is the static alignment. *)
  Lemma own_al_nodyn {𝔄} (ty: type 𝔄) x : syn_kind 𝔄 ≠ MKVtable → own_al ty x = ty_align ty.
  Proof.
    intros Hk. rewrite own_al_vmty -ty_vmty_eq /syn_vmty lm_vmty_align ?syn_kind_nodyn //.
    by rewrite ty_align_eq /syn_align /syn_mty lm_align_mty.
  Qed.

  (** A box [((l, fbs), x)] ([boxₛ 𝔄]) owns its pointee [x] at the location [l] at exactly
      the fancy bytes [fbs] ([vbytes_frz]; [design_docs/box-bytes.md], §3), which are fancy
      bytes of [x] ([syn_vfbytes_ok], in the persistent predicate). The sharing predicate is
      structural: a guard of the bytes and the sharing predicate of the contents, under one
      later. The box is at a valid range of addresses ([ptr_valid_range]), which its
      ownership, its persistent predicate and its sharing predicate record (for the MiniRust
      values of the pointers to it). *)
  Program Definition own_ty {𝔄} (n: nat) (ty: type 𝔄) : type (boxₛ 𝔄) := {|
    ty_lfts := ty.(ty_lfts);
    ty_E := ty.(ty_E);
    ty_gho_own x d g tid := [S(d') := d]
      vbytes_frz ty x.1.1 x.2 x.1.2 ∗
      (freeable_sz (own_blk n ty x.2) (ty_vsize ty x.2) (own_al ty x.2) x.1.1 ∗
        ⌜ty_vvalid ty x.1.1 x.2⌝ ∗ vptr_ok x.1.1 x.2) ∗
      ▷ ty.(ty_gho_own) x.2 d' g tid;
    ty_gho_res x d g tid := [S(d') := d]
      vbytes_frz ty x.1.1 x.2 x.1.2 ∗
      (freeable_sz (own_blk n ty x.2) (ty_vsize ty x.2) (own_al ty x.2) x.1.1 ∗
        ⌜ty_vvalid ty x.1.1 x.2⌝ ∗ vptr_ok x.1.1 x.2) ∗
      ▷ ty.(ty_gho_res) x.2 d' g tid;
    ty_gho_pers x d g tid := [S(d') := d]
      ⌜ty_vvalid ty x.1.1 x.2 ∧ syn_vfbytes_ok x.2 x.1.2⌝ ∗ vptr_ok x.1.1 x.2 ∗
      ▷ ty.(ty_gho_pers) x.2 d' g tid;
    ty_meta := syn_meta _; ty_val := syn_val; ty_meta_eq := eq_refl; ty_val_eq _ := eq_refl;
    ty_fval := syn_fval; ty_fval_eq _ := eq_refl;
    ty_shr κ x d g tid :=
      ⌜ty_vvalid ty x.1.1 x.2⌝ ∗ vptr_ok x.1.1 x.2 ∗ [S(d') := d] ▷
        (vbytes_shr κ (g+1) ty x.1.1 x.2 ∗ ty.(ty_shr) κ x.2 d' g tid);
  |}%I.
  Next Obligation.
    move=> 𝔄 n ty [|d] g d' g' x tid ??; iIntros "H" => //=.
    iDestruct "H" as "(Hown & Hfree & Hgho)". destruct d'; first lia => /=.
    iDestruct (ty.(ty_gho_own_depth_mono) with "Hgho") as "[$ Hwand]" => //; first lia.
    iFrame. iIntros "($ & $ & Hgho)". by iApply "Hwand".
  Qed.
  Next Obligation.
    move=> 𝔄 n ty [|d] g d' g' x tid ??; iIntros "H" => //=.
    destruct d'; first lia => /=. iDestruct "H" as "($ & $ & H)".
    iDestruct (ty.(ty_gho_pers_depth_mono) with "H") as "$" => //; first lia.
  Qed.
  Next Obligation.
    intros 𝔄 n ty x d g tid. iIntros "A". destruct d as [|d']; first by done.
    iDestruct "A" as "[B [(_ & % & #Vp) pers]]". iDestruct (vbytes_frz_vfbytes_ok with "B") as %?.
    iSplit; [done|]. iFrame "Vp". iApply ty_gho_pers_impl. iFrame.
  Qed.
  Next Obligation.
    intros 𝔄 n ty κ κ' x m d g tid. iIntros "#Incl ($ & $ & Shr)".
    destruct d as [|d']; [done|]. iNext. iDestruct "Shr" as "[Pt Shr]". iSplit.
    - replace (g + m + 1) with (m + (g + 1)) by lia.
      iApply (vbytes_grd_trans with "Incl Pt").
    - iApply (ty_shr_lft_mono with "Incl Shr").
  Qed.
  Next Obligation.
    intros 𝔄 n ty κ d g d' g' x tid ??. iIntros "($ & $ & Shr)".
    destruct d as [|d0]; [done|]. destruct d' as [|d0']; [lia|]. iNext.
    iDestruct "Shr" as "[Pt Shr]". iSplit.
    - iApply (vbytes_grd_later_mono with "Pt"). lia.
    - iApply (ty_shr_depth_mono with "Shr"); lia.
  Qed.
  Next Obligation.
    intros 𝔄 n ty E κ x d g tid G ??. iIntros "#LFT #Incl #Pers #Gκ G Bor".
    destruct d as [|d']; [done|]. simpl. iDestruct "Pers" as "([%Hvp _] & #Vp & Pers)".
    iMod (llftl_sep_split with "LFT Bor") as "[Pt Bor]"; [solve_ndisj|].
    iMod (llftl_sep_split with "LFT Bor") as "[_ Bor]"; [solve_ndisj|].
    iMod (vbytes_frz_shr_bor with "LFT Pt") as "#Pt"; [solve_ndisj|done|].
    iMod (llftl_bor_later_step with "LFT Gκ G Bor") as "Upd"; [first [apply _ | solve_ndisj]..|].
    iModIntro. iModIntro. iNext. iMod "Upd" as "[G Bor]".
    iMod (ty_share with "LFT Incl Pers Gκ G Bor") as "Shr"; [done..|].
    iModIntro. iApply (step_fupdN_wand with "Shr"). iIntros ">[$ Shr] !>".
    iSplit; [done|]. iSplit; [done|]. iNext. iFrame "Shr". iApply (vbytes_grd_later_mono with "Pt"). lia.
  Qed.
  Next Obligation.
    intros 𝔄 n ty κ x n0 d g tid R.
    iIntros "#LFT #Incl #Shr".
    destruct d as [|d']; [by iDestruct "Shr" as "(_ & _ & [])"|]. simpl.
    iApply (bi.laterN_le (S (d' * (g + 2)))). { lia. }
    iDestruct "Shr" as "(_ & _ & Shr)".
    iNext. iDestruct "Shr" as "[_ Shr]".
    iDestruct (ty_shr_guard_proph ty κ x.2 n0 d' g tid R with "LFT Incl Shr")
      as "GP".
    iDestruct (proph_grd_laterN_map _ _ _ _ (λ a, (x.1, a)) _ (vπ x) with "GP") as "GP2";
      [done|].
    iApply (proph_grd_laterN_mono with "GP2"); lia.
  Qed.
  Next Obligation.
    intros 𝔄 n ty x [|d] g tid; [by iIntros|]. iIntros "($ & $ & A)".
    iNext. by iApply ty_gho_res_of_own.
  Qed.
  Next Obligation.
    intros 𝔄 n ty x d g tid. iIntros "A". destruct d as [|d']; first by done.
    iDestruct "A" as "[B [(_ & % & #Vp) R]]". iDestruct (vbytes_frz_vfbytes_ok with "B") as %?.
    iSplit; [done|]. iFrame "Vp". iNext. by iApply ty_gho_pers_of_res.
  Qed.
  Next Obligation.
    intros 𝔄 n ty E κ x d g tid G ??. iIntros "#LFT #Incl #Gκ G R".
    destruct d as [|d']; [done|]. simpl. iDestruct "R" as "(Pt & (Fr & %Hvp & #Vp) & R)".
    iMod (llftl_borrow _ κ with "LFT [Pt]") as "[BorPt InhPt]"; [solve_ndisj|iNext; iExact "Pt"|].
    iMod (vbytes_frz_shr_bor with "LFT BorPt") as "#Pt"; [solve_ndisj|done|].
    iModIntro. iModIntro. iNext.
    iMod (ty_share_res with "LFT Incl Gκ G R") as "Shr"; [done..|].
    iModIntro. iApply (step_fupdN_wand with "Shr"). iIntros ">($ & Shr & Inh) !>".
    iSplitL "Shr".
    { iSplit; [done|]. iSplit; [done|]. iNext. iFrame "Shr". iApply (vbytes_grd_later_mono with "Pt"). lia. }
    iIntros "#†". iMod ("InhPt" with "†") as "PtO". iMod ("Inh" with "†") as "R".
    iModIntro. iNext. by iFrame "∗#".
  Qed.
  Next Obligation. solve_vtable_nil. Qed.
  Next Obligation.
    intros 𝔄 n ty E [[l fbs] x] [|d] g tid G σ fv v' ? Hfv Hag; iIntros "_ _ $ σ Own"; [done|].
    destruct (syn_fval_agree_nocell _ _ _ Hfv Hag ltac:(done)) as (v & Hv & Hcv).
    iAssert ⌜check_value σ (syn_mty (boxₛ 𝔄)) v⌝%I as %?;
      [|iFrame; iApply laterN_except_0_pure_intro; by apply Hcv].
    iDestruct "Own" as "(_ & (F & %Hvv & Vp) & _)".
    apply syn_val_box_gen in Hv as (-> & _ & _).
    change (syn_mty (boxₛ 𝔄)) with (MPtr (PTBox (syn_pointee (syn_meta 𝔄) (syn_inhabited 𝔄) (syn_freeze 𝔄)))).
    rewrite check_value_ptr_value /=.
    iDestruct (freeable_sz_alive with "σ F") as %Ha.
    iDestruct (check_safe_ptr_intro ty σ true with "σ Vp") as %?; [done|by intros _|done].
  Qed.

  Global Instance own_ty_ne {𝔄} n : NonExpansive (@own_ty 𝔄 n).
  Proof.
    move=> m ty ty' Eqv. split=>/=; [apply Eqv|apply Eqv| | |].
    - move=> [[l bs] x] [|d] g tid //=. rewrite (own_blk_same n ty ty') (own_al_same ty ty') /ty_vsize (ty_vvalid_same ty ty') (ty_vmty_same ty ty') (vbytes_frz_same ty ty').
      do 3 f_equiv. apply Eqv.
    - move=> [[l bs] x] [|d] g tid //=. rewrite (ty_vvalid_same ty ty'). do 3 f_equiv. apply Eqv.
    - move=> κ [[l bs] x] d g tid. rewrite (ty_vvalid_same ty ty'). do 2 f_equiv.
      destruct d; [done|]. simpl. f_equiv.
      rewrite (vbytes_grd_same _ _ _ ty ty'). f_equiv. apply Eqv.
  Qed.

  Global Instance own_ty_type_contractive 𝔄 n : TypeContractive (@own_ty 𝔄 n).
  Proof.
    split; [by apply type_lft_morphism_id_like| | |].
    - move=>/= m ty ty' _ _ EqOwn _ _ [[l bs] x] [|d] g tid //=.
      rewrite (own_blk_same n ty ty') (own_al_same ty ty') /ty_vsize (ty_vvalid_same ty ty') (ty_vmty_same ty ty') (vbytes_frz_same ty ty').
      do 2 f_equiv. f_contractive. by apply EqOwn.
    - move=>/= m ty ty' _ _ _ EqPers _ [[l bs] x] [|d] g tid //=.
      rewrite (ty_vvalid_same ty ty'). do 2 f_equiv. f_contractive. by apply EqPers.
    - move=>/= m ty ty' _ _ _ _ EqShr κ [[l bs] x] d g tid.
      rewrite (ty_vvalid_same ty ty'). do 2 f_equiv. destruct d as [|d']; [done|]. simpl.
      apply later_contractive. split=> m' Hm.
      rewrite (vbytes_grd_same _ _ _ ty ty'). f_equiv. eapply dist_later_lt; [apply EqShr|lia].
  Qed.
End own_ty_def.

Section own_ty_rules.
  Context `{!typeG Σ}.

  Lemma own_ty_gho_intro {𝔄} n (ty: type 𝔄) l x fbs d g tid :
    ty_vvalid ty l x →
    vbytes_frz ty l x fbs -∗ freeable_sz (own_blk n ty x) (ty_vsize ty x) (own_al ty x) l -∗
    vptr_ok l x -∗ ▷ ty.(ty_gho_own) x d g tid -∗ (own_ty n ty).(ty_gho_own) ((l, fbs), x) (S d) g tid.
  Proof. iIntros (?) "$ $ $ $". done. Qed.

  (** A box is at a valid range of addresses. *)
  Lemma own_ty_gho_vvalid {𝔄} n (ty: type 𝔄) x d g tid :
    (own_ty n ty).(ty_gho_own) x d g tid -∗ ⌜ty_vvalid ty x.1.1 x.2⌝.
  Proof. destruct d; [by iIntros|]. by iIntros "(_ & (_ & % & _) & _)". Qed.

  (** The bytes of a box are fancy bytes of its pointee. *)
  Lemma own_ty_fbytes_ok {𝔄} n (ty: type 𝔄) x d g tid :
    (own_ty n ty).(ty_gho_own) x d g tid -∗ ⌜syn_vfbytes_ok (bx_val x) (bx_fbs x)⌝.
  Proof. destruct d; [by iIntros|]. iIntros "(B & _ & _)". by iApply vbytes_frz_vfbytes_ok. Qed.

  Lemma own_ty_gho_valid {𝔄} `{!Sized 𝔄} n (ty: type 𝔄) x d g tid :
    (own_ty n ty).(ty_gho_own) x d g tid -∗ ⌜ptr_valid_range x.1.1 (ty_bsize ty)⌝.
  Proof. rewrite -(ty_vvalid_sized ty x.1.1 x.2). apply own_ty_gho_vvalid. Qed.

  Lemma own_ty_val_valid {𝔄} `{!Sized 𝔄} n (ty: type 𝔄) x d g tid :
    (own_ty n ty).(ty_gho_own) x d g tid -∗ ⌜(own_ty n ty).(ty_val) x = Some (VPtr x.1.1)⌝.
  Proof.
    iIntros "O". iDestruct (own_ty_gho_valid with "O") as %?.
    iPureIntro. by eapply (syn_val_at_thin_ptr_valid (bx_lv x)).
  Qed.

  (** Reading the pointee: a typed [Load] of [ty_mty ty] returns the value of [x]. *)
  Lemma wp_own_ty_load {𝔄} n (ty: type 𝔄) l fbs x v d g tid E :
    ty.(ty_val) x = Some v → (∀ σ, check_value σ (ty_mty ty) v) →
    {{{ (own_ty n ty).(ty_gho_own) ((l, fbs), x) d g tid }}}
      Load Na1Ord (ty_mty ty) #l @ E
    {{{ RET MLitV v; (own_ty n ty).(ty_gho_own) ((l, fbs), x) d g tid }}}.
  Proof.
    iIntros (Hv Hc Φ) "Own HΦ". destruct d as [|d]; [done|].
    have ? : Sized 𝔄 by apply (syn_val_sized x v); rewrite (ty_val_eq ty).
    iDestruct "Own" as "(Bytes & Free & Gho)". rewrite /= vbytes_frz_sized.
    iDestruct (bytes_frz_plain with "Bytes") as "(Hbs & %Hfbs & %Hbs & %Hal)"; [done|].
    iApply (wp_load_na with "Hbs"); [done|by eapply ty_bytes_decode|done|].
    iIntros "!> Hbs". iApply "HΦ". iFrame. iApply bytes_frz_plain; [done|]. by iFrame.
  Qed.

  (** Writing the pointee: a typed [Store] of the value of [y] replaces [x] by [y], at the
      plain bytes of the encoding of the value; the ownership of [x] is given back. *)
  Lemma wp_own_ty_store {𝔄} `{!NoCell 𝔄} n (ty: type 𝔄) l fbs x y v d g tid E :
    ↑naN ⊆ E → ty.(ty_val) y = Some v →
    {{{ (own_ty n ty).(ty_gho_own) ((l, fbs), x) (S d) g tid ∗ ▷ ty.(ty_gho_own) y d g tid }}}
      Store Na1Ord (ty_mty ty) #l (MLit v) @ E
    {{{ RET #☠; (own_ty n ty).(ty_gho_own) ((l, inr <$> encode_value (ty_mty ty) v), y) (S d) g tid ∗
                ▷ ty.(ty_gho_own) x d g tid }}}.
  Proof.
    iIntros (? Hv Φ) "[Own Gho'] HΦ". have ? := nocell_sized 𝔄 _.
    iDestruct "Own" as "(Bytes & Free & Gho)".
    rewrite /= !vbytes_frz_sized !own_blk_sized !ty_vsize_sized !ty_vvalid_sized !own_al_sized.
    rewrite (vptr_ok_sized_eq l y x).
    iDestruct (bytes_frz_val with "Bytes") as %[w Hw].
    iDestruct (bytes_frz_plain with "Bytes") as "(Hbs & %Hfbs & %Hbs & %Hal)"; [done|].
    iApply (wp_store_na with "Hbs"); [done|done|by eapply ty_val_wf|by rewrite (ty_bytes_length _ _ _ Hbs)|].
    iIntros "!> Hbs". iApply "HΦ". iFrame. iApply bytes_frz_plain; [done|].
    rewrite -list_fmap_compose list_fmap_id. iFrame. iPureIntro. split_and!; [done| |done].
    by apply ty_bytes_encode.
  Qed.

  (** Allocating a box (aligned to the type) and initialising it with a typed [Store]: the
      bytes of the box are the plain bytes of the encoding of the value. *)
  Lemma wp_own_ty_new {𝔄} (ty: type 𝔄) x v d g tid E :
    ↑naN ⊆ E → ty.(ty_val) x = Some v → (0 < ty_bsize ty)%nat → int_in_range isize (ty_bsize ty) →
    {{{ ▷ ty.(ty_gho_own) x d g tid }}}
      let: "l" := Alloc #(ty_bsize ty) #(ty_align ty) in
      Store Na1Ord (ty_mty ty) "l" (MLit v) ;; "l" @ E
    {{{ l, RET #l; (own_ty (ty_bsize ty) ty).(ty_gho_own)
          ((l, inr <$> encode_value (ty_mty ty) v), x) (S d) g tid }}}.
  Proof.
    iIntros (? Hv Hsz Hszi Φ) "Gho HΦ". have Hp := mty_align_pow2 _ (ty_mty_wf ty).
    have ? : Sized 𝔄 by apply (syn_val_sized x v); rewrite (ty_val_eq ty).
    have ? := is_pow2_pos _ Hp.
    wp_apply (wp_alloc_bytes with "[//]");
      [rewrite /ty_bsize in Hsz; lia|done|by rewrite Nat2Z.id|rewrite /ty_align; lia|].
    iIntros (l sz) "(%Hn & %Hal & %Hvr & Free & #Ha & Hbs)". rewrite Nat2Z.id in Hal.
    have ? : sz = mty_size (ty_mty ty) by lia. subst sz. wp_let.
    wp_bind (Store _ _ _ _). iApply (wp_store_na with "Hbs"); [done|done|by eapply ty_val_wf| |].
    { by rewrite length_replicate. }
    iIntros "!> Hbs". wp_seq. iApply "HΦ". iFrame "Gho".
    rewrite /= vbytes_frz_sized own_blk_sized ty_vsize_sized ty_vvalid_sized. iSplitL "Hbs".
    - iApply bytes_frz_plain; [done|]. rewrite -list_fmap_compose list_fmap_id. iFrame.
      iPureIntro. split_and!; [done| |done]. by apply ty_bytes_encode.
    - rewrite own_al_sized freeable_sz_full. iSplit; [iLeft; iFrame "Free"|].
      { rewrite /ty_align Nat2Z.id. done. }
      iSplit; [done|]. rewrite vptr_ok_sized // -(ty_align_eq ty). done.
  Qed.

  (** Deallocating a box; the ownership of its contents is given back. *)
  Lemma wp_own_ty_delete {𝔄} `{!NoCell 𝔄} (ty: type 𝔄) l fbs x d g tid E :
    ↑naN ⊆ E → (0 < ty_bsize ty)%nat →
    {{{ (own_ty (ty_bsize ty) ty).(ty_gho_own) ((l, fbs), x) (S d) g tid }}}
      Free #(ty_bsize ty) #(ty_align ty) #l @ E
    {{{ RET #☠; ▷ ty.(ty_gho_own) x d g tid }}}.
  Proof.
    iIntros (? Hsz Φ) "(Bytes & [Free _] & Gho) HΦ". have ? := nocell_sized 𝔄 _.
    rewrite /= vbytes_frz_sized own_blk_sized ty_vsize_sized.
    iDestruct (bytes_frz_own with "Bytes") as "Bytes".
    iDestruct (bytes_own_aligned with "Bytes") as %Hal.
    have Hp := mty_align_pow2 _ (ty_mty_wf ty). have ? := is_pow2_pos _ Hp.
    iDestruct (bytes_own_nocell_bytes with "Bytes") as (bs) "[Hbs %Hbs]".
    have Hlen := ty_bytes_length _ _ _ Hbs.
    rewrite own_al_sized freeable_sz_full. iDestruct "Free" as "[Free|%Hz]".
    - iApply (wp_free_bytes with "[$Hbs Free]"); [done|by rewrite Hlen|by rewrite Nat2Z.id
        |rewrite /ty_align; lia| |].
      { rewrite Hlen Nat2Z.id /ty_align. iDestruct "Free" as "[$ $]". }
      iIntros "!> _". by iApply "HΦ".
    - rewrite /ty_bsize in Hsz. lia.
  Qed.
  Global Instance own_ty_send {𝔄} n (ty: type 𝔄) : Send ty → Send (own_ty n ty).
  Proof. move=> Hsend tid tid' x [|d] g //=. by rewrite (Hsend tid tid'). Qed.

  Global Instance own_ty_sync {𝔄} n (ty: type 𝔄) : Sync ty → Sync (own_ty n ty).
  Proof.
    move=> HSync tid tid' x d g.
    have EqOwn: ∀ d0 g0, (own_ty n ty).(ty_gho_own) x d0 g0 tid ⊣⊢
        (own_ty n ty).(ty_gho_own) x d0 g0 tid'.
    { move=> [|d0] g0 //=. destruct (HSync tid tid' x.2 d0 g0) as [Hgho _].
      by rewrite Hgho. }
    split; [apply EqOwn|]. split.
    - destruct d => //=. destruct (HSync tid tid' x.2 d g) as [_ [-> _]]. done.
    - move=> κ /=. f_equiv.
      destruct d as [|d0] => //=. destruct (HSync tid tid' x.2 d0 g) as [_ [_ Hshr]].
      by rewrite Hshr.
  Qed.

  Lemma own_ty_resolve {𝔄} E L n (ty: type 𝔄) Φ :
    resolve E L ty Φ → resolve E L (own_ty n ty) (λ '(_, v), Φ v).
  Proof.
    iIntros (Rslv G F x d g tid ??) "LFT LCNT PROPH UNIQ TIME E L own //".
    iIntros "Hgho".
    destruct d => //=.
    iDestruct "Hgho" as "(Hown&Hfree&Hgho)".
    iModIntro.
    replace (g + 1 + d * (g + 1)) with (S (g + d * (g + 1))) by lia.
    simpl. iModIntro. iNext.
    iDestruct (Rslv G F (snd x) d g tid _ with "[$] [$] [$] [$] [$] [$] [$] [$] Hgho") as "Hrslv".
      { trivial. }
    iMod "Hrslv". iModIntro.
    iDestruct (step_fupdN_nmono with "Hrslv") as "Hrslv"; last first.
     - iApply (step_fupdN_wand with "Hrslv []").
       iIntros "F". iMod "F" as "[Obs G]".
       iModIntro. iFrame "G".
       iApply (proph_obs_impl with "Obs").
       intros π Ha. destruct x. apply Ha.
     - lia.
  Qed.

  Global Instance own_ty_res_own {𝔄} n (ty: type 𝔄) : ResOwn ty → ResOwn (own_ty n ty).
  Proof. move=> ? x [|d] g tid //=. by rewrite res_own. Qed.

End own_ty_rules.

Global Hint Resolve own_ty_resolve : lrust_typing.
