From iris.proofmode Require Import proofmode.
From iris.algebra Require Import gmap view lib.gmap_view lib.excl_auth.
From lrust.typing Require Import type struct own bytes_layout gcont bytes_exact bytes_backend.
From lrust.lifetime Require Import lifetime_full guarded_bor.
From guarding Require Import guard tactics factoring_props own_and.
Set Default Proof Using "Type".

(** * Combining guards of disjoint bytes (see [design_docs/compound-read-share.md], §5.8)

The plain bytes ([l ↦b bs]) and the move rights of the cells ([gca γ l]) are elements of
one camera, that of [heap_bytes_name] ([memR], [lang/heap.v]): a plain byte is the fragment
of the byte map at its location, the move right of a cell is the fragment of the [a] side
of the cell at the key of the cell id ([gcell_reg_key]). So the frozen bytes of a value
([bytes_frz]) are an element of that camera, with persistent facts ([mown]).

Two such elements at disjoint locations (the plain bytes at different locations, the move
rights of the cells at the same key at different locations) are both included in a valid
element only if their composition is: their conjunction is their separating conjunction
([mown_and]). Then guards with the same left-hand side of the frozen bytes of disjoint
ranges combine into one guard ([guards_and_point]; [guards_mfp_sep]).

A cell of size zero has no byte, so two of them may be at the same location in two disjoint
ranges (at the end of one and the start of the other); the combination of disjoint ranges is
stated for the types without zero-sized cells ([NoZCell]). The plain bytes and the move rights
of the cells of one value are in different components of the camera and combine with no such
condition ([mfpk], [guards_bytes_frz_b]). *)

Implicit Type 𝔄 𝔅: syn_type.

(** ** Types without zero-sized cells *)

(** A cell must be sized and of nonzero size; a struct without a tail has no zero-sized
    cell if its fields have none; the other types must have no cell ([syn_nocell]). *)
Fixpoint syn_nozcell (𝔄: syn_type) : bool :=
  match 𝔄 with
  | pcellₛ lm => lm_sized (`lm) && bool_decide (mty_size (lm_mty (`lm)) ≠ 0%nat)
  | gstructₛ _ false 𝔄l => forallb syn_nozcell 𝔄l
  | _ => syn_nocell 𝔄
  end.

(** As a class, solved by computation for a concrete type (as [NoCell]). *)
Class NoZCell (𝔄: syn_type) : Prop := no_zcell : syn_nozcell 𝔄.
Global Hint Extern 1 (NoZCell _) => exact I : typeclass_instances.

Lemma syn_nocell_nozcell 𝔄 : syn_nocell 𝔄 → syn_nozcell 𝔄.
Proof.
  move: 𝔄. fix FIX 1. move=> 𝔄. destruct 𝔄; simpl; try (clear FIX; done).
  destruct b; [clear FIX; done|]. intros H. induction l as [|𝔄 l IH]; [done|].
  move: H => /= /andb_True [H1 H2]. apply andb_True. split; [by apply FIX|by apply IH].
Qed.

Global Instance nocell_nozcell 𝔄 : NoCell 𝔄 → NoZCell 𝔄.
Proof. apply syn_nocell_nozcell. Qed.

Lemma forallb_nocell_nozcell 𝔄l : forallb syn_nocell 𝔄l → forallb syn_nozcell 𝔄l.
Proof.
  induction 𝔄l as [|𝔄 𝔄l IH]; [done|]. simpl. intros [??]%andb_True. apply andb_True.
  split; [by apply syn_nocell_nozcell|by apply IH].
Qed.

Lemma Forall_concat_imap {A B} (P: B → Prop) (f: nat → A → list B) (xs: list A) :
  (∀ k x, xs !! k = Some x → Forall P (f k x)) → Forall P (concat (imap f xs)).
Proof.
  revert f. induction xs as [|x xs IH]; intros f Hf; [constructor|].
  rewrite imap_cons /=. apply Forall_app. split; [by apply (Hf 0%nat)|].
  apply IH. intros k y Hk. by apply (Hf (S k)).
Qed.

Lemma mapM_fval_lookup {𝔄l} (xs: plist (~~) 𝔄l) fvs k fv :
  mapM id (plist_to_list (pmap (λ _ x, syn_fval x) xs)) = Some fvs → fvs !! k = Some fv →
  ∃ 𝔅, 𝔄l !! k = Some 𝔅 ∧ ∃ x: ~~𝔅, syn_fval x = Some fv.
Proof.
  revert fvs k. induction 𝔄l as [|𝔄 𝔄l IH]; intros fvs k; simpl.
  - intros [= <-]. done.
  - destruct xs as [x xs]. destruct (syn_fval x) as [fv0|] eqn:Hx; [|done]. simpl.
    destruct (mapM id _) as [fvs'|] eqn:Hm; [|done]. intros [= <-].
    destruct k as [|k]; simpl.
    + intros [= <-]. exists 𝔄. split; [done|]. by exists x.
    + intros Hk. by apply (IH xs fvs').
Qed.

(** The cells of a value of a type without zero-sized cells have nonzero sizes. *)
Lemma syn_nozcell_mcells 𝔄 : syn_nozcell 𝔄 →
  ∀ (x: ~~𝔄) fv, syn_fval x = Some fv →
    Forall (λ c, mty_size c.2 ≠ 0%nat) (mcells (syn_mty 𝔄) fv).
Proof.
  move: 𝔄. fix FIX 1. move=> 𝔄.
  have Hnc : syn_nocell 𝔄 → ∀ (x: ~~𝔄) fv, syn_fval x = Some fv →
    Forall (λ c, mty_size c.2 ≠ 0%nat) (mcells (syn_mty 𝔄) fv).
  { clear FIX. intros Hn x fv Hx. rewrite syn_fval_nocell // in Hx.
    apply fmap_Some in Hx as (v & _ & ->). rewrite mcells_lift. constructor. }
  destruct 𝔄; try exact Hnc.
  - clear FIX Hnc. simpl. intros [_ Hs]%andb_True x fv [= <-]. simpl.
    apply Forall_singleton. by apply bool_decide_unpack in Hs.
  - destruct b; [exact Hnc|]. clear Hnc. intros Hnz.
    have HP : ∀ k 𝔅, l !! k = Some 𝔅 → ∀ (x: ~~𝔅) fv, syn_fval x = Some fv →
      Forall (λ c, mty_size c.2 ≠ 0%nat) (mcells (syn_mty 𝔅) fv).
    { induction l as [|𝔅 l IH]; intros k 𝔅' Hk; [done|].
      move: Hnz => /= /andb_True [H1 H2]. destruct k as [|k]; simpl in Hk.
      - injection Hk as <-. by apply FIX.
      - by apply (IH H2 k). }
    clear FIX. intros xs fv Hfv.
    change (syn_fval (𝔄:=structₛ s l) xs) with
      (FVTuple <$> mapM id (plist_to_list (pmap (λ _ x0, syn_fval x0) xs))) in Hfv.
    apply fmap_Some in Hfv as (fvs & Hfvs & ->).
    rewrite syn_mty_struct mcells_tuple. apply Forall_concat_imap. intros k fvk Hk.
    destruct (mapM_fval_lookup xs fvs k fvk Hfvs Hk) as (𝔅 & H𝔅 & x & Hx).
    rewrite /struct_fields lookup_zip_with list_lookup_fmap H𝔅 /=.
    destruct (struct_offs s l !! k) as [o|]; simpl; [|constructor].
    rewrite /mshift Forall_fmap. eapply Forall_impl; [by apply (HP k 𝔅 H𝔅 x)|]. done.
Qed.

(** ** Elements of the camera of the byte region *)

(** A plain byte at a location, or the move right of the cell [g] at a location. *)
Inductive mel := MByte (k: loc) (v: bval) | MCell (g: positive) (k: loc).

Definition mel_loc (x: mel) : loc := match x with MByte k _ | MCell _ k => k end.

(** The component of the camera of an element: the byte map ([true]) or the cells
    ([false]). *)
Definition mel_isb (x: mel) : bool := match x with MByte _ _ => true | MCell _ _ => false end.

(** The camera of the byte region, as a unital camera. *)
Definition memUR : ucmra :=
  prodUR (gmap_viewUR loc (agreeR (leibnizO bval))) (gmapUR positive cell_aR).

Definition mel_elem (x: mel) : memUR :=
  match x with
  | MByte k v => (gmap_view_frag (V:=agreeR (leibnizO bval)) k (DfracOwn 1) (to_agree v), ε)
  | MCell g k => (ε, {[g := ◯ (Excl' (GmbHere k : leibnizO (gmb_sstate loc FValue)))]})
  end.

Definition mel_op (xs: list mel) : memUR := [^op list] x ∈ xs, mel_elem x.

Section mel_incl.
  Implicit Types (xs ys: list mel).

  Local Definition mel_bfrag (x: mel) : gmap loc (prodR dfracR (agreeR (leibnizO bval))) :=
    match x with MByte k v => {[k := (DfracOwn 1, to_agree v)]} | MCell _ _ => ε end.

  Local Lemma mel_op_1 xs : (mel_op xs).1 ≡ ◯V ([^op list] x ∈ xs, mel_bfrag x).
  Proof.
    induction xs as [|x xs IH]; [done|]. rewrite /mel_op big_opL_cons /= -/(mel_op xs).
    rewrite IH view_frag_op. f_equiv. by destruct x.
  Qed.

  Local Definition mel_bkeys xs : list loc :=
    omap (λ x, match x with MByte k _ => Some k | MCell _ _ => None end) xs.
  Local Definition mel_ckeys xs : list positive :=
    omap (λ x, match x with MByte _ _ => None | MCell g _ => Some g end) xs.

  Local Lemma elem_of_mel_bkeys xs k : k ∈ mel_bkeys xs ↔ ∃ v, MByte k v ∈ xs.
  Proof.
    rewrite /mel_bkeys elem_of_list_omap. split.
    - intros ([k' v|] & Hx & [= ->]). by exists v.
    - intros [v Hv]. by exists (MByte k v).
  Qed.

  Local Lemma elem_of_mel_ckeys xs g : g ∈ mel_ckeys xs ↔ ∃ k, MCell g k ∈ xs.
  Proof.
    rewrite /mel_ckeys elem_of_list_omap. split.
    - intros ([|g' k] & Hx & [= ->]). by exists k.
    - intros [k Hk]. by exists (MCell g k).
  Qed.

  Local Lemma mel_bfrag_Some xs k e :
    ([^op list] x ∈ xs, mel_bfrag x) !! k = Some e → ∃ v, MByte k v ∈ xs.
  Proof.
    induction xs as [|x xs IH]; [done|]. rewrite big_opL_cons lookup_op.
    destruct x as [k' v|]; simpl.
    - destruct (decide (k' = k)) as [->|Hne]; [intros _; exists v; by left|].
      rewrite lookup_singleton_ne // left_id. intros (v' & ?)%IH. exists v'. by right.
    - rewrite left_id. intros (v' & ?)%IH. exists v'. by right.
  Qed.

  Local Lemma mel_bfrag_None xs k :
    (∀ v, MByte k v ∉ xs) → ([^op list] x ∈ xs, mel_bfrag x) !! k = None.
  Proof.
    intros Hk. destruct (_ !! k) eqn:He; [|done].
    destruct (mel_bfrag_Some _ _ _ He) as [v Hv]. by destruct (Hk v).
  Qed.

  Local Lemma mel_cells_Some xs g e : (mel_op xs).2 !! g = Some e → ∃ k, MCell g k ∈ xs.
  Proof.
    induction xs as [|x xs IH]; [done|]. rewrite /mel_op big_opL_cons /= lookup_op -/(mel_op xs).
    destruct x as [|g' k]; simpl.
    - rewrite left_id. intros (k' & ?)%IH. exists k'. by right.
    - destruct (decide (g' = g)) as [->|Hne]; [intros _; exists k; by left|].
      rewrite lookup_singleton_ne // left_id. intros (k' & ?)%IH. exists k'. by right.
  Qed.

  Local Lemma mel_cells_None xs g :
    (∀ k, MCell g k ∉ xs) → (mel_op xs).2 !! g = None.
  Proof.
    intros Hg. destruct (_ !! g) eqn:He; [|done].
    destruct (mel_cells_Some _ _ _ He) as [k Hk]. by destruct (Hg k).
  Qed.

  Local Lemma mel_op_elem_included xs x : x ∈ xs → mel_elem x ≼ mel_op xs.
  Proof.
    intros (xs1 & xs2 & ->)%elem_of_list_split. rewrite /mel_op big_opL_app big_opL_cons.
    etrans; [apply cmra_included_l|]. apply cmra_included_r.
  Qed.

  Local Lemma view_frag_included_any {A B} (rel: view_rel A B) (b: B) (z: view rel) :
    ◯V b ≼ z ↔ b ≼ view_frag_proj z.
  Proof.
    split.
    - intros [c Hc]. exists (view_frag_proj c). by rewrite Hc.
    - intros [c Hc]. exists (View (view_auth_proj z) c). destruct z as [za zf].
      split; simpl; [by rewrite left_id|done].
  Qed.

  Local Lemma excl_auth_frag_included_agree (a b: gmb_sstate loc FValue)
      (e: excl_authR (leibnizO (gmb_sstate loc FValue))) :
    ✓ e → ◯ (Excl' (a : leibnizO _)) ≼ e → ◯ (Excl' (b : leibnizO _)) ≼ e → a = b.
  Proof.
    intros He Ha Hb. destruct e as [ea ef].
    apply view_frag_included_any in Ha, Hb. simpl in Ha, Hb.
    have Hf : ✓ ef.
    { apply cmra_valid_validN=> n. hnf in He. destruct ea as [[dq ag]|]; simpl in He.
      - destruct He as [_ He]. destruct (He n) as (a' & _ & Hle & Hv).
        by eapply cmra_validN_includedN.
      - destruct (He n) as (a' & Hle & Hv). by eapply cmra_validN_includedN. }
    destruct Ha as [ca Ha], Hb as [cb Hb]. rewrite Ha in Hf.
    destruct ca as [ca|]; [by apply exclusive_l in Hf|].
    rewrite right_id in Ha. rewrite Ha in Hb.
    destruct cb as [cb|]; [rewrite Hb in Hf; by apply exclusive_l in Hf|].
    rewrite right_id in Hb. by apply (inj Some), (inj Excl) in Hb.
  Qed.

  (** Two compositions of elements at disjoint locations (only elements of the same component
      need to be apart), both included in a valid element: so is their composition. *)
  Lemma mel_op_incl xs ys (z: memUR) :
    (∀ x y, x ∈ xs → y ∈ ys → mel_isb x = mel_isb y → mel_loc x ≠ mel_loc y) →
    ✓ z → mel_op xs ≼ z → mel_op ys ≼ z → mel_op xs ⋅ mel_op ys ≼ z.
  Proof.
    intros Hd Hz Hx Hy. apply prod_included in Hx as [Hx1 Hx2], Hy as [Hy1 Hy2].
    apply prod_included. split.
    - rewrite /= !mel_op_1 -view_frag_op. rewrite !mel_op_1 in Hx1 Hy1.
      apply view_frag_included_any in Hx1, Hy1. apply view_frag_included_any.
      apply lookup_included=> k. rewrite lookup_op.
      apply lookup_included with (i:=k) in Hx1, Hy1.
      destruct (decide (k ∈ mel_bkeys xs)) as [[v Hv]%elem_of_mel_bkeys|Hn].
      + rewrite (mel_bfrag_None ys k); [by rewrite right_id|].
        intros v' Hv'. by apply (Hd _ _ Hv Hv').
      + rewrite (mel_bfrag_None xs k); [by rewrite left_id|].
        intros v Hv. apply Hn, elem_of_mel_bkeys. by exists v.
    - apply lookup_included=> g. simpl. rewrite lookup_op.
      apply lookup_included with (i:=g) in Hx2, Hy2.
      destruct (decide (g ∈ mel_ckeys xs)) as [[k1 Hk1]%elem_of_mel_ckeys|Hn1];
        [|rewrite (mel_cells_None xs g); [by rewrite left_id|];
          intros k Hk; apply Hn1, elem_of_mel_ckeys; by exists k].
      destruct (decide (g ∈ mel_ckeys ys)) as [[k2 Hk2]%elem_of_mel_ckeys|Hn2];
        [|rewrite (mel_cells_None ys g); [by rewrite right_id|];
          intros k Hk; apply Hn2, elem_of_mel_ckeys; by exists k].
      exfalso. apply (Hd _ _ Hk1 Hk2); [done|]. simpl.
      have H1 := mel_op_elem_included _ _ Hk1. have H2 := mel_op_elem_included _ _ Hk2.
      apply prod_included in H1 as [_ H1], H2 as [_ H2]. simpl in H1, H2.
      apply lookup_included with (i:=g) in H1, H2. rewrite lookup_singleton in H1. rewrite lookup_singleton in H2.
      have Hzg : ✓ (z.2 !! g) by apply Hz.
      destruct (z.2 !! g) as [e|] eqn:He; rewrite He in Hx2 Hy2.
      + have Ha : Some (◯ (Excl' (GmbHere k1 : leibnizO _))) ≼ Some e by etrans; [exact H1|exact Hx2].
        have Hb : Some (◯ (Excl' (GmbHere k2 : leibnizO _))) ≼ Some e by etrans; [exact H2|exact Hy2].
        apply Some_included_total in Ha, Hb.
        by injection (excl_auth_frag_included_agree _ _ e Hzg Ha Hb).
      + apply (cmra_included_trans _ _ _ H1) in Hx2.
        by apply option_included in Hx2 as [?|(? & ? & ? & ? & ?)].
  Qed.
  (** Two plain bytes at the same location, both included in a valid element, agree. *)
  Lemma mel_byte_included_agree k v v' (z: memUR) :
    ✓ z → mel_elem (MByte k v) ≼ z → mel_elem (MByte k v') ≼ z → v = v'.
  Proof.
    intros Hz Hx Hy. apply prod_included in Hx as [Hx _], Hy as [Hy _]. simpl in Hx, Hy.
    destruct z as [[za zf] zc]. destruct Hz as [Hz _]. simpl in Hx, Hy, Hz.
    rewrite /gmap_view_frag in Hx, Hy.
    apply (view_frag_included_any _ _ (View za zf)) in Hx, Hy. simpl in Hx, Hy.
    have Hf : ✓ zf.
    { have Hi : ◯V zf ≼ View (rel:=gmap_view.gmap_view_rel loc (agreeR (leibnizO bval))) za zf
        by apply view_frag_included_any.
      have Hv := cmra_valid_included _ _ Hz Hi.
      apply cmra_valid_validN=> n. apply view_frag_valid in Hv. destruct (Hv n) as [a Ha].
      by eapply view_rel_validN. }
    apply singleton_included_l in Hx as (c & Hc & Hxc), Hy as (c' & Hc' & Hyc).
    rewrite Hc in Hc'. apply (inj Some) in Hc'.
    have Hcv : ✓ c. { specialize (Hf k). rewrite Hc in Hf. done. }
    apply Some_included_exclusive in Hxc; [|apply _|done].
    rewrite -Hc' in Hyc. apply Some_included_exclusive in Hyc; [|apply _|done].
    rewrite -Hxc in Hyc. destruct Hyc as [_ Hag]. simpl in Hag.
    by apply (inj to_agree) in Hag.
  Qed.
End mel_incl.

Lemma Forall_concat_fmap {A B} (P: B → Prop) (f: A → list B) (xs: list A) :
  (∀ j x, xs !! j = Some x → Forall P (f x)) → Forall P (concat (f <$> xs)).
Proof.
  induction xs as [|x xs IH]; intros Hf; [constructor|]. simpl. apply Forall_app.
  split; [by apply (Hf 0%nat)|]. apply IH. intros j y Hj. by apply (Hf (S j)).
Qed.

Lemma Forall_mshift (P: nat * positive * mty → Prop) o cl :
  Forall (λ c, P ((o + c.1.1)%nat, c.1.2, c.2)) cl → Forall P (mshift o cl).
Proof. intros H. rewrite /mshift Forall_fmap. done. Qed.

(** The cells of a value of nonzero size lie within its bytes. *)
Lemma frepr_mcells_bound R m fbs fv :
  reg_wf R → frepr R m fbs fv →
  Forall (λ c, mty_size c.2 ≠ 0%nat → (c.1.1 + mty_size c.2 ≤ length fbs)%nat) (mcells m fv).
Proof.
  intros HR. induction 1 as [m g cs Hg|m bs v Hdec|fs sz al fbs fvs Hlen Hlenf Hfs IH Hpad
    |vars d sz al fbs t vm o tg w Hlen Hd Ht0 Hvm Hw IH Hpad Hrd
    |fs chs sz al fbs ces ufs Hlen Hnd Hufs Hdisj Hce Hfs IH Hpad].
  - simpl. apply Forall_singleton. intros _. rewrite length_fmap /=. by rewrite (reg_wf_length _ _ _ _ HR Hg).
  - rewrite mcells_lift. constructor.
  - rewrite mcells_tuple. apply Forall_concat_imap. intros k fvk Hk.
    destruct (fs !! k) as [[o fm]|] eqn:Hf; [|constructor].
    apply Forall_mshift. eapply Forall_impl; [exact (IH k (o, fm) fvk Hf Hk)|].
    intros c Hc Hs. specialize (Hc Hs). simpl in Hc.
    rewrite /list_slice length_take length_drop in Hc. simpl in Hs |- *. lia.
  - rewrite mcells_enum Hvm. apply Forall_mshift. eapply Forall_impl; [exact IH|].
    intros c Hc Hs. specialize (Hc Hs). rewrite /list_slice length_take length_drop in Hc. simpl in Hs |- *. lia.
  - rewrite mcells_union. apply Forall_concat_fmap. intros j e Hj.
    destruct (Forall2_lookup_l _ _ _ _ _ Hufs Hj) as ([o fm] & Hf & Hef). rewrite Hef.
    apply Forall_mshift. eapply Forall_impl; [exact (IH j e (o, fm) Hj Hf)|].
    intros c Hc Hs. specialize (Hc Hs). simpl in Hc.
    rewrite /list_slice length_take length_drop in Hc. simpl in Hs |- *. lia.
Qed.

(** ** Ownership of elements, and their footprints *)

Section mown.
  Context `{!typeG Σ}.
  Implicit Types (xs ys: list mel) (P Q: iProp Σ) (D: loc → Prop).

  Definition mown xs : iProp Σ := [∗ list] x ∈ xs, own heap_bytes_name (mel_elem x).

  Lemma mown_app xs ys : mown (xs ++ ys) ⊣⊢ mown xs ∗ mown ys.
  Proof. apply big_sepL_app. Qed.

  Lemma mown_point xs : point_prop (mown xs).
  Proof.
    induction xs as [|x xs IH]; [apply point_prop_True|].
    apply point_prop_sep; [apply point_prop_own|done].
  Qed.

  (** The conjunction of elements at disjoint locations (only elements of the same component
      need to be apart) is their separating conjunction. *)
  Lemma mown_and xs ys :
    (∀ x y, x ∈ xs → y ∈ ys → mel_isb x = mel_isb y → mel_loc x ≠ mel_loc y) →
    mown xs ∧ mown ys ⊢ mown xs ∗ mown ys.
  Proof.
    intros Hd. destruct xs as [|x xs].
    { iIntros "H". iSplitR; [by rewrite /mown|]. by iDestruct "H" as "[_ $]". }
    destruct ys as [|y ys].
    { iIntros "H". iSplitL; [|by rewrite /mown]. by iDestruct "H" as "[$ _]". }
    rewrite /mown -!(big_opL_own _ (λ _ x, mel_elem x)) //.
    iIntros "H".
    iDestruct (and_own_discrete_ucmra_specific _ _ _ (mel_op (x :: xs) ⋅ mel_op (y :: ys))
      with "H") as "H".
    { intros w Hw H1 H2. by apply mel_op_incl. }
    by rewrite own_op.
  Qed.

  (** [P] is an element at the locations [D] ([mown]), with persistent facts. *)
  Definition mfp P D : Prop :=
    ∃ xs Q, Persistent Q ∧ (P ⊣⊢ mown xs ∗ Q) ∧ (P ⊢ ⌜∀ x, x ∈ xs → D (mel_loc x)⌝).

  Lemma mfp_proper P P' D : (P ⊣⊢ P') → mfp P D → mfp P' D.
  Proof.
    intros HP (xs & Q & ? & HQ & HD). exists xs, Q. split; [done|]. rewrite -HP. done.
  Qed.

  Lemma mfp_mono P D D' : (P ⊢ ⌜∀ k, D k → D' k⌝) → mfp P D → mfp P D'.
  Proof.
    intros HDD (xs & Q & ? & HQ & HD). exists xs, Q. do 2 (split; [done|]).
    iIntros "P". iDestruct (HDD with "P") as %H1. iDestruct (HD with "P") as %H2.
    iPureIntro. naive_solver.
  Qed.

  Lemma mfp_pers P D : Persistent P → mfp P D.
  Proof.
    intros ?. exists [], P. split; [done|]. split; [by rewrite /mown big_sepL_nil left_id|].
    iIntros "_ %x %Hx". by apply not_elem_of_nil in Hx.
  Qed.

  Lemma mfp_sep P P' D D' :
    mfp P D → mfp P' D' → mfp (P ∗ P') (λ k, D k ∨ D' k).
  Proof.
    intros (xs & Q & ? & HQ & HD) (ys & Q' & ? & HQ' & HD').
    exists (xs ++ ys), (Q ∗ Q')%I. split; [apply _|]. split.
    - rewrite HQ HQ' mown_app. iSplit; iIntros "[[$ $] [$ $]]".
    - iIntros "[P P']". iDestruct (HD with "P") as %H1. iDestruct (HD' with "P'") as %H2.
      iPureIntro. intros x [Hx|Hx]%elem_of_app; [left; by apply H1|right; by apply H2].
  Qed.

  Lemma mfp_point P D : mfp P D → point_prop P.
  Proof.
    intros (xs & Q & ? & HQ & _). eapply point_prop_proper; [exact HQ|].
    apply point_prop_sep; [apply mown_point|by apply point_prop_of_pers].
  Qed.

  (** The conjunction of two such propositions at disjoint locations is their separating
      conjunction. *)
  Lemma mfp_and P P' D D' :
    mfp P D → mfp P' D' → (∀ k, D k → D' k → False) → P ∧ P' ⊢ P ∗ P'.
  Proof.
    intros (xs & Q & ? & HQ & HD) (ys & Q' & ? & HQ' & HD') Hdisj.
    iIntros "H".
    iAssert (⌜∀ x, x ∈ xs → D (mel_loc x)⌝)%I as %H1.
    { iDestruct "H" as "[P _]". by iApply HD. }
    iAssert (⌜∀ x, x ∈ ys → D' (mel_loc x)⌝)%I as %H2.
    { iDestruct "H" as "[_ P']". by iApply HD'. }
    rewrite HQ HQ'.
    iAssert Q as "#Q". { by iDestruct "H" as "[[_ Q] _]". }
    iAssert Q' as "#Q'". { by iDestruct "H" as "[_ [_ Q']]". }
    iAssert (mown xs ∧ mown ys)%I with "[H]" as "H".
    { iSplit; [by iDestruct "H" as "[[$ _] _]"|by iDestruct "H" as "[_ [$ _]]"]. }
    iDestruct (mown_and with "H") as "[$ $]"; [|by iFrame "Q Q'"].
    intros x y Hx Hy _ Heq. apply (Hdisj (mel_loc x)); [by apply H1|]. rewrite Heq. by apply H2.
  Qed.

  (** Guards of such propositions at disjoint locations combine. *)
  Lemma guards_mfp_sep (G P P': iProp Σ) F n D D' :
    mfp P D → mfp P' D' → (∀ k, D k → D' k → False) →
    (G &&{F; n}&&> P) -∗ (G &&{F; n}&&> P') -∗ (G &&{F; n}&&> P ∗ P').
  Proof.
    intros HP HP' Hd. apply guards_and_point; [apply (mfp_point _ _ (mfp_sep _ _ _ _ HP HP'))|].
    by apply (mfp_and _ _ D D').
  Qed.

  Lemma mfp_big_sepL {A} (Φ: nat → A → iProp Σ) (D: nat → A → loc → Prop) (l: list A) :
    (∀ i x, l !! i = Some x → mfp (Φ i x) (D i x)) →
    mfp ([∗ list] i ↦ x ∈ l, Φ i x) (λ k, ∃ i x, l !! i = Some x ∧ D i x k).
  Proof.
    revert Φ D. induction l as [|x l IH]; intros Φ D HΦ.
    - apply mfp_pers. apply _.
    - eapply mfp_proper; [by rewrite big_sepL_cons|]. eapply mfp_mono; [|apply mfp_sep; [apply (HΦ 0%nat x)|apply IH]];
        [|done|intros i y Hy; by apply (HΦ (S i))].
      iIntros "_ !%". intros k [Hk|(i & y & Hy & Hk)]; [by exists 0%nat, x|by exists (S i), y].
  Qed.
End mown.

(** ** Footprints of the plain bytes, the cells and the frozen bytes *)

Section footprints.
  Context `{!typeG Σ}.
  Implicit Types (l: loc) (D: loc → Prop).

  (** The locations [l], ..., [l +ₗ (n - 1)]. *)
  Definition lrange l (n: nat) (k: loc) : Prop := ∃ i, (i < n)%nat ∧ k = l +ₗ i.

  Lemma lrange_disj l (o1 n1 o2 n2: nat) :
    (o1 + n1 ≤ o2 ∨ o2 + n2 ≤ o1)%nat →
    ∀ k, lrange (l +ₗ o1) n1 k → lrange (l +ₗ o2) n2 k → False.
  Proof.
    intros Ho k (i & Hi & ->) (j & Hj & Heq). rewrite !shift_loc_assoc_nat in Heq.
    destruct l as [b z]. rewrite /shift_loc /= in Heq. injection Heq. lia.
  Qed.

  Lemma mfp_mapsto1 l b : mfp (l ↦b [b]) (λ k, k = l).
  Proof.
    exists [MByte l (RSt 0, b)], True%I. split; [apply _|]. split.
    - rewrite /mown big_sepL_singleton right_id heap_mapsto_bytes_st_vec /heap_mapsto_st_vec
        big_sepL_singleton shift_loc_0 /heap_mapsto_st. done.
    - iIntros "_ %x %Hx". by apply elem_of_list_singleton in Hx as ->.
  Qed.

  Lemma mfp_gfbytes l fbs : mfp (gfbytes l fbs) (lrange l (length fbs)).
  Proof.
    eapply mfp_mono; [|apply (mfp_big_sepL _ (λ i _ k, k = l +ₗ i))].
    - iIntros "_ !%". intros k (i & fb & Hi & ->). exists i. split; [|done].
      by eapply lookup_lt_Some.
    - intros i [g|b] _; [by apply mfp_pers; apply _|]. apply mfp_mapsto1.
  Qed.

  Lemma gmb_a_cell_own γ (k: loc) :
    gmb_a (S:=loc) (T:=FValue) γ k ⊣⊢ own heap_bytes_name (mel_elem (MCell (gmb_a_name γ) k)).
  Proof. rewrite /gmb_a /guarded_bor.xa_frag. done. Qed.

  (** The move right of a cell is the element at the key of its id. *)
  Lemma mfp_gcell_at l c : mfp (gcell_at l c) (λ k, k = l +ₗ c.1.1).
  Proof.
    exists [MCell c.1.2 (l +ₗ c.1.1)], (∃ γ, gcell_reg c.1.2 γ c.2)%I. split; [apply _|]. split.
    - rewrite /gcell_at /mown big_sepL_singleton. iSplit.
      + iIntros "(%γ & #R & A)". iDestruct (gcell_reg_key with "R") as %<-.
        rewrite gmb_a_cell_own. iFrame "A". by iExists γ.
      + iIntros "[A (%γ & #R)]". iDestruct (gcell_reg_key with "R") as %Hk.
        iExists γ. iFrame "R". by rewrite gmb_a_cell_own Hk.
    - iIntros "_ %x %Hx". by apply elem_of_list_singleton in Hx as ->.
  Qed.

  Lemma mfp_gcells l m fv :
    mfp (gcells l m fv) (λ k, ∃ c : nat * positive * mty, c ∈ mcells m fv ∧ k = l +ₗ c.1.1).
  Proof.
    eapply mfp_proper; [symmetry; apply gcells_mcells|].
    eapply mfp_mono; [|apply (mfp_big_sepL (λ _ c, gcell_at l c) (λ _ (c : nat * positive * mty) k, k = l +ₗ c.1.1))].
    - iIntros "_ !%". intros k (i & c & Hi & ->). exists c. split; [|done].
      by eapply elem_of_list_lookup_2.
    - intros i c _. apply mfp_gcell_at.
  Qed.

  (** The frozen bytes of a value whose cells have nonzero sizes are at its locations. *)
  Lemma mfp_bytes_frz {𝔄} (ty: type 𝔄) l x fbs :
    (∀ fv, ty.(ty_fval) x = Some fv → Forall (λ c, mty_size c.2 ≠ 0%nat) (mcells (ty_mty ty) fv)) →
    mfp (bytes_frz ty l x fbs) (lrange l (ty_bsize ty)).
  Proof.
    intros Hnz. destruct (ty.(ty_fval) x) as [fv|] eqn:Hfv; last first.
    { apply (mfp_proper False%I); [|apply mfp_pers; apply _].
      rewrite /bytes_frz. iSplit; [by iIntros "[]"|]. iIntros "[_ (%R & %fv & _ & (_ & _ & %Hf) & _)]".
      by rewrite Hfv in Hf. }
    eapply mfp_proper.
    { symmetry. trans ((gfbytes l fbs ∗ gcells l (ty_mty ty) fv) ∗
        ⌜loc_aligned l (ty_align ty) ∧ ∃ R, ty_fbytes R ty x fbs ∧ reg_wf R⌝)%I; [|done].
      rewrite /bytes_frz. iSplit.
      - iIntros "[%Hal (%R & %fv' & F & (%Hfb & %HR & %Hfv') & C)]". rewrite Hfv in Hfv'.
        injection Hfv' as <-. iFrame. iPureIntro. split; [done|]. by exists R.
      - iIntros "[[F C] [%Hal (%R & %Hfb & %HR)]]". iSplit; [done|]. iExists R, fv. by iFrame. }
    eapply mfp_mono;
      [|apply mfp_sep; [apply mfp_sep; [apply mfp_gfbytes|apply mfp_gcells]|apply (mfp_pers _ (λ _, False)); apply _]].
    iIntros "[_ [%Hal (%R & %Hfb & %HR)]] !%".
    destruct Hfb as [Hlen (fv' & Hfv' & Hrep)]. rewrite Hfv in Hfv'. injection Hfv' as <-.
    have Hb := frepr_mcells_bound _ _ _ _ HR Hrep. have Hz := Hnz fv eq_refl.
    intros k [[Hk|(c & Hc & ->)]|[]].
    - by rewrite -Hlen.
    - exists c.1.1. split; [|done]. rewrite -Hlen.
      have Hzc := proj1 (Forall_forall _ _) Hz c Hc. have Hbc := proj1 (Forall_forall _ _) Hb c Hc.
      specialize (Hbc Hzc). lia.
  Qed.

  Lemma mfp_bytes_frz_syn {𝔄} (ty: type 𝔄) l x fbs :
    syn_nozcell 𝔄 → mfp (bytes_frz ty l x fbs) (lrange l (syn_bsize 𝔄)).
  Proof.
    intros Hnz. rewrite -(ty_bsize_eq ty). apply mfp_bytes_frz. intros fv Hfv.
    rewrite -ty_mty_eq. apply (syn_nozcell_mcells _ Hnz x). by rewrite (ty_fval_eq ty).
  Qed.

  (** *** Elements of one component

      The plain bytes are elements of the byte map only, the move rights of the cells elements
      of the cells only. Two elements of different components combine whatever their
      locations, so the plain bytes and the move rights of the cells of a value combine with
      no condition on zero-sized cells ([guards_bytes_frz_b]). *)

  (** [P] is an element of one component ([b = true]: the byte map, [b = false]: the cells),
      with persistent facts. *)
  Definition mfpk (P: iProp Σ) (b: bool) : Prop :=
    ∃ xs Q, Persistent Q ∧ (P ⊣⊢ mown xs ∗ Q) ∧ Forall (λ x, mel_isb x = b) xs.

  Lemma mfpk_proper P P' b : (P ⊣⊢ P') → mfpk P b → mfpk P' b.
  Proof. intros HP (xs & Q & ? & HQ & Hb). exists xs, Q. rewrite -HP. done. Qed.

  Lemma mfpk_pers P b : Persistent P → mfpk P b.
  Proof.
    intros ?. exists [], P. split; [done|]. split; [by rewrite /mown big_sepL_nil left_id|].
    constructor.
  Qed.

  Lemma mfpk_sep P P' b : mfpk P b → mfpk P' b → mfpk (P ∗ P') b.
  Proof.
    intros (xs & Q & ? & HQ & Hb) (ys & Q' & ? & HQ' & Hb').
    exists (xs ++ ys), (Q ∗ Q')%I. split; [apply _|]. split; [|by apply Forall_app].
    rewrite HQ HQ' mown_app. iSplit; iIntros "[[$ $] [$ $]]".
  Qed.

  Lemma mfpk_big_sepL {A} (Φ: nat → A → iProp Σ) b (xl: list A) :
    (∀ i x, xl !! i = Some x → mfpk (Φ i x) b) → mfpk ([∗ list] i ↦ x ∈ xl, Φ i x) b.
  Proof.
    revert Φ. induction xl as [|x xl IH]; intros Φ HΦ; [apply mfpk_pers; apply _|].
    eapply mfpk_proper; [by rewrite big_sepL_cons|].
    apply mfpk_sep; [by apply (HΦ 0%nat x)|]. apply IH. intros i y Hy. by apply (HΦ (S i)).
  Qed.

  Lemma mfpk_point P b : mfpk P b → point_prop P.
  Proof.
    intros (xs & Q & ? & HQ & _). eapply point_prop_proper; [exact HQ|].
    apply point_prop_sep; [apply mown_point|by apply point_prop_of_pers].
  Qed.

  (** The conjunction of elements of the two components is their separating conjunction. *)
  Lemma mfpk_and P P' : mfpk P true → mfpk P' false → P ∧ P' ⊢ P ∗ P'.
  Proof.
    intros (xs & Q & ? & HQ & Hb) (ys & Q' & ? & HQ' & Hb'). rewrite HQ HQ'.
    iIntros "H".
    iAssert Q as "#Q". { by iDestruct "H" as "[[_ Q] _]". }
    iAssert Q' as "#Q'". { by iDestruct "H" as "[_ [_ Q']]". }
    iAssert (mown xs ∧ mown ys)%I with "[H]" as "H".
    { iSplit; [by iDestruct "H" as "[[$ _] _]"|by iDestruct "H" as "[_ [$ _]]"]. }
    iDestruct (mown_and with "H") as "[$ $]"; [|by iFrame "Q Q'"].
    intros x y Hx Hy Heq. rewrite (proj1 (Forall_forall _ _) Hb x Hx)
      (proj1 (Forall_forall _ _) Hb' y Hy) in Heq. done.
  Qed.

  (** Guards of elements of the two components combine. *)
  Lemma guards_mfpk_sep (G P P': iProp Σ) F n :
    mfpk P true → mfpk P' false →
    (G &&{F; n}&&> P) -∗ (G &&{F; n}&&> P') -∗ (G &&{F; n}&&> P ∗ P').
  Proof.
    intros HP HP'. apply guards_and_point; [|by apply mfpk_and].
    apply point_prop_sep; [by apply (mfpk_point _ true)|by apply (mfpk_point _ false)].
  Qed.

  Lemma mfpk_gfbytes l fbs : mfpk (gfbytes l fbs) true.
  Proof.
    apply mfpk_big_sepL. intros i [g|b] _; [by apply mfpk_pers; apply _|].
    exists [MByte (l +ₗ i) (RSt 0, b)], True%I. split; [apply _|]. split; [|by repeat constructor].
    rewrite /gfb /mown big_sepL_singleton right_id heap_mapsto_bytes_st_vec /heap_mapsto_st_vec
      big_sepL_singleton shift_loc_0 /heap_mapsto_st. done.
  Qed.

  (** Two points-to of a byte at the same location, in a conjunction, agree. *)
  Lemma mapsto1_and_agree l b b' : l ↦b [b] ∧ l ↦b [b'] ⊢ ⌜b = b'⌝.
  Proof.
    rewrite !heap_mapsto_bytes_st_vec /heap_mapsto_st_vec !big_sepL_singleton shift_loc_0
      /heap_mapsto_st.
    iIntros "H". iDestruct (and_own_discrete_ucmra with "H") as (z) "[Z [%Ha %Hb]]".
    iDestruct (own_valid with "Z") as %Hz. iPureIntro.
    have [=] := mel_byte_included_agree l (RSt 0, b) (RSt 0, b') z Hz Ha Hb. done.
  Qed.

  (** The plain bytes of two byte lists at overlapping locations, in a conjunction, agree. *)
  Lemma gfbytes_and_agree l (o: nat) fbs fbs' :
    gfbytes l fbs ∧ gfbytes (l +ₗ o) fbs' ⊢
    ⌜∀ k b b', fbs !! (o + k)%nat = Some (inr b) → fbs' !! k = Some (inr b') → b = b'⌝.
  Proof.
    iIntros "H" (k b b' H1 H2). iApply (mapsto1_and_agree (l +ₗ (o + k)%nat)). iSplit.
    - iDestruct "H" as "[H _]". by iDestruct (big_sepL_lookup with "H") as "H"; [exact H1|].
    - iDestruct "H" as "[_ H]". iDestruct (big_sepL_lookup with "H") as "H"; [exact H2|].
      by rewrite shift_loc_assoc_nat.
  Qed.

  Lemma mfpk_gcells l m fv : mfpk (gcells l m fv) false.
  Proof.
    eapply mfpk_proper; [symmetry; apply gcells_mcells|].
    apply mfpk_big_sepL. intros i c _.
    exists [MCell c.1.2 (l +ₗ c.1.1)], (∃ γ, gcell_reg c.1.2 γ c.2)%I. split; [apply _|].
    split; [|by repeat constructor].
    rewrite /gcell_at /mown big_sepL_singleton. iSplit.
    - iIntros "(%γ & #R & A)". iDestruct (gcell_reg_key with "R") as %<-.
      rewrite gmb_a_cell_own. iFrame "A". by iExists γ.
    - iIntros "[A (%γ & #R)]". iDestruct (gcell_reg_key with "R") as %Hk.
      iExists γ. iFrame "R". by rewrite gmb_a_cell_own Hk.
  Qed.

  Lemma mfpk_bytes_frz_g {𝔄} (ty: type 𝔄) l x fbs : mfpk (bytes_frz_g ty l x fbs) false.
  Proof.
    destruct (ty.(ty_fval) x) as [fv|] eqn:Hfv; last first.
    { apply (mfpk_proper False%I); [|apply mfpk_pers; apply _].
      rewrite /bytes_frz_g. iSplit; [by iIntros "[]"|]. iIntros "[_ (%R & %fv & (_ & _ & %Hf) & _)]".
      by rewrite Hfv in Hf. }
    eapply mfpk_proper; [|apply mfpk_sep; [apply (mfpk_gcells l (ty_mty ty) fv)|
      apply (mfpk_pers (⌜loc_aligned l (ty_align ty) ∧ ∃ R, ty_fbytes R ty x fbs ∧ reg_wf R⌝)%I);
      apply _]].
    rewrite /bytes_frz_g. iSplit.
    - iIntros "[C [%Hal (%R & %Hfb & %HR)]]". iSplit; [done|]. iExists R, fv. by iFrame.
    - iIntros "[%Hal (%R & %fv' & (%Hfb & %HR & %Hfv') & C)]". rewrite Hfv in Hfv'.
      injection Hfv' as <-. iFrame. iPureIntro. split; [done|]. by exists R.
  Qed.

  (** A guard of the frozen bytes at a backend is one of the frozen bytes in memory: the
      references of the plain bytes guard the plain bytes ([bkfbytes_guard]), and the move
      rights of the cells are in the other component. *)
  Lemma guards_bytes_frz_b G F n bk {𝔄} (ty: type 𝔄) l x fbs :
    ↑bkN ⊆ F → bk_wf bk ⊢ (G &&{F; n}&&> bytes_frz_b bk ty l x fbs) -∗
      G &&{F; n}&&> bytes_frz ty l x fbs.
  Proof.
    iIntros (HF) "#W #G". rewrite bytes_frz_g_split.
    iApply (guards_mfpk_sep with "[] []"); [apply mfpk_gfbytes|apply mfpk_bytes_frz_g| |].
    - iApply (guards_transitive_left with "G"). rewrite bytes_frz_b_g.
      iApply (guards_transitive _ _ (bkfbytes bk l fbs)); [iApply guards_weaken_sep_l|].
      by iApply bkfbytes_guard.
    - iApply (guards_transitive_left with "G"). rewrite bytes_frz_b_g. iApply guards_weaken_sep_r.
  Qed.

  (** The padding of a struct is at the positions outside its fields. *)
  Lemma mfp_pad_own_at l fs sz bs :
    mfp (pad_own_at l fs sz bs) (λ k, ∃ i, (i < sz)%nat ∧ ¬ in_field fs i ∧ k = l +ₗ i).
  Proof.
    rewrite /pad_own_at. eapply mfp_mono;
      [|apply mfp_sep; [apply (mfp_pers _ (λ _, False)); apply _|apply (mfp_big_sepL _ (λ i _ k, ¬ in_field fs i ∧ k = l +ₗ i))]].
    - iIntros "[%Hl _] !%". intros k [[]|(i & b & Hi & Hn & ->)]. exists i.
      split; [|done]. rewrite -Hl. by eapply lookup_lt_Some.
    - intros i b _. destruct (decide (in_field fs i)) as [Hi|Hi]; [apply mfp_pers; apply _|].
      eapply mfp_mono; [|apply mfp_mapsto1]. iIntros "_ !%". by intros k ->.
  Qed.

  Lemma mfp_struct_vpad_at L 𝔄l pm l bs :
    mfp (struct_vpad_at L false 𝔄l pm l bs)
      (λ k, ∃ i, (i < struct_size L 𝔄l)%nat ∧ ¬ in_field (struct_fields L 𝔄l) i ∧ k = l +ₗ i).
  Proof.
    rewrite /struct_vpad_at. eapply mfp_mono; [|apply mfp_sep; [apply mfp_pad_own_at|apply (mfp_pers _ (λ _, False)); apply _]].
    iIntros "_ !%". by intros k [?|[]].
  Qed.

  Lemma mfp_fields_bytes_frz {𝔄l} l offs (tyl: typel 𝔄l) xs fbss :
    forallb syn_nozcell 𝔄l →
    mfp (fields_bytes_frz l offs tyl xs fbss)
      (λ k, ∃ j (o: nat) 𝔅, offs !! j = Some o ∧ 𝔄l !! j = Some 𝔅 ∧ lrange (l +ₗ o) (syn_bsize 𝔅) k).
  Proof.
    revert offs fbss. induction tyl as [|𝔄 𝔄l ty tyl IH]; intros offs fbss Hnz; simpl.
    { apply mfp_pers; apply _. }
    move: Hnz => /andb_True [H1 H2].
    destruct offs as [|o offs], fbss as [|fb fbss]; try (apply mfp_pers; apply _).
    eapply mfp_mono; [|apply mfp_sep; [by apply mfp_bytes_frz_syn|by apply IH]].
    iIntros "_ !%". intros k [Hk|(j & o' & 𝔅 & Hj & H𝔅 & Hk)].
    - by exists 0%nat, o, 𝔄.
    - by exists (S j), o', 𝔅.
  Qed.
End footprints.

(** ** Guards of the frozen bytes of a struct *)

Section struct_grd.
  Context `{!typeG Σ}.

  (** Guards of the frozen bytes of the fields of a struct, at the offsets [offs]. *)
  Fixpoint fields_frz_grd (G: iProp Σ) (F: coPset) (n: nat) {𝔄l} (l: loc) (offs: list nat)
      (tyl: typel 𝔄l) {struct tyl} : plist (~~) 𝔄l → iProp Σ :=
    match tyl in hlist _ 𝔄l return plist (~~) 𝔄l → iProp Σ with
    | +[] => λ _, True
    | ty +:: tyl' => λ xs,
        match offs with
        | o :: offs' => bytes_grd G F n ty (l +ₗ o) (phd xs) ∗
            fields_frz_grd G F n l offs' tyl' (ptl xs)
        | [] => False
        end
    end%I.

  Global Instance fields_frz_grd_persistent G F n {𝔄l} l offs (tyl: typel 𝔄l) xs :
    Persistent (fields_frz_grd G F n l offs tyl xs).
  Proof. revert offs xs. induction tyl; intros [|??] ?; apply _. Qed.

  (** Guards of the frozen bytes [fbss] of the fields (at given fancy bytes). *)
  Fixpoint fields_frz_xgrd (G: iProp Σ) (F: coPset) (n: nat) {𝔄l} (l: loc) (offs: list nat)
      (tyl: typel 𝔄l) {struct tyl} : plist (~~) 𝔄l → list (list fbyte) → iProp Σ :=
    match tyl in hlist _ 𝔄l return plist (~~) 𝔄l → list (list fbyte) → iProp Σ with
    | +[] => λ _ fbss, ⌜fbss = []⌝
    | ty +:: tyl' => λ xs fbss,
        match offs, fbss with
        | o :: offs', fb :: fbss' => bytes_xgrd G F n ty (l +ₗ o) (phd xs) fb ∗
            fields_frz_xgrd G F n l offs' tyl' (ptl xs) fbss'
        | _, _ => False
        end
    end%I.

  Global Instance fields_frz_xgrd_persistent G F n {𝔄l} l offs (tyl: typel 𝔄l) xs fbss :
    Persistent (fields_frz_xgrd G F n l offs tyl xs fbss).
  Proof. revert offs xs fbss. induction tyl; intros [|??] ? [|??]; apply _. Qed.

  Lemma fields_frz_grd_xgrd G F n {𝔄l} l offs (tyl: typel 𝔄l) xs :
    fields_frz_grd G F n l offs tyl xs ⊢ ∃ fbss, fields_frz_xgrd G F n l offs tyl xs fbss.
  Proof.
    revert offs. induction tyl as [|𝔄 𝔄l ty tyl IH]; intros offs; simpl; [iIntros "_"; by iExists []|].
    destruct offs as [|o offs]; [by iIntros "[]"|].
    iIntros "[[% (%fb & G)] Fs]". iDestruct (IH with "Fs") as (fbss) "Fs".
    iExists (fb :: fbss). by iFrame.
  Qed.

  Lemma fields_frz_xgrd_grd G F n {𝔄l} l offs (tyl: typel 𝔄l) xs fbss :
    fields_frz_xgrd G F n l offs tyl xs fbss ⊢ fields_frz_grd G F n l offs tyl xs.
  Proof.
    revert offs fbss. induction tyl as [|𝔄 𝔄l ty tyl IH]; intros offs fbss; simpl; [by iIntros|].
    destruct offs as [|o offs], fbss as [|fb fbss]; try by iIntros "[]".
    iIntros "[G Fs]". iSplitL "G"; [by iApply bytes_xgrd_grd|]. by iApply IH.
  Qed.

  (** Combining the exact guards of the fields. *)
  Lemma guards_fields_xfrz {𝔄l} G F n l offs (tyl: typel 𝔄l) xs fbss :
    forallb syn_nozcell 𝔄l → fields_disjoint (zip offs (syn_mty <$> 𝔄l)) →
    fields_frz_xgrd G F n l offs tyl xs fbss ⊢ G &&{F; n}&&> fields_bytes_frz l offs tyl xs fbss.
  Proof.
    revert offs fbss. induction tyl as [|𝔄 𝔄l ty tyl IH]; intros offs fbss Hnz Hd; simpl.
    { iIntros "->". iApply (guards_weaken_rhs_wand with "[]"); [iApply (guards_true _ G)|].
      iIntros "!> _". iSplit; [done|]. by iIntros. }
    move: Hnz => /andb_True [H1 H2]. destruct offs as [|o offs], fbss as [|fb fbss]; try by iIntros "[]".
    simpl in Hd. apply fields_disjoint_cons in Hd as [Hd0 Hd].
    iIntros "[[_ #G0] Fs]". iDestruct (IH with "Fs") as "#Gs"; [done|done|].
    iApply (guards_mfp_sep with "G0 Gs"); [by apply mfp_bytes_frz_syn|by apply mfp_fields_bytes_frz|].
    intros k Hk (j & o' & 𝔅 & Hj & H𝔅 & Hk').
    have Hz : zip offs (syn_mty <$> 𝔄l) !! j = Some (o', syn_mty 𝔅).
    { by rewrite lookup_zip_with Hj list_lookup_fmap H𝔅. }
    have Ho := Forall_lookup_1 _ _ _ _ Hd0 Hz. simpl in Ho.
    rewrite -(shift_loc_0 l) in Hk Hk'. rewrite !shift_loc_assoc in Hk Hk'.
    eapply (lrange_disj l o (syn_bsize 𝔄) o' (syn_bsize 𝔅)); [rewrite /syn_bsize; lia| |].
    - move: Hk. by rewrite Z.add_0_l.
    - move: Hk'. by rewrite Z.add_0_l.
  Qed.

  Lemma guards_False_elim (G P: iProp Σ) F n : (G &&{F; n}&&> False) ⊢ G &&{F; n}&&> P.
  Proof. iIntros "G". iApply (guards_weaken_rhs_wand with "G"). by iIntros "!> []". Qed.

  (** Splitting a guard of the frozen bytes of the fields. *)
  Lemma guards_fields_frz_split {𝔄l} G F n l offs (tyl: typel 𝔄l) xs fbss :
    length offs = length 𝔄l →
    (∀ j (o: nat) 𝔅, offs !! j = Some o → 𝔄l !! j = Some 𝔅 → ptr_valid_range (l +ₗ o) (syn_bsize 𝔅)) →
    (G &&{F; n}&&> fields_bytes_frz l offs tyl xs fbss) ⊢ fields_frz_grd G F n l offs tyl xs.
  Proof.
    revert offs fbss. induction tyl as [|𝔄 𝔄l ty tyl IH]; intros offs fbss Hlen Hv; simpl; [by iIntros|].
    destruct offs as [|o offs]; [done|]. simpl in Hlen.
    iIntros "#G". iSplit.
    - iSplit; [iPureIntro; rewrite ty_bsize_eq; by apply (Hv 0%nat)|].
      destruct fbss as [|fb fbss]; [iExists []; by iApply guards_False_elim|].
      iExists fb. iApply (guards_weaken_rhs_sep_l with "G").
    - destruct fbss as [|fb fbss].
      + iApply (IH _ offs []); [lia|intros j o' 𝔅 ??; by apply (Hv (S j))|]. by iApply guards_False_elim.
      + iApply (IH _ offs fbss); [lia|intros j o' 𝔅 ??; by apply (Hv (S j))|].
        iApply (guards_weaken_rhs_sep_r with "G").
  Qed.

  (** The fancy bytes of a struct, filled from those of its fields. *)
  Lemma struct_fill_out L 𝔄l (fbss: list (list fbyte)) (base: list fbyte) i :
    Forall2 (λ 𝔄 fbs, length fbs = syn_bsize 𝔄) 𝔄l fbss → ¬ in_field (struct_fields L 𝔄l) i →
    fill_fields (zip (struct_offs L 𝔄l) fbss) base !! i = base !! i.
  Proof.
    intros Hls Hi. apply lookup_fill_fields_out. intros k o e Hk.
    rewrite lookup_zip_with in Hk. destruct (struct_offs L 𝔄l !! k) as [o'|] eqn:Ho; [|done].
    destruct (fbss !! k) as [e'|] eqn:He; [|done]. simpl in Hk. injection Hk as <- <-.
    destruct (Forall2_lookup_r _ _ _ _ _ Hls He) as (𝔅 & H𝔅 & Hle).
    destruct (decide (o' ≤ i < o' + length e')%nat) as [Hin|]; [|lia]. exfalso. apply Hi.
    exists (o', syn_mty 𝔅). split; [|rewrite /syn_bsize in Hle; simpl; lia].
    apply elem_of_list_lookup_2 with k. by rewrite /struct_fields lookup_zip_with Ho list_lookup_fmap H𝔅.
  Qed.

  Lemma struct_fill_slice L 𝔄l (fbss: list (list fbyte)) (base: list fbyte) k o fb :
    Forall2 (λ 𝔄 fbs, length fbs = syn_bsize 𝔄) 𝔄l fbss → length base = struct_size L 𝔄l →
    struct_offs L 𝔄l !! k = Some o → fbss !! k = Some fb →
    list_slice o (length fb) (fill_fields (zip (struct_offs L 𝔄l) fbss) base) = fb.
  Proof.
    intros Hls Hb Ho Hfb.
    destruct (Forall2_lookup_r _ _ _ _ _ Hls Hfb) as (𝔅 & H𝔅 & Hle).
    have Hf : struct_fields L 𝔄l !! k = Some (o, syn_mty 𝔅).
    { by rewrite /struct_fields lookup_zip_with Ho list_lookup_fmap H𝔅. }
    apply (list_slice_fill_fields _ _ k).
    - by rewrite lookup_zip_with Ho Hfb.
    - intros k' o' e' Hk' He'. rewrite lookup_zip_with in He'.
      destruct (struct_offs L 𝔄l !! k') as [o2|] eqn:Ho2; [|done].
      destruct (fbss !! k') as [e2|] eqn:He2; [|done]. simpl in He'. injection He' as <- <-.
      destruct (Forall2_lookup_r _ _ _ _ _ Hls He2) as (𝔅' & H𝔅' & Hle').
      have Hf' : struct_fields L 𝔄l !! k' = Some (o2, syn_mty 𝔅').
      { by rewrite /struct_fields lookup_zip_with Ho2 list_lookup_fmap H𝔅'. }
      have := struct_fields_disjoint L 𝔄l k' k _ _ _ _ Hk' Hf' Hf.
      rewrite /syn_bsize in Hle Hle'. lia.
    - have := Forall_lookup_1 _ _ _ _ (struct_fields_bounds L 𝔄l) Hf.
      rewrite /syn_bsize in Hle. simpl. lia.
  Qed.

  Definition struct_fbss L 𝔄l (fbs: list fbyte) : list (list fbyte) :=
    (λ f, list_slice f.1 (mty_size f.2) fbs) <$> struct_fields L 𝔄l.

  Lemma struct_fbss_fill L 𝔄l (fbss: list (list fbyte)) (base: list fbyte) :
    Forall2 (λ 𝔄 fbs, length fbs = syn_bsize 𝔄) 𝔄l fbss → length base = struct_size L 𝔄l →
    struct_fbss L 𝔄l (fill_fields (zip (struct_offs L 𝔄l) fbss) base) = fbss.
  Proof.
    intros Hls Hb. apply list_eq=> k. rewrite /struct_fbss list_lookup_fmap.
    destruct (fbss !! k) as [fb|] eqn:Hfb.
    - destruct (Forall2_lookup_r _ _ _ _ _ Hls Hfb) as (𝔅 & H𝔅 & Hle).
      have Hk : (k < length 𝔄l)%nat by eapply lookup_lt_Some.
      rewrite /struct_fields lookup_zip_with struct_off_lookup // list_lookup_fmap H𝔅 /=.
      f_equal. rewrite -(struct_fill_slice L 𝔄l fbss base k (struct_off L 𝔄l k) fb) //;
        [|by apply struct_off_lookup]. rewrite Hle. done.
    - have Hk : (length 𝔄l ≤ k)%nat.
      { apply lookup_ge_None in Hfb. by rewrite (Forall2_length _ _ _ Hls). }
      rewrite lookup_ge_None_2 //. rewrite /struct_fields length_zip_with length_fmap
        length_struct_offs. lia.
  Qed.

  Lemma big_sepL_ext_lookup {A} (Φ Ψ: nat → A → iProp Σ) (l1 l2: list A) :
    length l1 = length l2 →
    (∀ i x y, l1 !! i = Some x → l2 !! i = Some y → Φ i x ⊣⊢ Ψ i y) →
    ([∗ list] i ↦ x ∈ l1, Φ i x) ⊣⊢ [∗ list] i ↦ y ∈ l2, Ψ i y.
  Proof.
    revert Φ Ψ l2. induction l1 as [|x l1 IH]; intros Φ Ψ [|y l2] Hl H; simplify_eq/=; [done|].
    f_equiv; [by apply (H 0%nat)|]. apply IH; [lia|].
    intros i. apply (H (S i)).
  Qed.

  (** The padding only depends on the bytes outside the fields. *)
  Lemma struct_vpad_at_agree L 𝔄l pm l bs bs' :
    length bs = length bs' → (∀ i, ¬ in_field (struct_fields L 𝔄l) i → bs !! i = bs' !! i) →
    struct_vpad_at L false 𝔄l pm l bs ⊣⊢ struct_vpad_at L false 𝔄l pm l bs'.
  Proof.
    intros Hl Hag. rewrite /struct_vpad_at /pad_own_at Hl. do 2 f_equiv.
    apply big_sepL_ext_lookup; [done|]. intros i b b' Hb Hb'.
    destruct (decide (in_field _ i)) as [|Hi]; [done|]. rewrite -Hag // Hb in Hb'.
    by injection Hb' as ->.
  Qed.

  Lemma struct_vpad_at_length L 𝔄l pm l bs :
    struct_vpad_at L false 𝔄l pm l bs -∗ ⌜length bs = struct_size L 𝔄l⌝.
  Proof. by iIntros "[[% _] _]". Qed.

  (** The guard of the frozen bytes of a struct gives guards of its fields and of its
      padding, ... *)
  Lemma bytes_grd_struct_l {𝔄l} G F n L (ty: type (structₛ L 𝔄l)) (tyl: typel 𝔄l) l xs :
    bytes_grd G F n ty l xs ⊢
      fields_frz_grd G F n l (struct_offs L 𝔄l) tyl xs ∗ ⌜ptr_valid_range l (struct_size L 𝔄l)⌝ ∗
      ∃ bs, G &&{F; n}&&> struct_vpad_at L false 𝔄l (syn_pmeta xs) l bs.
  Proof.
    iIntros "(%Hv & %fbs & #Gd)". rewrite ty_bsize_eq syn_bsize_struct in Hv.
    iSplitL.
    { iApply (guards_fields_frz_split _ _ _ _ _ _ _ (struct_fbss L 𝔄l fbs));
        [apply length_struct_offs| |].
      { intros j o 𝔅 Ho H𝔅. apply (ptr_valid_range_shift _ _ _ _ Hv).
        have Hf : struct_fields L 𝔄l !! j = Some (o, syn_mty 𝔅).
        { by rewrite /struct_fields lookup_zip_with Ho list_lookup_fmap H𝔅. }
        exact (Forall_lookup_1 _ _ _ _ (struct_fields_bounds L 𝔄l) Hf). }
      iApply (guards_weaken_rhs_wand with "Gd"). iIntros "!> B".
      rewrite (bytes_frz_struct L ty tyl). iDestruct "B" as (fbss bs ->) "[Fs Pd]".
      iDestruct (fields_bytes_frz_lengths with "Fs") as %Hls.
      iDestruct (struct_vpad_at_length with "Pd") as %Hlb.
      rewrite struct_fbss_fill //; [|by rewrite length_fmap].
      iFrame "Fs". iIntros "Fs". iExists fbss, bs. by iFrame. }
    iSplit; [done|]. iExists (fb_erase <$> fbs).
    iApply (guards_weaken_rhs_wand with "Gd"). iIntros "!> B".
    rewrite (bytes_frz_struct L ty tyl). iDestruct "B" as (fbss bs ->) "[Fs Pd]".
    iDestruct (fields_bytes_frz_lengths with "Fs") as %Hls.
    iDestruct (struct_vpad_at_length with "Pd") as %Hlb.
    have Hag : struct_vpad_at L false 𝔄l (syn_pmeta xs) l bs ⊣⊢ struct_vpad_at L false 𝔄l
      (syn_pmeta xs) l (fb_erase <$> fill_fields (zip (struct_offs L 𝔄l) fbss) (inr <$> bs)).
    { apply struct_vpad_at_agree.
      - by rewrite !length_fmap length_fill_fields length_fmap.
      - intros i Hi. rewrite list_lookup_fmap struct_fill_out // list_lookup_fmap.
        by destruct (bs !! i). }
    iSplitL "Pd"; [by iApply Hag|]. iIntros "Pd". iExists fbss, bs. iFrame "Fs".
    iSplit; [done|]. by iApply Hag.
  Qed.

  (** ... and back, for fields without zero-sized cells, at the frozen bytes of the fields and
      of the padding, ... *)
  Lemma bytes_xgrd_struct_r {𝔄l} G F n L (ty: type (structₛ L 𝔄l)) (tyl: typel 𝔄l) l
      (xs: ~~(structₛ L 𝔄l)) fbss bs :
    forallb syn_nozcell 𝔄l →
    fields_frz_xgrd G F n l (struct_offs L 𝔄l) tyl xs fbss -∗ ⌜ptr_valid_range l (struct_size L 𝔄l)⌝ -∗
      (G &&{F; n}&&> struct_vpad_at L false 𝔄l (syn_pmeta xs) l bs) -∗
      bytes_xgrd G F n ty l xs (fill_fields (zip (struct_offs L 𝔄l) fbss) (inr <$> bs)).
  Proof.
    iIntros (Hnz) "Fg %Hv #Pg".
    iDestruct (guards_fields_xfrz with "Fg") as "#Gf"; [done|apply struct_fields_disjoint|].
    iDestruct (guards_mfp_sep with "Gf Pg") as "#G2";
      [by apply mfp_fields_bytes_frz|apply mfp_struct_vpad_at|..].
    { intros k (j & o & 𝔅 & Ho & H𝔅 & i & Hi & ->) (i' & Hi' & Hn & Heq).
      apply Hn. exists (o, syn_mty 𝔅). split.
      - apply elem_of_list_lookup_2 with j.
        by rewrite /struct_fields lookup_zip_with Ho list_lookup_fmap H𝔅.
      - rewrite shift_loc_assoc_nat in Heq. destruct l as [b z].
        rewrite /shift_loc /= in Heq. injection Heq as Heq. rewrite /syn_bsize in Hi.
        simpl. lia. }
    rewrite /bytes_xgrd. iSplit; [by rewrite ty_bsize_eq syn_bsize_struct|].
    iApply (guards_weaken_rhs_wand with "G2"). iIntros "!> [Fs Pd]".
    iDestruct (fields_bytes_frz_lengths with "Fs") as %Hls.
    iDestruct (struct_vpad_at_length with "Pd") as %Hlb.
    iSplitL. { rewrite (bytes_frz_struct L ty tyl). iExists fbss, bs. by iFrame. }
    iIntros "B". rewrite (bytes_frz_struct L ty tyl). iDestruct "B" as (fbss' bs' Heq) "[Fs' Pd']".
    iDestruct (fields_bytes_frz_lengths with "Fs'") as %Hls'.
    iDestruct (struct_vpad_at_length with "Pd'") as %Hlb'.
    have Hf : fbss' = fbss.
    { rewrite -(struct_fbss_fill L 𝔄l fbss (inr <$> bs)) //; [|by rewrite length_fmap].
      rewrite Heq struct_fbss_fill //. by rewrite length_fmap. }
    subst fbss'. iFrame "Fs'".
    rewrite (struct_vpad_at_agree _ _ _ _ bs' bs); [done|lia|].
    intros i Hi.
    have : fill_fields (zip (struct_offs L 𝔄l) fbss) (inr <$> bs) !! i =
      fill_fields (zip (struct_offs L 𝔄l) fbss) (inr <$> bs') !! i by rewrite Heq.
    rewrite !struct_fill_out // !list_lookup_fmap.
    destruct (bs !! i), (bs' !! i); simpl; congruence.
  Qed.

  (** ... and at some frozen bytes, ... *)
  Lemma bytes_grd_struct_r {𝔄l} G F n L (ty: type (structₛ L 𝔄l)) (tyl: typel 𝔄l) l
      (xs: ~~(structₛ L 𝔄l)) :
    forallb syn_nozcell 𝔄l →
    fields_frz_grd G F n l (struct_offs L 𝔄l) tyl xs -∗ ⌜ptr_valid_range l (struct_size L 𝔄l)⌝ -∗
      (∃ bs, G &&{F; n}&&> struct_vpad_at L false 𝔄l (syn_pmeta xs) l bs) -∗
      bytes_grd G F n ty l xs.
  Proof.
    iIntros (Hnz) "Fg %Hv (%bs & #Pg)". iDestruct (fields_frz_grd_xgrd with "Fg") as (fbss) "Fg".
    iApply bytes_xgrd_grd. by iApply (bytes_xgrd_struct_r with "Fg [] Pg").
  Qed.

  Lemma bytes_grd_struct {𝔄l} G F n L (ty: type (structₛ L 𝔄l)) (tyl: typel 𝔄l) l
      (xs: ~~(structₛ L 𝔄l)) :
    forallb syn_nozcell 𝔄l →
    bytes_grd G F n ty l xs ⊣⊢
      fields_frz_grd G F n l (struct_offs L 𝔄l) tyl xs ∗ ⌜ptr_valid_range l (struct_size L 𝔄l)⌝ ∗
      ∃ bs, G &&{F; n}&&> struct_vpad_at L false 𝔄l (syn_pmeta xs) l bs.
  Proof.
    intros Hnz. iSplit; [iApply bytes_grd_struct_l|].
    iIntros "(Fs & Hv & Pd)". iApply (bytes_grd_struct_r with "Fs Hv Pd"). done.
  Qed.
End struct_grd.

Section frz_sep.
  Context `{!typeG Σ}.

End frz_sep.

Lemma syn_nozcell_sized 𝔄 : syn_nozcell 𝔄 → syn_sized 𝔄.
Proof.
  intros H. destruct 𝔄; try (apply nocell_sized; exact H).
  - simpl in H. apply andb_True in H as [? _]. by rewrite syn_sized_pcell.
  - destruct b; [apply nocell_sized; exact H|done].
Qed.

Lemma forallb_nozcell_sized 𝔄l : forallb syn_nozcell 𝔄l → forallb syn_sized 𝔄l.
Proof.
  induction 𝔄l as [|𝔄 𝔄l IH]; [done|]. move=> /= /andb_True [??]. apply andb_True.
  split; [by apply syn_nozcell_sized|by apply IH].
Qed.
