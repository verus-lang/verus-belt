(** * Exclusive accesses to holes below unfolded unions

  The hole of a place context whose path crosses the field of an unfolded union ([PUnionF]) is
  at the backend of the storage of the innermost such union ([hole_bk], [pctx_gacc]): its bytes,
  plain bytes and labels, are references of that storage ([typing/bytes_backend.v]). An
  exclusive access ([design_docs/union-counting.md], §3.4) needs them in memory:

  - [lty_forget lt]: the places that own all their bytes (no blocked or shared-blocked
    leaf; sized fields; no slice places), and [pat_tok p]: the patterns without
    blocked leaves. Such a place at a backend holds the bytes of its whole range at that backend,
    and can be rebuilt at any backend from these bytes ([ltype_obownb_xr], [bk_xr]); an unfolded
    union inside it is emptied (every reference of its storage retired, the bytes withdrawn) and
    rebuilt with a new storage at the new backend. *)

From stdpp Require Import finite.
From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.prophecy Require Import pbrel.
From lrust.typing Require Export pctx_acc.
From lrust.typing Require Import bytes_layout gmb_cells bown_obs pctx_tree.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅: syn_type.

(** * The bytes of a place at a backend *)

Section xconv.
  Context `{!typeG Σ}.

  (** The bytes [fbs] (of length [n]) at [l] at the backend [bk], and the rebuild of [P] at any
      backend from these bytes there. *)
  Definition bk_xr (E: coPset) (P: bkend → iProp Σ) (l: thin_ptr) (n: nat) (bk: bkend) : iProp Σ :=
    ∃ fbs, ⌜length fbs = n⌝ ∗ bkfbytes bk l fbs ∗
      ∀ bk', bk_wf bk' -∗ bkfbytes bk' l fbs ={E}=∗ P bk'.

  Lemma bk_xr_mono E (P Q: bkend → iProp Σ) l n bk :
    (∀ bk', P bk' ={E}=∗ Q bk') -∗ bk_xr E P l n bk -∗ bk_xr E Q l n bk.
  Proof.
    iIntros "PQ (%fbs & %Hl & B & W)". iExists fbs. iFrame "B". iSplit; [done|].
    iIntros (bk') "Wf B". iMod ("W" with "Wf B") as "P". by iApply "PQ".
  Qed.

  Lemma leaf_bownb_tok {𝔄} bk m (ty: type 𝔄) p r bπ d g tid l :
    pat_tok p → leaf_bownb bk false m ty p r bπ d g tid l ⊣⊢
      match r with inr _ => False | inl lr => ofty_rel_bb bk m ty lr bπ d g tid l end%I.
  Proof. intros Hp. destruct r as [lr|]; [|done]. by destruct p. Qed.

  Lemma bkfrz_xr {𝔄} bk (ty: type 𝔄) l x fbs :
    bkfrz bk ty l x fbs ⊢ ⌜length fbs = syn_bsize 𝔄⌝ ∗ bkfbytes bk l fbs ∗
      ∀ bk', bkfbytes bk' l fbs -∗ bkfrz bk' ty l x fbs.
  Proof.
    rewrite bkfrz_b bytes_frz_b_g. iIntros "[$ G]". iDestruct (bytes_frz_g_length with "G") as %?.
    iSplit; [done|]. iIntros (bk') "B". rewrite bkfrz_b bytes_frz_b_g. iFrame.
  Qed.

  Lemma bleaf_leaf_xr {𝔄} E bk m (ty: type 𝔄) p r tπ d g tid l :
    pat_tok p → bleaf (leaf_bownb bk false m ty p) r tπ d g tid l ⊢
      bk_xr E (λ bk', bleaf (leaf_bownb bk' false m ty p) r tπ d g tid l) l (syn_bsize 𝔄) bk.
  Proof.
    iIntros (Hp) "(%bπ & %Hb & H)". rewrite leaf_bownb_tok //. destruct r as [lr|]; [|done].
    rewrite /ofty_rel_bb /ofty_owned_atb. iDestruct "H" as (x fbs) "(Rel & %Hbπ & Fz & Gho)".
    iDestruct (bkfrz_xr with "Fz") as "(%Hl & B & W)". iExists fbs. iFrame "B". iSplit; [done|].
    iIntros (bk') "_ B !>". iExists bπ. iSplit; [done|]. rewrite leaf_bownb_tok //.
    rewrite /ofty_rel_bb /ofty_owned_atb. iExists x, fbs. iFrame. iSplit; [done|]. by iApply "W".
  Qed.

  Lemma moved_xr {𝔄} E bk iv (ty: type 𝔄) r tπ l :
    moved_bleafb bk iv ty r tπ l ⊢ bk_xr E (λ bk', moved_bleafb bk' iv ty r tπ l) l (syn_bsize 𝔄) bk.
  Proof.
    destruct r as [lr|]; [|by iIntros "[]"].
    iIntros "(%bs & %fbs & %Ht & %Hw & [Pt %Hl] & %Ha & %Hs & %Hrd)". rewrite bkmt_b /bkbytes.
    iExists (inr <$> bs). iFrame "Pt". iSplit; [by rewrite length_fmap Hl ty_bsize_eq|].
    iIntros (bk') "_ B !>". iExists bs, fbs. rewrite bkmt_b /bkbytes. by iFrame.
  Qed.

  Lemma res_xr {𝔄} E bk m (ty: type 𝔄) r tπ d g tid l :
    res_bleafb bk m ty r tπ d g tid l ⊢
      bk_xr E (λ bk', res_bleafb bk' m ty r tπ d g tid l) l (syn_bsize 𝔄) bk.
  Proof.
    destruct r as [lr|]; [|by iIntros "[]"]. iIntros "(%x & %fbs & Rel & %Ht & Fz & G)".
    iDestruct (bkfrz_xr with "Fz") as "(%Hl & B & W)". iExists fbs. iFrame "B". iSplit; [done|].
    iIntros (bk') "_ B !>". iExists x, fbs. iFrame. iSplit; [done|]. by iApply "W".
  Qed.

  Lemma ptr_bcell_xr {𝔅} bk l l' (r': prfn 𝔅) tπ :
    ptr_bcellb bk l l' (prfn_pmeta r') tπ ⊢
      ∃ fbs, ⌜length fbs = mty_size (ptr_mty (syn_kind 𝔅))⌝ ∗ bkfbytes bk l fbs ∗
        ∀ bk', bkfbytes bk' l fbs -∗ ptr_bcellb bk' l l' (prfn_pmeta r') tπ.
  Proof.
    iIntros "(%bs & %Ht & C)". rewrite ptr_vcell_atb_eq bkmt_b /bkbytes.
    iDestruct "C" as "(B & %Hpv & %Ha)". iExists (inr <$> bs). iFrame "B". iSplit.
    { iPureIntro. rewrite length_fmap (ptr_vbytes_length _ _ _ Hpv) /prfn_pmeta syn_kind_pmeta. done. }
    iIntros (bk') "B". iExists bs. iSplit; [done|]. rewrite ptr_vcell_atb_eq bkmt_b /bkbytes. by iFrame.
  Qed.

  Lemma enum_bytes_eq bk l b1 fp b2 (o: nat) :
    length b1 = o →
    bkfbytes bk l ((inr <$> b1) ++ fp ++ (inr <$> b2)) ⊣⊢
      bkmt bk l b1 ∗ bkfbytes bk (l +ₗ o) fp ∗ bkmt bk (l +ₗ (o + length fp)%nat) b2.
  Proof.
    intros <-. rewrite !bkfbytes_app !bkmt_b /bkbytes length_fmap. f_equiv. f_equiv.
    by rewrite shift_thin_ptr_assoc_nat.
  Qed.

  (** The bytes of an enum at a variant: the rest around the payload. *)
  Lemma enum_rest_xr bk EL 𝔄l i l b1 b2 fp :
    length fp = syn_bsize (𝔄l !!ₗ i) →
    enum_rest_atb bk EL 𝔄l i l b1 b2 ∗ bkfbytes bk (l +ₗ enum_offset EL 𝔄l i) fp ⊢
      ⌜length ((inr <$> b1) ++ fp ++ (inr <$> b2)) = enum_size EL 𝔄l⌝ ∗
      bkfbytes bk l ((inr <$> b1) ++ fp ++ (inr <$> b2)) ∗
      ∀ bk', bkfbytes bk' l ((inr <$> b1) ++ fp ++ (inr <$> b2)) -∗
        enum_rest_atb bk' EL 𝔄l i l b1 b2 ∗ bkfbytes bk' (l +ₗ enum_offset EL 𝔄l i) fp.
  Proof.
    intros Hfp. rewrite enum_rest_atb_eq.
    iIntros "[(B1 & B2 & %Hok & %Ha & #W) P]". have Hok' := Hok. destruct Hok' as (Hb1 & Hb2 & _).
    iSplit; [iPureIntro; rewrite !length_app !length_fmap; lia|].
    rewrite (enum_bytes_eq bk) // Hfp. iFrame.
    iIntros (bk') "B". rewrite (enum_bytes_eq bk') // Hfp enum_rest_atb_eq.
    iDestruct "B" as "($ & $ & $)". iFrame "W". by iPureIntro.
  Qed.

  (** The bytes of a tuple: those of its fields and of its padding. *)
  Lemma bkfbytes_tuple bk l (fs: list (nat * mty)) sz al (fbss: list (list fbyte)) (bs: list abyte) :
    mty_wf (MTuple fs sz al) → length bs = sz →
    Forall2 (λ (f: nat * mty) (fb: list fbyte), length fb = mty_size f.2) fs fbss →
    bkfbytes bk l (fill_fields (zip fs.*1 fbss) (inr <$> bs)) ⊣⊢
    ([∗ list] f; fb ∈ fs; fbss, bkfbytes bk (l +ₗ Z.of_nat f.1) fb) ∗
    ([∗ list] i ↦ b ∈ bs, if decide (in_field fs i) then emp else bkb bk (l +ₗ i) (inr b)).
  Proof.
    intros Hwf Hlbs Hlen. destruct (mty_wf_tuple_inv _ _ _ Hwf) as (Hdisj & Hin & _ & _).
    set ins := zip fs.*1 fbss.
    set fbs := fill_fields ins (inr <$> bs).
    have Hlfbs : length fbs = sz by rewrite length_fill_fields length_fmap.
    have Hins : ∀ j f fbsj, fs !! j = Some f → fbss !! j = Some fbsj → ins !! j = Some (f.1, fbsj).
    { intros j f fbsj Hf Hfb. by rewrite /ins lookup_zip_with list_lookup_fmap Hf /= Hfb. }
    have Hlj : ∀ j f fbsj, fs !! j = Some f → fbss !! j = Some fbsj → length fbsj = mty_size f.2.
    { intros j f fbsj Hf Hfb. exact (Forall2_lookup_lr _ _ _ _ _ _ Hlen Hf Hfb). }
    have Hslice : ∀ j f fbsj, fs !! j = Some f → fbss !! j = Some fbsj →
      list_slice f.1 (mty_size f.2) fbs = fbsj.
    { intros j f fbsj Hf Hfb. rewrite -(Hlj j f fbsj Hf Hfb).
      apply (list_slice_fill_fields ins _ j); [by apply Hins| |].
      - intros j' o' e' Hj' (o2 & fbsj' & [= -> ->] & Ho2 & Hf')%lookup_zip_with_Some.
        apply list_lookup_fmap_Some in Ho2 as (f' & Hf'' & ->).
        rewrite (Hlj j' f' fbsj' Hf'' Hf') (Hlj j f fbsj Hf Hfb).
        destruct f as [o fm], f' as [o3 fm2]; simpl in *.
        destruct (Hdisj j' j o3 fm2 o fm) as [?|?]; [done|done|done|lia|lia].
      - rewrite (Hlj j f fbsj Hf Hfb) length_fmap Hlbs. exact (Forall_lookup_1 _ _ _ _ Hin Hf). }
    have Hpadfbs : ∀ i, ¬ in_field fs i → fbs !! i = inr <$> bs !! i.
    { intros i Hi. rewrite lookup_fill_fields_out ?list_lookup_fmap //.
      intros j o e (o' & fbsj & [= -> ->] & Ho & Hf)%lookup_zip_with_Some.
      apply list_lookup_fmap_Some in Ho as (f & Hfj & ->).
      rewrite (Hlj j f fbsj Hfj Hf).
      destruct (decide (f.1 ≤ i < f.1 + mty_size f.2)%nat); [|lia].
      exfalso. apply Hi. exists f. split; [by eapply elem_of_list_lookup_2|done]. }
    rewrite /bkfbytes (big_sepL_fields (λ i fb, bkb bk (l +ₗ i) fb) fbs fs) //;
      [|by rewrite Hlfbs].
    have Hlfs : length fs = length fbss by eapply Forall2_length.
    have Hfbss : fbss = (λ f, list_slice f.1 (mty_size f.2) fbs) <$> fs.
    { apply list_eq=> j. rewrite list_lookup_fmap.
      destruct (fs !! j) as [f|] eqn:Hf, (fbss !! j) as [fbsj|] eqn:Hfb; simpl.
      - by rewrite (Hslice j f fbsj Hf Hfb).
      - apply lookup_lt_Some in Hf. apply lookup_ge_None_1 in Hfb. lia.
      - apply lookup_lt_Some in Hfb. apply lookup_ge_None_1 in Hf. lia.
      - done. }
    f_equiv.
    - rewrite Hfbss big_sepL2_fmap_r big_sepL2_alt zip_diag big_sepL_fmap /=.
      rewrite bi.pure_True // bi.True_and. apply big_sepL_proper=> k f _.
      rewrite /bkfbytes. apply big_sepL_proper=> j x _. by rewrite shift_thin_ptr_assoc_nat.
    - apply big_sepL_same_length; [by rewrite Hlfbs|]. intros i fb b Hfb Hb.
      case_decide as Hi; [done|]. rewrite Hpadfbs // Hb in Hfb. by injection Hfb as <-.
  Qed.

  (** The padding of a struct (without an unsized tail) at a backend. *)
  Lemma struct_vpad_atb_eq bk L 𝔄l pm l bs :
    struct_vpad_atb bk L false 𝔄l pm l bs ⊣⊢
      (⌜length bs = struct_size L 𝔄l⌝ ∗ [∗ list] i ↦ b ∈ bs,
         if decide (in_field (struct_fields L 𝔄l) i) then emp else bkb bk (l +ₗ i) (inr b)) ∗
      ⌜thin_ptr_aligned l (syn_align (structₛ L 𝔄l))⌝.
  Proof.
    destruct bk as [|γ bk]; simpl; [done|]. rewrite /pad_own_atb. do 3 f_equiv.
    intros i b. case_decide; [done|].
    rewrite bkmt_b /bkbytes /bkfbytes /= shift_thin_ptr_0. by rewrite right_id.
  Qed.

  (** The statement of the conversion of a place that owns its bytes. *)
  Definition lty_xr_stmt {𝔄} (lt: lty 𝔄) : Prop :=
    ∀ E bk o iv m p r tπ d g tid l, ↑bkN ⊆ E → lty_forget lt → pat_tok p →
      bk_wf bk -∗ ltype_obownb bk o false false iv lt m p r tπ d g tid l ={E}=∗
      bk_xr E (λ bk', ltype_obownb bk' o false false iv lt m p r tπ d g tid l) l (syn_bsize 𝔄) bk.

  (** The fields of a struct. *)
  Lemma fields_xr E bk o iv m {𝔄l} (lts: hlist lty 𝔄l) offsets ps rs tπs d g tid l :
    ↑bkN ⊆ E → HForall (λ _ lt, lty_xr_stmt lt) lts → ltys_forget lts →
    Forall (λ p, pat_tok p) ps → length offsets = length 𝔄l →
    bk_wf bk -∗ fields_bnode offsets (hmap (λ _ lt, ltype_obownb bk o false false iv lt m) lts) ps rs tπs d g tid l
    ={E}=∗ ∃ fbss, ⌜Forall2 (λ 𝔅 fb, length fb = syn_bsize 𝔅) 𝔄l fbss⌝ ∗
      ([∗ list] o; fb ∈ offsets; fbss, bkfbytes bk (l +ₗ Z.of_nat o) fb) ∗
      ∀ bk', bk_wf bk' -∗ ([∗ list] o; fb ∈ offsets; fbss, bkfbytes bk' (l +ₗ Z.of_nat o) fb) ={E}=∗
        fields_bnode offsets (hmap (λ _ lt, ltype_obownb bk' o false false iv lt m) lts) ps rs tπs d g tid l.
  Proof.
    intros HE IH. revert offsets ps rs tπs. induction IH as [|𝔅 𝔅l lt lts IHh IHt IH'];
      intros offsets ps rs tπs Hf Hps Hlo; iIntros "#BK H".
    - destruct offsets; [|done]. iModIntro. iExists []. iSplit; [done|]. iSplit; [done|].
      iIntros (bk') "_ _ !>". done.
    - destruct offsets as [|o0 offsets]; [done|]. destruct tπs as [|tπ tπs]; [done|].
      destruct Hf as (_ & Hfl & Hf). cbn [fields_bnode hmap].
      iDestruct "H" as "[H Hs]".
      have Hp : pat_tok (default PatLeaf (head ps)) by destruct ps; [done|by apply Forall_cons in Hps as [? _]].
      have Hps' : Forall (λ p, pat_tok p) (tail ps) by destruct ps; [constructor|by apply Forall_cons in Hps as [_ ?]].
      iMod (IHh with "BK H") as (fb Hfb) "[B W]"; [done|done|done|].
      iMod (IH' with "BK Hs") as (fbss Hfbss) "[Bs Ws]"; [done|done|simpl in Hlo; lia|].
      iModIntro. iExists (fb :: fbss). iSplit; [iPureIntro; by constructor|]. iFrame "B Bs".
      iIntros (bk') "#BK' [B Bs]". iMod ("W" with "BK' B") as "$". by iApply ("Ws" with "BK' Bs").
  Qed.

  (** The bytes of a struct (without an unsized tail) at its fields and its padding. *)
  Lemma struct_bytes_xr bk L {𝔄l} (fbss: list (list fbyte)) l bs :
    Forall2 (λ 𝔅 fb, length fb = syn_bsize 𝔅) 𝔄l fbss → length bs = struct_size L 𝔄l →
    ([∗ list] o; fb ∈ struct_offsets L 𝔄l; fbss, bkfbytes bk (l +ₗ Z.of_nat o) fb) ∗
    ([∗ list] i ↦ b ∈ bs, if decide (in_field (struct_fields L 𝔄l) i) then emp else bkb bk (l +ₗ i) (inr b))
    ⊣⊢ bkfbytes bk l (fill_fields (zip (struct_offsets L 𝔄l) fbss) (inr <$> bs)).
  Proof.
    intros Hfl Hbs. have Hwf := syn_mty_wf (structₛ L 𝔄l). rewrite syn_mty_struct in Hwf.
    have Hfst : (struct_fields L 𝔄l).*1 = struct_offsets L 𝔄l.
    { rewrite /struct_fields fst_zip // length_fmap length_struct_offsets. lia. }
    have Hl2 : Forall2 (λ (f: nat * mty) (fb: list fbyte), length fb = mty_size f.2)
      (struct_fields L 𝔄l) fbss.
    { clear Hbs Hwf Hfst. rewrite /struct_fields. move: (length_struct_offsets L 𝔄l). generalize (struct_offsets L 𝔄l).
      induction Hfl as [|𝔅 fb 𝔅l fbss Hfb _ IH]; intros [|o offsets] Hl; simpl in *; try lia;
        [constructor|]. constructor; [by rewrite Hfb /syn_bsize|]. apply IH. lia. }
    rewrite -!Hfst (bkfbytes_tuple bk l _ _ _ fbss bs Hwf Hbs Hl2) big_sepL2_fmap_l. done.
  Qed.

  (** ** An unfolded union inside the place (D16): emptied and rebuilt *)

  (** The valid fields [js] (of the pattern [vm]) whose range contains the byte [k]
      ([ucover] at [fin_enum]). *)
  Definition jcnt (UL: union_layout) (𝔄l: syn_typel) (vm: list bool) (js: list (fin (length 𝔄l)))
      (k: nat) : nat :=
    length (filter (λ j: fin (length 𝔄l), vm !! fin_to_nat j = Some true ∧
      union_offset UL 𝔄l j ≤ k < union_offset UL 𝔄l j + syn_bsize (𝔄l !!ₗ j))%nat js).

  Lemma jcnt_cons UL 𝔄l vm j js k :
    jcnt UL 𝔄l vm (j :: js) k =
      ((if bool_decide (vm !! fin_to_nat j = Some true) && bytes_backend.in_range (union_offset UL 𝔄l j) (syn_bsize (𝔄l !!ₗ j)) k
        then 1 else 0) + jcnt UL 𝔄l vm js k)%nat.
  Proof.
    rewrite /jcnt filter_cons /bytes_backend.in_range. case_decide as Hc.
    - rewrite bool_decide_true; [|tauto]. rewrite bool_decide_true; [done|tauto].
    - destruct (bool_decide (vm !! fin_to_nat j = Some true)) eqn:Hv; simpl; [|done].
      apply bool_decide_eq_true in Hv. rewrite bool_decide_false; [done|]. tauto.
  Qed.

  Definition uvm {F: syn_type → Type} {𝔄l} (cs: hlist (λ 𝔅, option (F 𝔅)) 𝔄l) : list bool :=
    hcmap (λ _ oc, bool_decide (is_Some oc)) cs.

  Lemma uvm_lookup {F: syn_type → Type} {𝔄l} (cs: hlist (λ 𝔅, option (F 𝔅)) 𝔄l) j :
    uvm cs !! fin_to_nat j = Some (bool_decide (is_Some (cs +!! j))).
  Proof. by rewrite /uvm hcmap_lookup. Qed.

  (** The bytes of the field [j] of a union, if it is valid. *)
  Definition uslice {F: syn_type → Type} UL {𝔄l} (cs: hlist (λ 𝔅, option (F 𝔅)) 𝔄l) (j: fin (length 𝔄l))
      (fbs: list fbyte) : list fbyte :=
    if bool_decide (is_Some (cs +!! j)) then list_slice (union_offset UL 𝔄l j) (syn_bsize (𝔄l !!ₗ j)) fbs
    else [].

  (** Issue the references of the valid fields [js] from the storage. *)
  Lemma uchildren_issue γ bk l UL {F: syn_type → Type} {𝔄l} (cs: hlist (λ 𝔅, option (F 𝔅)) 𝔄l) fbs base js :
    length fbs = union_size UL 𝔄l →
    bkslots γ l fbs (λ k, Some (base k)) ⊣⊢
    bkslots γ l fbs (λ k, Some (base k + jcnt UL 𝔄l (uvm cs) js k)%nat) ∗
    [∗ list] j ∈ js, bkfbytes (γ :: bk) (l +ₗ union_offset UL 𝔄l (fin_to_nat j)) (uslice UL cs j fbs).
  Proof.
    intros Hl. induction js as [|j js IH].
    - rewrite big_sepL_nil right_id. apply bkslots_ext=> k _. by rewrite /jcnt /= Nat.add_0_r.
    - rewrite big_sepL_cons IH assoc. f_equiv. rewrite /uslice.
      have Hb := union_offset_bound UL 𝔄l j.
      case_bool_decide as Hv.
      + rewrite (bkslots_issue γ bk l fbs _ (union_offset UL 𝔄l j) (syn_bsize (𝔄l !!ₗ j))); [|lia|done].
        f_equiv. apply bkslots_ext=> k _. rewrite jcnt_cons uvm_lookup (bool_decide_true (is_Some _)) // bool_decide_true //.
        destruct (bytes_backend.in_range _ _ k); simpl; f_equal; lia.
      + rewrite /bkfbytes big_sepL_nil right_id. apply bkslots_ext=> k _.
        rewrite jcnt_cons uvm_lookup (bool_decide_false (is_Some _)) // bool_decide_false //.
  Qed.

  (** Retire the references of the valid fields [js]: their bytes are those of the storage. *)
  Lemma uchildren_retire E γ bk l UL {𝔄l} (lts: hlist (λ 𝔄, option (lty 𝔄)) 𝔄l) o m pp
      (rs: plist (λ 𝔅, option (prfn 𝔅)) 𝔄l) (tπs: fin (length 𝔄l) → proph btree) d g tid fbs base js :
    ↑bkN ⊆ E → length fbs = union_size UL 𝔄l →
    (∀ j lt, lts +!! j = Some lt → lty_xr_stmt lt ∧ lty_forget lt) → pat_tok pp →
    bk_wf (γ :: bk) -∗
    bkslots γ l fbs (λ k, Some (base k + jcnt UL 𝔄l (uvm (ults_bcs o false m lts)) js k)%nat) -∗
    ([∗ list] j ∈ js, uchild (ults_bcs o false m lts +!! j) (γ :: bk) (pat_nth pp j) (rs -!! j) (tπs j) d g tid
      (l +ₗ union_offset UL 𝔄l (fin_to_nat j))) ={E}=∗
    bkslots γ l fbs (λ k, Some (base k)) ∗
    [∗ list] j ∈ js, ∀ bk', bk_wf bk' -∗ bkfbytes bk' (l +ₗ union_offset UL 𝔄l (fin_to_nat j))
        (uslice UL (ults_bcs o false m lts) j fbs) ={E}=∗
      uchild (ults_bcs o false m lts +!! j) bk' (pat_nth pp j) (rs -!! j) (tπs j) d g tid
        (l +ₗ union_offset UL 𝔄l (fin_to_nat j)).
  Proof.
    intros HE Hl IH Hp. set cs := ults_bcs o false m lts. iIntros "#BK". iInduction js as [|j js] "IHjs" forall (base); iIntros "Sl Cs".
    { iModIntro. iSplitL; [|done]. iApply (bkslots_ext with "Sl"). intros k _. by rewrite /jcnt /= Nat.add_0_r. }
    rewrite !big_sepL_cons. iDestruct "Cs" as "[C Cs]".
    have Hb := union_offset_bound UL 𝔄l j.
    have Hcs : cs +!! j = match lts +!! j with
      | Some lt => Some (λ bk', ltype_obownb bk' o false false false lt m) | None => None end
      by rewrite /cs /ults_bcs hmap_hlookup.
    have Hvm : ∀ k, jcnt UL 𝔄l (uvm cs) (j :: js) k = ((if bool_decide (is_Some (cs +!! j)) &&
        bytes_backend.in_range (union_offset UL 𝔄l j) (syn_bsize (𝔄l !!ₗ j)) k then 1 else 0) +
        jcnt UL 𝔄l (uvm cs) js k)%nat.
    { intros k. rewrite jcnt_cons uvm_lookup. by destruct (bool_decide (is_Some _)). }
    iAssert (bkslots γ l fbs (λ k, Some (base k + ((if bool_decide (is_Some (cs +!! j)) &&
        bytes_backend.in_range (union_offset UL 𝔄l j) (syn_bsize (𝔄l !!ₗ j)) k then 1 else 0) +
        jcnt UL 𝔄l (uvm cs) js k))%nat))%I with "[Sl]" as "Sl".
    { iApply (bkslots_ext with "Sl"). intros k _. by rewrite Hvm. }
    rewrite /uslice. iRevert "C Sl". rewrite Hcs. iIntros "C Sl".
    destruct (lts +!! j) as [lt|] eqn:Hj; last first.
    - (* an invalid field *)
      rewrite /=. destruct (rs -!! j) as [rj|]; [done|].
      iMod ("IHjs" $! base with "Sl Cs") as "[$ Ws]".
      iModIntro. iFrame "Ws". iIntros (bk') "_ _ !>". done.
    - destruct (IH j lt Hj) as [IHj Hf]. rewrite /=.
      destruct (rs -!! j) as [rj|]; [|done].
      iMod (IHj E (γ :: bk) with "BK C") as (fb Hfb) "[B W]"; [done|done|by apply pat_tok_nth|].
      iDestruct (bkslots_agree with "Sl B") as %Hag; [rewrite Hfb Hl; lia|].
      have Hsl : fb = list_slice (union_offset UL 𝔄l j) (syn_bsize (𝔄l !!ₗ j)) fbs.
      { apply list_eq=> k. rewrite /list_slice.
        destruct (decide (k < syn_bsize (𝔄l !!ₗ j))) as [Hk|Hk].
        - rewrite lookup_take // lookup_drop.
          destruct (lookup_lt_is_Some_2 fb k) as [fb' Hfb']; [lia|]. rewrite Hfb'.
          by destruct (Hag k fb' Hfb') as [-> _].
        - rewrite lookup_take_ge; [|lia]. rewrite lookup_ge_None_2 //. lia. }
      subst fb.
      iAssert (bkslots γ l fbs (λ k, if bytes_backend.in_range (union_offset UL 𝔄l j) (syn_bsize (𝔄l !!ₗ j)) k
        then S <$> Some (base k + jcnt UL 𝔄l (uvm cs) js k)%nat else Some (base k + jcnt UL 𝔄l (uvm cs) js k)%nat))%I
        with "[Sl]" as "Sl".
      { iApply (bkslots_ext with "Sl"). intros k _. simpl.
        destruct (bytes_backend.in_range _ _ k); simpl; f_equal; lia. }
      iDestruct (bkslots_issue γ bk l fbs _ (union_offset UL 𝔄l j) (syn_bsize (𝔄l !!ₗ j))
        with "[$Sl $B]") as "Sl"; [lia|done|].
      iMod ("IHjs" $! base with "Sl Cs") as "[$ Ws]". iModIntro. iFrame "Ws".
      iIntros (bk') "BK' B". iApply ("W" with "BK' B").
  Qed.

  Lemma list_slice_all {A} (xs: list A) : list_slice 0 (length xs) xs = xs.
  Proof. by rewrite /list_slice drop_0 take_ge. Qed.

  Lemma union_xr {𝔄l} UL (tyl: typel 𝔄l) (lts: hlist (λ 𝔄, option (lty 𝔄)) 𝔄l) :
    HForall (λ _ ol, ∀ lt, ol = Some lt → lty_xr_stmt lt) lts → lty_xr_stmt (UnionLty UL tyl lts).
  Proof.
    iIntros (IH E bk o iv m p r tπ d g tid l HE Hf Hp) "#BK H".
    have IH' : ∀ j lt, lts +!! j = Some lt → lty_xr_stmt lt ∧ lty_forget lt.
    { intros j lt Hj. split; [|by apply (proj1 (lty_forget_union _ _ _) Hf j lt Hj)].
      have := HForall_hlookup _ _ j IH. rewrite Hj. by intros H; apply H. }
    cbn [ltype_obownb]. rewrite /union_cnode. destruct r as [?|[rc rs]]; [done|].
    have Hx : union_excl UL 𝔄l (ults_vexcl lts rs) = [].
    { rewrite -(slty_vexcl_union None UL tyl lts (inr (rc, rs))). apply slty_vexcl_nil.
      by rewrite (lty_excl_forget _ Hf). }
    change (hmap (G:=λ 𝔅, option (ucfun 𝔅)) (λ _ ol, match ol with
      | Some lt => Some (λ bk', ltype_obownb bk' o false false false lt m) | None => None end) lts)
      with (ults_bcs o false m lts).
    set cs := ults_bcs o false m lts.
    iDestruct "H" as (Hpat Hap γ fbs tπs Hpure) "(%Hγ & #Sto & Sl & Cs)".
    have Hlen : length fbs = union_size UL 𝔄l by destruct Hpure as [? _].
    fold (uvm cs). rewrite Hx.
    iAssert (bkslots γ l fbs (λ k, Some (0 + jcnt UL 𝔄l (uvm cs) (fin_enum (length 𝔄l)) k)%nat))%I
      with "[Sl]" as "Sl".
    { iApply (bkslots_ext with "Sl"). intros k _. rewrite /uslots. case_decide; [set_solver|]. done. }
    iMod (uchildren_retire E γ bk l UL lts o m (pat_sum p) rs tπs d g tid fbs (λ _, 0%nat)
      with "[$BK $Sto //] Sl Cs") as "[Sl Ws]"; [done|done|done|by apply pat_tok_sum|].
    iMod (fupd_mask_subseteq {[γ]}) as "Cl"; [set_solver|].
    iMod (bkslots_withdraw γ bk l fbs _ 0 (length fbs) with "Sto Sl") as "[_ B]"; [lia|done|].
    iMod "Cl" as "_". rewrite shift_thin_ptr_0 list_slice_all.
    iModIntro. iExists fbs. iFrame "B". iSplit; [iPureIntro; by rewrite syn_bsize_union|].
    iIntros (bk') "#BK' B".
    iMod (bk_alloc E bk' l (length fbs)) as (γ' Hγ') "[#Sto' Em]".
    rewrite -bkslots_none.
    iMod (fupd_mask_subseteq {[γ']}) as "Cl"; [set_solver|].
    iMod (bkslots_deposit γ' bk' l fbs _ 0 (length fbs) with "Sto' [$Em B]") as "Sl"; [lia|done|..].
    { by rewrite shift_thin_ptr_0 list_slice_all. }
    iMod "Cl" as "_".
    iAssert (bkslots γ' l fbs (λ k, Some (0%nat)))%I with "[Sl]" as "Sl".
    { iApply (bkslots_ext with "Sl"). intros k Hk. rewrite /bytes_backend.in_range bool_decide_true //. lia. }
    rewrite (uchildren_issue γ' bk' l UL cs fbs (λ _, 0%nat) (fin_enum (length 𝔄l))) //.
    iDestruct "Sl" as "[Sl Bs]".
    iAssert (|={E}=> [∗ list] j ∈ fin_enum (length 𝔄l), uchild (cs +!! j) (γ' :: bk')
      (pat_nth (pat_sum p) j) (rs -!! j) (tπs j) d g tid (l +ₗ union_offset UL 𝔄l (fin_to_nat j)))%I
      with "[Ws Bs]" as ">Cs".
    { iApply big_sepL_fupd. iCombine "Ws Bs" as "WB". rewrite -big_sepL_sep.
      iApply (big_sepL_impl with "WB"). iIntros "!>" (k j _) "[W B]".
      iApply ("W" with "[] B"). simpl. by iFrame "Sto' BK'". }
    iModIntro. iSplit; [done|]. iSplit; [done|]. iExists γ', fbs, tπs. iSplit; [done|].
    iSplit; [done|]. iFrame "Sto' Cs".
    iApply (bkslots_ext with "Sl"). intros k _. rewrite /uslots. case_decide; [set_solver|]. done.
  Qed.

  (** The pointer cell of a node at a backend (the rest of the node is unchanged). *)
  Lemma ptr_xr {𝔅} E bk l l' (r': prfn 𝔅) tπ (Q: bkend → iProp Σ) n :
    n = mty_size (ptr_mty (syn_kind 𝔅)) →
    ptr_bcellb bk l l' (prfn_pmeta r') tπ ∗ (∀ bk', ptr_bcellb bk' l l' (prfn_pmeta r') tπ -∗ Q bk') ⊢
      bk_xr E Q l n bk.
  Proof.
    iIntros (->) "[C Q]". iDestruct (ptr_bcell_xr with "C") as (fbs Hl) "[B W]".
    iExists fbs. iFrame "B". iSplit; [done|]. iIntros (bk') "_ B !>". iApply "Q". by iApply "W".
  Qed.

  (** The conversion, except at an unfolded union ([union_xr]). *)
  Lemma ltype_obownb_xr_gen {𝔄} (lt: lty 𝔄) :
    (∀ 𝔄l UL (tyl: typel 𝔄l) (lts: hlist (λ 𝔄, option (lty 𝔄)) 𝔄l),
      HForall (λ _ ol, ∀ lt, ol = Some lt → lty_xr_stmt lt) lts → lty_xr_stmt (UnionLty UL tyl lts)) →
    lty_xr_stmt lt.
  Proof.
    intros HU.
    induction 𝔄, lt as [𝔄 ty|𝔄 ty α|𝔄 lt κ' IH|𝔄 n lt IH|𝔄l L u lts IH|𝔄 ltc α IHc|𝔄l EL tyl i lt IH|𝔄 lt κ' IH|𝔄 ty|𝔄 lt κ' IH|𝔄 ty|𝔄 ty0|𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2|𝔄 n Hn ty0 lt IH|𝔄l UL tyl ults IHu|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX]
      using lty_ind'; try (by apply HU);
      iIntros (E bk o iv m p r tπ d g tid l HE Hf Hp) "#BK H"; try done.
    - (* OfTy *)
      cbn [ltype_obownb]. iModIntro. by iApply bleaf_leaf_xr.
    - (* UniqLty *)
      cbn [ltype_obownb]. destruct r as [?|[[l' r'] ξi]]; [done|].
      iDestruct "H" as (tπ') "(C & H)". iModIntro. iApply ptr_xr; [by rewrite syn_bsize_uniq_bor|]. iFrame "C".
      iIntros (bk') "C". iExists tπ'. iFrame.
    - (* OwnPtrLty *)
      cbn [ltype_obownb]. destruct r as [?|[[l' bs] r']]; [done|].
      iDestruct "H" as (tπ') "(C & H)". iModIntro. iApply ptr_xr; [by rewrite syn_bsize_box|]. iFrame "C".
      iIntros (bk') "C". iExists tπ'. iFrame.
    - (* GStructLty *)
      apply lty_forget_struct in Hf as [-> Hf]. cbn [ltype_obownb].
      destruct r as [?|rs]; [done|]. iDestruct "H" as (tπs bs Htπ) "[N Pad]".
      rewrite (hmap_lastb_const (λ _ lt, ltype_obownb bk o false false iv lt m)).
      iMod (fields_xr with "BK N") as (fbss Hfbss) "[Bs W]";
        [done|done|done|by apply pat_tok_pat_struct|by rewrite length_struct_offsets|].
      rewrite struct_vpad_atb_eq. iDestruct "Pad" as "[[%Hbs Pad] %Ha]".
      iCombine "Bs Pad" as "B". rewrite (struct_bytes_xr bk L fbss l bs) //.
      iModIntro. iExists _. iFrame "B". iSplit.
      { iPureIntro. rewrite length_fill_fields length_fmap Hbs. by rewrite syn_bsize_struct. }
      iIntros (bk') "#BK' B". rewrite -(struct_bytes_xr bk' L fbss l bs) //. iDestruct "B" as "[Bs Pad]".
      iMod ("W" with "BK' Bs") as "N". iModIntro. iExists tπs, bs. iSplit; [done|].
      rewrite (hmap_lastb_const (λ _ lt, ltype_obownb bk' o false false iv lt m)). iFrame "N".
      rewrite struct_vpad_atb_eq. by iFrame.
    - (* SumLty *)
      destruct Hf as [_ Hf]. cbn [ltype_obownb]. destruct r as [?|s]; [done|].
      rewrite /sum_bnodeb. destruct (psum_proj i s) as [r'|] eqn:Hs; [|done].
      iDestruct "H" as (b1 b2 tπ' Htπ) "[R C]".
      iMod (IH with "BK C") as (fp Hfp) "[P W]"; [done|done|by apply pat_tok_sum|].
      iDestruct (enum_rest_xr with "[$R $P]") as (Hl) "[B W']"; [done|].
      iModIntro. iExists _. iFrame "B". iSplit; [iPureIntro; by rewrite Hl syn_bsize_enum|].
      iIntros (bk') "#BK' B". iDestruct ("W'" with "B") as "[R P]".
      iMod ("W" with "BK' P") as "C". iModIntro. iExists b1, b2, tπ'. by iFrame.
    - (* ShrLty *)
      cbn [ltype_obownb]. iDestruct "H" as "[H %Hv]". iModIntro.
      iDestruct (bleaf_leaf_xr E with "H") as "H"; [done|].
      iApply (bk_xr_mono with "[] H"). iIntros (bk') "H !>". by iFrame.
    - (* OfRes *)
      cbn [ltype_obownb]. iModIntro. by iApply res_xr.
    - (* ResUniqLty *)
      cbn [ltype_obownb]. rewrite /res_bnodeb. destruct r as [?|[[l' r'] ξi]]; [done|].
      iDestruct "H" as "(C & H)". iModIntro. iApply ptr_xr; [by rewrite ?syn_bsize_uniq_bor ?syn_bsize_box|]. iFrame "C".
      iIntros (bk') "C". iFrame.
    - (* Moved *)
      cbn [ltype_obownb]. iModIntro. by iApply moved_xr.
    - (* OpenedLty *)
      cbn [ltype_obownb]. rewrite /opened_bnode. destruct p as [| | | | | | |κo' κl' p']; try done.
      iDestruct "H" as "[O H]". iMod (IHo with "BK H") as "H"; [done|done|done|]. iModIntro.
      iApply (bk_xr_mono with "[O] H"). iIntros (bk') "H !>". by iFrame.
    - (* SumAnyLty *)
      have {}Hf := proj1 (lty_forget_sumany ELs ltss) Hf. cbn [ltype_obownb]. rewrite /sum_any_bnodeb.
      destruct r as [?|s]; [done|]. destruct (to_xsum s) as [j r'].
      iDestruct "H" as (b1 b2 tπ' Htπ) "(R & C)". rewrite hmap_hlookup.
      iDestruct "C" as "[%Hot C]". destruct (Hf j) as [_ Hfj].
      have IHj := HForall_hlookup _ _ j IHs.
      iMod (IHj with "BK C") as (fp Hfp) "[P W]"; [done|done|by apply pat_tok_nth, pat_tok_sum|].
      iDestruct (enum_rest_xr with "[$R $P]") as (Hl) "[B W']"; [done|].
      iModIntro. iExists _. iFrame "B". iSplit; [iPureIntro; by rewrite Hl syn_bsize_enum|].
      iIntros (bk') "#BK' B". iDestruct ("W'" with "B") as "[R P]".
      iMod ("W" with "BK' P") as "C". iModIntro. iExists b1, b2, tπ'. iFrame "R".
      iSplit; [done|]. rewrite hmap_hlookup. by iFrame.
    - (* MaybeMoved *)
      cbn [ltype_obownb]. iDestruct "H" as (b) "[T H]". iModIntro. destruct b.
      + iDestruct (bleaf_leaf_xr E with "H") as "H"; [done|].
        iApply (bk_xr_mono with "[T] H"). iIntros (bk') "H !>". iExists true. by iFrame.
      + iDestruct (moved_xr E with "H") as "H".
        iApply (bk_xr_mono with "[T] H"). iIntros (bk') "H !>". iExists false. by iFrame.
  Qed.

  Lemma ltype_obownb_xr {𝔄} (lt: lty 𝔄) : lty_xr_stmt lt.
  Proof. apply ltype_obownb_xr_gen. intros. by apply union_xr. Qed.
End xconv.

(** * The exchange of the bytes of a hole with the storages of the unions above it *)

Section xslots.
  Context `{!typeG Σ}.

  (** The references [fbs'] of a range whose stored bytes are at count 1 (no other reference
      is out; an empty counter there contradicts a reference) give the bytes at the backend
      below. *)
  Lemma bkslots_xexch γ bk l fbs f (o: nat) fbs' :
    (o + length fbs' ≤ length fbs)%nat → (∀ i n, o ≤ i < o + length fbs' → f i = Some n → n = 1%nat) →
    vc_sto γ (bkb bk) ⊢ bkslots γ l fbs f ∗ bkfbytes (γ :: bk) (l +ₗ o) fbs' ={{[γ]}}=∗
      ⌜list_slice o (length fbs') fbs = fbs' ∧ ∀ i, o ≤ i < o + length fbs' → f i = Some 1%nat⌝ ∗
      bkslots γ l fbs (λ i, if bytes_backend.in_range o (length fbs') i then None else f i) ∗
      bkfbytes bk (l +ₗ o) fbs'.
  Proof.
    iIntros (Hle Hf) "#S [C B]". iDestruct (bkslots_agree with "C B") as %Hag; [done|].
    have Hsl : list_slice o (length fbs') fbs = fbs'.
    { apply list_eq=> k. rewrite /list_slice.
      destruct (decide (k < length fbs')) as [Hk|Hk].
      - rewrite lookup_take // lookup_drop.
        destruct (lookup_lt_is_Some_2 fbs' k) as [fb' Hfb']; [lia|]. rewrite Hfb'.
        by destruct (Hag k fb' Hfb') as [-> _].
      - rewrite lookup_take_ge; [|lia]. rewrite lookup_ge_None_2 //. lia. }
    have H1 : ∀ i, o ≤ i < o + length fbs' → f i = Some 1%nat.
    { intros i Hi. destruct (lookup_lt_is_Some_2 fbs' (i - o)) as [fb' Hfb']; [lia|].
      destruct (Hag _ fb' Hfb') as [_ [k Hk]]. rewrite (_ : (o + (i - o))%nat = i) in Hk; [|lia].
      rewrite Hk. f_equal. by apply (Hf i (S k)). }
    iAssert (bkfbytes (γ :: bk) (l +ₗ o) (list_slice o (length fbs') fbs)) with "[B]" as "B";
      [by rewrite Hsl|].
    iMod (bkslots_exchange with "S [$C $B]") as "[C B]"; [lia|done|].
    rewrite Hsl. iModIntro. iFrame. by iPureIntro.
  Qed.
End xslots.

Section xframe.
  Context `{!typeG Σ}.

  (** The offset of the hole (as [pctx_hole_offset], which does not depend on the value), at the
      length [m] of the slice at the root ([pctx_nendm]). *)
  Fixpoint pctx_hoffsetm {𝔅 𝔄} (m: option nat) (K: pctx 𝔅 𝔄) : nat :=
    match K with
    | PHole => 0
    | @GPField _ _ _ 𝔄lb 𝔄 𝔄la L u _ K _ => struct_goffset L u (𝔄lb ++ 𝔄 :: 𝔄la) PMThin (length 𝔄lb) + pctx_hoffsetm None K
    | GPOwn _ _ _ | PUniq _ _ | PShr _ _ | PResUniq _ _ => 0
    | @PSum _ _ _ 𝔄l EL _ i _ K => enum_offset EL 𝔄l i + pctx_hoffsetm None K
    | @PUnionF _ _ _ 𝔄l UL _ _ i _ K => union_offset UL 𝔄l i + pctx_hoffsetm None K
    | POpened _ _ _ K => pctx_hoffsetm m K
    | PConcatL K _ px =>
        match m with
        | Some n => pctx_hoffsetm (Some (px_len px n `min` n)) K
        | None => pctx_hoffsetm None K
        end
    | PElem _ K | PAsArray _ _ _ K => pctx_hoffsetm None K
    | PAsSlice n _ K => pctx_hoffsetm (Some n) K
    | @PConcatR _ _ _ 𝔄' _ K px =>
        match m with
        | Some n => px_len px n * syn_bsize 𝔄' + pctx_hoffsetm (Some (n - px_len px n)) K
        | None => px_len px 0 * syn_bsize 𝔄' + pctx_hoffsetm None K
        end
    | @PSliceAt _ _ _ 𝔄' _ px _ K => px_len px 0 * syn_bsize 𝔄' + pctx_hoffsetm None K
    end%nat.
  Notation pctx_hoffset K := (pctx_hoffsetm None K).

  Lemma pctx_hole_offset_hoffsetm {𝔅 𝔄} m (K: pctx 𝔅 𝔄) x :
    pctx_nendm m K → (∀ n, m = Some n → syn_pmeta x = PMLen n) →
    pctx_hole_offset K x = pctx_hoffsetm m K.
  Proof.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l EL tyl i w K IH|𝔅 𝔄' κ K IH|
      𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄s K IH r0 px|𝔅 𝔄s l0 K IH px|𝔅 𝔄s w K IH|𝔅 𝔄s na Hn ty K IH|
      𝔅 𝔄l UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s lt0 pxS wS K IH] in m, x |- *;
      intros HK Hm; cbn [pctx_hole_offset pctx_hoffsetm pctx_nendm] in *.
    - done.
    - destruct HK as [Hd HK]. rewrite (IH None) //.
      rewrite (struct_goffset_field_static L u 𝔄lb 𝔄f 𝔄la la PMThin (syn_pmeta x)); [done|].
      by destruct (u && hnilb la && bool_decide _).
    - done.
    - by rewrite (IH None).
    - done.
    - done.
    - done.
    - destruct m as [n|].
      + have Hl : length x = n by have := Hm n eq_refl; cbn [syn_pmeta]; intros [= ?].
        rewrite (IH _ _ HK) //. intros n1 [= <-]. cbn [syn_pmeta]. by rewrite length_take Hl.
      + destruct HK as [He HK]. by rewrite (IH None).
    - destruct m as [n|].
      + have Hl : length x = n by have := Hm n eq_refl; cbn [syn_pmeta]; intros [= ?].
        rewrite Hl (IH _ _ HK) //. intros n1 [= <-]. cbn [syn_pmeta]. by rewrite length_drop Hl.
      + destruct HK as [He HK]. by rewrite (px_len_nend px _ 0 He) (IH None).
    - by rewrite (IH None).
    - rewrite (IH (Some na)) //. intros n1 [= <-]. cbn [syn_pmeta]. by rewrite length_array_to_list.
    - by rewrite (IH None).
    - by apply IH.
    - by rewrite (IH None).
    - destruct HK as [_ HK]. by rewrite (IH None).
  Qed.

  Lemma pctx_hole_offset_hoffset {𝔅 𝔄} (K: pctx 𝔅 𝔄) x :
    pctx_nend K → pctx_hole_offset K x = pctx_hoffset K.
  Proof. intros HK. by apply pctx_hole_offset_hoffsetm. Qed.

  (** At each field step of an unfolded union in the region, at the value [x] of the root, the
      [n] bytes of the hole fit in the field and are not exclusive bytes of the context of the
      field (at the value of the field). *)
  Fixpoint pctx_xfree {𝔅 𝔄} (K: pctx 𝔅 𝔄) : ~~𝔄 → blk_map → lpath → nat → Prop :=
    match K in pctx 𝔅 𝔄 return ~~𝔄 → blk_map → lpath → nat → Prop with
    | PHole => λ _ _ _ _, True
    | @GPField _ _ _ 𝔄lb 𝔄 𝔄la L u lb K la => λ x ζm q n,
        pctx_xfree K (phd (psepr x)) ζm (fcode (length 𝔄lb) ++ q) n
    | GPOwn _ _ _ | PUniq _ _ | PShr _ _ | PResUniq _ _ => λ _ _ _ _, True
    | PSum _ _ i _ K => λ x ζm q n,
        match psum_proj i x with Some y => pctx_xfree K y ζm (false :: q) n | None => True end
    | @PUnionF _ _ _ 𝔄l UL _ os i _ K => λ x ζm q n,
        match x.2 -!! i with
        | Some y => (pctx_hoffset K + n ≤ syn_bsize (𝔄l !!ₗ i))%nat ∧
            (∀ j, j < n → (pctx_hoffset K + j)%nat ∉ pctx_vexcl K y ζm (fcode i ++ q) (λ _, [])) ∧
            pctx_xfree K y ζm (fcode i ++ q) n
        | None => True
        end
    | POpened _ _ _ K => pctx_xfree K
    | PAsSlice _ _ K => λ xs ζm q n, pctx_xfree K (array_to_list xs) ζm (fcode 0 ++ q) n
    | PAsArray k _ w K => λ xs ζm q n, pctx_xfree K (parray_set k w xs) ζm (fcode 0 ++ q) n
    | PConcatL K _ px => λ xs ζm q n, pctx_xfree K (take (px_len px (length xs)) xs) ζm (fcode 0 ++ q) n
    | PConcatR _ K px => λ xs ζm q n, pctx_xfree K (drop (px_len px (length xs)) xs) ζm (fcode 1 ++ q) n
    | PElem w K => λ xs ζm q n, pctx_xfree K (hd w xs) ζm (fcode 0 ++ q) n
    | PSliceAt _ px w K => λ xs ζm q n, pctx_xfree K (nth (px_len px 0) xs w) ζm (fcode (px_len px 0) ++ q) n
    end.

  (** The fits of [pctx_xfree]. *)
  Fixpoint pctx_ufit {𝔅 𝔄} (K: pctx 𝔅 𝔄) (n: nat) : Prop :=
    match K with
    | PHole => True
    | @PUnionF _ _ _ 𝔄l UL _ _ i _ K => (pctx_hoffset K + n ≤ syn_bsize (𝔄l !!ₗ i))%nat ∧ pctx_ufit K n
    | GPOwn _ _ _ | PUniq _ _ | PShr _ _ | PResUniq _ _ => True
    | GPField _ _ _ K _ | PSum _ _ _ _ K | POpened _ _ _ K | PConcatL K _ _ | PConcatR _ K _
    | PElem _ K | PAsSlice _ _ K | PAsArray _ _ _ K | PSliceAt _ _ _ K => pctx_ufit K n
    end.

  Lemma pctx_xfree_ufit {𝔅 𝔄} (K: pctx 𝔅 𝔄) x ζm q n :
    pctx_in K x → pctx_xfree K x ζm q n → pctx_ufit K n.
  Proof.
    induction K in x, q |- *; cbn [pctx_in pctx_xfree pctx_ufit]; try done; try naive_solver.
    - destruct (psum_proj i x); naive_solver.
    - intros [_ Hin]. destruct (x.2 -!! i); naive_solver.
  Qed.

  Lemma elem_of_concat_lookup {A} (x: A) (ls: list (list A)) :
    x ∈ concat ls ↔ ∃ ys, (∃ j, ls !! j = Some ys) ∧ x ∈ ys.
  Proof.
    induction ls as [|l ls IH]; simpl.
    - split; [set_solver|]. by intros (ys & (j & ?) & _).
    - rewrite elem_of_app IH. split.
      + intros [Hx|(ys & (j & Hj) & Hx)]; [exists l; split; [by exists 0|done]|].
        exists ys. split; [by exists (S j)|done].
      + intros (ys & ([|j] & Hj) & Hx); simpl in Hj; [injection Hj as ->; by left|].
        right. exists ys. split; [by exists j|done].
  Qed.

  Local Lemma elem_of_concat_zip_mid {A} (f: nat → list A → list A) offsets (L1 L2: list (list A))
      M M' (P: nat → Prop) k :
    length L1 < length offsets →
    (∀ o, k ∈ f o M' ↔ k ∈ f o M ∨ P o) →
    k ∈ concat (zip_with f offsets (L1 ++ M' :: L2)) ↔
      k ∈ concat (zip_with f offsets (L1 ++ M :: L2)) ∨ ∃ o, offsets !! length L1 = Some o ∧ P o.
  Proof.
    intros Hl HM. rewrite !elem_of_concat_lookup. setoid_rewrite lookup_zip_with_Some.
    split.
    - intros (ys & (j & (o & L & -> & Ho & HL)) & Hk).
      destruct (decide (j = length L1)) as [->|Hne].
      + rewrite list_lookup_middle // in HL. injection HL as <-.
        apply HM in Hk as [Hk|Hk]; [left|right; by eauto].
        exists (f o M). split; [|done]. exists (length L1), o, M. by rewrite list_lookup_middle.
      + left. exists (f o L). split; [|done]. exists j, o, L. split_and!; [done|done|].
        destruct (decide (j < length L1)).
        * rewrite lookup_app_l // in HL. by rewrite lookup_app_l.
        * rewrite lookup_app_r in HL; [|lia]. rewrite lookup_app_r; [|lia].
          destruct (j - length L1)%nat as [|j'] eqn:Hj; [lia|]. done.
    - intros [(ys & (j & (o & L & -> & Ho & HL)) & Hk)|(o & Ho & HP)].
      + destruct (decide (j = length L1)) as [->|Hne].
        * rewrite list_lookup_middle // in HL. injection HL as <-.
          exists (f o M'). split; [|by apply HM; left]. exists (length L1), o, M'. by rewrite list_lookup_middle.
        * exists (f o L). split; [|done]. exists j, o, L. split_and!; [done|done|].
          destruct (decide (j < length L1)).
          -- rewrite lookup_app_l // in HL. by rewrite lookup_app_l.
          -- rewrite lookup_app_r in HL; [|lia]. rewrite lookup_app_r; [|lia].
             destruct (j - length L1)%nat as [|j'] eqn:Hj; [lia|]. done.
      + exists (f o M'). split; [|by apply HM; right]. exists (length L1), o, M'.
        by rewrite list_lookup_middle.
  Qed.

  Local Lemma elem_of_union_excl_insert UL 𝔄l (Xs: list (list nat)) (i: nat) A A' (Q: nat → Prop) k :
    i < length Xs → (∀ e, e ∈ A' ↔ e ∈ A ∨ Q e) →
    k ∈ union_excl UL 𝔄l (<[i := A']> Xs) ↔ k ∈ union_excl UL 𝔄l (<[i := A]> Xs) ∨
      ∃ e, Q e ∧ e < default 0%nat ((syn_bsize <$> 𝔄l) !! i) ∧ k = (union_offset UL 𝔄l i + e)%nat.
  Proof.
    intros Hi HA. rewrite /union_excl !elem_of_concat_lookup.
    split.
    - intros (ys & (j & Hj) & Hk). rewrite list_lookup_imap in Hj.
      apply fmap_Some_1 in Hj as (ks & Hks & ->).
      destruct (decide (j = i)) as [->|Hne].
      + rewrite list_lookup_insert // in Hks. injection Hks as <-.
        apply elem_of_list_fmap in Hk as (e & -> & He). apply elem_of_list_filter in He as [Hlt He].
        apply HA in He as [He|He].
        * left. eexists. split; [exists i; by rewrite list_lookup_imap list_lookup_insert|].
          apply elem_of_list_fmap. exists e. split; [done|]. by apply elem_of_list_filter.
        * right. by exists e.
      + left. rewrite list_lookup_insert_ne // in Hks.
        eexists. split; [exists j; by rewrite list_lookup_imap list_lookup_insert_ne // Hks|done].
    - intros [(ys & (j & Hj) & Hk)|(e & HQ & Hlt & ->)].
      + rewrite list_lookup_imap in Hj. apply fmap_Some_1 in Hj as (ks & Hks & ->).
        destruct (decide (j = i)) as [->|Hne].
        * rewrite list_lookup_insert // in Hks. injection Hks as <-.
          apply elem_of_list_fmap in Hk as (e & -> & He). apply elem_of_list_filter in He as [Hlt He].
          eexists. split; [exists i; by rewrite list_lookup_imap list_lookup_insert|].
          apply elem_of_list_fmap. exists e. split; [done|]. apply elem_of_list_filter.
          split; [done|]. apply HA. by left.
        * rewrite list_lookup_insert_ne // in Hks.
          eexists. split; [exists j; by rewrite list_lookup_imap list_lookup_insert_ne // Hks|done].
      + eexists. split; [exists i; by rewrite list_lookup_imap list_lookup_insert|].
        apply elem_of_list_fmap. exists e. split; [done|]. apply elem_of_list_filter.
        split; [done|]. apply HA. by right.
  Qed.

  Local Lemma elem_of_fmap_add (o k: nat) (L L': list nat) (Q: nat → Prop) :
    (∀ e, e ∈ L' ↔ e ∈ L ∨ Q e) →
    k ∈ (λ e, o + e)%nat <$> L' ↔ k ∈ (λ e, o + e)%nat <$> L ∨ ∃ e, Q e ∧ k = (o + e)%nat.
  Proof.
    intros HL. rewrite !elem_of_list_fmap. split.
    - intros (e & -> & He). apply HL in He as [He|He]; [left; by exists e|right; by exists e].
    - intros [(e & -> & He)|(e & He & ->)]; exists e; (split; [done|]); apply HL; by [left|right].
  Qed.

  Local Lemma llookup_lookup' {A} (xl: list A) (j: fin (length xl)) : xl !! fin_to_nat j = Some (xl !!ₗ j).
  Proof. induction xl as [|x xl IH]; inv_fin j; [done|]. intros j. apply IH. Qed.

  Local Lemma struct_goffsets_lookup L u (𝔄l: syn_typel) j :
    j < length 𝔄l → struct_goffsets L u 𝔄l PMThin !! j = Some (struct_goffset L u 𝔄l PMThin j).
  Proof.
    intros Hj. rewrite (_ : struct_goffset L u 𝔄l PMThin j = default 0%nat (struct_goffsets L u 𝔄l PMThin !! j));
      [|rewrite /struct_goffset /struct_goffsets /struct_offset; by destruct u].
    destruct (struct_goffsets L u 𝔄l PMThin !! j) eqn:E; [done|].
    apply lookup_ge_None in E. rewrite length_struct_goffsets in E. lia.
  Qed.

  Local Lemma ex_regroup (X: list nat) (o h k: nat) :
    (∃ e, (∃ j, j ∈ X ∧ e = (h + j)%nat) ∧ k = (o + e)%nat) ↔ ∃ j, j ∈ X ∧ k = (o + h + j)%nat.
  Proof.
    split; [intros (e & (j & Hj & ->) & ->); exists j; split; [done|lia]|].
    intros (j & Hj & ->). exists (h + j)%nat. split; [by exists j|lia].
  Qed.

  Local Ltac fin_ex := split; intros [?|(j & ? & ->)];
    [by left|right; exists j; split; [done|lia]|by left|right; exists j; split; [done|lia]].

  Local Lemma length_hvexcl {𝔅l} (lts: hlist lty 𝔅l) rs : length (hvexcl lts rs) = length 𝔅l.
  Proof. apply length_hcmap. Qed.

  Local Lemma length_ults_vexcl {𝔅l} (lts: hlist (λ 𝔅, option (lty 𝔅)) 𝔅l) rs :
    length (ults_vexcl lts rs) = length 𝔅l.
  Proof. apply length_hcmap. Qed.

  (** The static exclusive bytes of a context of a region (those bounded by the views of the
      unions, [view_union]) at exclusive bytes [X] of the hole (which fit in the fields of the
      unions of the region), at a length [mx] of the root: those at no exclusive bytes, and [X]
      at the offset of the hole. *)
  Lemma elem_of_pctx_sexcl {𝔅 𝔄} mx (K: pctx 𝔅 𝔄) X n :
    pctx_in_region K → pctx_nendm mx K → pctx_ufit K n → (∀ j, j ∈ X → j < n) →
    ∀ k, k ∈ pctx_sexcl mx K (λ _, X) ↔ k ∈ pctx_sexcl mx K (λ _, []) ∨ ∃ j, j ∈ X ∧ k = (pctx_hoffsetm mx K + j)%nat.
  Proof.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l EL tyl i w K IH|𝔅 𝔄' κ K IH|
      𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄s K IH r0 px|𝔅 𝔄s l0 K IH px|𝔅 𝔄s w K IH|𝔅 𝔄s na Hn ty K IH|
      𝔅 𝔄l UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s lt0 pxS wS K IH] in mx |- *;
      intros Hreg Hne Hfit HX k; cbn [pctx_sexcl pctx_hoffsetm pctx_in_region pctx_ufit pctx_nendm] in *; try done;
      try destruct Hne as [Hpx Hne].
    - split; [intros Hk; right; by exists k|]. intros [Hk|(j & Hj & ->)]; [set_solver|done].
    - rewrite (elem_of_concat_zip_mid _ _ _ _ (pctx_sexcl None K (λ _, [])) _
        (λ o, ∃ e, (∃ j, j ∈ X ∧ e = (pctx_hoffset K + j)%nat) ∧ k = (o + e)%nat)); last first.
      { intros o. apply elem_of_fmap_add. by apply IH. }
      { rewrite length_hcmap length_struct_goffsets length_app /=. lia. }
      rewrite length_hcmap (struct_goffsets_lookup L u (𝔄lb ++ 𝔄f :: 𝔄la)); [|rewrite length_app /=; lia].
      split; intros [?|Hx]; [by left| |by left|]; right.
      + destruct Hx as (o & [= <-] & Hx). rewrite ex_regroup in Hx. destruct Hx as (j & Hj & ->).
        exists j. split; [done|lia].
      + destruct Hx as (j & Hj & ->). eexists. split; [done|]. rewrite ex_regroup. exists j. split; [done|lia].
    - rewrite (elem_of_fmap_add _ _ (pctx_sexcl None K (λ _, [])) _ (λ e, ∃ j, j ∈ X ∧ e = (pctx_hoffset K + j)%nat));
        [|by apply IH]. rewrite ex_regroup. fin_ex.
    - destruct mx; cbn [pctx_sexcl pctx_svexcl pctx_hoffsetm pctx_nendm] in Hne |- *; [|destruct Hne as [_ Hne]];
        rewrite !elem_of_app (IH _ Hreg Hne Hfit HX k); tauto.
    - destruct mx as [n0|]; cbn [pctx_sexcl pctx_svexcl pctx_hoffsetm pctx_nendm] in Hne |- *; [|destruct Hne as [Hpx Hne]];
        [rewrite !elem_of_app (elem_of_fmap_add _ _ (pctx_sexcl _ K (λ _, [])) _
          (λ e, ∃ j, j ∈ X ∧ e = (pctx_hoffsetm (Some (n0 - px_len px n0)) K + j)%nat)); [|by apply IH]
        |rewrite !elem_of_app (elem_of_fmap_add _ _ (pctx_sexcl _ K (λ _, [])) _
          (λ e, ∃ j, j ∈ X ∧ e = (pctx_hoffset K + j)%nat)); [|by apply IH]]; rewrite ex_regroup;
        (split; [intros [?|[?|(j & ? & ->)]]|intros [[?|?]|(j & ? & ->)]];
          try (by left; left); try (by left; right); try (by left); try (by right; left);
          right; try right; exists j; split; [done|lia|done|lia]).
    - have E : ∀ Y, concat ((λ j, (λ k', j * syn_bsize 𝔄s + k')%nat <$> pctx_sexcl None K Y) <$> seq 0 1) =
          pctx_sexcl None K Y.
      { intros Y. rewrite /= app_nil_r. apply list_fmap_id. }
      rewrite !E. by apply IH.
    - by apply IH.
    - destruct Hfit as [Hf Hfit].
      rewrite (elem_of_union_excl_insert UL 𝔄l (ults_excl os) i (pctx_sexcl None K (λ _, [])) (pctx_sexcl None K (λ _, X))
        (λ e, ∃ j, j ∈ X ∧ e = (pctx_hoffset K + j)%nat)); [|rewrite /ults_excl length_hcmap; apply fin_to_nat_lt|by apply IH].
      rewrite list_lookup_fmap llookup_lookup' /=.
      split; intros [?|Hx]; [by left| |by left|]; right.
      + destruct Hx as (e & (j & Hj & ->) & _ & ->). exists j. split; [done|lia].
      + destruct Hx as (j & Hj & ->). exists (pctx_hoffset K + j)%nat. have := HX j Hj.
        split; [by exists j|]. split; [lia|lia].
    - by apply IH.
    - by apply IH.
    - enough (Hs : ∀ k, k ∈ (λ k, px_len pxS 0 * syn_bsize 𝔄s + k)%nat <$> pctx_sexcl None K (λ _, X) ↔
          k ∈ (λ k, px_len pxS 0 * syn_bsize 𝔄s + k)%nat <$> pctx_sexcl None K (λ _, []) ∨
          ∃ j, j ∈ X ∧ k = (px_len pxS 0 * syn_bsize 𝔄s + pctx_hoffset K + j)%nat).
      { destruct mx; [rewrite !elem_of_app Hs; tauto|apply Hs]. }
      intros k'. rewrite (elem_of_fmap_add _ _ (pctx_sexcl None K (λ _, [])) _
        (λ e, ∃ j, j ∈ X ∧ e = (pctx_hoffset K + j)%nat)); [|by apply IH]. rewrite ex_regroup. fin_ex.
  Qed.

  Lemma elem_of_pctx_excl {𝔅 𝔄} (K: pctx 𝔅 𝔄) X n :
    pctx_in_region K → pctx_nend K → pctx_ufit K n → (∀ j, j ∈ X → j < n) →
    ∀ k, k ∈ pctx_excl K (λ _, X) ↔ k ∈ pctx_excl K (λ _, []) ∨ ∃ j, j ∈ X ∧ k = (pctx_hoffset K + j)%nat.
  Proof. apply elem_of_pctx_sexcl. Qed.

  (** The exclusive bytes of a context of a region at exclusive bytes [X] of the hole (which fit
      in the fields of the unions of the region), at a length [mx] and a value [x] of the root
      (of the variants of the context): those at no exclusive bytes, and [X] at the offset of
      the hole. *)
  Lemma elem_of_pctx_svexcl {𝔅 𝔄} mx (K: pctx 𝔅 𝔄) x ζm q X n :
    pctx_in_region K → pctx_nendm mx K → pctx_ufit K n → (∀ j, j ∈ X → j < n) → pctx_in K x →
    ∀ k, k ∈ pctx_svexcl mx K x ζm q (λ _, X) ↔
      k ∈ pctx_svexcl mx K x ζm q (λ _, []) ∨ ∃ j, j ∈ X ∧ k = (pctx_hoffsetm mx K + j)%nat.
  Proof.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l EL tyl i w K IH|𝔅 𝔄' κ K IH|
      𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄s K IH r0 px|𝔅 𝔄s l0 K IH px|𝔅 𝔄s w K IH|𝔅 𝔄s na Hn ty K IH|
      𝔅 𝔄l UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s lt0 pxS wS K IH] in mx, x, q |- *;
      intros Hreg Hne Hfit HX Hin k;
      cbn [pctx_svexcl pctx_hoffsetm pctx_in_region pctx_ufit pctx_nendm pctx_in] in *; try done;
      try destruct Hne as [Hpx Hne].
    - split; [intros Hk; right; by exists k|]. intros [Hk|(j & Hj & ->)]; [set_solver|done].
    - rewrite (elem_of_concat_zip_mid _ _ _ _
        (pctx_svexcl None K (phd (psepr x)) ζm (fcode (length 𝔄lb) ++ q) (λ _, [])) _
        (λ o, ∃ e, (∃ j, j ∈ X ∧ e = (pctx_hoffset K + j)%nat) ∧ k = (o + e)%nat)); last first.
      { intros o. apply elem_of_fmap_add. by apply IH. }
      { rewrite length_hvexcl length_struct_goffsets length_app /=. lia. }
      rewrite length_hvexcl (struct_goffsets_lookup L u (𝔄lb ++ 𝔄f :: 𝔄la)); [|rewrite length_app /=; lia].
      split; intros [?|Hx]; [by left| |by left|]; right.
      + destruct Hx as (o & [= <-] & Hx). rewrite ex_regroup in Hx. destruct Hx as (j & Hj & ->).
        exists j. split; [done|lia].
      + destruct Hx as (j & Hj & ->). eexists. split; [done|]. rewrite ex_regroup. exists j. split; [done|lia].
    - destruct (psum_proj i x) as [y|]; [|done].
      rewrite (elem_of_fmap_add _ _ (pctx_svexcl None K y ζm (false :: q) (λ _, [])) _
        (λ e, ∃ j, j ∈ X ∧ e = (pctx_hoffset K + j)%nat)); [|by apply IH]. rewrite ex_regroup. fin_ex.
    - destruct Hin as (_ & _ & _ & _ & Hin).
      destruct mx; cbn [pctx_sexcl pctx_svexcl pctx_hoffsetm pctx_nendm] in Hne |- *; [|destruct Hne as [_ Hne]];
        rewrite !elem_of_app (IH _ _ _ Hreg Hne Hfit HX Hin k); tauto.
    - destruct Hin as (_ & _ & _ & _ & Hin).
      destruct mx as [n0|]; cbn [pctx_sexcl pctx_svexcl pctx_hoffsetm pctx_nendm] in Hne |- *; [|destruct Hne as [Hpx Hne]];
        [rewrite !elem_of_app (elem_of_fmap_add _ _ (pctx_svexcl _ K _ ζm _ (λ _, [])) _
          (λ e, ∃ j, j ∈ X ∧ e = (pctx_hoffsetm (Some (n0 - px_len px n0)) K + j)%nat)); [|by apply IH]
        |rewrite !elem_of_app (elem_of_fmap_add _ _ (pctx_svexcl _ K _ ζm _ (λ _, [])) _
          (λ e, ∃ j, j ∈ X ∧ e = (pctx_hoffset K + j)%nat)); [|by apply IH]]; rewrite ex_regroup;
        (split; [intros [?|[?|(j & ? & ->)]]|intros [[?|?]|(j & ? & ->)]];
          try (by left; left); try (by left; right); try (by left); try (by right; left);
          right; try right; exists j; split; [done|lia|done|lia]).
    - destruct Hin as [_ Hin].
      have E : ∀ Y, concat ((λ j, (λ k', j * syn_bsize 𝔄s + k')%nat <$>
          pctx_svexcl None K (hd w x) ζm (fcode 0 ++ q) Y) <$> seq 0 1) =
          pctx_svexcl None K (hd w x) ζm (fcode 0 ++ q) Y.
      { intros Y. rewrite /= app_nil_r. apply list_fmap_id. }
      rewrite !E. by apply IH.
    - destruct Hin as [_ Hin]. by apply IH.
    - destruct Hfit as [Hf Hfit]. destruct Hin as [_ Hin].
      destruct (x.2 -!! i) as [y|]; [|done].
      rewrite (elem_of_union_excl_insert UL 𝔄l (ults_vexcl os (uentries_rfn os ζm q x.2)) i
        (pctx_svexcl None K y ζm (fcode i ++ q) (λ _, [])) (pctx_svexcl None K y ζm (fcode i ++ q) (λ _, X))
        (λ e, ∃ j, j ∈ X ∧ e = (pctx_hoffset K + j)%nat));
        [|rewrite length_ults_vexcl; apply fin_to_nat_lt|by apply IH].
      rewrite list_lookup_fmap llookup_lookup' /=.
      split; intros [?|Hx]; [by left| |by left|]; right.
      + destruct Hx as (e & (j & Hj & ->) & _ & ->). exists j. split; [done|lia].
      + destruct Hx as (j & Hj & ->). exists (pctx_hoffset K + j)%nat. have := HX j Hj.
        split; [by exists j|]. split; [lia|lia].
    - by apply IH.
    - destruct Hin as [_ Hin]. by apply IH.
    - destruct Hin as (_ & _ & Hin).
      enough (Hs : ∀ k, k ∈ (λ k, px_len pxS 0 * syn_bsize 𝔄s + k)%nat <$>
            pctx_svexcl None K (nth (px_len pxS 0) x wS) ζm (fcode (px_len pxS 0) ++ q) (λ _, X) ↔
          k ∈ (λ k, px_len pxS 0 * syn_bsize 𝔄s + k)%nat <$>
            pctx_svexcl None K (nth (px_len pxS 0) x wS) ζm (fcode (px_len pxS 0) ++ q) (λ _, []) ∨
          ∃ j, j ∈ X ∧ k = (px_len pxS 0 * syn_bsize 𝔄s + pctx_hoffset K + j)%nat).
      { destruct mx; [rewrite !elem_of_app Hs; tauto|apply Hs]. }
      intros k'. rewrite (elem_of_fmap_add _ _
        (pctx_svexcl None K (nth (px_len pxS 0) x wS) ζm (fcode (px_len pxS 0) ++ q) (λ _, [])) _
        (λ e, ∃ j, j ∈ X ∧ e = (pctx_hoffset K + j)%nat)); [|by apply IH]. rewrite ex_regroup. fin_ex.
  Qed.

  Lemma elem_of_pctx_vexcl {𝔅 𝔄} (K: pctx 𝔅 𝔄) x ζm q X n :
    pctx_in_region K → pctx_nend K → pctx_ufit K n → (∀ j, j ∈ X → j < n) → pctx_in K x →
    ∀ k, k ∈ pctx_vexcl K x ζm q (λ _, X) ↔
      k ∈ pctx_vexcl K x ζm q (λ _, []) ∨ ∃ j, j ∈ X ∧ k = (pctx_hoffset K + j)%nat.
  Proof. apply elem_of_pctx_svexcl. Qed.

  Local Lemma imap_insert' {A B} (f: nat → A → B) (L: list A) i x :
    imap f (<[i := x]> L) = <[i := f i x]> (imap f L).
  Proof. induction L as [|y L IH] in i, f |- *; destruct i; simpl; rewrite ?IH; done. Qed.

  Local Lemma concat_insert_perm {A} (L: list (list A)) i (M M' Z: list A) :
    i < length L → M' ≡ₚ M ++ Z → concat (<[i := M']> L) ≡ₚ concat (<[i := M]> L) ++ Z.
  Proof.
    intros Hi HM. rewrite !insert_take_drop // !concat_app /= HM -!app_assoc.
    apply Permutation_app_head, Permutation_app_head, Permutation_app_comm.
  Qed.

  Local Lemma concat_zip_mid_perm {A} (f: nat → list A → list A) offsets (L1 L2: list (list A))
      M M' Z o :
    offsets !! length L1 = Some o → f o M' ≡ₚ f o M ++ Z →
    concat (zip_with f offsets (L1 ++ M' :: L2)) ≡ₚ concat (zip_with f offsets (L1 ++ M :: L2)) ++ Z.
  Proof.
    intros Ho HM. rewrite !zip_with_app_r.
    have Hd := lookup_drop offsets (length L1) 0. rewrite Nat.add_0_r Ho in Hd.
    destruct (drop (length L1) offsets) as [|o' offsets'] eqn:E; [done|]. injection Hd as ->.
    rewrite /= !concat_app /= HM -!app_assoc.
    apply Permutation_app_head, Permutation_app_head, Permutation_app_comm.
  Qed.

  Local Lemma filter_all_id {A} (P: A → Prop) `{∀ x, Decision (P x)} (L: list A) :
    (∀ x, x ∈ L → P x) → filter P L = L.
  Proof.
    induction L as [|a L IH]; intros HL; [done|]. rewrite filter_cons decide_True; [|set_solver].
    f_equal. apply IH. set_solver.
  Qed.

  Local Lemma fmap_add_add (o h: nat) (X: list nat) :
    (λ k, o + k)%nat <$> ((λ j, h + j)%nat <$> X) = (λ j, o + h + j)%nat <$> X.
  Proof. induction X as [|a X IH]; simpl; [done|]. f_equal; [lia|done]. Qed.

  Local Lemma fmap_add_0 (X: list nat) : (λ j, 0 + j)%nat <$> X = X.
  Proof. induction X as [|a X IH]; simpl; [done|]. by f_equal. Qed.

  Local Lemma union_excl_insert_perm UL 𝔄l (Xs: list (list nat)) (i: nat) A A' Z :
    i < length Xs → A' ≡ₚ A ++ Z → (∀ e, e ∈ Z → e < default 0%nat ((syn_bsize <$> 𝔄l) !! i)) →
    union_excl UL 𝔄l (<[i := A']> Xs) ≡ₚ
      union_excl UL 𝔄l (<[i := A]> Xs) ++ ((λ e, union_offset UL 𝔄l i + e)%nat <$> Z).
  Proof.
    intros Hi HA HZ. rewrite /union_excl !imap_insert'.
    apply concat_insert_perm; [by rewrite length_imap|]. cbv beta.
    rewrite HA filter_app fmap_app (filter_all_id _ Z HZ). done.
  Qed.

  (** The exclusive bytes of a context of a region at exclusive bytes [X'] of the hole, a
      permutation of [X] and [Z] (where [Z] fits in the fields of the unions of the region), at a
      length [mx] and a value [x] of the root (of the variants of the context), as a list: those
      at [X], and [Z] at the offset of the hole. *)
  Lemma pctx_svexcl_app {𝔅 𝔄} mx (K: pctx 𝔅 𝔄) x ζm q X X' Z n :
    pctx_in_region K → pctx_nendm mx K → pctx_ufit K n → (∀ j, j ∈ Z → j < n) → pctx_in K x →
    X' ≡ₚ X ++ Z →
    pctx_svexcl mx K x ζm q (λ _, X') ≡ₚ
      pctx_svexcl mx K x ζm q (λ _, X) ++ ((λ j, pctx_hoffsetm mx K + j)%nat <$> Z).
  Proof.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l EL tyl i w K IH|𝔅 𝔄' κ K IH|
      𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄s K IH r0 px|𝔅 𝔄s l0 K IH px|𝔅 𝔄s w K IH|𝔅 𝔄s na Hn ty K IH|
      𝔅 𝔄l UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s lt0 pxS wS K IH] in mx, x, q |- *;
      intros Hreg Hne Hfit HZ Hin HX;
      cbn [pctx_svexcl pctx_hoffsetm pctx_in_region pctx_ufit pctx_nendm pctx_in] in *; try done;
      try destruct Hne as [Hpx Hne].
    - by rewrite fmap_add_0.
    - eapply concat_zip_mid_perm.
      + rewrite length_hvexcl (struct_goffsets_lookup L u (𝔄lb ++ 𝔄f :: 𝔄la)); [done|rewrite length_app /=; lia].
      + cbv beta. rewrite (IH _ _ _ Hreg Hne Hfit HZ Hin HX) fmap_app fmap_add_add. done.
    - destruct (psum_proj i x) as [y|]; [|done].
      by rewrite (IH _ _ _ Hreg Hne Hfit HZ Hin HX) fmap_app fmap_add_add.
    - destruct Hin as (_ & _ & _ & _ & Hin).
      destruct mx; cbn [pctx_sexcl pctx_svexcl pctx_hoffsetm pctx_nendm] in Hne |- *; [|destruct Hne as [_ Hne]];
        rewrite (IH _ _ _ Hreg Hne Hfit HZ Hin HX); by rewrite -!app_assoc (Permutation_app_comm (_ <$> Z)).
    - destruct Hin as (_ & _ & _ & _ & Hin).
      destruct mx as [n0|]; cbn [pctx_sexcl pctx_svexcl pctx_hoffsetm pctx_nendm] in Hne |- *; [|destruct Hne as [Hpx Hne]];
        by rewrite (IH _ _ _ Hreg Hne Hfit HZ Hin HX) fmap_app fmap_add_add app_assoc.
    - destruct Hin as [_ Hin].
      have E : ∀ Y, concat ((λ j, (λ k', j * syn_bsize 𝔄s + k')%nat <$>
          pctx_svexcl None K (hd w x) ζm (fcode 0 ++ q) Y) <$> seq 0 1) =
          pctx_svexcl None K (hd w x) ζm (fcode 0 ++ q) Y.
      { intros Y. rewrite /= app_nil_r. apply list_fmap_id. }
      rewrite !E. by apply IH.
    - destruct Hin as [_ Hin]. by apply IH.
    - destruct Hfit as [Hf Hfit]. destruct Hin as [_ Hin].
      destruct (x.2 -!! i) as [y|]; [|done].
      rewrite (union_excl_insert_perm UL 𝔄l (ults_vexcl os (uentries_rfn os ζm q x.2)) i
        (pctx_svexcl None K y ζm (fcode i ++ q) (λ _, X)) (pctx_svexcl None K y ζm (fcode i ++ q) (λ _, X'))
        ((λ j, pctx_hoffset K + j)%nat <$> Z)).
      + by rewrite fmap_add_add.
      + rewrite length_ults_vexcl. apply fin_to_nat_lt.
      + by apply IH.
      + intros e (j & -> & Hj)%elem_of_list_fmap. rewrite list_lookup_fmap llookup_lookup' /=.
        have := HZ j Hj. lia.
    - by apply IH.
    - destruct Hin as [_ Hin]. by apply IH.
    - destruct Hin as (_ & _ & Hin).
      destruct mx; rewrite (IH _ _ _ Hreg Hne Hfit HZ Hin HX) fmap_app fmap_add_add;
        [rewrite -!app_assoc; apply Permutation_app_head, Permutation_app_comm|done].
  Qed.

  (** The same at [X = []]. *)
  Lemma pctx_svexcl_perm {𝔅 𝔄} mx (K: pctx 𝔅 𝔄) x ζm q X n :
    pctx_in_region K → pctx_nendm mx K → pctx_ufit K n → (∀ j, j ∈ X → j < n) → pctx_in K x →
    pctx_svexcl mx K x ζm q (λ _, X) ≡ₚ
      pctx_svexcl mx K x ζm q (λ _, []) ++ ((λ j, pctx_hoffsetm mx K + j)%nat <$> X).
  Proof. intros. by apply (pctx_svexcl_app mx K x ζm q [] X X n). Qed.

  Lemma pctx_vexcl_perm {𝔅 𝔄} (K: pctx 𝔅 𝔄) x ζm q X n :
    pctx_in_region K → pctx_nend K → pctx_ufit K n → (∀ j, j ∈ X → j < n) → pctx_in K x →
    pctx_vexcl K x ζm q (λ _, X) ≡ₚ pctx_vexcl K x ζm q (λ _, []) ++ ((λ j, pctx_hoffset K + j)%nat <$> X).
  Proof. apply pctx_svexcl_perm. Qed.

  (** The exclusive bytes of such a context have no repetitions iff those at no exclusive bytes
      of the hole and [X] have none, and [X] at the offset of the hole is apart from the former. *)
  Lemma pctx_vexcl_nodup {𝔅 𝔄} (K: pctx 𝔅 𝔄) x ζm q X n :
    pctx_in_region K → pctx_nend K → pctx_ufit K n → (∀ j, j ∈ X → j < n) → pctx_in K x →
    NoDup (pctx_vexcl K x ζm q (λ _, X)) ↔
      NoDup (pctx_vexcl K x ζm q (λ _, [])) ∧ NoDup X ∧
        ∀ j, j ∈ X → (pctx_hoffset K + j)%nat ∉ pctx_vexcl K x ζm q (λ _, []).
  Proof.
    intros Hreg Hne Hfit HX Hin. rewrite (pctx_vexcl_perm K x ζm q X n) // NoDup_app. split.
    - intros (H1 & H2 & H3). split_and!; [done| |].
      + by eapply NoDup_fmap_1.
      + intros j Hj Hin'. apply (H2 _ Hin'). apply elem_of_list_fmap. by exists j.
    - intros (H1 & H2 & H3). split_and!; [done| |].
      + intros k Hk (j & -> & Hj)%elem_of_list_fmap. by apply (H3 j).
      + apply NoDup_fmap_2_strong; [|done]. intros ?? _ _. lia.
  Qed.

  (** The exclusive bytes of the field [i] of a union with distinct exclusive bytes per valid
      field, changed. *)
  Lemma uxnd_insert vm (Xs: list (list nat)) (i: nat) A A' :
    (vm !! i = Some true → NoDup A → NoDup A') → uxnd vm (<[i := A]> Xs) → uxnd vm (<[i := A']> Xs).
  Proof.
    intros HA Hu j ks Hj Hks. apply list_lookup_insert_Some in Hks as [(<- & <- & Hlt)|(Hne & Hks)].
    - apply HA; [done|]. apply (Hu i A Hj). by rewrite list_lookup_insert.
    - apply (Hu j ks Hj). by rewrite list_lookup_insert_ne.
  Qed.

  Lemma pctx_thin_ptr_hoffsetm {𝔅 𝔄} m (K: pctx 𝔅 𝔄) n x l :
    pctx_in_region K → pctx_nendm m K → (∀ n', m = Some n' → syn_pmeta x = PMLen n') →
    pctx_thin_ptr K n x l = l +ₗ pctx_hoffsetm m K.
  Proof.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l EL tyl i w K IH|𝔅 𝔄' κ K IH|
      𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄s K IH r0 px|𝔅 𝔄s l0 K IH px|𝔅 𝔄s w K IH|𝔅 𝔄s na Hn ty K IH|
      𝔅 𝔄l UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s lt0 pxS wS K IH] in m, x, l |- *;
      intros Hr HK Hm; cbn [pctx_thin_ptr pctx_hoffsetm pctx_nendm pctx_in_region] in *; try done.
    - by rewrite shift_thin_ptr_0_nat.
    - destruct HK as [Hd HK].
      rewrite (IH None) // (struct_goffset_field_static L u 𝔄lb 𝔄f 𝔄la la (syn_pmeta x) PMThin);
        [by rewrite shift_thin_ptr_assoc_nat|by destruct (u && hnilb la && bool_decide _)].
    - by rewrite (IH None) // shift_thin_ptr_assoc_nat.
    - destruct m as [n1|].
      + have Hl : length x = n1 by have := Hm n1 eq_refl; cbn [syn_pmeta]; intros [= ?].
        rewrite (IH _ _ _ Hr HK) //. intros n2 [= <-]. cbn [syn_pmeta]. by rewrite length_take Hl.
      + destruct HK as [He HK]. by rewrite (IH None).
    - destruct m as [n1|].
      + have Hl : length x = n1 by have := Hm n1 eq_refl; cbn [syn_pmeta]; intros [= ?].
        rewrite Hl (IH _ _ _ Hr HK) ?shift_thin_ptr_assoc_nat //.
        intros n2 [= <-]. cbn [syn_pmeta]. by rewrite length_drop Hl.
      + destruct HK as [He HK]. by rewrite (px_len_nend px _ 0 He) (IH None) // shift_thin_ptr_assoc_nat.
    - by rewrite (IH None).
    - rewrite (IH (Some na)) //. intros n2 [= <-]. cbn [syn_pmeta]. by rewrite length_array_to_list.
    - by rewrite (IH None) // shift_thin_ptr_assoc_nat.
    - by apply IH.
    - by rewrite (IH None).
    - destruct HK as [_ HK]. by rewrite (IH None) // shift_thin_ptr_assoc_nat.
  Qed.

  Lemma pctx_thin_ptr_hoffset {𝔅 𝔄} (K: pctx 𝔅 𝔄) n x l :
    pctx_in_region K → pctx_nend K → pctx_thin_ptr K n x l = l +ₗ pctx_hoffset K.
  Proof. intros Hr HK. by apply pctx_thin_ptr_hoffsetm. Qed.

  Local Lemma filter_empty_all {A} (P: A → Prop) `{∀ x, Decision (P x)} (l: list A) :
    (∀ b, b ∈ l → ¬ P b) → filter P l = [].
  Proof.
    induction l as [|b l IH]; intros Hall; [done|]. rewrite filter_cons decide_False; [|set_solver].
    apply IH. set_solver.
  Qed.

  Local Lemma length_filter_unique {A} (P: A → Prop) `{∀ x, Decision (P x)} (l: list A) a :
    NoDup l → a ∈ l → P a → (∀ b, b ∈ l → P b → b = a) → length (filter P l) = 1%nat.
  Proof.
    induction l as [|b l IH]; intros Hnd Ha HPa Hu; [set_solver|].
    apply NoDup_cons in Hnd as [Hb Hnd]. rewrite filter_cons.
    apply elem_of_cons in Ha as [<-|Ha].
    - rewrite decide_True //= filter_empty_all //. intros c Hc HPc.
      have := Hu c ltac:(set_solver) HPc. intros ->. done.
    - destruct (decide (P b)) as [HPb|HPb].
      + have := Hu b ltac:(set_solver) HPb. intros ->. done.
      + apply IH; [done|done|done|]. intros c Hc. apply Hu. set_solver.
  Qed.

  (** At a field of a union whose other fields are invalid, a byte of the field is covered once. *)
  Lemma ucover_nosibs {F: syn_type → Type} UL {𝔄l} (os: hlist (λ 𝔄, option (F 𝔄)) 𝔄l) i k :
    unosibs os i → (union_offset UL 𝔄l i ≤ k < union_offset UL 𝔄l i + syn_bsize (𝔄l !!ₗ i))%nat →
    ucover UL 𝔄l (uf_pat os i) k = 1%nat.
  Proof.
    intros Hn Hk. apply (length_filter_unique _ _ i); [apply NoDup_fin_enum|apply elem_of_fin_enum| |].
    - split; [|done]. rewrite /uf_pat list_lookup_insert //. rewrite length_hcmap. apply fin_to_nat_lt.
    - intros j _ [Hj _]. by apply (uf_pat_nosibs_only os i j).
  Qed.

  (** The exchange: the bytes of the hole at its backend, with the counters at count 1 of the
      unions of the region (the frame at no exclusive bytes of the hole), give the bytes at the
      backend of the root, and the frame at the whole range of the hole as exclusive bytes. *)
  Lemma pctx_obgownb_xexch {iv: bool} {o v: bool} {𝔅 𝔄} (K: pctx 𝔅 𝔄) E bk n pm m x ζm q r tπh bkh
      tπ d g tid l n0 fbs :
    ↑bkN ⊆ E → pctx_in_region K → PctxUExcl K → pctx_tpmok K → pm = syn_pmeta (pctx_get K x) →
    (∀ π, length (bt_bytes (tπh π)) = length fbs) →
    bk_wf bk -∗
    pctx_obgownb bk o v iv K n pm m x ζm q r tπh (λ _, []) bkh tπ d g tid l -∗
    bkfbytes bkh (pctx_thin_ptr K n0 x l) fbs ={E}=∗
    ⌜pctx_xfree K x ζm q (length fbs)⌝ ∗
    pctx_obgownb bk o v iv K n pm m x ζm q r tπh (λ _, seq 0 (length fbs)) bkh tπ d g tid l ∗
    bkfbytes bk (pctx_thin_ptr K n0 x l) fbs.
  Proof.
    intros HE. induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l EL tyl i w K IH|𝔅 𝔄' κ K IH|
      𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄s K IH r0 px|𝔅 𝔄s l0 K IH px|𝔅 𝔄s w K IH|𝔅 𝔄s na Hn ty K IH|
      𝔅 𝔄l UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s lt0 pxS wS K IH]
      in bk, v, iv, m, x, q, r, tπh, tπ, d, l |- *;
      intros Hreg HK Htm Hpg Hlh; iIntros "#BK Fr B"; cbn [pctx_in_region pctx_tpmok] in Hreg, Htm;
      cbn [pctx_xfree]; try done;
      try (have HK' : PctxUExcl K by revert HK; uexcl_step);
      try (have Htm' : pctx_tpmok K by first [exact Htm|exact (proj2 Htm)]).
    - iDestruct "Fr" as %[-> ->]. by iFrame.
    - cbn [pctx_obgownb]. rewrite (pctx_rpmeta_get (GPField L u lb K la) x pm) //.
      iDestruct "Fr" as (tπsb tπk tπsa bs) "(H1 & H2 & Fb & Fr & Fa & Pad)".
      iMod (IH with "BK Fr B") as "($ & Fr & $)"; [done..|]. iModIntro.
      iExists tπsb, tπk, tπsa, bs. iFrame.
    - cbn [pctx_obgownb pctx_thin_ptr pctx_get] in *. rewrite /psum_proj_or in Hpg |- *.
      destruct (psum_proj i x) as [y|]; [|done].
      iDestruct "Fr" as (b1 b2 tπ') "(H & R & Fr)".
      iMod (IH with "BK Fr B") as "($ & Fr & $)"; [done..|]. iModIntro.
      iExists b1, b2, tπ'. iFrame.
    - iDestruct "Fr" as "(H & %tπ1 & %tπ2 & H' & Fr & R)".
      iMod (IH with "BK Fr B") as "($ & Fr & $)"; [done..|]. iModIntro.
      by iFrame.
    - iDestruct "Fr" as "(H & %tπ1 & %tπ2 & H' & H'' & R & Fr)".
      iMod (IH with "BK Fr B") as "($ & Fr & $)"; [done..|]. iModIntro.
      by iFrame.
    - iDestruct "Fr" as "(H & %tπ1 & H' & Fr)".
      iMod (IH with "BK Fr B") as "($ & Fr & $)"; [done..|]. iModIntro.
      by iFrame.
    - iDestruct "Fr" as "(H & Fr & P)".
      iMod (IH with "BK Fr B") as "($ & Fr & $)"; [done..|]. iModIntro. iFrame.
    - (* the field [i] of an unfolded union *)
      have Hnend : pctx_nend K := proj1 Htm.
      have Hns : unosibs os i.
      { have Hhp : pctx_hasptr K = false.
        { rewrite pctx_in_region_hasptr in Hreg. by destruct (pctx_hasptr K). }
        move: HK. rewrite /PctxUExcl /= Hhp /=. by intros [? _]%andb_True. }
      cbn [pctx_obgownb pctx_thin_ptr pctx_xfree pctx_hoffsetm pctx_get] in *. rewrite /union_get in Hpg |- *.
      destruct (x.2 -!! i) as [y|] eqn:Hy; [|done]. simpl.
      iDestruct "Fr" as (Hpat Hap γ fbsU tπs Hpure) "(%Hγ & #Sto & Sl & Sibs & Fr)".
      rewrite /uf_vexcl in Hpure |- *.
      set Xs := ults_vexcl os (uentries_rfn os ζm q x.2). set q' := (fcode i ++ q).
      have Hpure' := Hpure. destruct Hpure' as (HlU & _ & Htpin & _).
      iDestruct (pctx_obgown_self with "[//] Fr") as %Hself.
      iDestruct (pctx_obgownb_in with "Fr") as %HinK.
      have Hvi : uf_pat os i !! fin_to_nat i = Some true.
      { rewrite /uf_pat list_lookup_insert //. rewrite length_hcmap. apply fin_to_nat_lt. }
      have Hfit : (pctx_hoffset K + length fbs ≤ syn_bsize (𝔄l !!ₗ i))%nat.
      { destruct (Hself Hreg inhabitant) as [Hs _]. destruct (Htpin inhabitant) as (_ & Hf & _).
        rewrite -(Hf i Hvi) /fslice /list_slice length_take (pctx_hole_offset_hoffset K _ (proj1 Htm)) (Hlh inhabitant) in Hs.
        lia. }
      iAssert (bk_wf (γ :: bk)) as "#BKγ"; [by iFrame "Sto BK"|].
      iMod (IH with "BKγ Fr B") as "(%Hxf & Fr & B)"; [done..|].
      have Hufit := pctx_xfree_ufit _ _ _ _ _ HinK Hxf.
      rewrite !pctx_thin_ptr_hoffset // !shift_thin_ptr_assoc_nat.
      have Hb := union_offset_bound UL 𝔄l i.
      iMod (fupd_mask_subseteq {[γ]}) as "Cl"; [set_solver|].
      iMod (bkslots_xexch γ bk l fbsU _ (union_offset UL 𝔄l i + pctx_hoffset K) fbs with "Sto [$Sl $B]")
        as "(%Hx & Sl & B)".
      { rewrite HlU. lia. }
      { intros k n1 Hk Hf. rewrite /uslots in Hf. case_decide; [done|]. injection Hf as <-.
        apply ucover_nosibs; [done|lia]. }
      iMod "Cl" as "_". destruct Hx as [_ H1].
      have Hlt : (fin_to_nat i < length Xs)%nat.
      { rewrite /Xs length_ults_vexcl. apply fin_to_nat_lt. }
      have Hsz : default 0%nat ((syn_bsize <$> 𝔄l) !! fin_to_nat i) = syn_bsize (𝔄l !!ₗ i).
      { by rewrite list_lookup_fmap llookup_lookup'. }
      have Hdisj : ∀ j, j < length fbs → (pctx_hoffset K + j)%nat ∉ pctx_vexcl K y ζm q' (λ _, []).
      { intros j Hj Hin. have Hk := H1 (union_offset UL 𝔄l i + pctx_hoffset K + j)%nat ltac:(lia).
        rewrite /uslots decide_True in Hk; [done|].
        apply (elem_of_union_excl_insert UL 𝔄l Xs i [] (pctx_vexcl K y ζm q' (λ _, []))
          (λ e, e ∈ pctx_vexcl K y ζm q' (λ _, []))); [done|set_solver|].
        right. exists (pctx_hoffset K + j)%nat. split; [done|]. split; [rewrite Hsz; lia|lia]. }
      have Hpure' : length fbsU = union_size UL 𝔄l ∧ thin_ptr_aligned l (syn_align (unionₛ UL 𝔄l)) ∧
          union_tpin UL 𝔄l fbsU (uf_pat os i) tπs tπ ∧ union_frest UL 𝔄l x.1 (uf_pat os i) fbsU ∧
          union_cpins UL x.1 (pset (uentries_rfn os ζm q x.2) i (Some (pctx_rfn K y ζm q' r))) tπ ∧
          union_tdep 𝔄l (uf_pat os i) tπs tπ ∧
          union_msep UL (pset (uentries_rfn os ζm q x.2) i (Some (pctx_rfn K y ζm q' r))) ∧
          pctx_mplug K y ζm q' r pm (syn_bsize (𝔄l !!ₗ i)) tπh ∧
          uxnd (uf_pat os i) (<[fin_to_nat i := pctx_vexcl K y ζm q' (λ _, seq 0 (length fbs))]> Xs).
      { destruct Hpure as (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9). split_and!; try done.
        apply (uxnd_insert _ _ _ (pctx_vexcl K y ζm q' (λ _, []))); [|done]. intros _ Hnd.
        apply (pctx_vexcl_nodup K y ζm q' _ (length fbs)); [done|done|done|by intros j ?%elem_of_seq; lia|done|].
        split_and!; [done|apply NoDup_seq|]. intros j ?%elem_of_seq. apply Hdisj. lia. }
      iModIntro. iSplit; [iPureIntro; split_and!; [done|done|done]|]. iFrame "B".
      iSplit; [done|]. iSplit; [done|]. iExists γ, fbsU, tπs. iSplit; [done|]. iSplit; [done|].
      iFrame "Sto Sibs Fr". iApply (bkslots_ext with "Sl"). intros k Hk.
      have HX' := elem_of_union_excl_insert UL 𝔄l Xs i (pctx_vexcl K y ζm q' (λ _, []))
        (pctx_vexcl K y ζm q' (λ _, seq 0 (length fbs))) (λ e, ∃ j, j ∈ seq 0 (length fbs) ∧ e = (pctx_hoffset K + j)%nat) k Hlt
        (elem_of_pctx_vexcl K y ζm q' (seq 0 (length fbs)) (length fbs) Hreg Hnend Hufit
          ltac:(intros j Hj%elem_of_seq; lia) HinK).
      rewrite /uslots /bytes_backend.in_range. rewrite Hsz in HX'.
      destruct (decide (union_offset UL 𝔄l i + pctx_hoffset K ≤ k < union_offset UL 𝔄l i + pctx_hoffset K + length fbs))
        as [Hr|Hr].
      + rewrite (bool_decide_true _ Hr). destruct (decide (k ∈ _)) as [H3|H3]; [done|]. exfalso.
        apply H3, HX'. right. exists (k - union_offset UL 𝔄l i)%nat. split; [|lia].
        exists (k - union_offset UL 𝔄l i - pctx_hoffset K)%nat. split; [apply elem_of_seq; lia|lia].
      + rewrite (bool_decide_false _ Hr).
        destruct (decide (k ∈ union_excl UL 𝔄l (<[fin_to_nat i:=pctx_vexcl K y ζm q' (λ _, seq 0 (length fbs))]> Xs)))
          as [H3|H3];
        destruct (decide (k ∈ union_excl UL 𝔄l (<[fin_to_nat i:=pctx_vexcl K y ζm q' (λ _, [])]> Xs))) as [H2|H2];
          try done; exfalso.
        * apply HX' in H3 as [H3|(e & (j & Hj%elem_of_seq & ->) & _ & ->)]; [done|]. apply Hr. lia.
        * apply H3, HX'. by left.
    - iDestruct "Fr" as "(O & Fr)".
      iMod (IH with "BK Fr B") as "($ & Fr & $)"; [done..|]. iModIntro. iFrame.
    - iDestruct "Fr" as "(H & Fr)".
      iMod (IH with "BK Fr B") as "($ & Fr & $)"; [done..|]. iModIntro. iFrame.
    - iDestruct "Fr" as "(H & %tπs & %tπk & H1 & H2 & H3 & Sibs & Fr)".
      iMod (IH with "BK Fr B") as "($ & Fr & $)"; [done..|]. iModIntro. by iFrame.
  Qed.

  (** The partial exchange: the bytes [fbs] at the offset [k] in the hole, at the backend of the
      hole, below unions whose counters there are at count 1 (the frame at the exclusive bytes
      [X0] of the hole), give the bytes at the backend of the root, and the frame at the
      exclusive bytes [X1], a permutation of [X0] and the offsets of [fbs]. *)
  Lemma pctx_obgownb_xexchp {iv: bool} {o v: bool} {𝔅 𝔄} (K: pctx 𝔅 𝔄) E bk n pm m x ζm q r tπh bkh
      tπ d g tid l n0 nh X0 X1 k fbs :
    ↑bkN ⊆ E → pctx_in_region K → PctxUExcl K → pctx_tpmok K → pm = syn_pmeta (pctx_get K x) →
    (∀ π, length (bt_bytes (tπh π)) = nh) → (k + length fbs ≤ nh)%nat → X1 ≡ₚ X0 ++ seq k (length fbs) →
    bk_wf bk -∗
    pctx_obgownb bk o v iv K n pm m x ζm q r tπh (λ _, X0) bkh tπ d g tid l -∗
    bkfbytes bkh (pctx_thin_ptr K n0 x l +ₗ k) fbs ={E}=∗
    ⌜pctx_ufit K nh⌝ ∗
    pctx_obgownb bk o v iv K n pm m x ζm q r tπh (λ _, X1) bkh tπ d g tid l ∗
    bkfbytes bk (pctx_thin_ptr K n0 x l +ₗ k) fbs.
  Proof.
    intros HE. induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l EL tyl i w K IH|𝔅 𝔄' κ K IH|
      𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄s K IH r0 px|𝔅 𝔄s l0 K IH px|𝔅 𝔄s w K IH|𝔅 𝔄s na Hn ty K IH|
      𝔅 𝔄l UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s lt0 pxS wS K IH]
      in bk, v, iv, m, x, q, r, tπh, tπ, d, l |- *;
      intros Hreg HK Htm Hpg Hlh Hkn Hperm; iIntros "#BK Fr B"; cbn [pctx_in_region pctx_tpmok] in Hreg, Htm;
      cbn [pctx_ufit]; try done;
      try (have HK' : PctxUExcl K by revert HK; uexcl_step);
      try (have Htm' : pctx_tpmok K by first [exact Htm|exact (proj2 Htm)]).
    - iDestruct "Fr" as %[-> ->]. by iFrame.
    - cbn [pctx_obgownb]. rewrite (pctx_rpmeta_get (GPField L u lb K la) x pm) //.
      iDestruct "Fr" as (tπsb tπk tπsa bs) "(H1 & H2 & Fb & Fr & Fa & Pad)".
      iMod (IH with "BK Fr B") as "($ & Fr & $)"; [done..|]. iModIntro.
      iExists tπsb, tπk, tπsa, bs. iFrame.
    - cbn [pctx_obgownb pctx_thin_ptr pctx_get] in *. rewrite /psum_proj_or in Hpg |- *.
      destruct (psum_proj i x) as [y|]; [|done].
      iDestruct "Fr" as (b1 b2 tπ') "(H & R & Fr)".
      iMod (IH with "BK Fr B") as "($ & Fr & $)"; [done..|]. iModIntro.
      iExists b1, b2, tπ'. iFrame.
    - iDestruct "Fr" as "(H & %tπ1 & %tπ2 & H' & Fr & R)".
      iMod (IH with "BK Fr B") as "($ & Fr & $)"; [done..|]. iModIntro.
      by iFrame.
    - iDestruct "Fr" as "(H & %tπ1 & %tπ2 & H' & H'' & R & Fr)".
      iMod (IH with "BK Fr B") as "($ & Fr & $)"; [done..|]. iModIntro.
      by iFrame.
    - iDestruct "Fr" as "(H & %tπ1 & H' & Fr)".
      iMod (IH with "BK Fr B") as "($ & Fr & $)"; [done..|]. iModIntro.
      by iFrame.
    - iDestruct "Fr" as "(H & Fr & P)".
      iMod (IH with "BK Fr B") as "($ & Fr & $)"; [done..|]. iModIntro. iFrame.
    - (* the field [i] of an unfolded union *)
      have Hnend : pctx_nend K := proj1 Htm.
      have Hns : unosibs os i.
      { have Hhp : pctx_hasptr K = false.
        { rewrite pctx_in_region_hasptr in Hreg. by destruct (pctx_hasptr K). }
        move: HK. rewrite /PctxUExcl /= Hhp /=. by intros [? _]%andb_True. }
      cbn [pctx_obgownb pctx_thin_ptr pctx_hoffsetm pctx_get] in *. rewrite /union_get in Hpg |- *.
      destruct (x.2 -!! i) as [y|] eqn:Hy; [|done]. simpl.
      iDestruct "Fr" as (Hpat Hap γ fbsU tπs Hpure) "(%Hγ & #Sto & Sl & Sibs & Fr)".
      rewrite /uf_vexcl in Hpure |- *.
      set Xs := ults_vexcl os (uentries_rfn os ζm q x.2). set q' := (fcode i ++ q).
      have Hpure' := Hpure. destruct Hpure' as (HlU & _ & Htpin & _).
      iDestruct (pctx_obgown_self with "[//] Fr") as %Hself.
      iDestruct (pctx_obgownb_in with "Fr") as %HinK.
      have Hvi : uf_pat os i !! fin_to_nat i = Some true.
      { rewrite /uf_pat list_lookup_insert //. rewrite length_hcmap. apply fin_to_nat_lt. }
      have Hfit : (pctx_hoffset K + nh ≤ syn_bsize (𝔄l !!ₗ i))%nat.
      { destruct (Hself Hreg inhabitant) as [Hs _]. destruct (Htpin inhabitant) as (_ & Hf & _).
        rewrite -(Hf i Hvi) /fslice /list_slice length_take (pctx_hole_offset_hoffset K _ (proj1 Htm)) (Hlh inhabitant) in Hs.
        lia. }
      iAssert (bk_wf (γ :: bk)) as "#BKγ"; [by iFrame "Sto BK"|].
      iMod (IH with "BKγ Fr B") as "(%Hufit & Fr & B)"; [done..|].
      rewrite !pctx_thin_ptr_hoffset // !shift_thin_ptr_assoc_nat.
      have Hb := union_offset_bound UL 𝔄l i.
      iEval (rewrite Nat.add_assoc) in "B".
      iMod (fupd_mask_subseteq {[γ]}) as "Cl"; [set_solver|].
      iMod (bkslots_xexch γ bk l fbsU _ (union_offset UL 𝔄l i + pctx_hoffset K + k) fbs with "Sto [$Sl $B]")
        as "(%Hx & Sl & B)".
      { rewrite HlU. lia. }
      { intros k' n1 Hk Hf. rewrite /uslots in Hf. case_decide; [done|]. injection Hf as <-.
        apply ucover_nosibs; [done|lia]. }
      iEval (rewrite -Nat.add_assoc) in "B".
      iMod "Cl" as "_". destruct Hx as [_ H1].
      have Hlt : (fin_to_nat i < length Xs)%nat.
      { rewrite /Xs length_ults_vexcl. apply fin_to_nat_lt. }
      have Hsz : default 0%nat ((syn_bsize <$> 𝔄l) !! fin_to_nat i) = syn_bsize (𝔄l !!ₗ i).
      { by rewrite list_lookup_fmap llookup_lookup'. }
      have Hdisj : ∀ j, j < length fbs → (pctx_hoffset K + (k + j))%nat ∉ pctx_vexcl K y ζm q' (λ _, X0).
      { intros j Hj Hin. have Hk := H1 (union_offset UL 𝔄l i + pctx_hoffset K + k + j)%nat ltac:(lia).
        rewrite /uslots decide_True in Hk; [done|].
        apply (elem_of_union_excl_insert UL 𝔄l Xs i [] (pctx_vexcl K y ζm q' (λ _, X0))
          (λ e, e ∈ pctx_vexcl K y ζm q' (λ _, X0))); [done|set_solver|].
        right. exists (pctx_hoffset K + (k + j))%nat. split; [done|]. split; [rewrite Hsz; lia|lia]. }
      have Happ : pctx_vexcl K y ζm q' (λ _, X1) ≡ₚ
          pctx_vexcl K y ζm q' (λ _, X0) ++ ((λ j, pctx_hoffset K + j)%nat <$> seq k (length fbs)).
      { apply (pctx_svexcl_app None K y ζm q' X0 X1 _ nh); [done|done|done| |done|done].
        intros j ?%elem_of_seq. lia. }
      have Hmem : ∀ e, e ∈ pctx_vexcl K y ζm q' (λ _, X1) ↔ e ∈ pctx_vexcl K y ζm q' (λ _, X0) ∨
          ∃ j, j ∈ seq k (length fbs) ∧ e = (pctx_hoffset K + j)%nat.
      { intros e. rewrite Happ elem_of_app elem_of_list_fmap. naive_solver. }
      have Hpure' : length fbsU = union_size UL 𝔄l ∧ thin_ptr_aligned l (syn_align (unionₛ UL 𝔄l)) ∧
          union_tpin UL 𝔄l fbsU (uf_pat os i) tπs tπ ∧ union_frest UL 𝔄l x.1 (uf_pat os i) fbsU ∧
          union_cpins UL x.1 (pset (uentries_rfn os ζm q x.2) i (Some (pctx_rfn K y ζm q' r))) tπ ∧
          union_tdep 𝔄l (uf_pat os i) tπs tπ ∧
          union_msep UL (pset (uentries_rfn os ζm q x.2) i (Some (pctx_rfn K y ζm q' r))) ∧
          pctx_mplug K y ζm q' r pm (syn_bsize (𝔄l !!ₗ i)) tπh ∧
          uxnd (uf_pat os i) (<[fin_to_nat i := pctx_vexcl K y ζm q' (λ _, X1)]> Xs).
      { destruct Hpure as (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9). split_and!; try done.
        apply (uxnd_insert _ _ _ (pctx_vexcl K y ζm q' (λ _, X0))); [|done]. intros _ Hnd.
        rewrite Happ. apply NoDup_app. split_and!; [done| |].
        - intros e He (j & -> & Hj%elem_of_seq)%elem_of_list_fmap. apply (Hdisj (j - k)); [lia|].
          by rewrite (_ : (k + (j - k))%nat = j); [|lia].
        - apply NoDup_fmap_2_strong; [|apply NoDup_seq]. intros ?? _ _. lia. }
      iModIntro. iSplit; [iPureIntro; split; [done|done]|]. iFrame "B".
      iSplit; [done|]. iSplit; [done|]. iExists γ, fbsU, tπs. iSplit; [done|]. iSplit; [done|].
      iFrame "Sto Sibs Fr". iApply (bkslots_ext with "Sl"). intros kk Hk.
      have HX' := elem_of_union_excl_insert UL 𝔄l Xs i (pctx_vexcl K y ζm q' (λ _, X0))
        (pctx_vexcl K y ζm q' (λ _, X1)) (λ e, ∃ j, j ∈ seq k (length fbs) ∧ e = (pctx_hoffset K + j)%nat) kk Hlt Hmem.
      rewrite /uslots /bytes_backend.in_range. rewrite Hsz in HX'.
      destruct (decide (union_offset UL 𝔄l i + pctx_hoffset K + k ≤ kk < union_offset UL 𝔄l i + pctx_hoffset K + k + length fbs))
        as [Hr|Hr].
      + rewrite (bool_decide_true _ Hr). destruct (decide (kk ∈ _)) as [H3|H3]; [done|]. exfalso.
        apply H3, HX'. right. exists (kk - union_offset UL 𝔄l i)%nat. split; [|lia].
        exists (kk - union_offset UL 𝔄l i - pctx_hoffset K)%nat. split; [apply elem_of_seq; lia|lia].
      + rewrite (bool_decide_false _ Hr).
        destruct (decide (kk ∈ union_excl UL 𝔄l (<[fin_to_nat i:=pctx_vexcl K y ζm q' (λ _, X1)]> Xs)))
          as [H3|H3];
        destruct (decide (kk ∈ union_excl UL 𝔄l (<[fin_to_nat i:=pctx_vexcl K y ζm q' (λ _, X0)]> Xs))) as [H2|H2];
          try done; exfalso.
        * apply HX' in H3 as [H3|(e & (j & Hj%elem_of_seq & ->) & _ & ->)]; [done|]. apply Hr. lia.
        * apply H3, HX'. by left.
    - iDestruct "Fr" as "(O & Fr)".
      iMod (IH with "BK Fr B") as "($ & Fr & $)"; [done..|]. iModIntro. iFrame.
    - iDestruct "Fr" as "(H & Fr)".
      iMod (IH with "BK Fr B") as "($ & Fr & $)"; [done..|]. iModIntro. iFrame.
    - iDestruct "Fr" as "(H & %tπs & %tπk & H1 & H2 & H3 & Sibs & Fr)".
      iMod (IH with "BK Fr B") as "($ & Fr & $)"; [done..|]. iModIntro. by iFrame.
  Qed.

  Local Lemma lookup_splice {A} (xs ys: list A) (o k: nat) :
    (o + length ys ≤ length xs)%nat → ¬ (o ≤ k < o + length ys)%nat →
    (take o xs ++ ys ++ drop (o + length ys) xs) !! k = xs !! k.
  Proof.
    intros Hl Hk. destruct (decide (k < o)%nat).
    - rewrite lookup_app_l; [|rewrite length_take; lia]. by rewrite lookup_take.
    - rewrite lookup_app_r; [|rewrite length_take; lia]. rewrite lookup_app_r; [|rewrite length_take; lia].
      rewrite lookup_drop length_take. f_equal. lia.
  Qed.

  Local Lemma length_splice {A} (xs ys: list A) (o: nat) :
    (o + length ys ≤ length xs)%nat → length (take o xs ++ ys ++ drop (o + length ys) xs) = length xs.
  Proof. intros Hl. rewrite !length_app length_take length_drop. lia. Qed.

  Lemma union_tpin_storage UL 𝔄l fbs fbs' vm tπs tπ :
    length fbs' = length fbs → (∀ k, ufree UL 𝔄l vm k → fbs' !! k = fbs !! k) →
    union_tpin UL 𝔄l fbs vm tπs tπ → union_tpin UL 𝔄l fbs' vm tπs tπ.
  Proof.
    intros Hl Hf Ht π. destruct (Ht π) as (H1 & H2 & H3). split; [lia|]. split; [done|].
    intros k Hk. rewrite Hf //. by apply H3.
  Qed.

  Lemma union_frest_storage UL 𝔄l rc vm fbs fbs' :
    length fbs' = length fbs → (∀ k, ufree UL 𝔄l vm k → fbs' !! k = fbs !! k) →
    union_frest UL 𝔄l rc vm fbs → union_frest UL 𝔄l rc vm fbs'.
  Proof.
    intros Hl Hf [Hp (B & HB & Hrc & HBk)]. split.
    - intros k fb Hk Hfk. rewrite Hf // in Hk. by apply (Hp k).
    - exists B. split; [lia|]. split; [done|]. intros k Hk. rewrite Hf //. by apply HBk.
  Qed.

  (** A union whose fields other than [i] are invalid has no exclusive bytes outside field [i]. *)
  Lemma union_excl_nosibs UL {𝔄l} (os: hlist (λ 𝔄, option (lty 𝔄)) 𝔄l) rs i k :
    unosibs os i → k ∉ union_excl UL 𝔄l (<[fin_to_nat i := []]> (ults_vexcl os rs)).
  Proof.
    intros Hn. apply Is_true_true in Hn. have {}Hn := proj1 (unosibs_spec os i) Hn.
    rewrite /union_excl elem_of_concat_lookup.
    intros (ys & (j & Hj) & Hk). rewrite list_lookup_imap in Hj.
    apply fmap_Some_1 in Hj as (ks & Hks & ->).
    destruct (decide (j = fin_to_nat i)) as [->|Hne].
    - rewrite list_lookup_insert in Hks; [|rewrite length_ults_vexcl; apply fin_to_nat_lt].
      injection Hks as <-. set_solver.
    - rewrite list_lookup_insert_ne // in Hks. apply ults_vexcl_lookup_inv in Hks as (j' & <- & ->).
      rewrite Hn in Hk; [set_solver|]. intros ->. done.
  Qed.

  (** The return: the bytes of the new hole at the backend of the root, with the frame at the
      whole range of the hole as exclusive bytes, give the bytes at the backend of the hole and
      the frame at no exclusive bytes of the hole (the storages store them at count 1). *)
  Lemma pctx_obgownb_xret {iv: bool} {o v: bool} {𝔅 𝔄} (K: pctx 𝔅 𝔄) E bk n pm m x ζm q r tπh bkh
      tπ d g tid l n0 fbs :
    ↑bkN ⊆ E → pctx_in_region K → PctxUExcl K → pctx_tpmok K → pctx_xfree K x ζm q (length fbs) →
    pm = syn_pmeta (pctx_get K x) →
    bk_wf bk -∗
    pctx_obgownb bk o v iv K n pm m x ζm q r tπh (λ _, seq 0 (length fbs)) bkh tπ d g tid l -∗
    bkfbytes bk (pctx_thin_ptr K n0 x l) fbs ={E}=∗
    pctx_obgownb bk o v iv K n pm m x ζm q r tπh (λ _, []) bkh tπ d g tid l ∗
    bkfbytes bkh (pctx_thin_ptr K n0 x l) fbs.
  Proof.
    intros HE. induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l EL tyl i w K IH|𝔅 𝔄' κ K IH|
      𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄s K IH r0 px|𝔅 𝔄s l0 K IH px|𝔅 𝔄s w K IH|𝔅 𝔄s na Hn ty K IH|
      𝔅 𝔄l UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s lt0 pxS wS K IH]
      in bk, v, iv, m, x, q, r, tπh, tπ, d, l |- *;
      intros Hreg HK Htm Hxf Hpg; iIntros "#BK Fr B";
      cbn [pctx_in_region pctx_xfree pctx_tpmok] in Hreg, Hxf, Htm; try done;
      try (have HK' : PctxUExcl K by revert HK; uexcl_step);
      try (have Htm' : pctx_tpmok K by first [exact Htm|exact (proj2 Htm)]).
    - iDestruct "Fr" as %[-> ->]. by iFrame.
    - cbn [pctx_obgownb]. rewrite (pctx_rpmeta_get (GPField L u lb K la) x pm) //.
      iDestruct "Fr" as (tπsb tπk tπsa bs) "(H1 & H2 & Fb & Fr & Fa & Pad)".
      iMod (IH with "BK Fr B") as "(Fr & $)"; [done..|]. iModIntro.
      iExists tπsb, tπk, tπsa, bs. iFrame.
    - cbn [pctx_obgownb pctx_thin_ptr pctx_get] in *. rewrite /psum_proj_or in Hpg |- *.
      destruct (psum_proj i x) as [y|]; [|done].
      iDestruct "Fr" as (b1 b2 tπ') "(H & R & Fr)".
      iMod (IH with "BK Fr B") as "(Fr & $)"; [done..|]. iModIntro.
      iExists b1, b2, tπ'. iFrame.
    - iDestruct "Fr" as "(H & %tπ1 & %tπ2 & H' & Fr & R)".
      iMod (IH with "BK Fr B") as "(Fr & $)"; [done..|]. iModIntro. by iFrame.
    - iDestruct "Fr" as "(H & %tπ1 & %tπ2 & H' & H'' & R & Fr)".
      iMod (IH with "BK Fr B") as "(Fr & $)"; [done..|]. iModIntro. by iFrame.
    - iDestruct "Fr" as "(H & %tπ1 & H' & Fr)".
      iMod (IH with "BK Fr B") as "(Fr & $)"; [done..|]. iModIntro. by iFrame.
    - iDestruct "Fr" as "(H & Fr & P)".
      iMod (IH with "BK Fr B") as "(Fr & $)"; [done..|]. iModIntro. iFrame.
    - (* the field [i] of an unfolded union *)
      have Hnend : pctx_nend K := proj1 Htm.
      have Hns : unosibs os i.
      { have Hhp : pctx_hasptr K = false.
        { rewrite pctx_in_region_hasptr in Hreg. by destruct (pctx_hasptr K). }
        move: HK. rewrite /PctxUExcl /= Hhp /=. by intros [? _]%andb_True. }
      cbn [pctx_obgownb pctx_thin_ptr pctx_hoffsetm pctx_get] in *. rewrite /union_get in Hpg |- *.
      destruct (x.2 -!! i) as [y|] eqn:Hy; [|done]. simpl.
      destruct Hxf as (Hfit & Hdisj & Hxf).
      iDestruct "Fr" as (Hpat Hap γ fbsU tπs Hpure) "(%Hγ & #Sto & Sl & Sibs & Fr)".
      iDestruct (pctx_obgownb_in with "Fr") as %HinK.
      have Hufit := pctx_xfree_ufit _ _ _ _ _ HinK Hxf.
      rewrite /uf_vexcl in Hpure |- *.
      set Xs := ults_vexcl os (uentries_rfn os ζm q x.2). set q' := (fcode i ++ q).
      destruct Hpure as (HlU & Hal & Htpin & Hfrest & Hcp & Htd & Hms & Hmp & Hxn).
      have Hxn' : uxnd (uf_pat os i) (<[fin_to_nat i := pctx_vexcl K y ζm q' (λ _, [])]> Xs).
      { apply (uxnd_insert _ _ _ (pctx_vexcl K y ζm q' (λ _, seq 0 (length fbs)))); [|done]. intros _ Hnd.
        apply (pctx_vexcl_nodup K y ζm q' _ (length fbs)) in Hnd as [? _];
          [done|done|done|done|by intros j ?%elem_of_seq; lia|done]. }
      have Hvi : uf_pat os i !! fin_to_nat i = Some true.
      { rewrite /uf_pat list_lookup_insert //. rewrite length_hcmap. apply fin_to_nat_lt. }
      have Hb := union_offset_bound UL 𝔄l i.
      have Hlt : (fin_to_nat i < length Xs)%nat.
      { rewrite /Xs length_ults_vexcl. apply fin_to_nat_lt. }
      have Hsz : default 0%nat ((syn_bsize <$> 𝔄l) !! fin_to_nat i) = syn_bsize (𝔄l !!ₗ i).
      { by rewrite list_lookup_fmap llookup_lookup'. }
      have HX' := elem_of_union_excl_insert UL 𝔄l Xs i (pctx_vexcl K y ζm q' (λ _, []))
        (pctx_vexcl K y ζm q' (λ _, seq 0 (length fbs))) (λ e, ∃ j, j ∈ seq 0 (length fbs) ∧ e = (pctx_hoffset K + j)%nat)
        _ Hlt (elem_of_pctx_vexcl K y ζm q' (seq 0 (length fbs)) (length fbs) Hreg Hnend Hufit
          ltac:(intros j Hj%elem_of_seq; lia) HinK).
      have HX := λ k, elem_of_union_excl_insert UL 𝔄l Xs i [] (pctx_vexcl K y ζm q' (λ _, []))
        (λ e, e ∈ pctx_vexcl K y ζm q' (λ _, [])) k Hlt ltac:(set_solver).
      rewrite Hsz in HX' HX.
      set o0 := (union_offset UL 𝔄l i + pctx_hoffset K)%nat.
      rewrite !pctx_thin_ptr_hoffset // !shift_thin_ptr_assoc_nat.
      iMod (fupd_mask_subseteq {[γ]}) as "Cl"; [set_solver|].
      iMod (bkslots_return γ bk l fbsU fbs _ o0 with "Sto [$Sl $B]") as "[Sl B]".
      { rewrite HlU /o0. lia. }
      { intros k Hk. rewrite /uslots decide_True //. apply HX'. right.
        exists (k - union_offset UL 𝔄l i)%nat. split; [|lia].
        exists (k - o0)%nat. split; [apply elem_of_seq; lia|rewrite /o0; lia]. }
      iMod "Cl" as "_".
      iAssert (bk_wf (γ :: bk)) as "#BKγ"; [by iFrame "Sto BK"|].
      iMod (IH with "BKγ Fr [B]") as "(Fr & B)"; [done..| |].
      { by rewrite pctx_thin_ptr_hoffset // shift_thin_ptr_assoc_nat. }
      rewrite pctx_thin_ptr_hoffset // shift_thin_ptr_assoc_nat. iFrame "B".
      have Hnf : ∀ k, ufree UL 𝔄l (uf_pat os i) k → ¬ (o0 ≤ k < o0 + length fbs)%nat.
      { intros k Hk Hr. apply (Hk i Hvi). rewrite /o0 in Hr. lia. }
      have Hsp : ∀ k, ufree UL 𝔄l (uf_pat os i) k →
        (take o0 fbsU ++ fbs ++ drop (o0 + length fbs) fbsU) !! k = fbsU !! k.
      { intros k Hk. apply lookup_splice; [rewrite HlU /o0; lia|by apply Hnf]. }
      have Hlsp := length_splice fbsU fbs o0 ltac:(rewrite HlU /o0; lia).
      iModIntro. iSplit; [done|]. iSplit; [done|].
      iExists γ, (take o0 fbsU ++ fbs ++ drop (o0 + length fbs) fbsU), tπs. iSplit.
      { iPureIntro. split_and!; [by rewrite Hlsp|done|by eapply union_tpin_storage|
          by eapply union_frest_storage|done..]. }
      iSplit; [done|]. iFrame "Sto Sibs Fr". iApply (bkslots_ext with "Sl"). intros k Hk.
      rewrite /uslots /bytes_backend.in_range. rewrite Hlsp in Hk.
      destruct (decide (o0 ≤ k < o0 + length fbs)%nat) as [Hr|Hr].
      + rewrite (bool_decide_true _ Hr). rewrite decide_False; [rewrite ucover_nosibs //; rewrite /o0 in Hr; lia|].
        intros [Hin|(e & He & _ & ->)]%HX; [by eapply union_excl_nosibs|].
        apply (Hdisj (e - pctx_hoffset K)%nat); [rewrite /o0 in Hr; lia|].
        rewrite (_ : (pctx_hoffset K + (e - pctx_hoffset K))%nat = e) //. rewrite /o0 in Hr. lia.
      + rewrite (bool_decide_false _ Hr).
        destruct (decide (k ∈ union_excl UL 𝔄l (<[fin_to_nat i:=pctx_vexcl K y ζm q' (λ _, seq 0 (length fbs))]> Xs)))
          as [H3|H3];
        destruct (decide (k ∈ union_excl UL 𝔄l (<[fin_to_nat i:=pctx_vexcl K y ζm q' (λ _, [])]> Xs))) as [H2|H2];
          try done; exfalso.
        * apply HX' in H3 as [H3|(e & (j & Hj%elem_of_seq & ->) & _ & ->)]; [done|]. apply Hr. rewrite /o0. lia.
        * apply H3, HX'. by left.
    - iDestruct "Fr" as "(O & Fr)".
      iMod (IH with "BK Fr B") as "(Fr & $)"; [done..|]. iModIntro. iFrame.
    - iDestruct "Fr" as "(H & Fr)".
      iMod (IH with "BK Fr B") as "(Fr & $)"; [done..|]. iModIntro. iFrame.
    - iDestruct "Fr" as "(H & %tπs & %tπk & H1 & H2 & H3 & Sibs & Fr)".
      iMod (IH with "BK Fr B") as "(Fr & $)"; [done..|]. iModIntro. by iFrame.
  Qed.

  (** A frame in a region whose hole has the whole range of its [n0] bytes as exclusive bytes:
      they fit in the fields of the unions of the region, and they are not exclusive bytes of
      the contexts of those fields (the exclusive bytes of a valid field have no repetitions,
      [uxnd]). *)
  Lemma pctx_obgownb_xfree {iv: bool} {o v: bool} {𝔅 𝔄} (K: pctx 𝔅 𝔄) bk n pm m x ζm q r tπh bkh
      tπ d g tid l n0 :
    pctx_in_region K → pctx_tpmok K → pm = syn_pmeta (pctx_get K x) →
    (∀ π, length (bt_bytes (tπh π)) = n0) →
    pctx_obgownb bk o v iv K n pm m x ζm q r tπh (λ _, seq 0 n0) bkh tπ d g tid l -∗ ⌜pctx_xfree K x ζm q n0⌝.
  Proof.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l EL tyl i w K IH|𝔅 𝔄' κ K IH|
      𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄s K IH r0 px|𝔅 𝔄s l0 K IH px|𝔅 𝔄s w K IH|𝔅 𝔄s na Hn ty K IH|
      𝔅 𝔄l UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s lt0 pxS wS K IH]
      in bk, v, iv, m, x, q, r, tπh, tπ, d, l |- *;
      intros Hreg Htm Hpg Hlh; iIntros "Fr"; cbn [pctx_in_region pctx_xfree pctx_tpmok] in Hreg, Htm |- *; try done;
      try (have Htm' : pctx_tpmok K by first [exact Htm|exact (proj2 Htm)]).
    - iDestruct "Fr" as (tπsb tπk tπsa bs) "(H1 & H2 & Fb & Fr & Fa & Pad)". by iApply (IH with "Fr").
    - cbn [pctx_obgownb pctx_get] in Hpg |- *. rewrite /psum_proj_or in Hpg |- *.
      destruct (psum_proj i x) as [y|]; [|done].
      iDestruct "Fr" as (b1 b2 tπ') "(H & R & Fr)". by iApply (IH with "Fr").
    - iDestruct "Fr" as "(H & %tπ1 & %tπ2 & H' & Fr & R)". by iApply (IH with "Fr").
    - iDestruct "Fr" as "(H & %tπ1 & %tπ2 & H' & H'' & R & Fr)". by iApply (IH with "Fr").
    - iDestruct "Fr" as "(H & %tπ1 & H' & Fr)". by iApply (IH with "Fr").
    - iDestruct "Fr" as "(H & Fr & P)". by iApply (IH with "Fr").
    - (* the field [i] of an unfolded union *)
      have Hnend : pctx_nend K := proj1 Htm.
      cbn [pctx_obgownb pctx_hoffsetm pctx_get] in *. rewrite /union_get in Hpg |- *.
      destruct (x.2 -!! i) as [y|] eqn:Hy; [|done]. simpl.
      iDestruct "Fr" as (Hpat Hap γ fbsU tπs Hpure) "(%Hγ & #Sto & Sl & Sibs & Fr)".
      destruct Hpure as (HlU & _ & Htpin & _ & _ & _ & _ & _ & Hxn).
      iDestruct (pctx_obgown_self K _ _ pm _ y with "[//] Fr") as %Hself.
      iDestruct (pctx_obgownb_in with "Fr") as %HinK.
      iDestruct (IH with "Fr") as %Hxf; [done..|].
      have Hvi : uf_pat os i !! fin_to_nat i = Some true.
      { rewrite /uf_pat list_lookup_insert //. rewrite length_hcmap. apply fin_to_nat_lt. }
      have Hfit : (pctx_hoffset K + n0 ≤ syn_bsize (𝔄l !!ₗ i))%nat.
      { destruct (Hself Hreg inhabitant) as [Hs _]. destruct (Htpin inhabitant) as (_ & Hf & _).
        rewrite -(Hf i Hvi) /fslice /list_slice length_take (pctx_hole_offset_hoffset K _ (proj1 Htm)) (Hlh inhabitant) in Hs.
        lia. }
      have Hnd : NoDup (pctx_vexcl K y ζm (fcode i ++ q) (λ _, seq 0 n0)).
      { apply (Hxn (fin_to_nat i)); [done|]. rewrite /uf_vexcl list_lookup_insert //.
        rewrite length_ults_vexcl. apply fin_to_nat_lt. }
      apply (pctx_vexcl_nodup K _ _ _ _ n0) in Hnd as (_ & _ & Hdisj);
        [|done|done|exact (pctx_xfree_ufit _ _ _ _ _ HinK Hxf)|by intros j ?%elem_of_seq; lia|done].
      iPureIntro. split_and!; [done| |done]. intros j Hj. apply Hdisj, elem_of_seq. lia.
    - iDestruct "Fr" as "(O & Fr)". by iApply (IH with "Fr").
    - iDestruct "Fr" as "(H & Fr)". by iApply (IH with "Fr").
    - iDestruct "Fr" as "(H & %tπs & %tπk & H1 & H2 & H3 & Sibs & Fr)". by iApply (IH with "Fr").
  Qed.
End xframe.

Notation pctx_hoffset K := (pctx_hoffsetm None K).

(** * Exclusive accesses in a region

  In a region (no pointer step, [pctx_in_region K]) whose unions have no valid siblings of the
  field of the hole ([PctxUExcl K]), a hole that owns its bytes ([lty_forget], [pat_tok]) is
  taken at the backend [[]] of the root: its bytes are exchanged with the storages of the unions
  ([pctx_obgownb_xexch]), and the frame is at the whole range of the hole as exclusive bytes. Back,
  a new hole that owns its bytes returns them to the storages ([pctx_obgownb_xret]), and an
  exclusive leaf ([lty_xleaf]), whose bytes are in memory at any backend, keeps the frame at the
  whole range of the hole. A hole that is an exclusive leaf is taken at [[]] as it is, with the
  frame at its exclusive bytes, the whole range of the hole ([pctx_obgownb_xfree] gives the
  disjointness that the return of new bytes needs). A frame that does not see the exclusive bytes of the hole has no
  union step: the hole is at [[]] already. This is the exchange of the exclusive accesses
  ([hole_xhook], [pctx_gacc_m], [vroot_bacc_gen_m]). *)

Section xacc.
  Context `{!typeG Σ}.

  Lemma hole_xhook_excl : hole_xhook true.
  Proof.
    iIntros (iv o v 𝔅 𝔄 K E lt m p r x ζm q tπh bkh tπ d g dh gh tid l HE Hreg HW Hxp Hlh Hpg) "Fr H".
    have HbkE : ↑bkN ⊆ E.
    { trans (↑NllftG : coPset); [rewrite /bkN; solve_ndisj|]. trans lazyE; [apply lazyE_NllftG|done]. }
    have HKn : PctxNoRef K by apply pctx_in_region_noref.
    have Htm := pctx_tpmok_c K HW.
    destruct (pctx_xseen K) eqn:Hxs; last first.
    { iDestruct (pctx_obgownb_xunseen with "Fr") as %Hbk; [done|]. have -> : bkh = [] by apply Hbk.
      iModIntro. iExists (lty_vxexcl lt r), []. iSplit; [iPureIntro; split; [done|by left]|]. iFrame.
      iIntros (lt' p' r' tπh' dh' gh' _ _ _) "Fr H !>". iExists (lty_vxexcl lt r). iFrame.
      iPureIntro. by intros ?. }
    have Hxs' : pctx_xseen K := Is_true_eq_left _ Hxs.
    destruct (Hxp I Hxs') as (HKu & Hfp).
    have Hv : pctx_hfat K v = false by apply pctx_xseen_hfat.
    rewrite Hv.
    iAssert ⌜syn_sized 𝔅⌝%I as %Hs.
    { destruct Hfp as [(? & _)|Hxl]; [by iPureIntro|]. by iApply (ltype_obownb_xleaf_sized with "H"). }
    iDestruct (pctx_obgownb_bkwf with "Fr") as "#W". iDestruct ("W" with "[//]") as "#BKh".
    have Hlb : ∀ π, length (bt_bytes (tπh π)) = syn_bsize 𝔅.
    { intros π. rewrite Hlh. by apply syn_vbsize_sized. }
    (* the hole at [[]], the frame at the whole range of the hole *)
    iAssert (|={E}=> ⌜pctx_xfree K x ζm q (syn_bsize 𝔅)⌝ ∗
      pctx_obgown o v iv K (lty_size lt) (prfn_pmeta r) m x ζm q r tπh (λ _, seq 0 (syn_bsize 𝔅)) bkh tπ d g tid l ∗
      ltype_obownb [] o false false (pctx_hinv K iv) lt (pctx_mode K m) p r tπh dh gh tid
        (pctx_thin_ptr K (lty_size lt) x l))%I with "[Fr H]" as ">(%Hxf & Fr & H)".
    { destruct Hfp as [(_ & Hf & Hp)|Hxl].
      - rewrite (lty_vxexcl_forget _ r Hf).
        iMod (ltype_obownb_xr lt E bkh with "BKh H") as (fbs Hlf) "[B Wr]"; [done..|].
        rewrite -Hlf. rewrite -Hlf in Hlb.
        iMod (pctx_obgownb_xexch K E [] with "[//] Fr B") as "(%Hxf & Fr & B)"; [done..|].
        iMod ("Wr" $! [] with "[//] B") as "H". by iFrame.
      - rewrite (lty_vxexcl_xleaf _ _ r Hxl). iDestruct (pctx_obgownb_xfree with "Fr") as %Hxf; [done..|].
        iEval (rewrite (ltype_obownb_xleaf bkh []) //) in "H". by iFrame. }
    iModIntro. iExists (λ _, seq 0 (syn_bsize 𝔅)), []. iSplit; [iPureIntro; split; [done|by left]|].
    iFrame "Fr H".
    iIntros (lt' p' r' tπh' dh' gh' Hx Hsz Hlsh') "Fr H".
    destruct (Hx Hxs') as [[Hf' Hp']|Hxl].
    - iMod (ltype_obownb_xr lt' E [] with "[//] H") as (fbs' Hlf') "[B Wr]"; [done..|].
      rewrite -Hlf' in Hxf |- *.
      iMod (pctx_obgownb_xret K E [] with "[//] Fr B") as "[Fr B]"; [done..|].
      iMod ("Wr" $! bkh with "BKh B") as "H". iModIntro. iExists (λ _, []). iFrame. iPureIntro. intros _.
      by apply slty_vexcl_forget.
    - iEval (rewrite (ltype_obownb_xleaf [] bkh) //) in "H". iModIntro. iExists (λ _, seq 0 (syn_bsize 𝔅)).
      iFrame. iPureIntro. intros _. exact (equal_f (lty_vxexcl_xleaf _ _ r' Hxl) (pctx_hlen K)).
  Qed.

  Lemma vroot_xbacc_gen {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxVRoot K} (lt: lty 𝔅) r x ζm D
      tid v E G :
    pctx_hnsl K → lty_wf (pctx_plug K lt) →
    lazyE ⊆ E → Timeless G → prfn_pmeta r = syn_pmeta (pctx_get K x) → prfn_lshape lt r →
    hole_xpre true K lt (lty_pat lt) →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[pctx_lft K]) -∗ G -∗
    £(pctx_vacc_cred K D) -∗
    vroot_own (pctx_plug K lt) (pctx_vrfn K x ζm r) D tid v ={E}=∗
    pctx_vbacc_res true K lt r x ζm D tid v E G.
  Proof. intros. iApply (vroot_bacc_gen_m true K lt); first [exact hole_xhook_excl|done]. Qed.

  Lemma vroot_xbacc {𝔅 𝔄} `{!Sized 𝔅} (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxVRoot K} (lt: lty 𝔅) r x
      ζm D tid v E G :
    lty_wf (pctx_plug K lt) →
    lazyE ⊆ E → Timeless G → prfn_pmeta r = syn_pmeta (pctx_get K x) → prfn_lshape lt r →
    hole_xpre true K lt (lty_pat lt) →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[pctx_lft K]) -∗ G -∗
    £(pctx_vacc_cred K D) -∗
    vroot_own (pctx_plug K lt) (pctx_vrfn K x ζm r) D tid v ={E}=∗
    pctx_vbacc_res_gen true false K lt r x ζm D tid v E G.
  Proof. intros. iApply (vroot_bacc_m true K lt); first [exact hole_xhook_excl|done]. Qed.
End xacc.

(** * The exclusive bytes of conversions that keep the value

  [lty_vxeq lt lt']: the new place [lt'] has the exclusive bytes of [lt] at every length, as
  place types ([lty_xexcl]) and, if [lt] is well formed ([lty_wfs]), at the refinements of
  every value ([slty_vexcl]): the condition on the exclusive bytes of the conversions of the
  hole that keep its value ([vhole_conv], the element conversions of slices). Without enums at
  any variant the first gives the second ([lty_vxeq_of_eq]). *)
Section vxeq.
  Context `{!typeG Σ}.

  Definition lty_vxeq {𝔅} (lt lt': lty 𝔅) : Prop :=
    lty_xexcl lt' = lty_xexcl lt ∧
    (lty_wfs lt → ∀ m y ζm q, slty_vexcl m lt' (lty_rfn lt' y ζm q) = slty_vexcl m lt (lty_rfn lt y ζm q)).

  Lemma lty_vxeq_of_eq {𝔅} (lt lt': lty 𝔅) :
    lty_sumany_free lt → lty_sumany_free lt' → lty_xexcl lt' = lty_xexcl lt → lty_vxeq lt lt'.
  Proof.
    intros Hf Hf' H. split; [done|]. intros _ m y ζm q. rewrite !slty_vexcl_static //.
    exact (f_equal (λ X, X m) H).
  Qed.

  Lemma lty_vxeq_of_xnil {𝔅} (lt lt': lty 𝔅) :
    lty_xexcl lt = (λ _, []) → lty_xexcl lt' = (λ _, []) → lty_vxeq lt lt'.
  Proof.
    intros H H'. split; [by rewrite H H'|]. intros _ m y ζm q.
    rewrite !slty_vexcl_nil //; [exact (equal_f H m)|exact (equal_f H' m)].
  Qed.

  Lemma lty_vxeq_refl {𝔅} (lt: lty 𝔅) : lty_vxeq lt lt.
  Proof. by split. Qed.

  Lemma lty_vxeq_xexcl {𝔅} (lt lt': lty 𝔅) : lty_vxeq lt lt' → lty_xexcl lt' = lty_xexcl lt.
  Proof. by intros []. Qed.

  Lemma hole_xok_of_vxeq {𝔅 𝔄} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅) R :
    (∀ y y', R y y' → y' = y) → lty_vxeq lt lt' → hole_xok K lt lt' R.
  Proof. intros HR [_ H] _ Hw y y' ζm q ->%HR _. by apply H. Qed.

End vxeq.

Ltac vxeq_solve := first [apply lty_vxeq_refl |
  apply lty_vxeq_of_eq; [simpl; tauto|simpl; tauto|xexcl_solve]].
