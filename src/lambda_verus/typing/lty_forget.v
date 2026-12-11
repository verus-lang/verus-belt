(** * Places that own their bytes, and their forgotten contents

  [lty_forget lt]: the bytes of the place [lt] are owned (outside the pointees of its
  pointers): no blocked, shared-blocked or reserved-blocked leaf. The interpretation of such a
  place in [Owned] mode gives its plain bytes, valid at the reads of its type at a position whose bytes are valid ([ltype_own_fg], [fg_out]; the cells of its bytes
  are dropped, [mem_cell_forget]), and its byte tree has constant bytes related to a value
  ([ltype_obown_fgw]). The rest (the ghost parts, the pointees of its pointers, the open tokens
  of its opened nodes) is leaked. Used by the forget rules ([place_forget.v]) and by the
  overwrite of a place ([place_write.v]). *)

From stdpp Require Import finite.
From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.prophecy Require Import pbrel.
From lrust.typing Require Export type ltype lpath lty_wf pctx_xacc.
From lrust.typing Require Import type_context lft_contexts uniq_util own bytes_layout bytes_exact pbrel_nodes bown_obs uninit gmb_cells place_resolve bmask_plug pctx_tree.
From lrust.lifetime Require Import lifetime_full.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅: syn_type.

Section lty_forget.
  Context `{!typeG Σ}.

  (** The places that own their bytes ([lty_forget], [ltys_forget]) are defined in
      [typing/pctx_xacc.v]. *)

  Local Lemma lty_sized_Sized {𝔄} (lt: lty 𝔄) : lty_sized lt → Sized 𝔄.
  Proof. intros H. apply (lty_sized_sized lt). by apply Is_true_true. Qed.

  Lemma ltys_forget_sized {𝔅l} (lts: hlist lty 𝔅l) : ltys_forget lts → Forall (λ 𝔅, Sized 𝔅) 𝔅l.
  Proof.
    induction lts as [|𝔅 𝔅l lt lts IH]; [constructor|]. intros (Hs & _ & H).
    constructor; [exact (lty_sized_Sized lt Hs)|by apply IH].
  Qed.

  Lemma lty_forget_nsnode {𝔄} (lt: lty 𝔄) : lty_forget lt → ¬ lty_snode lt.
  Proof. destruct lt; simpl; tauto. Qed.

  (** The pattern of a place that owns its bytes has no blocked leaf. *)
  Lemma lty_pat_tok {𝔄} (lt: lty 𝔄) : lty_forget lt → pat_tok (lty_pat lt).
  Proof.
    induction 𝔄, lt as [𝔄 ty|𝔄 ty α|𝔄 lt κ' IH|𝔄 n lt IH|𝔄l Lay u lts IH|𝔄 ty α|
      𝔄l EL tyl i lt IH|𝔄 lt κ' IH|𝔄 ty|𝔄 lt κ' IH|𝔄 ty|𝔄 ty0|𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2|
      𝔄 n Hn ty0 lt IH|𝔄l UL tyl ults IH|𝔄 lto tyo κo κlo IHo|𝔄 tyr κr κr'|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm] using lty_ind';
      intros Hf; try done.
    - apply lty_forget_struct in Hf as [_ Hf]. cbn [lty_pat]. apply pat_tok_struct.
      induction IH as [|𝔅 𝔅l lt lts IHh _ IH']; [constructor|].
      destruct Hf as (_ & Hl & Hf). constructor; [by apply IHh|by apply IH'].
    - destruct Hf as [_ Hf]. by apply IH.
    - cbn [lty_pat pat_tok]. apply pat_tok_struct, Forall_lookup=> k p Hk.
      apply hcmap_lookup_inv in Hk as (j & <- & ->).
      destruct (ults +!! j) as [lt|] eqn:Hj; [|done].
      have := HForall_hlookup _ _ j IH. rewrite Hj. intros H. apply H; [done|].
      by apply (proj1 (lty_forget_union _ _ _) Hf j lt Hj).
    - by apply IHo.
    - cbn [lty_pat pat_tok]. apply pat_tok_struct, Forall_lookup=> k p Hk.
      apply hcmap_lookup_inv in Hk as (j & <- & ->).
      apply (HForall_hlookup _ _ j IHs). by apply (proj1 (lty_forget_sumany _ _) Hf j).
  Qed.


  (** The pattern of the valid field [j] of an unfolded union. *)
  Lemma pat_nth_union {𝔄l} UL (tyl: typel 𝔄l) (lts: hlist (λ 𝔅, option (lty 𝔅)) 𝔄l)
      (j: fin (length 𝔄l)) lt :
    lts +!! j = Some lt → pat_nth (pat_sum (lty_pat (UnionLty UL tyl lts))) j = lty_pat lt.
  Proof. intros H. by rewrite /pat_nth /= hcmap_lookup H. Qed.

  (** The mask of an unfolded union whose entries have empty masks is empty. *)
  Lemma prfn_bmask_union_none {UL 𝔄l} rc (rs: plist (λ 𝔅, option (prfn 𝔅)) 𝔄l) n π :
    (∀ j a, rs -!! j = Some a → prfn_bmask a (syn_bsize (𝔄l !!ₗ j)) π = replicate (syn_bsize (𝔄l !!ₗ j)) None) →
    prfn_bmask (𝔄:=unionₛ UL 𝔄l) (inr (rc, rs)) n π = replicate n None.
  Proof.
    intros H. cbn [prfn_bmask]. apply popt_fold_off_id. intros j a acc Ha.
    rewrite H //. apply bmask_merge_nones.
  Qed.

  (** A place that owns its bytes, in [Owned] mode at a position that is not fat, is
      sized. *)
  Lemma ltype_own_forget_sized {iv: bool} {𝔄} v (lt: lty 𝔄) m r d g tid l :
    lty_forget lt → ltype_own_gcp false v iv lt (Owned m) (lty_pat lt) r d g tid l -∗
    ⌜syn_sized 𝔄 ∨ v = true⌝.
  Proof.
    destruct v; [iIntros "_ _"; iPureIntro; by right|]. iIntros (Hfg) "H".
    iAssert ⌜syn_sized 𝔄⌝%I with "[H]" as %?; [|iPureIntro; by left].
    iStopProof. revert iv r d g tid l Hfg.
    induction 𝔄, lt using lty_ind'; intros iv r d g tid l Hfg;
      iIntros "H"; match goal with |- context [syn_sized ?A] => destruct (decide (syn_sized A)) as [|Hu] end;
      try done; cbn [lty_forget] in Hfg; try done.
    all: try (destruct Hfg as [-> _]);
      try (destruct (syn_unsized _ Hu) as [[? ?]|[[? ?]|[(? & ? & ?)|[? ?]]]]; simplify_eq/=; done).
    all: try (rewrite /= /opened_node; iDestruct "H" as "[_ H]";
      match goal with IH: context [ltype_own_ogcp] |- _ => by iApply (IH with "H") end).
    all: try (rewrite ltype_own_maybe_moved; iDestruct "H" as (b) "[_ H]";
      match goal with IHo: context [OfTy _], IHm: context [Moved _] |- _ =>
        destruct b; [by iApply (IHo with "H")|by iApply (IHm with "H")] end).
    all: rewrite /=;
      first [rewrite /moved_leaf; destruct r; [by iDestruct "H" as "(_ & _ & % & _)"|done]
            |rewrite /res_leaf; destruct r; [|done]; iDestruct "H" as (x) "(_ & Pt & _)"; by iApply cbytes_sized
            |rewrite /leaf_own /leaf_owned_s /leaf_owned; destruct r; [|done];
             iDestruct "H" as (x) "(_ & Pt & _)"; by iApply cbytes_sized].
  Qed.

  (** * The bytes and a byte witness of a forgotten place *)

  (** Plain bytes of the size of [𝔄] at [l], valid at the reads of [𝔄] at a position whose
      bytes are valid ([iv = true], [moved_rd]). *)
  Definition mem_rd (iv: bool) (𝔄: syn_type) (l: loc) : iProp Σ :=
    ∃ bs, l ↦b bs ∗ ⌜length bs = syn_bsize 𝔄 ∧ moved_rd iv 𝔄 bs⌝.

  (** Plain bytes of the size of [𝔄] at [l] ([mem_rd]), aligned to [𝔄], and a value of [𝔄]
      with a byte witness (constant fancy bytes related to it, as [moved_wit]). *)
  Definition fg_out (iv: bool) (𝔄: syn_type) (l: loc) : iProp Σ :=
    mem_rd iv 𝔄 l ∗ ⌜loc_aligned l (syn_align 𝔄)⌝ ∗
    ⌜∃ (y: ~~𝔄) fbs, ∀ π, pbrel (vπ y π) fbs⌝.

  (** Enums and unions have no valid reads. *)
  Lemma pb_reads_ok_enum EL 𝔄l bs : pb_reads_ok (syn_pbytes (enumₛ EL 𝔄l)) bs.
  Proof.
    intros off it lo hi. rewrite /syn_pbytes. cbn [syn_meta enum_meta lm_pbytes sm_pbytes pb_read].
    done.
  Qed.
  Lemma pb_reads_ok_union UL 𝔄l bs : pb_reads_ok (syn_pbytes (unionₛ UL 𝔄l)) bs.
  Proof.
    intros off it lo hi. rewrite /syn_pbytes. cbn [syn_meta union_meta lm_pbytes sm_pbytes pb_read].
    done.
  Qed.
  (** The bytes of a pointer to a value of metadata [syn_pmeta x]. *)
  Lemma pb_reads_ok_ptr {𝔄} l' (x: ~~𝔄) bs : ptr_vbytes l' (syn_pmeta x) bs →
    pb_reads_ok (syn_pbytes (boxₛ 𝔄)) bs ∧ pb_reads_ok (syn_pbytes (uniq_borₛ 𝔄)) bs.
  Proof.
    rewrite /ptr_vbytes syn_kind_pmeta. intros Hd.
    split; by eapply (pb_reads_ok_decode _ _ (ptr_value l' (syn_pmeta x))).
  Qed.

  Lemma cbytes_fg Reg iv {𝔄} (ty: type 𝔄) x l :
    greg_open Reg -∗ cbytes ty x l ={lazyE}=∗ greg_open Reg ∗ fg_out iv 𝔄 l.
  Proof.
    iIntros "O B". iDestruct (cbytes_moved_wit with "B") as %[fbs Hw].
    iDestruct (bytes_own_aligned with "B") as %Hal.
    iDestruct (bytes_own_fval with "B") as %[fv Hfv].
    rewrite /cbytes (bytes_own_gcont _ _ _ fv) //.
    iMod (gcont_forget_open_dec with "O B") as "[$ (%bs & %v & Hbs & %Hd)]"; [apply ty_mty_wf|].
    rewrite -ty_mty_eq in Hd. iModIntro. iSplitL "Hbs".
    { iExists bs. iFrame. iPureIntro. split; [by eapply decode_value_length|].
      apply moved_rd_reads. by eapply pb_reads_ok_decode. }
    iPureIntro. split; [by rewrite -(ty_align_eq ty)|]. by exists x, fbs.
  Qed.

  Lemma ptr_vcell_fg_uniq iv {𝔄} l l' (x: ~~𝔄) :
    ptr_vcell l l' (syn_pmeta x) ⊢ fg_out iv (uniq_borₛ 𝔄) l.
  Proof.
    iIntros "(%bs & Hbs & %Hbs & %Hal)". iSplitL "Hbs".
    { iExists bs. iFrame. iPureIntro. rewrite (ptr_vbytes_length _ _ _ Hbs) syn_kind_pmeta.
      split; [done|]. apply moved_rd_reads. by apply (pb_reads_ok_ptr l' x). }
    iSplit; [by rewrite syn_align_uniq_bor|]. iPureIntro.
    exists (l', x, 1%positive, 0%nat, 0%nat, idx_dummy), (inr <$> bs). intros π.
    apply (pbrel_uniq_bor_ptr _ l'). simpl. by rewrite sem_pmeta_vπ.
  Qed.

  Lemma ptr_vcell_fg_box iv {𝔄} l l' (x: ~~𝔄) :
    ptr_vcell l l' (syn_pmeta x) ⊢ fg_out iv (boxₛ 𝔄) l.
  Proof.
    iIntros "(%bs & Hbs & %Hbs & %Hal)". iSplitL "Hbs".
    { iExists bs. iFrame. iPureIntro. rewrite (ptr_vbytes_length _ _ _ Hbs) syn_kind_pmeta.
      split; [done|]. apply moved_rd_reads. by apply (pb_reads_ok_ptr l' x). }
    iSplit; [by rewrite syn_align_box|]. iPureIntro.
    exists ((l', []), x), (inr <$> bs). intros π.
    apply pbrel_box_ptr. simpl. by rewrite sem_pmeta_vπ.
  Qed.

  (** Byte chunks at the fields [fs] and the padding make the bytes of the tuple, whose slices at
      the fields are the chunks (as [bytes_fields_pad]). *)
  Local Lemma bytes_fields_pad_sl l (fs: list (nat * mty)) (bss: list (list abyte)) sz :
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
      apply big_sepL_mono=> ?? _. by rewrite shift_loc_assoc_nat.
    - iApply (big_sepL_same_length with "Hp"); [by rewrite Hlbs|].
      intros i b b' Hb Hb'. case_decide as Hi; [done|].
      rewrite Hpadbs // Hb' in Hb. by injection Hb as <-.
  Qed.

  (** The fields of a struct: their bytes, valid at their reads if [iv]. *)
  Local Lemma fields_fg {iv: bool} Reg o m {𝔅l} (lts: hlist lty 𝔅l) offs rs d g tid l :
    HForall (λ 𝔄 lt, ∀ iv r l, lty_forget lt → lty_rok lt (lty_pat lt) r →
      greg_open Reg -∗ ltype_own_ogcp o false false iv lt (Owned m) (lty_pat lt) r d g tid l ={lazyE}=∗
      greg_open Reg ∗ fg_out iv 𝔄 l) lts →
    ltys_forget lts → ltys_rok lts (hcmap (λ _ lt, lty_pat lt) lts) rs →
    greg_open Reg -∗
    fields_node offs (hmap (λ _ lt, ltype_own_ogcp o false false iv lt (Owned m)) lts)
      (hcmap (λ _ lt, lty_pat lt) lts) rs d g tid l ={lazyE}=∗
    greg_open Reg ∗ ∃ bss, ⌜Forall2 (λ 𝔅 bs, length bs = syn_bsize 𝔅 ∧ moved_rd iv 𝔅 bs) 𝔅l bss⌝ ∗
      ([∗ list] f; bs ∈ zip offs (syn_mty <$> 𝔅l); bss, (l +ₗ Z.of_nat f.1) ↦b bs) ∗
      ⌜∃ (ys: plist (~~) 𝔅l) fbss, ∀ π, pbrels (pmap (λ _ y, vπ y π) ys) fbss⌝.
  Proof.
    intros Hall. induction Hall as [|𝔅 𝔅l lt lts Hlt _ IH] in offs, rs |- *; intros Hfg Hrok.
    { iIntros "$ _ !>". iExists []. iSplit; [done|]. rewrite zip_with_nil_r. iSplit; [done|].
      iPureIntro. by exists -[], []. }
    destruct offs as [|o' offs]; [by iIntros "_ []"|]. destruct rs as [r rs].
    destruct Hfg as (_ & Hfg1 & Hfg). destruct Hrok as [Hrok1 Hrok].
    iIntros "O [F1 F]". cbn [fields_node hmap hcmap default head tail] in *.
    iMod (Hlt with "O F1") as "(O & (%bs1 & Hbs1 & %Hl1) & _ & %Hw1)"; [done|done|].
    iMod (IH with "O F") as "($ & %bss & %Hls & M & %Hw)"; [done|done|].
    iModIntro. iExists (bs1 :: bss). iSplit; [iPureIntro; by constructor|]. iFrame "M Hbs1".
    iPureIntro. destruct Hw1 as (y & fbs & Hy), Hw as (ys & fbss & Hys).
    exists (y -:: ys), (fbs :: fbss). intros π. split; [apply Hy|apply Hys].
  Qed.

  (** The bytes of a struct from those of its fields and its padding, valid at the reads of the
      struct if the fields are valid at theirs. *)
  Local Lemma mem_rd_struct iv l Lay 𝔄l bss :
    Forall2 (λ 𝔅 bs, length bs = syn_bsize 𝔅 ∧ moved_rd iv 𝔅 bs) 𝔄l bss →
    ([∗ list] f; bs ∈ struct_fields Lay 𝔄l; bss, (l +ₗ Z.of_nat f.1) ↦b bs) ∗
    pad_own l (struct_fields Lay 𝔄l) (struct_size Lay 𝔄l) ⊢ mem_rd iv (structₛ Lay 𝔄l) l.
  Proof.
    iIntros (Hbss) "H". have Hlf := Forall2_length _ _ _ Hbss.
    iDestruct (bytes_fields_pad_sl with "H") as (bs) "[Hbs [%Hl %Hsl]]";
      [apply struct_fields_disjoint|apply struct_fields_bounds| |].
    { intros j f bsj Hf Hb. rewrite /struct_fields lookup_zip_with in Hf.
      destruct (struct_offs Lay 𝔄l !! j) eqn:Ho; [|done]. simpl in Hf.
      rewrite list_lookup_fmap in Hf. destruct (𝔄l !! j) as [𝔅|] eqn:H𝔅; [|done].
      injection Hf as <-. destruct (Forall2_lookup_lr _ _ _ _ _ _ Hbss H𝔅 Hb) as [-> _]. done. }
    iExists bs. iFrame "Hbs". iPureIntro. rewrite syn_bsize_struct. split; [done|].
    destruct iv; [|done]. rewrite /moved_rd.
    change (syn_pbytes (structₛ Lay 𝔄l)) with
      (PBTuple (zip (struct_offs Lay 𝔄l) (syn_pbytes <$> 𝔄l)) (struct_size Lay 𝔄l)).
    apply pb_reads_ok_tuple. apply Forall_lookup. intros k [o pb] Hk. cbn [fst snd].
    rewrite lookup_zip_with in Hk. destruct (struct_offs Lay 𝔄l !! k) as [o'|] eqn:Ho; [|by simpl in Hk].
    simpl in Hk. rewrite list_lookup_fmap in Hk. destruct (𝔄l !! k) as [𝔅|] eqn:H𝔅; [|by simpl in Hk].
    injection Hk as <- <-.
    destruct (Forall2_lookup_l _ _ _ _ _ Hbss H𝔅) as (bsk & Hbk & _ & Hrk).
    rewrite syn_pbytes_size.
    rewrite (Hsl k (o', syn_mty 𝔅) bsk); [done| |done].
    by rewrite /struct_fields lookup_zip_with Ho /= list_lookup_fmap H𝔅.
  Qed.

  (** * The bytes of a cell-free place at a backend *)

  (** The valid fields of a union that may embed cells. *)
  Definition ucvm {𝔄l} (lts: hlist (λ 𝔄, option (lty 𝔄)) 𝔄l) : list bool :=
    hcmap (λ 𝔅 ol, bool_decide (is_Some ol) && negb (syn_nocell 𝔅)) lts.

  Lemma ucvm_lookup {𝔄l} (lts: hlist (λ 𝔄, option (lty 𝔄)) 𝔄l) (j: fin (length 𝔄l)) :
    ucvm lts !! fin_to_nat j = Some (bool_decide (is_Some (lts +!! j)) && negb (syn_nocell (𝔄l !!ₗ j))).
  Proof. by rewrite /ucvm hcmap_lookup. Qed.

  Lemma ucvm_true {𝔄l} (lts: hlist (λ 𝔄, option (lty 𝔄)) 𝔄l) (j: fin (length 𝔄l)) :
    ucvm lts !! fin_to_nat j = Some true ↔ is_Some (lts +!! j) ∧ ¬ syn_nocell (𝔄l !!ₗ j).
  Proof.
    rewrite ucvm_lookup. destruct (syn_nocell (𝔄l !!ₗ j)); case_bool_decide; naive_solver.
  Qed.

  Definition ucb {𝔄l} (lts: hlist (λ 𝔄, option (lty 𝔄)) 𝔄l) (j: fin (length 𝔄l)) : bool :=
    bool_decide (is_Some (lts +!! j)) && negb (syn_nocell (𝔄l !!ₗ j)).

  Lemma ucb_of_ucvm {𝔄l} (lts: hlist (λ 𝔄, option (lty 𝔄)) 𝔄l) (j: fin (length 𝔄l)) b :
    ucvm lts !! fin_to_nat j = Some b → ucb lts j = b.
  Proof. rewrite ucvm_lookup. by intros [= <-]. Qed.

  Lemma ucvm_ucb {𝔄l} (lts: hlist (λ 𝔄, option (lty 𝔄)) 𝔄l) (j: fin (length 𝔄l)) :
    ucvm lts !! fin_to_nat j = Some true ↔ ucb lts j = true.
  Proof. rewrite ucvm_lookup /ucb. split; [by intros [= ->]|by intros ->]. Qed.

  Lemma uvm_bcs_true o c m {𝔄l} (lts: hlist (λ 𝔄, option (lty 𝔄)) 𝔄l) (j: fin (length 𝔄l)) :
    uvm (ults_bcs o c m lts) !! fin_to_nat j = Some true ↔ is_Some (lts +!! j).
  Proof.
    rewrite uvm_lookup /ults_bcs hmap_hlookup. destruct (lts +!! j).
    - rewrite bool_decide_true; [|by eexists]. split; [intros _; by eexists|done].
    - rewrite bool_decide_false; [|by intros []]. split; [done|by intros []].
  Qed.

  Lemma jcnt_cons_b UL 𝔄l vm (j: fin (length 𝔄l)) js k b : vm !! fin_to_nat j = Some b →
    jcnt UL 𝔄l vm (j :: js) k = ((if b && bytes_backend.in_range (union_off UL 𝔄l j) (syn_bsize (𝔄l !!ₗ j)) k
      then 1 else 0) + jcnt UL 𝔄l vm js k)%nat.
  Proof.
    intros Hb. rewrite jcnt_cons Hb.
    destruct b; [rewrite bool_decide_true //|rewrite bool_decide_false //].
  Qed.

  Local Lemma length_filter_0 {A} (P: A → Prop) `{∀ x, Decision (P x)} (xs: list A) :
    (∀ x, x ∈ xs → ¬ P x) → length (filter P xs) = 0%nat.
  Proof.
    induction xs as [|x xs IH]; intros Hn; [done|]. rewrite filter_cons decide_False; [|apply Hn; by left].
    apply IH. intros y Hy. apply Hn. by right.
  Qed.

  Local Lemma length_filter_1 {A} (P: A → Prop) `{∀ x, Decision (P x)} (xs: list A) a :
    NoDup xs → a ∈ xs → P a → (∀ x, x ∈ xs → P x → x = a) → length (filter P xs) = 1%nat.
  Proof.
    induction xs as [|x xs IH]; intros Hnd Ha HP Hu; [by apply elem_of_nil in Ha|].
    apply NoDup_cons in Hnd as [Hx Hnd]. rewrite filter_cons. case_decide as Hpx.
    - have Hxa : x = a by apply Hu; [left|]. subst x.
      simpl. f_equal. apply length_filter_0. intros y Hy Hpy. apply Hx.
      by rewrite -(Hu y (elem_of_list_further _ _ _ Hy) Hpy).
    - apply IH; [done| |done|].
      + apply elem_of_cons in Ha as [->|?]; [done|done].
      + intros y Hy. apply Hu. by right.
  Qed.

  (** The bytes of a place of a cell-free type that owns its bytes, at a backend: plain, valid
      at the reads of the type at a valid position ([moved_rd]), at an aligned location. *)
  Definition nb_stmt {𝔄} (lt: lty 𝔄) : Prop :=
    ∀ E bk o iv m p r tπ d g tid l, ↑bkN ⊆ E → lty_forget lt → syn_nocell 𝔄 → pat_tok p →
      bk_wf bk -∗ ltype_obownb bk o false false iv lt m p r tπ d g tid l ={E}=∗
      ∃ bs, ⌜length bs = syn_bsize 𝔄 ∧ moved_rd iv 𝔄 bs ∧ loc_aligned l (syn_align 𝔄)⌝ ∗ bkbytes bk l bs.

  Local Lemma fb_erase_inr_nb (bs: list abyte) : fb_erase <$> ((inr <$> bs): list fbyte) = bs.
  Proof. induction bs as [|b bs IH]; [done|]. rewrite !fmap_cons IH. done. Qed.

  Lemma bkfrz_nb iv {𝔄} bk (ty: type 𝔄) l x fbs : syn_nocell 𝔄 →
    bkfrz bk ty l x fbs ⊢
    ∃ bs, ⌜length bs = syn_bsize 𝔄 ∧ moved_rd iv 𝔄 bs ∧ loc_aligned l (syn_align 𝔄)⌝ ∗ bkbytes bk l bs.
  Proof.
    iIntros (Hn) "Fz". iDestruct (bkfrz_pbrel with "Fz") as %Hy.
    iDestruct (bkfrz_aligned with "Fz") as %Hal.
    rewrite bkfrz_b bytes_frz_b_g. iDestruct "Fz" as "[B G]".
    iDestruct (bytes_frz_g_nocell_plain with "G") as %Hp; [done|].
    iDestruct (bytes_frz_g_length with "G") as %Hl.
    destruct (plain_inr fbs) as [bs ->]; [by apply Forall_forall|].
    iExists bs. iFrame "B". rewrite length_fmap in Hl. iPureIntro. split_and!; [done| |by rewrite -(ty_align_eq ty)].
    rewrite -(fb_erase_inr_nb bs). apply moved_rd_reads, pb_reads_ok_sem.
    eapply (pbrel_pb_sem (vπ x inhabitant)); [apply Hy|by rewrite length_fmap].
  Qed.

  Lemma ptr_bcell_nb iv {𝔅} 𝔄 bk l l' (r': prfn 𝔅) tπ :
    syn_pbytes 𝔄 = syn_pbytes (boxₛ 𝔅) ∨ syn_pbytes 𝔄 = syn_pbytes (uniq_borₛ 𝔅) →
    syn_bsize 𝔄 = mty_size (ptr_mty (syn_kind 𝔅)) → syn_align 𝔄 = PTR_ALIGN →
    ptr_bcellb bk l l' (prfn_pmeta r') tπ ⊢
      ∃ bs, ⌜length bs = syn_bsize 𝔄 ∧ moved_rd iv 𝔄 bs ∧ loc_aligned l (syn_align 𝔄)⌝ ∗ bkbytes bk l bs.
  Proof.
    iIntros (Hpb Hsz Hal) "(%bs & %Ht & C)". rewrite ptr_vcell_atb_eq bkmt_b.
    iDestruct "C" as "(B & %Hpv & %Ha)". iExists bs. iFrame "B".
    iPureIntro. split_and!.
    - rewrite Hsz (ptr_vbytes_length _ _ _ Hpv) /prfn_pmeta syn_kind_pmeta. done.
    - apply moved_rd_reads. destruct (pb_reads_ok_ptr l' (prfn_wit r') bs Hpv) as [H1 H2].
      destruct Hpb as [-> | ->]; done.
    - by rewrite Hal.
  Qed.

  (** The bytes of a struct from those of its fields and its padding, valid at the reads of the
      struct if the fields are valid at theirs (as [mem_rd_struct]). *)
  Local Lemma moved_rd_fill_fields iv L 𝔄l (bss: list (list abyte)) (bs: list abyte) :
    Forall2 (λ 𝔅 bs, length bs = syn_bsize 𝔅 ∧ moved_rd iv 𝔅 bs) 𝔄l bss → length bs = struct_size L 𝔄l →
    moved_rd iv (structₛ L 𝔄l) (fill_fields (zip (struct_offs L 𝔄l) bss) bs).
  Proof.
    intros Hbss Hbs. destruct iv; [|done]. rewrite /moved_rd.
    change (syn_pbytes (structₛ L 𝔄l)) with
      (PBTuple (zip (struct_offs L 𝔄l) (syn_pbytes <$> 𝔄l)) (struct_size L 𝔄l)).
    apply pb_reads_ok_tuple. apply Forall_lookup. intros k [o pb] Hk. cbn [fst snd].
    rewrite lookup_zip_with in Hk. destruct (struct_offs L 𝔄l !! k) as [o'|] eqn:Ho; [|by simpl in Hk].
    simpl in Hk. rewrite list_lookup_fmap in Hk. destruct (𝔄l !! k) as [𝔅|] eqn:H𝔅; [|by simpl in Hk].
    injection Hk as <- <-.
    destruct (Forall2_lookup_l _ _ _ _ _ Hbss H𝔅) as (bsk & Hbk & Hlk & Hrk).
    have Hdisj := struct_fields_disjoint L 𝔄l. have Hin := struct_fields_bounds L 𝔄l.
    have Hf : ∀ j o2 𝔅2, struct_offs L 𝔄l !! j = Some o2 → 𝔄l !! j = Some 𝔅2 →
      struct_fields L 𝔄l !! j = Some (o2, syn_mty 𝔅2).
    { intros j o2 𝔅2 H1 H2. by rewrite /struct_fields lookup_zip_with H1 /= list_lookup_fmap H2. }
    rewrite syn_pbytes_size -Hlk.
    rewrite (list_slice_fill_fields _ _ k o' bsk); [done|by rewrite lookup_zip_with Ho /= Hbk| |].
    - intros k' o2 e' Hk' Hi. rewrite lookup_zip_with in Hi.
      destruct (struct_offs L 𝔄l !! k') as [o2'|] eqn:Ho2; [|done]. simpl in Hi.
      destruct (bss !! k') as [e2|] eqn:He2; [|done]. injection Hi as <- <-.
      destruct (Forall2_lookup_r _ _ _ _ _ Hbss He2) as (𝔅2 & H𝔅2 & Hl2 & _).
      rewrite Hl2 Hlk /syn_bsize.
      by destruct (Hdisj k' k o2' (syn_mty 𝔅2) o' (syn_mty 𝔅)) as [?|?]; [done|by apply Hf|by apply Hf|left|right].
    - rewrite Hlk Hbs /syn_bsize. exact (Forall_lookup_1 _ _ _ _ Hin (Hf k o' 𝔅 Ho H𝔅)).
  Qed.

  Local Lemma fields_nb E bk o iv m {𝔄l} (lts: hlist lty 𝔄l) offs ps rs tπs d g tid l :
    ↑bkN ⊆ E → HForall (λ _ lt, nb_stmt lt) lts → ltys_forget lts → forallb syn_nocell 𝔄l →
    Forall (λ p, pat_tok p) ps → length offs = length 𝔄l →
    bk_wf bk -∗ fields_bnode offs (hmap (λ _ lt, ltype_obownb bk o false false iv lt m) lts) ps rs tπs d g tid l
    ={E}=∗ ∃ bss, ⌜Forall2 (λ 𝔅 bs, length bs = syn_bsize 𝔅 ∧ moved_rd iv 𝔅 bs) 𝔄l bss⌝ ∗
      [∗ list] o; bs ∈ offs; bss, bkbytes bk (l +ₗ Z.of_nat o) bs.
  Proof.
    intros HE IH. revert offs ps rs tπs. induction IH as [|𝔅 𝔅l lt lts IHh IHt IH'];
      intros offs ps rs tπs Hf Hn Hps Hlo; iIntros "#BK H".
    - destruct offs; [|done]. iModIntro. iExists []. by iSplit.
    - destruct offs as [|o0 offs]; [done|]. destruct tπs as [|tπ tπs]; [done|].
      destruct Hf as (_ & Hfl & Hf). move: Hn=> /= /andb_True[Hn1 Hn]. cbn [fields_bnode hmap].
      iDestruct "H" as "[H Hs]".
      have Hp : pat_tok (default PatLeaf (head ps)) by destruct ps; [done|by apply Forall_cons in Hps as [? _]].
      have Hps' : Forall (λ p, pat_tok p) (tail ps) by destruct ps; [constructor|by apply Forall_cons in Hps as [_ ?]].
      iMod (IHh with "BK H") as (bs (Hbs & Hrd & _)) "B"; [done..|].
      iMod (IH' with "BK Hs") as (bss Hbss) "Bs"; [done|done|done|simpl in Hlo; lia|].
      iModIntro. iExists (bs :: bss). iSplit; [iPureIntro; by constructor|]. iFrame.
  Qed.

  (** Retire the references of the cell-free valid fields [js] of a union (their stored bytes
      are plain); the valid fields that may embed cells are kept. *)
  Lemma uchildren_nb E γ bk l UL {𝔄l} (lts: hlist (λ 𝔄, option (lty 𝔄)) 𝔄l) o m pp
      (rs: plist (λ 𝔅, option (prfn 𝔅)) 𝔄l) (tπs: fin (length 𝔄l) → proph btree) d g tid fbs base js :
    ↑bkN ⊆ E → length fbs = union_size UL 𝔄l →
    (∀ j lt, lts +!! j = Some lt → syn_nocell (𝔄l !!ₗ j) → nb_stmt lt ∧ lty_forget lt) → pat_tok pp →
    bk_wf (γ :: bk) -∗
    bkslots γ l fbs (λ k, Some (base k + jcnt UL 𝔄l (uvm (ults_bcs o false m lts)) js k)%nat) -∗
    ([∗ list] j ∈ js, uchild (ults_bcs o false m lts +!! j) (γ :: bk) (pat_nth pp j) (rs -!! j) (tπs j) d g tid
      (l +ₗ union_off UL 𝔄l j)) ={E}=∗
    bkslots γ l fbs (λ k, Some (base k + jcnt UL 𝔄l (ucvm lts) js k)%nat) ∗
    ⌜∀ (j: fin (length 𝔄l)) k fb, j ∈ js → is_Some (lts +!! j) → syn_nocell (𝔄l !!ₗ j) →
       (union_off UL 𝔄l j ≤ k < union_off UL 𝔄l j + syn_bsize (𝔄l !!ₗ j))%nat →
       fbs !! k = Some fb → is_plain fb⌝ ∗
    [∗ list] j ∈ js, if ucb lts j then
      uchild (ults_bcs o false m lts +!! j) (γ :: bk) (pat_nth pp j) (rs -!! j) (tπs j) d g tid
        (l +ₗ union_off UL 𝔄l j) else True.
  Proof.
    intros HE Hl IH Hp. set cs := ults_bcs o false m lts.
    revert base. induction js as [|j js IHjs]; intros base; iIntros "#BK Sl Cs".
    { iModIntro. iSplitL "Sl"; [by rewrite /jcnt|]. iSplitR; [|done].
      iPureIntro. intros j k fb Hj. by apply elem_of_nil in Hj. }
    rewrite !big_sepL_cons. iDestruct "Cs" as "[C Cs]".
    have Hb := union_off_bound UL 𝔄l j.
    have Hcs : cs +!! j = match lts +!! j with
      | Some lt => Some (λ bk', ltype_obownb bk' o false false false lt m) | None => None end
      by rewrite /cs /ults_bcs hmap_hlookup.
    have Hcj := ucvm_lookup lts j.
    have Hvj : uvm cs !! fin_to_nat j = Some (bool_decide (is_Some (lts +!! j))).
    { rewrite uvm_lookup Hcs. f_equal. apply bool_decide_ext.
      destruct (lts +!! j); split; intros [? ?]; try done; by eexists. }
    iRevert "C Sl". rewrite /uchild Hcs. iIntros "C Sl".
    destruct (lts +!! j) as [lt|] eqn:Hj; last first.
    - (* an invalid field *)
      rewrite bool_decide_false in Hvj Hcj; [|by intros []..].
      destruct (rs -!! j) as [rj|]; [done|].
      iMod (IHjs base with "BK [Sl] Cs") as "(Sl & %Hpl & Cs)".
      { iApply (bkslots_ext with "Sl"). intros k _. by rewrite (jcnt_cons_b _ _ _ _ _ _ _ Hvj). }
      iModIntro. iSplitL "Sl".
      { iApply (bkslots_ext with "Sl"). intros k _. by rewrite (jcnt_cons_b _ _ _ _ _ _ _ Hcj). }
      iSplitR; [|iFrame "Cs"; by destruct (ucb lts j)].
      iPureIntro. intros j' k fb [->|Hj']%elem_of_cons; [rewrite Hj; by intros []|]. by apply Hpl.
    - rewrite bool_decide_true in Hvj Hcj; [|by eexists..]. simpl in Hcj.
      destruct (rs -!! j) as [rj|] eqn:Er; [|done].
      destruct (syn_nocell (𝔄l !!ₗ j)) eqn:Hnc; simpl in Hcj.
      + (* a cell-free field: its plain bytes are retired *)
        destruct (IH j lt Hj) as [IHj Hfj]; [by rewrite Hnc|].
        iMod (IHj E (γ :: bk) o false m (pat_nth pp j) rj (tπs j) d g tid with "BK C") as (bs (Hbs & _)) "B";
          [done|done|by rewrite Hnc|by apply pat_tok_nth|].
        rewrite /bkbytes.
        iDestruct (bkslots_agree with "Sl B") as %Hag; [rewrite length_fmap Hbs Hl; lia|].
        have Hsl : list_slice (union_off UL 𝔄l j) (syn_bsize (𝔄l !!ₗ j)) fbs = inr <$> bs.
        { apply list_eq=> k. rewrite lookup_list_slice. case_decide as Hk.
          - destruct (lookup_lt_is_Some_2 (inr <$> bs : list fbyte) k) as [fb' Hfb']; [rewrite length_fmap; lia|].
            rewrite Hfb'. by destruct (Hag k fb' Hfb') as [-> _].
          - rewrite lookup_ge_None_2 // length_fmap. lia. }
        have Hplj : ∀ k fb, (union_off UL 𝔄l j ≤ k < union_off UL 𝔄l j + syn_bsize (𝔄l !!ₗ j))%nat →
            fbs !! k = Some fb → is_plain fb.
        { intros k fb Hk Hfb.
          have Hlk : list_slice (union_off UL 𝔄l j) (syn_bsize (𝔄l !!ₗ j)) fbs !! (k - union_off UL 𝔄l j)%nat = Some fb.
          { rewrite lookup_list_slice decide_True; [|lia]. rewrite -Hfb. f_equal. lia. }
          rewrite Hsl in Hlk. apply list_lookup_fmap_Some in Hlk as (b & ? & ?). subst. by eexists. }
        iAssert (bkslots γ l fbs (λ k, if bytes_backend.in_range (union_off UL 𝔄l j) (syn_bsize (𝔄l !!ₗ j)) k
          then S <$> Some (base k + jcnt UL 𝔄l (uvm cs) js k)%nat else Some (base k + jcnt UL 𝔄l (uvm cs) js k)%nat))%I
          with "[Sl]" as "Sl".
        { iApply (bkslots_ext with "Sl"). intros k _. rewrite (jcnt_cons_b _ _ _ _ _ _ _ Hvj) /=.
          destruct (bytes_backend.in_range _ _ k); simpl; f_equal; lia. }
        rewrite -Hsl.
        iDestruct (bkslots_issue γ bk l fbs _ (union_off UL 𝔄l j) (syn_bsize (𝔄l !!ₗ j))
          with "[$Sl $B]") as "Sl"; [lia|done|].
        iMod (IHjs base with "BK Sl Cs") as "(Sl & %Hpl & Cs)".
        iModIntro. iSplitL "Sl".
        { iApply (bkslots_ext with "Sl"). intros k _. by rewrite (jcnt_cons_b _ _ _ _ _ _ _ Hcj). }
        iSplitR; [|iFrame "Cs"; by rewrite (ucb_of_ucvm _ _ _ Hcj)].
        iPureIntro. intros j' k fb [->|Hj']%elem_of_cons; [intros _ _; by apply Hplj|]. by apply Hpl.
      + (* a field that may embed cells: kept *)
        iMod (IHjs (λ k, base k + if bytes_backend.in_range (union_off UL 𝔄l j) (syn_bsize (𝔄l !!ₗ j)) k
          then 1 else 0)%nat with "BK [Sl] Cs") as "(Sl & %Hpl & Cs)".
        { iApply (bkslots_ext with "Sl"). intros k _. rewrite (jcnt_cons_b _ _ _ _ _ _ _ Hvj) /=.
          destruct (bytes_backend.in_range _ _ k); simpl; f_equal; lia. }
        iModIntro. iSplitL "Sl".
        { iApply (bkslots_ext with "Sl"). intros k _. rewrite (jcnt_cons_b _ _ _ _ _ _ _ Hcj) /=.
          destruct (bytes_backend.in_range _ _ k); simpl; f_equal; lia. }
        iSplitR; [|rewrite (ucb_of_ucvm _ _ _ Hcj); iFrame].
        iPureIntro. intros j' k fb [->|Hj']%elem_of_cons; [by rewrite Hnc|]. by apply Hpl.
  Qed.

  Lemma ltype_obownb_nb {𝔄} (lt: lty 𝔄) : nb_stmt lt.
  Proof.
    induction 𝔄, lt as [𝔄 ty|𝔄 ty α|𝔄 lt κ' IH|𝔄 n lt IH|𝔄l L u lts IH|𝔄 ltc α IHc|𝔄l EL tyl i lt IH|𝔄 lt κ' IH|𝔄 ty|𝔄 lt κ' IH|𝔄 ty|𝔄 ty0|𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2|𝔄 n Hn ty0 lt IH|𝔄l UL tyl ults IHu|𝔄 lto tyo κo κlo IHo|𝔄 tyr κr κr'|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm]
      using lty_ind';
      iIntros (E bk o iv m p r tπ d g tid l HE Hf Hnc Hp) "#BK H"; try done.
    - (* OfTy *)
      cbn [ltype_obownb]. iDestruct "H" as (bπ Hb) "H". rewrite leaf_bownb_tok //.
      destruct r as [lr|]; [|done]. iDestruct "H" as (x fbs) "(_ & _ & Fz & _)".
      iModIntro. by iApply (bkfrz_nb iv).
    - (* UniqLty *)
      cbn [ltype_obownb]. destruct r as [?|[[l' r'] ξi]]; [done|].
      iDestruct "H" as (tπ') "(C & _)". iModIntro.
      iApply (ptr_bcell_nb iv (uniq_borₛ 𝔄) with "C"); [by right|done|apply syn_align_uniq_bor].
    - (* OwnPtrLty *)
      cbn [ltype_obownb]. destruct r as [?|[[l' bs] r']]; [done|].
      iDestruct "H" as (tπ') "(C & _)". iModIntro.
      iApply (ptr_bcell_nb iv (boxₛ 𝔄) with "C"); [by left|done|apply syn_align_box].
    - (* GStructLty *)
      apply lty_forget_struct in Hf as [-> Hf]. cbn [ltype_obownb].
      destruct r as [?|rs]; [done|]. iDestruct "H" as (tπs bs Htπ) "[N Pad]".
      rewrite (hmap_lastb_const (λ _ lt, ltype_obownb bk o false false iv lt m)).
      iMod (fields_nb with "BK N") as (bss Hbss) "Bs";
        [done|done|done|done|by apply pat_tok_pat_struct|by rewrite length_struct_offs|].
      rewrite struct_vpad_atb_eq. iDestruct "Pad" as "[[%Hbs Pad] %Ha]".
      set fbss : list (list fbyte) := (λ bs: list abyte, (inr <$> bs : list fbyte)) <$> bss.
      have Hfl : Forall2 (λ 𝔅 fb, length fb = syn_bsize 𝔅) 𝔄l fbss.
      { apply Forall2_fmap_r. eapply Forall2_impl; [done|]. intros ?? [<- _]. rewrite /compose /=. by rewrite length_fmap. }
      iAssert ([∗ list] o; fb ∈ struct_offs L 𝔄l; fbss, bkfbytes bk (l +ₗ Z.of_nat o) fb)%I
        with "[Bs]" as "Bs"; [by rewrite big_sepL2_fmap_r|].
      iCombine "Bs Pad" as "B". rewrite (struct_bytes_xr bk L fbss l bs) //.
      have Hzip : zip (struct_offs L 𝔄l) fbss =
        (λ p: nat * list abyte, (p.1, (inr <$> p.2 : list fbyte))) <$> zip (struct_offs L 𝔄l) bss.
      { rewrite /fbss. generalize (struct_offs L 𝔄l). clear. induction bss as [|bs bss IH]; intros [|o offs]; try done.
        simpl. by rewrite IH. }
      rewrite Hzip -fmap_fill_fields.
      iModIntro. iExists _. iFrame "B". iPureIntro. split_and!.
      + rewrite length_fill_fields Hbs. by rewrite syn_bsize_struct.
      + by apply moved_rd_fill_fields.
      + done.
    - (* SumLty *)
      destruct Hf as [_ Hf]. cbn [ltype_obownb]. destruct r as [?|s]; [done|].
      rewrite /sum_bnodeb. destruct (psum_proj i s) as [r'|] eqn:Hs; [|done].
      iDestruct "H" as (b1 b2 tπ' Htπ) "[R C]".
      iMod (IH with "BK C") as (bp (Hbp & _)) "P";
        [done|done|by apply (nocelll_lookup 𝔄l i)|by apply pat_tok_sum|].
      rewrite enum_rest_atb_eq !bkmt_b. iDestruct "R" as "(B1 & B2 & %Hok & %Hal)".
      have Hok' := Hok. destruct Hok' as (H1 & H2 & _).
      iModIntro. iExists (b1 ++ bp ++ b2). rewrite !bkbytes_app H1 Hbp shift_loc_assoc_nat. iFrame.
      iPureIntro. rewrite !length_app syn_bsize_enum. split_and!; [lia|apply moved_rd_reads, pb_reads_ok_enum|done].
    - (* ShrLty *)
      cbn [ltype_obownb]. iDestruct "H" as "[H _]". iDestruct "H" as (bπ Hb) "H".
      rewrite leaf_bownb_tok //. destruct r as [lr|]; [|done].
      iDestruct "H" as (x fbs) "(_ & _ & Fz & _)". iModIntro. by iApply (bkfrz_nb iv).
    - (* OfRes *)
      cbn [ltype_obownb]. destruct r as [lr|]; [|done].
      iDestruct "H" as (x fbs) "(_ & _ & Fz & _)". iModIntro. by iApply (bkfrz_nb iv).
    - (* ResUniqLty *)
      cbn [ltype_obownb]. rewrite /res_bnodeb. destruct r as [?|[[l' r'] ξi]]; [done|].
      iDestruct "H" as "(C & _)". iModIntro.
      iApply (ptr_bcell_nb iv (uniq_borₛ 𝔄) with "C"); [by right|done|apply syn_align_uniq_bor].
    - (* Moved *)
      cbn [ltype_obownb]. destruct r as [lr|]; [|done].
      iDestruct "H" as (bs fbs) "(_ & _ & [Pt %Hl] & %Hal & _ & %Hrd)". rewrite bkmt_b.
      iModIntro. iExists bs. iFrame. iPureIntro. split_and!; [by rewrite -(ty_bsize_eq ty)|done|].
      by rewrite -(ty_align_eq ty).
    - (* UnionLty *)
      have Hf' := proj1 (lty_forget_union UL tyl ults) Hf.
      have Hx : union_excl UL 𝔄l (ults_excl ults) = [].
      { by rewrite -(lty_excl_union UL tyl) (lty_excl_forget _ Hf). }
      cbn [ltype_obownb]. rewrite /union_cnode. destruct r as [?|[rc rs]]; [done|].
      change (hmap (G:=λ 𝔅, option (ucfun 𝔅)) (λ _ ol, match ol with
        | Some lt => Some (λ bk', ltype_obownb bk' o false false false lt m) | None => None end) ults)
        with (ults_bcs o false m ults).
      set cs := ults_bcs o false m ults.
      iDestruct "H" as (Hpat Hap γ fbs tπs Hpure) "(%Hγ & #Sto & Sl & Cs)".
      destruct Hpure as (Hlen & Hal & _ & Hfr & _).
      fold (uvm cs). rewrite Hx.
      iAssert (bkslots γ l fbs (λ k, Some (0 + jcnt UL 𝔄l (uvm cs) (fin_enum (length 𝔄l)) k)%nat))%I
        with "[Sl]" as "Sl".
      { iApply (bkslots_ext with "Sl"). intros k _. rewrite /uslots. case_decide; [set_solver|]. done. }
      iMod (uchildren_nb E γ bk l UL ults o m (pat_sum p) rs tπs d g tid fbs (λ _, 0%nat)
        with "[$BK $Sto //] Sl Cs") as "(Sl & %Hpl & _)"; [done|done| |by apply pat_tok_sum|].
      { intros j lt Hj _. split; [|by apply (Hf' j lt Hj)].
        have := HForall_hlookup _ _ j IHu. rewrite Hj. intros H. by apply H. }
      have Hc0 : ∀ k, jcnt UL 𝔄l (ucvm ults) (fin_enum (length 𝔄l)) k = 0%nat.
      { intros k. apply length_filter_0. intros j _ [Hj _]. apply ucvm_true in Hj as [_ Hj].
        apply Hj, (nocelll_lookup 𝔄l j Hnc). }
      iMod (fupd_mask_subseteq {[γ]}) as "Cl"; [set_solver|].
      iMod (bkslots_withdraw γ bk l fbs _ 0 (length fbs) with "Sto Sl") as "[_ B]";
        [lia|intros i _; cbv beta; by rewrite Hc0|].
      iMod "Cl" as "_". rewrite shift_loc_0 list_slice_all.
      have Hpl' : ∀ fb, fb ∈ fbs → is_plain fb.
      { intros fb (k & Hk)%elem_of_list_lookup_1.
        destruct (decide (Exists (λ j: fin (length 𝔄l), is_Some (ults +!! j) ∧
          (union_off UL 𝔄l j ≤ k < union_off UL 𝔄l j + syn_bsize (𝔄l !!ₗ j))%nat) (fin_enum (length 𝔄l))))
          as [(j & _ & Hj & Hjk)%Exists_exists|Hn].
        - apply (Hpl j k fb); [apply elem_of_fin_enum|done|apply (nocelll_lookup 𝔄l j Hnc)|done|done].
        - apply (proj1 Hfr k fb Hk). intros j Hj Hjk. apply Hn, Exists_exists. exists j.
          split; [apply elem_of_fin_enum|]. split; [by apply (uvm_bcs_true o false m)|done]. }
      destruct (plain_inr fbs Hpl') as [bs ->].
      iModIntro. iExists bs. iFrame "B". iPureIntro. split_and!; [|apply moved_rd_reads, pb_reads_ok_union|done].
      by rewrite length_fmap in Hlen; rewrite Hlen syn_bsize_union.
    - (* OpenedLty *)
      cbn [ltype_obownb]. rewrite /opened_bnode. destruct p as [| | | | | | |κo' κl' p'|]; try done.
      iDestruct "H" as "[_ H]". by iMod (IHo with "BK H") as "$".
    - (* SumAnyLty *)
      have {}Hf := proj1 (lty_forget_sumany ELs ltss) Hf. cbn [ltype_obownb]. rewrite /sum_any_bnodeb.
      destruct r as [?|s]; [done|]. destruct (to_xsum s) as [j r'].
      iDestruct "H" as (b1 b2 tπ' Htπ) "(R & C)". rewrite hmap_hlookup.
      iDestruct "C" as "[_ C]". destruct (Hf j) as [_ Hfj].
      have IHj := HForall_hlookup _ _ j IHs.
      iMod (IHj with "BK C") as (bp (Hbp & _)) "P";
        [done|done|by apply (nocelll_lookup 𝔄s j)|by apply pat_tok_nth, pat_tok_sum|].
      rewrite enum_rest_atb_eq !bkmt_b. iDestruct "R" as "(B1 & B2 & %Hok & %Hal)".
      have Hok' := Hok. destruct Hok' as (H1 & H2 & _).
      iModIntro. iExists (b1 ++ bp ++ b2). rewrite !bkbytes_app H1 Hbp shift_loc_assoc_nat. iFrame.
      iPureIntro. rewrite !length_app syn_bsize_enum. split_and!; [lia|apply moved_rd_reads, pb_reads_ok_enum|done].
    - (* MaybeMoved *)
      cbn [ltype_obownb]. iDestruct "H" as (b) "[_ H]". destruct b.
      + iDestruct "H" as (bπ Hb) "H". rewrite leaf_bownb_tok //.
        destruct r as [lr|]; [|done]. iDestruct "H" as (x fbs) "(_ & _ & Fz & _)".
        iModIntro. by iApply (bkfrz_nb iv).
      + destruct r as [lr|]; [|done].
        iDestruct "H" as (bs fbs) "(_ & _ & [Pt %Hl] & %Hal & _ & %Hrd)". rewrite bkmt_b.
        iModIntro. iExists bs. iFrame. iPureIntro. split_and!; [by rewrite -(ty_bsize_eq tyM)|done|].
        by rewrite -(ty_align_eq tyM).
  Qed.

  (** * The memory of an unfolded union with its cells forgotten *)

  (** The statement of [ltype_own_fg_open] (below) for a place [lt]. *)
  Definition fg_stmt Reg o m d g tid {𝔄} (lt: lty 𝔄) : Prop :=
    ∀ (iv: bool) r l, lty_forget lt → lty_rok lt (lty_pat lt) r →
      greg_open Reg -∗ ltype_own_ogcp o false false iv lt (Owned m) (lty_pat lt) r d g tid l ={lazyE}=∗
      greg_open Reg ∗ fg_out iv 𝔄 l.

  Lemma bkN_lazyE : ↑bkN ⊆ lazyE.
  Proof. trans (↑NllftG : coPset); [rewrite /bkN; solve_ndisj|apply lazyE_NllftG]. Qed.

  (** Exchange the references of the valid fields [js] that may embed cells (their bytes are
      at count 1) for their bytes in memory, and forget their cells. *)
  Lemma uchildren_fg Reg γ l UL {𝔄l} (lts: hlist (λ 𝔄, option (lty 𝔄)) 𝔄l) o m pp
      (rs: plist (λ 𝔅, option (prfn 𝔅)) 𝔄l) (tπs: fin (length 𝔄l) → proph btree) d g tid fbs js f :
    γ ∈ (↑bkN : coPset) → length fbs = union_size UL 𝔄l →
    (∀ j lt, lts +!! j = Some lt → fg_stmt Reg o m d g tid lt ∧ lty_forget lt ∧ pat_nth pp j = lty_pat lt) →
    (∀ j lt r', lts +!! j = Some lt → rs -!! j = Some r' → lty_rok lt (lty_pat lt) r') →
    (∀ i n (j: fin (length 𝔄l)), j ∈ js → ucvm lts !! fin_to_nat j = Some true →
      bytes_backend.in_range (union_off UL 𝔄l j) (syn_bsize (𝔄l !!ₗ j)) i → f i = Some n → n = 1%nat) →
    vc_sto γ (bkb []) -∗ greg_open Reg -∗ bkslots γ l fbs f -∗
    ([∗ list] j ∈ js, if ucb lts j then
      uchild (ults_bcs o false m lts +!! j) [γ] (pat_nth pp j) (rs -!! j) (tπs j) d g tid
        (l +ₗ union_off UL 𝔄l j) else True) ={lazyE}=∗
    greg_open Reg ∗ ∃ f', bkslots γ l fbs f' ∗
      ⌜∀ i, f' i = f i ∨ (f' i = None ∧ ∃ j: fin (length 𝔄l), j ∈ js ∧ ucvm lts !! fin_to_nat j = Some true ∧
        bytes_backend.in_range (union_off UL 𝔄l j) (syn_bsize (𝔄l !!ₗ j)) i)⌝ ∗
      ⌜∀ i (j: fin (length 𝔄l)), j ∈ js → ucvm lts !! fin_to_nat j = Some true →
        bytes_backend.in_range (union_off UL 𝔄l j) (syn_bsize (𝔄l !!ₗ j)) i → f' i = None⌝ ∗
      [∗ list] j ∈ js, if ucb lts j then
        mem_rd false (𝔄l !!ₗ j) (l +ₗ union_off UL 𝔄l j) else True.
  Proof.
    intros Hγ Hl IH Hrok. revert f. induction js as [|j js IHjs]; intros f Hf; iIntros "#Sto O Sl Cs".
    { iModIntro. iFrame "O". iExists f. iFrame "Sl". iSplit; [iPureIntro; intros i; by left|].
      iSplit; [|done]. iPureIntro. intros i j Hj. by apply elem_of_nil in Hj. }
    rewrite !big_sepL_cons. iDestruct "Cs" as "[C Cs]".
    destruct (ucb lts j) eqn:Hc; last first.
    { iMod (IHjs with "Sto O Sl Cs") as "($ & %f' & Sl & %H1 & %H2 & Ms)".
      { intros i n j' Hj'. apply (Hf i n j'). by apply elem_of_cons; right. }
      iModIntro. iExists f'. rewrite big_sepL_cons Hc. iFrame "Sl Ms". iPureIntro. split.
      - intros i. destruct (H1 i) as [?|[? (j' & ? & ? & ?)]]; [by left|].
        right. split; [done|]. exists j'. split; [by apply elem_of_cons; right|done].
      - intros i j' [->|Hj']%elem_of_cons Hcj'; [by rewrite (ucb_of_ucvm _ _ _ Hcj') in Hc|]. by apply H2. }
    have Hc' := proj2 (ucvm_ucb lts j) Hc.
    destruct (proj1 (ucvm_true lts j) Hc') as [[lt Hj] Hnc].
    destruct (IH j lt Hj) as (IHj & Hfj & Hpj).
    rewrite /uchild /ults_bcs hmap_hlookup Hj.
    destruct (rs -!! j) as [rj|] eqn:Er; [|done].
    have Hrj := Hrok j lt rj Hj Er.
    have Hb := union_off_bound UL 𝔄l j.
    iMod (ltype_obownb_xr lt lazyE [γ] o false m (pat_nth pp j) rj (tπs j) d g tid with "[] C")
      as (fb Hfb) "[B W]"; [apply bkN_lazyE|done|rewrite Hpj; by apply lty_pat_tok| |].
    { simpl. iSplit; [done|]. by iFrame "Sto". }
    iMod (fupd_mask_subseteq {[γ]}) as "Cl".
    { apply singleton_subseteq_l. by apply bkN_lazyE. }
    iMod (bkslots_xexch γ [] l fbs f (union_off UL 𝔄l j) fb with "Sto [$Sl $B]") as "(_ & Sl & B)".
    { rewrite Hfb Hl. lia. }
    { intros i n Hi. apply (Hf i n j); [by left|done|]. rewrite /bytes_backend.in_range bool_decide_true //. lia. }
    iMod "Cl" as "_".
    iMod ("W" with "[] B") as "C"; [done|].
    iDestruct (ltype_bown_own with "C") as "C". rewrite Hpj.
    iMod (IHj false rj _ Hfj Hrj with "O C") as "(O & M & _)".
    iMod (IHjs (λ i, if bytes_backend.in_range (union_off UL 𝔄l j) (length fb) i then None else f i)
      with "Sto O Sl Cs") as "($ & %f' & Sl & %H1 & %H2 & Ms)".
    { intros i n j' Hj' Hcj' Hr. cbv beta. destruct (bytes_backend.in_range (union_off UL 𝔄l j) (length fb) i); [by intros [=]|].
      apply (Hf i n j'); [by apply elem_of_cons; right|done|done]. }
    iModIntro. iExists f'. rewrite big_sepL_cons Hc. iFrame "Sl Ms M". iPureIntro. split.
    - intros i. destruct (H1 i) as [->|[? (j' & ? & ? & ?)]].
      + destruct (bytes_backend.in_range (union_off UL 𝔄l j) (length fb) i) eqn:Hr; [|by left].
        right. split; [done|]. exists j. split; [by left|]. split; [done|]. by rewrite -Hfb Hr.
      + right. split; [done|]. exists j'. split; [by apply elem_of_cons; right|done].
    - intros i j' [->|Hj']%elem_of_cons Hcj' Hr.
      + destruct (H1 i) as [->|[? _]]; [|done]. by rewrite Hfb (proj1 (Is_true_true _) Hr).
      + by apply (H2 i j').
  Qed.

  (** The stored bytes of the slots at count 0 ([None] slots are skipped). *)
  Lemma bkslots_withdraw_any γ bk l fbs f :
    (∀ i, i < length fbs → f i = None ∨ f i = Some 0%nat) →
    vc_sto γ (bkb bk) ⊢ bkslots γ l fbs f ={{[γ]}}=∗
      [∗ list] i ↦ fb ∈ fbs, if f i is Some _ then bkb bk (l +ₗ i) fb else True.
  Proof.
    iIntros (Hf) "#S C". rewrite /bkslots. iApply big_sepL_fupd.
    iApply (big_sepL_impl with "C"). iIntros "!>" (i fb Hi) "C".
    destruct (Hf i) as [Hn|Hn]; [by eapply lookup_lt_Some| |]; rewrite Hn /=; [done|].
    iMod (vc_withdraw with "S C") as "[_ >$]". done.
  Qed.

  Local Lemma big_sepL_ex_same {A B} (Φ: nat → B → iProp Σ) (xs: list A) (ys: list B) :
    length xs = length ys → ([∗ list] k ↦ y ∈ ys, Φ k y) ⊢ [∗ list] k ↦ _ ∈ xs, ∃ y, Φ k y.
  Proof.
    induction xs as [|x xs IH] in ys, Φ |- *; destruct ys as [|y ys]; simpl; intros Hl; try done.
    iIntros "[H Hs]". iSplitL "H"; [by iExists y|]. iApply (IH with "Hs"). lia.
  Qed.

  (** The memory of a range, byte by byte. *)
  Lemma mapsto_range_pos {A} l (o n: nat) bs (xs: list A) :
    length bs = n → (o + n ≤ length xs)%nat →
    (l +ₗ o) ↦b bs ⊢ [∗ list] i ↦ _ ∈ xs,
      if bytes_backend.in_range o n i then ∃ b, (l +ₗ i) ↦b [b] else True.
  Proof.
    iIntros (Hbs Hle) "Pt". rewrite heap_mapsto_bytes_pos_shift.
    rewrite -{1}(take_drop o xs) -{1}(take_drop n (drop o xs)) !big_sepL_app.
    have Ho : length (take o xs) = o by rewrite length_take; lia.
    have Hn : length (take n (drop o xs)) = n by rewrite length_take length_drop; lia.
    rewrite Ho Hn. iSplitR; [|iSplitL].
    - iApply big_sepL_intro. iIntros "!>" (k x Hk). apply lookup_lt_Some in Hk. rewrite Ho in Hk.
      rewrite /bytes_backend.in_range bool_decide_false; [done|lia].
    - iDestruct (big_sepL_ex_same (λ k b, (l +ₗ (o + k)%nat) ↦b [b])%I (take n (drop o xs)) with "Pt")
        as "Pt"; [lia|].
      iApply (big_sepL_mono with "Pt"). intros k x Hk. apply lookup_lt_Some in Hk. rewrite Hn in Hk.
      rewrite /bytes_backend.in_range bool_decide_true; [done|lia].
    - iApply big_sepL_intro. iIntros "!>" (k x Hk).
      rewrite /bytes_backend.in_range bool_decide_false; [done|lia].
  Qed.

  (** The conversion: the interpretation in [Owned] mode of a place that owns its bytes
      ([lty_forget]), at an unblocked refinement ([lty_rok]), gives its plain bytes, with the
      registry of cells opened (the cells of its bytes are dropped, [mem_cell_forget]). The
      rest (the ghost parts, the pointees of its pointers, the open tokens of its opened
      nodes) is leaked. *)
  Lemma ltype_own_fg_open {iv: bool} Reg {𝔄} (lt: lty 𝔄) o m r d g tid l :
    lty_forget lt → lty_rok lt (lty_pat lt) r →
    greg_open Reg -∗ ltype_own_ogcp o false false iv lt (Owned m) (lty_pat lt) r d g tid l ={lazyE}=∗
    greg_open Reg ∗ fg_out iv 𝔄 l.
  Proof.
    revert iv r l.
    induction 𝔄, lt as [𝔄 ty|𝔄 ty α|𝔄 lt κ' IH|𝔄 n lt IH|𝔄l Lay u lts IH|𝔄 ty α|
      𝔄l EL tyl i lt IH|𝔄 lt κ' IH|𝔄 ty|𝔄 lt κ' IH|𝔄 ty|𝔄 ty0|𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2|
      𝔄 n Hn ty0 lt IH|𝔄l UL tyl ults IH|𝔄 lto tyo κo κlo IHo|𝔄 tyr κr κr'|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm] using lty_ind';
      intros iv r l Hfg Hrok; cbn [lty_forget] in Hfg; try done.
    - (* OfTy *)
      cbn [ltype_own_ogcp lty_pat]. rewrite /leaf_own /leaf_owned_s /leaf_owned.
      destruct r as [lr|]; [|by iIntros "_ []"]. iIntros "O (%x & _ & B & _)".
      by iApply (cbytes_fg with "O B").
    - (* UniqLty *)
      cbn [ltype_own_ogcp lty_pat]. rewrite /uniq_node.
      destruct r as [|[[l' r'] ξi]]; [by iIntros "_ []"|]. iIntros "$ [Pt _] !>".
      by iApply (ptr_vcell_fg_uniq with "Pt").
    - (* OwnPtrLty *)
      cbn [ltype_own_ogcp lty_pat]. rewrite /own_node.
      destruct r as [|[[l' bs] r']]; [by iIntros "_ []"|]. iIntros "$ [Pt _] !>".
      by iApply (ptr_vcell_fg_box with "Pt").
    - (* GStructLty *)
      apply (lty_forget_struct Lay u lts) in Hfg as (-> & Hfg).
      cbn [ltype_own_ogcp lty_pat pat_struct]. rewrite /struct_node.
      destruct r as [|rs]; [by iIntros "_ []"|].
      apply lty_rok_struct in Hrok. cbn [pat_struct lty_pat] in Hrok.
      iIntros "O [F [Pad %Hal]]".
      iMod (fields_fg with "O F") as "($ & %bss & %Hbss & M & %Hw)"; [done|done|done|].
      iDestruct "Pad" as (bsp Hbsp) "Pad".
      iModIntro. iSplitL; [|iSplit; [done|]].
      + iApply (mem_rd_struct iv l Lay 𝔄l bss Hbss). iFrame "M". iExists bsp. by iFrame.
      + iPureIntro. destruct Hw as (ys & fbss & Hys).
        exists ys, (fill_fields (zip (struct_offs Lay 𝔄l) fbss) (inr <$> bsp)). intros π.
        apply pbrel_struct_fill; [by apply (ltys_forget_sized lts)|done|apply Hys].
    - (* SumLty *)
      destruct Hfg as [Hs Hfg]. have ? : Sized (𝔄l !!ₗ i) := lty_sized_Sized lt Hs.
      cbn [ltype_own_ogcp lty_pat pat_sum]. rewrite /sum_node.
      destruct r as [|s]; [by iIntros "_ []"|]. cbn [lty_rok] in Hrok.
      destruct (psum_proj i s) as [r'|] eqn:Hps; [|by iIntros "_ []"].
      iIntros "O [Rest C]".
      iMod (IH with "O C") as "($ & (%bp & Bp & [%Hbp _]) & _ & %Hw)"; [done|done|].
      iDestruct "Rest" as (b1 b2) "(B1 & B2 & %Hr & %Hal)".
      have Hr' := Hr. destruct Hr' as (H1 & H2 & _).
      iModIntro. iSplitL; [|iSplit; [done|]].
      + iExists (b1 ++ bp ++ b2). rewrite !heap_mapsto_bytes_app H1 Hbp shift_loc_assoc_nat.
        iFrame. iPureIntro. rewrite !length_app syn_bsize_enum. split; [lia|].
        apply moved_rd_reads, pb_reads_ok_enum.
      + iPureIntro. destruct Hw as (y & fp & Hy).
        exists (pinj i y : ~~ (enumₛ EL 𝔄l)), ((inr <$> b1) ++ fp ++ (inr <$> b2)). intros π.
        rewrite /= psum_map1_pinj. by apply pbrel_enum_fill.
    - (* ShrLty *)
      cbn [ltype_own_ogcp lty_pat]. rewrite /leaf_own /leaf_owned_s /leaf_owned.
      destruct r as [lr|]; [|by iIntros "_ [[] _]"]. iIntros "O [(%x & _ & B & _) _]".
      by iApply (cbytes_fg with "O B").
    - (* OfRes *)
      cbn [ltype_own_ogcp lty_pat]. rewrite /res_leaf.
      destruct r as [lr|]; [|by iIntros "_ []"]. iIntros "O (%x & _ & B & _)".
      by iApply (cbytes_fg with "O B").
    - (* ResUniqLty *)
      cbn [ltype_own_ogcp lty_pat]. rewrite /res_node.
      destruct r as [|[[l' r'] ξi]]; [by iIntros "_ []"|]. iIntros "$ [Pt _] !>".
      by iApply (ptr_vcell_fg_uniq with "Pt").
    - (* Moved *)
      cbn [ltype_own_ogcp lty_pat]. rewrite /moved_leaf.
      destruct Hrok as [x ->]. iIntros "$ ((%bs & Pt & %Hl & %Hrd) & %Hal & %Hs & %Hw) !>".
      destruct Hw as [fbs Hw]. iSplitL "Pt"; [iExists bs; iFrame; by rewrite -(ty_bsize_eq ty)|].
      iSplit; [by rewrite -(ty_align_eq ty)|]. iPureIntro. by exists x, fbs.
    - (* UnionLty: the valid fields that may embed cells are exchanged for their memory and
         forgotten; the other bytes are plain *)
      have Hf' := proj1 (lty_forget_union UL tyl ults) Hfg.
      have Hx : union_excl UL 𝔄l (ults_excl ults) = [].
      { by rewrite -(lty_excl_union UL tyl) (lty_excl_forget (UnionLty UL tyl ults) Hfg). }
      cbn [ltype_own_ogcp]. rewrite /union_onode /union_cnode.
      destruct r as [?|[rc rs]]; [by iIntros "_ (%tπ & [])"|].
      change (hmap (G:=λ 𝔅, option (ucfun 𝔅)) (λ _ ol, match ol with
        | Some lt => Some (λ bk', ltype_obownb bk' o false false false lt m) | None => None end) ults)
        with (ults_bcs o false m ults).
      set cs := ults_bcs o false m ults.
      iIntros "O (%tπ & %Hpat & %Hap & %γ & %fbs & %tπs & %Hpure & %Hγ & #Sto & Sl & Cs)".
      destruct Hpure as (Hlen & Hal & _ & Hfr & _).
      fold (uvm cs) in Hap. fold (uvm cs) in Hfr. fold (uvm cs). rewrite Hx.
      iAssert (bkslots γ l fbs (λ k, Some (0 + jcnt UL 𝔄l (uvm cs) (fin_enum (length 𝔄l)) k)%nat))%I
        with "[Sl]" as "Sl".
      { iApply (bkslots_ext with "Sl"). intros k _. rewrite /uslots. case_decide; [set_solver|]. done. }
      iMod (uchildren_nb lazyE γ [] l UL ults o m (pat_sum (lty_pat (UnionLty UL tyl ults))) rs tπs d g tid
        fbs (λ _, 0%nat) with "[$Sto //] Sl Cs") as "(Sl & %Hpl & Cs)";
        [apply bkN_lazyE|done| |apply pat_tok_sum, (lty_pat_tok (UnionLty UL tyl ults) Hfg)|].
      { intros j lt Hj _. split; [apply ltype_obownb_nb|by apply (Hf' j lt Hj)]. }
      (* A byte of a valid field that may embed cells is covered by that field only. *)
      have Huniq : ∀ (j j': fin (length 𝔄l)) i, ucvm ults !! fin_to_nat j = Some true →
          is_Some (ults +!! j') →
          (union_off UL 𝔄l j ≤ i < union_off UL 𝔄l j + syn_bsize (𝔄l !!ₗ j))%nat →
          (union_off UL 𝔄l j' ≤ i < union_off UL 𝔄l j' + syn_bsize (𝔄l !!ₗ j'))%nat → j' = j.
      { intros j j' i [Hj Hnc]%ucvm_true Hj' Hi Hi'. destruct (decide (j' = j)) as [|Hne]; [done|].
        exfalso. destruct (Hap j j') as [?|?]; [done|by apply uvm_bcs_true|by apply uvm_bcs_true|done|lia|lia]. }
      have Hc1 : ∀ (j: fin (length 𝔄l)) i, ucvm ults !! fin_to_nat j = Some true →
          bytes_backend.in_range (union_off UL 𝔄l j) (syn_bsize (𝔄l !!ₗ j)) i →
          jcnt UL 𝔄l (ucvm ults) (fin_enum (length 𝔄l)) i = 1%nat.
      { intros j i Hj Hr. rewrite /bytes_backend.in_range in Hr. apply bool_decide_unpack in Hr.
        apply (length_filter_1 _ _ j); [apply NoDup_fin_enum|apply elem_of_fin_enum|done|].
        intros j' _ [Hj' Hr']. apply (Huniq j j' i); [done| |done|done].
        by apply ucvm_true in Hj' as [? _]. }
      iMod (uchildren_fg Reg γ l UL ults o m (pat_sum (lty_pat (UnionLty UL tyl ults))) rs tπs d g tid fbs
        (fin_enum _) _ with "Sto O Sl Cs") as "(O & %f' & Sl & %H1 & %H2 & Ms)"; [done|done| | | |].
      { intros j lt Hj. split; [|split; [by apply (Hf' j lt Hj)|by apply pat_nth_union]].
        have := HForall_hlookup _ _ j IH. rewrite Hj. intros H. exact (H lt eq_refl). }
      { intros j lt r' Hj Hr. rewrite -(pat_nth_union UL tyl ults j lt Hj).
        by apply (proj1 (lty_rok_union UL tyl ults _ _ _) Hrok j lt r'). }
      { intros i n j _ Hj Hr [= <-]. simpl. by apply (Hc1 j i). }
      (* The other bytes are withdrawn from the storage. *)
      have Hcov : ∀ i, (∀ j: fin (length 𝔄l), ucvm ults !! fin_to_nat j = Some true →
          bytes_backend.in_range (union_off UL 𝔄l j) (syn_bsize (𝔄l !!ₗ j)) i = false) →
          jcnt UL 𝔄l (ucvm ults) (fin_enum (length 𝔄l)) i = 0%nat.
      { intros i Hn. apply length_filter_0. intros j _ [Hj Hr]. have := Hn j Hj.
        by rewrite /bytes_backend.in_range bool_decide_true. }
      iMod (fupd_mask_subseteq {[γ]}) as "Cl".
      { apply singleton_subseteq_l. by apply bkN_lazyE. }
      iMod (bkslots_withdraw_any γ [] l fbs f' with "Sto Sl") as "Bs".
      { intros i _. destruct (decide (∃ j: fin (length 𝔄l), ucvm ults !! fin_to_nat j = Some true ∧
          bytes_backend.in_range (union_off UL 𝔄l j) (syn_bsize (𝔄l !!ₗ j)) i)) as [(j & Hj & Hr)|Hn].
        - left. by apply (H2 i j (elem_of_fin_enum j)).
        - destruct (H1 i) as [->|[-> _]]; [right|by left]. cbv beta. rewrite Hcov //.
          intros j Hj. destruct (bytes_backend.in_range (union_off UL 𝔄l j) (syn_bsize (𝔄l !!ₗ j)) i) eqn:Hr; [|done].
          exfalso. apply Hn. exists j. split; [done|]. by rewrite Hr. }
      iMod "Cl" as "_".
      (* The memory of the union, byte by byte. *)
      iAssert ([∗ list] j ∈ fin_enum (length 𝔄l), [∗ list] i ↦ _ ∈ fbs,
        if ucb ults j &&
          bytes_backend.in_range (union_off UL 𝔄l j) (syn_bsize (𝔄l !!ₗ j)) i
        then ∃ b, (l +ₗ i) ↦b [b] else True)%I with "[Ms]" as "Ms".
      { iApply (big_sepL_impl with "Ms"). iIntros "!>" (? j _) "M". destruct (ucb ults j); simpl.
        - iDestruct "M" as (bs) "(Pt & %Hbl & _)".
          iApply (mapsto_range_pos with "Pt"); [done|]. rewrite Hlen. apply union_off_bound.
        - iApply big_sepL_intro. by iIntros "!>" (???). }
      rewrite big_sepL_sepL.
      iAssert ([∗ list] i ↦ _ ∈ fbs, ∃ b, (l +ₗ i) ↦b [b])%I with "[Ms Bs]" as "M".
      { iDestruct (big_sepL_sep_2 with "Ms Bs") as "MB". iApply (big_sepL_impl with "MB").
        iIntros "!>" (i fb Hi) "[M B]". destruct (f' i) as [n|] eqn:Ef.
        - have Hp : is_plain fb.
          { destruct (decide (Exists (λ j: fin (length 𝔄l), is_Some (ults +!! j) ∧
              (union_off UL 𝔄l j ≤ i < union_off UL 𝔄l j + syn_bsize (𝔄l !!ₗ j))%nat) (fin_enum (length 𝔄l))))
              as [(j & _ & Hj & Hji)%Exists_exists|Hn].
            - destruct (syn_nocell (𝔄l !!ₗ j)) eqn:Hnc.
              + apply (Hpl j i fb); [apply elem_of_fin_enum|done|by rewrite Hnc|done|done].
              + exfalso. have Hc : ucvm ults !! fin_to_nat j = Some true by apply ucvm_true; split; [done|rewrite Hnc; simpl; tauto].
                rewrite (H2 i j (elem_of_fin_enum j) Hc) // in Ef.
                rewrite /bytes_backend.in_range bool_decide_true //.
            - apply (proj1 Hfr i fb Hi). intros j Hj Hji. apply Hn, Exists_exists. exists j.
              split; [apply elem_of_fin_enum|]. split; [by apply (uvm_bcs_true o false m)|done]. }
          destruct Hp as [b ->]. iExists b. done.
        - destruct (H1 i) as [Hfi|[_ (j & _ & Hcj & Hr)]]; [by rewrite Ef in Hfi|].
          destruct (elem_of_list_lookup_1 _ _ (elem_of_fin_enum j)) as [idx Hidx].
          iDestruct (big_sepL_lookup _ _ idx j with "M") as "M"; [done|].
          by rewrite (proj1 (ucvm_ucb ults j) Hcj) (proj1 (Is_true_true _) Hr). }
      iDestruct (big_sepL_exist_list with "M") as (bs Hbl) "M".
      rewrite big_sepL2_const_sepL_r. iDestruct "M" as "[_ M]". rewrite -heap_mapsto_bytes_pos.
      iModIntro. iFrame "O". iSplitL; [|iSplit; [done|]].
      + iExists bs. iFrame. iPureIntro. rewrite Hbl Hlen syn_bsize_union. split; [done|].
        apply moved_rd_reads, pb_reads_ok_union.
      + iPureIntro. exists ((union_fchunks UL 𝔄l (inr <$> bs), pnone 𝔄l) : ~~ (unionₛ UL 𝔄l)), (inr <$> bs).
        intros π. apply pbrel_union. split_and!.
        * by rewrite length_fmap Hbl Hlen syn_bsize_union.
        * intros k fb Hk _. apply list_lookup_fmap_Some in Hk as (b & ? & ?). subst. by eexists.
        * done.
        * apply uentries_intro. intros j y. by rewrite /= plookup_pmap pnone_lookup.
    - (* OpenedLty *)
      cbn [ltype_own_ogcp lty_pat]. rewrite /opened_node. cbn [lty_rok pat_opened] in Hrok.
      iIntros "O [_ C]". by iApply (IHo with "O C").
    - (* SumAnyLty: the payload of the variant *)
      rewrite foldr_and_hcmap HForall_hlookup_iff in Hfg.
      destruct (prfn_enum_cases r) as [[? ->]|(j & r' & ->)]; [by iIntros "_ []"|].
      rewrite ltype_own_sumany_pinj. have IHj := HForall_hlookup _ _ j IHs. cbv beta in IHj.
      destruct (Hfg j) as [Hs Hfg'].
      have ? : Sized (𝔄s !!ₗ j) := lty_sized_Sized _ Hs.
      rewrite /prfn_sum /= to_xsum_pinj hmap_hlookup (pat_nth_sumany (EL:=ELs)) in Hrok.
      rewrite (pat_nth_sumany (EL:=ELs)).
      iIntros "O (Rest & _ & C)".
      iMod (IHj with "O C") as "($ & (%bp & Bp & [%Hbp _]) & _ & %Hw)"; [done|done|].
      iDestruct "Rest" as (b1 b2) "(B1 & B2 & %Hr & %Hal)".
      have Hr' := Hr. destruct Hr' as (H1 & H2 & _).
      iModIntro. iSplitL; [|iSplit; [done|]].
      + iExists (b1 ++ bp ++ b2). rewrite !heap_mapsto_bytes_app H1 Hbp shift_loc_assoc_nat.
        iFrame. iPureIntro. rewrite !length_app syn_bsize_enum. split; [lia|].
        apply moved_rd_reads, pb_reads_ok_enum.
      + iPureIntro. destruct Hw as (y & fp & Hy).
        exists (pinj j y : ~~ (enumₛ ELs 𝔄s)), ((inr <$> b1) ++ fp ++ (inr <$> b2)). intros π.
        rewrite /= psum_map1_pinj. by apply pbrel_enum_fill.
    - (* MaybeMoved: the leaf of the value of its flag *)
      rewrite ltype_own_maybe_moved. iIntros "O (%b & _ & H)".
      destruct b; [by iApply (IHMo with "O H")|by iApply (IHMm with "O H")].
  Qed.

  (** * The bytes of the byte tree of a forgotten place

      The byte tree of a place that owns its bytes ([lty_forget]), at an unblocked refinement
      ([lty_rok]), at any backend, has constant bytes [fbs], related to a value ([pbrel]), and
      its refinement has no prophetic leaf (its masks are empty). *)
  Definition fgw_stmt {𝔄} (lt: lty 𝔄) : Prop :=
    ∀ bk o iv m r tπ d g tid l, lty_forget lt → lty_rok lt (lty_pat lt) r →
      ltype_obownb bk o false false iv lt m (lty_pat lt) r tπ d g tid l ⊢
      ⌜∃ (y: ~~𝔄) fbs, (∀ π, bt_bytes (tπ π) = fbs) ∧ (∀ π, pbrel (vπ y π) fbs) ∧
        ∀ n π, prfn_bmask r n π = replicate n None⌝.

  Local Lemma fields_bown_fgw {iv: bool} bk o m {𝔅l} u b0 (lts: hlist lty 𝔅l) offs rs tπs d g tid l :
    HForall (λ _ lt, fgw_stmt lt) lts → ltys_forget lts →
    ltys_rok lts (hcmap (λ _ lt, lty_pat lt) lts) rs →
    fields_bnode offs (hmap_lastb (λ _ b lt, ltype_obownb bk o false (false && (u && b)) iv lt m) b0 lts)
      (hcmap (λ _ lt, lty_pat lt) lts) rs tπs d g tid l ⊢
    ⌜∃ (ys: plist (~~) 𝔅l) fbss, (∀ π, (λ tπ, bt_bytes (tπ π)) <$> tπs = fbss) ∧
      (∀ π, pbrels (pmap (λ _ y, vπ y π) ys) fbss) ∧
      pforall (λ _ r, ∀ n π, prfn_bmask r n π = replicate n None) rs⌝.
  Proof.
    intros Hall. induction Hall as [|𝔅 𝔅l lt lts Hlt _ IH] in offs, rs, tπs |- *; intros Hfg Hrok.
    { iIntros "->". iPureIntro. by exists -[], []. }
    destruct offs as [|o' offs]; [by iIntros "[]"|]. destruct tπs as [|tπ tπs]; [by iIntros "[]"|].
    destruct rs as [r rs]. destruct Hfg as (_ & Hfg1 & Hfg). destruct Hrok as [Hrok1 Hrok].
    iIntros "[F1 F]". cbn [hmap_lastb hcmap default head tail] in *.
    iDestruct (Hlt with "F1") as %(y & fbs & Hb & Hy & Hm); [done|done|].
    iDestruct (IH with "F") as %(ys & fbss & Hbs & Hys & Hms); [done|done|].
    iPureIntro. exists (y -:: ys), (fbs :: fbss). split_and!.
    - intros π. by rewrite fmap_cons Hb Hbs.
    - intros π. split; [apply Hy|apply Hys].
    - by split.
  Qed.

  Local Lemma plist_choice {F: syn_type → Type} {𝔄l: syn_typel}
      (P: ∀ j: fin (length 𝔄l), F (𝔄l !!ₗ j) → Prop) :
    (∀ j, ∃ a, P j a) → ∃ xs: plist F 𝔄l, ∀ j, P j (xs -!! j).
  Proof.
    induction 𝔄l as [|𝔄 𝔄l IH]; intros H.
    - exists -[]. intros j. inv_fin j.
    - destruct (H 0%fin) as [a Ha]. destruct (IH (λ j, P (FS j)) (λ j, H (FS j))) as [xs Hxs].
      exists (a -:: xs). intros j. by inv_fin j.
  Qed.

  (** The bytes [T] of an unfolded union, from the bytes [Ts j] of its valid fields [vm] and
      its plain stored bytes [fbs] elsewhere, are related to the value of its entries [ys]. *)
  Local Lemma union_tree_pbrel {UL 𝔅l} (ys: plist (λ 𝔅, option 𝔅) 𝔅l) (vm: list bool) (fbs T: list fbyte)
      (Ts: fin (length 𝔅l) → list fbyte) :
    (∀ j: fin (length 𝔅l), is_Some (ys -!! j) ↔ vm !! fin_to_nat j = Some true) →
    length T = union_size UL 𝔅l →
    (∀ j: fin (length 𝔅l), vm !! fin_to_nat j = Some true →
      list_slice (union_off UL 𝔅l j) (syn_bsize (𝔅l !!ₗ j)) T = Ts j) →
    (∀ k, ufree UL 𝔅l vm k → T !! k = fbs !! k) →
    (∀ k fb, fbs !! k = Some fb → ufree UL 𝔅l vm k → is_plain fb) →
    (∀ j y, ys -!! j = Some y → pbrel y (Ts j)) →
    pbrel (𝔄:=unionₛ UL 𝔅l) (union_fchunks UL 𝔅l T, ys) T.
  Proof.
    intros Hv Hl Hsl Hfr Hpl Hc. apply pbrel_union. split_and!.
    - by rewrite Hl syn_bsize_union.
    - intros k fb Hk Hnf.
      destruct (decide (Exists (λ j: fin (length 𝔅l), is_Some (ys -!! j) ∧
        (union_off UL 𝔅l j ≤ k < union_off UL 𝔅l j + syn_bsize (𝔅l !!ₗ j))%nat) (fin_enum (length 𝔅l))))
        as [(j & _ & [y Hj] & Hjk)%Exists_exists|Hn]; last first.
      { have Hu : ufree UL 𝔅l vm k.
        { intros j Hj Hjk. apply Hn, Exists_exists. exists j.
          split; [apply elem_of_fin_enum|]. split; [by apply Hv|done]. }
        apply (Hpl k fb); [by rewrite -Hfr|done]. }
      have Hsj := Hsl j (proj1 (Hv j) (mk_is_Some _ _ Hj)).
      destruct (syn_nocell (𝔅l !!ₗ j)) eqn:Hnc.
      + have Hp := pbrel_nocell_plain _ _ (Is_true_eq_left _ Hnc) (Hc j y Hj). apply Hp.
        rewrite -Hsj. apply elem_of_list_lookup_2 with (k - union_off UL 𝔅l j)%nat.
        rewrite lookup_list_slice decide_True; [|lia]. by rewrite -Hk; f_equal; lia.
      + exfalso. apply Hnf. eexists. split.
        * by apply (ucfields_in _ _ _ j y).
        * exact Hjk.
    - done.
    - apply uentries_intro. intros j y Hy.
      change (nth (fin_to_nat j) (union_offs UL 𝔅l) 0%nat) with (union_off UL 𝔅l j).
      rewrite (Hsl j (proj1 (Hv j) (mk_is_Some _ _ Hy))). by apply Hc.
  Qed.

  Lemma ltype_obown_fgw {𝔄} (lt: lty 𝔄) : fgw_stmt lt.
  Proof.
    induction 𝔄, lt as [𝔄 ty|𝔄 ty α|𝔄 lt κ' IH|𝔄 n lt IH|𝔄l Lay u lts IH|𝔄 ty α|
      𝔄l EL tyl i lt IH|𝔄 lt κ' IH|𝔄 ty|𝔄 lt κ' IH|𝔄 ty|𝔄 ty0|𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2|
      𝔄 n Hn ty0 lt IH|𝔄l UL tyl ults IH|𝔄 lto tyo κo κlo IHo|𝔄 tyr κr κr'|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm] using lty_ind';
      intros bk o iv m r tπ d g tid l Hfg Hrok; cbn [lty_forget] in Hfg; try done.
    - (* OfTy *)
      destruct Hrok as [x0 ->]. iIntros "(%bπ & %Ht & H)".
      iDestruct "H" as (x fbs) "(_ & %Hb & B & _)". iDestruct (bkfrz_pbrel with "B") as %Hy.
      iPureIntro. exists x, fbs. split_and!; [intros π; by rewrite Ht Hb|done|].
      intros n π. by rewrite prfn_bmask_inl.
    - (* UniqLty *)
      destruct r as [|[[l' r'] ξi]]; [by iIntros "[]"|].
      iIntros "(%tπ' & (%bs & %Hb & C) & _)". rewrite ptr_vcell_atb_eq.
      iDestruct "C" as "(_ & %Hpv & _)". iPureIntro.
      exists (l', prfn_wit r', 1%positive, 0%nat, 0%nat, idx_dummy), (inr <$> bs).
      split_and!; [intros π; by rewrite Hb| |done].
      intros π. apply (pbrel_uniq_bor_ptr _ l'). simpl. by rewrite sem_pmeta_vπ.
    - (* OwnPtrLty *)
      destruct r as [|[[l' bs0] r']]; [by iIntros "[]"|].
      iIntros "(%tπ' & (%bs & %Hb & C) & _)". rewrite ptr_vcell_atb_eq.
      iDestruct "C" as "(_ & %Hpv & _)". iPureIntro.
      exists ((l', []), prfn_wit r'), (inr <$> bs).
      split_and!; [intros π; by rewrite Hb| |done].
      intros π. apply pbrel_box_ptr. simpl. by rewrite sem_pmeta_vπ.
    - (* GStructLty *)
      apply (lty_forget_struct Lay u lts) in Hfg as (-> & Hfg).
      destruct r as [|rs]; [by iIntros "[]"|].
      apply lty_rok_struct in Hrok. cbn [pat_struct lty_pat] in Hrok.
      iIntros "(%tπs & %bs & %Htπ & F & P)". rewrite struct_vpad_atb_eq.
      iDestruct "P" as "[[%Hbs _] _]".
      iDestruct (fields_bown_fgw with "F") as %(ys & fbss & Hb & Hys & Hms); [done|done|done|].
      iPureIntro. exists ys, (fill_fields (zip (struct_offs Lay 𝔄l) fbss) (inr <$> bs)).
      split_and!.
      + intros π. rewrite Htπ /struct_tree /bt_fill /= -list_fmap_compose. by rewrite (Hb π).
      + intros π. apply pbrel_struct_fill; [by apply (ltys_forget_sized lts)|done|apply Hys].
      + intros n π. by apply struct_bmask_none.
    - (* SumLty *)
      destruct Hfg as [Hs Hfg]. have ? : Sized (𝔄l !!ₗ i) := lty_sized_Sized lt Hs.
      destruct r as [|s]; [by iIntros "[]"|]. cbn [lty_rok] in Hrok.
      iEval (cbn [ltype_obownb]; rewrite /sum_bnodeb).
      destruct (psum_proj i s) as [r'|] eqn:Hps; [|by iIntros "[]"].
      iIntros "(%b1 & %b2 & %tπ' & %Htπ & R & C)". rewrite enum_rest_atb_eq.
      iDestruct "R" as "(_ & _ & %Hr & _)".
      iDestruct (IH with "C") as %(y & fp & Hb & Hy & Hm); [done|done|].
      iPureIntro. exists (pinj i y : ~~ (enumₛ EL 𝔄l)), ((inr <$> b1) ++ fp ++ (inr <$> b2)).
      split_and!.
      + intros π. by rewrite Htπ /bt_mid /= Hb.
      + intros π. rewrite /= psum_map1_pinj. by apply pbrel_enum_fill.
      + intros n π. rewrite (psum_proj_Some _ _ _ Hps). cbn [prfn_bmask].
        by rewrite psum_at_off_pinj /bmask_at Hm list_inserts_replicate_none.
    - (* ShrLty *)
      destruct Hrok as [x0 ->]. iIntros "[(%bπ & %Ht & H) _]".
      iDestruct "H" as (x fbs) "(_ & %Hb & B & _)". iDestruct (bkfrz_pbrel with "B") as %Hy.
      iPureIntro. exists x, fbs. split_and!; [intros π; by rewrite Ht Hb|done|].
      intros n π. by rewrite prfn_bmask_inl.
    - (* OfRes *)
      destruct Hrok as [x0 ->]. iIntros "(%x & %fbs & _ & %Hb & B & _)".
      iDestruct (bkfrz_pbrel with "B") as %Hy.
      iPureIntro. exists x, fbs. split_and!; [intros π; by rewrite Hb|done|].
      intros n π. by rewrite prfn_bmask_inl.
    - (* ResUniqLty *)
      destruct r as [|[[l' r'] ξi]]; [by iIntros "[]"|].
      iIntros "((%bs & %Hb & C) & _)". rewrite ptr_vcell_atb_eq.
      iDestruct "C" as "(_ & %Hpv & _)". iPureIntro.
      exists (l', prfn_wit r', 1%positive, 0%nat, 0%nat, idx_dummy), (inr <$> bs).
      split_and!; [intros π; by rewrite Hb| |done].
      intros π. apply (pbrel_uniq_bor_ptr _ l'). simpl. by rewrite sem_pmeta_vπ.
    - (* Moved *)
      destruct Hrok as [x ->]. iIntros "(%bs & %fbs & %Hb & %Hw & _)".
      iPureIntro. exists x, fbs. split_and!; [intros π; by rewrite Hb|exact Hw|].
      intros n π. by rewrite prfn_bmask_inl.
    - (* UnionLty: the bytes of the valid fields and the stored bytes elsewhere *)
      have Hf := proj1 (lty_forget_union UL tyl ults) Hfg.
      cbn [ltype_obownb]. destruct r as [?|[rc rs]]; [by iIntros "[]"|]. rewrite /union_cnode.
      change (hmap (G:=λ 𝔅, option (ucfun 𝔅)) (λ _ ol, match ol with
        | Some lt => Some (λ bk', ltype_obownb bk' o false false false lt m) | None => None end) ults)
        with (ults_bcs o false m ults).
      set cs := ults_bcs o false m ults.
      iIntros "(%Hpat & %Hap & %γ & %fbs & %tπs & %Hpure & _ & _ & _ & Cs)".
      destruct Hpure as (Hlen & _ & Htp & Hfr & _). fold (uvm cs) in Htp. fold (uvm cs) in Hfr.
      have Hvm : ∀ j: fin (length 𝔄l), uvm cs !! fin_to_nat j = Some true ↔ is_Some (rs -!! j).
      { intros j. rewrite uvm_bcs_true. by rewrite (proj1 (upat_p_eq rs cs) Hpat j) /cs /ults_bcs hmap_hlookup;
          destruct (ults +!! j); split; intros [? ?]; try done; eexists. }
      set P := (λ (j: fin (length 𝔄l)) (oy: option (~~(𝔄l !!ₗ j))), match rs -!! j, oy with
        | Some rj, Some yj => ∃ fbsj, (∀ π, bt_bytes (tπs j π) = fbsj) ∧ (∀ π, pbrel (vπ yj π) fbsj) ∧
            ∀ n π, prfn_bmask rj n π = replicate n None
        | None, None => True | _, _ => False end).
      iAssert ([∗ list] j ∈ fin_enum (length 𝔄l), ⌜∃ oy, P j oy⌝)%I with "[Cs]" as "Cs".
      { iApply (big_sepL_impl with "Cs"). iIntros "!>" (k j _) "C". unfold P.
        iRevert "C". rewrite /uchild /cs /ults_bcs hmap_hlookup.
        destruct (ults +!! j) as [lt|] eqn:E; destruct (rs -!! j) as [rj|] eqn:Er; rewrite ?Er; iIntros "C";
          try (by iDestruct "C" as "[]").
        - destruct (Hf j lt E) as [_ Hfj].
          have Hrj : lty_rok lt (lty_pat lt) rj.
          { rewrite -(pat_nth_union UL tyl ults j lt E).
            by apply (proj1 (lty_rok_union UL tyl ults _ _ _) Hrok j lt rj). }
          rewrite (pat_nth_union UL tyl ults j lt E).
          iDestruct (HForall_hlookup _ _ j IH lt E with "C") as %(yj & fbsj & Hb & Hy & Hm); [done|done|].
          iPureIntro. exists (Some yj), fbsj. done.
        - iPureIntro. by exists None. }
      iDestruct (big_sepL_fin_pure with "Cs") as %HP.
      destruct (plist_choice (F:=λ 𝔅, option (~~𝔅)) P HP) as [ys Hys].
      have Hyv : ∀ j, is_Some (ys -!! j) ↔ is_Some (rs -!! j).
      { intros j. have := Hys j. unfold P. destruct (rs -!! j), (ys -!! j); try done;
          intros _; split; intros [? Hx]; try discriminate Hx; by eexists. }
      have HTs : ∀ j: fin (length 𝔄l), uvm cs !! fin_to_nat j = Some true → ∃ fbsj, ∀ π, bt_bytes (tπs j π) = fbsj.
      { intros j Hj. apply Hvm in Hj as [rj Hj]. have := Hys j. unfold P; rewrite Hj.
        destruct (ys -!! j); [|done]. intros (fbsj & ? & _). by exists fbsj. }
      set π0 := @inhabitant _ proph_asn_inhabited.
      set T := bt_bytes (tπ π0).
      have HT : ∀ π, bt_bytes (tπ π) = T.
      { intros π. destruct (Htp π) as (Hl1 & Hs1 & Hf1). destruct (Htp π0) as (Hl0 & Hs0 & Hf0).
        apply list_eq=> k.
        destruct (decide (Exists (λ j: fin (length 𝔄l), uvm cs !! fin_to_nat j = Some true ∧
          (union_off UL 𝔄l j ≤ k < union_off UL 𝔄l j + syn_bsize (𝔄l !!ₗ j))%nat) (fin_enum (length 𝔄l))))
          as [(j & _ & Hj & Hjk)%Exists_exists|Hn].
        - destruct (HTs j Hj) as [fbsj Hfj].
          have E1 : bt_bytes (tπ π) !! k = bt_bytes (tπs j π) !! (k - union_off UL 𝔄l j)%nat.
          { rewrite -(Hs1 j Hj) /fslice lookup_list_slice decide_True; [|lia]. f_equal. lia. }
          have E0 : bt_bytes (tπ π0) !! k = bt_bytes (tπs j π0) !! (k - union_off UL 𝔄l j)%nat.
          { rewrite -(Hs0 j Hj) /fslice lookup_list_slice decide_True; [|lia]. f_equal. lia. }
          rewrite E1 E0 !Hfj. done.
        - have Hu : ufree UL 𝔄l (uvm cs) k.
          { intros j Hj Hjk. apply Hn, Exists_exists. exists j. split; [apply elem_of_fin_enum|done]. }
          rewrite Hf1 // Hf0 //. }
      iPureIntro. exists ((union_fchunks UL 𝔄l T, ys) : ~~ (unionₛ UL 𝔄l)), T. split_and!.
      + done.
      + intros π. cbn [vπ]. apply (union_tree_pbrel _ (uvm cs) fbs T (λ j, bt_bytes (tπs j π))).
        * intros j. rewrite plookup_pmap Hvm -Hyv /=. destruct (ys -!! j); split; intros [? Hx]; try discriminate Hx; by eexists.
        * destruct (Htp π0) as [Hl0 _]. by rewrite Hl0 Hlen.
        * intros j Hj. rewrite -(HT π). by apply (Htp π).
        * intros k Hk. rewrite -(HT π). by apply (Htp π).
        * apply Hfr.
        * intros j y. rewrite plookup_pmap /=. have := Hys j. unfold P.
          destruct (rs -!! j), (ys -!! j) as [yj|]; try done. intros (fbsj & Hb & Hy & _) [= <-].
          rewrite Hb. apply Hy.
      + intros n π. apply prfn_bmask_union_none. intros j a Ha. have := Hys j. unfold P; rewrite Ha.
        destruct (ys -!! j); [|done]. intros (? & _ & _ & Hm). apply Hm.
    - (* OpenedLty *)
      cbn [lty_rok lty_pat pat_opened] in Hrok |- *. rewrite /opened_bnode.
      iIntros "[_ C]". by iApply (IHo with "C").
    - (* SumAnyLty: the payload of the variant *)
      rewrite foldr_and_hcmap HForall_hlookup_iff in Hfg.
      destruct (prfn_enum_cases r) as [[? ->]|(j & r' & ->)]; [by iIntros "[]"|].
      rewrite ltype_obown_sumany_pinj. have IHj := HForall_hlookup _ _ j IHs. cbv beta in IHj.
      destruct (Hfg j) as [Hs Hfg'].
      have ? : Sized (𝔄s !!ₗ j) := lty_sized_Sized _ Hs.
      rewrite /prfn_sum /= to_xsum_pinj hmap_hlookup (pat_nth_sumany (EL:=ELs)) in Hrok.
      rewrite (pat_nth_sumany (EL:=ELs)).
      iIntros "(%b1 & %b2 & %tπ' & %Htπ & R & _ & C)". rewrite enum_rest_atb_eq.
      iDestruct "R" as "(_ & _ & %Hr & _)".
      iDestruct (IHj with "C") as %(y & fp & Hb & Hy & Hm); [done|done|].
      iPureIntro. exists (pinj j y : ~~ (enumₛ ELs 𝔄s)), ((inr <$> b1) ++ fp ++ (inr <$> b2)).
      split_and!.
      + intros π. by rewrite Htπ /bt_mid /= Hb.
      + intros π. rewrite /= psum_map1_pinj. by apply pbrel_enum_fill.
      + intros n π. rewrite /prfn_sum. cbn [prfn_bmask].
        by rewrite psum_at_off_pinj /bmask_at Hm list_inserts_replicate_none.
    - (* MaybeMoved: the leaf of the value of its flag *)
      rewrite ltype_obownb_maybe_moved. iIntros "(%b & _ & H)".
      destruct b; [by iApply (IHMo with "H")|by iApply (IHMm with "H")].
  Qed.

  Lemma ltype_own_fg {iv: bool} E {𝔄} (lt: lty 𝔄) o m r d g tid l :
    lazyE ∪ ↑gcellsN ⊆ E → lty_forget lt → lty_rok lt (lty_pat lt) r →
    gcells_ctx -∗ £ 1 -∗ ltype_own_ogcp o false false iv lt (Owned m) (lty_pat lt) r d g tid l ={E}=∗
    fg_out iv 𝔄 l.
  Proof.
    iIntros (???) "#GC Lc H". iApply (gcells_open_with with "GC Lc [] H"); [done|].
    iIntros (Reg) "O H". by iApply (ltype_own_fg_open with "O H").
  Qed.
End lty_forget.

