(** * Reading a discriminant through the payload in a view

  The view of the referent of a resolved unique borrow owns nothing: the discriminant of an
  enum at variant [j] in the view is read through the guards of the view. If a read of the
  discriminator overlaps the payload (a niche layout), the bytes it reads are those of the
  payload, at a valid read of the possible bytes of the payload ([discr_uniform_pb_read]). The
  view of a payload that owns its bytes ([lty_forget]) guards them: the leaves guard their
  frozen bytes ([view_leaf]), the pointers their pointer cells ([ptr_vgrd]); the types without
  valid reads (enums, unions, unsized types) need no bytes ([view_rdd_noread]).

  [view_rd G n p sz l]: a guard of [P] (at the locations of the [sz] bytes at [l], so that it
  combines with the guards of disjoint bytes, [guards_mfp_sep]), with bytes [pb] fixed outside
  the guard, valid at the reads of [p] ([pb_reads_ok]), and the bytes of each valid read of [p]
  from [P] ([prd_acc]). It is given by the view of a payload that owns its bytes
  ([lty_view_rd]); with the guard of the rest of the bytes of the variant it gives a frozen
  reader of the discriminator ([wp_discr_expr_rest_view]). *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export type ltype.
From lrust.typing Require Import uniq_util own bytes_layout bytes_exact bytes_comb gcont pbrel_nodes
  pctx_acc lty_forget place_sum_any.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅: syn_type.

Lemma list_slice_inserts_in (l e: list abyte) o offset n :
  (o ≤ offset)%nat → (offset + n ≤ o + length e)%nat → (o + length e ≤ length l)%nat →
  list_slice offset n (list_inserts o e l) = list_slice (offset - o) n e.
Proof.
  intros ???. apply list_eq. intros i. rewrite /list_slice.
  destruct (decide (i < n)%nat); [|by rewrite !lookup_take_ge; [|lia..]].
  rewrite !lookup_take // !lookup_drop list_lookup_inserts; [|lia|lia]. f_equal. lia.
Qed.

Lemma list_slice_inserts_out (l e: list abyte) o offset n :
  (o + length e ≤ offset ∨ offset + n ≤ o)%nat →
  list_slice offset n (list_inserts o e l) = list_slice offset n l.
Proof.
  intros Ho. apply list_eq. intros i. rewrite /list_slice.
  destruct (decide (i < n)%nat); [|by rewrite !lookup_take_ge; [|lia..]].
  rewrite !lookup_take // !lookup_drop.
  destruct Ho; [rewrite list_lookup_inserts_ge //; lia|rewrite list_lookup_inserts_lt //; lia].
Qed.

Lemma pb_read_tuple_cons o f fs sz offset it :
  pb_read (PBTuple ((o, f) :: fs) sz) offset it =
    if decide (o ≤ offset ∧ offset + int_size it ≤ o + pb_size f)%nat then pb_read f (offset - o) it
    else pb_read (PBTuple fs sz) offset it.
Proof. done. Qed.

(** The unsized types have no valid reads. *)
Lemma pb_read_unsized 𝔄 offset it : ¬ syn_sized 𝔄 → pb_read (syn_pbytes 𝔄) offset it = None.
Proof. rewrite /syn_sized /syn_pbytes. by destruct (syn_meta 𝔄). Qed.

Section view_rd.
  Context `{!typeG Σ}.

  (** The bytes of each valid read of [p] in the bytes [pb] at [l], from [P] (and [P] back);
      [pb] is valid at the reads of [p]. *)
  Definition prd_acc (p: pbytes) (l: thin_ptr) (pb: list abyte) (P: iProp Σ) : iProp Σ :=
    □ (P -∗ ⌜pb_reads_ok p pb⌝ ∗ P) ∗
    □ (∀ offset it lo hi z, ⌜pb_read p offset it = Some (lo, hi)⌝ -∗ ⌜bytes_reader pb offset it = Some z⌝ -∗
        P -∗ ∃ bs, ⌜decode_value (MInt it) bs = Some (VInt z)⌝ ∗ (l +ₗ offset) ↦b bs ∗
          ((l +ₗ offset) ↦b bs -∗ P)).

  (** A guard (at [G], with [n] laters) of [P] at locations in [Dm], with the bytes [pb] of
      size [sz] of the valid reads of [p] at [l]. *)
  Definition view_rdd (G: iProp Σ) (n: nat) (p: pbytes) (sz: nat) (l: thin_ptr) (Dm: thin_ptr → Prop)
      : iProp Σ :=
    ∃ pb P D, ⌜length pb = sz ∧ mfp P D ∧ ∀ k, D k → Dm k⌝ ∗ (G &&{↑NllftG; n}&&> P) ∗
      prd_acc p l pb P.

  Definition view_rd (G: iProp Σ) (n: nat) (p: pbytes) (sz: nat) (l: thin_ptr) : iProp Σ :=
    view_rdd G n p sz l (lrange l sz).

  Global Instance prd_acc_persistent p l pb P : Persistent (prd_acc p l pb P).
  Proof. apply _. Qed.
  Global Instance view_rdd_persistent G n p sz l Dm : Persistent (view_rdd G n p sz l Dm).
  Proof. apply _. Qed.

  Lemma view_rdd_mono G n p sz l Dm Dm' :
    (∀ k, Dm k → Dm' k) → view_rdd G n p sz l Dm ⊢ view_rdd G n p sz l Dm'.
  Proof.
    iIntros (HD) "(%pb & %P & %D & (% & % & %HD') & G & A)". iExists pb, P, D. iFrame.
    iPureIntro. split_and!; [done|done|]. naive_solver.
  Qed.

  Lemma view_rdd_trans G G' n p sz l Dm :
    (G' &&{↑NllftG}&&> G) -∗ view_rdd G n p sz l Dm -∗ view_rdd G' n p sz l Dm.
  Proof.
    iIntros "#G' (%pb & %P & %D & % & #G & A)". iExists pb, P, D. iFrame "A". iSplit; [done|].
    iApply (guards_transitive_right with "G' G").
  Qed.

  (** No valid read: no bytes. *)
  Lemma view_rdd_noread G n p sz l Dm :
    (∀ offset it, pb_read p offset it = None) → ⊢ view_rdd G n p sz l Dm.
  Proof.
    intros Hp. iExists (replicate sz Uninit), True%I, (λ _, False). iSplit.
    { iPureIntro. split_and!; [by rewrite length_replicate|by apply mfp_pers; apply _|done]. }
    iSplit; [iApply guards_true|]. iSplit.
    - iIntros "!> $ !%". intros offset it lo hi. by rewrite Hp.
    - iIntros "!>" (offset it lo hi z Hr). by rewrite Hp in Hr.
  Qed.

  (** The reads of plain bytes in fancy bytes. *)
  Lemma gfbytes_prd l fbs (P: iProp Σ) offset it z :
    bytes_reader (fb_erase <$> fbs) offset it = Some z →
    gfbytes l fbs -∗ (gfbytes l fbs -∗ P) -∗
    ∃ bs, ⌜decode_value (MInt it) bs = Some (VInt z)⌝ ∗ (l +ₗ offset) ↦b bs ∗ ((l +ₗ offset) ↦b bs -∗ P).
  Proof.
    iIntros (Hz) "H HP". iDestruct (gfbytes_read_acc with "H") as (bs) "(% & Hbs & Cl)"; [done|].
    iExists bs. iFrame "Hbs". iSplit; [done|]. iIntros "Hbs". iApply "HP". by iApply "Cl".
  Qed.

  (** *** A tuple of descriptions: the bytes of its fields at their offsets *)

  Lemma view_rd_tuple G n l (fs: list (nat * pbytes)) sz :
    (∀ (i j o1 o2: nat) p1 p2, i ≠ j → fs !! i = Some (o1, p1) → fs !! j = Some (o2, p2) →
      (o1 + pb_size p1 ≤ o2 ∨ o2 + pb_size p2 ≤ o1)%nat) →
    Forall (λ f, f.1 + pb_size f.2 ≤ sz)%nat fs →
    ([∗ list] f ∈ fs, view_rd G n f.2 (pb_size f.2) (l +ₗ Z.of_nat f.1)) ⊢
    view_rdd G n (PBTuple fs sz) sz l
      (λ k, ∃ f: nat * pbytes, f ∈ fs ∧ lrange (l +ₗ Z.of_nat f.1) (pb_size f.2) k)%type.
  Proof.
    induction fs as [|[o f] fs IH]; intros Hdisj Hb.
    { iIntros "_". iApply view_rdd_noread. done. }
    have Hdf : Forall (λ f', o + pb_size f ≤ f'.1 ∨ f'.1 + pb_size f'.2 ≤ o)%nat fs.
    { apply Forall_lookup. intros i [o' f'] Hi. by apply (Hdisj 0%nat (S i) o o' f f'). }
    have Hds : ∀ (i j o1 o2: nat) p1 p2, i ≠ j → fs !! i = Some (o1, p1) → fs !! j = Some (o2, p2) →
      (o1 + pb_size p1 ≤ o2 ∨ o2 + pb_size p2 ≤ o1)%nat.
    { intros i j o1 o2 p1 p2 Hij Hi Hj. apply (Hdisj (S i) (S j)); [lia|done|done]. }
    apply Forall_cons in Hb as [Hbf Hbs]. simpl in Hbf.
    iIntros "[Hf Hs]". iDestruct (IH Hds Hbs with "Hs") as (pbs Ps Ds (Hls & HPs & HDs)) "[#Gs [#Ps #As]]".
    iDestruct "Hf" as (pbf Pf Df (Hlf & HPf & HDf)) "[#Gf [#Pf #Af]]". cbn [fst snd] in *.
    (* A read of the rest is in a field of the rest, apart from [f]. *)
    have Hout : ∀ offset it r, pb_read (PBTuple fs sz) offset it = Some r →
        (o + pb_size f ≤ offset ∨ offset + int_size it ≤ o)%nat.
    { intros offset it r (k & o' & f' & Hk & [Ho1 Ho2] & _)%pb_read_tuple.
      have := Forall_lookup_1 _ _ _ _ Hdf Hk. simpl. lia. }
    have Hsl_in : ∀ offset it, (o ≤ offset ∧ offset + int_size it ≤ o + pb_size f)%nat →
        bytes_reader (list_inserts o pbf pbs) offset it = bytes_reader pbf (offset - o) it.
    { intros offset it [??]. rewrite /bytes_reader list_slice_inserts_in //; lia. }
    have Hsl_out : ∀ offset it r, pb_read (PBTuple fs sz) offset it = Some r →
        bytes_reader (list_inserts o pbf pbs) offset it = bytes_reader pbs offset it.
    { intros offset it r Hr. rewrite /bytes_reader list_slice_inserts_out //.
      have := Hout _ _ _ Hr. lia. }
    iExists (list_inserts o pbf pbs), (Pf ∗ Ps)%I, (λ k, Df k ∨ Ds k). iSplit.
    { iPureIntro. split_and!; [by rewrite length_inserts|by apply mfp_sep|].
      intros k [Hk|Hk].
      - exists (o, f). split; [by left|by apply HDf].
      - destruct (HDs k Hk) as (f' & Hf' & Hk'). exists f'. split; [by right|done]. }
    iSplit.
    { iApply (guards_mfp_sep with "Gf Gs"); [done|done|].
      intros k Hk1 Hk2. destruct (HDs k Hk2) as ([o' f'] & Hf' & Hk'). apply HDf in Hk1.
      apply elem_of_list_lookup in Hf' as [i Hi].
      have Hd := Forall_lookup_1 _ _ _ _ Hdf Hi. cbn [fst snd] in Hd, Hk'.
      exact (lrange_disj l o (pb_size f) o' (pb_size f') Hd k Hk1 Hk'). }
    iSplit.
    - iIntros "!> [HPf HPs]". iDestruct ("Pf" with "HPf") as (Hrf) "HPf".
      iDestruct ("Ps" with "HPs") as (Hrs) "HPs". iFrame. iPureIntro.
      intros offset it lo hi. rewrite pb_read_tuple_cons. case_decide as Hin.
      + intros Hr. rewrite Hsl_in //. by eapply Hrf.
      + intros Hr. rewrite (Hsl_out _ _ _ Hr). by eapply Hrs.
    - iIntros "!>" (offset it lo hi z). rewrite pb_read_tuple_cons. case_decide as Hin.
      + iIntros (Hr Hz) "[HPf HPs]". rewrite Hsl_in // in Hz.
        iDestruct ("Af" with "[//] [//] HPf") as (bs) "(% & Hbs & Cl)".
        rewrite shift_thin_ptr_assoc_nat (_ : (o + (offset - o) = offset)%nat); [|lia].
        iExists bs. iFrame "Hbs". iSplit; [done|]. iIntros "Hbs". iFrame "HPs".
        by iApply "Cl".
      + iIntros (Hr Hz) "[HPf HPs]". rewrite (Hsl_out _ _ _ Hr) in Hz.
        iDestruct ("As" with "[//] [//] HPs") as (bs) "(% & Hbs & Cl)".
        iExists bs. iFrame "Hbs". iSplit; [done|]. iIntros "Hbs". iFrame "HPf". by iApply "Cl".
  Qed.

  Lemma lrange_sub l (o n sz: nat) k :
    (o + n ≤ sz)%nat → lrange (l +ₗ o) n k → lrange l sz k.
  Proof.
    intros ? (i & ? & ->). exists (o + i)%nat. split; [lia|]. by rewrite shift_thin_ptr_assoc_nat.
  Qed.

  (** *** Leaves and pointers *)

  (** A leaf of a sized type guards its frozen bytes; an unsized type has no valid reads. *)
  Lemma view_leaf_rd {𝔄} κ m segs (ty: type 𝔄) p r d g tid l :
    pat_tok p → view_leaf κ m segs ty p r d g tid l ⊢ view_rd (@[κ]) (g+1) (syn_pbytes 𝔄) (syn_bsize 𝔄) l.
  Proof.
    intros Hp. destruct (decide (syn_sized 𝔄)) as [Hs|Hs]; last first.
    { iIntros "_". iApply view_rdd_noread. intros. by apply pb_read_unsized. }
    have ? : Sized 𝔄 := Hs.
    iIntros "V". iAssert (∃ x, vbytes_shr κ (g+1) ty l x)%I with "[V]" as (x) "[_ (%fbs & #G)]".
    { rewrite /view_leaf. destruct r as [lr|]; [|done].
      destruct p; try done; iDestruct "V" as (x) "(_ & B & _)"; by iExists x. }
    have Hrs : ∀ fbs', length fbs' = syn_bsize 𝔄 →
      resize (syn_bsize 𝔄) Uninit (fb_erase <$> fbs') = fb_erase <$> fbs'.
    { intros. by rewrite resize_all_alt // length_fmap. }
    iExists (resize (syn_bsize 𝔄) Uninit (fb_erase <$> fbs)), (bytes_frz ty l x fbs),
      (lrange l (syn_bsize 𝔄)).
    iSplit. { iPureIntro. split_and!; [by rewrite length_resize|apply mfp_bytes_frz_syn|done]. }
    iSplit. { by rewrite vbytes_frz_sized. }
    iSplit.
    - iIntros "!> B". iDestruct (bytes_frz_length with "B") as %Hl.
      iDestruct (bytes_frz_pbrel with "B") as %Hpr. iFrame "B". iPureIntro. rewrite Hrs //.
      apply pb_reads_ok_sem. apply (pbrel_pb_sem (vπ x inhabitant)); [apply Hpr|done].
    - iIntros "!>" (offset it lo hi z _ Hz) "B". iDestruct (bytes_frz_length with "B") as %Hl.
      rewrite Hrs // in Hz. iDestruct "B" as "[%Hal (%R & %fv & F & %Hf & C)]".
      iApply (gfbytes_prd with "F"); [done|]. iIntros "F". iSplit; [done|]. iExists R, fv. by iFrame.
  Qed.

  (** A pointer cell. *)
  Lemma ptr_vgrd_rd 𝔄 κ n l l' pm :
    syn_bsize 𝔄 = mty_size (ptr_mty (pm_kind pm)) →
    (∀ bs, ptr_vbytes l' pm bs → pb_reads_ok (syn_pbytes 𝔄) bs) →
    ptr_vgrd (@[κ]) n l l' pm ⊢ view_rd (@[κ]) n (syn_pbytes 𝔄) (syn_bsize 𝔄) l.
  Proof.
    iIntros (Hsz Hrd) "(%bs & #G)".
    have Hrs : ptr_vbytes l' pm bs → resize (syn_bsize 𝔄) Uninit bs = bs.
    { intros Hpv. by rewrite resize_all_alt // (ptr_vbytes_length _ _ _ Hpv) Hsz. }
    iExists (resize (syn_bsize 𝔄) Uninit bs), (ptr_vcell_at l l' pm bs), (lrange l (syn_bsize 𝔄)).
    iSplit.
    { iPureIntro. split_and!; [by rewrite length_resize| |done].
      eapply mfp_mono; last first.
      - eapply (mfp_proper (gfbytes l (inr <$> bs) ∗ ⌜ptr_vbytes l' pm bs⌝ ∗ ⌜thin_ptr_aligned l PTR_ALIGN⌝)%I);
          [by rewrite gfbytes_bytes|].
        apply mfp_sep; [apply mfp_gfbytes|apply (mfp_pers _ (λ _, False)); apply _].
      - iIntros "(_ & %Hpv & _) !%". intros k [Hk|[]].
        by rewrite length_fmap (ptr_vbytes_length _ _ _ Hpv) -Hsz in Hk. }
    iFrame "G". iSplit.
    - iIntros "!> (Pt & %Hpv & %Hal)". iSplit; [|by iFrame]. iPureIntro. rewrite Hrs //. by apply Hrd.
    - iIntros "!>" (offset it lo hi z _ Hz) "(Pt & %Hpv & %Hal)". rewrite Hrs // in Hz.
      rewrite -gfbytes_bytes. iApply (gfbytes_prd with "Pt"); [by rewrite fb_erase_inr|].
      iIntros "Pt". rewrite gfbytes_bytes. by iFrame.
  Qed.

  (** *** Places that own their bytes *)

  Lemma struct_pb_lookup L 𝔄l i o p :
    zip (struct_offsets L 𝔄l) (syn_pbytes <$> 𝔄l) !! i = Some (o, p) →
    ∃ 𝔅, p = syn_pbytes 𝔅 ∧ struct_fields L 𝔄l !! i = Some (o, syn_mty 𝔅).
  Proof.
    rewrite /struct_fields !lookup_zip_with !list_lookup_fmap.
    destruct (struct_offsets L 𝔄l !! i), (𝔄l !! i) as [𝔅|]; simpl; try done.
    intros [= -> <-]. by exists 𝔅.
  Qed.

  Lemma struct_pb_bounds L 𝔄l :
    Forall (λ f, f.1 + pb_size f.2 ≤ struct_size L 𝔄l)%nat (zip (struct_offsets L 𝔄l) (syn_pbytes <$> 𝔄l)).
  Proof.
    apply Forall_lookup. intros i [o p] (𝔅 & -> & Hi)%struct_pb_lookup. simpl.
    rewrite syn_pbytes_size. exact (Forall_lookup_1 _ _ _ _ (struct_fields_bounds L 𝔄l) Hi).
  Qed.

  Definition view_rd_stmt {𝔄} (lt: lty 𝔄) : Prop :=
    ∀ κ m segs p r d g tid l, lty_forget lt → pat_tok p →
      lty_view lt κ m segs p r d g tid l ⊢ view_rd (@[κ]) (g+1) (syn_pbytes 𝔄) (syn_bsize 𝔄) l.

  Local Lemma fields_view_rd κ m segs {𝔅l} (lts: hlist lty 𝔅l) offsets ps rs d g tid l :
    HForall (λ _ lt, view_rd_stmt lt) lts → ltys_forget lts → Forall (λ p, pat_tok p) ps →
    length offsets = length 𝔅l →
    fields_node offsets (hmap (λ _ lt, lty_view lt κ m segs) lts) ps rs d g tid l ⊢
    [∗ list] f ∈ zip offsets (syn_pbytes <$> 𝔅l),
      view_rd (@[κ]) (g+1) f.2 (pb_size f.2) (l +ₗ Z.of_nat f.1).
  Proof.
    intros IH. revert offsets ps rs. induction IH as [|𝔅 𝔅l lt lts IHh IHt IH'];
      intros offsets ps rs Hf Hps Hlo; [iIntros "_"; by destruct offsets|].
    destruct offsets as [|o offsets]; [done|]. destruct Hf as (_ & Hfl & Hf).
    have Hp : pat_tok (default PatLeaf (head ps)) by destruct ps; [done|by apply Forall_cons in Hps as [? _]].
    have Hps' : Forall (λ p, pat_tok p) (tail ps) by destruct ps; [constructor|by apply Forall_cons in Hps as [_ ?]].
    cbn [fields_node hmap]. iIntros "[H Hs]". rewrite fmap_cons /= syn_pbytes_size.
    iSplitL "H"; [by iApply (IHh with "H")|]. iApply (IH' with "Hs"); [done|done|simpl in Hlo; lia].
  Qed.

  Lemma lty_view_rd {𝔄} (lt: lty 𝔄) : view_rd_stmt lt.
  Proof.
    induction 𝔄, lt as [𝔄 ty|𝔄 ty α|𝔄 lt κ' IH|𝔄 n lt IH|𝔄l L u lts IH|𝔄 ltc α IHc|𝔄l EL tyl i lt IH|𝔄 lt κ' IH|𝔄 ty|𝔄 lt κ' IH|𝔄 ty|𝔄 ty0|𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2|𝔄 n Hn ty0 lt IH|𝔄l UL tyl ults IHu|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX]
      using lty_ind';
      intros κ m segs p r d g tid l Hf Hp; try done; cbn [lty_view]; try (by iIntros "[]").
    - (* OfTy *) by apply view_leaf_rd.
    - (* UniqLty *)
      rewrite /view_uniq. destruct r as [?|[[l' r'] ξi]]; [by iIntros "[]"|].
      iIntros "(_ & _ & Pv & _)". iApply (ptr_vgrd_rd (uniq_borₛ 𝔄) with "Pv").
      + by rewrite syn_bsize_uniq_bor /prfn_pmeta syn_kind_pmeta.
      + intros bs Hpv. by apply (pb_reads_ok_ptr l' (prfn_wit r')).
    - (* OwnPtrLty *)
      rewrite /view_own. destruct r as [?|[[l' bs] r']]; [by iIntros "[]"|].
      iIntros "(Pv & _)". iApply (ptr_vgrd_rd (boxₛ 𝔄) with "Pv").
      + by rewrite syn_bsize_box /prfn_pmeta syn_kind_pmeta.
      + intros bs' Hpv. by apply (pb_reads_ok_ptr l' (prfn_wit r')).
    - (* GStructLty *)
      apply lty_forget_struct in Hf as [-> Hf]. rewrite /view_struct.
      destruct r as [?|rs]; [by iIntros "[]"|]. iIntros "[N _]".
      iDestruct (fields_view_rd with "N") as "N";
        [done|done|by apply pat_tok_pat_struct|by rewrite /struct_goffsets length_struct_offsets|].
      rewrite /struct_goffsets. iApply view_rdd_mono; last first.
      { change (syn_pbytes (structₛ L 𝔄l)) with
          (PBTuple (zip (struct_offsets L 𝔄l) (syn_pbytes <$> 𝔄l)) (struct_size L 𝔄l)).
        iApply (view_rd_tuple with "N"); [|apply struct_pb_bounds].
        intros i j o1 o2 p1 p2 Hij (𝔅1 & -> & H1)%struct_pb_lookup (𝔅2 & -> & H2)%struct_pb_lookup.
        rewrite !syn_pbytes_size. exact (struct_fields_disjoint L 𝔄l i j _ _ _ _ Hij H1 H2). }
      intros k (f & Hfi & Hk). eapply lrange_sub; [|exact Hk].
      exact (proj1 (Forall_forall _ _) (struct_pb_bounds L 𝔄l) f Hfi).
    - (* SumLty *)
      iIntros "_". iApply view_rdd_noread. intros offset it. done.
    - (* ShrLty *)
      iIntros "[V _]". by iApply (view_leaf_rd with "V").
    - (* UnionLty *)
      iIntros "_". iApply view_rdd_noread. intros offset it. done.
    - (* SumAnyLty *)
      iIntros "_". iApply view_rdd_noread. intros offset it. done.
  Qed.

  (** The payload of a sum place that owns its bytes. *)
  Lemma view_sum_rd {EL 𝔄l} κ m segs (tyl: typel 𝔄l) (j: fin (length 𝔄l)) (lt: lty (𝔄l !!ₗ j)) r d g
      tid l :
    lty_forget lt →
    lty_view (SumLty EL tyl j lt) κ m segs (lty_pat (SumLty EL tyl j lt)) r d g tid l ⊢
    view_rd (@[κ]) (g+1) (syn_pbytes (𝔄l !!ₗ j)) (syn_bsize (𝔄l !!ₗ j)) (l +ₗ enum_offset EL 𝔄l j).
  Proof.
    intros Hf. cbn [lty_view lty_pat]. rewrite /view_sum. iIntros "V".
    destruct r as [|s]; [done|]. destruct (psum_proj j s); [|done]. iDestruct "V" as "[_ V]".
    iApply (lty_view_rd with "V"); [done|]. by apply lty_pat_tok.
  Qed.

  (** ** Reading the discriminant *)

  (** A read of the discriminator of an enum is apart from the payload of the variant [j], or
      at a valid read of it ([discr_uniform_pb_read]). *)
  Lemma discr_read_payload EL 𝔄l (j: fin (length 𝔄l)) offset it :
    (offset, it) ∈ discr_reads (enum_discr EL 𝔄l) →
    (offset + int_size it ≤ enum_offset EL 𝔄l j ∨ enum_offset EL 𝔄l j + syn_bsize (𝔄l !!ₗ j) ≤ offset)%nat ∨
    (enum_offset EL 𝔄l j ≤ offset)%nat ∧
      is_Some (pb_read (syn_pbytes (𝔄l !!ₗ j)) (offset - enum_offset EL 𝔄l j) it).
  Proof.
    intros Hin. destruct (el_vars_pb_lookup EL 𝔄l j) as [tg Hv].
    destruct (enum_ly_valid EL 𝔄l) as [Hu _].
    have := discr_uniform_pb_read _ _ _ offset it _ Hu Hin (elem_of_list_lookup_2 _ _ _ Hv).
    by rewrite /= syn_pbytes_size.
  Qed.

  Lemma mfp_enum_rest_at EL 𝔄l (j: fin (length 𝔄l)) l b1 b2 :
    mfp (enum_rest_at EL 𝔄l j l b1 b2) (λ k, lrange l (length b1) k ∨
      lrange (l +ₗ (enum_offset EL 𝔄l j + syn_bsize (𝔄l !!ₗ j))%nat) (length b2) k).
  Proof.
    eapply mfp_proper; [by rewrite /enum_rest_at -!gfbytes_bytes|].
    eapply mfp_mono; last first.
    { apply mfp_sep; [apply mfp_gfbytes|apply mfp_sep; [apply mfp_gfbytes|]].
      apply (mfp_pers _ (λ _, False)). apply _. }
    iIntros "_ !%". rewrite !length_fmap. naive_solver.
  Qed.

  (** The reads of the discriminator of an enum at [l] at variant [j] through the guard of the
      rest of its bytes and the guard of the bytes of the valid reads of its payload
      ([view_rd]): the guards combine into a guard of frozen bytes ([guards_mfp_sep]), and
      each read opens it anew, with the credits of the time receipt [⧖n]. *)
  Lemma wp_discr_expr_rest_view E EL 𝔄l (j: fin (length 𝔄l)) (l: thin_ptr) (G: iProp Σ) k n b1 b2 Φ :
    ↑advN ∪ ↑timeN ⊆ E → ↑NllftG ⊆ E ∖ ↑advN → (2 * k ≤ advance_credits n)%nat →
    enum_rest_ok EL 𝔄l j b1 b2 → thin_ptr_aligned l (syn_align (enumₛ EL 𝔄l)) →
    time_ctx -∗ ⧖n -∗ (G &&{↑NllftG; k}&&> enum_rest_at EL 𝔄l j l b1 b2) -∗
    view_rd G k (syn_pbytes (𝔄l !!ₗ j)) (syn_bsize (𝔄l !!ₗ j)) (l +ₗ enum_offset EL 𝔄l j) -∗ G -∗
    (G -∗ Φ (MLitV (VInt (Z.of_nat (fin_to_nat j))))) -∗
    WP discr_expr (enum_discr EL 𝔄l) l @ E {{ Φ }}.
  Proof.
    iIntros (HE1 HE2 Hk Hok Hal) "#TIME #⧖ #Gr (%pb & %P & %D & (%Hlp & %HmP & %HD) & #GP & #Pp & #Pa) G HΦ".
    pose proof Hok as (Hl1 & Hl2 & pb0 & Hlp0 & _ & Hd0).
    have Hwf := syn_mty_wf (enumₛ EL 𝔄l). rewrite syn_mty_enum in Hwf.
    have Hal' := Hal. rewrite syn_align_enum in Hal'.
    set o := enum_offset EL 𝔄l j. set sz := syn_bsize (𝔄l !!ₗ j).
    set l2 := l +ₗ (o + sz)%nat.
    set bs := b1 ++ pb ++ b2.
    set rd := λ offset it, if decide ((offset + int_size it ≤ length b1)%nat ∨ (length b1 + sz ≤ offset)%nat)
      then bytes_reader bs offset it
      else if decide ((length b1 ≤ offset)%nat ∧ is_Some (pb_read (syn_pbytes (𝔄l !!ₗ j)) (offset - length b1) it))
      then bytes_reader bs offset it else None.
    iAssert (G &&{↑NllftG; k}&&> enum_rest_at EL 𝔄l j l b1 b2 ∗ P)%I as "#Guard".
    { iApply (guards_mfp_sep with "Gr GP"); [apply mfp_enum_rest_at|done|].
      intros x Hx1 Hx2. apply HD in Hx2. destruct Hx1 as [Hx1|Hx1].
      - exact (lrange_disj l 0 (length b1) o sz ltac:(lia) x ltac:(by rewrite shift_thin_ptr_0_nat) Hx2).
      - exact (lrange_disj l (o + sz) (length b2) o sz ltac:(lia) x Hx1 Hx2). }
    iApply (wp_discr_expr_frozen _ _ l G (enum_rest_at EL 𝔄l j l b1 b2 ∗ P) rd
      (pb_reads_ok (syn_pbytes (𝔄l !!ₗ j)) pb) k n with "TIME ⧖ Guard [] G HΦ");
      [done|solve_ndisj|done| | | | |].
    { intros _. by eapply discr_aligned_enum. }
    { by eapply discr_reads_pos_enum. }
    { by exists (bytes_reader (b1 ++ pb0 ++ b2)). }
    { intros Hφ. rewrite -(enum_rest_discr EL 𝔄l j b1 b2 pb Hok Hlp); last first.
      { by apply enum_reads_def_payload. }
      rewrite /decode_discr. apply discr_eval_agree. intros offset it Hin. rewrite /rd.
      destruct (discr_read_payload EL 𝔄l j offset it Hin) as [Hr|[Hge Hs]].
      - rewrite decide_True //. rewrite Hl1. done.
      - case_decide; [done|]. rewrite decide_True //. rewrite Hl1. done. }
    iIntros "!> [R HP]". iDestruct ("Pp" with "HP") as (Hφ) "HP". iSplit; [done|].
    iIntros (offset it z Hp Hz).
    have Hzr : bytes_reader bs offset it = Some z by move: Hz; rewrite /rd; by repeat case_decide.
    iDestruct (enum_rest_at_wit with "R") as "#Wt".
    iSplit; [by iApply (enum_wit_read EL 𝔄l j b1 b2 pb l offset it z Hok Hlp Hp Hzr with "Wt")|].
    rewrite /rd in Hz. case_decide as Hlg.
    - iDestruct "R" as "(H1 & H2 & %Hok0 & %Hal0 & _)". destruct Hlg as [Hle|Hge].
      + iAssert (gfbytes l (inr <$> b1)) with "[H1]" as "H1"; [by rewrite gfbytes_bytes|].
        iDestruct (gfbytes_read_acc l (inr <$> b1) offset it z with "H1") as (bs') "(%Hbs & Hbs & Cl)".
        { rewrite fb_erase_inr -Hz /bytes_reader /bs list_slice_app_le //. }
        iExists bs'. iFrame "Hbs". iSplit; [done|]. iIntros "Hbs". iFrame "H2 HP".
        iDestruct ("Cl" with "Hbs") as "H1". rewrite gfbytes_bytes. by iFrame "∗ #".
      + iAssert (gfbytes l2 (inr <$> b2)) with "[H2]" as "H2"; [by rewrite gfbytes_bytes|].
        set offset' := (offset - (length b1 + sz))%nat.
        iDestruct (gfbytes_read_acc l2 (inr <$> b2) offset' it z with "H2") as (bs') "(%Hbs & Hbs & Cl)".
        { rewrite fb_erase_inr -Hz /bytes_reader /bs list_slice_app_ge; [|lia].
          rewrite list_slice_app_ge; [|lia]. rewrite /offset' Hlp. do 2 f_equal. lia. }
        have Hl : l2 +ₗ offset' = l +ₗ offset.
        { rewrite /l2 /offset' shift_thin_ptr_assoc_nat. f_equal. f_equal. lia. }
        rewrite Hl. iExists bs'. iFrame "Hbs". iSplit; [done|]. iIntros "Hbs". iFrame "H1 HP".
        rewrite -Hl. iDestruct ("Cl" with "Hbs") as "H2". rewrite gfbytes_bytes. by iFrame "∗ #".
    - case_decide as Hpl; [|done]. destruct Hpl as [Hge [[lo hi] Hr]].
      destruct (Hφ _ _ _ _ Hr) as (z' & Hz' & _).
      have Hlen := bytes_reader_length _ _ _ _ Hz' (pb_read_pos _ _ _ _ Hr).
      rewrite /bs bytes_reader_payload in Hz; [|lia|lia]. rewrite Hz in Hz'. injection Hz' as <-.
      iDestruct ("Pa" with "[//] [//] HP") as (bs') "(% & Hbs & Cl)".
      have Hl : l +ₗ o +ₗ (offset - length b1)%nat = l +ₗ offset.
      { rewrite shift_thin_ptr_assoc_nat. f_equal. f_equal. rewrite /o. lia. }
      rewrite Hl. iExists bs'. iFrame "Hbs". iSplit; [done|]. iIntros "Hbs". iFrame "R".
      by iApply "Cl".
  Qed.
End view_rd.
