From iris.proofmode Require Import proofmode.
From lrust.typing Require Import type struct union sum own uniq_util uniq_bor shr_bor bytes_layout gcont.
From lrust.typing Require Import slice_ty tstruct_ty gmb_cells base_type.
From lrust.typing Require Export bytes_backend.
From lrust.prophecy Require Import pbrel.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

(** * Exact bytes of compound values (see [design_docs/byte-prophecies.md])

The frozen bytes ([bytes_frz], [vbytes_frz]) of a struct, an enum at a variant, a union at a
field, a slice and a pointer, split at their parts with the exact fancy bytes of each part: the
exact analogues of [gcont_tuple] and [bytes_own_struct_pad]. They relate the byte state of a node of the
byte-indexed interpretation of place types ([ltype_bown], [typing/ltype.v]) to the bytes of
the folded value. *)

Implicit Type 𝔄 𝔅: syn_type.


(** ** Pure helpers on [fill_fields] *)

(** The fields of an array at the stride [sz], filled over a base. *)
Lemma fill_fields_stride {A} sz k (fbss: list (list A)) (base: list A) :
  Forall (λ fb, length fb = sz) fbss → length base = ((k + length fbss) * sz)%nat →
  fill_fields (zip ((λ i, i * sz)%nat <$> seq k (length fbss)) fbss) base =
    take (k * sz) base ++ concat fbss.
Proof.
  revert k. induction fbss as [|fb fbss IH]; intros k Hf Hl; simpl in *.
  - rewrite app_nil_r take_ge //. lia.
  - apply Forall_cons in Hf as [Hfb Hf]. rewrite /fill_fields /= -/(fill_fields _ _).
    rewrite IH //; [|lia].
    rewrite Nat.mul_succ_l -take_take_drop -app_assoc.
    set t := take (k * sz) base. set m := take sz (drop (k * sz) base).
    have Hlt : length t = (k * sz)%nat by rewrite /t length_take; lia.
    have Hlm : length m = sz by rewrite /m length_take length_drop; lia.
    rewrite -{1}Hlt -(Nat.add_0_r (length t)) list_inserts_app_r list_inserts_0_r //.
    by rewrite Hfb Hlm.
Qed.

Section bytes_exact.
  Context `{!typeG Σ}.

  (** ** Byte cells of nodes (used by the nodes of [typing/ltype.v]) *)

  (** The allocation witness of an enum at [l], unless it is zero-sized (for the in-bounds
      offsets of the reads of its discriminator, [discr_expr]). *)
  Definition enum_wit (EL: enum_layout) (𝔅l: syn_typel) (l: thin_ptr) : iProp Σ :=
    ⌜enum_size EL 𝔅l ≠ 0%nat⌝ → thin_ptr_in_alloc l.

  Global Instance enum_wit_persistent EL 𝔅l l : Persistent (enum_wit EL 𝔅l l).
  Proof. apply _. Qed.
  Global Instance enum_wit_timeless EL 𝔅l l : Timeless (enum_wit EL 𝔅l l).
  Proof. apply _. Qed.

  Lemma enum_wit_bkfbytes EL 𝔅l bk l fbs :
    length fbs = enum_size EL 𝔅l → bkfbytes bk l fbs ⊢ bkfbytes bk l fbs ∗ enum_wit EL 𝔅l l.
  Proof.
    intros Hl. destruct fbs as [|fb fbs].
    - iIntros "$" (H). iExFalso. iPureIntro. simpl in Hl. lia.
    - rewrite {1}bkfbytes_in_alloc //. iIntros "[$ #W]". by iIntros (_).
  Qed.

  Lemma enum_wit_gfbytes EL 𝔅l l fbs :
    length fbs = enum_size EL 𝔅l → gfbytes l fbs ⊢ gfbytes l fbs ∗ enum_wit EL 𝔅l l.
  Proof. intros Hl. rewrite -!(bkfbytes_nil l fbs). by apply enum_wit_bkfbytes. Qed.

  (** A read of positive size of the bytes of an enum at a variant gives the witness. *)
  Lemma enum_wit_read EL 𝔅l (i: fin (length 𝔅l)) b1 b2 pb l offset it z :
    enum_rest_ok EL 𝔅l i b1 b2 → length pb = syn_bsize (𝔅l !!ₗ i) → (0 < int_size it)%nat →
    bytes_reader (b1 ++ pb ++ b2) offset it = Some z → enum_wit EL 𝔅l l ⊢ thin_ptr_in_alloc l.
  Proof.
    intros (_ & Hsz & _) Hpb Hp Hz. have := bytes_reader_length _ _ _ _ Hz Hp.
    rewrite !length_app. iIntros (?) "W". iApply "W". iPureIntro. lia.
  Qed.

  (** The rest at the bytes [b1] and [b2]. *)
  Definition enum_rest_at (EL: enum_layout) (𝔅l: syn_typel) (i: fin (length 𝔅l)) (l: thin_ptr)
      (b1 b2: list abyte) : iProp Σ :=
    l ↦b b1 ∗ (l +ₗ (enum_offset EL 𝔅l i + syn_bsize (𝔅l !!ₗ i))%nat) ↦b b2 ∗
      ⌜enum_rest_ok EL 𝔅l i b1 b2⌝ ∗ ⌜thin_ptr_aligned l (syn_align (enumₛ EL 𝔅l))⌝ ∗
      enum_wit EL 𝔅l l.

  Lemma enum_rest_at_wit EL 𝔅l i l b1 b2 : enum_rest_at EL 𝔅l i l b1 b2 ⊢ enum_wit EL 𝔅l l.
  Proof. iIntros "(_ & _ & _ & _ & $)". Qed.

  Definition union_rest_at (UL: union_layout) (𝔅l: syn_typel) (i: fin (length 𝔅l)) (l: thin_ptr)
      (b1 b2: list abyte) : iProp Σ :=
    l ↦b b1 ∗ (l +ₗ (union_offset UL 𝔅l i + syn_bsize (𝔅l !!ₗ i))%nat) ↦b b2 ∗
      ⌜length b1 = union_offset UL 𝔅l i ∧
        (length b1 + syn_bsize (𝔅l !!ₗ i) + length b2 = union_size UL 𝔅l)%nat⌝ ∗
      ⌜thin_ptr_aligned l (syn_align (unionₛ UL 𝔅l))⌝.

  Definition struct_vpad_at (L: struct_layout) (u: bool) (𝔄l: syn_typel) (pm: ptr_meta) (l: thin_ptr)
      (bs: list abyte) : iProp Σ :=
    (if u then
      pad_own_at l (mty_tfields (lm_vmty (syn_meta (gstructₛ L true 𝔄l)) pm))
        (mty_size (lm_vmty (syn_meta (gstructₛ L true 𝔄l)) pm)) bs ∗
      ⌜thin_ptr_aligned l (syn_align (gstructₛ L true 𝔄l))⌝
    else pad_own_at l (struct_fields L 𝔄l) (struct_size L 𝔄l) bs ∗
      ⌜thin_ptr_aligned l (syn_align (structₛ L 𝔄l))⌝)%I.

  (** ** Helpers *)

  Lemma bytes_frz_fval {𝔄} (ty: type 𝔄) l x fbs :
    bytes_frz ty l x fbs -∗ ⌜∃ fv, ty.(ty_fval) x = Some fv⌝.
  Proof. iIntros "[_ (%R & %fv & _ & (_ & _ & %Hfv) & _)]". by iExists fv. Qed.

  (** ** Pointers *)

  Lemma bytes_frz_uniq_bor_gen {𝔄} (ty: type (uniq_borₛ 𝔄)) l' x ξi d g idx l fbs :
    bytes_frz ty l (l', x, ξi, d, g, idx) fbs ⊣⊢
      ∃ bs, ⌜fbs = inr <$> bs⌝ ∗ ptr_vcell_at l l' (syn_pmeta x) bs.
  Proof.
    rewrite /ptr_vcell_at. iSplit.
    - iIntros "B". iDestruct (bytes_frz_val with "B") as %[v Hv].
      rewrite (bytes_frz_plain _ _ _ v) //. iDestruct "B" as "[Hbs (%Hfbs & %Hb & %Hal)]".
      rewrite ty_bytes_syn syn_bytes_uniq_bor_gen in Hb. rewrite ty_align_uniq_bor in Hal.
      iExists _. by iFrame.
    - iIntros "(%bs & -> & Hbs & %Hb & %Hal)".
      have Hb' : ty_bytes ty (l', x, ξi, d, g, idx) bs.
      { by rewrite ty_bytes_syn syn_bytes_uniq_bor_gen. }
      destruct Hb' as (v & Hv & _). rewrite (bytes_frz_plain _ _ _ v) // fb_erase_plain.
      iFrame. iPureIntro. split_and!; [done|by rewrite ty_bytes_syn syn_bytes_uniq_bor_gen|].
      by rewrite ty_align_uniq_bor.
  Qed.

  Lemma bytes_frz_box_gen {𝔄} (ty: type (boxₛ 𝔄)) x l fbs :
    bytes_frz ty l x fbs ⊣⊢ ∃ bs, ⌜fbs = inr <$> bs⌝ ∗ ptr_vcell_at l x.1.1 (syn_pmeta x.2) bs.
  Proof.
    rewrite /ptr_vcell_at. iSplit.
    - iIntros "B". iDestruct (bytes_frz_val with "B") as %[v Hv].
      rewrite (bytes_frz_plain _ _ _ v) //. iDestruct "B" as "[Hbs (%Hfbs & %Hb & %Hal)]".
      rewrite ty_bytes_syn syn_bytes_box_gen in Hb. rewrite ty_align_box in Hal.
      iExists _. by iFrame.
    - iIntros "(%bs & -> & Hbs & %Hb & %Hal)".
      have Hb' : ty_bytes ty x bs by rewrite ty_bytes_syn syn_bytes_box_gen.
      destruct Hb' as (v & Hv & _). rewrite (bytes_frz_plain _ _ _ v) // fb_erase_plain.
      iFrame. iPureIntro. split_and!; [done|by rewrite ty_bytes_syn syn_bytes_box_gen|].
      by rewrite ty_align_box.
  Qed.

  (** ** Enums at a variant *)

  Lemma bytes_frz_sum_exact {EL 𝔄l} (ty: type (enumₛ EL 𝔄l)) i (tyi: type (𝔄l !!ₗ i)) y l fbs :
    bytes_frz ty l (pinj i y) fbs ⊣⊢
      ∃ b1 b2 fp, ⌜fbs = (inr <$> b1) ++ fp ++ (inr <$> b2)⌝ ∗
        enum_rest_at EL 𝔄l i l b1 b2 ∗ bytes_frz tyi (l +ₗ enum_offset EL 𝔄l i) y fp.
  Proof.
    have Hcells : ∀ fv, ty.(ty_fval) (pinj i y) = Some fv →
      ∃ fv', tyi.(ty_fval) y = Some fv' ∧
        ∀ l, gcells l (ty_mty ty) fv ⊣⊢ gcells (l +ₗ enum_offset EL 𝔄l i) (ty_mty tyi) fv'.
    { intros fv. rewrite -!ty_fval_eq -!ty_mty_eq syn_fval_pinj.
      destruct (syn_fval y) as [fv'|]; [|done]. intros [= <-]. exists fv'. split; [done|].
      intros l0. destruct (enum_vars_lookup EL 𝔄l i) as [tg Hv].
      rewrite syn_mty_enum gcells_enum Nat2Z.id Hv. done. }
    rewrite /bytes_frz /enum_rest_at. iSplit.
    - iIntros "[%Hal (%R & %fv & Hfbs & (%Hfb & %HR & %Hfv) & C)]".
      rewrite ty_align_eq in Hal. have Hal' := thin_ptr_aligned_enum_payload EL 𝔄l i l Hal.
      have Hfb' := Hfb. rewrite ty_fbytes_syn syn_fbytes_enum in Hfb'.
      destruct Hfb' as (b1 & fp & b2 & -> & Hr & Hp).
      destruct (Hcells fv Hfv) as (fv' & Hfv' & Hc).
      have Hr' := Hr. destruct Hr' as (H1 & H2 & Hd). have Hlp := syn_fbytes_length _ _ _ Hp.
      iDestruct (enum_wit_gfbytes EL 𝔄l with "Hfbs") as "[Hfbs #W]".
      { rewrite !length_app !length_fmap Hlp. lia. }
      iEval (rewrite !gfbytes_app !gfbytes_bytes !length_fmap H1 Hlp shift_thin_ptr_assoc_nat) in "Hfbs".
      iDestruct "Hfbs" as "(B1 & Bp & B2)". iEval (rewrite Hc) in "C".
      iExists b1, b2, fp. iSplit; [done|]. iFrame "B1 B2 W". iSplit; [by iPureIntro|].
      iSplit; [by rewrite ty_align_eq|].
      iExists R, fv'. iFrame "Bp C". iPureIntro. split_and!; [|done|done].
      by rewrite ty_fbytes_syn.
    - iIntros "(%b1 & %b2 & %fp & -> & (B1 & B2 & %Hr & %Hal & _) &
        [_ (%R & %fv' & Bp & (%Hp & %HR & %Hfv') & C)])".
      rewrite ty_fbytes_syn in Hp.
      have Hr' := Hr. destruct Hr' as (H1 & H2 & Hd). have Hlp := syn_fbytes_length _ _ _ Hp.
      have [fv Hfv] : is_Some (ty.(ty_fval) (pinj i y)).
      { rewrite -!ty_fval_eq syn_fval_pinj. rewrite -!ty_fval_eq in Hfv'. rewrite Hfv'. by eexists. }
      destruct (Hcells fv Hfv) as (fv'' & Hfv'' & Hc). rewrite Hfv' in Hfv''. injection Hfv'' as <-.
      iSplit; [by rewrite ty_align_eq|]. iExists R, fv.
      rewrite !gfbytes_app !gfbytes_bytes !length_fmap H1 Hlp shift_thin_ptr_assoc_nat Hc.
      iFrame "B1 Bp B2 C". iPureIntro. split_and!; [|done|done].
      rewrite ty_fbytes_syn syn_fbytes_enum. by exists b1, fp, b2.
  Qed.

  (** ** Structs *)

  Lemma bytes_frz_gcont_c_ex {𝔄} (ty: type 𝔄) l x fbs :
    bytes_frz ty l x fbs ⊣⊢ ∃ fv, ⌜ty.(ty_fval) x = Some fv⌝ ∗ ⌜thin_ptr_aligned l (ty_align ty)⌝ ∗
      gcont_c (ty_mty ty) l fv fbs.
  Proof.
    iSplit.
    - iIntros "B". iDestruct (bytes_frz_aligned with "B") as %Hal.
      iDestruct (bytes_frz_fval with "B") as %[fv Hfv]. rewrite bytes_frz_gcont_c //.
      iExists fv. by iFrame.
    - iIntros "(%fv & %Hfv & %Hal & C)". by rewrite bytes_frz_gcont_c.
  Qed.

  (** The frozen bytes [fbss] of the fields of a struct, at the offsets [offsets]. *)
  Fixpoint fields_bytes_frz {𝔄l} (l: thin_ptr) (offsets: list nat) (tyl: typel 𝔄l) {struct tyl} :
      plist (~~) 𝔄l → list (list fbyte) → iProp Σ :=
    match tyl in hlist _ 𝔄l return plist (~~) 𝔄l → list (list fbyte) → iProp Σ with
    | +[] => λ _ fbss, ⌜fbss = []⌝
    | ty +:: tyl' => λ xs fbss,
        match offsets, fbss with
        | o :: offsets', fb :: fbss' => bytes_frz ty (l +ₗ o) (phd xs) fb ∗
            fields_bytes_frz l offsets' tyl' (ptl xs) fbss'
        | _, _ => False
        end
    end%I.

  Global Instance fields_bytes_frz_timeless {𝔄l} l offsets (tyl: typel 𝔄l) xs fbss :
    Timeless (fields_bytes_frz l offsets tyl xs fbss).
  Proof.
    revert offsets xs fbss. induction tyl; intros [|??] ? [|??]; apply _.
  Qed.

  Lemma fields_bytes_frz_gcont_c {𝔄l} l offsets (tyl: typel 𝔄l) (xs: plist (~~) 𝔄l) fbss :
    length offsets = length 𝔄l →
    fields_bytes_frz l offsets tyl xs fbss ⊣⊢
      ∃ fvs, ⌜mapM id (plist_to_list (pmap (λ _ x, syn_fval x) xs)) = Some fvs⌝ ∗
        ⌜Forall (λ p, thin_ptr_aligned (l +ₗ Z.of_nat p.1) (mty_align p.2))
          (zip offsets (syn_mty <$> 𝔄l))⌝ ∗
        [∗ list] p; fb ∈ zip (zip offsets (syn_mty <$> 𝔄l)) fvs; fbss,
          gcont_c p.1.2 (l +ₗ Z.of_nat p.1.1) p.2 fb.
  Proof.
    revert offsets fbss. induction tyl as [|𝔄 𝔄l ty tyl IH]; intros [|o offsets] fbss Hlen;
      simpl in *; try lia.
    - iSplit.
      + iIntros (->). iExists []. iSplit; [done|]. iSplit; [iPureIntro; constructor|done].
      + iIntros "(%fvs & %Hfvs & _ & H)". injection Hfvs as <-.
        by iDestruct (big_sepL2_nil_inv_l with "H") as %->.
    - destruct xs as [x xs]. destruct fbss as [|fb fbss]; simpl.
      + iSplit; [by iIntros "[]"|]. iIntros "(%fvs & %Hfvs & _ & H)".
        destruct (syn_fval x) as [fv|]; [|done]. simpl in Hfvs.
        destruct (mapM id _) as [fvs'|]; [|done]. injection Hfvs as <-.
        by iDestruct (big_sepL2_length with "H") as %?.
      + rewrite IH; [|lia]. iSplit.
        * iIntros "[B (%fvs & %Hfvs & %Hal & Hs)]". rewrite bytes_frz_gcont_c_ex.
          iDestruct "B" as (fv Hfv Hal0) "C".
          rewrite /ty_align -ty_fval_eq -ty_mty_eq in Hfv Hal0 |- *.
          iExists (fv :: fvs). rewrite Hfv Hfvs /=. iSplit; [done|].
          iSplit; [by iPureIntro; constructor|]. iFrame.
        * iIntros "(%fvs & %Hfvs & %Hal & Hs)". apply Forall_cons in Hal as [Hal0 Hal].
          destruct (syn_fval x) as [fv|] eqn:Hfv; [|done]. simpl in Hfvs.
          destruct (mapM id _) as [fvs'|] eqn:Hfvs'; [|done]. injection Hfvs as <-.
          rewrite big_sepL2_cons. iDestruct "Hs" as "[C Hs]". iSplitL "C".
          -- rewrite bytes_frz_gcont_c_ex. iExists fv.
             rewrite /ty_align -ty_fval_eq -ty_mty_eq. by iFrame.
          -- iExists fvs'. by iFrame.
  Qed.

  Lemma fields_bytes_frz_length {𝔄l} l offsets (tyl: typel 𝔄l) xs fbss :
    fields_bytes_frz l offsets tyl xs fbss -∗ ⌜length fbss = length 𝔄l⌝.
  Proof.
    revert offsets fbss. induction tyl as [|𝔄 𝔄l ty tyl IH]; intros [|o offsets] [|fb fbss]; simpl;
      [by iIntros (?)|by iIntros (?)|by iIntros (?)|by iIntros (?)|by iIntros "[]"|by iIntros "[]"
      |by iIntros "[]"|].
    iIntros "[_ H]". by iDestruct (IH with "H") as %->.
  Qed.

  Lemma fields_bytes_frz_lengths {𝔄l} l offsets (tyl: typel 𝔄l) xs fbss :
    fields_bytes_frz l offsets tyl xs fbss -∗ ⌜Forall2 (λ 𝔄 fbs, length fbs = syn_bsize 𝔄) 𝔄l fbss⌝.
  Proof.
    revert offsets fbss. induction tyl as [|𝔄 𝔄l ty tyl IH]; intros [|o offsets] [|fb fbss]; simpl;
      [by iIntros (?)|by iIntros (?)|by iIntros (?)|by iIntros (?)|by iIntros "[]"|by iIntros "[]"
      |by iIntros "[]"|].
    iIntros "[B H]". iDestruct (bytes_frz_length with "B") as %Hl.
    iDestruct (IH with "H") as %Hs. iPureIntro. by constructor.
  Qed.

  (** Fields with frozen bytes are sized. *)
  Lemma fields_bytes_frz_sized {𝔄l} l offsets (tyl: typel 𝔄l) xs fbss :
    fields_bytes_frz l offsets tyl xs fbss -∗ ⌜Forall syn_sized 𝔄l⌝.
  Proof.
    revert offsets fbss. induction tyl as [|𝔄 𝔄l ty tyl IH]; intros [|o offsets] [|fb fbss]; simpl;
      [by iIntros (?)|by iIntros (?)|by iIntros (?)|by iIntros (?)|by iIntros "[]"|by iIntros "[]"
      |by iIntros "[]"|].
    iIntros "[B H]". iDestruct (IH with "H") as %Hs.
    destruct (decide (syn_sized 𝔄)) as [H𝔄|H𝔄]; [iPureIntro; by constructor|].
    iDestruct (bytes_frz_own with "B") as "B". by iDestruct (bytes_own_unsized _ _ _ H𝔄 with "B") as "[]".
  Qed.

  Lemma big_sepL2_zip_fmap_r {A B C} (Φ: A * B → C → iProp Σ) (f: B → B) (l: list A) (k: list B)
      (m: list C) :
    ([∗ list] p; c ∈ zip l (f <$> k); m, Φ p c) ⊣⊢ [∗ list] p; c ∈ zip l k; m, Φ (p.1, f p.2) c.
  Proof. revert k m. induction l as [|a l IH]; intros [|b k] [|c m]; simpl; try done. by rewrite IH. Qed.

  (** Represented fancy values are untagged; so are the fields of a represented struct. *)
  Lemma gcont_c_top m l fv fb : gcont_c m l fv fb ⊢ gcont_c m l (fv_top fv) fb.
  Proof.
    iIntros "(%R & Hfb & [%Hr %HR] & C)". have Hnd := frepr_nodyn _ _ _ _ Hr.
    have -> : fv_top fv = fv by destruct fv. iExists R. by iFrame.
  Qed.

  Lemma gcont_c_struct_top L 𝔄l (xs: ~~(structₛ L 𝔄l)) fvs l fb :
    mapM id (plist_to_list (pmap (λ _ x, syn_fval x) xs)) = Some fvs →
    gcont_c (MTuple (struct_fields L 𝔄l) (struct_size L 𝔄l) (struct_lay L (syn_mty <$> 𝔄l)).(sl_align))
      l (FVTuple (fv_top <$> fvs)) fb ⊢
    ⌜fv_top <$> fvs = fvs⌝ ∗
    gcont_c (MTuple (struct_fields L 𝔄l) (struct_size L 𝔄l) (struct_lay L (syn_mty <$> 𝔄l)).(sl_align))
      l (FVTuple (fv_top <$> fvs)) fb.
  Proof.
    iIntros (Hm) "(%R & Hfb & [%Hr %HR] & C)". iSplit.
    { iPureIntro. eapply frepr_struct_top; [done|done|]. by rewrite syn_mty_struct. }
    iExists R. by iFrame.
  Qed.

  (** The frozen bytes of a struct: those of its fields at their offsets, over the bytes
      [bs] outside the fields (as [bytes_own_struct_pad]). *)
  Lemma bytes_frz_struct {𝔄l} L (ty: type (structₛ L 𝔄l)) (tyl: typel 𝔄l) l xs fbs :
    bytes_frz ty l xs fbs ⊣⊢
      ∃ fbss bs, ⌜fbs = fill_fields (zip (struct_offsets L 𝔄l) fbss) (inr <$> bs)⌝ ∗
        fields_bytes_frz l (struct_offsets L 𝔄l) tyl xs fbss ∗
        struct_vpad_at L false 𝔄l (syn_pmeta xs) l bs.
  Proof.
    rewrite bytes_frz_gcont_c_ex ty_align_eq -!ty_fval_eq -!ty_mty_eq syn_mty_struct
      /struct_vpad_at.
    change (syn_fval (𝔄:=structₛ L 𝔄l) xs) with
      ((λ fvs, FVTuple (fv_top <$> fvs)) <$> mapM id (plist_to_list (pmap (λ _ x0, syn_fval x0) xs))).
    have Hwf := syn_mty_wf (structₛ L 𝔄l). rewrite syn_mty_struct in Hwf.
    have Hfal : ∀ l, thin_ptr_aligned l (syn_align (structₛ L 𝔄l)) →
      Forall (λ p, thin_ptr_aligned (l +ₗ Z.of_nat p.1) (mty_align p.2)) (struct_fields L 𝔄l).
    { intros l0 Hal. have Hwf' := Hwf.
      apply mty_wf_tuple_inv in Hwf' as (_ & _ & _ & _ & _ & Hfa).
      eapply Forall_impl; [exact Hfa|]. intros f [Ho Ha]. by eapply thin_ptr_aligned_field. }
    have Hlf : length (struct_fields L 𝔄l) = length 𝔄l.
    { rewrite /struct_fields length_zip_with length_fmap length_struct_offsets. lia. }
    have Hfst : (struct_fields L 𝔄l).*1 = struct_offsets L 𝔄l.
    { rewrite /struct_fields fst_zip // length_fmap length_struct_offsets. lia. }
    have Hlfvs : ∀ fvs, mapM id (plist_to_list (pmap (λ _ x, syn_fval x) xs)) = Some fvs →
      length fvs = length (struct_fields L 𝔄l).
    { intros fvs Hfvs. rewrite Hlf. apply mapM_Some, Forall2_length in Hfvs.
      by rewrite -Hfvs length_plist_to_list. }
    iSplit.
    - iIntros "(%fv & %Hfv & %Hal & C)". apply fmap_Some in Hfv as (fvs & Hfvs & ->).
      iDestruct (gcont_c_struct_top with "C") as "[%Htop C]"; [done|]. iRevert "C".
      rewrite Htop. iIntros "C".
      rewrite gcont_c_tuple //; [|by apply Hlfvs].
      iDestruct "C" as (fbss bs) "([-> %Hl] & Cs & Pad)". iExists fbss, bs. rewrite Hfst.
      iSplit; [done|]. iFrame "Pad". iSplit; [|done].
      rewrite fields_bytes_frz_gcont_c; [|apply length_struct_offsets].
      iExists fvs. iSplit; [done|]. iSplit; [iPureIntro; by apply Hfal|]. done.
    - iIntros "(%fbss & %bs & -> & Fs & Pad & %Hal)".
      rewrite fields_bytes_frz_gcont_c; [|apply length_struct_offsets].
      iDestruct "Fs" as (fvs Hfvs _) "Cs".
      iDestruct (big_sepL2_length with "Cs") as %Hlc.
      iAssert ([∗ list] p; fb ∈ zip (zip (struct_offsets L 𝔄l) (syn_mty <$> 𝔄l)) (fv_top <$> fvs); fbss,
        gcont_c p.1.2 (l +ₗ Z.of_nat p.1.1) p.2 fb)%I with "[Cs]" as "Cs".
      { rewrite big_sepL2_zip_fmap_r. iApply (big_sepL2_mono with "Cs"). iIntros (k p fb _ _) "C".
        by iApply gcont_c_top. }
      iExists (FVTuple (fv_top <$> fvs)). rewrite Hfvs. iSplit; [done|]. iSplit; [done|].
      rewrite gcont_c_tuple //; [|rewrite length_fmap; by apply Hlfvs]. iExists fbss, bs. iFrame "Pad Cs".
      iPureIntro. rewrite Hfst. split; [done|].
      rewrite -Hlc !length_zip_with length_fmap length_struct_offsets.
      have := Hlfvs fvs Hfvs. rewrite Hlf. lia.
  Qed.

  (** ** Arrays and slices *)

  Lemma fields_array_bytes_frz {𝔄} (ty: type 𝔄) n k (xs: plist (~~) (replicate n 𝔄)) l fbss :
    fields_bytes_frz l ((λ i, i * syn_bsize 𝔄)%nat <$> seq k n) (hreplicate n ty) xs fbss ⊣⊢
    [∗ list] j ↦ x; fb ∈ array_to_list xs; fbss,
      bytes_frz ty (l +ₗ ((k + j) * syn_bsize 𝔄)%nat) x fb.
  Proof.
    revert k fbss. induction n as [|n IH]; intros k fbss; simpl.
    - destruct fbss; simpl; iSplit; by iIntros.
    - destruct xs as [x xs]. rewrite array_to_list_parray parray_to_list_cons -array_to_list_parray.
      destruct fbss as [|fb fbss]; simpl; [done|].
      rewrite Nat.add_0_r. setoid_rewrite Nat.add_succ_r. by rewrite -(IH xs (S k)).
  Qed.

  Lemma struct_size_array n 𝔄 :
    struct_size (array_lay n 𝔄) (replicate n 𝔄) = (n * syn_bsize 𝔄)%nat.
  Proof. by rewrite /struct_size struct_lay_array_syn. Qed.

  (** The frozen bytes of an array: the concatenation of those of its elements (the padding
      of an array is empty, it only holds the alignment). *)
  Lemma bytes_frz_array_elems {𝔄} n `{!ArrayLen n} (ty: type 𝔄)
      (y: ~~(arrayₛ n 𝔄)) l fbs :
    bytes_frz (array_ty n ty) l y fbs ⊣⊢
      ∃ fbss, ⌜fbs = concat fbss⌝ ∗
        ([∗ list] j ↦ x; fb ∈ array_to_list y; fbss,
          bytes_frz ty (l +ₗ (j * syn_bsize 𝔄)%nat) x fb) ∗
        struct_pad (array_lay n 𝔄) (replicate n 𝔄) l.
  Proof.
    rewrite /array_ty (bytes_frz_struct (array_lay n 𝔄) _ (hreplicate n ty))
      struct_offsets_array /array_offsets /struct_vpad_at /struct_pad /pad_own_at /pad_own.
    setoid_rewrite (fields_array_bytes_frz ty n 0). simpl.
    have Hfill : ∀ (fbss: list (list fbyte)) (bs: list abyte), length fbss = n →
      Forall (λ fb, length fb = syn_bsize 𝔄) fbss →
      length bs = struct_size (array_lay n 𝔄) (replicate n 𝔄) →
      fill_fields (zip ((λ i, i * syn_bsize 𝔄)%nat <$> seq 0 n) fbss) (inr <$> bs) = concat fbss.
    { intros fbss bs Hn Hf Hl. rewrite -Hn fill_fields_stride //.
      rewrite length_fmap Hl struct_size_array Hn. lia. }
    have Hlens : ∀ fbss: list (list fbyte), ([∗ list] j ↦ x; fb ∈ array_to_list y; fbss,
        bytes_frz ty (l +ₗ (j * syn_bsize 𝔄)%nat) x fb) -∗
      ⌜length fbss = n ∧ Forall (λ fb, length fb = syn_bsize 𝔄) fbss⌝.
    { iIntros (fbss) "Bs". iDestruct (big_sepL2_length with "Bs") as %Hl.
      rewrite length_array_to_list in Hl. iSplit; [done|].
      rewrite Forall_lookup. iIntros (j fb Hj).
      destruct (lookup_lt_is_Some_2 (array_to_list y) j) as [x Hx].
      { rewrite length_array_to_list Hl. by eapply lookup_lt_Some. }
      iDestruct (big_sepL2_lookup with "Bs") as "B"; [done|done|].
      iApply (bytes_frz_length with "B"). }
    iSplit.
    - iIntros "(%fbss & %bs & -> & Bs & [%Hlb Hp] & %Hal)".
      iDestruct (Hlens with "Bs") as %[Hl Hf]. iExists fbss. iFrame "Bs".
      iSplit; [iPureIntro; by apply Hfill|]. iSplit; [|done]. iExists bs. by iFrame.
    - iIntros "(%fbss & -> & Bs & (%bs & %Hlb & Hp) & %Hal)".
      iDestruct (Hlens with "Bs") as %[Hl Hf]. iExists fbss, bs. iFrame "Bs Hp".
      iPureIntro. split_and!; [by rewrite Hfill|done|done].
  Qed.

  Lemma vbytes_frz_slice_elems {𝔄} `{!Sized 𝔄} (ty: type 𝔄) (xs: list (~~𝔄)) l fbs :
    ArrayLen (length xs) →
    vbytes_frz (slice_ty ty) l xs fbs ⊣⊢
      ∃ fbss, ⌜fbs = concat fbss⌝ ∗
        ([∗ list] j ↦ x; fb ∈ xs; fbss, bytes_frz ty (l +ₗ (j * syn_bsize 𝔄)%nat) x fb) ∗
        struct_pad (array_lay (length xs) 𝔄) (replicate (length xs) 𝔄) l.
  Proof.
    intros ?. rewrite -{1}(array_to_list_to_array xs) vbytes_frz_slice_array.
    by rewrite bytes_frz_array_elems array_to_list_to_array.
  Qed.

  (** ** Unions at a field *)

  (** The frozen bytes of a union with a [Some] entry [i]: the frozen bytes of the entry, at
      the field, and the fancy bytes before and after it, with the way back (the entry may
      hold cells, [design_docs/union-cells-and-byte-prophecies.md], §4). *)
  Lemma bytes_frz_union_field_rest {UL 𝔄l} (ty: type (unionₛ UL 𝔄l)) i (tyi: type (𝔄l !!ₗ i))
      x y l fbs :
    x.2 -!! i = Some y →
    let o := union_offset UL 𝔄l i in let n := syn_bsize (𝔄l !!ₗ i) in
    bytes_frz ty l x fbs -∗
      bytes_frz tyi (l +ₗ o) y (list_slice o n fbs) ∗ gfbytes l (take o fbs) ∗
      gfbytes (l +ₗ (o + n)%nat) (drop (o + n) fbs) ∗
      (bytes_frz tyi (l +ₗ o) y (list_slice o n fbs) -∗ gfbytes l (take o fbs) -∗
        gfbytes (l +ₗ (o + n)%nat) (drop (o + n) fbs) -∗ bytes_frz ty l x fbs).
  Proof.
    intros Hy o n. rewrite /bytes_frz.
    iIntros "[%Hal (%R & %fv0 & Hfb & ((%Hlen & %fv1 & %Hfv1 & %Hrep) & %HR & %Hfv0) & C)]".
    rewrite -ty_fval_eq in Hfv0. rewrite -ty_fval_eq Hfv0 in Hfv1. injection Hfv1 as <-.
    rewrite -ty_mty_eq in Hrep |- *. rewrite ty_bsize_eq in Hlen. rewrite ty_align_eq in Hal.
    destruct (union_frepr_field _ _ _ _ _ _ _ _ Hfv0 Hrep Hy) as (fvy & Hfy & Hry & ces & -> & Hor).
    have Hb := union_offset_bound UL 𝔄l i. rewrite syn_bsize_union in Hlen.
    iEval (rewrite (gfbytes_slice l fbs o n); [|rewrite /o /n; lia]) in "Hfb".
    iDestruct "Hfb" as "(F1 & Fs & F2)". rewrite syn_mty_union.
    iDestruct (gcells_union_field with "C") as "[Cs Cl]"; [apply union_fields_lookup|exact Hry|done|].
    iFrame "F1 F2". iSplitL "Fs Cs".
    - iSplit; [iPureIntro; rewrite ty_align_eq; by apply thin_ptr_aligned_union_field|].
      iExists R, fvy. rewrite -ty_mty_eq -ty_fval_eq. iFrame. iPureIntro. split_and!; [|done|done].
      split; [rewrite ty_bsize_eq /list_slice length_take length_drop; rewrite /union_size /o /n in Hb Hlen |- *; lia|].
      exists fvy. rewrite -ty_fval_eq -ty_mty_eq. by split.
    - iIntros "[_ (%R' & %fv2 & Fs & (_ & _ & %Hfv2) & Cs)] F1 F2". rewrite -ty_fval_eq Hfy in Hfv2.
      injection Hfv2 as <-. iSplit; [by rewrite ty_align_eq|]. iExists R, _.
      iEval (rewrite (gfbytes_slice l fbs o n); [|rewrite /o /n; lia]).
      rewrite -ty_mty_eq. iFrame "F1 Fs F2". iSplit.
      + iPureIntro. split_and!; [split; [by rewrite ty_bsize_eq syn_bsize_union|]|done|by rewrite -ty_fval_eq].
        exists (FVUnion x.1 ces). rewrite -ty_fval_eq. split; [done|].
        rewrite -ty_mty_eq; by rewrite ?syn_mty_union in Hrep |- *.
      + by iApply "Cl".
  Qed.

  Lemma bytes_frz_union_field {UL 𝔄l} (ty: type (unionₛ UL 𝔄l)) i (tyi: type (𝔄l !!ₗ i)) x y l fbs :
    x.2 -!! i = Some y →
    bytes_frz ty l x fbs -∗
      bytes_frz tyi (l +ₗ union_offset UL 𝔄l i) y
        (list_slice (union_offset UL 𝔄l i) (syn_bsize (𝔄l !!ₗ i)) fbs) ∗
      (bytes_frz tyi (l +ₗ union_offset UL 𝔄l i) y
        (list_slice (union_offset UL 𝔄l i) (syn_bsize (𝔄l !!ₗ i)) fbs) -∗ bytes_frz ty l x fbs).
  Proof.
    iIntros (Hy) "Fz".
    iDestruct (bytes_frz_union_field_rest _ i tyi with "Fz") as "($ & F1 & F2 & Cl)"; [done|].
    iIntros "Fi". iApply ("Cl" with "Fi F1 F2").
  Qed.

  (** Fancy bytes that are plain outside the range [[o, o + n)]. *)
  Lemma fbs_split3_plain (fbs : list fbyte) o n :
    (o + n ≤ length fbs)%nat →
    (∀ p fb, fbs !! p = Some fb → ¬ (o ≤ p < o + n)%nat → is_plain fb) →
    ∃ b1 b2, take o fbs = inr <$> b1 ∧ drop (o + n) fbs = inr <$> b2 ∧
      fbs = (inr <$> b1) ++ list_slice o n fbs ++ (inr <$> b2).
  Proof.
    intros Hle Hpl.
    destruct (plain_inr (take o fbs)) as [b1 Hb1].
    { intros fb (p & Hp)%elem_of_list_lookup.
      have Hpo : (p < o)%nat by (apply lookup_lt_Some in Hp; rewrite length_take in Hp; lia).
      rewrite lookup_take in Hp; [|done]. apply (Hpl p); [done|lia]. }
    destruct (plain_inr (drop (o + n) fbs)) as [b2 Hb2].
    { intros fb (p & Hp)%elem_of_list_lookup. rewrite lookup_drop in Hp. apply (Hpl _ _ Hp). lia. }
    exists b1, b2. split_and!; [done|done|]. rewrite -Hb1 -Hb2 /list_slice.
    rewrite -{1}(take_drop o fbs) -{1}(take_drop n (drop o fbs)) drop_drop //.
  Qed.

  (** The frozen bytes of a union with a [Some] entry [i] whose other valid entries have no
      cells: the rest (plain) and the frozen bytes [fp] of the entry, with the way back (as
      [bytes_frz_union_field]). *)
  Lemma bytes_frz_union_split_exact {UL 𝔄l} (ty: type (unionₛ UL 𝔄l)) i (tyi: type (𝔄l !!ₗ i))
      x y l fbs :
    x.2 -!! i = Some y → uothers_nocell (UL:=UL) i x →
    bytes_frz ty l x fbs ⊢
      ∃ b1 b2 fp, ⌜fbs = (inr <$> b1) ++ fp ++ (inr <$> b2)⌝ ∗
        union_rest_at UL 𝔄l i l b1 b2 ∗ bytes_frz tyi (l +ₗ union_offset UL 𝔄l i) y fp ∗
        (union_rest_at UL 𝔄l i l b1 b2 ∗ bytes_frz tyi (l +ₗ union_offset UL 𝔄l i) y fp -∗
          bytes_frz ty l x fbs).
  Proof.
    iIntros (Hy Hoth) "Fz".
    iAssert ⌜(length fbs = union_size UL 𝔄l ∧ thin_ptr_aligned l (syn_align (unionₛ UL 𝔄l))) ∧
      ∀ p fb, fbs !! p = Some fb →
        ¬ (union_offset UL 𝔄l i ≤ p < union_offset UL 𝔄l i + syn_bsize (𝔄l !!ₗ i))%nat → is_plain fb⌝%I
      as %[[Hlen Hal] Hpl].
    { iDestruct "Fz" as "[%Hal (%R & %fv & _ & ((%Hl & %fv1 & %Hfv1 & %Hrep) & _ & %Hfv) & _)]".
      rewrite -ty_fval_eq in Hfv. rewrite -ty_fval_eq Hfv in Hfv1. injection Hfv1 as <-.
      rewrite -ty_mty_eq in Hrep. rewrite ty_bsize_eq syn_bsize_union in Hl. rewrite ty_align_eq in Hal.
      destruct (union_frepr_unfold _ _ _ _ _ _ _ _ Hfv Hrep Hy Hoth) as (_ & _ & _ & Hpl & _).
      iPureIntro. done. }
    have Hb := union_offset_bound UL 𝔄l i.
    destruct (fbs_split3_plain fbs (union_offset UL 𝔄l i) (syn_bsize (𝔄l !!ₗ i))) as (b1 & b2 & Hb1 & Hb2 & Hfbs);
      [rewrite /union_size in Hb Hlen; lia|done|].
    iDestruct (bytes_frz_union_field_rest _ i tyi with "Fz") as "(Fi & F1 & F2 & Cl)"; [done|].
    simpl. rewrite Hb1 Hb2 !gfbytes_bytes.
    have Hl1 : length b1 = union_offset UL 𝔄l i.
    { rewrite -(length_fmap (inr : abyte → fbyte) b1) -Hb1 length_take. rewrite /union_size in Hb Hlen. lia. }
    have Hl2 : length b2 = (length fbs - (union_offset UL 𝔄l i + syn_bsize (𝔄l !!ₗ i)))%nat.
    { by rewrite -(length_fmap (inr : abyte → fbyte) b2) -Hb2 length_drop. }
    iExists b1, b2, _. iSplit; [done|]. iFrame "Fi F1 F2". iSplit.
    - iPureIntro. split; [|done]. split; [done|]. rewrite Hl1 Hl2. rewrite /union_size in Hb Hlen |- *. lia.
    - iIntros "[(F1 & F2 & _) Fi]". iApply ("Cl" with "Fi [F1] [F2]"); rewrite ?Hb1 ?Hb2 ?gfbytes_bytes //.
  Qed.

  Lemma bytes_frz_syn_fbytes_ok {𝔄} (ty: type 𝔄) l x fbs :
    bytes_frz ty l x fbs -∗ ⌜syn_fbytes_ok x fbs⌝.
  Proof.
    iIntros "[_ (%R & %fv & _ & [%Hb [%HR _]] & _)]". iPureIntro. exists R.
    split; [done|]. exact (proj1 (ty_fbytes_syn ty R x fbs) Hb).
  Qed.

  (** The chunks of a union value are those of its frozen bytes. *)
  Lemma bytes_frz_union_chunks {UL 𝔄l} (ty: type (unionₛ UL 𝔄l)) l x fbs :
    bytes_frz ty l x fbs -∗ ⌜x.1 = union_fchunks UL 𝔄l fbs⌝.
  Proof.
    iIntros "Fz". iDestruct (bytes_frz_pbrel with "Fz") as %Hp. iPureIntro.
    have := Hp inhabitant. simpl. by intros (_ & _ & Hc & _).
  Qed.

  Lemma bytes_frz_union_split_exact' {UL 𝔄l} (ty: type (unionₛ UL 𝔄l)) i (tyi: type (𝔄l !!ₗ i))
      x y l fbs :
    x.2 -!! i = Some y → uothers_nocell (UL:=UL) i x →
    bytes_frz ty l x fbs ⊢
      ∃ b1 b2 fp, ⌜fbs = (inr <$> b1) ++ fp ++ (inr <$> b2)⌝ ∗ ⌜x.1 = union_fchunks UL 𝔄l fbs⌝ ∗
        union_rest_at UL 𝔄l i l b1 b2 ∗ bytes_frz tyi (l +ₗ union_offset UL 𝔄l i) y fp.
  Proof.
    iIntros (Hy Hoth) "Fz". iDestruct (bytes_frz_union_chunks with "Fz") as %Hc.
    iDestruct (bytes_frz_union_split_exact _ i tyi with "Fz") as
      (b1 b2 fp) "(? & ? & ? & _)"; [done..|]. iExists b1, b2, fp. by iFrame.
  Qed.

  (** Folding the frozen bytes of a field (which may hold cells) and a rest into the frozen
      bytes of a union whose only valid entry is the field. *)
  Lemma bytes_frz_union_fold_exact {UL 𝔄l} (ty: type (unionₛ UL 𝔄l)) i (tyi: type (𝔄l !!ₗ i))
      y l b1 b2 fp :
    union_rest_at UL 𝔄l i l b1 b2 ∗ bytes_frz tyi (l +ₗ union_offset UL 𝔄l i) y fp ⊢
      bytes_frz ty l
        (union_fchunks UL 𝔄l ((inr <$> b1) ++ fp ++ (inr <$> b2)), ponly i (Some y))
        ((inr <$> b1) ++ fp ++ (inr <$> b2)).
  Proof.
    iIntros "[(B1 & B2 & [%H1 %H2] & %Hal) [_ (%R & %fvy & Hfb & ((%Hl & %fvy' & %Hfy' & %Hrep) & %HR & %Hfy) & C)]]".
    rewrite -ty_fval_eq in Hfy Hfy'. rewrite Hfy in Hfy'. injection Hfy' as <-.
    rewrite -ty_mty_eq in Hrep. rewrite ty_bsize_eq in Hl.
    destruct (union_frepr_ponly R UL 𝔄l i y fvy b1 fp b2 H1 Hl H2 Hfy Hrep) as (ces & Hfv & Hrep' & Hces).
    rewrite /bytes_frz. iSplit; [by rewrite ty_align_eq|]. iExists R, _. rewrite -ty_mty_eq.
    iSplitL "B1 B2 Hfb".
    { rewrite !gfbytes_app !length_fmap !gfbytes_bytes H1 shift_thin_ptr_assoc_nat Hl. iFrame. }
    iSplit.
    { iPureIntro. split_and!; [|done|by rewrite -ty_fval_eq].
      split; [rewrite ty_bsize_eq syn_bsize_union !length_app !length_fmap Hl; lia|].
      exists (FVUnion (union_fchunks UL 𝔄l ((inr <$> b1) ++ fp ++ (inr <$> b2))) ces). rewrite -ty_fval_eq -ty_mty_eq. by split. }
    rewrite -ty_mty_eq syn_mty_union gcells_union. destruct Hces as [[_ ->]|[_ ->]]; [done|].
    rewrite /= union_fields_lookup. by iFrame.
  Qed.

  (** ** Structs with a slice tail *)

  Lemma bytes_frz_meta_eq {𝔄 𝔅} (ty: type 𝔄) (ty': type 𝔅) l x x' fbs :
    syn_meta 𝔄 = syn_meta 𝔅 → syn_fval x = syn_fval x' →
    bytes_frz ty l x fbs ⊣⊢ bytes_frz ty' l x' fbs.
  Proof.
    intros Hm Hf. apply bytes_frz_iff.
    - by rewrite /ty_align -!ty_mty_eq /syn_mty Hm.
    - intros R. by rewrite /ty_fbytes /ty_bsize -!ty_mty_eq -!ty_fval_eq /syn_mty Hm Hf.
    - intros R fv fv' _. rewrite -!ty_fval_eq -!ty_mty_eq Hf /syn_mty Hm. by intros -> [= ->].
  Qed.

  Lemma bytes_frz_tstruct_sized {𝔄l 𝔗} `{!Sized 𝔗} L (tyl: typel 𝔄l) (tyt: type 𝔗) l x fbs :
    bytes_frz (tstruct_ty L (tyl h++ +[tyt])) l x fbs ⊣⊢
      bytes_frz (struct_ty (tail_sized_layout (tstruct_lay L 𝔄l) (syn_mty 𝔗)) (tyl h++ +[tyt]))
        l x fbs.
  Proof.
    apply bytes_frz_meta_eq; [by apply syn_meta_tstruct_sized_eq|].
    cbn [syn_fval]. rewrite (syn_pmeta_sized (𝔄:=tstructₛ L (𝔄l ++ [𝔗])) x) //.
    by rewrite syn_sized_tstruct.
  Qed.

  Lemma fields_bytes_frz_app {𝔄lb 𝔄la} l offsets (tb: typel 𝔄lb) (ta: typel 𝔄la) xs fbss :
    fields_bytes_frz l offsets (tb h++ ta) xs fbss ⊣⊢
      fields_bytes_frz l (take (length 𝔄lb) offsets) tb (psepl xs) (take (length 𝔄lb) fbss) ∗
      fields_bytes_frz l (drop (length 𝔄lb) offsets) ta (psepr xs) (drop (length 𝔄lb) fbss).
  Proof.
    revert offsets fbss. induction tb as [|𝔄 𝔄lb ty tb IH] in xs |- *; intros offsets fbss; simpl.
    - rewrite !drop_0. iSplit; [by iIntros "$"|by iIntros "[_ $]"].
    - destruct offsets as [|o offsets], fbss as [|fb fbss]; simpl;
        [iSplit; [by iIntros "[]"|by iIntros "[[] _]"]..|].
      destruct xs as [x xs]. by rewrite /= IH assoc.
  Qed.

  (** The frozen bytes of a struct with an unsized tail (e.g. of a trait-object kind) whose head
      fields are sized: the bytes of its head fields at their offsets, those of its tail at the
      tail offset of its value-dependent alignment, over the bytes [bs] outside the fields (at
      the offsets [tstruct_goffsets] at the metadata of the value). *)
  Lemma vbytes_frz_tstruct_vtable {𝔄l 𝔗} `{!TCForall Sized 𝔄l} L (tyl: typel 𝔄l) (ty: type 𝔗)
      l (x: ~~(tstructₛ L (𝔄l ++ [𝔗]))) fbs :
    vbytes_frz (tstruct_ty L (tyl h++ +[ty])) l x fbs ⊢
      ∃ fbss fbt bs,
        ⌜fbs = fill_fields (zip (tstruct_goffsets L (𝔄l ++ [𝔗]) (syn_pmeta x)) (fbss ++ [fbt]))
          (inr <$> bs)⌝ ∗
        fields_bytes_frz l (tstruct_lay L 𝔄l).(sl_offsets) tyl (psepl x) fbss ∗
        vbytes_frz ty (l +ₗ tstruct_toffset L 𝔄l (mty_align (syn_vmty (plast x)))) (plast x) fbt ∗
        struct_vpad_at L true (𝔄l ++ [𝔗]) (syn_pmeta x) l bs.
  Proof.
    set Hh := tstruct_lay L 𝔄l. set vtable := syn_vmty (plast x).
    set ot := hl_tail_offset Hh (mty_align vtable).
    have Hlh : length Hh.(sl_offsets) = length 𝔄l := length_tstruct_offsets L 𝔄l.
    have Hvm : syn_vmty x = MTuple (zip (Hh.(sl_offsets) ++ [ot]) ((syn_mty <$> 𝔄l) ++ [vtable]))
      (tail_sized_layout Hh vtable).(sl_size) (tail_sized_layout Hh vtable).(sl_align).
    { by rewrite syn_vmty_tstruct /sl_mty. }
    have Hwf := syn_vmty_wf x. rewrite Hvm in Hwf.
    have Hgo : tstruct_goffsets L (𝔄l ++ [𝔗]) (syn_pmeta x) = Hh.(sl_offsets) ++ [ot].
    { by rewrite tstruct_goffsets_snoc (syn_pmeta_tstruct x) tail_align_vmty. }
    rewrite /vbytes_frz /ty_vfbytes -!ty_vmty_eq -!ty_fval_eq.
    iIntros "[%Hal (%R & %fv & Fb & %H & C)]". destruct H as ([_ (fv' & Hfv' & Hr)] & HR & Hfv).
    rewrite Hfv in Hfv'. injection Hfv' as <-.
    move: Hfv. rewrite syn_fval_tstruct_eq.
    destruct (mapM id _) as [fvs|] eqn:Hfvs; [|done].
    destruct (syn_fval (plast x)) as [fvt|] eqn:Hfvt; [|done]. intros [= <-].
    rewrite fv_top_tag_tuple in Hr |- *.
    have Hsz : Forall (λ 𝔄, syn_sized 𝔄) 𝔄l by apply (TCForall_Forall _ _).
    rewrite (fields_fval_top (psepl x) fvs Hsz Hfvs) in Hr |- *.
    have Hlf : length fvs = length 𝔄l.
    { apply mapM_Some, Forall2_length in Hfvs. by rewrite -Hfvs length_plist_to_list. }
    iAssert (gcont_c (syn_vmty x) l (FVTuple (fvs ++ [fv_top fvt])) fbs) with "[Fb C]" as "Cg".
    { iExists R. by iFrame. }
    rewrite Hvm gcont_c_tuple //; last first.
    { rewrite length_zip_with !length_app length_fmap /=. lia. }
    iDestruct "Cg" as (fbss0 bs [-> Hlb]) "[Cs Pad]".
    rewrite zip_with_app; last first. { rewrite length_fmap. lia. }
    rewrite zip_with_app; last first. { rewrite length_zip_with length_fmap. lia. }
    iDestruct (big_sepL2_app_inv_l with "Cs") as (fbss fbts ->) "[Ch Ct]".
    iDestruct (big_sepL2_cons_inv_l with "Ct") as (fbt fbn ->) "[Ct Cn]".
    iDestruct (big_sepL2_nil_inv_l with "Cn") as %->.
    destruct (mty_wf_tuple_inv _ _ _ Hwf) as (_ & _ & Hwfs & Hfa).
    have Hfal : Forall (λ p, thin_ptr_aligned (l +ₗ Z.of_nat p.1) (mty_align p.2))
      (zip (Hh.(sl_offsets) ++ [ot]) ((syn_mty <$> 𝔄l) ++ [vtable])).
    { have Hal' : thin_ptr_aligned l (sl_align (tail_sized_layout Hh vtable)) by rewrite Hvm in Hal.
      destruct Hfa as (_ & _ & Hfa). eapply Forall_impl; [exact Hfa|]. intros f [Ho Ha].
      by eapply thin_ptr_aligned_field. }
    rewrite zip_with_app in Hfal; last first. { rewrite length_fmap. lia. }
    apply Forall_app in Hfal as [Hfalh Hfalt].
    have Hat : thin_ptr_aligned (l +ₗ ot) (mty_align vtable).
    { move: Hfalt. cbn. rewrite !Forall_singleton. done. }
    iExists fbss, fbt, bs. iSplit.
    { iPureIntro. rewrite Hgo fmap_app fst_zip //. rewrite length_fmap. lia. }
    iSplitL "Ch".
    { rewrite fields_bytes_frz_gcont_c //. iExists fvs. iSplit.
      { iPureIntro. by rewrite /psepl. }
      iSplit; [done|]. done. }
    iSplitL "Ct".
    { iDestruct "Ct" as (Rt) "(Fbt & [%Hrt %HRt] & Ct)". simpl.
      rewrite /tstruct_toffset -/Hh -/ot -/vtable. iSplit; [done|]. iExists Rt, fvt. iFrame "Fbt Ct".
      iPureIntro. split_and!; [|by exists fvt|done|done].
      rewrite /ty_vsize -ty_vmty_eq. by eapply frepr_length. }
    rewrite /struct_vpad_at.
    change (lm_vmty (syn_meta (gstructₛ L true (𝔄l ++ [𝔗]))) (syn_pmeta x)) with (syn_vmty x).
    rewrite Hvm. cbn [mty_tfields mty_size]. iSplitL "Pad".
    { rewrite -zip_with_app; [iExact "Pad"|rewrite length_fmap; lia]. }
    iPureIntro.
    eapply thin_ptr_aligned_divide; [|exact Hal].
    rewrite /syn_align /syn_mty -lm_align_mty. apply lm_align_divide_vmty.
  Qed.
  (** The padding of a struct with a slice tail, at bytes [bs]. *)
  Lemma struct_vpad_at_tstruct_slice {𝔄l 𝔅} `{!Sized 𝔅} L
      (x: ~~(tstructₛ L (𝔄l ++ [sliceₛ 𝔅]))) pm l bs :
    struct_vpad_at L true (𝔄l ++ [sliceₛ 𝔅]) (syn_pmeta x) l bs ⊣⊢
    struct_vpad_at (tail_sized_layout (tstruct_lay L 𝔄l) (syn_mty (arrayₛ (length (plast x)) 𝔅)))
      false (𝔄l ++ [arrayₛ (length (plast x)) 𝔅]) pm l bs.
  Proof.
    rewrite /struct_vpad_at.
    change (lm_vmty (syn_meta (tstructₛ L (𝔄l ++ [sliceₛ 𝔅]))) (syn_pmeta x)) with (syn_vmty x).
    have Hs : Sized (arrayₛ (length (plast x)) 𝔅) by apply _.
    have Hm : syn_vmty x = syn_mty (structₛ (tail_sized_layout (tstruct_lay L 𝔄l)
        (syn_mty (arrayₛ (length (plast x)) 𝔅))) (𝔄l ++ [arrayₛ (length (plast x)) 𝔅])).
    { rewrite syn_vmty_tstruct_slice /syn_mty syn_meta_tstruct_sized_eq //. }
    have Ha : syn_align (tstructₛ L (𝔄l ++ [sliceₛ 𝔅])) =
      syn_align (structₛ (tail_sized_layout (tstruct_lay L 𝔄l)
        (syn_mty (arrayₛ (length (plast x)) 𝔅))) (𝔄l ++ [arrayₛ (length (plast x)) 𝔅])).
    { rewrite (syn_align_tstruct_inst L 𝔄l 𝔅 (length (plast x))) /syn_align /syn_mty
        syn_meta_tstruct_sized_eq //. }
    rewrite Hm Ha syn_mty_struct. done.
  Qed.

  (** The value-dependent frozen bytes of a struct with a slice tail: those of its head
      fields at their offsets, those of its tail at the tail offset, over the bytes [bs]
      outside the fields (at the offsets [tstruct_goffsets] of [struct_bnode]: the head
      offsets, then the tail offset). *)
  Lemma vbytes_frz_tstruct_slice {𝔄l 𝔅} `{!Sized 𝔅} L (tyl: typel 𝔄l) (ty: type (sliceₛ 𝔅))
      l (x: ~~(tstructₛ L (𝔄l ++ [sliceₛ 𝔅]))) fbs :
    ArrayLen (length (plast x)) →
    vbytes_frz (tstruct_ty L (tyl h++ +[ty])) l x fbs ⊣⊢
      ∃ fbss fbt bs,
        ⌜fbs = fill_fields (zip (tstruct_goffsets L (𝔄l ++ [sliceₛ 𝔅]) PMThin) (fbss ++ [fbt]))
          (inr <$> bs)⌝ ∗
        fields_bytes_frz l (tstruct_lay L 𝔄l).(sl_offsets) tyl (psepl x) fbss ∗
        vbytes_frz ty (l +ₗ tstruct_toffset L 𝔄l (syn_align 𝔅)) (plast x) fbt ∗
        struct_vpad_at L true (𝔄l ++ [sliceₛ 𝔅]) (syn_pmeta x) l bs.
  Proof.
    intros ?. set n := length (plast x).
    rewrite (vbytes_frz_same _ (tstruct_ty L (tyl h++ +[slice_ty base]))).
    rewrite -{1}(tstruct_of_to_inst x) vbytes_frz_tstruct_inst bytes_frz_tstruct_sized.
    rewrite (bytes_frz_struct _ _ (tyl h++ +[array_ty n base])) struct_offsets_tail_sized
      syn_align_array.
    have Hl := length_tstruct_offsets L 𝔄l.
    have Ht : take (length 𝔄l) ((tstruct_lay L 𝔄l).(sl_offsets) ++ [tstruct_toffset L 𝔄l (syn_align 𝔅)]) =
      (tstruct_lay L 𝔄l).(sl_offsets) by rewrite -Hl take_app_length.
    have Hd : drop (length 𝔄l) ((tstruct_lay L 𝔄l).(sl_offsets) ++ [tstruct_toffset L 𝔄l (syn_align 𝔅)]) =
      [tstruct_toffset L 𝔄l (syn_align 𝔅)] by rewrite -Hl drop_app_length.
    have Hg : tstruct_goffsets L (𝔄l ++ [sliceₛ 𝔅]) PMThin =
      (tstruct_lay L 𝔄l).(sl_offsets) ++ [tstruct_toffset L 𝔄l (syn_align 𝔅)].
    { by rewrite tstruct_goffsets_snoc tail_align_nodyn // syn_align_slice. }
    have Ha : ∀ fbt, bytes_frz (array_ty n base) (l +ₗ tstruct_toffset L 𝔄l (syn_align 𝔅))
        (list_to_array (plast x)) fbt ⊣⊢
      vbytes_frz ty (l +ₗ tstruct_toffset L 𝔄l (syn_align 𝔅)) (plast x) fbt.
    { intros fbt. rewrite -vbytes_frz_slice_array array_to_list_to_array.
      apply vbytes_frz_same. }
    have Hpl : psepl (tstruct_to_inst x) = psepl x by rewrite /tstruct_to_inst psepl_psnoc.
    have Hpr : psepr (tstruct_to_inst x) = list_to_array (plast x) -:: -[].
    { by rewrite /tstruct_to_inst /psnoc papp_sepr. }
    rewrite Hg. iSplit.
    - iIntros "(%fbss & %bs & -> & Fs & Pad)".
      rewrite fields_bytes_frz_app Ht Hd Hpl Hpr. iDestruct "Fs" as "[Fs Ft]".
      iDestruct (fields_bytes_frz_length with "Fs") as %Hlh.
      destruct (drop (length 𝔄l) fbss) as [|fbt [|??]] eqn:Hdr;
        [by iDestruct "Ft" as "[]"| |by iDestruct "Ft" as "[_ %]"].
      iDestruct "Ft" as "[Ft _]".
      iExists (take (length 𝔄l) fbss), fbt, bs. rewrite -Hdr take_drop Ha.
      rewrite (struct_vpad_at_tstruct_slice L x _ l bs). iFrame. done.
    - iIntros "(%fbss & %fbt & %bs & -> & Fs & Ft & Pad)".
      rewrite (struct_vpad_at_tstruct_slice L x _ l bs).
      iDestruct (fields_bytes_frz_length with "Fs") as %Hlh.
      iExists (fbss ++ [fbt]), bs. rewrite fields_bytes_frz_app Ht Hd Hpl Hpr.
      rewrite -Hlh take_app_length drop_app_length -Ha. iFrame. iSplit; [done|]. by iFrame.
  Qed.


  (** ** Frozen bytes without their plain bytes ([bytes_frz_g])

      The direction from the parts to the whole of the laws above, without the plain bytes
      (which are owned apart, possibly at a byte backend). *)

  Lemma fbytes_at_g {𝔄} (ty: type 𝔄) l fv fbs :
    fbytes_at ty l fv fbs ⊣⊢ gfbytes l fbs ∗ fbytes_g_at ty l fv fbs.
  Proof.
    rewrite /fbytes_at /fbytes_g_at. setoid_rewrite bytes_frz_g_split. iSplit.
    - iIntros "(%x & % & $ & ?)". iExists x. by iFrame.
    - iIntros "[$ (%x & % & ?)]". iExists x. by iFrame.
  Qed.

  (** Exact contents without their plain bytes. *)
  Definition gcont_g m l fv (fbs: list fbyte) : iProp Σ :=
    ∃ R, ⌜frepr R m fbs fv ∧ reg_wf R⌝ ∗ gcells l m fv.

  Lemma bytes_frz_g_gcont_g_ex {𝔄} (ty: type 𝔄) l x fbs :
    bytes_frz_g ty l x fbs ⊣⊢ ∃ fv, ⌜ty.(ty_fval) x = Some fv⌝ ∗ ⌜thin_ptr_aligned l (ty_align ty)⌝ ∗
      gcont_g (ty_mty ty) l fv fbs.
  Proof.
    rewrite /bytes_frz_g /gcont_g. iSplit.
    - iIntros "[%Hal (%R & %fv & ((_ & %fv' & %Hfv' & %Hrep) & %HR & %Hfv) & C)]".
      rewrite Hfv in Hfv'. injection Hfv' as <-. iExists fv. iSplit; [done|]. iSplit; [done|].
      iExists R. by iFrame.
    - iIntros "(%fv & %Hfv & %Hal & %R & [%Hrep %HR] & C)". iSplit; [done|]. iExists R, fv.
      iFrame. iPureIntro. split_and!; [|done|done].
      split; [rewrite /ty_bsize; by eapply frepr_length|by exists fv].
  Qed.

  (** Separate contents at offsets of [l] have a common registry. *)
  Lemma gconts_g_union l (ps : list ((nat * mty) * FValue)) (fbss : list (list fbyte)) :
    ([∗ list] p; fbs ∈ ps; fbss, gcont_g p.1.2 (l +ₗ Z.of_nat p.1.1) p.2 fbs) ⊢
    ∃ R, ⌜reg_wf R ∧ length fbss = length ps ∧
      ∀ k p fbs, ps !! k = Some p → fbss !! k = Some fbs → frepr R p.1.2 fbs p.2⌝ ∗
      ([∗ list] p ∈ ps, gcells (l +ₗ Z.of_nat p.1.1) p.1.2 p.2).
  Proof.
    revert fbss. induction ps as [|p ps IH]; intros fbss.
    - iIntros "H". iDestruct (big_sepL2_nil_inv_l with "H") as %->.
      iExists ∅. iSplit; [|done]. iPureIntro.
      split_and!; [by intros ???|done|]. intros ???. by rewrite lookup_nil.
    - iIntros "H". iDestruct (big_sepL2_cons_inv_l with "H") as (fbs1 fbss' ->) "[(%R1 & [%H1 %HR1] & C1) Hs]".
      iDestruct (IH with "Hs") as (R2) "([%HR2 [%Hlen %Hreps]] & Cs)".
      iDestruct (gcells_agree_list R1 R2 with "C1 Cs") as %Hd; [done|done|done| |].
      { intros k p' Hk. destruct (lookup_lt_is_Some_2 fbss' k) as [fbs' Hfbs'].
        { rewrite Hlen. by eapply lookup_lt_Some. }
        exists fbs'. by eapply Hreps. }
      destruct (frepr_union_l _ _ _ _ _ H1 HR1 HR2) as (R & H1' & HR & Htr).
      iExists R. rewrite big_sepL_cons. iFrame.
      iPureIntro. split_and!; [done|simpl; lia|].
      intros [|k] p' fbs; simpl; intros Hk Hf; simplify_eq; [done|].
      apply Htr; [by eapply Hreps|]. intros g Hg Hg'. by eapply Hd.
  Qed.

  (** The contents of a tuple from those of its fields, over plain bytes [bs] outside the
      fields. *)
  Lemma gcont_g_tuple_fold l fs sz al fvs fbss bs :
    mty_wf (MTuple fs sz al) → length fvs = length fs → length bs = sz →
    ([∗ list] p; fbsj ∈ zip fs fvs; fbss, gcont_g p.1.2 (l +ₗ Z.of_nat p.1.1) p.2 fbsj) ⊢
      gcont_g (MTuple fs sz al) l (FVTuple fvs) (fill_fields (zip fs.*1 fbss) (inr <$> bs)).
  Proof.
    intros Hwf Hlen Hlbs. destruct (mty_wf_tuple_inv _ _ _ Hwf) as (Hdisj & Hin & Hwfs & _).
    have Hlz : length (zip fs fvs) = length fs by rewrite length_zip_with; lia.
    have Hzip : ∀ j p, zip fs fvs !! j = Some p → fs !! j = Some p.1 ∧ fvs !! j = Some p.2.
    { intros j p (f & fvj & -> & ? & ?)%lookup_zip_with_Some. done. }
    iIntros "Hs". iDestruct (gconts_g_union with "Hs") as (R) "([%HR [%Hlf %Hreps]] & Cs)".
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
    iExists R. iSplit.
    - iPureIntro. split; [|done]. apply frepr_tuple_iff. split_and!; [done|lia| |].
      + intros k f fv Hf Hfv.
        have Hp : zip fs fvs !! k = Some (f, fv) by rewrite lookup_zip_with Hf /= Hfv.
        destruct (lookup_lt_is_Some_2 fbss k) as [fbsk Hfbsk].
        { rewrite Hlf. by eapply lookup_lt_Some. }
        rewrite (Hslice k _ fbsk Hp Hfbsk). by apply (Hreps k (f, fv)).
      + intros i fb Hi Hnf. rewrite Hpadfbs // in Hi.
        destruct (bs !! i); simplify_eq/=. by eexists.
    - by rewrite gcells_tuple_zip.
  Qed.

  (** The frozen bytes [fbss] of the fields of a struct at the offsets [offsets], without their
      plain bytes. *)
  Fixpoint fields_bytes_frz_g {𝔄l} (l: thin_ptr) (offsets: list nat) (tyl: typel 𝔄l) {struct tyl} :
      plist (~~) 𝔄l → list (list fbyte) → iProp Σ :=
    match tyl in hlist _ 𝔄l return plist (~~) 𝔄l → list (list fbyte) → iProp Σ with
    | +[] => λ _ fbss, ⌜fbss = []⌝
    | ty +:: tyl' => λ xs fbss,
        match offsets, fbss with
        | o :: offsets', fb :: fbss' => bytes_frz_g ty (l +ₗ o) (phd xs) fb ∗
            fields_bytes_frz_g l offsets' tyl' (ptl xs) fbss'
        | _, _ => False
        end
    end%I.

  Lemma fields_bytes_frz_g_gcont_g {𝔄l} l offsets (tyl: typel 𝔄l) (xs: plist (~~) 𝔄l) fbss :
    length offsets = length 𝔄l →
    fields_bytes_frz_g l offsets tyl xs fbss ⊢
      ∃ fvs, ⌜mapM id (plist_to_list (pmap (λ _ x, syn_fval x) xs)) = Some fvs⌝ ∗
        [∗ list] p; fb ∈ zip (zip offsets (syn_mty <$> 𝔄l)) fvs; fbss,
          gcont_g p.1.2 (l +ₗ Z.of_nat p.1.1) p.2 fb.
  Proof.
    revert offsets fbss. induction tyl as [|𝔄 𝔄l ty tyl IH]; intros [|o offsets] fbss Hlen;
      simpl in *; try lia.
    - iIntros (->). iExists []. by iSplit.
    - destruct xs as [x xs]. destruct fbss as [|fb fbss]; simpl; [by iIntros "[]"|].
      iIntros "[B H]". iDestruct (IH with "H") as (fvs Hfvs) "Hs"; [lia|].
      rewrite bytes_frz_g_gcont_g_ex. iDestruct "B" as (fv Hfv _) "C".
      rewrite -ty_fval_eq -ty_mty_eq in Hfv |- *.
      iExists (fv :: fvs). rewrite Hfv Hfvs /=. iSplit; [done|]. iFrame.
  Qed.

  Lemma fields_bytes_frz_g_of_gcont_g {𝔄l} l offsets (tyl: typel 𝔄l) (xs: plist (~~) 𝔄l) fvs fbss :
    length offsets = length 𝔄l →
    mapM id (plist_to_list (pmap (λ _ x, syn_fval x) xs)) = Some fvs →
    Forall (λ p, thin_ptr_aligned (l +ₗ Z.of_nat p.1) (mty_align p.2)) (zip offsets (syn_mty <$> 𝔄l)) →
    ([∗ list] p; fb ∈ zip (zip offsets (syn_mty <$> 𝔄l)) fvs; fbss,
      gcont_g p.1.2 (l +ₗ Z.of_nat p.1.1) p.2 fb) ⊢
    fields_bytes_frz_g l offsets tyl xs fbss.
  Proof.
    revert offsets fvs fbss. induction tyl as [|𝔄 𝔄l ty tyl IH]; intros [|o offsets] fvs fbss Hlen Hfvs Hal;
      simpl in *; try lia.
    - injection Hfvs as <-. iIntros "H". by iDestruct (big_sepL2_nil_inv_l with "H") as %->.
    - destruct xs as [x xs]. apply Forall_cons in Hal as [Hal0 Hal].
      destruct (syn_fval x) as [fv|] eqn:Hfv; [|done]. simpl in Hfvs.
      destruct (mapM id _) as [fvs'|] eqn:Hfvs'; [|done]. injection Hfvs as <-.
      iIntros "H". iDestruct (big_sepL2_cons_inv_l with "H") as (fb fbss' ->) "[C Hs]".
      iSplitL "C".
      + rewrite bytes_frz_g_gcont_g_ex. iExists fv.
        rewrite /ty_align -ty_fval_eq -ty_mty_eq. by iFrame.
      + iApply (IH with "Hs"); [lia|done|done].
  Qed.

  Lemma fields_bytes_frz_g_lengths {𝔄l} l offsets (tyl: typel 𝔄l) xs fbss :
    fields_bytes_frz_g l offsets tyl xs fbss -∗ ⌜Forall2 (λ 𝔄 fbs, length fbs = syn_bsize 𝔄) 𝔄l fbss⌝.
  Proof.
    revert offsets fbss. induction tyl as [|𝔄 𝔄l ty tyl IH]; intros [|o offsets] [|fb fbss]; simpl;
      [by iIntros (?)|by iIntros (?)|by iIntros (?)|by iIntros (?)|by iIntros "[]"|by iIntros "[]"
      |by iIntros "[]"|].
    iIntros "[B H]". iDestruct (bytes_frz_g_length with "B") as %Hl.
    iDestruct (IH with "H") as %Hs. iPureIntro. by constructor.
  Qed.

  Lemma gcont_g_top m l fv fb : gcont_g m l fv fb ⊢ gcont_g m l (fv_top fv) fb.
  Proof.
    iIntros "(%R & [%Hr %HR] & C)". have Hnd := frepr_nodyn _ _ _ _ Hr.
    have -> : fv_top fv = fv by destruct fv. iExists R. by iFrame.
  Qed.

  Lemma gcont_g_struct_top L 𝔄l (xs: ~~(structₛ L 𝔄l)) fvs l fb :
    mapM id (plist_to_list (pmap (λ _ x, syn_fval x) xs)) = Some fvs →
    gcont_g (MTuple (struct_fields L 𝔄l) (struct_size L 𝔄l) (struct_lay L (syn_mty <$> 𝔄l)).(sl_align))
      l (FVTuple (fv_top <$> fvs)) fb ⊢
    ⌜fv_top <$> fvs = fvs⌝ ∗
    gcont_g (MTuple (struct_fields L 𝔄l) (struct_size L 𝔄l) (struct_lay L (syn_mty <$> 𝔄l)).(sl_align))
      l (FVTuple (fv_top <$> fvs)) fb.
  Proof.
    iIntros (Hm) "(%R & [%Hr %HR] & C)". iSplit.
    { iPureIntro. eapply frepr_struct_top; [done|done|]. by rewrite syn_mty_struct. }
    iExists R. by iFrame.
  Qed.

  (** Represented fields have untagged fancy values. *)
  Lemma fields_bytes_frz_top {𝔄l} l offsets (tyl: typel 𝔄l) xs fbss (fvs: list FValue) :
    mapM id (plist_to_list (pmap (λ _ x, syn_fval x) xs)) = Some fvs →
    fields_bytes_frz l offsets tyl xs fbss ⊢ ⌜fv_top <$> fvs = fvs⌝ ∗ fields_bytes_frz l offsets tyl xs fbss.
  Proof.
    revert offsets fvs fbss. induction tyl as [|𝔄 𝔄l ty tyl IH]; intros offsets fvs fbss Hfvs; simpl in *.
    - injection Hfvs as <-. by iIntros "$".
    - destruct xs as [x xs]. simpl in Hfvs.
      destruct (syn_fval x) as [fv|] eqn:Hfv; [|done]. simpl in Hfvs.
      destruct (mapM id _) as [fvs'|] eqn:Hfvs'; [|done]. injection Hfvs as <-.
      destruct offsets as [|o offsets], fbss as [|fb fbss]; try (by iIntros "[]").
      iIntros "[B H]". iDestruct (IH with "H") as "[%Ht H]"; [done|]. iFrame "H".
      rewrite bytes_frz_gcont_c_ex. iDestruct "B" as (fv0 Hfv0 Hal) "C".
      rewrite -ty_fval_eq Hfv in Hfv0. injection Hfv0 as <-.
      iDestruct "C" as (R) "(Hfb & [%Hr %HR] & C)". iSplit.
      { iPureIntro. rewrite fmap_cons Ht. f_equal. have := frepr_nodyn _ _ _ _ Hr. by destruct fv. }
      iExists fv. rewrite -ty_fval_eq. iSplit; [done|]. iSplit; [done|]. iExists R. by iFrame.
  Qed.

  Lemma fields_bytes_frz_g_top {𝔄l} l offsets (tyl: typel 𝔄l) xs fbss (fvs: list FValue) :
    mapM id (plist_to_list (pmap (λ _ x, syn_fval x) xs)) = Some fvs →
    fields_bytes_frz_g l offsets tyl xs fbss ⊢ ⌜fv_top <$> fvs = fvs⌝ ∗ fields_bytes_frz_g l offsets tyl xs fbss.
  Proof.
    revert offsets fvs fbss. induction tyl as [|𝔄 𝔄l ty tyl IH]; intros offsets fvs fbss Hfvs; simpl in *.
    - injection Hfvs as <-. by iIntros "$".
    - destruct xs as [x xs]. simpl in Hfvs.
      destruct (syn_fval x) as [fv|] eqn:Hfv; [|done]. simpl in Hfvs.
      destruct (mapM id _) as [fvs'|] eqn:Hfvs'; [|done]. injection Hfvs as <-.
      destruct offsets as [|o offsets], fbss as [|fb fbss]; try (by iIntros "[]").
      iIntros "[B H]". iDestruct (IH with "H") as "[%Ht H]"; [done|]. iFrame "H".
      rewrite bytes_frz_g_gcont_g_ex. iDestruct "B" as (fv0 Hfv0 Hal) "C".
      rewrite -ty_fval_eq Hfv in Hfv0. injection Hfv0 as <-.
      iDestruct "C" as (R) "[[%Hr %HR] C]". iSplit.
      { iPureIntro. rewrite fmap_cons Ht. f_equal. have := frepr_nodyn _ _ _ _ Hr. by destruct fv. }
      iExists fv. rewrite -ty_fval_eq. iSplit; [done|]. iSplit; [done|]. iExists R. by iFrame.
  Qed.

  (** A struct from its fields, over the plain bytes [bs] of its padding. *)
  Lemma bytes_frz_g_struct {𝔄l} L (ty: type (structₛ L 𝔄l)) (tyl: typel 𝔄l) l xs fbss bs :
    length bs = struct_size L 𝔄l → thin_ptr_aligned l (syn_align (structₛ L 𝔄l)) →
    fields_bytes_frz_g l (struct_offsets L 𝔄l) tyl xs fbss ⊢
      bytes_frz_g ty l xs (fill_fields (zip (struct_offsets L 𝔄l) fbss) (inr <$> bs)).
  Proof.
    intros Hlbs Hal. rewrite bytes_frz_g_gcont_g_ex ty_align_eq -!ty_fval_eq -!ty_mty_eq syn_mty_struct.
    change (syn_fval (𝔄:=structₛ L 𝔄l) xs) with
      ((λ fvs, FVTuple (fv_top <$> fvs)) <$> mapM id (plist_to_list (pmap (λ _ x0, syn_fval x0) xs))).
    have Hwf := syn_mty_wf (structₛ L 𝔄l). rewrite syn_mty_struct in Hwf.
    have Hlf : length (struct_fields L 𝔄l) = length 𝔄l.
    { rewrite /struct_fields length_zip_with length_fmap length_struct_offsets. lia. }
    have Hfst : (struct_fields L 𝔄l).*1 = struct_offsets L 𝔄l.
    { rewrite /struct_fields fst_zip // length_fmap length_struct_offsets. lia. }
    iIntros "Fs". iDestruct (fields_bytes_frz_g_gcont_g with "Fs") as (fvs Hfvs) "Cs";
      [apply length_struct_offsets|].
    iAssert ([∗ list] p; fb ∈ zip (zip (struct_offsets L 𝔄l) (syn_mty <$> 𝔄l)) (fv_top <$> fvs); fbss,
      gcont_g p.1.2 (l +ₗ Z.of_nat p.1.1) p.2 fb)%I with "[Cs]" as "Cs".
    { rewrite big_sepL2_zip_fmap_r. iApply (big_sepL2_mono with "Cs"). iIntros (k p fb _ _) "C".
      by iApply gcont_g_top. }
    iExists (FVTuple (fv_top <$> fvs)). rewrite Hfvs. iSplit; [done|]. iSplit; [done|].
    have Hlfv : length (fv_top <$> fvs) = length (struct_fields L 𝔄l).
    { rewrite length_fmap Hlf. apply mapM_Some, Forall2_length in Hfvs.
      by rewrite -Hfvs length_plist_to_list. }
    iDestruct (gcont_g_tuple_fold with "Cs") as "H"; [done|done|done|]. by rewrite Hfst.
  Qed.

  (** The contents of a tuple at the slices of its fields, and its plain bytes outside them. *)
  Lemma gcont_g_tuple_split l fs sz al fvs fbs :
    gcont_g (MTuple fs sz al) l (FVTuple fvs) fbs ⊢
      ⌜length fbs = sz ∧ length fvs = length fs ∧
        ∀ i fb, fbs !! i = Some fb → ¬ in_field fs i → is_plain fb⌝ ∗
      [∗ list] p ∈ zip fs fvs,
        gcont_g p.1.2 (l +ₗ Z.of_nat p.1.1) p.2 (list_slice p.1.1 (mty_size p.1.2) fbs).
  Proof.
    iIntros "(%R & [%Hrep %HR] & C)". apply frepr_tuple_iff in Hrep as (Hl & Hlf & Hfs & Hp).
    rewrite gcells_tuple_zip //. iSplit; [done|].
    iApply (big_sepL_mono with "C"). iIntros (k p Hk) "C".
    apply lookup_zip_with_Some in Hk as (f & fv & -> & Hf & Hfv).
    iExists R. iFrame "C". iPureIntro. split; [by eapply Hfs|done].
  Qed.

  (** A struct at its fields, over the plain bytes [bs] of its padding. *)
  Lemma bytes_frz_g_struct_split {𝔄l} L (ty: type (structₛ L 𝔄l)) (tyl: typel 𝔄l) l xs fbs :
    bytes_frz_g ty l xs fbs ⊢
      ∃ fbss bs, ⌜fbs = fill_fields (zip (struct_offsets L 𝔄l) fbss) (inr <$> bs) ∧
        length bs = struct_size L 𝔄l ∧ thin_ptr_aligned l (syn_align (structₛ L 𝔄l))⌝ ∗
        fields_bytes_frz_g l (struct_offsets L 𝔄l) tyl xs fbss.
  Proof.
    rewrite bytes_frz_g_gcont_g_ex ty_align_eq -!ty_fval_eq -!ty_mty_eq syn_mty_struct.
    change (syn_fval (𝔄:=structₛ L 𝔄l) xs) with
      ((λ fvs, FVTuple (fv_top <$> fvs)) <$> mapM id (plist_to_list (pmap (λ _ x0, syn_fval x0) xs))).
    have Hwf := syn_mty_wf (structₛ L 𝔄l). rewrite syn_mty_struct in Hwf.
    destruct (mty_wf_tuple_inv _ _ _ Hwf) as (Hdisj & Hin & _ & _).
    have Hfal : ∀ l, thin_ptr_aligned l (syn_align (structₛ L 𝔄l)) →
      Forall (λ p, thin_ptr_aligned (l +ₗ Z.of_nat p.1) (mty_align p.2)) (struct_fields L 𝔄l).
    { intros l0 Hal. have Hwf' := Hwf.
      apply mty_wf_tuple_inv in Hwf' as (_ & _ & _ & _ & _ & Hfa).
      eapply Forall_impl; [exact Hfa|]. intros f [Ho Ha]. by eapply thin_ptr_aligned_field. }
    have Hlf : length (struct_fields L 𝔄l) = length 𝔄l.
    { rewrite /struct_fields length_zip_with length_fmap length_struct_offsets. lia. }
    have Hfst : (struct_fields L 𝔄l).*1 = struct_offsets L 𝔄l.
    { rewrite /struct_fields fst_zip // length_fmap length_struct_offsets. lia. }
    iIntros "(%fv & %Hfv & %Hal & C)". apply fmap_Some in Hfv as (fvs & Hfvs & ->).
    iDestruct (gcont_g_struct_top with "C") as "[%Htop C]"; [done|]. iRevert "C".
    rewrite Htop. iIntros "C".
    iDestruct (gcont_g_tuple_split with "C") as ([Hl [Hlfv Hp]]) "Cs".
    set fs := struct_fields L 𝔄l.
    set sl := λ f: nat * mty, list_slice f.1 (mty_size f.2) fbs.
    have Hsl : (λ p: (nat * mty) * FValue, sl p.1) <$> zip fs fvs = sl <$> fs.
    { rewrite (list_fmap_compose fst sl) fst_zip // Hlfv //. }
    iExists (sl <$> fs), (fb_erase <$> fbs). iSplit.
    { iPureIntro. split_and!; [|by rewrite length_fmap|done].
      rewrite -Hfst. symmetry. apply fill_fields_slices; [done|by rewrite Hl|by rewrite !length_fmap|].
      intros i Hi. rewrite !list_lookup_fmap. destruct (fbs !! i) as [fb|] eqn:Hfb; [|done].
      destruct (Hp i fb Hfb Hi) as [b ->]. done. }
    iApply (fields_bytes_frz_g_of_gcont_g with "[Cs]"); [apply length_struct_offsets|done|by apply Hfal|].
    rewrite -/fs -Hsl big_sepL2_fmap_r. by iApply big_sepL_sepL2_diag.
  Qed.

  (** An enum at a variant from its payload, over the plain bytes [b1], [b2] before and after
      it. *)
  Lemma bytes_frz_g_sum {EL 𝔄l} (ty: type (enumₛ EL 𝔄l)) i (tyi: type (𝔄l !!ₗ i)) y l b1 b2 fp :
    enum_rest_ok EL 𝔄l i b1 b2 → thin_ptr_aligned l (syn_align (enumₛ EL 𝔄l)) →
    bytes_frz_g tyi (l +ₗ enum_offset EL 𝔄l i) y fp ⊢
      bytes_frz_g ty l (pinj i y) ((inr <$> b1) ++ fp ++ (inr <$> b2)).
  Proof.
    intros Hr Hal. iIntros "[_ (%R & %fv' & (%Hp & %HR & %Hfv') & C)]".
    rewrite ty_fbytes_syn in Hp.
    have [fv Hfv] : is_Some (ty.(ty_fval) (pinj i y)).
    { rewrite -!ty_fval_eq syn_fval_pinj. rewrite -!ty_fval_eq in Hfv'. rewrite Hfv'. by eexists. }
    have Hc : ∀ l0, gcells l0 (ty_mty ty) fv ⊣⊢ gcells (l0 +ₗ enum_offset EL 𝔄l i) (ty_mty tyi) fv'.
    { intros l0. move: Hfv. rewrite -!ty_fval_eq -!ty_mty_eq syn_fval_pinj.
      rewrite -ty_fval_eq in Hfv'. rewrite Hfv'. intros [= <-].
      destruct (enum_vars_lookup EL 𝔄l i) as [tg Hv].
      rewrite syn_mty_enum gcells_enum Nat2Z.id Hv. done. }
    iSplit; [by rewrite ty_align_eq|]. iExists R, fv. rewrite Hc. iFrame "C".
    iPureIntro. split_and!; [|done|done].
    rewrite ty_fbytes_syn syn_fbytes_enum. by exists b1, fp, b2.
  Qed.

  (** The bytes of a tuple in memory or at a backend, from those of its fields and of its
      padding. *)
  Lemma bkfbytes_x_tuple_fold bk l (fs: list (nat * mty)) sz al (fbss: list (list fbyte))
      (bs: list abyte) :
    mty_wf (MTuple fs sz al) → length bs = sz →
    Forall2 (λ (f: nat * mty) (fb: list fbyte), length fb = mty_size f.2) fs fbss →
    ([∗ list] f; fb ∈ fs; fbss, bkfbytes_x bk (l +ₗ Z.of_nat f.1) fb) ∗
    ([∗ list] i ↦ b ∈ bs, if decide (in_field fs i) then emp else bkfbx bk (l +ₗ i) (inr b)) ⊢
    bkfbytes_x bk l (fill_fields (zip fs.*1 fbss) (inr <$> bs)).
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
    iIntros "[Fs Pad]". rewrite /bkfbytes_x (big_sepL_fields (λ i fb, bkfbx bk (l +ₗ i) fb) fbs fs) //;
      [|by rewrite Hlfbs].
    iSplitL "Fs".
    - iDestruct (big_sepL2_mono _ (λ _ f _, [∗ list] j ↦ x ∈ list_slice f.1 (mty_size f.2) fbs,
        bkfbx bk (l +ₗ (f.1 + j)%nat) x)%I with "Fs") as "Fs".
      { intros k f fbsj Hf Hfb. rewrite (Hslice k f fbsj Hf Hfb).
        apply big_sepL_mono=> j x _. by rewrite shift_thin_ptr_assoc_nat. }
      rewrite big_sepL2_const_sepL_l. by iDestruct "Fs" as "[_ $]".
    - iApply (big_sepL_same_length _ _ fbs bs with "Pad"); [by rewrite Hlfbs|].
      intros i fb b Hfb Hb. case_decide as Hi; [done|].
      rewrite Hpadfbs // Hb in Hfb. by injection Hfb as <-.
  Qed.

  (** The frozen bytes of the elements of an array at the stride of the element type,
      without their plain bytes. *)
  Lemma fields_array_bytes_frz_g {𝔄} (ty: type 𝔄) n k (xs: plist (~~) (replicate n 𝔄)) l fbss :
    fields_bytes_frz_g l ((λ i, i * syn_bsize 𝔄)%nat <$> seq k n) (hreplicate n ty) xs fbss ⊣⊢
    [∗ list] j ↦ x; fb ∈ array_to_list xs; fbss,
      bytes_frz_g ty (l +ₗ ((k + j) * syn_bsize 𝔄)%nat) x fb.
  Proof.
    revert k fbss. induction n as [|n IH]; intros k fbss; simpl.
    - destruct fbss; simpl; iSplit; by iIntros.
    - destruct xs as [x xs]. rewrite array_to_list_parray parray_to_list_cons -array_to_list_parray.
      destruct fbss as [|fb fbss]; simpl; [done|].
      rewrite Nat.add_0_r. setoid_rewrite Nat.add_succ_r. by rewrite -(IH xs (S k)).
  Qed.

  (** An array from its elements (its padding is empty). *)
  Lemma bytes_frz_g_array_elems {𝔄} n `{!ArrayLen n} (ty: type 𝔄) (y: ~~(arrayₛ n 𝔄)) l fbss :
    thin_ptr_aligned l (syn_align (structₛ (array_lay n 𝔄) (replicate n 𝔄))) →
    ([∗ list] j ↦ x; fb ∈ array_to_list y; fbss, bytes_frz_g ty (l +ₗ (j * syn_bsize 𝔄)%nat) x fb) ⊢
    bytes_frz_g (array_ty n ty) l y (concat fbss).
  Proof.
    iIntros (Hal) "Bs".
    iAssert ⌜length fbss = n ∧ Forall (λ fb, length fb = syn_bsize 𝔄) fbss⌝%I as %[Hl Hf].
    { iDestruct (big_sepL2_length with "Bs") as %Hl.
      rewrite length_array_to_list in Hl. iSplit; [done|].
      rewrite Forall_lookup. iIntros (j fb Hj).
      destruct (lookup_lt_is_Some_2 (array_to_list y) j) as [x Hx].
      { rewrite length_array_to_list Hl. by eapply lookup_lt_Some. }
      iDestruct (big_sepL2_lookup with "Bs") as "B"; [done|done|].
      iApply (bytes_frz_g_length with "B"). }
    set bs := replicate (struct_size (array_lay n 𝔄) (replicate n 𝔄)) (inhabitant: abyte).
    have Hlbs : length bs = struct_size (array_lay n 𝔄) (replicate n 𝔄) by rewrite length_replicate.
    have Hfill : fill_fields (zip (struct_offsets (array_lay n 𝔄) (replicate n 𝔄)) fbss) (inr <$> bs)
      = concat fbss.
    { rewrite struct_offsets_array /array_offsets -Hl fill_fields_stride //.
      rewrite length_fmap Hlbs struct_size_array Hl. lia. }
    rewrite -Hfill /array_ty. iApply (bytes_frz_g_struct _ _ (hreplicate n ty) with "[Bs]"); [done|done|].
    rewrite struct_offsets_array /array_offsets (fields_array_bytes_frz_g ty n 0). done.
  Qed.

  (** An array at its elements. *)
  Lemma bytes_frz_g_array_split {𝔄} n `{!ArrayLen n} (ty: type 𝔄) (y: ~~(arrayₛ n 𝔄)) l fbs :
    bytes_frz_g (array_ty n ty) l y fbs ⊢
      ∃ fbss, ⌜fbs = concat fbss⌝ ∗
        [∗ list] j ↦ x; fb ∈ array_to_list y; fbss,
          bytes_frz_g ty (l +ₗ (j * syn_bsize 𝔄)%nat) x fb.
  Proof.
    rewrite /array_ty (bytes_frz_g_struct_split (array_lay n 𝔄) _ (hreplicate n ty))
      struct_offsets_array /array_offsets.
    iIntros "(%fbss & %bs & (-> & %Hlb & _) & Fs)".
    iDestruct (fields_bytes_frz_g_lengths with "Fs") as %Hfl.
    rewrite (fields_array_bytes_frz_g ty n 0).
    have Hn : length fbss = n by rewrite -(length_replicate n 𝔄); symmetry; eapply Forall2_length.
    have Hf : Forall (λ fb, length fb = syn_bsize 𝔄) fbss.
    { apply Forall_lookup=> j fb Hj. destruct (Forall2_lookup_r _ _ _ _ _ Hfl Hj) as (𝔅 & H𝔅 & ?).
      apply lookup_replicate in H𝔅 as [-> _]. done. }
    iExists fbss. iFrame "Fs". iPureIntro.
    rewrite -Hn fill_fields_stride //. rewrite length_fmap Hlb struct_size_array Hn. lia.
  Qed.

  (** Pointers: their frozen bytes without the plain bytes are the facts of their cell. *)
  Lemma bytes_frz_g_uniq_bor_gen {𝔄} (ty: type (uniq_borₛ 𝔄)) l' x ξi d g idx l bs :
    ptr_vbytes l' (syn_pmeta x) bs → thin_ptr_aligned l PTR_ALIGN →
    ⊢ bytes_frz_g ty l (l', x, ξi, d, g, idx) (inr <$> bs).
  Proof.
    intros Hpv Hal.
    have Hb' : ty_bytes ty (l', x, ξi, d, g, idx) bs.
    { by rewrite ty_bytes_syn syn_bytes_uniq_bor_gen. }
    destruct Hb' as (v & Hv & Hd). rewrite (bytes_frz_g_plain _ _ _ v) // fb_erase_plain.
    iPureIntro. split_and!; [done|by exists v|by rewrite ty_align_uniq_bor].
  Qed.

  Lemma bytes_frz_g_box_gen {𝔄} (ty: type (boxₛ 𝔄)) x l bs :
    ptr_vbytes x.1.1 (syn_pmeta x.2) bs → thin_ptr_aligned l PTR_ALIGN →
    ⊢ bytes_frz_g ty l x (inr <$> bs).
  Proof.
    intros Hpv Hal.
    have Hb' : ty_bytes ty x bs by rewrite ty_bytes_syn syn_bytes_box_gen.
    destruct Hb' as (v & Hv & Hd). rewrite (bytes_frz_g_plain _ _ _ v) // fb_erase_plain.
    iPureIntro. split_and!; [done|by exists v|by rewrite ty_align_box].
  Qed.
End bytes_exact.

(** ** Folding the valid fields of a union into its frozen bytes *)

Lemma ucell_go_is_Some n ovs :
  (∀ j o, ovs !! j = Some (Some o) → is_Some o) → is_Some (ucell_go n ovs).
Proof.
  revert n. induction ovs as [|o ovs IH]; intros n Ho; [by eexists|]. simpl.
  have IH' : is_Some (ucell_go (S n) ovs) by apply IH; intros j o' Hj; apply (Ho (S j)).
  destruct o as [[fv|]|]; [|by destruct (Ho 0%nat None eq_refl)|done].
  case_decide; [done|]. destruct IH' as [? ->]. by eexists.
Qed.

Lemma omap_Forall2_is_Some {A B} (g : A → option B) xs :
  (∀ x, x ∈ xs → is_Some (g x)) → Forall2 (λ x y, g x = Some y) xs (omap g xs).
Proof.
  induction xs as [|x xs IH]; intros H; [constructor|].
  destruct (H x (elem_of_list_here _ _)) as [y Hy].
  change (omap g (x :: xs)) with (match g x with Some y => y :: omap g xs | None => omap g xs end).
  rewrite Hy. constructor; [done|]. apply IH. intros x' Hx'. apply H. by apply elem_of_list_further.
Qed.

(** Folding the fields of a union: bytes [fbs] that represent each valid entry [ys] at its
    field and are plain outside the valid fields, where the valid fields that may embed cells
    are apart from the other valid fields, represent the union value of the entries [ys] at the
    chunks of [fbs]; its cell entries are valid entries. *)
Lemma union_frepr_fold R UL 𝔄l (ys: plist (λ 𝔅, option (~~𝔅)) 𝔄l) fbs :
  length fbs = union_size UL 𝔄l →
  (∀ k fb, fbs !! k = Some fb →
     (∀ j: fin (length 𝔄l), is_Some (ys -!! j) →
        ¬ (union_offset UL 𝔄l j ≤ k < union_offset UL 𝔄l j + syn_bsize (𝔄l !!ₗ j))%nat) → is_plain fb) →
  (∀ i j: fin (length 𝔄l), i ≠ j → is_Some (ys -!! i) → is_Some (ys -!! j) →
     ¬ syn_nocell (𝔄l !!ₗ i) →
     (union_offset UL 𝔄l i + syn_bsize (𝔄l !!ₗ i) ≤ union_offset UL 𝔄l j ∨
      union_offset UL 𝔄l j + syn_bsize (𝔄l !!ₗ j) ≤ union_offset UL 𝔄l i)%nat) →
  (∀ j y, ys -!! j = Some y → ∃ fv, syn_fval y = Some fv ∧
     frepr R (syn_mty (𝔄l !!ₗ j)) (list_slice (union_offset UL 𝔄l j) (syn_bsize (𝔄l !!ₗ j)) fbs) fv) →
  ∃ ces, syn_fval (𝔄:=unionₛ UL 𝔄l) (union_fchunks UL 𝔄l fbs, ys) =
      Some (FVUnion (union_fchunks UL 𝔄l fbs) ces) ∧
    frepr R (syn_mty (unionₛ UL 𝔄l)) fbs (FVUnion (union_fchunks UL 𝔄l fbs) ces) ∧
    NoDup ces.*1 ∧
    ∀ e, e ∈ ces → ∃ j: fin (length 𝔄l), fin_to_nat j = e.1 ∧
      ∃ y, ys -!! j = Some y ∧ syn_fval y = Some e.2.
Proof.
  intros Hlen Hpl Hap Hrep.
  set ms := syn_mty <$> 𝔄l. set L := union_lay UL ms. set F := zip L.(ul_offsets) ms.
  have HL := union_lay_wf UL _ (syn_mty_wf_list 𝔄l). fold ms L in HL.
  destruct HL as (HlenL & Hwf & Hcov).
  have Hwf' := Hwf. apply mty_wf_union_inv in Hwf' as ((Hbd & _ & Hchb) & _ & _).
  set ovs := plist_to_list (pmap (λ X (o : option (~~X)),
    match o with Some y => Some (syn_fval y) | None => None end) ys).
  have Hovs : ∀ j: fin (length 𝔄l), ovs !! fin_to_nat j =
      Some (match ys -!! j with Some y => Some (syn_fval y) | None => None end).
  { intros j. rewrite /ovs (plist_to_list_pmap_lookup
      (λ X (o : option (~~X)), match o with Some y => Some (syn_fval y) | None => None end)). done. }
  have Hlovs : length ovs = length 𝔄l by rewrite /ovs length_plist_to_list.
  have Hovs' : ∀ k oe, ovs !! k = Some oe → ∃ j: fin (length 𝔄l), fin_to_nat j = k ∧
      oe = match ys -!! j with Some y => Some (syn_fval y) | None => None end.
  { intros k oe Hk. have Hk' : (k < length 𝔄l)%nat by rewrite -Hlovs; eapply lookup_lt_Some.
    exists (nat_to_fin Hk'). rewrite fin_to_nat_to_fin. split; [done|].
    move: (Hovs (nat_to_fin Hk')). rewrite fin_to_nat_to_fin Hk. by intros [= ->]. }
  destruct (ucell_go_is_Some 0 ovs) as [ces Hces].
  { intros k o Hk. destruct (Hovs' k _ Hk) as (j & <- & Hj).
    destruct (ys -!! j) as [y|] eqn:Hy; [|done]. injection Hj as ->.
    destruct (Hrep j y Hy) as (fv & -> & _). by eexists. }
  have Hces' := ucell_go_spec _ _ _ Hces. destruct Hces' as (Hce1 & Hce2 & _ & Hnd).
  (* The cell entries. *)
  have Hce : ∀ e, e ∈ ces → ∃ j: fin (length 𝔄l), fin_to_nat j = e.1 ∧
      ∃ y, ys -!! j = Some y ∧ syn_fval y = Some e.2 ∧ fv_cells e.2 ≠ [].
  { intros e (k & Hk)%elem_of_list_lookup. destruct (Hce1 k e Hk) as (_ & Ho & Hc).
    rewrite Nat.sub_0_r in Ho. destruct (Hovs' _ _ Ho) as (j & Hj & Hoe).
    exists j. split; [done|]. destruct (ys -!! j) as [y|]; [|done].
    injection Hoe as Hoe. exists y. split_and!; [done|by rewrite -Hoe|done]. }
  have Hfl : ∀ j: fin (length 𝔄l), F !! fin_to_nat j = Some (union_offset UL 𝔄l j, syn_mty (𝔄l !!ₗ j)).
  { intros j. apply union_fields_lookup. }
  have Hcells : ∀ (j: fin (length 𝔄l)) y fv, ys -!! j = Some y → syn_fval y = Some fv →
      fv_cells fv ≠ [] → ¬ syn_nocell (𝔄l !!ₗ j).
  { intros j y fv _ Hf Hc Hn. by apply Hc, (syn_fval_nocell_cells y). }
  set ufs := omap (λ e, F !! e.1) ces.
  have Hufs : Forall2 (λ e f, F !! e.1 = Some f) ces ufs.
  { apply omap_Forall2_is_Some. intros e He. destruct (Hce e He) as (j & <- & _). rewrite Hfl. by eexists. }
  have Hufs_in : ∀ f, f ∈ ufs → ∃ j: fin (length 𝔄l), f = (union_offset UL 𝔄l j, syn_mty (𝔄l !!ₗ j)) ∧
      ∃ y fv, ys -!! j = Some y ∧ syn_fval y = Some fv ∧ fv_cells fv ≠ [] ∧ (fin_to_nat j, fv) ∈ ces.
  { intros f (k & Hk)%elem_of_list_lookup.
    destruct (Forall2_lookup_r _ _ _ _ _ Hufs Hk) as (e & He & Hef).
    destruct (Hce e (elem_of_list_lookup_2 _ _ _ He)) as (j & Hj & y & Hy & Hfv & Hc).
    exists j. rewrite -Hj Hfl in Hef. injection Hef as <-. split; [done|].
    exists y, e.2. split_and!; [done..|]. rewrite Hj. destruct e. by eapply elem_of_list_lookup_2. }
  (* The bytes are plain outside the fields of the cell entries. *)
  have Hplain : ∀ k fb, fbs !! k = Some fb → ¬ in_field ufs k → is_plain fb.
  { intros k fb Hk Hnin.
    destruct (decide (Exists (λ j: fin (length 𝔄l), is_Some (ys -!! j) ∧
      (union_offset UL 𝔄l j ≤ k < union_offset UL 𝔄l j + syn_bsize (𝔄l !!ₗ j))%nat) (finite.fin_enum (length 𝔄l))))
      as [(j & _ & [y Hy] & Hin)%Exists_exists|Hno]; last first.
    { apply (Hpl k fb Hk). intros j Hs Hin. apply Hno, Exists_exists. exists j.
      split; [change (finite.fin_enum (length 𝔄l)) with (finite.enum (fin (length 𝔄l))); apply finite.elem_of_enum|done]. }
    destruct (Hrep j y Hy) as (fv & Hfv & Hr).
    destruct (decide (fv_cells fv = [])) as [Hnc|Hc].
    - have Hk' : list_slice (union_offset UL 𝔄l j) (syn_bsize (𝔄l !!ₗ j)) fbs !! (k - union_offset UL 𝔄l j)%nat = Some fb.
      { rewrite lookup_list_slice decide_True; [|lia].
        by rewrite (_ : (union_offset UL 𝔄l j + (k - union_offset UL 𝔄l j) = k)%nat); [|lia]. }
      exact (frepr_plain_of_nocells _ _ _ _ Hr Hnc fb (elem_of_list_lookup_2 _ _ _ Hk')).
    - exfalso. apply Hnin. exists (union_offset UL 𝔄l j, syn_mty (𝔄l !!ₗ j)). split; [|done].
      have He := Hce2 (fin_to_nat j) fv. rewrite Hovs Hy Hfv in He.
      specialize (He eq_refl Hc). rewrite Nat.add_0_l in He.
      apply elem_of_list_lookup in He as [p Hp].
      destruct (Forall2_lookup_l _ _ _ _ _ Hufs Hp) as (f & Hf & Hef). rewrite /= Hfl in Hef.
      injection Hef as <-. by eapply elem_of_list_lookup_2. }
  have Hfdisj : fields_disjoint ufs.
  { intros a b o1 m1 o2 m2 Hab Ha Hb.
    destruct (Forall2_lookup_r _ _ _ _ _ Hufs Ha) as (ea & Hea & Hfa).
    destruct (Forall2_lookup_r _ _ _ _ _ Hufs Hb) as (eb & Heb & Hfb).
    destruct (Hce ea (elem_of_list_lookup_2 _ _ _ Hea)) as (i & Hi & yi & Hyi & Hfi & Hci).
    destruct (Hce eb (elem_of_list_lookup_2 _ _ _ Heb)) as (j & Hj & yj & Hyj & Hfj & Hcj).
    rewrite -Hi Hfl in Hfa. rewrite -Hj Hfl in Hfb. injection Hfa as <- <-. injection Hfb as <- <-.
    have Hij : i ≠ j.
    { intros ->. apply Hab. apply (NoDup_lookup _ _ _ (fin_to_nat j) Hnd);
        rewrite list_lookup_fmap ?Hea ?Heb /=; by f_equal. }
    destruct (Hap i j Hij (mk_is_Some _ _ Hyi) (mk_is_Some _ _ Hyj) (Hcells i yi _ Hyi Hfi Hci));
      [left|right]; rewrite /syn_bsize in H; lia. }
  set cs := union_fchunks UL 𝔄l fbs.
  have Hok : union_fok UL ms cs ovs ces.
  { rewrite /union_fok -/L -/F. fold ufs.
    apply andb_True; split; [apply andb_True; split; [apply andb_True; split|]|].
    - apply bool_decide_pack. rewrite /cs /union_fchunks /union_chs /fchunks -/ms -/L.
      apply Forall2_fmap_l, Forall_Forall2_diag, Forall_lookup.
      intros k [o n] Hk. have := Forall_lookup_1 _ _ _ _ Hchb Hk. simpl.
      rewrite /list_slice length_take length_drop. rewrite /union_size -/ms -/L in Hlen. lia.
    - apply Is_true_true_2, forallb_forall. intros [f oe] Hin.
      apply elem_of_list_In, elem_of_list_lookup in Hin as [k Hk].
      apply lookup_zip_with_Some in Hk as (f' & oe' & [= <- <-] & Hf & Ho).
      destruct (Hovs' k _ Ho) as (j & <- & ->). rewrite Hfl in Hf. injection Hf as <-.
      destruct (ys -!! j) as [y|] eqn:Hy; [|done]. destruct (Hrep j y Hy) as (fv & Hfv & Hr).
      rewrite Hfv /uentry_okb /=.
      destruct (decide (fv_cells fv = [])) as [Hnc|Hc]; [|by rewrite bool_decide_true].
      rewrite bool_decide_false; [|naive_solver]. simpl.
      destruct (fv_nocells_lift _ _ _ _ Hr Hnc) as [v ->].
      destruct (frepr_lift _ _ _ _ Hr) as (bsi & Hbsi & Hd).
      rewrite fv_unlift_lift. apply andb_true_iff. split.
      + apply bool_decide_eq_true. rewrite -Hd. simpl. symmetry.
        have -> : bsi = list_slice (union_offset UL 𝔄l j) (mty_size (syn_mty (𝔄l !!ₗ j))) (fb_erase <$> fbs).
        { rewrite /list_slice -fmap_drop -fmap_take -/(list_slice _ _ fbs).
          rewrite (_: mty_size (syn_mty (𝔄l !!ₗ j)) = syn_bsize (𝔄l !!ₗ j)); [|done].
          rewrite Hbsi fb_erase_plain //. }
        apply (ul_covered_decode L ms j); [done|apply union_lay_offsets_lookup|
          by rewrite list_lookup_fmap llookup_lookup| |].
        * by rewrite length_fmap length_fill_fields length_replicate Hlen.
        * intros k Hk. rewrite /cs /union_fchunks /union_chs fchunks_erase.
          symmetry. apply (encode_union_chunks F _ _ L.(ul_align));
            [done|by rewrite length_fmap|done].
      + apply bool_decide_eq_true. apply Forall_forall. intros f Hf.
        destruct (Hufs_in f Hf) as (i & -> & yi & fvi & Hyi & Hfi & Hci & _).
        have Hij : i ≠ j.
        { intros ->. rewrite Hy in Hyi. injection Hyi as <-. rewrite Hfv in Hfi.
          injection Hfi as <-. by rewrite fv_cells_lift in Hci. }
        destruct (Hap i j Hij (mk_is_Some _ _ Hyi) (mk_is_Some _ _ Hy) (Hcells i yi _ Hyi Hfi Hci));
          simpl; [right|left]; rewrite /syn_bsize in H; lia.
    - apply Is_true_true_2, ulabels_okb_intro. intros k c ch p g Hc Hch Hp.
      rewrite /cs /union_fchunks /union_chs /fchunks -/ms -/L list_lookup_fmap Hch in Hc.
      injection Hc as <-. rewrite lookup_list_slice in Hp. case_decide; [|done].
      destruct (decide (in_field ufs (ch.1 + p))) as [|Hn]; [done|].
      exfalso. by destruct (Hplain _ _ Hp Hn).
    - by apply bool_decide_pack. }
  exists ces. split; [|split; [|split]].
  - cbn [syn_fval fst snd]. fold ovs. change ((λ 𝔄, lm_mty (syn_meta 𝔄)) <$> 𝔄l) with ms.
    rewrite /union_fval /ucell_entries Hces /=. fold cs. by rewrite (Is_true_true_1 _ Hok).
  - rewrite syn_mty_union -/ms -/L. apply (frepr_union _ _ _ _ _ _ _ ufs).
    + rewrite Hlen. done.
    + done.
    + exact Hufs.
    + exact Hfdisj.
    + intros k e f He Hf. destruct (Hce e (elem_of_list_lookup_2 _ _ _ He)) as (i & Hi & _ & _ & _ & Hc).
      split; [done|]. have Hef := Forall2_lookup_lr _ _ _ _ _ _ Hufs He Hf. rewrite /= -Hi Hfl in Hef.
      injection Hef as <-.
      exact (Forall2_lookup_lr _ _ _ _ _ _ Hcov (union_lay_offsets_lookup UL 𝔄l i)
        (proj2 (list_lookup_fmap_Some _ _ _ _) (ex_intro _ _ (conj (llookup_lookup _ _) eq_refl)))).
    + intros k e f He Hf. destruct (Hce e (elem_of_list_lookup_2 _ _ _ He)) as (i & Hi & yi & Hyi & Hfi & _).
      have Hef := Forall2_lookup_lr _ _ _ _ _ _ Hufs He Hf. rewrite /= -Hi Hfl in Hef.
      injection Hef as <-. destruct (Hrep i yi Hyi) as (fv & Hfv & Hr).
      rewrite Hfv in Hfi. injection Hfi as <-. exact Hr.
    + exact Hplain.
  - done.
  - intros e He. destruct (Hce e He) as (j & ? & y & ? & ? & _). eauto.
Qed.

Section union_fold.
  Context `{!typeG Σ}.

  Local Lemma gcells_agree_merge {I} R1 R2 m1 fbs1 fv1 l1 l (js: list I) (m: I → mty) (o: I → nat)
      (ofv: I → option FValue) (fbsf: I → list fbyte) :
    reg_wf R1 → reg_wf R2 →
    frepr R1 m1 fbs1 fv1 → (∀ j fv, j ∈ js → ofv j = Some fv → frepr R2 (m j) (fbsf j) fv) →
    gcells l1 m1 fv1 -∗
    ([∗ list] j ∈ js, match ofv j with Some fv => gcells (l +ₗ o j) (m j) fv | None => True end) -∗
    ⌜∀ j fv g, j ∈ js → ofv j = Some fv → g ∈ fv_cells fv1 → g ∈ fv_cells fv → R1 !! g = R2 !! g⌝ ∗
    gcells l1 m1 fv1 ∗
    ([∗ list] j ∈ js, match ofv j with Some fv => gcells (l +ₗ o j) (m j) fv | None => True end).
  Proof.
    iIntros (HR1 HR2 H1 Hjs) "C Cs". iInduction js as [|j js] "IH" forall (Hjs).
    - iFrame. iPureIntro. intros ??? Hj. by apply not_elem_of_nil in Hj.
    - rewrite !big_sepL_cons. iDestruct "Cs" as "[C' Cs]".
      iDestruct ("IH" with "[%] C Cs") as "(%Hd1 & C & Cs)".
      { intros j' fv Hj'. apply Hjs. by apply elem_of_list_further. }
      destruct (ofv j) as [fv|] eqn:Hj; last first.
      { iFrame. iPureIntro. intros j' fv' g [->|Hj']%elem_of_cons; [by rewrite Hj|]. by apply Hd1. }
      have Hr := Hjs j fv (elem_of_list_here _ _) Hj.
      iDestruct (gcells_agree R1 R2 with "C C'") as %Hd0; [done..|]. iFrame.
      iPureIntro. intros j' fv' g [->|Hj']%elem_of_cons; [rewrite Hj; intros [= <-]; apply Hd0|by apply Hd1].
  Qed.

  (** The contents of fields at offsets of [l] have a common registry. *)
  Lemma gcont_g_merge {I} l (js: list I) (m: I → mty) (o: I → nat) (ofv: I → option FValue)
      (fbsf: I → list fbyte) :
    ([∗ list] j ∈ js, match ofv j with Some fv => gcont_g (m j) (l +ₗ o j) fv (fbsf j) | None => True end) ⊢
    ∃ R, ⌜reg_wf R ∧ ∀ j fv, j ∈ js → ofv j = Some fv → frepr R (m j) (fbsf j) fv⌝ ∗
      [∗ list] j ∈ js, match ofv j with Some fv => gcells (l +ₗ o j) (m j) fv | None => True end.
  Proof.
    induction js as [|j js IH].
    - iIntros "_". iExists ∅. iSplit; [|done]. iPureIntro. split; [by intros ???|].
      intros ?? Hj. by apply not_elem_of_nil in Hj.
    - rewrite !big_sepL_cons. iIntros "[G Gs]". iDestruct (IH with "Gs") as (R2) "([%HR2 %Hr2] & Cs)".
      destruct (ofv j) as [fv|] eqn:Hj; last first.
      { iExists R2. rewrite big_sepL_cons Hj. iSplit; [|by iFrame]. iPureIntro. split; [done|].
        intros j' fv' [->|Hj']%elem_of_cons; [by rewrite Hj|]. by apply Hr2. }
      iDestruct "G" as (R1) "([%H1 %HR1] & C)".
      iDestruct (gcells_agree_merge R1 R2 with "C Cs") as "(%Hd & C & Cs)"; [done..|].
      destruct (frepr_union_l _ _ _ _ _ H1 HR1 HR2) as (R & H1' & HR & Htr).
      iExists R. rewrite big_sepL_cons Hj. iSplit; [|by iFrame]. iPureIntro. split; [done|].
      intros j' fv' [->|Hj']%elem_of_cons Hf; [rewrite Hj in Hf; by injection Hf as <-|].
      apply Htr; [by apply Hr2|]. intros g Hg Hg'. by eapply Hd.
  Qed.

  Lemma union_gho_own_fin {𝔄l} UL (tyl: typel 𝔄l) x d g tid :
    (union_ty UL tyl).(ty_gho_own) x d g tid ⊣⊢
    [∗ list] j ∈ finite.fin_enum (length 𝔄l), oprop (λ y, (tyl +!! j).(ty_gho_own) y d g tid) (x.2 -!! j).
  Proof.
    induction tyl as [|𝔄 𝔄l ty tyl IH] in x |- *; [done|]. destruct x as [cs [o os]].
    change (finite.fin_enum (length (𝔄 :: 𝔄l))) with (0%fin :: (FS <$> finite.fin_enum (length 𝔄l))).
    rewrite big_sepL_cons big_sepL_fmap /=. f_equiv; [done|]. apply (IH (cs, os)).
  Qed.

  (** Folding the contents of the valid fields of a union and plain bytes outside them into the
      frozen bytes of the union without their plain bytes ([bytes_frz_g]), at the chunks of the
      bytes. *)
  Lemma bytes_frz_g_union_fold_all {UL 𝔄l} (ty: type (unionₛ UL 𝔄l))
      (ys: plist (λ 𝔅, option (~~𝔅)) 𝔄l) l fbs :
    length fbs = union_size UL 𝔄l → thin_ptr_aligned l (syn_align (unionₛ UL 𝔄l)) →
    (∀ k fb, fbs !! k = Some fb →
       (∀ j: fin (length 𝔄l), is_Some (ys -!! j) →
          ¬ (union_offset UL 𝔄l j ≤ k < union_offset UL 𝔄l j + syn_bsize (𝔄l !!ₗ j))%nat) → is_plain fb) →
    (∀ i j: fin (length 𝔄l), i ≠ j → is_Some (ys -!! i) → is_Some (ys -!! j) →
       ¬ syn_nocell (𝔄l !!ₗ i) →
       (union_offset UL 𝔄l i + syn_bsize (𝔄l !!ₗ i) ≤ union_offset UL 𝔄l j ∨
        union_offset UL 𝔄l j + syn_bsize (𝔄l !!ₗ j) ≤ union_offset UL 𝔄l i)%nat) →
    (∀ j y, ys -!! j = Some y → is_Some (syn_fval y)) →
    ([∗ list] j ∈ finite.fin_enum (length 𝔄l), match ys -!! j ≫= syn_fval with
       | Some fv => gcont_g (syn_mty (𝔄l !!ₗ j)) (l +ₗ union_offset UL 𝔄l j) fv
           (list_slice (union_offset UL 𝔄l j) (syn_bsize (𝔄l !!ₗ j)) fbs)
       | None => True end) ⊢
    bytes_frz_g ty l (union_fchunks UL 𝔄l fbs, ys) fbs.
  Proof.
    iIntros (Hlen Hal Hpl Hap Hs) "Hs".
    iDestruct (gcont_g_merge l _ (λ j, syn_mty (𝔄l !!ₗ j)) (λ j, union_offset UL 𝔄l j)
      (λ j, ys -!! j ≫= syn_fval) (λ j, list_slice (union_offset UL 𝔄l j) (syn_bsize (𝔄l !!ₗ j)) fbs)
      with "Hs") as (R) "([%HR %Hr] & Cs)".
    destruct (union_frepr_fold R UL 𝔄l ys fbs) as (ces & Hfv & Hrep & Hnd & Hce); [done..| |].
    { intros j y Hy. destruct (Hs j y Hy) as [fv Hfv]. exists fv. split; [done|].
      apply Hr; [change (finite.fin_enum (length 𝔄l)) with (finite.enum (fin (length 𝔄l))); apply finite.elem_of_enum|by rewrite Hy]. }
    rewrite /bytes_frz_g. iSplit; [by rewrite ty_align_eq|]. iExists R, _.
    iSplit.
    { iPureIntro. split_and!; [|done|by rewrite -ty_fval_eq].
      split; [by rewrite ty_bsize_eq syn_bsize_union|].
      eexists. rewrite -ty_fval_eq -ty_mty_eq. by split. }
    rewrite -ty_mty_eq syn_mty_union gcells_union.
    set call := omap (λ j: fin (length 𝔄l), fv ← ys -!! j ≫= syn_fval; Some (fin_to_nat j, fv))
      (finite.fin_enum (length 𝔄l)).
    have Hsub : ces ⊆+ call.
    { apply NoDup_submseteq; [by eapply NoDup_fmap_1|]. intros e He.
      destruct (Hce e He) as (j & Hj & y & Hy & Hf). apply elem_of_list_omap. exists j.
      split; [change (finite.fin_enum (length 𝔄l)) with (finite.enum (fin (length 𝔄l))); apply finite.elem_of_enum|]. rewrite Hy /= Hf /= Hj. by destruct e. }
    iApply (big_sepL_submseteq _ _ _ Hsub). rewrite /call big_sepL_omap.
    iApply (big_sepL_impl with "Cs"). iIntros "!>" (k j _) "C".
    destruct (ys -!! j ≫= syn_fval) as [fv|]; [|done]. simpl. by rewrite union_fields_lookup.
    Unshelve. intros [? ?]. simpl. case_match; [destruct p|]; apply _.
  Qed.
End union_fold.
