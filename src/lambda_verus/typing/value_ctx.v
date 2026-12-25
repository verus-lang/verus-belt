From lrust.typing Require Export type type_context bytes_layout.
From lrust.typing Require Import programs bool int own unit struct sum gmb_cells.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

(** * Typing MiniRust values

The element [p ◁ᵥ ty] types a path that evaluates to a MiniRust value [MLitV w]: it is
the result of a typed [Load] of [ty_mty ty] and the argument of a typed [Store]. The value
[x] may contain cells ([PCell]s): [w] is then the value loaded from the fancy bytes of the
fancy value [ty_fval x], whose cells (GMB instances, [typing/gmb_cells.v]) are in transit
with it ([val_cells]), and a [Store] of [w] puts them back at the new location. For a type
without cells ([NoCell]), or a value with a MiniRust value, this
is the plain form [ty_val x = Some w] ([val_own_nocell], [val_own_val], [tctx_val_elim],
[val_own_intro_sep]). The cells in transit of a struct or a variant built from parts
([MkTuple], [MkVariant]) are those of the parts ([val_cells_tuple], [val_cells_enum]; the
rules [type_mk_struct_val_instr], [type_mk_variant_val_instr]). It is a semantic element ([TCtx_sem]), so the type context
needs no separate case.

Pointers are MiniRust values too ([VPtr l], notation [#l]); they are the address arguments of
[Load], [Store], [MemCopy] and of the offset [+ₗ]. *)

Implicit Type 𝔄 𝔅: syn_type.

Section value_ctx.
  Context `{!typeG Σ}.

  (** The cells of a MiniRust value [w] in transit ([gtransit], [typing/gmb_cells.v]): a
      typed [Load] of the contents of the fancy value [fv] moves the cells out
      ([wp_gcont_load_move]), and they travel with the loaded value [w] as closers that put
      them back at the location where bytes that decode to [w] are stored
      ([wp_gtransit_store]). For a value without cells, this is just [w = ⌊fv⌋]
      ([val_cells_plain], [val_cells_intro]). *)
  Definition val_cells (m: mty) (fv: FValue) (w: Value) : iProp Σ := gtransit m fv w.

  Definition val_own {𝔄} (ty: type 𝔄) (x: ~~𝔄) (tid: thread_id) (v: val) : iProp Σ :=
    ∃ w d fv, ⌜v = MLitV w ∧ ty.(ty_fval) x = Some fv⌝ ∗ val_cells (ty_mty ty) fv w ∗
      ⧖d ∗ ty.(ty_gho_own) x d d tid.
End value_ctx.

Notation "p ◁ᵥ ty" := (TCtx_sem _ p (val_own ty%T)) (at level 55).

(** * The reduction lemmas: values without cells *)
Section value_plain.
  Context `{!typeG Σ}.

  (** The bytes [fb] that a typed store of the value [x] writes: fancy bytes of [x] at its
      MiniRust type, the canonical ones ([syn_cfbytes]) if its fancy value has no cells. *)
  Definition syn_sbytes {𝔄} (x: ~~𝔄) (fb: list fbyte) : Prop :=
    syn_vfbytes_ok x fb ∧ ∀ fv, syn_fval x = Some fv → fv_cells fv = [] → fb = syn_cfbytes x.

  Lemma syn_sbytes_nocell {𝔄} `{!NoCell 𝔄} (x: ~~𝔄) fb : syn_sbytes x fb → fb = syn_cfbytes x.
  Proof.
    intros [(R & _ & _ & fv & Hfv & _) H]. apply (H fv Hfv). by eapply syn_fval_nocell_cells.
  Qed.

  Lemma val_cells_plain m w0 w : val_cells m (fv_lift w0) w -∗ ⌜w = w0⌝.
  Proof. apply gtransit_lift_inv. Qed.

  Lemma val_cells_intro m w : mty_wf m → val_wf m w → ⊢ val_cells m (fv_lift w) w.
  Proof. intros _ Hw. by iApply gtransit_lift. Qed.

  Lemma val_cells_wf m fv w : val_cells m fv w -∗ ⌜val_wf m w⌝.
  Proof. apply gtransit_wf. Qed.

  Lemma val_cells_nodyn m fv w : val_cells m fv w -∗ ⌜fv_nodyn fv⌝.
  Proof. apply gtransit_nodyn. Qed.

  Lemma val_cells_nocells m fv w : val_cells m fv w -∗ ⌜fv_cells fv = [] → ∃ w0, fv = fv_lift w0⌝.
  Proof. apply gtransit_nocells. Qed.

  Lemma ty_fval_val {𝔄} (ty: type 𝔄) x w : ty.(ty_val) x = Some w → ty.(ty_fval) x = Some (fv_lift w).
  Proof. rewrite -ty_val_eq -ty_fval_eq. apply syn_fval_val. Qed.

  (** A value with a MiniRust value [w0] (e.g. of a type without cells) has no cells in
      transit. *)
  Lemma val_own_val {𝔄} (ty: type 𝔄) x tid v w0 :
    ty.(ty_val) x = Some w0 →
    val_own ty x tid v ⊣⊢ ∃ d, ⌜v = MLitV w0⌝ ∗ ⧖d ∗ ty.(ty_gho_own) x d d tid.
  Proof.
    intros Hw0. have Hf := ty_fval_val ty x w0 Hw0. iSplit.
    - iIntros "(%w & %d & %fv & [-> %Hfv] & Hc & ⧖ & Gho)". rewrite Hf in Hfv.
      injection Hfv as <-. iDestruct (val_cells_plain with "Hc") as %->. iExists d. by iFrame.
    - iIntros "(%d & -> & ⧖ & Gho)". iExists w0, d, (fv_lift w0). iFrame. iSplit; [done|].
      iApply val_cells_intro; [apply ty_mty_wf|by eapply ty_val_wf].
  Qed.

  (** For a type without cells, [val_own] is the plain form: the MiniRust value. *)
  Lemma val_own_nocell {𝔄} `{!NoCell 𝔄} (ty: type 𝔄) x tid v :
    val_own ty x tid v ⊣⊢
      ∃ w d, ⌜v = MLitV w ∧ ty.(ty_val) x = Some w⌝ ∗ ⧖d ∗ ty.(ty_gho_own) x d d tid.
  Proof.
    iSplit.
    - iIntros "(%w & %d & %fv & [-> %Hfv] & Hc & ⧖ & Gho)".
      rewrite ty_fval_nocell // in Hfv. apply fmap_Some in Hfv as (w0 & Hw0 & ->).
      iDestruct (val_cells_plain with "Hc") as %->. iExists w0, d. by iFrame.
    - iIntros "(%w & %d & [-> %Hw] & ⧖ & Gho)". rewrite val_own_val //. iExists d. by iFrame.
  Qed.

  Lemma tctx_val_nocell {𝔄} `{!NoCell 𝔄} tid p (ty: type 𝔄) x :
    tctx_elt_interp tid (p ◁ᵥ ty) x ⊣⊢ ∃ v, ⌜eval_path p = Some v⌝ ∗
      ∃ w d, ⌜v = MLitV w ∧ ty.(ty_val) x = Some w⌝ ∗ ⧖d ∗ ty.(ty_gho_own) x d d tid.
  Proof. rewrite /tctx_elt_interp. by setoid_rewrite val_own_nocell. Qed.

  (** The plain form, as a wand (for [iDestruct]). *)
  Lemma tctx_val_elim {𝔄} `{!NoCell 𝔄} tid p (ty: type 𝔄) x :
    tctx_elt_interp tid (p ◁ᵥ ty) x -∗ ∃ v, ⌜eval_path p = Some v⌝ ∗
      ∃ w d, ⌜v = MLitV w ∧ ty.(ty_val) x = Some w⌝ ∗ ⧖d ∗ ty.(ty_gho_own) x d d tid.
  Proof. rewrite tctx_val_nocell. auto. Qed.

  Lemma tctx_val_intro {𝔄} tid p (ty: type 𝔄) x w d :
    eval_path p = Some (MLitV w) → ty.(ty_val) x = Some w →
    ⧖d -∗ ty.(ty_gho_own) x d d tid -∗ tctx_elt_interp tid (p ◁ᵥ ty) x.
  Proof.
    iIntros (Hp Hw) "⧖ Gho". iExists _. iSplit; [done|]. rewrite val_own_val //.
    iExists d. by iFrame.
  Qed.
  (** Introducing a value with a MiniRust value (in the form of the plain [val_own]). *)
  Lemma val_own_intro_sep {𝔄} (ty: type 𝔄) x tid v w d :
    v = MLitV w → ty.(ty_val) x = Some w →
    ⧖d ∗ ty.(ty_gho_own) x d d tid ⊢ val_own ty x tid v.
  Proof. iIntros (-> Hw) "[⧖ Gho]". rewrite val_own_val //. iExists d. by iFrame. Qed.

  (** A typed move out of the bytes of a value: a [Load] of the contents moves their cells
      out (which needs the registry of the cells and a credit). The location keeps plain
      bytes, those of the moved value (valid at the reads of its type, [pb_reads_ok]). *)
  Lemma wp_bytes_own_move {𝔄} E (ty: type 𝔄) l y Q :
    lazyE ∪ ↑gcellsN ⊆ E →
    {{{ gcells_ctx ∗ £ 1 ∗ bytes_own ty l y ∗
        (∀ fv w, ⌜ty.(ty_fval) y = Some fv⌝ -∗ ⌜fv_agree (ty_mty ty) fv w⌝ -∗
           check_upd E (ty_mty ty) w True Q) }}} Load Na1Ord (ty_mty ty) #l @ E
    {{{ w fv bs, RET MLitV w; ⌜ty.(ty_fval) y = Some fv⌝ ∗ val_cells (ty_mty ty) fv w ∗
        l ↦b bs ∗ ⌜length bs = ty_bsize ty⌝ ∗ ⌜pb_reads_ok (syn_pbytes 𝔄) bs⌝ ∗ Q }}}.
  Proof.
    iIntros (? Φ) "(#GC & Lc & Own & Chk) HΦ". iDestruct (bytes_own_fval with "Own") as %[fv Hfv].
    iDestruct (bytes_own_aligned with "Own") as %Hal.
    rewrite (bytes_own_gcont _ _ _ fv) //.
    iApply (wp_gcont_load_move _ _ _ _ True%I (λ _, Q) with "[$GC $Lc $Own Chk]");
      [done|apply ty_mty_wf|done| |].
    { iSplit; [done|]. iIntros (v Hag). by iApply "Chk". }
    iIntros "!>" (w bs) "(Hbs & %Hd & Tr & Q)". iApply "HΦ". iFrame. iPureIntro.
    split_and!; [done|by eapply decode_value_length|].
    rewrite -ty_mty_eq in Hd. by eapply pb_reads_ok_decode.
  Qed.

  (** The store at the frozen bytes [fb] of the stored value; for a value without cells, they are
      its canonical bytes. *)
  Lemma wp_val_cells_store_frz {𝔄} E (ty: type 𝔄) l bs0 e w y fv :
    lazyE ∪ ↑naN ⊆ E → thin_ptr_aligned l (ty_align ty) → IntoVal e (MLitV w) →
    ty.(ty_fval) y = Some fv → length bs0 = ty_bsize ty →
    {{{ ▷ l ↦b bs0 ∗ val_cells (ty_mty ty) fv w }}} Store Na1Ord (ty_mty ty) #l e @ E
    {{{ fb, RET #☠; bytes_frz ty l y fb ∗ ⌜fv_cells fv = [] → fb = syn_cfbytes y⌝ }}}.
  Proof.
    iIntros (? Hal <- Hfv Hlen Φ) "[Hbs Hc] HΦ". iDestruct (val_cells_nocells with "Hc") as %Hlc.
    iApply (wp_gtransit_store_c with "[$Hbs $Hc]"); [done|apply ty_mty_wf|done|done|].
    iIntros "!> [C %Hl]". iApply "HΦ". rewrite (bytes_frz_gcont_c _ _ _ fv) //. iFrame "C".
    iPureIntro. intros Hnc. rewrite -ty_fval_eq in Hfv.
    destruct (Hlc Hnc) as [v0 ->].
    rewrite (Hl v0 eq_refl) /syn_cfbytes Hfv -ty_mty_eq fv_fbytes_lift fb_mix_plain //.
  Qed.

  (** [ConstructWidePointer] of the value [VWPtr l vm] of [x] at a type [ty] of pointer type
      [pt]: its check is given by the law of [ty] ([ty_check_upd_val]), from a guard of the
      lifetimes of [ty] (if the check needs one), [£ (S g)] and the ownership, which it gives
      back. *)
  Lemma wp_construct_wide_ty {𝔄} (ty: type 𝔄) pt E x d g tid G l mv vm :
    ↑Nllft ∪ ↑prophN ∪ ↑uniqN ∪ ↑gmbN ⊆ E → ty_mty ty = MPtr pt →
    ty.(ty_val) x = Some (VWPtr l vm) → val_vmeta mv = Some vm →
    llft_ctx -∗ (⌜mty_nsafe (ty_mty ty) ≠ 0⌝ → G &&{↑NllftG}&&> @[ty_lft ty]) -∗ G -∗
    £ (S g) -∗ ty.(ty_gho_own) x d g tid -∗
    WP BinOp (ConstructWideOp pt) (MLit (VPtr l)) (MLit mv) @ E
      {{ v, ⌜v = MLitV (VWPtr l vm)⌝ ∗ G ∗ ty.(ty_gho_own) x d g tid }}.
  Proof.
    iIntros (HE Hpt Hv Hm) "#LFT Gκ G £ Own".
    iDestruct (ty_check_upd_val ty E x d g tid G (VWPtr l vm) with "LFT Gκ G £ Own") as "Chk";
      [done|done|].
    iEval (rewrite Hpt) in "Chk".
    iApply (wp_construct_wide_chk _ _ _ _ _ True%I with "[$Chk]"); [done|].
    iIntros "!> [G Own]". by iFrame.
  Qed.

End value_plain.

(** * Values with cells built from parts

The cells in transit of a tuple or of a variant are those of its parts: bytes that decode
to the whole value split along its layout, and the closer of each part puts its cells back
at the offset of the part. *)
Section value_parts.
  Context `{!typeG Σ}.

  (** The cells in transit of a tuple (for any layout): those of its fields, which are put
      back at their offsets. *)
  Lemma val_cells_tuple fs sz al fvs ws :
    mty_wf (MTuple fs sz al) → length fvs = length fs → length ws = length fs →
    ([∗ list] p ∈ zip fs (zip fvs ws), val_cells p.1.2 p.2.1 p.2.2) -∗
    val_cells (MTuple fs sz al) (FVTuple fvs) (VTuple ws).
  Proof.
    intros Hwf Hlf Hlw. destruct (mty_wf_tuple_inv _ _ _ Hwf) as (Hdisj & Hin & _).
    have Hlz : length (zip fs (zip fvs ws)) = length fs.
    { rewrite !length_zip_with. lia. }
    have Hzip : ∀ k f fv w, fs !! k = Some f → fvs !! k = Some fv → ws !! k = Some w →
      zip fs (zip fvs ws) !! k = Some (f, (fv, w)).
    { intros k f fv w Hf Hfv Hw. by rewrite lookup_zip_with Hf /= lookup_zip_with Hfv /= Hw. }
    rewrite /val_cells /gtransit. iIntros "Hs".
    iDestruct (big_sepL_sep with "Hs") as "[Hpu Hs]".
    iDestruct (big_sepL_pure_1 with "Hpu") as %Hpure.
    iDestruct (big_sepL_sep with "Hs") as "[Hnd Hs]".
    iDestruct (big_sepL_pure_1 with "Hnd") as %Hnd.
    iSplit; [|iSplit].
    - iPureIntro. split.
      + constructor. apply Forall2_lookup. intros k.
        destruct (fs !! k) as [f|] eqn:Hf, (ws !! k) as [w|] eqn:Hw; try constructor.
        * destruct (lookup_lt_is_Some_2 fvs k) as [fv Hfv]; [rewrite Hlf; by eapply lookup_lt_Some|].
          by destruct (Hpure k _ (Hzip k f fv w Hf Hfv Hw)).
        * apply lookup_ge_None in Hw. apply lookup_lt_Some in Hf. lia.
        * apply lookup_ge_None in Hf. apply lookup_lt_Some in Hw. lia.
      + intros w0 Hw0. destruct (fv_lift_tuple_inv _ _ (eq_sym Hw0)) as (vs & -> & ->).
        f_equal. apply list_eq. intros k.
        destruct (fs !! k) as [f|] eqn:Hf; last first.
        { rewrite !lookup_ge_None_2 //; apply lookup_ge_None in Hf;
            rewrite ?length_map in Hlf; lia. }
        destruct (lookup_lt_is_Some_2 ws k) as [w Hw]; [rewrite Hlw; by eapply lookup_lt_Some|].
        destruct (vs !! k) as [v|] eqn:Hv; last first.
        { apply lookup_ge_None in Hv. rewrite length_map in Hlf. apply lookup_lt_Some in Hf. lia. }
        have Hfv : map fv_lift vs !! k = Some (fv_lift v) by rewrite list_lookup_map Hv.
        destruct (Hpure k _ (Hzip k f _ w Hf Hfv Hw)) as [_ Heq]. rewrite Hw. f_equal. by apply Heq.
    - iPureIntro.
      have Hk : ∀ k fv, fvs !! k = Some fv →
        fv_nodyn fv ∧ (fv_cells fv = [] → ∃ w0, fv = fv_lift w0).
      { intros k fv Hfv.
        destruct (lookup_lt_is_Some_2 fs k) as [f Hf]; [rewrite -Hlf; by eapply lookup_lt_Some|].
        destruct (lookup_lt_is_Some_2 ws k) as [w Hw]; [rewrite Hlw -Hlf; by eapply lookup_lt_Some|].
        exact (Hnd k _ (Hzip k f fv w Hf Hfv Hw)). }
      split.
      + apply forallb_True, Forall_lookup. intros k fv Hfv. exact (proj1 (Hk k fv Hfv)).
      + apply fv_lift_tuple_of, Forall_lookup. intros k fv Hfv. exact (proj2 (Hk k fv Hfv)).
    - iIntros (l' bs' Hd) "Hbs". move: Hd. rewrite decode_value_tuple. case_decide as Hlen; [|done].
      intros (ws' & Hws' & [= <-])%fmap_Some_1. apply mapM_Some in Hws'.
      rewrite heap_mapsto_bytes_pos (big_sepL_fields _ bs' fs) //; last first.
      { eapply Forall_impl; [exact Hin|]. simpl. lia. }
      iDestruct "Hbs" as "[Hf Hp]".
      set g := (λ p : (nat * mty) * FValue,
        fb_mix (fv_fbytes p.1.2 p.2) (list_slice p.1.1 (mty_size p.1.2) bs')).
      iAssert ([∗ list] p ∈ zip fs (zip fvs ws), |={lazyE}=>
          gcont_c p.1.2 (l' +ₗ Z.of_nat p.1.1) p.2.1 (g (p.1, p.2.1)))%I
        with "[Hs Hf]" as "Hs".
      { rewrite -(big_sepL_zip_fst (λ _ f, [∗ list] j ↦ x ∈ list_slice f.1 (mty_size f.2) bs',
          (l' +ₗ (f.1 + j)%nat) ↦b [x])%I fs (zip fvs ws)); [|rewrite length_zip_with; lia].
        iCombine "Hs Hf" as "H". rewrite -big_sepL_sep.
        iApply (big_sepL_impl with "H"). iIntros "!>" (k p Hk) "[Cl Hb]".
        apply lookup_zip_with_Some in Hk as (f & [fv w] & -> & Hf & Hfw).
        apply lookup_zip_with_Some in Hfw as (fv' & w' & [= <- <-] & Hfv & Hw). simpl.
        iApply ("Cl" with "[%] [Hb]").
        - exact (Forall2_lookup_lr _ _ _ _ _ _ Hws' Hf Hw).
        - by rewrite heap_mapsto_bytes_pos_shift. }
      iMod (big_sepL_fupd with "Hs") as "Hs". iModIntro.
      iApply (gcont_c_canon _ _ _ (fill_fields (zip fs.*1 (g <$> zip fs fvs)) (inr <$> bs'))); [done| | |].
      { by rewrite length_fill_fields length_fmap. }
      { intros i b [[Hi _]|(k & o & e & Hk & Hr & He)]%lookup_fill_fields_cases.
        - rewrite list_lookup_fmap in Hi. by destruct (bs' !! i); simplify_eq/=.
        - apply lookup_zip_with_Some in Hk as (o' & e' & [= -> ->] & Ho & He').
          apply list_lookup_fmap_Some in He' as ([[o1 fm] fv] & Hp & ->).
          apply lookup_zip_with_Some in Hp as (f & fv' & [= <- <-] & Hf & _).
          rewrite list_lookup_fmap Hf in Ho. injection Ho as <-.
          apply fb_mix_lookup_inr in He. rewrite lookup_list_slice in He.
          case_decide; [|done]. by rewrite (_ : (o1 + (i - o1) = i)%nat) in He; [|lia]. }
      rewrite gcont_c_tuple //. iExists (g <$> zip fs fvs), bs'. iSplit.
      { iPureIntro. split; [done|]. rewrite length_fmap length_zip_with. lia. }
      iSplitL "Hs".
      + rewrite big_sepL2_fmap_r. iApply big_sepL_sepL2_diag.
        have -> : zip fs fvs = (λ p : (nat * mty) * (FValue * Value), (p.1, p.2.1)) <$> zip fs (zip fvs ws).
        { clear -Hlf Hlw. revert fvs ws Hlf Hlw. induction fs as [|f fs IH]; intros [|fv fvs] [|w ws] ??;
            simpl in *; try done; try lia. f_equal. apply IH; lia. }
        by rewrite big_sepL_fmap.
      + iSplit; [done|]. done.
  Qed.

  (** The fancy bytes of [fv] at [vm] are plain at the reads of the discriminator [d], for a
      payload at [o] ([enum_ly_valid] gives it for the payloads of [enum_ty]). *)
  Definition payload_plain (d: discr) (o: nat) (vm: mty) (fv: FValue) : Prop :=
    ∀ R fbs offset it j, frepr R vm fbs fv → length fbs = mty_size vm →
      (offset, it) ∈ discr_reads d → (offset ≤ j < offset + int_size it)%nat →
      (o ≤ j < o + mty_size vm)%nat → ∃ b, fbs !! (j - o)%nat = Some (inr b).

  (** The contents of a variant: the bytes before its payload, the contents of its
      payload, and the bytes after it, from which, with some valid plain payload [pb], the
      discriminator reads the variant. *)
  Lemma gcont_c_enum_intro l vars dc sz al t vm o tg fv fbs bs1 bs2 pb w :
    mty_wf (MEnum vars dc sz al) → (0 ≤ t)%Z → vars !! Z.to_nat t = Some (vm, o, tg) →
    length bs1 = o → (o + mty_size vm + length bs2 = sz)%nat →
    payload_plain dc o vm fv → decode_value vm pb = Some w →
    decode_discr dc (bs1 ++ pb ++ bs2) = Some t →
    l ↦b bs1 -∗ gcont_c vm (l +ₗ o) fv fbs -∗ (l +ₗ (o + mty_size vm)%nat) ↦b bs2 -∗
    gcont_c (MEnum vars dc sz al) l (FVVariant t fv) ((inr <$> bs1) ++ fbs ++ (inr <$> bs2)).
  Proof.
    iIntros (Hwf Ht0 Hvm Hl1 Hsz Hpp Hpb Hd) "H1 (%R & Hfb & [%Hrep %HR] & Hc) H2".
    have Hlf := frepr_length _ _ _ _ HR Hrep.
    have Hlp := decode_value_length _ _ _ Hpb.
    have Hwfvm : mty_wf vm.
    { have Hwf' := Hwf. apply mty_wf_enum_inv in Hwf' as [_ [Hwfs _]].
      exact (Forall_lookup_1 _ _ _ _ Hwfs Hvm). }
    iExists R.
    rewrite !gfbytes_app !gfbytes_bytes length_fmap Hl1 Hlf shift_thin_ptr_assoc_nat. iFrame.
    iSplit.
    - iPureIntro. split; [|done]. eapply (frepr_enum _ _ _ _ _ _ t vm o tg fv); try done.
      + rewrite !length_app !length_fmap. lia.
      + rewrite !fmap_app !fb_erase_plain.
        eapply (decode_discr_payload vars dc sz al _ vm o tg (bs1 ++ pb ++ bs2)); [done|exact Hvm| | |exact Hd].
        * intros i Hi. destruct (decide (i < o)%nat).
          -- rewrite !lookup_app_l //; rewrite ?length_fmap; lia.
          -- rewrite (lookup_app_r bs1 (pb ++ bs2)); [|lia].
             rewrite (lookup_app_r bs1 ((fb_erase <$> fbs) ++ bs2)); [|lia].
             rewrite (lookup_app_r pb); [|lia]. rewrite lookup_app_r; rewrite length_fmap; [|lia].
             by rewrite Hlp Hlf.
        * intros offset it lo hi z Hr Ho Hv Hz. have Hb := mty_vread_bound _ _ _ _ Hwfvm Hv.
          destruct (decode_vread _ _ _ _ _ _ _ Hwfvm Hpb Hv) as (z0 & Hz0 & Hlo0).
          rewrite bytes_reader_payload in Hz; [|lia|lia]. rewrite Hl1 Hz0 in Hz.
          injection Hz as <-. split; [done|].
          destruct (frepr_vread _ _ _ _ _ _ _ _ Hwfvm Hrep Hv) as (z1 & Hz1 & Hlo1).
          { intros j Hj. rewrite (_ : j = (o + j) - o)%nat; [|lia].
            apply (Hpp R fbs offset it); [done|lia|done|lia|lia]. }
          exists z1. rewrite bytes_reader_payload; [|lia|rewrite length_fmap; lia].
          by rewrite Hl1.
      + rewrite /list_slice drop_app_length' ?length_fmap // take_app_length' //.
      + intros i fb Hi Hn. destruct (decide (i < o)%nat).
        * rewrite lookup_app_l in Hi; [|rewrite length_fmap; lia].
          rewrite list_lookup_fmap in Hi. destruct (bs1 !! _); simplify_eq/=. by eexists.
        * rewrite lookup_app_r in Hi; [|rewrite length_fmap; lia].
          rewrite lookup_app_r in Hi; [|rewrite length_fmap; lia].
          rewrite list_lookup_fmap in Hi. destruct (bs2 !! _); simplify_eq/=. by eexists.
      + intros offset it j fb Hr Hj Hfb. destruct (decide (j < o)%nat).
        * rewrite lookup_app_l in Hfb; [|rewrite length_fmap; lia].
          rewrite list_lookup_fmap in Hfb. destruct (bs1 !! _); simplify_eq/=. by eexists.
        * rewrite lookup_app_r in Hfb; [|rewrite length_fmap; lia].
          rewrite length_fmap Hl1 in Hfb. destruct (decide (j < o + mty_size vm)%nat).
          -- rewrite lookup_app_l in Hfb; [|lia].
             destruct (Hpp R fbs offset it j) as [b Hb]; [done|lia|done|lia|lia|].
             rewrite Hb in Hfb. injection Hfb as <-. by eexists.
          -- rewrite lookup_app_r in Hfb; [|lia]. rewrite list_lookup_fmap in Hfb.
             destruct (bs2 !! _); simplify_eq/=. by eexists.
    - rewrite gcells_enum Hvm. done.
  Qed.

  Lemma val_cells_enum vars dc sz al t vm o tg fv w :
    mty_wf (MEnum vars dc sz al) → (0 ≤ t)%Z → vars !! Z.to_nat t = Some (vm, o, tg) →
    payload_plain dc o vm fv →
    val_cells vm fv w -∗ val_cells (MEnum vars dc sz al) (FVVariant t fv) (VVariant t w).
  Proof.
    rewrite /val_cells /gtransit. iIntros (Hwf Ht0 Hvm Hpp) "[[%Hw %Hl] [[%Hnd %Hlc] Cl]]".
    iSplit; [|iSplit].
    2:{ iPureIntro. split; [done|]. intros Hc. destruct (Hlc Hc) as [w0 ->].
        by exists (VVariant t w0). }
    - iPureIntro. split; [by econstructor|].
      intros w0 Hw0. destruct (fv_lift_variant_inv _ _ _ (eq_sym Hw0)) as (dv & -> & ->).
      by rewrite (Hl dv).
    - iIntros (l' bs' Hd) "Hbs". move: Hd. rewrite decode_value_enum. case_decide as Hlen; [|done].
      destruct (decode_discr dc bs') as [t'|] eqn:Ht; simpl; [|done].
      case_decide; [|done]. destruct (vars !! Z.to_nat t') as [vv|] eqn:Hvm'; simpl; [|done].
      intros (d' & Hd & [= <- <-])%fmap_Some_1. rewrite Hvm in Hvm'. injection Hvm' as <-.
      have Hwf' := Hwf. apply mty_wf_enum_inv in Hwf' as [(Hvars & _ & _) _].
      destruct (Forall_lookup_1 _ _ _ _ Hvars Hvm) as [Hsz _]. simpl in Hsz.
      rewrite -(take_drop o bs') -(take_drop (mty_size vm) (drop o bs')).
      rewrite !heap_mapsto_bytes_app. iDestruct "Hbs" as "(Ht & Hp & Hr)".
      rewrite !length_take length_drop !Nat.min_l; [|lia..].
      iMod ("Cl" with "[] Hp") as "C"; [done|].
      iModIntro.
      iDestruct (gcont_c_enum_intro _ _ _ _ _ _ _ _ _ _ _ _ (drop (mty_size vm) (drop o bs'))
        (take (mty_size vm) (drop o bs')) w with "Ht C [Hr]") as "C";
        [done|done|done|by rewrite length_take; lia| |done| | | |].
      + rewrite !length_drop. lia.
      + exact Hd.
      + by rewrite !take_drop.
      + by rewrite shift_thin_ptr_assoc_nat.
      + iApply (gcont_c_canon with "C"); [done| |].
        * rewrite !length_app !length_fmap fb_mix_length; rewrite ?length_fv_fbytes; rewrite !length_take !length_drop; lia.
        * intros i b Hi.
          apply (fb_mix_mid_lookup_inr (take o bs') (fv_fbytes vm fv) (take (mty_size vm) (drop o bs'))
            (drop (mty_size vm) (drop o bs'))); [|done].
          rewrite length_fv_fbytes !length_take length_drop. lia.
  Qed.

  (** The contents of the union of field [i] (at [o, fm]) whose value has cells: the bytes
      before the field, the contents of the field and the bytes after it. *)
  Lemma gcont_c_union_one l fs chs sz al i o fm fv fbs b1 b2 :
    fs !! i = Some (o, fm) → ranges_sub (shift_ranges o (mty_used fm)) chs →
    fv_cells fv ≠ [] → length b1 = o → (o + mty_size fm + length b2 = sz)%nat →
    l ↦b b1 -∗ gcont_c fm (l +ₗ o) fv fbs -∗ (l +ₗ (o + mty_size fm)%nat) ↦b b2 -∗
    gcont_c (MUnion fs chs sz al) l
      (FVUnion (fchunks chs ((inr <$> b1) ++ fbs ++ (inr <$> b2))) [(i, fv)])
      ((inr <$> b1) ++ fbs ++ (inr <$> b2)).
  Proof.
    iIntros (Hi Hcov Hc Hl1 Hsz) "H1 (%R & Hfb & [%Hrep %HR] & C) H2".
    have Hlf := frepr_length _ _ _ _ HR Hrep.
    iExists R. rewrite !gfbytes_app !gfbytes_bytes length_fmap Hl1 Hlf shift_thin_ptr_assoc_nat.
    iFrame "H1 Hfb H2". iSplit.
    - iPureIntro. split; [|done]. apply (frepr_union _ _ _ _ _ _ _ [(o, fm)]).
      + rewrite !length_app !length_fmap. lia.
      + constructor; [by intros ?%elem_of_nil|constructor].
      + by repeat constructor.
      + apply fields_disjoint_le1. simpl. lia.
      + intros [|j] e f He Hf; simplify_eq/=. done.
      + intros [|j] e f He Hf; simplify_eq/=.
        rewrite /list_slice drop_app_length'; [|by rewrite length_fmap].
        by rewrite -Hlf take_app_length.
      + intros p fb Hp Hnin. apply lookup_app_Some in Hp as [Hp|[Hp1 Hp]].
        { apply list_lookup_fmap_Some in Hp as (b & _ & ->). by eexists. }
        rewrite length_fmap in Hp1 Hp. apply lookup_app_Some in Hp as [Hp|[Hp2 Hp]].
        * exfalso. apply Hnin. exists (o, fm). split; [by left|]. apply lookup_lt_Some in Hp. simpl. lia.
        * apply list_lookup_fmap_Some in Hp as (b & _ & ->). by eexists.
    - rewrite gcells_union big_sepL_singleton /= Hi. done.
  Qed.

  (** The cells in transit of the union of field [i] (MiniRust's [ValueExpr::Union]): those of
      the field, put back at its offset. The fancy chunks are those of the canonical fancy
      bytes of the field over [Uninit]. *)
  Lemma val_cells_union fs chs sz al i o fm fv w :
    mty_wf (MUnion fs chs sz al) → fs !! i = Some (o, fm) →
    ranges_sub (shift_ranges o (mty_used fm)) chs → (fv_cells fv = [] → ∃ w0, fv = fv_lift w0) →
    val_cells fm fv w -∗
    val_cells (MUnion fs chs sz al)
      (FVUnion (fchunks chs (list_inserts o (fv_fbytes fm fv) (replicate sz (inr Uninit)))) (ucell_of i fv))
      (VUnion (union_chunks chs (list_inserts o (encode_value fm w) (replicate sz Uninit)))).
  Proof.
    iIntros (Hwf Hi Hcov Hlift) "Hc".
    destruct (mty_wf_union_inv _ _ _ _ Hwf) as ((Hfsb & Hchd & Hchb) & Hwfs & _).
    have Hb := Forall_lookup_1 _ _ _ _ Hfsb Hi. have Hwfm := Forall_lookup_1 _ _ _ _ Hwfs Hi.
    simpl in Hb, Hwfm.
    set C0 := list_inserts o (encode_value fm w) (replicate sz Uninit).
    have HlC0 : length C0 = sz by rewrite /C0 length_inserts length_replicate.
    have Hvwf : val_wf (MUnion fs chs sz al) (VUnion (union_chunks chs C0)).
    { apply (decode_value_wf _ C0); [done|]. by rewrite /= decide_True. }
    destruct (decide (fv_cells fv = [])) as [Hnc|Hcs].
    { destruct (Hlift Hnc) as [w0 ->]. iDestruct (val_cells_plain with "Hc") as %->.
      rewrite /ucell_of decide_True; [|apply fv_cells_lift].
      rewrite fv_fbytes_lift -fmap_replicate -fmap_list_inserts fchunks_plain.
      by iApply (val_cells_intro (MUnion fs chs sz al) (VUnion (union_chunks chs C0))). }
    rewrite /ucell_of decide_False //.
    rewrite /val_cells /gtransit. iDestruct "Hc" as "[[%Hw %Hl] [%Hnd Cl]]". iSplit.
    { iPureIntro. split; [done|]. intros w0 Hw0. by destruct w0. }
    iSplit.
    { iPureIntro. destruct Hnd as [Hnd _]. split; [simpl; by destruct (fv_nodyn fv)|].
      intros Hc. exfalso. apply Hcs. simpl in Hc. by rewrite app_nil_r in Hc. }
    iIntros (l' bs' Hd) "Hbs". move: Hd. rewrite /=. case_decide as Hlb; [|done]. intros [= Hch].
    set p := list_slice o (mty_size fm) bs'.
    have Hlp : length p = mty_size fm by rewrite /p /list_slice length_take length_drop; lia.
    have Hdp : decode_value fm p = Some w by apply (union_field_decode chs sz).
    have Hsplit : take o bs' ++ p ++ drop (o + mty_size fm) bs' = bs'.
    { by rewrite /p /list_slice -drop_drop !take_drop. }
    iAssert (l' ↦b (take o bs' ++ p ++ drop (o + mty_size fm) bs'))%I with "[Hbs]" as "Hbs".
    { by rewrite Hsplit. }
    rewrite !heap_mapsto_bytes_app.
    iDestruct "Hbs" as "(H1 & Hp & H2)".
    have Hlt : length (take o bs') = o by rewrite length_take; lia.
    rewrite Hlt Hlp shift_thin_ptr_assoc_nat.
    iMod ("Cl" $! (l' +ₗ o) p with "[//] Hp") as "(%R & Hfb & [%Hrep %HR] & Hcc)".
    iAssert (gcont_c fm (l' +ₗ o) fv (fb_mix (fv_fbytes fm fv) p)) with "[Hfb Hcc]" as "C".
    { iExists R. by iFrame. }
    iDestruct (gcont_c_union_one l' fs chs sz al i o fm fv _ (take o bs') (drop (o + mty_size fm) bs')
      with "H1 C H2") as "C"; [done|done|done|done| |].
    { rewrite length_drop. lia. }
    rewrite (fchunks_mk_union R chs sz o fm fv bs' w) //.
    iModIntro. iApply (gcont_c_canon with "C"); [done| |].
    - rewrite !length_app !length_fmap fb_mix_length; rewrite ?length_fv_fbytes //.
      rewrite length_drop. lia.
    - intros j b Hj. rewrite -{}Hsplit.
      apply (fb_mix_mid_lookup_inr _ (fv_fbytes fm fv)); [by rewrite length_fv_fbytes|done].
  Qed.

  (** The value of a variant, from the value of its payload. *)
  Lemma val_own_pinj {EL 𝔄l} (tyl: typel 𝔄l) (i: fin (length 𝔄l)) a tid w :
    val_own (tyl +!! i) a tid (MLitV w) -∗
    val_own (enum_ty EL tyl) (pinj i a) tid (MLitV (VVariant (Z.of_nat (fin_to_nat i)) w)).
  Proof.
    iIntros "(%w' & %d & %fv & [%Hv %Hfv] & Hc & ⧖ & Gho)". injection Hv as <-.
    iExists _, d, _. iSplit.
    { iPureIntro. split; [done|]. rewrite -ty_fval_eq syn_fval_pinj (ty_fval_eq (tyl +!! i)) Hfv //. }
    iFrame "⧖". iSplitL "Hc".
    - rewrite -!ty_mty_eq. destruct (enum_vars_lookup EL 𝔄l i) as [tg Hvl].
      have Hwf := syn_mty_wf (enumₛ EL 𝔄l). rewrite syn_mty_enum in Hwf |- *.
      iApply (val_cells_enum with "Hc"); [exact Hwf|lia|rewrite Nat2Z.id Hvl //|].
      intros R fbs offset it j Hrep Hlen Hr Hj Hjp.
      apply (discr_valid_payload (EL:=EL) R i a fbs offset it j); [|done|done|done].
      split; [done|]. exists fv. split; [|done]. rewrite (ty_fval_eq (tyl +!! i)) //.
    - rewrite [ty_gho_own (enum_ty EL tyl)]/ty_gho_own /enum_ty /= to_xsum_pinj. done.
  Qed.

  (** The values of the fields of a struct. *)
  Fixpoint fields_val_own {𝔄l} (tyl: typel 𝔄l) (tid: thread_id) :
      plist (~~) 𝔄l → list Value → iProp Σ :=
    match tyl in hlist _ 𝔄l return plist (~~) 𝔄l → list Value → iProp Σ with
    | +[] => λ _ ws, ⌜ws = []⌝
    | ty +:: tyl' => λ xs ws,
        match ws with
        | [] => False
        | w :: ws' => val_own ty (phd xs) tid (MLitV w) ∗ fields_val_own tyl' tid (ptl xs) ws'
        end
    end%I.

  Local Lemma fields_val_own_parts {𝔄l} L (tyl: typel 𝔄l) tid xs ws offsets :
    length offsets = length 𝔄l →
    fields_val_own tyl tid xs ws ==∗ ∃ fvs d,
      ⌜mapM id (plist_to_list (pmap (λ _ x, syn_fval x) xs)) = Some fvs ∧
       length fvs = length 𝔄l ∧ length ws = length 𝔄l⌝ ∗
      ([∗ list] p ∈ zip (zip offsets (syn_mty <$> 𝔄l)) (zip fvs ws),
        val_cells (p : (nat * mty) * (FValue * Value)).1.2 p.2.1 p.2.2) ∗
      ⧖d ∗ (struct_ty L tyl).(ty_gho_own) xs d d tid.
  Proof.
    revert ws offsets. induction tyl as [|𝔄 𝔄l ty tyl IH]; intros ws [|o offsets] Hlen; simpl in *;
      try lia.
    - iIntros (->). iMod persistent_time_receipt_0 as "⧖". iModIntro. iExists [], 0%nat. by iFrame.
    - destruct ws as [|w ws]; [by iIntros|]. destruct xs as [x xs].
      iIntros "[(%w' & %d1 & %fv1 & [%Hv1 %Hfv1] & Hc1 & ⧖1 & Gho1) Hs]". injection Hv1 as <-.
      iMod (IH xs ws offsets with "Hs") as (fvs d2) "([%Hfvs [%Hlf %Hlw]] & Hcs & ⧖2 & Gho2)"; [lia|].
      rewrite -!ty_fval_eq in Hfv1. rewrite -ty_mty_eq.
      iModIntro. iExists (fv1 :: fvs), (d1 `max` d2)%nat. rewrite /= Hfv1 Hfvs /=.
      iSplit; [iPureIntro; split_and!; [done|simpl; lia|simpl; lia]|].
      iFrame "Hc1 Hcs". iCombine "⧖1 ⧖2" as "$". iSplitL "Gho1".
      + iDestruct (ty_gho_own_depth_mono _ d1 d1 (d1 `max` d2) (d1 `max` d2) with "Gho1") as "[$ _]"; lia.
      + iDestruct (ty_gho_own_depth_mono _ d2 d2 (d1 `max` d2) (d1 `max` d2) with "Gho2") as "[$ _]"; lia.
  Qed.

  Lemma val_own_struct {𝔄l} L (tyl: typel 𝔄l) xs tid ws :
    fields_val_own tyl tid xs ws ==∗ val_own (struct_ty L tyl) xs tid (MLitV (VTuple ws)).
  Proof.
    iIntros "Hs". iMod (fields_val_own_parts L _ _ _ _ (struct_offsets L 𝔄l) with "Hs")
      as (fvs d) "([%Hfvs [%Hlf %Hlw]] & Hcs & ⧖ & Gho)"; [apply length_struct_offsets|].
    iAssert (val_cells (syn_mty (structₛ L 𝔄l)) (FVTuple fvs) (VTuple ws)) with "[Hcs]" as "Hc".
    { rewrite syn_mty_struct. have Hlo := length_struct_offsets L 𝔄l.
      iApply (val_cells_tuple with "Hcs").
      - have := syn_mty_wf (structₛ L 𝔄l). by rewrite syn_mty_struct.
      - rewrite length_zip_with length_fmap. lia.
      - rewrite length_zip_with length_fmap. lia. }
    iDestruct (val_cells_nodyn with "Hc") as %Hnd.
    iModIntro. iExists _, d, (FVTuple fvs). iSplit.
    { iPureIntro. split; [done|]. rewrite -ty_fval_eq.
      change (syn_fval (𝔄:=structₛ L 𝔄l) xs) with
        ((λ fvs, FVTuple (fv_top <$> fvs)) <$> mapM id (plist_to_list (pmap (λ _ x0, syn_fval x0) xs))).
      rewrite Hfvs /= fv_top_nodyn_list //. }
    iFrame "⧖ Gho". by rewrite -ty_mty_eq.
  Qed.
End value_parts.

Section value_rules.
  Context `{!typeG Σ}.

  Lemma tctx_val_val {𝔄} `{!NoCell 𝔄} tid (w: Value) (ty: type 𝔄) x :
    tctx_elt_interp tid (MLitV w ◁ᵥ ty) x ⊣⊢
      ∃ d, ⌜ty.(ty_val) x = Some w⌝ ∗ ⧖d ∗ ty.(ty_gho_own) x d d tid.
  Proof.
    rewrite tctx_val_nocell eval_path_of_val. iSplit.
    - iIntros "(%v & %Hv & %w' & %d & [%Hw %Hx] & ⧖ & Gho)". simplify_eq. iExists d. by iFrame.
    - iIntros "(%d & %Hx & ⧖ & Gho)". iExists _. iSplit; [done|]. iExists w, d. by iFrame.
  Qed.

  Lemma wp_val {𝔄} `{!NoCell 𝔄} E tid p (ty: type 𝔄) x Φ :
    tctx_elt_interp tid (p ◁ᵥ ty) x -∗
    (∀ w d, ⌜eval_path p = Some (MLitV w)⌝ -∗ ⌜ty.(ty_val) x = Some w⌝ -∗ ⧖d -∗
      ty.(ty_gho_own) x d d tid -∗ Φ (MLitV w)) -∗
    WP p @ E {{ Φ }}.
  Proof.
    rewrite tctx_val_nocell. iIntros "(%v & %Hp & %w & %d & [-> %Hx] & ⧖ & Gho) ToΦ".
    iApply (wp_wand with "[]"); [by iApply wp_eval_path|].
    iIntros (? ->). by iApply ("ToΦ" with "[//] [//] ⧖ Gho").
  Qed.

  (** Duplicating a value of a [Copy] type. *)
  Lemma copy_val_tctx_incl {𝔄 𝔄l} (ty: type 𝔄) `{!Copy ty} (T: tctx 𝔄l) p E L :
    tctx_incl E L (p ◁ᵥ ty +:: T) (p ◁ᵥ ty +:: p ◁ᵥ ty +:: T)
      (λ post '(a -:: al), post (a -:: a -:: al)).
  Proof.
    split; [by intros ??? [??]|].
    iIntros (??[a al]???) "_ _ _ _ _ _ $ /=[p T] Obs !>".
    iDestruct (tctx_val_elim with "p") as "(%v & %Hp & %w & %d & [-> %Hw] & #⧖ & #Gho)".
    iExists (a -:: a -:: al). iFrame "Obs T".
    iSplitR; by iApply (tctx_val_intro with "⧖ Gho").
  Qed.

  (** An integer literal. *)
  Lemma type_val_int_instr it (z: Z) E L I :
    int_in_range it z →
    typed_instr E L I +[] (MLit (VInt z)) (λ v, +[v ◁ᵥ int_ty it]) (λ post _, post -[z]).
  Proof.
    iIntros (Hz ?????) "_ _ _ _ _ _ $$ _ Obs". iMod persistent_time_receipt_0 as "⧖".
    iApply wp_value. iExists -[z]. iFrame "Obs". iSplit; [|done].
    rewrite tctx_val_val. iExists 0%nat. iFrame "⧖". iPureIntro. by apply int_ty_val.
  Qed.

  (** The unit value [()]: an empty tuple. *)
  Lemma type_val_unit_instr E L I :
    typed_instr E L I +[] (MkTuple []) (λ v, +[v ◁ᵥ ()]) (λ post _, post -[()]).
  Proof.
    iIntros (?????) "_ _ _ _ _ _ $$ _ Obs". iMod persistent_time_receipt_0 as "⧖".
    eapply (tac_wp_pure []); [apply (pure_mk_tuple [])|done|tc_solve|simpl; iApply wp_value].
    iExists -[()]. iFrame "Obs". iSplit; [|done].
    rewrite tctx_val_val. iExists 0%nat. by iFrame "⧖".
  Qed.

  (** Evaluating a value, with its ownership (whose cells may be in transit). *)
  Lemma wp_val_own {𝔄} E tid p (ty: type 𝔄) x Φ :
    tctx_elt_interp tid (p ◁ᵥ ty) x -∗
    (∀ w, val_own ty x tid (MLitV w) -∗ Φ (MLitV w)) -∗ WP p @ E {{ Φ }}.
  Proof.
    iIntros "(%v & %Hp & Own) ToΦ". iDestruct "Own" as (w d fv [-> Hx]) "Own".
    iApply (wp_wand with "[]"); [by iApply wp_eval_path|].
    iIntros (? ->). iApply "ToΦ". iExists w, d, fv. by iFrame.
  Qed.

  (** A variant value: the payload (which may contain cells) with the index of the
      variant. *)
  Lemma type_mk_variant_val_instr {EL 𝔄l} (tyl: typel 𝔄l) (i: fin (length 𝔄l)) (t: Z) p E L I :
    t = Z.of_nat (fin_to_nat i) →
    typed_instr E L I +[p ◁ᵥ tyl +!! i] (MkVariant t p) (λ v, +[v ◁ᵥ enum_ty EL tyl])
      (λ post '-[a], post -[pinj i a]).
  Proof.
    iIntros (-> tid post mask iκs [a []]) "_ _ _ _ _ _ $$ [p _] Obs".
    wp_bind p. iApply (wp_val_own with "p"). iIntros (w) "Own".
    wp_pure _. iExists -[pinj i a]. iSplitR "Obs".
    - iSplit; [|done]. iExists _. iSplit; [by rewrite eval_path_of_val|]. by iApply val_own_pinj.
    - iApply proph_obs_impl; [|done]=> π. by apply.
  Qed.

  Local Lemma wp_mk_struct_val {𝔄l} (tyl: typel 𝔄l) (pl: plistc path 𝔄l) ws al tid E Φ :
    tctx_interp tid (hzip_with (λ _ ty q, q ◁ᵥ ty) tyl pl) al -∗
    (∀ ws', fields_val_own tyl tid al ws' -∗ WP MkTuple (MLit <$> (ws ++ ws')) @ E {{ Φ }}) -∗
    WP MkTuple ((MLit <$> ws) ++ pl) @ E {{ Φ }}.
  Proof.
    revert ws. induction tyl as [|𝔄 𝔄l ty tyl IH]; intros ws.
    { iIntros "_ Wp". iSpecialize ("Wp" $! [] with "[//]"). by rewrite !app_nil_r. }
    destruct pl as [p pl], al as [a al]. iIntros "[p pl] Wp".
    have ->: MkTuple ((MLit <$> ws) ++ p :: pl) = fill_item (MkTupleCtx (MLitV <$> ws) pl) p.
    { by rewrite /= -list_fmap_compose. }
    iApply wp_bind. iApply (wp_val_own with "p"). iIntros (w) "Own".
    have ->: fill_item (MkTupleCtx (MLitV <$> ws) pl) (MLitV w) =
      MkTuple ((MLit <$> (ws ++ [w])) ++ pl).
    { by rewrite /= -list_fmap_compose fmap_app -assoc. }
    iApply (IH with "pl"). iIntros (ws') "Own'". rewrite -assoc /=.
    iApply ("Wp" $! (w :: ws')). iFrame.
  Qed.

  (** A struct value, from its fields (which may contain cells). *)
  Lemma type_mk_struct_val_instr {𝔄l} L (tyl: typel 𝔄l) (pl: plistc path 𝔄l) el E L' I :
    IntoPlistc el pl →
    typed_instr E L' I (hzip_with (λ _ ty q, q ◁ᵥ ty) tyl pl) (MkTuple el)
      (λ v, +[v ◁ᵥ struct_ty L tyl]) (λ post al, post -[al]).
  Proof.
    move=> ->. iIntros (tid post mask iκs al) "_ _ _ _ _ _ $$ T Obs".
    iApply (wp_mk_struct_val _ _ [] with "T"). iIntros (ws) "Own".
    iMod (val_own_struct L with "Own") as "Own".
    eapply (tac_wp_pure []); [apply (pure_mk_tuple ws)|done|tc_solve|simpl; iApply wp_value].
    iExists -[al]. iFrame "Obs". iSplit; [|done]. iExists _. iSplit; [by rewrite eval_path_of_val|].
    done.
  Qed.

  (** Reading the pointee of a box of a [Copy] type: a typed [Load]. *)
  Lemma type_load_own_ty_copy_instr {𝔄} n (ty: type 𝔄) p E L I :
    Copy ty → lctx_lft_alive E L (ty_lft ty) →
    typed_instr E L I +[p ◁ᵥ own_ty n ty] (Load Na1Ord (ty_mty ty) p)
      (λ v, +[p ◁ᵥ own_ty n ty; v ◁ᵥ ty]) (λ post '-[a], post -[a; a.2]).
  Proof.
    intros Hcopy0 Alv. assert (NoCell 𝔄) by exact (copy_nocell ty). revert Hcopy0.
    have ? := nocell_sized 𝔄 _.
    iIntros (? tid post mask iκs [[[l fbs] x] []]) "#LFT #LCNT #TIME _ _ #E L $ [p _] Obs".
    iDestruct (Alv with "LCNT L E") as "#Alv".
    wp_bind p. iApply (wp_val with "p"). iIntros (w d Hp Hw) "#⧖ Own".
    inv_ptr_val Hw. cbn [of_val].
    destruct d as [|d]; [done|].
    iEval (rewrite /= vbytes_frz_sized ?own_blk_sized ?own_al_sized ty_vsize_sized ty_vvalid_sized) in "Own".
    iDestruct "Own" as "(Bytes & Free & Gho)".
    iDestruct (bytes_frz_val with "Bytes") as %[v Hv].
    iDestruct (bytes_frz_plain with "Bytes") as "(Hbs & %Hfbs & %Hbs & %Hal)"; [done|].
    iApply (wp_persistent_time_receipt with "TIME ⧖"); [done|]. iIntros "£ _".
    iDestruct (lc_weaken (1 + S (S d)) with "£") as "[£ £c]"; [rewrite /advance_credits; nia|].
    iMod (lc_fupd_elim_later with "£ Gho") as "#Gho".
    iDestruct (ty_check_upd_val ty (⊤ ∖ ↑advN) x d (S d) tid (llctx_interp L) v
      with "LFT [] L £c Gho") as "Chk"; [solve_ndisj|done|by iIntros|].
    iApply wp_fupd. iApply (wp_load_na_chk with "[$Hbs $Chk]"); [done|by eapply ty_bytes_decode|].
    iIntros "!> [Hbs [L _]] !>". iExists -[((l, fbs), x); x]. iFrame "Obs L". simpl.
    iDestruct (ty_gho_own_depth_mono _ d (S d) (S d) (S d) with "Gho") as "[#Gho' _]"; [lia..|].
    iSplitL "Hbs Free".
    - iExists _. iSplit; [done|].
      rewrite -(val_own_intro_sep _ _ _ _ (VPtr l) (S d)); [|done|by eapply (syn_val_box_valid ((l, fbs), x))].
      rewrite /= vbytes_frz_sized ?own_blk_sized ?own_al_sized ty_vsize_sized ty_vvalid_sized. iFrame "⧖ Free".
      iSplitL "Hbs"; [iApply bytes_frz_plain; [done|]; by iFrame|]. done.
    - iSplit; [|done]. iExists _. iSplit; [done|]. rewrite -(val_own_intro_sep _ _ _ _ v (S d)); [|done|done].
      iFrame "⧖ Gho'".
  Qed.

  (** Writing the pointee of a box with a typed [Store] of a value: the box has the new value
      at the bytes [fb] written by the store ([syn_sbytes]; for a type without cells, the plain
      bytes of its encoding, [syn_venc]); the old pointee is dropped (its cells are forgotten). *)
  Lemma type_store_own_ty_instr {𝔄} n (ty: type 𝔄) p q E L I :
    typed_instr E L I +[p ◁ᵥ own_ty n ty; q ◁ᵥ ty] (Store Na1Ord (ty_mty ty) p q)
      (λ _, +[p ◁ᵥ own_ty n ty])
      (λ post '-[a; y], λ mask π, ∀ fb, (syn_nocell 𝔄 → syn_venc y = Some fb) →
        syn_sbytes y fb → post -[((a.1.1, fb), y)] mask π).
  Proof.
    iIntros (tid post mask iκs [[[l bs] x] [y []]]) "_ _ #TIME _ _ _ $ I (p & q & _) Obs".
    iDestruct (invctx_interp_gcells with "I") as "[#GC $]".
    iDestruct "q" as (vq Hq v d' fv [-> Hfv]) "(Hc & #⧖' & Gho)".
    iDestruct (val_cells_wf with "Hc") as %Hwf.
    have ?: Sized 𝔄 by apply (val_wf_sized v); rewrite (ty_mty_eq ty).
    wp_bind p. iApply (wp_val with "p"). iIntros (w d Hp Hw) "#⧖ Own".
    inv_ptr_val Hw. cbn [of_val].
    wp_bind q. iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->".
    iCombine "⧖ ⧖'" as "⧖m".
    iApply (wp_persistent_time_receipt with "TIME ⧖m"); [solve_ndisj|]. iIntros "£ #⧖S".
    iDestruct (lc_weaken 1 with "£") as "£"; [rewrite /advance_credits; lia|].
    destruct d as [|d]; [done|].
    iEval (rewrite /= vbytes_frz_sized ?own_blk_sized ?own_al_sized ty_vsize_sized ty_vvalid_sized) in "Own".
    iDestruct "Own" as "(Bytes & Free & _)".
    iDestruct (bytes_frz_aligned with "Bytes") as %Hal.
    iDestruct (bytes_frz_own with "Bytes") as "Bytes".
    iMod (bytes_own_forget with "GC £ Bytes") as (bs0) "[Hbs %Hlen]"; [solve_lazyE|].
    iApply wp_fupd.
    iApply (wp_val_cells_store_frz with "[$Hbs $Hc]"); [solve_lazyE|done|done|done|].
    iIntros "!>" (fb) "[Bytes %Hc]".
    iEval (rewrite -vbytes_frz_sized) in "Bytes".
    iDestruct (vbytes_frz_vfbytes_ok with "Bytes") as %Hok.
    iEval (rewrite vbytes_frz_sized) in "Bytes".
    rewrite -(ty_fval_eq ty) in Hfv.
    have Hsb : syn_sbytes y fb.
    { split; [done|]. intros fv' Hfv'. rewrite Hfv in Hfv'. by injection Hfv' as <-. }
    have Hvenc : syn_nocell 𝔄 → syn_venc y = Some fb.
    { intros Hnc. rewrite (syn_sbytes_nocell (NoCell0:=Hnc) y fb Hsb) /syn_cfbytes /syn_venc Hfv.
      rewrite syn_fval_nocell // in Hfv. apply fmap_Some in Hfv as (w0 & -> & ->).
      by rewrite fv_fbytes_lift. }
    iDestruct (ty_gho_own_depth_mono _ d' d' (S d `max` d') (S (S d `max` d')) with "Gho")
      as "[Gho _]"; [lia..|].
    iModIntro. iExists -[((l, fb), y)]. iSplitR "Obs".
    - iSplit; [|done]. iExists _. iSplit; [done|].
      rewrite -(val_own_intro_sep _ _ _ _ (VPtr l) (S (S d `max` d'))); [|done|].
      2:{ by eapply (syn_val_box_valid ((l, fb), y)). }
      rewrite /= vbytes_frz_sized ?own_blk_sized ?own_al_sized ty_vsize_sized ty_vvalid_sized.
      rewrite (vptr_ok_sized_eq l y x). iFrame "⧖S Free Bytes Gho".
    - iApply (proph_obs_impl with "Obs"). intros π Hπ. by apply Hπ.
  Qed.

  (** Resolving a value. *)
  Lemma type_resolve_val_instr {𝔄} p (ty: type 𝔄) Φ E L I :
    resolve E L ty Φ →
    typed_instr E L I +[p ◁ᵥ ty] Skip (λ _, +[]) (λ post '-[a], λ mask π, Φ a π → post -[] mask π).
  Proof.
    iIntros (Rslv ????[?[]]) "LFT LCNT #TIME PROPH UNIQ E L I /=[(%v & %Hp & %w & %d & %fv & _ & _ & ⧖ & tygho) _] Obs".
    iMod (llctx_interp_make_guarded with "L") as (γ) "[H1 [H2 [#Ghalf #Halfback]]]". { solve_ndisj. }
    iDestruct (Rslv _ (⊤∖↑advN) with "LFT LCNT PROPH UNIQ TIME E Ghalf H1 tygho") as "Upd"; [solve_ndisj|].
    iApply (wp_persistent_time_receipt with "TIME ⧖"); [solve_ndisj|]. iIntros "£ ⧖S".
    iMod "Upd".
    iMod (lc_step_fupdN_elim_later with "[£] Upd") as "Upd".
    { iApply (lc_weaken with "£"). unfold advance_credits. lia. }
    iMod "Upd" as "[Obs' H1]".
    iDestruct ("Halfback" with "H1 H2") as "L". iMod (fupd_mask_mono with "L") as "L". { solve_ndisj. }
    wp_seq.
    iExists -[]. iCombine "Obs Obs'" as "?".
    rewrite left_id. iFrame "L I". iApply proph_obs_impl; [|done]=>/= ?[Imp ?]. by apply Imp.
  Qed.

  (** Branching on a boolean value: [if:] cases on the MiniRust boolean. *)
  Lemma type_if_val {𝔄l 𝔅l ℭ} p (T: tctx 𝔄l) (T': tctx 𝔅l) e1 e2 tr1 tr2 trx E L I
      (C: cctx ℭ) :
    tctx_extract_ctx E L +[p ◁ᵥ bool_ty] T T' trx →
    typed_body E L I C T' e1 tr1 -∗ typed_body E L I C T' e2 tr2 -∗
    typed_body E L I C T (if: p then e1 else e2)
      (trx ∘ (λ post '(b -:: vl), if b then tr1 post vl else tr2 post vl)).
  Proof.
    iIntros (?) "e1 e2". iApply typed_body_tctx_incl; [done|]=>/=.
    iIntros (?[b ?]???) "/= #LFT #LCNT #TIME #PROPH #UNIQ #E L I C [p T] Obs".
    wp_bind p. iApply (wp_val with "p"). iIntros (w d _ Hw) "_ _".
    inv_ptr_val Hw.
    destruct b; wp_if.
    - iApply ("e1" with "LFT LCNT TIME PROPH UNIQ E L I C T").
      iApply (proph_obs_impl with "Obs"). intros π. done.
    - iApply ("e2" with "LFT LCNT TIME PROPH UNIQ E L I C T").
      iApply (proph_obs_impl with "Obs"). intros π. done.
  Qed.

End value_rules.
