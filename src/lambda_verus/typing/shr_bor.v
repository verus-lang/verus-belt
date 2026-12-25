From lrust.typing Require Export type.
From lrust.typing Require Import programs lft_contexts own value_ctx.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

(** * Shared references to bytes

[&shr{κ} ty] is a shared reference: its ownership is a guard, by [@[κ]], of
bytes at the referent that represent its value, with their fancy bytes fixed outside the
guard ([bytes_shr], [typing/own.v]: the bytes outside the cells of the referent cannot
change while it is shared), together with the
sharing predicate of [ty] at [κ]. A reader loads the bytes
with the guarded byte load [wp_load_na_guarded_gen] ([wp_shr_ty_load]): for a value
with a MiniRust value they are plain bytes, the same at each opening of the guard
([bytes_grd_view]), that decode to the value of [x].
Its sharing predicate is the default one. *)

Implicit Type 𝔄 𝔅: syn_type.

Section shr_ty.
  Context `{!typeG Σ}.

  (** The bytes at [l] represent [x], under a guard of [@[κ]] with [n] laters (with their
      fancy bytes fixed, [vbytes_shr]: at the value-dependent MiniRust type, for a slice). *)
  Definition shr_ty_own {𝔄} (κ: lft) (n: nat) (ty: type 𝔄) (l: thin_ptr) (x: ~~𝔄) : iProp Σ :=
    vbytes_shr κ n ty l x.

  Lemma shr_ty_own_sized {𝔄} `{!Sized 𝔄} κ n (ty: type 𝔄) l x :
    shr_ty_own κ n ty l x ⊣⊢ bytes_shr κ n ty l x.
  Proof. apply vbytes_grd_sized. Qed.

  Global Instance shr_ty_own_persistent {𝔄} κ n (ty: type 𝔄) l x :
    Persistent (shr_ty_own κ n ty l x).
  Proof. apply _. Qed.

  Lemma shr_ty_own_same {𝔄} κ n (ty ty': type 𝔄) l x :
    shr_ty_own κ n ty l x ⊣⊢ shr_ty_own κ n ty' l x.
  Proof. by rewrite /shr_ty_own (vbytes_grd_same _ _ _ ty ty'). Qed.

  (** A zero-sized value with a MiniRust value: its bytes are trivially owned, so the
      reference can be at any valid location. *)
  Lemma shr_ty_own_zst {𝔄} κ n (ty: type 𝔄) l x :
    ptr_valid l → ty_bsize ty = 0 → ty_align ty = 1 → is_Some (ty.(ty_val) x) →
    ⊢ shr_ty_own κ n ty l x.
  Proof.
    intros Hl Hz Ha [v Hv]. have ? : Sized 𝔄 by apply (syn_val_sized x v); rewrite (ty_val_eq ty).
    rewrite shr_ty_own_sized. iSplit; [by rewrite Hz|]. iExists [].
    iApply (guards_weaken_rhs_wand with "[]"); [iApply guards_true|].
    iIntros "!> _". rewrite (bytes_frz_plain _ _ _ _ _ Hv) /=. iSplitL; [|by iIntros].
    rewrite heap_mapsto_bytes_nil. iSplit; [done|].
    iPureIntro. split; [done|]. split; [|rewrite /ty_align in Ha; rewrite Ha; apply thin_ptr_aligned_1]. exists v. split; [done|].
    have Hwf := ty_val_wf _ _ _ Hv.
    have Hdec := decode_encode_value _ _ (ty_mty_wf ty) Hwf.
    have Hlen := length_encode_value ((ty_mty ty)) v.
    rewrite /ty_bsize in Hz. rewrite Hz in Hlen.
    apply nil_length_inv in Hlen. by rewrite Hlen in Hdec.
  Qed.

  (** A zero-sized value of alignment 1 has the alignment fact at any location. *)
  Lemma vptr_ok_zst {𝔄} (ty: type 𝔄) l x :
    ty_align ty = 1 → is_Some (ty.(ty_val) x) → ⊢ vptr_ok l x.
  Proof.
    intros Ha [v Hv]. have Hs : Sized 𝔄 by apply (syn_val_sized x v); rewrite (ty_val_eq ty).
    rewrite vptr_ok_sized // -(ty_align_eq ty) Ha. iPureIntro. apply thin_ptr_aligned_1.
  Qed.

  Lemma shr_ty_own_mono {𝔄} κ n n' (ty: type 𝔄) l x :
    n ≤ n' → shr_ty_own κ n ty l x -∗ shr_ty_own κ n' ty l x.
  Proof.
    iIntros (?) "G". by iApply (vbytes_grd_later_mono with "G").
  Qed.

  (** The pointer type of [at_thin_ptrₛ 𝔄] is a shared reference, or a pointer type that is not
      checked. *)
  Lemma at_thin_ptr_pt_cases 𝔄 pi :
    at_thin_ptr_pt 𝔄 pi = PTRef Immutable pi ∨ ∀ σ l m, check_ptr σ (at_thin_ptr_pt 𝔄 pi) l m.
  Proof. destruct 𝔄; first [by left|by right]. Qed.

  Program Definition shr_ty {𝔄} (κ: lft) (ty: type 𝔄) : type (at_thin_ptrₛ 𝔄) :=
    @ty_of_st _ _ ((at_thin_ptrₛ 𝔄)) ({|
    st_lfts := κ :: ty.(ty_lfts);
    st_E := ty.(ty_E) ++ ty_outlives_E ty κ;
    st_gho x d g tid := [S(d') := d]
      ⌜ty_vvalid ty x.1 x.2⌝ ∗ vptr_ok x.1 x.2 ∗ shr_ty_own κ (g+1) ty x.1 x.2 ∗
      ty.(ty_shr) κ (snd x) d' g tid;
  |}%I : simple_type (at_thin_ptrₛ 𝔄)).
  Next Obligation.
    intros. iIntros "#A". destruct d. { done. } unfold by_succ.
    destruct d'. { lia. }
    iDestruct "A" as "(%Hv & Vp & Pt & Shr)". iSplit; [done|]. iFrame "Vp". iSplit.
    { iApply (shr_ty_own_mono with "Pt"). lia. }
    iApply ty_shr_depth_mono; last by iFrame "Shr". { lia. } { lia. }
  Qed.
  Next Obligation.
    intros 𝔄 κ ty κ0 x n d g tid R.
    iIntros "LFT #Incl #Gho".
    (* At depth 0 the ownership is [False]: its guard guards any token. *)
    destruct d as [|d].
    { iIntros "_ #G". iApply proph_grd_of_toks. iIntros (ζ _). rewrite /by_succ /=.
      leaf_goal laters to (n + 0); [lia|].
      iApply (guards_transitive_additive with "G []"). iApply guards_false. }
    rewrite /by_succ.
    iApply (bi.laterN_le (S (g + d * (g + 2)))); [nia|]. iNext.
    iDestruct "Gho" as "(_ & _ & Phys & Shr)".
    iDestruct (ty_shr_lft_mono0 ty κ κ0 with "[] Shr") as "#Shr0".
    { iApply (llftl_incl_trans with "Incl []"). iApply llftl_intersect_incl_l. }
    rewrite (bi.laterN_add g (d * (g + 2))). iNext g.
    iDestruct (ty_shr_guard_proph ty κ0 (snd x) n d g tid R with "LFT [] Shr0")
      as "InnerGuardProph".
    { iApply (llftl_incl_trans with "Incl []"). iApply llftl_intersect_incl_r. }
    iDestruct (proph_grd_laterN_map _ _ _ _ (λ a, (x.1, a)) _ (vπ x) with "InnerGuardProph")
      as "GP"; [done|].
    iNext. iIntros "#Rκ _". iApply proph_grd_mono; [|by iApply "GP"]. lia.
  Qed.
  Next Obligation. solve_vtable_nil. Qed.
  (* The check of the pointer: for a [Freeze] referent, the guard of its bytes is opened
     twice simultaneously (closed at once, without laters), and its bytes are live under the
     [g+1] laters of the guard. *)
  Next Obligation.
    intros 𝔄 κ ty E [l x] [|d] g tid G σ fv v' ? Hfv Hag; iIntros "#LFT #Gκ G σ #Own";
      [by iDestruct "Own" as "[]"|].
    destruct (syn_fval_agree_nocell _ _ _ Hfv Hag ltac:(done)) as (v & Hv & Hcv).
    iApply (fupd_mono _ _ ((▷^(S g) ◇ ⌜check_value σ (syn_mty (at_thin_ptrₛ 𝔄)) v⌝) ∗ G ∗ heap_ctx σ)%I).
    { iIntros "(H & $ & $)". iApply (laterN_except_0_pure_mono with "H"). apply Hcv. }
    iDestruct "Own" as "(%Hvv & Vp & Pt & _)".
    apply syn_val_at_thin_ptr_gen in Hv as (-> & _ & _). cbn [fst snd] in *.
    change (syn_mty (at_thin_ptrₛ 𝔄)) with (MPtr (at_thin_ptr_pt 𝔄 (syn_pointee (syn_meta 𝔄) (syn_inhabited 𝔄) (syn_freeze 𝔄)))).
    rewrite check_value_ptr_value.
    destruct (at_thin_ptr_pt_cases 𝔄 (syn_pointee (syn_meta 𝔄) (syn_inhabited 𝔄) (syn_freeze 𝔄)))
      as [Hpt|Htr]; [|iFrame; iApply laterN_except_0_pure_intro; apply Htr]. rewrite Hpt /=.
    iAssert (|={E}=> (▷^(S g) ◇ ⌜syn_freeze 𝔄 = true →
      ∀ i : Z, (0 ≤ i < Z.of_nat (ty_vsize ty x))%Z → thin_ptr_alive σ (l +ₗ i)⌝) ∗ G ∗ heap_ctx σ)%I
      with "[G σ]" as ">(#Ha & G & σ)".
    { destruct (syn_freeze 𝔄) eqn:Hf; [|iFrame; by iApply laterN_except_0_pure_intro].
      iDestruct "Pt" as "[_ [%fbs Pt]]".
      iDestruct ("Gκ" with "[%]") as "Gκ0"; [simpl; lia|].
      iDestruct (guards_transitive with "Gκ0 []") as "Gκ'"; [iApply llftl_intersect_incl_l|].
      iDestruct (guards_transitive_right with "Gκ' Pt") as "GP".
      iMod (lguards_open_two_simultaneously with "GP GP G") as (T) "(T & Op & _ & Close)";
        [solve_ndisj|].
      iAssert (▷^(S g) ◇ ⌜true = true →
        ∀ i : Z, (0 ≤ i < Z.of_nat (ty_vsize ty x))%Z → thin_ptr_alive σ (l +ₗ i)⌝)%I
        with "[T Op σ]" as "#Ha".
      { iDestruct ("Op" with "T") as "Op".
        iNext. iNext. iMod "Op" as "[Frz _]".
        iDestruct (vbytes_frz_alive with "σ Frz") as %Ha; [by rewrite Hf|].
        iModIntro. by iIntros "!%". }
      iMod ("Close" with "T") as "$". by iFrame "Ha σ". }
    iAssert ⌜(syn_freeze 𝔄 = true →
      ∀ i : Z, (0 ≤ i < Z.of_nat (ty_vsize ty x))%Z → thin_ptr_alive σ (l +ₗ i)) →
      check_safe_ptr σ (syn_freeze 𝔄) (syn_pointee (syn_meta 𝔄) (syn_inhabited 𝔄) (syn_freeze 𝔄))
        l (pm_mval (syn_pmeta x))⌝%I as %Himp.
    { rewrite bi.pure_impl_forall. iIntros (Hl).
      by iApply (check_safe_ptr_intro ty σ (syn_freeze 𝔄) with "σ Vp"). }
    iModIntro. iFrame "G σ". iApply (laterN_except_0_pure_mono with "Ha").
    intros Hl. by apply Himp.
  Qed.

  Global Instance shr_ty_ne {𝔄} κ : NonExpansive (@shr_ty 𝔄 κ).
  Proof.
    move=> n ty ty' Eqv. apply ty_of_st_ne. constructor; simpl.
    - f_equal. by eapply ty_lfts_ne.
    - f_equal; [by eapply ty_E_ne|by eapply ty_outlives_E_ne].
    - move=> [l x] [|d] g tid //=. rewrite (shr_ty_own_same κ _ ty ty').
      rewrite (ty_vvalid_same ty ty'). do 3 f_equiv. by eapply ty_shr_ne.
  Qed.
End shr_ty.

Notation "&shr{ κ }" := (shr_ty κ) (format "&shr{ κ }") : lrust_type_scope.

Section shr_ty_rules.
  Context `{!typeG Σ}.

  (** A shared reference is at a valid range of addresses. *)
  Lemma shr_ty_gho_vvalid {𝔄} κ (ty: type 𝔄) l x d g tid :
    (&shr{κ} ty).(ty_gho_own) (l, x) d g tid -∗ ⌜ty_vvalid ty l x⌝.
  Proof. destruct d as [|d]; [by iIntros "[]"|]. by iIntros "(% & _)". Qed.

  (** A shared reference has the alignment and the vtables of its referent. *)
  Lemma shr_ty_gho_vptr_ok {𝔄} κ (ty: type 𝔄) l x d g tid :
    (&shr{κ} ty).(ty_gho_own) (l, x) d g tid -∗ vptr_ok l x.
  Proof. destruct d as [|d]; [by iIntros "[]"|]. by iIntros "(_ & $ & _)". Qed.

  Lemma shr_ty_gho_valid {𝔄} `{!Sized 𝔄} κ (ty: type 𝔄) l x d g tid :
    (&shr{κ} ty).(ty_gho_own) (l, x) d g tid -∗ ⌜ptr_valid_range l (ty_bsize ty)⌝.
  Proof. rewrite -(ty_vvalid_sized ty l x). apply shr_ty_gho_vvalid. Qed.

  Lemma shr_ty_copy {𝔄} κ (ty: type 𝔄) : Copy (&shr{κ} ty).
  Proof.
    split. - apply _. - typeclasses eauto.
    - intros. by apply copy_shr_st.
  Qed.

  (** [&T: Sync] and [&T: Send] when [T: Sync]: the ownership of [&shr{κ} ty] is the guard of
      the bytes (which does not depend on the thread) and the sharing predicate of the
      referent. *)
  Global Instance shr_sync {𝔄} κ (ty: type 𝔄) : Sync ty → Sync (&shr{κ} ty).
  Proof.
    move=> Hsync. apply sync_st. move=> tid tid' [l x] [|d] g; [done|].
    simpl. destruct (Hsync tid tid' x d g) as (_ & _ & Hs). by rewrite Hs.
  Qed.

  Global Instance shr_send {𝔄} κ (ty: type 𝔄) : Sync ty → Send (&shr{κ} ty).
  Proof. move=> ?. by apply sync_send, shr_sync. Qed.

  (** Loading the referent, given a guard [G] of [@[κ]]: a typed [Load] of [ty_mty ty]
      returns the value of the referent. *)
  Lemma wp_shr_ty_load {𝔄} κ (ty: type 𝔄) l x v d g tid G E Q :
    ↑naN ⊆ E → ty.(ty_val) x = Some v →
    {{{ (&shr{κ} ty).(ty_gho_own) (l, x) (S d) g tid ∗ (G &&{↑NllftG}&&> @[κ]) ∗ G ∗
        £(2*(g+1)) ∗ check_upd E (ty_mty ty) v True Q }}}
      Load Na1Ord (ty_mty ty) #l @ E
    {{{ RET MLitV v; G ∗ Q }}}.
  Proof.
    iIntros (? Hv Φ) "(Own & #Gκ & G & £ & Chk) HΦ". rewrite /= /by_succ.
    have ? : Sized 𝔄 by apply (syn_val_sized x v); rewrite (ty_val_eq ty).
    iDestruct "Own" as "(_ & _ & #Pt & _)". rewrite shr_ty_own_sized.
    iDestruct (bytes_grd_view with "Pt") as (bs) "#Pt'"; [done|].
    iApply (wp_load_na_guarded_gen_chk _ _ _ v G (l ↦b bs ∗ ⌜ty_bytes ty x bs ∧ thin_ptr_aligned l (ty_align ty)⌝)
      (λ bs, ty_bytes ty x bs ∧ thin_ptr_aligned l (ty_align ty)) (g+1) Q
      with "[$G $£ $Chk]"); [done|by intros ? [_ ?]|intros ? [??]; by eapply ty_bytes_decode| |done].
    iSplit; [iApply (guards_transitive_additive with "Gκ Pt'")|].
    iIntros "!> [Hbs %Hb]". iExists bs. iFrame "Hbs". iSplit; [done|]. by iIntros "$".
  Qed.
  (** Reading the referent of a [Copy] type through a shared reference: a guarded typed
      [Load]. *)
  Lemma type_load_shr_ty_copy_instr {𝔄} κ (ty: type 𝔄) p E L I :
    Copy ty → lctx_lft_alive E L κ → lctx_lft_alive E L (ty_lft ty) →
    typed_instr E L I +[p ◁ᵥ &shr{κ} ty] (Load Na1Ord (ty_mty ty) p)
      (λ v, +[p ◁ᵥ &shr{κ} ty; v ◁ᵥ ty]) (λ post '-[a], post -[a; a.2]).
  Proof.
    intros Hcopy0. assert (NoCell 𝔄) by exact (copy_nocell ty). revert Hcopy0.
    iIntros (? Alv Alvty tid post mask iκs [[l x] []]) "#LFT #LCNT #TIME _ _ #E L $ [p _] Obs".
    iDestruct (Alvty with "LCNT L E") as "#Alvty".
    wp_bind p. iApply (wp_val with "p"). iIntros (w d Hp Hw) "#⧖ #Own".
    inv_ptr_val Hw. cbn [of_val].
    destruct d as [|d]; [done|]. rewrite /= /by_succ.
    iDestruct "Own" as "(%Hvr0 & #Vp & #Pt & #Shr)". iEval (rewrite shr_ty_own_sized) in "Pt".
    iDestruct (copy_shr with "Shr") as "#GOwn".
    iDestruct (Alv with "LCNT L E") as "#Alv".
    iMod (llctx_interp_make_guarded_lft with "Alv L") as (γ)
      "(H1 & H2 & #Gh & #Gκ & #Back)"; [solve_ndisj|].
    iApply (wp_persistent_time_receipt with "TIME ⧖"); [done|]. iIntros "£ _".
    iDestruct (lc_weaken ((S d + 1) + 2 * (S d + 1) + S (S d)) with "£") as "[[£1 £2] £c]";
      [rewrite /advance_credits; nia|].
    iDestruct (guards_transitive_right with "Gκ GOwn") as "GO".
    iAssert (|={⊤ ∖ ↑advN}=> fractional.half γ ∗ ty.(ty_gho_own) x d (S d) tid)%I
      with "[H1 £1]" as ">[H1 #Gho]".
    { iMod (guards_open_later with "GO H1") as "Open"; [solve_ndisj|].
      iMod (lc_fupd_elim_laterN with "£1 Open") as ">[#Gho Close]".
      iMod ("Close" with "Gho") as "$". by iModIntro. }
    destruct (ty_val ty x) as [v|] eqn:Hv; last first.
    { iDestruct "Pt" as "[_ [%fbs Pt]]".
      iDestruct (guards_transitive_additive with "Gκ Pt") as "GP".
      iAssert (|={⊤ ∖ ↑advN}=> ⌜False⌝)%I with "[H1 £2]" as ">%Hf"; [|done].
      iMod (guards_open_later with "GP H1") as "Open"; [solve_ndisj|].
      iDestruct (lc_weaken (0 + S (d + 1)) with "£2") as "£2"; [lia|].
      iMod (lc_fupd_elim_laterN with "£2 Open") as ">[Bytes _]".
      iDestruct (bytes_frz_own with "Bytes") as "Bytes".
      iDestruct (bytes_own_val with "Bytes") as %[? ?]. congruence. }
    iDestruct (ty_check_upd_val ty (⊤ ∖ ↑advN) x d (S d) tid (fractional.half γ) v
      with "LFT [] H2 £c Gho") as "Chk"; [solve_ndisj|done| |].
    { iIntros (_). iApply (guards_transitive with "Gh Alvty"). }
    iApply wp_fupd. iApply (wp_shr_ty_load κ ty l x v d (S d) tid (fractional.half γ)
      with "[$H1 $£2 $Chk]"); [solve_ndisj|done| |].
    { iFrame "Gκ". rewrite /= /by_succ shr_ty_own_sized. iFrame "Vp Pt Shr". done. }
    iIntros "!> [H1 [H2 _]]". iMod (fupd_mask_mono with "(Back H1 H2)") as "$"; [solve_ndisj|].
    iModIntro. iExists -[(l, x); x]. iFrame "Obs".
    iDestruct (ty_gho_own_depth_mono _ d (S d) (S d) (S d) with "Gho") as "[#Gho' _]"; [lia..|].
    iSplitR; [|iSplit; [|done]].
    - iExists _. iSplit; [done|]. rewrite -(val_own_intro_sep _ _ _ _ (VPtr l) (S d)); [|done|by eapply syn_val_at_thin_ptr_valid]. iFrame "⧖".
      rewrite /= /by_succ shr_ty_own_sized. iFrame "Vp Pt Shr". done.
    - iExists _. iSplit; [done|]. rewrite -(val_own_intro_sep _ _ _ _ v (S d)); [|done|done]. by iFrame "⧖ Gho'".
  Qed.
End shr_ty_rules.
