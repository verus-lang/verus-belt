From lrust.typing Require Export type.
From lrust.typing Require Import programs.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

Class IntoVecVal {n} (el: list expr) (vl: vec val n) :=
  into_vec_val: el = map of_val vl.

Global Instance into_vec_val_nil: IntoVecVal [] [#].
Proof. done. Qed.

Global Instance into_vec_val_cons {n} e v el (vl: _ n) :
  IntoVal e v → IntoVecVal el vl → IntoVecVal (e :: el) (v ::: vl).
Proof. by move=>/= <-->. Qed.

Section typing.
  Context `{!typeG Σ}.

  (** Jumping to and defining a continuation. *)

  Lemma type_jump {𝔄l 𝔅l ℭl 𝔇 n} (T': vec val n → tctx 𝔅l) k el
      (vl: vec val n) tr trx tr_res Φ E L (T: tctx 𝔄l) (Tx: tctx ℭl) (I: invctx) (C: cctx 𝔇) :
    IntoVecVal el vl → k ◁cont{L, I, T'} tr ∈ C →
    tctx_extract_ctx E L (T' vl) T Tx trx → resolve_tctx E L Tx Φ →
    tr_res ≡ trx ∘ (λ post bcl mask π, let '(bl, cl) := psep bcl in Φ cl π (tr post bl mask π)) →
    ⊢ typed_body E L I C T (jump: k el)
        tr_res.
  Proof.
    move=> -> ? TT' Rslv Htr_res.
    iApply typed_body_impl.
    { move => ???? Hpre.
      rewrite /equiv in Htr_res.
      apply Htr_res in Hpre.
      exact Hpre. }
    iApply typed_body_tctx_incl; [done|]. iIntros (? bcπl ?).
    move: (papp_ex bcπl)=> [?[?->]]. iIntros (post ?) "#LFT #LCNT #TIME #PROPH #UNIQ E L I C /=[T' Tx] Obs".
    iDestruct (Rslv _ (⊤ ∖ ↑advN) with "LFT LCNT PROPH UNIQ TIME E [] L Tx") as "Rslv". { solve_ndisj. }
    { iApply guards_refl. }
    iMod (fupd_mask_mono with "Rslv") as (?) "[⧖ ToObs]". { solve_ndisj. }
    wp_bind Skip.
    iApply (wp_fupd).
    iApply (wp_persistent_time_receipt with "TIME ⧖"); [solve_ndisj|].
    iIntros "£ ⧖S".
    iMod (lc_step_fupdN_elim_later with "[£] ToObs") as "ToObs". {
      iApply (lc_weaken with "£"). unfold advance_credits; lia.
    }
    iMod "ToObs" as "[Obs' L]". iCombine "Obs Obs'" as "#?". wp_seq. iModIntro. wp_seq.
    iApply ("C" with "[%//] L I T' []"). iApply proph_obs_impl; [|done]=>/= ?.
    rewrite papp_sepl papp_sepr. case=> ? Imp. by apply Imp.
  Qed.

  (** Jumping to a continuation whose context is the whole context. *)
  Lemma type_jump_ctx {𝔄l 𝔇 n} (T': vec val n → tctx 𝔄l) k el (vl: vec val n) tr E L
      (I: invctx) (C: cctx 𝔇) :
    IntoVecVal el vl → k ◁cont{L, I, T'} tr ∈ C → ⊢ typed_body E L I C (T' vl) (jump: k el) tr.
  Proof.
    move=> -> ?. iIntros (? xl ? post ?) "_ _ _ _ _ _ L I C T Obs".
    wp_bind Skip. wp_seq. wp_seq.
    iApply ("C" with "[%//] L I T Obs").
  Qed.

  (** A signature of a continuation of arity [n] with result [𝔇]: the lifetime context, the
      invariant context, the type context of the arguments and the transformer of an entry
      of a continuation context. *)
  Record csig 𝔇 n := CSig {
    cs_L: llctx;
    cs_I: invctx;
    cs_Al: syn_typel;
    cs_T: vec val n → tctx cs_Al;
    cs_tr: predl_trans' cs_Al 𝔇;
  }.
  Global Arguments CSig {_ _} _ _ {_} _ _.
  Global Arguments cs_L {_ _} _.
  Global Arguments cs_I {_ _} _.
  Global Arguments cs_Al {_ _} _.
  Global Arguments cs_T {_ _} _ _.
  Global Arguments cs_tr {_ _} _.

  (** The entries of a continuation [k] typed with the signatures [S], one entry per
      signature. *)
  Definition csigs_cctx {𝔇 n} (k: val) (S: list (csig 𝔇 n)) : cctx 𝔇 :=
    (λ s, k ◁cont{s.(cs_L), s.(cs_I), s.(cs_T)} s.(cs_tr)) <$> S.

  Lemma csigs_cctx_elem_of {𝔇 n 𝔅l} k (S: list (csig 𝔇 n)) (C: cctx 𝔇) i L I
      (T: vec val n → tctx 𝔅l) tr :
    S !! i = Some (CSig L I T tr) → k ◁cont{L, I, T} tr ∈ csigs_cctx k S ++ C.
  Proof.
    intros Hi. apply elem_of_app. left. apply elem_of_list_fmap.
    exists (CSig L I T tr). split; [done|]. by eapply elem_of_list_lookup_2.
  Qed.

  Lemma csigs_cctx_interp {𝔇 n} k (S: list (csig 𝔇 n)) (C: cctx 𝔇) tid iκs post :
    cctx_interp tid iκs post C ∧ (∀ s, ⌜s ∈ S⌝ -∗ cctx_elt_interp tid iκs post
      (k ◁cont{s.(cs_L), s.(cs_I), s.(cs_T)} s.(cs_tr))) -∗
    cctx_interp tid iκs post (csigs_cctx k S ++ C).
  Proof.
    iIntros "SC" (c). rewrite elem_of_app elem_of_list_fmap.
    iIntros ([[s [-> ?]]|?]).
    - iDestruct "SC" as "[_ S]". by iApply "S".
    - iDestruct "SC" as "[C _]". by iApply "C".
  Qed.

  (** A continuation typed with several signatures [S]: the body [ec] is typed once per
      signature, and a jump to [k] may use any of them. *)
  Lemma type_cont_norec_multi {𝔄l ℭ} bl (S: list (csig ℭ (length bl)))
        (T: tctx 𝔄l) kb ec e tr E L I (C: cctx ℭ) :
    Closed (kb :b: bl +b+ []) ec → Closed (kb :b: []) e →
    (∀k: val, typed_body E L I (csigs_cctx k S ++ C) T (subst' kb k e) tr) -∗
    ([∧ list] s ∈ S, ∀(k: val) (vl: vec val (length bl)),
      typed_body E s.(cs_L) s.(cs_I) C (s.(cs_T) vl) (subst' kb k $ subst_v bl vl ec) s.(cs_tr)) -∗
    typed_body E L I C T (letcont: kb bl := ec in e) tr.
  Proof.
    iIntros (??) "e ec %%%%% #LFT #LCNT #TIME #PROPH #UNIQ #E L I C T Obs".
    have ->: (rec: kb bl := ec)%E = of_val (rec: _ _ := _) by unlock.
    wp_let. iApply ("e" with "LFT LCNT TIME PROPH UNIQ E L I [ec C] T Obs").
    iApply csigs_cctx_interp. iSplit; [done|]. iIntros (s Hs ???) "L' I' T' Obs".
    wp_rec. iDestruct (big_andL_elem_of with "ec") as "ec"; [done|].
    iApply ("ec" with "LFT LCNT TIME PROPH UNIQ E L' I' C T' Obs").
  Qed.

  Lemma type_cont_norec {𝔄l 𝔅l ℭ} bl (T': vec val (length bl) → tctx 𝔅l) trk
        L' I' (T: tctx 𝔄l) kb ec e tr E L I (C: cctx ℭ) :
    Closed (kb :b: bl +b+ []) ec → Closed (kb :b: []) e →
    (∀k: val, typed_body E L I (k ◁cont{L', I', T'} trk :: C) T (subst' kb k e) tr) -∗
    (∀(k: val) (vl: vec val (length bl)),
      typed_body E L' I' C (T' vl) (subst' kb k $ subst_v bl vl ec) trk) -∗
    typed_body E L I C T (letcont: kb bl := ec in e) tr.
  Proof.
    iIntros (??) "e ec". iApply (type_cont_norec_multi bl [CSig L' I' T' trk] with "e").
    simpl. iSplit; [iExact "ec"|done].
  Qed.

  (** A recursive continuation (a loop head) typed with several signatures [S]: the body [ec]
      is typed once per signature, under the continuation context with [k] at every
      signature (by Löb induction). *)
  Lemma type_cont_multi {𝔄l ℭ} bl (S: list (csig ℭ (length bl)))
        (T: tctx 𝔄l) kb ec e tr E L I (C: cctx ℭ) :
    Closed (kb :b: bl +b+ []) ec → Closed (kb :b: []) e →
    (∀k: val, typed_body E L I (csigs_cctx k S ++ C) T (subst' kb k e) tr) -∗
    □ ([∧ list] s ∈ S, ∀(k: val) (vl: vec val (length bl)),
      typed_body E s.(cs_L) s.(cs_I) (csigs_cctx k S ++ C) (s.(cs_T) vl)
        (subst' kb k $ subst_v bl vl ec) s.(cs_tr)) -∗
    typed_body E L I C T (letcont: kb bl := ec in e) tr.
  Proof.
    iIntros (??) "e #ec %%%%% #LFT #LCNT #TIME #PROPH #UNIQ #E L I C T Obs".
    have ->: (rec: kb bl := ec)%E = of_val (rec: _ _ := _) by unlock.
    wp_let. iApply ("e" with "LFT LCNT TIME PROPH UNIQ E L I [C] T Obs").
    iLöb as "IH". iApply csigs_cctx_interp. iSplit; [done|]. iIntros (s Hs ???) "L' I' T' Obs".
    wp_rec. iDestruct (big_andL_elem_of with "ec") as "ec'"; [done|].
    iApply ("ec'" with "LFT LCNT TIME PROPH UNIQ E L' I' [C] T' Obs"). by iApply "IH".
  Qed.

  (** A continuation value typed with several signatures [S]. *)
  Lemma type_cont_val_multi {𝔄l ℭ} bl ec `{!Closed (BAnon :b: bl +b+ []) ec}
        (S: list (csig ℭ (length bl))) (T: tctx 𝔄l) e tr E L I (C: cctx ℭ) :
    typed_body E L I (csigs_cctx (RecV BAnon bl ec) S ++ C) T e tr -∗
    ([∧ list] s ∈ S, ∀ vl: vec val (length bl),
      typed_body E s.(cs_L) s.(cs_I) C (s.(cs_T) vl) (subst_v bl vl ec) s.(cs_tr)) -∗
    typed_body E L I C T e tr.
  Proof.
    iIntros "e ec %%%%% #LFT #LCNT #TIME #PROPH #UNIQ #E L I C T Obs".
    iApply ("e" with "LFT LCNT TIME PROPH UNIQ E L I [ec C] T Obs").
    iApply csigs_cctx_interp. iSplit; [done|]. iIntros (s Hs ???) "L' I' T' Obs".
    wp_rec. iDestruct (big_andL_elem_of with "ec") as "ec"; [done|].
    iApply ("ec" with "LFT LCNT TIME PROPH UNIQ E L' I' C T' Obs").
  Qed.

  (** A continuation value: the closure [RecV <> bl ec] of a body [ec] closed but for its
      arguments [bl] is added to the continuation context. *)
  Lemma type_cont_val {𝔄l 𝔅l ℭ} bl ec `{!Closed (BAnon :b: bl +b+ []) ec}
        (T': vec val (length bl) → tctx 𝔅l) trk L' I' (T: tctx 𝔄l) e tr E L I (C: cctx ℭ) :
    typed_body E L I (RecV BAnon bl ec ◁cont{L', I', T'} trk :: C) T e tr -∗
    (∀ vl: vec val (length bl), typed_body E L' I' C (T' vl) (subst_v bl vl ec) trk) -∗
    typed_body E L I C T e tr.
  Proof.
    iIntros "e ec". iApply (type_cont_val_multi bl ec [CSig L' I' T' trk] with "e").
    simpl. iSplit; [iExact "ec"|done].
  Qed.
End typing.

