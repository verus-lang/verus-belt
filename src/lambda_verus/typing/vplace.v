(** * Places rooted at a value

  A place element [p ◁ₗ lt] says that the value of the path [p] (a value, not in
  memory) has the place type [lt]. Its value is a pair of the value [x] of the root and a
  blocking map [ζm] (as for the other place elements); its refinement is [lty_vrfn lt x ζm],
  computed from the paths below the root pointer ([lpath.v]).

  It is interpreted as [∃ D, ⧖D ∗ ⧗(lty_vnrc lt) ∗ vroot_own lt (lty_vrfn lt x ζm) D tid v]:
  the receipts of the blocked leaves ([lty_num_receipts], the root pointer not counting as a level),
  and the root ([vroot_own], [pctx_acc.v]): the [nval] of the root pointer ([lty_vown],
  [ltype.v]: the node of the pointer without its cell) at depths below [D], or a leaf at the
  value. For a root owned pointer, the element is literally the place rooted at the owned
  location [p] ([oplace_own]): [p ◁ₗown{n} lt'] is a notation for [p ◁ₗ OwnPtrLty n lt']. A
  root owned pointer, as a root unique borrow, is fat if its pointee is a slice (a box of a
  slice as the slice place of its elements, [slice_own_place.v]).

  Conversions:
  - [tctx_ty_to_vplace], [tctx_vplace_to_ty]: [p ◁ ty] and [p ◁ₗ OfTy ty];
  - [tctx_vplace_unfold_own], [tctx_vplace_fold_own]: [OfTy (own_ty n ty)] and
    [OwnPtrLty n (OfTy ty)] (so [p ◁ own_ty n ty] and [p ◁ₗown{n} OfTy ty]);
  - [tctx_vplace_unfold_shr], [tctx_vplace_fold_shr]: [OfTy (&shr{κ} ty)] and
    [ShrLty (OfTy ty) κ];
  - [tctx_vplace_fold_uniq]: [UniqLty (OfTy ty) κ] to [OfTy (&uniq{κ} ty)]; [type_uniq_to_vplace_instr], [tctx_vplace_to_uniq]: from and to
    [p ◁ &uniq{κ} ty] directly. *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export type ltype lpath lty_wf pctx_acc.
From lrust.typing Require Import type_context programs lft_contexts uniq_util uniq_bor own shr_bor bytes_layout value_ctx unit freeable_util.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅: syn_type.

(** The value of a place element rooted at a value. *)
Notation vplaceₛ 𝔄 := (𝔄 * blk_mapₛ)%ST.
(** The value of a place element rooted at an owned location: a box value (whose bytes are
    those of when the box was unfolded, [design_docs/box-bytes.md], §4.1) and the blocking map. *)
Notation oplaceₛ 𝔄 := (vplaceₛ (boxₛ 𝔄)).

Section vplace.
  Context `{!typeG Σ}.

  (** A place rooted at an owned location: the pointee of the owned pointer [p], in
      [Owned 1] mode (see [place_own.v]), at a fat position (a leaf there holds the root bytes of
      its value, so it may be unsized, e.g. the whole slice of a box, [place_root.v]), at a byte
      tree pinned to the bytes [bs] of the box value ([vroot_bown]), with the facts and the
      block of the root ([oroot_ok], [oroot_fr]: for a slice, the pointer is fat and the block
      is the size of the slice), and the alignment and the vtables of the pointee
      ([vptr_ok]). *)
  Definition oplace_own {𝔄} (n: nat) (lt: lty 𝔄) (x: ~~ (oplaceₛ 𝔄))
      (tid: thread_id) (v: val) : iProp Σ :=
    match x with (((l, bs), x₀), ζm) =>
      ∃ D d g, ⧖D ∗ ⧗(lty_num_receipts lt 0 0) ∗ ⌜v = MLitV (ptr_value l (syn_pmeta x₀))⌝ ∗
        ⌜oroot_ok l x₀⌝ ∗ vptr_ok l x₀ ∗ ⌜S d ≤ D ∧ g ≤ D⌝ ∗ oroot_fr n x₀ l ∗
        vroot_bown lt (lty_rfn lt x₀ ζm []) bs d g tid l
    end%I.

  Definition vplace_own0 {𝔄} (lt: lty 𝔄) : ~~ (vplaceₛ 𝔄) → thread_id → val → iProp Σ :=
    match lt in lty 𝔄 return ~~ (vplaceₛ 𝔄) → thread_id → val → iProp Σ with
    | OwnPtrLty n lt' => oplace_own n lt'
    | lt' => λ x tid v, (∃ D, ⧖D ∗ ⧗(lty_vnrc lt') ∗ vroot_own lt' (lty_vrfn lt' x.1 x.2) D tid v)%I
    end.

  (** The place type is well-formed ([lty_wf], [typing/lty_wf.v]): every rule may assume
      it of its input places, and re-establishes it for its output places. *)
  Definition vplace_own {𝔄} (lt: lty 𝔄) (x: ~~ (vplaceₛ 𝔄)) (tid: thread_id) (v: val) : iProp Σ :=
    ⌜lty_wf lt⌝ ∗ vplace_own0 lt x tid v.

  Global Arguments vplace_own : simpl never.

  Lemma vplace_own_unfold {𝔄} (lt: lty 𝔄) x tid v :
    vplace_own lt x tid v ⊣⊢ ⌜lty_wf lt⌝ ∗ vplace_own0 lt x tid v.
  Proof. done. Qed.

  Lemma vplace_own0_eq {𝔄} (lt: lty 𝔄) x tid v :
    vplace_own0 lt x tid v ⊣⊢ ∃ D, ⧖D ∗ ⧗(lty_vnrc lt) ∗ vroot_own lt (lty_vrfn lt x.1 x.2) D tid v.
  Proof.
    destruct lt; try done. destruct x as [[[l bs] x₀] ζm]. simpl. iSplit.
    - iIntros "(%D & %d & %g & ⧖ & ⧗ & -> & %Hvr & #Vp & %Hle & Fr & Own)".
      iDestruct (vroot_bown_grfn_pmeta with "Own") as %Hpm. rewrite /prfn_pmeta in Hpm.
      rewrite -(oroot_ok_pmeta l x₀ (prfn_wit (lty_rfn lt x₀ ζm []))) // in Hvr.
      iEval (rewrite -(oroot_fr_pmeta n x₀ (prfn_wit (lty_rfn lt x₀ ζm []))) //) in "Fr".
      iEval (rewrite (vptr_ok_pmeta l x₀ (prfn_wit (lty_rfn lt x₀ ζm []))) //) in "Vp".
      iExists D. iFrame "⧖ ⧗". iExists d, g. iFrame "∗#". iPureIntro. by rewrite /prfn_pmeta Hpm.
    - iIntros "(%D & ⧖ & ⧗ & %d & %g & -> & %Hvr & #Vp & %Hle & Fr & Own)".
      iDestruct (vroot_bown_grfn_pmeta with "Own") as %Hpm. rewrite /prfn_pmeta in Hpm.
      rewrite (oroot_ok_pmeta l x₀ (prfn_wit (lty_rfn lt x₀ ζm []))) // in Hvr.
      iEval (rewrite (oroot_fr_pmeta n x₀ (prfn_wit (lty_rfn lt x₀ ζm []))) //) in "Fr".
      iEval (rewrite (vptr_ok_pmeta l (prfn_wit (lty_rfn lt x₀ ζm [])) x₀) //) in "Vp".
      iExists D, d, g. iFrame "∗#". iPureIntro. by rewrite /prfn_pmeta Hpm.
  Qed.

  Lemma vplace_own_eq {𝔄} (lt: lty 𝔄) x tid v :
    vplace_own lt x tid v ⊣⊢
      ⌜lty_wf lt⌝ ∗ ∃ D, ⧖D ∗ ⧗(lty_vnrc lt) ∗ vroot_own lt (lty_vrfn lt x.1 x.2) D tid v.
  Proof. by rewrite vplace_own_unfold vplace_own0_eq. Qed.

  (** The final value of the blocked leaf at the hole of [K]: the denotation of its refinement
      ([blk_rfn]), the final value of its borrow, or its current value if nothing was lent from
      it. *)
  Definition vplace_blk_fin {𝔅 𝔄} (K: pctx 𝔅 𝔄) (x: ~~ (vplaceₛ 𝔄)) : proph 𝔅 :=
    place_rfn_den (blk_rfn (pctx_get K x.1) x.2 (pctx_vpath K)).

  Definition oplace_blk_fin {𝔅 𝔄} (K: pctx 𝔅 𝔄) (x: ~~ (oplaceₛ 𝔄)) : proph 𝔅 :=
    place_rfn_den (blk_rfn (pctx_get K x.1.2) x.2 (pctx_path K [])).

  (** The final bytes of the blocked leaf at the hole of [K]: those of its borrow, or, if
      nothing was lent from it, the bytes recorded above the hole ([pctx_bget]; none if nothing
      is recorded), which do not change. For an owned root, the bytes recorded at the root (the
      size of the box does not matter to [pctx_bget]). *)
  Definition vplace_blk_finb {𝔅 𝔄} (K: pctx 𝔅 𝔄) (x: ~~ (vplaceₛ 𝔄)) : proph (list fbyte) :=
    match blk_rfn (pctx_get K x.1) x.2 (pctx_vpath K) with
    | PlaceIn y => λ _, default [] (pctx_bget K (syn_vbsize y) x.1)
    | PlaceProph _ _ fb => fb
    end.

  Definition oplace_blk_finb {𝔅 𝔄} (K: pctx 𝔅 𝔄) (x: ~~ (oplaceₛ 𝔄)) : proph (list fbyte) :=
    match blk_rfn (pctx_get K x.1.2) x.2 (pctx_path K []) with
    | PlaceIn y => λ _, default [] (pctx_bget (GPOwn false 0 K) (syn_vbsize y) x.1)
    | PlaceProph _ _ fb => fb
    end.

  (** A place [p ◁ₗ pctx_plug K lt] whose root is the first step of [K]. *)
  Lemma vplace_own_open {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxVRoot K} (lt: lty 𝔅) x ζm tid v :
    vplace_own (pctx_plug K lt) (x, ζm) tid v ⊣⊢
      ⌜lty_wf (pctx_plug K lt)⌝ ∗ ∃ D, ⧖D ∗ ⧗(lty_vnrc (pctx_plug K lt)) ∗
      vroot_own (pctx_plug K lt) (pctx_vrfn K x ζm (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K)))
        D tid v.
  Proof. by rewrite vplace_own_eq /= lty_vrfn_plug. Qed.

  Lemma vplace_own_close {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxVRoot K} (lt: lty 𝔅) x ζm D tid v :
    lty_wf (pctx_plug K lt) →
    ⧖D -∗ ⧗(lty_vnrc (pctx_plug K lt)) -∗
    vroot_own (pctx_plug K lt) (pctx_vrfn K x ζm (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K)))
      D tid v -∗
    vplace_own (pctx_plug K lt) (x, ζm) tid v.
  Proof. rewrite vplace_own_open. iIntros (?) "⧖ ⧗ R". iSplit; [done|]. iExists D. iFrame. Qed.
End vplace.

Notation "p ◁ₗ lt" := (TCtx_sem _ p (vplace_own lt))
  (at level 55, format "p  ◁ₗ  lt").
Notation "p ◁ₗown{ n } lt" := (TCtx_sem _ p (vplace_own (OwnPtrLty n lt)))
  (at level 55, format "p  ◁ₗown{ n }  lt").
Notation "p ◁ₗ{ κ } lt" := (TCtx_sem _ p (vplace_own (UniqLty lt κ)))
  (at level 55, format "p  ◁ₗ{ κ }  lt").

Section conv.
  Context `{!typeG Σ}.

  (** * Leaves *)

  (** The leaf of a place rooted at a value holds the value, with its cells (if any) in
      transit. *)
  Lemma tctx_ty_to_vplace {𝔄} E L p (ty: type 𝔄) :
    tctx_incl E L +[p ◁ᵥ ty] +[p ◁ₗ OfTy ty] (λ post '-[a], post -[(a, [])]).
  Proof.
    split; [by intros ??? [? []]|].
    iIntros (G tid [x []] mask post ?) "_ _ _ _ _ _ $ [T _] Obs".
    iDestruct "T" as (v Hp w d fv [-> Hfv]) "(Hc & ⧖ & Gho)".
    iMod cumulative_time_receipt_0 as "⧗".
    iModIntro. iExists -[(x, [])]. iFrame "Obs". iSplit; [|done].
    rewrite /tctx_elt_interp. iExists _. iSplit; [done|]. iSplit; [iPureIntro; solve_lty_wf|].
    iExists d. iFrame "⧖ ⧗". iExists d, d. iSplit; [done|]. iExists x. iFrame "Gho".
    iSplit; [done|]. iExists w, fv. by iFrame.
  Qed.

  Lemma tctx_vplace_to_ty {𝔄} E L p (ty: type 𝔄) :
    tctx_incl E L +[p ◁ₗ OfTy ty] +[p ◁ᵥ ty] (λ post '-[x], post -[x.1]).
  Proof.
    split; [by intros ??? [? []]|].
    iIntros (G tid [[x ζm] []] mask post ?) "_ _ _ _ _ _ $ [T _] Obs".
    iDestruct "T" as (v Hp _ D) "(⧖ & _ & %d & %g & %Hle & %y & -> & (%w & %fv & [-> %Hfv] & Hc) & Gho)".
    iModIntro. iExists -[x]. iFrame "Obs". iSplit; [|done].
    iExists _. iSplit; [done|]. iExists w, D, fv. iFrame "⧖ Hc". iSplit; [done|].
    iDestruct (ty_gho_own_depth_mono _ d g D D with "Gho") as "[$ _]"; lia.
  Qed.

  (** * Owned pointers *)

  Lemma tctx_vplace_unfold_own {𝔄} `{!Sized 𝔄} E L p n (ty: type 𝔄) :
    tctx_incl E L +[p ◁ₗ OfTy (own_ty n ty)] +[p ◁ₗown{n} OfTy ty] (λ post '-[x], post -[x]).
  Proof.
    split; [by intros ??? [? []]|].
    iIntros (G tid [[[[l bs] x] ζm] []] mask post ?) "_ _ _ _ _ _ $ [T _] Obs".
    iDestruct "T" as (v Hp _ D) "(⧖ & ⧗ & %d & %g & %Hle & %y & -> & (%w & %fv & [-> %Hfv] & Hc) & Gho)".
    destruct d as [|d]; [done|].
    iEval (rewrite /= vbytes_frz_sized ?own_blk_sized ?own_al_sized ty_vsize_sized ty_vvalid_sized) in "Gho".
    iDestruct "Gho" as "(Pt & (Fr & %Hvr & #Vp) & Gho)".
    have Hw0 : (own_ty n ty).(ty_val) ((l, bs), x) = Some (VPtr l).
    { by eapply (syn_val_box_valid ((l, bs), x)). }
    iDestruct (vleaf_own_elim_val (own_ty n ty) ((l, bs), x) (VPtr l) _ _ Hw0 Hfv with "Hc") as %->.
    iModIntro. iExists -[(((l, bs), x), ζm)]. iFrame "Obs". iSplit; [|done].
    rewrite /tctx_elt_interp. iExists _. iSplit; [done|]. iSplit; [iPureIntro; solve_lty_wf|].
    iExists D, d, g. rewrite oroot_val_sized oroot_fr_sized oroot_ok_sized.
    rewrite -(ty_bsize_eq ty) -(ty_align_eq ty). iFrame "⧖ ⧗ Fr Vp".
    iSplit; [done|]. iSplit; [done|]. iSplit; [iPureIntro; lia|].
    rewrite /vroot_bown. iExists (λ _, bt_leaf bs).
    iSplit; [iPureIntro; intros π; by rewrite prfn_breg_in|].
    iSplit; [iPureIntro; intros π; rewrite bt_marks_leaf; apply bmark_ok_none|].
    rewrite ltype_obown_sized /= /bleaf /ofty_rel_bb /ofty_owned_atb. iExists (λ _, bs).
    iSplit; [done|]. iExists x, bs. iSplit; [done|]. iSplit; [done|]. iFrame "Pt".
    iDestruct (ty_gho_own_depth_mono _ d g d g with "Gho") as "[$ _]"; lia.
  Qed.

  (** The root box of an owned place whose pointee is a leaf [OfTy ty]: the pointee is at the
      bytes recorded in the box value. *)
  Lemma vroot_bown_ofty {𝔄} (ty: type 𝔄) x ζm q bs d g tid l :
    vroot_bown (OfTy ty) (lty_rfn (OfTy ty) x ζm q) bs d g tid l ⊢
    vbytes_frz ty l x bs ∗ ▷ ty.(ty_gho_own) x d g tid.
  Proof.
    iIntros "(%tπ & %Hpin & _ & Own)".
    rewrite /= /bleaf /rofty_rel_b /rofty_owned_at.
    iDestruct "Own" as (bπ Htπ y fb -> _ Hbf) "[Pt Gho]".
    have -> : fb = bs.
    { set π := @inhabitant _ proph_asn_inhabited. have := Hpin π. by rewrite Htπ /= Hbf prfn_breg_in. }
    iFrame.
  Qed.

  (** Folding the root of an owned place: the box value is unchanged (it records the bytes of
      its pointee). *)
  Lemma tctx_vplace_fold_own {𝔄} E L p n (ty: type 𝔄) :
    tctx_incl E L +[p ◁ₗown{n} OfTy ty] +[p ◁ₗ OfTy (own_ty n ty)] (λ post '-[x], post -[x]).
  Proof.
    split; [by intros ??? [? []]|].
    iIntros (G tid [[[[l bs] x] ζm] []] mask post ?) "_ _ _ _ _ _ $ [T _] Obs".
    iDestruct "T" as (v Hp _ D d g) "(⧖ & _ & -> & %Hvr & #Vp & %Hle & Fr & Own)".
    iDestruct (vroot_bown_ofty with "Own") as "[Pt Gho]".
    iDestruct (oroot_own_ty_frz n ty with "Pt [//] Fr") as "(Pt & Fr & %Hv)".
    iMod cumulative_time_receipt_0 as "⧗".
    iModIntro. iExists -[(((l, bs), x), ζm)]. iFrame "Obs". iSplit; [|done].
    rewrite /tctx_elt_interp. iExists _. iSplit; [done|]. iSplit; [iPureIntro; solve_lty_wf|].
    iExists D. iFrame "⧖ ⧗". iExists (S d), g. iSplit; [iPureIntro; lia|].
    iExists ((l, bs), x). iSplit; [done|].
    iSplitR; [iApply (vleaf_own_intro_val _ _ (ptr_value l (syn_pmeta x)));
      rewrite -ty_val_eq /=; by apply (ptr_val_vvalid ty)|].
    rewrite /=. iFrame "Fr Pt Gho Vp". by iPureIntro.
  Qed.

  (** * Shared references *)

  Lemma tctx_vplace_unfold_shr {𝔄} E L p κ (ty: type 𝔄) :
    tctx_incl E L +[p ◁ₗ OfTy (&shr{κ} ty)] +[p ◁ₗ ShrLty (OfTy ty) κ] (λ post '-[x], post -[x]).
  Proof.
    split; [by intros ??? [? []]|].
    iIntros (G tid [[x ζm] []] mask post ?) "_ _ _ _ _ _ $ [T _] Obs".
    iDestruct "T" as (v Hp _ D) "(⧖ & ⧗ & %d & %g & %Hle & Leaf)".
    iDestruct (vleaf_own_vleaf with "Leaf") as "Leaf".
    iModIntro. iExists -[(x, ζm)]. iFrame "Obs". iSplit; [|done].
    iExists v. iSplit; [done|]. iSplit; [iPureIntro; solve_lty_wf|]. iExists D. iFrame "⧖ ⧗". iExists d, g. by iFrame.
  Qed.

  Lemma tctx_vplace_fold_shr {𝔄} E L p κ (ty: type 𝔄) :
    tctx_incl E L +[p ◁ₗ ShrLty (OfTy ty) κ] +[p ◁ₗ OfTy (&shr{κ} ty)] (λ post '-[x], post -[x]).
  Proof.
    split; [by intros ??? [? []]|].
    iIntros (G tid [[x ζm] []] mask post ?) "_ _ _ _ _ _ $ [T _] Obs".
    iDestruct "T" as (v Hp _ D) "(⧖ & ⧗ & %d & %g & %Hle & Leaf & _)".
    iModIntro. iExists -[(x, ζm)]. iFrame "Obs". iSplit; [|done].
    iExists v. iSplit; [done|]. iSplit; [iPureIntro; solve_lty_wf|]. iExists D. iFrame "⧖ ⧗". iExists d, g. iSplit; [done|].
    iApply (vleaf_own_vleaf (&shr{κ} ty)). done.
  Qed.

  (** * Unique borrows

      The node of [UniqLty] holds two cumulative time receipts (as in [uniq_node]), so
      unfolding a [&uniq] value takes a program step. *)

  Lemma tctx_vplace_fold_uniq {𝔄} E L p κ (ty: type 𝔄) :
    tctx_incl E L +[p ◁ₗ UniqLty (OfTy ty) κ] +[p ◁ₗ OfTy (&uniq{κ} ty)]
      (λ post '-[x], λ mask π, ∀ d g idx, post -[(uniq_bor_set_meta x.1 d g idx, x.2)] mask π).
  Proof.
    split.
    { intros ?? Eq [[m ζm] []] ??. do 3 apply forall_proper=> ?. apply Eq. }
    iIntros (G tid [[m ζm] []] mask post ?) "_ _ _ _ _ _ $ [T _] Obs".
    destruct m as [[[[[l' x] ξi] d0] g0] idx0].
    iDestruct "T" as (v Hp _ D) "(⧖ & _ & %d & %g & %Hle & -> & %Hvr & #Vp & _ & _ & _ & #Incl & H)".
    iDestruct "H" as (d' g' Hle') "(%y & %idx & -> & _ & Body)".
    iMod cumulative_time_receipt_0 as "⧗0".
    iModIntro. iExists -[((l', x, ξi, d', g', idx), ζm)].
    iSplitR "Obs"; [|iApply (proph_obs_impl with "Obs")=> π Hπ; apply (Hπ d' g' idx)].
    iSplit; [|done]. iExists _. iSplit; [done|]. iSplit; [iPureIntro; solve_lty_wf|]. iExists D. iFrame "⧖ ⧗0".
    iExists d, g. iSplit; [done|]. iExists _. iSplit; [done|].
    rewrite prfn_pmeta_inl. simpl in Hvr. rewrite prfn_wit_in in Hvr.
    iSplitR.
    { iApply (vleaf_own_intro_val _ _ (ptr_value l' (syn_pmeta x))). rewrite -ty_val_eq.
      apply syn_val_uniq_bor_gen. split; [done|].
      have := ptr_val_vvalid ty l' x Hvr. rewrite /ptr_val.
      case_decide; [|done]. case_match; [done|..]; case_decide; naive_solver. }
    iEval (rewrite /= prfn_wit_in) in "Vp". iFrame "Incl Body Vp". iPureIntro. split; [done|done].
  Qed.

  (** A [&uniq] value at its depth [D] as the place [UniqLty (OfTy ty) κ] at [D], with a
      cumulative receipt for the node of the borrow. *)
  Lemma uniq_val_to_vroot {𝔄} κ (ty: type 𝔄) m D tid v w :
    v = MLitV w → (&uniq{κ} ty).(ty_val) m = Some w →
    time_ctx -∗ ⧖D -∗ (&uniq{κ} ty).(ty_gho_own) m D D tid -∗ ⧗(S (S D)) ==∗
    ⌜lty_wf (UniqLty (OfTy ty) κ)⌝ ∗ ⧗(lty_vnrc (UniqLty (OfTy ty) κ)) ∗
      vroot_own (UniqLty (OfTy ty) κ) (lty_vrfn (UniqLty (OfTy ty) κ) m []) D tid v.
  Proof.
    iIntros (-> Hw) "#TIME #⧖ Gho ⧗".
    destruct m as [[[[[l' x] ξi] d'] g'] idx].
    rewrite -ty_val_eq in Hw. apply syn_val_uniq_bor_gen in Hw as (-> & _ & Hpm).
    iMod cumulative_time_receipt_0 as "⧗0".
    iDestruct "Gho" as "(#Incl & %Hvr & #Vp & %Hle' & Body)".
    iModIntro. iSplit; [iPureIntro; solve_lty_wf|]. iFrame "⧗0". iExists D, D. iSplit; [done|].
    iSplit; [iPureIntro; by rewrite prfn_pmeta_inl|].
    iSplit; [iPureIntro; by rewrite /= prfn_wit_in|]. iSplitR; [by rewrite /= prfn_wit_in|]. iSplitL "⧗".
    { iApply (cumulative_time_receipt_mono with "⧗"). lia. }
    iFrame "TIME Incl". iSplitR; [by rewrite oincl_leaf|]. iExists d', g'. iSplit; [done|]. iExists x, idx. iFrame. iPureIntro. done.
  Qed.

  (** Directly from and to a [&uniq] value. *)
  Lemma type_uniq_to_vplace_instr {𝔄} E L I p κ (ty: type 𝔄) :
    typed_instr E L I +[p ◁ᵥ &uniq{κ} ty] Skip
      (λ _, +[p ◁ₗ UniqLty (OfTy ty) κ]) (λ post '-[m], post -[(m, [])]).
  Proof.
    iIntros (tid post mask iκs [m []]) "#LFT #LCNT #TIME #PROPH #UNIQ #E L I [T _] Obs".
    iDestruct (tctx_val_elim with "T") as (v Hp w D [-> Hw]) "(#⧖ & Gho)".
    iApply (wp_cumulative_time_receipt_linear with "TIME ⧖"); [solve_ndisj|].
    iIntros "⧗". iMod (uniq_val_to_vroot with "TIME ⧖ Gho ⧗") as (Hwf) "[⧗ Own]"; [done..|].
    wp_seq.
    iExists -[(m, [])]. iFrame "L I Obs". iSplit; [|done].
    iExists _. iSplit; [done|]. iSplit; [done|]. iExists D. iFrame "⧖ ⧗ Own".
  Qed.

  Lemma tctx_vplace_to_uniq {𝔄} E L p κ (ty: type 𝔄) :
    tctx_incl E L +[p ◁ₗ UniqLty (OfTy ty) κ] +[p ◁ᵥ &uniq{κ} ty]
      (λ post '-[x], λ mask π, ∀ d g idx, post -[uniq_bor_set_meta x.1 d g idx] mask π).
  Proof.
    eapply tctx_incl_ext; [eapply tctx_incl_trans;
      [apply tctx_vplace_fold_uniq|apply tctx_vplace_to_ty]|].
    by intros ? [? []] ??.
  Qed.
End conv.

(** * Utilities *)

Section util.
  Context `{!typeG Σ}.

  (** The well-formedness of the place type of the head of a context, as a hypothesis of a
      rule. *)
  Lemma pctx_ukpos_uend {𝔅 𝔄} (K: pctx 𝔅 𝔄) κ : pctx_uend K = Some κ → pctx_ukpos K = URoot.
  Proof.
    rewrite /pctx_ukpos. generalize UNone. induction K; simpl; try done; intros kk Hu; try by apply IHK.
    destruct K; try done; by apply IHK.
  Qed.

  Lemma pctx_uopen_uend {𝔅 𝔄} (K: pctx 𝔅 𝔄) κ : pctx_uend K = Some κ → pctx_uopen K = false.
  Proof.
    rewrite /pctx_uopen. cut (∀ b, pctx_uend K = Some κ → pctx_gopen K b = false); [by auto|].
    induction K; simpl; try done; intros b Hu; try by apply IHK.
    destruct K; try done; by apply IHK.
  Qed.

  Lemma lty_hok_uend {𝔅 𝔄} (K: pctx 𝔅 𝔄) κ (lt: lty 𝔅) :
    pctx_uend K = Some κ → lty_hok K lt → lty_uok URoot lt.
  Proof. rewrite /lty_hok. intros Hu. by rewrite (pctx_uopen_uend K κ Hu) (pctx_ukpos_uend K κ Hu). Qed.

  (** A dead leaf: moved out ([Moved ty]) or resolved ([OfRes ty]). *)
  Definition lty_dead {𝔅} (lt: lty 𝔅) (ty: type 𝔅) : Prop := lt = Moved ty ∨ lt = OfRes ty.

  (** A dead leaf is not the whole referent of a unique borrow (it is not foldable for the
      lender). *)
  Lemma pctx_uend_dead {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxNoShr K} (lt: lty 𝔅) (ty: type 𝔅) :
    lty_dead lt ty → lty_wf (pctx_plug K lt) → pctx_uend K = None.
  Proof.
    intros Hd Hwf. destruct (pctx_uend K) as [κ|] eqn:Hu; [|done]. exfalso.
    have H := lty_hok_uend K κ lt Hu (lty_hok_hole_of_wf K _ (lty_wf_plug K _ Hwf)).
    destruct Hd as [->| ->]; by destruct H as [[] _].
  Qed.


  Lemma typed_instr_vplace_wf {𝔄 𝔄l 𝔅l} E L I p (lt: lty 𝔄) (T: tctx 𝔄l) e
      (T': val → tctx 𝔅l) tr :
    (lty_wf lt → typed_instr E L I (p ◁ₗ lt +:: T) e T' tr) →
    typed_instr E L I (p ◁ₗ lt +:: T) e T' tr.
  Proof.
    intros Hty tid post mask iκs [x xl]. iIntros "LFT LCNT TIME PROPH UNIQ E L I [Tp T] Obs".
    iDestruct "Tp" as (v Hp) "Tp". rewrite vplace_own_unfold. iDestruct "Tp" as "[%Hwf Tp]".
    iApply (Hty Hwf with "LFT LCNT TIME PROPH UNIQ E L I [-Obs] Obs").
    iSplitR "T"; [|done]. iExists v. iSplit; [done|]. rewrite vplace_own_unfold. by iFrame.
  Qed.

  Lemma uniq_bor_future_eq {𝔄} l (x₀: ~~𝔄) ξi d g idx π :
    uniq_bor_future (l, x₀, ξi, d, g, idx) π = (π (uniq_prvar x₀ ξi)).1.
  Proof. done. Qed.

  Lemma place_ghost_rsv_elem {𝔄} (x₀: ~~𝔄) ζi ζl :
    uniq_prvar x₀ ζi ∈ ζl → place_rfn_rsv (PlaceGhost x₀ ζi) ζl.
  Proof.
    intros ?. destruct (place_ghost_rsv x₀ ζi) as [H1 H2].
    split; (eapply proph_dep_weaken; [|done]); set_solver.
  Qed.

  (** Turning an equalizer of the value of some contents into an observation, by
      sharing the contents at a fresh lifetime to get guards of their prophecy tokens. *)
  Lemma proph_eqz_obs_by_share {𝔄} (ty: type 𝔄) (xπ: proph 𝔄) x d g tid G :
    Timeless G →
    llft_ctx -∗ (G &&{↑NllftG}&&> @[ty_lft ty]) -∗ G -∗
    £(d + d*(g+2) + (0 + (d+1)*(g+1)) + 1 + 1) -∗
    (xπ :== vπ x) -∗ ty_gho_own ty x d g tid ={⊤}=∗
      ⟨π, xπ π = vπ x π⟩ ∗ G ∗ ty_gho_own ty x d g tid.
  Proof.
    iIntros (?) "#LFT #Gty G £ Eqz gho".
    iDestruct "£" as "[[[[£s £k] £k'] £e] £g]".
    iDestruct (ty_gho_pers_impl with "gho") as "#ghoPers".
    iMod (llftl_begin with "LFT") as (κf) "[κf #κfend]"; [solve_ndisj|].
    set κs := κf ⊓ ty_lft ty.
    iMod (llftl_borrow _ κs (ty_gho_own ty x d g tid) with "LFT [$gho]") as "[Bor Inh]";
      [solve_ndisj|].
    iAssert ((@[κf] ∗ G) &&{↑NllftG}&&> @[κs])%I as "#Wκs".
    { iApply guards_llft_glb; [iApply guards_weaken_sep_l|].
      iApply guards_weaken_lhs_sep_r. iApply "Gty". }
    iAssert (κs ⊑ ty_lft ty)%I as "#Incl". { iApply llftl_intersect_incl_r. }
    iMod (ty_share with "LFT Incl ghoPers Wκs [$κf $G] Bor") as "Upd"; [solve_ndisj|].
    iMod (lc_step_fupdN_elim_later with "£s Upd") as ">[[κf G] #Shr]".
    iDestruct (ty_shr_guard_proph ty κs x 0 d g tid (@[κf] ∗ G)%I
      with "LFT Incl Shr") as "GA".
    iMod (lc_fupd_elim_laterN with "£k GA") as "GA'".
    iDestruct ("GA'" with "[]") as (wπ ζl Hdep) "[#Ow #Gs]".
    { leaf_goal laters to 0; [lia|]. iFrame "Wκs". }
    iAssert (∀ ζ, ⌜ζ ∈ ζl⌝ -∗ ((@[κf] ∗ G) &&{↑NllftG; 0 + (d+1)*(g+1)}&&> 1:[ζ]))%I
      as "#Hallζ".
    { iIntros (ζ Hζ). by iApply (big_sepL_elem_of with "Gs"). }
    iMod (uniq_cmra.proph_eqz_to_obs_with_guard with "£k' Ow Hallζ [κf G] Eqz")
      as "[#Obs [κf G]]"; [set_solver|done|iFrame|].
    iAssert (|={⊤}=> [†κf])%I with "[£e κf]" as ">#†κf".
    { iApply fupd_mask_mono; [|iApply (lc_step_fupd_elim_later with "£e"); by iApply "κfend"].
      solve_ndisj. }
    iAssert (|={⊤}=> ▷ ty_gho_own ty x d g tid)%I with "[Inh]" as ">gho".
    { iApply fupd_mask_mono; [|iApply "Inh"; iApply llftl_end_inter; by iLeft]. solve_ndisj. }
    iMod (lc_fupd_elim_later with "£g gho") as "gho".
    iModIntro. iFrame "∗#".
  Qed.

  (** As [proph_eqz_obs_by_share], for a joint equalizer of a value and a constant (the bytes
      of a blocked leaf, [place_rfn_brel]). *)
  Lemma proph_eqz_obs_by_share_b {𝔄} {B: Type} (ty: type 𝔄) (xπ: proph (𝔄 * B)%type) x (k: B)
      d g tid G :
    Timeless G →
    llft_ctx -∗ (G &&{↑NllftG}&&> @[ty_lft ty]) -∗ G -∗
    £(d + d*(g+2) + (0 + (d+1)*(g+1)) + 1 + 1) -∗
    (xπ :== (λ π, (vπ x π, k))) -∗ ty_gho_own ty x d g tid ={⊤}=∗
      ⟨π, xπ π = (vπ x π, k)⟩ ∗ G ∗ ty_gho_own ty x d g tid.
  Proof.
    iIntros (?) "#LFT #Gty G £ Eqz gho".
    iDestruct "£" as "[[[[£s £k] £k'] £e] £g]".
    iDestruct (ty_gho_pers_impl with "gho") as "#ghoPers".
    iMod (llftl_begin with "LFT") as (κf) "[κf #κfend]"; [solve_ndisj|].
    set κs := κf ⊓ ty_lft ty.
    iMod (llftl_borrow _ κs (ty_gho_own ty x d g tid) with "LFT [$gho]") as "[Bor Inh]";
      [solve_ndisj|].
    iAssert ((@[κf] ∗ G) &&{↑NllftG}&&> @[κs])%I as "#Wκs".
    { iApply guards_llft_glb; [iApply guards_weaken_sep_l|].
      iApply guards_weaken_lhs_sep_r. iApply "Gty". }
    iAssert (κs ⊑ ty_lft ty)%I as "#Incl". { iApply llftl_intersect_incl_r. }
    iMod (ty_share with "LFT Incl ghoPers Wκs [$κf $G] Bor") as "Upd"; [solve_ndisj|].
    iMod (lc_step_fupdN_elim_later with "£s Upd") as ">[[κf G] #Shr]".
    iDestruct (ty_shr_guard_proph ty κs x 0 d g tid (@[κf] ∗ G)%I
      with "LFT Incl Shr") as "GA".
    iMod (lc_fupd_elim_laterN with "£k GA") as "GA'".
    iDestruct ("GA'" with "[]") as (wπ ζl Hdep) "[#Ow #Gs]".
    { leaf_goal laters to 0; [lia|]. iFrame "Wκs". }
    iAssert (∀ ζ, ⌜ζ ∈ ζl⌝ -∗ ((@[κf] ∗ G) &&{↑NllftG; 0 + (d+1)*(g+1)}&&> 1:[ζ]))%I
      as "#Hallζ".
    { iIntros (ζ Hζ). by iApply (big_sepL_elem_of with "Gs"). }
    iMod (uniq_cmra.proph_eqz_to_obs_with_guard _ _ (λ π, (wπ π, k))
      with "£k' [] Hallζ [κf G] Eqz") as "[#Obs [κf G]]";
      [set_solver|exact (proph_dep_constr (λ a, (a, k)) _ _ Hdep)| |iFrame|].
    { iApply (proph_obs_impl with "Ow")=> π /= -> //. }
    iAssert (|={⊤}=> [†κf])%I with "[£e κf]" as ">#†κf".
    { iApply fupd_mask_mono; [|iApply (lc_step_fupd_elim_later with "£e"); by iApply "κfend"].
      solve_ndisj. }
    iAssert (|={⊤}=> ▷ ty_gho_own ty x d g tid)%I with "[Inh]" as ">gho".
    { iApply fupd_mask_mono; [|iApply "Inh"; iApply llftl_end_inter; by iLeft]. solve_ndisj. }
    iMod (lc_fupd_elim_later with "£g gho") as "gho".
    iModIntro. iFrame "∗#".
  Qed.

End util.

(** * A part of a slice place seen as an array

  The interpretation of [AsArrayLty k ty w lt] at the value [ys] of the part: that of the
  array place [lt] at [ys] as an array, of the length [k]. *)

Section asarray.
  Context `{!typeG Σ}.

  (** The part is nonempty. *)
  Lemma ltype_obownb_asarray_pos {iv: bool} {o 𝔄} bk c v k `{!ArrayLen k} (ty: type 𝔄) w
      (lt: lty (arrayₛ k 𝔄)) m p r tπ d g tid l :
    ltype_obownb bk o c v iv (AsArrayLty k ty w lt) m p r tπ d g tid l ⊢ ⌜0 < k⌝.
  Proof.
    cbn [ltype_obowncb]. rewrite /asarray_bnode. destruct r; [by iIntros "[]"|]. by iIntros "[[% _] _]".
  Qed.

  Lemma ltype_obownb_asarray {iv: bool} {o 𝔄} bk c v k `{!ArrayLen k} (ty: type 𝔄) w
      (lt: lty (arrayₛ k 𝔄)) m p (ys: list (~~𝔄)) ζm q tπ d g tid l :
    0 < k →
    ltype_obownb bk o c v iv (AsArrayLty k ty w lt) m (PatStruct [p])
      (lty_rfn (AsArrayLty k ty w lt) ys ζm q) tπ d g tid l ⊣⊢
    ⌜length ys = k⌝ ∗ ltype_obownb bk o c false iv lt m p
      (lty_rfn lt (parray_set k w ys) ζm (fcode 0 ++ q)) tπ d g tid l.
  Proof.
    intros Hk. cbn [ltype_obowncb lty_rfn]. rewrite /asarray_bnode /pat_nth /=.
    destruct (decide (length ys = k)) as [Hl|Hl].
    - rewrite arr_rfn_len // arr_join_split; [|apply lty_rshape_array|by intros|apply lty_rfn_lshape].
      rewrite !(bi.pure_True (_ ∧ _)) // !(bi.pure_True (_ = _)) //.
    - rewrite /arr_rfn decide_False // (bi.pure_False (length ys = k)) // left_absorb.
      iSplit; [|by iIntros "[]"]. iIntros "[[_ %H] _]". exfalso. apply Hl.
      rewrite -(length_fmap (λ x, inl (PlaceIn x) : prfn 𝔄) ys) -H. apply length_arr_split.
  Qed.
End asarray.

(** * The shapes of hole refinements

  The accesses to the hole of a context take the shape of its refinement ([prfn_lshape]): that
  of [lty_rfn], a current value at a leaf of shape [RSIn], the final value of a unique borrow
  ([PlaceGhost]) at a leaf of shape [RSProph]. *)

Ltac solve_lshape_core :=
  solve [apply lty_rfn_lshape|exact (lty_rfn_lshape _ _ _ _)
    |exact (lty_rfn_lshape (UniqBlocked _ _) _ _ _)
    |rewrite /prfn_lshape /=; first [done|by eexists
      |eexists _, _, _; split; [done|]; intros ?; apply length_place_ghostb_v
      |by left; eexists
      |right; eexists _, _, _; split; [done|]; intros ?; apply length_place_ghostb_v]].
Ltac solve_lshape := first [solve_lshape_core|done].
Global Hint Extern 0 (prfn_lshape _ _) => solve_lshape_core : core.
