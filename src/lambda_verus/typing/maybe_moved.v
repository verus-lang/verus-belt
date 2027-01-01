(** * Maybe-moved places

  A maybe-moved leaf [MaybeMoved φ ty] ([design_docs/maybe-moved.md] §3-§4) is the leaf
  [OfTy ty] if the drop flag named [φ] is [true], [Moved ty] otherwise. It is introduced from a
  known unlinked flag and the leaf of its value ([tctx_maybe_moved_intro]: the flag is linked,
  half of its token goes into the leaf) and eliminated back with a linked flag of known value
  ([tctx_maybe_moved_elim]); the flag is known after a branch on it ([type_if_dflag]), so a
  branch on the flag splits a maybe-moved leaf into its two cases ([type_if_maybe_moved]). *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export drop_flag place_own.
From lrust.typing Require Import type_context programs lft_contexts lty_wf.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅: syn_type.

Section maybe_moved.
  Context `{!typeG Σ}.

  (** A maybe-moved leaf is only at owned positions, where the leaves it may be are
      well-formed. *)
  Lemma lty_wf_to_maybe_moved_elim s φ (b: bool) {𝔅} (ty: type 𝔅) :
    lty_wf_to s (MaybeMoved φ ty) (if b then OfTy ty else Moved ty).
  Proof.
    destruct s as [rt vw pt rs uk op mt]. rewrite /lty_wf_to /lty_wf_at /=.
    intros (Hp & Hr & Hk & Hs & Hv). destruct uk; try done.
    destruct b, pt, rs, op; simpl in *; naive_solver.
  Qed.

  (** The conversions at a hole: a leaf of the value [b] of the flag and half of its token give
      the maybe-moved leaf; the maybe-moved leaf and the half of the flag of value [b] give the
      leaf of [b] and the whole token. *)
  Local Lemma hole_bconv_maybe_moved_intro v m φ (b: bool) {𝔅} (ty: type 𝔅) :
    hole_bconv_res v m (dflag_tok φ (1/2) b) True (if b then OfTy ty else Moved ty)
      (MaybeMoved φ ty) (=).
  Proof.
    iIntros (bk iv y ζm q tπ d g tid l _) "_ T H". iModIntro. iExists y, tπ.
    iSplit; [done|]. iSplit.
    { iPureIntro. destruct b; (apply hole_keep_bytes; [done|done|by apply hole_rpin_same_marks]). }
    iSplit; [done|]. rewrite ltype_obownb_maybe_moved. iExists b. iFrame "T". by destruct b.
  Qed.

  Local Lemma hole_bconv_maybe_moved_elim v m φ (b: bool) {𝔅} (ty: type 𝔅) :
    hole_bconv_res v m (dflag_tok φ (1/2) b) (dflag_tok φ 1 b) (MaybeMoved φ ty)
      (if b then OfTy ty else Moved ty) (=).
  Proof.
    iIntros (bk iv y ζm q tπ d g tid l _) "_ T H". rewrite ltype_obownb_maybe_moved.
    iDestruct "H" as (b') "[T' H]". iDestruct (dflag_tok_agree with "T T'") as %<-.
    iModIntro. iExists y, tπ. iSplit; [done|]. iSplit.
    { iPureIntro. destruct b; (apply hole_keep_bytes; [done|done|by apply hole_rpin_same_marks]). }
    iSplitL "T T'"; [rewrite dflag_tok_split; iFrame|]. by destruct b.
  Qed.

  (** Introduction: a known flag and the leaf of its value give a maybe-moved leaf; the flag
      is linked (half of its token goes into the leaf). *)
  Lemma tctx_maybe_moved_intro {𝔅 𝔄} E L f φ (b: bool) p n (K: pctx 𝔅 𝔄) `{!PctxOwnedPath K}
      (ty: type 𝔅) :
    lty_wf_to (pctx_pos (POwn n K)) (if b then OfTy ty else Moved ty) (MaybeMoved φ ty) →
    tctx_incl E L
      +[f ◁ᵇ{φ} b; p ◁ₗown{n} pctx_plug K (if b then OfTy ty else Moved ty)]
      +[f ◁ᵇ{φ, true} Some b; p ◁ₗown{n} pctx_plug K (MaybeMoved φ ty)]
      (λ post '-[a; x], post -[a; x]).
  Proof.
    intros Hto. split; [by intros ??? [? [? []]]|].
    iIntros (G tid [a [x []]] mask post ?) "_ _ _ _ _ _ $ (F & T & _) Obs".
    rewrite !tctx_elt_dflag. iDestruct "F" as "(F & Tok & %Ha)". simpl in Ha. rewrite Ha.
    rewrite dflag_tok_split. iDestruct "Tok" as "[Tok1 Tok2]".
    iMod (oplace_change_bhole_res tid p n K (if b then OfTy ty else Moved ty) (MaybeMoved φ ty)
      (=) (dflag_tok φ (1/2) b) True x
      with "Tok2 T") as (y' [<- Hin]) "[_ T]";
      [by destruct b|done|by destruct b|done|by destruct b|destruct b; apply hole_xok_of_nil; by intros ?|by intros ?? ->|
       apply hole_bconv_maybe_moved_intro|].
    rewrite pctx_set_get //. destruct x as [[??]?].
    iModIntro. iExists -[a; _]. iFrame "Obs T". rewrite tctx_elt_dflag Ha. by iFrame.
  Qed.

  Lemma tctx_maybe_moved_intro_init {𝔅 𝔄} E L f φ p n (K: pctx 𝔅 𝔄) `{!PctxOwnedPath K}
      (ty: type 𝔅) :
    lty_wf_to (pctx_pos (POwn n K)) (OfTy ty) (MaybeMoved φ ty) →
    tctx_incl E L +[f ◁ᵇ{φ} true; p ◁ₗown{n} pctx_plug K (OfTy ty)]
      +[f ◁ᵇ{φ, true} Some true; p ◁ₗown{n} pctx_plug K (MaybeMoved φ ty)]
      (λ post '-[a; x], post -[a; x]).
  Proof. exact (tctx_maybe_moved_intro E L f φ true p n K ty). Qed.

  Lemma tctx_maybe_moved_intro_moved {𝔅 𝔄} E L f φ p n (K: pctx 𝔅 𝔄) `{!PctxOwnedPath K}
      (ty: type 𝔅) :
    lty_wf_to (pctx_pos (POwn n K)) (Moved ty) (MaybeMoved φ ty) →
    tctx_incl E L +[f ◁ᵇ{φ} false; p ◁ₗown{n} pctx_plug K (Moved ty)]
      +[f ◁ᵇ{φ, true} Some false; p ◁ₗown{n} pctx_plug K (MaybeMoved φ ty)]
      (λ post '-[a; x], post -[a; x]).
  Proof. exact (tctx_maybe_moved_intro E L f φ false p n K ty). Qed.

  (** Elimination: a linked flag of known value turns the maybe-moved leaf back into the leaf
      of that value; the flag gets its whole token back. *)
  Lemma oplace_maybe_moved_elim {𝔅 𝔄} tid f φ (b: bool) p n (K: pctx 𝔅 𝔄) `{!PctxOwnedPath K}
      (ty: type 𝔅) a x :
    tctx_elt_interp tid (f ◁ᵇ{φ, true} Some b) a -∗
    tctx_elt_interp tid (p ◁ₗown{n} pctx_plug K (MaybeMoved φ ty)) x ={⊤}=∗
      tctx_elt_interp tid (f ◁ᵇ{φ} b) a ∗
      tctx_elt_interp tid (p ◁ₗown{n} pctx_plug K (if b then OfTy ty else Moved ty)) x.
  Proof.
    iIntros "F T". rewrite !tctx_elt_dflag. iDestruct "F" as "(F & Tok & %Ha)". simpl in Ha.
    rewrite Ha.
    iMod (oplace_change_bhole_res tid p n K (MaybeMoved φ ty) (if b then OfTy ty else Moved ty)
      (=) (dflag_tok φ (1/2) b)
      (dflag_tok φ 1 b) x with "Tok T") as (y' [<- Hin]) "[Tok T]";
      [done|apply lty_wf_to_maybe_moved_elim|by destruct b|done|by destruct b|destruct b; apply hole_xok_of_nil; by intros ?|by intros ?? ->|
       apply hole_bconv_maybe_moved_elim|].
    rewrite pctx_set_get //. destruct x as [[??]?]. iModIntro. by iFrame.
  Qed.

  Lemma tctx_maybe_moved_elim {𝔅 𝔄} E L f φ (b: bool) p n (K: pctx 𝔅 𝔄) `{!PctxOwnedPath K}
      (ty: type 𝔅) :
    tctx_incl E L
      +[f ◁ᵇ{φ, true} Some b; p ◁ₗown{n} pctx_plug K (MaybeMoved φ ty)]
      +[f ◁ᵇ{φ} b; p ◁ₗown{n} pctx_plug K (if b then OfTy ty else Moved ty)]
      (λ post '-[a; x], post -[a; x]).
  Proof.
    split; [by intros ??? [? [? []]]|].
    iIntros (G tid [a [x []]] mask post ?) "_ _ _ _ _ _ $ (F & T & _) Obs".
    iMod (oplace_maybe_moved_elim with "F T") as "[F T]". iModIntro. iExists -[a; x]. by iFrame.
  Qed.

  Local Lemma tctx_maybe_moved_elim_tail {𝔅 𝔄 𝔄l} E L f φ (b: bool) p n (K: pctx 𝔅 𝔄)
      `{!PctxOwnedPath K} (ty: type 𝔅) (T: tctx 𝔄l) :
    tctx_incl E L (f ◁ᵇ{φ, true} Some b +:: p ◁ₗown{n} pctx_plug K (MaybeMoved φ ty) +:: T)
      (f ◁ᵇ{φ} b +:: p ◁ₗown{n} pctx_plug K (if b then OfTy ty else Moved ty) +:: T)
      (λ post xl, post xl).
  Proof.
    split; [by intros ????|].
    iIntros (G tid [a [x xl]] mask post ?) "_ _ _ _ _ _ $ (F & P & T) Obs".
    iMod (oplace_maybe_moved_elim with "F P") as "[F P]". iModIntro.
    iExists (a -:: x -:: xl). by iFrame.
  Qed.

  (** Branching on the flag of a maybe-moved leaf: the leaf in each case. *)
  Lemma type_if_maybe_moved {𝔅 𝔄 𝔄l ℭ} E L I (C: cctx ℭ) f φ p n (K: pctx 𝔅 𝔄)
      `{!PctxOwnedPath K} (ty: type 𝔅) (T: tctx 𝔄l) e1 e2 tr1 tr2 :
    ⊢ typed_body E L I C (f ◁ᵇ{φ} true +:: p ◁ₗown{n} pctx_plug K (OfTy ty) +:: T) e1 tr1 -∗
      typed_body E L I C (f ◁ᵇ{φ} false +:: p ◁ₗown{n} pctx_plug K (Moved ty) +:: T) e2 tr2 -∗
      typed_body E L I C (f ◁ᵇ{φ, true} None +:: p ◁ₗown{n} pctx_plug K (MaybeMoved φ ty) +:: T)
        (if: !ᶜ{syn_mty boolₛ} (pctx_vexpr (PLocal 1 (PHole (𝔅:=boolₛ))) f) then e1 else e2)
        (λ post '(a -:: x -:: xl), if dflag_val a then tr1 post (a -:: x -:: xl)
                                    else tr2 post (a -:: x -:: xl)).
  Proof.
    iIntros "e1 e2".
    iApply typed_body_impl; last first.
    { iApply (type_if_dflag E L I C f φ true None
        (p ◁ₗown{n} pctx_plug K (MaybeMoved φ ty) +:: T) e1 e2 tr1 tr2 with "[e1] [e2]").
      - iApply (typed_body_impl tr1 ((λ post xl, post xl) ∘ tr1)); [by intros|].
        iApply (typed_body_tctx_incl with "e1").
        exact (tctx_maybe_moved_elim_tail E L f φ true p n K ty T).
      - iApply (typed_body_impl tr2 ((λ post xl, post xl) ∘ tr2)); [by intros|].
        iApply (typed_body_tctx_incl with "e2").
        exact (tctx_maybe_moved_elim_tail E L f φ false p n K ty T). }
    by intros post [a [x xl]] mask π.
  Qed.
End maybe_moved.
