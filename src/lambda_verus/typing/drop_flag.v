(** * Drop flags

  A drop flag ([design_docs/maybe-moved.md] §2-§4) is an owned bool local [f] (as
  [f ◁ₗown{1} OfTy bool_ty]) with a ghost name [φ] ([typed_body_dflag_new]): the flag element
  [f ◁ᵇ{φ, lk} o] owns the token of [φ] at the value of the local ([dflag_tok]), all of it
  ([lk = false], unlinked) or half of it ([lk = true], linked: a maybe-moved leaf
  [MaybeMoved φ ty] holds the other half), and [o = Some b] says that the value is known to be
  [b]. [f ◁ᵇ{φ} b] is an unlinked flag known to be [b]. True means initialized.

  The rules: creating a flag from a bool local ([typed_body_dflag_new]), abandoning it
  ([tctx_dflag_abandon]), weakening it ([tctx_dflag_weaken]), its known value in the
  transformer ([tctx_dflag_known]), reading it ([type_dflag_read_instr]), setting an unlinked
  flag to a constant ([type_dflag_write_instr]) and branching on it ([type_if_dflag]). *)

From iris.proofmode Require Import proofmode.
From iris.algebra.lib Require Import dfrac_agree.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export type ltype vplace bool.
From lrust.typing Require Import type_context programs lft_contexts value_ctx place_ghost
  place_read place_write minirust_ops bytes_layout.
From lrust.lifetime Require Import lifetime_full.
Set Default Proof Using "Type".

(** The refinement of a flag element: that of the bool local. *)
Notation dflagₛ := (oplaceₛ boolₛ).

Section drop_flag.
  Context `{!typeG Σ}.


  (** The value of the flag. *)
  Definition dflag_val (x: ~~ dflagₛ) : bool := x.1.2.

  (** The value of the flag after the constant [b] has been written into it
      ([type_write_place_nocell_instr] at the pointee of the local). *)
  Definition dflag_set (x: ~~ dflagₛ) (b: bool) : ~~ dflagₛ :=
    (pctx_bset (POwn 1 (PHole (𝔅:=boolₛ))) (pctx_set (POwn 1 (PHole (𝔅:=boolₛ))) x.1 b) 0 (syn_cfbytes (𝔄:=boolₛ) b), x.2).

  (** The flag local [f]: an owned bool local and the token of [φ] at its value, all of it
      ([lk = false]) or half of it, the other half being held by a [MaybeMoved φ ty] place
      ([lk = true], linked); [o = Some b]: the value is known to be [b]. *)
  Definition dflag_own (φ: dflag_id) (lk: bool) (o: option bool) (x: ~~ dflagₛ)
      (tid: thread_id) (v: val) : iProp Σ :=
    vplace_own (OwnPtrLty 1 (OfTy bool_ty)) x tid v ∗
    dflag_tok φ (if lk then 1/2 else 1)%Qp (dflag_val x) ∗
    ⌜if o is Some b then dflag_val x = b else True⌝.
End drop_flag.

Notation "f ◁ᵇ{ φ , lk } o" := (TCtx_sem dflagₛ f (dflag_own φ lk o))
  (at level 55, format "f  ◁ᵇ{ φ ,  lk }  o").
(** A flag known to be [b], unlinked. *)
Notation "f ◁ᵇ{ φ } b" := (TCtx_sem dflagₛ f (dflag_own φ false (Some b)))
  (at level 55, format "f  ◁ᵇ{ φ }  b").

Section drop_flag_rules.
  Context `{!typeG Σ}.

  (** ** The token *)

  Lemma dflag_tok_alloc b : ⊢ |==> ∃ φ, dflag_tok φ 1 b.
  Proof. by iApply own_alloc. Qed.

  Lemma dflag_tok_split φ b : dflag_tok φ 1 b ⊣⊢ dflag_tok φ (1/2) b ∗ dflag_tok φ (1/2) b.
  Proof. by rewrite /dflag_tok -own_op -frac_agree_op Qp.half_half. Qed.

  Lemma dflag_tok_agree φ q q' b b' : dflag_tok φ q b -∗ dflag_tok φ q' b' -∗ ⌜b = b'⌝.
  Proof.
    iIntros "A B". iDestruct (own_valid_2 with "A B") as %Hv.
    apply dfrac_agree_op_valid_L in Hv as [_ Hv]. iPureIntro. by destruct b, b'.
  Qed.

  Lemma dflag_tok_update φ b b' : dflag_tok φ 1 b ==∗ dflag_tok φ 1 b'.
  Proof.
    rewrite !dflag_tok_split. iIntros "[A B]". iCombine "A B" as "H".
    rewrite /dflag_tok -own_op. iApply (own_update with "H").
    apply frac_agree_update_2. apply Qp.half_half.
  Qed.

  (** ** The element *)

  Lemma tctx_elt_dflag tid f φ lk o x :
    tctx_elt_interp tid (f ◁ᵇ{φ, lk} o) x ⊣⊢
      tctx_elt_interp tid (f ◁ₗown{1} OfTy bool_ty) x ∗
      dflag_tok φ (if lk then 1/2 else 1)%Qp (dflag_val x) ∗
      ⌜if o is Some b then dflag_val x = b else True⌝.
  Proof.
    rewrite /tctx_elt_interp /dflag_own. iSplit.
    - iIntros "(%v & % & P & T & %)". iSplitL "P"; [iExists v; by iFrame|by iFrame].
    - iIntros "((%v & % & P) & T & %)". iExists v. by iFrame.
  Qed.

  (** ** Creating, abandoning and weakening a flag *)

  (** A bool local becomes a flag with a new name, at the same refinement. *)
  Lemma typed_body_dflag_new {𝔄l ℭ} E L I (C: cctx ℭ) f (T: tctx 𝔄l) e tr :
    (∀ φ, ⊢ typed_body E L I C (f ◁ᵇ{φ, false} None +:: T) e tr) →
    ⊢ typed_body E L I C (f ◁ₗown{1} OfTy bool_ty +:: T) e tr.
  Proof.
    iIntros (He tid [x xl] mask post iκs) "LFT LCNT TIME PROPH UNIQ E L I C [F T] Obs".
    iMod (dflag_tok_alloc (dflag_val x)) as (φ) "Tok".
    iApply (He φ with "LFT LCNT TIME PROPH UNIQ E L I C [F Tok T] Obs").
    iSplitL "F Tok"; [|iExact "T"]. rewrite tctx_elt_dflag. by iFrame.
  Qed.

  (** A flag is a bool local again (its token is dropped); e.g. to free it. *)
  Lemma tctx_dflag_abandon E L f φ lk o :
    tctx_incl E L +[f ◁ᵇ{φ, lk} o] +[f ◁ₗown{1} OfTy bool_ty] (λ post '-[x], post -[x]).
  Proof.
    split; [by intros ??? [? []]|].
    iIntros (G tid [x []] mask post ?) "_ _ _ _ _ _ $ [F _] Obs".
    rewrite tctx_elt_dflag. iDestruct "F" as "(F & _ & _)".
    iModIntro. iExists -[x]. by iFrame.
  Qed.

  (** Weakening an element: forget the known value; give up the whole token for half of it. *)
  Lemma tctx_elt_dflag_weaken tid f φ lk lk' o o' x :
    (lk = false ∨ lk' = true) → (o' = None ∨ o' = o) →
    tctx_elt_interp tid (f ◁ᵇ{φ, lk} o) x ⊢ tctx_elt_interp tid (f ◁ᵇ{φ, lk'} o') x.
  Proof.
    intros Hlk Ho. rewrite !tctx_elt_dflag. iIntros "(F & Tok & %Hx)".
    iAssert (dflag_tok φ (if lk' then 1/2 else 1)%Qp (dflag_val x)) with "[Tok]" as "Tok".
    { destruct lk, lk'; try done; [by destruct Hlk|]. rewrite dflag_tok_split.
      by iDestruct "Tok" as "[$ _]". }
    iFrame. iPureIntro. destruct Ho as [-> | ->]; done.
  Qed.

  (** Weakening: forget the known value; give up the whole token for half of it. *)
  Lemma tctx_dflag_weaken E L f φ lk lk' o o' :
    (lk = false ∨ lk' = true) → (o' = None ∨ o' = o) →
    tctx_incl E L +[f ◁ᵇ{φ, lk} o] +[f ◁ᵇ{φ, lk'} o'] (λ post '-[x], post -[x]).
  Proof.
    intros Hlk Ho. split; [by intros ??? [? []]|].
    iIntros (G tid [x []] mask post ?) "_ _ _ _ _ _ $ [F _] Obs".
    iModIntro. iExists -[x]. iFrame "Obs". iSplit; [|done].
    by iApply (tctx_elt_dflag_weaken with "F").
  Qed.

  (** A known value, at the refinement level. *)
  Lemma tctx_dflag_known E L f φ lk b :
    tctx_incl E L +[f ◁ᵇ{φ, lk} Some b] +[f ◁ᵇ{φ, lk} Some b]
      (λ post '-[x], λ mask π, dflag_val x = b → post -[x] mask π).
  Proof.
    split; [intros ?? Heq [? []] ??; simpl; by setoid_rewrite Heq|].
    iIntros (G tid [x []] mask post ?) "_ _ _ _ _ _ $ [F _] Obs".
    rewrite tctx_elt_dflag. iDestruct "F" as "(F & Tok & %Hx)".
    iModIntro. iExists -[x]. iSplitR "Obs".
    { iSplit; [|done]. rewrite tctx_elt_dflag. by iFrame. }
    iApply (proph_obs_impl with "Obs"). intros π Hπ. by apply Hπ.
  Qed.

  (** ** Reading and setting the flag *)

  Lemma type_dflag_read_instr E L I f φ lk o :
    typed_instr E L I +[f ◁ᵇ{φ, lk} o] (!ᶜ{syn_mty boolₛ} (pctx_vexpr (PLocal 1 (PHole (𝔅:=boolₛ))) f))
      (λ v, +[v ◁ᵥ bool_ty; f ◁ᵇ{φ, lk} o]) (λ post '-[x], post -[dflag_val x; x]).
  Proof.
    rewrite (ty_mty_eq bool_ty).
    iIntros (tid post mask iκs [[x₀ ζm] []]) "#LFT #LCNT #TIME #PROPH #UNIQ #E L I (F & _) Obs".
    rewrite tctx_elt_dflag. iDestruct "F" as "(Tp & Tok & %Ho)".
    iDestruct (tctx_elt_vplace_at with "Tp") as (v D Hp) "Tp".
    iDestruct "Tp" as "(% & #⧖ & Tp)". rewrite /read_copy.
    iApply (wp_cumulative_time_receipt_linear with "TIME ⧖"); [solve_ndisj|]. iIntros "⧗".
    iApply (wp_wand with "[L ⧗ Tp]").
    { iApply (wp_read_place E L f (PLocal 1 (PHole (𝔅:=boolₛ))) (OfTy bool_ty) bool_ty static
        with "LFT LCNT TIME PROPH UNIQ E L ⧗ [Tp]");
        [by constructor|solve_typing|apply lctx_lft_alive_static|done|].
      by iFrame "∗#%". }
    iIntros (w) "(L & W & P)". iExists -[dflag_val (x₀, ζm); (x₀, ζm)]. iFrame "L I Obs W".
    iSplit; [|done]. rewrite tctx_elt_dflag. iFrame "Tok". iSplit; [|done].
    rewrite tctx_elt_vplace_at. iExists v, D. by iFrame.
  Qed.

  (** Setting the flag: only an unlinked flag (the whole token), to a constant. *)
  Lemma type_dflag_write_instr E L I f φ o (b: bool) :
    typed_instr E L I +[f ◁ᵇ{φ, false} o]
      (pctx_vexpr (PLocal 1 (PHole (𝔅:=boolₛ))) f <-{syn_mty boolₛ} (MLitV (VBool b)))
      (λ _, +[f ◁ᵇ{φ} b]) (λ post '-[x], post -[dflag_set x b]).
  Proof.
    rewrite (ty_mty_eq bool_ty).
    iIntros (tid post mask iκs [[x₀ ζm] []]) "#LFT #LCNT #TIME #PROPH #UNIQ #E L I (F & _) Obs".
    rewrite tctx_elt_dflag. iDestruct "F" as "(Tp & Tok & _)".
    iMod (dflag_tok_update _ _ b with "Tok") as "Tok".
    iDestruct (tctx_elt_vplace_at with "Tp") as (v D Hp) "Tp".
    iDestruct "Tp" as "(% & #⧖ & Tp)". rewrite /write.
    iMod persistent_time_receipt_0 as "⧖0".
    iAssert (tctx_elt_interp tid (MLitV (VBool b) ◁ᵥ bool_ty) b) with "[⧖0]" as "Tb".
    { rewrite tctx_val_val. iExists 0%nat. iFrame "⧖0". iPureIntro. apply bool_ty_val. }
    iDestruct (tctx_elt_val_own_at with "Tb") as (vb db Hpb) "Tb".
    iApply (wp_cumulative_time_receipt_linear with "TIME ⧖"); [solve_ndisj|]. iIntros "⧗".
    iApply (wp_wand with "[L I ⧗ Tp Tb]").
    { iApply (wp_write_place E L I f (MLitV (VBool b)) (PLocal 1 (PHole (𝔅:=boolₛ))) (OfTy bool_ty) bool_ty
        (PLocal 1 (PHole (𝔅:=boolₛ))) (pctx_set (PLocal 1 (PHole (𝔅:=boolₛ)))) (const (const True)) tid mask iκs x₀ ζm b D db
        with "LFT LCNT TIME PROPH UNIQ E L I ⧗ [Tp] Tb");
        [by apply pctx_wty_same|apply bool_resolve|solve_typing|done|done|].
      by iFrame "∗#%". }
    iIntros (w) "(L & I & _ & %fb & %Hsb & P)". rewrite (syn_sbytes_nocell (𝔄:=boolₛ) b fb Hsb).
    iExists -[dflag_set (x₀, ζm) b]. iFrame "L I Obs".
    iSplit; [|done]. rewrite tctx_elt_dflag. iFrame "Tok". iSplit; [|done].
    rewrite tctx_elt_vplace_at. iExists v, _. by iFrame.
  Qed.

  (** ** Branching on the flag *)

  (** The read of the flag and the branch on its value, at the level of the weakest
      precondition: the flag is known in the branch. *)
  Lemma wp_if_dflag E L tid f φ lk o x (e1 e2: expr) Φ :
    llft_ctx -∗ lcnt_ctx -∗ time_ctx -∗ proph_ctx -∗ uniq_ctx -∗ elctx_interp E -∗
    llctx_interp L -∗ tctx_elt_interp tid (f ◁ᵇ{φ, lk} o) x -∗
    (llctx_interp L -∗ tctx_elt_interp tid (f ◁ᵇ{φ, lk} Some (dflag_val x)) x -∗
      WP (if dflag_val x then e1 else e2) {{ Φ }}) -∗
    WP (if: !ᶜ{syn_mty boolₛ} (pctx_vexpr (PLocal 1 (PHole (𝔅:=boolₛ))) f) then e1 else e2) {{ Φ }}.
  Proof.
    rewrite (ty_mty_eq bool_ty).
    destruct x as [x₀ ζm].
    iIntros "#LFT #LCNT #TIME #PROPH #UNIQ #E L F Hk".
    rewrite tctx_elt_dflag. iDestruct "F" as "(Tp & Tok & _)".
    iDestruct (tctx_elt_vplace_at with "Tp") as (v D Hp) "Tp".
    iDestruct "Tp" as "(% & #⧖ & Tp)".
    wp_bind (!ᶜ{_} _)%E.
    iApply (wp_cumulative_time_receipt_linear with "TIME ⧖"); [solve_ndisj|]. iIntros "⧗".
    iApply (wp_wand with "[L ⧗ Tp]").
    { iApply (wp_read_place E L f (PLocal 1 (PHole (𝔅:=boolₛ))) (OfTy bool_ty) bool_ty static
        with "LFT LCNT TIME PROPH UNIQ E L ⧗ [Tp]");
        [by constructor|solve_typing|apply lctx_lft_alive_static|done|].
      by iFrame "∗#%". }
    iIntros (w) "(L & W & P)".
    iAssert (tctx_elt_interp tid (f ◁ₗown{1} OfTy bool_ty) (x₀, ζm)) with "[P]" as "Tp".
    { rewrite tctx_elt_vplace_at. iExists v, D. by iFrame. }
    rewrite tctx_val_nocell eval_path_of_val.
    iDestruct "W" as (v' [= <-] w0 d [-> Hw]) "_". rewrite bool_ty_val in Hw.
    injection Hw as <-. cbn [pctx_get].
    iSpecialize ("Hk" with "L [Tp Tok]"); [rewrite tctx_elt_dflag; by iFrame|].
    by destruct (dflag_val (x₀, ζm)); wp_if.
  Qed.

  Lemma type_if_dflag {𝔄l ℭ} E L I (C: cctx ℭ) f φ lk o (T: tctx 𝔄l) e1 e2 tr1 tr2 :
    ⊢ typed_body E L I C (f ◁ᵇ{φ, lk} Some true +:: T) e1 tr1 -∗
      typed_body E L I C (f ◁ᵇ{φ, lk} Some false +:: T) e2 tr2 -∗
      typed_body E L I C (f ◁ᵇ{φ, lk} o +:: T)
        (if: !ᶜ{syn_mty boolₛ} (pctx_vexpr (PLocal 1 (PHole (𝔅:=boolₛ))) f) then e1 else e2)
        (λ post '(x -:: xl), if dflag_val x then tr1 post (x -:: xl) else tr2 post (x -:: xl)).
  Proof.
    iIntros "e1 e2". iIntros (tid [x xl] mask post iκs)
      "#LFT #LCNT #TIME #PROPH #UNIQ #E L I C [F T] Obs".
    iApply (wp_if_dflag with "LFT LCNT TIME PROPH UNIQ E L F"). iIntros "L F".
    destruct (dflag_val x) eqn:Hb.
    - iApply ("e1" with "LFT LCNT TIME PROPH UNIQ E L I C [F T] Obs").
      iSplitL "F"; [iExact "F"|iExact "T"].
    - iApply ("e2" with "LFT LCNT TIME PROPH UNIQ E L I C [F T] Obs").
      iSplitL "F"; [iExact "F"|iExact "T"].
  Qed.

  (** A branch on a flag of known value: only the live branch is typed. *)
  Lemma type_if_dflag_known {𝔄l ℭ} E L I (C: cctx ℭ) f φ lk (b: bool) (T: tctx 𝔄l) e1 e2 tr :
    ⊢ typed_body E L I C (f ◁ᵇ{φ, lk} Some b +:: T) (if b then e1 else e2) tr -∗
      typed_body E L I C (f ◁ᵇ{φ, lk} Some b +:: T)
        (if: !ᶜ{syn_mty boolₛ} (pctx_vexpr (PLocal 1 (PHole (𝔅:=boolₛ))) f) then e1 else e2) tr.
  Proof.
    iIntros "e". iIntros (tid [x xl] mask post iκs)
      "#LFT #LCNT #TIME #PROPH #UNIQ #E L I C [F T] Obs".
    iDestruct (tctx_elt_dflag with "F") as "(Fo & Tok & %Hx)".
    iAssert (tctx_elt_interp tid (f ◁ᵇ{φ, lk} Some b) x) with "[Fo Tok]" as "F".
    { rewrite tctx_elt_dflag. by iFrame. }
    iApply (wp_if_dflag with "LFT LCNT TIME PROPH UNIQ E L F"). iIntros "L F". rewrite Hx.
    iApply ("e" with "LFT LCNT TIME PROPH UNIQ E L I C [F T] Obs"). iFrame.
  Qed.
End drop_flag_rules.
