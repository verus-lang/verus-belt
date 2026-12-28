(** * Absorb of a column of leaves of any type: blocked leaves refined by resolved variables

The absorb of [slice_absorb_place.v] gives the other elements blocked leaves refined by their
current values ([PlaceIn]), which needs a leaf type whose values do not depend on prophecies
([syn_pindep]). For any leaf type, the other elements get blocked leaves refined by fresh
variables instead ([PlaceGhost x ξ], the entries [col_entries] of the blocking map), resolved at
once to the current values of the leaves (with their bytes, [phantom_cell]) and reserved by the
enclosing unique borrow ([design_docs/slice-unfold-handover.md], "Representation of decision 1").
The tokens of the dependencies of the leaves come from their sharing at a fresh lifetime, which
ends at once ([share_resolve_list]); the blocked leaves hold the leaves themselves
([ofty_phantom_dep_owned]). *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From guarding Require Import guard tactics.
From lrust.typing Require Export slice_split_place slice_unblock_place.
From lrust.typing Require Import type_context programs lft_contexts uniq_util own value_ctx bmask_plug pctx_tree uniq_cmra.
Set Default Proof Using "Type".

Section absorb_dep.
  Context `{!typeG Σ}.

  (** ** Resolving fresh variables to values whose dependencies are guarded *)

  Local Lemma proph_dep_incl {A} (vπ: proph A) ζl ζl' :
    vπ ./ ζl → (∀ζ, ζ ∈ ζl → ζ ∈ ζl') → vπ ./ ζl'.
  Proof. move=> Dep Incl ?? Eqv. apply Dep=> ??. by apply Eqv, Incl. Qed.

  Lemma proph_resolve_open_list {X} (ws: list X) (ξ: X → proph_var)
      (Φ: ∀ w, proph (ξ w).(pv_ty) → iProp Σ) ζl q B :
    ([∗ list] w ∈ ws, proph_constr (ξ w) (λ _, True%type) ∗ 1:[ξ w] ∗
      ∃ vπ, ⌜vπ ./ ζl⌝ ∗ Φ w vπ) -∗
    proph_inv_open q ζl B ==∗
    ([∗ list] w ∈ ws, ∃ vπ, ⟨π, π (ξ w) = vπ π⟩ ∗ Φ w vπ) ∗ proph_inv_open q ζl B.
  Proof.
    iIntros "L X". iInduction ws as [|w ws] "IH"; [by iFrame|].
    iDestruct "L" as "[(#C & ξ & %vπ & %Hd & Φ) L]".
    iMod (proph_resolve_open with "C [] X ξ") as "[Obs X]"; [done|by iApply proph_obs_true|].
    iMod ("IH" with "L X") as "[L $]". iModIntro. iFrame "L". iExists vπ. iFrame.
  Qed.

  Lemma proph_resolve_guarded_list {X} E Fm n G (ws: list X) (ξ: X → proph_var)
      (Φ: ∀ w, proph (ξ w).(pv_ty) → iProp Σ) ζl q :
    ↑prophN ⊆ Fm → Fm ⊆ E →
    proph_ctx -∗ (G &&{Fm; n}&&> q:+[ζl]) -∗ £ n -∗
    ([∗ list] w ∈ ws, proph_constr (ξ w) (λ _, True%type) ∗ 1:[ξ w] ∗
      ∃ vπ, ⌜vπ ./ ζl⌝ ∗ Φ w vπ) -∗
    G ={E}=∗ ([∗ list] w ∈ ws, ∃ vπ, ⟨π, π (ξ w) = vπ π⟩ ∗ Φ w vπ) ∗ G.
  Proof.
    iIntros (??) "#PC #Gt £ L G".
    iMod (proph_open_with_guard with "PC Gt G") as (T) "[X Back]"; [done..|].
    iMod (lc_fupd_elim_laterN with "£ X") as "X". iMod "X" as "X".
    iMod (proph_resolve_open_list with "L X") as "[$ X]".
    iDestruct (proph_open_close with "X") as "[Inv Tback]".
    iDestruct ("Tback" with "[Inv]") as "T"; first by iNext.
    by iApply ("Back" with "T").
  Qed.

  (** The guarded prophecies of a list of values, at one list of variables. *)
  Lemma proph_grd_list {X A} R n (ws: list X) (vπ: X → proph A) :
    ([∗ list] w ∈ ws, proph_grd R n (vπ w)) -∗
    ∃ ζL, (∀ ζ, ⌜ζ ∈ ζL⌝ -∗ R &&{↑NllftG; n}&&> 1:[ζ]) ∗
      [∗ list] w ∈ ws, ∃ wπ, ⌜wπ ./ ζL⌝ ∗ ⟨π, vπ w π = wπ π⟩.
  Proof.
    iIntros "L". iInduction ws as [|w ws] "IH".
    { iExists []. iSplit; [|done]. iIntros (ζ Hζ). by apply elem_of_nil in Hζ. }
    iDestruct "L" as "[(%wπ & %ζl & %Hd & #Obs & #Gs) L]".
    iDestruct ("IH" with "L") as (ζL) "[#GL L]".
    iExists (ζl ++ ζL). iSplit.
    - iIntros (ζ Hζ). apply elem_of_app in Hζ as [Hζ|Hζ]; [|by iApply "GL"].
      by iApply (big_sepL_elem_of with "Gs").
    - iSplitR.
      + iExists wπ. iFrame "Obs". iPureIntro. eapply proph_dep_incl; [done|]. set_solver.
      + iApply (big_sepL_mono with "L"). iIntros (j w' _) "(%wπ' & %Hd' & Obs')".
        iExists wπ'. iFrame "Obs'". iPureIntro. eapply proph_dep_incl; [done|]. set_solver.
  Qed.

  (** ** Sharing values at a fresh lifetime to resolve fresh variables to them *)

  (** The value of the variable of a blocked leaf from which nothing was lent, at the value [x]
      and the bytes [fbs] of the leaf. *)
  Definition phantom_cell {𝔇} (x: ~~𝔇) (fbs: list fbyte) : proph (uniq_cell_tyi x) :=
    λ π, (vπ x π, (fbs, (1%positive, (1%positive, 1%positive)))).

  Lemma share_resolve_list {𝔇 W} (ty: type 𝔇) E (ws: list W) (xv: W → ~~𝔇) (fb: W → list fbyte)
      (ξv: W → positive) d g tid G D :
    ↑Nllft ∪ ↑prophN ∪ ↑uniqN ∪ ↑gmbN ⊆ E → Timeless G → d ≤ D → g ≤ D →
    llft_ctx -∗ proph_ctx -∗ (G &&{↑NllftG}&&> @[ty_lft ty]) -∗ G -∗ £ (advance_credits D) -∗
    ([∗ list] w ∈ ws, proph_constr (uniq_prvar (xv w) (ξv w)) (λ _, True%type) ∗
      1:[uniq_prvar (xv w) (ξv w)] ∗ ty.(ty_gho_own) (xv w) d g tid) ={E}=∗
    G ∗ [∗ list] w ∈ ws, ty.(ty_gho_own) (xv w) d g tid ∗
      ⟨π, π (uniq_prvar (xv w) (ξv w)) = phantom_cell (xv w) (fb w) π⟩.
  Proof.
    iIntros (HE ? Hd Hg) "#LFT #PROPH #Gt G £ L".
    iDestruct (lc_weaken (d + d * (g + 2) + (0 + (d + 1) * (g + 1)) + 1 + 1) with "£") as "£";
      [rewrite /advance_credits; nia|].
    iDestruct (lc_split with "£") as "[£ £i]". iDestruct (lc_split with "£") as "[£ £e]".
    iDestruct (lc_split with "£") as "[£ £r]". iDestruct (lc_split with "£") as "[£s £p]".
    iMod (llftl_begin with "LFT") as (β0) "[β0 #End]"; [solve_ndisj|].
    set β := β0 ⊓ ty_lft ty.
    rewrite !big_sepL_sep. iDestruct "L" as "(#Cs & Toks & Gho)".
    iAssert ([∗ list] w ∈ ws, ty.(ty_gho_pers) (xv w) d g tid)%I as "#Pers".
    { iApply (big_sepL_impl with "Gho"). iIntros "!>" (j w _) "H". by iApply ty_gho_pers_impl. }
    iMod (llftl_borrow _ β ([∗ list] w ∈ ws, ty.(ty_gho_own) (xv w) d g tid) with "LFT [Gho]")
      as "[Bor Inh]"; [solve_ndisj|by iNext|].
    iAssert ((G ∗ @[β0]) &&{↑NllftG}&&> @[β])%I as "#Gβ".
    { iApply guards_llft_glb.
      - iApply guards_weaken_sep_r.
      - iApply (guards_transitive with "[] Gt"). iApply guards_weaken_sep_l. }
    iAssert (β ⊑ ty_lft ty)%I as "#Incl"; [iApply llftl_intersect_incl_r|].
    iAssert ([∗ list] x ∈ xv <$> ws, ty.(ty_gho_pers) x d g tid)%I as "#Pers'".
    { iEval (rewrite big_sepL_fmap). iApply (big_sepL_impl with "Pers"). by iIntros "!>" (j w _) "$". }
    iEval (rewrite -(big_sepL_fmap xv (λ _ x, ty.(ty_gho_own) x d g tid))) in "Bor".
    iMod (big_sepL_share ty E β (xv <$> ws) d g tid (G ∗ @[β0])%I
      with "LFT Incl Pers' Gβ [$G $β0] Bor") as "Upd"; [done|].
    iMod (lc_step_fupdN_elim_later with "£s Upd") as ">[[G β0] #Shr]".
    iEval (rewrite big_sepL_fmap) in "Shr".
    iAssert ([∗ list] w ∈ ws, ▷^(d * (g + 2)) (((G ∗ @[β0]) &&{↑NllftG; 0}&&> @[β]) -∗
      proph_grd (G ∗ @[β0]) (0 + (d + 1) * (g + 1)) (vπ (xv w))))%I as "Grd".
    { iApply (big_sepL_impl with "Shr"). iIntros "!>" (j w _) "S".
      iApply (ty_shr_guard_proph _ _ _ 0 _ _ _ (G ∗ @[β0])%I with "LFT Incl S"). }
    iEval (rewrite -big_sepL_laterN) in "Grd". iMod (lc_fupd_elim_laterN with "£p Grd") as "Grd1".
    iAssert ([∗ list] w ∈ ws, proph_grd (G ∗ @[β0]) (0 + (d + 1) * (g + 1)) (vπ (xv w)))%I
      as "#Grd'".
    { iApply (big_sepL_impl with "Grd1"). iIntros "!>" (j w _) "H". by iApply "H". }
    iDestruct (proph_grd_list with "Grd'") as (ζL) "[#GL #Ws]".
    iDestruct (combine_guard_proph_vars with "GL") as "#GLc".
    iMod (proph_resolve_guarded_list E (↑NllftG) _ (G ∗ @[β0])%I ws (λ w, uniq_prvar (xv w) (ξv w))
      (λ w vπ', ⟨π, vπ' π = phantom_cell (xv w) (fb w) π⟩)%I with "PROPH GLc £r [Toks] [$G $β0]")
      as "[Obs [G β0]]"; [apply prophN_sub_NllftG|solve_ndisj| |].
    { iCombine "Cs Toks Ws" as "L". rewrite -!big_sepL_sep.
      iApply (big_sepL_impl with "L"). iIntros "!>" (j w _) "(C & T & %wπ & %Hdep & #Ow)".
      iFrame "C T". iExists (λ π, (wπ π, ((fb w), (1%positive, (1%positive, 1%positive))))).
      iSplit.
      - iPureIntro. apply (proph_dep_constr (λ a, (a, ((fb w), (1%positive, (1%positive, 1%positive)))))).
        by apply indep_remove_dupes.
      - iApply (proph_obs_impl with "Ow")=> π Hπ. by rewrite /phantom_cell Hπ. }
    iMod (fupd_mask_subseteq (↑Nllft)) as "Cl"; [solve_ndisj|].
    iMod (lc_step_fupd_elim_later with "£e (End β0)") as "†β0".
    iMod ("Inh" with "[†β0]") as "Gho"; [iApply llftl_end_inter; by iLeft|].
    iMod (lc_fupd_elim_later with "£i Gho") as "Gho". iMod "Cl" as "_".
    iModIntro. iFrame "G Gho".
    iApply (big_sepL_impl with "Obs"). iIntros "!>" (j w _) "(%vπ' & O1 & O2)".
    iCombine "O1 O2" as "O". iApply (proph_obs_impl with "O")=> π [-> ->]. done.
  Qed.

  (** ** Blocked leaves from which nothing was lent, at a resolved variable *)

  Lemma ofty_phantom_dep_owned {𝔅} `{!Sized 𝔅} m (ty: type 𝔅) α x ξi fbs d g tid l :
    ⧖((m + S d) `max` g) -∗ ⟨π, π (uniq_prvar x ξi) = phantom_cell x fbs π⟩ -∗
    bytes_frz ty l x fbs -∗ ▷^m ty.(ty_gho_own) x d g tid -∗
    uniq_blocked_owned_b m ty α (PlaceGhost x ξi) (PlaceGhostB x ξi) tid l.
  Proof.
    iIntros "#⧖ #Obs B G". iDestruct (bytes_frz_pbrel with "B") as %Hpb.
    iDestruct "B" as "[%Hal (%R & %fv & Pt & %Hb & C)]". destruct Hb as (Hfb & HR & Hfv).
    have Hlen : length fbs = syn_bsize 𝔅 by rewrite -(ty_bsize_eq ty) (proj1 Hfb).
    iAssert ⟨π, PlaceGhostB x ξi π = fbs ∧ (π (uniq_prvar x ξi)).1 = vπ x π⟩%I as "#Ob".
    { iApply (proph_obs_impl with "Obs")=> π Hπ. rewrite /PlaceGhostB /PlaceGhost /= Hπ /=.
      split; [|done]. apply fit_length. by rewrite syn_vbsize_sized. }
    iSplit.
    { iApply (proph_obs_impl with "Ob")=> π [H1 H2]. rewrite /PlaceGhost /= H1 H2. apply Hpb. }
    iSplit; [iPureIntro; split; [apply place_ghost_bdep|by apply sized]|].
    iSplit; [iPureIntro=> π; by apply length_place_ghostb, sized|].
    iSplit; [iPureIntro; apply place_ghost_bpin|].
    iIntros "_ !>". iExists fv, fbs. iSplitL "Pt C".
    { iExists x. iSplit; [done|]. iSplit; [done|]. iExists R, fv. by iFrame. }
    iApply guarded_upd_intro. iIntros "!>". iExists d, g. iFrame "⧖". iExists x. iFrame "G".
    iSplit; [done|]. iIntros "!>". iApply proph_eqz_obs.
    iApply (proph_obs_impl with "Ob")=> π [H1 H2] /=. by rewrite /= H1 H2.
  Qed.

  (** An unblocked leaf gives its ghost ownership, to be shared, and becomes a blocked leaf from
      which nothing was lent once a variable is resolved to its value. *)
  Lemma ofty_phantom_dep_split {iv: bool} {𝔅} `{!Sized 𝔅} m (ty: type 𝔅) α x tπ d g tid l :
    ltype_obownb [] true false false iv (OfTy ty) m (lty_pat (OfTy ty)) (inl (PlaceIn x)) tπ d g tid l -∗
    ∃ fbs, ▷^m ty.(ty_gho_own) x d g tid ∗ (∀ ξi, ⧖((m + S d) `max` g) -∗
      ⟨π, π (uniq_prvar x ξi) = phantom_cell x fbs π⟩ -∗ ▷^m ty.(ty_gho_own) x d g tid -∗
      ltype_obownb [] true false false iv (UniqBlocked ty α) m (lty_pat (UniqBlocked ty α))
        (inl (PlaceGhost x ξi)) (λ π, bt_leaf (PlaceGhostB x ξi π)) d g tid l).
  Proof.
    cbn [ltype_obownb lty_pat]. rewrite /bleaf /leaf_bownb /ofty_rel_bb /ofty_owned_atb /bkfrz.
    iIntros "(%bπ & %Ht & %x' & %fbs & %Hx & %Hb & B & G)". simpl in Hx. subst x'.
    iExists fbs. iFrame "G". iIntros (ξi) "#⧖ #Obs G". iExists (PlaceGhostB x ξi).
    iSplit; [done|]. by iApply (ofty_phantom_dep_owned with "⧖ Obs B G").
  Qed.

  Lemma obown_plug_fields_split {iv: bool} {𝔅 𝔄 T C} (Ke: pctx 𝔅 𝔄) bk m (X: lty 𝔅) (X': C → lty 𝔅)
      p (p': C → lpat) r (r': C → prfn 𝔅) (tπ': C → proph btree) x ζm q tπ d g tid l
      (A: T → iProp Σ) (B: T → C → iProp Σ) :
    pctx_fields Ke →
    (∀ (iv: bool) tπ l, ltype_obownb bk true false false iv X m p r tπ d g tid l -∗
      ∃ t, A t ∗ ∀ c, B t c -∗ ltype_obownb bk true false false iv (X' c) m (p' c) (r' c) (tπ' c) d g tid l) -∗
    ltype_obownb bk true false false iv (pctx_plug Ke X) m (pctx_pat Ke p) (pctx_rfn Ke x ζm q r)
      tπ d g tid l -∗
    ∃ t, A t ∗ ∀ c, B t c -∗ ∃ tπn, ltype_obownb bk true false false iv (pctx_plug Ke (X' c)) m
      (pctx_pat Ke (p' c)) (pctx_rfn Ke x ζm q (r' c)) tπn d g tid l.
  Proof.
    intros HK. induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la| | | | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH]
      in iv, X, X', p, p', r, r', tπ', x, q, tπ, l, HK |- *; simpl in HK; try done.
    { iIntros "HX H". iDestruct ("HX" with "H") as (t) "[A HB]". iExists t. iFrame "A".
      iIntros (c) "Bc". iExists (tπ' c). by iApply "HB". }
    apply andb_True in HK as [Hu HK]. destruct u; [done|].
    cbn [pctx_plug pctx_pat pctx_rfn]. rewrite (ltype_obown_gstruct_field bk).
    iIntros "HX (%tπsb & %tπk & %tπsa & %bs & %Ht & Bf & K & Af & P)".
    iDestruct (IH with "HX K") as (t) "[A HB]"; [done|]. iExists t. iFrame "A".
    iIntros (c) "Bc". iDestruct ("HB" with "Bc") as (tπk') "K".
    iExists (λ π, struct_tree _ (tπsb ++ tπk' :: tπsa) bs π).
    rewrite (ltype_obown_gstruct_field bk). iExists tπsb, tπk', tπsa, bs.
    iSplit; [done|]. iFrame.
  Qed.

  (** ** The entries of the column in the other elements *)

  Fixpoint col_entries_from (rc q: lpath) (k o: nat) (ξs: list positive) : blk_map :=
    match ξs with
    | [] => []
    | ξ :: ξs' => (if decide (o = k) then [] else [(rc ++ fcode o ++ q, ξ)]) ++
        col_entries_from rc q k (S o) ξs'
    end.

  Lemma blk_lookup_opt_app ζm1 ζm2 p :
    blk_lookup_opt (ζm1 ++ ζm2) p =
      match blk_lookup_opt ζm1 p with Some ζi => Some ζi | None => blk_lookup_opt ζm2 p end.
  Proof. induction ζm1 as [|[q' ζi] ζm1 IH]; [done|]. simpl. case_decide; [done|]. apply IH. Qed.

  Lemma fcode_app_inj rc q i j : rc ++ fcode i ++ q = rc ++ fcode j ++ q → i = j.
  Proof.
    intros Heq. apply app_inv_head, app_inv_tail in Heq.
    have Hl := f_equal length Heq. rewrite /fcode /= !length_replicate in Hl. by injection Hl.
  Qed.

  Lemma blk_lookup_opt_col_entries_from_out rc q k o ξs p :
    (∀ j, o ≤ j → j ≠ k → p ≠ rc ++ fcode j ++ q) →
    blk_lookup_opt (col_entries_from rc q k o ξs) p = None.
  Proof.
    induction ξs as [|ξ ξs IH] in o |- *; intros Hp; [done|]. cbn [col_entries_from].
    rewrite blk_lookup_opt_app. case_decide as Ho; simpl.
    - apply IH=> j ??. apply Hp; lia.
    - rewrite decide_False; [|apply Hp; lia]. apply IH=> j ??. apply Hp; lia.
  Qed.

  Lemma blk_lookup_opt_col_entries_from_in rc q k o ξs j ξ :
    j ≠ k → o ≤ j → ξs !! (j - o) = Some ξ →
    blk_lookup_opt (col_entries_from rc q k o ξs) (rc ++ fcode j ++ q) = Some ξ.
  Proof.
    induction ξs as [|ξ' ξs IH] in o |- *; intros Hk Ho Hl; [done|]. cbn [col_entries_from].
    rewrite blk_lookup_opt_app. destruct (decide (j = o)) as [->|Hne].
    - rewrite Nat.sub_diag in Hl. injection Hl as ->. rewrite decide_False //= decide_True //.
    - have Hl' : ξs !! (j - S o) = Some ξ.
      { replace (j - o) with (S (j - S o)) in Hl by lia. done. }
      case_decide; simpl; [by apply IH; [|lia|]|].
      rewrite decide_False; [by apply IH; [|lia|]|]. intros ?%fcode_app_inj. lia.
  Qed.

  (** The entries [(rc ++ fcode j ++ q, ξs !! j)] for [j ≠ k]. *)
  Definition col_entries (rc q: lpath) (k: nat) (ξs: list positive) : blk_map :=
    col_entries_from rc q k 0 ξs.

  Lemma blk_lookup_opt_col_entries_out rc q k ξs ζm p :
    ¬ col_path rc q (Some k) p →
    blk_lookup_opt (col_entries rc q k ξs ++ ζm) p = blk_lookup_opt ζm p.
  Proof.
    intros Hp. rewrite blk_lookup_opt_app blk_lookup_opt_col_entries_from_out //.
    intros j _ Hj ->. apply Hp. exists j. split; [congruence|done].
  Qed.

  Lemma blk_lookup_opt_col_entries_in rc q k ξs ζm j ξ :
    j ≠ k → ξs !! j = Some ξ →
    blk_lookup_opt (col_entries rc q k ξs ++ ζm) (rc ++ fcode j ++ q) = Some ξ.
  Proof.
    intros Hk Hl. rewrite blk_lookup_opt_app (blk_lookup_opt_col_entries_from_in rc q k 0 ξs j ξ) //; [lia|].
    by rewrite Nat.sub_0_r.
  Qed.

  (** ** Refinements at the new blocking map *)

  Lemma lty_rfn_absorb_dep_other {𝔄 𝔅} (Ke: pctx 𝔅 𝔄) (ty: type 𝔅) α ξs ζm q k j ξ y :
    j ≠ k → ξs !! j = Some ξ →
    lty_rfn (pctx_plug Ke (UniqBlocked ty α)) y (col_entries (pctx_path Ke []) q k ξs ++ ζm) (fcode j ++ q) =
    pctx_rfn Ke y ζm (fcode j ++ q) (inl (PlaceGhost (pctx_get Ke y) ξ)).
  Proof.
    intros Hj Hl. rewrite lty_rfn_plug. cbn [lty_rfn].
    rewrite /blk_rfn (pctx_path_app Ke (fcode j ++ q)) (blk_lookup_opt_col_entries_in _ _ _ _ _ j ξ) //.
    apply pctx_rfn_blk_irrel=> t Ht. apply blk_lookup_opt_col_entries_out.
    intros (j' & Hj' & Heq). destruct (decide (j' = j)) as [->|Hne].
    - apply (Ht []). by rewrite /= Heq (pctx_path_app Ke (fcode j ++ q)).
    - by apply (fcode_suffix_ne t (pctx_path Ke []) q j j'); [lia|].
  Qed.

  Lemma lty_rfn_absorb_dep_self {𝔄 𝔅} (lt: lty 𝔄) (Ke: pctx 𝔅 𝔄) ξs ζm q k y :
    lty_rfn lt y (col_entries (pctx_path Ke []) q k ξs ++ ζm) (fcode k ++ q) = lty_rfn lt y ζm (fcode k ++ q).
  Proof.
    apply lty_rfn_blk_irrel=> r. apply blk_lookup_opt_col_entries_out.
    intros (j' & Hj' & Heq). apply (fcode_suffix_ne r (pctx_path Ke []) q k j'); [congruence|done].
  Qed.

  Lemma big_sepL2_exist_l {A B C} `{!Inhabited C} (Φ: nat → A → B → C → iProp Σ) l1 l2 :
    ([∗ list] j ↦ a; b ∈ l1; l2, ∃ c, Φ j a b c) ⊢
    ∃ cs, ⌜length cs = length l1⌝ ∗ [∗ list] j ↦ a; b ∈ l1; l2, Φ j a b (cs !!! j).
  Proof.
    revert Φ l2. induction l1 as [|a l1 IH]; intros Φ l2.
    - iIntros "H". iExists []. iSplit; [done|]. by iDestruct (big_sepL2_nil_inv_l with "H") as %->.
    - iIntros "H". iDestruct (big_sepL2_cons_inv_l with "H") as (b l2' ->) "[[%c H] Hs]".
      iDestruct (IH (λ j, Φ (S j)) with "Hs") as (cs Hl) "Hs".
      iExists (c :: cs). iSplit; [iPureIntro; simpl; lia|]. rewrite big_sepL2_cons. iFrame.
  Qed.

  Lemma big_sepL2_exist_new {A B C} (Φ: nat → A → C → iProp Σ) (l1: list A) (l2: list B) :
    ([∗ list] j ↦ a; b ∈ l1; l2, ∃ c, Φ j a c) ⊢ ∃ l3, [∗ list] j ↦ a; c ∈ l1; l3, Φ j a c.
  Proof.
    revert Φ l2. induction l1 as [|a l1 IH]; intros Φ l2.
    - iIntros "_". by iExists [].
    - iIntros "H". iDestruct (big_sepL2_cons_inv_l with "H") as (b l2' ->) "[[%c H] Hs]".
      iDestruct (IH (λ j, Φ (S j)) with "Hs") as (l3) "Hs". iExists (c :: l3).
      rewrite big_sepL2_cons. iFrame.
  Qed.

  (** The node: the focused slice place, whose element [k] has a borrowed position [Ke], gives the
      ghost ownership of that position in the other elements (to be shared), and becomes the
      uniform slice place once variables resolved to their values are given back. *)
  Lemma slice_absorb_dep_split {iv: bool} {𝔄 𝔅} `{!Sized 𝔅} (Ke: pctx 𝔅 𝔄) (ty: type 𝔅) α px b m
      ζm ys q tπ d g tid l :
    let lt := pctx_plug Ke (OfTy ty) in
    let lt' := pctx_plug Ke (UniqBlocked ty α) in
    let k := px_len px 0 in
    pctx_fields Ke → lty_colok b lt' = true →
    ltype_obownb [] false false false iv (SliceAtLty lt px lt') m (lty_pat (SliceAtLty lt px lt'))
      (lty_rfn (SliceAtLty lt px lt') ys ζm q) tπ d g tid l -∗
    ∃ fbss: list (list fbyte), ⌜k < length ys⌝ ∗
      ([∗ list] j ↦ y ∈ ys, if decide (j = px_len px 0) then emp else ▷^m ty.(ty_gho_own) (pctx_get Ke y) d g tid) ∗
      ∀ ξs, ⧖((m + S d) `max` g) -∗
        ([∗ list] j ↦ y ∈ ys, if decide (j = px_len px 0) then emp else
          ⟨π, π (uniq_prvar (pctx_get Ke y) (ξs !!! j)) = phantom_cell (pctx_get Ke y) (fbss !!! j) π⟩ ∗
          ▷^m ty.(ty_gho_own) (pctx_get Ke y) d g tid) -∗
        ⌜length ξs = length ys⌝ -∗
        ∃ tπ', ltype_obownb [] false false false iv (SliceLty lt') m (lty_pat (SliceLty lt'))
          (lty_rfn (SliceLty lt') ys (col_entries (pctx_path Ke []) q k ξs ++ ζm) q) tπ' d g tid l.
  Proof.
    intros lt lt' k HK Hc. subst lt lt' k. cbn [ltype_obownb lty_pat lty_rfn].
    rewrite /slice_bnode /sliceat_bnode /elems_bnode /pat_nth /=.
    iIntros "([_ %Hk] & %tπs & %Ht & B)". rewrite length_imap in Hk.
    rewrite big_sepL2_imap_l'.
    iAssert ([∗ list] j ↦ y; tπj ∈ ys; tπs, ∃ fbs: list fbyte,
      (if decide (j = px_len px 0) then emp else ▷^m ty.(ty_gho_own) (pctx_get Ke y) d g tid) ∗
      ∀ ξ, ⧖((m + S d) `max` g) -∗
        (if decide (j = px_len px 0) then emp else
          ⟨π, π (uniq_prvar (pctx_get Ke y) ξ) = phantom_cell (pctx_get Ke y) fbs π⟩ ∗
          ▷^m ty.(ty_gho_own) (pctx_get Ke y) d g tid) -∗
        ∃ tπn, if decide (j = px_len px 0) then
          ltype_obownb [] true false false iv (pctx_plug Ke (UniqBlocked ty α)) m
            (lty_pat (pctx_plug Ke (UniqBlocked ty α))) (lty_rfn (pctx_plug Ke (UniqBlocked ty α)) y ζm (fcode j ++ q))
            tπn d g tid (l +ₗ (j * syn_bsize 𝔄)%nat)
        else ltype_obownb [] true false false iv (pctx_plug Ke (UniqBlocked ty α)) m
            (lty_pat (pctx_plug Ke (UniqBlocked ty α)))
            (pctx_rfn Ke y ζm (fcode j ++ q) (inl (PlaceGhost (pctx_get Ke y) ξ)))
            tπn d g tid (l +ₗ (j * syn_bsize 𝔄)%nat))%I with "[B]" as "B".
    { iApply (big_sepL2_impl with "B"). iIntros "!>" (j y tπj _ _) "H".
      destruct (decide (j = px_len px 0)) as [->|Hj].
      - iExists []. iSplit; [done|]. iIntros (ξ) "_ _". iExists tπj.
        by rewrite (ltype_obownb_colok_o [] false false b).
      - rewrite lty_rfn_plug lty_pat_plug. cbn [lty_rfn].
        iDestruct (obown_plug_fields_split Ke [] m (OfTy ty) (λ ξ, UniqBlocked ty α) _
          (λ _, lty_pat (UniqBlocked ty α)) _ (λ ξ, inl (PlaceGhost (pctx_get Ke y) ξ))
          (λ ξ, λ π, bt_leaf (PlaceGhostB (pctx_get Ke y) ξ π)) y ζm (fcode j ++ q) tπj d g tid _
          (λ fbs, ▷^m ty.(ty_gho_own) (pctx_get Ke y) d g tid)%I
          (λ fbs ξ, ⧖((m + S d) `max` g) ∗
            ⟨π, π (uniq_prvar (pctx_get Ke y) ξ) = phantom_cell (pctx_get Ke y) fbs π⟩ ∗
            ▷^m ty.(ty_gho_own) (pctx_get Ke y) d g tid)%I with "[] H") as (fbs) "[G Cl]"; [done| |].
        { iIntros (iv' tπ' l') "H". iDestruct (ofty_phantom_dep_split with "H") as (fbs) "[G Cl]".
          iExists fbs. iFrame "G". iIntros (ξ) "(⧖ & Obs & G)". iApply ("Cl" with "⧖ Obs G"). }
        iExists fbs. iFrame "G". iIntros (ξ) "⧖ [Obs G]".
        iDestruct ("Cl" $! ξ with "[$⧖ $Obs $G]") as (tπn) "H". iExists tπn.
        by rewrite lty_pat_plug. }
    iDestruct (big_sepL2_exist_l with "B") as (fbss Hfl) "B".
    iDestruct (big_sepL2_sep with "B") as "[Gs Cls]".
    iDestruct (big_sepL2_length with "Gs") as %Hlt.
    rewrite big_sepL2_const_sepL_l. iDestruct "Gs" as "[_ Gs]".
    iExists fbss. iSplit; [done|]. iFrame "Gs". iIntros (ξs) "#⧖ Ins %Hξl".
    iAssert ([∗ list] j ↦ y; tπj ∈ ys; tπs, ∃ tπn,
      ltype_obownb [] true false false iv (pctx_plug Ke (UniqBlocked ty α)) m
        (lty_pat (pctx_plug Ke (UniqBlocked ty α)))
        (lty_rfn (pctx_plug Ke (UniqBlocked ty α)) y (col_entries (pctx_path Ke []) q (px_len px 0) ξs ++ ζm) (fcode j ++ q))
        tπn d g tid (l +ₗ (j * syn_bsize 𝔄)%nat))%I with "[Ins Cls]" as "N".
    { iAssert ([∗ list] j ↦ y; tπj ∈ ys; tπs, if decide (j = px_len px 0) then emp else
        ⟨π, π (uniq_prvar (pctx_get Ke y) (ξs !!! j)) = phantom_cell (pctx_get Ke y) (fbss !!! j) π⟩ ∗
        ▷^m ty.(ty_gho_own) (pctx_get Ke y) d g tid)%I with "[Ins]" as "Ins".
      { rewrite big_sepL2_const_sepL_l. by iFrame. }
      iDestruct (big_sepL2_sep with "[$Ins $Cls]") as "B".
      iApply (big_sepL2_impl with "B"). iIntros "!>" (j y tπj Hy _) "[In Cl]".
      iDestruct ("Cl" $! (ξs !!! j) with "⧖ In") as (tπn) "H". iExists tπn.
      destruct (decide (j = px_len px 0)) as [->|Hj].
      - by rewrite lty_rfn_absorb_dep_self.
      - have [ξ Hξ] : is_Some (ξs !! j).
        { apply lookup_lt_is_Some_2. rewrite Hξl. by eapply lookup_lt_Some. }
        rewrite (lty_rfn_absorb_dep_other Ke ty α ξs ζm q (px_len px 0) j ξ y Hj Hξ).
        by rewrite (list_lookup_total_correct _ _ _ Hξ). }
    iDestruct (big_sepL2_exist_new with "N") as (tπs') "N".
    iExists (λ π, elems_tree tπs' π). iExists tπs'. iSplit; [done|].
    by rewrite big_sepL2_imap_l'.
  Qed.



  Lemma big_sepL_omap_sel {A B} (f: nat → A → option B) (Φ: nat → A → iProp Σ) (Ψ: B → iProp Σ) ys :
    (∀ j y, Φ j y ⊣⊢ match f j y with Some b => Ψ b | None => emp end) →
    ([∗ list] j ↦ y ∈ ys, Φ j y) ⊣⊢ [∗ list] b ∈ omap id (imap f ys), Ψ b.
  Proof.
    induction ys as [|y ys IH] in f, Φ |- *; intros HΦ; [done|].
    rewrite big_sepL_cons imap_cons /= (IH (λ j, f (S j)) (λ j, Φ (S j))); [|intros; apply HΦ].
    rewrite HΦ. destruct (f 0 y); simpl; [first [done|by rewrite big_sepL_cons]|by rewrite left_id].
  Qed.

  Lemma big_sepL_imap' {A B} (f: nat → A → B) (Φ: B → iProp Σ) (l: list A) :
    ([∗ list] b ∈ imap f l, Φ b) ⊣⊢ [∗ list] j ↦ a ∈ l, Φ (f j a).
  Proof.
    induction l as [|a l IH] in f |- *; [done|]. rewrite imap_cons !big_sepL_cons.
    f_equiv. apply (IH (λ j, f (S j))).
  Qed.

  Lemma proph_intro_uniq_list {A 𝔇} E (ys: list A) (f: A → ~~𝔇) :
    ↑prophN ⊆ E → proph_ctx ={E}=∗ ∃ ξs, ⌜length ξs = length ys⌝ ∗
      [∗ list] j ↦ y ∈ ys, 1:[uniq_prvar (f y) (ξs !!! j)] ∗
        proph_constr (uniq_prvar (f y) (ξs !!! j)) (λ _, True%type).
  Proof.
    iIntros (?) "#PC". iInduction ys as [|y ys] "IH".
    - iModIntro. iExists []. by iSplit.
    - iMod (proph_intro (uniq_cell_tyi (f y)) ∅ with "PC") as (ξi _) "[T C]"; [done|].
      iMod "IH" as (ξs Hl) "L". iModIntro. iExists (ξi :: ξs). iSplit; [iPureIntro; simpl; lia|].
      rewrite big_sepL_cons /=. iFrame.
  Qed.

  Lemma lty_fold_plug_fields_lft {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) (X: lty 𝔅) :
    pctx_fields Ke → ⊢ ty_lft (lty_fold (pctx_plug Ke X)) ⊑ ty_lft (lty_fold X).
  Proof.
    intros HK. induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la| | | | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH]
      in X, HK |- *; simpl in HK; try done.
    { iApply lft_incl_refl. }
    apply andb_True in HK as [_ HK]. iApply llftl_incl_trans; [|by iApply IH].
    cbn [pctx_plug lty_fold]. rewrite struct_ty_lfts hmap_app tyl_lfts_app /=.
    iApply lft_intersect_list_submseteq_incl. apply submseteq_inserts_l.
    rewrite /tyl_lfts /=. apply submseteq_inserts_r. done.
  Qed.


  Lemma proph_obs_big_sepL {A} (ys: list A) (φ: nat → A → proph_asn → Prop) :
    ([∗ list] j ↦ y ∈ ys, ⟨π, φ j y π⟩) -∗ ⟨π, ∀ j y, ys !! j = Some y → φ j y π⟩.
  Proof.
    iIntros "L". iInduction ys as [|y ys] "IH" forall (φ).
    - iApply proph_obs_true=> π j y. done.
    - iDestruct "L" as "[O L]". iDestruct ("IH" with "L") as "O'".
      iCombine "O O'" as "O". iApply (proph_obs_impl with "O")=> π [H0 Hs] [|j] y' /= Hy.
      + by injection Hy as <-.
      + by apply Hs.
  Qed.

  Lemma prfn_rsv_absorb_dep {𝔄 𝔇} (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) α px ξs ys ζm q ζl :
    pctx_fields Ke → length ξs = length ys →
    prfn_rsv (lty_rfn (SliceAtLty (pctx_plug Ke (OfTy ty)) px (pctx_plug Ke (UniqBlocked ty α))) ys ζm q) ζl →
    prfn_rsv (lty_rfn (SliceLty (pctx_plug Ke (UniqBlocked ty α))) ys
      (col_entries (pctx_path Ke []) q (px_len px 0) ξs ++ ζm) q)
      (ζl ++ imap (λ j y, uniq_prvar (pctx_get Ke y) (ξs !!! j)) ys).
  Proof.
    intros HK Hl. cbn [lty_rfn prfn_rsv]. rewrite !Forall_lookup. intros H j e He.
    rewrite list_lookup_imap in He. apply fmap_Some in He as (y & Hy & ->).
    have Ho := H j _ (ltac:(rewrite list_lookup_imap Hy; done)). simpl in Ho.
    destruct (decide (j = px_len px 0)) as [->|Hj].
    - rewrite lty_rfn_absorb_dep_self. eapply prfn_rsv_weaken; [|exact Ho]. intros ζ ?. set_solver.
    - have [ξ Hξ] : is_Some (ξs !! j).
      { apply lookup_lt_is_Some_2. rewrite Hl. by eapply lookup_lt_Some. }
      rewrite (lty_rfn_absorb_dep_other Ke ty α ξs ζm q _ j ξ y Hj Hξ).
      rewrite lty_rfn_plug in Ho. cbn [lty_rfn] in Ho.
      eapply (pctx_rfn_rsv_mono Ke y ζm (fcode j ++ q) (inl (PlaceIn (pctx_get Ke y))));
        [by apply pctx_fields_swf|done| | |exact Ho].
      + intros ζ ?. set_solver.
      + intros _. rewrite prfn_rsv_inl. apply place_ghost_rsv_elem. apply elem_of_app; right.
        apply elem_of_list_lookup. exists j. rewrite list_lookup_imap Hy /=.
        by rewrite (list_lookup_total_correct _ _ _ Hξ).
  Qed.

  (** ** The conversion at the whole referent of a unique borrow *)

  Lemma vplace_conv_slice_absorb_dep_uniq {𝔄 𝔅 𝔇} `{!Sized 𝔄} `{!Sized 𝔇} (K: pctx (sliceₛ 𝔄) 𝔅) κ
      (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) α px :
    let lt := pctx_plug Ke (OfTy ty) in
    let lt' := pctx_plug Ke (UniqBlocked ty α) in
    pctx_uend K = Some κ → pctx_fields Ke → lty_colok false lt' = true →
    vplace_conv_genmW K (SliceAtLty lt px lt') (SliceLty lt')
      (λ ξs _ ζm, col_entries (pctx_path Ke []) (pctx_vpath K) (px_len px 0) ξs ++ ζm)
      (λ ξs ys _, length ξs = length ys)
      (λ ξs ys _ π, ∀ j y, j ≠ px_len px 0 → ys !! j = Some y →
        (π (uniq_prvar (pctx_get Ke y) (ξs !!! j))).1 = vπ (pctx_get Ke y) π)
      (λ _: plist (~~) [], True) (λ _ _ _, True) True.
  Proof.
    intros lt lt' Hu HK Hc. subst lt lt'.
    split; [intros Hx; by rewrite (proj2 (pctx_uend_xseen K κ Hu)) in Hx|].
    iIntros (Huk xl x ζm dh gh D tid lh tπh bkh G E _ _ ? HE ? Hdh ? Hvl)
      "#LFT #PROPH #UNIQ #TIME _ #Gk G #⧖D £ ⧗ H".
    have Huok := lty_hok_uend K κ _ Hu Huk.
    set ys := pctx_get K x. set q := pctx_vpath K.
    set X := SliceAtLty (pctx_plug Ke (OfTy ty)) px (pctx_plug Ke (UniqBlocked ty α)).
    set X' := SliceLty (pctx_plug Ke (UniqBlocked ty α)).
    have Hf : lty_fold X' = lty_fold X.
    { rewrite /X /X'. cbn [lty_fold]. f_equal. by apply lty_fold_plug_eq'. }
    rewrite (pctx_kind_uniq K κ) // (pctx_uend_hinv K κ false Hu). cbn [hole_bown hole_ok].
    rewrite !ltype_own_gcp_uniq.
    have Hc1 : lty_is_cpd X by done. have Hn1 : lty_fatb X = false by done.
    rewrite ltype_own_cp_uniq_cpd //. iDestruct "H" as "[[_ C] U]".
    iAssert (G &&{↑NllftG}&&> @[κ ⊓ ty_lft (lty_fold X)])%I as "#Gk'".
    { iApply (guards_transitive with "Gk"). iApply llftl_incl_glb; [by iApply pctx_ulft_uend|by iApply pctx_ulft_uend_fold]. }
    have ?: ↑NllftG ⊆ E. { trans lazyE; [apply lazyE_NllftG|set_solver]. }
    have ?: ↑Nllft ∪ ↑prophN ⊆ E. { trans lazyE; [rewrite /lazyE; solve_ndisj|set_solver]. }
    iMod (fractional.frac_split_guard_in_half NllftG G G with "G []")
      as (γh) "[H1 [H2 [#Gh #Back]]]"; [done|iApply guards_refl|].
    iAssert (fractional.half γh &&{↑NllftG}&&> @[κ])%I as "#Hκ".
    { iApply (guards_transitive with "Gh"). iApply (guards_transitive with "Gk'").
      iApply llftl_intersect_incl_l. }
    iAssert (fractional.half γh &&{↑NllftG}&&> @[ty_lft (lty_fold X)])%I as "#Hty".
    { iApply (guards_transitive with "Gh"). iApply (guards_transitive with "Gk'").
      iApply llftl_intersect_incl_r. }
    iMod (cpd_rebody_gen κ (pctx_hξi K x) (lty_fold X) (lty_pat X) (ltype_obown true false false false X 0)
      (lty_rfn X ys ζm q) dh gh tid lh E (fractional.half γh) with "LFT PROPH UNIQ Hκ H1 C")
      as (κp x₀p bπ) "(%Hcm & #Mo & #Inclp & #Ok & Upd & Close)"; [done|].
    iDestruct (lc_weaken 1 with "£") as "£1"; [lia|].
    iMod (lc_fupd_elim_later with "£1 Upd") as "Upd".
    iMod (guarded_upd_run with "Hty H2 Upd") as "(H2 & #⧖' & %tπ0 & _ & N)"; [set_solver|].
    rewrite utok_false. iCombine "N U" as "N". iEval (rewrite -ltype_obown_split) in "N".
    iDestruct (slice_absorb_dep_split Ke ty α px false 0 ζm ys q tπ0 dh gh tid lh with "N")
      as (fbss Hk) "[Gs Cl]"; [done|done|].
    iMod (proph_intro_uniq_list E ys (pctx_get Ke) with "PROPH") as (ξs Hξl) "Toks"; [solve_ndisj|].
    set vars := imap (λ j y, uniq_prvar (pctx_get Ke y) (ξs !!! j)) ys.
    iDestruct (big_sepL_sep with "Toks") as "[Toks #Cs]".
    iAssert (1:+[vars])%I with "[Toks]" as "Toks"; [by rewrite /vars big_sepL_imap'|].
    iEval (rewrite -(Qp.div_2 1)) in "Toks". iDestruct "Toks" as "[Tk1 Tk2]".
    iModIntro. iSplit; [done|]. iExists ξs, vars, (1/2)%Qp, tπh. iSplit; [done|].
    iSplitR.
    { iApply proph_obs_true=> π. cbn [lty_rfn prfn_den sem_pmeta]. by rewrite !length_fmap !length_imap. }
    iSplit; [iPureIntro; intros ζl Hr; by apply prfn_rsv_absorb_dep|].
    iSplit; [done|]. iFrame "Tk1". iIntros "Tk1".
    set ζm' := col_entries (pctx_path Ke []) q (px_len px 0) ξs ++ ζm.
    iMod ("Close" $! (ltype_obown true false false false X' 0) (lty_pat X') (lty_rfn X' ys ζm' q) dh gh vars
      (1/2)%Qp (utok false X' (lty_pat X') ∗ fractional.half γh ∗
        ⟨π, ∀ j y, j ≠ px_len px 0 → ys !! j = Some y →
          (π (uniq_prvar (pctx_get Ke y) (ξs !!! j))).1 = vπ (pctx_get Ke y) π⟩)%I
      with "[%] [%] [] Tk2 [-Back]") as "(C' & H1 & U & H2 & #ObΦ)".
    { intros ζl Hr. by apply prfn_rsv_absorb_dep. }
    { by rewrite !lty_rfn_pmeta. }
    { iApply proph_obs_true=> π. cbn [lty_rfn prfn_den sem_pmeta]. by rewrite !length_fmap !length_imap. }
    { iIntros "Tk2". iAssert (1:+[vars])%I with "[Tk1 Tk2]" as "Tk".
      { iEval (rewrite -(Qp.div_2 1)). iSplitL "Tk1"; [iExact "Tk1"|iExact "Tk2"]. }
      iEval (rewrite /vars big_sepL_imap') in "Tk".
      iDestruct (cumulative_time_receipt_mono (1 + (D + 1)) with "⧗") as "⧗"; [lia|].
      iDestruct (cumulative_time_receipt_sep with "⧗") as "[⧗1 _]".
      iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗1 ⧖D") as "[_ £a]";
        [solve_ndisj|].
      iAssert (fractional.half γh &&{↑NllftG}&&> @[ty_lft ty])%I as "#Hty'".
      { iApply (guards_transitive with "Hty"). iApply (lty_fold_plug_fields_lft Ke (OfTy ty) HK). }
      set f := λ (j: nat) (y: ~~𝔄), if decide (j = px_len px 0) then None else Some (j, y).
      iAssert ([∗ list] w ∈ omap id (imap f ys),
        proph_constr (uniq_prvar (pctx_get Ke w.2) (ξs !!! w.1)) (λ _, True%type) ∗
        1:[uniq_prvar (pctx_get Ke w.2) (ξs !!! w.1)] ∗ ty.(ty_gho_own) (pctx_get Ke w.2) dh gh tid)%I
        with "[Tk Gs]" as "W".
      { iApply (big_sepL_omap_sel f (λ j y, if decide (j = px_len px 0) then emp else
          proph_constr (uniq_prvar (pctx_get Ke y) (ξs !!! j)) (λ _, True%type) ∗
          1:[uniq_prvar (pctx_get Ke y) (ξs !!! j)] ∗ ty.(ty_gho_own) (pctx_get Ke y) dh gh tid)%I
          (λ w, proph_constr (uniq_prvar (pctx_get Ke w.2) (ξs !!! w.1)) (λ _, True%type) ∗
          1:[uniq_prvar (pctx_get Ke w.2) (ξs !!! w.1)] ∗ ty.(ty_gho_own) (pctx_get Ke w.2) dh gh tid)%I).
        { intros j y. rewrite /f. by case_decide. }
        iCombine "Cs Tk Gs" as "L". rewrite -!big_sepL_sep.
        iApply (big_sepL_impl with "L"). iIntros "!>" (j y _) "(C & T & G)".
        case_decide; [done|]. iFrame. }
      iMod (share_resolve_list ty E (omap id (imap f ys)) (λ w, pctx_get Ke w.2) (λ w, fbss !!! w.1)
        (λ w, ξs !!! w.1) dh gh tid (fractional.half γh) D with "LFT PROPH Hty' H2 £a W")
        as "[H2 W]"; [solve_ndisj|lia|lia|].
      iAssert ([∗ list] j ↦ y ∈ ys, if decide (j = px_len px 0) then emp else
        ⟨π, π (uniq_prvar (pctx_get Ke y) (ξs !!! j)) = phantom_cell (pctx_get Ke y) (fbss !!! j) π⟩ ∗
        ▷^0 ty.(ty_gho_own) (pctx_get Ke y) dh gh tid)%I with "[W]" as "Ins".
      { iApply (big_sepL_omap_sel f _ (λ w, ty.(ty_gho_own) (pctx_get Ke w.2) dh gh tid ∗
          ⟨π, π (uniq_prvar (pctx_get Ke w.2) (ξs !!! w.1)) = phantom_cell (pctx_get Ke w.2) (fbss !!! w.1) π⟩)%I);
          [|iExact "W"].
        intros j y. rewrite /f. case_decide; [done|]. simpl. by rewrite comm. }
      iAssert ⟨π, ∀ j y, j ≠ px_len px 0 → ys !! j = Some y →
        (π (uniq_prvar (pctx_get Ke y) (ξs !!! j))).1 = vπ (pctx_get Ke y) π⟩%I as "#ObΦ".
      { iClear "Cs". iAssert ([∗ list] j ↦ y ∈ ys, ⟨π, j ≠ px_len px 0 →
          (π (uniq_prvar (pctx_get Ke y) (ξs !!! j))).1 = vπ (pctx_get Ke y) π⟩)%I with "[Ins]" as "Os".
        { iApply (big_sepL_impl with "Ins"). iIntros "!>" (j y _) "H". case_decide as Hj.
          - iApply proph_obs_true=> π Hn. done.
          - iDestruct "H" as "[O _]". iApply (proph_obs_impl with "O")=> π -> _. done. }
        iDestruct (proph_obs_big_sepL with "Os") as "O". iApply (proph_obs_impl with "O")=> π Hall j y Hj Hy.
        by apply (Hall j y Hy). }
      iDestruct ("Cl" $! ξs with "⧖' Ins [//]") as (tπ') "N".
      iDestruct (ltype_obown_split with "N") as "[N U]".
      iAssert (⟨π, sem_pmeta (prfn_den (lty_rfn X' ys ζm' q) π) =
        sem_pmeta (prfn_den (lty_rfn X ys ζm q) π)⟩)%I as "#Hsem".
      { iApply proph_obs_true=> π. cbn [lty_rfn prfn_den sem_pmeta]. by rewrite !length_fmap !length_imap. }
      iDestruct (prfn_mobs_change with "Hsem Mo") as "#Mo'"; [by rewrite !lty_rfn_pmeta|].
      iMod (ltype_bown_obs_keep X' URoot false with "Mo' N") as "(#Ob & %Hbd & N)";
        [done|by apply lty_uok_bok|apply lty_rok_rfn|].
      iAssert (▷ pat_ok κp (lty_pat X'))%I as "#Ok'".
      { iNext. rewrite /pat_ok. iApply big_sepL_intro. iIntros "!>" (i β Hi).
        apply elem_of_list_lookup_2 in Hi.
        have Hs : pat_blk_lfts (lty_pat X') ⊆ pat_blk_lfts (lty_pat X) by apply pat_blk_absorb.
        apply Hs, elem_of_list_lookup in Hi as [i' Hi']. by iApply (big_sepL_lookup with "Ok"). }
      iModIntro. iExists tπ'. iSplitR; [iExact "Ob"|]. iSplit; [done|]. iSplitR; [iExact "Ok'"|].
      iSplitL "N"; [|by iFrame]. iNext.
      iEval (rewrite -Hf). iApply (cpd_contents_eager with "LFT PROPH UNIQ Ok' ⧖' Ob N"); [done|].
      right. split_and!; [exact Huok|done|]. rewrite Hf. destruct Hcm as (Hcm1 & Hcm2).
      split; [by rewrite -Hcm1 !lty_rfn_pmeta|done]. }
    iMod (fupd_mask_mono with "(Back H1 H2)") as "G"; [done|].
    iModIntro. iFrame "G ObΦ". rewrite ltype_own_cp_uniq_cpd //. iEval (rewrite -Hf) in "C'".
    iFrame "C' U".
    iPureIntro. by apply lty_feq_ufeq, (lty_uok_feq _ URoot).
  Qed.

  (** ** The rule *)

  (** The absorb at the whole referent of a unique borrow of a slice, for any leaf type: the
      other elements get a blocked leaf from which nothing was lent at the borrowed position [Ke]
      of the focused element, refined by a fresh variable each ([ξs !!! j]), resolved to the
      current value of the leaf (shared at a fresh lifetime to get the tokens of its
      dependencies) and reserved by the borrow; the blocking map gets their entries
      ([col_entries]). *)
  Lemma ghost_vplace_slice_absorb_dep {𝔄 𝔅 𝔇} `{!Sized 𝔄} `{!Sized 𝔇} E L p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) κ px :
    let lt := pctx_plug Ke (OfTy ty) in
    let lt' := pctx_plug Ke (UniqBlocked ty κ) in
    pctx_fields Ke → lty_colok false lt = true → pctx_hnsl K → is_Some (pctx_uend K) →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K (SliceAtLty lt px lt')) +[] (pctx_plug K (SliceLty lt')) +[] 2
      (λ post '-[a], λ mask π, ∀ ξs, length ξs = length (pctx_get K a.1) →
        (∀ j y, j ≠ px_len px 0 → pctx_get K a.1 !! j = Some y →
          (π (uniq_prvar (pctx_get Ke y) (ξs !!! j))).1 = vπ (pctx_get Ke y) π) →
        post -[(a.1, col_entries (pctx_path Ke []) (pctx_vpath K) (px_len px 0) ξs ++ a.2)] mask π).
  Proof.
    intros lt lt' HK Hc Hh [κ0 Hu] Alv.
    have Hc' : lty_colok false lt' = true by eapply lty_colok_plug_fields.
    eapply vplace_ghost_tr; [|apply (vplace_ghost_change_genmW E L p K (SliceAtLty lt px lt') (SliceLty lt')
      +[] +[] -[] (λ ξs _ ζm, col_entries (pctx_path Ke []) (pctx_vpath K) (px_len px 0) ξs ++ ζm)
      (λ ξs ys _, length ξs = length ys)
      (λ ξs ys _ π, ∀ j y, j ≠ px_len px 0 → ys !! j = Some y →
        (π (uniq_prvar (pctx_get Ke y) (ξs !!! j))).1 = vπ (pctx_get Ke y) π)
      (λ _, True) (λ _ _ _, True) True 0)].
    - intros post [a []] mask π Hpost. split; [done|]. intros _ ξs Hl Hπ. by apply Hpost.
    - exact Alv.
    - cbn [lty_fold]. f_equal. by apply lty_fold_plug_eq'.
    - done.
    - rewrite Nat.add_0_r. by apply lty_num_receipts_absorb.
    - apply lty_blk_ok_absorb.
    - done.
    - intros _ _. apply lty_wf_to_all=> s. by apply lty_wfg_slice_absorb.
    - intros ξs y ζm t Ht. rewrite blk_lookup_opt_app blk_lookup_opt_col_entries_from_out //.
      intros j _ _ ->. apply (Ht (pctx_path Ke [] ++ fcode j)). by rewrite -app_assoc.
    - by iIntros.
    - by apply (vplace_conv_slice_absorb_dep_uniq K κ0).
    - by iIntros.
  Qed.

  Lemma type_vplace_slice_absorb_dep_instr {𝔄 𝔅 𝔇} `{!Sized 𝔄} `{!Sized 𝔇} E L I p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) κ px :
    let lt := pctx_plug Ke (OfTy ty) in
    let lt' := pctx_plug Ke (UniqBlocked ty κ) in
    pctx_fields Ke → lty_colok false lt = true → pctx_hnsl K → is_Some (pctx_uend K) →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (SliceAtLty lt px lt')] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (SliceLty lt')])
      (λ post '-[a], λ mask π, ∀ ξs, length ξs = length (pctx_get K a.1) →
        (∀ j y, j ≠ px_len px 0 → pctx_get K a.1 !! j = Some y →
          (π (uniq_prvar (pctx_get Ke y) (ξs !!! j))).1 = vπ (pctx_get Ke y) π) →
        post -[(a.1, col_entries (pctx_path Ke []) (pctx_vpath K) (px_len px 0) ξs ++ a.2)] mask π).
  Proof. intros. apply typed_instr_of_ghost2. by apply ghost_vplace_slice_absorb_dep. Qed.

End absorb_dep.
