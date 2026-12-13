(** * The fancy bytes of a known owned place

  The bytes of an owned place whose bytes are those of its value ([lty_fknown]: unblocked
  and shared-blocked leaves, shared-blocked compound places, boxes, structs without a tail
  and unfolded unions of such places) represent the fancy value of the witness of its
  refinement ([ltype_bown_frepr]). The representation is under a guard at the lifetimes at
  which the place is shared ([lty_blft]): a shared-blocked leaf has its bytes only through a
  guard. It comes with the registry facts of the cells of the value ([greg]), so that the
  representations of the parts of a compound place can be put in a common registry
  ([greg_merge_list]). *)

From stdpp Require Import finite.
From iris.proofmode Require Import proofmode.
From lrust.prophecy Require Import pbrel.
From lrust.typing Require Export type ltype lpath.
From lrust.typing Require Import uniq_util bytes_exact bytes_layout gcont bown_obs place_own pbrel_nodes bmask_plug.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics factoring_props.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅: syn_type.

(** ** Shared values and witnesses *)

(** A shared value of a refinement has the metadata and the fancy value of its witness. *)
Lemma prfn_sval_pmeta {𝔄} (r: prfn 𝔄) y : prfn_sval r y → syn_pmeta y = prfn_pmeta r.
Proof.
  rewrite /prfn_pmeta. move: 𝔄 r y. fix FIX 1. move=> 𝔄 r y.
  destruct r as [lr|r]; [rewrite prfn_wit_inl prfn_sval_inl; by intros ->|].
  destruct 𝔄; simpl; try (destruct r; fail); try done.
  - destruct b; [|done]. intros Hs. f_equal. f_equal. revert r y Hs.
    elim: l=> [|𝔅 𝔅l IH] rs ys /=; [done|].
    destruct rs as [r' rs], ys as [y ys]. intros [Hs Hss]. simpl. f_equal; [by apply FIX|].
    by apply IH.
  - intros Hs. f_equal. rewrite length_fmap. by apply Forall2_length in Hs.
Qed.

Lemma prfn_sval_fval {𝔄} (r: prfn 𝔄) y : prfn_sval r y → syn_fval y = syn_fval (prfn_wit r).
Proof.
  move: 𝔄 r y. fix FIX 1. move=> 𝔄 r y.
  destruct r as [lr|r]; [rewrite prfn_wit_inl prfn_sval_inl; by intros ->|].
  destruct 𝔄; simpl; try (destruct r; fail); try done.
  - destruct r as [[l' r'] ξi]. destruct y as [[[[[l y0] ξ] d'] g'] idx].
    intros (-> & Hs & ->). simpl. by rewrite (prfn_sval_pmeta r' y0 Hs).
  - revert r y. elim: l=> [|𝔅 𝔅l IH] rs ys /=; [done|].
    destruct rs as [r' rs], ys as [y ys]. intros [Hs Hss]. simpl.
    rewrite (FIX _ r' y Hs). specialize (IH rs ys Hss).
    destruct (syn_fval (prfn_wit r')); [|done]. simpl.
    destruct (mapM id (plist_to_list (pmap (λ _ x0, syn_fval x0) ys))) eqn:E1;
      destruct (mapM id (plist_to_list (pmap (λ _ x0, syn_fval x0) (pmap (λ _ r', prfn_wit r') rs)))) eqn:E2;
      simpl in IH |- *; try done; by injection IH as ->.
  - revert r y. elim: l=> [|𝔅 𝔅l IH] s y /=; [by destruct s|].
    destruct s as [r'|s], y as [y'|y']; try done; intros Hs; simpl.
    + by rewrite (FIX _ r' y' Hs).
    + specialize (IH s y' Hs). revert IH.
      destruct (to_xsum (psum_map1 (λ _ x0, syn_fval x0) y')) eqn:E1.
      destruct (to_xsum (psum_map1 (λ _ x0, syn_fval x0) (psum_map1 (λ _ r', prfn_wit r') s))) eqn:E2.
      intros IH. destruct o as [fv|], o0 as [fv0|]; simpl in *; try done.
      injection IH as Hi ->. apply Nat2Z.inj, fin_to_nat_inj in Hi as ->. done.
  - intros Hs. f_equal. induction Hs as [|r' y' es ys Hr _ IH]; [done|].
    simpl. by rewrite (FIX _ r' y' Hr) IH.
  - destruct r as [rc s]. destruct y as [c ys]. simpl. intros [-> Hs]. f_equal. f_equal.
    revert s ys Hs. elim: l=> [|𝔅 𝔅l IH] s ys /=; [by destruct s, ys|].
    destruct s as [[r'|] s], ys as [[z|] ys]; simpl; intros [Hz Hs]; try done; f_equal;
      try (f_equal; by apply FIX); by apply IH.
  - destruct r as [[l' bs] r']. destruct y as [[l bs'] y']. simpl. intros ([= -> ->] & Hs).
    by rewrite (prfn_sval_pmeta r' y' Hs).
Qed.

(** ** Registries *)

(** Two registries that agree on the common cells of [S1] and [S2] have a common extension
    there. *)
Lemma reg_merge (R1 R2: gmap positive (mty * list positive)) (S1 S2: list positive) :
  reg_wf R1 → reg_wf R2 → (∀ g, g ∈ S1 → g ∈ S2 → R1 !! g = R2 !! g) →
  ∃ R, reg_wf R ∧ (∀ g, g ∈ S1 → R !! g = R1 !! g) ∧ (∀ g, g ∈ S2 → R !! g = R2 !! g).
Proof.
  intros HR1 HR2 Hag.
  exists (filter (λ e: positive * (mty * list positive), e.1 ∈ S1) R1 ∪
    filter (λ e: positive * (mty * list positive), e.1 ∈ S2) R2). split_and!.
  - intros g m cs [HL|[_ HL]]%lookup_union_Some_raw; apply map_lookup_filter_Some in HL as [HL _];
      [by eapply HR1|by eapply HR2].
  - intros g Hg. destruct (R1 !! g) as [e|] eqn:He.
    + apply lookup_union_Some_l. by apply map_lookup_filter_Some.
    + rewrite lookup_union_r; [|by apply map_lookup_filter_None; left].
      apply map_lookup_filter_None. destruct (decide (g ∈ S2)) as [Hg2|Hg2].
      * left. by rewrite -(Hag g Hg Hg2).
      * right. intros e _ ?. by apply Hg2.
  - intros g Hg. destruct (decide (g ∈ S1)) as [Hg1|Hg1].
    + destruct (R1 !! g) as [e|] eqn:He.
      * rewrite (lookup_union_Some_l _ _ _ e); [by rewrite -He (Hag g Hg1 Hg)|].
        by apply map_lookup_filter_Some.
      * rewrite lookup_union_r; [|by apply map_lookup_filter_None; left].
        rewrite -(Hag g Hg1 Hg) He. apply map_lookup_filter_None. left. by rewrite -(Hag g Hg1 Hg).
    + rewrite lookup_union_r; [|apply map_lookup_filter_None; right; intros e _ ?; by apply Hg1].
      destruct (R2 !! g) as [e|] eqn:He.
      * by apply map_lookup_filter_Some.
      * by apply map_lookup_filter_None; left.
Qed.

Section greg.
  Context `{!typeG Σ}.

  Lemma gcells_greg R m fbs fv l : frepr R m fbs fv → gcells l m fv ⊢ greg R fv.
  Proof.
    iIntros (Hrep) "C". iIntros (g Hg). by iApply (gcells_cell_in with "C").
  Qed.

  Lemma greg_nocells R fv : fv_cells fv = [] → ⊢ greg R fv.
  Proof. iIntros (Hc g Hg). rewrite Hc in Hg. by apply not_elem_of_nil in Hg. Qed.

  Lemma greg_restrict R R' fv :
    (∀ g, g ∈ fv_cells fv → R' !! g = R !! g) → greg R fv ⊢ greg R' fv.
  Proof.
    iIntros (HR) "#G". iIntros (g Hg). iDestruct ("G" $! g Hg) as (γ m cs Hg') "Hr".
    iExists γ, m, cs. iFrame "Hr". iPureIntro. by rewrite HR.
  Qed.

  (** Registries with the registry facts of their cells agree on their common cells. *)
  Lemma greg_agree R1 R2 fv1 fv2 :
    reg_wf R1 → reg_wf R2 → greg R1 fv1 -∗ greg R2 fv2 -∗
    ⌜∀ g, g ∈ fv_cells fv1 → g ∈ fv_cells fv2 → R1 !! g = R2 !! g⌝.
  Proof.
    iIntros (HR1 HR2) "#G1 #G2 %g %Hg1 %Hg2".
    iDestruct ("G1" $! g Hg1) as (γ1 m1 cs1 HL1) "Hr1".
    iDestruct ("G2" $! g Hg2) as (γ2 m2 cs2 HL2) "Hr2".
    iDestruct (gcell_reg_agree with "Hr1 Hr2") as %[_ <-].
    rewrite HL1 HL2. rewrite (proj1 (HR1 _ _ _ HL1)) (proj1 (HR2 _ _ _ HL2)). done.
  Qed.

  (** The registries of a list of values with their registry facts have a common
      extension on their cells. *)
  Lemma greg_merge_list (ps: list (gmap positive (mty * list positive) * FValue)) :
    Forall (λ p, reg_wf p.1) ps →
    ([∗ list] p ∈ ps, greg p.1 p.2) ⊢
    ∃ R, ⌜reg_wf R ∧ Forall (λ p, ∀ g, g ∈ fv_cells p.2 → R !! g = p.1 !! g) ps⌝ ∗
      [∗ list] p ∈ ps, greg R p.2.
  Proof.
    induction ps as [|[R0 fv0] ps IH]; iIntros (Hwf) "Gs".
    { iExists ∅. iSplit; [|done]. iPureIntro. split; [|done]. intros g m cs. by rewrite lookup_empty. }
    apply Forall_cons in Hwf as [HR0 Hwf]. rewrite big_sepL_cons. iDestruct "Gs" as "[#G0 Gs]".
    iDestruct (IH Hwf with "Gs") as (R' [HR' Hag']) "#Gs'".
    set S2 := concat ((λ p, fv_cells p.2) <$> ps).
    iAssert ⌜∀ g, g ∈ fv_cells fv0 → g ∈ S2 → R0 !! g = R' !! g⌝%I as %Hag.
    { iIntros (g Hg0 Hg2). apply elem_of_list_In, in_concat in Hg2 as (cs & Hcs & Hg).
      apply elem_of_list_In, elem_of_list_fmap in Hcs as (p & -> & Hp).
      apply elem_of_list_lookup in Hp as [k Hk].
      iDestruct (big_sepL_lookup with "Gs'") as "Gp"; [done|].
      iDestruct (greg_agree with "G0 Gp") as %Hag0; [done|done|].
      iPureIntro. apply Hag0; [done|by apply elem_of_list_In]. }
    destruct (reg_merge R0 R' (fv_cells fv0) S2 HR0 HR' Hag) as (R & HR & H1 & H2).
    have Hin : ∀ k p g, ps !! k = Some p → g ∈ fv_cells p.2 → g ∈ S2.
    { intros k p g Hk Hg. apply elem_of_list_In, in_concat. exists (fv_cells p.2).
      split; [|by apply elem_of_list_In]. apply elem_of_list_In, elem_of_list_fmap.
      exists p. split; [done|]. by eapply elem_of_list_lookup_2. }
    iExists R. iSplit.
    { iPureIntro. split; [done|]. constructor; [done|].
      apply Forall_lookup=> k p Hk g Hg. rewrite (H2 g (Hin k p g Hk Hg)).
      exact (Forall_lookup_1 _ _ _ _ Hag' Hk g Hg). }
    rewrite big_sepL_cons. iSplit; [by iApply (greg_restrict with "G0")|].
    iApply big_sepL_intro. iIntros "!>" (k p Hk). iDestruct (big_sepL_lookup with "Gs'") as "Gp"; [done|].
    iApply (greg_restrict with "Gp"). intros g Hg. exact (H2 g (Hin k p g Hk Hg)).
  Qed.
End greg.

(** ** Guards of persistent propositions *)

Section guards_pers.
  Context `{!typeG Σ}.

  Lemma guards_pers_intro G F n (P: iProp Σ) : Persistent P → P ⊢ G &&{F; n}&&> P.
  Proof.
    iIntros (?) "#P". iApply (guards_weaken_rhs_wand with "[]"); [iApply (guards_true _ G)|].
    iIntros "!> _". iFrame "P". by iIntros.
  Qed.

  Lemma guards_pers_weaken G F n (P Q: iProp Σ) :
    Persistent Q → (P ⊢ Q) → (G &&{F; n}&&> P) ⊢ G &&{F; n}&&> Q.
  Proof.
    iIntros (? HPQ) "#G". iApply (guards_weaken_rhs_wand with "G"). iIntros "!> P".
    iDestruct (bi.persistent_entails_r _ _ HPQ with "P") as "[P #Q]". iFrame "Q". by iIntros.
  Qed.

  Lemma guards_pers_list {A} (G: iProp Σ) F n (Ψ: nat → A → iProp Σ) (ys: list A) :
    (∀ j y, Persistent (Ψ j y)) →
    ([∗ list] j ↦ y ∈ ys, G &&{F; n}&&> Ψ j y) -∗ G &&{F; n}&&> [∗ list] j ↦ y ∈ ys, Ψ j y.
  Proof.
    intros HP. induction ys as [|y ys IH] in Ψ, HP |- *; simpl.
    - iIntros "_". by iApply guards_pers_intro.
    - iIntros "[#G1 Gs]". iDestruct (IH (λ j, Ψ (S j)) (λ j, HP (S j)) with "Gs") as "#G2".
      iApply (guards_and_point with "G1 G2"); [apply point_prop_of_pers; apply _|].
      iIntros "H". iDestruct "H" as "[#A #B]". iFrame "A B".
  Qed.

  Lemma lft_foldr_incl (κs: list lft) i κ' :
    κs !! i = Some κ' → ⊢ foldr (λ κ κ', κ ⊓ κ') static κs ⊑ κ'.
  Proof.
    revert i. induction κs as [|κ0 κs IH]; intros [|i] Hi; simpl in Hi; try done.
    - injection Hi as <-. iApply llftl_intersect_incl_l.
    - iApply llftl_incl_trans; [iApply llftl_intersect_incl_r|]. by iApply IH.
  Qed.
End guards_pers.

(** ** Known places *)

Section bown_frepr.
  Context `{!typeG Σ}.

  (** The places whose bytes are those of their values: unblocked and shared-blocked leaves,
      shared-blocked compound places, boxes, structs without a tail of sized such places and
      unfolded unions whose valid fields are sized such places. *)
  Fixpoint lty_fknown {𝔄} (lt: lty 𝔄) : Prop :=
    match lt with
    | OfTy _ | ShrBlocked _ _ | OwnPtrLty _ _ => True
    | GStructLty _ u lts => u = false ∧
        foldr and True (hcmap (λ 𝔅 lt, syn_sized 𝔅 ∧ lty_fknown lt) lts)
    | UnionLty _ _ lts => foldr and True (hcmap (λ 𝔅 ol, match ol with
        | Some lt => syn_sized 𝔅 ∧ lty_fknown lt | None => True end) lts)
    | _ => False
    end.

  (** The bytes of the byte tree [tπ] represent the fancy value of the witness of [r], which
      has no mask, in a registry with the registry facts of its cells. *)
  Definition bfrepr {𝔄} (r: prfn 𝔄) (tπ: proph btree) : iProp Σ :=
    ∃ R fv, ⌜reg_wf R ∧ syn_fval (prfn_wit r) = Some fv ∧
      (∀ π, frepr R (syn_mty 𝔄) (bt_bytes (tπ π)) fv) ∧
      (∀ n π, prfn_bmask r n π = replicate n None)⌝ ∗ greg R fv.

  Global Instance bfrepr_persistent {𝔄} (r: prfn 𝔄) tπ : Persistent (bfrepr r tπ).
  Proof. apply _. Qed.

  (** Frozen bytes at a value with a shared value of [r]. *)
  Lemma bytes_frz_bfrepr {𝔄} (ty: type 𝔄) l y fbs (r: prfn 𝔄) (tπ: proph btree) :
    prfn_sval r y → (∀ π, bt_bytes (tπ π) = fbs) → bytes_frz ty l y fbs ⊢ bfrepr r tπ.
  Proof.
    iIntros (Hy Hb) "[_ (%R & %fv & _ & ((_ & %fv' & %Hfv' & %Hrep) & %HR & %Hfv) & C)]".
    rewrite Hfv in Hfv'. injection Hfv' as <-. rewrite -ty_fval_eq in Hfv. rewrite -ty_mty_eq in Hrep.
    iDestruct (gcells_greg with "C") as "#G"; [by rewrite (ty_mty_eq ty) in Hrep|].
    iExists R, fv. iFrame "G". iPureIntro. split_and!; [done| |by intros π; rewrite Hb|].
    - by rewrite -(prfn_sval_fval r y Hy).
    - intros n π. by apply (prfn_sval_bmask r y).
  Qed.

  Definition bown_frepr_stmt {𝔄} (lt: lty 𝔄) : Prop :=
    ∀ bk o iv m x ζm q tπ d g tid l, syn_sized 𝔄 → lty_fknown lt →
      ltype_obownb bk o false false iv lt m (lty_pat lt) (lty_rfn lt x ζm q) tπ d g tid l ⊢
      @[lty_blft lt] &&{↑NllftG; 1}&&> bfrepr (lty_rfn lt x ζm q) tπ.

  (** The bytes of the byte trees [tπs] of the fields [rs] of a struct represent the fancy
      values of their witnesses in a common registry. *)
  Definition ffrepr {𝔄l} (rs: plist (λ 𝔅, prfn 𝔅) 𝔄l) (tπs: list (proph btree)) : iProp Σ :=
    ∃ R fvs, ⌜reg_wf R ∧ length tπs = length 𝔄l ∧
      mapM id (plist_to_list (pmap (λ _ r, syn_fval (prfn_wit r)) rs)) = Some fvs ∧
      (∀ k m fv tπk, (syn_mty <$> 𝔄l) !! k = Some m → fvs !! k = Some fv → tπs !! k = Some tπk →
        ∀ π, frepr R m (bt_bytes (tπk π)) fv) ∧
      pforall (λ _ r, ∀ n π, prfn_bmask r n π = replicate n None) rs⌝ ∗ greg R (FVTuple fvs).

  Global Instance ffrepr_persistent {𝔄l} (rs: plist (λ 𝔅, prfn 𝔅) 𝔄l) tπs :
    Persistent (ffrepr rs tπs).
  Proof. apply _. Qed.

  Lemma bfrepr_ffrepr_cons {𝔅 𝔄l} (r: prfn 𝔅) (rs: plist (λ 𝔅, prfn 𝔅) 𝔄l) tπ tπs :
    bfrepr r tπ ∗ ffrepr rs tπs ⊢ ffrepr (𝔄l:=𝔅 :: 𝔄l) (r -:: rs) (tπ :: tπs).
  Proof.
    iIntros "[(%R0 & %fv0 & (%HR0 & %Hfv0 & %Hrep0 & %Hm0) & #G0)
      (%R1 & %fvs & (%HR1 & %Hlen & %Hfvs & %Hrep1 & %Hm1) & #G1)]".
    iDestruct (greg_merge_list [(R0, fv0); (R1, FVTuple fvs)] with "[]") as
      (R [HR HF]) "_";
      [apply Forall_cons_2; [done|apply Forall_cons_2; [done|apply Forall_nil_2]]|by iFrame "G0 G1"|].
    apply Forall_cons in HF as [H0 HF]. apply Forall_cons in HF as [H1 _]. simpl in H0, H1.
    iExists R, (fv0 :: fvs). iSplit.
    - iPureIntro. split_and!; [done|by rewrite /= Hlen|by rewrite /= Hfv0 /= Hfvs|..|by split].
      intros [|k] m' fv tπk; simpl.
      + intros [= <-] [= <-] [= <-] π. eapply frepr_restrict; [apply Hrep0|]. apply H0.
      + intros Hm Hf Ht π. eapply frepr_restrict; [by apply (Hrep1 k m' fv tπk)|].
        intros g' Hg'. apply H1. by eapply fv_cells_tuple.
    - iIntros (g' Hg'). apply fv_cells_tuple_inv in Hg' as ([|k] & fv & Hk & Hg); simpl in Hk.
      + injection Hk as <-. iDestruct ("G0" $! g' Hg) as (γ m' cs HL) "Hr".
        iExists γ, m', cs. iFrame "Hr". by rewrite H0.
      + have Hg1 : g' ∈ fv_cells (FVTuple fvs) by eapply fv_cells_tuple.
        iDestruct ("G1" $! g' Hg1) as (γ m' cs HL) "Hr".
        iExists γ, m', cs. iFrame "Hr". by rewrite H1.
  Qed.

  Lemma fields_bown_frepr {𝔄l} bk o iv m (lts: hlist lty 𝔄l) offs ζm q j xs tπs d g tid l :
    HForall (λ _ lt, bown_frepr_stmt lt) lts →
    foldr and True (hcmap (λ 𝔅 lt, syn_sized 𝔅 ∧ lty_fknown lt) lts) →
    fields_bnode offs (hmap_lastb (λ _ b lt, ltype_obownb bk o false (false && (false && b)) iv lt m) true lts)
      (hcmap (λ _ lt, lty_pat lt) lts) (fields_rfn ζm q lts j xs) tπs d g tid l ⊢
    @[foldr (λ κ κ', κ ⊓ κ') static (hcmap (λ _ lt, lty_blft lt) lts)] &&{↑NllftG; 1}&&>
      ffrepr (fields_rfn ζm q lts j xs) tπs.
  Proof.
    intros IH. revert offs j xs tπs. induction IH as [|𝔅 𝔅l lt lts Hlt _ IH'];
      intros offs j xs tπs Hk.
    { iIntros (->). iApply guards_pers_intro. iExists ∅, []. iSplit; [|by iApply greg_nocells].
      iPureIntro. split_and!; [intros ???; by rewrite lookup_empty|done|done| |done].
      intros ????. by rewrite lookup_nil. }
    destruct offs as [|o0 offs]; [by iIntros "[]"|]. destruct tπs as [|tπ0 tπs]; [by iIntros "[]"|].
    destruct Hk as [[Hs0 Hk0] Hks]. cbn [fields_bnode hmap_lastb fields_rfn phd ptl].
    iIntros "[H0 H]".
    iDestruct (Hlt with "H0") as "#G0"; [done|done|].
    iDestruct (IH' with "H") as "#G1"; [done|].
    iAssert (@[lty_blft lt ⊓ foldr (λ κ κ', κ ⊓ κ') static (hcmap (λ _ lt, lty_blft lt) lts)]
      &&{↑NllftG; 1}&&> (bfrepr (lty_rfn lt (phd xs) ζm (fcode j ++ q)) tπ0 ∗
        ffrepr (fields_rfn ζm q lts (S j) (ptl xs)) tπs))%I as "#G2".
    { iApply (guards_and_point _ (bfrepr (lty_rfn lt (phd xs) ζm (fcode j ++ q)) tπ0)
        (ffrepr (fields_rfn ζm q lts (S j) (ptl xs)) tπs) with "[] []");
        [apply point_prop_of_pers; apply _|by iIntros "[#$ #$]"| |].
      - iApply (guards_transitive_right with "[] G0"). iApply llftl_intersect_incl_l.
      - iApply (guards_transitive_right with "[] G1"). iApply llftl_intersect_incl_r. }
    iApply (guards_pers_weaken _ _ _ _ _ _ (bfrepr_ffrepr_cons _ _ _ _) with "G2").
  Qed.

  Lemma plist_pmap_fval_wit {𝔄l} (rs: plist (λ 𝔅, prfn 𝔅) 𝔄l) :
    plist_to_list (pmap (λ _ x0, syn_fval x0) (pmap (λ _ r', prfn_wit r') rs)) =
    plist_to_list (pmap (λ _ r, syn_fval (prfn_wit r)) rs).
  Proof. induction 𝔄l as [|𝔅 𝔄l IH]; [done|]. destruct rs as [r rs]. by rewrite /= IH. Qed.

  (** A struct without a tail: its fields at their offsets, over its plain padding. *)
  Lemma ffrepr_struct L {𝔄l} (rs: plist (λ 𝔅, prfn 𝔅) 𝔄l) tπs bs (tπ: proph btree) :
    length bs = struct_size L 𝔄l →
    (∀ π, tπ π = struct_tree (struct_goffs L false 𝔄l) tπs bs π) →
    ffrepr rs tπs ⊢ bfrepr (𝔄:=structₛ L 𝔄l) (inr rs) tπ.
  Proof.
    iIntros (Hbs Htπ) "(%R & %fvs & (%HR & %Hlen & %Hfvs & %Hrep & %Hm) & #G)".
    iExists R, (FVTuple fvs). iFrame "G". iPureIntro.
    have Hlo := length_struct_offs L 𝔄l.
    have Hlf : length (struct_fields L 𝔄l) = length 𝔄l.
    { rewrite /struct_fields length_zip_with length_fmap. lia. }
    have Hlv : length fvs = length 𝔄l.
    { apply mapM_Some in Hfvs. rewrite -(Forall2_length _ _ _ Hfvs) length_plist_to_list. done. }
    split_and!; [done| | |].
    - change (syn_fval (𝔄:=structₛ L 𝔄l) (prfn_wit (𝔄:=structₛ L 𝔄l) (inr rs))) with
        (FVTuple <$> mapM id (plist_to_list (pmap (λ _ x0, syn_fval x0) (pmap (λ _ r', prfn_wit r') rs)))).
      by rewrite plist_pmap_fval_wit Hfvs.
    - intros π. rewrite Htπ syn_mty_struct /struct_tree.
      change (bt_bytes (bt_fill ?o ?ts ?b)) with (fill_fields (zip o (bt_bytes <$> ts)) b).
      rewrite /struct_goffs. set es := bt_bytes <$> ((λ tπ, tπ π) <$> tπs).
      have Hes : Forall2 (λ f e, length e = mty_size f.2) (struct_fields L 𝔄l) es.
      { apply Forall2_lookup=> k. rewrite /es !list_lookup_fmap /struct_fields lookup_zip_with list_lookup_fmap.
        destruct (𝔄l !! k) as [𝔅|] eqn:Ha; last first.
        { have Ho : struct_offs L 𝔄l !! k = None by apply lookup_ge_None; apply lookup_ge_None in Ha; lia.
          have Ht : tπs !! k = None by apply lookup_ge_None; apply lookup_ge_None in Ha; lia.
          rewrite Ho Ht. constructor. }
        have [o' Ho] : is_Some (struct_offs L 𝔄l !! k).
        { apply lookup_lt_is_Some_2. apply lookup_lt_Some in Ha. lia. }
        have [tπk Ht] : is_Some (tπs !! k).
        { apply lookup_lt_is_Some_2. apply lookup_lt_Some in Ha. lia. }
        have [fv Hfv] : is_Some (fvs !! k).
        { apply lookup_lt_is_Some_2. apply lookup_lt_Some in Ha. lia. }
        rewrite Ho Ht /=. constructor. simpl. eapply frepr_length; [done|].
        apply (Hrep k (syn_mty 𝔅) fv tπk); [by rewrite list_lookup_fmap Ha|done|done]. }
      have Hoffs : (struct_fields L 𝔄l).*1 = struct_offs L 𝔄l.
      { rewrite /struct_fields fst_zip; [done|]. rewrite length_fmap. lia. }
      apply frepr_tuple_iff. split_and!.
      + by rewrite length_fill_fields length_fmap Hbs.
      + by rewrite Hlv Hlf.
      + intros k [o' m'] fv Hf Hfv. rewrite /struct_fields lookup_zip_with list_lookup_fmap in Hf.
        destruct (struct_offs L 𝔄l !! k) as [o''|] eqn:Ho; [|done].
        destruct (𝔄l !! k) as [𝔅|] eqn:Ha; [|done]. simpl in Hf. injection Hf as <- <-.
        have [tπk Ht] : is_Some (tπs !! k).
        { apply lookup_lt_is_Some_2. apply lookup_lt_Some in Ha. lia. }
        rewrite (list_slice_fill_zip (struct_fields L 𝔄l) _ es _ k o'' (syn_mty 𝔅) (bt_bytes (tπk π)));
          [|done|apply struct_fields_disjoint| |done| | ].
        * apply (Hrep k (syn_mty 𝔅) fv tπk); [by rewrite list_lookup_fmap Ha|done|done].
        * rewrite length_fmap Hbs. apply struct_fields_bounds.
        * by rewrite /struct_fields lookup_zip_with list_lookup_fmap Ho Ha.
        * by rewrite /es !list_lookup_fmap Ht.
      + by apply (pad_plain_fill _ _ es).
    - intros n π. by apply struct_bmask_none.
  Qed.

  (** A valid field [j] of a union, at its byte tree. *)
  Definition uentry_frepr {𝔅l} (rs: plist (λ 𝔅, option (prfn 𝔅)) 𝔅l)
      (tπs: fin (length 𝔅l) → proph btree) (j: fin (length 𝔅l)) : iProp Σ :=
    match rs -!! j with Some rj => bfrepr rj (tπs j) | None => True end.

  Global Instance uentry_frepr_persistent {𝔅l} (rs: plist (λ 𝔅, option (prfn 𝔅)) 𝔅l) tπs j :
    Persistent (uentry_frepr rs tπs j).
  Proof. rewrite /uentry_frepr. destruct (rs -!! j); apply _. Qed.

  (** The valid fields of a union in a common registry. *)
  Lemma uentry_frepr_merge {𝔅l} (rs: plist (λ 𝔅, option (prfn 𝔅)) 𝔅l) tπs (js: list (fin (length 𝔅l))) :
    ([∗ list] j ∈ js, uentry_frepr rs tπs j) ⊢
    ∃ R, ⌜reg_wf R ∧ ∀ j rj, j ∈ js → rs -!! j = Some rj → ∃ fv, syn_fval (prfn_wit rj) = Some fv ∧
        (∀ π, frepr R (syn_mty (𝔅l !!ₗ j)) (bt_bytes (tπs j π)) fv) ∧
        (∀ n π, prfn_bmask rj n π = replicate n None)⌝ ∗
      [∗ list] j ∈ js, match rs -!! j with
        | Some rj => ∃ fv, ⌜syn_fval (prfn_wit rj) = Some fv⌝ ∗ greg R fv | None => True end.
  Proof.
    induction js as [|j js IH]; iIntros "Hs".
    { iExists ∅. iSplit; [|done]. iPureIntro. split; [intros ???; by rewrite lookup_empty|].
      intros ?? Hj. by apply not_elem_of_nil in Hj. }
    rewrite big_sepL_cons. iDestruct "Hs" as "[Hj Hs]".
    iDestruct (IH with "Hs") as (R' [HR' H']) "#Gs'". rewrite /uentry_frepr.
    destruct (rs -!! j) as [rj|] eqn:Ej; last first.
    { iExists R'. iSplit; [|by rewrite big_sepL_cons Ej; iFrame "Gs'"]. iPureIntro. split; [done|].
      intros j' rj' [->|Hj']%elem_of_cons Hr; [by rewrite Ej in Hr|by apply H']. }
    iDestruct "Hj" as (R0 fv0 (HR0 & Hfv0 & Hrep0 & Hm0)) "#G0".
    set S2 := concat ((λ j', match rs -!! j' ≫= (λ r, syn_fval (prfn_wit r)) with
      | Some fv => fv_cells fv | None => [] end) <$> js).
    have HS2 : ∀ j' r fv g, j' ∈ js → rs -!! j' = Some r → syn_fval (prfn_wit r) = Some fv →
        g ∈ fv_cells fv → g ∈ S2.
    { intros j' r fv g Hj' Hr Hfv Hg. apply elem_of_list_In, in_concat. eexists. split; [|by apply elem_of_list_In].
      apply elem_of_list_In, elem_of_list_fmap. exists j'. split; [|done]. by rewrite Hr /= Hfv. }
    iAssert ⌜∀ g, g ∈ fv_cells fv0 → g ∈ S2 → R0 !! g = R' !! g⌝%I as %Hag.
    { iIntros (g Hg0 Hg2). apply elem_of_list_In, in_concat in Hg2 as (cs & Hcs & Hg).
      apply elem_of_list_In, elem_of_list_fmap in Hcs as (j' & -> & Hj').
      destruct (rs -!! j') as [r|] eqn:Er; [|by apply elem_of_list_In in Hg; apply not_elem_of_nil in Hg].
      simpl in Hg. destruct (syn_fval (prfn_wit r)) as [fv|] eqn:Ef;
        [|by apply elem_of_list_In in Hg; apply not_elem_of_nil in Hg].
      apply elem_of_list_lookup in Hj' as [k Hk].
      iDestruct (big_sepL_lookup with "Gs'") as "Gp"; [done|]. rewrite Er.
      iDestruct "Gp" as (fv' Hfv') "Gp". rewrite Ef in Hfv'. injection Hfv' as <-.
      iDestruct (greg_agree with "G0 Gp") as %Hag0; [done|done|].
      iPureIntro. apply Hag0; [done|by apply elem_of_list_In]. }
    destruct (reg_merge R0 R' (fv_cells fv0) S2 HR0 HR' Hag) as (R & HR & H1 & H2).
    iExists R. iSplit.
    - iPureIntro. split; [done|]. intros j' rj' [->|Hj']%elem_of_cons Hr.
      + rewrite Ej in Hr. injection Hr as <-. exists fv0. split_and!; [done| |done].
        intros π. eapply frepr_restrict; [apply Hrep0|]. apply H1.
      + destruct (H' j' rj' Hj' Hr) as (fv & Hfv & Hrep & Hm). exists fv. split_and!; [done| |done].
        intros π. eapply frepr_restrict; [apply Hrep|]. intros g Hg. apply H2. by eapply HS2.
    - rewrite big_sepL_cons Ej. iSplit.
      { iExists fv0. iSplit; [done|]. by iApply (greg_restrict with "G0"). }
      iApply big_sepL_intro. iIntros "!>" (k j' Hk). iDestruct (big_sepL_lookup with "Gs'") as "Gp"; [done|].
      destruct (rs -!! j') as [r|] eqn:Er; [|done]. iDestruct "Gp" as (fv Hfv) "Gp".
      iExists fv. iSplit; [done|]. iApply (greg_restrict with "Gp"). intros g Hg. apply H2.
      eapply HS2; [by eapply elem_of_list_lookup_2|done|done|done].
  Qed.

  (** An unfolded union: its valid fields, apart if they may embed cells, at their byte trees,
      and plain bytes elsewhere. *)
  Lemma uentry_frepr_union UL {𝔅l} rc (rs: plist (λ 𝔅, option (prfn 𝔅)) 𝔅l) fbs tπs tπ vm :
    (∀ j: fin (length 𝔅l), vm !! fin_to_nat j = Some true ↔ is_Some (rs -!! j)) →
    uapart UL 𝔅l vm → length fbs = union_size UL 𝔅l → union_tpin UL 𝔅l fbs vm tπs tπ →
    union_frest UL 𝔅l rc vm fbs → union_cpins UL rc rs tπ →
    ([∗ list] j ∈ fin_enum (length 𝔅l), uentry_frepr rs tπs j) ⊢
    bfrepr (𝔄:=unionₛ UL 𝔅l) (inr (rc, rs)) tπ.
  Proof.
    iIntros (Hvm Hap Hlen Htp Hfr Hcp) "Hs".
    iDestruct (uentry_frepr_merge with "Hs") as (R [HR Hf]) "#Gs".
    set ys := pmap (λ _ (o: option (prfn _)), match o with Some r' => Some (prfn_wit r') | None => None end) rs.
    have Hys : ∀ j, ys -!! j = match rs -!! j with Some r' => Some (prfn_wit r') | None => None end.
    { intros j. by rewrite /ys plookup_pmap. }
    have Hsome : ∀ j, is_Some (ys -!! j) ↔ is_Some (rs -!! j).
    { intros j. rewrite Hys. destruct (rs -!! j); split; intros [? ?]; try done; by eexists. }
    have Hin : ∀ j, j ∈ fin_enum (length 𝔅l) by intros j; apply elem_of_fin_enum.
    have Hmk : ∀ j a, rs -!! j = Some a → ∀ n π, prfn_bmask a n π = replicate n None.
    { intros j a Ha. by destruct (Hf j a (Hin j) Ha) as (_ & _ & _ & ?). }
    have Hrc : ∀ π, union_fchunks UL 𝔅l (bt_bytes (tπ π)) = rc.
    { intros π. rewrite (proj1 Hcp π) /prfn_uchunks. apply popt_fold_off_id.
      intros j a acc Ha. rewrite (Hmk j a Ha). apply uover_none. }
    have Hfold : ∀ π, ∃ ces, syn_fval (𝔄:=unionₛ UL 𝔅l) (rc, ys) = Some (FVUnion rc ces) ∧
        frepr R (syn_mty (unionₛ UL 𝔅l)) (bt_bytes (tπ π)) (FVUnion rc ces) ∧
        ∀ e, e ∈ ces → ∃ j: fin (length 𝔅l), fin_to_nat j = e.1 ∧
          ∃ y, ys -!! j = Some y ∧ syn_fval y = Some e.2.
    { intros π. destruct (Htp π) as (HlT & Hsl & Hfk).
      destruct (union_frepr_fold R UL 𝔅l ys (bt_bytes (tπ π))) as (ces & Hfv & Hrep & _ & Hce).
      - by rewrite HlT Hlen.
      - intros k fb Hk Hn. have Hfr' : ufree UL 𝔅l vm k.
        { intros j Hj. apply Hn. apply Hsome, Hvm, Hj. }
        rewrite (Hfk k Hfr') in Hk. by apply (proj1 Hfr k fb Hk).
      - intros i j Hij Hi Hj. apply Hap; [done|apply Hvm, Hsome, Hi|apply Hvm, Hsome, Hj].
      - intros j y Hy. rewrite Hys in Hy. destruct (rs -!! j) as [rj|] eqn:Ej; [|done].
        injection Hy as <-. destruct (Hf j rj (Hin j) Ej) as (fv & Hfv & Hrep & _).
        exists fv. split; [done|]. have Hsj := Hsl j. rewrite /fslice in Hsj.
        rewrite Hsj; [apply Hrep|]. apply Hvm. by rewrite Ej.
      - rewrite Hrc in Hfv Hrep. exists ces. split_and!; [done|done|done]. }
    destruct (Hfold inhabitant) as (ces & Hfv & _ & Hce).
    iExists R, (FVUnion rc ces). iSplit.
    - iPureIntro. split_and!; [done|done| |].
      + intros π. destruct (Hfold π) as (ces' & Hfv' & Hrep & _). rewrite Hfv in Hfv'.
        by injection Hfv' as <-.
      + intros n π. cbn [prfn_bmask]. apply popt_fold_off_id. intros j a acc Ha.
        rewrite (Hmk j a Ha). apply bmask_merge_nones.
    - iIntros (g Hg). apply fv_cells_union_inv in Hg as (k & e & Hk & Hg).
      destruct (Hce e (elem_of_list_lookup_2 _ _ _ Hk)) as (j & _ & y & Hy & Hfy).
      rewrite Hys in Hy. destruct (rs -!! j) as [rj|] eqn:Ej; [|done]. injection Hy as <-.
      have Hinj := Hin j. apply elem_of_list_lookup in Hinj as [i Hi].
      iDestruct (big_sepL_lookup with "Gs") as "Gj"; [exact Hi|]. rewrite Ej.
      iDestruct "Gj" as (fv Hfv') "Gj". rewrite Hfy in Hfv'. injection Hfv' as <-. by iApply "Gj".
  Qed.

  Lemma ltype_bown_frepr_gen {𝔄} (lt: lty 𝔄) : bown_frepr_stmt lt.
  Proof.
    induction 𝔄, lt as [𝔅 ty|𝔅 ty α|𝔅 lt' κ' _|𝔅 n lt' _|𝔄l L u lts IH|𝔅 lt' α _|𝔅l EL tyl i lt' IH|
      𝔅 lt' κ' _|𝔅 ty|𝔅 lt' κ' _|𝔅 ty|𝔅 ty|𝔅 n lt' IH|𝔅 lt1 lt2 px IH1 IH2|𝔅 n ? ty lt' IH|
      𝔅l UL tyl ults IH|𝔄 lto tyo κo κlo IHo|𝔄 tyr κr κr'|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm] using lty_ind';
      intros bk o iv m x ζm q tπ d g tid l Hsz Hk; simpl in Hk; try done.
    - (* An unblocked leaf: its frozen bytes. *)
      iIntros "(%bπ & %Hbπ & %x' & %fbs & -> & %Hb & B & _)". rewrite bkfrz_b.
      iDestruct "B" as "[_ (%R & %fv & _ & ((_ & %fv' & %Hfv' & %Hrep) & %HR & %Hfv) & C)]".
      rewrite Hfv in Hfv'. injection Hfv' as <-. rewrite -ty_fval_eq in Hfv. rewrite -ty_mty_eq in Hrep.
      iDestruct (gcells_greg with "C") as "#G"; [by rewrite (ty_mty_eq ty) in Hrep|].
      iApply guards_pers_intro. iExists R, fv. iFrame "G". iPureIntro. cbn [lty_rfn].
      rewrite prfn_wit_inl. split_and!; [done|done| |].
      { intros π. by rewrite Hbπ /= Hb. }
      intros n π. by rewrite prfn_bmask_inl.
    - (* A box: the bytes of its pointer. *)
      destruct x as [[l' bs0] x0]. cbn [lty_rfn ltype_obownb lty_blft].
      iIntros "(%tπ' & (%bs & %Hbs & B) & _)". rewrite ptr_vcell_atb_eq.
      iDestruct "B" as "(_ & %Hpv & _)". iApply guards_pers_intro.
      set r' := lty_rfn lt' x0 ζm (false :: q).
      have Hsb : syn_bytes (𝔄:=boxₛ 𝔅) ((l', bs0), prfn_wit r') bs.
      { by apply syn_bytes_box_gen. }
      destruct (syn_fbytes_bytes ∅ _ _ Hsb) as (_ & fv & Hfv & Hrep).
      have Hfl : fv_cells fv = [].
      { destruct Hsb as (v & Hv & _).
        change (syn_fval (𝔄:=boxₛ 𝔅) ((l', bs0), prfn_wit r')) with
          (fv_lift <$> syn_val (𝔄:=boxₛ 𝔅) ((l', bs0), prfn_wit r')) in Hfv.
        rewrite Hv in Hfv. injection Hfv as <-. apply fv_cells_lift. }
      iExists ∅, fv. iSplit; [|by iApply greg_nocells]. iPureIntro. split_and!.
      + intros g' m' cs. by rewrite lookup_empty.
      + done.
      + intros π. by rewrite Hbs.
      + done.
    - (* A struct without a tail. *)
      destruct Hk as [-> Hk]. rewrite lty_rfn_struct. cbn [ltype_obownb lty_blft lty_pat pat_struct].
      iIntros "(%tπs & %bs & %Htπ & F & P)".
      iDestruct (struct_vpad_atb_ok with "P") as %[Hbs _].
      iDestruct (fields_bown_frepr with "F") as "#G"; [done|done|].
      iApply (guards_pers_weaken _ _ _ _ _ _ (ffrepr_struct L _ tπs bs tπ Hbs Htπ) with "G").
    - (* A shared-blocked leaf or compound place: the guard of its frozen bytes. *)
      have ? : Sized 𝔅 := Hsz. cbn [lty_blft lty_rfn].
      destruct (lty_ofty_case lt') as [[ty ->]|Hn].
      + cbn [ltype_obownb lty_ofty lty_fold lty_rfn lty_pat].
        iIntros "(%bπ & %Hbπ & %x' & %fbs & -> & %Hb & _ & [_ #X] & _)".
        iApply (guards_pers_weaken with "X"). iApply bytes_frz_bfrepr.
        * apply prfn_sval_in_refl.
        * intros π. by rewrite Hbπ /= Hb.
      + cbn [ltype_obownb lty_pat]. rewrite Hn /=.
        iIntros "(_ & (%y & %fbs & %Hy & %Hfb & _ & X) & _)".
        rewrite vbytes_xgrd_sized. iDestruct "X" as "[_ #X]".
        iApply (guards_pers_weaken with "X"). iApply bytes_frz_bfrepr; [done|by apply Hfb].
    - (* An unfolded union: its valid fields, at the backend of its storage. *)
      rewrite lty_rfn_union. case_decide as Hpx; last first.
      { cbn [ltype_obownb]. rewrite /union_cnode /prfn_dummy. by iIntros "[]". }
      set rs := uentries_rfn ults ζm q x.2.
      have Hrs : ∀ j, rs -!! j = match ults +!! j, x.2 -!! j with
        | Some lt, Some z => Some (lty_rfn lt z ζm (fcode j ++ q)) | _, _ => None end.
      { intros j. apply uentries_rfn_lookup. }
      have Hsome : ∀ j, is_Some (x.2 -!! j) ↔ is_Some (ults +!! j).
      { intros j. move: (proj1 (upat_p_eq _ _) Hpx j). done. }
      rewrite foldr_and_hcmap HForall_hlookup_iff in Hk. rewrite HForall_hlookup_iff in IH.
      cbn [ltype_obownb lty_blft]. rewrite /union_cnode.
      iIntros "(%Hpat & %Hap & %γ & %fbs & %tπs & %Hf & _ & _ & _ & Cs)".
      destruct Hf as (Hlen & _ & Htp & Hfr & Hcp & _).
      have Hvm : ∀ j: fin (length 𝔅l), hcmap (λ _ oc, bool_decide (is_Some oc))
          (hmap (G:=λ 𝔅, option (ucfun 𝔅)) (λ _ ol, match ol with
             | Some lt => Some (λ bk', ltype_obownb bk' o false false false lt m) | None => None end) ults)
          !! fin_to_nat j = Some true ↔ is_Some (rs -!! j).
      { intros j. rewrite hcmap_lookup hmap_hlookup Hrs. have Hs := Hsome j.
        destruct (ults +!! j) as [lt|]; destruct (x.2 -!! j) as [z|]; simpl;
          split; intros Hx; try done; try (by eexists); try (by destruct Hx);
          by destruct (proj2 Hs (mk_is_Some _ _ eq_refl)). }
      iAssert ([∗ list] j ∈ fin_enum (length 𝔅l),
        @[ults_blft ults] &&{↑NllftG; 1}&&> uentry_frepr rs tπs j)%I with "[Cs]" as "Gs".
      { iApply (big_sepL_impl with "Cs"). iIntros "!>" (k j _) "C".
        rewrite /uentry_frepr hmap_hlookup /uchild Hrs.
        destruct (ults +!! j) as [lt|] eqn:Ej; [|by iApply guards_pers_intro].
        destruct (x.2 -!! j) as [z|] eqn:Ez; [|by iApply guards_pers_intro].
        have Hkj := Hk j. rewrite Ej in Hkj. destruct Hkj as [Hszj Hkj].
        rewrite (_: pat_nth (pat_sum (lty_pat (UnionLty UL tyl ults))) j = lty_pat lt);
          [|by rewrite /pat_nth /= hcmap_lookup Ej].
        iDestruct (IH j lt Ej (γ :: bk) o false m z ζm (fcode j ++ q) (tπs j) d g tid
          (l +ₗ union_off UL 𝔅l j) Hszj Hkj with "C") as "#G".
        iApply (guards_transitive_right with "[] G"). rewrite /ults_blft. iApply (lft_foldr_incl _ (fin_to_nat j)).
        by rewrite hcmap_lookup Ej. }
      iDestruct (guards_pers_list with "Gs") as "G".
      iApply (guards_pers_weaken _ _ _ _ _ _ (uentry_frepr_union UL x.1 rs fbs tπs tπ _ Hvm Hap Hlen Htp Hfr Hcp)
        with "G").
  Qed.

  Lemma ltype_bown_frepr {𝔄} (lt: lty 𝔄) bk o iv m x ζm q tπ d g tid l :
    syn_sized 𝔄 → lty_fknown lt →
    ltype_obownb bk o false false iv lt m (lty_pat lt) (lty_rfn lt x ζm q) tπ d g tid l ⊢
    @[lty_blft lt] &&{↑NllftG; 1}&&> bfrepr (lty_rfn lt x ζm q) tπ.
  Proof. apply ltype_bown_frepr_gen. Qed.

  Lemma bfrepr_lbfrepr {𝔄} (r: prfn 𝔄) tπ π :
    syn_sized 𝔄 → bfrepr r tπ ⊢ lbfrepr r (bt_bytes (tπ π)).
  Proof.
    iIntros (Hs) "(%R & %fv & (%HR & %Hfv & %Hrep & _) & G)". iExists R, fv. iFrame "G".
    iPureIntro. rewrite syn_vmty_sized //.
  Qed.

  (** The byte facts of an owned place, at its bytes. *)
  Lemma ltype_bown_bfacts {𝔄} (lt: lty 𝔄) bk o iv m x ζm q tπ d g tid l :
    syn_sized 𝔄 →
    ltype_obownb bk o false false iv lt m (lty_pat lt) (lty_rfn lt x ζm q) tπ d g tid l ⊢
    @[lty_blft lt] &&{↑NllftG; 1}&&> lty_bfacts lt (lty_rfn lt x ζm q) (bt_bytes (tπ inhabitant)).
  Proof.
    iIntros (Hs) "H". destruct lt; cbn [lty_bfacts]; try (iApply guards_pers_intro; done).
    all: iDestruct (ltype_bown_frepr with "H") as "G"; [done|done|].
    all: iApply (guards_pers_weaken with "G"); by apply bfrepr_lbfrepr.
  Qed.
End bown_frepr.
