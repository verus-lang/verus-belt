(** * The byte facts of an owned place

  The bytes of an owned place satisfy the byte facts of its place type ([lty_bfacts],
  [ltype_bown_bfacts]): the representation of the value of a sized unblocked or shared-blocked
  leaf or of a box, the plain padding of a struct, the pure facts of the bytes of an unfolded
  union, and the facts of the children. They are under a guard at the lifetimes at which the
  place is shared ([lty_blft]): a shared-blocked leaf has its bytes only through a guard. The
  representations come with the registry facts of the cells of the values ([greg]), so that
  the representations of the parts of a compound place can be put in a common registry
  ([greg_merge_list]). *)

From stdpp Require Import finite.
From iris.proofmode Require Import proofmode.
From lrust.prophecy Require Import pbrel.
From lrust.typing Require Export type ltype lpath.
From lrust.typing Require Import uniq_util bytes_exact bytes_layout gcont bown_obs place_own pbrel_nodes bmask_plug pctx_tree.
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
  - intros Hs. have Hpm := prfn_sval_pmeta (𝔄:=gstructₛ _ _ l) (inr r) y Hs.
    rewrite /prfn_pmeta in Hpm. simpl in Hpm.
    assert (mapM id (plist_to_list (pmap (λ _ x0, syn_fval x0) y)) =
      mapM id (plist_to_list (pmap (λ _ x0, syn_fval x0) (pmap (λ _ r', prfn_wit r') r)))) as Heq.
    { clear Hpm. revert r y Hs. elim: l=> [|𝔅 𝔅l IH] rs ys /=; [done|].
      destruct rs as [r' rs], ys as [y ys]. intros [Hs Hss]. simpl.
      by rewrite (FIX _ r' y Hs) (IH rs ys Hss). }
    clear FIX. by rewrite Heq Hpm.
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

  Lemma guards_pers_wand G F n (P Q: iProp Σ) `{!Persistent P, !Persistent Q} :
    (G &&{F; n}&&> P) -∗ □ (P -∗ Q) -∗ G &&{F; n}&&> Q.
  Proof.
    iIntros "#G #W". iApply (guards_weaken_rhs_wand with "G"). iIntros "!> #P".
    iDestruct ("W" with "P") as "#Q". iFrame "Q". iIntros "_". iExact "P".
  Qed.

  Lemma guards_pers_trans_wand G G' F n (P Q: iProp Σ) `{!Persistent P, !Persistent Q} :
    (G' &&{F}&&> G) -∗ (G &&{F; n}&&> P) -∗ □ (P -∗ Q) -∗ G' &&{F; n}&&> Q.
  Proof.
    iIntros "#I #G #W". iApply (guards_transitive_right with "I"). by iApply (guards_pers_wand with "G W").
  Qed.

  Lemma guards_pers_and_wand G F n (P1 P2 Q: iProp Σ) `{!Persistent P1, !Persistent P2, !Persistent Q} :
    (G &&{F; n}&&> P1) -∗ (G &&{F; n}&&> P2) -∗ □ (P1 -∗ P2 -∗ Q) -∗ G &&{F; n}&&> Q.
  Proof.
    iIntros "#G1 #G2 #W".
    iAssert (G &&{F; n}&&> P1 ∗ P2)%I as "#G".
    { iApply (guards_and_point with "G1 G2"); [apply point_prop_of_pers; apply _|].
      iIntros "H". iDestruct "H" as "[#A #B]". iFrame "A B". }
    iApply (guards_pers_wand with "G"). iIntros "!> [A B]". iApply ("W" with "A B").
  Qed.

  Lemma lft_foldr_incl (κs: list lft) i κ' :
    κs !! i = Some κ' → ⊢ foldr (λ κ κ', κ ⊓ κ') static κs ⊑ κ'.
  Proof.
    revert i. induction κs as [|κ0 κs IH]; intros [|i] Hi; simpl in Hi; try done.
    - injection Hi as <-. iApply llftl_intersect_incl_l.
    - iApply llftl_incl_trans; [iApply llftl_intersect_incl_r|]. by iApply IH.
  Qed.
End guards_pers.

(** ** The byte facts of an owned place *)

Section bown_bfacts.
  Context `{!typeG Σ}.

  Lemma upat_p_lookup_true {F: syn_type → Type} {𝔄l} (rs: plist (λ 𝔅, option (F 𝔅)) 𝔄l)
      (j: fin (length 𝔄l)) :
    upat_p rs !! fin_to_nat j = Some true ↔ is_Some (rs -!! j).
  Proof.
    induction 𝔄l as [|𝔄 𝔄l IH]; [inv_fin j|]. destruct rs as [r rs]. inv_fin j.
    - cbn. split.
      + intros [= H]. by apply bool_decide_eq_true in H.
      + intros H. f_equal. by apply bool_decide_eq_true.
    - intros j. cbn. apply IH.
  Qed.

  Global Instance fields_bfacts_lty_persistent {𝔅l} offsets (lts: hlist lty 𝔅l) rs F :
    Persistent (fields_bfacts offsets (hmap (λ _ lt, lty_bfacts lt) lts) rs F).
  Proof.
    apply fields_bfacts_persistent. clear rs. induction lts as [|? ? lt lts IH]; cbn [hmap]; [constructor|].
    constructor; [intros ??; apply _|done].
  Qed.

  Global Instance ufields_bfacts_lty_persistent UL {𝔅l} (lts: hlist (λ 𝔅, option (lty 𝔅)) 𝔅l) rs F :
    Persistent (ufields_bfacts UL (hmap (λ _ ol, match ol with
      | Some lt => Some (lty_bfacts lt) | None => None end) lts) rs F).
  Proof.
    apply big_sepL_persistent=> k j _. rewrite hmap_hlookup.
    destruct (lts +!! j); [|apply _]. case_match; [|apply _]. destruct (syn_sized _); apply _.
  Qed.

  (** Frozen bytes at a value with a shared value of [r]. *)
  Lemma bytes_frz_lbfrepr {𝔄} (ty: type 𝔄) l y fbs (r: prfn 𝔄) :
    syn_sized 𝔄 → prfn_sval r y → bytes_frz ty l y fbs ⊢ lbfrepr r fbs.
  Proof.
    iIntros (Hs Hy) "[_ (%R & %fv & _ & ((_ & %fv' & %Hfv' & %Hrep) & %HR & %Hfv) & C)]".
    rewrite Hfv in Hfv'. injection Hfv' as <-. rewrite -ty_fval_eq in Hfv. rewrite -ty_mty_eq in Hrep.
    iDestruct (gcells_greg with "C") as "#G"; [by rewrite (ty_mty_eq ty) in Hrep|].
    iExists R, fv. iFrame "G". iPureIntro. split_and!; [done| | |].
    - by rewrite -(prfn_sval_fval r y Hy).
    - by rewrite syn_vmty_sized.
    - intros n π. by apply (prfn_sval_bmask r y).
  Qed.

  Definition bown_bfacts_stmt {𝔄} (lt: lty 𝔄) : Prop :=
    ∀ bk o (v: bool) iv m r tπ d g tid l, (v → syn_sized 𝔄 = false) →
      ptr_valid_range l (syn_vbsize (prfn_wit r)) →
      ltype_obownb bk o false v iv lt m (lty_pat lt) r tπ d g tid l ⊢
      @[lty_blft lt] &&{↑NllftG; 1}&&> lty_bfacts lt r (bt_bytes (tπ inhabitant)).

  (** The bytes of a struct at its byte tree: those of the fields at their offsets, over
      plain padding. *)
  Lemma struct_tree_slice L 𝔄l tπs bs π k o 𝔅 tπk :
    length bs = struct_size L 𝔄l →
    (∀ k 𝔅 tπk, 𝔄l !! k = Some 𝔅 → tπs !! k = Some tπk → length (bt_bytes (tπk π)) = syn_bsize 𝔅) →
    length tπs = length 𝔄l →
    struct_offsets L 𝔄l !! k = Some o → 𝔄l !! k = Some 𝔅 → tπs !! k = Some tπk →
    list_slice o (syn_bsize 𝔅) (bt_bytes (struct_tree (struct_goffsets L false 𝔄l PMThin) tπs bs π)) =
      bt_bytes (tπk π).
  Proof.
    intros Hbs Hlen Hl Ho H𝔅 Ht. rewrite /struct_tree.
    change (bt_bytes (bt_fill ?o ?ts ?b)) with (fill_fields (zip o (bt_bytes <$> ts)) b).
    rewrite /struct_goffsets.
    have Hlo := length_struct_offsets L 𝔄l.
    apply (list_slice_fill_zip (struct_fields L 𝔄l) _ _ _ k o (syn_mty 𝔅)).
    - rewrite /struct_fields fst_zip; [done|]. rewrite length_fmap. lia.
    - apply struct_fields_disjoint.
    - rewrite length_fmap Hbs. apply struct_fields_bounds.
    - apply Forall2_lookup=> k'. rewrite !list_lookup_fmap /struct_fields lookup_zip_with list_lookup_fmap.
      destruct (𝔄l !! k') as [𝔅'|] eqn:Ha; last first.
      { have Ho' : struct_offsets L 𝔄l !! k' = None by apply lookup_ge_None; apply lookup_ge_None in Ha; lia.
        have Ht' : tπs !! k' = None by apply lookup_ge_None; apply lookup_ge_None in Ha; lia.
        rewrite Ho' Ht'. constructor. }
      have [o' Ho'] : is_Some (struct_offsets L 𝔄l !! k').
      { apply lookup_lt_is_Some_2. apply lookup_lt_Some in Ha. lia. }
      have [tπk' Ht'] : is_Some (tπs !! k').
      { apply lookup_lt_is_Some_2. apply lookup_lt_Some in Ha. lia. }
      rewrite Ho' Ht' /=. constructor. simpl. by apply (Hlen k').
    - by rewrite /struct_fields lookup_zip_with list_lookup_fmap Ho H𝔅.
    - by rewrite !list_lookup_fmap Ht.
  Qed.

  Lemma struct_tree_pad L 𝔄l tπs bs π :
    (∀ k 𝔅 tπk, 𝔄l !! k = Some 𝔅 → tπs !! k = Some tπk → length (bt_bytes (tπk π)) = syn_bsize 𝔅) →
    length tπs = length 𝔄l →
    ∀ k fb, bt_bytes (struct_tree (struct_goffsets L false 𝔄l PMThin) tπs bs π) !! k = Some fb →
      ¬ in_field (struct_fields L 𝔄l) k → is_plain fb.
  Proof.
    intros Hlen Hl. rewrite /struct_tree.
    change (bt_bytes (bt_fill ?o ?ts ?b)) with (fill_fields (zip o (bt_bytes <$> ts)) b).
    have Hlo := length_struct_offsets L 𝔄l.
    apply (pad_plain_fill _ _ _ bs).
    - rewrite /struct_fields fst_zip; [done|]. rewrite length_fmap. lia.
    - apply Forall2_lookup=> k'. rewrite !list_lookup_fmap /struct_fields lookup_zip_with list_lookup_fmap.
      destruct (𝔄l !! k') as [𝔅'|] eqn:Ha; last first.
      { have Ho' : struct_offsets L 𝔄l !! k' = None by apply lookup_ge_None; apply lookup_ge_None in Ha; lia.
        have Ht' : tπs !! k' = None by apply lookup_ge_None; apply lookup_ge_None in Ha; lia.
        rewrite Ho' Ht'. constructor. }
      have [o' Ho'] : is_Some (struct_offsets L 𝔄l !! k').
      { apply lookup_lt_is_Some_2. apply lookup_lt_Some in Ha. lia. }
      have [tπk' Ht'] : is_Some (tπs !! k').
      { apply lookup_lt_is_Some_2. apply lookup_lt_Some in Ha. lia. }
      rewrite Ho' Ht' /=. constructor. simpl. by apply (Hlen k').
  Qed.

  (** The lengths of the byte trees of the sized fields of a struct at valid ranges. *)
  Lemma fields_bown_blen {𝔄l} bk o iv m (lts: hlist lty 𝔄l) offsets ps rs tπs d g tid l :
    forallb syn_sized 𝔄l → length offsets = length 𝔄l →
    (∀ k (o': nat) 𝔅, offsets !! k = Some o' → 𝔄l !! k = Some 𝔅 → ptr_valid_range (l +ₗ o') (syn_bsize 𝔅)) →
    fields_bnode offsets (hmap_lastb (λ _ b lt, ltype_obownb bk o false (false && (false && b)) iv lt m) true lts)
      ps rs tπs d g tid l ⊢
    fields_bnode offsets (hmap_lastb (λ _ b lt, ltype_obownb bk o false (false && (false && b)) iv lt m) true lts)
      ps rs tπs d g tid l ∗
    ⌜length tπs = length 𝔄l ∧
      ∀ k 𝔅 tπk, 𝔄l !! k = Some 𝔅 → tπs !! k = Some tπk → ∀ π, length (bt_bytes (tπk π)) = syn_bsize 𝔅⌝.
  Proof.
    revert offsets ps tπs. induction lts as [|𝔅 𝔅l lt lts IH]; intros offsets ps tπs Hs Hlo Hv.
    { iIntros "%H". subst. iSplit; [done|]. iPureIntro. split; [done|].
      intros k ? ? Hk. by rewrite lookup_nil in Hk. }
    destruct offsets as [|o0 offsets]; [done|]. destruct tπs as [|tπ0 tπs]; [by iIntros "[]"|].
    move: Hs => /andb_True [Hs0 Hs]. simpl in Hlo.
    cbn [fields_bnode hmap_lastb]. iIntros "[H0 H]".
    have Hv0 : ptr_valid_range (l +ₗ o0) (syn_vbsize (prfn_wit (phd rs))).
    { rewrite syn_vbsize_sized //. by apply (Hv 0%nat). }
    iDestruct (bi.persistent_entails_r _ _ (ltype_bown_len _ _ lt _ _ _ _ _ _ _ _ Hv0) with "H0")
      as "[$ %H0]".
    iDestruct (IH with "H") as "[$ [%Hl %Hr]]"; [done|lia|by intros k; apply (Hv (S k))|].
    iPureIntro. split; [by rewrite /= Hl|]. intros [|k] 𝔅' tπk; simpl.
    - intros [= <-] [= <-] π. rewrite H0 syn_vbsize_sized //.
    - apply Hr.
  Qed.

  Lemma fields_bown_bfacts {𝔄l} bk o iv m (lts: hlist lty 𝔄l) offsets rs tπs d g tid l F :
    HForall (λ _ lt, bown_bfacts_stmt lt) lts → forallb syn_sized 𝔄l → length offsets = length 𝔄l →
    (∀ k (o': nat) 𝔅 tπk, offsets !! k = Some o' → 𝔄l !! k = Some 𝔅 → tπs !! k = Some tπk →
      list_slice o' (syn_bsize 𝔅) F = bt_bytes (tπk inhabitant) ∧
      ptr_valid_range (l +ₗ o') (syn_bsize 𝔅)) →
    fields_bnode offsets (hmap_lastb (λ _ b lt, ltype_obownb bk o false (false && (false && b)) iv lt m) true lts)
      (hcmap (λ _ lt, lty_pat lt) lts) rs tπs d g tid l ⊢
    @[foldr (λ κ κ', κ ⊓ κ') static (hcmap (λ _ lt, lty_blft lt) lts)] &&{↑NllftG; 1}&&>
      fields_bfacts offsets (hmap (λ _ lt, lty_bfacts lt) lts) rs F.
  Proof.
    intros IH. revert offsets rs tπs. induction IH as [|𝔅 𝔅l lt lts Hlt _ IH'];
      intros offsets rs tπs Hs Hlo Hsl.
    { iIntros "_". by iApply guards_pers_intro. }
    destruct offsets as [|o0 offsets]; [done|]. destruct tπs as [|tπ0 tπs]; [by iIntros "[]"|].
    move: Hs => /andb_True [Hs0 Hs]. simpl in Hlo.
    cbn [fields_bnode hmap_lastb hmap fields_bfacts head tail default]. iIntros "[H0 H]".
    destruct (Hsl 0%nat o0 𝔅 tπ0) as [Hsl0 Hv0]; [done..|].
    iDestruct (Hlt with "H0") as "#G0"; [done|by rewrite syn_vbsize_sized|].
    iDestruct (IH' with "H") as "#G1"; [done|lia|by intros k; apply (Hsl (S k))|].
    rewrite Hsl0.
    iAssert (@[lty_blft lt ⊓ foldr (λ κ κ', κ ⊓ κ') static (hcmap (λ _ lt, lty_blft lt) lts)]
      &&{↑NllftG; 1}&&> lty_bfacts lt (phd rs) (bt_bytes (tπ0 inhabitant)))%I as "#G0'".
    { iApply (guards_transitive_right with "[] G0"). iApply llftl_intersect_incl_l. }
    iAssert (@[lty_blft lt ⊓ foldr (λ κ κ', κ ⊓ κ') static (hcmap (λ _ lt, lty_blft lt) lts)]
      &&{↑NllftG; 1}&&> fields_bfacts offsets (hmap (λ _ lt, lty_bfacts lt) lts) (ptl rs) F)%I as "#G1'".
    { iApply (guards_transitive_right with "[] G1"). iApply llftl_intersect_incl_r. }
    iApply (guards_pers_and_wand with "G0' G1'"). by iIntros "!> $ $".
  Qed.

  (** The chunks of a union overlaid with the masks of its fields, where they have no
      mask. *)
  Lemma prfn_uchunks_unmasked UL {𝔅l} rc (rs: plist (λ 𝔅, option (prfn 𝔅)) 𝔅l) π F :
    union_fchunks UL 𝔅l F = prfn_uchunks (UL:=UL) rc rs π →
    ∀ k ch c j b, union_chs UL 𝔅l !! k = Some ch → rc !! k = Some c → c !! j = Some b →
      uunmasked UL rs π (ch.1 + j) → F !! (ch.1 + j)%nat = Some b.
  Proof.
    intros H k ch c j b Hch Hc Hb Hu. rewrite prfn_uchunks_map in H.
    rewrite (fchunks_lookup_map _ _ _ _ H k ch c j b Hch Hc Hb).
    rewrite popt_fold_uf_at_none; [done|]. intros j' a Ha Hp. by apply (Hu j' a Ha).
  Qed.


  Lemma syn_sized_slice_false 𝔅 : syn_sized (sliceₛ 𝔅) = false.
  Proof. destruct (syn_sized _) eqn:E; [|done]. exfalso. apply (syn_sized_slice 𝔅). by rewrite E. Qed.

  Lemma syn_vbsize_slice_join {𝔅} sh (es: list (prfn 𝔅)) :
    syn_vbsize (prfn_wit (slice_join sh es)) = (length es * syn_bsize 𝔅)%nat.
  Proof.
    rewrite /slice_join. destruct sh; try by rewrite /= length_fmap.
    destruct (prfns_in es) as [xs|] eqn:E; [|by rewrite /= length_fmap].
    apply prfns_in_Some in E as ->. by rewrite /= length_fmap.
  Qed.

  (** The slice places of unsized elements have no byte facts. *)
  Lemma lty_bfacts_slice_unsized {𝔄} (lt: lty 𝔄) 𝔅 r F :
    𝔄 = sliceₛ 𝔅 → syn_sized 𝔅 = false → lty_bfacts lt r F ⊣⊢ True.
  Proof.
    revert r. intros r E Hs. destruct lt; cbn [lty_bfacts]; try done; try discriminate E.
    all: try (injection E as <-; by rewrite Hs).
    all: subst; by rewrite syn_sized_slice_false.
  Qed.

  Lemma ltype_bown_bfacts_gen {𝔄} (lt: lty 𝔄) : bown_bfacts_stmt lt.
  Proof.
    induction 𝔄, lt as [𝔅 ty|𝔅 ty α|𝔅 lt' κ' _|𝔅 n lt' _|𝔄l L u lts IH|𝔅 lt' α _|𝔅l EL tyl i lt' _|
      𝔅 lt' κ' _|𝔅 ty|𝔅 lt' κ' _|𝔅 ty|𝔅 ty|𝔅 n lt' IH|𝔅 lt1 lt2 px IH1 IH2|𝔅 n ? ty lt' IH|
      𝔅l UL tyl ults IH|𝔄 lto tyo κo κlo _|𝔄 tyd αd|Aa ka Hka tya wa lta _|𝔄s ELs ltss _|𝔄 φM tyM _ _|𝔄 ltS pxS ltX IHS IHX] using lty_ind';
      intros bk o v iv m r tπ d g tid l Hv Hl; cbn [lty_bfacts lty_blft];
      try (iIntros "_"; by iApply guards_pers_intro).
    - (* An unblocked leaf: its frozen bytes. *)
      destruct (syn_sized 𝔅) eqn:Hs; [|iIntros "_"; by iApply guards_pers_intro].
      destruct v; [exfalso; by move: (Hv I)|]. cbn [ltype_obowncb].
      destruct r as [[y|x0 f0 fb0]|r0]; [|iIntros "_"; by iApply guards_pers_intro|iIntros "(% & _ & [])"].
      iIntros "(%bπ & %Hbπ & %x' & %fbs & -> & %Hb & B & _)". rewrite bkfrz_b.
      iApply guards_pers_intro. rewrite /pbfrepr Hbπ /= Hb.
      iDestruct "B" as "[_ (%R & %fv & _ & ((_ & %fv' & %Hfv' & %Hrep) & %HR & %Hfv) & C)]".
      rewrite Hfv in Hfv'. injection Hfv' as <-. rewrite -ty_fval_eq in Hfv. rewrite -ty_mty_eq in Hrep.
      iDestruct (gcells_greg with "C") as "#G"; [by rewrite (ty_mty_eq ty) in Hrep|].
      iExists R, fv. iFrame "G". iPureIntro. rewrite prfn_wit_inl syn_vmty_sized; [|by rewrite Hs].
      split_and!; [done|done|done|]. intros n π. by rewrite prfn_bmask_inl.
    - (* A box: the bytes of its pointer. *)
      destruct r as [lr|[[l' bs0] r0]]; [cbn [ltype_obowncb]; by iIntros "[]"|].
      cbn [ltype_obowncb]. iIntros "(%tπ' & (%bs & %Hbs & B) & _)". rewrite ptr_vcell_atb_eq.
      iDestruct "B" as "(_ & %Hpv & _)". iApply guards_pers_intro.
      have Hsb : syn_bytes (𝔄:=boxₛ 𝔅) ((l', bs0), prfn_wit r0) bs.
      { by apply syn_bytes_box_gen. }
      destruct (syn_fbytes_bytes ∅ _ _ Hsb) as (_ & fv & Hfv & Hrep).
      have Hfl : fv_cells fv = [].
      { destruct Hsb as (v' & Hv' & _).
        change (syn_fval (𝔄:=boxₛ 𝔅) ((l', bs0), prfn_wit r0)) with
          (fv_lift <$> syn_val (𝔄:=boxₛ 𝔅) ((l', bs0), prfn_wit r0)) in Hfv.
        rewrite Hv' in Hfv. injection Hfv as <-. apply fv_cells_lift. }
      iExists ∅, fv. iSplit; [|by iApply greg_nocells]. iPureIntro. split_and!.
      + intros g' m' cs. by rewrite lookup_empty.
      + done.
      + rewrite Hbs syn_vmty_sized //.
      + done.
    - (* A struct without a tail: its plain padding and its fields. *)
      destruct u; [iIntros "_"; by iApply guards_pers_intro|].
      rewrite /struct_bfacts. destruct (forallb syn_sized 𝔄l) eqn:Hsz;
        [|iIntros "_"; by iApply guards_pers_intro].
      destruct r as [lr|rs]; [cbn [ltype_obowncb]; by iIntros "[]"|].
      destruct v; [exfalso; by move: (Hv I)|].
      cbn [ltype_obowncb lty_pat pat_struct]. iIntros "(%tπs & %bs & %Htπ & F & P)".
      iDestruct (struct_vpad_atb_ok with "P") as %[Hbs _].
      have Hlo := length_struct_offsets L 𝔄l.
      have Hvf : ∀ k (o': nat) 𝔅, struct_goffsets L false 𝔄l PMThin !! k = Some o' → 𝔄l !! k = Some 𝔅 →
          ptr_valid_range (l +ₗ o') (syn_bsize 𝔅).
      { intros k o' 𝔅 Ho H𝔅. apply (ptr_valid_range_shift _ _ _ _ Hl).
        have Hf : struct_fields L 𝔄l !! k = Some (o', syn_mty 𝔅).
        { by rewrite /struct_fields lookup_zip_with Ho list_lookup_fmap H𝔅. }
        rewrite syn_vbsize_sized //. exact (Forall_lookup_1 _ _ _ _ (struct_fields_bounds L 𝔄l) Hf). }
      have Hsz' : forallb syn_sized 𝔄l by rewrite Hsz.
      have Hlo' : length (struct_goffsets L false 𝔄l PMThin) = length 𝔄l by rewrite /struct_goffsets Hlo.
      iDestruct (fields_bown_blen with "F") as "[F [%Hlt %Hlen]]"; [done|done|done|].
      iDestruct (fields_bown_bfacts _ _ _ _ _ _ _ _ _ _ _ _ (bt_bytes (tπ inhabitant)) with "F") as "#G"; [done|done|done| |].
      { intros k o' 𝔅 tπk Ho H𝔅 Ht. split; [|by apply (Hvf k o' 𝔅)].
        rewrite (Htπ inhabitant). apply (struct_tree_slice L 𝔄l _ _ _ k); [done| |done|done|done|done].
        intros k' 𝔅' tπk' ??. by apply (Hlen k' 𝔅' tπk'). }
      iApply (guards_pers_weaken with "G"). iIntros "$". iPureIntro.
      rewrite (Htπ inhabitant). apply struct_tree_pad; [|done]. intros k' 𝔅' tπk' ??. by apply (Hlen k' 𝔅' tπk').
    - (* A shared-blocked leaf or compound place: the guard of its frozen bytes. *)
      destruct (syn_sized 𝔅) eqn:Hs; [|iIntros "_"; by iApply guards_pers_intro].
      destruct v; [exfalso; by move: (Hv I)|]. have ? : Sized 𝔅 by rewrite /Sized Hs.
      destruct (lty_ofty_case lt') as [[ty ->]|Hn].
      + cbn [ltype_obowncb lty_ofty lty_fold lty_pat].
        destruct r as [[y|x0 f0 fb0]|r0]; [|iIntros "_"; by iApply guards_pers_intro|iIntros "(% & _ & [])"].
        iIntros "(%bπ & %Hbπ & %x' & %fbs & -> & %Hb & _ & [_ #X] & _)".
        iApply (guards_pers_weaken with "X"). rewrite /pbfrepr Hbπ /= Hb. iApply bytes_frz_lbfrepr; [done|].
        apply prfn_sval_in_refl.
      + cbn [ltype_obowncb lty_pat]. rewrite Hn /=.
        iIntros "(_ & (%y & %fbs & %Hy & %Hfb & _ & X) & _)".
        rewrite vbytes_xgrd_sized. iDestruct "X" as "[_ #X]".
        iApply (guards_pers_weaken with "X"). rewrite Hfb; [by iApply bytes_frz_lbfrepr|by rewrite Hs].
    - (* The slice place of an array: its elements. *)
      destruct (syn_sized 𝔅) eqn:Hs; [|iIntros "_"; by iApply guards_pers_intro].
      have ? : syn_sized 𝔅 by rewrite Hs.
      destruct r as [lr|es]; [cbn [ltype_obowncb]; by iIntros "[]"|].
      cbn [ltype_obowncb prfn_list]. rewrite /array_bnode.
      iIntros "(%Hn & %tπs & %Htπ & Es)".
      have Hvs : syn_vbsize (prfn_wit (𝔄:=sliceₛ 𝔅) (inr es)) = (length es * syn_bsize 𝔅)%nat.
      { by rewrite /= length_fmap. }
      rewrite Hvs in Hl.
      iAssert ([∗ list] j ↦ e; tπ ∈ es; tπs, ltype_obownb bk o false false iv lt' m (pat_nth (lty_pat (ArrayLty n lt')) j) e tπ d g tid
        (l +ₗ (j * syn_bsize 𝔅)%nat) ∗ ⌜∀ π, length (bt_bytes (tπ π)) = syn_bsize 𝔅⌝)%I with "[Es]" as "Es".
      { iApply (big_sepL2_impl with "Es"). iIntros "!>" (j e tπj Hj _) "E".
        have Hvj : ptr_valid_range (l +ₗ (j * syn_bsize 𝔅)%nat) (syn_vbsize (prfn_wit e)).
        { rewrite syn_vbsize_sized //. apply (ptr_valid_range_shift _ _ _ _ Hl).
          have Hlt := lookup_lt_Some _ _ _ Hj. rewrite -Nat.mul_succ_l. apply Nat.mul_le_mono_r.
exact Hlt. }
        iDestruct (bi.persistent_entails_r _ _ (ltype_bown_len _ _ lt' _ _ _ _ _ _ _ _ Hvj) with "E")
          as "[$ %H]".
        iPureIntro. intros π. by rewrite H syn_vbsize_sized. }
      iDestruct (big_sepL2_sep with "Es") as "[Es Hp]".
      iDestruct (big_sepL2_pure with "Hp") as %[Hle Hlen].
      have Hsl : ∀ j tπj, tπs !! j = Some tπj →
          list_slice (j * syn_bsize 𝔅) (syn_bsize 𝔅) (bt_bytes (tπ inhabitant)) = bt_bytes (tπj inhabitant).
      { intros j tπj Ht. rewrite Htπ /elems_tree /bt_concat /=.
        apply list_slice_concat_uniform; [|by rewrite !list_lookup_fmap Ht].
        apply Forall_fmap, Forall_fmap, Forall_lookup=> j' tπ' Hj'.
        destruct (lookup_lt_is_Some_2 es j') as [e' He']; [rewrite Hle; by eapply lookup_lt_Some|].
        exact (Hlen j' e' tπ' He' Hj' inhabitant). }
      iAssert ([∗ list] j ↦ e; tπj ∈ es; tπs, @[lty_blft lt'] &&{↑NllftG; 1}&&>
        lty_bfacts lt' e (list_slice (j * syn_bsize 𝔅) (syn_bsize 𝔅) (bt_bytes (tπ inhabitant))))%I
        with "[Es]" as "Gs".
      { iApply (big_sepL2_impl with "Es"). iIntros "!>" (j e tπj Hj Ht) "E".
        rewrite (Hsl j tπj Ht) (_: pat_nth (lty_pat (ArrayLty n lt')) j = lty_pat lt').
        - iApply (IH with "E"); [done|]. rewrite syn_vbsize_sized //.
          apply (ptr_valid_range_shift _ _ _ _ Hl). have Hlt := lookup_lt_Some _ _ _ Hj. rewrite -Nat.mul_succ_l. apply Nat.mul_le_mono_r. exact Hlt.
        - rewrite /pat_nth /= lookup_replicate_2 //. rewrite -Hn. exact (lookup_lt_Some _ _ _ Hj). }
      rewrite big_sepL2_const_sepL_l. iDestruct "Gs" as "[_ Gs]".
      iDestruct (guards_pers_list with "Gs") as "G".
      iApply (guards_pers_weaken with "G"). by iIntros "$".
    - (* A split slice: its two parts. *)
      destruct (syn_sized 𝔅) eqn:Hs; [|iIntros "_"; by iApply guards_pers_intro].
      have ? : syn_sized 𝔅 by rewrite Hs.
      destruct r as [lr|es]; [cbn [ltype_obowncb]; by iIntros "[]"|].
      cbn [ltype_obowncb]. rewrite /concat_bnode /concat_bfacts.
      iIntros "(%Hpx & %tπ1 & %tπ2 & %Htπ & C1 & C2)". destruct Hpx as [_ Hk].
      set k := px_len px (length es) in Hk |- *. clearbody k. have Hk' : (k ≤ @length (prfn 𝔅) es)%nat := Hk.
      have Hvs : syn_vbsize (prfn_wit (𝔄:=sliceₛ 𝔅) (inr es)) = (length es * syn_bsize 𝔅)%nat.
      { by rewrite /= length_fmap. }
      rewrite Hvs in Hl.
      have Hv1 : ptr_valid_range l (syn_vbsize (prfn_wit (slice_join (lty_rshape lt1) (take k es)))).
      { rewrite syn_vbsize_slice_join length_take. apply (ptr_valid_range_le _ _ _ Hl). nia. }
      have Hv2 : ptr_valid_range (l +ₗ (k * syn_bsize 𝔅)%nat)
          (syn_vbsize (prfn_wit (slice_join (lty_rshape lt2) (drop k es)))).
      { rewrite syn_vbsize_slice_join length_drop. apply (ptr_valid_range_shift _ _ _ _ Hl). rewrite -Nat.mul_add_distr_r. apply Nat.mul_le_mono_r. transitivity (@length (prfn 𝔅) es); [lia|done]. }
      iDestruct (bi.persistent_entails_r _ _ (ltype_bown_len _ _ lt1 _ _ _ _ _ _ _ _ Hv1) with "C1")
        as "[C1 %Hl1]".
      rewrite syn_vbsize_slice_join length_take in Hl1.
      iDestruct (IH1 with "C1") as "#G1"; [intros _; apply syn_sized_slice_false|done|].
      iDestruct (IH2 with "C2") as "#G2"; [intros _; apply syn_sized_slice_false|done|].
      rewrite Htπ /= take_app_length' ?drop_app_length'; [|rewrite Hl1 Nat.min_l; [done|try done; exact Hk]..].
      iAssert (@[lty_blft lt1 ⊓ lty_blft lt2] &&{↑NllftG; 1}&&> lty_bfacts lt1
        (slice_join (lty_rshape lt1) (take k es)) (bt_bytes (tπ1 inhabitant)))%I as "#G1'".
      { iApply (guards_transitive_right with "[] G1"). iApply llftl_intersect_incl_l. }
      iAssert (@[lty_blft lt1 ⊓ lty_blft lt2] &&{↑NllftG; 1}&&> lty_bfacts lt2
        (slice_join (lty_rshape lt2) (drop k es)) (bt_bytes (tπ2 inhabitant)))%I as "#G2'".
      { iApply (guards_transitive_right with "[] G2"). iApply llftl_intersect_incl_r. }
      iApply (guards_pers_and_wand with "G1' G2'"). by iIntros "!> $ $".
    - (* The slice place of an array: the facts of its slice place. *)
      destruct r as [lr|rs]; [cbn [ltype_obowncb]; by iIntros "[]"|].
      cbn [ltype_obowncb]. rewrite /asslice_bnode. iIntros "[E _]".
      destruct (syn_sized 𝔅) eqn:Hs; last first.
      { iApply guards_pers_intro. by rewrite (lty_bfacts_slice_unsized _ 𝔅). }
      iApply (IH with "E"); [done|]. rewrite /= length_fmap length_parray_to_list.
      move: Hl. by rewrite syn_vbsize_sized ?syn_bsize_array.
    - (* An unfolded union: its pure facts and its valid fields of sized types. *)
      destruct r as [lr|[rc rs]]; [cbn [ltype_obowncb]; rewrite /union_cnode; by iIntros "[]"|].
      cbn [ltype_obowncb]. rewrite /union_cnode.
      iIntros "(%Hpat & %Hap & %γ & %fbs & %tπs & %Hf & _ & _ & _ & Cs)".
      destruct Hf as (Hlen & _ & Htp & Hfr & Hcp & _ & Hms & _).
      rewrite HForall_hlookup_iff in IH.
      set vm := hcmap _ _ in Hpat Hap Htp Hfr.
      set F := bt_bytes (tπ inhabitant).
      have HlF : length F = union_size UL 𝔅l by rewrite /F; destruct (Htp inhabitant) as [-> _].
      have Hsl : ∀ j: fin (length 𝔅l), is_Some (rs -!! j) →
          list_slice (union_offset UL 𝔅l j) (syn_bsize (𝔅l !!ₗ j)) F = bt_bytes (tπs j inhabitant).
      { intros j Hj. destruct (Htp inhabitant) as (_ & Hs & _). apply Hs.
        rewrite -Hpat. by apply upat_p_lookup_true. }
      have Hpure : ubpure UL rc rs F.
      { have Hc : union_fchunks UL 𝔅l F = prfn_uchunks (UL:=UL) rc rs inhabitant := proj1 Hcp inhabitant. split_and!.
        - destruct (fchunks_shape _ _ _ _ (eq_trans Hc (prfn_uchunks_map rc rs inhabitant))) as [? _]. done.
        - destruct (fchunks_shape _ _ _ _ (eq_trans Hc (prfn_uchunks_map rc rs inhabitant))) as [_ ?]. done.
        - intros k ch c j b Hch Hc' Hb Hu. by apply (prfn_uchunks_unmasked UL rc rs inhabitant F Hc k ch c j b).
        - intros k fb Hk Hfk. rewrite Hpat in Hfk. destruct (Htp inhabitant) as (_ & _ & Hf).
          rewrite /F (Hf k Hfk) in Hk. by apply (proj1 Hfr k fb).
        - done.
        - by rewrite Hpat. }
      iAssert ([∗ list] j ∈ fin_enum (length 𝔅l),
        @[ults_blft ults] &&{↑NllftG; 1}&&>
          match hmap (λ _ ol, match ol with Some lt => Some (lty_bfacts lt) | None => None end) ults +!! j,
            rs -!! j with
          | Some f, Some rj => if syn_sized (𝔅l !!ₗ j)
              then f rj (list_slice (union_offset UL 𝔅l j) (syn_bsize (𝔅l !!ₗ j)) F) else True
          | _, _ => True
          end)%I with "[Cs]" as "Gs".
      { iApply (big_sepL_impl with "Cs"). iIntros "!>" (k j _) "C".
        rewrite !hmap_hlookup /uchild.
        destruct (ults +!! j) as [lt|] eqn:Ej; [|by iApply guards_pers_intro].
        destruct (rs -!! j) as [rj|] eqn:Er; [|by iApply guards_pers_intro].
        have Er' : @plookup _ (λ X, option (place_rfn X + prfn_struct X)) _ rs j = Some rj := Er.
        iEval (rewrite Er') in "C".
        destruct (syn_sized (𝔅l !!ₗ j)) eqn:Hsj; [|by iApply guards_pers_intro].
        rewrite (_: pat_nth (pat_sum (lty_pat (UnionLty UL tyl ults))) j = lty_pat lt);
          [|by rewrite /pat_nth /= hcmap_lookup Ej].
        rewrite (Hsl j); [|by rewrite Er].
        iDestruct (IH j lt Ej with "C") as "#G"; [by intros []| |].
        { rewrite syn_vbsize_sized; [|by rewrite Hsj]. apply (ptr_valid_range_shift _ _ _ _ Hl).
          rewrite syn_vbsize_union syn_bsize_union. apply union_offset_bound. }
        iApply (guards_transitive_right with "[] G"). rewrite /ults_blft.
        iApply (lft_foldr_incl _ (fin_to_nat j)). by rewrite hcmap_lookup Ej. }
      iDestruct (guards_pers_list with "Gs") as "G".
      { intros k j. cbv beta. rewrite hmap_hlookup. destruct (ults +!! j); [|apply _].
        case_match; [|apply _]. destruct (syn_sized _); apply _. }
      iApply (guards_pers_weaken with "G"). iIntros "$". done.
  Qed.

  (** The byte facts of an owned place, at its bytes. *)
  Lemma ltype_bown_bfacts {𝔄} (lt: lty 𝔄) bk o iv m x ζm q tπ d g tid l :
    syn_sized 𝔄 → ptr_valid_range l (syn_bsize 𝔄) →
    ltype_obownb bk o false false iv lt m (lty_pat lt) (lty_rfn lt x ζm q) tπ d g tid l ⊢
    @[lty_blft lt] &&{↑NllftG; 1}&&> lty_bfacts lt (lty_rfn lt x ζm q) (bt_bytes (tπ inhabitant)).
  Proof.
    intros Hs Hl. apply ltype_bown_bfacts_gen; [done|]. by rewrite syn_vbsize_sized.
  Qed.
End bown_bfacts.

(** ** The representation of a compound value from the byte facts of its parts *)

Section bfacts_frepr.
  Context `{!typeG Σ}.

  (** The fields [rs] of a struct at their offsets [offsets] in the bytes [F] represent the fancy
      values of their witnesses in a common registry. *)
  Definition ffrepr_at {𝔄l} (offsets: list nat) (rs: plist (λ 𝔅, prfn 𝔅) 𝔄l) (F: list fbyte)
      : iProp Σ :=
    ∃ R fvs, ⌜reg_wf R ∧ mapM id (plist_to_list (pmap (λ _ r, syn_fval (prfn_wit r)) rs)) = Some fvs ∧
      (∀ k o m fv, offsets !! k = Some o → (syn_mty <$> 𝔄l) !! k = Some m → fvs !! k = Some fv →
        frepr R m (list_slice o (mty_size m) F) fv) ∧
      pforall (λ _ r, ∀ n π, prfn_bmask r n π = replicate n None) rs⌝ ∗ greg R (FVTuple fvs).

  Lemma ffrepr_at_nil offsets F : ⊢ ffrepr_at (𝔄l:=[]) offsets -[] F.
  Proof.
    iExists ∅, []. iSplit; [|by iApply greg_nocells]. iPureIntro.
    split_and!; [intros ???; by rewrite lookup_empty|done| |done]. intros ?????. by rewrite lookup_nil.
  Qed.

  Lemma lbfrepr_ffrepr_at_cons {𝔅 𝔄l} o offsets (r: prfn 𝔅) (rs: plist (λ 𝔅, prfn 𝔅) 𝔄l) F :
    syn_sized 𝔅 →
    lbfrepr r (list_slice o (syn_bsize 𝔅) F) ∗ ffrepr_at offsets rs F ⊢
    ffrepr_at (𝔄l:=𝔅 :: 𝔄l) (o :: offsets) (r -:: rs) F.
  Proof.
    iIntros (Hs) "[(%R0 & %fv0 & (%HR0 & %Hfv0 & %Hrep0 & %Hm0) & #G0)
      (%R1 & %fvs & (%HR1 & %Hfvs & %Hrep1 & %Hm1) & #G1)]".
    rewrite syn_vmty_sized // in Hrep0.
    iDestruct (greg_merge_list [(R0, fv0); (R1, FVTuple fvs)] with "[]") as (R [HR HF]) "_";
      [apply Forall_cons_2; [done|apply Forall_cons_2; [done|apply Forall_nil_2]]|by iFrame "G0 G1"|].
    apply Forall_cons in HF as [H0 HF]. apply Forall_cons in HF as [H1 _]. simpl in H0, H1.
    iExists R, (fv0 :: fvs). iSplit.
    - iPureIntro. split_and!; [done|by rewrite /= Hfv0 /= Hfvs| |by split].
      intros [|k] o' m' fv; simpl.
      + intros [= <-] [= <-] [= <-]. eapply frepr_restrict; [apply Hrep0|]. apply H0.
      + intros Ho Hm Hf. eapply frepr_restrict; [by apply (Hrep1 k o' m' fv)|].
        intros g' Hg'. apply H1. by eapply fv_cells_tuple.
    - iIntros (g' Hg'). apply fv_cells_tuple_inv in Hg' as ([|k] & fv & Hk & Hg); simpl in Hk.
      + injection Hk as <-. iDestruct ("G0" $! g' Hg) as (γ m' cs HL) "Hr".
        iExists γ, m', cs. iFrame "Hr". by rewrite H0.
      + have Hg1 : g' ∈ fv_cells (FVTuple fvs) by eapply fv_cells_tuple.
        iDestruct ("G1" $! g' Hg1) as (γ m' cs HL) "Hr".
        iExists γ, m', cs. iFrame "Hr". by rewrite H1.
  Qed.

  Lemma plist_pmap_fval_wit {𝔄l} (rs: plist (λ 𝔅, prfn 𝔅) 𝔄l) :
    plist_to_list (pmap (λ _ x0, syn_fval x0) (pmap (λ _ r', prfn_wit r') rs)) =
    plist_to_list (pmap (λ _ r, syn_fval (prfn_wit r)) rs).
  Proof. induction 𝔄l as [|𝔅 𝔄l IH]; [done|]. destruct rs as [r rs]. by rewrite /= IH. Qed.

  (** A struct without a tail: its fields at their offsets, over its plain padding. *)
  Lemma ffrepr_at_struct L {𝔄l} (rs: plist (λ 𝔅, prfn 𝔅) 𝔄l) F :
    length F = struct_size L 𝔄l →
    (∀ k fb, F !! k = Some fb → ¬ in_field (struct_fields L 𝔄l) k → is_plain fb) →
    ffrepr_at (struct_offsets L 𝔄l) rs F ⊢ lbfrepr (𝔄:=structₛ L 𝔄l) (inr rs) F.
  Proof.
    iIntros (HlF Hpad) "(%R & %fvs & (%HR & %Hfvs & %Hrep & %Hm) & #G)".
    iExists R, (FVTuple fvs). iFrame "G". iPureIntro.
    have Hlo := length_struct_offsets L 𝔄l.
    have Hlf : length (struct_fields L 𝔄l) = length 𝔄l.
    { rewrite /struct_fields length_zip_with length_fmap. lia. }
    have Hlv : length fvs = length 𝔄l.
    { apply mapM_Some in Hfvs. rewrite -(Forall2_length _ _ _ Hfvs) length_plist_to_list. done. }
    have Htop : fv_top <$> fvs = fvs.
    { apply list_eq. intros k. rewrite list_lookup_fmap. destruct (fvs !! k) as [fv|] eqn:Hk; [|done].
      simpl. f_equal. have Hk' := lookup_lt_Some _ _ _ Hk.
      destruct (lookup_lt_is_Some_2 (struct_offsets L 𝔄l) k) as [o Ho]; [lia|].
      destruct (lookup_lt_is_Some_2 (syn_mty <$> 𝔄l) k) as [m Hm']; [rewrite length_fmap; lia|].
      have Hnd := frepr_nodyn _ _ _ _ (Hrep k o m fv Ho Hm' Hk). by destruct fv. }
    split_and!; [done| | |by intros n π; apply struct_bmask_none].
    - change (syn_fval (𝔄:=structₛ L 𝔄l) (prfn_wit (𝔄:=structₛ L 𝔄l) (inr rs))) with
        ((λ fvs, FVTuple (fv_top <$> fvs)) <$>
          mapM id (plist_to_list (pmap (λ _ x0, syn_fval x0) (pmap (λ _ r', prfn_wit r') rs)))).
      by rewrite plist_pmap_fval_wit Hfvs /= Htop.
    - rewrite syn_vmty_sized // syn_mty_struct. apply frepr_tuple_iff. split_and!.
      + done.
      + by rewrite Hlv Hlf.
      + intros k [o' m'] fv Hf Hfv. rewrite /struct_fields lookup_zip_with list_lookup_fmap in Hf.
        destruct (struct_offsets L 𝔄l !! k) as [o''|] eqn:Ho; [|done].
        destruct (𝔄l !! k) as [𝔅|] eqn:Ha; [|done]. simpl in Hf. injection Hf as <- <-.
        apply (Hrep k o'' (syn_mty 𝔅) fv); [done|by rewrite list_lookup_fmap Ha|done].
      + exact Hpad.
  Qed.

  Lemma mjoin_replicate_none {A} n k : mjoin (replicate n (@None A) !! k) = None.
  Proof.
    destruct (decide (k < n)); [by rewrite lookup_replicate_2|]. have E : replicate n (@None A) !! k = None by apply lookup_replicate_None; lia. by rewrite E.
  Qed.

  (** A valid field [j] of a union, at its slice of the bytes [F] of the union. *)
  Definition uentry_lbfrepr UL {𝔅l} (rs: plist (λ 𝔅, option (prfn 𝔅)) 𝔅l) (F: list fbyte)
      (j: fin (length 𝔅l)) : iProp Σ :=
    match rs -!! j with
    | Some rj => lbfrepr rj (list_slice (union_offset UL 𝔅l j) (syn_bsize (𝔅l !!ₗ j)) F)
    | None => True
    end.

  Global Instance uentry_lbfrepr_persistent UL {𝔅l} (rs: plist (λ 𝔅, option (prfn 𝔅)) 𝔅l) F j :
    Persistent (uentry_lbfrepr UL rs F j).
  Proof. rewrite /uentry_lbfrepr. destruct (rs -!! j); apply _. Qed.

  (** The valid fields of a union in a common registry. *)
  Lemma uentry_lbfrepr_merge UL {𝔅l} (rs: plist (λ 𝔅, option (prfn 𝔅)) 𝔅l) F
      (js: list (fin (length 𝔅l))) :
    ([∗ list] j ∈ js, uentry_lbfrepr UL rs F j) ⊢
    ∃ R, ⌜reg_wf R ∧ ∀ j rj, j ∈ js → rs -!! j = Some rj → ∃ fv, syn_fval (prfn_wit rj) = Some fv ∧
        frepr R (syn_vmty (prfn_wit rj)) (list_slice (union_offset UL 𝔅l j) (syn_bsize (𝔅l !!ₗ j)) F) fv ∧
        ∀ n π, prfn_bmask rj n π = replicate n None⌝ ∗
      [∗ list] j ∈ js, match rs -!! j with
        | Some rj => ∃ fv, ⌜syn_fval (prfn_wit rj) = Some fv⌝ ∗ greg R fv | None => True end.
  Proof.
    induction js as [|j js IH]; iIntros "Hs".
    { iExists ∅. iSplit; [|done]. iPureIntro. split; [intros ???; by rewrite lookup_empty|].
      intros ?? Hj. by apply not_elem_of_nil in Hj. }
    rewrite big_sepL_cons. iDestruct "Hs" as "[Hj Hs]".
    iDestruct (IH with "Hs") as (R' [HR' H']) "#Gs'". rewrite /uentry_lbfrepr.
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
        eapply frepr_restrict; [apply Hrep0|]. apply H1.
      + destruct (H' j' rj' Hj' Hr) as (fv & Hfv & Hrep & Hm). exists fv. split_and!; [done| |done].
        eapply frepr_restrict; [apply Hrep|]. intros g Hg. apply H2. by eapply HS2.
    - rewrite big_sepL_cons Ej. iSplit.
      { iExists fv0. iSplit; [done|]. by iApply (greg_restrict with "G0"). }
      iApply big_sepL_intro. iIntros "!>" (k j' Hk). iDestruct (big_sepL_lookup with "Gs'") as "Gp"; [done|].
      destruct (rs -!! j') as [r|] eqn:Er; [|done]. iDestruct "Gp" as (fv Hfv) "Gp".
      iExists fv. iSplit; [done|]. iApply (greg_restrict with "Gp"). intros g Hg. apply H2.
      eapply HS2; [by eapply elem_of_list_lookup_2|done|done|done].
  Qed.

  (** An unfolded union: its valid fields of sized types, without masks, at their slices, and
      the pure facts of its bytes. *)
  Lemma uentry_lbfrepr_union UL {𝔅l} rc (rs: plist (λ 𝔅, option (prfn 𝔅)) 𝔅l) F :
    length F = union_size UL 𝔅l → ubpure UL rc rs F →
    (∀ j rj, rs -!! j = Some rj → syn_sized (𝔅l !!ₗ j)) →
    ([∗ list] j ∈ fin_enum (length 𝔅l), uentry_lbfrepr UL rs F j) ⊢
    lbfrepr (𝔄:=unionₛ UL 𝔅l) (inr (rc, rs)) F.
  Proof.
    iIntros (HlF (Hl1 & Hch & Hl2 & Hfree & _ & Hap) Hsm) "Hs".
    iDestruct (uentry_lbfrepr_merge with "Hs") as (R [HR Hf]) "#Gs".
    set ys := pmap (λ _ (o: option (prfn _)), match o with Some r' => Some (prfn_wit r') | None => None end) rs.
    have Hys : ∀ j, ys -!! j = match rs -!! j with Some r' => Some (prfn_wit r') | None => None end.
    { intros j. by rewrite /ys plookup_pmap. }
    have Hsome : ∀ j, is_Some (ys -!! j) ↔ is_Some (rs -!! j).
    { intros j. rewrite Hys. destruct (rs -!! j); split; intros [? ?]; try done; by eexists. }
    have Hin : ∀ j, j ∈ fin_enum (length 𝔅l) by intros j; apply elem_of_fin_enum.
    have Hmk : ∀ j a, rs -!! j = Some a → ∀ n π, prfn_bmask a n π = replicate n None.
    { intros j a Ha. by destruct (Hf j a (Hin j) Ha) as (_ & _ & _ & ?). }
    have Hrc : union_fchunks UL 𝔅l F = rc.
    { apply list_eq=> k. rewrite /union_fchunks /fchunks list_lookup_fmap.
      destruct (union_chs UL 𝔅l !! k) as [ch|] eqn:Ech; last first.
      { symmetry. apply lookup_ge_None_2. rewrite Hl1. by apply lookup_ge_None_1. }
      destruct (rc !! k) as [c|] eqn:Ec; last first.
      { exfalso. apply lookup_ge_None_1 in Ec. apply lookup_lt_Some in Ech. lia. }
      simpl. f_equal. apply list_eq=> j. rewrite lookup_list_slice.
      destruct (c !! j) as [b|] eqn:Eb.
      - have Hj := lookup_lt_Some _ _ _ Eb. rewrite (Hch k ch c) // /list_slice length_take length_drop in Hj.
        rewrite decide_True; [|lia]. apply (Hl2 k ch c j b Ech Ec Eb). intros π j' rj' Hj' _.
        rewrite (Hmk j' rj' Hj'). apply mjoin_replicate_none.
      - apply lookup_ge_None_1 in Eb. rewrite (Hch k ch c) // /list_slice length_take length_drop in Eb.
        case_decide; [apply lookup_ge_None_2; lia|done]. }
    have Hvm : ∀ j: fin (length 𝔅l), upat_p rs !! fin_to_nat j = Some true ↔ is_Some (ys -!! j).
    { intros j. by rewrite upat_p_lookup_true Hsome. }
    destruct (union_frepr_fold R UL 𝔅l ys F) as (ces & Hfv & Hrep & _ & Hce).
    - done.
    - intros k fb Hk Hn. apply (Hfree k fb Hk). intros j Hj. apply Hn, Hvm, Hj.
    - intros i j Hij Hi Hj. apply Hap; [done|apply Hvm, Hi|apply Hvm, Hj].
    - intros j y Hy. rewrite Hys in Hy. destruct (rs -!! j) as [rj|] eqn:Ej; [|done].
      injection Hy as <-. destruct (Hf j rj (Hin j) Ej) as (fv & Hfv & Hrep & _).
      exists fv. split; [done|]. by rewrite syn_vmty_sized in Hrep; [|apply (Hsm j rj Ej)].
    - rewrite Hrc in Hfv Hrep. iExists R, (FVUnion rc ces). iSplit.
      + iPureIntro. split_and!; [done|done|by rewrite syn_vmty_sized|].
        intros n π. cbn [prfn_bmask]. apply popt_fold_offset_id. intros j a acc Ha.
        rewrite (Hmk j a Ha). apply bmask_merge_nones.
      + iIntros (g Hg). apply fv_cells_union_inv in Hg as (k & e & Hk & Hg).
        destruct (Hce e (elem_of_list_lookup_2 _ _ _ Hk)) as (j & _ & y & Hy & Hfy).
        rewrite Hys in Hy. destruct (rs -!! j) as [rj|] eqn:Ej; [|done]. injection Hy as <-.
        have Hinj := Hin j. apply elem_of_list_lookup in Hinj as [i Hi].
        iDestruct (big_sepL_lookup with "Gs") as "Gj"; [exact Hi|]. rewrite Ej.
        iDestruct "Gj" as (fv Hfv') "Gj". rewrite Hfy in Hfv'. injection Hfv' as <-. by iApply "Gj".
  Qed.

  (** The elements [es] of a slice at their positions in the bytes [F] represent the fancy
      values of their witnesses in a common registry. *)
  Definition sfrepr {𝔅} (es: list (prfn 𝔅)) (F: list fbyte) : iProp Σ :=
    ∃ R fvs, ⌜reg_wf R ∧ mapM (λ e, syn_fval (prfn_wit e)) es = Some fvs ∧
      (∀ j fv, fvs !! j = Some fv →
        frepr R (syn_mty 𝔅) (list_slice (j * syn_bsize 𝔅) (syn_bsize 𝔅) F) fv) ∧
      Forall (λ e, ∀ n π, prfn_bmask e n π = replicate n None) es⌝ ∗
      greg R (FVTuple fvs).

  Lemma sfrepr_nil {𝔅} F : ⊢ sfrepr (𝔅:=𝔅) [] F.
  Proof.
    iExists ∅, []. iSplit; [|by iApply greg_nocells]. iPureIntro.
    split_and!; [intros ???; by rewrite lookup_empty|done| |done]. intros ??. by rewrite lookup_nil.
  Qed.

  (** Two slices side by side in a common registry. *)
  Lemma sfrepr_app {𝔅} (es1 es2: list (prfn 𝔅)) F1 F2 :
    length F1 = (length es1 * syn_bsize 𝔅)%nat →
    sfrepr es1 F1 ∗ sfrepr es2 F2 ⊢ sfrepr (es1 ++ es2) (F1 ++ F2).
  Proof.
    iIntros (HF1) "[(%R1 & %fvs1 & (%HR1 & %Hf1 & %Hr1 & %Hm1) & #G1) (%R2 & %fvs2 & (%HR2 & %Hf2 & %Hr2 & %Hm2) & #G2)]".
    iDestruct (greg_merge_list [(R1, FVTuple fvs1); (R2, FVTuple fvs2)] with "[]") as (R [HR HF]) "_";
      [apply Forall_cons_2; [done|apply Forall_cons_2; [done|apply Forall_nil_2]]|by iFrame "G1 G2"|].
    apply Forall_cons in HF as [H1 HF]. apply Forall_cons in HF as [H2 _]. simpl in H1, H2.
    have Hl1 : length fvs1 = length es1.
    { apply mapM_Some in Hf1. by rewrite (Forall2_length _ _ _ Hf1). }
    iExists R, (fvs1 ++ fvs2). iSplit.
    - iPureIntro. split_and!; [done|by apply mapM_app_Some| |by apply Forall_app].
      intros j fv Hj. destruct (decide (j < length fvs1)) as [Hlt|Hge].
      + rewrite lookup_app_l // in Hj. rewrite list_slice_app_le; [|rewrite HF1; nia].
        eapply frepr_restrict; [by apply Hr1|]. intros g Hg. apply H1. by eapply fv_cells_tuple.
      + rewrite lookup_app_r in Hj; [|lia]. rewrite list_slice_app_ge; [|rewrite HF1; nia].
        rewrite HF1 -Nat.mul_sub_distr_r -Hl1.
        eapply frepr_restrict; [by apply Hr2|]. intros g Hg. apply H2. by eapply fv_cells_tuple.
    - iIntros (g Hg). apply fv_cells_tuple_inv in Hg as (k & fv & Hk & Hg).
      destruct (decide (k < length fvs1)) as [Hlt|Hge].
      + rewrite lookup_app_l // in Hk. have Hg1 : g ∈ fv_cells (FVTuple fvs1) by eapply fv_cells_tuple.
        iDestruct ("G1" $! g Hg1) as (γ m' cs HL) "Hr". iExists γ, m', cs. iFrame "Hr". by rewrite H1.
      + rewrite lookup_app_r in Hk; [|lia]. have Hg2 : g ∈ fv_cells (FVTuple fvs2) by eapply fv_cells_tuple.
        iDestruct ("G2" $! g Hg2) as (γ m' cs HL) "Hr". iExists γ, m', cs. iFrame "Hr". by rewrite H2.
  Qed.

  (** The elements of a slice at their byte facts. *)
  Lemma sfrepr_elems {𝔅} (es: list (prfn 𝔅)) F :
    syn_sized 𝔅 → length F = (length es * syn_bsize 𝔅)%nat →
    ([∗ list] j ↦ e ∈ es, lbfrepr e (list_slice (j * syn_bsize 𝔅) (syn_bsize 𝔅) F)) ⊢ sfrepr es F.
  Proof.
    intros Hs. revert F. induction es as [|e es IH]; intros F HF.
    { iIntros "_". iApply sfrepr_nil. }
    rewrite big_sepL_cons. iIntros "[E Es]".
    have Hl : length (take (syn_bsize 𝔅) F) = (length [e] * syn_bsize 𝔅)%nat.
    { rewrite length_take /=. simpl in HF. lia. }
    rewrite -(take_drop (syn_bsize 𝔅) F).
    iApply (sfrepr_app [e] es); [done|]. iSplitL "E".
    - iDestruct "E" as (R fv (HR & Hfv & Hrep & Hm)) "G". iExists R, [fv]. iSplit.
      + iPureIntro. split_and!; [done|by rewrite /= Hfv| |by constructor]. intros [|j] fv'; [|by intros Hj; rewrite lookup_cons_ne_0 /= in Hj].
        intros [= <-]. rewrite syn_vmty_sized // in Hrep. move: Hrep.
        rewrite take_drop /list_slice !drop_0 take_take Nat.min_id //.
      + iIntros (g Hg). apply fv_cells_tuple_inv in Hg as ([|k] & fv' & Hk & Hg); [|done].
        injection Hk as <-. by iApply "G".
    - iApply IH; [rewrite length_drop; simpl in HF; lia|].
      iApply (big_sepL_impl with "Es"). iIntros "!>" (j e' _) "E".
      rewrite take_drop /list_slice drop_drop (_: syn_bsize 𝔅 + j * syn_bsize 𝔅 = S j * syn_bsize 𝔅)%nat //.
  Qed.

  (** An array, from the slice of its elements. *)
  Lemma sfrepr_array {𝔅} n (rs: plist (λ 𝔅, prfn 𝔅) (replicate n 𝔅)) F :
    syn_sized 𝔅 → length F = (n * syn_bsize 𝔅)%nat →
    sfrepr (parray_to_list rs) F ⊢ lbfrepr (𝔄:=arrayₛ n 𝔅) (inr rs) F.
  Proof.
    iIntros (Hs HF) "(%R & %fvs & (%HR & %Hfvs & %Hrep & %Hm) & #G)".
    iExists R, (FVTuple fvs). iFrame "G". iPureIntro.
    have Hlv : length fvs = n.
    { apply mapM_Some in Hfvs. by rewrite -(Forall2_length _ _ _ Hfvs) length_parray_to_list. }
    split_and!; [done| | |].
    - have ? : Sized 𝔅 := Hs. rewrite -syn_fval_array_to_list.
      change (prfn_wit (𝔄:=arrayₛ n 𝔅) (inr ?rs)) with (pmap (λ _ r', prfn_wit r') rs).
      rewrite array_to_list_parray parray_to_list_pmap /=.
      rewrite (_: mapM syn_fval (prfn_wit <$> parray_to_list rs) =
        mapM (λ e, syn_fval (prfn_wit e)) (parray_to_list rs)); [by rewrite Hfvs|].
      clear. induction (parray_to_list rs) as [|e L IH]; [done|]. by rewrite /= IH.
    - rewrite syn_vmty_sized // syn_mty_array /array_mty /sl_mty /=. apply frepr_tuple_iff. split_and!.
      + rewrite HF. done.
      + by rewrite length_zip_with length_replicate /array_offsets length_fmap length_seq Hlv Nat.min_id.
      + intros k [o m] fv Hf Hfv. apply lookup_zip_with_Some in Hf as (o' & m' & [= <- <-] & Ho & Hm').
        apply lookup_replicate in Hm' as [-> Hk]. rewrite /array_offsets list_lookup_fmap lookup_seq_lt // in Ho.
        injection Ho as <-. by apply Hrep.
      + intros i fb Hi Hn. exfalso. apply Hn. have Hi' := lookup_lt_Some _ _ _ Hi. rewrite HF in Hi'.
        have Hsz : syn_bsize 𝔅 ≠ 0%nat by intros E; rewrite E Nat.mul_0_r in Hi'; lia.
        have Hj : (i `div` syn_bsize 𝔅 < n)%nat by apply Nat.Div0.div_lt_upper_bound; lia.
        exists ((i `div` syn_bsize 𝔅) * syn_bsize 𝔅, syn_mty 𝔅)%nat. split.
        * apply (elem_of_list_lookup_2 _ (i `div` syn_bsize 𝔅)).
          rewrite lookup_zip_with /array_offsets list_lookup_fmap lookup_seq_lt // lookup_replicate_2 //.
        * simpl. rewrite (_: mty_size (syn_mty 𝔅) = syn_bsize 𝔅) //.
          have := Nat.div_mod_eq i (syn_bsize 𝔅). have := Nat.mod_upper_bound i (syn_bsize 𝔅) Hsz. nia.
    - intros n' π. apply struct_bmask_none. apply pforall_parray_to_list. done.
  Qed.
End bfacts_frepr.
