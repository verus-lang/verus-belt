From iris.algebra Require Import auth cmra functions gmap dfrac_agree.
From iris.proofmode Require Import proofmode.
From iris.base_logic Require Import invariants.
From lrust.util Require Import basic discrete_fun update cancellable.
From lrust.prophecy Require Import prophecy pbrel.
From lrust.lang Require Import lang heap.
From guarding Require Import guard own_and tactics.

From lrust.lifetime Require Import lifetime_full.

Implicit Type (𝔄i: syn_typei) (𝔄: syn_type).

(** * Camera for Unique Borrowing *)

(** An item records whether the prophecy variable is resolved ("done"), its
  reservation (if any; see [proph_reserved]), and the current value. *)
Local Definition uniq_itemR 𝔄i :=
  dfrac_agreeR (leibnizO (bool * option (list proph_var) * (~~ (`𝔄i)))).
Local Definition uniq_gmapUR 𝔄i := gmapUR positive (uniq_itemR 𝔄i).
Local Definition uniq_smryUR := discrete_funUR uniq_gmapUR.
Definition uniqUR: ucmra := authUR uniq_smryUR.

Local Definition item {𝔄i} q b r x : uniq_itemR 𝔄i :=
  @to_frac_agree (leibnizO _) q (b, r, x).
Local Definition line ξ q b r x : uniq_smryUR :=
  .{[ξ.(pv_ty) := {[ξ.(pv_id) := item q b r x]}]}.
Local Definition add_line ξ q b r x (S: uniq_smryUR) : uniq_smryUR :=
  .<[ξ.(pv_ty) := <[ξ.(pv_id) := item q b r x]> (S ξ.(pv_ty))]> S.

Definition uniqΣ: gFunctors := #[GFunctor uniqUR; cnaInv_logicΣ].
Class uniqPreG Σ := UniqPreG {
  #[global] uniq_preG_inG :: inG Σ uniqUR ;
  #[global] type_cnaInv_logicΣ :: cnaInv_logicG Σ
}.
Class uniqG Σ := UniqG { #[global] uniq_inG :: uniqPreG Σ; uniq_name: gname; atomic_pool_name: gname }.
Global Instance subG_uniqPreG Σ : subG uniqΣ Σ → uniqPreG Σ.
Proof. solve_inG. Qed.

Definition uniqN: namespace := NllftUsr .@ "uniq".

(** * Iris Propositions *)

Section defs.
Context `{!invGS Σ, !prophG Σ, !uniqG Σ}.

(** Unique Reference Context *)
Definition uniq_inv: iProp Σ := ∃S, own uniq_name (● S).
Definition uniq_ctx: iProp Σ := inv uniqN uniq_inv.

Local Definition own_line ξ q b r x := own uniq_name (◯ line ξ q b r x).

(** Value Observer *)
Definition val_obs (ξ: proph_var) x : iProp Σ :=
  own_line ξ (1/2) false None x.

(** Reserved Value Observer: like [val_obs], but the prophecy variable [ξ] has
  been reserved (see [proph_reserved]) for the dependencies [ζl]. *)
Definition val_obs_rsv (ξ: proph_var) (ζl: list proph_var) x : iProp Σ :=
  own_line ξ (1/2) false (Some ζl) x.

Local Definition val_obs2 ξ x : iProp Σ := own_line ξ 1 false None x.

Local Definition val_obs2_rsv ξ ζl x : iProp Σ := own_line ξ 1 false (Some ζl) x.

Local Definition val_obs2_done ξ x : iProp Σ := own_line ξ 1 true None x.

(** The constraint of the prophecy variable of a unique borrow (§5 and §8 of
  [design_docs/constrained-prophecies.md]): its final value has the metadata of its current
  value [x], which never changes. For a unique borrow, the variable is of type
  [uniq_cellₛ 𝔄], a pair whose first component is the value: [cell_pmeta] is the metadata of
  the first component of a pair ([PMThin] for the other types). *)
Definition cell_pmeta {𝔄} : ~~𝔄 → ptr_meta :=
  match 𝔄 return ~~𝔄 → ptr_meta with prodₛ _ _ => λ x, syn_pmeta x.1 | _ => λ _, PMThin end.
Definition cell_smeta {𝔄} : 𝔄 → ptr_meta :=
  match 𝔄 return 𝔄 → ptr_meta with prodₛ _ _ => λ v, sem_pmeta v.1 | _ => λ _, PMThin end.
(** The byte constraint of a unique borrow ([design_docs/byte-prophecies.md], §4.1): for a variable of the shape of [uniq_cellₛ 𝔄] ([prodₛ 𝔄 (prodₛ fbytesₛ _)]), the
  bytes component [v.2.1] is related to the value [v.1] by [pbrel]. It is guarded by the
  inhabitedness of [pbrel] at the metadata [pm] of the variable ([cbrel_inh]): if no value of
  that metadata has related bytes (an uninhabited type), the constraint is only the
  metadata. This keeps every constraint inhabited ([pc_cstr_inh_nn]), so that it determines the
  metadata ([pc_cstr_inj]); a borrow of an inhabited type (every borrow with a referent) gets
  the full relation ([pc_cstr_brel]). *)
Definition cbrel_inh {𝔄: syn_type} (pm: ptr_meta) : Prop := ∃ (a: 𝔄) fbs, sem_pmeta a = pm ∧ pbrel a fbs.
Definition cell_brel_snd {𝔅 ℭ: syn_type} (pm: ptr_meta) (a: 𝔅) : ℭ → Prop :=
  match ℭ return ℭ → Prop with
  | prodₛ 𝔇 𝔈 =>
      match 𝔇 return (𝔇 * 𝔈)%type → Prop with
      | fbytesₛ => λ c, pbrel a c.1 ∨ ¬ cbrel_inh (𝔄:=𝔅) pm
      | _ => λ _, True
      end
  | _ => λ _, True
  end.
Definition cell_brel {𝔄: syn_type} (pm: ptr_meta) : 𝔄 → Prop :=
  match 𝔄 return 𝔄 → Prop with prodₛ _ _ => λ v, cell_brel_snd pm v.1 v.2 | _ => λ _, True end.
Definition pc_cstr {𝔄} (x: ~~𝔄) : 𝔄 → Prop :=
  λ v, cell_smeta v = cell_pmeta x ∧ cell_brel (cell_pmeta x) v.

Lemma cell_smeta_vπ {𝔄} (x: ~~𝔄) π : cell_smeta (vπ x π) = cell_pmeta x.
Proof. destruct 𝔄; try done. apply sem_pmeta_vπ. Qed.

Lemma pc_cstr_vπ {𝔄} (x x': ~~𝔄) π :
  cell_pmeta x' = cell_pmeta x → cell_brel (cell_pmeta x) (vπ x' π) → pc_cstr x (vπ x' π).
Proof. intros ??. split; [|done]. by rewrite cell_smeta_vπ. Qed.

Lemma pc_cstr_eq {𝔄} (x x': ~~𝔄) : cell_pmeta x' = cell_pmeta x → pc_cstr x' = pc_cstr x.
Proof. rewrite /pc_cstr. by intros ->. Qed.

(** Every constraint is not uninhabited (constructively; [cbrel_inh] is not decidable, so
  this is all one gets without a witness). *)
Lemma pc_cstr_inh_nn {𝔄} (x: ~~𝔄) : ¬ ¬ ∃ v, pc_cstr x v.
Proof.
  set v0 := vπ x (@inhabitant _ proph_asn_inhabited).
  have Hm: cell_smeta v0 = cell_pmeta x by apply cell_smeta_vπ.
  revert v0 Hm. destruct 𝔄 as [| | | | | | | |𝔅 ℭ| | | | | | | | | | | | | | | | | | | | | | | | | | | | |];
    intros v0 Hm Hn; try by apply Hn; exists v0.
  revert v0 Hm Hn. destruct ℭ as [| | | | | | | |𝔇 𝔈| | | | | | | | | | | | | | | | | | | | | | | | | | | | |];
    intros v0 Hm Hn; try by apply Hn; exists v0.
  revert v0 Hm Hn. destruct 𝔇; intros v0 Hm Hn; try by apply Hn; exists v0.
  apply Hn. exists v0. split; [done|]. right=> [[a [fbs [Ha Hp]]]].
  apply Hn. exists (a, (fbs, v0.2.2)). split; [done|]. by left.
Qed.

(** A witness of the constraint, for a value whose prophecies satisfy the byte relation
  (for the types without a byte constraint, [cell_brel] is [True]). *)
Lemma pc_cstr_inh_vπ {𝔄} (x: ~~𝔄) : cell_brel (cell_pmeta x) (vπ x inhabitant) → ∃ v, pc_cstr x v.
Proof. intros ?. exists (vπ x inhabitant). by apply pc_cstr_vπ. Qed.

Lemma pc_cstr_inj {𝔄} (x x': ~~𝔄) : pc_cstr x = pc_cstr x' → cell_pmeta x' = cell_pmeta x.
Proof.
  intros Eq. destruct (decide (cell_pmeta x' = cell_pmeta x)) as [|Hne]; [done|].
  exfalso. apply (pc_cstr_inh_nn x)=> [[v Hv]]. apply Hne.
  have Hv' := Hv. rewrite Eq in Hv'.
  destruct Hv as [H1 _], Hv' as [H2 _]. by rewrite -H1 -H2.
Qed.

(** The constraint of the variable of a unique borrow, from the metadata and the bytes. *)
Lemma pc_cstr_uniq_intro {𝔄} (x: ~~ (uniq_cellₛ 𝔄)) (v: uniq_cellₛ 𝔄) :
  sem_pmeta v.1 = syn_pmeta x.1 → pbrel v.1 v.2.1 → pc_cstr x v.
Proof. intros ??. split; [done|]. by left. Qed.

(** The byte relation from the constraint of the variable of a unique borrow, at an inhabited
  metadata. *)
Lemma pc_cstr_brel {𝔄} (x: ~~ (uniq_cellₛ 𝔄)) (v: uniq_cellₛ 𝔄) :
  pc_cstr x v → cbrel_inh (𝔄:=𝔄) (syn_pmeta x.1) → pbrel v.1 v.2.1.
Proof. intros [_ [?|Hn]] Hi; [done|]. by apply Hn in Hi. Qed.

Lemma pc_cstr_uniq_meta {𝔄} (x: ~~ (uniq_cellₛ 𝔄)) (v: uniq_cellₛ 𝔄) :
  pc_cstr x v → sem_pmeta v.1 = syn_pmeta x.1.
Proof. by intros [? _]. Qed.

(** A witness of the constraint of the variable of a unique borrow, at an inhabited
  metadata. *)
Lemma pc_cstr_uniq_inh {𝔄} (x: ~~ (uniq_cellₛ 𝔄)) :
  cbrel_inh (𝔄:=𝔄) (syn_pmeta x.1) → ∃ v, pc_cstr x v.
Proof.
  intros [a [fbs [Ha Hp]]]. exists (a, (fbs, (vπ x inhabitant).2.2)).
  by apply pc_cstr_uniq_intro.
Qed.

(** The controller of [ξ] at the value [x] and the prophecy [vπ] knows the constraint of [ξ],
  and that [vπ] satisfies it. *)
Definition pc_cstr_ok (ξ: proph_var) (x: ~~ (`ξ.(pv_ty))) (vπ: proph ξ.(pv_ty)) : iProp Σ :=
  proph_constr ξ (pc_cstr x) ∗ ⟨π, pc_cstr x (vπ π)⟩.

(** Prophecy Controller *)
(** The controller is in one of three states: unresolved (paired with [.VO]),
  reserved (paired with [.VOR]), or resolved. A resolved controller records the
  observation that [ξ] has been resolved to its prophecy [vπ] (rather than just an
  equalizer), so that equalizers can be composed through it
  ([proph_ctrl_eqz_compose]). *)
Definition proph_ctrl (ξ: proph_var) x (vπ: proph ξ.(pv_ty)) : iProp Σ :=
  (val_obs ξ x ∗ 1:[ξ] ∗ pc_cstr_ok ξ x vπ) ∨
  (∃ζl, val_obs_rsv ξ ζl x ∗ proph_reserved ξ ζl ∗ pc_cstr_ok ξ x vπ) ∨
  ((∃x', val_obs2_done ξ x') ∗ ⟨π, π ξ = vπ π⟩ ∗ proph_constr ξ (pc_cstr x)).
End defs.

Notation ".VO[ ξ ]" := (val_obs ξ) (at level 5, format ".VO[ ξ ]") : bi_scope.
Notation ".VOR[ ξ ; ζl ]" := (val_obs_rsv ξ ζl)
  (at level 5, format ".VOR[ ξ ; ζl ]") : bi_scope.
Local Notation ".VO2[ ξ ]" := (val_obs2 ξ)
  (at level 5, format ".VO2[ ξ ]") : bi_scope.
Local Notation ".VO2R[ ξ ; ζl ]" := (val_obs2_rsv ξ ζl)
  (at level 5, format ".VO2R[ ξ ; ζl ]") : bi_scope.
Notation ".PC[ ξ ]" := (proph_ctrl ξ)
  (at level 5, format ".PC[ ξ ]") : bi_scope.

(** * Lemmas *)

Definition prval_to_inh {𝔄} (vπ: proph 𝔄) : inh_syn_type 𝔄 :=
  to_inh_syn_type (vπ inhabitant).

Section lemmas.
Context `{!invGS Σ, !prophG Σ, !uniqG Σ}.

Global Instance uniq_ctx_persistent : Persistent uniq_ctx := _.
Global Instance val_obs_timeless ξ x : Timeless (.VO[ξ] x) := _.
Global Instance val_obs_rsv_timeless ξ ζl x : Timeless (.VOR[ξ;ζl] x) := _.

Global Instance pc_cstr_ok_proper ξ x :
  Proper (pointwise_relation _ (=) ==> (⊣⊢)) (pc_cstr_ok ξ x).
Proof.
  move=> ?? E. rewrite /pc_cstr_ok.
  iSplit; iIntros "[$ O]"; iApply (proph_obs_impl with "O")=> π; by rewrite E.
Qed.

Global Instance proph_ctrl_proper ξ :
  Proper ((=) ==> pointwise_relation _ (=) ==> (⊣⊢)) (proph_ctrl ξ).
Proof.
  move=> ?? E1 ?? E2. rewrite /proph_ctrl. subst. by setoid_rewrite E2.
Qed.

Local Lemma own_line_agree ξ q q' b r x b' r' x' :
  own_line ξ q b r x -∗ own_line ξ q' b' r' x' -∗
    ⌜(q + q' ≤ 1)%Qp ∧ x = x' ∧ b = b' ∧ r = r'⌝.
Proof.
  iIntros "line line'". iDestruct (own_valid_2 with "line line'") as %Val.
  iPureIntro. move: Val.
  rewrite -auth_frag_op auth_frag_valid discrete_fun_singleton_op
    discrete_fun_singleton_valid singleton_op singleton_valid.
  by move/frac_agree_op_valid=> [?[= ???]].
Qed.

Local Lemma auth_view_valid_frag au fr : ✓ (View au fr : uniqUR) → ✓ fr.
Proof.
  case: au; [|by apply auth_frag_valid]. move=> [dq ag] [_ valx].
  case: (valx 0)=>/= ?[_[/cmra_discrete_included_r + /cmra_discrete_valid ?]].
  exact: cmra_valid_included.
Qed.

Local Lemma auth_frag_view_included au fr fr' :
  ◯ fr' ≼ (View au fr : uniqUR) → fr' ≼ fr.
Proof. move=> [[??][/=??]]. by eexists _. Qed.

Local Lemma line_included fr ξ q b r x :
  line ξ q b r x ≼ fr → Some (item q b r x) ≼ fr (pv_ty ξ) !! pv_id ξ.
Proof.
  move=> /(discrete_fun_included_spec_1 _ _ ξ.(pv_ty)).
  setoid_rewrite discrete_fun_lookup_singleton. rewrite lookup_included=> inc.
  move: {inc}(inc (pv_id ξ)). by rewrite lookup_singleton.
Qed.

Local Lemma and_line_agree ξ q q' b r x b' r' x' :
  own_line ξ q b r x ∧ own_line ξ q' b' r' x' ⊢ ⌜x = x' ∧ b = b' ∧ r = r'⌝.
Proof.
  rewrite and_own_discrete. iDestruct 1 as ([au fr]) "H". rewrite own_valid.
  iDestruct "H" as %[val incs]. iPureIntro. move: val=> /auth_view_valid_frag val.
  move: incs=> [/Some_included_total/auth_frag_view_included/line_included +
    /Some_included_total/auth_frag_view_included/line_included +].
  move: {val}(val (pv_ty ξ) (pv_id ξ)).
  case: (fr (pv_ty ξ) !! pv_id ξ); last by move=> _ /Some_included_is_Some[].
  move=> [? ag] [/=_ ?] /Some_pair_included_r/Some_included_total inc
    /Some_pair_included_r/Some_included_total inc'.
  apply agree_valid_included in inc=>//. apply agree_valid_included in inc'=>//.
  move: inc. by rewrite -inc'=> /to_agree_inj/leibniz_equiv_iff[=].
Qed.

Local Lemma own_line_half ξ b r x :
  own_line ξ (1/2) b r x ∗ own_line ξ (1/2) b r x ⊣⊢ own_line ξ 1 b r x.
Proof.
  by rewrite -own_op -auth_frag_op discrete_fun_singleton_op singleton_op /item
    -frac_agree_op Qp.half_half.
Qed.

Local Lemma vo_vo2 ξ x : .VO[ξ] x ∗ .VO[ξ] x ⊣⊢ .VO2[ξ] x.
Proof. apply own_line_half. Qed.

Local Lemma vor_vor2 ξ ζl x : .VOR[ξ;ζl] x ∗ .VOR[ξ;ζl] x ⊣⊢ .VO2R[ξ;ζl] x.
Proof. apply own_line_half. Qed.

Local Lemma vo_pc ξ x x' vπ' :
  .VO[ξ] x -∗ .PC[ξ] x' vπ' -∗ ⌜x = x'⌝ ∗ .VO2[ξ] x ∗ 1:[ξ] ∗ pc_cstr_ok ξ x vπ'.
Proof.
  iIntros "Vo [(Vo' & ξ & C)|[(%& Vo' & _)|[(%& Vo2) _]]]";
  [|by iDestruct (own_line_agree with "Vo Vo'") as %[_[_[_ ?]]]
   |by iDestruct (own_line_agree with "Vo Vo2") as %[? _]].
  iDestruct (own_line_agree with "Vo Vo'") as %[_[<- _]].
  iSplit; [done|]. rewrite -vo_vo2. iFrame.
Qed.

Local Lemma vor_pc ξ ζl x x' vπ' :
  .VOR[ξ;ζl] x -∗ .PC[ξ] x' vπ' -∗
    ⌜x = x'⌝ ∗ .VO2R[ξ;ζl] x ∗ proph_reserved ξ ζl ∗ pc_cstr_ok ξ x vπ'.
Proof.
  iIntros "Vo [[Vo' _]|[(%ζl' & Vo' & ξ & C)|[(%& Vo2) _]]]".
  - by iDestruct (own_line_agree with "Vo Vo'") as %[_[_[_ ?]]].
  - iDestruct (own_line_agree with "Vo Vo'") as %[_[<-[_ [= <-]]]].
    iSplit; [done|]. rewrite -vor_vor2. iFrame.
  - by iDestruct (own_line_agree with "Vo Vo2") as %[? _].
Qed.

(** Changing the controller from the value [x] and prophecy [vπ] to [x'] and [vπ']: the
  metadata is kept, and [vπ'] satisfies the constraint if [vπ] does. *)
Definition pc_upd {𝔄} (x: ~~𝔄) (vπ: proph 𝔄) (x': ~~𝔄) (vπ': proph 𝔄) : iProp Σ :=
  ⌜cell_pmeta x' = cell_pmeta x⌝ ∗ (⟨π, pc_cstr x (vπ π)⟩ -∗ ⟨π, pc_cstr x (vπ' π)⟩).

Lemma pc_upd_refl {𝔄} (x: ~~𝔄) vπ : ⊢ pc_upd x vπ x vπ.
Proof. iSplit; [done|]. by iIntros "$". Qed.

Lemma pc_upd_obs {𝔄} (x x': ~~𝔄) vπ vπ' :
  cell_pmeta x' = cell_pmeta x → ⟨π, pc_cstr x (vπ' π)⟩ -∗ pc_upd x vπ x' vπ'.
Proof. iIntros (?) "O". iSplit; [done|]. by iIntros "_". Qed.

Lemma pc_upd_vπ {𝔄} (x x': ~~𝔄) wπ :
  cell_pmeta x' = cell_pmeta x → (∀ π, cell_brel (cell_pmeta x) (vπ x' π)) →
  ⊢ pc_upd x wπ x' (vπ x').
Proof. iIntros (??). iApply pc_upd_obs; [done|]. iApply proph_obs_true=> ?. by apply pc_cstr_vπ. Qed.

Local Lemma pc_cstr_ok_update ξ x vπ x' vπ' :
  pc_upd x vπ x' vπ' -∗ pc_cstr_ok ξ x vπ -∗ pc_cstr_ok ξ x' vπ'.
Proof.
  iIntros "[%Eq Up] [C O]". rewrite /pc_cstr_ok (pc_cstr_eq x x') //. iFrame "C".
  by iApply "Up".
Qed.

Local Lemma own_line_update ξ b r x b' r' x' E :
    ↑uniqN ⊆ E →
    uniq_ctx -∗ own_line ξ 1 b r x ={E}=∗ own_line ξ 1 b' r' x'.
Proof.
  iIntros (?) "#? Vo2".
  iInv uniqN as (S) ">●S". set S' := add_line ξ 1 b' r' x' S.
  iMod (own_update_2 _ _ _ (● S' ⋅ ◯ line ξ 1 b' r' x') with "●S Vo2") as "[? Vo2]".
  { apply auth_update, discrete_fun_singleton_local_update_any,
    singleton_local_update_any => ? _. by apply exclusive_local_update. }
  iModIntro. iSplitR "Vo2"; [by iExists S'|]. iModIntro.
  iFrame.
Qed.

Local Lemma vo2_vo2_done ξ x E :
    ↑uniqN ⊆ E →
    uniq_ctx -∗ .VO2[ξ] x ={E}=∗ val_obs2_done ξ x.
Proof. apply own_line_update. Qed.

Local Lemma vo2r_vo2_done ξ ζl x E :
    ↑uniqN ⊆ E →
    uniq_ctx -∗ .VO2R[ξ;ζl] x ={E}=∗ val_obs2_done ξ x.
Proof. apply own_line_update. Qed.

Local Lemma proph_dep_incl {A} (vπ: proph A) ζl ζl' :
  vπ ./ ζl → (∀ζ, ζ ∈ ζl → ζ ∈ ζl') → vπ ./ ζl'.
Proof. move=> Dep Incl ?? Eqv. apply Dep=> ??. by apply Eqv, Incl. Qed.

(** Initialization *)

Lemma uniq_init `{!uniqPreG Σ} E :
  ↑uniqN ⊆ E → ⊢ |={E}=> ∃_: uniqG Σ, uniq_ctx.
Proof.
  move=> ?. iMod (own_alloc (● ε)) as (γ) "●ε"; [by apply auth_auth_valid|].
  iMod (cna_pool_alloc) as (p) "_".
  set IUniqG := UniqG Σ _ γ p. iExists IUniqG.
  iMod (inv_alloc _ _ uniq_inv with "[●ε]") as "?"; by [iExists ε|].
Qed.

Lemma uniq_intro {𝔄} (x: ~~𝔄) (vπ: proph 𝔄) E :
  (∀ π, pc_cstr x (vπ π)) →
  ↑prophN ∪ ↑uniqN ⊆ E → proph_ctx -∗ uniq_ctx ={E}=∗ ∃ξi,
    let ξ := PrVar (𝔄 ↾ prval_to_inh vπ) ξi in .VO[ξ] x ∗ .PC[ξ] x vπ.
Proof.
  iIntros (Hvπ ?) "PROPH ?". iInv uniqN as (S) ">●S".
  set 𝔄i := 𝔄 ↾ prval_to_inh vπ. set I := dom (S 𝔄i).
  iMod (proph_intro_constr 𝔄i I (pc_cstr x) (vπ inhabitant) with "PROPH") as (ξi NIn) "[ξ #C]";
    [apply Hvπ|by solve_ndisj|].
  set ξ := PrVar 𝔄i ξi. set S' := add_line ξ 1 false None x S.
  move: NIn=> /not_elem_of_dom ?.
  iMod (own_update _ _ (● S' ⋅ ◯ line ξ 1 false None x) with "●S") as "[? Vo2]".
  { by apply auth_update_alloc,
      discrete_fun_insert_local_update, alloc_singleton_local_update. }
  iModIntro. iSplitR "Vo2 ξ"; [by iExists S'|]. iModIntro. iExists ξi.
  iDestruct (vo_vo2 with "Vo2") as "[$?]". iLeft. iFrame "∗ C".
  by iApply proph_obs_true.
Qed.

Lemma uniq_strip_later ξ x x' vπ' :
  ▷ .VO[ξ] x -∗ ▷ .PC[ξ] x' vπ' -∗
    ◇ (⌜x = x'⌝ ∗ .VO[ξ] x ∗ .PC[ξ] x' vπ').
Proof.
  iIntros ">Vo [>(Vo' & ξ & C)|[>(%& Vo' & _)|[>(%& Vo2) _]]]";
  [|by iDestruct (own_line_agree with "Vo Vo'") as %[_[_[_ ?]]]
   |by iDestruct (own_line_agree with "Vo Vo2") as %[? _]].
  iDestruct (own_line_agree with "Vo Vo'") as %[_ [-> _]]. iModIntro.
  iSplit; [done|]. iSplitL "Vo"; [done|]. iLeft. iFrame.
Qed.

Lemma uniq_rsv_strip_later ξ ζl x x' vπ' :
  ▷ .VOR[ξ;ζl] x -∗ ▷ .PC[ξ] x' vπ' -∗
    ◇ (⌜x = x'⌝ ∗ .VOR[ξ;ζl] x ∗ .PC[ξ] x' vπ').
Proof.
  iIntros ">Vo [>[Vo' _]|[>(%ζl' & Vo' & ξ & C)|[>(%& Vo2) _]]]".
  - by iDestruct (own_line_agree with "Vo Vo'") as %[_[_[_ ?]]].
  - iDestruct (own_line_agree with "Vo Vo'") as %[_[->[_ [= <-]]]]. iModIntro.
    iSplit; [done|]. iSplitL "Vo"; [done|]. iRight. iLeft. iExists ζl. iFrame.
  - by iDestruct (own_line_agree with "Vo Vo2") as %[? _].
Qed.

Lemma uniq_agree ξ x x' vπ' :
  .VO[ξ] x -∗ .PC[ξ] x' vπ' -∗ ⌜x = x'⌝.
Proof.
  iIntros "Vo Pc". by iDestruct (vo_pc with "Vo Pc") as (->) "?".
Qed.

Lemma uniq_rsv_agree ξ ζl x x' vπ' :
  .VOR[ξ;ζl] x -∗ .PC[ξ] x' vπ' -∗ ⌜x = x'⌝.
Proof.
  iIntros "Vo Pc". by iDestruct (vor_pc with "Vo Pc") as (->) "?".
Qed.

Lemma uniq_and_agree ξ x x' vπ' :
  .VO[ξ] x ∧ .PC[ξ] x' vπ' -∗ ⌜x = x'⌝.
Proof.
  iIntros "A". unfold proph_ctrl. rewrite !bi.and_or_l. iDestruct "A" as "[A|[A|A]]".
  - iDestruct (and_line_agree with "[A]") as "[-> _]". { iSplit.
      { iDestruct "A" as "[$ _]". } { iDestruct "A" as "[_ [$ _]]". } } done.
  - rewrite bi.and_exist_l. iDestruct "A" as (ζl) "A".
    iDestruct (and_line_agree with "[A]") as "[_ [_ %Heq]]". { iSplit.
      { iDestruct "A" as "[$ _]". } { iDestruct "A" as "[_ [$ _]]". } } discriminate.
  - iAssert (_ ∧ _)%I with "[A]" as "A". { iSplit. { iDestruct "A" as "[X _]". iApply "X". }
      { iDestruct "A" as "[_ [X _]]". iApply "X". } }
    rewrite bi.and_exist_l. iDestruct "A" as (x'') "A".
    iDestruct (and_line_agree with "[A]") as "[_ [%Heq _]]". { iSplit.
      { iDestruct "A" as "[$ _]". } { iDestruct "A" as "[_ $]". } } discriminate.
Qed.

Lemma uniq_rsv_and_agree ξ ζl x x' vπ' :
  .VOR[ξ;ζl] x ∧ .PC[ξ] x' vπ' -∗ ⌜x = x'⌝.
Proof.
  iIntros "A". unfold proph_ctrl. rewrite !bi.and_or_l. iDestruct "A" as "[A|[A|A]]".
  - iDestruct (and_line_agree with "[A]") as "[_ [_ %Heq]]". { iSplit.
      { iDestruct "A" as "[$ _]". } { iDestruct "A" as "[_ [$ _]]". } } discriminate.
  - rewrite bi.and_exist_l. iDestruct "A" as (ζl') "A".
    iDestruct (and_line_agree with "[A]") as "[-> _]". { iSplit.
      { iDestruct "A" as "[$ _]". } { iDestruct "A" as "[_ [$ _]]". } } done.
  - iAssert (_ ∧ _)%I with "[A]" as "A". { iSplit. { iDestruct "A" as "[X _]". iApply "X". }
      { iDestruct "A" as "[_ [X _]]". iApply "X". } }
    rewrite bi.and_exist_l. iDestruct "A" as (x'') "A".
    iDestruct (and_line_agree with "[A]") as "[_ [%Heq _]]". { iSplit.
      { iDestruct "A" as "[$ _]". } { iDestruct "A" as "[_ $]". } } discriminate.
Qed.

Lemma uniq_proph_tok ξ x x' vπ' :
  .VO[ξ] x -∗ .PC[ξ] x' vπ' -∗ .VO[ξ] x ∗ 1:[ξ] ∗ (1:[ξ] -∗ .PC[ξ] x' vπ').
Proof.
  iIntros "Vo Pc". iDestruct (vo_pc with "Vo Pc") as (->) "(Vo2 & $ & C)".
  iDestruct (vo_vo2 with "Vo2") as "[$?]". iIntros "?". iLeft. iFrame.
Qed.

Lemma uniq_update ξ x'' vπ'' x x' vπ' E : ↑uniqN ⊆ E →
  uniq_ctx -∗ pc_upd x vπ' x'' vπ'' -∗ .VO[ξ] x -∗ .PC[ξ] x' vπ' ={E}=∗
    .VO[ξ] x'' ∗ .PC[ξ] x'' vπ''.
Proof.
  iIntros (?) "? Up Vo Pc". iDestruct (vo_pc with "Vo Pc") as (<-) "(Vo2 & ξ & C)".
  iDestruct (pc_cstr_ok_update with "Up C") as "C".
  iInv uniqN as (S) ">●S". set S' := add_line ξ 1 false None x'' S.
  iMod (own_update_2 _ _ _ (● S' ⋅ ◯ line ξ 1 false None x'') with "●S Vo2") as "[? Vo2]".
  { apply auth_update, discrete_fun_singleton_local_update_any,
    singleton_local_update_any => ? _. by apply exclusive_local_update. }
  iModIntro. iSplitR "Vo2 ξ C"; [by iExists S'|]. iModIntro.
  iDestruct (vo_vo2 with "Vo2") as "[$?]". iLeft. iFrame.
Qed.

Lemma uniq_resolve ξ ζl q x x' vπ' E : ↑uniqN ∪ ↑prophN ⊆ E → vπ' ./ ζl →
  uniq_ctx -∗ proph_ctx -∗ .VO[ξ] x -∗ .PC[ξ] x' vπ' -∗ q:+[ζl] ={E}=∗
    ⟨π, π ξ = vπ' π⟩ ∗ .PC[ξ] x vπ' ∗ q:+[ζl].
Proof.
  iIntros (??) "UNIQ PROPH Vo Pc ζl".
  iDestruct (vo_pc with "Vo Pc") as (<-) "(Vo2 & ξ & #C & #Obs)".
  iMod (proph_resolve_toks with "PROPH C Obs ξ ζl") as "[#? $]"; [solve_ndisj|done|].
  iMod (vo2_vo2_done with "UNIQ Vo2") as "Vo2". { solve_ndisj. }
  iModIntro. iSplitR; [done|]. iRight. iRight. iSplitL; [by iExists x|]. by iSplit.
Qed.

(** Pre-resolution: [ξ] is resolved to [uπ], and the controller is resolved with the
    prophecy [uπ] (at any value). *)
Lemma uniq_preresolve ξ ζl uπ q x x'' vπ'' E : ↑uniqN ∪ ↑prophN ⊆ E → uπ ./ ζl →
  uniq_ctx -∗ proph_ctx -∗ ⟨π, pc_cstr x (uπ π)⟩ -∗ .VO[ξ] x -∗ .PC[ξ] x'' vπ'' -∗ q:+[ζl] ={E}=∗
    ⟨π, π ξ = uπ π⟩ ∗ q:+[ζl] ∗ (∀x', ⌜cell_pmeta x' = cell_pmeta x⌝ -∗ .PC[ξ] x' uπ).
Proof.
  iIntros (??) "UNIQ PROPH #Ou Vo Pc ζl".
  iDestruct (vo_pc with "Vo Pc") as (<-) "(Vo2 & ξ & #C & _)".
  iMod (proph_resolve_toks with "PROPH C Ou ξ ζl") as "[#Obs $]"; [solve_ndisj|done|].
  iMod (vo2_vo2_done with "UNIQ Vo2") as "Vo2"; [solve_ndisj|].
  iModIntro. iSplitR; [done|]. iIntros (x' Hm). iRight. iRight.
  iSplitL; [by iExists x|]. iSplit; [done|]. by rewrite (pc_cstr_eq x x').
Qed.

(** ** Reservations

  While unresolved, the controller can be switched to a reserved state
  (see [proph_reserved]), in which the observer is [.VOR[ξ;ζl]] instead of
  [.VO[ξ]]. In this state, [ξ] can be resolved to a value depending on [ζl]
  without tokens for [ζl]. *)

Lemma uniq_reserve ξ ζl q x x' vπ' E : ↑uniqN ∪ ↑prophN ⊆ E →
  uniq_ctx -∗ proph_ctx -∗ .VO[ξ] x -∗ .PC[ξ] x' vπ' -∗ q:+[ζl] ={E}=∗
    .VOR[ξ;ζl] x ∗ .PC[ξ] x vπ' ∗ q:+[ζl].
Proof.
  iIntros (?) "UNIQ PROPH Vo Pc ζl". iDestruct (vo_pc with "Vo Pc") as (<-) "(Vo2 & ξ & C)".
  iMod (proph_reserve with "PROPH ξ ζl") as "[ξ $]"; [solve_ndisj|].
  iMod (own_line_update _ _ _ _ false (Some ζl) x with "UNIQ Vo2") as "Vo2"; [solve_ndisj|].
  iModIntro. iDestruct (vor_vor2 with "Vo2") as "[$ Vo]". iRight. iLeft. iExists ζl. iFrame.
Qed.

Lemma uniq_unreserve ξ ζl x x' vπ' E : ↑uniqN ∪ ↑prophN ⊆ E →
  uniq_ctx -∗ proph_ctx -∗ .VOR[ξ;ζl] x -∗ .PC[ξ] x' vπ' ={E}=∗
    .VO[ξ] x ∗ .PC[ξ] x vπ'.
Proof.
  iIntros (?) "UNIQ PROPH Vo Pc". iDestruct (vor_pc with "Vo Pc") as (<-) "(Vo2 & ξ & C)".
  iMod (proph_unreserve with "PROPH ξ") as "ξ"; [solve_ndisj|].
  iMod (own_line_update _ _ _ _ false None x with "UNIQ Vo2") as "Vo2"; [solve_ndisj|].
  iModIntro. iDestruct (vo_vo2 with "Vo2") as "[$ Vo]". iLeft. iFrame.
Qed.

Lemma uniq_reserve_extend ξ ζl ζl' q x x' vπ' E : ↑uniqN ∪ ↑prophN ⊆ E →
  uniq_ctx -∗ proph_ctx -∗ .VOR[ξ;ζl] x -∗ .PC[ξ] x' vπ' -∗ q:+[ζl'] ={E}=∗
    .VOR[ξ;ζl ++ ζl'] x ∗ .PC[ξ] x vπ' ∗ q:+[ζl'].
Proof.
  iIntros (?) "UNIQ PROPH Vo Pc ζl'". iDestruct (vor_pc with "Vo Pc") as (<-) "(Vo2 & ξ & C)".
  iMod (proph_reserve_extend with "PROPH ξ ζl'") as "[ξ $]"; [solve_ndisj|].
  iMod (own_line_update _ _ _ _ false (Some (ζl ++ ζl')) x with "UNIQ Vo2") as "Vo2";
    [solve_ndisj|].
  iModIntro. iDestruct (vor_vor2 with "Vo2") as "[$ Vo]". iRight. iLeft.
  iExists (ζl ++ ζl'). iFrame.
Qed.

Lemma uniq_rsv_update ξ ζl x'' vπ'' x x' vπ' E : ↑uniqN ⊆ E →
  uniq_ctx -∗ pc_upd x vπ' x'' vπ'' -∗ .VOR[ξ;ζl] x -∗ .PC[ξ] x' vπ' ={E}=∗
    .VOR[ξ;ζl] x'' ∗ .PC[ξ] x'' vπ''.
Proof.
  iIntros (?) "UNIQ Up Vo Pc". iDestruct (vor_pc with "Vo Pc") as (<-) "(Vo2 & ξ & C)".
  iDestruct (pc_cstr_ok_update with "Up C") as "C".
  iMod (own_line_update _ _ _ _ false (Some ζl) x'' with "UNIQ Vo2") as "Vo2"; [done|].
  iModIntro. iDestruct (vor_vor2 with "Vo2") as "[$ Vo]". iRight. iLeft.
  iExists ζl. iFrame.
Qed.

Lemma uniq_resolve_reserved ξ ζl ηl q x x' vπ' E : ↑uniqN ∪ ↑prophN ⊆ E →
  vπ' ./ ζl ++ ηl →
  uniq_ctx -∗ proph_ctx -∗ .VOR[ξ;ζl] x -∗ .PC[ξ] x' vπ' -∗ q:+[ηl] ={E}=∗
    ⟨π, π ξ = vπ' π⟩ ∗ .PC[ξ] x vπ' ∗ q:+[ηl].
Proof.
  iIntros (??) "UNIQ PROPH Vo Pc ηl".
  iDestruct (vor_pc with "Vo Pc") as (<-) "(Vo2 & ξ & #C & #Obs)".
  iMod (proph_resolve_reserved with "PROPH C Obs ξ ηl") as "[#? $]"; [solve_ndisj|done|].
  iMod (vo2r_vo2_done with "UNIQ Vo2") as "Vo2". { solve_ndisj. }
  iModIntro. iSplitR; [done|]. iRight. iRight. iSplitL; [by iExists x|]. by iSplit.
Qed.

Lemma uniq_preresolve_reserved ξ ζl ηl uπ q x x'' vπ'' E : ↑uniqN ∪ ↑prophN ⊆ E →
  uπ ./ ζl ++ ηl →
  uniq_ctx -∗ proph_ctx -∗ ⟨π, pc_cstr x (uπ π)⟩ -∗ .VOR[ξ;ζl] x -∗ .PC[ξ] x'' vπ'' -∗
  q:+[ηl] ={E}=∗
    ⟨π, π ξ = uπ π⟩ ∗ q:+[ηl] ∗ (∀x', ⌜cell_pmeta x' = cell_pmeta x⌝ -∗ .PC[ξ] x' uπ).
Proof.
  iIntros (??) "UNIQ PROPH #Ou Vo Pc ηl".
  iDestruct (vor_pc with "Vo Pc") as (<-) "(Vo2 & ξ & #C & _)".
  iMod (proph_resolve_reserved with "PROPH C Ou ξ ηl") as "[#Obs $]"; [solve_ndisj|done|].
  iMod (vo2r_vo2_done with "UNIQ Vo2") as "Vo2"; [solve_ndisj|].
  iModIntro. iSplitR; [done|]. iIntros (x' Hm). iRight. iRight.
  iSplitL; [by iExists x|]. iSplit; [done|]. by rewrite (pc_cstr_eq x x').
Qed.

Local Fixpoint remove_dupes (ζl: list proph_var) : list proph_var :=
  match ζl with
    | [] => []
    | ζ :: ζl' => if bool_decide (ζ ∈ ζl') then remove_dupes ζl' else ζ :: remove_dupes ζl'
  end.

Local Lemma elem_of_remove_dupes ζ (ζl: list proph_var) :
    ζ ∈ ζl ↔ ζ ∈ remove_dupes ζl.
Proof.
  induction ζl in ζ |- *; first done.
  simpl. case_bool_decide.
   - destruct (decide (ζ = a)) as [He|Hn].
    + subst a. split.
      * intros Ha. rewrite <- IHζl. trivial.
      * intros Ha. rewrite elem_of_cons. left; trivial.
    + rewrite elem_of_cons. have Ih := IHζl ζ. intuition.
   - destruct (decide (ζ = a)) as [He|Hn].
    + do 2 (rewrite elem_of_cons). intuition.
    + do 2 (rewrite elem_of_cons). have Ih := IHζl ζ. intuition.
Qed.

Local Lemma indep_remove_dupes {A} (vπ: proph A) ζl :
  vπ ./ ζl → vπ ./ remove_dupes ζl.
Proof.
  unfold proph_dep. intros Ha π π' Hc. apply (Ha π π').
  unfold prophecy.proph_asn_eqv. intros ξ Hin.
  rewrite elem_of_remove_dupes in Hin. apply Hc. apply Hin.
Qed.


Local Lemma combine_guard_proph_vars ζl n F G :
    (∀ ζ , ⌜ζ ∈ ζl⌝ -∗ (G &&{F; n}&&> 1:[ζ])) -∗
    (G &&{F; n}&&> 1:+[remove_dupes ζl]).
Proof.
    induction ζl.
     - iIntros. iApply guards_true.
     - iIntros "#G". simpl. case_bool_decide as Ha.
      + iApply IHζl. iIntros (ζ) "%Hin". iApply "G". iPureIntro. rewrite elem_of_cons.
        right; trivial.
      + simpl. iApply (guards_and_point _ (1:[a])%I (1:+[remove_dupes ζl])%I).
        * apply factoring_props.point_prop_sep.
          -- apply proph_tok_point_prop.
          -- apply proph_tokl_point_prop.
        * apply proph_tok_list_and. rewrite <- elem_of_remove_dupes. trivial.
        * iApply "G". iPureIntro. rewrite elem_of_cons. left. trivial.
        * iApply IHζl. iIntros (ζ) "%Hin". iApply "G". iPureIntro.
          rewrite elem_of_cons. right. trivial.
Qed.

(** The prophecy invariant lives inside [NllftG]. *)
Lemma prophN_sub_NllftG : ↑prophN ⊆ (↑NllftG : coPset).
Proof. rewrite /prophN /NllftG. solve_ndisj. Qed.

Lemma prophN_sub_Nllft : ↑prophN ⊆ (↑Nllft : coPset).
Proof. rewrite /prophN /Nllft. solve_ndisj. Qed.

(** At a target [wπ] equal to [vπ] as an observation. *)
Lemma proph_eqz_to_obs_with_guard {A} (uπ vπ wπ: proph A) E n (ξl: list proph_var) G :
    ↑NllftG ∪ ↑prophN ⊆ E →
    wπ ./ ξl →
    £n -∗ ⟨π, vπ π = wπ π⟩ -∗
    (∀ ζ : proph_var, ⌜ζ ∈ ξl⌝ -∗ (G &&{ ↑NllftG; n }&&> 1:[ζ])) -∗
    G -∗
    uπ :== vπ ={E}=∗ ⟨π, uπ π = vπ π⟩ ∗ G.
Proof.
    iIntros (Hmask Indep) "£ #Ow Guard' G eqz".
    iDestruct (combine_guard_proph_vars with "Guard'") as "#Guard".
    iApply (proph_eqz_use_guarded_obs with "Ow Guard £ eqz G").
    - apply prophN_sub_NllftG.
    - set_solver.
    - by apply indep_remove_dupes.
Qed.

(** The controller's prophecy [vπ'] is resolved at a target [wπ'] equal to it as an
  observation (whose dependencies have guarded tokens). *)
Lemma uniq_resolve_guarded ξ ζl x x' vπ' wπ' E G n : ↑NllftG ∪ ↑prophN ∪ ↑uniqN ⊆ E →
  wπ' ./ ζl → ⟨π, vπ' π = wπ' π⟩ -∗
  (∀ ζ , ⌜ζ ∈ ζl⌝ -∗ (G &&{↑NllftG; n}&&> 1:[ζ])) -∗
  uniq_ctx -∗ proph_ctx -∗
  .VO[ξ] x -∗ .PC[ξ] x' vπ' -∗ G ={E,E∖↑NllftG}=∗ ▷^n |={E∖↑NllftG,E}=>
    ⟨π, π ξ = vπ' π⟩ ∗ .PC[ξ] x vπ' ∗ G.
Proof.
  iIntros (Hmask Indep) "#Ow Guard' UNIQ PROPH Vo Pc G".
  iDestruct (combine_guard_proph_vars with "Guard'") as "#Guard".
  iDestruct (vo_pc with "Vo Pc") as (<-) "(Vo2 & ξ & #C & #Obs)".
  iAssert ⟨π, pc_cstr x (wπ' π)⟩%I as "#Obs'".
  { iCombine "Obs Ow" as "O". iApply (proph_obs_impl with "O")=> π [? <-] //. }
  iMod (proph_resolve_guarded_later E (↑NllftG) n G ξ wπ' with "PROPH Guard C Obs' ξ G")
    as "J".
  { apply prophN_sub_NllftG. } { set_solver. } { by apply indep_remove_dupes. }
  iModIntro. iNext. iMod "J" as "[#Oξ G]".
  iAssert ⟨π, π ξ = vπ' π⟩%I as "#?".
  { iCombine "Oξ Ow" as "O". iApply (proph_obs_impl with "O")=> π [-> ->] //. }
  iMod (vo2_vo2_done with "UNIQ Vo2") as "Vo2"; first solve_ndisj.
  iModIntro. iFrame "G". iSplitR; [done|]. iRight. iRight. iSplitL; [by iExists x|].
  by iSplit.
Qed.

(** Like [uniq_resolve_guarded], for a reserved controller: the value may
  depend on the reserved [ζl], and guarded tokens are needed only for the
  remaining dependencies [ηl]. *)
Lemma uniq_resolve_reserved_guarded ξ ζl ηl x x' vπ' wπ' E G n :
  ↑NllftG ∪ ↑prophN ∪ ↑uniqN ⊆ E → wπ' ./ ζl ++ ηl → ⟨π, vπ' π = wπ' π⟩ -∗
  (∀ η , ⌜η ∈ ηl⌝ -∗ (G &&{↑NllftG; n}&&> 1:[η])) -∗
  uniq_ctx -∗ proph_ctx -∗
  .VOR[ξ;ζl] x -∗ .PC[ξ] x' vπ' -∗ G ={E,E∖↑NllftG}=∗ ▷^n |={E∖↑NllftG,E}=>
    ⟨π, π ξ = vπ' π⟩ ∗ .PC[ξ] x vπ' ∗ G.
Proof.
  iIntros (Hmask Indep) "#Ow Guard' UNIQ PROPH Vo Pc G".
  iDestruct (combine_guard_proph_vars with "Guard'") as "#Guard".
  iDestruct (vor_pc with "Vo Pc") as (<-) "(Vo2 & ξ & #C & #Obs)".
  iAssert ⟨π, pc_cstr x (wπ' π)⟩%I as "#Obs'".
  { iCombine "Obs Ow" as "O". iApply (proph_obs_impl with "O")=> π [? <-] //. }
  iMod (proph_resolve_reserved_guarded_later E (↑NllftG) n G ξ wπ' ζl
    with "PROPH Guard C Obs' ξ G") as "J".
  { apply prophN_sub_NllftG. } { set_solver. }
  { apply (proph_dep_incl _ _ _ Indep)=> ?. rewrite !elem_of_app -elem_of_remove_dupes.
    done. }
  iModIntro. iNext. iMod "J" as "[#Oξ G]".
  iAssert ⟨π, π ξ = vπ' π⟩%I as "#?".
  { iCombine "Oξ Ow" as "O". iApply (proph_obs_impl with "O")=> π [-> ->] //. }
  iMod (vo2r_vo2_done with "UNIQ Vo2") as "Vo2"; first solve_ndisj.
  iModIntro. iFrame "G". iSplitR; [done|]. iRight. iRight. iSplitL; [by iExists x|].
  by iSplit.
Qed.

Lemma proph_ctrl_eqz ξ x vπ : proph_ctx -∗ .PC[ξ] x vπ -∗ (.$ ξ) :== vπ.
Proof.
  iIntros "#? [(_ & ξ & #C & #Obs)|[(%& _ & ξ & #C & #Obs)|(_ & ? & _)]]";
    by [iApply (proph_eqz_token with "[] C Obs ξ")|iApply (proph_eqz_reserved with "[] C Obs ξ")
       |iApply proph_eqz_obs].
Qed.

(** Composing equalizers through a controller: if a projection [g] of the
    controller's prophecy is equalized with [uπ], then so is [g] of [ξ]. If [ξ] is
    unresolved or reserved, [ξ] can be resolved to any prophecy, here [s ∘ uπ] for a
    section [s] of [g]; if [ξ] is resolved, the controller's observation is composed
    with the equalizer. *)
Lemma proph_ctrl_eqz_compose {B} ξ x vπ (g: proj1_sig (pv_ty ξ) → B)
    (s: B → proj1_sig (pv_ty ξ)) (uπ: proph B) :
  (∀ b, g (s b) = b) →
  proph_ctx -∗ ⟨π, pc_cstr x (s (uπ π))⟩ -∗ .PC[ξ] x vπ -∗ g ∘ vπ :== uπ -∗
    (λ π, g (π ξ)) :== uπ.
Proof.
  iIntros (Hgs) "#PROPH #Ou Pc Eqz".
  iAssert ((.$ ξ) :== s ∘ uπ -∗ (λ π, g (π ξ)) :== uπ)%I as "Proj".
  { iIntros "E". iDestruct (proph_eqz_constr_refl g s with "E") as "E".
    { intros π. by rewrite /= Hgs. }
    iApply (proph_eqz_eq with "E"); [done|]. fun_ext=>? /=. by rewrite Hgs. }
  iDestruct "Pc" as "[(_ & ξ & #C & _)|[(%& _ & ξ & #C & _)|(_ & #Obs & _)]]".
  - iApply "Proj". iApply (proph_eqz_token with "PROPH C Ou ξ").
  - iApply "Proj". iApply (proph_eqz_reserved with "PROPH C Ou ξ").
  - iApply (proph_eqz_modify with "[] Eqz").
    iApply (proph_obs_impl with "Obs")=> π /= ->. done.
Qed.

Lemma proph_ctrl_and_value_obs_entails_proph_tok ξ x vπ :
  .PC[ξ] x vπ ∧ .VO[ξ] x ⊢ 1:[ξ].
Proof.
  iIntros "A". unfold proph_ctrl. rewrite !bi.and_or_r. iDestruct "A" as "[A|[A|A]]".
   - iDestruct "A" as "[[_ [$ _]] _]".
   - rewrite bi.and_exist_r. iDestruct "A" as (ζl) "A".
    iDestruct (and_line_agree with "[A]") as "[_ [_ %Heq]]". { iSplit.
      { iDestruct "A" as "[[$ _] _]". } { iDestruct "A" as "[_ $]". } } discriminate.
   - iAssert (_ ∧ _)%I with "[A]" as "A". { iSplit. { iDestruct "A" as "[_ X]". iApply "X". }
      { iDestruct "A" as "[[X _] _]". iApply "X". } }
    rewrite bi.and_exist_l. iDestruct "A" as (x'') "A".
    iDestruct (and_line_agree with "[A]") as "[_ [%Heq _]]". { iSplit.
      { iDestruct "A" as "[$ _]". } { iDestruct "A" as "[_ $]". } } discriminate.
Qed.

Global Instance proph_ctrl_timeless ξ x vπ : Timeless (.PC[ξ] x vπ).
Proof. rewrite /proph_ctrl /pc_cstr_ok. apply _. Qed.

(** The controller knows the constraint of its variable, and its prophecy satisfies it. *)
Lemma proph_ctrl_cstr ξ x vπ :
  .PC[ξ] x vπ -∗ .PC[ξ] x vπ ∗ proph_constr ξ (pc_cstr x) ∗ ⟨π, pc_cstr x (vπ π)⟩.
Proof.
  iIntros "[(Vo & ξ & #C & #O)|[(%ζl & Vo & ξ & #C & #O)|(Vo & #O & #C)]]".
  - iFrame "C O". iLeft. by iFrame "∗#".
  - iFrame "C O". iRight. iLeft. iExists ζl. by iFrame "∗#".
  - iFrame "C". iSplitL; [iRight; iRight; by iFrame "∗#"|].
    iDestruct (proph_constr_obs with "C") as "O'". iCombine "O O'" as "O2".
    iApply (proph_obs_impl with "O2")=> π [<- ?] //.
Qed.

(** A constraint known for the variable of a controller is that of the controller. *)
Lemma proph_ctrl_cstr_agree ξ C x vπ :
  proph_constr ξ C -∗ .PC[ξ] x vπ -∗ .PC[ξ] x vπ ∗ ⌜C = pc_cstr x⌝ ∗ ⟨π, C (vπ π)⟩.
Proof.
  iIntros "#C Pc". iDestruct (proph_ctrl_cstr with "Pc") as "($ & #C' & #O)".
  iDestruct (proph_constr_agree with "C C'") as %->. by iFrame "O".
Qed.
End lemmas.

Global Opaque uniq_ctx val_obs val_obs_rsv proph_ctrl.
