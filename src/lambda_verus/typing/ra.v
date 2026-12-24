From iris.proofmode Require Import proofmode.
From lrust.typing Require Import lft_contexts.
From lrust.typing Require Import type programs ghost value_ctx own shr_bor.
From guarding Require Import guard tactics guard_later_pers own_and own_and_own_sep factoring_props.
From guarding.internal Require Import auth_frag_util.
From iris.algebra Require Import auth.
From lrust.lifetime Require Import lifetime_full.
From Coq.Logic Require Import Classical_Prop.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅: syn_type.

(** * Verus-style resource algebras *)

(** A [VerusRA] has the capabilities of Verus's [PCM] trait
    (verus/source/vstd/pcm.rs): validity, op, unit, and the laws
    [closed_under_incl], [commutative], [associative], [op_unit], and [unit_valid].
    Unlike in Verus, validity is _prophetic_: it may depend on the prophecy assignment. *)
Record VerusRA (A : Type) := {
  vra_valid : A → proph_asn → Prop;
  vra_op : A → A → A;
  vra_unit : A;
  vra_closed_under_incl a b π : vra_valid (vra_op a b) π → vra_valid a π;
  vra_commutative a b : vra_op a b = vra_op b a;
  vra_associative a b c : vra_op a (vra_op b c) = vra_op (vra_op a b) c;
  vra_op_unit a : vra_op a vra_unit = a;
  vra_unit_valid π : vra_valid vra_unit π;
}.
Global Arguments vra_valid {_} _ _.
Global Arguments vra_op {_} _ _ _.
Global Arguments vra_unit {_} _.
Global Arguments vra_closed_under_incl {_} _ _ _ _.
Global Arguments vra_commutative {_} _ _ _.
Global Arguments vra_associative {_} _ _ _ _.
Global Arguments vra_op_unit {_} _ _.
Global Arguments vra_unit_valid {_} _ _.

Section VerusRADefs.
  Context {A : Type} (P : VerusRA A).

  (** These correspond to [incl], [conjunct_shared], [frame_preserving_update], and
      [frame_preserving_update_nondeterministic] in vstd/pcm.rs, adapted to prophetic
      validity. *)
  Definition vra_incl (a b : A) := ∃ c, vra_op P a c = b.

  (** Since validity is prophetic, it cannot be used to justify combining shared
      resources, so unlike in Verus, there is no validity premise here. *)
  Definition vra_conjunct_shared (a b c : A) (π : proph_asn) :=
    ∀ p, vra_valid P p π → vra_incl a p → vra_incl b p → vra_incl c p.

  (** A frame-preserving update with respect to a given prophecy assignment. *)
  Definition vra_frame_preserving_update (a b : A) (π : proph_asn) :=
    ∀ c, vra_valid P (vra_op P a c) π → vra_valid P (vra_op P b c) π.

  (** For nondeterministic updates, the new value [f c] is chosen by a given function [f]
      of the frame [c]. Since [f] is fixed, the choice cannot depend on the prophecy
      assignment. This corresponds to [frame_preserving_update_nondeterministic] in
      vstd/resource/trusted/ra.rs. *)
  Definition vra_frame_preserving_update_nondeterministic
      (a : A) (bs : A → Prop) (f : A → A) (π : proph_asn) :=
    ∀ c, vra_valid P (vra_op P a c) π → bs (f c) ∧ vra_valid P (vra_op P (f c) c) π.
End VerusRADefs.

(** The Ucmra underlying a [VerusRA]. Its validity is trivial; the (prophetic) validity
    of the [VerusRA] is tracked separately, by an invariant holding the authoritative
    element (see [ra_inv]). The carrier is wrapped in a record so that the instances
    below do not interfere with any existing instances on [A]. *)
Record vra_car {A : Type} (P : VerusRA A) := VraCar { vra_val : A }.
Global Arguments VraCar {_} _ _.
Global Arguments vra_val {_ _} _.

Section VerusRACmra.
  Context {A : Type} (P : VerusRA A).
  Implicit Types x y z : vra_car P.

  Global Instance vra_car_op : Op (vra_car P) := λ x y, VraCar P (vra_op P (vra_val x) (vra_val y)).
  Global Instance vra_car_pcore : PCore (vra_car P) := λ _, Some (VraCar P (vra_unit P)).
  Global Instance vra_car_valid : Valid (vra_car P) := λ x, True.
  Global Instance vra_car_unit : Unit (vra_car P) := VraCar P (vra_unit P).

  Canonical Structure vra_carO := leibnizO (vra_car P).

  Local Lemma vra_car_unit_left_id x : ε ⋅ x = x.
  Proof.
    destruct x as [x]. rewrite /op /vra_car_op /=.
    by rewrite vra_commutative vra_op_unit.
  Qed.

  Lemma vra_ra_mixin : RAMixin (vra_car P).
  Proof.
    split.
    - intros x y z ->. done.
    - intros x y cx -> ?. by exists cx.
    - intros x y ->. done.
    - intros [x] [y] [z]. rewrite /op /vra_car_op /= /equiv /ofe_equiv /=.
      by rewrite vra_associative.
    - intros [x] [y]. rewrite /op /vra_car_op /= /equiv /ofe_equiv /=.
      by rewrite vra_commutative.
    - rewrite /pcore /vra_car_pcore. intros x cx [= <-]. apply vra_car_unit_left_id.
    - rewrite /pcore /vra_car_pcore. intros x cx [= <-]. done.
    - rewrite /pcore /vra_car_pcore. intros x y cx _ [= <-].
      eexists. split; first done. exists ε. by rewrite vra_car_unit_left_id.
    - done.
  Qed.
  Canonical Structure vra_carR := discreteR (vra_car P) vra_ra_mixin.

  Global Instance vra_car_cmra_discrete : CmraDiscrete vra_carR.
  Proof. apply discrete_cmra_discrete. Qed.

  Global Instance vra_car_cmra_total : CmraTotal vra_carR.
  Proof. intros x. by eexists. Qed.

  Lemma vra_ucmra_mixin : UcmraMixin (vra_car P).
  Proof.
    split.
    - done.
    - intros x. apply vra_car_unit_left_id.
    - done.
  Qed.
  Canonical Structure vra_carUR := Ucmra (vra_car P) vra_ucmra_mixin.

  Lemma vra_car_op_eq a b : VraCar P a ⋅ VraCar P b = VraCar P (vra_op P a b).
  Proof. done. Qed.

  Lemma vra_car_included a b : VraCar P a ≼ VraCar P b ↔ vra_incl P a b.
  Proof.
    split.
    - intros [[c] Hc]. exists c. by inversion Hc.
    - intros [c Hc]. exists (VraCar P c). by rewrite vra_car_op_eq Hc.
  Qed.

  Lemma vra_car_assoc x y z : x ⋅ (y ⋅ z) = (x ⋅ y) ⋅ z.
  Proof. destruct x, y, z. by rewrite !vra_car_op_eq vra_associative. Qed.

  (** Update the fragment [x] to [y], where [y] may be chosen depending on the frame [c],
      i.e., the rest of the authoritative element. *)
  Lemma vra_auth_frame_updateP (t x : vra_car P) (R : vra_car P → vra_car P → Prop) :
    (∀ c, t = x ⋅ c → ∃ y, R c y) →
    ● t ⋅ ◯ x ~~>: λ r, ∃ c y, t = x ⋅ c ∧ R c y ∧ r = ● (y ⋅ c) ⋅ ◯ y.
  Proof.
    intros HR.
    eapply cmra_updateP_weaken.
    { eapply view_updateP with (Pab := λ a' b', ∃ c y, t = x ⋅ c ∧ R c y ∧ a' = y ⋅ c ∧ b' = y).
      intros n bf [[g Hg] _].
      assert (t = x ⋅ (bf ⋅ g)) as Ht.
      { rewrite vra_car_assoc. exact Hg. }
      destruct (HR _ Ht) as [y Hy].
      exists (y ⋅ (bf ⋅ g)), y. split; first by eauto 10.
      split; last done. exists g. by rewrite vra_car_assoc. }
    intros r (a' & b' & -> & c & y & ? & ? & -> & ->). eauto 10.
  Qed.

  (** Combining shared fragments without any validity premise. *)
  Lemma vra_auth_frag_conjunct_shared (x1 x2 y : A) :
    (∀ p, vra_incl P x1 p → vra_incl P x2 p → vra_incl P y p) →
    ∀ w : authUR vra_carUR, ✓ w →
      ◯ VraCar P x1 ≼ w → ◯ VraCar P x2 ≼ w → ◯ VraCar P y ≼ w.
  Proof.
    intros Hy w _ H1 H2.
    destruct (view_frag_included_frag w) as ([b] & Hf & Hle).
    etrans; last exact Hle.
    apply auth_frag_mono, vra_car_included, Hy; apply vra_car_included, Hf; done.
  Qed.
End VerusRACmra.

(** The RA invariants live inside the lifetime logic's guarding namespace, so that guards
    at mask [↑NllftG] (shared borrows) can consult them. *)
Definition raN : namespace := nroot .@ "leaf_lifetime_logic" .@ "guarding" .@ "verus_ra".

Section Ra.

  Context `{!typeG Σ}.
  Context {𝔄 : syn_type} (VRA : VerusRA (~~𝔄)).
  Context `{G2: !inG Σ (authUR (vra_carUR VRA))}.

  Hypothesis (𝔄_const  : ∀ (x : ~~𝔄) π1 π2 , @vπ 𝔄 x π1 = @vπ 𝔄 x π2).

  (** The invariant holds the authoritative element, together with an observation
      that it is valid. It is a Leaf guard, so that it can be combined with other guards. *)
  Definition ra_body (γ : gname) : iProp Σ :=
    ∃ t, own γ (● VraCar VRA t) ∗ ⟨π, vra_valid VRA t π⟩.

  Definition ra_inv (γ : gname) : iProp Σ := True &&{↑raN}&&> ▷ ra_body γ.

  Global Instance ra_inv_persistent γ : Persistent (ra_inv γ) := _.

  Global Instance ra_body_timeless γ : Timeless (ra_body γ) := _.

  Lemma raN_sub_NllftG : ↑raN ⊆ (↑NllftG : coPset).
  Proof. rewrite /raN /NllftG. solve_ndisj. Qed.

  Local Lemma ra_inv_inv γ : ra_inv γ ⊢ inv raN (ra_body γ).
  Proof. apply inv_from_guards. Qed.

  Set Printing Coercions.
  Program Definition ra_ty  : type (ghostₛ (positiveₛ * 𝔄)) :=
    ty_of_gt ({|
          gt_gho v tid :=
            let '(γ, m) := v in
            own γ (◯ VraCar VRA m) ∗ ra_inv γ;
        |}%I : ghost_type (ghostₛ (positiveₛ * 𝔄))).
  Next Obligation.
    move => v.
    unfold indep_interp_of_syn_type in v.
    fold indep_interp_of_syn_type in v.
    destruct v as [γ v].
    move => π1 π2.
    specialize (𝔄_const v π1 π2).
    simpl.
    by f_equal.
  Qed.
  Next Obligation. done. Qed.
  Next Obligation. done. Qed.
  Next Obligation. solve_gt_check_triv. Qed.

  (* Definition ra_ty  : type (at_thin_ptrₛ (positiveₛ* 𝔄)) := own_ptr 0 (ra_inner). *)

  Global Instance ra_send : Send ra_ty.
  Proof. done. Qed.

  Global Instance ra_sync : Sync ra_ty.
  Proof. apply sync_default; [done|]. move => ??[??]??; split => //=. Qed.

  Lemma ra_resolve E L : resolve E L ra_ty (const (const True)).
  Proof. apply resolve_just. Qed.

  Lemma ra_alloc E x :
    ⟨π, vra_valid VRA x π⟩ ={E}=∗ ∃ γ, own γ (◯ VraCar VRA x) ∗ ra_inv γ.
  Proof.
    iIntros "#Obs".
    iMod (own_alloc (● VraCar VRA x ⋅ ◯ VraCar VRA x)) as (γ) "[Hauth Hfrag]".
    { by apply auth_both_valid_discrete. }
    iMod (guards_alloc _ raN (ra_body γ) with "[Hauth]") as "#Hinv".
    { iNext. iExists x. iFrame "∗#". }
    iModIntro. iExists γ. iFrame "∗#".
  Qed.

  Lemma ra_validate E γ x :
    ↑raN ⊆ E →
    ra_inv γ -∗ own γ (◯ VraCar VRA x) ={E}=∗
      own γ (◯ VraCar VRA x) ∗ ⟨π, vra_valid VRA x π⟩.
  Proof.
    iIntros (?) "#Hinv' Hfrag". iDestruct (ra_inv_inv with "Hinv'") as "#Hinv".
    iInv "Hinv" as ">(%t & Hauth & #Hobs)".
    iDestruct (own_valid_2 with "Hauth Hfrag") as %[Hincl _]%auth_both_valid_discrete.
    apply vra_car_included in Hincl as [c <-].
    iModIntro. iSplitL "Hauth".
    { iNext. iExists _. iFrame "∗#". }
    iFrame. iModIntro.
    iApply (proph_obs_impl with "Hobs").
    intros π. apply vra_closed_under_incl.
  Qed.

  (** Update the fragment [x] to some [y] related to the frame [c]
      (i.e., the rest of the authoritative element) by [R]. *)
  Lemma ra_updateP E γ x (R : ~~𝔄 → ~~𝔄 → Prop) :
    ↑raN ⊆ E →
    (∀ c, ∃ y, R c y) →
    ra_inv γ -∗ own γ (◯ VraCar VRA x) -∗
    ⟨π, ∀ c y, R c y → vra_valid VRA (vra_op VRA x c) π → vra_valid VRA (vra_op VRA y c) π⟩
    ={E}=∗ ∃ c y, ⌜R c y⌝ ∗ ⟨π, vra_valid VRA (vra_op VRA x c) π⟩ ∗ own γ (◯ VraCar VRA y).
  Proof.
    iIntros (? HR) "#Hinv' Hfrag #Hupd". iDestruct (ra_inv_inv with "Hinv'") as "#Hinv".
    iInv "Hinv" as ">(%t & Hauth & #Hobs)".
    iCombine "Hauth Hfrag" as "Hown".
    assert (● VraCar VRA t ⋅ ◯ VraCar VRA x ~~>: λ r, ∃ c y,
      VraCar VRA t = VraCar VRA x ⋅ c ∧ R (vra_val c) (vra_val y) ∧ r = ● (y ⋅ c) ⋅ ◯ y)
      as Hupd'.
    { apply vra_auth_frame_updateP. intros [c] _. destruct (HR c) as [y Hy].
      by exists (VraCar VRA y). }
    iMod (own_updateP _ _ _ Hupd' with "Hown") as (r) "[%Hr Hown]".
    destruct Hr as ([c] & [y] & Ht & Hy & ->). simpl in Hy.
    rewrite vra_car_op_eq in Ht. injection Ht as ->.
    rewrite own_op. iDestruct "Hown" as "[Hauth Hfrag]".
    iModIntro. iSplitL "Hauth".
    { iNext. iExists (vra_op VRA y c). iFrame "Hauth".
      iDestruct (proph_obs_and with "Hobs Hupd") as "Hobs'".
      iApply (proph_obs_impl with "Hobs'").
      intros π [Hv Hu]. by apply Hu. }
    iModIntro. iExists c, y. by iFrame "∗#".
  Qed.

  Lemma ra_update E γ x y :
    ↑raN ⊆ E →
    ra_inv γ -∗ own γ (◯ VraCar VRA x) -∗
    ⟨π, vra_frame_preserving_update VRA x y π⟩ ={E}=∗ own γ (◯ VraCar VRA y).
  Proof.
    iIntros (?) "#Hinv Hfrag #Hupd".
    iMod (ra_updateP E γ x (λ _ y', y' = y) with "Hinv Hfrag [Hupd]") as (c y') "(-> & _ & $)".
    - done.
    - eauto.
    - iApply (proph_obs_impl with "Hupd"). intros π Hupd c y' ->. apply Hupd.
    - done.
  Qed.

  (** The membership [bs y] of the new value is only known under the prophecy observation,
      since the update law only guarantees it for frames that are valid. *)
  Lemma ra_update_nondeterministic E γ x (bs : ~~𝔄 → Prop) (f : ~~𝔄 → ~~𝔄) :
    ↑raN ⊆ E →
    ra_inv γ -∗ own γ (◯ VraCar VRA x) -∗
    ⟨π, vra_frame_preserving_update_nondeterministic VRA x bs f π⟩ ={E}=∗
    ∃ y, ⟨π, bs y⟩ ∗ own γ (◯ VraCar VRA y).
  Proof.
    iIntros (?) "#Hinv Hfrag #Hupd".
    iMod (ra_updateP E γ x (λ c y, y = f c) with "Hinv Hfrag [Hupd]")
      as (c y) "(-> & #Hv & Hfrag)".
    - done.
    - eauto.
    - iApply (proph_obs_impl with "Hupd"). intros π Hupd c y -> Hv. apply (Hupd c Hv).
    - iModIntro. iExists (f c). iFrame.
      iDestruct (proph_obs_and with "Hupd Hv") as "Hb".
      iApply (proph_obs_impl with "Hb"). intros π [Hu Hv']. apply (Hu c Hv').
  Qed.

  (** Open the RA invariant together with a guard for a fragment. *)
  Local Lemma ra_open_with_guard E F n G γ y :
    ↑raN ⊆ F → F ⊆ E →
    ra_inv γ -∗ (G &&{F; n}&&> own γ (◯ VraCar VRA y)) -∗ £ n -∗ G ={E, E∖F}=∗
      ∃ T t, own γ (● VraCar VRA t) ∗
        (own γ (◯ VraCar VRA y) ∧ (⟨π, vra_valid VRA t π⟩ ∗ (▷ ra_body γ -∗ T))) ∗
        (T ={E∖F, E}=∗ G).
  Proof.
    iIntros (HrF HFE) "#Hinv #Gy £ G".
    iAssert (G &&{F; n}&&> ▷ ra_body γ)%I as "#Gb".
    { iApply (lguards_weaken_later _ _ _ 0 n); first lia.
      iApply (guards_weaken_mask (↑raN)); first done.
      iApply (guards_transitive with "[] Hinv"). iApply guards_true. }
    iMod (lguards_open_two_simultaneously G (▷ ra_body γ) (own γ (◯ VraCar VRA y)) E F n HFE
      with "Gb Gy G") as (T) "(T & Tinv & Ttok & Back)".
    iAssert (▷^n ((◇ own γ (◯ VraCar VRA y)) ∧ (◇ (ra_body γ ∗ (▷ ra_body γ -∗ T)))))%I
      with "[T Tinv Ttok]" as "X".
    { iSplit.
      - iDestruct ("Ttok" with "T") as "H". iNext. iMod "H" as "[$ _]".
      - iDestruct ("Tinv" with "T") as "H". iNext. iMod "H" as "[>Inv B]". iModIntro.
        iFrame. }
    iMod (lc_fupd_elim_laterN with "£ X") as "X".
    rewrite -bi.except_0_and. iMod "X" as "X".
    rewrite /ra_body bi.sep_exist_r bi.and_exist_l. iDestruct "X" as (t) "X".
    iAssert (own γ (◯ VraCar VRA y) ∧ (own γ (● VraCar VRA t) ∗
      (⟨π, vra_valid VRA t π⟩ ∗ (▷ (∃ t, own γ (● VraCar VRA t) ∗ ⟨π, vra_valid VRA t π⟩) -∗ T))))%I
      with "[X]" as "X".
    { iSplit; [iDestruct "X" as "[$ _]"|iDestruct "X" as "[_ [[$ $] $]]"]. }
    iDestruct (andsep_to_sepand_ucmra with "X") as "[Hauth X]"; first apply auth_frag_disjointness.
    iModIntro. iExists T, t. rewrite /ra_body. iFrame.
  Qed.

  Lemma ra_validate_guarded E F n G γ y :
    ↑raN ⊆ F → F ⊆ E →
    ra_inv γ -∗ (G &&{F; n}&&> own γ (◯ VraCar VRA y)) -∗ £ n -∗ G ={E}=∗
      ⟨π, vra_valid VRA y π⟩ ∗ G.
  Proof.
    iIntros (HrF HFE) "#Hinv #Gy £ G".
    iMod (ra_open_with_guard with "Hinv Gy £ G") as (T t) "(Hauth & X & Back)"; [done..|].
    iCombine "Hauth X" as "HX".
    iDestruct (keep_pure _ (vra_incl VRA y t) with "HX") as "[%Hincl [Hauth X]]".
    { iIntros "[Hauth [Hy _]]".
      iDestruct (own_valid_2 with "Hauth Hy") as %[Hi _]%auth_both_valid_discrete.
      iPureIntro. by apply vra_car_included. }
    iDestruct "X" as "[_ [#Hobs Tback]]".
    iDestruct ("Tback" with "[Hauth]") as "T". { iNext. iExists t. iFrame "Hauth Hobs". }
    iMod ("Back" with "T") as "G". iModIntro. iFrame "G".
    iApply (proph_obs_impl with "Hobs"). destruct Hincl as [c <-]. intros π.
    apply vra_closed_under_incl.
  Qed.

  (** Update an owned fragment [x] to [w], using a fragment [y] that is only available
      through a guard (and is unchanged). *)
  Lemma ra_updateP_guarded E F n G γ x y (R : ~~𝔄 → ~~𝔄 → Prop) :
    ↑raN ⊆ F → F ⊆ E → (∀ c, ∃ w, R c w) →
    ra_inv γ -∗ (G &&{F; n}&&> own γ (◯ VraCar VRA y)) -∗ £ n -∗ own γ (◯ VraCar VRA x) -∗
    ⟨π, ∀ c w, R c w → vra_valid VRA (vra_op VRA (vra_op VRA x y) c) π →
        vra_valid VRA (vra_op VRA (vra_op VRA w y) c) π⟩ -∗
    G ={E}=∗ ∃ c w, ⌜R c w⌝ ∗ ⟨π, vra_valid VRA (vra_op VRA (vra_op VRA x y) c) π⟩ ∗
      own γ (◯ VraCar VRA w) ∗ G.
  Proof.
    iIntros (HrF HFE HR) "#Hinv #Gy £ Hx #Hupd G".
    iMod (ra_open_with_guard with "Hinv Gy £ G") as (T t) "(Hauth & X & Back)"; [done..|].
    iDestruct (own_separates_out γ (◯ VraCar VRA y)
      (own γ (◯ VraCar VRA y) ∧ (⟨π, vra_valid VRA t π⟩ ∗ (▷ ra_body γ -∗ T)))%I
      with "[X]") as "[Hy Hyback]".
    { iSplitR "X"; [iIntros "[$ _]"|iFrame "X"]. }
    iAssert (own γ (◯ VraCar VRA (vra_op VRA x y))) with "[Hx Hy]" as "Hxy".
    { rewrite -vra_car_op_eq auth_frag_op own_op. iFrame. }
    iCombine "Hauth Hxy" as "Hown".
    set R' := λ (c w': vra_car VRA), ∃ w, R (vra_val c) w ∧ w' = VraCar VRA (vra_op VRA w y).
    assert (● VraCar VRA t ⋅ ◯ VraCar VRA (vra_op VRA x y) ~~>: λ r, ∃ c w',
      VraCar VRA t = VraCar VRA (vra_op VRA x y) ⋅ c ∧ R' c w' ∧ r = ● (w' ⋅ c) ⋅ ◯ w')
      as Hupd'.
    { apply vra_auth_frame_updateP. intros [c] _. destruct (HR c) as [w Hw].
      exists (VraCar VRA (vra_op VRA w y)), w. done. }
    iMod (own_updateP _ _ _ Hupd' with "Hown") as (r) "[%Hr Hown]".
    destruct Hr as ([c] & w' & Ht & (w & Hw & ->) & ->).
    rewrite vra_car_op_eq in Ht. injection Ht as ->.
    rewrite own_op. iDestruct "Hown" as "[Hauth Hwy]".
    iAssert (own γ (◯ VraCar VRA w) ∗ own γ (◯ VraCar VRA y))%I with "[Hwy]" as "[Hw Hy]".
    { by rewrite -own_op -auth_frag_op vra_car_op_eq. }
    iDestruct ("Hyback" with "Hy") as "X".
    iDestruct "X" as "[_ [#Hobs Tback]]".
    iDestruct ("Tback" with "[Hauth]") as "T".
    { iNext. iExists (vra_op VRA (vra_op VRA w y) c). rewrite vra_car_op_eq. iFrame "Hauth".
      iDestruct (proph_obs_and with "Hobs Hupd") as "O".
      iApply (proph_obs_impl with "O"). intros π [Hv Hu]. by apply (Hu c w). }
    iMod ("Back" with "T") as "G". iModIntro. iExists c, w. iFrame "Hw G Hobs". done.
  Qed.


End Ra.

(** * Typing rules of Verus-style resource algebras

The ghost values are MiniRust values ([◁ᵥ]): a
ghost value ([ra_ty], [ghost_ty]) is zero-sized, and its MiniRust value is the empty tuple,
so it is a value (not a box of size [0]). The resource algebra and its ghost type ([ra_ty],
[ra_inv] and the lemmas [ra_alloc], [ra_validate], [ra_update] etc.) are those above. A
ghost operation is a no-op that returns the empty tuple ([GhostOp]). *)

Notation "RA_Alloc: p" := GhostOp (at level 102, p at level 150): expr_scope.
Notation "RA_Join: p1 p2" := GhostOp (at level 102, p1, p2 at level 1): expr_scope.
Notation "RA_Split: p p1 p2" := GhostOp (at level 102, p, p1, p2 at level 1): expr_scope.
Notation "RA_Unit:" := GhostOp : expr_scope.
Notation "RA_Update: self p" := GhostOp (at level 102, self, p at level 1): expr_scope.
Notation "RA_Validate: self" := GhostOp (at level 102, self at level 1): expr_scope.
Notation "RA_UpdateWithShr: self other new_value" := GhostOp
  (at level 102, self, other, new_value at level 1): expr_scope.
Notation "RA_UpdateNonDet: self bs f" := GhostOp (at level 102, self, bs, f at level 1): expr_scope.
Notation "RA_UpdateWithShrNonDet: self other new_values f" := GhostOp
  (at level 102, self, other, new_values, f at level 1): expr_scope.

Section RA_bytes.
  Context `{!typeG Σ}.
  Context {𝔄 : syn_type} (VRA : VerusRA (~~𝔄)).
  Context `{G2: !inG Σ (authUR (vra_carUR VRA))}.
  Hypothesis (𝔄_const  : ∀ (x : ~~𝔄) π1 π2 , @vπ 𝔄 x π1 = @vπ 𝔄 x π2).

  Local Notation raty := (ra_ty VRA 𝔄_const).

  Local Lemma keep_pers {PROP: bi} (P Q: PROP) `{!Persistent Q} : (P ⊢ Q) → P ⊢ Q ∗ P.
  Proof. intros H. by apply bi.persistent_entails_l. Qed.

  Local Lemma ra_val_own tid γ x d :
    ⧖d -∗ own γ (◯ VraCar VRA x) -∗ ra_inv VRA γ -∗
    tctx_elt_interp tid (MLitV (VTuple []) ◁ᵥ raty) (γ, x).
  Proof. iIntros "⧖ Own Inv". rewrite tctx_val_val. iExists d. by iFrame. Qed.

  Local Lemma ra_shr_own tid κ l γ x d :
    ptr_valid l →
    ⧖(S d) -∗ (@[κ] &&{↑NllftG; S d + 1}&&> own γ (◯ VraCar VRA x) ∗ ra_inv VRA γ) -∗
    tctx_elt_interp tid (MLitV (VPtr l) ◁ᵥ &shr{κ} raty) (l, (γ, x)).
  Proof.
    iIntros (?) "⧖ #G". rewrite tctx_val_val. iExists (S d). iFrame "⧖".
    iSplit; [iPureIntro; by eapply syn_val_at_thin_ptr_valid|].
    rewrite /= /by_succ. iSplit; [iPureIntro; done|].
    iSplit; [iApply (vptr_ok_zst raty); [by rewrite /ty_align -ty_mty_eq|done]|].
    iSplit; [iApply shr_ty_own_zst; [by eapply ptr_valid_range_valid|by rewrite /ty_bsize -ty_mty_eq|by rewrite /ty_align -ty_mty_eq|done]|].
    by iApply (ty_shr_default_from_guard raty).
  Qed.

  Lemma typed_ra_alloc (p : path) (ty : type 𝔄) E L I :
    typed_instr E L I +[p ◁ᵥ ghost_ty ty] (RA_Alloc: p) (λ v, +[v ◁ᵥ raty])
      (λ post '-[x], λ mask π, vra_valid VRA x π ∧ ∀ γ, post -[(γ, x)] mask π).
  Proof.
    iIntros (tid post mask iκs [x []]) "_ _ _ _ _ _ $ $ [p _] #Obs".
    iDestruct (tctx_val_elim with "p") as (vp Hp w d [-> Hw]) "[#⧖ _]".
    iMod (ra_alloc VRA ⊤ x with "[]") as (γ) "[Hx #Hinv]".
    { iApply (proph_obs_impl with "Obs"). by intros π [? _]. }
    iApply wp_ghost_op. iIntros "!> !>". iExists -[(γ, x)].
    iSplitL; [iSplit; [by iApply (ra_val_own with "⧖ Hx")|done]|].
    iApply (proph_obs_impl with "Obs"). intros π [_ Hpost]. apply Hpost.
  Qed.

  Lemma typed_ra_join (p1 p2 : path) E L I :
    typed_instr E L I +[p1 ◁ᵥ raty; p2 ◁ᵥ raty] (RA_Join: p1 p2) (λ v, +[v ◁ᵥ raty])
      (λ post '-[(γ1, x1); (γ2, x2)], λ mask π,
        γ1 = γ2 ∧ post -[(γ1, vra_op VRA x1 x2)] mask π).
  Proof.
    iIntros (tid post mask iκs [[γ1 x1] [[γ2 x2] []]]) "_ _ _ #PROPH _ _ $ $ (p1 & p2 & _) #Obs".
    iMod (proph_obs_sat with "PROPH Obs") as "(% & <- & _)"; [done|].
    iDestruct (tctx_val_elim with "p1") as (vp1 Hp1 w1 d1 [-> Hw1]) "[#⧖1 [Hx1 #Hinv]]".
    iDestruct (tctx_val_elim with "p2") as (vp2 Hp2 w2 d2 [-> Hw2]) "[#⧖2 [Hx2 _]]".
    iAssert (own γ1 (◯ VraCar VRA (vra_op VRA x1 x2))) with "[Hx1 Hx2]" as "Hx".
    { rewrite -vra_car_op_eq auth_frag_op own_op. iFrame. }
    iApply wp_ghost_op. iIntros "!> !>". iExists -[(γ1, vra_op VRA x1 x2)].
    iSplitL; [iSplit; [by iApply (ra_val_own with "⧖1 Hx Hinv")|done]|].
    iApply (proph_obs_impl with "Obs"). by intros π [_ ?].
  Qed.

  (** Splitting: [self] keeps the first part, the result is the second part. *)
  Lemma typed_ra_split (self p1 p2 : path) (ty : type 𝔄) E L I :
    typed_instr E L I +[self ◁ᵥ raty; p1 ◁ᵥ ghost_ty ty; p2 ◁ᵥ ghost_ty ty]
      (RA_Split: self p1 p2) (λ v, +[self ◁ᵥ raty; v ◁ᵥ raty])
      (λ post '-[(γ, x); x1; x2], λ mask π,
        x = vra_op VRA x1 x2 ∧ post -[(γ, x1); (γ, x2)] mask π).
  Proof.
    iIntros (tid post mask iκs [[γ x] [x1 [x2 []]]]) "_ _ _ #PROPH _ _ $ $ (p & _ & _ & _) #Obs".
    iMod (proph_obs_sat with "PROPH Obs") as "(% & -> & _)"; [done|].
    iDestruct (tctx_val_elim with "p") as (vp Hp w d [-> Hw]) "[#⧖ [Hx #Hinv]]". inv_ptr_val Hw.
    rewrite -vra_car_op_eq auth_frag_op. iDestruct "Hx" as "[Hx1 Hx2]".
    iApply wp_ghost_op. iIntros "!> !>". iExists -[(γ, x1); (γ, x2)].
    iSplitL; [|iApply (proph_obs_impl with "Obs"); by intros π [_ ?]].
    iSplitL "Hx1"; [|iSplit; [by iApply (ra_val_own with "⧖ Hx2 Hinv")|done]].
    iExists _. iSplit; [done|]. rewrite -(val_own_intro_sep _ _ _ _ (VTuple []) d); [|done|done]. iFrame "⧖". simpl. by iFrame.
  Qed.

  Lemma typed_ra_unit E L I :
    typed_instr E L I +[] (RA_Unit:) (λ v, +[v ◁ᵥ raty])
      (λ post '-[], λ mask π, ∀ γ, post -[(γ, vra_unit VRA)] mask π).
  Proof.
    iIntros (tid post mask iκs []) "_ _ _ _ _ _ $ $ _ #Obs".
    iMod (ra_alloc VRA ⊤ (vra_unit VRA) with "[]") as (γ) "[Hx #Hinv]".
    { iApply proph_obs_true. intros π. apply vra_unit_valid. }
    iMod persistent_time_receipt_0 as "⧖".
    iApply wp_ghost_op. iIntros "!> !>". iExists -[(γ, vra_unit VRA)].
    iSplitL; [iSplit; [by iApply (ra_val_own with "⧖ Hx Hinv")|done]|].
    iApply (proph_obs_impl with "Obs"). done.
  Qed.

  Lemma typed_ra_update (self p : path) (ty : type 𝔄) E L I :
    typed_instr E L I +[self ◁ᵥ raty; p ◁ᵥ ghost_ty ty] (RA_Update: self p)
      (λ v, +[v ◁ᵥ raty])
      (λ post '-[(γ, x); y], λ mask π,
        vra_frame_preserving_update VRA x y π ∧ post -[(γ, y)] mask π).
  Proof.
    iIntros (tid post mask iκs [[γ x] [y []]]) "_ _ _ _ _ _ $ $ (p & _ & _) #Obs".
    iDestruct (tctx_val_elim with "p") as (vp Hp w d [-> Hw]) "[#⧖ [Hx #Hinv]]".
    iMod (ra_update VRA ⊤ γ x y with "Hinv Hx [Obs]") as "Hy"; [done| |].
    { iApply (proph_obs_impl with "Obs"). by intros π [? _]. }
    iApply wp_ghost_op. iIntros "!> !>". iExists -[(γ, y)].
    iSplitL; [iSplit; [by iApply (ra_val_own with "⧖ Hy Hinv")|done]|].
    iApply (proph_obs_impl with "Obs"). by intros π [_ ?].
  Qed.

  Lemma typed_ra_update_nondeterministic (self pbs pf : path)
      (tybs : type (funₛ 𝔄 Propₛ)) (tyf : type (funₛ 𝔄 𝔄)) E L I :
    typed_instr E L I +[self ◁ᵥ raty; pbs ◁ᵥ ghost_ty tybs; pf ◁ᵥ ghost_ty tyf]
      (RA_UpdateNonDet: self pbs pf) (λ v, +[v ◁ᵥ raty])
      (λ post '-[(γ, x); bs; f], λ mask π,
        vra_frame_preserving_update_nondeterministic VRA x bs f π ∧
        ∀ y, bs y → post -[(γ, y)] mask π).
  Proof.
    iIntros (tid post mask iκs [[γ x] [bs [f []]]]) "_ _ _ _ _ _ $ $ (p & _ & _ & _) #Obs".
    iDestruct (tctx_val_elim with "p") as (vp Hp w d [-> Hw]) "[#⧖ [Hx #Hinv]]".
    iMod (ra_update_nondeterministic VRA ⊤ γ x bs f with "Hinv Hx [Obs]") as (y) "[#Hin Hy]";
      [done| |].
    { iApply (proph_obs_impl with "Obs"). by intros π [? _]. }
    iApply wp_ghost_op. iIntros "!> !>". iExists -[(γ, y)].
    iSplitL; [iSplit; [by iApply (ra_val_own with "⧖ Hy Hinv")|done]|].
    iDestruct (proph_obs_and with "Obs Hin") as "Obs'".
    iApply (proph_obs_impl with "Obs'"). intros π' [[_ Hpost] Hy']. by apply Hpost.
  Qed.

  (** The ownership of a shared reference to an [ra_ty] at [κ]. *)
  Local Lemma ra_shr_guard tid κ l γ x d :
    (&shr{κ} raty).(ty_gho_own) (l, (γ, x)) (S d) (S d) tid -∗
    (@[κ] &&{↑NllftG; S d + 1}&&> own γ (◯ VraCar VRA x) ∗ ra_inv VRA γ).
  Proof.
    iIntros "(_ & _ & _ & #Shr)". iDestruct (ty_shr_default_to_guard raty with "Shr") as "#G";
      [done|].
    iApply (lguards_weaken_later with "G"). lia.
  Qed.

  (** Opening the guard of a shared reference, to get the invariant. *)
  Local Lemma ra_shr_inv L κ γ x n G :
    ↑NllftG ⊆ G →
    llctx_interp L -∗ (llctx_interp L &&{↑NllftG}&&> @[κ]) -∗
    (@[κ] &&{↑NllftG; n}&&> own γ (◯ VraCar VRA x) ∗ ra_inv VRA γ) -∗ £n ={G}=∗
      llctx_interp L ∗ ra_inv VRA γ.
  Proof.
    iIntros (?) "L #Alv #Shr £". iDestruct (guards_transitive_right with "Alv Shr") as "G1".
    iMod (guards_extract_persistent_later _ _ (ra_inv VRA γ) with "G1 L []") as "Upd";
      [done| |].
    { iIntros "[_ $]". }
    iMod (lc_fupd_elim_laterN with "£ Upd") as ">[$ $]". done.
  Qed.

  Lemma typed_ra_validate κ (self : path) E L I :
    lctx_lft_alive E L κ →
    typed_instr E L I +[self ◁ᵥ &shr{κ} raty] (RA_Validate: self) (λ _, +[])
      (λ post '-[(_, (γ, x))], λ mask π, (vra_valid VRA x π → post -[] mask π)).
  Proof.
    iIntros (Alv tid post mask iκs [[l [γ x]] []]) "#LFT #LCNT #TIME _ _ #E L $ [p _] #Obs".
    iDestruct (tctx_val_elim with "p") as (vp Hp w d [-> Hw]) "[#⧖ #Own]".
    destruct d as [|d]; [done|]. iDestruct (ra_shr_guard with "Own") as "#Shr".
    iDestruct (Alv with "LCNT L E") as "#Alv".
    iApply wp_fupd. rewrite /GhostOp.
    iApply (wp_persistent_time_receipt with "TIME ⧖"); [done|]. iIntros "£ _".
    iDestruct (lc_weaken ((S d + 1) + (S d + 1)) with "£") as "[£ £']";
      [rewrite /advance_credits; lia|].
    iDestruct (guards_transitive_right with "Alv Shr") as "G1".
    iAssert (|={⊤ ∖ ↑advN}=> llctx_interp L ∗ ⟨π, vra_valid VRA x π⟩)%I
      with "[L £ £']" as ">[$ #Hvalid]".
    { iMod (ra_shr_inv with "L Alv Shr £") as "[L #Hinv]"; [solve_ndisj|].
      iDestruct (guards_weaken_rhs_sep_l with "G1") as "G1'".
      iMod (ra_validate_guarded VRA _ (↑NllftG) _ _ γ x with "Hinv G1' £' L")
        as "[#Hvalid $]"; [apply raN_sub_NllftG|solve_ndisj|]. by iModIntro. }
    wp_seq. wp_seq.
    eapply (tac_wp_pure []); [apply (pure_mk_tuple [])|done|tc_solve|simpl; iApply wp_value].
    iModIntro. iExists -[]. iSplit; [done|].
    iCombine "Obs Hvalid" as "Obs'". iApply (proph_obs_impl with "Obs'").
    intros π [Hpost ?]. by apply Hpost.
  Qed.

  Lemma typed_ra_join_shared_to_target κ (p1 p2 p : path) (ty : type 𝔄) E L I :
    lctx_lft_alive E L κ →
    typed_instr E L I
      +[p1 ◁ᵥ &shr{κ} raty; p2 ◁ᵥ &shr{κ} raty; p ◁ᵥ ghost_ty ty]
      (GhostRet [p1]) (λ v, +[v ◁ᵥ &shr{κ} raty])
      (λ post '-[(l1, (γ1, x1)); (_, (γ2, x2)); y], λ mask π,
        γ1 = γ2 ∧ vra_conjunct_shared VRA x1 x2 y π ∧ post -[(l1, (γ1, y))] mask π).
  Proof.
    iIntros (Alv tid post mask iκs [[l1 [γ1 x1]] [[l2 [γ2 x2]] [y []]]])
      "#LFT #LCNT #TIME #PROPH _ #E L $ (p1 & p2 & _ & _) #Obs".
    iMod (proph_obs_sat with "PROPH Obs") as "(% & <- & _)"; [done|].
    iAssert ⟨π, vra_conjunct_shared VRA x1 x2 y π⟩%I as "#Hcs".
    { iApply (proph_obs_impl with "Obs"). by intros π (_ & ? & _). }
    iDestruct (tctx_val_elim with "p1") as (vp1 Hp1 w1 d1 [-> Hw1]) "[#⧖1 #Own1]". inv_ptr_val Hw1.
    iDestruct (tctx_val_elim with "p2") as (vp2 Hp2 w2 d2 [-> Hw2]) "[#⧖2 #Own2]".
    destruct d1 as [|d1]; [done|]. destruct d2 as [|d2]; [done|].
    iDestruct (ra_shr_guard with "Own1") as "#Shr1".
    iDestruct (ra_shr_guard with "Own2") as "#Shr2".
    iDestruct (Alv with "LCNT L E") as "#Alv".
    set D := d1 `max` d2.
    iAssert (⧖(S D))%I as "#⧖D".
    { rewrite /D Nat.succ_max_distr persistent_time_receipt_sep. by iFrame "⧖1 ⧖2". }
    iApply wp_fupd.
    iApply (wp_persistent_time_receipt with "TIME ⧖D"); [done|]. iIntros "£ _".
    iDestruct (lc_weaken (S D + 1) with "£") as "£"; [rewrite /advance_credits; lia|].
    iDestruct (lguards_weaken_later _ _ _ _ (S D + 1) with "Shr1") as "Shr1'"; [lia|].
    iDestruct (lguards_weaken_later _ _ _ _ (S D + 1) with "Shr2") as "Shr2'"; [lia|].
    iMod (ra_shr_inv with "L Alv Shr1' £") as "[L #Hinv]"; [solve_ndisj|].
    (* The fragments, together with the authoritative element, imply [◯ y], unless the
       prophecy observations are contradictory. *)
    have Hand : ∀ Q1 Q2 : iProp Σ,
      (own γ1 (◯ VraCar VRA x1) ∗ Q1) ∧ (own γ1 (◯ VraCar VRA x2) ∗ Q2) ∧
        (ra_body VRA γ1 ∗ ⟨π, vra_conjunct_shared VRA x1 x2 y π⟩)
      ⊢ own γ1 (◯ VraCar VRA y) ∨ ⟨π, False⟩.
    { intros Q1 Q2. rewrite /ra_body bi.sep_exist_r !bi.and_exist_l.
      iIntros "H". iDestruct "H" as (t) "H".
      iDestruct (keep_pers _ ⟨π, vra_conjunct_shared VRA x1 x2 y π⟩ with "H") as "[#Hcs' H]".
      { iIntros "[_ [_ [_ $]]]". }
      iDestruct (keep_pers _ ⟨π, vra_valid VRA t π⟩ with "H") as "[#Hv H]".
      { iIntros "[_ [_ [[_ $] _]]]". }
      iAssert (∃ z, own γ1 z ∗ ⌜◯ VraCar VRA x1 ≼ z ∧ ◯ VraCar VRA x2 ≼ z ∧
        ● VraCar VRA t ≼ z⌝)%I with "[H]" as (z) "[Hz %Hinc]".
      { iAssert (own γ1 (◯ VraCar VRA x1) ∧
          (own γ1 (◯ VraCar VRA x2) ∧ own γ1 (● VraCar VRA t)))%I with "[H]" as "H".
        { iSplit; [iDestruct "H" as "[[$ _] _]"|].
          iSplit; [iDestruct "H" as "[_ [[$ _] _]]"|iDestruct "H" as "[_ [_ [[$ _] _]]]"]. }
        iAssert (own γ1 (◯ VraCar VRA x1) ∧ ∃ z2, own γ1 z2 ∗
          ⌜◯ VraCar VRA x2 ≼ z2 ∧ ● VraCar VRA t ≼ z2⌝)%I with "[H]" as "H".
        { iSplit; [iDestruct "H" as "[$ _]"|].
          iDestruct "H" as "[_ H]". by iApply and_own_discrete_ucmra. }
        rewrite bi.and_exist_l. iDestruct "H" as (z2) "H".
        iDestruct (keep_pers _ ⌜◯ VraCar VRA x2 ≼ z2 ∧ ● VraCar VRA t ≼ z2⌝ with "H")
          as "[%Hz2 H]".
        { iIntros "[_ [_ $]]". }
        iAssert (own γ1 (◯ VraCar VRA x1) ∧ own γ1 z2)%I with "[H]" as "H".
        { iSplit; [iDestruct "H" as "[$ _]"|iDestruct "H" as "[_ [$ _]]"]. }
        iDestruct (and_own_discrete_ucmra with "H") as (z) "[Hz %Hz]".
        iExists z. iFrame "Hz". iPureIntro. destruct Hz2, Hz.
        split; [done|]. split; by etrans. }
      iDestruct (own_valid with "Hz") as %Hval.
      destruct (view_frag_included_frag z) as ([b] & Hf & Hle).
      destruct Hinc as (H1 & H2 & Ht).
      have Hbt : VraCar VRA b ≼ VraCar VRA t by apply (auth_frag_incl _ _ _ Ht Hle Hval).
      destruct (classic (vra_incl VRA y b)) as [Hyb|Hnyb].
      - iLeft. iApply (own_mono with "Hz"). etrans; last exact Hle.
        apply auth_frag_mono, vra_car_included, Hyb.
      - iRight. iDestruct (proph_obs_and with "Hcs' Hv") as "O".
        iApply (proph_obs_impl with "O"). intros π [Hcs Hv'].
        apply Hnyb, Hcs.
        + apply vra_car_included in Hbt as [c <-]. by eapply vra_closed_under_incl.
        + apply vra_car_included, Hf, H1.
        + apply vra_car_included, Hf, H2. }
    have ? := raN_sub_NllftG. have ? := prophN_sub_NllftG.
    iAssert (@[κ] &&{↑NllftG}&&> (ra_body VRA γ1 ∗ ⟨π, vra_conjunct_shared VRA x1 x2 y π⟩))%I
      as "#Gb".
    { iDestruct (guards_weaken_mask _ (↑NllftG) with "Hinv") as "Hinv'"; first done.
      iDestruct (guards_transitive with "[] Hinv'") as "Gb0"; first iApply guards_true.
      iDestruct (guards_remove_later_rhs with "Gb0") as "Gb1".
      by iApply (guards_include_pers with "Hcs Gb1"). }
    iDestruct (proph_obs_false_guard (λ _, False) (λ _ H, H) with "PROPH") as "Gf0".
    iDestruct (guards_weaken_mask _ (↑NllftG) with "Gf0") as "#Gf"; first done.
    iPoseProof (lguards_weaken_later _ _ _ 0 (S D + 1) with "Gb") as "Gb'"; first lia.
    iDestruct (guards_and3_point_or_false _ _ _ _ (own γ1 (◯ VraCar VRA y)) ⟨π, False⟩
      (↑NllftG) _ 0 with "Shr1' Shr2' Gb' Gf") as "Shr3"; [apply point_prop_own|apply Hand|].
    rewrite Nat.add_0_r.
    iPoseProof (guards_include_pers (ra_inv VRA γ1) with "Hinv Shr3") as "Shr4".
    iFrame "L". wp_bind p1. iApply (wp_wand with "[]"); [by iApply wp_eval_path|].
    iIntros (? ->). wp_rec. iModIntro.
    iExists -[(l1, (γ1, y))]. iSplitL.
    - iSplit; [|done]. iApply (ra_shr_own with "⧖D Shr4"). by eapply ptr_valid_range_valid.
    - iApply (proph_obs_impl with "Obs"). by intros π (_ & _ & ?).
  Qed.

  Lemma typed_ra_weaken κ (p1 p2 : path) (ty : type 𝔄) E L I :
    lctx_lft_alive E L κ →
    typed_instr E L I +[p1 ◁ᵥ &shr{κ} raty; p2 ◁ᵥ ghost_ty ty]
      (GhostRet [p1]) (λ v, +[v ◁ᵥ &shr{κ} raty])
      (λ post '-[(l, (γ, x)); y], λ mask π, vra_incl VRA y x ∧ post -[(l, (γ, y))] mask π).
  Proof.
    iIntros (Alv tid post mask iκs [[l [γ x]] [y []]])
      "#LFT #LCNT #TIME #PROPH _ #E L $ (p1 & _ & _) #Obs".
    iMod (proph_obs_sat with "PROPH Obs") as "(% & %Hincl & _)"; [done|].
    iDestruct (tctx_val_elim with "p1") as (vp1 Hp1 w1 d1 [-> Hw1]) "[#⧖1 #Own1]". inv_ptr_val Hw1.
    destruct d1 as [|d1]; [done|].
    iDestruct (ra_shr_guard with "Own1") as "#Shr".
    iDestruct (Alv with "LCNT L E") as "#Alv".
    iApply wp_fupd.
    iApply (wp_persistent_time_receipt with "TIME ⧖1"); [done|]. iIntros "£ _".
    iDestruct (lc_weaken (S d1 + 1) with "£") as "£"; [rewrite /advance_credits; lia|].
    iMod (ra_shr_inv with "L Alv Shr £") as "[L #Hinv]"; [solve_ndisj|].
    iPoseProof (@guards_and_own _ _ _ _ _ _ (authUR (vra_carUR VRA)) _ γ (◯ VraCar VRA y)
      with "Shr Shr") as "Shr'".
    { iIntros "[[H _] _]". iApply (own_mono with "H").
      by apply auth_frag_mono, vra_car_included. }
    iPoseProof (guards_include_pers (ra_inv VRA γ) with "Hinv Shr'") as "Shr''".
    iFrame "L". wp_bind p1. iApply (wp_wand with "[]"); [by iApply wp_eval_path|].
    iIntros (? ->). wp_rec. iModIntro.
    iExists -[(l, (γ, y))]. iSplitL.
    - iSplit; [|done]. iApply (ra_shr_own with "⧖1 Shr''"). by eapply ptr_valid_range_valid.
    - iApply (proph_obs_impl with "Obs"). by intros π [_ ?].
  Qed.

  Lemma typed_ra_update_with_shr κ (self other new_value : path) (ty : type 𝔄) E L I :
    lctx_lft_alive E L κ →
    typed_instr E L I
      +[self ◁ᵥ raty; other ◁ᵥ &shr{κ} raty; new_value ◁ᵥ ghost_ty ty]
      (RA_UpdateWithShr: self other new_value) (λ out, +[out ◁ᵥ raty])
      (λ post '-[(γ1, x); (_, (γ2, y)); z], λ mask π, γ1 = γ2 ∧
        vra_frame_preserving_update VRA (vra_op VRA x y) (vra_op VRA z y) π ∧
        post -[(γ1, z)] mask π).
  Proof.
    iIntros (Alv tid post mask iκs [[γ1 x] [[l [γ2 y]] [z []]]])
      "#LFT #LCNT #TIME #PROPH _ #E L $ (p1 & p2 & _ & _) #Obs".
    iMod (proph_obs_sat with "PROPH Obs") as "(% & <- & _)"; [done|].
    iDestruct (tctx_val_elim with "p1") as (vp1 Hp1 w1 d1 [-> Hw1]) "[#⧖1 [Hx _]]".
    iDestruct (tctx_val_elim with "p2") as (vp2 Hp2 w2 d2 [-> Hw2]) "[#⧖2 #Own2]".
    destruct d2 as [|d2]; [done|].
    iDestruct (ra_shr_guard with "Own2") as "#Shr".
    iDestruct (Alv with "LCNT L E") as "#Alv".
    iApply wp_fupd. rewrite /GhostOp.
    iApply (wp_persistent_time_receipt with "TIME ⧖2"); [done|]. iIntros "£ _".
    iDestruct (lc_weaken ((S d2 + 1) + (S d2 + 1)) with "£") as "[£ £']";
      [rewrite /advance_credits; lia|].
    iDestruct (guards_transitive_right with "Alv Shr") as "G1".
    iAssert (|={⊤ ∖ ↑advN}=> llctx_interp L ∗ own γ1 (◯ VraCar VRA z) ∗ ra_inv VRA γ1)%I
      with "[L £ £' Hx]" as ">($ & Hz & #Hinv)".
    { iMod (ra_shr_inv with "L Alv Shr £") as "[L #Hinv]"; [solve_ndisj|].
      iDestruct (guards_weaken_rhs_sep_l with "G1") as "G1'".
      iMod (ra_updateP_guarded VRA _ (↑NllftG) _ _ γ1 x y (λ _ w, w = z)
        with "Hinv G1' £' Hx [Obs] L") as (c w) "(-> & _ & Hz & $)".
      { apply raN_sub_NllftG. } { solve_ndisj. } { eauto. }
      { iApply (proph_obs_impl with "Obs"). intros π (_ & Hfpu & _) c w ->. apply Hfpu. }
      by iFrame "Hz Hinv". }
    wp_seq. wp_seq.
    eapply (tac_wp_pure []); [apply (pure_mk_tuple [])|done|tc_solve|simpl; iApply wp_value].
    iModIntro. iExists -[(γ1, z)]. iSplitL.
    - iSplit; [|done]. by iApply (ra_val_own with "⧖1 Hz Hinv").
    - iApply (proph_obs_impl with "Obs"). by intros π (_ & _ & ?).
  Qed.

  Lemma typed_ra_update_with_shr_non_det κ (self other new_values pf : path)
      (tyzs : type (funₛ 𝔄 Propₛ)) (tyf : type (funₛ 𝔄 𝔄)) E L I :
    lctx_lft_alive E L κ →
    typed_instr E L I
      +[self ◁ᵥ raty; other ◁ᵥ &shr{κ} raty; new_values ◁ᵥ ghost_ty tyzs; pf ◁ᵥ ghost_ty tyf]
      (RA_UpdateWithShrNonDet: self other new_values pf) (λ out, +[out ◁ᵥ raty])
      (λ post '-[(γ1, x); (_, (γ2, y)); zs; f], λ mask π, γ1 = γ2 ∧
        vra_frame_preserving_update_nondeterministic VRA (vra_op VRA x y)
          (λ w, ∃ z, zs z ∧ w = vra_op VRA z y) f π ∧
        ∀ z, zs z → post -[(γ1, z)] mask π).
  Proof.
    iIntros (Alv tid post mask iκs [[γ1 x] [[l [γ2 y]] [zs [f []]]]])
      "#LFT #LCNT #TIME #PROPH _ #E L $ (p1 & p2 & _ & _ & _) #Obs".
    iMod (proph_obs_sat with "PROPH Obs") as "(% & <- & _)"; [done|].
    iDestruct (tctx_val_elim with "p1") as (vp1 Hp1 w1 d1 [-> Hw1]) "[#⧖1 [Hx _]]".
    iDestruct (tctx_val_elim with "p2") as (vp2 Hp2 w2 d2 [-> Hw2]) "[#⧖2 #Own2]".
    destruct d2 as [|d2]; [done|].
    iDestruct (ra_shr_guard with "Own2") as "#Shr".
    iDestruct (Alv with "LCNT L E") as "#Alv".
    iApply wp_fupd. rewrite /GhostOp.
    iApply (wp_persistent_time_receipt with "TIME ⧖2"); [done|]. iIntros "£ _".
    iDestruct (lc_weaken ((S d2 + 1) + (S d2 + 1)) with "£") as "[£ £']";
      [rewrite /advance_credits; lia|].
    iDestruct (guards_transitive_right with "Alv Shr") as "G1".
    iAssert (|={⊤ ∖ ↑advN}=> llctx_interp L ∗ ∃ z, ⟨π, zs z⟩ ∗
        own γ1 (◯ VraCar VRA z) ∗ ra_inv VRA γ1)%I
      with "[L £ £' Hx]" as ">($ & %z & #Hzs & Hz & #Hinv)".
    { iMod (ra_shr_inv with "L Alv Shr £") as "[L #Hinv]"; [solve_ndisj|].
      iDestruct (guards_weaken_rhs_sep_l with "G1") as "G1'".
      (* The new value [f c] is known to be of the form [z ⋅ y] only under the prophecy
         observation. So we choose [z] classically, and only learn [zs z] under the
         observation. *)
      set R := λ c z, (∃ z', zs z' ∧ f c = vra_op VRA z' y) → zs z ∧ f c = vra_op VRA z y.
      iMod (ra_updateP_guarded VRA _ (↑NllftG) _ _ γ1 x y R
        with "Hinv G1' £' Hx [Obs] L") as (c z) "(%Hz & #Hv & Hz & $)".
      { apply raN_sub_NllftG. } { solve_ndisj. }
      { intros c. destruct (classic (∃ z', zs z' ∧ f c = vra_op VRA z' y)) as [[z Hz]|Hn].
        - exists z. by intros _.
        - exists (vra_unit VRA). intros Hex. by destruct Hn. }
      { iApply (proph_obs_impl with "Obs"). intros π (_ & Hupd & _) c' w' Hz Hv.
        destruct (Hupd c' Hv) as [Hb Hv']. destruct (Hz Hb) as [_ Heq].
        by rewrite -Heq. }
      iModIntro. iExists z. iFrame "Hz Hinv".
      iDestruct (proph_obs_and with "Obs Hv") as "O".
      iApply (proph_obs_impl with "O"). intros π [(_ & Hupd & _) Hv'].
      destruct (Hupd c Hv') as [Hb _]. by destruct (Hz Hb). }
    wp_seq. wp_seq.
    eapply (tac_wp_pure []); [apply (pure_mk_tuple [])|done|tc_solve|simpl; iApply wp_value].
    iModIntro. iExists -[(γ1, z)]. iSplitL.
    - iSplit; [|done]. by iApply (ra_val_own with "⧖1 Hz Hinv").
    - iDestruct (proph_obs_and with "Obs Hzs") as "O".
      iApply (proph_obs_impl with "O"). intros π' [(_ & _ & Hpost) Hz']. by apply Hpost.
  Qed.
End RA_bytes.
