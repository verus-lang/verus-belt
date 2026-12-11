(** * Storage protocols with guarded mutable borrows (the [gsp] library)

A [VerusSP] protocol instance whose stored components can be lent _mutably_ (see
[design_docs/sp-guarded-mutable-borrows.md], §5–§9). Besides the elements owned ∗-wise
([gsp_own γ p], the analog of [sp_own]), the library state has
- _registered shares_ [Sh : gmap positive gsp_shrec]: an element [p] shared until the
  lifetime [α] ends, held as the exclusive fragment [gsp_reg γ i p α] (in the borrow of the
  sharer); a share is _closing_ while it is being unregistered;
- _lend records_ [L : gmap K gsp_lrec]: the ongoing mutable borrows of stored components;
  the record of a lend at key [k] holds the lender's element [lr_pm], the value [lr_v] of
  the component at the start of the lend, the lender's element after a write
  ([lr_upd v']), the registered share it depends on ([lr_sh]), the lifetime [lr_κ] of the
  borrow, and its phase: lent out ([GspOut]), or pending in a claim invariant after a lazy
  lend ([GspPend]);
- the components physically present [t], disjoint from the lent keys.

The relation of the protocol is asked of the composite
[free ⋅ Π Sh ⋅ Π L] ([gsp_total]) and of the store [t ∪ (lr_v <$> L)] ([gsp_virt]), in
which the lent keys appear at their values at the start of the lend; with each record, the
invariant keeps the observation of its lending law ([vsp_lends], [typing/gsp_laws.v]).
Since every exchange is done by an element [p1 ≼ free], its frame contains every share
and every lender's element, so the lent components are untouched (frame stability); guards
of a lent component are refuted by LND-excl; LND-write is applied when the lend ends.

Model.
- One ghost name [γ], of the product camera [gspUR] (the authority of the protocol monoid
  for [free], authorities of maps of exclusive records for [Sh] and [L], and the settle
  lock). It is also the name of the main invariant ([ownI γ (gsp_inv_body γ g)]), with
  [γ ∈ ↑NllftUsr2]: back-maps (mask [↑NllftUsr ∪ ↑NllftUsr2]) can open it, and the guards
  it produces are at a mask inside [↑NllftG].
- A second invariant [gsp_oinv] in [gspON ⊆ NllftUsr] holds, per record, the tokens that
  must be kept outside the mask [↑NllftG ∪ ↑NllftO] of [llftl_special_open_guard]: for a
  lent-out record its special token [special_open lr_κ] (which refutes the record once
  [lr_κ] is dead), and for a pending record its claim invariant. Each copy of the
  invariant holds half of the authority of [L].
- An instance has a _settle mask_ [EB] (the mask of the settle laws of its lazy lends) and
  a namespace [NL] for its settle lock and claim invariants, with [EB ## ↑NL] and
  [↑NL ## ↑Nllft]; settling a pending lend forces its payload with [EB] while holding the
  lock (re-entrancy is excluded by the masks). *)

From iris.algebra Require Import auth gmap excl.
From iris.proofmode Require Import tactics.
From iris.base_logic.lib Require Import invariants.
From iris.algebra Require Import big_op.
Require Import guarding.guard.
Require Import guarding.own_and.
Require Import guarding.own_and_own_sep.
Require Import guarding.factoring_props.
Require Import guarding.internal.wsat_util.
Require Import guarding.internal.auth_frag_util.
From lrust.prophecy Require Import prophecy.
From lrust.lifetime Require Import lifetime_full.
From lrust.typing Require Import ra.
From lrust.typing Require Export proph_protocol gsp_laws.
From Coq.Logic Require Import Classical_Prop.
From iris.prelude Require Import options.

(** The namespace of the second invariant of the instances. *)
Definition gspON : namespace := NllftUsr .@ "gsp".

(** ** Records *)

(** The phase of a lend record: lent out (the lend is lazy if [lz]), or pending, with the
    claim token [γc] of the lender and the pending token [γx] of the claim invariant. *)
Inductive gsp_phase := GspOut (lz : bool) | GspPend (γc γx : gname).

Record gsp_lrec (V P : Type) := GspLRec {
  lr_pm : P; lr_v : V; lr_upd : V → P; lr_sh : option positive;
  lr_κ : lft; lr_α : lft; lr_id : gname; lr_ph : gsp_phase }.
Global Arguments GspLRec {V P} _ _ _ _ _ _ _ _.
Global Arguments lr_pm {V P} _. Global Arguments lr_v {V P} _.
Global Arguments lr_upd {V P} _ _. Global Arguments lr_sh {V P} _.
Global Arguments lr_κ {V P} _. Global Arguments lr_α {V P} _.
Global Arguments lr_id {V P} _. Global Arguments lr_ph {V P} _.

Definition lr_set_ph {V P} (r : gsp_lrec V P) (ph : gsp_phase) : gsp_lrec V P :=
  GspLRec r.(lr_pm) r.(lr_v) r.(lr_upd) r.(lr_sh) r.(lr_κ) r.(lr_α) r.(lr_id) ph.

(** A registered share: the element [sh_p], shared until [sh_α] ends; while it is being
    unregistered ([sh_cl = Some Li]), the records on it are among [Li] (by key, with their
    ids). *)
Record gsp_shrec (K P : Type) `{Countable K} := GspShRec {
  sh_p : P; sh_α : lft; sh_cl : option (gmap K gname) }.
Global Arguments GspShRec {K P _ _} _ _ _.
Global Arguments sh_p {K P _ _} _. Global Arguments sh_α {K P _ _} _.
Global Arguments sh_cl {K P _ _} _.

Record gsp_state (K V P : Type) `{Countable K} := GspState {
  st_free : P; st_sh : gmap positive (gsp_shrec K P);
  st_L : gmap K (gsp_lrec V P); st_t : gmap K V }.
Global Arguments GspState {K V P _ _} _ _ _ _.
Global Arguments st_free {K V P _ _} _. Global Arguments st_sh {K V P _ _} _.
Global Arguments st_L {K V P _ _} _. Global Arguments st_t {K V P _ _} _.

(** ** The pure state *)

Section vsp_ac.
  Context {K V P : Type} `{Countable K} `{!VerusSP K V P}.
  (** AC reasoning for [vsp_op]: both sides are flattened to lists of atoms. *)
  Definition vsp_list (l : list P) : P := foldr vsp_op vsp_unit l.
  Lemma vsp_list_app l1 l2 : vsp_list (l1 ++ l2) = vsp_op (vsp_list l1) (vsp_list l2).
  Proof.
    induction l1 as [|x l1 IH]; simpl; [by rewrite vsp_unit_op|].
    by rewrite IH vsp_associative.
  Qed.
  Lemma vsp_list_singleton x : vsp_list [x] = x.
  Proof. apply vsp_op_unit. Qed.
  Lemma vsp_list_nil : vsp_list [] = vsp_unit.
  Proof. done. Qed.
  Lemma vsp_list_perm l1 l2 : l1 ≡ₚ l2 → vsp_list l1 = vsp_list l2.
  Proof.
    induction 1 as [|x l1 l2 _ IH|x y l|]; simpl; [done|by rewrite IH| |congruence].
    by rewrite !vsp_associative (vsp_commutative y x).
  Qed.

End vsp_ac.

Ltac vsp_reify t :=
  lazymatch t with
  | vsp_op ?a ?b => let la := vsp_reify a in let lb := vsp_reify b in constr:(la ++ lb)
  | vsp_unit => let T := type of t in constr:(@nil T)
  | ?x => constr:([x])
  end.

Ltac vsp_ac :=
  lazymatch goal with
  | |- ?A = ?B =>
    let la := vsp_reify A in let lb := vsp_reify B in
    transitivity (vsp_list la);
    [rewrite ?vsp_list_app ?vsp_list_singleton ?vsp_list_nil; reflexivity|];
    transitivity (vsp_list lb);
    [apply vsp_list_perm; solve_Permutation|];
    rewrite ?vsp_list_app ?vsp_list_singleton ?vsp_list_nil; reflexivity
  end.

Section gsp_pure.
  Context {K V P : Type} `{Countable K} `{!VerusSP K V P}.
  Implicit Types (p q : P) (t b : gmap K V) (π : proph_asn).
  Local Notation lrec := (gsp_lrec V P).
  Local Notation shrec := (gsp_shrec K P).
  Local Notation state := (gsp_state K V P).
  Implicit Types (σ : state) (r : lrec) (s : shrec).

  Local Instance vsp_op_ne : NonExpansive2 (vsp_op (P:=P) : leibnizO P → leibnizO P → leibnizO P).
  Proof. intros n x x' Hx y y' Hy. by rewrite Hx Hy. Qed.

  Local Instance vsp_op_assoc : Assoc (≡@{leibnizO P}) vsp_op.
  Proof. intros x y z. by rewrite /= vsp_associative. Qed.
  Local Instance vsp_op_comm : Comm (≡@{leibnizO P}) vsp_op.
  Proof. intros x y. by rewrite /= vsp_commutative. Qed.
  Local Instance vsp_op_left_id : LeftId (≡@{leibnizO P}) vsp_unit vsp_op.
  Proof. intros x. by rewrite /= vsp_unit_op. Qed.
  Local Instance vsp_monoid : Monoid (M:=leibnizO P) vsp_op := {| monoid_unit := vsp_unit |}.

  (** The composite of the elements of a map. *)
  Definition vsp_bigM {A X} `{Countable A} (f : X → P) (m : gmap A X) : P :=
    big_opM (M:=leibnizO P) vsp_op (λ _ x, f x) m.

  Lemma vsp_bigM_empty {A X} `{Countable A} (f : X → P) : vsp_bigM f (∅ : gmap A X) = vsp_unit.
  Proof. by rewrite /vsp_bigM big_opM_empty. Qed.

  Lemma vsp_bigM_insert {A X} `{Countable A} (f : X → P) (m : gmap A X) i x :
    m !! i = None → vsp_bigM f (<[i := x]> m) = vsp_op (f x) (vsp_bigM f m).
  Proof. intros Hi. rewrite /vsp_bigM. by rewrite big_opM_insert. Qed.

  Lemma vsp_bigM_delete {A X} `{Countable A} (f : X → P) (m : gmap A X) i x :
    m !! i = Some x → vsp_bigM f m = vsp_op (f x) (vsp_bigM f (delete i m)).
  Proof. intros Hi. rewrite /vsp_bigM. by rewrite (big_opM_delete _ _ i x). Qed.

  Lemma vsp_bigM_ext {A X} `{Countable A} (f : X → P) (m : gmap A X) i x y :
    m !! i = Some x → f x = f y → vsp_bigM f (<[i := y]> m) = vsp_bigM f m.
  Proof.
    intros Hi Hf. rewrite -(insert_delete m i x) // insert_insert.
    rewrite !vsp_bigM_insert ?lookup_delete //. by rewrite Hf.
  Qed.

  Definition gsp_total σ : P :=
    vsp_op (vsp_op σ.(st_free) (vsp_bigM sh_p σ.(st_sh))) (vsp_bigM lr_pm σ.(st_L)).
  Definition gsp_virt σ : gmap K V := σ.(st_t) ∪ (lr_v <$> σ.(st_L)).

  (** The share element of a record. *)
  Definition gsp_shel (Sh : gmap positive shrec) r : P :=
    match r.(lr_sh) with Some i => from_option sh_p vsp_unit (Sh !! i) | None => vsp_unit end.

  Definition gsp_ok σ π : Prop :=
    vsp_rel (gsp_total σ) (gsp_virt σ) π ∧
    ∀ k r, σ.(st_L) !! k = Some r →
      vsp_lends (gsp_shel σ.(st_sh) r) r.(lr_pm) k r.(lr_v) r.(lr_upd) π.

  Definition gsp_wf σ : Prop :=
    dom σ.(st_t) ## dom σ.(st_L) ∧
    (∀ k r i, σ.(st_L) !! k = Some r → r.(lr_sh) = Some i → is_Some (σ.(st_sh) !! i)) ∧
    (∀ i s Li, σ.(st_sh) !! i = Some s → s.(sh_cl) = Some Li →
       ∀ k r, σ.(st_L) !! k = Some r → r.(lr_sh) = Some i → Li !! k = Some r.(lr_id)).

  (** [p] is a part of the composite that is disjoint from every lender's element. *)
  Definition gsp_sep σ p : Prop :=
    (∃ q, gsp_total σ = vsp_op p q) ∧
    ∀ k r, σ.(st_L) !! k = Some r → ∃ q, gsp_total σ = vsp_op (vsp_op p r.(lr_pm)) q.

  Lemma gsp_sep_free σ p c : σ.(st_free) = vsp_op p c → gsp_sep σ p.
  Proof.
    rewrite /gsp_sep /gsp_total => ->. split.
    - exists (vsp_op c (vsp_op (vsp_bigM sh_p σ.(st_sh)) (vsp_bigM lr_pm σ.(st_L)))). vsp_ac.
    - intros k r Hk. rewrite (vsp_bigM_delete _ _ k r) //.
      exists (vsp_op (vsp_op c (vsp_bigM sh_p σ.(st_sh))) (vsp_bigM lr_pm (delete k σ.(st_L)))).
      vsp_ac.
  Qed.

  Lemma gsp_sep_sh σ i s : σ.(st_sh) !! i = Some s → gsp_sep σ s.(sh_p).
  Proof.
    rewrite /gsp_sep /gsp_total => Hi. rewrite (vsp_bigM_delete _ σ.(st_sh) i s) //. split.
    - exists (vsp_op (vsp_op σ.(st_free) (vsp_bigM sh_p (delete i σ.(st_sh)))) (vsp_bigM lr_pm σ.(st_L))).
      vsp_ac.
    - intros k r Hk. rewrite (vsp_bigM_delete _ σ.(st_L) k r) //.
      exists (vsp_op (vsp_op σ.(st_free) (vsp_bigM sh_p (delete i σ.(st_sh))))
        (vsp_bigM lr_pm (delete k σ.(st_L)))). vsp_ac.
  Qed.

  Lemma gsp_sep_sh_free σ i s p c :
    σ.(st_sh) !! i = Some s → σ.(st_free) = vsp_op p c → gsp_sep σ (vsp_op s.(sh_p) p).
  Proof.
    rewrite /gsp_sep /gsp_total => Hi ->. rewrite (vsp_bigM_delete _ σ.(st_sh) i s) //. split.
    - exists (vsp_op (vsp_op c (vsp_bigM sh_p (delete i σ.(st_sh)))) (vsp_bigM lr_pm σ.(st_L))).
      vsp_ac.
    - intros k r Hk. rewrite (vsp_bigM_delete _ σ.(st_L) k r) //.
      exists (vsp_op (vsp_op c (vsp_bigM sh_p (delete i σ.(st_sh))))
        (vsp_bigM lr_pm (delete k σ.(st_L)))). vsp_ac.
  Qed.

  Definition gsp_rest σ : P := vsp_op (vsp_bigM sh_p σ.(st_sh)) (vsp_bigM lr_pm σ.(st_L)).

  (** Every record is in the composite of the shares and of the lenders' elements, with its
      share element and its lender's element. *)
  Lemma gsp_rest_rec σ k r :
    gsp_wf σ → σ.(st_L) !! k = Some r →
    ∃ q, gsp_rest σ = vsp_op (vsp_op (gsp_shel σ.(st_sh) r) r.(lr_pm)) q.
  Proof.
    intros (_ & Hsh & _) Hk. rewrite /gsp_rest /gsp_shel (vsp_bigM_delete _ σ.(st_L) k r) //.
    destruct (lr_sh r) as [i|] eqn:Hr.
    - destruct (Hsh k r i Hk Hr) as [s Hs]. rewrite Hs /=.
      rewrite (vsp_bigM_delete _ σ.(st_sh) i s) //.
      exists (vsp_op (vsp_bigM sh_p (delete i σ.(st_sh))) (vsp_bigM lr_pm (delete k σ.(st_L)))).
      vsp_ac.
    - exists (vsp_op (vsp_bigM sh_p σ.(st_sh)) (vsp_bigM lr_pm (delete k σ.(st_L)))). vsp_ac.
  Qed.

  Lemma gsp_rec_frame σ k r :
    gsp_wf σ → σ.(st_L) !! k = Some r →
    ∃ q, gsp_total σ = vsp_op (vsp_op (gsp_shel σ.(st_sh) r) r.(lr_pm)) q.
  Proof.
    intros Hwf Hk. destruct (gsp_rest_rec σ k r Hwf Hk) as [q Hq].
    exists (vsp_op σ.(st_free) q). rewrite /gsp_total.
    rewrite -vsp_associative. fold (gsp_rest σ). rewrite Hq. vsp_ac.
  Qed.

  Lemma gsp_virt_lookup_L σ k r : gsp_wf σ → σ.(st_L) !! k = Some r → gsp_virt σ !! k = Some r.(lr_v).
  Proof.
    intros (Hd & _) Hk. rewrite /gsp_virt lookup_union lookup_fmap Hk /=.
    have -> : σ.(st_t) !! k = None.
    { apply not_elem_of_dom. intros Hin. apply (Hd k); [done|]. by apply elem_of_dom. }
    done.
  Qed.

  Lemma gsp_virt_lookup_t σ k v : σ.(st_t) !! k = Some v → gsp_virt σ !! k = Some v.
  Proof. intros Hk. rewrite /gsp_virt lookup_union Hk. by destruct ((lr_v <$> st_L σ) !! k). Qed.

  (** Guards: the guarded map is physically present. *)
  Lemma gsp_guard_pure σ p b π :
    gsp_sep σ p → gsp_wf σ → gsp_ok σ π → vsp_guards p b π → b ⊆ σ.(st_t).
  Proof.
    intros [[q Hq] Hrec] Hwf [Hrel Hlends] Hg.
    have Hb : b ⊆ gsp_virt σ by apply (Hg q); rewrite -Hq.
    apply map_subseteq_spec=> k w Hbk.
    have Hv : gsp_virt σ !! k = Some w by eapply lookup_weaken.
    destruct (σ.(st_L) !! k) as [r|] eqn:HL.
    - exfalso. destruct (Hrec k r HL) as [q' Hq'].
      have Hw : r.(lr_v) = w by rewrite (gsp_virt_lookup_L σ k r) // in Hv; congruence.
      have Hgk : vsp_guards p {[k := w]} π.
      { intros q0 t0 Hr0. etrans; [|by eapply (Hg q0)]. by apply map_singleton_subseteq_l. }
      eapply (vsp_lends_excl _ _ _ _ _ p q' (gsp_virt σ) w π (Hlends k r HL) Hgk). by rewrite -Hq'.
    - rewrite /gsp_virt lookup_union lookup_fmap HL in Hv.
      by destruct (σ.(st_t) !! k).
  Qed.

  (** Exchanges. The moving element [x] (with [free = x ⋅ c]) becomes [y]; the law gives the
      new store [t2] seen by the relation; the physical store becomes [t2] without the lent
      entries. *)
  Lemma gsp_total_free σ x c :
    σ.(st_free) = vsp_op x c → gsp_total σ = vsp_op x (vsp_op c (gsp_rest σ)).
  Proof. rewrite /gsp_total /gsp_rest => ->. vsp_ac. Qed.

  Definition gsp_lentW σ : gmap K V := lr_v <$> σ.(st_L).

  Lemma gsp_lentW_lookup σ k w :
    gsp_lentW σ !! k = Some w ↔ ∃ r, σ.(st_L) !! k = Some r ∧ w = r.(lr_v).
  Proof. rewrite /gsp_lentW lookup_fmap. destruct (_ !! k); naive_solver. Qed.

  Lemma gsp_virt_difference σ : gsp_wf σ → gsp_virt σ ∖ gsp_lentW σ = σ.(st_t).
  Proof.
    intros (Hd & _). apply map_eq=> k. rewrite lookup_difference /gsp_virt lookup_union.
    rewrite /gsp_lentW lookup_fmap. destruct (σ.(st_L) !! k) as [r|] eqn:HL; simpl.
    - symmetry. apply not_elem_of_dom. intros Hin. apply (Hd k); [done|]. by apply elem_of_dom.
    - by destruct (σ.(st_t) !! k).
  Qed.

  Lemma gsp_exchange_pure σ x y c b1 b2 t2 π :
    σ.(st_free) = vsp_op x c → gsp_wf σ → gsp_ok σ π →
    vsp_rel (vsp_op y (vsp_op c (gsp_rest σ))) t2 π →
    gsp_virt σ ##ₘ b1 → t2 ##ₘ b2 → gsp_virt σ ∪ b1 = t2 ∪ b2 →
    gsp_ok (GspState (vsp_op y c) σ.(st_sh) σ.(st_L) (t2 ∖ gsp_lentW σ)) π ∧
    gsp_wf (GspState (vsp_op y c) σ.(st_sh) σ.(st_L) (t2 ∖ gsp_lentW σ)) ∧
    σ.(st_t) ##ₘ b1 ∧ t2 ∖ gsp_lentW σ ##ₘ b2 ∧ σ.(st_t) ∪ b1 = (t2 ∖ gsp_lentW σ) ∪ b2.
  Proof.
    intros Hfree Hwf [Hrel Hlends] Hrel2 Hd1 Hd2 Heq.
    have Htot := gsp_total_free σ x c Hfree. rewrite Htot in Hrel.
    (* every lent entry is untouched *)
    have Hent : ∀ k r, σ.(st_L) !! k = Some r →
        {[k := r.(lr_v)]} ⊆ t2 ∧ {[k := r.(lr_v)]} ##ₘ b1 ∧ {[k := r.(lr_v)]} ##ₘ b2.
    { intros k r Hk. destruct (gsp_rest_rec σ k r Hwf Hk) as [q Hq].
      have Hcr : vsp_op c (gsp_rest σ) =
          vsp_op (vsp_op (gsp_shel σ.(st_sh) r) r.(lr_pm)) (vsp_op c q).
      { rewrite Hq. vsp_ac. }
      rewrite Hcr in Hrel Hrel2.
      destruct (vsp_guards_exchange_difference _ {[k := r.(lr_v)]} _ x y b1 b2 _ t2 π
        (vsp_lends_guard _ _ _ _ _ _ (Hlends k r Hk)) Hrel Hrel2 Hd1 Hd2 Heq)
        as (_ & ? & ? & ? & _).
      done. }
    have HW2 : gsp_lentW σ ⊆ t2.
    { apply map_subseteq_spec=> k w /gsp_lentW_lookup [r [Hk ->]].
      destruct (Hent k r Hk) as [Hs _]. eapply lookup_weaken; [|done]. apply lookup_singleton. }
    have HW1 : gsp_lentW σ ⊆ gsp_virt σ.
    { apply map_subseteq_spec=> k w /gsp_lentW_lookup [r [Hk ->]]. by apply gsp_virt_lookup_L. }
    have HWb : ∀ b, (∀ k r, σ.(st_L) !! k = Some r → {[k := r.(lr_v)]} ##ₘ b) → gsp_lentW σ ##ₘ b.
    { intros b Hb. apply map_disjoint_spec=> k w u /gsp_lentW_lookup [r [Hk Hw]] Hbk. subst w.
      have := Hb k r Hk. rewrite map_disjoint_singleton_l Hbk. done. }
    destruct (map_exchange_difference (gsp_lentW σ) (gsp_virt σ) t2 b1 b2 HW1 HW2 Hd1 Hd2 Heq)
      as (H1 & H2 & H3).
    rewrite gsp_virt_difference // in H1 H3.
    destruct Hwf as (Hd & Hsh & Hcl).
    split_and!; try done.
    - split.
      + rewrite /gsp_total /gsp_virt /=.
        have -> : vsp_op (vsp_op (vsp_op y c) (vsp_bigM sh_p σ.(st_sh))) (vsp_bigM lr_pm σ.(st_L))
          = vsp_op y (vsp_op c (gsp_rest σ)) by rewrite /gsp_rest; vsp_ac.
        have -> : (t2 ∖ gsp_lentW σ) ∪ (lr_v <$> σ.(st_L)) = t2; [|done].
        fold (gsp_lentW σ). rewrite map_union_comm; [|by apply map_disjoint_difference_l].
        by apply map_difference_union.
      + done.
    - split_and!; [|done|done]. rewrite /= dom_difference_L /gsp_lentW dom_fmap_L. set_solver.
  Qed.

  (** The share element of a record is a part of the composite of the shares. *)
  Lemma gsp_sh_split σ k r :
    gsp_wf σ → σ.(st_L) !! k = Some r →
    ∃ S', vsp_bigM sh_p σ.(st_sh) = vsp_op (gsp_shel σ.(st_sh) r) S'.
  Proof.
    intros (_ & Hsh & _) Hk. rewrite /gsp_shel. destruct (lr_sh r) as [i|] eqn:Hr.
    - destruct (Hsh k r i Hk Hr) as [s Hs]. rewrite Hs /=.
      exists (vsp_bigM sh_p (delete i σ.(st_sh))). by apply vsp_bigM_delete.
    - exists (vsp_bigM sh_p σ.(st_sh)). by rewrite vsp_unit_op.
  Qed.

  (** The share of a new lend. *)
  Definition gsp_lend_sh σ (osh : option positive) (ps : P) : Prop :=
    match osh with
    | Some i => ∃ s, σ.(st_sh) !! i = Some s ∧ s.(sh_p) = ps ∧ s.(sh_cl) = None
    | None => ps = vsp_unit
    end.

  Lemma gsp_lend_sh_split σ osh ps :
    gsp_lend_sh σ osh ps → ∃ S', vsp_bigM sh_p σ.(st_sh) = vsp_op ps S'.
  Proof.
    destruct osh as [i|]; simpl.
    - intros (s & Hs & <- & _). exists (vsp_bigM sh_p (delete i σ.(st_sh))). by apply vsp_bigM_delete.
    - intros ->. exists (vsp_bigM sh_p σ.(st_sh)). by rewrite vsp_unit_op.
  Qed.

  Lemma vsp_rel_eq (a b : P) t π : a = b → vsp_rel a t π → vsp_rel b t π.
  Proof. by intros ->. Qed.

  (** A lend: the component is physically present and not lent. *)
  Lemma gsp_lend_start_pure σ osh ps pm c k v upd π :
    gsp_wf σ → gsp_ok σ π → σ.(st_free) = vsp_op pm c → gsp_lend_sh σ osh ps →
    vsp_lends ps pm k v upd π → σ.(st_t) !! k = Some v ∧ σ.(st_L) !! k = None.
  Proof.
    intros Hwf [Hrel Hlends] Hfree Hsh Hl.
    destruct (gsp_lend_sh_split σ osh ps Hsh) as [S' HS].
    rewrite /gsp_total Hfree HS in Hrel.
    have Hv : gsp_virt σ !! k = Some v.
    { eapply vsp_guards_lookup; [apply (vsp_lends_guard _ _ _ _ _ _ Hl)|].
      refine (vsp_rel_eq _ _ _ _ _ Hrel). instantiate (1 := vsp_op (vsp_op c S') (vsp_bigM lr_pm σ.(st_L))).
      vsp_ac. }
    destruct (σ.(st_L) !! k) as [r|] eqn:HL.
    - exfalso. rewrite (vsp_bigM_delete _ σ.(st_L) k r) // in Hrel.
      eapply (vsp_lends_excl _ _ _ _ _ (vsp_op ps pm) (vsp_op (vsp_op c S') (vsp_bigM lr_pm (delete k σ.(st_L))))
        (gsp_virt σ) v π (Hlends k r HL) (vsp_lends_guard _ _ _ _ _ _ Hl)).
      refine (vsp_rel_eq _ _ _ _ _ Hrel). vsp_ac.
    - split; [|done]. rewrite /gsp_virt lookup_union lookup_fmap HL in Hv.
      by destruct (σ.(st_t) !! k).
  Qed.

  Lemma gsp_lend_add_pure σ osh ps pm c k v upd κ α id ph :
    gsp_wf σ → σ.(st_free) = vsp_op pm c → gsp_lend_sh σ osh ps →
    σ.(st_t) !! k = Some v → σ.(st_L) !! k = None →
    let σ' := GspState c σ.(st_sh) (<[k := GspLRec pm v upd osh κ α id ph]> σ.(st_L))
      (delete k σ.(st_t)) in
    gsp_wf σ' ∧ (∀ π, gsp_ok σ π → vsp_lends ps pm k v upd π → gsp_ok σ' π).
  Proof.
    intros Hwf Hfree Hsh Ht HL σ'. destruct Hwf as (Hd & Hshs & Hcl).
    split; [split_and!|intros π [Hrel Hlends] Hl; split].
    - simpl. rewrite dom_delete_L dom_insert_L. set_solver.
    - intros j r i. simpl. destruct (decide (j = k)) as [->|Hj].
      + rewrite lookup_insert => [= <-] /= Hi. subst osh. destruct Hsh as (s & Hs & _). by eexists.
      + rewrite lookup_insert_ne //. apply Hshs.
    - intros i s Li Hs Hc j r. simpl. destruct (decide (j = k)) as [->|Hj].
      + rewrite lookup_insert => [= <-] /= Hi. subst osh. destruct Hsh as (s' & Hs' & _ & Hc').
        rewrite Hs in Hs'. injection Hs' as ->. congruence.
      + rewrite lookup_insert_ne //. by apply (Hcl i s Li).
    - refine (vsp_rel_eq _ _ _ _ _ _).
      2:{ have -> : gsp_virt σ' = gsp_virt σ; [|exact Hrel].
          apply map_eq=> j. rewrite /gsp_virt /= !lookup_union !lookup_fmap.
          destruct (decide (j = k)) as [->|Hj].
          - by rewrite lookup_delete lookup_insert HL Ht.
          - by rewrite lookup_delete_ne // lookup_insert_ne. }
      rewrite /gsp_total /= vsp_bigM_insert // Hfree. vsp_ac.
    - intros j r. simpl. destruct (decide (j = k)) as [->|Hj].
      + rewrite lookup_insert => [= <-]. rewrite /gsp_shel /=.
        destruct osh as [i|]; simpl in Hsh; [|by subst ps].
        destruct Hsh as (s & Hs & <- & _). by rewrite Hs.
      + rewrite lookup_insert_ne // => Hj'. by apply Hlends.
  Qed.

  (** The end of a lend (or its settlement): the component is written at [v'] (LND-write),
      and the lender gets [lr_upd v']. *)
  Lemma gsp_remove_pure σ k r v' :
    gsp_wf σ → σ.(st_L) !! k = Some r →
    let σ' := GspState (vsp_op (r.(lr_upd) v') σ.(st_free)) σ.(st_sh) (delete k σ.(st_L))
      (<[k := v']> σ.(st_t)) in
    gsp_wf σ' ∧ (∀ π, gsp_ok σ π → gsp_ok σ' π).
  Proof.
    intros Hwf HL σ'.
    destruct (gsp_sh_split σ k r Hwf HL) as [S' HS].
    destruct Hwf as (Hd & Hshs & Hcl).
    split; [split_and!|intros π [Hrel Hlends]; have Hl := Hlends k r HL;
      rewrite /gsp_total HS (vsp_bigM_delete _ σ.(st_L) k r) // in Hrel; split].
    - simpl. rewrite dom_delete_L dom_insert_L.
      have : k ∈ dom σ.(st_L) by apply elem_of_dom. set_solver.
    - intros j r' i. simpl. destruct (decide (j = k)) as [->|Hj]; [by rewrite lookup_delete|].
      rewrite lookup_delete_ne //. apply Hshs.
    - intros i s Li Hs Hc j r'. simpl. destruct (decide (j = k)) as [->|Hj]; [by rewrite lookup_delete|].
      rewrite lookup_delete_ne //. by apply (Hcl i s Li).
    - have Hw := vsp_lends_write _ _ _ _ _ (vsp_op (vsp_op σ.(st_free) S') (vsp_bigM lr_pm (delete k σ.(st_L))))
        _ v' π Hl.
      refine (vsp_rel_eq _ _ _ _ _ _).
      2:{ have -> : gsp_virt σ' = <[k := v']> (gsp_virt σ).
          { apply map_eq=> j. rewrite /gsp_virt /= !lookup_union !lookup_fmap.
            destruct (decide (j = k)) as [->|Hj].
            - rewrite !lookup_insert lookup_delete /=. done.
            - by rewrite !lookup_insert_ne // lookup_union lookup_fmap lookup_delete_ne. }
          apply Hw. refine (vsp_rel_eq _ _ _ _ _ Hrel). vsp_ac. }
      rewrite /gsp_total /= HS. vsp_ac.
    - intros j r'. simpl. destruct (decide (j = k)) as [->|Hj]; [by rewrite lookup_delete|].
      rewrite lookup_delete_ne //. apply Hlends.
  Qed.

  (** A change of the phase of a record. *)
  Lemma gsp_set_ph_pure σ k r ph :
    gsp_wf σ → σ.(st_L) !! k = Some r →
    let σ' := GspState σ.(st_free) σ.(st_sh) (<[k := lr_set_ph r ph]> σ.(st_L)) σ.(st_t) in
    gsp_wf σ' ∧ (∀ π, gsp_ok σ π → gsp_ok σ' π).
  Proof.
    intros Hwf HL σ'. destruct Hwf as (Hd & Hshs & Hcl).
    split; [split_and!|intros π [Hrel Hlends]; split].
    - simpl. rewrite dom_insert_L. have : k ∈ dom σ.(st_L) by apply elem_of_dom. set_solver.
    - intros j r' i. simpl. destruct (decide (j = k)) as [->|Hj].
      + rewrite lookup_insert => [= <-]. apply (Hshs k r i HL).
      + rewrite lookup_insert_ne //. apply Hshs.
    - intros i s Li Hs Hc j r'. simpl. destruct (decide (j = k)) as [->|Hj].
      + rewrite lookup_insert => [= <-]. apply (Hcl i s Li Hs Hc k r HL).
      + rewrite lookup_insert_ne //. by apply (Hcl i s Li).
    - rewrite /gsp_total /gsp_virt /= (vsp_bigM_ext _ _ k r) // fmap_insert /=.
      rewrite insert_id; [done|by rewrite lookup_fmap HL].
    - intros j r'. simpl. destruct (decide (j = k)) as [->|Hj].
      + rewrite lookup_insert => [= <-]. apply (Hlends k r HL).
      + rewrite lookup_insert_ne //. apply Hlends.
  Qed.

  (** Registration of a share. *)
  Lemma gsp_register_pure σ p c i α :
    gsp_wf σ → σ.(st_free) = vsp_op p c → σ.(st_sh) !! i = None →
    let σ' := GspState c (<[i := GspShRec p α None]> σ.(st_sh)) σ.(st_L) σ.(st_t) in
    gsp_wf σ' ∧ (∀ π, gsp_ok σ π → gsp_ok σ' π).
  Proof.
    intros Hwf Hfree Hi σ'. destruct Hwf as (Hd & Hshs & Hcl).
    split; [split_and!|intros π [Hrel Hlends]; split].
    - done.
    - intros j r i' Hj Hr. simpl. destruct (decide (i' = i)) as [->|Hne]; [by rewrite lookup_insert|].
      rewrite lookup_insert_ne //. by apply (Hshs j r).
    - intros i' s Li Hs Hc. simpl in Hs. destruct (decide (i' = i)) as [->|Hne].
      + rewrite lookup_insert in Hs. by injection Hs as <-.
      + rewrite lookup_insert_ne // in Hs. by apply (Hcl i' s Li).
    - refine (vsp_rel_eq _ _ _ _ _ Hrel). rewrite /gsp_total /= vsp_bigM_insert // Hfree. vsp_ac.
    - intros j r Hj. rewrite /gsp_shel /=. have := Hlends j r Hj. rewrite /gsp_shel.
      destruct (lr_sh r) as [i'|] eqn:Hr; [|done].
      destruct (Hshs j r i' Hj Hr) as [s Hs]. rewrite lookup_insert_ne //. congruence.
  Qed.

  (** A change of a share entry that keeps its element. *)
  Lemma gsp_sh_update_pure σ i s s' :
    gsp_wf σ → σ.(st_sh) !! i = Some s → s'.(sh_p) = s.(sh_p) →
    (∀ Li, s'.(sh_cl) = Some Li → ∀ k r, σ.(st_L) !! k = Some r → r.(lr_sh) = Some i →
       Li !! k = Some r.(lr_id)) →
    let σ' := GspState σ.(st_free) (<[i := s']> σ.(st_sh)) σ.(st_L) σ.(st_t) in
    gsp_wf σ' ∧ (∀ π, gsp_ok σ π → gsp_ok σ' π).
  Proof.
    intros Hwf Hi Hp Hcl' σ'. destruct Hwf as (Hd & Hshs & Hcl).
    split; [split_and!|intros π [Hrel Hlends]; split].
    - done.
    - intros j r i' Hj Hr. simpl. destruct (decide (i' = i)) as [->|Hne]; [by rewrite lookup_insert|].
      rewrite lookup_insert_ne //. by apply (Hshs j r).
    - intros i' s0 Li Hs Hc. simpl in Hs. destruct (decide (i' = i)) as [->|Hne].
      + rewrite lookup_insert in Hs. injection Hs as <-. by apply Hcl'.
      + rewrite lookup_insert_ne // in Hs. by apply (Hcl i' s0 Li).
    - by rewrite /gsp_total /= (vsp_bigM_ext _ _ i s).
    - intros j r Hj. rewrite /gsp_shel /=. have := Hlends j r Hj. rewrite /gsp_shel.
      destruct (lr_sh r) as [i'|] eqn:Hr; [|done].
      destruct (decide (i' = i)) as [->|Hne]; [|by rewrite lookup_insert_ne].
      by rewrite lookup_insert Hi /= Hp.
  Qed.

  (** The end of an unregistration: no record is on the share. *)
  Lemma gsp_unregister_pure σ i s :
    gsp_wf σ → σ.(st_sh) !! i = Some s →
    (∀ k r, σ.(st_L) !! k = Some r → r.(lr_sh) ≠ Some i) →
    let σ' := GspState (vsp_op s.(sh_p) σ.(st_free)) (delete i σ.(st_sh)) σ.(st_L) σ.(st_t) in
    gsp_wf σ' ∧ (∀ π, gsp_ok σ π → gsp_ok σ' π).
  Proof.
    intros Hwf Hi Hno σ'. destruct Hwf as (Hd & Hshs & Hcl).
    split; [split_and!|intros π [Hrel Hlends]; split].
    - done.
    - intros j r i' Hj Hr. simpl. rewrite lookup_delete_ne; [by apply (Hshs j r)|].
      intros ->. by apply (Hno j r).
    - intros i' s0 Li Hs Hc. simpl in Hs. destruct (decide (i' = i)) as [->|Hne].
      + by rewrite lookup_delete in Hs.
      + rewrite lookup_delete_ne // in Hs. by apply (Hcl i' s0 Li).
    - refine (vsp_rel_eq _ _ _ _ _ Hrel). rewrite /gsp_total /= (vsp_bigM_delete _ σ.(st_sh) i s) //.
      vsp_ac.
    - intros j r Hj. rewrite /gsp_shel /=. have := Hlends j r Hj. rewrite /gsp_shel.
      destruct (lr_sh r) as [i'|] eqn:Hr; [|done].
      rewrite lookup_delete_ne //. intros ->. by apply (Hno j r).
  Qed.
End gsp_pure.

(** ** Maps of exclusive records (camera lemmas) *)

Section mapx.
  Context {A X : Type} `{Countable A}.
  Local Notation M := (gmapUR A (exclR (leibnizO X))).
  Implicit Types (m : gmap A X).

  Lemma mapx_valid m : ✓ ((Excl <$> m : gmap A (excl (leibnizO X))) : M).
  Proof. intros i. rewrite lookup_fmap. destruct (m !! i) eqn:E; rewrite E; done. Qed.

  Lemma mapx_included m i x :
    ({[i := Excl x]} : M) ≼ (Excl <$> m) → m !! i = Some x.
  Proof.
    intros Hi. apply singleton_included_exclusive_l in Hi; [|apply _|apply mapx_valid].
    rewrite lookup_fmap in Hi. destruct (m !! i) as [y|]; simpl in Hi; inversion Hi as [?? Hxy|].
    by inversion Hxy as [?? ->%leibniz_equiv|].
  Qed.

  Lemma mapx_alloc m i x : m !! i = None →
    ● (Excl <$> m : M) ~~> ● (Excl <$> <[i := x]> m : M) ⋅ ◯ ({[i := Excl x]} : M).
  Proof.
    intros Hi. rewrite fmap_insert. apply auth_update_alloc.
    apply alloc_singleton_local_update; [by rewrite lookup_fmap Hi|done].
  Qed.

  Lemma mapx_delete m i x :
    ● (Excl <$> m : M) ⋅ ◯ ({[i := Excl x]} : M) ~~> ● (Excl <$> delete i m : M).
  Proof. rewrite fmap_delete. apply auth_update_dealloc, delete_singleton_local_update. apply _. Qed.

  Lemma mapx_replace m i x y :
    ● (Excl <$> m : M) ⋅ ◯ ({[i := Excl x]} : M) ~~>
      ● (Excl <$> <[i := y]> m : M) ⋅ ◯ ({[i := Excl y]} : M).
  Proof.
    rewrite fmap_insert. apply auth_update. apply singleton_local_update_any.
    intros z _. by apply exclusive_local_update.
  Qed.

  Lemma mapx_excl i x y : ¬ ✓ (({[i := Excl x]} : M) ⋅ {[i := Excl y]}).
  Proof. rewrite singleton_op singleton_valid. by intros ?. Qed.

  Lemma mapx_inj m1 m2 : (Excl <$> m1 : M) ≡ (Excl <$> m2) → m1 = m2.
  Proof.
    intros Heq. apply map_eq=> i. specialize (Heq i). rewrite !lookup_fmap in Heq.
    destruct (m1 !! i) as [x1|] eqn:E1, (m2 !! i) as [x2|] eqn:E2; rewrite E1 E2 in Heq;
      simpl in Heq; try by inversion Heq.
    f_equal. apply (inj Some), (inj Excl) in Heq. exact Heq.
  Qed.
End mapx.

(** ** The camera *)

Notation gspUR K V P :=
  (prodUR (authUR (vra_carUR (vsp_vra K V P)))
    (prodUR (authUR (gmapUR positive (exclR (leibnizO (gsp_shrec K P)))))
      (prodUR (authUR (gmapUR K (exclR (leibnizO (gsp_lrec V P)))))
        (optionUR (exclR unitO))))).

Class gspG Σ (K V P : Type) `{Countable K} `{!VerusSP K V P} := GspG {
  gsp_inG :: inG Σ (gspUR K V P);
  gsp_tokG :: inG Σ (exclR unitO);
}.

Section gsp_camera.
  Context {K V P : Type} `{Countable K} `{!VerusSP K V P}.
  Local Notation G := (gspUR K V P).
  Local Notation AF := (authUR (vra_carUR (vsp_vra K V P))).
  Local Notation AS := (authUR (gmapUR positive (exclR (leibnizO (gsp_shrec K P))))).
  Local Notation AL := (authUR (gmapUR K (exclR (leibnizO (gsp_lrec V P))))).
  Local Notation AK := (optionUR (exclR unitO)).

  (** The components. *)
  Definition gF (x : AF) : G := (x, ε).
  Definition gS (x : AS) : G := (ε, (x, ε)).
  Definition gL (x : AL) : G := (ε, (ε, (x, ε))).
  Definition gK (x : AK) : G := (ε, (ε, (ε, x))).

  Global Instance gF_proper : Proper ((≡) ==> (≡)) gF.
  Proof. intros x y Hxy. by rewrite /gF Hxy. Qed.
  Global Instance gS_proper : Proper ((≡) ==> (≡)) gS.
  Proof. intros x y Hxy. by rewrite /gS Hxy. Qed.
  Global Instance gL_proper : Proper ((≡) ==> (≡)) gL.
  Proof. intros x y Hxy. by rewrite /gL Hxy. Qed.

  Lemma gF_op x y : gF (x ⋅ y) ≡ gF x ⋅ gF y.
  Proof. by rewrite /gF -pair_op left_id. Qed.
  Lemma gS_op x y : gS (x ⋅ y) ≡ gS x ⋅ gS y.
  Proof. by rewrite /gS -!pair_op !left_id. Qed.
  Lemma gK_op x y : gK (x ⋅ y) ≡ gK x ⋅ gK y.
  Proof. by rewrite /gK -!pair_op !left_id. Qed.
  Lemma gL_op x y : gL (x ⋅ y) ≡ gL x ⋅ gL y.
  Proof. by rewrite /gL -!pair_op !left_id. Qed.

  Lemma gF_update x y : x ~~> y → gF x ~~> gF y.
  Proof. intros. by apply prod_update. Qed.
  Lemma gS_update x y : x ~~> y → gS x ~~> gS y.
  Proof. intros. apply prod_update; [done|by apply prod_update]. Qed.
  Lemma gL_update x y : x ~~> y → gL x ~~> gL y.
  Proof. intros. apply prod_update; [done|apply prod_update; [done|by apply prod_update]]. Qed.

  Lemma gF_updateP x (Q : AF → Prop) : x ~~>: Q → gF x ~~>: λ z : G, ∃ y, z = gF y ∧ Q y.
  Proof.
    intros Hx. eapply cmra_updateP_weaken.
    { apply (prod_updateP' (A:=AF) (B:=prodUR AS (prodUR AL AK)) Q (λ b, b = ε) (gF x));
        [exact Hx|by apply cmra_updateP_id]. }
    intros [a b] [Ha Hb]. simpl in *. subst b. eauto.
  Qed.

  Lemma gF_valid x : ✓ gF x → ✓ x.
  Proof. by intros [? _]. Qed.
  Lemma gS_valid x : ✓ gS x → ✓ x.
  Proof. by intros [_ [? _]]. Qed.
  Lemma gL_valid x : ✓ gL x → ✓ x.
  Proof. by intros [_ [_ [? _]]]. Qed.
  Lemma gK_valid x : ✓ gK x → ✓ x.
  Proof. by intros [_ [_ [_ ?]]]. Qed.

  Lemma gF_included x z : gF x ≼ z → x ≼ z.1.
  Proof. by intros [? _]%prod_included. Qed.
  Lemma gS_included x z : gS x ≼ z → x ≼ z.2.1.
  Proof. by intros [_ [? _]%prod_included]%prod_included. Qed.

  Lemma auth_incl_F (a x : vra_carUR (vsp_vra K V P)) (w : AF) : ● a ≼ w → ◯ x ≼ w → ✓ w → x ≼ a.
  Proof. intros. by eapply (auth_frag_incl (C:=vra_carUR (vsp_vra K V P)) a x w). Qed.
  Lemma auth_incl_S (a x : gmapUR positive (exclR (leibnizO (gsp_shrec K P)))) (w : AS) :
    ● a ≼ w → ◯ x ≼ w → ✓ w → x ≼ a.
  Proof. intros. by eapply (auth_frag_incl (C:=gmapUR positive (exclR (leibnizO (gsp_shrec K P)))) a x w). Qed.

  (** The separation condition of [andsep_to_sepand_ucmra] for a fragment of [free]. *)
  Lemma gF_disj (x a : vra_carUR (vsp_vra K V P)) (p1 p2 r1 r2 : G) :
    ✓ (p1 ⋅ p2) → gF (◯ x) ⋅ r1 ≡ p1 ⋅ p2 → gF (● a) ⋅ r2 ≡ p1 →
    ∃ m, gF (● a) ⋅ m ≡ p1 ∧ gF (◯ x) ≼ m ⋅ p2.
  Proof.
    intros _ H1 H2. exists r2. split; [done|].
    destruct p2 as [p2a p2b], r1 as [r1a r1b], r2 as [r2a r2b].
    apply pair_included. split; [|apply ucmra_unit_least].
    apply (auth_frag_disjointness_helper x a r1a (r2a ⋅ p2a)).
    rewrite -H2 in H1. destruct H1 as [H1 _]. simpl in H1. by rewrite assoc.
  Qed.

  Lemma gsp_valid_z_F (z : G) : ✓ z → ✓ z.1.
  Proof. by intros [? _]. Qed.
  Lemma gsp_valid_z_S (z : G) : ✓ z → ✓ z.2.1.
  Proof. by intros [_ [? _]]. Qed.
End gsp_camera.

(** ** The library *)

Section gsp.
  Context {K V P : Type} `{Countable K} `{!VerusSP K V P}.
  Context {Σ : gFunctors}.
  Context `{!invGS Σ, !prophG Σ, !llft_logicGS Σ, !gspG Σ K V P}.
  Implicit Types (p q : P) (t b : gmap K V) (g : K → V → iProp Σ) (γ : gname) (κ α : lft).
  Local Notation lrec := (gsp_lrec V P).
  Local Notation shrec := (gsp_shrec K P).
  Local Notation state := (gsp_state K V P).
  Local Notation car := (VraCar (vsp_vra K V P)).

  (** *** Fragments *)

  Definition gsp_own γ p : iProp Σ := own γ (gF (◯ car p)).
  Definition gsp_reg γ (i : positive) p α : iProp Σ :=
    own γ (gS (◯ {[i := Excl (GspShRec p α None : leibnizO shrec)]})).
  (** A share being unregistered. *)
  Definition gsp_closing γ (i : positive) p α (Li : gmap K gname) : iProp Σ :=
    own γ (gS (◯ {[i := Excl (GspShRec p α (Some Li) : leibnizO shrec)]})).
  (** The exclusive fragment of a lend record. *)
  Definition gsp_rec γ (k : K) (r : lrec) : iProp Σ :=
    own γ (gL (◯ {[k := Excl (r : leibnizO lrec)]})).
  (** The lend of [k] at [κ] (with the map [upd] of the lender's element), as held by the
      back-map of an eager ([gsp_lent]) or a lazy ([gsp_lent_lz]) lend. *)
  Definition gsp_lent_gen (lz : bool) γ k κ (upd : V → P) : iProp Σ :=
    ∃ r, ⌜r.(lr_κ) = κ ∧ r.(lr_upd) = upd ∧ r.(lr_ph) = GspOut lz⌝ ∗ gsp_rec γ k r.
  Definition gsp_lent := gsp_lent_gen false.
  Definition gsp_lent_lz := gsp_lent_gen true.

  Definition gsp_tok (γt : gname) : iProp Σ := own γt (Excl ()).
  Local Definition gsp_lock γ : iProp Σ := own γ (gK (Excl' ())).

  (** A dead token for an outer lifetime of a borrow at [κ], as given to the back-maps of
      [llftl_bor_acc_special_guarded_dead] and [proph_idx_bor_gen_map_special_dead]. *)
  Definition gsp_bdead κ : iProp Σ := ∃ κ', κ ⊑ κ' ∗ [†κ'].

  (** The payload of a pending lend: the final contents [Q] (under a later), and its settle
      law, which forces the component with the settle mask [EB] and the dead token, and
      gives a residue [R v'] for the lender; the credits pay for the laters of the payload,
      for the deposit of the residue, and for the record of the second invariant while the
      owner of the share settles. *)
  Local Definition gsp_payload_n (n : nat) g (EB : coPset) k κ (R : V → iProp Σ) : iProp Σ :=
    ∃ Q : iProp Σ, ▷ Q ∗ (Q -∗ gsp_bdead κ ={EB}=∗ ∃ v', g k v' ∗ R v') ∗ gsp_bdead κ ∗ £ n.
  Local Definition gsp_payload := gsp_payload_n 4.

  (** The claim invariant of a pending lend of [k]: pending (with the record and the
      payload), being settled (the settle lock is with the settler), settled (the lender's
      element at the final value [v'] and the residue are deposited for the lender), or
      claimed. [γp] is the id of the record. *)
  Local Definition gsp_claim_inv γ g EB k (γc γp γx : gname) (upd : V → P) (R : V → iProp Σ)
      : iProp Σ :=
    (gsp_tok γx ∗ ∃ r, ⌜r.(lr_upd) = upd ∧ r.(lr_id) = γp ∧ r.(lr_ph) = GspPend γc γx⌝ ∗
       gsp_rec γ k r ∗ gsp_payload g EB k r.(lr_κ) R) ∨
    gsp_lock γ ∨
    (gsp_tok γp ∗ £ 1 ∗ ∃ v', gsp_own γ (upd v') ∗ R v') ∨
    (gsp_tok γp ∗ gsp_tok γc).

  (** The lender's claim on a pending lend of [k]. *)
  Definition gsp_claim γ g EB (NL : namespace) k (upd : V → P) (R : V → iProp Σ) : iProp Σ :=
    ∃ γc γp γx, gsp_tok γc ∗ inv (NL .@ "claim") (gsp_claim_inv γ g EB k γc γp γx upd R).

  (** What the second invariant holds for a record: its id token, and, lent out, the
      special token of the lend, the inclusion of its lifetime in that of its share, and a
      credit (for the refutation of the record, or for the pending record); for a lazy lend
      also the credits of the payload; pending, a credit and the claim invariant. *)
  Local Definition gsp_orec γ g (EB : coPset) (NL : namespace) (k : K) (r : lrec) : iProp Σ :=
    gsp_tok r.(lr_id) ∗
    match r.(lr_ph) with
    | GspOut lz => special_open r.(lr_κ) ∗
        (∃ m, (@[r.(lr_κ)] &&{↑NllftG; m}&&> @[r.(lr_α)]) ∗ £ m) ∗ £ 1 ∗
        (if lz then £ 4 else True)%I
    | GspPend γc γx => £ 1 ∗ ∃ R, inv (NL .@ "claim") (gsp_claim_inv γ g EB k γc r.(lr_id) γx r.(lr_upd) R)
    end.

  Local Definition gsp_oinv γ g EB NL : iProp Σ :=
    ∃ L : gmap K lrec, own γ (gL (●{#1/2} (Excl <$> L : gmap K (excl (leibnizO lrec))))) ∗
      [∗ map] k ↦ r ∈ L, gsp_orec γ g EB NL k r.

  (** The lifetime of a record on a share is that of the share, or it is dead. *)
  Local Definition gsp_alpha_ok (Sh : gmap positive shrec) (r : lrec) : iProp Σ :=
    match r.(lr_sh) with
    | Some i => ⌜∀ s, Sh !! i = Some s → s.(sh_α) = r.(lr_α)⌝ ∨ [†r.(lr_α)]
    | None => True
    end.

  (** The timeless part of the main invariant. *)
  Local Definition gsp_tl γ (σ : state) : iProp Σ :=
    own γ (gF (● car σ.(st_free))) ∗
    own γ (gS (● (Excl <$> σ.(st_sh) : gmap positive (excl (leibnizO shrec))))) ∗
    own γ (gL (●{#1/2} (Excl <$> σ.(st_L) : gmap K (excl (leibnizO lrec))))) ∗
    ⌜gsp_wf σ⌝ ∗ ⟨π, gsp_ok σ π⟩ ∗ [∗ map] k ↦ r ∈ σ.(st_L), gsp_alpha_ok σ.(st_sh) r.

  Definition gsp_inv_body γ g : iProp Σ :=
    ∃ σ : state, gsp_tl γ σ ∗ [∗ map] k ↦ v ∈ σ.(st_t), g k v.

  (** The instance [γ] with stored resources [g], settle mask [EB] and lock namespace
      [NL]. *)
  Definition gsp_sto γ g (EB : coPset) (NL : namespace) : iProp Σ :=
    ⌜γ ∈ (↑NllftUsr2 : coPset) ∧ EB ## ↑NL ∧ ↑NL ## (↑Nllft : coPset)⌝ ∗
    own γ (gF (◯ car vsp_unit)) ∗ ownI γ (gsp_inv_body γ g) ∗
    inv gspON (gsp_oinv γ g EB NL) ∗ inv (NL .@ "lock") (gsp_lock γ).

  Global Instance gsp_sto_persistent γ g EB NL : Persistent (gsp_sto γ g EB NL).
  Proof. apply _. Qed.
  Global Instance gsp_own_timeless γ p : Timeless (gsp_own γ p).
  Proof. apply _. Qed.
  Global Instance gsp_reg_timeless γ i p α : Timeless (gsp_reg γ i p α).
  Proof. apply _. Qed.
  Global Instance gsp_bdead_persistent κ : Persistent (gsp_bdead κ).
  Proof. apply _. Qed.
  Local Instance gsp_alpha_ok_timeless Sh r : Timeless (gsp_alpha_ok Sh r).
  Proof. rewrite /gsp_alpha_ok. destruct (lr_sh r); apply _. Qed.
  Local Instance gsp_alpha_ok_persistent Sh r : Persistent (gsp_alpha_ok Sh r).
  Proof. rewrite /gsp_alpha_ok. destruct (lr_sh r); apply _. Qed.
  Local Instance gsp_tl_timeless γ σ : Timeless (gsp_tl γ σ).
  Proof. apply _. Qed.
  Global Instance gsp_state_inhabited : Inhabited state := populate (GspState vsp_unit ∅ ∅ ∅).

  (** *** Namespaces *)

  Lemma gsp_name_facts γ :
    γ ∈ (↑NllftUsr2 : coPset) →
    γ ∉ (↑prophN : coPset) ∧ γ ∈ (↑NllftG : coPset) ∧ γ ∈ (↑Nllft : coPset) ∧
    γ ∉ (↑gspON : coPset) ∧ γ ∈ (↑NllftUsr ∪ ↑NllftUsr2 : coPset).
  Proof.
    intros Hγ.
    have H1 : (↑NllftUsr2 : coPset) ## ↑prophN by rewrite /NllftUsr2 /prophN; solve_ndisj.
    have H2 : (↑NllftUsr2 : coPset) ⊆ ↑NllftG by rewrite /NllftUsr2 /NllftG; solve_ndisj.
    have H3 : (↑NllftG : coPset) ⊆ ↑Nllft by rewrite /Nllft /NllftG; solve_ndisj.
    have H4 : (↑NllftUsr2 : coPset) ## ↑gspON by rewrite /NllftUsr2 /gspON /NllftUsr; solve_ndisj.
    split_and!; set_solver.
  Qed.

  Lemma gsp_ON_disj : (↑gspON : coPset) ## ↑NllftG ∪ ↑NllftO.
  Proof. rewrite /gspON /NllftUsr /NllftG /NllftO. solve_ndisj. Qed.

  Lemma gsp_ON_sub : (↑gspON : coPset) ⊆ ↑Nllft.
  Proof. rewrite /gspON /NllftUsr /Nllft. solve_ndisj. Qed.

  Lemma gsp_GO_sub : (↑NllftG ∪ ↑NllftO : coPset) ⊆ ↑Nllft.
  Proof. rewrite /NllftG /NllftO /Nllft. solve_ndisj. Qed.

  Lemma gsp_proph_sub : (↑prophN : coPset) ⊆ ↑NllftG.
  Proof. rewrite /prophN /NllftG. solve_ndisj. Qed.

  (** *** Basic laws of the fragments *)

  Lemma gsp_own_op γ (a b : P) : gsp_own γ (vsp_op a b) ⊣⊢ gsp_own γ a ∗ gsp_own γ b.
  Proof. by rewrite /gsp_own -own_op -gF_op -auth_frag_op. Qed.

  Lemma gsp_own_unit γ g EB NL : gsp_sto γ g EB NL ⊢ gsp_own γ vsp_unit.
  Proof. iIntros "(_ & $ & _)". Qed.

  Lemma gsp_own_mono γ a1 a2 : vsp_incl a2 a1 → gsp_own γ a1 ⊢ gsp_own γ a2.
  Proof.
    intros Hincl. apply own_mono. rewrite /gF. apply pair_included. split; [|done].
    apply auth_frag_mono. by apply (vra_car_included (vsp_vra K V P)).
  Qed.

  Lemma gsp_own_and_specific x y z γ :
    (∀ w, vsp_incl x w → vsp_incl y w → vsp_incl z w) →
    gsp_own γ x ∧ gsp_own γ y ⊢ gsp_own γ z.
  Proof.
    intros Hw. apply and_own_discrete_ucmra_specific. intros w Hv Hx Hy.
    rewrite /gF. apply pair_included. split; [|apply ucmra_unit_least].
    apply (vra_auth_frag_conjunct_shared (vsp_vra K V P) x y z Hw w.1).
    - apply (gsp_valid_z_F w Hv).
    - exact (gF_included _ _ Hx).
    - exact (gF_included _ _ Hy).
  Qed.

  Lemma point_prop_gsp_own γ p : point_prop (gsp_own γ p).
  Proof. apply point_prop_own. Qed.
  Lemma point_prop_gsp_reg γ i p α : point_prop (gsp_reg γ i p α).
  Proof. apply point_prop_own. Qed.

  Global Instance proper_gsp_own γ : Proper ((=) ==> (⊣⊢)) (gsp_own γ).
  Proof. by intros x y ->. Qed.

  (* begin hide *)
  Local Lemma gsp_free_and γ p a (W : iProp Σ) :
    own γ (gF (◯ car p)) ∧ (own γ (gF (● car a)) ∗ W) ⊢ ⌜vsp_incl p a⌝.
  Proof.
    iIntros "H". iAssert (own γ (gF (◯ car p)) ∧ own γ (gF (● car a)))%I with "[H]" as "H".
    { iSplit; [iDestruct "H" as "[$ _]"|iDestruct "H" as "[_ [$ _]]"]. }
    iDestruct (and_own_discrete_ucmra with "H") as (z) "[Z [%H1 %H2]]".
    iDestruct (own_valid with "Z") as %Hz. iPureIntro.
    apply (vra_car_included (vsp_vra K V P)).
    have Ha := gF_included _ _ H1. have Hb := gF_included _ _ H2. have Hc := gsp_valid_z_F _ Hz.
    exact (auth_incl_F _ _ _ Hb Ha Hc).
  Qed.

  Local Lemma gsp_free_incl γ p a :
    own γ (gF (● car a)) -∗ own γ (gF (◯ car p)) -∗ ⌜vsp_incl p a⌝.
  Proof.
    iIntros "A F". iDestruct (own_valid_2 with "A F") as %Hv.
    rewrite -gF_op in Hv. apply gF_valid, auth_both_valid_discrete in Hv as [Hi _].
    iPureIntro. by apply (vra_car_included (vsp_vra K V P)).
  Qed.

  Local Lemma gsp_sh_and γ i (s : shrec) (Sh : gmap positive shrec) (W : iProp Σ) :
    own γ (gS (◯ {[i := Excl (s : leibnizO shrec)]})) ∧
      (own γ (gS (● (Excl <$> Sh : gmap positive (excl (leibnizO shrec))))) ∗ W) ⊢
    ⌜Sh !! i = Some s⌝.
  Proof.
    iIntros "H". iAssert (own γ (gS (◯ {[i := Excl (s : leibnizO shrec)]})) ∧
      own γ (gS (● (Excl <$> Sh : gmap positive (excl (leibnizO shrec))))))%I with "[H]" as "H".
    { iSplit; [iDestruct "H" as "[$ _]"|iDestruct "H" as "[_ [$ _]]"]. }
    iDestruct (and_own_discrete_ucmra with "H") as (z) "[Z [%H1 %H2]]".
    iDestruct (own_valid with "Z") as %Hz. iPureIntro. apply mapx_included.
    have Ha := gS_included _ _ H1. have Hb := gS_included _ _ H2. have Hc := gsp_valid_z_S _ Hz.
    exact (auth_incl_S _ _ _ Hb Ha Hc).
  Qed.

  Local Lemma gsp_sh_lookup γ i (s : shrec) (Sh : gmap positive shrec) :
    own γ (gS (● (Excl <$> Sh : gmap positive (excl (leibnizO shrec))))) -∗
    own γ (gS (◯ {[i := Excl (s : leibnizO shrec)]})) -∗ ⌜Sh !! i = Some s⌝.
  Proof.
    iIntros "A F". iDestruct (own_valid_2 with "A F") as %Hv.
    rewrite -gS_op in Hv. apply gS_valid, auth_both_valid_discrete in Hv as [Hi _].
    iPureIntro. by apply mapx_included.
  Qed.

  Local Lemma gsp_L_lookup γ k r (L : gmap K lrec) :
    own γ (gL (●{#1/2} (Excl <$> L : gmap K (excl (leibnizO lrec))))) -∗ gsp_rec γ k r -∗
    ⌜L !! k = Some r⌝.
  Proof.
    iIntros "A F". iDestruct (own_valid_2 with "A F") as %Hv.
    rewrite -gL_op in Hv. apply gL_valid, auth_both_dfrac_valid_discrete in Hv as (_ & Hi & _).
    iPureIntro. by apply mapx_included.
  Qed.

  Local Lemma gsp_L_agree γ (L1 L2 : gmap K lrec) :
    own γ (gL (●{#1/2} (Excl <$> L1 : gmap K (excl (leibnizO lrec))))) -∗
    own γ (gL (●{#1/2} (Excl <$> L2 : gmap K (excl (leibnizO lrec))))) -∗ ⌜L1 = L2⌝.
  Proof.
    iIntros "A B". iDestruct (own_valid_2 with "A B") as %Hv.
    rewrite -gL_op in Hv. apply gL_valid, auth_auth_dfrac_op_inv in Hv.
    iPureIntro. by apply mapx_inj.
  Qed.

  Local Lemma gsp_L_halves γ (L : gmap K lrec) :
    own γ (gL (● (Excl <$> L : gmap K (excl (leibnizO lrec))))) ⊣⊢
    own γ (gL (●{#1/2} (Excl <$> L : gmap K (excl (leibnizO lrec))))) ∗
    own γ (gL (●{#1/2} (Excl <$> L : gmap K (excl (leibnizO lrec))))).
  Proof.
    have Heq : ∀ a : gmapUR K (exclR (leibnizO lrec)), ●{#1/2} a ⋅ ●{#1/2} a ≡ ● a.
    { intros a. by rewrite -auth_auth_dfrac_op dfrac_op_own Qp.half_half. }
    by rewrite -own_op -gL_op Heq.
  Qed.

  Local Lemma gsp_rec_excl γ k r1 r2 : gsp_rec γ k r1 -∗ gsp_rec γ k r2 -∗ False.
  Proof.
    iIntros "A B". iDestruct (own_valid_2 with "A B") as %Hv.
    rewrite -gL_op -auth_frag_op in Hv. apply gL_valid in Hv. rewrite auth_frag_valid in Hv.
    by apply mapx_excl in Hv.
  Qed.

  Local Lemma gsp_tok_excl γt : gsp_tok γt -∗ gsp_tok γt -∗ False.
  Proof. iIntros "A B". by iDestruct (own_valid_2 with "A B") as %?. Qed.

  Local Lemma gsp_lock_excl γ : gsp_lock γ -∗ gsp_lock γ -∗ False.
  Proof.
    iIntros "A B". iDestruct (own_valid_2 with "A B") as %Hv.
    rewrite -gK_op in Hv. apply gK_valid in Hv. done.
  Qed.

  Local Lemma gsp_tok_alloc : ⊢ |==> ∃ γt, gsp_tok γt.
  Proof. iApply own_alloc. done. Qed.

  (** Opening the main invariant. *)
  Local Lemma gsp_inv_open E γ g :
    γ ∈ E →
    ownI γ (gsp_inv_body γ g) ={E, E ∖ {[γ]}}=∗ ∃ σ, gsp_tl γ σ ∗ ▷ ([∗ map] k ↦ v ∈ σ.(st_t), g k v) ∗
      (∀ σ', gsp_tl γ σ' ∗ ▷ ([∗ map] k ↦ v ∈ σ'.(st_t), g k v) ={E ∖ {[γ]}, E}=∗ True).
  Proof.
    iIntros (Hγ) "#I". iDestruct (guards_from_ownI _ _ {[γ]} with "I") as "G"; [set_solver|].
    iMod (guards_open True%I _ E {[γ]} with "G []") as "[B Hcl]"; [set_solver|done|].
    iMod (bi.later_exist_except_0 with "B") as (σ) "[>T M]". iModIntro. iExists σ. iFrame.
    iIntros (σ') "[T M]". iApply "Hcl". iNext. iExists σ'. iFrame.
  Qed.
  (* end hide *)

  (** *** Allocation *)

  (* begin hide *)
  Local Lemma gsp_alloc_main E p t g :
    ⟨π, vsp_rel p t π⟩ -∗ ([∗ map] k ↦ v ∈ t, g k v) ={E}=∗
      ∃ γ, ⌜γ ∈ (↑NllftUsr2 : coPset)⌝ ∗ ownI γ (gsp_inv_body γ g) ∗
        own γ (gF (◯ car vsp_unit)) ∗ gsp_own γ p ∗
        own γ (gL (●{#1/2} (Excl <$> (∅ : gmap K lrec) : gmap K (excl (leibnizO lrec))))) ∗
        gsp_lock γ.
  Proof.
    iIntros "#Obs f_init".
    rewrite fancy_updates.uPred_fupd_unseal. unfold fancy_updates.uPred_fupd_def.
    iIntros "[w oe]".
    iMod (ownI_alloc_and_simultaneous_own_alloc_ns
      (λ γ, gsp_inv_body γ g)
      (gF (● car p) ⋅ gF (◯ car vsp_unit) ⋅ gF (◯ car p) ⋅
        gS (● (Excl <$> (∅ : gmap positive shrec) : gmap positive (excl (leibnizO shrec)))) ⋅
        gL (● (Excl <$> (∅ : gmap K lrec) : gmap K (excl (leibnizO lrec)))) ⋅ gK (Excl' ()))
      (↑ NllftUsr2) with "w") as "w".
    { rewrite coPset_infinite_finite. apply nclose_infinite. }
    { rewrite -!gF_op !fmap_empty. split; [|split; [|split]]; simpl; rewrite ?left_id ?right_id.
      - rewrite -assoc -auth_frag_op. apply auth_both_valid_discrete. split; last done.
        exists (car vsp_unit). by rewrite !vra_car_op_eq /= vsp_unit_op vsp_op_unit.
      - by apply auth_auth_valid.
      - by apply auth_auth_valid.
      - done. }
    iDestruct "w" as (γ) "[%in_ns [w [#oinv own]]]".
    iDestruct "own" as "[[[[[A U] F] S] L] K]".
    iDestruct (gsp_L_halves with "L") as "[L1 L2]".
    iDestruct ("w" with "[A S L1 f_init]") as "w".
    { iModIntro. iExists (GspState p ∅ ∅ t). iFrame "f_init". rewrite /gsp_tl /=. iFrame.
      iSplit.
      - iPureIntro. split_and!; [rewrite dom_empty_L; set_solver|done|done].
      - iSplit; [|by rewrite big_sepM_empty].
        iApply (proph_obs_impl with "Obs"). intros π Hrel. split; [|done].
        rewrite /gsp_total /gsp_virt /= !vsp_bigM_empty !vsp_op_unit fmap_empty right_id_L.
        done. }
    iModIntro. iModIntro. iFrame "w oe". iExists γ. by iFrame "∗#".
  Qed.
  (* end hide *)

  (** Allocation of an instance, with its settle mask [EB] and lock namespace [NL]. *)
  Lemma gsp_alloc E EB NL p t g :
    EB ## ↑NL → ↑NL ## (↑Nllft : coPset) →
    ⟨π, vsp_rel p t π⟩ -∗ ([∗ map] k ↦ v ∈ t, g k v) ={E}=∗
      ∃ γ, gsp_sto γ g EB NL ∗ gsp_own γ p.
  Proof.
    iIntros (HEB HNL) "#Obs f_init".
    iMod (gsp_alloc_main with "Obs f_init") as (γ) "(%Hγ & #I & #U & F & L & K)".
    iMod (inv_alloc gspON E (gsp_oinv γ g EB NL) with "[L]") as "#O".
    { iNext. iExists ∅. iFrame. by rewrite big_sepM_empty. }
    iMod (inv_alloc (NL .@ "lock") E (gsp_lock γ) with "[K]") as "#Lk"; [by iNext|].
    iModIntro. iExists γ. iFrame "F". iFrame "#". done.
  Qed.

  (** *** Guards *)

  (* begin hide *)
  Local Lemma gsp_guard_gen (X : iProp Σ) p (b : gmap K V) γ g EB NL (E : coPset)
    (HX : ∀ σ (W : iProp Σ), X ∧ (gsp_tl γ σ ∗ W) ⊢ ⌜gsp_sep σ p⌝)
    (is_in : γ ∈ E) (proph_E : ↑prophN ⊆ E)
    : proph_ctx -∗ gsp_sto γ g EB NL -∗ ⟨π, vsp_guards p b π⟩ -∗
      (X &&{ E }&&> ▷ [∗ map] k ↦ v ∈ b, g k v).
  Proof.
    iIntros "#PROPH (_ & _ & #oinv & _) #Hgd".
    iDestruct (guards_from_ownI _ _ E with "oinv") as "mg". { set_solver. }
    unfold gsp_inv_body.
    rewrite bi.later_exist.
    iDestruct (guards_true E X) as "gt".
    iDestruct (guards_transitive _ X True%I with "gt mg") as "gg".
    iDestruct (guards_strengthen_exists_with_lhs state X
      (λ σ, (▷ ⌜gsp_sep σ p⌝)%I)
      (λ σ, (▷ (gsp_tl γ σ ∗ [∗ map] k ↦ v ∈ σ.(st_t), g k v))%I)
      E 0
      with "[gg]") as "ggg".
    { iIntros (σ) "o".
      iAssert (▷ (X ∧ (gsp_tl γ σ ∗ [∗ map] k ↦ v ∈ σ.(st_t), g k v)))%I with "[o]" as "o".
      { iSplit; [iDestruct "o" as "[o _]"; by iNext|iDestruct "o" as "[_ o]"; done]. }
      iNext. iApply (HX with "o"). }
    { unfold guards. iFrame "gg". }
    iDestruct (guards_include_pers ⟨π, vsp_guards p b π⟩ with "Hgd ggg") as "ggg'".
    set RHS := ((∃ σ : state, ▷ (gsp_tl γ σ ∗ [∗ map] k ↦ v ∈ σ.(st_t), g k v) ∗
      ▷ ⌜gsp_sep σ p⌝) ∗ ⟨π, vsp_guards p b π⟩)%I.
    (* Either the guarded map is in the physical store, or the prophecy observations are
       contradictory. *)
    assert (RHS ⊣⊢ ((▷ ([∗ map] k ↦ v ∈ b, g k v) ∗ ▷(([∗ map] k ↦ v ∈ b, g k v) -∗
          ∃ σ : state, (gsp_tl γ σ ∗ [∗ map] k ↦ v ∈ σ.(st_t), g k v) ∗ ⌜gsp_sep σ p⌝))
          ∗ ⟨π, vsp_guards p b π⟩)
        ∨ (RHS ∗ ▷ ⟨π, False⟩)) as Equ.
    { iSplit.
      { iIntros "[r #G]". iDestruct "r" as (σ) "[r #Hsep]".
        iDestruct "r" as "[T t]".
        destruct (classic (b ⊆ σ.(st_t))) as [Hsub|Hnsub].
        - iLeft. iFrame "G". rewrite <- bi.later_sep. iNext.
          iEval (rewrite -(map_difference_union b σ.(st_t)) //) in "t".
          rewrite big_sepM_union; last by apply map_disjoint_difference_r.
          iDestruct "t" as "[fb fbz]".
          iFrame "fb".
          iIntros "fb".
          iExists σ.
          iFrame "T Hsep".
          iEval (rewrite -(map_difference_union b σ.(st_t)) //).
          rewrite big_sepM_union; last by apply map_disjoint_difference_r.
          iFrame.
        - iDestruct "T" as "(T1 & T2 & T3 & #Hwf & #Hobs & T4)".
          iRight. iSplitL.
          + iFrame "G". iExists σ. iFrame "T1 T2 T3 T4 Hwf Hobs Hsep t".
          + iNext. iDestruct "Hwf" as %Hwf. iDestruct "Hsep" as %Hsep.
            iDestruct (proph_obs_and with "Hobs G") as "O".
            iApply (proph_obs_impl with "O"). intros π [Hok Hg].
            by apply Hnsub, (gsp_guard_pure σ p b π). }
      { iIntros "[[[a b] $]|[$ _]]". iDestruct ("b" with "a") as "b".
        rewrite bi.later_exist. iDestruct "b" as (σ) "b". iExists σ.
        rewrite bi.later_sep. iFrame. } }
    iEval (rewrite Equ bi.or_comm) in "ggg'".
    iAssert ((RHS ∗ ▷ ⟨π, False⟩) &&{E}&&> False)%I as "Gf".
    { iDestruct (guards_weaken_sep_r E RHS (▷ ⟨π, False⟩) 0) as "f1".
      iDestruct (guards_remove_later ⟨π, False⟩ E _) as "f2".
      iDestruct (proph_obs_false_guard (λ _, False) (λ _ H, H) with "PROPH") as "f3".
      iDestruct (guards_weaken_mask _ E with "f3") as "f3'"; first done.
      iDestruct (guards_transitive with "f1 f2") as "f12".
      iApply (guards_transitive with "f12 f3'"). }
    iDestruct (guards_cancel_or_by_chaining with "ggg' Gf") as "ggg''".
    iDestruct (guards_weaken_rhs_sep_l with "ggg''") as "ggg3".
    iApply guards_weaken_rhs_sep_l. iFrame "ggg3".
  Qed.
  (* end hide *)

  (** SP-Guard: an owned element guards the components it guards in the protocol; a guard
      of a lent component is refuted (LND-excl). *)
  Lemma gsp_guard (p : P) (b : gmap K V) (γ : gname) (E : coPset) g EB NL
    (is_in : γ ∈ E) (proph_E : ↑prophN ⊆ E)
    : proph_ctx -∗ gsp_sto γ g EB NL -∗ ⟨π, vsp_guards p b π⟩ -∗
      (gsp_own γ p &&{ E }&&> ▷ [∗ map] k ↦ v ∈ b, g k v).
  Proof.
    apply gsp_guard_gen; [|done..]. intros σ W.
    iIntros "H". iDestruct (gsp_free_and γ p σ.(st_free) True%I with "[H]") as %[c Hc].
    { iSplit; [iDestruct "H" as "[$ _]"|iDestruct "H" as "[_ [[$ _] _]]"]. }
    iPureIntro. by apply (gsp_sep_free σ p c).
  Qed.

  (** A registered share guards the components it guards in the protocol. *)
  Lemma gsp_guard_reg (i : positive) (p : P) α (b : gmap K V) (γ : gname) (E : coPset) g EB NL
    (is_in : γ ∈ E) (proph_E : ↑prophN ⊆ E)
    : proph_ctx -∗ gsp_sto γ g EB NL -∗ ⟨π, vsp_guards p b π⟩ -∗
      (gsp_reg γ i p α &&{ E }&&> ▷ [∗ map] k ↦ v ∈ b, g k v).
  Proof.
    apply gsp_guard_gen; [|done..]. intros σ W.
    iIntros "H". iDestruct (gsp_sh_and γ i (GspShRec p α None) σ.(st_sh) True%I with "[H]") as %Hi.
    { iSplit; [iDestruct "H" as "[$ _]"|iDestruct "H" as "[_ [[_ [$ _]] _]]"]. }
    iPureIntro. exact (gsp_sep_sh σ i (GspShRec p α None) Hi).
  Qed.

  (** A registered share and an owned element together guard the components they guard in
      the protocol. *)
  Lemma gsp_guard_reg_own (i : positive) (ps p : P) α (b : gmap K V) (γ : gname) (E : coPset) g EB NL
    (is_in : γ ∈ E) (proph_E : ↑prophN ⊆ E)
    : proph_ctx -∗ gsp_sto γ g EB NL -∗ ⟨π, vsp_guards (vsp_op ps p) b π⟩ -∗
      (gsp_reg γ i ps α ∗ gsp_own γ p &&{ E }&&> ▷ [∗ map] k ↦ v ∈ b, g k v).
  Proof.
    apply gsp_guard_gen; [|done..]. intros σ W.
    iIntros "H".
    iDestruct (gsp_sh_and γ i (GspShRec ps α None) σ.(st_sh) True%I with "[H]") as %Hi.
    { iSplit; [iDestruct "H" as "[[$ _] _]"|iDestruct "H" as "[_ [[_ [$ _]] _]]"]. }
    iDestruct (gsp_free_and γ p σ.(st_free) True%I with "[H]") as %[c Hc].
    { iSplit; [iDestruct "H" as "[[_ $] _]"|iDestruct "H" as "[_ [[$ _] _]]"]. }
    iPureIntro. exact (gsp_sep_sh_free σ i _ p c Hi (eq_sym Hc)).
  Qed.

  (** Two lends of the same key are exclusive. *)
  Lemma gsp_lent_excl lz1 lz2 γ k κ1 κ2 (upd1 upd2 : V → P) :
    gsp_lent_gen lz1 γ k κ1 upd1 -∗ gsp_lent_gen lz2 γ k κ2 upd2 -∗ False.
  Proof. iIntros "(%r1 & _ & F1) (%r2 & _ & F2)". iApply (gsp_rec_excl with "F1 F2"). Qed.

  (** *** Exchanges *)

  (* begin hide *)
  Local Lemma apply_timeless_rhs2 (X Y Z U : iProp Σ) (ti: Timeless Z) :
    X ∧ (Y ∗ ▷ (Z ∗ U)) -∗ ◇ (X ∧ (Y ∗ Z ∗ ▷ U)).
  Proof.
    iIntros "l". rewrite bi.except_0_and. iSplit.
    { iDestruct "l" as "[l _]". iModIntro. iFrame. }
    iDestruct "l" as "[_ [l [lat0 lat2]]]". iMod "lat0" as "lat0". iModIntro. iFrame.
  Qed.

  Local Lemma gsp_tl_split γ σ :
    gsp_tl γ σ ⊣⊢ own γ (gF (● car σ.(st_free))) ∗
      (own γ (gS (● (Excl <$> σ.(st_sh) : gmap positive (excl (leibnizO shrec))))) ∗
       own γ (gL (●{#1/2} (Excl <$> σ.(st_L) : gmap K (excl (leibnizO lrec))))) ∗
       ⌜gsp_wf σ⌝ ∗ ⟨π, gsp_ok σ π⟩ ∗ [∗ map] k ↦ r ∈ σ.(st_L), gsp_alpha_ok σ.(st_sh) r).
  Proof. done. Qed.

  (* The update of [free] in an exchange: the frame [c] of the fragment [x] is chosen by
     the update. *)
  Local Lemma gsp_free_frame_update γ a x (R : P → P → Prop) :
    (∀ c, a = vsp_op x c → ∃ y, R c y) →
    own γ (gF (● car a)) -∗ own γ (gF (◯ car x)) ==∗
      ∃ c y, ⌜a = vsp_op x c ∧ R c y⌝ ∗ own γ (gF (● car (vsp_op y c))) ∗ own γ (gF (◯ car y)).
  Proof.
    iIntros (HR) "A F".
    iAssert (own γ (gF (● car a ⋅ ◯ car x))) with "[A F]" as "AF".
    { rewrite gF_op own_op. iFrame. }
    pose (Q := λ r : authUR (vra_carUR (vsp_vra K V P)), ∃ c y, car a = car x ⋅ c ∧
      (∃ y', y = car y' ∧ R (vra_val c) y') ∧ r = ● (y ⋅ c) ⋅ ◯ y).
    iMod (own_updateP (λ z, ∃ w, z = gF w ∧ Q w) with "AF") as (z) "[%Hz AF]".
    { apply gF_updateP.
      apply (vra_auth_frame_updateP _ (car a) (car x)
        (λ c y, ∃ y', y = car y' ∧ R (vra_val c) y')).
      intros [c] Hc. rewrite vra_car_op_eq in Hc. injection Hc as Hc.
      destruct (HR c Hc) as [y Hy]. exists (car y). eauto. }
    destruct Hz as (w & -> & [c] & y & Hc & (y' & -> & Hy) & ->).
    rewrite vra_car_op_eq in Hc. injection Hc as Hc.
    rewrite vra_car_op_eq gF_op own_op. iDestruct "AF" as "[A F]".
    iModIntro. iExists c, y'. by iFrame.
  Qed.
  (* end hide *)

  (* SP-Exchange (general form), with a guarded extra element [q]. The frame [r] given to
     [Choice] contains every registered share and every lender's element. *)
  Lemma gsp_exchange_with_extra_guard_general_with_later
      (p1 q: P) (b1: gmap K V) (Choice: P → gmap K V → P → gmap K V → Prop)
      (γ: gname) g EB NL (G: iProp Σ) E F n
    (choice_ex: ∀ r t1, (∃ π, vsp_rel (vsp_op (vsp_op p1 q) r) t1 π) →
        ∃ p2 b2, Choice r t1 p2 b2)
    (gname_in_f: γ ∈ F) (f_sub_e: F ⊆ E) (proph_in: ↑prophN ⊆ E)
    (γ_out: γ ∉ (↑prophN : coPset))
    : proph_ctx -∗ gsp_sto γ g EB NL -∗ (G &&{ F ; n }&&> gsp_own γ q) -∗
      ⟨π, ∀ r t1 p2 b2, Choice r t1 p2 b2 → vsp_rel (vsp_op (vsp_op p1 q) r) t1 π →
        ∃ t2, vsp_rel (vsp_op (vsp_op p2 q) r) t2 π
          ∧ t1 ##ₘ b1 ∧ t2 ##ₘ b2 ∧ t1 ∪ b1 = t2 ∪ b2⟩ -∗
      G -∗ gsp_own γ p1 -∗ ▷ ([∗ map] k ↦ v ∈ b1, g k v) ={ E, E ∖ (F ∪ ↑prophN) }=∗
      ▷^n (|={ E ∖ (F ∪ ↑prophN), E }=> ∃ r t1 p2 b2,
        ⌜ Choice r t1 p2 b2 ⌝ ∗ ⟨π, vsp_rel (vsp_op (vsp_op p1 q) r) t1 π⟩ ∗
        G ∗ gsp_own γ p2 ∗ ▷ ([∗ map] k ↦ v ∈ b2, g k v)).
  Proof.
    iIntros "#PROPH (_ & #ounit & #m & _) #gu #Hupd g p f".
    (* We open the protocol's invariant together with the prophecy invariant. *)
    iDestruct (guards_from_ownI _ _ {[ γ ]} with "m") as "mg0". { set_solver. }
    iDestruct (proph_ctx_guard with "PROPH") as "PG".
    iDestruct (guards_true_sep_mask_disjoint {[ γ ]} (↑prophN) 0 with "mg0 PG") as "mg1".
    { by apply disjoint_singleton_l. }
    iDestruct (guards_weaken_mask _ (F ∪ ↑prophN) with "mg1") as "mg". { set_solver. }
    iDestruct (guards_weaken_mask _ (F ∪ ↑prophN) with "gu") as "gu'". { set_solver. }
    iDestruct (guards_true (F ∪ ↑prophN) G) as "gt".
    iDestruct (guards_transitive _ G True%I with "gt mg") as "gg".
    iDestruct (lguards_weaken_later _ _ _ 0 n with "[gg]") as "ggg". { lia. }
    { iFrame "gg". }
    iDestruct (lguards_open_two_simultaneously G _ _ E (F ∪ ↑prophN) n with "ggg gu' g")
      as "opened".
    { set_solver. }
    iMod "opened" as (T) "[t [tinv [town back]]]".
    unfold gsp_inv_body.

    iAssert ((▷^n (◇ own γ (gF (◯ car q)) ∧ (
          ◇ (((▷ (∃ σ : state, gsp_tl γ σ ∗ [∗ map] k ↦ v ∈ σ.(st_t), g k v)) ∗ ▷ proph_inv -∗ T)
              ∗ proph_inv)
          ∗
          ◇ (∃ σ : state, ▷ (gsp_tl γ σ ∗ [∗ map] k ↦ v ∈ σ.(st_t), g k v))
          )))%I)
          with "[t tinv town]" as "x".
    { iSplit. { iDestruct ("town" with "t") as "town". iNext.
        iDestruct "town" as "[x y]". iFrame "x". }
        iDestruct ("tinv" with "t") as "[tinv back]". iNext.
        rewrite -bi.except_0_sep.
        iMod "tinv" as "[tinv >PI]". iMod "back".
        iMod (bi.later_exist_except_0 with "tinv") as (σ0) "tinv".
        iModIntro. iFrame "back PI". iExists σ0. iFrame "tinv".
    }

    iModIntro. iNext.

    rewrite <- bi.except_0_sep.
    rewrite <- bi.except_0_and.
    iMod "x" as "x".

    rewrite bi.sep_exist_l.
    rewrite bi.and_exist_l.
    iDestruct "x" as (σ) "x".
    iMod (apply_timeless_rhs2 with "x") as "x".
    (* the persistent parts of the invariant, and satisfiability *)
    iAssert (⌜gsp_wf σ⌝ ∗ ⟨π, gsp_ok σ π⟩ ∗
      ⌜∃ π0, gsp_ok σ π0 ∧ ∀ r t1 p2 b2, Choice r t1 p2 b2 →
         vsp_rel (vsp_op (vsp_op p1 q) r) t1 π0 →
         ∃ t2, vsp_rel (vsp_op (vsp_op p2 q) r) t2 π0
           ∧ t1 ##ₘ b1 ∧ t2 ##ₘ b2 ∧ t1 ∪ b1 = t2 ∪ b2⌝)%I as "#(%Hwf & #Hobs & %Hsat)".
    { iDestruct "x" as "[_ [[_ PI] [(_ & _ & _ & $ & #Hobs & _) _]]]". iFrame "Hobs".
      iDestruct (proph_obs_and with "Hobs Hupd") as "Hobs'".
      by iDestruct (proph_inv_obs_sat with "PI Hobs'") as %?. }

    iAssert (own γ (gF (◯ car q)) ∧ own γ (gF (● car σ.(st_free))) ∗
      ((((▷ (∃ σ : state, gsp_tl γ σ ∗ [∗ map] k ↦ v ∈ σ.(st_t), g k v)) ∗ ▷ proph_inv -∗ T)
        ∗ proph_inv)
        ∗ (own γ (gS (● (Excl <$> σ.(st_sh) : gmap positive (excl (leibnizO shrec))))) ∗
           own γ (gL (●{#1/2} (Excl <$> σ.(st_L) : gmap K (excl (leibnizO lrec))))) ∗
           ([∗ map] k ↦ r ∈ σ.(st_L), gsp_alpha_ok σ.(st_sh) r))
        ∗ ▷ ([∗ map] k ↦ v ∈ σ.(st_t), g k v)))%I with "[x]" as "x".
      { iSplit. { iDestruct "x" as "[x _]". iFrame. }
          iDestruct "x" as "[_ [x [(A & S & L & _ & _ & Al) z]]]". iFrame. }

    iDestruct (andsep_to_sepand_ucmra with "x") as "[x y]".
      { intros ????. apply gF_disj. }

    iDestruct (own_separates_out γ (gF (◯ car q)) (own γ (gF (◯ car q)) ∧
      ((((▷ (∃ σ : state, gsp_tl γ σ ∗ [∗ map] k ↦ v ∈ σ.(st_t), g k v)) ∗ ▷ proph_inv -∗ T)
        ∗ proph_inv)
        ∗ (own γ (gS (● (Excl <$> σ.(st_sh) : gmap positive (excl (leibnizO shrec))))) ∗
           own γ (gL (●{#1/2} (Excl <$> σ.(st_L) : gmap K (excl (leibnizO lrec))))) ∗
           ([∗ map] k ↦ r ∈ σ.(st_L), gsp_alpha_ok σ.(st_sh) r))
        ∗ ▷ ([∗ map] k ↦ v ∈ σ.(st_t), g k v))) with "[y]") as "[y z]".
      { iFrame "y". iIntros "[k _]". iFrame. }

    iAssert (gsp_own γ (vsp_op p1 q)) with "[p y]" as "own_p_q".
    { iApply gsp_own_op. iFrame. }
    destruct Hsat as (π0 & Hok0 & Himp0).
    iMod (gsp_free_frame_update γ σ.(st_free) (vsp_op p1 q)
      (λ c y, ∃ p2 b2, y = vsp_op p2 q ∧ Choice (vsp_op c (gsp_rest σ)) (gsp_virt σ) p2 b2)
      with "x own_p_q") as (c y [Hc (p2 & b2 & -> & Hch)]) "[x own_p_q]".
    { intros c Hc. destruct (choice_ex (vsp_op c (gsp_rest σ)) (gsp_virt σ)) as (p2 & b2 & ?).
      { exists π0. rewrite -gsp_total_free //. apply Hok0. }
      eauto. }
    iDestruct (gsp_own_op γ p2 q with "own_p_q") as "[p q]".
    iDestruct ("z" with "q") as "[_ z]".
    iDestruct "z" as "[[g PI] [[S [L Al]] fi]]".

    have Hrel0 : vsp_rel (vsp_op (vsp_op p1 q) (vsp_op c (gsp_rest σ))) (gsp_virt σ) π0.
    { rewrite -gsp_total_free //. apply Hok0. }
    destruct (Himp0 _ _ p2 b2 Hch Hrel0) as (t2 & Hrel2 & Hd1 & Hd2 & Heq).
    destruct (gsp_exchange_pure σ (vsp_op p1 q) (vsp_op p2 q) c b1 b2 t2 π0 Hc Hwf Hok0 Hrel2
      Hd1 Hd2 Heq) as (_ & Hwf' & Hd1' & Hd2' & Heq').

    iDestruct (bi.later_sep with "[fi f]") as "f_op". { iFrame "fi". iFrame "f". }
    rewrite -big_sepM_union //.
    rewrite Heq'.
    rewrite big_sepM_union //.
    iDestruct "f_op" as "[fi fb]".

    iAssert ((▷ ∃ σ : state, gsp_tl γ σ ∗ [∗ map] k ↦ v ∈ σ.(st_t), g k v)%I)
          with "[x S L Al fi]" as "inv_to_return".
    { iModIntro.
      iExists (GspState (vsp_op (vsp_op p2 q) c) σ.(st_sh) σ.(st_L) (t2 ∖ gsp_lentW σ)).
      iFrame "fi". rewrite /gsp_tl /=. iFrame "x S L Al". iSplit; [done|].
      iDestruct (proph_obs_and with "Hobs Hupd") as "Hobs'".
      iApply (proph_obs_impl with "Hobs'").
      intros π [Hok Himp].
      have Hrel : vsp_rel (vsp_op (vsp_op p1 q) (vsp_op c (gsp_rest σ))) (gsp_virt σ) π.
      { rewrite -gsp_total_free //. apply Hok. }
      destruct (Himp _ _ p2 b2 Hch Hrel) as (t2' & Hrel2' & Hd1'' & Hd2'' & Heq'').
      have Ht2 : t2' = t2.
      { by rewrite -(map_union_disjoint_difference t2' b2) // -Heq'' Heq
          map_union_disjoint_difference. }
      subst t2'.
      by destruct (gsp_exchange_pure σ (vsp_op p1 q) (vsp_op p2 q) c b1 b2 t2 π Hc Hwf Hok Hrel2'
        Hd1'' Hd2'' Heq'') as (? & _). }
    iDestruct ("g" with "[$inv_to_return $PI]") as "g".
    iMod ("back" with "g") as "g".
    iModIntro. iExists (vsp_op c (gsp_rest σ)), (gsp_virt σ), p2, b2. iFrame "∗%".
    iApply (proph_obs_impl with "Hobs"). intros π Hok. rewrite -gsp_total_free //. apply Hok.
  Qed.
  Lemma gsp_exchange_general
      (p1: P) (b1: gmap K V) (Choice: P → gmap K V → P → gmap K V → Prop)
      (γ: gname) g EB NL E
    (choice_ex: ∀ r t1, (∃ π, vsp_rel (vsp_op p1 r) t1 π) → ∃ p2 b2, Choice r t1 p2 b2)
    (gname_in_e: γ ∈ E) (proph_in: ↑prophN ⊆ E ∖ {[ γ ]})
    : proph_ctx -∗ gsp_sto γ g EB NL -∗
      ⟨π, ∀ r t1 p2 b2, Choice r t1 p2 b2 → vsp_rel (vsp_op p1 r) t1 π →
        ∃ t2, vsp_rel (vsp_op p2 r) t2 π ∧ t1 ##ₘ b1 ∧ t2 ##ₘ b2 ∧ t1 ∪ b1 = t2 ∪ b2⟩ -∗
      gsp_own γ p1 -∗ ▷ ([∗ map] k ↦ v ∈ b1, g k v) ={ E }=∗
      ∃ r t1 p2 b2, ⌜ Choice r t1 p2 b2 ⌝ ∗ ⟨π, vsp_rel (vsp_op p1 r) t1 π⟩ ∗
        gsp_own γ p2 ∗ ▷ ([∗ map] k ↦ v ∈ b2, g k v).
  Proof.
    iIntros "#PROPH #Hsto #Hupd p f".
    iDestruct (gsp_own_unit with "Hsto") as "#u".
    iDestruct (guards_include_pers_simple (gsp_own γ vsp_unit) {[ γ ]} 0 with "u") as "gu".
    iMod (gsp_exchange_with_extra_guard_general_with_later p1 vsp_unit b1 Choice γ g EB NL True%I
      E {[ γ ]} 0 with "PROPH Hsto gu [] [] p f") as "J".
    { intros r t1. rewrite vsp_op_unit. apply choice_ex. }
    { set_solver. } { set_solver. } { set_solver. } { set_solver. }
    { iApply (proph_obs_impl with "Hupd"). intros π Himp r t1 p2 b2.
      rewrite !vsp_op_unit. apply Himp. }
    { done. }
    iMod "J" as (r t1 p2 b2) "(% & Hobs & _ & p & f)".
    iModIntro. iExists r, t1, p2, b2. rewrite vsp_op_unit. by iFrame.
  Qed.

  (* SP-Exchange *)

  Lemma gsp_exchange
    (p1 p2: P) (b1 b2: gmap K V) (γ: gname) g EB NL E
    (gname_in_e: γ ∈ E) (proph_in: ↑prophN ⊆ E ∖ {[ γ ]})
    : proph_ctx -∗ gsp_sto γ g EB NL -∗ ⟨π, vsp_exchanges p1 b1 p2 b2 π⟩ -∗
        gsp_own γ p1 -∗ ▷ ([∗ map] k ↦ v ∈ b1, g k v) ={ E }=∗
        gsp_own γ p2 ∗ ▷ ([∗ map] k ↦ v ∈ b2, g k v).
  Proof.
    iIntros "#PROPH #Hsto #Hexch p f".
    iMod (gsp_exchange_general p1 b1 (λ _ _ p2' b2', p2' = p2 ∧ b2' = b2) with "PROPH Hsto [] p f")
      as (r t1 p2' b2') "([-> ->] & _ & $ & $)"; [eauto|done|done| |done].
    iApply (proph_obs_impl with "Hexch"). intros π Hexch r t1 p2' b2' [-> ->].
    apply Hexch.
  Qed.

  Lemma gsp_exchange_nondeterministic
    (p1: P) (b1: gmap K V) (output_ok: P → gmap K V → Prop)
    (fsel: P → gmap K V → P * gmap K V * gmap K V) (γ: gname) g EB NL E
    (gname_in_e: γ ∈ E) (proph_in: ↑prophN ⊆ E ∖ {[ γ ]})
    : proph_ctx -∗ gsp_sto γ g EB NL -∗
        ⟨π, vsp_exchanges_nondeterministic p1 b1 output_ok fsel π⟩ -∗
        gsp_own γ p1 -∗ ▷ ([∗ map] k ↦ v ∈ b1, g k v) ={ E }=∗
          ∃ p2 b2 , ⌜ output_ok p2 b2 ⌝ ∗ gsp_own γ p2 ∗ ▷ ([∗ map] k ↦ v ∈ b2, g k v).
  Proof.
    iIntros "#PROPH #Hsto #Hexch p f".
    iMod (gsp_exchange_general p1 b1 (λ r t1 p2 b2, p2 = (fsel r t1).1.1 ∧ b2 = (fsel r t1).1.2)
      with "PROPH Hsto [] p f") as (r t1 p2 b2) "([-> ->] & #Hrel & p & f)";
      [eauto|done|done| |].
    { iApply (proph_obs_impl with "Hexch"). intros π Hexch r t1 p2 b2 [-> ->] Hrel.
      destruct (Hexch r t1 Hrel) as (_ & ? & ? & ? & ?). by exists (fsel r t1).2. }
    iDestruct (proph_obs_and with "Hexch Hrel") as "Hok".
    iMod (proph_obs_sat with "PROPH Hok") as %(π0 & Hexch0 & Hrel0); first set_solver.
    destruct (Hexch0 r t1 Hrel0) as (Hok & _).
    iModIntro. iExists _, _. by iFrame.
  Qed.

  (* SP-Deposit *)

  Lemma gsp_deposit
      (p1 p2: P) (b1: gmap K V) (γ: gname) g EB NL E
      (gname_in_e: γ ∈ E) (proph_in: ↑prophN ⊆ E ∖ {[ γ ]})
      : proph_ctx -∗ gsp_sto γ g EB NL -∗ ⟨π, vsp_deposits p1 b1 p2 π⟩ -∗
          gsp_own γ p1 -∗ ▷ ([∗ map] k ↦ v ∈ b1, g k v) ={ E }=∗ gsp_own γ p2.
  Proof.
    iIntros "#PROPH #Hsto #Hdep p f".
    iMod (gsp_exchange p1 p2 b1 ∅ γ g EB NL E gname_in_e proph_in with "PROPH Hsto [] p f")
      as "[$ _]".
    { iApply (proph_obs_impl with "Hdep"). intros π. apply vsp_deposits_exchanges. }
    done.
  Qed.

  (* SP-Withdraw *)

  Lemma gsp_withdraw
      (p1 p2: P) (b2: gmap K V) (γ: gname) g EB NL E
      (gname_in_e: γ ∈ E) (proph_in: ↑prophN ⊆ E ∖ {[ γ ]})
      : proph_ctx -∗ gsp_sto γ g EB NL -∗ ⟨π, vsp_withdraws p1 p2 b2 π⟩ -∗
          gsp_own γ p1 ={ E }=∗ gsp_own γ p2 ∗ ▷ ([∗ map] k ↦ v ∈ b2, g k v).
  Proof.
    iIntros "#PROPH #Hsto #Hw p".
    iMod (gsp_exchange p1 p2 ∅ b2 γ g EB NL E gname_in_e proph_in with "PROPH Hsto [] p []") as "$".
    { iApply (proph_obs_impl with "Hw"). intros π. apply vsp_withdraws_exchanges. }
    { by rewrite big_sepM_empty. }
    done.
  Qed.

  (* SP-Update *)

  Lemma gsp_update
      (p1 p2: P) (γ: gname) g EB NL E
      (gname_in_e: γ ∈ E) (proph_in: ↑prophN ⊆ E ∖ {[ γ ]})
      : proph_ctx -∗ gsp_sto γ g EB NL -∗ ⟨π, vsp_updates p1 p2 π⟩ -∗
          gsp_own γ p1 ={ E }=∗ gsp_own γ p2.
  Proof.
    iIntros "#PROPH #Hsto #Hupd p".
    iMod (gsp_exchange p1 p2 ∅ ∅ γ g EB NL E gname_in_e proph_in with "PROPH Hsto [] p []")
      as "[$ _]".
    { iApply (proph_obs_impl with "Hupd"). intros π. apply vsp_updates_exchanges. }
    { by rewrite big_sepM_empty. }
    done.
  Qed.

  (* SP-Exchange with an extra (shared) element *)

  Lemma gsp_exchange_with_extra_guard_with_later
    (p1 p2 q: P) (b1 b2: gmap K V) (γ: gname) g EB NL (G: iProp Σ) E F n
    (gname_in_f: γ ∈ F) (f_sub_e: F ⊆ E) (proph_in: ↑prophN ⊆ E)
    (γ_out: γ ∉ (↑prophN : coPset))
    : proph_ctx -∗ gsp_sto γ g EB NL -∗ (G &&{ F ; n }&&> gsp_own γ q) -∗
      ⟨π, vsp_exchanges (vsp_op p1 q) b1 (vsp_op p2 q) b2 π⟩ -∗
      G -∗ gsp_own γ p1 -∗ ▷ ([∗ map] k ↦ v ∈ b1, g k v) ={ E, E ∖ (F ∪ ↑prophN) }=∗
      ▷^n (|={ E ∖ (F ∪ ↑prophN), E }=> G ∗ gsp_own γ p2 ∗ ▷ ([∗ map] k ↦ v ∈ b2, g k v)).
  Proof.
    iIntros "#PROPH #Hsto #Hg #Hexch G p f".
    iMod (gsp_exchange_with_extra_guard_general_with_later p1 q b1
      (λ _ _ p2' b2', p2' = p2 ∧ b2' = b2) with "PROPH Hsto Hg [] G p f") as "J";
      [eauto|done|done|done|done| |].
    { iApply (proph_obs_impl with "Hexch"). intros π Hexch r t1 p2' b2' [-> ->].
      apply Hexch. }
    iModIntro. iNext.
    iMod "J" as (r t1 p2' b2') "([-> ->] & _ & $ & $ & $)". done.
  Qed.

  (** Here [fsel] chooses the new _combined_ element [p2 ⋅ q]. The element [p2] itself is
      chosen classically: any [p2] with [(fsel r t1).1.1 = p2 ⋅ q] will do, and the
      prophetic precondition guarantees that one exists. *)
  Lemma gsp_exchange_with_extra_guard_nondeterministic_with_later
    (p1 q: P) (b1: gmap K V) (output_ok: P → gmap K V → Prop)
    (fsel: P → gmap K V → P * gmap K V * gmap K V) (γ: gname) g EB NL (G: iProp Σ) E F n
    (gname_in_f: γ ∈ F) (f_sub_e: F ⊆ E) (proph_in: ↑prophN ⊆ E)
    (γ_out: γ ∉ (↑prophN : coPset))
    : proph_ctx -∗ gsp_sto γ g EB NL -∗ (G &&{ F ; n }&&> gsp_own γ q) -∗
      ⟨π, vsp_exchanges_nondeterministic (vsp_op p1 q) b1
        (λ p2_q b2 , ∃ p2 , p2_q = vsp_op p2 q ∧ output_ok p2 b2) fsel π⟩ -∗
      G -∗ gsp_own γ p1 -∗ ▷ ([∗ map] k ↦ v ∈ b1, g k v) ={ E, E ∖ (F ∪ ↑prophN) }=∗
      ▷^n (|={ E ∖ (F ∪ ↑prophN), E }=> ∃ p2 b2, ⌜ output_ok p2 b2 ⌝ ∗
        G ∗ gsp_own γ p2 ∗ ▷ ([∗ map] k ↦ v ∈ b2, g k v)).
  Proof.
    iIntros "#PROPH #Hsto #Hg #Hexch G p f".
    iMod (gsp_exchange_with_extra_guard_general_with_later p1 q b1
      (λ r t1 p2 b2, b2 = (fsel r t1).1.2 ∧
        ((∃ p2', (fsel r t1).1.1 = vsp_op p2' q ∧ output_ok p2' b2) →
          (fsel r t1).1.1 = vsp_op p2 q ∧ output_ok p2 b2))
      with "PROPH Hsto Hg [] G p f") as "J";
      [|done|done|done|done| |].
    { intros r t1 _.
      destruct (classic (∃ p2', (fsel r t1).1.1 = vsp_op p2' q ∧ output_ok p2' (fsel r t1).1.2))
        as [[p2 Hp2]|Hn].
      - exists p2, (fsel r t1).1.2. split; first done. by intros _.
      - exists vsp_unit, (fsel r t1).1.2. split; first done. intros Hex. by destruct Hn. }
    { iApply (proph_obs_impl with "Hexch"). intros π Hexch r t1 p2 b2 [-> Hc] Hrel.
      destruct (Hexch r t1 Hrel) as (Hok & Hrel2 & ? & ? & ?).
      destruct (Hc Hok) as [Hp2 _]. exists (fsel r t1).2. rewrite -Hp2. by split_and!. }
    iModIntro. iNext.
    iMod "J" as (r t1 p2 b2) "([-> %Hc] & #Hrel & G & p & f)".
    iDestruct (proph_obs_and with "Hexch Hrel") as "Hok".
    iMod (proph_obs_sat with "PROPH Hok") as %(π0 & Hexch0 & Hrel0); first set_solver.
    destruct (Hexch0 r t1 Hrel0) as (Hok & _).
    destruct (Hc Hok) as [_ Hok2].
    iModIntro. iExists p2, _. by iFrame.
  Qed.

  (* SP-Valid *)

  Lemma gsp_validate_with_extra_guard_with_later
    (p1 q: P) (γ: gname) g EB NL (G: iProp Σ) E F n
    (gname_in_f: γ ∈ F) (f_sub_e: F ⊆ E) (proph_in: ↑prophN ⊆ E)
    (γ_out: γ ∉ (↑prophN : coPset))
    : proph_ctx -∗ gsp_sto γ g EB NL -∗ (G &&{ F ; n }&&> gsp_own γ q) -∗
      G -∗ gsp_own γ p1 ={ E, E ∖ (F ∪ ↑prophN) }=∗
      ▷^n (|={ E ∖ (F ∪ ↑prophN), E }=> ∃ r t, ⟨π, vsp_rel (vsp_op (vsp_op p1 q) r) t π⟩ ∗
        G ∗ gsp_own γ p1).
  Proof.
    iIntros "#PROPH #Hsto #Hg G p".
    iMod (gsp_exchange_with_extra_guard_general_with_later p1 q ∅
      (λ _ _ p2 b2, p2 = p1 ∧ b2 = ∅) with "PROPH Hsto Hg [] G p []") as "J";
      [eauto|done|done|done|done| | |].
    { iApply proph_obs_true. intros π r t1 p2 b2 [-> ->] Hrel.
      exists t1. split_and!; [done|apply map_disjoint_empty_r..|done]. }
    { by rewrite big_sepM_empty. }
    iModIntro. iNext.
    iMod "J" as (r t1 p2 b2) "([-> ->] & Hobs & G & p & _)".
    iModIntro. iExists r, t1. by iFrame.
  Qed.

  (** SP-Exchange (general form), with a guarded registered share [q] as extra element. *)
  Lemma gsp_exchange_with_extra_reg_guard_general_with_later
      (i : positive) α (p1 q: P) (b1: gmap K V) (Choice: P → gmap K V → P → gmap K V → Prop)
      (γ: gname) g EB NL (G: iProp Σ) E F n
    (choice_ex: ∀ r t1, (∃ π, vsp_rel (vsp_op (vsp_op p1 q) r) t1 π) →
        ∃ p2 b2, Choice r t1 p2 b2)
    (gname_in_f: γ ∈ F) (f_sub_e: F ⊆ E) (proph_in: ↑prophN ⊆ E)
    (γ_out: γ ∉ (↑prophN : coPset))
    : proph_ctx -∗ gsp_sto γ g EB NL -∗ (G &&{ F ; n }&&> gsp_reg γ i q α) -∗
      ⟨π, ∀ r t1 p2 b2, Choice r t1 p2 b2 → vsp_rel (vsp_op (vsp_op p1 q) r) t1 π →
        ∃ t2, vsp_rel (vsp_op (vsp_op p2 q) r) t2 π
          ∧ t1 ##ₘ b1 ∧ t2 ##ₘ b2 ∧ t1 ∪ b1 = t2 ∪ b2⟩ -∗
      G -∗ gsp_own γ p1 -∗ ▷ ([∗ map] k ↦ v ∈ b1, g k v) ={ E, E ∖ (F ∪ ↑prophN) }=∗
      ▷^n (|={ E ∖ (F ∪ ↑prophN), E }=> ∃ r t1 p2 b2,
        ⌜ Choice r t1 p2 b2 ⌝ ∗ ⟨π, vsp_rel (vsp_op (vsp_op p1 q) r) t1 π⟩ ∗
        G ∗ gsp_own γ p2 ∗ ▷ ([∗ map] k ↦ v ∈ b2, g k v)).
  Proof.
    iIntros "#PROPH (_ & #ounit & #m & _) #gu #Hupd g p f".
    (* We open the protocol's invariant together with the prophecy invariant. *)
    iDestruct (guards_from_ownI _ _ {[ γ ]} with "m") as "mg0". { set_solver. }
    iDestruct (proph_ctx_guard with "PROPH") as "PG".
    iDestruct (guards_true_sep_mask_disjoint {[ γ ]} (↑prophN) 0 with "mg0 PG") as "mg1".
    { by apply disjoint_singleton_l. }
    iDestruct (guards_weaken_mask _ (F ∪ ↑prophN) with "mg1") as "mg". { set_solver. }
    iDestruct (guards_weaken_mask _ (F ∪ ↑prophN) with "gu") as "gu'". { set_solver. }
    iDestruct (guards_true (F ∪ ↑prophN) G) as "gt".
    iDestruct (guards_transitive _ G True%I with "gt mg") as "gg".
    iDestruct (lguards_weaken_later _ _ _ 0 n with "[gg]") as "ggg". { lia. }
    { iFrame "gg". }
    iDestruct (lguards_open_two_simultaneously G _ _ E (F ∪ ↑prophN) n with "ggg gu' g")
      as "opened".
    { set_solver. }
    iMod "opened" as (T) "[t [tinv [town back]]]".
    unfold gsp_inv_body.

    iAssert ((▷^n (◇ gsp_reg γ i q α ∧ (
          ◇ (((▷ (∃ σ : state, gsp_tl γ σ ∗ [∗ map] k ↦ v ∈ σ.(st_t), g k v)) ∗ ▷ proph_inv -∗ T)
              ∗ proph_inv)
          ∗
          ◇ (∃ σ : state, ▷ (gsp_tl γ σ ∗ [∗ map] k ↦ v ∈ σ.(st_t), g k v))
          )))%I)
          with "[t tinv town]" as "x".
    { iSplit. { iDestruct ("town" with "t") as "town". iNext.
        iDestruct "town" as "[x y]". iFrame "x". }
        iDestruct ("tinv" with "t") as "[tinv back]". iNext.
        rewrite -bi.except_0_sep.
        iMod "tinv" as "[tinv >PI]". iMod "back".
        iMod (bi.later_exist_except_0 with "tinv") as (σ0) "tinv".
        iModIntro. iFrame "back PI". iExists σ0. iFrame "tinv".
    }

    iModIntro. iNext.

    rewrite <- bi.except_0_sep.
    rewrite <- bi.except_0_and.
    iMod "x" as "x".

    rewrite bi.sep_exist_l.
    rewrite bi.and_exist_l.
    iDestruct "x" as (σ) "x".
    iMod (apply_timeless_rhs2 with "x") as "x".
    (* the persistent parts of the invariant, and satisfiability *)
    iAssert (⌜gsp_wf σ⌝ ∗ ⟨π, gsp_ok σ π⟩ ∗
      ⌜∃ π0, gsp_ok σ π0 ∧ ∀ r t1 p2 b2, Choice r t1 p2 b2 →
         vsp_rel (vsp_op (vsp_op p1 q) r) t1 π0 →
         ∃ t2, vsp_rel (vsp_op (vsp_op p2 q) r) t2 π0
           ∧ t1 ##ₘ b1 ∧ t2 ##ₘ b2 ∧ t1 ∪ b1 = t2 ∪ b2⌝)%I as "#(%Hwf & #Hobs & %Hsat)".
    { iDestruct "x" as "[_ [[_ PI] [(_ & _ & _ & $ & #Hobs & _) _]]]". iFrame "Hobs".
      iDestruct (proph_obs_and with "Hobs Hupd") as "Hobs'".
      by iDestruct (proph_inv_obs_sat with "PI Hobs'") as %?. }

    iAssert ⌜σ.(st_sh) !! i = Some (GspShRec q α None)⌝%I as %Hi.
    { iApply (gsp_sh_and γ i _ σ.(st_sh) True%I).
      iSplit; [iDestruct "x" as "[$ _]"|iDestruct "x" as "[_ [_ [(_ & $ & _) _]]]"]. }
    iDestruct "x" as "[_ [Y [(x & S & L & _ & _ & Al) fi]]]".
    iAssert (((((▷ (∃ σ : state, gsp_tl γ σ ∗ [∗ map] k ↦ v ∈ σ.(st_t), g k v)) ∗ ▷ proph_inv -∗ T)
        ∗ proph_inv)
        ∗ ((own γ (gS (● (Excl <$> σ.(st_sh) : gmap positive (excl (leibnizO shrec))))) ∗
           own γ (gL (●{#1/2} (Excl <$> σ.(st_L) : gmap K (excl (leibnizO lrec))))) ∗
           ([∗ map] k ↦ r ∈ σ.(st_L), gsp_alpha_ok σ.(st_sh) r))
        ∗ ▷ ([∗ map] k ↦ v ∈ σ.(st_t), g k v))))%I with "[Y S L Al fi]" as "z".
    { iFrame. }
    have Hq : ∀ c, vsp_op (vsp_op p1 q) (vsp_op (vsp_op c (vsp_bigM sh_p (delete i σ.(st_sh))))
        (vsp_bigM lr_pm σ.(st_L))) = vsp_op p1 (vsp_op c (gsp_rest σ)).
    { intros c. rewrite /gsp_rest (vsp_bigM_delete _ σ.(st_sh) i _ Hi) /=. vsp_ac. }
    have Hq2 : ∀ c p2, vsp_op (vsp_op p2 q) (vsp_op (vsp_op c (vsp_bigM sh_p (delete i σ.(st_sh))))
        (vsp_bigM lr_pm σ.(st_L))) = vsp_op p2 (vsp_op c (gsp_rest σ)).
    { intros c p2. rewrite /gsp_rest (vsp_bigM_delete _ σ.(st_sh) i _ Hi) /=. vsp_ac. }
    destruct Hsat as (π0 & Hok0 & Himp0).
    iMod (gsp_free_frame_update γ σ.(st_free) p1
      (λ c y, ∃ p2 b2, y = p2 ∧ Choice (vsp_op (vsp_op c (vsp_bigM sh_p (delete i σ.(st_sh))))
        (vsp_bigM lr_pm σ.(st_L))) (gsp_virt σ) p2 b2)
      with "x p") as (c y [Hc (p2 & b2 & -> & Hch)]) "[x p]".
    { intros c Hc. destruct (choice_ex (vsp_op (vsp_op c (vsp_bigM sh_p (delete i σ.(st_sh))))
        (vsp_bigM lr_pm σ.(st_L))) (gsp_virt σ)) as (p2 & b2 & ?).
      { exists π0. rewrite Hq -gsp_total_free //. apply Hok0. }
      eauto. }
    iDestruct "z" as "[[g PI] [[S [L Al]] fi]]".

    have Hrel0 := proj1 Hok0. rewrite (gsp_total_free σ p1 c Hc) -Hq in Hrel0.
    destruct (Himp0 _ _ p2 b2 Hch Hrel0) as (t2 & Hrel2 & Hd1 & Hd2 & Heq).
    rewrite Hq2 in Hrel2.
    destruct (gsp_exchange_pure σ p1 p2 c b1 b2 t2 π0 Hc Hwf Hok0 Hrel2
      Hd1 Hd2 Heq) as (_ & Hwf' & Hd1' & Hd2' & Heq').

    iDestruct (bi.later_sep with "[fi f]") as "f_op". { iFrame "fi". iFrame "f". }
    rewrite -big_sepM_union //.
    rewrite Heq'.
    rewrite big_sepM_union //.
    iDestruct "f_op" as "[fi fb]".

    iAssert ((▷ ∃ σ : state, gsp_tl γ σ ∗ [∗ map] k ↦ v ∈ σ.(st_t), g k v)%I)
          with "[x S L Al fi]" as "inv_to_return".
    { iModIntro.
      iExists (GspState (vsp_op p2 c) σ.(st_sh) σ.(st_L) (t2 ∖ gsp_lentW σ)).
      iFrame "fi". rewrite /gsp_tl /=. iFrame "x S L Al". iSplit; [done|].
      iDestruct (proph_obs_and with "Hobs Hupd") as "Hobs'".
      iApply (proph_obs_impl with "Hobs'").
      intros π [Hok Himp].
      have Hrel := proj1 Hok. rewrite (gsp_total_free σ p1 c Hc) -Hq in Hrel.
      destruct (Himp _ _ p2 b2 Hch Hrel) as (t2' & Hrel2' & Hd1'' & Hd2'' & Heq'').
      rewrite Hq2 in Hrel2'.
      have Ht2 : t2' = t2.
      { by rewrite -(map_union_disjoint_difference t2' b2) // -Heq'' Heq
          map_union_disjoint_difference. }
      subst t2'.
      by destruct (gsp_exchange_pure σ p1 p2 c b1 b2 t2 π Hc Hwf Hok Hrel2'
        Hd1'' Hd2'' Heq'') as (? & _). }
    iDestruct ("g" with "[$inv_to_return $PI]") as "g".
    iMod ("back" with "g") as "g".
    iModIntro. iExists (vsp_op (vsp_op c (vsp_bigM sh_p (delete i σ.(st_sh)))) (vsp_bigM lr_pm σ.(st_L))),
      (gsp_virt σ), p2, b2. iFrame "∗%".
    iApply (proph_obs_impl with "Hobs"). intros π Hok. rewrite Hq -gsp_total_free //. apply Hok.
  Qed.
  (* SP-Exchange with a registered share as extra element *)

  Lemma gsp_exchange_with_extra_reg_guard_with_later
    (i : positive) α (p1 p2 q: P) (b1 b2: gmap K V) (γ: gname) g EB NL (G: iProp Σ) E F n
    (gname_in_f: γ ∈ F) (f_sub_e: F ⊆ E) (proph_in: ↑prophN ⊆ E)
    (γ_out: γ ∉ (↑prophN : coPset))
    : proph_ctx -∗ gsp_sto γ g EB NL -∗ (G &&{ F ; n }&&> gsp_reg γ i q α) -∗
      ⟨π, vsp_exchanges (vsp_op p1 q) b1 (vsp_op p2 q) b2 π⟩ -∗
      G -∗ gsp_own γ p1 -∗ ▷ ([∗ map] k ↦ v ∈ b1, g k v) ={ E, E ∖ (F ∪ ↑prophN) }=∗
      ▷^n (|={ E ∖ (F ∪ ↑prophN), E }=> G ∗ gsp_own γ p2 ∗ ▷ ([∗ map] k ↦ v ∈ b2, g k v)).
  Proof.
    iIntros "#PROPH #Hsto #Hg #Hexch G p f".
    iMod (gsp_exchange_with_extra_reg_guard_general_with_later i α p1 q b1
      (λ _ _ p2' b2', p2' = p2 ∧ b2' = b2) with "PROPH Hsto Hg [] G p f") as "J";
      [eauto|done|done|done|done| |].
    { iApply (proph_obs_impl with "Hexch"). intros π Hexch r t1 p2' b2' [-> ->].
      apply Hexch. }
    iModIntro. iNext.
    iMod "J" as (r t1 p2' b2') "([-> ->] & _ & $ & $ & $)". done.
  Qed.

  (** Here [fsel] chooses the new _combined_ element [p2 ⋅ q]. The element [p2] itself is
      chosen classically: any [p2] with [(fsel r t1).1.1 = p2 ⋅ q] will do, and the
      prophetic precondition guarantees that one exists. *)
  Lemma gsp_exchange_with_extra_reg_guard_nondeterministic_with_later
    (i : positive) α (p1 q: P) (b1: gmap K V) (output_ok: P → gmap K V → Prop)
    (fsel: P → gmap K V → P * gmap K V * gmap K V) (γ: gname) g EB NL (G: iProp Σ) E F n
    (gname_in_f: γ ∈ F) (f_sub_e: F ⊆ E) (proph_in: ↑prophN ⊆ E)
    (γ_out: γ ∉ (↑prophN : coPset))
    : proph_ctx -∗ gsp_sto γ g EB NL -∗ (G &&{ F ; n }&&> gsp_reg γ i q α) -∗
      ⟨π, vsp_exchanges_nondeterministic (vsp_op p1 q) b1
        (λ p2_q b2 , ∃ p2 , p2_q = vsp_op p2 q ∧ output_ok p2 b2) fsel π⟩ -∗
      G -∗ gsp_own γ p1 -∗ ▷ ([∗ map] k ↦ v ∈ b1, g k v) ={ E, E ∖ (F ∪ ↑prophN) }=∗
      ▷^n (|={ E ∖ (F ∪ ↑prophN), E }=> ∃ p2 b2, ⌜ output_ok p2 b2 ⌝ ∗
        G ∗ gsp_own γ p2 ∗ ▷ ([∗ map] k ↦ v ∈ b2, g k v)).
  Proof.
    iIntros "#PROPH #Hsto #Hg #Hexch G p f".
    iMod (gsp_exchange_with_extra_reg_guard_general_with_later i α p1 q b1
      (λ r t1 p2 b2, b2 = (fsel r t1).1.2 ∧
        ((∃ p2', (fsel r t1).1.1 = vsp_op p2' q ∧ output_ok p2' b2) →
          (fsel r t1).1.1 = vsp_op p2 q ∧ output_ok p2 b2))
      with "PROPH Hsto Hg [] G p f") as "J";
      [|done|done|done|done| |].
    { intros r t1 _.
      destruct (classic (∃ p2', (fsel r t1).1.1 = vsp_op p2' q ∧ output_ok p2' (fsel r t1).1.2))
        as [[p2 Hp2]|Hn].
      - exists p2, (fsel r t1).1.2. split; first done. by intros _.
      - exists vsp_unit, (fsel r t1).1.2. split; first done. intros Hex. by destruct Hn. }
    { iApply (proph_obs_impl with "Hexch"). intros π Hexch r t1 p2 b2 [-> Hc] Hrel.
      destruct (Hexch r t1 Hrel) as (Hok & Hrel2 & ? & ? & ?).
      destruct (Hc Hok) as [Hp2 _]. exists (fsel r t1).2. rewrite -Hp2. by split_and!. }
    iModIntro. iNext.
    iMod "J" as (r t1 p2 b2) "([-> %Hc] & #Hrel & G & p & f)".
    iDestruct (proph_obs_and with "Hexch Hrel") as "Hok".
    iMod (proph_obs_sat with "PROPH Hok") as %(π0 & Hexch0 & Hrel0); first set_solver.
    destruct (Hexch0 r t1 Hrel0) as (Hok & _).
    destruct (Hc Hok) as [_ Hok2].
    iModIntro. iExists p2, _. by iFrame.
  Qed.

  (* SP-Valid, with a registered share *)

  Lemma gsp_validate_with_extra_reg_guard_with_later
    (i : positive) α (p1 q: P) (γ: gname) g EB NL (G: iProp Σ) E F n
    (gname_in_f: γ ∈ F) (f_sub_e: F ⊆ E) (proph_in: ↑prophN ⊆ E)
    (γ_out: γ ∉ (↑prophN : coPset))
    : proph_ctx -∗ gsp_sto γ g EB NL -∗ (G &&{ F ; n }&&> gsp_reg γ i q α) -∗
      G -∗ gsp_own γ p1 ={ E, E ∖ (F ∪ ↑prophN) }=∗
      ▷^n (|={ E ∖ (F ∪ ↑prophN), E }=> ∃ r t, ⟨π, vsp_rel (vsp_op (vsp_op p1 q) r) t π⟩ ∗
        G ∗ gsp_own γ p1).
  Proof.
    iIntros "#PROPH #Hsto #Hg G p".
    iMod (gsp_exchange_with_extra_reg_guard_general_with_later i α p1 q ∅
      (λ _ _ p2 b2, p2 = p1 ∧ b2 = ∅) with "PROPH Hsto Hg [] G p []") as "J";
      [eauto|done|done|done|done| | |].
    { iApply proph_obs_true. intros π r t1 p2 b2 [-> ->] Hrel.
      exists t1. split_and!; [done|apply map_disjoint_empty_r..|done]. }
    { by rewrite big_sepM_empty. }
    iModIntro. iNext.
    iMod "J" as (r t1 p2 b2) "([-> ->] & Hobs & G & p & _)".
    iModIntro. iExists r, t1. by iFrame.
  Qed.


  (** *** Ghost updates of the state *)

  (* begin hide *)
  Local Notation exSh Sh := (Excl <$> (Sh : gmap positive shrec) : gmap positive (excl (leibnizO shrec))).
  Local Notation exL L := (Excl <$> (L : gmap K lrec) : gmap K (excl (leibnizO lrec))).

  Local Lemma gsp_S_alloc γ Sh i (s : shrec) :
    Sh !! i = None →
    own γ (gS (● exSh Sh)) ==∗ own γ (gS (● exSh (<[i := s]> Sh))) ∗
      own γ (gS (◯ {[i := Excl (s : leibnizO shrec)]})).
  Proof.
    iIntros (Hi) "A". rewrite -own_op -gS_op. iApply (own_update with "A").
    apply gS_update. by apply mapx_alloc.
  Qed.

  Local Lemma gsp_S_replace γ Sh i (s s' : shrec) :
    own γ (gS (● exSh Sh)) -∗ own γ (gS (◯ {[i := Excl (s : leibnizO shrec)]})) ==∗
      own γ (gS (● exSh (<[i := s']> Sh))) ∗ own γ (gS (◯ {[i := Excl (s' : leibnizO shrec)]})).
  Proof.
    iIntros "A F". rewrite -own_op -gS_op. iApply (own_update_2 with "A F").
    rewrite -gS_op. apply gS_update. apply mapx_replace.
  Qed.

  Local Lemma gsp_S_delete γ Sh i (s : shrec) :
    own γ (gS (● exSh Sh)) -∗ own γ (gS (◯ {[i := Excl (s : leibnizO shrec)]})) ==∗
      own γ (gS (● exSh (delete i Sh))).
  Proof.
    iIntros "A F". iApply (own_update_2 with "A F").
    rewrite -gS_op. apply gS_update. apply mapx_delete.
  Qed.

  Local Lemma gsp_L_alloc γ L k (r : lrec) :
    L !! k = None →
    own γ (gL (●{#1/2} exL L)) -∗ own γ (gL (●{#1/2} exL L)) ==∗
      own γ (gL (●{#1/2} exL (<[k := r]> L))) ∗ own γ (gL (●{#1/2} exL (<[k := r]> L))) ∗
      gsp_rec γ k r.
  Proof.
    iIntros (Hk) "A B".
    iAssert (own γ (gL (● exL L))) with "[A B]" as "A"; [rewrite gsp_L_halves; iFrame|].
    iMod (own_update with "A") as "A".
    { apply gL_update. by apply mapx_alloc. }
    rewrite gL_op own_op. iDestruct "A" as "[A $]". iModIntro. by rewrite gsp_L_halves.
  Qed.

  Local Lemma gsp_L_replace γ L k (r r' : lrec) :
    own γ (gL (●{#1/2} exL L)) -∗ own γ (gL (●{#1/2} exL L)) -∗ gsp_rec γ k r ==∗
      own γ (gL (●{#1/2} exL (<[k := r']> L))) ∗ own γ (gL (●{#1/2} exL (<[k := r']> L))) ∗
      gsp_rec γ k r'.
  Proof.
    iIntros "A B F".
    iAssert (own γ (gL (● exL L))) with "[A B]" as "A"; [rewrite gsp_L_halves; iFrame|].
    iMod (own_update_2 with "A F") as "A".
    { rewrite -gL_op. apply gL_update. apply mapx_replace. }
    rewrite gL_op own_op. iDestruct "A" as "[A $]". iModIntro. by rewrite gsp_L_halves.
  Qed.

  Local Lemma gsp_L_delete γ L k (r : lrec) :
    own γ (gL (●{#1/2} exL L)) -∗ own γ (gL (●{#1/2} exL L)) -∗ gsp_rec γ k r ==∗
      own γ (gL (●{#1/2} exL (delete k L))) ∗ own γ (gL (●{#1/2} exL (delete k L))).
  Proof.
    iIntros "A B F".
    iAssert (own γ (gL (● exL L))) with "[A B]" as "A"; [rewrite gsp_L_halves; iFrame|].
    iMod (own_update_2 with "A F") as "A".
    { rewrite -gL_op. apply gL_update. apply mapx_delete. }
    iModIntro. by rewrite gsp_L_halves.
  Qed.

  Local Lemma gsp_free_alloc γ a x :
    own γ (gF (● car a)) ==∗ own γ (gF (● car (vsp_op x a))) ∗ gsp_own γ x.
  Proof.
    iIntros "A". rewrite /gsp_own -own_op -gF_op. iApply (own_update with "A").
    apply gF_update. apply auth_update_alloc.
    have -> : car (vsp_op x a) = car x ⋅ car a by rewrite vra_car_op_eq.
    have Hx : car x = car x ⋅ ε.
    { change (ε : vra_carUR (vsp_vra K V P)) with (car vsp_unit). by rewrite vra_car_op_eq /= vsp_op_unit. }
    rewrite {2}Hx. apply op_local_update_discrete. done.
  Qed.

  Local Lemma gsp_free_take γ a x :
    own γ (gF (● car a)) -∗ gsp_own γ x ==∗ ∃ c, ⌜a = vsp_op x c⌝ ∗ own γ (gF (● car c)).
  Proof.
    iIntros "A F".
    iMod (gsp_free_frame_update γ a x (λ _ y, y = vsp_unit) with "A F") as (c y [Hc ->]) "[A _]";
      [eauto|].
    iModIntro. iExists c. rewrite vsp_unit_op. by iFrame.
  Qed.

  Local Lemma gsp_alpha_ok_eq (Sh Sh' : gmap positive shrec) r :
    (∀ i, r.(lr_sh) = Some i → Sh' !! i = Sh !! i) → gsp_alpha_ok Sh r ⊢ gsp_alpha_ok Sh' r.
  Proof.
    rewrite /gsp_alpha_ok. destruct (lr_sh r) as [i|]; [|done]. intros Heq. rewrite Heq //.
  Qed.

  Local Lemma gsp_alpha_ok_map_eq (L : gmap K lrec) (Sh Sh' : gmap positive shrec) :
    (∀ k r i, L !! k = Some r → r.(lr_sh) = Some i → Sh' !! i = Sh !! i) →
    ([∗ map] k ↦ r ∈ L, gsp_alpha_ok Sh r) ⊢ [∗ map] k ↦ r ∈ L, gsp_alpha_ok Sh' r.
  Proof.
    intros Heq. apply big_sepM_mono=> k r Hk. apply gsp_alpha_ok_eq. intros i. by apply (Heq k).
  Qed.
  (* end hide *)

  (** *** Registration of shares *)

  (** Registration (a ghost update; only timeless parts of the invariant are touched). *)
  Lemma gsp_register E γ g EB NL p α :
    ↑NllftUsr2 ⊆ E →
    gsp_sto γ g EB NL -∗ gsp_own γ p ={E}=∗ ∃ i, gsp_reg γ i p α.
  Proof.
    iIntros (HE) "(%Hγ & _ & #I & _) F".
    iMod (gsp_inv_open with "I") as (σ) "[(A & S & L & %Hwf & #Hobs & Al) [M Hcl]]";
      [destruct Hγ; set_solver|].
    iMod (gsp_free_take with "A F") as (c Hc) "A".
    set i := fresh (dom σ.(st_sh)).
    have Hi : σ.(st_sh) !! i = None by apply not_elem_of_dom, is_fresh.
    iMod (gsp_S_alloc γ _ i (GspShRec p α None) Hi with "S") as "[S F]".
    destruct (gsp_register_pure σ p c i α Hwf Hc Hi) as [Hwf' Hok'].
    iMod ("Hcl" $! (GspState c (<[i := GspShRec p α None]> σ.(st_sh)) σ.(st_L) σ.(st_t))
      with "[A S L Al M]") as "_".
    { rewrite /gsp_tl /=. iFrame "A S L M". iSplit; [done|]. iSplit.
      - iApply (proph_obs_impl with "Hobs"). apply Hok'.
      - iApply (gsp_alpha_ok_map_eq with "Al"). intros k r i' Hk Hr.
        destruct Hwf as (_ & Hshs & _). destruct (Hshs k r i' Hk Hr) as [s Hs].
        rewrite lookup_insert_ne //. congruence. }
    iModIntro. iExists i. iFrame.
  Qed.

  (** Re-keying a share whose lifetime has ended: the records on the share stay attached
      (their lifetimes are dead). *)
  Lemma gsp_rekey E γ g EB NL i p α α' :
    ↑NllftUsr2 ⊆ E →
    gsp_sto γ g EB NL -∗ gsp_reg γ i p α -∗ [†α] ={E}=∗ gsp_reg γ i p α'.
  Proof.
    iIntros (HE) "(%Hγ & _ & #I & _) F #Dead".
    iMod (gsp_inv_open with "I") as (σ) "[(A & S & L & %Hwf & #Hobs & Al) [M Hcl]]";
      [destruct Hγ; set_solver|].
    iDestruct (gsp_sh_lookup with "S F") as %Hi.
    iMod (gsp_S_replace γ _ i _ (GspShRec p α' None) with "S F") as "[S F]".
    destruct (gsp_sh_update_pure σ i _ (GspShRec p α' None) Hwf Hi) as [Hwf' Hok']; [done|done|].
    iMod ("Hcl" $! (GspState σ.(st_free) (<[i := GspShRec p α' None]> σ.(st_sh)) σ.(st_L) σ.(st_t))
      with "[A S L Al M]") as "_".
    { rewrite /gsp_tl /=. iFrame "A S L M". iSplit; [done|]. iSplit.
      - iApply (proph_obs_impl with "Hobs"). apply Hok'.
      - iApply (big_sepM_impl with "Al"). iIntros "!>" (k r Hk) "H".
        rewrite /gsp_alpha_ok. destruct (lr_sh r) as [i'|]; [|done].
        destruct (decide (i' = i)) as [->|Hne]; [|by rewrite lookup_insert_ne].
        iRight. iDestruct "H" as "[%Ha|$]". have := Ha _ Hi. simpl. intros <-. done. }
    by iModIntro.
  Qed.

  (** *** Lends *)

  (* begin hide *)
  Local Lemma gsp_lend_start_core (lz : bool) E γ g EB NL κ (osh : option positive) ps α pm k v
      (upd : V → P) n m (X : iProp Σ)
    (HX : ∀ σ (W : iProp Σ), X ∧ (gsp_tl γ σ ∗ W) ⊢
       ⌜gsp_lend_sh σ osh ps ∧ ∀ i s, osh = Some i → σ.(st_sh) !! i = Some s → s.(sh_α) = α⌝) :
    ↑Nllft ⊆ E →
    llft_ctx -∗ proph_ctx -∗ gsp_sto γ g EB NL -∗ ⟨π, vsp_lends ps pm k v upd π⟩ -∗
    (special_open κ &&{↑NllftG ∪ ↑NllftO; n}&&> X) -∗
    (@[κ] &&{↑NllftG; m}&&> @[α]) -∗ £ m -∗ £ n -∗ £ 1 -∗
    (if lz then £ 4 else True) -∗ special_open κ -∗ gsp_own γ pm ={E}=∗
      ▷ g k v ∗ gsp_lent_gen lz γ k κ upd.
  Proof.
    iIntros (HE) "#LFT #PROPH (%Hγ & _ & #m & #OI & _) #Hl #GX #Incl £m Lc £1 £4 Tok F".
    destruct Hγ as (Hγ & _). destruct (gsp_name_facts γ Hγ) as (Hγ1 & Hγ2 & _).
    have ? := gsp_ON_disj. have ? := gsp_GO_sub. have ? := gsp_proph_sub.
    iInv "OI" as (L') "[>LO Recs]" "HclO".
    iDestruct (guards_from_ownI _ _ {[ γ ]} with "m") as "mg0". { set_solver. }
    iDestruct (proph_ctx_guard with "PROPH") as "PG".
    iDestruct (guards_true_sep_mask_disjoint {[ γ ]} (↑prophN) 0 with "mg0 PG") as "mg1".
    { by apply disjoint_singleton_l. }
    iDestruct (guards_weaken_mask _ (↑NllftG ∪ ↑NllftO) with "mg1") as "mg".
    { set_solver. }
    iDestruct (guards_true (↑NllftG ∪ ↑NllftO) (special_open κ)) as "gt".
    iDestruct (guards_transitive _ (special_open κ) True%I with "gt mg") as "gg".
    iDestruct (lguards_weaken_later _ _ _ 0 n with "[gg]") as "ggg". { lia. }
    { iFrame "gg". }
    iDestruct (lguards_open_two_simultaneously (special_open κ) _ _ (E ∖ ↑gspON)
      (↑NllftG ∪ ↑NllftO) n with "ggg GX Tok") as "opened".
    { set_solver. }
    iMod "opened" as (T) "[t [tinv [town back]]]".
    unfold gsp_inv_body.
    iAssert ((▷^n (◇ X ∧ (
          ◇ (((▷ (∃ σ : state, gsp_tl γ σ ∗ [∗ map] k ↦ v ∈ σ.(st_t), g k v)) ∗ ▷ proph_inv -∗ T)
              ∗ proph_inv)
          ∗
          ◇ (∃ σ : state, ▷ (gsp_tl γ σ ∗ [∗ map] k ↦ v ∈ σ.(st_t), g k v))
          )))%I)
          with "[t tinv town]" as "x".
    { iSplit. { iDestruct ("town" with "t") as "town". iNext.
        iDestruct "town" as "[x y]". iFrame "x". }
        iDestruct ("tinv" with "t") as "[tinv back]". iNext.
        rewrite -bi.except_0_sep.
        iMod "tinv" as "[tinv >PI]". iMod "back".
        iMod (bi.later_exist_except_0 with "tinv") as (σ0) "tinv".
        iModIntro. iFrame "back PI". iExists σ0. iFrame "tinv". }
    iApply (lc_fupd_add_laterN with "Lc"). iNext.
    rewrite <- bi.except_0_sep.
    rewrite <- bi.except_0_and.
    iMod "x" as "x".
    rewrite bi.sep_exist_l.
    rewrite bi.and_exist_l.
    iDestruct "x" as (σ) "x".
    iMod (apply_timeless_rhs2 with "x") as "x".
    iAssert ⌜gsp_lend_sh σ osh ps ∧ ∀ i s, osh = Some i → σ.(st_sh) !! i = Some s → s.(sh_α) = α⌝%I
      as %[Hsh Hα].
    { iApply (HX σ (((▷ (∃ σ : state, gsp_tl γ σ ∗ [∗ map] k ↦ v ∈ σ.(st_t), g k v)) ∗
        ▷ proph_inv -∗ T) ∗ proph_inv ∗ ▷ ([∗ map] k ↦ v ∈ σ.(st_t), g k v))%I).
      iSplit; [iDestruct "x" as "[$ _]"|iDestruct "x" as "[_ [[Y PI] [T M]]]"]. iFrame. }
    iDestruct "x" as "[_ [[Y PI] [(A & S & L & %Hwf & #Hobs & Al) M]]]".
    iDestruct (proph_obs_and with "Hobs Hl") as "Hobs'".
    iDestruct (proph_inv_obs_sat with "PI Hobs'") as %(π0 & Hok0 & Hl0).
    iMod (gsp_free_take with "A F") as (c Hc) "A".
    destruct (gsp_lend_start_pure σ osh ps pm c k v upd π0 Hwf Hok0 Hc Hsh Hl0) as [Ht HL].
    iDestruct (gsp_L_agree with "L LO") as %<-.
    iMod gsp_tok_alloc as (γid) "Tid".
    set r := GspLRec pm v upd osh κ α γid (GspOut lz).
    iMod (gsp_L_alloc γ _ k r HL with "L LO") as "(L & LO & Fr)".
    destruct (gsp_lend_add_pure σ osh ps pm c k v upd κ α γid (GspOut lz) Hwf Hc Hsh Ht HL)
      as [Hwf' Hok'].
    rewrite (big_sepM_delete _ σ.(st_t) k v) //.
    iDestruct "M" as "[Gk M]".
    iDestruct ("Y" with "[A S L Al M $PI]") as "Tt".
    { iNext. iExists (GspState c σ.(st_sh) (<[k := r]> σ.(st_L)) (delete k σ.(st_t))).
      rewrite /gsp_tl /=. iFrame "A S L M". iSplit; [done|]. iSplit.
      - iApply (proph_obs_impl with "Hobs'"). intros π [Hok Hlπ]. by apply Hok'.
      - rewrite big_sepM_insert //. iFrame "Al". rewrite /gsp_alpha_ok /=.
        destruct osh as [i|]; [|done]. iLeft. iPureIntro. intros s Hs. by apply (Hα i s). }
    iMod ("back" with "Tt") as "Tok".
    iMod ("HclO" with "[LO Recs Tok Tid £m £1 £4]") as "_".
    { iNext. iExists (<[k := r]> σ.(st_L)). iFrame "LO". rewrite big_sepM_insert //.
      iFrame "Recs". rewrite /gsp_orec /=. iFrame "Tid Tok". iSplitL "£m"; [iExists m; by iFrame "Incl £m"|]. by iFrame "£1 £4". }
    iModIntro. iFrame "Gk". iExists r. by iFrame "Fr".
  Qed.
  (* end hide *)

  (** The start of a lend of [k] out of the registered share [ps] (guarded at [κ], with an
      inclusion of [κ] in [α] with [m] laters, paid by [£ m]) and the owned lender's
      element [pm], for any kind of borrow that has a special opening: the opener of the
      lender's borrow at [κ] gets the token [special_open κ]; the lend takes it with [pm]
      and gives the component [g k v]. The back-map of the borrow ends the lend
      ([gsp_lend_stop] or [gsp_lend_stop_lazy]). The credits [£ m] and [£ 1] are kept with
      the record; a lazy lend also keeps [£ 4] for its payload. *)
  Lemma gsp_lend_start_gen (lz : bool) E γ g EB NL κ i ps α pm k v (upd : V → P) n m :
    ↑Nllft ⊆ E →
    llft_ctx -∗ proph_ctx -∗ gsp_sto γ g EB NL -∗ ⟨π, vsp_lends ps pm k v upd π⟩ -∗
    (@[κ] &&{↑NllftG; n}&&> gsp_reg γ i ps α) -∗ (@[κ] &&{↑NllftG; m}&&> @[α]) -∗ £ m -∗
    £ n -∗ £ 1 -∗ (if lz then £ 4 else True) -∗ special_open κ -∗ gsp_own γ pm ={E}=∗
      ▷ g k v ∗ gsp_lent_gen lz γ k κ upd.
  Proof.
    iIntros (HE) "#LFT #PROPH #Sto #Hl #Ga #Incl £m Lc £1 £4 Tok F".
    iDestruct (llftl_special_open_guard κ with "LFT") as "#SG".
    iDestruct (guards_weaken_mask _ (↑NllftG ∪ ↑NllftO) with "Ga") as "#Ga'"; first set_solver.
    iDestruct (guards_transitive_right with "SG Ga'") as "#SA".
    iApply (gsp_lend_start_core lz E γ g EB NL κ (Some i) ps α pm k v upd n m (gsp_reg γ i ps α)
      with "LFT PROPH Sto Hl SA Incl £m Lc £1 £4 Tok F"); [|done].
    intros σ W. iIntros "H".
    iDestruct (gsp_sh_and γ i (GspShRec ps α None) σ.(st_sh) True%I with "[H]") as %Hi.
    { iSplit; [iDestruct "H" as "[$ _]"|iDestruct "H" as "[_ [[_ [$ _]] _]]"]. }
    iPureIntro. split; [by eexists|]. intros i' s [= <-]. rewrite Hi. by intros [= <-].
  Qed.

  (** The start of a lend without a share element. *)
  Lemma gsp_lend_start_unit_gen (lz : bool) E γ g EB NL κ pm k v (upd : V → P) :
    ↑Nllft ⊆ E →
    llft_ctx -∗ proph_ctx -∗ gsp_sto γ g EB NL -∗ ⟨π, vsp_lends vsp_unit pm k v upd π⟩ -∗
    £ 1 -∗ (if lz then £ 4 else True) -∗ special_open κ -∗ gsp_own γ pm ={E}=∗
      ▷ g k v ∗ gsp_lent_gen lz γ k κ upd.
  Proof.
    iIntros (HE) "#LFT #PROPH #Sto #Hl £1 £4 Tok F". iMod lc_zero as "Lc". iMod lc_zero as "Lc'".
    iApply (gsp_lend_start_core lz E γ g EB NL κ None vsp_unit κ pm k v upd 0 0 True%I
      with "LFT PROPH Sto Hl [] [] Lc' Lc £1 £4 Tok F"); [|done| |].
    - intros σ W. iIntros "_". iPureIntro. split; [done|]. by intros ???.
    - iApply guards_true.
    - iApply guards_refl.
  Qed.

  Lemma gsp_lend_start E γ g EB NL κ i ps α pm k v (upd : V → P) n :
    ↑Nllft ⊆ E →
    llft_ctx -∗ proph_ctx -∗ gsp_sto γ g EB NL -∗ ⟨π, vsp_lends ps pm k v upd π⟩ -∗
    (@[κ] &&{↑NllftG; n}&&> gsp_reg γ i ps α) -∗ κ ⊑ α -∗ £ n -∗ £ 1 -∗
    special_open κ -∗ gsp_own γ pm ={E}=∗ ▷ g k v ∗ gsp_lent γ k κ upd.
  Proof.
    iIntros (HE) "#LFT #PROPH #Sto #Hl #Ga #Incl Lc £1 Tok F". iMod lc_zero as "£0".
    iApply (gsp_lend_start_gen false with "LFT PROPH Sto Hl Ga Incl £0 Lc £1 [//] Tok F"); done.
  Qed.

  Lemma gsp_lend_start_lazy E γ g EB NL κ i ps α pm k v (upd : V → P) n :
    ↑Nllft ⊆ E →
    llft_ctx -∗ proph_ctx -∗ gsp_sto γ g EB NL -∗ ⟨π, vsp_lends ps pm k v upd π⟩ -∗
    (@[κ] &&{↑NllftG; n}&&> gsp_reg γ i ps α) -∗ κ ⊑ α -∗ £ n -∗ £ 1 -∗ £ 4 -∗
    special_open κ -∗ gsp_own γ pm ={E}=∗ ▷ g k v ∗ gsp_lent_lz γ k κ upd.
  Proof.
    iIntros (HE) "#LFT #PROPH #Sto #Hl #Ga #Incl Lc £1 £4 Tok F". iMod lc_zero as "£0".
    iApply (gsp_lend_start_gen true with "LFT PROPH Sto Hl Ga Incl £0 Lc £1 £4 Tok F"); done.
  Qed.

  (* begin hide *)
  (* The removal of a record: the component is put back at [v'] (LND-write), the lender gets
     [lr_upd v'], and the caller gets what the second invariant held for the record. *)
  Local Lemma gsp_rec_remove γ g EB NL k r v' :
    gsp_sto γ g EB NL -∗ gsp_rec γ k r -∗ ▷ g k v' ={↑NllftUsr ∪ ↑NllftUsr2}=∗
      ▷ gsp_orec γ g EB NL k r ∗ gsp_own γ (r.(lr_upd) v').
  Proof.
    iIntros "(%Hγ & _ & #m & #OI & _) Fr Gk".
    destruct Hγ as (Hγ & _). destruct (gsp_name_facts γ Hγ) as (_ & _ & _ & Hγ4 & Hγ5).
    iInv "OI" as (L') "[>LO Recs]" "HclO".
    iMod (gsp_inv_open with "m") as (σ) "[(A & S & L & %Hwf & #Hobs & Al) [M Hcl]]".
    { set_solver. }
    iDestruct (gsp_L_lookup with "L Fr") as %HL.
    iDestruct (gsp_L_agree with "L LO") as %<-.
    iMod (gsp_L_delete with "L LO Fr") as "[L LO]".
    iMod (gsp_free_alloc _ _ (r.(lr_upd) v') with "A") as "[A $]".
    destruct (gsp_remove_pure σ k r v' Hwf HL) as [Hwf' Hok'].
    have Htk : σ.(st_t) !! k = None.
    { destruct Hwf as (Hd & _). apply not_elem_of_dom. intros Hin. apply (Hd k); [done|].
      by apply elem_of_dom. }
    rewrite (big_sepM_delete _ σ.(st_L) k r) //. iDestruct "Recs" as "[Rec Recs]".
    iDestruct (big_sepM_delete _ σ.(st_L) k r with "Al") as "[_ Al]"; [done|].
    iMod ("Hcl" $! (GspState (vsp_op (r.(lr_upd) v') σ.(st_free)) σ.(st_sh) (delete k σ.(st_L))
      (<[k := v']> σ.(st_t))) with "[A S L Al M Gk]") as "_".
    { rewrite /gsp_tl /=. iFrame "A S L Al %". iSplitR "M Gk".
      - iApply (proph_obs_impl with "Hobs"). apply Hok'.
      - rewrite big_sepM_insert //. iNext. iFrame. }
    iMod ("HclO" with "[LO Recs]") as "_".
    { iNext. iExists (delete k σ.(st_L)). iFrame. }
    by iModIntro.
  Qed.
  (* end hide *)

  (** The end of an eager lend, in the back-map of the borrow: the component is put back at
      any value [v'], and the lender gets [upd v'] and the lifetime logic its token. *)
  Lemma gsp_lend_stop γ g EB NL k κ (upd : V → P) v' :
    gsp_sto γ g EB NL -∗ gsp_lent γ k κ upd -∗ ▷ g k v' ={↑NllftUsr ∪ ↑NllftUsr2}=∗
      gsp_own γ (upd v') ∗ special_open κ.
  Proof.
    iIntros "#Sto (%r & (<- & <- & %Hph) & Fr) Gk".
    iMod (gsp_rec_remove with "Sto Fr Gk") as "[Rec $]".
    rewrite /gsp_orec Hph. iDestruct "Rec" as "[_ [>$ _]]". done.
  Qed.

  (** The end of a settlement: the component is put back at [v'], the record is removed,
      and the settler gets the lender's element and the id token of the record. *)
  Lemma gsp_settle_finish γ g EB NL k r γc γx v' :
    r.(lr_ph) = GspPend γc γx →
    gsp_sto γ g EB NL -∗ gsp_rec γ k r -∗ ▷ g k v' ={↑NllftUsr ∪ ↑NllftUsr2}=∗
      gsp_tok r.(lr_id) ∗ gsp_own γ (r.(lr_upd) v').
  Proof.
    iIntros (Hph) "#Sto Fr Gk".
    iMod (gsp_rec_remove with "Sto Fr Gk") as "[Rec $]".
    rewrite /gsp_orec Hph. iDestruct "Rec" as "[>$ _]". done.
  Qed.

  (** The end of a lazy lend, in the back-map of the borrow: the final contents [Q] are
      stored lazily, with a settle law that forces the component with the settle mask and
      the dead token, and gives a residue [R v']. The lender gets a claim, the lifetime logic
      its token. No forcing happens here. *)
  Lemma gsp_lend_stop_lazy γ g EB NL k κ (upd : V → P) (Q : iProp Σ) (R : V → iProp Σ) :
    gsp_sto γ g EB NL -∗ gsp_lent_lz γ k κ upd -∗ ▷ Q -∗ gsp_bdead κ -∗
    (Q -∗ gsp_bdead κ ={EB}=∗ ∃ v', g k v' ∗ R v') ={↑NllftUsr ∪ ↑NllftUsr2}=∗
      gsp_claim γ g EB NL k upd R ∗ special_open κ.
  Proof.
    iIntros "(%Hγ & _ & #m & #OI & _) (%r & (<- & <- & %Hph) & Fr) Q #Dead Law".
    destruct Hγ as (Hγ & _). destruct (gsp_name_facts γ Hγ) as (_ & _ & _ & Hγ4 & Hγ5).
    iMod gsp_tok_alloc as (γc) "Tc". iMod gsp_tok_alloc as (γx) "Tx".
    iInv "OI" as (L') "[>LO Recs]" "HclO".
    iMod (gsp_inv_open with "m") as (σ) "[(A & S & L & %Hwf & #Hobs & Al) [M Hcl]]".
    { set_solver. }
    iDestruct (gsp_L_lookup with "L Fr") as %HL.
    iDestruct (gsp_L_agree with "L LO") as %<-.
    set r' := lr_set_ph r (GspPend γc γx).
    iMod (gsp_L_replace _ _ k r r' with "L LO Fr") as "(L & LO & Fr)".
    destruct (gsp_set_ph_pure σ k r (GspPend γc γx) Hwf HL) as [Hwf' Hok'].
    rewrite (big_sepM_delete _ σ.(st_L) k r) //. iDestruct "Recs" as "[Rec Recs]".
    rewrite /gsp_orec Hph. iDestruct "Rec" as "[>Tid (>Tok & _ & >£1 & >£4)]".
    iMod (inv_alloc (NL .@ "claim") _ (gsp_claim_inv γ g EB k γc r.(lr_id) γx r.(lr_upd) R)
      with "[Tx Fr Q Law £4]") as "#CI".
    { iNext. iLeft. iFrame "Tx". iExists r'. iFrame "Fr". iSplit; [done|].
      iExists Q. iFrame. by iFrame "Dead". }
    iMod ("Hcl" $! (GspState σ.(st_free) σ.(st_sh) (<[k := r']> σ.(st_L)) σ.(st_t))
      with "[A S L Al M]") as "_".
    { rewrite /gsp_tl /=. iFrame "A S L M %". iSplit.
      - iApply (proph_obs_impl with "Hobs"). apply Hok'.
      - iDestruct (big_sepM_delete _ σ.(st_L) k r with "Al") as "[Ar Al]"; [done|].
        rewrite big_sepM_insert_delete. iFrame "Al". by rewrite /gsp_alpha_ok /r' /=. }
    iMod ("HclO" with "[LO Recs Tid £1]") as "_".
    { iNext. iExists (<[k := r']> σ.(st_L)). iFrame "LO".
      rewrite big_sepM_insert_delete. iFrame "Recs".
      rewrite /gsp_orec /=. iFrame "Tid £1". iExists R. iFrame "CI". }
    iModIntro. iFrame "Tok". iExists γc, r.(lr_id), γx. by iFrame.
  Qed.

  (* begin hide *)
  (* Forcing the payload of a pending lend with the settle mask: two of its credits strip
     the laters of the payload. *)
  Local Lemma gsp_payload_force E n g EB k κ R :
    EB ⊆ E →
    ▷ gsp_payload_n (2 + n) g EB k κ R ={E}=∗ £ n ∗ ∃ v', g k v' ∗ R v'.
  Proof.
    iIntros (?) "P".
    iMod (bi.later_exist_except_0 with "P") as (Q) "(Q & Law & Dead & >£)".
    iDestruct (lc_split 1 (1 + n) with "£") as "[£1 £]".
    iDestruct (lc_split 1 n with "£") as "[£2 £3]".
    iCombine "Q Law Dead" as "QL".
    iMod (lc_fupd_elim_later with "£1 QL") as "(Q & Law & Dead)".
    iMod (lc_fupd_elim_later with "£2 Q") as "Q".
    iMod (fupd_mask_mono with "(Law Q Dead)") as "$"; [done|]. by iFrame.
  Qed.

  Local Lemma gsp_payload_credit E n g EB k κ R :
    ▷ gsp_payload_n (1 + n) g EB k κ R ={E}=∗ £ 1 ∗ ▷ gsp_payload_n n g EB k κ R.
  Proof.
    iIntros "P".
    iMod (bi.later_exist_except_0 with "P") as (Q) "(Q & Law & Dead & >£)".
    iDestruct (lc_split 1 n with "£") as "[$ £]". iModIntro. iNext. iExists Q. iFrame.
  Qed.

  Local Lemma gsp_NL_facts (EB : coPset) (NL : namespace) :
    EB ## ↑NL → ↑NL ## (↑Nllft : coPset) →
    (↑NL .@ "lock" : coPset) ## ↑NL .@ "claim" ∧ EB ## ↑NL .@ "lock" ∧
    (↑NL .@ "lock" : coPset) ## ↑Nllft ∧ (↑NL .@ "claim" : coPset) ## ↑Nllft.
  Proof.
    intros H1 H2. have ? : (↑NL .@ "lock" : coPset) ⊆ ↑NL by solve_ndisj.
    have ? : (↑NL .@ "claim" : coPset) ⊆ ↑NL by solve_ndisj.
    split_and!; [solve_ndisj|set_solver..].
  Qed.
  (* end hide *)

  (** The lender's claim: it settles the lend if it is still pending (forcing the payload
      with the settle mask, holding the settle lock), or takes the lender's element and the
      residue deposited by the settler. *)
  Lemma gsp_claim_take E γ g EB NL k (upd : V → P) R :
    ↑NllftUsr ∪ ↑NllftUsr2 ∪ ↑NL ∪ EB ⊆ E →
    gsp_sto γ g EB NL -∗ gsp_claim γ g EB NL k upd R ={E}=∗ ∃ v', gsp_own γ (upd v') ∗ R v'.
  Proof.
    iIntros (HE) "#Sto (%γc & %γp & %γx & Tc & #CI)".
    iPoseProof "Sto" as "(%Hγ & _ & _ & _ & #Lk)". destruct Hγ as (_ & HEB & HNL).
    destruct (gsp_NL_facts EB NL HEB HNL) as (H1 & H2 & H3 & H4).
    have ? : (↑NL .@ "lock" : coPset) ⊆ ↑NL by solve_ndisj.
    have ? : (↑NL .@ "claim" : coPset) ⊆ ↑NL by solve_ndisj.
    have ? : (↑NllftUsr ∪ ↑NllftUsr2 : coPset) ⊆ ↑Nllft by rewrite /NllftUsr /NllftUsr2 /Nllft; solve_ndisj.
    iInv "Lk" as ">K" "HclL".
    iInv "CI" as "[(>Tx & R0)|[>K'|[(>Tp & >£ & B)|(>Tp & >Tc')]]]" "HclC".
    - (* pending: settle *)
      iMod (bi.later_exist_except_0 with "R0") as (r) "(>%Hr & >Fr & P)".
      destruct Hr as (<- & <- & Hph).
      iMod ("HclC" with "[K]") as "_". { iNext. iRight. by iLeft. }
      iMod (gsp_payload_force _ 2 with "P") as "(_ & %v' & Gk & Res)"; [set_solver|].
      iMod (fupd_mask_mono (↑NllftUsr ∪ ↑NllftUsr2) _
        (gsp_tok r.(lr_id) ∗ gsp_own γ (r.(lr_upd) v'))%I with "[Fr Gk]") as "[Tp F]";
        [set_solver|by iApply (gsp_settle_finish with "Sto Fr Gk")|].
      iInv "CI" as "[(>Tx' & _)|[>K|[(>Tp' & _)|(>Tp' & _)]]]" "HclC".
      1: iDestruct (gsp_tok_excl with "Tx Tx'") as %[].
      2,3: iDestruct (gsp_tok_excl with "Tp Tp'") as %[].
      iMod ("HclC" with "[Tp Tc]") as "_". { iNext. iRight. iRight. iRight. iFrame. }
      iMod ("HclL" with "[$K]") as "_". iModIntro. iExists v'. iFrame.
    - iDestruct (gsp_lock_excl with "K K'") as %[].
    - (* settled: take the deposit *)
      iMod (lc_fupd_elim_later with "£ B") as (v') "[F Res]".
      iMod ("HclC" with "[Tp Tc]") as "_". { iNext. iRight. iRight. iRight. iFrame. }
      iMod ("HclL" with "[$K]") as "_". iModIntro. iExists v'. iFrame.
    - iDestruct (gsp_tok_excl with "Tc Tc'") as %[].
  Qed.

  (** (L3) for full borrows: a guard [@[κ] &&> gsp_reg γ i ps α] of a registered share (with
      [κ ⊑ α]) and a borrow [&{κ} (∃ v0, gsp_own γ (upd v0))] of the lender's element give a
      borrow of the component [k]. When [κ] ends, the back-map puts the component back
      (LND-write) and gives back the lender's element. *)
  Lemma gsp_lend E γ g EB NL κ i ps α k (upd : V → P) n G :
    Timeless G → ↑Nllft ⊆ E →
    llft_ctx -∗ proph_ctx -∗ gsp_sto γ g EB NL -∗
    ⟨π, ∀ v0, vsp_lends ps (upd v0) k v0 upd π⟩ -∗
    (@[κ] &&{↑NllftG; n}&&> gsp_reg γ i ps α) -∗ κ ⊑ α -∗ £ n -∗ £ 1 -∗
    &{κ} (∃ v0, gsp_own γ (upd v0)) -∗ (G &&{↑NllftG}&&> @[κ]) -∗ G ={E}=∗
      &{κ} (∃ v', g k v') ∗ G.
  Proof.
    iIntros (HG HE) "#LFT #PROPH #Sto #Hl #Ga #Incl Lc £1 Bor #Gk G".
    iMod (llftl_bor_acc_special_guarded with "LFT Bor Gk G") as "(Fb & Tok & Close)"; first done.
    iDestruct "Fb" as ">[%v0 Fb]".
    iMod (gsp_lend_start with "LFT PROPH Sto [] Ga Incl Lc £1 Tok Fb") as "[Gk0 Lent]"; [done| |].
    { iApply (proph_obs_impl with "Hl"). intros π Hπ. apply Hπ. }
    iApply (fupd_mask_mono (↑Nllft)); first done.
    iApply ("Close" $! (∃ v', g k v')%I with "[Lent Gk0]").
    iSplitR "Gk0"; last by iExists v0.
    iNext. iIntros "Q". iMod (bi.later_exist_except_0 with "Q") as (v') "Q".
    iMod (gsp_lend_stop with "Sto Lent Q") as "[F Tok]".
    iModIntro. iFrame "Tok". iNext. by iExists v'.
  Qed.

  (** (L3) for full borrows, without a share element. *)
  Lemma gsp_lend_unit E γ g EB NL κ k (upd : V → P) G :
    Timeless G → ↑Nllft ⊆ E →
    llft_ctx -∗ proph_ctx -∗ gsp_sto γ g EB NL -∗
    ⟨π, ∀ v0, vsp_lends vsp_unit (upd v0) k v0 upd π⟩ -∗ £ 1 -∗
    &{κ} (∃ v0, gsp_own γ (upd v0)) -∗ (G &&{↑NllftG}&&> @[κ]) -∗ G ={E}=∗
      &{κ} (∃ v', g k v') ∗ G.
  Proof.
    iIntros (HG HE) "#LFT #PROPH #Sto #Hl £1 Bor #Gk G".
    iMod (llftl_bor_acc_special_guarded with "LFT Bor Gk G") as "(Fb & Tok & Close)"; first done.
    iDestruct "Fb" as ">[%v0 Fb]".
    iMod (gsp_lend_start_unit_gen false with "LFT PROPH Sto [] £1 [//] Tok Fb") as "[Gk0 Lent]";
      [done| |].
    { iApply (proph_obs_impl with "Hl"). intros π Hπ. apply Hπ. }
    iApply (fupd_mask_mono (↑Nllft)); first done.
    iApply ("Close" $! (∃ v', g k v')%I with "[Lent Gk0]").
    iSplitR "Gk0"; last by iExists v0.
    iNext. iIntros "Q". iMod (bi.later_exist_except_0 with "Q") as (v') "Q".
    iMod (gsp_lend_stop with "Sto Lent Q") as "[F Tok]".
    iModIntro. iFrame "Tok". iNext. by iExists v'.
  Qed.

  (** The lender's element held by the body of a borrow, which may still be a claim (the lazy
      lends take it). *)
  Definition gsp_own_uniq γ g EB NL k (upd : V → P) (R : V → iProp Σ) : iProp Σ :=
    (∃ v, gsp_own γ (upd v) ∗ R v) ∨ gsp_claim γ g EB NL k upd R.

  Lemma gsp_own_uniq_settle E γ g EB NL k (upd : V → P) R :
    ↑NllftUsr ∪ ↑NllftUsr2 ∪ ↑NL ∪ EB ⊆ E →
    gsp_sto γ g EB NL -∗ gsp_own_uniq γ g EB NL k upd R ={E}=∗ ∃ v, gsp_own γ (upd v) ∗ R v.
  Proof. iIntros (?) "#Sto [$|C]"; [done|]. by iApply (gsp_claim_take with "Sto C"). Qed.

  (** Lazy (L3) for full borrows: the lender's element may still be a claim (it is settled
      first), and the back-map stores the final contents [Q] lazily, with the settle law
      [Law] ([gsp_lend_stop_lazy]): the lender's inheritance is a claim. *)
  Lemma gsp_lend_lazy E γ g EB NL κ i ps α k (upd : V → P) n G (Q : iProp Σ) (R : V → iProp Σ) :
    Timeless G → ↑Nllft ∪ ↑NL ∪ EB ⊆ E →
    llft_ctx -∗ proph_ctx -∗ gsp_sto γ g EB NL -∗
    ⟨π, ∀ v0, vsp_lends ps (upd v0) k v0 upd π⟩ -∗
    (@[κ] &&{↑NllftG; n}&&> gsp_reg γ i ps α) -∗ κ ⊑ α -∗ £ n -∗ £ 1 -∗ £ 1 -∗ £ 4 -∗
    &{κ} (gsp_own_uniq γ g EB NL k upd R) -∗ (G &&{↑NllftG}&&> @[κ]) -∗ G -∗
    (∀ v, R v -∗ ▷ g k v ={E}=∗ ▷ Q) -∗
    □ (Q -∗ gsp_bdead κ ={EB}=∗ ∃ v', g k v' ∗ R v') ={E}=∗ &{κ} Q ∗ G.
  Proof.
    iIntros (HG HE) "#LFT #PROPH #Sto #Hl #Ga #Incl Lc £1 £1' £4 Bor #Gk G ToQ #Law".
    have ? : (↑NllftUsr ∪ ↑NllftUsr2 : coPset) ⊆ ↑Nllft by rewrite /NllftUsr /NllftUsr2 /Nllft; solve_ndisj.
    iMod (llftl_bor_acc_special_guarded_dead with "LFT Bor Gk G") as "(Fb & Tok & Close)";
      [set_solver|].
    iMod (lc_fupd_elim_later with "£1' Fb") as "Fb".
    iMod (gsp_own_uniq_settle with "Sto Fb") as (v) "[F Res]"; [set_solver|].
    iMod (gsp_lend_start_lazy with "LFT PROPH Sto [] Ga Incl Lc £1 £4 Tok F") as "[Gk0 Lent]";
      [set_solver| |].
    { iApply (proph_obs_impl with "Hl"). intros π Hπ. apply Hπ. }
    iMod ("ToQ" with "Res Gk0") as "Q".
    iApply (fupd_mask_mono (↑Nllft)); first set_solver.
    iApply ("Close" $! Q with "[Lent $Q]").
    iNext. iIntros "[Q #Dead]".
    iMod (gsp_lend_stop_lazy with "Sto Lent Q Dead [Law]") as "[Cl $]".
    { iIntros "Q D". by iApply ("Law" with "Q D"). }
    iModIntro. iNext. by iRight.
  Qed.

  (** *** Unregistration *)

  (* begin hide *)
  Local Lemma gsp_alpha_ok_map_α (L : gmap K lrec) (Sh Sh' : gmap positive shrec) :
    (∀ i s', Sh' !! i = Some s' → ∃ s, Sh !! i = Some s ∧ s.(sh_α) = s'.(sh_α)) →
    (∀ k r i, L !! k = Some r → r.(lr_sh) = Some i → is_Some (Sh' !! i)) →
    ([∗ map] k ↦ r ∈ L, gsp_alpha_ok Sh r) ⊢ [∗ map] k ↦ r ∈ L, gsp_alpha_ok Sh' r.
  Proof.
    intros Hα Hsome. apply big_sepM_mono=> k r Hk. rewrite /gsp_alpha_ok.
    destruct (lr_sh r) as [i|] eqn:Hr; [|done].
    destruct (Hsome k r i Hk Hr) as [s' Hs']. destruct (Hα i s' Hs') as (s & Hs & Hss).
    iIntros "[%Ha|$]". iLeft. iPureIntro. intros s0. rewrite Hs'. intros [= <-].
    rewrite -Hss. by apply Ha.
  Qed.

  (* Shrinking the set of keys of a closing share, with the state opened: no record at [k]
     is on the share. *)
  Local Lemma gsp_closing_shrink γ σ i p α Li k :
    σ.(st_sh) !! i = Some (GspShRec p α (Some Li)) → gsp_wf σ →
    (∀ r, σ.(st_L) !! k = Some r → r.(lr_sh) ≠ Some i) →
    own γ (gS (● exSh σ.(st_sh))) -∗ gsp_closing γ i p α Li -∗ ⟨π, gsp_ok σ π⟩ -∗
    ([∗ map] k ↦ r ∈ σ.(st_L), gsp_alpha_ok σ.(st_sh) r) ==∗
      let σ' := GspState σ.(st_free) (<[i := GspShRec p α (Some (delete k Li))]> σ.(st_sh))
        σ.(st_L) σ.(st_t) in
      own γ (gS (● exSh σ'.(st_sh))) ∗ gsp_closing γ i p α (delete k Li) ∗ ⌜gsp_wf σ'⌝ ∗
      ⟨π, gsp_ok σ' π⟩ ∗ ([∗ map] k ↦ r ∈ σ'.(st_L), gsp_alpha_ok σ'.(st_sh) r).
  Proof.
    iIntros (Hi Hwf Hk) "S F #Hobs Al".
    iMod (gsp_S_replace γ _ i _ (GspShRec p α (Some (delete k Li))) with "S F") as "[S F]".
    destruct (gsp_sh_update_pure σ i _ (GspShRec p α (Some (delete k Li))) Hwf Hi)
      as [Hwf' Hok']; [done| |].
    { intros Li' [= <-] k' r Hk' Hr. destruct (decide (k' = k)) as [->|Hne].
      - by destruct (Hk r Hk').
      - rewrite lookup_delete_ne //. destruct Hwf as (_ & _ & Hcl). by apply (Hcl i _ Li Hi). }
    iModIntro. iFrame "S F". iSplit; [done|]. iSplit.
    - iApply (proph_obs_impl with "Hobs"). apply Hok'.
    - iApply (gsp_alpha_ok_map_α with "Al").
      + intros i' s' Hs'. simpl in Hs'. destruct (decide (i' = i)) as [->|Hne].
        * rewrite lookup_insert in Hs'. injection Hs' as <-. by eexists.
        * rewrite lookup_insert_ne // in Hs'. by eexists.
      + intros k' r i' Hk' Hr. simpl. destruct (decide (i' = i)) as [->|Hne].
        * rewrite lookup_insert. by eexists.
        * rewrite lookup_insert_ne //. destruct Hwf as (_ & Hshs & _). by apply (Hshs k' r).
  Qed.
  (* end hide *)

  (** The first step of an unregistration: the share becomes closing; no lend can be added
      to it, and the records on it are among [Li]. *)
  Lemma gsp_unregister_close E γ g EB NL i p α :
    ↑NllftUsr2 ⊆ E →
    gsp_sto γ g EB NL -∗ gsp_reg γ i p α ={E}=∗ ∃ Li, gsp_closing γ i p α Li.
  Proof.
    iIntros (HE) "(%Hγ & _ & #I & _) F".
    iMod (gsp_inv_open with "I") as (σ) "[(A & S & L & %Hwf & #Hobs & Al) [M Hcl]]";
      [destruct Hγ; set_solver|].
    iDestruct (gsp_sh_lookup with "S F") as %Hi.
    set Li := lr_id <$> filter (λ kr, kr.2.(lr_sh) = Some i) σ.(st_L).
    iMod (gsp_S_replace γ _ i _ (GspShRec p α (Some Li)) with "S F") as "[S F]".
    destruct (gsp_sh_update_pure σ i _ (GspShRec p α (Some Li)) Hwf Hi) as [Hwf' Hok']; [done| |].
    { intros Li' [= <-] k r Hk Hr. rewrite /Li lookup_fmap map_lookup_filter Hk /=.
      by rewrite option_guard_True. }
    iMod ("Hcl" $! (GspState σ.(st_free) (<[i := GspShRec p α (Some Li)]> σ.(st_sh)) σ.(st_L) σ.(st_t))
      with "[A S L Al M]") as "_".
    { rewrite /gsp_tl /=. iFrame "A S L M %". iSplit.
      - iApply (proph_obs_impl with "Hobs"). apply Hok'.
      - iApply (gsp_alpha_ok_map_α with "Al").
        + intros i' s' Hs'. destruct (decide (i' = i)) as [->|Hne].
          * rewrite lookup_insert in Hs'. injection Hs' as <-. by eexists.
          * rewrite lookup_insert_ne // in Hs'. by eexists.
        + intros k r i' Hk Hr. destruct (decide (i' = i)) as [->|Hne].
          * rewrite lookup_insert. by eexists.
          * rewrite lookup_insert_ne //. destruct Hwf as (_ & Hshs & _). by apply (Hshs k r). }
    iModIntro. iExists Li. by iFrame.
  Qed.

  (** The last step of an unregistration: no record is on the share. *)
  Lemma gsp_unregister_finish E γ g EB NL i p α :
    ↑NllftUsr2 ⊆ E →
    gsp_sto γ g EB NL -∗ gsp_closing γ i p α ∅ ={E}=∗ gsp_own γ p.
  Proof.
    iIntros (HE) "(%Hγ & _ & #I & _) F".
    iMod (gsp_inv_open with "I") as (σ) "[(A & S & L & %Hwf & #Hobs & Al) [M Hcl]]";
      [destruct Hγ; set_solver|].
    iDestruct (gsp_sh_lookup with "S F") as %Hi.
    have Hno : ∀ k r, σ.(st_L) !! k = Some r → r.(lr_sh) ≠ Some i.
    { intros k r Hk Hr. destruct Hwf as (_ & _ & Hcl). have := Hcl i _ ∅ Hi eq_refl k r Hk Hr.
      by rewrite lookup_empty. }
    iMod (gsp_S_delete with "S F") as "S".
    iMod (gsp_free_alloc _ _ p with "A") as "[A $]".
    destruct (gsp_unregister_pure σ i _ Hwf Hi Hno) as [Hwf' Hok'].
    iMod ("Hcl" $! (GspState (vsp_op p σ.(st_free)) (delete i σ.(st_sh)) σ.(st_L) σ.(st_t))
      with "[A S L Al M]") as "_".
    { rewrite /gsp_tl /=. iFrame "A S L M %". iSplit.
      - iApply (proph_obs_impl with "Hobs"). apply Hok'.
      - iApply (gsp_alpha_ok_map_eq with "Al"). intros k r i' Hk Hr.
        rewrite lookup_delete_ne //. intros ->. by apply (Hno k r). }
    by iModIntro.
  Qed.

  (* begin hide *)
  (* After a settlement by the owner of a closing share: the settler holds the id token of
     the record that was at [k], so no record on the share is left at [k]. *)
  Local Lemma gsp_closing_drop_tok E γ g EB NL i p α Li k γt :
    ↑NllftUsr ∪ ↑NllftUsr2 ⊆ E → Li !! k = Some γt →
    gsp_sto γ g EB NL -∗ gsp_closing γ i p α Li -∗ gsp_tok γt ={E}=∗
      gsp_closing γ i p α (delete k Li) ∗ gsp_tok γt.
  Proof.
    iIntros (HE HLi) "(%Hγ & _ & #m & #OI & _) F Tt".
    destruct Hγ as (Hγ & _). destruct (gsp_name_facts γ Hγ) as (_ & _ & _ & Hγ4 & Hγ5).
    have HON : ↑gspON ⊆ E.
    { etrans; [|exact HE]. rewrite /gspON. apply union_subseteq_l'. solve_ndisj. }
    iInv "OI" as (L') "[>LO Recs]" "HclO".
    iMod (gsp_inv_open with "m") as (σ) "[(A & S & L & %Hwf & #Hobs & Al) [M Hcl]]".
    { set_solver. }
    iDestruct (gsp_sh_lookup with "S F") as %Hi.
    iDestruct (gsp_L_agree with "L LO") as %<-.
    destruct (σ.(st_L) !! k) as [r|] eqn:HL; [destruct (decide (r.(lr_sh) = Some i)) as [Hr|Hr]|].
    - (* a record on the share: it would have the id [γt] *)
      destruct Hwf as (_ & _ & Hcl'). have := Hcl' i _ Li Hi eq_refl k r HL Hr.
      rewrite HLi => [= Hid].
      rewrite (big_sepM_delete _ σ.(st_L) k r) //. iDestruct "Recs" as "[[>Tr _] _]".
      rewrite -Hid. iDestruct (gsp_tok_excl with "Tt Tr") as %[].
    - iMod (gsp_closing_shrink γ σ i p α Li k Hi Hwf with "S F Hobs Al") as "(S & F & %Hwf' & Hobs' & Al)".
      { intros r' Hr'. rewrite HL in Hr'. by injection Hr' as <-. }
      iMod ("Hcl" with "[A S L Al M Hobs']") as "_". { by iFrame "∗#%". }
      iMod ("HclO" with "[LO Recs]") as "_". { iNext. iExists _. iFrame. }
      by iFrame.
    - iMod (gsp_closing_shrink γ σ i p α Li k Hi Hwf with "S F Hobs Al") as "(S & F & %Hwf' & Hobs' & Al)".
      { intros r' Hr'. by rewrite HL in Hr'. }
      iMod ("Hcl" with "[A S L Al M Hobs']") as "_". { by iFrame "∗#%". }
      iMod ("HclO" with "[LO Recs]") as "_". { iNext. iExists _. iFrame. }
      by iFrame.
  Qed.
  (* end hide *)

  (** One step of an unregistration, for the key [k]: a lent-out record on the share is
      refuted (its lifetime is dead, its special token is not returned); a pending record on
      the share is settled, by forcing its payload with the settle mask while holding the
      settle lock, and the lender's element and the residue are deposited for the lender. *)
  Lemma gsp_unregister_step E γ g EB NL i p α Li k :
    ↑Nllft ∪ ↑NL ∪ EB ⊆ E →
    llft_ctx -∗ gsp_sto γ g EB NL -∗ gsp_closing γ i p α Li -∗ [†α] ={E}=∗
      gsp_closing γ i p α (delete k Li).
  Proof.
    iIntros (HE) "#LFT #Sto F #Dead".
    iPoseProof "Sto" as "(%Hγ & _ & #m & #OI & #Lk)". destruct Hγ as (Hγ & HEB & HNL).
    destruct (gsp_name_facts γ Hγ) as (_ & _ & Hγ3 & Hγ4 & Hγ5).
    destruct (gsp_NL_facts EB NL HEB HNL) as (H1 & H2 & H3 & H4).
    have ? := gsp_ON_sub. have ? := gsp_GO_sub. have ? := gsp_ON_disj.
    have ? : (↑NllftUsr ∪ ↑NllftUsr2 : coPset) ⊆ ↑Nllft by rewrite /NllftUsr /NllftUsr2 /Nllft; solve_ndisj.
    have ? : (↑NL .@ "lock" : coPset) ⊆ ↑NL by solve_ndisj.
    have ? : (↑NL .@ "claim" : coPset) ⊆ ↑NL by solve_ndisj.
    have HLk : ↑NL .@ "lock" ⊆ E by set_solver.
    iInv "Lk" as ">K" "HclL".
    have HON : ↑gspON ⊆ E ∖ ↑NL .@ "lock" by set_solver.
    iInv "OI" as (L') "[>LO Recs]" "HclO".
    iMod (gsp_inv_open with "m") as (σ) "[(A & S & L & %Hwf & #Hobs & Al) [M Hcl]]".
    { set_solver. }
    iDestruct (gsp_sh_lookup with "S F") as %Hi.
    iDestruct (gsp_L_agree with "L LO") as %<-.
    destruct (σ.(st_L) !! k) as [r|] eqn:HL; [destruct (decide (r.(lr_sh) = Some i)) as [Hr|Hr]|].
    - have HLi : Li !! k = Some r.(lr_id).
      { destruct Hwf as (_ & _ & Hcl'). exact (Hcl' i _ Li Hi eq_refl k r HL Hr). }
      destruct (lr_ph r) as [lz|γc γx] eqn:Hph.
      + (* lent out: refuted *)
        iDestruct "Al" as "#Al".
        iDestruct (big_sepM_lookup with "Al") as "Ar"; [done|].
        rewrite /gsp_alpha_ok Hr.
        iAssert ([†r.(lr_α)])%I as "#Da".
        { iDestruct "Ar" as "[%Ha|$]". by rewrite -(Ha _ Hi). }
        iEval (rewrite (big_sepM_delete _ σ.(st_L) k r) //) in "Recs".
        iDestruct "Recs" as "[Rec _]". iEval (rewrite /gsp_orec Hph) in "Rec".
        iDestruct "Rec" as "[_ (>Tok & Incl & >£1 & _)]".
        iMod ("Hcl" with "[A S L Al M]") as "_". { by iFrame "∗#%". }
        iMod (lc_fupd_elim_later with "£1 Incl") as (m) "[#Incl £m]".
        iDestruct (guards_weaken_mask _ (↑NllftG ∪ ↑NllftO) with "Incl") as "Incl'";
          [set_solver|].
        iDestruct (llftl_special_open_guard with "LFT") as "SG".
        iDestruct (guards_transitive_additive with "SG Incl'") as "SA".
        iMod (guards_open_later with "SA Tok") as "Op". { set_solver. }
        iMod (lc_fupd_add_laterN with "£m Op") as "[Alive _]".
        iDestruct (llftl_not_own_end with "Alive Da") as %[].
      + (* pending: settled *)
        iEval (rewrite (big_sepM_delete _ σ.(st_L) k r) //) in "Recs".
        iDestruct "Recs" as "[Rec Recs]". iEval (rewrite /gsp_orec Hph) in "Rec".
        iDestruct "Rec" as "[>Tid [>£1 CIx]]".
        iMod (lc_fupd_elim_later with "£1 CIx") as (R) "#CI".
        have HCl : ↑NL .@ "claim" ⊆ E ∖ ↑NL .@ "lock" ∖ ↑gspON ∖ {[γ]} by set_solver.
        iInv "CI" as "[(>Tx & R0)|[>K'|[(>Tp & _)|(>Tp & _)]]]" "HclC".
        2: iDestruct (gsp_lock_excl with "K K'") as %[].
        2,3: iDestruct (gsp_tok_excl with "Tid Tp") as %[].
        iMod (bi.later_exist_except_0 with "R0") as (r0) "(>%Hr0 & >Fr & P)".
        destruct Hr0 as (Hupd & Hid & Hph0).
        iDestruct (gsp_L_lookup with "L Fr") as %HL0. rewrite HL in HL0. injection HL0 as <-.
        iMod (gsp_payload_credit _ 3 with "P") as "[£1 P]".
        iMod ("HclC" with "[K]") as "_". { iNext. iRight. by iLeft. }
        iMod ("Hcl" with "[A S L Al M]") as "_". { by iFrame "∗#%". }
        iMod ("HclO" with "[LO Recs Tid £1]") as "_".
        { iNext. iExists σ.(st_L). iFrame "LO". rewrite (big_sepM_delete _ σ.(st_L) k r) //.
          iFrame "Recs". rewrite /gsp_orec Hph. iFrame. iExists R. iFrame "CI". }
        iMod (gsp_payload_force _ 1 with "P") as "(£ & %v' & Gk & Res)"; [set_solver|].
        iMod (fupd_mask_mono (↑NllftUsr ∪ ↑NllftUsr2) _
          (gsp_tok r.(lr_id) ∗ gsp_own γ (r.(lr_upd) v'))%I with "[Fr Gk]") as "[Tp Fo]";
          [set_solver|by iApply (gsp_settle_finish with "Sto Fr Gk")|].
        iMod (gsp_closing_drop_tok with "Sto F Tp") as "[F Tp]"; [set_solver|exact HLi|].
        have HCl' : ↑NL .@ "claim" ⊆ E ∖ ↑NL .@ "lock" by set_solver.
        iInv "CI" as "[(>Tx' & _)|[>K|[(>Tp' & _)|(>Tp' & _)]]]" "HclC".
        1: iDestruct (gsp_tok_excl with "Tx Tx'") as %[].
        2,3: iDestruct (gsp_tok_excl with "Tp Tp'") as %[].
        iMod ("HclC" with "[Tp £ Fo Res]") as "_".
        { iNext. iRight. iRight. iLeft. iFrame. }
        iMod ("HclL" with "[$K]") as "_". by iModIntro.
    - iMod (gsp_closing_shrink γ σ i p α Li k Hi Hwf with "S F Hobs Al") as "(S & F & %Hwf' & Hobs' & Al)".
      { intros r' Hr'. rewrite HL in Hr'. by injection Hr' as <-. }
      iMod ("Hcl" with "[A S L Al M Hobs']") as "_". { by iFrame "∗#%". }
      iMod ("HclO" with "[LO Recs]") as "_". { iNext. iExists _. iFrame. }
      iMod ("HclL" with "[$K]") as "_". by iModIntro.
    - iMod (gsp_closing_shrink γ σ i p α Li k Hi Hwf with "S F Hobs Al") as "(S & F & %Hwf' & Hobs' & Al)".
      { intros r' Hr'. by rewrite HL in Hr'. }
      iMod ("Hcl" with "[A S L Al M Hobs']") as "_". { by iFrame "∗#%". }
      iMod ("HclO" with "[LO Recs]") as "_". { iNext. iExists _. iFrame. }
      iMod ("HclL" with "[$K]") as "_". by iModIntro.
  Qed.

  (** Unregistration of a share whose lifetime has ended: the lent-out records on the share
      are refuted, the pending ones are settled (the lenders find their elements in their
      claims); the owner gets the element back. *)
  Lemma gsp_unregister E γ g EB NL i p α :
    ↑Nllft ∪ ↑NL ∪ EB ⊆ E →
    llft_ctx -∗ gsp_sto γ g EB NL -∗ gsp_reg γ i p α -∗ [†α] ={E}=∗ gsp_own γ p.
  Proof.
    iIntros (HE) "#LFT #Sto F #Dead".
    have ? : (↑NllftUsr2 : coPset) ⊆ ↑Nllft by rewrite /NllftUsr2 /Nllft; solve_ndisj.
    iMod (gsp_unregister_close with "Sto F") as (Li) "F"; [set_solver|].
    iAssert (∀ Li, gsp_closing γ i p α Li ={E}=∗ gsp_closing γ i p α ∅)%I as "Loop".
    { iIntros (Li'). iInduction Li' as [|k x Li' Hk] "IH" using map_ind.
      - iIntros "F". by iModIntro.
      - iIntros "F". iMod (gsp_unregister_step _ _ _ _ _ _ _ _ _ k with "LFT Sto F Dead") as "F";
          [done|].
        rewrite delete_insert //. by iApply "IH". }
    iMod ("Loop" with "F") as "F".
    iApply (gsp_unregister_finish with "Sto F"). set_solver.
  Qed.
End gsp.
