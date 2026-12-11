(** * Laws of storage protocols with guarded mutable borrows

The pure laws for lending a stored component mutably (see
[design_docs/sp-guarded-mutable-borrows.md], §6). A component [k] (of current value [v]) may
be lent mutably out of a shared element [p_s] and a mutably held element [p_m]; after a write
of [v'] through the borrow, the lender's element becomes [upd v'].

- [vsp_pins p k π]: [p] keeps [k] in the store.
- [vsp_lends p_s p_m k v upd π]: the lending law, made of
  - LND-guard: [p_s ⋅ p_m] guards [k ↦ v];
  - LND-excl: no element compatible with [p_m] guards [k] (at any value);
  - LND-write: writing [v'] through the borrow is a protocol step.

The helper lemmas are used by the protocol library ([typing/gsp_protocol.v]): monotonicity in
[p_s], frame stability of exchanges whose frame contains a guarding element, and sufficient
conditions for LND-excl. The section [Examples] gives instances (a slot map, an arena whose
owner may move slots, a PCell-like protocol, a RefCell-like protocol) with their laws. *)

From stdpp Require Import gmap.
From lrust.prophecy Require Import prophecy.
From lrust.typing Require Export proph_protocol.
From iris.prelude Require Import options.

Section laws.
  Context {K V P : Type} `{Countable K} `{!VerusSP K V P}.
  Implicit Types (p q r : P) (t b : gmap K V) (π : proph_asn).

  (** [p] keeps [k] in the store, in every state it is part of. *)
  Definition vsp_pins p k π := ∀ q t, vsp_rel (vsp_op p q) t π → k ∈ dom t.

  (** LND-guard, LND-excl and LND-write. *)
  Definition vsp_lends (p_s p_m : P) (k : K) (v : V) (upd : V → P) π :=
    vsp_guards (vsp_op p_s p_m) {[k := v]} π ∧
    (∀ p' q t w, vsp_rel (vsp_op (vsp_op p' p_m) q) t π → ¬ vsp_guards p' {[k := w]} π) ∧
    (∀ q t v', vsp_rel (vsp_op (vsp_op p_s p_m) q) t π →
       vsp_rel (vsp_op (vsp_op p_s (upd v')) q) (<[k := v']> t) π).

  Lemma vsp_guards_pins p k v π : vsp_guards p {[k := v]} π → vsp_pins p k π.
  Proof.
    intros Hg q t Hrel. apply elem_of_dom. exists v.
    apply (lookup_weaken {[k := v]}); [apply lookup_singleton|]. by apply (Hg q).
  Qed.

  Lemma vsp_guards_mono p p' b π : vsp_incl p p' → vsp_guards p b π → vsp_guards p' b π.
  Proof.
    intros [r <-] Hg q t Hrel. apply (Hg (vsp_op r q)). by rewrite vsp_associative.
  Qed.

  Lemma vsp_guards_lookup p k v q t π :
    vsp_guards p {[k := v]} π → vsp_rel (vsp_op p q) t π → t !! k = Some v.
  Proof.
    intros Hg Hrel. apply (lookup_weaken {[k := v]}); [apply lookup_singleton|].
    by apply (Hg q).
  Qed.

  Lemma vsp_lends_guard p_s p_m k v upd π :
    vsp_lends p_s p_m k v upd π → vsp_guards (vsp_op p_s p_m) {[k := v]} π.
  Proof. by intros [? _]. Qed.

  (** LND-excl refutes the guards of [k] by any element [p'] next to [p_m]: in particular
      the guards of [k] during the lend, and a second lend of [k] (whose own LND-guard is a
      guard of [k]). *)
  Lemma vsp_lends_excl p_s p_m k v upd p' q t w π :
    vsp_lends p_s p_m k v upd π → vsp_guards p' {[k := w]} π →
    ¬ vsp_rel (vsp_op (vsp_op p' p_m) q) t π.
  Proof. intros (_ & Hex & _) Hg Hrel. by eapply Hex. Qed.

  Lemma vsp_lends_write p_s p_m k v upd q t v' π :
    vsp_lends p_s p_m k v upd π → vsp_rel (vsp_op (vsp_op p_s p_m) q) t π →
    vsp_rel (vsp_op (vsp_op p_s (upd v')) q) (<[k := v']> t) π.
  Proof. intros (_ & _ & Hw). apply Hw. Qed.

  Lemma vsp_op_ac (a b c d : P) :
    vsp_op (vsp_op (vsp_op a b) c) d = vsp_op (vsp_op a c) (vsp_op b d).
  Proof.
    rewrite -(vsp_associative (vsp_op a b)) -(vsp_associative a) -(vsp_associative a).
    f_equal. rewrite (vsp_associative b) (vsp_commutative b c) -vsp_associative. done.
  Qed.

  (** A lend may use more than its shared element: monotonicity in [p_s]. *)
  Lemma vsp_lends_mono p_s p_s' p_m k v upd π :
    vsp_incl p_s p_s' → vsp_lends p_s p_m k v upd π → vsp_lends p_s' p_m k v upd π.
  Proof.
    intros [r <-] (Hg & Hex & Hw). split_and!; [|done|].
    - apply (vsp_guards_mono (vsp_op p_s p_m)); [|done]. exists r.
      rewrite -vsp_associative (vsp_commutative p_m r) vsp_associative. done.
    - intros q t v' Hrel. rewrite vsp_op_ac. apply Hw. by rewrite -vsp_op_ac.
  Qed.

  (** With no shared element. *)
  Lemma vsp_lends_unit_intro p_m k v upd π :
    vsp_guards p_m {[k := v]} π →
    (∀ p' q t w, vsp_rel (vsp_op (vsp_op p' p_m) q) t π → ¬ vsp_guards p' {[k := w]} π) →
    (∀ q t v', vsp_rel (vsp_op p_m q) t π → vsp_rel (vsp_op (upd v') q) (<[k := v']> t) π) →
    vsp_lends vsp_unit p_m k v upd π.
  Proof.
    intros Hg Hex Hw. split_and!; [by rewrite vsp_unit_op|done|].
    intros q t v'. rewrite !vsp_unit_op. apply Hw.
  Qed.

  (** Sufficient conditions for LND-excl. The first: every element next to [p_m] has a frame
      in which [k] is absent or has another value than [w]. *)
  Lemma vsp_excl_of_frames p_m k π :
    (∀ p' q t w, vsp_rel (vsp_op (vsp_op p' p_m) q) t π →
       ∃ q' t', vsp_rel (vsp_op p' q') t' π ∧ t' !! k ≠ Some w) →
    ∀ p' q t w, vsp_rel (vsp_op (vsp_op p' p_m) q) t π → ¬ vsp_guards p' {[k := w]} π.
  Proof.
    intros Hfr p' q t w Hrel Hg. destruct (Hfr p' q t w Hrel) as (q' & t' & Hrel' & Hne).
    apply Hne. by eapply vsp_guards_lookup.
  Qed.

  (** The second: the lent component can be rewritten (through [upd]) to differ from any
      [w], without changing the other elements. *)
  Lemma vsp_excl_of_rewrite p_m k (upd : V → P) π :
    (∀ p' q t w, vsp_rel (vsp_op (vsp_op p' p_m) q) t π →
       ∃ v' t', vsp_rel (vsp_op (vsp_op p' (upd v')) q) t' π ∧ t' !! k ≠ Some w) →
    ∀ p' q t w, vsp_rel (vsp_op (vsp_op p' p_m) q) t π → ¬ vsp_guards p' {[k := w]} π.
  Proof.
    intros Hrw. apply vsp_excl_of_frames. intros p' q t w Hrel.
    destruct (Hrw p' q t w Hrel) as (v' & t' & Hrel' & Hne).
    exists (vsp_op (upd v') q), t'. rewrite vsp_associative. done.
  Qed.

  (** Frame stability: an exchange whose frame contains an element [p] that guards [b]
      leaves [b] in the store and does not deposit or withdraw any key of [b]. *)
  Lemma vsp_guards_exchange_frame p b r p1 p2 b1 b2 t1 t2 π :
    vsp_guards p b π →
    vsp_rel (vsp_op p1 (vsp_op p r)) t1 π → vsp_rel (vsp_op p2 (vsp_op p r)) t2 π →
    t1 ##ₘ b1 → t2 ##ₘ b2 →
    b ⊆ t1 ∧ b ⊆ t2 ∧ b ##ₘ b1 ∧ b ##ₘ b2.
  Proof.
    intros Hg Hrel1 Hrel2 Hd1 Hd2.
    rewrite vsp_associative (vsp_commutative p1) -vsp_associative in Hrel1.
    rewrite vsp_associative (vsp_commutative p2) -vsp_associative in Hrel2.
    have Hs1 := Hg _ _ Hrel1. have Hs2 := Hg _ _ Hrel2.
    split_and!; [done|done|by eapply map_disjoint_weaken_l|by eapply map_disjoint_weaken_l].
  Qed.

  (** The physical stores of an exchange: if the lent entries [W] are in the store seen by
      the relation before and after ([W ⊆ t1], [W ⊆ t2]), then the stores without them are
      exchanged in the same way. *)
  Lemma map_exchange_difference (W t1 t2 b1 b2 : gmap K V) :
    W ⊆ t1 → W ⊆ t2 → t1 ##ₘ b1 → t2 ##ₘ b2 → t1 ∪ b1 = t2 ∪ b2 →
    t1 ∖ W ##ₘ b1 ∧ t2 ∖ W ##ₘ b2 ∧ (t1 ∖ W) ∪ b1 = (t2 ∖ W) ∪ b2.
  Proof.
    intros Hs1 Hs2 Hd1 Hd2 Heq.
    split_and!; [eapply map_disjoint_weaken_l; [done|apply map_subseteq_difference_l; done]..|].
    apply map_eq=> i. rewrite !lookup_union !lookup_difference.
    destruct (W !! i) as [w|] eqn:Hw.
    - have H1 : t1 !! i = Some w by eapply (lookup_weaken W).
      have H2 : t2 !! i = Some w by eapply (lookup_weaken W).
      have -> : b1 !! i = None by eapply map_disjoint_Some_l.
      have -> : b2 !! i = None by eapply map_disjoint_Some_l.
      done.
    - by rewrite -!lookup_union Heq.
  Qed.

  (** Exchanges with a frame that contains a guarding element [p] of [W], in terms of the
      stores without [W]. *)
  Lemma vsp_guards_exchange_difference p W r p1 p2 b1 b2 t1 t2 π :
    vsp_guards p W π →
    vsp_rel (vsp_op p1 (vsp_op p r)) t1 π → vsp_rel (vsp_op p2 (vsp_op p r)) t2 π →
    t1 ##ₘ b1 → t2 ##ₘ b2 → t1 ∪ b1 = t2 ∪ b2 →
    W ⊆ t1 ∧ W ⊆ t2 ∧ W ##ₘ b1 ∧ W ##ₘ b2 ∧
    t1 ∖ W ##ₘ b1 ∧ t2 ∖ W ##ₘ b2 ∧ (t1 ∖ W) ∪ b1 = (t2 ∖ W) ∪ b2.
  Proof.
    intros Hg Hr1 Hr2 Hd1 Hd2 Heq.
    destruct (vsp_guards_exchange_frame p W r p1 p2 b1 b2 t1 t2 π Hg Hr1 Hr2 Hd1 Hd2)
      as (Hs1 & Hs2 & ? & ?).
    have := map_exchange_difference W t1 t2 b1 b2 Hs1 Hs2 Hd1 Hd2 Heq. naive_solver.
  Qed.
End laws.

(** ** Example protocols *)

(** A partial monoid of finite maps: the union of disjoint maps, [None] if they overlap. *)
Section pmap.
  Context {I A : Type} `{Countable I}.

  Local Instance pmap_disjoint_dec : RelDecision (map_disjoint (M:=gmap I) (A:=A)).
  Proof. intros m1 m2. apply (map_relation_dec (λ _ _ _, False) (λ _ _, True) (λ _ _, True)). Defined.

  Definition pmap_op (a b : option (gmap I A)) : option (gmap I A) :=
    match a, b with
    | Some m1, Some m2 => if decide (m1 ##ₘ m2) then Some (m1 ∪ m2) else None
    | _, _ => None
    end.
  Global Arguments pmap_op : simpl never.

  Lemma pmap_op_comm a b : pmap_op a b = pmap_op b a.
  Proof.
    destruct a as [m1|], b as [m2|]; [|done..]. rewrite /pmap_op.
    case_decide as H1; case_decide as H2; [|by symmetry in H1|by symmetry in H2|done].
    by rewrite map_union_comm.
  Qed.

  Lemma pmap_op3_l m1 m2 m3 :
    pmap_op (Some m1) (pmap_op (Some m2) (Some m3)) =
      if decide (m1 ##ₘ m2 ∧ m1 ##ₘ m3 ∧ m2 ##ₘ m3) then Some (m1 ∪ (m2 ∪ m3)) else None.
  Proof.
    rewrite /pmap_op. case_decide as Ha; case_decide as Hb; try case_decide as Hc;
      rewrite ?map_disjoint_union_r in Hb; naive_solver.
  Qed.

  Lemma pmap_op3_r m1 m2 m3 :
    pmap_op (pmap_op (Some m1) (Some m2)) (Some m3) =
      if decide (m1 ##ₘ m2 ∧ m1 ##ₘ m3 ∧ m2 ##ₘ m3) then Some ((m1 ∪ m2) ∪ m3) else None.
  Proof.
    rewrite /pmap_op. case_decide as Ha; case_decide as Hb; try case_decide as Hc;
      rewrite ?map_disjoint_union_l in Hb; naive_solver.
  Qed.

  Lemma pmap_op_assoc a b c : pmap_op a (pmap_op b c) = pmap_op (pmap_op a b) c.
  Proof.
    destruct a as [m1|], b as [m2|], c as [m3|]; try done.
    - rewrite pmap_op3_l pmap_op3_r. case_decide; [by rewrite map_union_assoc|done].
    - rewrite /pmap_op. by case_decide.
  Qed.

  Lemma pmap_op_unit a : pmap_op a (Some ∅) = a.
  Proof.
    destruct a as [m|]; [|done]. rewrite /pmap_op decide_True; [|apply map_disjoint_empty_r].
    by rewrite right_id_L.
  Qed.

  Lemma pmap_op_Some a b m : pmap_op a b = Some m →
    ∃ m1 m2, a = Some m1 ∧ b = Some m2 ∧ m1 ##ₘ m2 ∧ m = m1 ∪ m2.
  Proof.
    destruct a as [m1|], b as [m2|]; try done. rewrite /pmap_op.
    case_decide; [|done]. intros [= <-]. eauto 10.
  Qed.

  Lemma pmap_op_Some_Some m1 m2 : m1 ##ₘ m2 → pmap_op (Some m1) (Some m2) = Some (m1 ∪ m2).
  Proof. intros. rewrite /pmap_op decide_True //. Qed.

  (** Replacing the value of an entry. *)
  Lemma pmap_op_replace a b i x y m :
    pmap_op (pmap_op a (Some {[i := x]})) b = Some m →
    pmap_op (pmap_op a (Some {[i := y]})) b = Some (<[i := y]> m).
  Proof.
    intros Hm. destruct (pmap_op_Some _ _ _ Hm) as (m12 & m3 & H12 & -> & Hd & ->).
    destruct (pmap_op_Some _ _ _ H12) as (m1 & ? & -> & [= <-] & Hd1 & ->).
    apply map_disjoint_singleton_r in Hd1.
    apply map_disjoint_union_l in Hd as [Hd13 Hd3]. apply map_disjoint_singleton_l in Hd3.
    rewrite pmap_op_Some_Some; [|by apply map_disjoint_singleton_r].
    rewrite pmap_op_Some_Some; last first.
    { apply map_disjoint_union_l. split; [done|by apply map_disjoint_singleton_l]. }
    f_equal. apply map_eq=> j. destruct (decide (i = j)) as [<-|Hij].
    - rewrite lookup_insert !lookup_union Hd1 lookup_singleton /=. by destruct (m3 !! i).
    - rewrite lookup_insert_ne // !lookup_union !lookup_singleton_ne //.
  Qed.
End pmap.

(** An exclusive element: at most one [XOne x] in a valid composite. *)
Inductive xo (X : Type) := XNone | XOne (x : X) | XBot.
Global Arguments XNone {_}. Global Arguments XOne {_} _. Global Arguments XBot {_}.

Definition xo_op {X} (a b : xo X) : xo X :=
  match a, b with
  | XNone, _ => b
  | _, XNone => a
  | _, _ => XBot
  end.

Lemma xo_op_comm {X} (a b : xo X) : xo_op a b = xo_op b a.
Proof. by destruct a, b. Qed.
Lemma xo_op_assoc {X} (a b c : xo X) : xo_op a (xo_op b c) = xo_op (xo_op a b) c.
Proof. by destruct a, b, c. Qed.
Lemma xo_op_unit {X} (a : xo X) : xo_op a XNone = a.
Proof. by destruct a. Qed.

(** *** A slot map

Slot permissions [SlotPerm i v] (for each slot, at most one), and the relation [t = m]: the
store is the map of the permissions. Slot [i] is lent from [&uniq SlotPerm i v] alone (no
shared element). *)
Section slot_map.
  Context {V : Type}.

  Global Program Instance slot_map_sp : VerusSP nat V (option (gmap nat V)) := {|
    vsp_op := pmap_op;
    vsp_rel p t _ := p = Some t;
    vsp_unit := Some ∅;
  |}.
  Next Obligation. apply pmap_op_comm. Qed.
  Next Obligation. apply pmap_op_assoc. Qed.
  Next Obligation. apply pmap_op_unit. Qed.

  Definition SlotPerm (i : nat) (v : V) : option (gmap nat V) := Some {[i := v]}.

  Lemma slot_map_guards i v π : vsp_guards (SlotPerm i v) {[i := v]} π.
  Proof.
    intros q t Hrel. simpl in Hrel. destruct (pmap_op_Some _ _ _ Hrel) as (m1 & m2 & [= <-] & -> & ? & ->).
    by apply map_union_subseteq_l.
  Qed.

  Lemma slot_map_lends i v π : vsp_lends vsp_unit (SlotPerm i v) i v (SlotPerm i) π.
  Proof.
    apply vsp_lends_unit_intro; [apply slot_map_guards| |].
    - intros p' q t w Hrel Hg. simpl in Hrel.
      destruct (pmap_op_Some _ _ _ Hrel) as (m12 & m3 & H12 & -> & _ & ->).
      destruct (pmap_op_Some _ _ _ H12) as (m1 & m2 & -> & [= <-] & Hd & ->).
      have Hm1 : m1 !! i = Some w.
      { eapply (vsp_guards_lookup _ _ _ vsp_unit); [done|]. simpl. by rewrite pmap_op_unit. }
      rewrite map_disjoint_singleton_r in Hd. congruence.
    - intros q t v' Hrel. simpl in *.
      destruct (pmap_op_Some _ _ _ Hrel) as (m1 & m2 & [= <-] & -> & Hd & ->).
      rewrite map_disjoint_singleton_l in Hd.
      rewrite pmap_op_Some_Some; [|by apply map_disjoint_singleton_l].
      by rewrite insert_union_l insert_singleton.
  Qed.
End slot_map.

(** *** An arena whose owner may move slots

The owner element [ArenaOwn N M] (exactly one in a valid composite) records the set [N] of
the allocated slots (the domain of the slot permissions) and the map [M] of the moved slots,
at the values of their permissions. The store holds the contents of the slots that are not
moved. The owner can move slot [i] (a withdrawal of the contents, whose value it does not
know) without the permission of the slot, and put it back. A mutable borrow of slot [i]
([&mut arena[i]]) needs the owner (shared) and the permission of the slot (mutably held): the
owner alone may move the slot, so the permission alone does not keep the contents in the
store. *)
Section arena.
  Context {V : Type}.
  Local Notation AP := (xo (gset nat * gmap nat V) * option (gmap nat V))%type.

  Definition arena_op (a b : AP) : AP := (xo_op a.1 b.1, pmap_op a.2 b.2).

  Definition arena_rel (p : AP) (t : gmap nat V) : Prop :=
    ∃ N M m, p = (XOne (N, M), Some m) ∧ dom m = N ∧ M ⊆ m ∧
      t = filter (λ kv, kv.1 ∉ dom M) m.

  Global Program Instance arena_sp : VerusSP nat V AP := {|
    vsp_op := arena_op;
    vsp_rel p t _ := arena_rel p t;
    vsp_unit := (XNone, Some ∅);
  |}.
  Next Obligation. intros [] []. by rewrite /arena_op xo_op_comm pmap_op_comm. Qed.
  Next Obligation. intros [] [] []. by rewrite /arena_op xo_op_assoc pmap_op_assoc. Qed.
  Next Obligation. intros []. by rewrite /arena_op xo_op_unit pmap_op_unit. Qed.

  Definition ArenaOwn (N : gset nat) (M : gmap nat V) : AP := (XOne (N, M), Some ∅).
  Definition ArenaSlot (i : nat) (v : V) : AP := (XNone, Some {[i := v]}).

  (** A valid composite of the owner and other elements [q]. *)
  Lemma arena_rel_own N M q t :
    arena_rel (arena_op (ArenaOwn N M) q) t →
    ∃ m, q = (XNone, Some m) ∧ dom m = N ∧ M ⊆ m ∧ t = filter (λ kv, kv.1 ∉ dom M) m.
  Proof.
    intros (N' & M' & m & Hp & Hdom & HM & ->). destruct q as [[] qm]; try done.
    rewrite /arena_op /= in Hp. injection Hp as <- <- Hm.
    rewrite pmap_op_comm pmap_op_unit in Hm. subst qm. eauto.
  Qed.

  Lemma arena_slot_inv N M i v q t :
    arena_rel (arena_op (arena_op (ArenaOwn N M) (ArenaSlot i v)) q) t →
    ∃ m, q = (XNone, Some m) ∧ m !! i = None ∧ dom (<[i := v]> m) = N ∧ M ⊆ <[i := v]> m ∧
      t = filter (λ kv, kv.1 ∉ dom M) (<[i := v]> m).
  Proof.
    intros Hrel. change (arena_op (arena_op (ArenaOwn N M) (ArenaSlot i v)) q) with
      (vsp_op (vsp_op (ArenaOwn N M) (ArenaSlot i v)) q) in Hrel.
    rewrite -vsp_associative in Hrel.
    destruct (arena_rel_own _ _ _ _ Hrel) as (m' & Hq & Hdom & HM & ->).
    destruct q as [qo [m|]]; rewrite /= /arena_op /= in Hq; injection Hq as Ho Hm;
      [|by rewrite pmap_op_comm in Hm].
    destruct qo; try done. rewrite /pmap_op in Hm. case_decide as Hd; [|done].
    injection Hm as <-. apply map_disjoint_singleton_l in Hd.
    exists m. rewrite insert_union_singleton_l. eauto 10.
  Qed.

  Lemma arena_lends N M i v π :
    i ∉ dom M → (∀ w : V, ∃ w', w' ≠ w) →
    vsp_lends (ArenaOwn N M) (ArenaSlot i v) i v (ArenaSlot i) π.
  Proof.
    intros HiM Hval. split_and!.
    - intros q t Hrel. destruct (arena_slot_inv _ _ _ _ _ _ Hrel) as (m & -> & Hi & _ & _ & ->).
      apply map_singleton_subseteq_l. apply map_lookup_filter_Some. by rewrite lookup_insert.
    - apply vsp_excl_of_frames. intros p' q t w Hrel.
      destruct (Hval w) as [w' Hw'].
      destruct Hrel as (N' & M' & m & Hp & Hdom & HM' & ->).
      destruct (decide (i ∈ dom M')) as [HiM'|HiM'].
      + (* slot [i] is moved: it is absent from the store *)
        exists (vsp_op (ArenaSlot i v) q), (filter (λ kv, kv.1 ∉ dom M') m). split.
        * exists N', M', m. by rewrite vsp_associative Hp.
        * intros Hf. apply map_lookup_filter_Some in Hf as [_ Hf]. done.
      + (* the frame: the permission of [i] at another value [w'], and [q] *)
        destruct p' as [po pm], q as [qo qm]. rewrite /= /arena_op /= in Hp.
        injection Hp as Ho Hm.
        have Hi : i ∈ dom m.
        { destruct (pmap_op_Some _ _ _ Hm) as (? & ? & H12 & _ & _ & ->).
          destruct (pmap_op_Some _ _ _ H12) as (? & ? & _ & [= <-] & _ & ->).
          rewrite !dom_union_L dom_singleton_L. set_solver. }
        exists (vsp_op (ArenaSlot i w') (qo, qm)), (filter (λ kv, kv.1 ∉ dom M') (<[i := w']> m)).
        split.
        * exists N', M', (<[i := w']> m). split_and!.
          -- rewrite vsp_associative /vsp_op /= /arena_op /= Ho.
             f_equal. by apply (pmap_op_replace _ _ _ v).
          -- rewrite dom_insert_L -Hdom. set_solver.
          -- apply insert_subseteq_r; [by apply not_elem_of_dom|done].
          -- done.
        * rewrite map_lookup_filter lookup_insert /= option_guard_True //. congruence.
    - intros q t v' Hrel. destruct (arena_slot_inv _ _ _ _ _ _ Hrel) as (m & -> & Hi & Hdom & HM & ->).
      exists N, M, (<[i := v']> m). split_and!.
      + rewrite /= /arena_op /= /pmap_op. rewrite decide_True; [|apply map_disjoint_empty_l].
        rewrite left_id_L decide_True; [|by apply map_disjoint_singleton_l].
        by rewrite insert_union_singleton_l.
      + by rewrite !dom_insert_L in Hdom |- *.
      + apply insert_subseteq_r; [by apply not_elem_of_dom|].
        apply map_subseteq_spec=> j x Hj.
        have Hij : i ≠ j by intros ->; apply HiM, elem_of_dom; eauto.
        rewrite -(lookup_insert_ne m i j v) //. by eapply (lookup_weaken M).
      + rewrite !map_filter_insert_True //. by rewrite insert_insert.
  Qed.

  (** The owner moves slot [i] (allocated and not moved): the contents are withdrawn, with
      the value chosen from the store. *)
  Lemma arena_move N M i π :
    i ∈ N → i ∉ dom M →
    vsp_exchanges_nondeterministic (ArenaOwn N M) ∅
      (λ p b, ∃ v, p = ArenaOwn N (<[i := v]> M) ∧ b = {[i := v]})
      (λ q t, match t !! i with
              | Some v => (ArenaOwn N (<[i := v]> M), {[i := v]}, delete i t)
              | None => (ArenaOwn N M, ∅, t) end) π.
  Proof.
    intros HiN HiM q t Hrel.
    destruct (arena_rel_own _ _ _ _ Hrel) as (m & -> & Hdom & HM & ->).
    have [v Hv] : is_Some (m !! i) by apply elem_of_dom; rewrite Hdom.
    have Ht : filter (λ kv, kv.1 ∉ dom M) m !! i = Some v.
    { apply map_lookup_filter_Some. split; [done|]. done. }
    rewrite Ht. split_and!.
    - eauto.
    - exists N, (<[i := v]> M), m. split_and!; [|done| |].
      + by rewrite /= /arena_op /= pmap_op_comm pmap_op_unit.
      + by apply insert_subseteq_l.
      + apply map_eq=> j. destruct (decide (j = i)) as [->|Hj].
        * rewrite lookup_delete. symmetry. apply map_lookup_filter_None. right.
          intros ??. rewrite dom_insert_L. set_solver.
        * rewrite lookup_delete_ne // !map_lookup_filter. destruct (m !! j); simpl; [|done].
          rewrite dom_insert_L !option_guard_bool_decide. repeat case_bool_decide; set_solver.
    - apply map_disjoint_empty_r.
    - apply map_disjoint_singleton_r, lookup_delete.
    - rewrite right_id_L -insert_union_singleton_r ?lookup_delete //. by rewrite insert_delete.
  Qed.

  (** The owner puts the contents of a moved slot back (at the value of its permission). *)
  Lemma arena_put_back N M i v π :
    M !! i = Some v → vsp_deposits (ArenaOwn N M) {[i := v]} (ArenaOwn N (delete i M)) π.
  Proof.
    intros HiM q t Hrel.
    destruct (arena_rel_own _ _ _ _ Hrel) as (m & -> & Hdom & HM & ->).
    have Hmi : m !! i = Some v by eapply (lookup_weaken M).
    have Hn : filter (λ kv, kv.1 ∉ dom M) m !! i = None.
    { apply map_lookup_filter_None. right. intros x _ Hx. apply Hx, elem_of_dom. eauto. }
    exists (filter (λ kv, kv.1 ∉ dom (delete i M)) m). split_and!.
    - exists N, (delete i M), m. split_and!; [|done| |done].
      + by rewrite /= /arena_op /= pmap_op_comm pmap_op_unit.
      + etrans; [apply delete_subseteq|done].
    - by apply map_disjoint_singleton_r.
    - rewrite -insert_union_singleton_r //. apply map_eq=> j.
      destruct (decide (j = i)) as [->|Hj].
      + rewrite lookup_insert map_lookup_filter Hmi /= option_guard_True //.
        rewrite dom_delete_L. set_solver.
      + rewrite lookup_insert_ne // !map_lookup_filter. destruct (m !! j); simpl; [|done].
        rewrite dom_delete_L !option_guard_bool_decide. repeat case_bool_decide; set_solver.
  Qed.
End arena.

(** *** A PCell-like protocol

The owner side is [CellHere] (the contents are in the store) or [CellMoving f] (the contents
were moved out, at the value [f]); the permission is [CellPerm f]. A valid composite has
exactly one owner element and one permission. The stored values are the values [f] of the
contents (their location is that of the cell, not part of the protocol). *)
Section pcell.
  Context {F : Type}.
  Local Notation CP := (xo (option F) * xo F)%type.

  Definition cell_op (a b : CP) : CP := (xo_op a.1 b.1, xo_op a.2 b.2).

  Definition cell_rel (p : CP) (t : gmap unit F) : Prop :=
    match p with
    | (XOne None, XOne f) => t = {[() := f]}
    | (XOne (Some f'), XOne f) => f' = f ∧ t = ∅
    | _ => False
    end.

  Global Program Instance pcell_sp : VerusSP unit F CP := {|
    vsp_op := cell_op;
    vsp_rel p t _ := cell_rel p t;
    vsp_unit := (XNone, XNone);
  |}.
  Next Obligation. intros [] []. by rewrite /cell_op xo_op_comm (xo_op_comm _.2). Qed.
  Next Obligation. intros [] [] []. by rewrite /cell_op !xo_op_assoc. Qed.
  Next Obligation. intros []. by rewrite /cell_op !xo_op_unit. Qed.

  Definition CellHere : CP := (XOne None, XNone).
  Definition CellMoving (f : F) : CP := (XOne (Some f), XNone).
  Definition CellPerm (f : F) : CP := (XNone, XOne f).

  Lemma cell_rel_here_perm f q t :
    cell_rel (cell_op (cell_op CellHere (CellPerm f)) q) t → q = (XNone, XNone) ∧ t = {[() := f]}.
  Proof. destruct q as [[] []]; simpl; naive_solver. Qed.

  (** (L2): the owner and the permission guard the contents. *)
  Lemma pcell_guards f π : vsp_guards (cell_op CellHere (CellPerm f)) {[() := f]} π.
  Proof. intros q t Hrel. by destruct (cell_rel_here_perm f q t Hrel) as [_ ->]. Qed.

  (** (L1): moving the contents out, without knowing their value. *)
  Lemma pcell_move π :
    vsp_exchanges_nondeterministic CellHere ∅ (λ p b, ∃ f, p = CellMoving f ∧ b = {[() := f]})
      (λ q t, match t !! () with
              | Some f => (CellMoving f, {[() := f]}, ∅)
              | None => (CellHere, ∅, t) end) π.
  Proof.
    intros [qo qp] t Hrel. destruct qo; simpl in Hrel; [|done..].
    destruct qp as [|f|]; [done| |done]. subst t. rewrite lookup_singleton. simpl.
    split; [eauto|]. split; [done|].
    split_and!; [apply map_disjoint_empty_r|apply map_disjoint_empty_l|].
    by rewrite left_id_L right_id_L.
  Qed.

  Lemma pcell_put_back f π : vsp_deposits (CellMoving f) {[() := f]} CellHere π.
  Proof.
    intros [qo qp] t Hrel. destruct qo; simpl in Hrel; [|done..].
    destruct qp as [|f'|]; [done| |done]. destruct Hrel as [<- ->].
    exists {[() := f]}. split_and!; [done|apply map_disjoint_empty_l|by rewrite left_id_L].
  Qed.

  (** (L3): the contents are lent out of the shared owner and the mutably held permission.
      LND-excl needs two different values. *)
  Lemma pcell_lends f π : (∀ w : F, ∃ w', w' ≠ w) →
    vsp_lends CellHere (CellPerm f) () f CellPerm π.
  Proof.
    intros Hval. split_and!; [apply pcell_guards| |].
    - apply vsp_excl_of_frames. intros [po pp] q t w Hrel. destruct (Hval w) as [w' Hw'].
      simpl in Hrel. destruct po as [|[f0|]|], pp, q as [[|[f1|]|] []]; simpl in Hrel; try done.
      (* the frame gives another value [w'], or the contents are moved out *)
      all: first
        [ exists (XNone, XOne w'), {[() := w']}; split; [simpl; done|rewrite lookup_singleton; congruence]
        | exists (XOne None, XOne w'), {[() := w']};
          split; [simpl; done|rewrite lookup_singleton; congruence]
        | destruct Hrel as [_ ->]; exists (XOne (Some f1), XOne f1), ∅; split; [simpl; done|done]
        | destruct Hrel as [_ ->]; exists (XNone, XOne f0), ∅; split; [simpl; done|done] ].
    - intros q t v' Hrel. destruct (cell_rel_here_perm f q t Hrel) as [-> ->].
      by rewrite insert_singleton.
  Qed.
End pcell.

(** *** A RefCell-like protocol (the laws of the lend-by-withdrawal rule)

The cell holds one value. Readers own [RcRead n v] ([n] readers of the value [v]); a writer
owns [RcWrite v], or [RcLent] while its value is lent through a mutable borrow. A valid
composite has either readers or a writer. A reader guards the value; a writer's borrow is a
withdrawal [RcWrite v → RcLent] and, at its end, a deposit [RcLent → RcWrite v']. *)
Section refcell.
  Context {V : Type} `{!EqDecision V}.

  Inductive rc_elem := RcNone | RcRead (n : positive) (v : V) | RcWrite (v : V) | RcLent | RcBot.

  Definition rc_op (a b : rc_elem) : rc_elem :=
    match a, b with
    | RcNone, _ => b
    | _, RcNone => a
    | RcRead n v, RcRead m w => if decide (v = w) then RcRead (n + m) v else RcBot
    | _, _ => RcBot
    end.

  Definition rc_rel (p : rc_elem) (t : gmap unit V) : Prop :=
    match p with
    | RcNone => ∃ v, t = {[() := v]}
    | RcRead _ v | RcWrite v => t = {[() := v]}
    | RcLent => t = ∅
    | RcBot => False
    end.

  Global Program Instance refcell_sp : VerusSP unit V rc_elem := {|
    vsp_op := rc_op;
    vsp_rel p t _ := rc_rel p t;
    vsp_unit := RcNone;
  |}.
  Next Obligation.
    intros [] []; try done; simpl. do 2 case_decide; subst; try done. f_equal. lia.
  Qed.
  Next Obligation.
    intros [] [] []; try done; simpl; repeat (case_decide; simpl); subst; try done.
    f_equal. lia.
  Qed.
  Next Obligation. by intros []. Qed.

  Lemma refcell_read_guards n v π : vsp_guards (RcRead n v) {[() := v]} π.
  Proof. intros [] t; simpl; try done; [by intros ->|]. case_decide; [subst; by intros ->|done]. Qed.

  Lemma refcell_borrow_mut v π : vsp_withdraws (RcWrite v) RcLent {[() := v]} π.
  Proof.
    intros [] t; simpl; try done. intros ->. exists ∅.
    split_and!; [done|apply map_disjoint_empty_l|by rewrite left_id_L].
  Qed.

  Lemma refcell_return v' π : vsp_deposits RcLent {[() := v']} (RcWrite v') π.
  Proof.
    intros [] t; simpl; try done. intros ->. exists {[() := v']}.
    split_and!; [done|apply map_disjoint_empty_l|by rewrite left_id_L].
  Qed.
End refcell.
