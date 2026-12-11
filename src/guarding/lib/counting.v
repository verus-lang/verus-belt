From iris.base_logic.lib Require Import invariants.
From iris.base_logic Require Export base_logic.
From iris.proofmode Require Import tactics.
From iris.algebra Require Import auth.
From stdpp Require Import gmap gmultiset.
From iris Require Import options.

Require Import guarding.guard.
Require Import guarding.storage_protocol.protocol.

(** * Keyed counting permissions

    Leaf's counting protocol ([examples/counting.v] of the Leaf development; thesis §4.5.4)
    lifted pointwise to a [gmap] of keys, so that one global instance serves every key.
    For a key [k] and a family [R : K → iProp], the laws are:
    - [cnt_deposit]: [R k] can be deposited, giving the counter [cnt_counter γ k 0];
    - [cnt_withdraw]: the counter at 0 gives [R k] back;
    - [cnt_issue]: [cnt_counter γ k n ⊣⊢ cnt_counter γ k (S n) ∗ cnt_ref γ k];
    - [cnt_ref_guard], [cnt_counter_guard]: a reference and a counter guard [R k].
    So [cnt_counter γ k n] means that [n] references for [k] are out.
    Several counters may exist for the same key; each one stores its own copy of [R k]. *)

Inductive Co := Refs (n: nat) | Counters (z: Z) (c: nat).
(* [Counters z c]: the sum [z] of the counters minus the outstanding references, and the
   number [c] of counters minus one. *)

Global Instance co_inhabited : Inhabited Co := populate (Refs 0).

Definition co_op (x y: Co) : Co :=
  match x, y with
  | Refs a, Refs b => Refs (a + b)
  | Refs a, Counters z c | Counters z c, Refs a => Counters (z - Z.of_nat a) c
  | Counters z c, Counters z' c' => Counters (z + z') (c + c' + 1)
  end.
Definition co_inv (x: Co) : Prop :=
  match x with Refs n => n = 0 | Counters z _ => z = 0%Z end.
Definition co_interp (x: Co) : nat :=
  match x with Refs _ => 0 | Counters _ c => S c end.

Lemma co_op_assoc x y z : co_op x (co_op y z) = co_op (co_op x y) z.
Proof. destruct x, y, z; simpl; f_equal; lia. Qed.
Lemma co_op_comm x y : co_op x y = co_op y x.
Proof. destruct x, y; simpl; f_equal; lia. Qed.
Lemma co_op_unit_r x : co_op x (Refs 0) = x.
Proof. destruct x; simpl; f_equal; lia. Qed.
Lemma co_op_unit_l x : co_op (Refs 0) x = x.
Proof. by rewrite co_op_comm co_op_unit_r. Qed.
Lemma co_interp_op x y : co_interp (co_op x y) = co_interp x + co_interp y.
Proof. destruct x, y; simpl; lia. Qed.

Section keyed.
  Context {K: Type} `{Countable K}.

  (** The protocol monoid: a finite map of keys to [Co], up to [Refs 0] entries. *)
  Inductive KP := KP_of (m: gmap K Co).
  Definition kp_get (p: KP) (k: K) : Co := match p with KP_of m => m !!! k end.

  Global Instance kp_equiv : Equiv KP := λ p q, ∀ k, kp_get p k = kp_get q k.
  Global Instance kp_op : Op KP := λ p q,
    match p, q with KP_of m1, KP_of m2 => KP_of (union_with (λ a b, Some (co_op a b)) m1 m2) end.
  Global Instance kp_unit : Unit KP := KP_of ∅.
  Global Instance kp_valid : Valid KP := λ _, True.
  Global Instance kp_pcore : PCore KP := λ _, None.
  Global Instance kp_inv : SPInv KP := λ p, ∀ k, co_inv (kp_get p k).

  Global Instance kp_equivalence : @Equivalence KP (≡).
  Proof. split; [by intros ??|by intros ????|intros ??? H1 H2 ?; by rewrite H1 H2]. Qed.

  Lemma kp_get_op p q k : kp_get (p ⋅ q) k = co_op (kp_get p k) (kp_get q k).
  Proof.
    destruct p as [m1], q as [m2]. rewrite /kp_get /op /kp_op !lookup_total_alt lookup_union_with.
    destruct (m1 !! k) as [[]|], (m2 !! k) as [[]|]; simpl; f_equal; lia.
  Qed.
  Lemma kp_get_unit k : kp_get ε k = Refs 0.
  Proof. by rewrite /kp_get /ε /kp_unit lookup_total_empty. Qed.
  Lemma kp_get_singleton k c k' :
    kp_get (KP_of {[k := c]}) k' = if decide (k = k') then c else Refs 0.
  Proof.
    rewrite /kp_get. case_decide; subst.
    - by rewrite lookup_total_singleton.
    - by rewrite lookup_total_singleton_ne.
  Qed.

  Lemma kp_ra_mixin : RAMixin KP.
  Proof.
    split; try apply _; try done.
    - intros p q1 q2 Hq k. by rewrite !kp_get_op Hq.
    - intros p q r k. rewrite !kp_get_op. apply co_op_assoc.
    - intros p q k. rewrite !kp_get_op. apply co_op_comm.
  Qed.

  (** The storage monoid: multisets of keys (one element per stored copy of [R k]). *)
  Local Instance kb_valid : Valid (gmultiset K) := λ _, True.
  Local Instance kb_pcore : PCore (gmultiset K) := λ _, None.
  Local Instance kb_op : Op (gmultiset K) := disj_union.
  Local Instance kb_unit : Unit (gmultiset K) := (∅ : gmultiset K).

  Lemma kb_ra_mixin : RAMixin (gmultiset K).
  Proof.
    split; try apply _; try done.
    - intros X Y1 Y2 ->%leibniz_equiv. done.
    - intros X Y Z. apply leibniz_equiv_iff. rewrite /op /kb_op. by rewrite assoc.
    - intros X Y. apply leibniz_equiv_iff. rewrite /op /kb_op. apply (comm_L (⊎)).
  Qed.

  Fixpoint nrep (k: K) (n: nat) : gmultiset K :=
    match n with 0 => ∅ | S n => {[+ k +]} ⊎ nrep k n end.
  Lemma multiplicity_nrep k n k' :
    multiplicity k' (nrep k n) = if decide (k' = k) then n else 0.
  Proof.
    induction n as [|n IH]; simpl.
    - rewrite multiplicity_empty. by case_decide.
    - rewrite multiplicity_disj_union IH. case_decide; subst.
      + rewrite multiplicity_singleton. lia.
      + by rewrite multiplicity_singleton_ne.
  Qed.

  Definition kp_interp_map (m: gmap K Co) : gmultiset K :=
    map_fold (λ k c X, nrep k (co_interp c) ⊎ X) ∅ m.
  Global Instance kp_interp : SPInterp KP (gmultiset K) := λ p,
    match p with KP_of m => kp_interp_map m end.

  Lemma multiplicity_kp_interp p k : multiplicity k (sp_interp p) = co_interp (kp_get p k).
  Proof.
    destruct p as [m]. rewrite /sp_interp /kp_interp /kp_get /kp_interp_map.
    induction m as [|i c m Hi IH] using map_ind.
    - by rewrite map_fold_empty multiplicity_empty lookup_total_empty.
    - rewrite map_fold_insert_L; last done.
      2: { intros. rewrite !assoc_L. f_equal. by rewrite comm_L. }
      rewrite multiplicity_disj_union multiplicity_nrep IH. case_decide; subst.
      + rewrite lookup_total_insert lookup_total_alt Hi /=. lia.
      + by rewrite lookup_total_insert_ne.
  Qed.

  Lemma kp_interp_proper : Proper ((≡) ==> (≡)) (sp_interp (P:=KP)).
  Proof.
    intros p q Hpq. apply leibniz_equiv_iff, gmultiset_eq=>k.
    by rewrite !multiplicity_kp_interp Hpq.
  Qed.

  Global Instance kp_storage_mixin_ii : StorageMixinII KP (gmultiset K).
  Proof.
    split.
    - exact kp_ra_mixin.
    - exact kb_ra_mixin.
    - intros p k. by rewrite kp_get_op kp_get_unit co_op_unit_l.
    - intros X. apply leibniz_equiv_iff. rewrite /op /kb_op /ε /kb_unit. by rewrite left_id_L.
    - intros p q Hpq. rewrite /sp_inv /kp_inv. split=> Hp k; move: (Hp k); by rewrite (Hpq k).
    - exact kp_interp_proper.
    - done.
  Qed.

  Definition cnt_storage_mixin := storage_mixin_from_ii kp_storage_mixin_ii.
End keyed.
Global Arguments KP K {_ _}.

Class counting_logicG (K: Type) `{Countable K} Σ := {
  #[local] counting_sp_inG :: sp_logicG (cnt_storage_mixin (K:=K)) Σ
}.
Definition counting_logicΣ (K: Type) `{Countable K} : gFunctors :=
  #[ sp_logicΣ (cnt_storage_mixin (K:=K)) ].
Global Instance subG_counting_logicΣ {Σ} (K: Type) `{Countable K} :
  subG (counting_logicΣ K) Σ → counting_logicG K Σ.
Proof. solve_inG. Qed.

Section counting.
  Context {K: Type} `{Countable K}.
  Context {Σ: gFunctors} `{!counting_logicG K Σ} `{!invGS_gen hlc Σ}.
  Implicit Types (k: K) (R: K → iProp Σ).

  Local Existing Instances kb_valid kb_pcore kb_op kb_unit.

  Definition cnt_f R (b: gmultiset K) : iProp Σ := [∗ mset] k ∈ b, R k.
  Definition cnt_sto (γ: gname) R : iProp Σ := sp_sto (sp_i:=counting_sp_inG) γ (cnt_f R).
  Definition cnt_counter (γ: gname) k (n: nat) : iProp Σ :=
    sp_own (sp_i:=counting_sp_inG) γ (KP_of {[k := Counters (Z.of_nat n) 0]}).
  Definition cnt_ref (γ: gname) k : iProp Σ :=
    sp_own (sp_i:=counting_sp_inG) γ (KP_of {[k := Refs 1]}).

  Global Instance cnt_sto_persistent γ R : Persistent (cnt_sto γ R).
  Proof. rewrite /cnt_sto /sp_sto. apply _. Qed.
  Global Instance cnt_counter_timeless γ k n : Timeless (cnt_counter γ k n).
  Proof. apply _. Qed.
  Global Instance cnt_ref_timeless γ k : Timeless (cnt_ref γ k).
  Proof. apply _. Qed.

  Lemma cnt_f_wf R : wf_prop_map (cnt_f R).
  Proof.
    split; [|split].
    - by intros ?? ->%leibniz_equiv.
    - by rewrite /cnt_f /ε /kb_unit big_sepMS_empty.
    - intros X Y _. by rewrite /cnt_f /op /kb_op big_sepMS_disj_union.
  Qed.

  Lemma cnt_alloc R E N : ⊢ |={E}=> ∃ γ, ⌜γ ∈ (↑N: coPset)⌝ ∗ cnt_sto γ R.
  Proof.
    iMod (sp_alloc_ns (sp_i:=counting_sp_inG) (ε: KP K) ε (cnt_f R) E N with "[]")
      as (γ) "(% & S & _)".
    - split.
      + intros k. by rewrite kp_get_unit.
      + apply leibniz_equiv_iff, gmultiset_eq=>k.
        by rewrite multiplicity_kp_interp kp_get_unit.
    - apply cnt_f_wf.
    - by rewrite /cnt_f /ε /kb_unit big_sepMS_empty.
    - iModIntro. iExists γ. by iFrame.
  Qed.

  Lemma cnt_issue γ k n : cnt_counter γ k n ⊣⊢ cnt_counter γ k (S n) ∗ cnt_ref γ k.
  Proof.
    rewrite /cnt_counter /cnt_ref -sp_own_op. apply proper_sp_own=>k'.
    rewrite kp_get_op !kp_get_singleton. case_decide; [simpl; f_equal; lia|done].
  Qed.

  Local Ltac kp_simpl :=
    repeat (rewrite ?kp_get_op ?kp_get_unit ?kp_get_singleton ?co_op_unit_l ?co_op_unit_r).

  Local Lemma multiplicity_kb_op (X Y: gmultiset K) k :
    multiplicity k (X ⋅ Y) = multiplicity k X + multiplicity k Y.
  Proof. apply multiplicity_disj_union. Qed.

  Lemma cnt_deposit γ R k : cnt_sto γ R ⊢ R k ={{[γ]}}=∗ cnt_counter γ k 0.
  Proof.
    iIntros "#S R". iApply (sp_deposit (sp_i:=counting_sp_inG) ε _ {[+ k +]} with "S [R]").
    - rewrite eq_storage_protocol_deposit_ii. intros q Hq. split; [|split]; [|done|].
      + intros k'. move: (Hq k'). kp_simpl.
        case_decide; subst; destruct (kp_get q k'); simpl; lia.
      + apply leibniz_equiv_iff, gmultiset_eq=>k'.
        rewrite multiplicity_kb_op !multiplicity_kp_interp. kp_simpl.
        case_decide; subst; [rewrite multiplicity_singleton|rewrite multiplicity_singleton_ne //];
          destruct (kp_get q _); simpl; lia.
    - iSplitR; [iApply (sp_own_unit with "S")|]. iModIntro. rewrite /cnt_f big_sepMS_singleton //.
  Qed.

  Lemma cnt_withdraw γ R k : cnt_sto γ R ⊢ cnt_counter γ k 0 ={{[γ]}}=∗ ▷ R k.
  Proof.
    iIntros "#S C". iMod (sp_withdraw (sp_i:=counting_sp_inG) _ ε {[+ k +]} with "S C") as "[_ R]".
    - rewrite eq_storage_protocol_withdraw_ii. intros q Hq. split.
      + intros k'. move: (Hq k'). kp_simpl.
        case_decide; subst; destruct (kp_get q k'); simpl; lia.
      + apply leibniz_equiv_iff, gmultiset_eq=>k'. move: (Hq k').
        rewrite multiplicity_kb_op !multiplicity_kp_interp. kp_simpl.
        case_decide; subst; [rewrite multiplicity_singleton|rewrite multiplicity_singleton_ne //];
          destruct (kp_get q _); simpl; lia.
    - iModIntro. rewrite /cnt_f big_sepMS_singleton //.
  Qed.

  Local Lemma cnt_guard_gen γ R k (c: Co) :
    (∀ c', co_inv (co_op c c') → 0 < co_interp (co_op c c')) →
    cnt_sto γ R ⊢ sp_own (sp_i:=counting_sp_inG) γ (KP_of {[k := c]}) &&{ {[γ]} }&&> ▷ R k.
  Proof.
    intros Hc. rewrite /cnt_sto.
    assert (R k ⊣⊢ cnt_f R {[+ k +]}) as ->. { by rewrite /cnt_f big_sepMS_singleton. }
    apply sp_guard; last set_solver.
    rewrite eq_storage_protocol_guards_ii. intros q Hq.
    exists (sp_interp (KP_of {[k := c]} ⋅ q) ∖ {[+ k +]}). apply leibniz_equiv_iff.
    apply gmultiset_disj_union_difference', elem_of_multiplicity.
    rewrite multiplicity_kp_interp. move: (Hq k). kp_simpl. rewrite decide_True //. apply Hc.
  Qed.

  Lemma cnt_ref_guard γ R k : cnt_sto γ R ⊢ cnt_ref γ k &&{ {[γ]} }&&> ▷ R k.
  Proof. apply cnt_guard_gen. intros [|] ?; simpl in *; lia. Qed.

  Lemma cnt_counter_guard γ R k n : cnt_sto γ R ⊢ cnt_counter γ k n &&{ {[γ]} }&&> ▷ R k.
  Proof. apply cnt_guard_gen. intros [|] ?; simpl in *; lia. Qed.
End counting.
