From iris.base_logic.lib Require Import invariants.
From iris.base_logic Require Export base_logic.
From iris.proofmode Require Import tactics.
From iris.algebra Require Import auth.
From stdpp Require Import gmap gmultiset.
From iris Require Import options.

Require Import guarding.guard.
Require Import guarding.storage_protocol.protocol.
Require Import guarding.lib.counting.

(** * Keyed counting permissions with value agreement

    A variant of [counting.v] (keyed counting permissions) where each key [k] carries a value
    [v] (in agreement between the counter and its references), and where each key has at most
    one counter. For a family [R : K → V → iProp], the elements of an instance [γ] are:
    - [vc_empty γ k]: the counter of [k], storing nothing;
    - [vc_counter γ k v n]: the counter of [k], storing one copy of [R k v], with [n]
      references out;
    - [vc_ref γ k v]: a reference for [k], at the value [v].
    The laws are:
    - [vc_alloc]: a new instance, with the empty counters of a list of keys;
    - [vc_deposit], [vc_withdraw]: [vc_empty γ k ∗ R k v] becomes [vc_counter γ k v 0] and back;
    - [vc_issue]: [vc_counter γ k v n ⊣⊢ vc_counter γ k v (S n) ∗ vc_ref γ k v];
    - [vc_exchange], [vc_return]: the counter at 1 and its reference give [R k v] back, and a
      new [R k v'] (at any value) gives them;
    - [vc_fold]: the counter at [n] and [n] references give [R k v] back;
    - [vc_agree], [vc_ref_agree]: the values of a key agree; [vc_ref_pos]: a reference is
      counted; the counter of a key is exclusive ([vc_counter_excl], [vc_empty_excl], …), and
      an empty counter has no references ([vc_empty_ref]);
    - [vc_refs_guard], [vc_counters_guard]: the references (or the counters) of a list of
      distinct keys guard the stored resources of these keys, in one guard (Leaf guards do
      not combine over [∗]).
    The empty counters are needed for the deposit: depositing [R k v] next to another counter
    of [k] would break the agreement or the uniqueness of the counter, so a deposit consumes
    the exclusive [vc_empty γ k]. *)

(** The state of one key. [VRefs n v]: [S n] references at the value [v]. [VCnt z o]: the
    counter, storing [o], with [z] its count minus the references combined with it. *)
Inductive vco (V: Type) := VUnit | VRefs (n: nat) (v: V) | VCnt (z: Z) (o: option V) | VBot.
Global Arguments VUnit {_}.
Global Arguments VRefs {_} _ _.
Global Arguments VCnt {_} _ _.
Global Arguments VBot {_}.

Global Instance vco_inhabited {V} : Inhabited (vco V) := populate VUnit.

Section vco.
  Context {V: Type} `{EqDecision V}.
  Implicit Types (x y c: vco V).

  Definition vco_op x y : vco V :=
    match x, y with
    | VUnit, y => y
    | x, VUnit => x
    | VRefs n v, VRefs m w => if decide (v = w) then VRefs (n + m + 1) v else VBot
    | VRefs n v, VCnt z o | VCnt z o, VRefs n v =>
        if decide (o = Some v) then VCnt (z - Z.of_nat (S n)) o else VBot
    | _, _ => VBot
    end.
  Definition vco_inv x : Prop := match x with VUnit => True | VCnt z _ => z = 0%Z | _ => False end.
  (** The multiplicity of [v] in the storage of a key in state [x]. *)
  Definition vco_mult (v: V) x : nat :=
    match x with VCnt _ (Some w) => if decide (v = w) then 1 else 0 | _ => 0 end.

  Local Ltac vco_solve :=
    simpl; repeat (case_decide; simpl); simplify_eq; try done; try congruence; f_equal; lia.

  Lemma vco_op_assoc x y z : vco_op x (vco_op y z) = vco_op (vco_op x y) z.
  Proof. destruct x, y, z; vco_solve. Qed.
  Lemma vco_op_comm x y : vco_op x y = vco_op y x.
  Proof. destruct x, y; vco_solve. Qed.
  Lemma vco_op_unit_r x : vco_op x VUnit = x.
  Proof. by destruct x. Qed.
  Lemma vco_op_unit_l x : vco_op VUnit x = x.
  Proof. done. Qed.
End vco.

Local Lemma fst_fmap_pair {A B C} (g: A → B) (f: A → C) (l: list A) :
  ((λ a, (g a, f a)) <$> l).*1 = g <$> l.
Proof. induction l as [|a l IH]; [done|]. by rewrite !fmap_cons IH. Qed.
Local Lemma fst_fmap_pair_id {A C} (f: A → C) (l: list A) : ((λ a, (a, f a)) <$> l).*1 = l.
Proof. induction l as [|a l IH]; [done|]. by rewrite !fmap_cons IH. Qed.

Section keyed.
  Context {K V: Type} `{Countable K} `{Countable V}.

  (** The protocol monoid: a finite map of keys to [vco V], up to [VUnit] entries. *)
  Inductive VKP := VKP_of (m: gmap K (vco V)).
  Definition vkp_get (p: VKP) (k: K) : vco V := match p with VKP_of m => m !!! k end.

  Global Instance vkp_equiv : Equiv VKP := λ p q, ∀ k, vkp_get p k = vkp_get q k.
  Global Instance vkp_op : Op VKP := λ p q,
    match p, q with VKP_of m1, VKP_of m2 => VKP_of (union_with (λ a b, Some (vco_op a b)) m1 m2) end.
  Global Instance vkp_unit : Unit VKP := VKP_of ∅.
  Global Instance vkp_valid : Valid VKP := λ _, True.
  Global Instance vkp_pcore : PCore VKP := λ _, None.
  Global Instance vkp_inv : SPInv VKP := λ p, ∀ k, vco_inv (vkp_get p k).

  Global Instance vkp_equivalence : @Equivalence VKP (≡).
  Proof. split; [by intros ??|by intros ????|intros ??? H1 H2 ?; by rewrite H1 H2]. Qed.

  Lemma vkp_get_op p q k : vkp_get (p ⋅ q) k = vco_op (vkp_get p k) (vkp_get q k).
  Proof.
    destruct p as [m1], q as [m2]. rewrite /vkp_get /op /vkp_op !lookup_total_alt lookup_union_with.
    destruct (m1 !! k) as [c1|], (m2 !! k) as [c2|]; simpl; [done| |done|done].
    by rewrite vco_op_unit_r.
  Qed.
  Lemma vkp_get_unit k : vkp_get ε k = VUnit.
  Proof. by rewrite /vkp_get /ε /vkp_unit lookup_total_empty. Qed.
  Lemma vkp_get_singleton k c k' :
    vkp_get (VKP_of {[k := c]}) k' = if decide (k = k') then c else VUnit.
  Proof.
    rewrite /vkp_get. case_decide; subst.
    - by rewrite lookup_total_singleton.
    - by rewrite lookup_total_singleton_ne.
  Qed.

  Lemma vkp_ra_mixin : RAMixin VKP.
  Proof.
    split; try apply _; try done.
    - intros p q1 q2 Hq k. by rewrite !vkp_get_op Hq.
    - intros p q r k. rewrite !vkp_get_op. apply vco_op_assoc.
    - intros p q k. rewrite !vkp_get_op. apply vco_op_comm.
  Qed.

  Local Existing Instances kb_valid kb_pcore kb_op kb_unit.

  (** The storage monoid: multisets of key-value pairs (one element per stored [R k v]). *)
  Definition vkp_interp_map (m: gmap K (vco V)) : gmultiset (K * V) :=
    map_fold (λ k c X,
      match c with VCnt _ (Some v) => {[+ (k, v) +]} | _ => ∅ end ⊎ X) ∅ m.
  Global Instance vkp_interp : SPInterp VKP (gmultiset (K * V)) := λ p,
    match p with VKP_of m => vkp_interp_map m end.

  Lemma multiplicity_vkp_interp p k v :
    multiplicity (k, v) (sp_interp p) = vco_mult v (vkp_get p k).
  Proof.
    destruct p as [m]. rewrite /sp_interp /vkp_interp /vkp_get /vkp_interp_map.
    induction m as [|i c m Hi IH] using map_ind.
    - by rewrite map_fold_empty multiplicity_empty lookup_total_empty.
    - rewrite map_fold_insert_L; last done.
      2: { intros. rewrite !assoc_L. f_equal. by rewrite comm_L. }
      rewrite multiplicity_disj_union IH. destruct (decide (i = k)) as [<-|Hne].
      + rewrite lookup_total_insert lookup_total_alt Hi /=.
        destruct c as [| | ? [w|]|]; simpl; rewrite ?multiplicity_empty; try lia.
        destruct (decide ((i, v) = (i, w))) as [[= ->]|Hvw].
        * rewrite multiplicity_singleton decide_True //.
        * rewrite multiplicity_singleton_ne // decide_False //; congruence.
      + rewrite lookup_total_insert_ne //.
        destruct c as [| | ? [w|]|]; simpl; rewrite ?multiplicity_empty; try lia.
        rewrite multiplicity_singleton_ne //; congruence.
  Qed.

  Lemma vkp_interp_proper : Proper ((≡) ==> (≡)) (sp_interp (P:=VKP)).
  Proof.
    intros p q Hpq. apply leibniz_equiv_iff, gmultiset_eq=>[[k v]].
    by rewrite !multiplicity_vkp_interp Hpq.
  Qed.

  Global Instance vkp_storage_mixin_ii : StorageMixinII VKP (gmultiset (K * V)).
  Proof.
    split.
    - exact vkp_ra_mixin.
    - exact kb_ra_mixin.
    - intros p k. by rewrite vkp_get_op vkp_get_unit vco_op_unit_l.
    - intros X. apply leibniz_equiv_iff. rewrite /op /kb_op /ε /kb_unit. by rewrite left_id_L.
    - intros p q Hpq. rewrite /sp_inv /vkp_inv. split=> Hp k; move: (Hp k); by rewrite (Hpq k).
    - exact vkp_interp_proper.
    - done.
  Qed.

  Definition vc_storage_mixin := storage_mixin_from_ii vkp_storage_mixin_ii.

  (** A batch of elements (a list of key-state pairs). *)
  Definition vkp_els (els: list (K * vco V)) : VKP :=
    foldr (λ e p, VKP_of {[e.1 := e.2]} ⋅ p) ε els.

  Lemma vkp_els_cons e els : vkp_els (e :: els) = VKP_of {[e.1 := e.2]} ⋅ vkp_els els.
  Proof. done. Qed.

  Lemma vkp_els_get_notin els k : k ∉ els.*1 → vkp_get (vkp_els els) k = VUnit.
  Proof.
    induction els as [|[k' c] els IH]; [intros; apply vkp_get_unit|].
    rewrite fmap_cons not_elem_of_cons. intros [Hne Hk].
    rewrite vkp_els_cons vkp_get_op vkp_get_singleton /=.
    rewrite decide_False //. by rewrite IH.
  Qed.
  Lemma vkp_els_get els k c : NoDup els.*1 → (k, c) ∈ els → vkp_get (vkp_els els) k = c.
  Proof.
    induction els as [|[k' c'] els IH]; [by intros _ ?%elem_of_nil|].
    rewrite fmap_cons NoDup_cons. intros [Hk' Hnd] [[= -> ->]|Hin]%elem_of_cons.
    - rewrite vkp_els_cons vkp_get_op vkp_get_singleton decide_True // vkp_els_get_notin //.
      apply vco_op_unit_r.
    - rewrite vkp_els_cons vkp_get_op vkp_get_singleton decide_False; [by apply IH|].
      intros Heq; simpl in Heq; subst. apply Hk'. apply elem_of_list_fmap. by exists (k, c).
  Qed.

  Fixpoint vc_mset (kvs: list (K * V)) : gmultiset (K * V) :=
    match kvs with [] => ∅ | kv :: kvs => {[+ kv +]} ⊎ vc_mset kvs end.
  Lemma multiplicity_vc_mset kvs kv :
    NoDup kvs → multiplicity kv (vc_mset kvs) = if decide (kv ∈ kvs) then 1 else 0.
  Proof.
    induction kvs as [|kv' kvs IH]; cbn [vc_mset].
    - intros _. rewrite multiplicity_empty. case_decide as Hin; [|done].
      by apply not_elem_of_nil in Hin.
    - rewrite NoDup_cons. intros [Hn Hnd]. rewrite multiplicity_disj_union IH //.
      destruct (decide (kv = kv')) as [->|Hne].
      + rewrite multiplicity_singleton. do 2 case_decide; set_solver.
      + rewrite multiplicity_singleton_ne //. do 2 case_decide; set_solver.
  Qed.
End keyed.
Global Arguments VKP K V {_ _}.

Class vcounting_logicG (K V: Type) `{Countable K} `{Countable V} Σ := {
  #[local] vcounting_sp_inG :: sp_logicG (vc_storage_mixin (K:=K) (V:=V)) Σ
}.
Definition vcounting_logicΣ (K V: Type) `{Countable K} `{Countable V}
  : gFunctors := #[ sp_logicΣ (vc_storage_mixin (K:=K) (V:=V)) ].
Global Instance subG_vcounting_logicΣ {Σ} (K V: Type) `{Countable K} `{Countable V} :
  subG (vcounting_logicΣ K V) Σ → vcounting_logicG K V Σ.
Proof. solve_inG. Qed.

Section vcounting.
  Context {K V: Type} `{Countable K} `{Countable V}.
  Context {Σ: gFunctors} `{!vcounting_logicG K V Σ} `{!invGS_gen hlc Σ}.
  Implicit Types (k: K) (v: V) (R: K → V → iProp Σ).

  Local Existing Instances kb_valid kb_pcore kb_op kb_unit.

  Local Notation own := (sp_own (sp_i:=vcounting_sp_inG)).
  Local Notation single k c := (VKP_of (K:=K) (V:=V) {[k := c]}).

  Definition vc_f R (b: gmultiset (K * V)) : iProp Σ := [∗ mset] kv ∈ b, R kv.1 kv.2.
  Definition vc_sto (γ: gname) R : iProp Σ := sp_sto (sp_i:=vcounting_sp_inG) γ (vc_f R).
  Definition vc_empty (γ: gname) k : iProp Σ := own γ (single k (VCnt 0 None)).
  Definition vc_counter (γ: gname) k v (n: nat) : iProp Σ :=
    own γ (single k (VCnt (Z.of_nat n) (Some v))).
  Definition vc_ref (γ: gname) k v : iProp Σ := own γ (single k (VRefs 0 v)).
  (** [n] references. *)
  Definition vc_refn (γ: gname) k v (n: nat) : iProp Σ := [∗] replicate n (vc_ref γ k v).

  Global Instance vc_sto_persistent γ R : Persistent (vc_sto γ R).
  Proof. rewrite /vc_sto /sp_sto. apply _. Qed.
  Global Instance vc_empty_timeless γ k : Timeless (vc_empty γ k).
  Proof. apply _. Qed.
  Global Instance vc_counter_timeless γ k v n : Timeless (vc_counter γ k v n).
  Proof. apply _. Qed.
  Global Instance vc_ref_timeless γ k v : Timeless (vc_ref γ k v).
  Proof. apply _. Qed.
  Global Instance vc_refn_timeless γ k v n : Timeless (vc_refn γ k v n).
  Proof. rewrite /vc_refn. induction n; simpl; apply _. Qed.

  Lemma vc_f_wf R : wf_prop_map (vc_f R).
  Proof.
    split; [|split].
    - by intros ?? ->%leibniz_equiv.
    - by rewrite /vc_f /ε /kb_unit big_sepMS_empty.
    - intros X Y _. by rewrite /vc_f /op /kb_op big_sepMS_disj_union.
  Qed.

  Lemma vc_f_mset R kvs : vc_f R (vc_mset kvs) ⊣⊢ [∗ list] kv ∈ kvs, R kv.1 kv.2.
  Proof.
    rewrite /vc_f. induction kvs as [|kv kvs IH]; simpl; [by rewrite big_sepMS_empty|].
    by rewrite big_sepMS_disj_union big_sepMS_singleton IH.
  Qed.

  Local Lemma own_els γ (els: list (K * vco V)) :
    own γ (vkp_els els) ⊣⊢ own γ ε ∗ [∗ list] e ∈ els, own γ (single e.1 e.2).
  Proof.
    induction els as [|e els IH]; simpl; [by rewrite right_id|].
    rewrite sp_own_op IH. iSplit; iIntros "($ & $ & $)".
  Qed.

  Local Lemma own_single_op γ k c1 c2 :
    own γ (single k c1) ∗ own γ (single k c2) ⊣⊢ own γ (single k (vco_op c1 c2)).
  Proof.
    rewrite -sp_own_op. apply proper_sp_own=> k'.
    rewrite vkp_get_op !vkp_get_singleton. by case_decide.
  Qed.

  Local Lemma own_single_valid γ k c : own γ (single k c) ⊢ ⌜∃ c', vco_inv (vco_op c c')⌝.
  Proof.
    iIntros "H". iDestruct (sp_own_valid with "H") as %(q & b & Hinv & _).
    iPureIntro. exists (vkp_get q k). move: (Hinv k). by rewrite vkp_get_op vkp_get_singleton
      decide_True.
  Qed.

  Local Lemma vkp_els_const (ks: list K) (c: vco V) k :
    NoDup ks → vkp_get (vkp_els ((λ k, (k, c)) <$> ks)) k = if decide (k ∈ ks) then c else VUnit.
  Proof.
    intros Hnd. case_decide as Hin.
    - apply vkp_els_get; [by rewrite (fst_fmap_pair_id (λ _, c))|].
      apply elem_of_list_fmap. by exists k.
    - apply vkp_els_get_notin. by rewrite (fst_fmap_pair_id (λ _, c)).
  Qed.

  Lemma vc_alloc R E N (ks: list K) :
    NoDup ks → ⊢ |={E}=> ∃ γ, ⌜γ ∈ (↑N: coPset)⌝ ∗ vc_sto γ R ∗ [∗ list] k ∈ ks, vc_empty γ k.
  Proof.
    intros Hnd.
    iMod (sp_alloc_ns (sp_i:=vcounting_sp_inG)
      (vkp_els ((λ k, (k, VCnt (V:=V) 0 None)) <$> ks)) ε (vc_f R) E N with "[]")
      as (γ) "(% & S & O)".
    - split.
      + intros k. rewrite vkp_els_const //. by case_decide.
      + apply leibniz_equiv_iff, gmultiset_eq=>[[k v]].
        rewrite multiplicity_vkp_interp /ε /kb_unit multiplicity_empty vkp_els_const //.
        by case_decide.
    - apply vc_f_wf.
    - by rewrite /vc_f /ε /kb_unit big_sepMS_empty.
    - iModIntro. iExists γ. iFrame "S". iSplit; [done|]. rewrite own_els big_sepL_fmap.
      by iDestruct "O" as "[_ O]".
  Qed.

  Lemma vc_issue γ k v n : vc_counter γ k v n ⊣⊢ vc_counter γ k v (S n) ∗ vc_ref γ k v.
  Proof.
    rewrite /vc_counter /vc_ref own_single_op /= decide_True //.
    rewrite (_ : (Z.of_nat (S n) - Z.of_nat 1)%Z = Z.of_nat n); [done|lia].
  Qed.

  Lemma vc_issue_n γ k v n m : vc_counter γ k v m ⊣⊢ vc_counter γ k v (n + m) ∗ vc_refn γ k v n.
  Proof.
    induction n as [|n IH]; [by rewrite /vc_refn /= right_id|].
    rewrite IH (vc_issue _ _ _ (n + m)) /vc_refn replicate_S big_sepL_cons.
    rewrite (_ : S n + m = S (n + m)); [|lia].
    iSplit; [iIntros "[[$ $] $]"|iIntros "($ & $ & $)"].
  Qed.

  Local Ltac vkp_simpl :=
    repeat (rewrite ?vkp_get_op ?vkp_get_unit ?vkp_get_singleton ?vco_op_unit_l ?vco_op_unit_r).

  (** The storage of a frame [q] at a key [k] whose state is valid with a counter. *)
  Local Lemma vkp_frame_cnt (q: VKP K V) k z o :
    vco_inv (vco_op (VCnt z o) (vkp_get q k)) → vkp_get q k = VUnit ∨
      ∃ n w, vkp_get q k = VRefs n w ∧ o = Some w.
  Proof.
    destruct (vkp_get q k) as [|n w| |]; simpl; [by left| |done|done].
    case_decide; [|done]. intros _. right. by eexists _, _.
  Qed.

  Lemma vc_deposit γ R k v : vc_sto γ R ⊢ vc_empty γ k ∗ R k v ={{[γ]}}=∗ vc_counter γ k v 0.
  Proof.
    iIntros "#S [E R]".
    iApply (sp_deposit (sp_i:=vcounting_sp_inG) (single k (VCnt 0 None)) _ {[+ (k, v) +]}
      with "S [E R]").
    - rewrite eq_storage_protocol_deposit_ii. intros q Hq.
      have Hk := Hq k. move: Hk. vkp_simpl. rewrite decide_True //.
      intros [Hu|(? & ? & ? & ?)]%vkp_frame_cnt; [|done].
      split; [|split]; [|done|].
      + intros k'. move: (Hq k'). vkp_simpl. case_decide; subst; [by rewrite Hu|done].
      + apply leibniz_equiv_iff, gmultiset_eq=>[[k' v']].
        rewrite multiplicity_disj_union !multiplicity_vkp_interp. vkp_simpl.
        destruct (decide (k = k')) as [<-|Hne].
        * rewrite Hu /=. destruct (decide ((k, v') = (k, v))) as [[= ->]|Hvv].
          { by rewrite multiplicity_singleton decide_True. }
          rewrite multiplicity_singleton_ne // decide_False //. congruence.
        * rewrite multiplicity_singleton_ne; [lia|congruence].
    - iFrame "E". iModIntro. rewrite /vc_f big_sepMS_singleton //.
  Qed.

  Lemma vc_withdraw γ R k v : vc_sto γ R ⊢ vc_counter γ k v 0 ={{[γ]}}=∗ vc_empty γ k ∗ ▷ R k v.
  Proof.
    iIntros "#S C".
    iMod (sp_withdraw (sp_i:=vcounting_sp_inG) _ (single k (VCnt 0 None)) {[+ (k, v) +]}
      with "S C") as "[$ R]"; [|iModIntro; rewrite /vc_f big_sepMS_singleton //].
    rewrite eq_storage_protocol_withdraw_ii. intros q Hq.
    have Hk := Hq k. move: Hk. vkp_simpl. rewrite decide_True //.
    intros [Hu|(n & w & Hq' & [= <-])]%vkp_frame_cnt.
    2: { exfalso. move: (Hq k). vkp_simpl. rewrite decide_True // Hq' /= decide_True //; lia. }
    split.
    - intros k'. move: (Hq k'). vkp_simpl. case_decide; subst; [by rewrite Hu|done].
    - apply leibniz_equiv_iff, gmultiset_eq=>[[k' v']].
      rewrite multiplicity_disj_union !multiplicity_vkp_interp. vkp_simpl.
      destruct (decide (k = k')) as [<-|Hne].
      + rewrite Hu /=. destruct (decide ((k, v') = (k, v))) as [[= ->]|Hvv].
        { by rewrite multiplicity_singleton decide_True. }
        rewrite multiplicity_singleton_ne // decide_False //. congruence.
      + rewrite multiplicity_singleton_ne; [lia|congruence].
  Qed.

  (** Exchange: the counter at 1 and its reference give the stored resource back. *)
  Lemma vc_exchange γ R k v :
    vc_sto γ R ⊢ vc_counter γ k v 1 ∗ vc_ref γ k v ={{[γ]}}=∗ vc_empty γ k ∗ ▷ R k v.
  Proof. iIntros "#S C". rewrite -vc_issue. by iApply (vc_withdraw with "S C"). Qed.

  (** Return: a new resource (at any value) gives the counter at 1 and its reference. *)
  Lemma vc_return γ R k v :
    vc_sto γ R ⊢ vc_empty γ k ∗ R k v ={{[γ]}}=∗ vc_counter γ k v 1 ∗ vc_ref γ k v.
  Proof. iIntros "#S ER". rewrite -vc_issue. by iApply (vc_deposit with "S ER"). Qed.

  (** Fold: the counter at [n] and [n] references give the stored resource back. *)
  Lemma vc_fold γ R k v n :
    vc_sto γ R ⊢ vc_counter γ k v n ∗ vc_refn γ k v n ={{[γ]}}=∗ vc_empty γ k ∗ ▷ R k v.
  Proof.
    assert (vc_counter γ k v n ∗ vc_refn γ k v n ⊣⊢ vc_counter γ k v 0) as ->.
    { by rewrite (vc_issue_n γ k v n 0) Nat.add_0_r. }
    apply vc_withdraw.
  Qed.

  Lemma vc_agree γ k v v' n : vc_counter γ k v n -∗ vc_ref γ k v' -∗ ⌜v = v'⌝.
  Proof.
    iIntros "C R". iCombine "C R" as "H". rewrite own_single_op.
    iDestruct (own_single_valid with "H") as %[c' Hc]. iPureIntro. move: Hc. simpl.
    by case_decide; [simplify_eq|destruct c'].
  Qed.

  Lemma vc_ref_agree γ k v v' : vc_ref γ k v -∗ vc_ref γ k v' -∗ ⌜v = v'⌝.
  Proof.
    iIntros "C R". iCombine "C R" as "H". rewrite own_single_op.
    iDestruct (own_single_valid with "H") as %[c' Hc]. iPureIntro. move: Hc. simpl.
    case_decide; [done|by destruct c'].
  Qed.

  Lemma vc_ref_pos γ k v n : vc_counter γ k v n -∗ vc_ref γ k v -∗ ⌜1 ≤ n⌝.
  Proof.
    iIntros "C R". iCombine "C R" as "H". rewrite own_single_op /= decide_True //.
    iDestruct (own_single_valid with "H") as %[c' Hc]. iPureIntro. move: Hc.
    destruct c'; simpl; repeat case_decide; simpl in *; try done; lia.
  Qed.

  Lemma vc_counter_excl γ k v v' n n' : vc_counter γ k v n -∗ vc_counter γ k v' n' -∗ False.
  Proof.
    iIntros "C R". iCombine "C R" as "H". rewrite own_single_op.
    by iDestruct (own_single_valid with "H") as %[[] ?].
  Qed.
  Lemma vc_empty_excl γ k : vc_empty γ k -∗ vc_empty γ k -∗ False.
  Proof.
    iIntros "C R". iCombine "C R" as "H". rewrite own_single_op.
    by iDestruct (own_single_valid with "H") as %[[] ?].
  Qed.
  Lemma vc_empty_counter γ k v n : vc_empty γ k -∗ vc_counter γ k v n -∗ False.
  Proof.
    iIntros "C R". iCombine "C R" as "H". rewrite own_single_op.
    by iDestruct (own_single_valid with "H") as %[[] ?].
  Qed.
  Lemma vc_empty_ref γ k v : vc_empty γ k -∗ vc_ref γ k v -∗ False.
  Proof.
    iIntros "C R". iCombine "C R" as "H". rewrite own_single_op /=.
    by iDestruct (own_single_valid with "H") as %[[] ?].
  Qed.

  (** The batched guard: elements of distinct keys, each one ensuring that its key stores
      the resource at its value. *)
  Local Lemma vc_guard_els γ R (els: list (K * V * vco V)) :
    NoDup els.*1.*1 →
    (∀ k v c, (k, v, c) ∈ els → ∀ c', vco_inv (vco_op c c') →
       ∃ z, vco_op c c' = VCnt z (Some v)) →
    vc_sto γ R ⊢
      ([∗ list] e ∈ els, own γ (single e.1.1 e.2)) &&{ {[γ]} }&&> ▷ [∗ list] e ∈ els, R e.1.1 e.1.2.
  Proof.
    intros Hnd Hc. iIntros "#S".
    pose (els' := (λ e : K * V * vco V, (e.1.1, e.2)) <$> els).
    assert (els'.*1 = els.*1.*1) as Hels'.
    { rewrite /els' (fst_fmap_pair (λ e : K * V * vco V, e.1.1) snd) -list_fmap_compose. done. }
    assert (NoDup els.*1) as Hnd1 by (by eapply NoDup_fmap_1).
    assert (([∗ list] e ∈ els, R e.1.1 e.1.2) ⊣⊢ vc_f R (vc_mset els.*1)) as ->.
    { by rewrite vc_f_mset big_sepL_fmap. }
    iAssert (([∗ list] e ∈ els, own γ (single e.1.1 e.2)) &&{ {[γ]} }&&> own γ (vkp_els els'))%I
      as "G1".
    { iApply guards_weaken. iDestruct (sp_own_unit with "S") as "#U". iIntros "!> L".
      rewrite own_els /els' big_sepL_fmap. iFrame "U L". iIntros "[_ $]". }
    iApply (guards_transitive with "G1").
    iApply (sp_guard with "S"); [|set_solver].
    rewrite eq_storage_protocol_guards_ii. intros q Hq.
    exists (sp_interp (vkp_els els' ⋅ q) ∖ vc_mset els.*1). apply leibniz_equiv_iff.
    apply gmultiset_disj_union_difference. intros [k v].
    rewrite multiplicity_vc_mset // multiplicity_vkp_interp. case_decide as Hin; [|lia].
    apply elem_of_list_fmap in Hin as ([[k' v'] c] & [= <- <-] & Hin).
    assert (vkp_get (vkp_els els') k = c) as Hget.
    { apply vkp_els_get; [by rewrite Hels'|]. apply elem_of_list_fmap. by exists (k, v, c). }
    have Hk := Hq k. rewrite vkp_get_op Hget in Hk.
    destruct (Hc _ _ _ Hin _ Hk) as [z Hz].
    rewrite vkp_get_op Hget Hz /= decide_True //.
  Qed.

  (** The references of distinct keys guard their stored resources. *)
  Lemma vc_refs_guard γ R (kvs: list (K * V)) :
    NoDup kvs.*1 →
    vc_sto γ R ⊢ ([∗ list] kv ∈ kvs, vc_ref γ kv.1 kv.2) &&{ {[γ]} }&&>
      ▷ [∗ list] kv ∈ kvs, R kv.1 kv.2.
  Proof.
    intros Hnd. pose (els := (λ kv : K * V, (kv, VRefs 0 kv.2)) <$> kvs).
    rewrite (vc_guard_els _ _ els).
    - by rewrite /els !big_sepL_fmap.
    - by rewrite /els (fst_fmap_pair_id (λ kv : K * V, VRefs 0 kv.2)).
    - intros k v c ([k' v'] & Heq & _)%elem_of_list_fmap c'. simplify_eq/=.
      destruct c'; simpl; repeat case_decide; simpl; try done; subst; by eexists.
  Qed.

  (** The counters of distinct keys (at any counts) guard their stored resources. *)
  Lemma vc_counters_guard γ R (kvns: list (K * V * nat)) :
    NoDup kvns.*1.*1 →
    vc_sto γ R ⊢ ([∗ list] e ∈ kvns, vc_counter γ e.1.1 e.1.2 e.2) &&{ {[γ]} }&&>
      ▷ [∗ list] e ∈ kvns, R e.1.1 e.1.2.
  Proof.
    intros Hnd. pose (els := (λ e : K * V * nat, (e.1, VCnt (Z.of_nat e.2) (Some e.1.2))) <$> kvns).
    rewrite (vc_guard_els _ _ els).
    - by rewrite /els !big_sepL_fmap.
    - by rewrite /els (fst_fmap_pair fst (λ e : K * V * nat, VCnt (Z.of_nat e.2) (Some e.1.2))).
    - intros k v c ([[k' v'] n'] & Heq & _)%elem_of_list_fmap c'. simplify_eq/=.
      destruct c'; simpl; repeat case_decide; simpl; try done; subst; by eexists.
  Qed.

  Lemma vc_ref_guard γ R k v : vc_sto γ R ⊢ vc_ref γ k v &&{ {[γ]} }&&> ▷ R k v.
  Proof.
    rewrite (vc_refs_guard γ R [(k, v)]); [|apply NoDup_singleton].
    by rewrite !big_sepL_singleton.
  Qed.

  Lemma vc_counter_guard γ R k v n : vc_sto γ R ⊢ vc_counter γ k v n &&{ {[γ]} }&&> ▷ R k v.
  Proof.
    rewrite (vc_counters_guard γ R [(k, v, n)]); [|apply NoDup_singleton].
    by rewrite !big_sepL_singleton.
  Qed.

  (** Batched updates over lists of keys. *)
  Lemma vc_deposit_l γ R (kvs: list (K * V)) :
    vc_sto γ R ⊢ ([∗ list] kv ∈ kvs, vc_empty γ kv.1 ∗ R kv.1 kv.2) ={{[γ]}}=∗
      [∗ list] kv ∈ kvs, vc_counter γ kv.1 kv.2 0.
  Proof.
    iIntros "#S L". iApply big_sepL_fupd. iApply (big_sepL_impl with "L").
    iIntros "!>" (i [k v] _) "ER". by iApply (vc_deposit with "S ER").
  Qed.
  Lemma vc_withdraw_l γ R (kvs: list (K * V)) :
    vc_sto γ R ⊢ ([∗ list] kv ∈ kvs, vc_counter γ kv.1 kv.2 0) ={{[γ]}}=∗
      [∗ list] kv ∈ kvs, vc_empty γ kv.1 ∗ ▷ R kv.1 kv.2.
  Proof.
    iIntros "#S L". iApply big_sepL_fupd. iApply (big_sepL_impl with "L").
    iIntros "!>" (i [k v] _) "C". by iApply (vc_withdraw with "S C").
  Qed.
  Lemma vc_exchange_l γ R (kvs: list (K * V)) :
    vc_sto γ R ⊢ ([∗ list] kv ∈ kvs, vc_counter γ kv.1 kv.2 1 ∗ vc_ref γ kv.1 kv.2) ={{[γ]}}=∗
      [∗ list] kv ∈ kvs, vc_empty γ kv.1 ∗ ▷ R kv.1 kv.2.
  Proof.
    iIntros "#S L". iApply big_sepL_fupd. iApply (big_sepL_impl with "L").
    iIntros "!>" (i [k v] _) "C". by iApply (vc_exchange with "S C").
  Qed.
  Lemma vc_return_l γ R (kvs: list (K * V)) :
    vc_sto γ R ⊢ ([∗ list] kv ∈ kvs, vc_empty γ kv.1 ∗ R kv.1 kv.2) ={{[γ]}}=∗
      [∗ list] kv ∈ kvs, vc_counter γ kv.1 kv.2 1 ∗ vc_ref γ kv.1 kv.2.
  Proof.
    iIntros "#S L". iApply big_sepL_fupd. iApply (big_sepL_impl with "L").
    iIntros "!>" (i [k v] _) "ER". by iApply (vc_return with "S ER").
  Qed.
  Lemma vc_fold_l γ R (kvns: list (K * V * nat)) :
    vc_sto γ R ⊢
      ([∗ list] e ∈ kvns, vc_counter γ e.1.1 e.1.2 e.2 ∗ vc_refn γ e.1.1 e.1.2 e.2) ={{[γ]}}=∗
      [∗ list] e ∈ kvns, vc_empty γ e.1.1 ∗ ▷ R e.1.1 e.1.2.
  Proof.
    iIntros "#S L". iApply big_sepL_fupd. iApply (big_sepL_impl with "L").
    iIntros "!>" (i [[k v] n] _) "C". by iApply (vc_fold with "S C").
  Qed.
End vcounting.
