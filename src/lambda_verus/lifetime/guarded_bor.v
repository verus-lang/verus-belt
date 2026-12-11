From iris.proofmode Require Import tactics.
From iris.algebra Require Import auth excl agree lib.excl_auth lib.dfrac_agree gmultiset.
From iris.base_logic.lib Require Import invariants.
From iris.algebra Require Import excl.
Require Import guarding.guard.
Require Import guarding.own_and.
From lrust.util Require Export gmb_state.
From lrust.lifetime Require Import lifetime_full.
From iris.prelude Require Import options.

(** * Guarded mutable borrows (GMB)

An instance [γ] of the GMB library, over a family [c : S → T → iProp Σ] of _contents_
([s : S] is the _placement_, [t : T] the logical contents), provides
- the _move right_ [gmb_a γ s] (exclusive), and
- the _permission_ [gmb_b γ t] (exclusive),
together with a persistent instance invariant [gmb_inv c γ]. The laws (see
[design_docs/guarded-mutable-borrows-plan.md], §1) are:
- (L0) [gmb_create], [gmb_destroy];
- (L1) [gmb_move]: the owner of [gmb_a γ s] takes the contents out, and puts back contents
  at the same [t] but any placement;
- (L2) [gmb_share]: guards of [gmb_a γ s] and [gmb_b γ t] give a guard of [c s t];
- (L3) [gmb_lend], [gmb_lend_guarded] (and [_later] variants for share guards with a
  step-index): a guard [@[κ] &&> gmb_a γ s] and a borrow [&{κ} (∃ t, gmb_b γ t)] give a
  borrow [&{κ} (∃ t, c s t)];
- (L4) is automatic: when [κ] ends, the back-map of the lend puts the contents back.

Lazy lends (see [design_docs/guarded-mutable-borrows-plan.md]): the back-map of a lend may
instead store the final contents _lazily_, as a payload with a _settle law_ that forces the
contents with the _bytes mask_ [gmb_bmask γ] of the instance and a dead token for the
lifetime of the lend ([gmb_lend_stop_lazy]); the lender gets a _claim_ [gmb_claim γ R]. The
lend is settled by the first of the mover ([gmb_move] forces the payload) and the lender
([gmb_claim_take]); the settler fixes the final value [t] of the contents, and the lender
gets the permission at [t] with the _residue_ [R t] of the settle law. Settling takes the
_settle lock_ (an exclusive token in the invariant [inv gmbLN], held for the whole
settlement), so that the payload can be forced with the other invariants of the instance
closed; the bytes mask is disjoint from [gmbN]. A permission that may still be a claim is
[gmb_b_uniq] ([gmb_b_uniq_settle] gives the eager permission [gmb_b_shr]).

Model (plan §2.2): the state [(sa, tb)] is kept twice, as two halves of an authority per
ghost name, one in each invariant: the state invariant [guard_inv], a guard
[True &&{↑NllftUsr2}&&> …] holding the contents when idle, and [other_inv], an invariant in
[NllftUsr] holding, while lent out for [κ], the token [special_open κ] and the guard
[special_open κ &&> gmb_a γ s]. In (L1), an owned [gmb_a γ s] together with that guard
refutes the lent-out state; this needs credits (one for the later of [other_inv],
[n] for the step-index [n] of the stored guard), which the lend prepays: they are
stored in [other_inv] with the token, so that (L1) itself needs no credits (a move of a value
with cells moves all its nested cells, whose number is not known in advance).

We assume that [c] is timeless. This lets the state invariant be a guard without a later
([True &&{↑NllftUsr2}&&> …]), so that (L2) gives a guard of [c s t] at the step-index of its
inputs, and (L0), (L1), (L3) move [c] in and out of the instance without laters. The
intended instance (fancy bytes at a location, [∃ fbs, l ↦b[^fbs] ∗ ⌜…⌝], with nested cells
owned through their own [gmb_a]) is timeless. *)

(** The namespaces of the settle lock and of the claims of lazy lends. The bytes mask of an
    instance (the mask of its settle laws) is disjoint from [gmbN]. *)
Definition gmbN : namespace := nroot .@ "gmb".
Definition gmbLN : namespace := gmbN .@ "lock".
Definition gmbCN : namespace := gmbN .@ "claim".

(** The [b] side of the state: the contents are [In t], lent out at placement [s] for [κ]
    ([Out s κ lz]; [lz] tells whether the back-map may store the contents lazily), pending
    after a lazy lend ([Pend s κ γc γp], with the ghost names of the claim of the lender), or
    the instance is destroyed ([Gone]). *)
Inductive gmb_tstate (S T : Type) :=
  | GmbIn (t : T)
  | GmbOut (s : S) (κ : lft) (lz : bool)
  | GmbPend (s : S) (κ : lft) (γc γp : gname)
  | GmbGone.
Global Arguments GmbIn {S T} t.
Global Arguments GmbOut {S T} s κ lz.
Global Arguments GmbPend {S T} s κ γc γp.
Global Arguments GmbGone {S T}.

Global Instance gmb_tstate_inhabited S T : Inhabited (gmb_tstate S T) := populate GmbGone.

Class gmbG Σ (S T W : Type) := GmbG {
  (* The [a] side ([gmb_sstate], [util/gmb_state.v]) is kept in an a-store. *)
  gmb_aG :: gmb_astore Σ (gmb_sstate S T);
  gmb_bG :: inG Σ (excl_authR (leibnizO (gmb_tstate S T)));
  gmb_tokG :: inG Σ (exclR unitO);
  gmb_wG :: inG Σ (dfrac_agreeR (leibnizO W));
  gmb_fG :: inG Σ (authR (gmultisetUR (lft * Qp)));
}.

Definition gmbΣ (S T W : Type) : gFunctors := #[
  GFunctor (excl_authR (leibnizO (gmb_sstate S T)));
  GFunctor (excl_authR (leibnizO (gmb_tstate S T)));
  GFunctor (exclR unitO);
  GFunctor (dfrac_agreeR (leibnizO W));
  GFunctor (authR (gmultisetUR (lft * Qp)))
].

Global Instance subG_gmbΣ {Σ} S T W : subG (gmbΣ S T W) Σ → gmbG Σ S T W.
Proof.
  intros. have ? : inG Σ (excl_authR (leibnizO (gmb_sstate S T))) by solve_inG.
  constructor; [apply _|solve_inG..].
Qed.

(** An instance has two ghost names, one per side, the ghost name of its settle lock, and a
    _bytes mask_ (the mask of the settle laws of its lazy lends), fixed when it is created.
    (L3) accepts share guards of [gmb_a] at any step-index [n]: the lend stores the guard
    with the credits [£ (1 + n)] for its refutation in (L1). *)
Record gmb_name := GmbName {
  gmb_a_name : gname; gmb_b_name : gname; gmb_k_name : gname;
  gmb_w_name : gname; gmb_f_name : gname;
  gmb_bmask : coPset }.

(** The contents, from the _exact contents_ [ce s t w] (the contents with the witness [w],
    e.g. their exact fancy bytes). *)
Definition gmb_c {Σ S T W} (ce : S → T → W → iProp Σ) (s : S) (t : T) : iProp Σ :=
  ∃ w, ce s t w.

(** The sum of the fractions of the freezes [l] and of [q]. *)
Fixpoint frz_sum (l : list (gset nat * Qp)) (q : Qp) : Qp :=
  match l with [] => q | e :: l => (e.2 + frz_sum l q)%Qp end.

Lemma frz_sum_shift (l : list (gset nat * Qp)) (q q' : Qp) : frz_sum l (q + q') = (q + frz_sum l q')%Qp.
Proof.
  induction l as [|e l IH]; simpl; [done|]. rewrite IH.
  by rewrite !(assoc_L Qp.add) (comm_L Qp.add e.2).
Qed.

Lemma frz_sum_perm (l1 l2 : list (gset nat * Qp)) (q : Qp) : l1 ≡ₚ l2 → frz_sum l1 q = frz_sum l2 q.
Proof.
  induction 1 as [|e l1 l2 _ IH|e1 e2 l|]; simpl; [done|by rewrite IH| |congruence].
  by rewrite !(assoc_L Qp.add) (comm_L Qp.add e1.2).
Qed.

Lemma frz_sum_ins (ex : gset nat * Qp) (K : gmultiset (gset nat * Qp)) q :
  frz_sum (elements ({[+ ex +]} ⊎ K)) q = (ex.2 + frz_sum (elements K) q)%Qp.
Proof.
  rewrite (frz_sum_perm _ (ex :: elements K)) //.
  by rewrite gmultiset_elements_disj_union gmultiset_elements_singleton.
Qed.

(** ** Exclusive fragments with two half authorities *)

(* begin hide *)
Local Lemma excl_auth_and_eq {X : Type} dq (x y : leibnizO X) (w : excl_authR (leibnizO X)) :
  ✓ w → ●{dq} (Excl' x) ≼ w → ◯ (Excl' y) ≼ w → y = x.
Proof.
  intros Hv [c Hc] Hf. rewrite Hc in Hv Hf. clear Hc w.
  destruct c as [[[dq' ag]|] cf].
  - assert (✓ (to_agree (Excl' x) ⋅ ag)) as Hag.
    { destruct Hv as [_ Hv]. destruct (Hv 0) as (a & Ha & _).
      apply cmra_discrete_valid. rewrite Ha. done. }
    apply agree_op_inv in Hag. rewrite -Hag in Hv Hf.
    assert (●{dq} Excl' x ⋅ View (Some (dq', to_agree (Excl' x))) cf
              ≡ ●{dq ⋅ dq'} (Excl' x) ⋅ ◯ cf) as Heq.
    { split; simpl; [by rewrite -Some_op -pair_op agree_idemp right_id|done]. }
    rewrite Heq in Hv Hf. rewrite auth_frag_included in Hf.
    apply auth_both_dfrac_valid_discrete in Hv as [_ [Hv _]].
    assert (Excl' y ≼ Excl' x) as Hi by by trans cf.
    apply Excl_included in Hi. by inversion Hi.
  - assert (View (Some (dq, to_agree (Excl' x))) ε ⋅ View None cf ≡ ●{dq} (Excl' x) ⋅ ◯ cf)
      as Heq by done.
    rewrite Heq in Hv Hf. rewrite auth_frag_included in Hf.
    apply auth_both_dfrac_valid_discrete in Hv as [_ [Hv _]].
    assert (Excl' y ≼ Excl' x) as Hi by by trans cf.
    apply Excl_included in Hi. by inversion Hi.
Qed.

Section ExclAuthHalves.
  Context {Σ : gFunctors} {X : Type} `{!gmb_astore Σ X}.

  Local Definition xa_half γ (x : X) : iProp Σ := gas_own γ (●{#1/2} (Excl' (x : leibnizO X))).
  Local Definition xa_frag γ (x : X) : iProp Σ := gas_own γ (◯ (Excl' (x : leibnizO X))).

  Local Lemma xa_auth_split (x : X) :
    ●E (x : leibnizO X) ≡ ●{#1/2} (Excl' (x : leibnizO X)) ⋅ ●{#1/2} (Excl' (x : leibnizO X)).
  Proof. by rewrite -auth_auth_dfrac_op dfrac_op_own Qp.half_half. Qed.

  Local Lemma gas_own_valid_2 γ a b : gas_own γ a -∗ gas_own γ b -∗ ⌜✓ (a ⋅ b)⌝.
  Proof. iIntros "A B". iApply gas_own_valid. rewrite gas_own_op. iFrame. Qed.

  Local Lemma xa_alloc (I : gname → Prop) (x : X) :
    pred_infinite I → ⊢ |==> ∃ γ, ⌜I γ⌝ ∗ xa_half γ x ∗ xa_half γ x ∗ xa_frag γ x.
  Proof.
    iIntros (HI). iMod (gas_own_alloc I (●E (x : leibnizO X) ⋅ ◯E (x : leibnizO X))) as (γ) "[% H]";
      [done|apply excl_auth_valid|].
    iModIntro. iExists γ. iSplit; [done|]. rewrite /xa_half /xa_frag.
    iEval (rewrite gas_own_op (gas_own_proper _ (●E _) _ (xa_auth_split x)) gas_own_op) in "H".
    iDestruct "H" as "[[$ $] F]". iExact "F".
  Qed.

  Local Lemma xa_half_agree γ x y : xa_half γ x -∗ xa_half γ y -∗ ⌜x = y⌝.
  Proof.
    iIntros "H1 H2". iDestruct (gas_own_valid_2 with "H1 H2") as %Hv.
    apply auth_auth_dfrac_op_inv_L in Hv. by inversion Hv.
  Qed.

  Local Lemma xa_half_frag_agree γ x y : xa_half γ x -∗ xa_frag γ y -∗ ⌜x = y⌝.
  Proof.
    iIntros "H F". iDestruct (gas_own_valid_2 with "H F") as %Hv.
    apply auth_both_dfrac_valid_discrete in Hv as [_ [Hv _]].
    apply Excl_included in Hv. by inversion Hv.
  Qed.

  Local Lemma xa_frag_excl γ x y : xa_frag γ x -∗ xa_frag γ y -∗ False.
  Proof.
    iIntros "F1 F2". iDestruct (gas_own_valid_2 with "F1 F2") as %Hv.
    by apply excl_auth_frag_op_valid in Hv.
  Qed.

  Local Lemma xa_frag_and_half γ x y : xa_frag γ y ∧ xa_half γ x ⊢ ⌜x = y⌝.
  Proof.
    iIntros "H". iDestruct (gas_own_and with "H") as (w) "[W [%Hf %Ha]]".
    iDestruct (gas_own_valid with "W") as %Hv. iPureIntro.
    symmetry. by eapply excl_auth_and_eq.
  Qed.

  Local Lemma xa_update γ x y :
    xa_half γ x -∗ xa_half γ x -∗ xa_frag γ x ==∗ xa_half γ y ∗ xa_half γ y ∗ xa_frag γ y.
  Proof.
    rewrite /xa_half /xa_frag. iIntros "H1 H2 F".
    iAssert (gas_own γ (●E (x : leibnizO X) ⋅ ◯E (x : leibnizO X))) with "[H1 H2 F]" as "H".
    { rewrite gas_own_op (gas_own_proper _ (●E _) _ (xa_auth_split x)) gas_own_op.
      iFrame "H1 H2". iExact "F". }
    iMod (gas_own_update _ _ (●E (y : leibnizO X) ⋅ ◯E (y : leibnizO X)) with "H") as "H".
    { apply excl_auth_update. }
    iEval (rewrite gas_own_op (gas_own_proper _ (●E _) _ (xa_auth_split y)) gas_own_op) in "H".
    iDestruct "H" as "[[$ $] F]". by iModIntro.
  Qed.
End ExclAuthHalves.
(* end hide *)

(** ** The library *)

Section GuardedBor.
  Context {Σ : gFunctors}.
  Context `{!llft_logicGS Σ}.
  Context `{!invGS Σ}.
  Context {S T W : Type}.
  Context `{!gmbG Σ S T W}.
  Context `{!Inhabited S, !Inhabited T}.
  Context (ce : S → T → W → iProp Σ).
  Context `{ce_timeless : !∀ s t w, Timeless (ce s t w)}.

  Local Notation c := (gmb_c ce).

  Implicit Types (γ : gmb_name) (s : S) (t : T) (w : W) (κ : lft).

  Global Instance gmb_c_timeless s t : Timeless (c s t).
  Proof using ce_timeless. apply _. Qed.

  (** The fragments. [gmb_a] and [gmb_b] are exclusive, in disjoint ghost names. *)
  Definition gmb_a γ s : iProp Σ := xa_frag (gmb_a_name γ) (GmbHere (T:=T) s).
  Definition gmb_b γ t : iProp Σ := xa_frag (gmb_b_name γ) (GmbIn (S:=S) t).
  (** The mover's half of (L1) ([a_out(t)] of the plan): the token of a move in progress
      ([gmb_move_tok]); it is exclusive with [gmb_a γ s] ([gmb_a_moving_excl]). *)
  Definition gmb_moving γ t : iProp Σ := xa_frag (gmb_a_name γ) (GmbMoving (S:=S) t).
  (** The lender's half of (L3) while the contents are lent out at placement [s] for [κ]
      ([b_out(s, κ)] of the plan): it is held by the back-map of the lend, and given back
      for [gmb_b] by [gmb_lend_stop]; [gmb_lent_lz] is that of a lazy lend, given back for a
      claim by [gmb_lend_stop_lazy]. *)
  Definition gmb_lent γ s κ : iProp Σ := xa_frag (gmb_b_name γ) (GmbOut (T:=T) s κ false).
  Definition gmb_lent_lz γ s κ : iProp Σ := xa_frag (gmb_b_name γ) (GmbOut (T:=T) s κ true).

  (** The witness of the contents held by the instance (a fraction of an agreement on [w]):
      the state invariant holds one half ([gmb_pin]); a freeze ([gmb_freeze]) holds a
      _snapshot_ [gmb_snap γ q w], which keeps [w] fixed until its lifetime ends. *)
  Local Definition gmb_wv γ (q : Qp) w : iProp Σ :=
    own (gmb_w_name γ) (to_frac_agree q (w : leibnizO W)).
  Definition gmb_pin γ w : iProp Σ := gmb_wv γ (1/2) w.
  Definition gmb_snap γ (q : Qp) w : iProp Σ := gmb_wv γ q w.

  (** Exclusive tokens: the settle lock, and the tokens of the claims. *)
  Local Definition gmb_tok (γt : gname) : iProp Σ := own γt (Excl ()).

  (** A dead token for an outer lifetime of a borrow at [κ], as given to the back-maps of
      the guarded special openings ([llftl_bor_acc_special_guarded_dead]). *)
  Definition gmb_bdead κ : iProp Σ := ∃ κ', κ ⊑ κ' ∗ [†κ'].

  (** The payload of a pending lazy lend: the final contents [Q] (under a later), and its
      settle law, which forces the contents with the bytes mask and gives a residue [R t];
      the credits pay for the laters of the payload and of the residue, and for the
      pending state of [other_inv] while the mover settles. *)
  Local Definition gmb_payload_n (n : nat) γ s κ (R : T → iProp Σ) : iProp Σ :=
    ∃ Q : iProp Σ, ▷ Q ∗ (Q -∗ gmb_bdead κ ={gmb_bmask γ}=∗ ∃ t, c s t ∗ R t) ∗
      gmb_bdead κ ∗ £ n.
  Local Definition gmb_payload γ s κ R : iProp Σ := gmb_payload_n 4 γ s κ R.

  (** The claim invariant of a lazy lend, with claim token [γc] and pending token [γp]: the
      lend is pending (with the [b] fragment and the payload), being settled (the payload is
      with the settler, who holds the lock), settled (the permission and the residue are
      deposited for the lender, with a credit), or claimed. *)
  Local Definition gmb_claim_inv γ (γc γp : gname) (R : T → iProp Σ) : iProp Σ :=
    (∃ s κ, xa_frag (gmb_b_name γ) (GmbPend (T:=T) s κ γc γp) ∗ gmb_payload γ s κ R) ∨
    (gmb_tok (gmb_k_name γ)) ∨
    (gmb_tok γp ∗ £ 1 ∗ ∃ t, gmb_b γ t ∗ R t) ∨
    (gmb_tok γp ∗ gmb_tok γc).

  (** The lender's claim on a lazy lend: its residue predicate is [R]. *)
  Definition gmb_claim γ (R : T → iProp Σ) : iProp Σ :=
    ∃ γc γp, gmb_tok γc ∗ inv gmbCN (gmb_claim_inv γ γc γp R).

  (** The permission held by the body of a unique borrow, which may still be a claim
      (L3/L3p take it). *)
  Definition gmb_b_uniq γ (R : T → iProp Σ) : iProp Σ :=
    (∃ t, gmb_b γ t ∗ R t) ∨ gmb_claim γ R.

  (** One authoritative copy of the state; the two invariants each hold one. *)
  Local Definition gmb_auth γ (sa : gmb_sstate S T) (tb : gmb_tstate S T) : iProp Σ :=
    xa_half (gmb_a_name γ) sa ∗ xa_half (gmb_b_name γ) tb.

  (** What the state invariant holds in each state, with the witness [w] (pinned by the
      half [gmb_pin] of the witness). *)
  Local Definition gmb_state_body (sa : gmb_sstate S T) (tb : gmb_tstate S T) w : iProp Σ :=
    match sa, tb with
    | GmbHere s, GmbIn t => ce s t w      (* idle: the instance holds the contents *)
    | GmbHere s, GmbOut s' _ _ => ⌜s = s'⌝  (* lent out: the borrow holds them *)
    | GmbHere s, GmbPend s' _ _ _ => ⌜s = s'⌝  (* pending: the payload holds them *)
    | GmbMoving t, GmbIn t' => ⌜t = t'⌝   (* moving: the mover holds them *)
    | GmbDestroyed, GmbGone => True
    | _, _ => False
    end.

  Local Definition gmb_state_inv γ : iProp Σ :=
    ∃ x : (gmb_sstate S T * gmb_tstate S T) * W,
      gmb_auth γ x.1.1 x.1.2 ∗ gmb_wv γ (1/2) x.2 ∗ gmb_state_body x.1.1 x.1.2 x.2.

  (** What the other invariant holds: in state [Out s κ lz], the special token of the lend,
      the guard that refutes an owned [gmb_a γ s] while the token is not returned, the
      credits that pay for that refutation (prepaid by the lender, so that (L1) needs no
      credits), and (for a lazy lend) the credits of the payload; in state [Pend], the
      pending token, a credit for the later of the claim invariant, and the claim
      invariant. *)
  Local Definition gmb_other_body γ (tb : gmb_tstate S T) : iProp Σ :=
    match tb with
    | GmbOut s κ lz =>
        special_open κ ∗
        (∃ n, (special_open κ &&{↑NllftG ∪ ↑NllftO; n}&&> gmb_a γ s) ∗ £ (1 + n)) ∗
        (if lz then £ 4 else True)%I
    | GmbPend s κ γc γp => gmb_tok γp ∗ £ 1 ∗ ∃ R, inv gmbCN (gmb_claim_inv γ γc γp R)
    | _ => True
    end%I.

  (** A freeze at [κ] (registered in the other invariant, as a lend): the special token of
      [κ], the guards that refute an owned [gmb_a] or [gmb_b] while the token is not
      returned, and the credits for the refutation (prepaid by the freezer). *)
  Local Definition gmb_frz_rec γ κ : iProp Σ :=
    special_open κ ∗ ∃ s t (n : nat),
      (special_open κ &&{↑NllftG ∪ ↑NllftO; n}&&> gmb_a γ s) ∗
      (special_open κ &&{↑NllftG ∪ ↑NllftO; n}&&> gmb_b γ t) ∗ £ (1 + n).

  (** The freezes [K] (each with the fraction of its snapshot) and the rest [q] of the other
      half of the witness. *)
  Local Definition gmb_frz γ (q : Qp) (K : gmultiset (lft * Qp)) : iProp Σ :=
    own (gmb_f_name γ) (● K) ∗ (∃ w, gmb_wv γ q w) ∗ ⌜frz_sum (elements K) q = (1/2)%Qp⌝ ∗
    [∗ mset] e ∈ K, gmb_frz_rec γ e.1.

  (** Freezes only exist in the idle state. *)
  Local Definition gmb_frz_ok (sa : gmb_sstate S T) (tb : gmb_tstate S T)
      (K : gmultiset (lft * Qp)) : Prop :=
    K = ∅ ∨ ∃ s t, sa = GmbHere s ∧ tb = GmbIn t.

  Local Definition gmb_other_inv γ : iProp Σ :=
    ∃ sa tb q K, gmb_auth γ sa tb ∗ gmb_other_body γ tb ∗ gmb_frz γ q K ∗
      ⌜gmb_frz_ok sa tb K⌝.

  (** The instance invariant: [guard_inv] and [other_inv] of the plan, and the settle lock. *)
  Definition gmb_inv γ : iProp Σ :=
    (True &&{↑NllftUsr2}&&> gmb_state_inv γ) ∗ inv NllftUsr (gmb_other_inv γ) ∗
    inv gmbLN (gmb_tok (gmb_k_name γ)) ∗ ⌜gmb_bmask γ ## ↑gmbN⌝.

  Global Instance gmb_inv_persistent γ : Persistent (gmb_inv γ).
  Proof. apply _. Qed.
  Global Instance gmb_a_timeless γ s : Timeless (gmb_a γ s).
  Proof. apply _. Qed.
  Global Instance gmb_b_timeless γ t : Timeless (gmb_b γ t).
  Proof. apply _. Qed.
  Global Instance gmb_pin_timeless γ w : Timeless (gmb_pin γ w).
  Proof. apply _. Qed.
  Global Instance gmb_snap_timeless γ q w : Timeless (gmb_snap γ q w).
  Proof. apply _. Qed.
  Global Instance gmb_bdead_persistent κ : Persistent (gmb_bdead κ).
  Proof. apply _. Qed.

  Lemma gmb_a_excl γ s s' : gmb_a γ s -∗ gmb_a γ s' -∗ False.
  Proof. apply xa_frag_excl. Qed.
  Lemma gmb_b_excl γ t t' : gmb_b γ t -∗ gmb_b γ t' -∗ False.
  Proof. apply xa_frag_excl. Qed.

  Lemma gmb_a_point γ s : factoring_props.point_prop (gmb_a γ s).
  Proof. apply gas_own_point. Qed.
  Lemma gmb_b_point γ t : factoring_props.point_prop (gmb_b γ t).
  Proof. apply gas_own_point. Qed.

  (* begin hide *)
  Local Instance gmb_state_body_timeless sa tb w : Timeless (gmb_state_body sa tb w).
  Proof using ce_timeless. destruct sa, tb; apply _. Qed.
  Local Instance gmb_state_inv_timeless γ : Timeless (gmb_state_inv γ).
  Proof using ce_timeless. rewrite /gmb_state_inv /gmb_auth. apply _. Qed.

  Local Lemma gmb_tok_excl γt : gmb_tok γt -∗ gmb_tok γt -∗ False.
  Proof. iIntros "A B". by iDestruct (own_valid_2 with "A B") as %?. Qed.

  Local Lemma gmb_tok_alloc : ⊢ |==> ∃ γt, gmb_tok γt.
  Proof. iApply own_alloc. done. Qed.

  Local Lemma gmb_auth_agree γ sa tb sa' tb' :
    gmb_auth γ sa tb -∗ gmb_auth γ sa' tb' -∗ ⌜sa = sa' ∧ tb = tb'⌝.
  Proof.
    iIntros "[A1 B1] [A2 B2]".
    iDestruct (xa_half_agree with "A1 A2") as %->.
    iDestruct (xa_half_agree with "B1 B2") as %->. done.
  Qed.

  (** The witness. *)
  Local Lemma gmb_wv_agree γ q1 q2 w1 w2 : gmb_wv γ q1 w1 -∗ gmb_wv γ q2 w2 -∗ ⌜w1 = w2⌝.
  Proof.
    iIntros "A B". iDestruct (own_valid_2 with "A B") as %Hv.
    by apply frac_agree_op_valid_L in Hv as [_ ?].
  Qed.

  Local Lemma gmb_wv_and_agree γ q1 q2 w1 w2 : gmb_wv γ q1 w1 ∧ gmb_wv γ q2 w2 ⊢ ⌜w1 = w2⌝.
  Proof.
    iIntros "H". iDestruct (and_own_discrete with "H") as (z) "[Z [%H1 %H2]]".
    iDestruct (own_valid with "Z") as %Hz. iPureIntro.
    destruct z as [zd za]. destruct Hz as [_ Hza]. simpl in Hza.
    have Hinc : ∀ q w, Some (to_frac_agree q (w : leibnizO W)) ≼ Some (zd, za) →
        to_agree (w : leibnizO W) ≡ za.
    { intros q w [Heq|Hle]%Some_included.
      - by destruct Heq as [_ ?].
      - apply pair_included in Hle as [_ Hle]. by apply agree_valid_included. }
    have E1 := Hinc _ _ H1. have E2 := Hinc _ _ H2.
    rewrite -E2 in E1. by apply (inj to_agree) in E1.
  Qed.

  Local Lemma gmb_wv_split γ q1 q2 w : gmb_wv γ (q1 + q2) w ⊣⊢ gmb_wv γ q1 w ∗ gmb_wv γ q2 w.
  Proof. by rewrite /gmb_wv frac_agree_op own_op. Qed.

  Local Lemma gmb_wv_update γ w1 w2 w' :
    gmb_wv γ (1/2) w1 -∗ gmb_wv γ (1/2) w2 ==∗ gmb_wv γ (1/2) w' ∗ gmb_wv γ (1/2) w'.
  Proof.
    iIntros "A B". iCombine "A B" as "AB". rewrite /gmb_wv -own_op.
    iApply (own_update with "AB"). apply frac_agree_update_2. apply Qp.half_half.
  Qed.

  (** The freezes. *)
  Local Lemma gmb_frz_intro γ w :
    gmb_wv γ (1/2) w -∗ own (gmb_f_name γ) (● (∅ : gmultiset (lft * Qp))) -∗ gmb_frz γ (1/2) ∅.
  Proof.
    iIntros "W A". iFrame "A". iSplitL "W"; [by iExists w|].
    iSplit; [iPureIntro; by rewrite gmultiset_elements_empty|]. by rewrite big_sepMS_empty.
  Qed.

  (** A registered freeze refutes an owned move right or permission (with its prepaid
      credits). *)
  Local Lemma gmb_frz_rec_refute_a E γ κ s' :
    ↑NllftG ∪ ↑NllftO ⊆ E →
    ▷ gmb_frz_rec γ κ -∗ gmb_a γ s' ={E}=∗ False.
  Proof.
    iIntros (?) "[>Tok R] Fa".
    iMod (bi.later_exist_except_0 with "R") as (s) "R".
    iMod (bi.later_exist_except_0 with "R") as (t) "R".
    iMod (bi.later_exist_except_0 with "R") as (n) "(SGa & _ & >Lc)".
    iDestruct "Lc" as "[Lc1 Lc]".
    iMod (lc_fupd_elim_later with "Lc1 SGa") as "#SG".
    iMod (guards_open_later (special_open κ) (gmb_a γ s) _ (↑NllftG ∪ ↑NllftO)
            with "SG Tok") as "H"; first done.
    iMod (lc_fupd_add_laterN with "Lc H") as "[Fa' _]".
    iDestruct (gmb_a_excl with "Fa Fa'") as %[].
  Qed.

  Local Lemma gmb_frz_rec_refute_b E γ κ t' :
    ↑NllftG ∪ ↑NllftO ⊆ E →
    ▷ gmb_frz_rec γ κ -∗ gmb_b γ t' ={E}=∗ False.
  Proof.
    iIntros (?) "[>Tok R] Fb".
    iMod (bi.later_exist_except_0 with "R") as (s) "R".
    iMod (bi.later_exist_except_0 with "R") as (t) "R".
    iMod (bi.later_exist_except_0 with "R") as (n) "(_ & SGb & >Lc)".
    iDestruct "Lc" as "[Lc1 Lc]".
    iMod (lc_fupd_elim_later with "Lc1 SGb") as "#SG".
    iMod (guards_open_later (special_open κ) (gmb_b γ t) _ (↑NllftG ∪ ↑NllftO)
            with "SG Tok") as "H"; first done.
    iMod (lc_fupd_add_laterN with "Lc H") as "[Fb' _]".
    iDestruct (gmb_b_excl with "Fb Fb'") as %[].
  Qed.

  (** No freeze is registered while the move right (or the permission) is owned: the rest
      of the other half of the witness is then a half. *)
  Local Lemma gmb_frz_none_a E γ q K s :
    ↑NllftG ∪ ↑NllftO ⊆ E →
    ▷ gmb_frz γ q K -∗ gmb_a γ s ={E}=∗ gmb_a γ s ∗ ⌜K = ∅⌝ ∗ gmb_frz γ (1/2) ∅.
  Proof.
    iIntros (?) "(>Auth & >W & >%Hs & Recs) Fa".
    destruct (gmultiset_choose_or_empty K) as [[ex He]| ->].
    - rewrite (gmultiset_disj_union_difference' ex K) // big_sepMS_disj_union big_sepMS_singleton.
      iDestruct "Recs" as "[Rec _]".
      by iMod (gmb_frz_rec_refute_a with "Rec Fa") as %[].
    - rewrite gmultiset_elements_empty /= in Hs. subst q. iModIntro. iFrame.
      iSplit; [done|]. iSplit; [iPureIntro; by rewrite gmultiset_elements_empty|].
      by rewrite big_sepMS_empty.
  Qed.

  Local Lemma gmb_frz_none_b E γ q K t :
    ↑NllftG ∪ ↑NllftO ⊆ E →
    ▷ gmb_frz γ q K -∗ gmb_b γ t ={E}=∗ gmb_b γ t ∗ ⌜K = ∅⌝ ∗ gmb_frz γ (1/2) ∅.
  Proof.
    iIntros (?) "(>Auth & >W & >%Hs & Recs) Fb".
    destruct (gmultiset_choose_or_empty K) as [[ex He]| ->].
    - rewrite (gmultiset_disj_union_difference' ex K) // big_sepMS_disj_union big_sepMS_singleton.
      iDestruct "Recs" as "[Rec _]".
      by iMod (gmb_frz_rec_refute_b with "Rec Fb") as %[].
    - rewrite gmultiset_elements_empty /= in Hs. subst q. iModIntro. iFrame.
      iSplit; [done|]. iSplit; [iPureIntro; by rewrite gmultiset_elements_empty|].
      by rewrite big_sepMS_empty.
  Qed.

  Local Lemma gmb_frz_strip E γ q : ▷ gmb_frz γ q ∅ ={E}=∗ gmb_frz γ (1/2) ∅.
  Proof.
    iIntros "(>Auth & >W & >%Hs & _)". rewrite gmultiset_elements_empty /= in Hs. subst q.
    iModIntro. iFrame. iSplit; [iPureIntro; by rewrite gmultiset_elements_empty|].
    by rewrite big_sepMS_empty.
  Qed.

  (** Without freezes, the two halves of the witness can be updated. *)
  Local Lemma gmb_frz_set γ w1 w' :
    gmb_wv γ (1/2) w1 -∗ gmb_frz γ (1/2) ∅ ==∗ gmb_wv γ (1/2) w' ∗ gmb_frz γ (1/2) ∅.
  Proof.
    iIntros "W1 (Auth & [%w2 W2] & _)".
    iMod (gmb_wv_update _ _ _ w' with "W1 W2") as "[$ W2]".
    iModIntro. iFrame "Auth". iSplitL "W2"; [by iExists w'|].
    iSplit; [iPureIntro; by rewrite gmultiset_elements_empty|]. by rewrite big_sepMS_empty.
  Qed.

  (* Open [guard_inv] (the state invariant) like an invariant. Callers open [other_inv] first:
     it is in [NllftUsr], disjoint from the [NllftG ∪ NllftO] mask of the stored guard. *)
  Local Lemma gmb_state_open E γ :
    ↑NllftUsr2 ⊆ E →
    (True &&{↑NllftUsr2}&&> gmb_state_inv γ) ={E, E ∖ ↑NllftUsr2}=∗
      ∃ sa tb w, gmb_auth γ sa tb ∗ gmb_wv γ (1/2) w ∗ gmb_state_body sa tb w ∗
        (∀ sa' tb' w', gmb_auth γ sa' tb' ∗ gmb_wv γ (1/2) w' ∗ gmb_state_body sa' tb' w'
           ={E ∖ ↑NllftUsr2, E}=∗ True).
  Proof.
    iIntros (Hmask) "#G".
    iMod (guards_open True (gmb_state_inv γ) E (↑NllftUsr2) with "G []") as "[I Hcl]";
      [done|done|].
    iDestruct "I" as ([[sa tb] w]) "(Auth & W & Body)". iModIntro. iExists sa, tb, w. iFrame.
    iIntros (sa' tb' w') "(Auth & W & Body)". iApply "Hcl". iExists ((sa', tb'), w'). iFrame.
  Qed.

  (* Forcing the payload of a pending lend, with the bytes mask: the credits strip the
     laters of the payload (one of them is kept for the deposit of the residue). *)
  Local Lemma gmb_payload_force E n γ s κ R :
    gmb_bmask γ ⊆ E →
    ▷ gmb_payload_n (2 + n) γ s κ R ={E}=∗ £ n ∗ ∃ t, c s t ∗ R t.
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

  (* One of the credits of a payload. *)
  Local Lemma gmb_payload_credit E n γ s κ R :
    ▷ gmb_payload_n (1 + n) γ s κ R ={E}=∗ £ 1 ∗ ▷ gmb_payload_n n γ s κ R.
  Proof.
    iIntros "P".
    iMod (bi.later_exist_except_0 with "P") as (Q) "(Q & Law & Dead & >£)".
    iDestruct (lc_split 1 n with "£") as "[$ £]". iModIntro. iNext. iExists Q. iFrame.
  Qed.

  (* The end of a settlement: the state goes from [Pend] to [In t]. The caller holds the [b]
     fragment of the pending state and the forced contents. *)
  Local Lemma gmb_settle_finish E γ s κ γc γp t :
    ↑NllftUsr ∪ ↑NllftUsr2 ⊆ E →
    gmb_inv γ -∗ xa_frag (gmb_b_name γ) (GmbPend (T:=T) s κ γc γp) -∗ c s t ={E}=∗
      gmb_tok γp ∗ gmb_b γ t.
  Proof using ce_timeless.
    iIntros (?) "(#GI & #I & _) F [%w' C]".
    iInv "I" as (sa2 tb2 q K) "(>[A2 B2] & Other & Frz & >%Hok)" "Hcl".
    iDestruct (xa_half_frag_agree with "B2 F") as %->.
    destruct Hok as [->|(?&?&_&[=])].
    iDestruct "Other" as "[>Tp _]".
    iMod (gmb_frz_strip with "Frz") as "Frz".
    iMod (gmb_state_open with "GI") as (sa tb w) "([A1 B1] & W1 & Body & Hcl2)"; first solve_ndisj.
    iDestruct (gmb_auth_agree with "[$A1 $B1] [$A2 $B2]") as %[-> ->].
    destruct sa2 as [s0| |]; [|by iDestruct "Body" as %[]..].
    iDestruct "Body" as %->.
    iMod (xa_update _ _ (GmbIn t) with "B1 B2 F") as "(B1 & B2 & Fb)".
    iMod (gmb_frz_set _ _ w' with "W1 Frz") as "[W1 Frz]".
    iMod ("Hcl2" $! (GmbHere s) (GmbIn t) w' with "[$A1 $B1 $W1 $C]") as "_".
    iMod ("Hcl" with "[A2 B2 Frz]") as "_".
    { iNext. iExists (GmbHere s), (GmbIn t), _, ∅. iFrame. iPureIntro. by left. }
    by iFrame.
  Qed.
  (* end hide *)

  (** (L0) Create, with a bytes mask [EB] for the settle laws of lazy lends, and the key of
      the [a] side in its a-store chosen among the infinitely many keys satisfying [I]. *)
  Lemma gmb_create_key E EB (I : gname → Prop) s t :
    EB ## ↑gmbN → pred_infinite I →
    c s t ={E}=∗ ∃ γ, ⌜gmb_bmask γ = EB ∧ I (gmb_a_name γ)⌝ ∗ gmb_inv γ ∗ gmb_a γ s ∗ gmb_b γ t.
  Proof using ce_timeless.
    iIntros (HEB HI) "[%w C]".
    iMod (xa_alloc I (GmbHere (T:=T) s)) as (γa) "(%HIa & A1 & A2 & Fa)"; [done|].
    iMod (xa_alloc (λ _, True) (GmbIn (S:=S) t)) as (γb) "(_ & B1 & B2 & Fb)";
      [apply pred_infinite_True|].
    iMod gmb_tok_alloc as (γk) "K".
    iMod (own_alloc (to_frac_agree 1 (w : leibnizO W))) as (γw) "Wv"; [done|].
    iMod (own_alloc (● (∅ : gmultiset (lft * Qp)))) as (γf) "Af";
      [by apply auth_auth_valid|].
    set (γ := GmbName γa γb γk γw γf EB).
    iAssert (gmb_wv γ (1/2) w ∗ gmb_wv γ (1/2) w)%I with "[Wv]" as "[W1 W2]".
    { rewrite -gmb_wv_split Qp.half_half. done. }
    iMod (guards_alloc E NllftUsr2 (gmb_state_inv γ) with "[A1 B1 W1 C]") as "#G".
    { iNext. iExists ((GmbHere s, GmbIn t), w). iFrame. }
    iDestruct (guards_remove_later_rhs with "G") as "#G'".
    iMod (inv_alloc NllftUsr E (gmb_other_inv γ) with "[A2 B2 W2 Af]") as "#I".
    { iNext. iExists (GmbHere s), (GmbIn t), _, ∅. iFrame "A2 B2". iSplit; [done|].
      iSplit; [by iApply (gmb_frz_intro with "W2 Af")|]. iPureIntro. by left. }
    iMod (inv_alloc gmbLN E (gmb_tok γk) with "[K]") as "#L"; first by iNext.
    iModIntro. iExists γ. iFrame "Fa Fb". iSplit; first done. iFrame "#". done.
  Qed.

  Lemma gmb_create_mask E EB s t :
    EB ## ↑gmbN →
    c s t ={E}=∗ ∃ γ, ⌜gmb_bmask γ = EB⌝ ∗ gmb_inv γ ∗ gmb_a γ s ∗ gmb_b γ t.
  Proof using ce_timeless.
    iIntros (HEB) "C".
    iMod (gmb_create_key E EB (λ _, True) with "C") as (γ) "([$ _] & $)";
      [done|apply pred_infinite_True|done].
  Qed.

  (** (L0) Create (with the empty bytes mask). *)
  Lemma gmb_create E s t :
    c s t ={E}=∗ ∃ γ, ⌜gmb_bmask γ = ∅⌝ ∗ gmb_inv γ ∗ gmb_a γ s ∗ gmb_b γ t.
  Proof using ce_timeless. iApply gmb_create_mask. set_solver. Qed.

  (** (L0) Destroy. The instance moves to its terminal state. *)
  Lemma gmb_destroy E γ s t :
    ↑Nllft ⊆ E →
    gmb_inv γ -∗ gmb_a γ s -∗ gmb_b γ t ={E}=∗ c s t.
  Proof using ce_timeless.
    iIntros (Hmask) "(#G & #I & _) Fa Fb".
    iInv "I" as (sa2 tb2 q K) "(>[A2 B2] & _ & Frz & >%Hok)" "Hcl".
    iMod (gmb_frz_none_a with "Frz Fa") as "(Fa & -> & Frz)"; first solve_ndisj.
    iMod (gmb_state_open with "G") as (sa tb w) "([A1 B1] & W1 & Body & Hcl2)"; first solve_ndisj.
    iDestruct (xa_half_frag_agree with "A1 Fa") as %->.
    iDestruct (xa_half_frag_agree with "B1 Fb") as %->.
    iDestruct (xa_half_agree with "A1 A2") as %<-.
    iDestruct (xa_half_agree with "B1 B2") as %<-.
    iMod (xa_update _ _ GmbDestroyed with "A1 A2 Fa") as "(A1 & A2 & _)".
    iMod (xa_update _ _ GmbGone with "B1 B2 Fb") as "(B1 & B2 & _)".
    iMod ("Hcl2" $! GmbDestroyed GmbGone w with "[$A1 $B1 $W1]") as "_".
    iMod ("Hcl" with "[A2 B2 Frz]") as "_".
    { iNext. iExists GmbDestroyed, GmbGone, _, ∅. iFrame. iPureIntro. by left. }
    iModIntro. by iExists w.
  Qed.

  (* begin hide *)
  (* The move from the idle state [In t]: inside [other_inv] (whose half is [In t]). *)
  Local Lemma gmb_move_in E γ s t :
    ↑NllftUsr2 ⊆ E →
    (True &&{↑NllftUsr2}&&> gmb_state_inv γ) -∗ xa_half (gmb_a_name γ) (GmbHere (T:=T) s) -∗
    xa_half (gmb_b_name γ) (GmbIn (S:=S) t) -∗ gmb_a γ s ={E}=∗
      xa_half (gmb_a_name γ) (GmbMoving (S:=S) t) ∗ xa_half (gmb_b_name γ) (GmbIn (S:=S) t) ∗
      gmb_moving γ t ∗ c s t.
  Proof using ce_timeless.
    iIntros (?) "#G A2 B2 Fa".
    iMod (gmb_state_open with "G") as (sa tb w) "([A1 B1] & W1 & Body & Hcl2)"; first done.
    iDestruct (gmb_auth_agree with "[$A1 $B1] [$A2 $B2]") as %[-> ->].
    iMod (xa_update _ _ (GmbMoving t) with "A1 A2 Fa") as "(A1 & A2 & Fout)".
    iMod ("Hcl2" $! (GmbMoving t) (GmbIn t) w with "[$A1 $B1 $W1]") as "_";
      first by rewrite /gmb_state_body.
    iModIntro. by iFrame.
  Qed.

  (* The way back of a move: the contents at [t] are put back at [s'], with a new witness. *)
  Local Lemma gmb_move_back E γ t s' :
    ↑NllftUsr ∪ ↑NllftUsr2 ⊆ E →
    gmb_inv γ -∗ gmb_moving γ t -∗ c s' t ={E}=∗ gmb_a γ s'.
  Proof using ce_timeless.
    iIntros (?) "(#G & #I & _) Fout [%w' C]".
    iInv "I" as (sa2 tb2 q K) "(>[A2 B2] & Other & Frz & >%Hok)" "Hcl".
    iDestruct (xa_half_frag_agree with "A2 Fout") as %->.
    destruct Hok as [->|(?&?&[=]&_)].
    iMod (gmb_frz_strip with "Frz") as "Frz".
    iMod (gmb_state_open with "G") as (sa tb w) "([A1 B1] & W1 & Body & Hcl2)"; first solve_ndisj.
    iDestruct (gmb_auth_agree with "[$A1 $B1] [$A2 $B2]") as %[-> ->].
    destruct tb2 as [t'| | |]; [|by iDestruct "Body" as %[]..].
    iDestruct "Body" as %<-.
    iMod (xa_update _ _ (GmbHere s') with "A1 A2 Fout") as "(A1 & A2 & Fa)".
    iMod (gmb_frz_set _ _ w' with "W1 Frz") as "[W1 Frz]".
    iMod ("Hcl2" $! (GmbHere s') (GmbIn t) w' with "[$A1 $B1 $W1 $C]") as "_".
    iMod ("Hcl" with "[A2 B2 Other Frz]") as "_".
    { iNext. iExists (GmbHere s'), (GmbIn t), _, ∅. iFrame. iPureIntro. by left. }
    by iModIntro.
  Qed.
  (* end hide *)

  (** (L1) Exchange (move), with the token of the move in progress. The mover gets the
      contents at the current [t] and the token [gmb_moving γ t], and must put back contents
      at the same [t], at any placement [s'], with the token. No credits are needed: in the
      lent-out (or frozen) state, the credits for the refutation of the state (the later of
      [other_inv] and the step-index of the guard stored there) were prepaid by the lend (or
      the freeze). A pending lazy lend is settled first: the mover forces its payload (with
      the bytes mask, holding the settle lock), and deposits the permission and the residue
      for the lender. *)
  Lemma gmb_move_tok E γ s :
    ↑Nllft ∪ ↑gmbN ∪ gmb_bmask γ ⊆ E →
    gmb_inv γ -∗ gmb_a γ s ={E}=∗
      ∃ t, c s t ∗ gmb_moving γ t ∗ (∀ s', gmb_moving γ t -∗ c s' t ={E}=∗ gmb_a γ s').
  Proof using ce_timeless.
    iIntros (Hmask) "#GI Fa". iDestruct "GI" as "(#G & #I & #L & %HEB)".
    iAssert (∀ t s', gmb_moving γ t -∗ c s' t ={E}=∗ gmb_a γ s')%I as "Back".
    { iIntros (t s') "Fout C". iApply (gmb_move_back with "[$G $I $L //] Fout C").
      solve_ndisj. }
    iInv "L" as ">K" "HclL".
    iInv "I" as (sa2 tb2 q K) "(>[A2 B2] & Other & Frz & >%Hok)" "Hcl".
    iDestruct (xa_half_frag_agree with "A2 Fa") as %->.
    destruct tb2 as [t|s0 κ lz|s0 κ γc γp|].
    - (* idle: no freeze is registered *)
      iMod (gmb_frz_none_a with "Frz Fa") as "(Fa & -> & Frz)"; first solve_ndisj.
      iMod (gmb_move_in with "G A2 B2 Fa") as "(A2 & B2 & Fout & C)"; first solve_ndisj.
      iMod ("Hcl" with "[A2 B2 Other Frz]") as "_".
      { iNext. iExists (GmbMoving t), (GmbIn t), _, ∅. iFrame. iPureIntro. by left. }
      iMod ("HclL" with "[$K]") as "_".
      iModIntro. iExists t. iFrame "C Fout". iIntros (s'). by iApply "Back".
    - (* lent out: the stored guard gives a second [gmb_a], a contradiction; the stored
         credits pay for it *)
      iDestruct "Other" as "(>Tok & SGn & _)".
      iMod (bi.later_exist_except_0 with "SGn") as (n) "[SG >Lc]".
      iDestruct "Lc" as "[Lc1 Lc]".
      iMod (lc_fupd_elim_later with "Lc1 SG") as "#SG".
      iMod (guards_open_later (special_open κ) (gmb_a γ s0) _ (↑NllftG ∪ ↑NllftO)
              with "SG Tok") as "H"; first solve_ndisj.
      iMod (lc_fupd_add_laterN with "Lc H") as "[Fa' _]".
      iDestruct (gmb_a_excl with "Fa Fa'") as %[].
    - (* pending: settle first *)
      iDestruct "Other" as "(>Tp & >Lc1 & CIx)".
      iMod (lc_fupd_elim_later with "Lc1 CIx") as "(%R & #CI)".
      iInv "CI" as "[CIb|[>K'|[(>Tp' & _)|(>Tp' & _)]]]" "HclC".
      2: { iDestruct (gmb_tok_excl with "K K'") as %[]. }
      2,3: iDestruct (gmb_tok_excl with "Tp Tp'") as %[].
      iMod (bi.later_exist_except_0 with "CIb") as (s1) "CIb".
      iMod (bi.later_exist_except_0 with "CIb") as (κ1) "[>F P]".
      iDestruct (xa_half_frag_agree with "B2 F") as %[= <- <-].
      iMod (gmb_payload_credit with "P") as "[Lc1 P]".
      (* close [other_inv] and [CI] (with the lock as a placeholder), and force *)
      iMod ("HclC" with "[K]") as "_". { iNext. iRight. by iLeft. }
      iMod ("Hcl" with "[A2 B2 Tp Lc1 Frz]") as "_".
      { iNext. iExists (GmbHere s), (GmbPend s0 κ γc γp), q, K. iFrame. iSplit; [|done].
        iExists R. iFrame "CI". }
      iMod (gmb_payload_force _ 1 with "P") as "(£ & %t & C & Res)".
      { assert (↑gmbLN ⊆@{coPset} ↑gmbN) by solve_ndisj. set_solver. }
      (* the state is now [In t]; then the move *)
      iMod (gmb_settle_finish with "[$G $I $L //] F C") as "[Tp Fb]"; first solve_ndisj.
      iInv "I" as (sa2 tb2 q2 K2) "(>[A2 B2] & Other & Frz & >%Hok2)" "Hcl".
      iDestruct (xa_half_frag_agree with "A2 Fa") as %->.
      iDestruct (xa_half_frag_agree with "B2 Fb") as %->.
      iMod (gmb_frz_none_a with "Frz Fa") as "(Fa & -> & Frz)"; first solve_ndisj.
      iMod (gmb_move_in with "G A2 B2 Fa") as "(A2 & B2 & Fout & C)"; first solve_ndisj.
      iMod ("Hcl" with "[A2 B2 Frz]") as "_".
      { iNext. iExists (GmbMoving t), (GmbIn t), _, ∅. iFrame. iPureIntro. by left. }
      (* deposit the permission and the residue for the lender, and release the lock *)
      iInv "CI" as "[CIb|[>K|[(>Tp' & _)|(>Tp' & _)]]]" "HclC".
      1: { iMod (bi.later_exist_except_0 with "CIb") as (s1) "CIb".
        iMod (bi.later_exist_except_0 with "CIb") as (κ1) "[>F _]".
        iDestruct (xa_frag_excl with "Fb F") as %[]. }
      2,3: iDestruct (gmb_tok_excl with "Tp Tp'") as %[].
      iMod ("HclC" with "[Tp £ Fb Res]") as "_".
      { iNext. iRight. iRight. iLeft. iFrame. }
      iMod ("HclL" with "[$K]") as "_".
      iModIntro. iExists t. iFrame "C Fout". iIntros (s'). by iApply "Back".
    - (* destroyed: impossible with [gmb_a] *)
      iMod (gmb_state_open with "G") as (sa tb w) "([A1 B1] & _ & Body & Hcl2)"; first solve_ndisj.
      iDestruct (gmb_auth_agree with "[$A1 $B1] [$A2 $B2]") as %[-> ->].
      by iDestruct "Body" as %[].
  Qed.

  (** (L1) Exchange (move). *)
  Lemma gmb_move E γ s :
    ↑Nllft ∪ ↑gmbN ∪ gmb_bmask γ ⊆ E →
    gmb_inv γ -∗ gmb_a γ s ={E}=∗ ∃ t, c s t ∗ (∀ s', c s' t ={E}=∗ gmb_a γ s').
  Proof using ce_timeless.
    iIntros (Hmask) "#GI Fa".
    iMod (gmb_move_tok with "GI Fa") as (t) "(C & Tok & Back)"; first done.
    iModIntro. iExists t. iFrame "C". iIntros (s') "C". iApply ("Back" with "Tok C").
  Qed.

  (** Access by the owner of both the move right and the permission: the contents can be
      changed (and moved), and the instance takes them back at the new placement and
      value. *)
  Lemma gmb_acc E γ s t :
    ↑Nllft ⊆ E →
    gmb_inv γ -∗ gmb_a γ s -∗ gmb_b γ t ={E}=∗
      c s t ∗ (∀ s' t', c s' t' ={E}=∗ gmb_a γ s' ∗ gmb_b γ t').
  Proof using ce_timeless.
    iIntros (Hmask) "(#G & #I & _) Fa Fb".
    iInv "I" as (sa2 tb2 q K) "(>[A2 B2] & _ & Frz & >%Hok)" "Hcl".
    iDestruct (xa_half_frag_agree with "A2 Fa") as %->.
    iDestruct (xa_half_frag_agree with "B2 Fb") as %->.
    iMod (gmb_frz_none_a with "Frz Fa") as "(Fa & -> & Frz)"; first solve_ndisj.
    iMod (gmb_move_in with "G A2 B2 Fa") as "(A2 & B2 & Fout & C)"; first solve_ndisj.
    iMod ("Hcl" with "[A2 B2 Frz]") as "_".
    { iNext. iExists (GmbMoving t), (GmbIn t), _, ∅. iFrame. iPureIntro. by left. }
    iModIntro. iFrame "C". iIntros (s' t') "[%w' C]".
    iInv "I" as (sa2 tb2 q2 K2) "(>[A2 B2] & _ & Frz & >%Hok2)" "Hcl".
    iDestruct (xa_half_frag_agree with "A2 Fout") as %->.
    iDestruct (xa_half_frag_agree with "B2 Fb") as %->.
    destruct Hok2 as [->|(?&?&[=]&_)].
    iMod (gmb_frz_strip with "Frz") as "Frz".
    iMod (gmb_state_open with "G") as (sa tb w) "([A1 B1] & W1 & Body & Hcl2)"; first solve_ndisj.
    iDestruct (gmb_auth_agree with "[$A1 $B1] [$A2 $B2]") as %[-> ->].
    iMod (xa_update _ _ (GmbHere s') with "A1 A2 Fout") as "(A1 & A2 & Fa)".
    iMod (xa_update _ _ (GmbIn t') with "B1 B2 Fb") as "(B1 & B2 & Fb)".
    iMod (gmb_frz_set _ _ w' with "W1 Frz") as "[W1 Frz]".
    iMod ("Hcl2" $! (GmbHere s') (GmbIn t') w' with "[$A1 $B1 $W1 $C]") as "_".
    iMod ("Hcl" with "[A2 B2 Frz]") as "_".
    { iNext. iExists (GmbHere s'), (GmbIn t'), _, ∅. iFrame. iPureIntro. by left. }
    iModIntro. iFrame.
  Qed.

  (** The token of a move in progress excludes the move right. *)
  Lemma gmb_a_moving_excl γ s t : gmb_a γ s -∗ gmb_moving γ t -∗ False.
  Proof. apply xa_frag_excl. Qed.

  Global Instance gmb_moving_timeless γ t : Timeless (gmb_moving γ t).
  Proof. apply _. Qed.

  (* begin hide *)
  (* The state, through guards of [gmb_a γ s] and [gmb_b γ t]: it is idle. *)
  Local Lemma gmb_share_state G F n γ s t :
    ↑NllftUsr2 ⊆ F →
    (True &&{↑NllftUsr2}&&> gmb_state_inv γ) -∗ (G &&{F; n}&&> gmb_a γ s) -∗
    (G &&{F; n}&&> gmb_b γ t) -∗
    (G &&{F; n}&&> ∃ x : (gmb_sstate S T * gmb_tstate S T) * W,
      ((gmb_auth γ x.1.1 x.1.2 ∗ gmb_wv γ (1/2) x.2 ∗ gmb_state_body x.1.1 x.1.2 x.2) ∗
        ⌜x.1.1 = GmbHere s⌝) ∗ ⌜x.1.2 = GmbIn t⌝).
  Proof.
    iIntros (Hmask) "#GI #Ga #Gb".
    iDestruct (guards_weaken_mask _ F with "GI") as "#GI'"; first done.
    iDestruct (guards_transitive_right F G True%I with "[] GI'") as "#GS".
    { iApply guards_true. }
    iDestruct (lguards_weaken_later _ _ _ 0 n with "GS") as "#GS'"; first lia.
    iDestruct (guards_strengthen_exists _ G (gmb_a γ s)
                 (λ x, ⌜x.1.1 = GmbHere s⌝)%I
                 (λ x : (gmb_sstate S T * gmb_tstate S T) * W,
                   gmb_auth γ x.1.1 x.1.2 ∗ gmb_wv γ (1/2) x.2 ∗ gmb_state_body x.1.1 x.1.2 x.2)%I
                 F n with "Ga GS'") as "#G1".
    { intros x. iIntros "H". iApply (xa_frag_and_half (X:=gmb_sstate S T) (gmb_a_name γ)). iSplit.
      - iDestruct "H" as "[$ _]".
      - iDestruct "H" as "[_ [[$ _] _]]". }
    iApply (guards_strengthen_exists _ G (gmb_b γ t)
                 (λ x, ⌜x.1.2 = GmbIn t⌝)%I
                 (λ x : (gmb_sstate S T * gmb_tstate S T) * W,
                   (gmb_auth γ x.1.1 x.1.2 ∗ gmb_wv γ (1/2) x.2 ∗
                     gmb_state_body x.1.1 x.1.2 x.2) ∗ ⌜x.1.1 = GmbHere s⌝)%I
                 F n with "Gb G1").
    { intros x. iIntros "H". iApply (xa_frag_and_half (X:=gmb_tstate S T) (gmb_b_name γ)). iSplit.
      - iDestruct "H" as "[$ _]".
      - iDestruct "H" as "[_ [[[_ $] _] _]]". }
  Qed.
  (* end hide *)

  (** (L2) Shared: guards of [gmb_a γ s] and [gmb_b γ t] give a guard of the contents, with
      the half [gmb_pin] of their witness (an opener cannot change the witness). *)
  Lemma gmb_share G F n γ s t :
    ↑NllftUsr2 ⊆ F →
    gmb_inv γ -∗ (G &&{F; n}&&> gmb_a γ s) -∗ (G &&{F; n}&&> gmb_b γ t) -∗
      (G &&{F; n}&&> ∃ w, ce s t w ∗ gmb_pin γ w).
  Proof using ce_timeless.
    iIntros (Hmask) "(#GI & _) #Ga #Gb".
    iDestruct (gmb_share_state with "GI Ga Gb") as "#G2"; first done.
    iApply (guards_transitive_left with "G2").
    iApply guards_weaken. iModIntro.
    iIntros "H". iDestruct "H" as ([[sa tb] w]) "[[(Auth & W & Body) %Ha] %Hb]".
    simpl in Ha, Hb. subst sa tb. iSplitL "Body W"; [iExists w; by iFrame|].
    iIntros "(%w' & C & W')". iExists ((GmbHere s, GmbIn t), w'). by iFrame.
  Qed.

  (** (L2) Shared, frozen: with a snapshot of the witness (a freeze, [gmb_freeze]), the
      guard is of the exact contents at the frozen witness. *)
  Lemma gmb_share_frz G F n γ s t q w :
    ↑NllftUsr2 ⊆ F →
    gmb_inv γ -∗ (G &&{F; n}&&> gmb_a γ s) -∗ (G &&{F; n}&&> gmb_b γ t) -∗
    (G &&{F; n}&&> gmb_snap γ q w) -∗ (G &&{F; n}&&> ce s t w).
  Proof using ce_timeless.
    iIntros (Hmask) "(#GI & _) #Ga #Gb #Gw".
    iDestruct (gmb_share_state with "GI Ga Gb") as "#G2"; first done.
    iDestruct (guards_strengthen_exists _ G (gmb_snap γ q w)
                 (λ x, ⌜w = x.2⌝)%I
                 (λ x : (gmb_sstate S T * gmb_tstate S T) * W,
                   ((gmb_auth γ x.1.1 x.1.2 ∗ gmb_wv γ (1/2) x.2 ∗
                     gmb_state_body x.1.1 x.1.2 x.2) ∗ ⌜x.1.1 = GmbHere s⌝) ∗ ⌜x.1.2 = GmbIn t⌝)%I
                 F n with "Gw G2") as "#G3".
    { intros x. iIntros "H". iApply (gmb_wv_and_agree γ q (1/2)). iSplit.
      - iDestruct "H" as "[$ _]".
      - iDestruct "H" as "[_ [[[_ [$ _]] _] _]]". }
    iApply (guards_transitive_left with "G3").
    iApply guards_weaken. iModIntro.
    iIntros "H". iDestruct "H" as ([[sa tb] w']) "[[[(Auth & W & Body) %Ha] %Hb] %Hw]".
    simpl in Ha, Hb, Hw. subst sa tb w'. iFrame "Body".
    iIntros "C". iExists ((GmbHere s, GmbIn t), w). by iFrame.
  Qed.

  (** (L2f) Freeze. Guards at [κ] of the move right and of the permission (as for a shared
      read through both sides, e.g. [PCell::borrow]) give a _snapshot_ of the witness at
      [κ]: until [κ] ends, the witness of the contents does not change ([gmb_share_frz]).
      The freeze is registered in [other_inv] with a special token of [κ] (as a lend), so
      that a move, a lend or an access by the owner of both sides refutes it (with the
      prepaid credits [£ (1 + n)]); the back-map of the special opening, when [κ] ends,
      takes it out again. *)
  Lemma gmb_freeze E G γ κ s t n :
    Timeless G → ↑Nllft ⊆ E →
    llft_ctx -∗ gmb_inv γ -∗ (@[κ] &&{↑NllftG; n}&&> gmb_a γ s) -∗
    (@[κ] &&{↑NllftG; n}&&> gmb_b γ t) -∗ (G &&{↑NllftG}&&> @[κ]) -∗ G -∗
    £ n -∗ £ (1 + n) ={E}=∗ G ∗ ∃ q w, @[κ] &&{↑NllftG; 1}&&> gmb_snap γ q w.
  Proof using ce_timeless.
    iIntros (HG Hmask) "#LFT #GI #Ga #Gb #Gk G Lc Pre".
    iDestruct "GI" as "(#GS & #I & _)".
    iMod (llftl_borrow E κ True with "LFT []") as "[Bor _]"; [done|done|].
    iMod (llftl_bor_acc_special_guarded with "LFT Bor Gk G") as "(_ & Tok & Close)"; first done.
    iDestruct (llftl_special_open_guard κ with "LFT") as "#SG".
    iDestruct (guards_weaken_mask _ (↑NllftG ∪ ↑NllftO) with "Ga") as "#Ga'"; first set_solver.
    iDestruct (guards_weaken_mask _ (↑NllftG ∪ ↑NllftO) with "Gb") as "#Gb'"; first set_solver.
    iDestruct (guards_transitive_right with "SG Ga'") as "#SA".
    iDestruct (guards_transitive_right with "SG Gb'") as "#SB".
    iDestruct (gmb_share_state (special_open κ) (↑NllftG ∪ ↑NllftO) n with "GS SA SB") as "#St";
      first solve_ndisj.
    iInv "I" as (sa2 tb2 q K) "(>[A2 B2] & Other & Frz & >%Hok)" "Hcl".
    iMod (guards_open_later with "St Tok") as "Op"; first solve_ndisj.
    iMod (lc_fupd_add_laterN with "Lc Op") as "[Op Hcl2]".
    iDestruct "Op" as ([[sa tb] w]) "[[[[A1 B1] [W1 Body]] %Hsa] %Htb]".
    simpl in Hsa, Htb. subst sa tb.
    iDestruct (gmb_auth_agree with "[$A1 $B1] [$A2 $B2]") as %[<- <-].
    iMod ("Hcl2" with "[A1 B1 W1 Body]") as "Tok".
    { iExists ((GmbHere s, GmbIn t), w). by iFrame. }
    (* register the freeze, with half of the rest of the witness for the snapshot *)
    iDestruct "Frz" as "(>Af & >[%w2 W2] & >%Hs & Recs)".
    iAssert (gmb_wv γ (q/2) w2 ∗ gmb_wv γ (q/2) w2)%I with "[W2]" as "[W2 Ws]".
    { rewrite -gmb_wv_split Qp.div_2. done. }
    set ex := (κ, (q/2)%Qp).
    iMod (own_update with "Af") as "[Af Fr]".
    { apply (auth_update_alloc _ ({[+ ex +]} ⊎ K) {[+ ex +]}).
      apply gmultiset_local_update. multiset_solver. }
    iMod ("Hcl" with "[A2 B2 Other Af W2 Recs Tok Pre]") as "_".
    { iNext. iExists (GmbHere s), (GmbIn t), (q/2)%Qp, ({[+ ex +]} ⊎ K). iFrame "A2 B2 Other Af".
      iSplitL; [|iPureIntro; right; by eexists _, _].
      iSplitL "W2"; [by iExists w2|].
      iSplit; [iPureIntro; rewrite frz_sum_ins /= -frz_sum_shift Qp.div_2 //|].
      rewrite big_sepMS_disj_union big_sepMS_singleton. iFrame "Recs Tok".
      iExists s, t, n. by iFrame "SA SB Pre". }
    (* close the special opening with the snapshot; the back-map unregisters the freeze *)
    iAssert (|={↑Nllft}=> &{κ} (own (gmb_f_name γ) (◯ {[+ ex +]}) ∗ gmb_wv γ (q/2) w2) ∗ G)%I
      with "[Close Fr Ws]" as "H".
    { iApply ("Close" $! (own (gmb_f_name γ) (◯ {[+ ex +]}) ∗ gmb_wv γ (q/2) w2)%I
        with "[Fr Ws]").
      iSplitR "Fr Ws"; [|iNext; iFrame]. iNext. iIntros "[>Fr >Ws]".
      iInv "I" as (sa3 tb3 q3 K3) "(>[A3 B3] & Other & (>Af & >[%w3 W3] & >%Hs3 & Recs) & >%Hok3)" "Hcl".
      iDestruct (own_valid_2 with "Af Fr") as %[Hin _]%auth_both_valid_discrete.
      apply gmultiset_included in Hin.
      have He : ex ∈ K3 by multiset_solver.
      have Hel : frz_sum (elements K3) q3 =
          (ex.2 + frz_sum (elements (K3 ∖ {[+ ex +]})) q3)%Qp.
      { rewrite {1}(gmultiset_disj_union_difference' ex K3) //. apply frz_sum_ins. }
      iEval (rewrite (big_sepMS_delete _ _ ex) //) in "Recs".
      iDestruct "Recs" as "[[>Tok _] Recs]".
      iDestruct (gmb_wv_agree with "W3 Ws") as %<-.
      iAssert (gmb_wv γ (q3 + q/2) w3)%I with "[W3 Ws]" as "W3".
      { rewrite gmb_wv_split. iFrame. }
      iMod (own_update_2 with "Af Fr") as "Af".
      { apply (auth_update_dealloc _ _ (K3 ∖ {[+ ex +]})). apply gmultiset_local_update.
        multiset_solver. }
      iMod ("Hcl" with "[A3 B3 Other Af W3 Recs]") as "_".
      { iNext. iExists sa3, tb3, (q3 + q/2)%Qp, (K3 ∖ {[+ ex +]}). iFrame "A3 B3 Other Af Recs".
        iSplitL "W3"; [iSplitL "W3"; [by iExists _|]|].
        - iPureIntro. rewrite Hel in Hs3. by rewrite (comm_L Qp.add q3) frz_sum_shift.
        - iPureIntro. destruct Hok3 as [->|Hr]; [multiset_solver|by right]. }
      iModIntro. by iFrame "Tok". }
    iMod (fupd_mask_mono with "H") as "[Bor G]"; [done|].
    iMod (llftl_bor_guard with "LFT Bor") as "#GQ"; [done|].
    iModIntro. iFrame "G". iExists (q/2)%Qp, w2. iApply (guards_weaken_rhs_sep_r with "GQ").
  Qed.

  Global Instance gmb_lent_timeless γ s κ : Timeless (gmb_lent γ s κ).
  Proof. apply _. Qed.

  (** (L3) at the level of special openings: [gmb_lend_start] and [gmb_lend_stop] are the
      two halves of a lend, for any kind of borrow that has a special opening (full borrows
      in [gmb_lend*] below, prophetic borrows in [guarded_bor_proph.v]). The opener of a
      borrow of [gmb_b γ t] at [κ] gets the token [special_open κ]; [gmb_lend_start] takes
      it with the permission and gives the contents. The back-map of the borrow, which runs
      when [κ] ends, uses [gmb_lend_stop] to put back contents at any value and get the
      permission at that value and the token. The lend prepays the credits [£ (1 + n)] that
      (L1) would need to refute the lent-out state (they are stored in [other_inv]). *)
  Local Lemma gmb_lend_start_gen (lz : bool) E γ κ s t n :
    ↑Nllft ⊆ E →
    llft_ctx -∗ gmb_inv γ -∗ (@[κ] &&{↑NllftG; n}&&> gmb_a γ s) -∗ £ n -∗
    £ (1 + n) -∗ (if lz then £ 4 else True)%I -∗
    special_open κ -∗ gmb_b γ t ={E}=∗ c s t ∗ xa_frag (gmb_b_name γ) (GmbOut (T:=T) s κ lz).
  Proof using ce_timeless.
    iIntros (Hmask) "#LFT (#GI & #I & _) #Ga Lc Pre Lz Tok Fb".
    iDestruct (llftl_special_open_guard κ with "LFT") as "#SG".
    iDestruct (guards_weaken_mask _ (↑NllftG ∪ ↑NllftO) with "Ga") as "#Ga'"; first set_solver.
    iDestruct (guards_transitive_right with "SG Ga'") as "#SA".
    iDestruct (guards_weaken_mask _ (↑NllftG ∪ ↑NllftO) with "GI") as "#GI'"; first solve_ndisj.
    iDestruct (guards_transitive (↑NllftG ∪ ↑NllftO) (special_open κ) True%I
                 with "[] GI'") as "#GS".
    { iApply guards_true. }
    iDestruct (lguards_weaken_later _ _ _ 0 n with "GS") as "#GS'"; first lia.
    iDestruct (guards_strengthen_exists _ (special_open κ) (gmb_a γ s)
                 (λ x, ⌜x.1.1 = GmbHere s⌝)%I
                 (λ x : (gmb_sstate S T * gmb_tstate S T) * W,
                   gmb_auth γ x.1.1 x.1.2 ∗ gmb_wv γ (1/2) x.2 ∗ gmb_state_body x.1.1 x.1.2 x.2)%I
                 _ n with "SA GS'") as "#G1".
    { intros x. iIntros "H". iApply (xa_frag_and_half (X:=gmb_sstate S T) (gmb_a_name γ)). iSplit.
      - iDestruct "H" as "[$ _]".
      - iDestruct "H" as "[_ [[$ _] _]]". }
    iInv "I" as (sa2 tb2 q K) "(>[A2 B2] & _ & Frz & >%Hok)" "Hcl".
    iDestruct (xa_half_frag_agree with "B2 Fb") as %->.
    iMod (gmb_frz_none_b with "Frz Fb") as "(Fb & -> & Frz)"; first solve_ndisj.
    iMod (guards_open_later with "G1 Tok") as "St"; first solve_ndisj.
    iMod (lc_fupd_add_laterN with "Lc St") as "[St Hcl2]".
    iDestruct "St" as ([[sa tb] w]) "[[[A1 B1] [W1 Body]] %Hsa]". simpl in Hsa. subst sa.
    iSimpl in "A1 B1 Body".
    iDestruct (gmb_auth_agree with "[$A1 $B1] [$A2 $B2]") as %[<- ->].
    iMod (xa_update _ _ (GmbOut s κ lz) with "B1 B2 Fb") as "(B1 & B2 & Fout)".
    iMod ("Hcl2" with "[A1 B1 W1]") as "Tok".
    { iExists ((GmbHere s, GmbOut s κ lz), w). by iFrame. }
    iMod ("Hcl" with "[A2 B2 Tok Pre Lz Frz]") as "_".
    { iNext. iExists (GmbHere s), (GmbOut s κ lz), _, ∅. iFrame. iFrame "SA".
      iPureIntro. by left. }
    iModIntro. iFrame "Fout". by iExists w.
  Qed.

  Lemma gmb_lend_start E γ κ s t n :
    ↑Nllft ⊆ E →
    llft_ctx -∗ gmb_inv γ -∗ (@[κ] &&{↑NllftG; n}&&> gmb_a γ s) -∗ £ n -∗
    £ (1 + n) -∗ special_open κ -∗ gmb_b γ t ={E}=∗ c s t ∗ gmb_lent γ s κ.
  Proof using ce_timeless.
    iIntros (Hmask) "#LFT #GI #Ga Lc Pre Tok Fb".
    iApply (gmb_lend_start_gen false with "LFT GI Ga Lc Pre [//] Tok Fb"); done.
  Qed.

  (** The start of a lazy lend: as [gmb_lend_start], storing four credits for the payload
      (two for its laters, one for the deposit of the residue, one for the pending state
      while the mover settles). *)
  Lemma gmb_lend_start_lazy E γ κ s t n :
    ↑Nllft ⊆ E →
    llft_ctx -∗ gmb_inv γ -∗ (@[κ] &&{↑NllftG; n}&&> gmb_a γ s) -∗ £ n -∗
    £ (1 + n) -∗ £ 4 -∗ special_open κ -∗ gmb_b γ t ={E}=∗ c s t ∗ gmb_lent_lz γ s κ.
  Proof using ce_timeless.
    iIntros (Hmask) "#LFT #GI #Ga Lc Pre £ Tok Fb".
    iApply (gmb_lend_start_gen true with "LFT GI Ga Lc Pre £ Tok Fb"); done.
  Qed.

  Lemma gmb_lend_stop γ κ s t' :
    gmb_inv γ -∗ gmb_lent γ s κ -∗ c s t' ={↑NllftUsr ∪ ↑NllftUsr2}=∗
      gmb_b γ t' ∗ special_open κ.
  Proof using ce_timeless.
    iIntros "(#GI & #I & _) Fout [%w' C]".
    iInv "I" as (sa2 tb2 q K) "(>[A2 B2] & Other & Frz & >%Hok)" "Hcl".
    iDestruct (xa_half_frag_agree with "B2 Fout") as %->.
    destruct Hok as [->|(?&?&_&[=])].
    iMod (gmb_frz_strip with "Frz") as "Frz".
    iDestruct "Other" as "[>Tok _]".
    iMod (gmb_state_open with "GI") as (sa tb w) "([A1 B1] & W1 & Body & Hcl2)"; first solve_ndisj.
    iDestruct (gmb_auth_agree with "[$A1 $B1] [$A2 $B2]") as %[-> ->].
    destruct sa2 as [s0| |]; [|by iDestruct "Body" as %[]..].
    iDestruct "Body" as %->.
    iMod (xa_update _ _ (GmbIn t') with "B1 B2 Fout") as "(B1 & B2 & Fb)".
    iMod (gmb_frz_set _ _ w' with "W1 Frz") as "[W1 Frz]".
    iMod ("Hcl2" $! (GmbHere s) (GmbIn t') w' with "[$A1 $B1 $W1 $C]") as "_".
    iMod ("Hcl" with "[A2 B2 Frz]") as "_".
    { iNext. iExists (GmbHere s), (GmbIn t'), _, ∅. iFrame. iPureIntro. by left. }
    by iFrame.
  Qed.

  (** The end of a lazy lend, in the back-map of the borrow: the final contents [Q] are
      stored lazily, with a settle law that forces them with the bytes mask of the instance
      and the dead token, and gives a residue [R t]. The lender gets a claim, the lifetime
      logic its token. No forcing happens here. *)
  Lemma gmb_lend_stop_lazy γ κ s (Q : iProp Σ) (R : T → iProp Σ) :
    gmb_inv γ -∗ gmb_lent_lz γ s κ -∗ ▷ Q -∗ gmb_bdead κ -∗
    (Q -∗ gmb_bdead κ ={gmb_bmask γ}=∗ ∃ t, c s t ∗ R t) ={↑NllftUsr ∪ ↑NllftUsr2}=∗
      gmb_claim γ R ∗ special_open κ.
  Proof using ce_timeless.
    iIntros "(#GI & #I & _) Fout Q #Dead Law".
    iMod gmb_tok_alloc as (γc) "Tc". iMod gmb_tok_alloc as (γp) "Tp".
    iInv "I" as (sa2 tb2 q K) "(>[A2 B2] & Other & Frz & >%Hok)" "Hcl".
    iDestruct (xa_half_frag_agree with "B2 Fout") as %->.
    destruct Hok as [->|(?&?&_&[=])].
    iDestruct "Other" as "(>Tok & SGn & >£)".
    iMod (bi.later_exist_except_0 with "SGn") as (n) "[_ >Pre]".
    iDestruct "Pre" as "[Lc1 _]".
    iMod (gmb_state_open with "GI") as (sa tb w) "([A1 B1] & W1 & Body & Hcl2)"; first solve_ndisj.
    iDestruct (gmb_auth_agree with "[$A1 $B1] [$A2 $B2]") as %[-> ->].
    destruct sa2 as [s0| |]; [|by iDestruct "Body" as %[]..].
    iDestruct "Body" as %->.
    iMod (xa_update _ _ (GmbPend s κ γc γp) with "B1 B2 Fout") as "(B1 & B2 & F)".
    iMod ("Hcl2" $! (GmbHere s) (GmbPend s κ γc γp) w with "[$A1 $B1 $W1]") as "_"; first done.
    iMod (inv_alloc gmbCN _ (gmb_claim_inv γ γc γp R) with "[F Q Law £]") as "#CI".
    { iNext. iLeft. iExists s, κ. iFrame "F". iExists Q. iFrame. by iFrame "Dead". }
    iMod ("Hcl" with "[A2 B2 Tp Lc1 Frz]") as "_".
    { iNext. iExists (GmbHere s), (GmbPend s κ γc γp), q, ∅. iFrame. iSplit; [|iPureIntro; by left].
      iExists R. iFrame "CI". }
    iModIntro. iFrame "Tok". iExists γc, γp. by iFrame.
  Qed.
  (** The lender's claim: it settles the lend if it is still pending (forcing the payload
      with the bytes mask, holding the settle lock), or takes the permission and the residue
      deposited by the settler. *)
  Lemma gmb_claim_take E γ R :
    ↑NllftUsr ∪ ↑NllftUsr2 ∪ ↑gmbN ∪ gmb_bmask γ ⊆ E →
    gmb_inv γ -∗ gmb_claim γ R ={E}=∗ ∃ t, gmb_b γ t ∗ R t.
  Proof using ce_timeless.
    iIntros (HE) "(#G & #I & #L & %HEB) (%γc & %γp & Tc & #CI)".
    iInv "L" as ">K" "HclL".
    iInv "CI" as "[CIb|[>K'|[(>Tp & >£ & B)|(>Tp & >Tc')]]]" "HclC".
    - (* pending: settle *)
      iMod (bi.later_exist_except_0 with "CIb") as (s) "CIb".
      iMod (bi.later_exist_except_0 with "CIb") as (κ) "[>F P]".
      iMod ("HclC" with "[K]") as "_". { iNext. iRight. by iLeft. }
      iMod (gmb_payload_force _ 2 with "P") as "(_ & %t & C & Res)".
      { assert (↑gmbLN ⊆@{coPset} ↑gmbN) by solve_ndisj. set_solver. }
      iMod (gmb_settle_finish with "[$G $I $L //] F C") as "[Tp Fb]"; first solve_ndisj.
      iInv "CI" as "[CIb|[>K|[(>Tp' & _)|(>Tp' & _)]]]" "HclC".
      1: { iMod (bi.later_exist_except_0 with "CIb") as (s1) "CIb".
        iMod (bi.later_exist_except_0 with "CIb") as (κ1) "[>F _]".
        iDestruct (xa_frag_excl with "Fb F") as %[]. }
      2,3: iDestruct (gmb_tok_excl with "Tp Tp'") as %[].
      iMod ("HclC" with "[Tp Tc]") as "_". { iNext. iRight. iRight. iRight. iFrame. }
      iMod ("HclL" with "[$K]") as "_". iModIntro. iExists t. iFrame.
    - iDestruct (gmb_tok_excl with "K K'") as %[].
    - (* settled: take the deposit *)
      iMod (lc_fupd_elim_later with "£ B") as (t) "[Fb Res]".
      iMod ("HclC" with "[Tp Tc]") as "_". { iNext. iRight. iRight. iRight. iFrame. }
      iMod ("HclL" with "[$K]") as "_". iModIntro. iExists t. iFrame.
    - iDestruct (gmb_tok_excl with "Tc Tc'") as %[].
  Qed.

  Lemma gmb_b_uniq_intro γ R t : gmb_b γ t -∗ R t -∗ gmb_b_uniq γ R.
  Proof. iIntros "B R". iLeft. iExists t. iFrame. Qed.
  Lemma gmb_b_uniq_claim γ R : gmb_claim γ R -∗ gmb_b_uniq γ R.
  Proof. iIntros "C". by iRight. Qed.

  (** A permission that may still be a claim gives the eager permission. *)
  Lemma gmb_b_uniq_settle E γ R :
    ↑NllftUsr ∪ ↑NllftUsr2 ∪ ↑gmbN ∪ gmb_bmask γ ⊆ E →
    gmb_inv γ -∗ gmb_b_uniq γ R ={E}=∗ ∃ t, gmb_b γ t ∗ R t.
  Proof using ce_timeless.
    iIntros (?) "#GI [$|C]"; [done|]. by iApply (gmb_claim_take with "GI C").
  Qed.

  (** (L3) Mutable. The guard of [gmb_a γ s] comes from the owner's share. Its step-index
      [n] is arbitrary (it is stored in [other_inv] for (L1)); the credits [£ n] pay for it,
      the credits [£ (1 + n)] are prepaid for (L1). *)
  Lemma gmb_lend_later E γ κ s n :
    ↑Nllft ⊆ E →
    llft_ctx -∗ gmb_inv γ -∗ (@[κ] &&{↑NllftG; n}&&> gmb_a γ s) -∗ £ n -∗
    £ (1 + n) -∗
    &{κ} (∃ t, gmb_b γ t) -∗ @[κ] ={E}=∗ &{κ} (∃ t, c s t) ∗ @[κ].
  Proof using ce_timeless.
    iIntros (Hmask) "#LFT #GI #Ga Lc Pre Bor Alive".
    iMod (llftl_bor_acc_special with "LFT Bor Alive") as "(Fb & Tok & Close)"; first done.
    iDestruct "Fb" as ">[%t Fb]".
    iMod (gmb_lend_start with "LFT GI Ga Lc Pre Tok Fb") as "[C Fout]"; [done..|].
    iApply (fupd_mask_mono (↑Nllft)); first done.
    iApply ("Close" $! (∃ t', c s t')%I with "[Fout C]").
    iSplitR "C"; last by iExists t.
    iNext. iIntros "[C _]". iDestruct "C" as ">[%t' C]".
    iMod (gmb_lend_stop with "GI Fout C") as "[Fb Tok]".
    iModIntro. iFrame "Tok". iNext. by iExists t'.
  Qed.

  (** (L3), guarded: the lifetime is held through a guard [G &&> @[κ]]. *)
  Lemma gmb_lend_guarded_later E G γ κ s n :
    Timeless G → ↑Nllft ⊆ E →
    llft_ctx -∗ gmb_inv γ -∗ (@[κ] &&{↑NllftG; n}&&> gmb_a γ s) -∗ £ n -∗
    £ (1 + n) -∗
    &{κ} (∃ t, gmb_b γ t) -∗ (G &&{↑NllftG}&&> @[κ]) -∗ G ={E}=∗ &{κ} (∃ t, c s t) ∗ G.
  Proof using ce_timeless.
    iIntros (HG Hmask) "#LFT #GI #Ga Lc Pre Bor #Gk G".
    iMod (llftl_bor_acc_special_guarded with "LFT Bor Gk G") as "(Fb & Tok & Close)"; first done.
    iDestruct "Fb" as ">[%t Fb]".
    iMod (gmb_lend_start with "LFT GI Ga Lc Pre Tok Fb") as "[C Fout]"; [done..|].
    iApply (fupd_mask_mono (↑Nllft)); first done.
    iApply ("Close" $! (∃ t', c s t')%I with "[Fout C]").
    iSplitR "C"; last by iExists t.
    iNext. iIntros "C". iDestruct "C" as ">[%t' C]".
    iMod (gmb_lend_stop with "GI Fout C") as "[Fb Tok]".
    iModIntro. iFrame "Tok". iNext. by iExists t'.
  Qed.

  (** Lazy (L3), guarded: the permission may still be a claim (it is settled first), and the
      back-map stores the final contents [Q] lazily, with the settle law [Law]
      ([gmb_lend_stop_lazy]): the lender's inheritance is a claim. *)
  Lemma gmb_lend_guarded_lazy E G γ κ s n (Q : iProp Σ) (R : T → iProp Σ) :
    Timeless G → ↑Nllft ∪ ↑gmbN ∪ gmb_bmask γ ⊆ E →
    llft_ctx -∗ gmb_inv γ -∗ (@[κ] &&{↑NllftG; n}&&> gmb_a γ s) -∗ £ n -∗
    £ (1 + n) -∗ £ 1 -∗ £ 4 -∗
    &{κ} (gmb_b_uniq γ R) -∗ (G &&{↑NllftG}&&> @[κ]) -∗ G -∗
    (∀ t, R t -∗ c s t ={E}=∗ ▷ Q) -∗
    □ (Q -∗ gmb_bdead κ ={gmb_bmask γ}=∗ ∃ t, c s t ∗ R t) ={E}=∗ &{κ} Q ∗ G.
  Proof using ce_timeless.
    iIntros (HG Hmask) "#LFT #GI #Ga Lc Pre £1 £3 Bor #Gk G ToQ #Law".
    iMod (llftl_bor_acc_special_guarded_dead with "LFT Bor Gk G") as "(Fb & Tok & Close)";
      first solve_ndisj.
    iMod (lc_fupd_elim_later with "£1 Fb") as "Fb".
    iMod (gmb_b_uniq_settle with "GI Fb") as (t) "[B Res]".
    { assert (↑NllftUsr ∪ ↑NllftUsr2 ⊆@{coPset} ↑Nllft) by solve_ndisj. set_solver. }
    iMod (gmb_lend_start_lazy with "LFT GI Ga Lc Pre £3 Tok B") as "[C Lent]"; [solve_ndisj|].
    iMod ("ToQ" with "Res C") as "Q".
    iApply (fupd_mask_mono (↑Nllft)); first solve_ndisj.
    iApply ("Close" $! Q with "[Lent $Q]").
    iNext. iIntros "[Q #Dead]".
    iMod (gmb_lend_stop_lazy with "GI Lent Q Dead [Law]") as "[Cl $]".
    { iIntros "Q D". by iApply ("Law" with "Q D"). }
    iModIntro. iNext. by iRight.
  Qed.

  (** (L3) with a guard at step-index 0. *)
  Lemma gmb_lend E γ κ s :
    ↑Nllft ⊆ E →
    llft_ctx -∗ gmb_inv γ -∗ (@[κ] &&{↑NllftG}&&> gmb_a γ s) -∗ £ 1 -∗
    &{κ} (∃ t, gmb_b γ t) -∗ @[κ] ={E}=∗ &{κ} (∃ t, c s t) ∗ @[κ].
  Proof using ce_timeless.
    iIntros (Hmask) "#LFT #GI #Ga Pre Bor Alive". iMod lc_zero as "Lc".
    iApply (gmb_lend_later with "LFT GI Ga Lc Pre Bor Alive"); done.
  Qed.

  Lemma gmb_lend_guarded E G γ κ s :
    Timeless G → ↑Nllft ⊆ E →
    llft_ctx -∗ gmb_inv γ -∗ (@[κ] &&{↑NllftG}&&> gmb_a γ s) -∗ £ 1 -∗
    &{κ} (∃ t, gmb_b γ t) -∗ (G &&{↑NllftG}&&> @[κ]) -∗ G ={E}=∗ &{κ} (∃ t, c s t) ∗ G.
  Proof using ce_timeless.
    iIntros (HG Hmask) "#LFT #GI #Ga Pre Bor #Gk G". iMod lc_zero as "Lc".
    iApply (gmb_lend_guarded_later with "LFT GI Ga Lc Pre Bor Gk G"); done.
  Qed.
End GuardedBor.

(** The permission with the contents held eagerly by the instance ((L2) takes it): it is
    [gmb_b] itself; [gmb_b_uniq] may still be a claim. *)
Notation gmb_b_shr := gmb_b (only parsing).

Global Typeclasses Opaque gmb_a gmb_b gmb_lent gmb_lent_lz gmb_inv gmb_claim gmb_b_uniq.
