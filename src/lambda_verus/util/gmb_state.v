From iris.algebra Require Import excl auth lib.excl_auth.
From iris.base_logic.lib Require Import own.
From iris.proofmode Require Import proofmode.
From guarding Require Import factoring_props own_and.
From iris.prelude Require Import options.

(** * The [a] side of the guarded mutable borrows, and where it is stored

The state of the [a] side of an instance of the guarded mutable borrows
([lifetime/guarded_bor.v]): the contents are at placement [s] ([Here s]), with a mover who
has to put back contents at [t] ([Moving t]), or the instance is destroyed.

The [a] side of an instance is an element of [excl_authR (leibnizO (gmb_sstate S T))] at a
key, in an _a-store_ ([gmb_astore]): either a ghost name of its own per instance
([inG_gmb_astore]), or a component of a camera shared with other resources (the cells of
the fancy bytes keep it next to the heap bytes, in the camera of [heap_bytes_name],
[lang/heap.v], so that a conjunction of the bytes and the cell rights of disjoint values is
their separating conjunction). A key is allocated fresh among infinitely many choices. *)
Inductive gmb_sstate (S T : Type) :=
  | GmbHere (s : S)
  | GmbMoving (t : T)
  | GmbDestroyed.
Global Arguments GmbHere {S T} s.
Global Arguments GmbMoving {S T} t.
Global Arguments GmbDestroyed {S T}.

Global Instance gmb_sstate_inhabited S T : Inhabited (gmb_sstate S T) := populate GmbDestroyed.

Class gmb_astore (Σ : gFunctors) (X : Type) := GmbAStore {
  gas_own : gname → excl_authR (leibnizO X) → iProp Σ;
  gas_own_proper k a b : a ≡ b → gas_own k a ⊣⊢ gas_own k b;
  gas_own_op k a b : gas_own k (a ⋅ b) ⊣⊢ gas_own k a ∗ gas_own k b;
  gas_own_valid k a : gas_own k a -∗ ⌜✓ a⌝;
  gas_own_update k a b : a ~~> b → gas_own k a ==∗ gas_own k b;
  gas_own_alloc (I : gname → Prop) a : pred_infinite I → ✓ a → ⊢ |==> ∃ k, ⌜I k⌝ ∗ gas_own k a;
  gas_own_and k a b : gas_own k a ∧ gas_own k b ⊢ ∃ c, gas_own k c ∗ ⌜a ≼ c ∧ b ≼ c⌝;
  gas_own_timeless k a : Timeless (gas_own k a);
  gas_own_point k a : point_prop (gas_own k a);
}.
Global Existing Instance gas_own_timeless.
Global Arguments gas_own : simpl never.

(** One ghost name per key. *)
Program Definition inG_gmb_astore {Σ X} `{!inG Σ (excl_authR (leibnizO X))} : gmb_astore Σ X :=
  {| gas_own := own |}.
Next Obligation. intros ???? a b H. by apply own_proper. Qed.
Next Obligation. intros. apply own_op. Qed.
Next Obligation. intros. iIntros "H". by iDestruct (own_valid with "H") as %?. Qed.
Next Obligation. intros. iIntros "H". by iApply (own_update with "H"). Qed.
Next Obligation. intros. by apply own_alloc_strong. Qed.
Next Obligation. intros. apply and_own_discrete_ucmra. Qed.
Next Obligation. intros. apply point_prop_own. Qed.
Global Existing Instance inG_gmb_astore.
