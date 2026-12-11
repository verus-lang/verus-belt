From T Require Import Lstate_test.
From iris.prelude Require Import prelude.
From lrust.lang Require Import minirust.
From lrust.util Require Import basic fancy_lists.

(** The mask depends only on the variables of a reservation of the refinement. *)
Lemma prfn_bmask_dep {𝔄} (r: prfn 𝔄) n ζl : prfn_rsv r ζl → (λ π, prfn_bmask r n π) ./ ζl.
Proof.
  move: 𝔄 r n. fix FIX 1. intros 𝔄 r n Hr π π' Hπ.
  have Hl : ∀ X (lr: place_rfn X) n, place_rfn_rsv lr ζl →
      place_rfn_bmask lr n π = place_rfn_bmask lr n π'.
  { intros X [?|???] n' Hlr; [done|]. destruct Hlr as [_ Hfb]. by rewrite /= (Hfb π π' Hπ). }
  destruct 𝔄; destruct r as [lr|rr]; try (apply Hl; by rewrite -prfn_rsv_inl); simpl; try done.
  - (* gstruct *) f_equal. f_equal. f_equal. rewrite prfn_rsv_struct in Hr.
    induction l as [|X Xl IH]; [done|]. destruct rr as [r rs], Hr as [Hr Hrs]. simpl.
    f_equal; [by apply (FIX _ r _ Hr)|by apply IH].
  - (* enum *) generalize (enum_offs e l). induction l as [|X Xl IH]; [by destruct rr|].
    intros offs. destruct rr as [r|rs]; simpl in Hr |- *.
    + by rewrite (FIX _ r _ Hr π π' Hπ).
    + by apply IH.
  - (* slice *) f_equal. apply imap_ext=> j e Hj. f_equal. apply (FIX _ e _); [|done].
    by apply (Forall_lookup_1 _ _ _ _ Hr Hj).
  - (* union *) destruct rr as [rc s]. simpl in Hr |- *. generalize (union_offs u l).
    induction l as [|X Xl IH]; [by destruct s|]. intros offs. destruct s as [r|s]; simpl in Hr |- *.
    + by rewrite (FIX _ r _ Hr π π' Hπ).
    + by apply IH.
Qed.
