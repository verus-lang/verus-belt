From T Require Import Lstate_test.
From iris.prelude Require Import prelude.
From lrust.lang Require Import minirust.

Lemma lookup_bover mk bs j :
  bover mk bs !! j = (λ b, default b (mjoin (mk !! j))) <$> bs !! j.
Proof. by rewrite /bover list_lookup_imap. Qed.

(** The overlay of an inserted mask is the insertion of the overlay of its slice. *)
Lemma bover_inserts o mk acc fb :
  length fb ≤ length acc →
  bover (list_inserts o mk acc) fb =
    list_inserts o (bover mk (list_slice o (length mk) fb)) (bover acc fb).
Proof.
  intros Hl. apply list_eq=> j. rewrite lookup_bover.
  destruct (fb !! j) as [b|] eqn:Hb; simpl; last first.
  { symmetry. apply lookup_ge_None_2. rewrite length_inserts length_bover.
    by apply lookup_ge_None_1. }
  have Hj := lookup_lt_Some _ _ _ Hb.
  destruct (decide (o ≤ j < o + length mk)) as [Hin|Hout].
  - rewrite list_lookup_inserts; [|lia|lia].
    rewrite list_lookup_inserts;
      [|rewrite length_bover /list_slice length_take length_drop; lia|by rewrite length_bover].
    rewrite lookup_bover /list_slice lookup_take; [|lia]. rewrite lookup_drop.
    replace (o + (j - o)) with j by lia. by rewrite Hb.
  - destruct (decide (j < o)).
    + rewrite list_lookup_inserts_lt // list_lookup_inserts_lt //. by rewrite lookup_bover Hb.
    + rewrite list_lookup_inserts_ge; [|lia]. rewrite list_lookup_inserts_ge;
        [|rewrite length_bover /list_slice length_take; lia].
      by rewrite lookup_bover Hb.
Qed.

Lemma length_list_slice {A} o n (l: list A) : length (list_slice o n l) = min n (length l - o).
Proof. rewrite /list_slice length_take length_drop. lia. Qed.

(** The overlay of a filled mask is the fill of the overlays of the slices. *)
Lemma bover_fill_fields (ins: list (nat * list (option fbyte))) base fb :
  length fb ≤ length base →
  bover (fill_fields ins base) fb =
    fill_fields ((λ e, (e.1, bover e.2 (list_slice e.1 (length e.2) fb))) <$> ins) (bover base fb).
Proof.
  intros Hl. induction ins as [|[o mk] ins IH]; [done|]. simpl.
  rewrite bover_inserts; [by rewrite IH|by rewrite length_fill_fields].
Qed.
