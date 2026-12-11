From iris.proofmode Require Import proofmode.
From lrust.typing Require Export lifetime.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
From guarding.lib Require Export counting.
Set Default Proof Using "Type".

(** * Counting permissions for the elements of the local lifetime context

    Every element [κ ⊑ₗ{n} κs] of a local lifetime context (see [lft_contexts.v]) holds the
    counter [open_count (κ, κs) n] of one global storage protocol ([guarding/lib/counting.v])
    keyed by the element [(κ, κs)]. The element's lifetime token, [lcnt_R (κ, κs)], is
    deposited in the protocol. Each of the [n] outstanding open tokens [open_tok (κ, κs)]
    guards it, so a token keeps [κ] alive across instructions, and the counter guards it
    too, so the context keeps every element alive. An element can only be ended
    ([open_count_withdraw]) when its count is 0.

    The persistent part of the protocol is the context proposition [lcnt_ctx]. The typing
    judgments assume it as a separate premise [lcnt_ctx -∗], right after [llft_ctx -∗]. *)

(** The key of an element: the lifetime and its parents. *)
Definition lkey : Type := lft * list lft.

Definition NllftC := NllftG .@ "count".

Class lcntGS Σ := LcntGS {
  #[global] lcnt_logicG :: counting_logicG lkey Σ;
  lcnt_name : gname
}.
Notation lcntGpreS Σ := (counting_logicG lkey Σ).
Definition lcntΣ : gFunctors := counting_logicΣ lkey.

(** The deposited contents of an element: its own atom, below its parents. *)
Definition lcnt_R `{!invGS Σ, !llft_logicGS Σ} (x: lkey) : iProp Σ :=
  ∃ κ0, ⌜x.1 = lft_intersect_list x.2 ⊓ κ0⌝ ∗ @[κ0] ∗ ⌜κ0 ≠ ∅⌝.

Section lft_count.
  Context `{!invGS Σ, !llft_logicGS Σ, !lcntGS Σ}.
  Implicit Type (κ: lft) (x: lkey).

  Definition lcnt_ctx : iProp Σ :=
    ⌜lcnt_name ∈ (↑NllftC: coPset)⌝ ∗ cnt_sto lcnt_name lcnt_R.
  Definition open_count x (n: nat) : iProp Σ := cnt_counter lcnt_name x n.
  Definition open_tok x : iProp Σ := cnt_ref lcnt_name x.
  Definition open_toks (xl: list lkey) : iProp Σ := [∗ list] x ∈ xl, open_tok x.

  (** An open: tokens that keep [κ] alive. *)
  Definition lft_open κ (xl: list lkey) : iProp Σ :=
    open_toks xl ∗ □ (open_toks xl &&{↑NllftG}&&> @[κ]).

  Global Instance lcnt_R_timeless x : Timeless (lcnt_R x).
  Proof. apply _. Qed.
  Global Instance lcnt_ctx_persistent : Persistent lcnt_ctx.
  Proof. apply _. Qed.
  Global Instance open_count_timeless x n : Timeless (open_count x n).
  Proof. apply _. Qed.
  Global Instance open_tok_timeless x : Timeless (open_tok x).
  Proof. apply _. Qed.
  Global Instance open_toks_timeless xl : Timeless (open_toks xl).
  Proof. apply _. Qed.

  Lemma open_toks_app xl xl' : open_toks (xl ++ xl') ⊣⊢ open_toks xl ∗ open_toks xl'.
  Proof. apply big_sepL_app. Qed.

  (** Issuing and returning a token. *)
  Lemma open_count_issue x n : open_count x n ⊣⊢ open_count x (S n) ∗ open_tok x.
  Proof. apply cnt_issue. Qed.

  Lemma open_count_deposit x E : ↑NllftC ⊆ E → lcnt_ctx -∗ lcnt_R x ={E}=∗ open_count x 0.
  Proof.
    iIntros (?) "[% #S] R". iApply fupd_mask_mono; [|iApply (cnt_deposit with "S R")].
    set_solver.
  Qed.

  Lemma open_count_withdraw x E : ↑NllftC ⊆ E → lcnt_ctx -∗ open_count x 0 ={E}=∗ ▷ lcnt_R x.
  Proof.
    iIntros (?) "[% #S] C". iApply fupd_mask_mono; [|iApply (cnt_withdraw with "S C")].
    set_solver.
  Qed.

  Lemma open_tok_guard x : lcnt_ctx -∗ open_tok x &&{↑NllftG}&&> lcnt_R x.
  Proof.
    iIntros "[% #S]". iApply guards_remove_later_rhs.
    iApply guards_weaken_mask; [|iApply (cnt_ref_guard with "S")].
    have ?: ↑NllftC ⊆@{coPset} ↑NllftG by solve_ndisj. set_solver.
  Qed.

  Lemma open_count_guard x n : lcnt_ctx -∗ open_count x n &&{↑NllftG}&&> lcnt_R x.
  Proof.
    iIntros "[% #S]". iApply guards_remove_later_rhs.
    iApply guards_weaken_mask; [|iApply (cnt_counter_guard with "S")].
    have ?: ↑NllftC ⊆@{coPset} ↑NllftG by solve_ndisj. set_solver.
  Qed.

  (** The deposited contents guard the element's lifetime, given that its parents are alive. *)
  Lemma lcnt_R_guard G x :
    (G &&{↑NllftG}&&> @[lft_intersect_list x.2]) -∗ (G &&{↑NllftG}&&> lcnt_R x) -∗
    G &&{↑NllftG}&&> @[x.1].
  Proof.
    iIntros "#Par #R". iApply (guards_and_point with "Par R"). { apply point_prop_llft_alive. }
    iIntros "AB". rewrite /lcnt_R bi.and_exist_l. iDestruct "AB" as (κ0) "AB".
    iAssert ⌜x.1 = lft_intersect_list x.2 ⊓ κ0⌝%I with "[AB]" as %->.
    { iDestruct "AB" as "[_ [$ _]]". }
    rewrite llftl_tok_inter_and. iSplit.
    - iDestruct "AB" as "[$ _]".
    - iDestruct "AB" as "[_ (_ & $ & _)]".
  Qed.

  (** The key lemma of opened places: an open of [κo] cannot coexist with the death of a
      lifetime that includes [κo]. *)
  Lemma lft_open_dead κo xl κ E :
    ↑NllftG ⊆ E → lft_open κo xl -∗ κo ⊑ κ -∗ [†κ] ={E}=∗ False.
  Proof.
    iIntros (?) "[G #Gk] #Incl #Dead".
    iDestruct (guards_transitive with "Gk Incl") as "G2".
    leaf_open "G2" with "G" as "[Alive _]"; [done|].
    iExFalso. iApply (llftl_not_own_end with "Alive Dead").
  Qed.

End lft_count.

Global Typeclasses Opaque lcnt_ctx open_count open_tok.

(** Allocation of the protocol, at adequacy. *)
Lemma lcnt_alloc `{!invGS Σ, !llft_logicGS Σ, !lcntGpreS Σ} E :
  ⊢ |={E}=> ∃ _: lcntGS Σ, lcnt_ctx.
Proof.
  iMod (cnt_alloc lcnt_R E NllftC) as (γ) "[% S]".
  iModIntro. iExists (LcntGS _ _ γ). rewrite /lcnt_ctx /=. by iFrame.
Qed.
