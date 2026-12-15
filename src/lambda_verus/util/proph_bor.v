(** * Prophetic borrows.

  This library packages a full borrow (from the leaf lifetime logic) together with the
  value-observer/prophecy-controller ghost state of [uniq_cmra.v] into a standalone
  _generalized prophetic borrow_ abstraction: a borrow, at lifetime [κ], of a payload
  [P x wπ] at a current value [x] and a controller prophecy [wπ]; when the borrow is
  frozen (resolved), the prophecy variable [ξ] gets resolved to the controller prophecy.
  It is split into a timeless ghost resource ([proph_bor_tok], with an arbitrary index
  name) and a persistent part ([proph_idx_bor_gen]). The values range over
  [pv_val ξ = ~~ (`ξ.(pv_ty))].

  The prophecy variable is constrained ([pc_cstr] of [uniq_cmra.v]: its final value has the
  metadata of the current value). So every change of the controller (the closers below) needs
  [pc_upd]: the metadata of the value is kept, and the new controller prophecy satisfies the
  constraint if the old one does; every pre-resolution needs the constraint at the value it
  resolves to.

  All definitions are opaque; clients manipulate them only through the lemmas proved here,
  which completely abstract away the underlying [.VO]/[.PC] resources. *)

From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Import fancy_updates.
From lrust.prophecy Require Import syn_type prophecy.
From lrust.lifetime Require Import lifetime_full.
From lrust.util Require Import basic update.
From lrust.typing Require Import uniq_cmra.
From guarding Require Import guard tactics.
From guarding.lib Require Import fractional.
Set Default Proof Using "Type".

(** The type of values of a prophecy variable. *)
Notation pv_val ξ := (~~ (proj1_sig (pv_ty ξ))) (only parsing).
(** The type of prophecies of a prophecy variable. *)
Notation pv_proph ξ := (proph (proj1_sig (pv_ty ξ))) (only parsing).

Section proph_bor.
Context `{!invGS Σ, !prophG Σ, !uniqG Σ, !llft_logicGS Σ, !frac_logicG Σ}.
Implicit Types (ξ ζ: proph_var) (κ: lft).

(** A "loan": an unborrowed prophecy cell, as created by [proph_loan_intro]. *)
Definition proph_loan ξ (x: pv_val ξ) : iProp Σ :=
  ∃ wπ, .VO[ξ] x ∗ .PC[ξ] x wπ.

(** The timeless part of a generalized prophetic borrow (see below). *)
Definition proph_bor_tok ξ (x: pv_val ξ) (idx: Idx) : iProp Σ :=
  .VO[ξ] x ∗ idx_bor_tok idx.

(** The timeless part of a reserved generalized prophetic borrow: as
    [proph_bor_tok], but the prophecy variable is reserved for [ζl]. *)
Definition proph_bor_tok_rsv ξ (x: pv_val ξ) (idx: Idx) (ζl: list proph_var) : iProp Σ :=
  .VOR[ξ;ζl] x ∗ idx_bor_tok idx.

Global Instance proph_bor_tok_timeless ξ x idx : Timeless (proph_bor_tok ξ x idx) := _.

(** Borrow against the loan's prophecy token. *)
Lemma proph_loan_tok ξ x :
  proph_loan ξ x -∗ 1:[ξ] ∗ (1:[ξ] -∗ proph_loan ξ x).
Proof.
  iIntros "(%wπ & Vo & Pc)".
  iDestruct (uniq_proph_tok with "Vo Pc") as "(Vo & $ & Pc)".
  iIntros "tok". iExists wπ. iFrame "Vo". by iApply "Pc".
Qed.

(** A loan knows the constraint of its variable. *)
Lemma proph_loan_constr ξ x :
  proph_loan ξ x -∗ proph_loan ξ x ∗ proph_constr ξ (pc_cstr x).
Proof.
  iIntros "(%wπ & Vo & Pc)". iDestruct (proph_ctrl_cstr with "Pc") as "(Pc & $ & _)". iFrame.
Qed.

(** ** Generalized prophetic borrows

    The controller's prophecy [wπ] is arbitrary, and the payload [P x wπ] may
    constrain it. This is used by the place types of [typing/ltype.v], whose
    current state may contain blocked components (which do not have a
    current value): there, [wπ] is the denotation of a place refinement. *)

Local Definition pbor_body_gen ξ (P: pv_val ξ → pv_proph ξ → iProp Σ) : iProp Σ :=
  ∃ x' wπ', .PC[ξ] x' wπ' ∗ P x' wπ'.

(** The persistent part of a generalized indexed prophetic borrow. *)
Definition proph_idx_bor_gen κ ξ (idx: Idx) (P: pv_val ξ → pv_proph ξ → iProp Σ) : iProp Σ :=
  &{κ, idx} (pbor_body_gen ξ P).

Global Instance proph_idx_bor_gen_persistent κ ξ idx P :
  Persistent (proph_idx_bor_gen κ ξ idx P) := _.

Lemma proph_idx_bor_gen_shorten κ κ' ξ idx (P Q: pv_val ξ → pv_proph ξ → iProp Σ) :
  κ' ⊑ κ -∗ ▷ □ (∀ x wπ, P x wπ ↔ Q x wπ) -∗
  proph_idx_bor_gen κ ξ idx P -∗ proph_idx_bor_gen κ' ξ idx Q.
Proof.
  iIntros "#InLft #Iff Bor". rewrite /proph_idx_bor_gen.
  iApply (llftl_idx_shorten with "InLft").
  iApply llftl_idx_bor_iff; [|done]. iIntros "!> !>".
  iSplit; iDestruct 1 as (x' wπ') "(Pc & p)"; iExists x', wπ'; iFrame; by iApply "Iff".
Qed.

(** Create a generalized prophetic borrow from a loan, choosing the initial
    controller prophecy [wπ]. After [κ] ends, we recover the contents with
    the controller weakened to an equalizer. *)
Lemma proph_loan_borrow_gen E κ ξ x wπ (P: pv_val ξ → pv_proph ξ → iProp Σ) :
  ↑Nllft ⊆ E →
  llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ ⟨π, pc_cstr x (wπ π)⟩ -∗ proph_loan ξ x -∗ ▷ P x wπ
  ={E}=∗ ∃ idx,
    proph_bor_tok ξ x idx ∗ proph_idx_bor_gen κ ξ idx P ∗
    ([†κ] ={↑Nllft}=∗ ▷ ∃ x' wπ', ((.$ ξ) :== wπ') ∗ P x' wπ').
Proof.
  iIntros (?) "#LFT #PROPH #UNIQ Ow (%wπ0 & Vo & Pc) P".
  iMod (uniq_update ξ x wπ with "UNIQ [Ow] Vo Pc") as "[Vo Pc]"; [|by iApply pc_upd_obs|].
  { pose proof (nclose_subseteq Nllft 0). solve_ndisj. }
  iMod (llftl_borrow E κ (pbor_body_gen ξ P) with "LFT [Pc P]") as "[Bor Back]"; [done| |].
  { iNext. iExists x, wπ. iFrame. }
  iDestruct (llftl_bor_idx with "Bor") as (idx) "[Bor Tok]".
  iModIntro. iExists idx. iFrame. iIntros "†κ".
  iMod ("Back" with "†κ") as "Body". iModIntro. iNext.
  iDestruct "Body" as (x' wπ') "[Pc P]". iExists x', wπ'. iFrame.
  iApply (proph_ctrl_eqz with "PROPH Pc").
Qed.

(** Open a reserved generalized prophetic borrow, closing it with a new payload; the
    reservation is kept. *)
Lemma proph_idx_bor_gen_rsv_acc E κ ξ x idx ζl (P: pv_val ξ → pv_proph ξ → iProp Σ) G :
  Timeless G → ↑Nllft ⊆ E →
  llft_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[κ]) -∗
  proph_bor_tok_rsv ξ x idx ζl -∗ proph_idx_bor_gen κ ξ idx P -∗ G ={E}=∗ ∃ wπ,
    ▷ P x wπ ∗
    (∀ x1 wπ1 (Q: pv_val ξ → pv_proph ξ → iProp Σ), pc_upd x wπ x1 wπ1 -∗
       ▷ (∀ x2 wπ2, ▷ Q x2 wπ2 ={↑NllftUsr ∪ ↑NllftUsr2}=∗ ▷ P x2 wπ2) -∗ ▷ Q x1 wπ1
       ={↑Nllft}=∗ ∃ idx', proph_bor_tok_rsv ξ x1 idx' ζl ∗ proph_idx_bor_gen κ ξ idx' Q ∗ G).
Proof.
  iIntros (??) "#LFT #UNIQ #Gk [Vo Tok] #Bor G".
  iDestruct (llftl_bor_idx_to_full with "Bor Tok") as "Bor'".
  iMod (llftl_bor_acc_guarded with "LFT Bor' Gk G") as "[Body Back]"; [done|].
  iMod (bi.later_exist_except_0 with "Body") as (x') "Body".
  iMod (bi.later_exist_except_0 with "Body") as (wπ') "[Pc P]".
  iMod (uniq_rsv_strip_later with "Vo Pc") as "(<- & Vo & Pc)".
  iModIntro. iExists wπ'. iFrame "P".
  iIntros (x1 wπ1 Q) "Up VS Q".
  iMod (uniq_rsv_update ξ ζl x1 wπ1 with "UNIQ Up Vo Pc") as "[Vo Pc]".
  { pose proof (nclose_subseteq Nllft 0). solve_ndisj. }
  iMod ("Back" $! (pbor_body_gen ξ Q) with "[VS Pc Q]") as "[Bor2 G]".
  { iSplitL "VS".
    - iNext. iIntros "Body".
      iMod (bi.later_exist_except_0 with "Body") as (x2) "Body".
      iMod (bi.later_exist_except_0 with "Body") as (wπ2) "[Pc Q]".
      iMod ("VS" with "Q") as "P". iModIntro. iNext. iExists x2, wπ2. iFrame.
    - iNext. iExists x1, wπ1. iFrame. }
  iDestruct (llftl_bor_idx with "Bor2") as (idx') "[IBor Tok]".
  iModIntro. iExists idx'. iFrame "∗#".
Qed.

(** Take the prophecy token of the variable of an (unreserved) generalized prophetic
    borrow out of the borrow, giving it back later. *)
Lemma proph_idx_bor_gen_tok_acc E κ ξ x idx (P: pv_val ξ → pv_proph ξ → iProp Σ) G :
  Timeless G → ↑Nllft ⊆ E →
  llft_ctx -∗ (G &&{↑NllftG}&&> @[κ]) -∗
  proph_bor_tok ξ x idx -∗ proph_idx_bor_gen κ ξ idx P -∗ G ={E}=∗
    1:[ξ] ∗ (1:[ξ] ={E}=∗ proph_bor_tok ξ x idx ∗ G).
Proof.
  iIntros (??) "#LFT #Gk [Vo Tok] #Bor G".
  iMod (llftl_bor_idx_acc_guarded with "LFT Bor Tok Gk G") as "[Body Back]"; [done|].
  iMod (bi.later_exist_except_0 with "Body") as (x') "Body".
  iMod (bi.later_exist_except_0 with "Body") as (wπ') "[Pc P]".
  iMod (uniq_strip_later with "Vo Pc") as "(<- & Vo & Pc)".
  iDestruct (uniq_proph_tok with "Vo Pc") as "(Vo & $ & ToPc)".
  iIntros "!> tok". iDestruct ("ToPc" with "tok") as "Pc".
  iMod (fupd_mask_subseteq (↑Nllft)) as "Upd"; [done|].
  iMod ("Back" with "[Pc P]") as "[Tok G]". { iNext. iExists x, wπ'. iFrame. }
  iMod "Upd" as "_". iModIntro. iFrame.
Qed.

(** Open an (unreserved) generalized prophetic borrow with a lifetime guard, closing it
    with a possibly different payload (as [proph_idx_bor_gen_acc_rebody_guarded]) and
    reserving its prophecy variable for [ζl]; the tokens for [ζl] are needed when
    closing, and are handed to a view shift that produces the new contents. *)
Lemma proph_idx_bor_gen_acc_rebody_rsv E κ ξ x idx (P Q: pv_val ξ → pv_proph ξ → iProp Σ) G :
  Timeless G → ↑Nllft ∪ ↑prophN ⊆ E →
  llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[κ]) -∗
  proph_bor_tok ξ x idx -∗ proph_idx_bor_gen κ ξ idx P -∗ G ={E}=∗ ∃ wπ,
    ▷ P x wπ ∗
    (∀ x1 wπ1 ζl q (R: iProp Σ), pc_upd x wπ x1 wπ1 -∗
       ▷ (∀ x2 wπ2, ▷ Q x2 wπ2 ={↑NllftUsr ∪ ↑NllftUsr2}=∗ ▷ P x2 wπ2) -∗
       q:+[ζl] -∗ (q:+[ζl] ={E}=∗ ▷ Q x1 wπ1 ∗ R) ={E}=∗
       ∃ idx', proph_bor_tok_rsv ξ x1 idx' ζl ∗ proph_idx_bor_gen κ ξ idx' Q ∗ G ∗ R).
Proof.
  iIntros (??) "#LFT #PROPH #UNIQ #Gk [Vo Tok] #IBor G".
  iDestruct (llftl_bor_idx_to_full with "IBor Tok") as "Bor".
  iMod (llftl_bor_acc_guarded with "LFT Bor Gk G") as "[Body Back]"; [solve_ndisj|].
  iMod (bi.later_exist_except_0 with "Body") as (x') "Body".
  iMod (bi.later_exist_except_0 with "Body") as (wπ) "[Pc P]".
  iMod (uniq_strip_later with "Vo Pc") as "(<- & Vo & Pc)".
  iModIntro. iExists wπ. iFrame "P".
  iIntros (x1 wπ1 ζl q R) "Up W ζl VS".
  iMod (uniq_reserve with "UNIQ PROPH Vo Pc ζl") as "(Vo & Pc & ζl)"; [solve_ndisj|].
  iMod (uniq_rsv_update ξ ζl x1 wπ1 with "UNIQ Up Vo Pc") as "[Vo Pc]".
  { pose proof (nclose_subseteq Nllft 0). solve_ndisj. }
  iMod ("VS" with "ζl") as "[Q $]".
  iAssert (▷ (▷ pbor_body_gen ξ Q ={↑NllftUsr ∪ ↑NllftUsr2}=∗ ▷ pbor_body_gen ξ P))%I
    with "[W]" as "VS'".
  { iNext. iIntros "Body".
    iMod (bi.later_exist_except_0 with "Body") as (x2) "Body".
    iMod (bi.later_exist_except_0 with "Body") as (wπ2) "(Pc2 & Q)".
    iMod ("W" $! x2 wπ2 with "Q") as "P".
    iModIntro. iNext. iExists x2, wπ2. iFrame. }
  iMod (fupd_mask_subseteq (↑Nllft)) as "Upd"; [solve_ndisj|].
  iMod ("Back" $! (pbor_body_gen ξ Q) with "[VS' Pc Q]") as "[Bor G]".
  { iFrame "VS'". iNext. iExists x1, wπ1. iFrame. }
  iMod "Upd" as "_".
  iDestruct (llftl_bor_idx with "Bor") as (idx') "[IBor' Tok']".
  iModIntro. iExists idx'. iFrame.
Qed.

(** Give up a reservation of a generalized prophetic borrow. *)
Lemma proph_idx_bor_gen_unreserve E κ ξ x idx ζl (P: pv_val ξ → pv_proph ξ → iProp Σ) G :
  Timeless G → ↑Nllft ∪ ↑prophN ⊆ E →
  llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[κ]) -∗
  G -∗ proph_bor_tok_rsv ξ x idx ζl -∗ proph_idx_bor_gen κ ξ idx P ={E}=∗
    proph_bor_tok ξ x idx ∗ G.
Proof.
  iIntros (??) "#LFT #PROPH #UNIQ #Gk G (Vo & Tok) #Bor".
  iMod (llftl_bor_idx_acc_guarded with "LFT Bor Tok Gk G") as "[Body Back]"; [solve_ndisj|].
  iMod (bi.later_exist_except_0 with "Body") as (x') "Body".
  iMod (bi.later_exist_except_0 with "Body") as (wπ') "[Pc P]".
  iMod (uniq_rsv_strip_later with "Vo Pc") as "(<- & Vo & Pc)".
  iMod (uniq_unreserve with "UNIQ PROPH Vo Pc") as "(Vo & Pc)"; [solve_ndisj|].
  iMod (fupd_mask_subseteq (↑Nllft)) as "Upd"; [solve_ndisj|].
  iMod ("Back" with "[Pc P]") as "[Tok $]". { iNext. iExists x, wπ'. iFrame. }
  iMod "Upd" as "_". iModIntro. iFrame.
Qed.

(** Reserve the prophecy variable of a generalized prophetic borrow for [ζl]
    (whose tokens are needed now, and returned). *)
Lemma proph_idx_bor_gen_reserve E κ ξ x idx ζl q (P: pv_val ξ → pv_proph ξ → iProp Σ) G :
  Timeless G → ↑Nllft ∪ ↑prophN ⊆ E →
  llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[κ]) -∗
  G -∗ q:+[ζl] -∗ proph_bor_tok ξ x idx -∗ proph_idx_bor_gen κ ξ idx P ={E}=∗
    proph_bor_tok_rsv ξ x idx ζl ∗ q:+[ζl] ∗ G.
Proof.
  iIntros (??) "#LFT #PROPH #UNIQ #Gk G ζl (Vo & Tok) #Bor".
  iMod (llftl_bor_idx_acc_guarded with "LFT Bor Tok Gk G") as "[Body Back]"; [solve_ndisj|].
  iMod (bi.later_exist_except_0 with "Body") as (x') "Body".
  iMod (bi.later_exist_except_0 with "Body") as (wπ') "[Pc P]".
  iMod (uniq_strip_later with "Vo Pc") as "(<- & Vo & Pc)".
  iMod (uniq_reserve with "UNIQ PROPH Vo Pc ζl") as "(Vo & Pc & $)"; [solve_ndisj|].
  iMod (fupd_mask_subseteq (↑Nllft)) as "Upd"; [solve_ndisj|].
  iMod ("Back" with "[Pc P]") as "[Tok $]". { iNext. iExists x, wπ'. iFrame. }
  iMod "Upd" as "_". iModIntro. iFrame.
Qed.

(** Open a reserved generalized prophetic borrow, closing it with a possibly different
    payload (as [proph_idx_bor_gen_rsv_acc]) and extending the reservation by [ζl'] (as
    [proph_idx_bor_gen_rsv_acc_ext]); the tokens for [ζl'] are needed when closing, and
    are handed to a view shift that produces the new contents, together with the new
    controller prophecy (the byte state of new contents is only known once they are
    produced). *)
Lemma proph_idx_bor_gen_rsv_acc_rebody_ext E κ ξ x idx ζl
    (P: pv_val ξ → pv_proph ξ → iProp Σ) G :
  Timeless G → ↑Nllft ∪ ↑prophN ⊆ E →
  llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[κ]) -∗
  proph_bor_tok_rsv ξ x idx ζl -∗ proph_idx_bor_gen κ ξ idx P -∗ G ={E}=∗ ∃ wπ,
    ▷ P x wπ ∗
    (∀ x1 ζl' q (Q: pv_val ξ → pv_proph ξ → iProp Σ) (R: iProp Σ),
       ▷ (∀ x2 wπ2, ▷ Q x2 wπ2 ={↑NllftUsr ∪ ↑NllftUsr2}=∗ ▷ P x2 wπ2) -∗
       q:+[ζl'] -∗ (q:+[ζl'] ={E}=∗ ∃ wπ1, pc_upd x wπ x1 wπ1 ∗ ▷ Q x1 wπ1 ∗ R) ={E}=∗
       ∃ idx', proph_bor_tok_rsv ξ x1 idx' (ζl ++ ζl') ∗ proph_idx_bor_gen κ ξ idx' Q ∗ G ∗ R).
Proof.
  iIntros (??) "#LFT #PROPH #UNIQ #Gk [Vo Tok] #Bor G".
  iDestruct (llftl_bor_idx_to_full with "Bor Tok") as "Bor'".
  iMod (llftl_bor_acc_guarded with "LFT Bor' Gk G") as "[Body Back]"; [solve_ndisj|].
  iMod (bi.later_exist_except_0 with "Body") as (x') "Body".
  iMod (bi.later_exist_except_0 with "Body") as (wπ') "[Pc P]".
  iMod (uniq_rsv_strip_later with "Vo Pc") as "(<- & Vo & Pc)".
  iModIntro. iExists wπ'. iFrame "P".
  iIntros (x1 ζl' q Q R) "W ζl' VS".
  iMod (uniq_reserve_extend with "UNIQ PROPH Vo Pc ζl'") as "(Vo & Pc & ζl')"; [solve_ndisj|].
  iMod ("VS" with "ζl'") as (wπ1) "(Up & Q & $)".
  iMod (uniq_rsv_update ξ (ζl ++ ζl') x1 wπ1 with "UNIQ Up Vo Pc") as "[Vo Pc]".
  { pose proof (nclose_subseteq Nllft 0). solve_ndisj. }
  iAssert (▷ (▷ pbor_body_gen ξ Q ={↑NllftUsr ∪ ↑NllftUsr2}=∗ ▷ pbor_body_gen ξ P))%I
    with "[W]" as "VS'".
  { iNext. iIntros "Body".
    iMod (bi.later_exist_except_0 with "Body") as (x2) "Body".
    iMod (bi.later_exist_except_0 with "Body") as (wπ2) "(Pc2 & Q)".
    iMod ("W" $! x2 wπ2 with "Q") as "P".
    iModIntro. iNext. iExists x2, wπ2. iFrame. }
  iMod (fupd_mask_subseteq (↑Nllft)) as "Upd"; [solve_ndisj|].
  iMod ("Back" $! (pbor_body_gen ξ Q) with "[VS' Pc Q]") as "[Bor2 G]".
  { iFrame "VS'". iNext. iExists x1, wπ1. iFrame. }
  iMod "Upd" as "_".
  iDestruct (llftl_bor_idx with "Bor2") as (idx') "[IBor' Tok']".
  iModIntro. iExists idx'. iFrame.
Qed.

(** Non-expansiveness / properness of generalized prophetic borrows in the payload. *)

Local Lemma pbor_body_gen_proper ξ (P Q: pv_val ξ → pv_proph ξ → iProp Σ) :
  (∀ x wπ, P x wπ ⊣⊢ Q x wπ) → pbor_body_gen ξ P ⊣⊢ pbor_body_gen ξ Q.
Proof. intros HPQ. rewrite /pbor_body_gen. by setoid_rewrite HPQ. Qed.

Local Lemma pbor_body_gen_ne ξ (P Q: pv_val ξ → pv_proph ξ → iProp Σ) n :
  (∀ x wπ, P x wπ ≡{n}≡ Q x wπ) → pbor_body_gen ξ P ≡{n}≡ pbor_body_gen ξ Q.
Proof. intros HPQ. rewrite /pbor_body_gen. do 2 (f_equiv=> ?). f_equiv. apply HPQ. Qed.

Lemma proph_idx_bor_gen_proper κ ξ idx (P Q: pv_val ξ → pv_proph ξ → iProp Σ) :
  (∀ x wπ, P x wπ ⊣⊢ Q x wπ) → proph_idx_bor_gen κ ξ idx P ⊣⊢ proph_idx_bor_gen κ ξ idx Q.
Proof. intros HPQ. rewrite /proph_idx_bor_gen. f_equiv. by apply pbor_body_gen_proper. Qed.

Lemma proph_idx_bor_gen_ne κ ξ idx (P Q: pv_val ξ → pv_proph ξ → iProp Σ) n :
  (∀ x wπ, P x wπ ≡{n}≡ Q x wπ) → proph_idx_bor_gen κ ξ idx P ≡{n}≡ proph_idx_bor_gen κ ξ idx Q.
Proof. intros HPQ. rewrite /proph_idx_bor_gen. f_equiv. by apply pbor_body_gen_ne. Qed.

Lemma proph_idx_bor_gen_contractive κ ξ idx (P Q: pv_val ξ → pv_proph ξ → iProp Σ) n :
  (∀ x wπ, dist_later n (P x wπ) (Q x wπ)) →
  proph_idx_bor_gen κ ξ idx P ≡{n}≡ proph_idx_bor_gen κ ξ idx Q.
Proof.
  intros HPQ. rewrite /proph_idx_bor_gen. apply idx_bor_contractive.
  destruct n as [|n]. { split. lia. }
  apply dist_later_S. apply pbor_body_gen_ne => x wπ.
  have := HPQ x wπ. rewrite dist_later_S. done.
Qed.

(** Unfolding lemmas. Clients that build their own operations on generalized
    prophetic borrows directly on top of the lifetime logic and the observer/controller
    ghost state (the unique borrows of [typing/uniq_util.v], whose operations depend on
    the structure of their payloads) can use these. *)

Lemma proph_idx_bor_gen_unfold κ ξ idx (P: pv_val ξ → pv_proph ξ → iProp Σ) :
  proph_idx_bor_gen κ ξ idx P ⊣⊢ &{κ, idx} (∃ x' wπ', .PC[ξ] x' wπ' ∗ P x' wπ').
Proof. done. Qed.

Lemma proph_bor_tok_unfold ξ x idx : proph_bor_tok ξ x idx ⊣⊢ .VO[ξ] x ∗ idx_bor_tok idx.
Proof. done. Qed.

Lemma proph_bor_tok_rsv_unfold ξ x idx ζl :
  proph_bor_tok_rsv ξ x idx ζl ⊣⊢ .VOR[ξ;ζl] x ∗ idx_bor_tok idx.
Proof. done. Qed.

Lemma proph_loan_unfold ξ x : proph_loan ξ x ⊣⊢ ∃ wπ, .VO[ξ] x ∗ .PC[ξ] x wπ.
Proof. done. Qed.

(** As [proph_loan_borrow_gen], the lender getting the controller (instead of an
    equalizer). *)
Lemma proph_loan_borrow_gen_pc E κ ξ x wπ (P: pv_val ξ → pv_proph ξ → iProp Σ) :
  ↑Nllft ⊆ E →
  llft_ctx -∗ uniq_ctx -∗ ⟨π, pc_cstr x (wπ π)⟩ -∗ proph_loan ξ x -∗ ▷ P x wπ ={E}=∗ ∃ idx,
    proph_bor_tok ξ x idx ∗ proph_idx_bor_gen κ ξ idx P ∗
    ([†κ] ={↑Nllft}=∗ ▷ ∃ x' wπ', .PC[ξ] x' wπ' ∗ P x' wπ').
Proof.
  iIntros (?) "#LFT #UNIQ Ow (%wπ0 & Vo & Pc) P".
  iMod (uniq_update ξ x wπ with "UNIQ [Ow] Vo Pc") as "[Vo Pc]"; [|by iApply pc_upd_obs|].
  { pose proof (nclose_subseteq Nllft 0). solve_ndisj. }
  iMod (llftl_borrow E κ (pbor_body_gen ξ P) with "LFT [Pc P]") as "[Bor Back]"; [done| |].
  { iNext. iExists x, wπ. iFrame. }
  iDestruct (llftl_bor_idx with "Bor") as (idx) "[Bor Tok]".
  iModIntro. iExists idx. iFrame.
Qed.

(** Open a generalized prophetic borrow, closing it with the same payload and index;
    the value and the controller prophecy may change. *)
Lemma proph_idx_bor_gen_acc_idx E κ ξ x idx (P: pv_val ξ → pv_proph ξ → iProp Σ) G :
  Timeless G → ↑Nllft ⊆ E →
  llft_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[κ]) -∗
  proph_bor_tok ξ x idx -∗ proph_idx_bor_gen κ ξ idx P -∗ G ={E}=∗ ∃ wπ,
    ▷ P x wπ ∗ (∀ x1 wπ1, pc_upd x wπ x1 wπ1 -∗ ▷ P x1 wπ1 ={↑Nllft}=∗ proph_bor_tok ξ x1 idx ∗ G).
Proof.
  iIntros (??) "#LFT #UNIQ #Gk [Vo Tok] #Bor G".
  iMod (llftl_bor_idx_acc_guarded with "LFT Bor Tok Gk G") as "[Body Back]"; [done|].
  iMod (bi.later_exist_except_0 with "Body") as (x') "Body".
  iMod (bi.later_exist_except_0 with "Body") as (wπ') "[Pc P]".
  iMod (uniq_strip_later with "Vo Pc") as "(<- & Vo & Pc)".
  iModIntro. iExists wπ'. iFrame "P".
  iIntros (x1 wπ1) "Up P".
  iMod (uniq_update ξ x1 wπ1 with "UNIQ Up Vo Pc") as "[Vo Pc]".
  { pose proof (nclose_subseteq Nllft 0). solve_ndisj. }
  iMod ("Back" with "[Pc P]") as "[Tok G]". { iNext. iExists x1, wπ1. iFrame. }
  iModIntro. iFrame.
Qed.

(** As [proph_idx_bor_gen_acc_idx], closing with the same value and controller
    prophecy; this needs no [uniq_ctx]. *)
Lemma proph_idx_bor_gen_acc_idx_keep E κ ξ x idx (P: pv_val ξ → pv_proph ξ → iProp Σ) G :
  Timeless G → ↑Nllft ⊆ E →
  llft_ctx -∗ (G &&{↑NllftG}&&> @[κ]) -∗
  proph_bor_tok ξ x idx -∗ proph_idx_bor_gen κ ξ idx P -∗ G ={E}=∗ ∃ wπ,
    ▷ P x wπ ∗ (▷ P x wπ ={↑Nllft}=∗ proph_bor_tok ξ x idx ∗ G).
Proof.
  iIntros (??) "#LFT #Gk [Vo Tok] #Bor G".
  iMod (llftl_bor_idx_acc_guarded with "LFT Bor Tok Gk G") as "[Body Back]"; [done|].
  iMod (bi.later_exist_except_0 with "Body") as (x') "Body".
  iMod (bi.later_exist_except_0 with "Body") as (wπ') "[Pc P]".
  iMod (uniq_strip_later with "Vo Pc") as "(<- & Vo & Pc)".
  iModIntro. iExists wπ'. iFrame "P". iIntros "P".
  iMod ("Back" with "[Pc P]") as "[Tok G]". { iNext. iExists x, wπ'. iFrame. }
  iModIntro. iFrame.
Qed.

(** The constraint of the variable of a generalized prophetic borrow, at its current value
    [x], read off the controller in the borrow (which is closed again unchanged). *)
Lemma proph_idx_bor_gen_constr E κ ξ x idx (P: pv_val ξ → pv_proph ξ → iProp Σ) G :
  Timeless G → ↑Nllft ⊆ E →
  llft_ctx -∗ (G &&{↑NllftG}&&> @[κ]) -∗
  proph_bor_tok ξ x idx -∗ proph_idx_bor_gen κ ξ idx P -∗ G ={E}=∗
    proph_bor_tok ξ x idx ∗ G ∗ proph_constr ξ (pc_cstr x).
Proof.
  iIntros (??) "#LFT #Gk [Vo Tok] #Bor G".
  iMod (llftl_bor_idx_acc_guarded with "LFT Bor Tok Gk G") as "[Body Back]"; [done|].
  iMod (bi.later_exist_except_0 with "Body") as (x') "Body".
  iMod (bi.later_exist_except_0 with "Body") as (wπ') "[Pc P]".
  iMod (uniq_strip_later with "Vo Pc") as "(<- & Vo & Pc)".
  iDestruct (proph_ctrl_cstr with "Pc") as "(Pc & #C & _)".
  iMod (fupd_mask_subseteq (↑Nllft)) as "Cl"; [done|].
  iMod ("Back" with "[Pc P]") as "[Tok G]". { iNext. iExists x, wπ'. iFrame. }
  iMod "Cl" as "_". iModIntro. iFrame "∗#".
Qed.

(** Open a generalized prophetic borrow with a lifetime token, closing it with a
    possibly different payload (resulting in a fresh index). The new payload has to be
    shifted back into the old one once the lifetime has ended. *)
Lemma proph_idx_bor_gen_acc_rebody E κ ξ x idx (P Q: pv_val ξ → pv_proph ξ → iProp Σ) :
  ↑Nllft ⊆ E →
  llft_ctx -∗ uniq_ctx -∗ @[κ] -∗
  proph_bor_tok ξ x idx -∗ proph_idx_bor_gen κ ξ idx P ={E}=∗ ▷ ◇ (∃ wπ,
    P x wπ ∗
    (∀ x1 wπ1, pc_upd x wπ x1 wπ1 -∗ ▷ Q x1 wπ1 -∗
       ▷ (∀ x2 wπ2, ▷ Q x2 wπ2 ∗ [†κ] ={↑NllftUsr ∪ ↑NllftUsr2}=∗ ▷ P x2 wπ2)
       ={↑Nllft}=∗
       ∃ idx', proph_bor_tok ξ x1 idx' ∗ proph_idx_bor_gen κ ξ idx' Q ∗ @[κ])).
Proof.
  iIntros (?) "#LFT #UNIQ κ [Vo Tok] #IBor".
  iDestruct (llftl_bor_idx_to_full with "IBor Tok") as "Bor".
  iMod (llftl_bor_acc with "LFT Bor κ") as "[Body Back]"; [done|].
  iModIntro. iNext.
  iDestruct "Body" as (x' wπ) "(Pc & P)".
  iMod (uniq_strip_later with "Vo Pc") as "(<- & Vo & Pc)".
  iModIntro. iExists wπ. iFrame "P".
  iIntros (x1 wπ1) "Up Q W".
  iMod (uniq_update ξ x1 wπ1 with "UNIQ Up Vo Pc") as "[Vo Pc]".
  { pose proof (nclose_subseteq Nllft 0). solve_ndisj. }
  iAssert (▷ (▷ pbor_body_gen ξ Q ∗ [†κ] ={↑NllftUsr ∪ ↑NllftUsr2}=∗ ▷ pbor_body_gen ξ P))%I
    with "[W]" as "VS".
  { iNext. iIntros "[Body †κ]".
    iMod (bi.later_exist_except_0 with "Body") as (x2) "Body".
    iMod (bi.later_exist_except_0 with "Body") as (wπ2) "(Pc2 & Q)".
    iMod ("W" $! x2 wπ2 with "[$Q $†κ]") as "P".
    iModIntro. iNext. iExists x2, wπ2. iFrame. }
  iMod ("Back" $! (pbor_body_gen ξ Q) with "[VS Pc Q]") as "[Bor κ]".
  { iFrame "VS". iNext. iExists x1, wπ1. iFrame. }
  iDestruct (llftl_bor_idx with "Bor") as (idx') "[IBor' Tok']".
  iModIntro. iExists idx'. iFrame.
Qed.

(** As [proph_idx_bor_gen_acc_rebody], with a lifetime guard instead of the token; the
    closing view shift does not get [[†κ]]. *)
Lemma proph_idx_bor_gen_acc_rebody_guarded E κ ξ x idx (P Q: pv_val ξ → pv_proph ξ → iProp Σ) G :
  Timeless G → ↑Nllft ⊆ E →
  llft_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[κ]) -∗
  proph_bor_tok ξ x idx -∗ proph_idx_bor_gen κ ξ idx P -∗ G ={E}=∗ ∃ wπ,
    ▷ P x wπ ∗
    (∀ x1 wπ1, pc_upd x wπ x1 wπ1 -∗ ▷ Q x1 wπ1 -∗
       ▷ (∀ x2 wπ2, ▷ Q x2 wπ2 ={↑NllftUsr ∪ ↑NllftUsr2}=∗ ▷ P x2 wπ2)
       ={↑Nllft}=∗
       ∃ idx', proph_bor_tok ξ x1 idx' ∗ proph_idx_bor_gen κ ξ idx' Q ∗ G).
Proof.
  iIntros (??) "#LFT #UNIQ #Gk [Vo Tok] #IBor G".
  iDestruct (llftl_bor_idx_to_full with "IBor Tok") as "Bor".
  iMod (llftl_bor_acc_guarded with "LFT Bor Gk G") as "[Body Back]"; [done|].
  iMod (bi.later_exist_except_0 with "Body") as (x') "Body".
  iMod (bi.later_exist_except_0 with "Body") as (wπ) "[Pc P]".
  iMod (uniq_strip_later with "Vo Pc") as "(<- & Vo & Pc)".
  iModIntro. iExists wπ. iFrame "P".
  iIntros (x1 wπ1) "Up Q W".
  iMod (uniq_update ξ x1 wπ1 with "UNIQ Up Vo Pc") as "[Vo Pc]".
  { pose proof (nclose_subseteq Nllft 0). solve_ndisj. }
  iAssert (▷ (▷ pbor_body_gen ξ Q ={↑NllftUsr ∪ ↑NllftUsr2}=∗ ▷ pbor_body_gen ξ P))%I
    with "[W]" as "VS".
  { iNext. iIntros "Body".
    iMod (bi.later_exist_except_0 with "Body") as (x2) "Body".
    iMod (bi.later_exist_except_0 with "Body") as (wπ2) "(Pc2 & Q)".
    iMod ("W" $! x2 wπ2 with "Q") as "P".
    iModIntro. iNext. iExists x2, wπ2. iFrame. }
  iMod ("Back" $! (pbor_body_gen ξ Q) with "[VS Pc Q]") as "[Bor G]".
  { iFrame "VS". iNext. iExists x1, wπ1. iFrame. }
  iDestruct (llftl_bor_idx with "Bor") as (idx') "[IBor' Tok']".
  iModIntro. iExists idx'. iFrame.
Qed.

(** Replace a generalized prophetic borrow [ξ] by a fresh one [ζ] (of type [𝔅i], at a
    current value [y]), pre-resolving [ξ] to [fπ] of [ζ]. The old payload is transformed
    into the new one (with a guard for [κ]), at a current value [y] and a controller
    prophecy [wζ] for [ζ] chosen by the transformation, which also gives [R y] to the
    caller; [ζ] is allocated after the transformation (its constraint [pc_cstr y] is
    inhabited by [wζ]). Once [κ] has ended, the final contents of [ζ] (with its controller, at a value
    of the metadata of [y]) have to be shifted back into the old payload, at the controller
    prophecy [fπ] of [ζ] (the controller of [ξ] is left at the pre-resolved prophecy, see
    [uniq_preresolve]). *)
Lemma proph_idx_bor_gen_map E κ ξ x idx (P: pv_val ξ → pv_proph ξ → iProp Σ)
    (𝔅i: syn_typei) (Q: ~~ (`𝔅i) → proph (`𝔅i) → iProp Σ)
    (fπ: `𝔅i → proj1_sig (pv_ty ξ)) (R: ~~ (`𝔅i) → iProp Σ) G :
  Timeless G → ↑Nllft ∪ ↑prophN ⊆ E →
  llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[κ]) -∗
  (∀ G' wπ, ⌜Timeless G'⌝ -∗ (G' &&{↑NllftG}&&> @[κ]) -∗ G' -∗ ▷ P x wπ ={E}=∗
     G' ∗ ∃ y, R y ∗ ⌜∀ v, pc_cstr y v → pc_cstr x (fπ v)⌝ ∗ ∃ wζ, ⟨π, pc_cstr y (wζ π)⟩ ∗ ▷ Q y wζ ∗
     (∀ ζi y' wζ', ⌜cell_pmeta y' = cell_pmeta y⌝ -∗ ▷ .PC[PrVar 𝔅i ζi] y' wζ' -∗ ▷ Q y' wζ'
        ={↑NllftUsr ∪ ↑NllftUsr2}=∗
        ▷ ∃ x', ⌜cell_pmeta x' = cell_pmeta x⌝ ∗ P x' (λ π, fπ (π (PrVar 𝔅i ζi))))) -∗
  G -∗ proph_bor_tok ξ x idx -∗ proph_idx_bor_gen κ ξ idx P ={E}=∗ ∃ ζi y, R y ∗
    ⟨π, π ξ = fπ (π (PrVar 𝔅i ζi))⟩ ∗ proph_constr (PrVar 𝔅i ζi) (pc_cstr y) ∗
    (∃ idx', proph_bor_tok (PrVar 𝔅i ζi) y idx' ∗ proph_idx_bor_gen κ (PrVar 𝔅i ζi) idx' Q) ∗ G.
Proof using All.
  iIntros (Ti Hmask) "#LFT #PROPH #UNIQ #Gk Wand G [Vo Tok] #IBor".
  (* Half of [G] opens the borrow, the other half is for the transformation. *)
  iMod (frac_split_guard_in_half with "G Gk") as (γ) "[H1 [H2 [#Gh #Halfback]]]";
    [solve_ndisj|].
  iDestruct (llftl_bor_idx_to_full with "IBor Tok") as "Bor".
  iMod (llftl_bor_acc_guarded with "LFT Bor Gh H1") as "[Body Back]"; [solve_ndisj|].
  iMod (bi.later_exist_except_0 with "Body") as (x') "Body".
  iMod (bi.later_exist_except_0 with "Body") as (wπ) "(Pc & P)".
  iMod (uniq_strip_later with "Vo Pc") as "(<- & Vo & Pc)".
  iMod ("Wand" with "[%] Gh H2 P") as "(H2 & %y & Ry & %Hf & %wζ & #Owζ & Q & Back')"; [apply _|].
  (* The fresh variable [ζ], whose constraint is inhabited by [wζ]. *)
  iMod (proph_obs_sat with "PROPH Owζ") as %[π0 Hπ0]; [solve_ndisj|].
  destruct 𝔅i as [𝔅 i].
  iMod (uniq_intro (𝔄:=𝔅) y (λ _, wζ π0) with "PROPH UNIQ") as (ζi) "[ζVo ζPc]";
    [by intros|solve_ndisj|].
  rewrite (proof_irrel (prval_to_inh (𝔄:=𝔅) (λ _, wζ π0)) i).
  set ζ := PrVar (𝔅 ↾ i) ζi.
  iDestruct (proph_ctrl_cstr with "ζPc") as "(ζPc & #ζC & _)".
  iDestruct (proph_constr_obs with "ζC") as "#ζO".
  iDestruct (uniq_proph_tok with "ζVo ζPc") as "(ζVo & ζtok & ToζPc)".
  have Hdep: (λ π, fπ (π ζ)) ./ [ζ].
  { apply (proph_dep_constr fπ (λ π, π ζ)). apply proph_dep_one. }
  iMod (uniq_preresolve ξ [ζ] (λ π, fπ (π ζ)) 1%Qp with "UNIQ PROPH [] Vo Pc [ζtok]")
    as "(#Obs & ζtok & ToPc)"; [solve_ndisj|done|
      iApply (proph_obs_impl with "ζO")=> π; apply Hf|by rewrite big_sepL_singleton|].
  rewrite big_sepL_singleton.
  iDestruct ("ToζPc" with "ζtok") as "ζPc".
  iMod (uniq_update ζ y wζ with "UNIQ [] ζVo ζPc") as "[ζVo ζPc]";
    [|by iApply pc_upd_obs|].
  { pose proof (nclose_subseteq Nllft 0). solve_ndisj. }
  iMod (fupd_mask_subseteq (↑Nllft)) as "Upd"; [solve_ndisj|].
  iMod ("Back" $! (pbor_body_gen ζ Q) with "[Back' ToPc ζPc Q]") as "[Bor H1]".
  { iSplitR "ζPc Q"; [|iNext; iExists y, wζ; iFrame].
    iNext. iIntros "Body".
    iMod (bi.later_exist_except_0 with "Body") as (y') "Body".
    iMod (bi.later_exist_except_0 with "Body") as (wζ') "[ζPc' Q']".
    iMod "ζPc'". iDestruct (proph_ctrl_cstr_agree with "ζC ζPc'") as "(ζPc' & %Eq & _)".
    apply pc_cstr_inj in Eq.
    iMod ("Back'" with "[//] ζPc' Q'") as "P". iModIntro. iNext.
    iDestruct "P" as (x1 Hx1) "P". iExists x1, (λ π: proph_asn, fπ (π ζ)). iFrame "P".
    by iApply "ToPc". }
  iMod "Upd" as "_".
  iMod (fupd_mask_mono with "(Halfback H1 H2)") as "G"; [solve_ndisj|].
  iDestruct (llftl_bor_idx with "Bor") as (idx') "[IBor' Tok']".
  iModIntro. iExists ζi, y. iFrame "Ry Obs G ζC". iExists idx'. iFrame.
Qed.

(** As [proph_idx_bor_gen_acc_rebody_guarded], with a special opening. The back-map also
    receives a dead token for an outer lifetime of the borrow ([κ ⊑ κ''], [[†κ'']],
    cf. [llftl_bor_acc_guarded_dead]). *)
Lemma proph_idx_bor_gen_acc_rebody_special_guarded_dead E κ ξ x idx
    (P Q: pv_val ξ → pv_proph ξ → iProp Σ) G :
  Timeless G → ↑Nllft ⊆ E →
  llft_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[κ]) -∗
  proph_bor_tok ξ x idx -∗ proph_idx_bor_gen κ ξ idx P -∗ G ={E}=∗ ∃ wπ,
    ▷ P x wπ ∗ special_open κ ∗
    (∀ x1 wπ1, pc_upd x wπ x1 wπ1 -∗ ▷ Q x1 wπ1 -∗
       ▷ (∀ x2 wπ2, ▷ Q x2 wπ2 -∗ (∃ κ'', κ ⊑ κ'' ∗ [†κ''])
            ={↑NllftUsr ∪ ↑NllftUsr2}=∗ ▷ P x2 wπ2 ∗ special_open κ)
       ={↑Nllft}=∗
       ∃ idx', proph_bor_tok ξ x1 idx' ∗ proph_idx_bor_gen κ ξ idx' Q ∗ G).
Proof.
  iIntros (??) "#LFT #UNIQ #Gk [Vo Tok] #IBor G".
  iMod (llftl_bor_idx_acc_special_guarded_dead with "LFT IBor Tok Gk G") as "(Body & Sp & Back)";
    [done|].
  iMod (bi.later_exist_except_0 with "Body") as (x') "Body".
  iMod (bi.later_exist_except_0 with "Body") as (wπ) "[Pc P]".
  iMod (uniq_strip_later with "Vo Pc") as "(<- & Vo & Pc)".
  iModIntro. iExists wπ. iFrame "P Sp".
  iIntros (x1 wπ1) "Up Q W".
  iMod (uniq_update ξ x1 wπ1 with "UNIQ Up Vo Pc") as "[Vo Pc]".
  { pose proof (nclose_subseteq Nllft 0). solve_ndisj. }
  iAssert (▷ (▷ pbor_body_gen ξ Q ∗ (∃ κ'', κ ⊑ κ'' ∗ [†κ'']) ={↑NllftUsr ∪ ↑NllftUsr2}=∗
                ▷ pbor_body_gen ξ P ∗ special_open κ))%I with "[W]" as "VS".
  { iNext. iIntros "[Body D]".
    iMod (bi.later_exist_except_0 with "Body") as (x2) "Body".
    iMod (bi.later_exist_except_0 with "Body") as (wπ2) "(Pc2 & Q)".
    iMod ("W" $! x2 wπ2 with "Q D") as "[P $]".
    iModIntro. iNext. iExists x2, wπ2. iFrame. }
  iMod ("Back" $! (pbor_body_gen ξ Q) with "[VS Pc Q]") as "[Bor G]".
  { iFrame "VS". iNext. iExists x1, wπ1. iFrame. }
  iDestruct (llftl_bor_idx with "Bor") as (idx') "[IBor' Tok']".
  iModIntro. iExists idx'. iFrame.
Qed.

(** As [proph_idx_bor_gen_acc_rebody_guarded], with a special opening. *)
Lemma proph_idx_bor_gen_acc_rebody_special_guarded E κ ξ x idx
    (P Q: pv_val ξ → pv_proph ξ → iProp Σ) G :
  Timeless G → ↑Nllft ⊆ E →
  llft_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[κ]) -∗
  proph_bor_tok ξ x idx -∗ proph_idx_bor_gen κ ξ idx P -∗ G ={E}=∗ ∃ wπ,
    ▷ P x wπ ∗ special_open κ ∗
    (∀ x1 wπ1, pc_upd x wπ x1 wπ1 -∗ ▷ Q x1 wπ1 -∗
       ▷ (∀ x2 wπ2, ▷ Q x2 wπ2 ={↑NllftUsr ∪ ↑NllftUsr2}=∗ ▷ P x2 wπ2 ∗ special_open κ)
       ={↑Nllft}=∗
       ∃ idx', proph_bor_tok ξ x1 idx' ∗ proph_idx_bor_gen κ ξ idx' Q ∗ G).
Proof.
  iIntros (??) "#LFT #UNIQ #Gk Tok IBor G".
  iMod (proph_idx_bor_gen_acc_rebody_special_guarded_dead _ _ _ _ _ P Q
    with "LFT UNIQ Gk Tok IBor G") as (wπ) "(P & Sp & Back)"; [done..|].
  iModIntro. iExists wπ. iFrame "P Sp". iIntros (x1 wπ1) "Up Q W".
  iApply ("Back" with "Up Q"). iNext. iIntros (x2 wπ2) "Q _". iApply ("W" with "Q").
Qed.

(** As [proph_idx_bor_gen_map], with a special opening: the transformation of the payload
    gets the token [special_open κ], and the way back has to return it. The way back also
    receives a dead token for an outer lifetime of the borrow ([κ ⊑ κ''], [[†κ'']]). *)
Lemma proph_idx_bor_gen_map_special_dead E κ ξ x idx (P: pv_val ξ → pv_proph ξ → iProp Σ)
    (𝔅i: syn_typei) (y: ~~ (`𝔅i)) (Q: ~~ (`𝔅i) → proph (`𝔅i) → iProp Σ)
    (fπ: `𝔅i → proj1_sig (pv_ty ξ)) G :
  Timeless G → ↑Nllft ∪ ↑prophN ⊆ E → (∀ v, pc_cstr y v → pc_cstr x (fπ v)) →
  llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[κ]) -∗
  (∀ G' wπ, ⌜Timeless G'⌝ -∗ (G' &&{↑NllftG}&&> @[κ]) -∗ G' -∗
     special_open κ -∗ ▷ P x wπ ={E}=∗
     G' ∗ ∃ wζ, ⟨π, pc_cstr y (wζ π)⟩ ∗ ▷ Q y wζ ∗
     (∀ ζi y' wζ', ⌜cell_pmeta y' = cell_pmeta y⌝ -∗ ⟨π, π ξ = fπ (π (PrVar 𝔅i ζi))⟩ -∗
        ▷ .PC[PrVar 𝔅i ζi] y' wζ' -∗ ▷ Q y' wζ' -∗
        (∃ κ'', κ ⊑ κ'' ∗ [†κ'']) ={↑NllftUsr ∪ ↑NllftUsr2}=∗
        (▷ ∃ x', ⌜cell_pmeta x' = cell_pmeta x⌝ ∗ P x' (λ π, fπ (π (PrVar 𝔅i ζi)))) ∗
          special_open κ)) -∗
  G -∗ proph_bor_tok ξ x idx -∗ proph_idx_bor_gen κ ξ idx P ={E}=∗ ∃ ζi,
    ⟨π, π ξ = fπ (π (PrVar 𝔅i ζi))⟩ ∗ proph_constr (PrVar 𝔅i ζi) (pc_cstr y) ∗
    (∃ idx', proph_bor_tok (PrVar 𝔅i ζi) y idx' ∗ proph_idx_bor_gen κ (PrVar 𝔅i ζi) idx' Q) ∗ G.
Proof using All.
  iIntros (Ti Hmask Hf) "#LFT #PROPH #UNIQ #Gk Wand G [Vo Tok] #IBor".
  (* Half of [G] opens the borrow, the other half is for the transformation. *)
  iMod (frac_split_guard_in_half with "G Gk") as (γ) "[H1 [H2 [#Gh #Halfback]]]";
    [solve_ndisj|].
  iMod (llftl_bor_idx_acc_special_guarded_dead with "LFT IBor Tok Gh H1") as "(Body & Sp & Back)";
    [solve_ndisj|].
  iMod (bi.later_exist_except_0 with "Body") as (x') "Body".
  iMod (bi.later_exist_except_0 with "Body") as (wπ) "(Pc & P)".
  iMod (uniq_strip_later with "Vo Pc") as "(<- & Vo & Pc)".
  iMod ("Wand" with "[%] Gh H2 Sp P") as "(H2 & %wζ & #Owζ & Q & Back')"; [apply _|].
  (* The fresh variable [ζ], whose constraint is inhabited by [wζ]. *)
  iMod (proph_obs_sat with "PROPH Owζ") as %[π0 Hπ0]; [solve_ndisj|].
  destruct 𝔅i as [𝔅 i].
  iMod (uniq_intro (𝔄:=𝔅) y (λ _, wζ π0) with "PROPH UNIQ") as (ζi) "[ζVo ζPc]";
    [by intros|solve_ndisj|].
  rewrite (proof_irrel (prval_to_inh (𝔄:=𝔅) (λ _, wζ π0)) i).
  set ζ := PrVar (𝔅 ↾ i) ζi.
  iDestruct (proph_ctrl_cstr with "ζPc") as "(ζPc & #ζC & _)".
  iDestruct (proph_constr_obs with "ζC") as "#ζO".
  iDestruct (uniq_proph_tok with "ζVo ζPc") as "(ζVo & ζtok & ToζPc)".
  have Hdep: (λ π, fπ (π ζ)) ./ [ζ].
  { apply (proph_dep_constr fπ (λ π, π ζ)). apply proph_dep_one. }
  iMod (uniq_preresolve ξ [ζ] (λ π, fπ (π ζ)) 1%Qp with "UNIQ PROPH [] Vo Pc [ζtok]")
    as "(#Obs & ζtok & ToPc)"; [solve_ndisj|done|
      iApply (proph_obs_impl with "ζO")=> π; apply Hf|by rewrite big_sepL_singleton|].
  rewrite big_sepL_singleton.
  iDestruct ("ToζPc" with "ζtok") as "ζPc".
  iMod (uniq_update ζ y wζ with "UNIQ [] ζVo ζPc") as "[ζVo ζPc]";
    [|by iApply pc_upd_obs|].
  { pose proof (nclose_subseteq Nllft 0). solve_ndisj. }
  iMod (fupd_mask_subseteq (↑Nllft)) as "Upd"; [solve_ndisj|].
  iMod ("Back" $! (pbor_body_gen ζ Q) with "[Back' ToPc ζPc Q]") as "[Bor H1]".
  { iSplitR "ζPc Q"; [|iNext; iExists y, wζ; iFrame].
    iNext. iIntros "[Body D]".
    iMod (bi.later_exist_except_0 with "Body") as (y') "Body".
    iMod (bi.later_exist_except_0 with "Body") as (wζ') "[ζPc' Q']".
    iMod "ζPc'". iDestruct (proph_ctrl_cstr_agree with "ζC ζPc'") as "(ζPc' & %Eq & _)".
    apply pc_cstr_inj in Eq.
    iMod ("Back'" with "[//] Obs ζPc' Q' D") as "[P $]". iModIntro. iNext.
    iDestruct "P" as (x1 Hx1) "P". iExists x1, (λ π: proph_asn, fπ (π ζ)). iFrame "P".
    by iApply "ToPc". }
  iMod "Upd" as "_".
  iMod (fupd_mask_mono with "(Halfback H1 H2)") as "G"; [solve_ndisj|].
  iDestruct (llftl_bor_idx with "Bor") as (idx') "[IBor' Tok']".
  iModIntro. iExists ζi. iFrame "Obs G ζC". iExists idx'. iFrame.
Qed.

(** As [proph_idx_bor_gen_map], with a special opening: the transformation of the payload
    gets the token [special_open κ], and the way back has to return it. *)
Lemma proph_idx_bor_gen_map_special E κ ξ x idx (P: pv_val ξ → pv_proph ξ → iProp Σ)
    (𝔅i: syn_typei) (y: ~~ (`𝔅i)) (Q: ~~ (`𝔅i) → proph (`𝔅i) → iProp Σ)
    (fπ: `𝔅i → proj1_sig (pv_ty ξ)) G :
  Timeless G → ↑Nllft ∪ ↑prophN ⊆ E → (∀ v, pc_cstr y v → pc_cstr x (fπ v)) →
  llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[κ]) -∗
  (∀ G' wπ, ⌜Timeless G'⌝ -∗ (G' &&{↑NllftG}&&> @[κ]) -∗ G' -∗
     special_open κ -∗ ▷ P x wπ ={E}=∗
     G' ∗ ∃ wζ, ⟨π, pc_cstr y (wζ π)⟩ ∗ ▷ Q y wζ ∗
     (∀ ζi y' wζ', ⌜cell_pmeta y' = cell_pmeta y⌝ -∗ ▷ .PC[PrVar 𝔅i ζi] y' wζ' -∗ ▷ Q y' wζ'
        ={↑NllftUsr ∪ ↑NllftUsr2}=∗
        (▷ ∃ x', ⌜cell_pmeta x' = cell_pmeta x⌝ ∗ P x' (λ π, fπ (π (PrVar 𝔅i ζi)))) ∗
          special_open κ)) -∗
  G -∗ proph_bor_tok ξ x idx -∗ proph_idx_bor_gen κ ξ idx P ={E}=∗ ∃ ζi,
    ⟨π, π ξ = fπ (π (PrVar 𝔅i ζi))⟩ ∗ proph_constr (PrVar 𝔅i ζi) (pc_cstr y) ∗
    (∃ idx', proph_bor_tok (PrVar 𝔅i ζi) y idx' ∗ proph_idx_bor_gen κ (PrVar 𝔅i ζi) idx' Q) ∗ G.
Proof using All.
  iIntros (Ti Hmask Hf) "#LFT #PROPH #UNIQ #Gk Wand".
  iApply (proph_idx_bor_gen_map_special_dead with "LFT PROPH UNIQ Gk"); [done..|].
  iIntros (G' wπ) "% Gk' G' Sp P".
  iMod ("Wand" with "[//] Gk' G' Sp P") as "[$ (%wζ & Owζ & Q & Back)]". iModIntro.
  iExists wζ. iFrame "Owζ Q". iIntros (ζi y' wζ' Hy) "_ Pc Q _". iApply ("Back" with "[//] Pc Q").
Qed.

(** Pre-resolve the prophecy variable [ξ] of a reserved generalized prophetic borrow
    to a prophecy [uπ] that depends only on the reserved [ζl] (so no tokens are
    needed), and give up the borrow. The prophecy [uπ] is chosen by the caller after
    opening the borrow (it may depend on the controller prophecy [wπ] of the body, e.g. on
    its bytes, [design_docs/byte-prophecies.md], §10.5), with a property [Ψ]; the body is
    closed again at [uπ] (the caller shows that the payload admits it); the lender of the
    borrow gets it back when [κ] ends, as usual. *)
Lemma proph_idx_bor_gen_preresolve_rsv E κ ξ x idx ζl (P: pv_val ξ → pv_proph ξ → iProp Σ)
    (Ψ: pv_proph ξ → Prop) G :
  Timeless G → ↑Nllft ∪ ↑prophN ⊆ E →
  llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[κ]) -∗
  (∀ wπ, ⟨π, pc_cstr x (wπ π)⟩ -∗ ▷ P x wπ -∗
    ◇ (∃ uπ, ⌜uπ ./ ζl⌝ ∗ ⌜Ψ uπ⌝ ∗ ⟨π, pc_cstr x (uπ π)⟩ ∗ ▷ P x uπ)) -∗
  G -∗ proph_bor_tok_rsv ξ x idx ζl -∗ proph_idx_bor_gen κ ξ idx P ={E}=∗
    ∃ uπ, ⌜Ψ uπ⌝ ∗ ⟨π, π ξ = uπ π⟩ ∗ G.
Proof using All.
  iIntros (Ti Hmask) "#LFT #PROPH #UNIQ #Gk Wand G [Vo Tok] #IBor".
  iDestruct (llftl_bor_idx_to_full with "IBor Tok") as "Bor".
  iMod (llftl_bor_acc_guarded with "LFT Bor Gk G") as "[Body Back]"; [solve_ndisj|].
  iMod (bi.later_exist_except_0 with "Body") as (x') "Body".
  iMod (bi.later_exist_except_0 with "Body") as (wπ) "(Pc & P)".
  iMod (uniq_rsv_strip_later with "Vo Pc") as "(<- & Vo & Pc)".
  iDestruct (proph_ctrl_cstr with "Pc") as "(Pc & _ & #Ow)".
  iMod ("Wand" with "Ow P") as (uπ Hdep HΨ) "[#Ou P]".
  iMod (uniq_preresolve_reserved ξ ζl [] uπ 1%Qp with "UNIQ PROPH Ou Vo Pc []")
    as "(#Obs & _ & ToPc)"; [solve_ndisj|by rewrite app_nil_r|done|].
  iMod (fupd_mask_subseteq (↑Nllft)) as "Upd"; [solve_ndisj|].
  iMod ("Back" $! (pbor_body_gen ξ P) with "[ToPc P]") as "[_ G]".
  { iSplitR; [by iIntros "!> $"|]. iNext. iExists x, uπ. iFrame "P". by iApply "ToPc". }
  iMod "Upd" as "_". iModIntro. iExists uπ. iFrame "Obs G". by iPureIntro.
Qed.

(** Freezing by sharing, for a generalized
    prophetic borrow whose payload can be pinned: [Pin] takes the payload (at the current
    controller prophecy) to [P0], with a prophecy [wπ0] (of the property [Ψ], depending on
    [ζl], satisfying the constraint) and a way back to the payload at the controller [wπ0];
    [ξ] is resolved to [wπ0]. *)
Lemma proph_idx_bor_gen_resolve_share E κ ξ x idx (P: pv_val ξ → pv_proph ξ → iProp Σ)
    (P0: pv_proph ξ → iProp Σ) (S: iProp Σ) (Ψ: pv_proph ξ → Prop) G n :
  Timeless G →
  ↑Nllft ∪ ↑prophN ⊆ E →
  llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗
  (G &&{↑NllftG}&&> @[κ]) -∗
  (∀ wπ, ▷ P x wπ -∗ ◇ ∃ wπ0, ⌜Ψ wπ0⌝ ∗ ⟨π, pc_cstr x (wπ0 π)⟩ ∗
     ▷ P0 wπ0 ∗ ▷ (P0 wπ0 -∗ P x wπ0)) -∗
  (∀ wπ0 (H: iProp Σ), ⌜Ψ wπ0⌝ -∗ ⌜Timeless H⌝ -∗ (H &&{↑NllftG}&&> @[κ]) -∗ H -∗
     &{κ} (P0 wπ0) ={E}=∗
     H ∗ S ∗ £ n ∗ ∃ wπ1 ζl, ⌜wπ1 ./ ζl⌝ ∗ ⟨π, wπ0 π = wπ1 π⟩ ∗
       (∀ ζ, ⌜ζ ∈ ζl⌝ -∗ (H &&{↑NllftG; n}&&> 1:[ζ]))) -∗
  G -∗ proph_bor_tok ξ x idx -∗ proph_idx_bor_gen κ ξ idx P ={E}=∗
    ∃ wπ0, ⌜Ψ wπ0⌝ ∗ ⟨π, π ξ = wπ0 π⟩ ∗ G ∗ S.
Proof using All.
  iIntros (Ti ?) "#LFT #PROPH #UNIQ #Gk Pin Share G (Vo & Tok) #IBor".
  iDestruct (llftl_bor_idx_to_full with "IBor Tok") as "Bor".
  (* Pin the contents to the current value, and split off the payload. *)
  iMod (llftl_bor_acc_guarded with "LFT Bor Gk G") as "[Body Back]"; [solve_ndisj|].
  iMod (bi.later_exist_except_0 with "Body") as (x') "Body".
  iMod (bi.later_exist_except_0 with "Body") as (wπ) "(Pc & P)".
  iMod (uniq_strip_later with "Vo Pc") as "(<- & Vo & Pc)".
  iMod ("Pin" with "P") as (wπ0 HΨ) "(#O0 & P0 & Inv)".
  iMod (uniq_update ξ x wπ0 with "UNIQ [] Vo Pc") as "[Vo Pc]"; [|by iApply pc_upd_obs|].
  { pose proof (nclose_subseteq Nllft 0). solve_ndisj. }
  iMod (fupd_mask_subseteq (↑Nllft)) as "Upd"; [solve_ndisj|].
  iMod ("Back" $! (.PC[ξ] x wπ0 ∗ P0 wπ0)%I with "[Pc P0 Inv]") as "[Bor G]".
  { iSplitR "Pc P0"; [|iNext; iFrame]. iNext. iIntros "[Pc P0]". iModIntro. iNext.
    rewrite /pbor_body_gen. iExists x, wπ0. iFrame. by iApply "Inv". }
  iMod "Upd" as "_".
  iMod (llftl_sep_split with "LFT Bor") as "[PcBor PBor]"; [solve_ndisj|].
  (* Share the payload, and resolve with the guarded tokens. *)
  iMod (frac_split_guard_in_half with "G Gk") as (γ) "[H1 [H2 [#Gh #Halfback]]]".
  { solve_ndisj. }
  iMod ("Share" $! wπ0 with "[%] [%] Gh H1 PBor")
    as "(H1 & $ & £ & %wπ1 & %ζl & %Hdep & #O1 & #Deps)"; [done|apply _|].
  iMod (llftl_bor_acc_guarded with "LFT PcBor Gh H2") as "[Pc Back]"; [solve_ndisj|].
  iMod (uniq_strip_later with "Vo Pc") as "(_ & Vo & Pc)".
  iMod (uniq_resolve_guarded with "O1 Deps UNIQ PROPH Vo Pc H1") as "X".
  { pose proof (nclose_subseteq Nllft 0). solve_ndisj. } { apply Hdep. }
  iMod (lc_fupd_elim_laterN with "£ X") as "X". iMod "X" as "(Obs & Pc & H1)".
  iMod (fupd_mask_subseteq (↑Nllft)) as "Upd"; [solve_ndisj|].
  iMod ("Back" $! (.PC[ξ] x wπ0)%I with "[Pc]") as "[_ H2]".
  { iSplitR "Pc"; [|by iNext]. iIntros "!> Pc". by iModIntro. }
  iMod "Upd" as "_".
  iMod (fupd_mask_mono with "(Halfback H1 H2)") as "$"; [solve_ndisj|].
  iModIntro. iExists wπ0. by iFrame "Obs".
Qed.

(** The structural sharing of a generalized prophetic borrow whose timeless part is
    itself borrowed (at [κ']), together with some [Ex] that pins the payload: we obtain
    a borrow of [P0] at [κ' ⊓ κ], and a guard of the prophecy token. *)
Lemma proph_bor_tok_share_gen E κ κ' ξ x idx (P: pv_val ξ → pv_proph ξ → iProp Σ)
    (Ex P0: iProp Σ) (Φ: pv_proph ξ → iProp Σ) :
  ↑Nllft ⊆ E →
  llft_ctx -∗ proph_idx_bor_gen κ ξ idx P -∗
  ▷ □ (∀ wπ, (Ex ∗ P x wπ) ↔ (Φ wπ ∗ P0)) -∗
  &{κ'} (proph_bor_tok ξ x idx ∗ Ex) ={E}=∗
    &{κ' ⊓ κ} P0 ∗ (@[κ' ⊓ κ] &&{↑NllftG; 1}&&> 1:[ξ]) ∗
    ∃ wπ, (@[κ' ⊓ κ] &&{↑NllftG; 1}&&> Φ wπ).
Proof.
  iIntros (?) "#LFT #IBor #Iff Bor". rewrite /proph_bor_tok /proph_idx_bor_gen.
  iDestruct (llftl_bor_iff _ _ ((.VO[ξ] x ∗ Ex) ∗ idx_bor_tok idx) with "[] Bor") as "Bor".
  { iIntros "!> !>". iSplit; [iIntros "[[$ $] $]"|iIntros "[[$ $] $]"]. }
  iMod (llftl_sep_split with "LFT Bor") as "[VoBor TokBor]"; [done|].
  iMod (llftl_idx_bor_unnest with "LFT IBor TokBor") as "Body"; [done|].
  iDestruct (llftl_bor_shorten _ (κ' ⊓ κ) with "[] Body") as "Body".
  { iApply llftl_incl_glb; [iApply llftl_intersect_incl_r|iApply llftl_intersect_incl_l]. }
  iDestruct (llftl_bor_shorten _ (κ' ⊓ κ) with "[] VoBor") as "VoBor".
  { iApply llftl_intersect_incl_l. }
  iMod (llftl_sep_join with "LFT VoBor Body") as "Bor"; [done|].
  iDestruct (llftl_bor_iff _ _ ((.VO[ξ] x ∗ ∃ wπ, .PC[ξ] x wπ ∗ Φ wπ) ∗ P0) with "[] Bor")
    as "Bor".
  { iIntros "!> !>". rewrite /pbor_body_gen. iSplit.
    - iIntros "[[Vo Ex] Body]". iDestruct "Body" as (x' wπ) "[Pc P]".
      iDestruct (uniq_agree with "Vo Pc") as %<-.
      iDestruct ("Iff" $! wπ) as "[I1 _]".
      iDestruct ("I1" with "[$Ex $P]") as "[Φ $]". iFrame "Vo". iExists wπ. iFrame.
    - iIntros "[[Vo (%wπ & Pc & Φ)] P0]".
      iDestruct ("Iff" $! wπ) as "[_ I2]".
      iDestruct ("I2" with "[$Φ $P0]") as "[Ex P]".
      iFrame "Vo Ex". iExists x, wπ. iFrame. }
  iMod (llftl_sep_split with "LFT Bor") as "[TokBor $]"; [done|].
  iDestruct (llftl_bor_iff _ _ (∃ wπ, .VO[ξ] x ∗ .PC[ξ] x wπ ∗ Φ wπ) with "[] TokBor") as "TokBor".
  { iIntros "!> !>". iSplit; [iIntros "[$ (%wπ & $ & $)]"|iIntros "(%wπ & $ & Pc & Φ)"; iExists wπ; iFrame]. }
  iMod (llftl_bor_freeze with "LFT TokBor") as (wπ) "TokBor"; [done|].
  iMod (llftl_bor_guard with "LFT TokBor") as "#G"; [done|].
  iModIntro. iSplit.
  - iApply (guards_transitive_left with "G"). leaf_by_sep.
    iIntros "(Vo & Pc & Φ)".
    iDestruct (uniq_proph_tok with "Vo Pc") as "(Vo & $ & Pc)". iIntros "tok". iFrame "Vo Φ".
    by iApply "Pc".
  - iExists wπ. iApply (guards_transitive_left with "G"). leaf_by_sep.
    iIntros "(Vo & Pc & $)". iIntros "Φ". iFrame.
Qed.

End proph_bor.

Section proph_loan_intro.
Context `{!invGS Σ, !prophG Σ, !uniqG Σ}.

(** Create a fresh prophecy cell of type [𝔄i] with current value [x], given a witness of its
    constraint. *)
Lemma proph_loan_intro (𝔄i: syn_typei) E (x: ~~ (`𝔄i)) :
  (∃ v, pc_cstr x v) → ↑prophN ∪ ↑uniqN ⊆ E →
  proph_ctx -∗ uniq_ctx ={E}=∗ ∃ ξi, proph_loan (PrVar 𝔄i ξi) x.
Proof.
  move: x. case: 𝔄i => [𝔄 i] x. iIntros ([v0 Hv0] ?) "PROPH UNIQ".
  iMod (uniq_intro (𝔄:=𝔄) x (λ _, v0) with "PROPH UNIQ") as (ξi) "[Vo Pc]"; [done|done|].
  iModIntro. iExists ξi. rewrite /proph_loan.
  rewrite (proof_irrel (prval_to_inh (𝔄:=𝔄) (λ _, v0)) i). iExists (λ _, v0). iFrame.
Qed.
End proph_loan_intro.

Global Opaque proph_loan proph_bor_tok proph_bor_tok_rsv proph_idx_bor_gen.
