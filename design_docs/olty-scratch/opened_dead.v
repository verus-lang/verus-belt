From iris.proofmode Require Import proofmode.
From lrust.typing Require Import uniq_util.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.

Section s.
  Context `{!typeG Σ}.

  (* abstract form of [lft_open κo κl] : tokens G (timeless) + persistent guard of @[κo] *)
  Definition lft_open_a (G: iProp Σ) (κo: lft) : iProp Σ :=
    G ∗ □ (G &&{↑NllftG}&&> @[κo]).

  (* the key lemma: an opened leaf (tokens for κo) is incompatible with the death of any
     κ ⊒ κo (e.g. the pattern lifetime κp of an enclosing borrow, via pat_ok) *)
  Lemma lft_open_dead G κo κ E :
    ↑NllftG ⊆ E →
    lft_open_a G κo -∗ κo ⊑ κ -∗ [†κ] ={E}=∗ False.
  Proof.
    iIntros (?) "[G #Gk] #Incl #Dead".
    iApply (basically_dead_alive_false κo G with "Gk [] G"); [done|].
    iExists κ. by iFrame "Incl Dead".
  Qed.

  (* the same under the later of a body (tokens timeless; the guard is persistent) *)
  Lemma lft_open_dead_later G κo κ E :
    Timeless G → ↑NllftG ⊆ E →
    ▷ lft_open_a G κo -∗ κo ⊑ κ -∗ [†κ] -∗ £1 ={E}=∗ False.
  Proof.
    iIntros (??) "O #Incl #Dead £". iMod (lc_fupd_elim_later with "£ O") as "O".
    by iApply (lft_open_dead with "O Incl Dead").
  Qed.

  (* an opened leaf is a (vacuous) blocked leaf at κo: every lender-side inheritance
     ([blocked_owned], uniq_util.v:642) can be built from it *)
  Lemma lft_open_blocked_owned {𝔄} G κo m (ty: type 𝔄) lr tid l :
    lft_open_a G κo -∗ blocked_owned m ty κo lr tid l.
  Proof.
    iIntros "O #Dead". iMod (lft_open_dead with "O [] Dead") as "[]".
    - apply lazyB_NllftG.
    - iApply guards_refl.
  Qed.

  (* and the root form ([rblocked_owned], uniq_util.v:705), used by the leaf view of a body *)
  Lemma lft_open_rblocked_owned {𝔄} G κo (ty: type 𝔄) pm lr tid l :
    lft_open_a G κo -∗ rblocked_owned ty pm κo lr tid l.
  Proof.
    iIntros "O #Dead". iMod (lft_open_dead with "O [] Dead") as "[]".
    - apply lazyB_NllftG.
    - iApply guards_refl.
  Qed.
End s.
