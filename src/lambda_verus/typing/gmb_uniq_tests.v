From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type.
From lrust.prophecy Require Import pbrel.
From lrust.typing Require Import own uniq_util gmb_uniq.
From lrust.lifetime Require Import lifetime_full guarded_bor.
From lrust.util Require Import proph_bor.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

(** Tests of [gmb_lend_uniq] ([typing/gmb_uniq.v]) on a toy instance: the contents of the
    instance are the fancy root bytes of the contents type ([cb l fv := ∃ pm, rfbytes ty pm l fv]). The
    permission type [pty] and the contents type [ty] are abstract, with the interface of
    [gmb_lend_uniq]; the permission type has the lifetime [static] (every lifetime is
    included in it). The contents type is not a trait object, so that its fancy values have
    no tag ([ty_fval_top]). *)

Section gmb_uniq_tests.
  Context `{!typeG Σ}.
  Context `{!gmbG Σ thin_ptr FValue unit}.
  Context {𝔄p 𝔄} `{!Sized 𝔄p} (pty: type 𝔄p) (ty: type 𝔄) (fv: ~~𝔄 → ~~𝔄p) (fp: 𝔄 → 𝔄p) (fvp: FValue).
  Context (l lp: thin_ptr) (tid: thread_id) (Hk: syn_kind 𝔄 ≠ MKVtable).

  Local Definition cbe (l0: thin_ptr) (fv0: FValue) (_: unit) : iProp Σ := ∃ pm, rfbytes ty pm l0 fv0.
  Local Instance cbe_timeless l0 fv0 w : Timeless (cbe l0 fv0 w).
  Proof. apply _. Qed.
  Local Notation cb := (gmb_c cbe).

  Context (Hinj: ∃ fpi: 𝔄p → 𝔄, ∀ v, fpi (fp v) = v) (Hcomm: ∀ y π, vπ (fv y) π = fp (vπ y π)).
  Context (Hpf: ∀ v, pty.(ty_fval) v = Some fvp) (Hpz: ∀ v, ⊢ vbytes_frz pty lp v [])
    (Hpb: ∀ v, pbrel (fp v) []).
  Context (Hstatic: ∀ κ, ⊢ κ ⊑ ty_lft pty) (Hlft: ⊢ ty_lft pty ⊑ ty_lft ty).
  Context (γ: gmb_name) (Hbm: gmb_bmask γ = lazyB).
  Context (HGf: ∀ y' d' g', ty_gho_own pty (fv y') d' g' tid ⊢ |={lazyE}=>
     ∃ fv0, ⌜ty.(ty_fval) y' = Some fv0⌝ ∗ gmb_b γ fv0 ∗ ty_gho_own ty y' d' g' tid).
  Context (HGb: ∀ y' d' g' fv0, ty.(ty_fval) y' = Some fv0 →
     gmb_b γ fv0 ∗ ty_gho_own ty y' d' g' tid ⊢ ty_gho_own pty (fv y') d' g' tid).

  (** The owner shares [gmb_a γ l] at [κ]; the permission is a unique borrow at [κ]; it is
      lent: we get a unique borrow at [κ] of the contents, with the prophecy variable of
      the permission resolved to the new one. The new borrow is then dropped; after [κ]
      ends, the owner gets [gmb_a] back from its share and moves: the move forces the stored
      final contents (the fancy bytes of [ty] at [l]), without the lender and without a
      guard for the lifetime of [ty]. *)
  Lemma test_gmb_uniq_abandoned y d g fv0 :
    ty.(ty_fval) y = Some fv0 →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ gmb_inv cbe γ -∗ gmb_a γ l -∗ gmb_b γ fv0 -∗
    ⧖(S d `max` g) -∗ ▷ ty_gho_own ty y d g tid -∗ ⧗1 -∗ £ 5 -∗ £ 1 -∗
    |={⊤}=> |={↑Nllft}[∅]▷=> |={⊤}=> ∃ fv1, cb l fv1.
  Proof using All.
    iIntros (Hy) "#LFT #PROPH #UNIQ #Inv A B #⧖ Gho ⧗ £ Pre".
    iMod (llftl_begin with "LFT") as (κ) "[Alive #End]"; first solve_ndisj.
    iMod (llftl_borrow_shared _ κ (gmb_a γ l) with "[A]") as "[#Ga InhA]"; [solve_ndisj|by iNext|].
    iDestruct (guards_remove_later_rhs with "Ga") as "#Ga'".
    (* the permission, as a unique borrow at [κ] *)
    iMod (alloc_uniq_body pty (fv y) d g κ tid lp ⊤ with "LFT PROPH UNIQ ⧖ [Gho B] [] ⧗")
      as (ξi ζi idx) "(Body & _ & _)"; [solve_ndisj| |rewrite /rbytes; iApply vbytes_frz_own; iApply Hpz|].
    { iNext. iApply (HGb with "[$B $Gho]"). done. }
    (* the lend *)
    iMod lc_zero as "Lc0".
    iMod (gmb_lend_uniq cbe pty ty fv fp fvp γ l lp y ξi d g idx κ tid ⊤ (@[κ]) 0
      with "LFT PROPH UNIQ Inv [] [] Ga' [] [] [] Alive £ Lc0 Pre Body") as (ζi' ζidx) "(_ & _ & Alive)";
      [exact Hinj|exact Hcomm|done|exact Hbm|intros ? Hx; rewrite (ty_fval_top ty y _ Hk Hx);
         iIntros "[% [% B]]"; by iApply (rfbytes_rbytes with "B")|
       intros ?; iIntros "B"; iDestruct "B" as (x Hx Hpm) "B";
         rewrite (ty_fval_top ty x _ Hk Hx); iExists (); iExists _, _; by iFrame "B"|
       exact Hpf|exact Hpz|exact Hpb| | | | | |].
    { iIntros "!>" (y' d' g') "H". iMod (HGf with "H") as (fv0' Hfv0') "[B G]". iModIntro.
      iExists fv0'. rewrite (ty_fval_top ty y' _ Hk Hfv0'). by iFrame. }
    { iIntros "!>" (y' d' g' fv' Hy' _) "H". rewrite (ty_fval_top ty y' _ Hk Hy'). by iApply HGb. }
    { iApply Hstatic. } { iApply Hlft. } { iApply guards_refl. }
    (* end [κ]; the owner moves *)
    iModIntro. iMod ("End" with "Alive") as "Dead". iModIntro. iNext. iMod "Dead" as "#Dead".
    iModIntro. iMod ("InhA" with "Dead") as ">A".
    iMod (gmb_move cbe with "Inv A") as (fv1) "[C _]"; first (rewrite Hbm /lazyB; solve_ndisj).
    iModIntro. by iExists fv1.
  Qed.
End gmb_uniq_tests.
