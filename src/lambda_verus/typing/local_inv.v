From lrust.typing Require Export type.
From lrust.typing Require Import type_context programs ghost tracked value_ctx shr_bor unit.
From guarding Require Import guard tactics.
From guarding.lib Require Import cancellable.
From lrust.lifetime Require Import lifetime_full.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅: syn_type.

Section local_invariants.
  Context `{!typeG Σ}.

  (*
  In Verus, the LocalInvariant is parameterized as:

  ```
  LocalInvariant<K, V, Pred>`
  where Pred: InvariantPredicate<K, V>
  ```

  The `K` here is given by `ℭ`, the V by `ty: type 𝔄`. The trait bound is given by the `pred`.

  We use `abstracted_syn_type` for the predicate since it needs to be independent of the thread id.
  *)

  (** The contents of a local invariant: a value of [ty] (at some depth, with a time
      receipt for it) whose abstraction satisfies [pred] at the constant [c]. *)
  Definition local_inv_contents {𝔄 ℭ} (ty: type 𝔄) (pred: abstracted_syn_type 𝔄 → ~~ℭ → Prop)
      (c: ~~ℭ) (tid: thread_id) : iProp Σ :=
    ∃ x' d' g', ⧖(S d' `max` g') ∗ ty.(ty_gho_own) x' d' g' tid ∗ ⌜pred (syn_abstract x') c⌝.

  (** A local invariant owns its contents (so it is [Send] when [ty] is). Sharing it at [κ]
      (RustBelt's [na_bor]) puts the contents in an indexed borrow at a lifetime [κ0] that
      [κ] includes with [g] laters, and the index token of the borrow in a non-atomic
      invariant of the thread, whose active token is shared at [κ0]. Opening the shared
      invariant opens the non-atomic invariant and then the borrow. *)
  Program Definition local_inv_ty {𝔄 ℭ} (ty: type 𝔄) (pred: abstracted_syn_type 𝔄 → ~~ℭ → Prop)
      : type (local_invₛ ℭ) := ({|
    ty_lfts := [];
    ty_E := [];
    ty_gho_pers x d g tid := True%I;
    ty_gho_own x d g tid := local_inv_contents ty pred x.2 tid;
    ty_gho_res x d g tid := local_inv_contents ty pred x.2 tid;
    ty_meta := syn_meta _; ty_val := syn_val; ty_meta_eq := eq_refl; ty_val_eq _ := eq_refl;
    ty_fval := syn_fval; ty_fval_eq _ := eq_refl;
    ty_shr κ x d g tid := ∃ κ0 i γ, (@[κ] &&{↑NllftG; g}&&> @[κ0])
        ∗ &{κ0, i} (local_inv_contents ty pred x.2 tid)
        ∗ cna_inv γ tid x.1 (idx_bor_tok i)
        ∗ (@[κ0] &&{↑NllftG}&&> ▷ cna_active γ);
  |})%I.
  Next Obligation. intros. iIntros "H". iFrame "H". iIntros "$". Qed.
  Next Obligation. intros. iIntros. done. Qed.
  Next Obligation. intros. iIntros. done. Qed.
  Next Obligation.
    intros. iIntros "#Incl (%κ0 & %i & %γ & #G & #B & #I & #A)". iExists κ0, i, γ.
    iFrame "B I A". rewrite Nat.add_comm. iApply (guards_transitive_additive with "Incl G").
  Qed.
  Next Obligation.
    intros. iIntros "(%κ0 & %i & %γ & #G & #B & #I & #A)". iExists κ0, i, γ.
    iFrame "B I A". by iApply (lguards_weaken_later _ _ _ g).
  Qed.
  Next Obligation.
    intros. iIntros "#LFT _ _ _ G Bor".
    iDestruct (llftl_bor_idx with "Bor") as (i) "[#Bi Tok]".
    iMod (cna_alloc tid x.1 E with "[Tok]") as (γ) "[#Inv Act]". { iNext. iExact "Tok". }
    iMod (llftl_borrow_shared _ κ with "[Act]") as "[#GA _]"; [solve_ndisj| |].
    { iNext. iExact "Act". }
    iModIntro. iApply step_fupdN_intro; [done|]. iIntros "!> !>". iFrame "G".
    iExists κ, i, γ. iFrame "Bi Inv GA".
    iApply (lguards_weaken_later _ _ _ 0); [lia|]. iApply guards_refl.
  Qed.
  Next Obligation. solve_guard_proph_nil. Qed.
  Next Obligation. intros. iIntros "$". Qed.
  Next Obligation. by iIntros. Qed.
  Next Obligation.
    intros. iIntros "#LFT _ _ G P".
    iMod (llftl_borrow _ κ with "LFT [P]") as "[Bor Inh]"; [solve_ndisj|iNext; iExact "P"|].
    iDestruct (llftl_bor_idx with "Bor") as (i) "[#Bi Tok]".
    iMod (cna_alloc tid x.1 E with "[Tok]") as (γ) "[#Inv Act]". { iNext. iExact "Tok". }
    iMod (llftl_borrow_shared _ κ with "[Act]") as "[#GA _]"; [solve_ndisj| |].
    { iNext. iExact "Act". }
    iModIntro. iApply step_fupdN_intro; [done|]. iIntros "!> !>". iFrame "G Inh".
    iExists κ, i, γ. iFrame "Bi Inv GA".
    iApply (lguards_weaken_later _ _ _ 0); [lia|]. iApply guards_refl.
  Qed.
  Next Obligation. solve_vtable_nil. Qed.
  Next Obligation. solve_ty_check_triv. Qed.

  (** The closer of an open local invariant: the closer of the borrow, which gives back the
      index token and the open tokens [κl] (that kept [κ] alive), the second set of these
      tokens (an open issues two, [lctx_lft_alive_count]), and the closer of the
      non-atomic invariant. *)
  Definition local_closer_own {𝔄 ℭ} (κ: lft) (κl: list lkey) (ty: type 𝔄)
      (pred: abstracted_syn_type 𝔄 → ~~ℭ → Prop) (x: ~~(local_invₛ ℭ)) (tid: thread_id)
      : iProp Σ :=
    ∃ i, (▷ local_inv_contents ty pred x.2 tid ={↑Nllft}=∗ idx_bor_tok i ∗ open_toks κl)
      ∗ open_toks κl ∗ cna_closer κ tid x.1 (idx_bor_tok i).

  Program Definition local_closer_ty {𝔄 ℭ} (κ: lft) (κl: list lkey) (ty: type 𝔄)
      (pred: abstracted_syn_type 𝔄 → ~~ℭ → Prop) : type (local_invₛ ℭ) := ({|
    ty_lfts := [];
    ty_E := [];
    ty_gho_pers x d g tid := True%I;
    ty_gho_own x d g tid := local_closer_own κ κl ty pred x tid;
    ty_gho_res x d g tid := local_closer_own κ κl ty pred x tid;
    ty_meta := syn_meta _; ty_val := syn_val; ty_meta_eq := eq_refl; ty_val_eq _ := eq_refl;
    ty_fval := syn_fval; ty_fval_eq _ := eq_refl;
    ty_shr := default_shr (λ x d g tid, local_closer_own κ κl ty pred x tid);
  |})%I.
  Next Obligation. intros. iIntros "H". iFrame "H". iIntros "$". Qed.
  Next Obligation. intros. iIntros. done. Qed.
  Next Obligation. intros. iIntros. done. Qed.
  Solve All Obligations with try solve_default_shr.
  Next Obligation. intros. iIntros "$". Qed.
  Next Obligation. by iIntros. Qed.
  Next Obligation. solve_vtable_nil. Qed.
  Next Obligation. solve_ty_check_triv. Qed.

  (** A local invariant is [Send] if its contents are: its ownership is its contents. *)
  Global Instance local_inv_ty_send {𝔄 ℭ} (ty: type 𝔄) (pred: abstracted_syn_type 𝔄 → ~~ℭ → Prop) :
    Send ty → Send (local_inv_ty ty pred).
  Proof.
    move=> Hsend tid tid' x d g /=. rewrite /local_inv_contents.
    by setoid_rewrite (Hsend tid tid').
  Qed.

  (* no Sync instance *)

  Lemma local_inv_ty_resolve E L {𝔄 ℭ} (ty: type 𝔄) (pred: abstracted_syn_type 𝔄 → ~~ℭ → Prop)
      : resolve E L (local_inv_ty ty pred) (const (const True)).
  Proof. apply resolve_just. Qed.

  Global Instance local_inv_ty_res_own {𝔄 ℭ} (ty: type 𝔄) pred :
    ResOwn (local_inv_ty (ℭ:=ℭ) ty pred).
  Proof. done. Qed.
  Global Instance local_closer_ty_res_own {𝔄 ℭ} κ κl (ty: type 𝔄) pred :
    ResOwn (local_closer_ty (ℭ:=ℭ) κ κl ty pred).
  Proof. done. Qed.

  (** The operations take and return ghost values as MiniRust values ([◁ᵥ]): the value
      [()] of a ghost operation ([GhostOp]). [open] returns two ghost values, the contents
      and the closer, both at its value [()]. *)
  Lemma typed_local_inv_alloc {𝔄 ℭ} (p1 p2 : path) (ty : type 𝔄) (pred: abstracted_syn_type 𝔄 → ~~ℭ → Prop) (tyCN : type (ℭ * namespaceₛ)) E L I :
    typed_inv_instr E L I
      +[p1 ◁ᵥ ghost_ty tyCN; p2 ◁ᵥ tracked_ty ty]
      GhostOp I
      (λ v, +[v ◁ᵥ local_inv_ty ty pred])
      (λ post '-[(c, N); v], λ mask π, pred (syn_abstract v) c ∧ post -[(N, c)] mask π).
  Proof.
    apply typed_ctx_instr_ghost_op.
    iIntros (tid post mask iκs [[c ns] [x []]]) "#LFT #LCNT #TIME #PROPH #UNIQ #E L I (_ & p2 & _) #Obs ⧗ _".
    iDestruct (tctx_val_elim with "p2") as (vp Hp w d [-> Hw]) "[#⧖ Tra]".
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗ ⧖") as "[#⧖S _]";
      [solve_ndisj|].
    iMod (proph_obs_sat with "PROPH Obs") as "%Sat". { set_solver. }
    iModIntro. iExists -[(ns, c)], mask. iFrame "L I".
    iSplitL; [iSplit; [|done]; rewrite tctx_val_val; iExists d|].
    { iFrame "⧖". iSplit; [done|]. iExists x, d, d. iFrame "Tra".
      iSplit. { iApply (persistent_time_receipt_mono with "⧖S"). lia. }
      iPureIntro. destruct Sat as [π1 [H1 H2]]. trivial. }
    iApply (proph_obs_impl with "Obs"). intros π [_ Hpost]. apply Hpost.
  Qed.

  Lemma typed_local_inv_destroy {𝔄 ℭ} (p : path) (ty : type 𝔄) (pred: abstracted_syn_type 𝔄 → ~~ℭ → Prop) E L I :
    typed_instr E L I
      +[p ◁ᵥ local_inv_ty ty pred]
      GhostOp
      (λ v, +[v ◁ᵥ tracked_ty ty])
      (λ post '-[(N, c)], λ mask π, ∀ v, pred (syn_abstract v) c → post -[v] mask π).
  Proof.
    apply typed_instr_ghost_op.
    iIntros (tid post mask iκs [[ns c] []]) "#LFT #LCNT #TIME #PROPH #UNIQ #E L I [p _] #Obs ⧗ ⧗1".
    iDestruct (tctx_val_elim with "p") as (vp Hp w d [-> Hw]) "[_ C]".
    iDestruct "C" as (x'' d' g') "(#⧖' & gho & %Hpred)".
    iModIntro. iExists -[x'']. iFrame "L I".
    iSplitL "gho".
    { iSplit; [|done]. rewrite tctx_val_val. iExists (S d' `max` g'). iSplit; [done|].
      iSplit; [done|]. iDestruct (ty_gho_own_depth_mono with "gho") as "[$ _]"; lia. }
    iApply (proph_obs_impl with "Obs"). intros π Ha. by apply Ha.
  Qed.

  Local Lemma mask_lemma (na_mask at_mask X : coPset) :
      na_mask ∪ at_mask = ⊤ →
      X ⊆ na_mask ∩ at_mask →
      (na_mask ∖ X) ∪ at_mask = ⊤.
  Proof.
    move=> eq sub. apply leibniz_equiv, set_equiv_subseteq. split=>//.
    rewrite -eq. etrans; [|by apply union_mono_r, difference_mono_l].
    move=> a /elem_of_union[?|?]; [|set_solver].
    case (decide (a ∈ at_mask)); set_solver.
  Qed.

  (** Open a shared local invariant. Open tokens [κl] keep [κ] alive while it is open (the
      counts of the elements of [κ] go up, [L ⇝ L']); the closer holds them. *)
  Lemma typed_local_inv_open {𝔄 ℭ} (p : path) (ty : type 𝔄) (pred: abstracted_syn_type 𝔄 → ~~ℭ → Prop) E L L' Il ϝ 𝛼 κ κl :
    lctx_lft_alive_count E L κ κl L' →
    typed_ctx_instr E L
      (InvCtx Il ϝ 𝛼)
      +[p ◁ᵥ &shr{κ} (local_inv_ty ty pred)]
      GhostOp
      L' (InvCtx (InvCtx_open κ :: Il) ϝ 𝛼)
      (λ v, +[v ◁ᵥ tracked_ty ty; v ◁ᵥ local_closer_ty κ κl ty pred])
      (λ post '-[(_, (N, c))], λ mask π, (↑N ⊆ mask) ∧
         ∀ v, pred (syn_abstract v) c → post -[v; (N, c)] (mask ∖ ↑N) π).
  Proof.
    intros Hcount. apply typed_ctx_instr_ghost_op.
    iIntros (tid post mask iκs [[l1 [ns c]] []]) "#LFT #LCNT #TIME #PROPH #UNIQ #E L I [p _] #Obs ⧗ _".
    iDestruct (tctx_val_elim with "p") as (vp Hp w d [-> Hw]) "[#⧖ shrgho]".
    destruct d as [|d]; first by done.
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗ ⧖") as "[_ £]";
      [solve_ndisj|].
    iDestruct (lc_weaken ((S d + 1 + 1) + S d + 1)%nat with "£") as "[[£1 £2] £3]";
      [unfold advance_credits; nia|].
    iDestruct "shrgho" as "(_ & _ & _ & #KShr)".
    iDestruct "KShr" as (κ0 i γ) "(#Kκ0 & #Bor & #Inv & #Act)".
    iDestruct (Hcount with "LCNT E L") as "[L [[Toks #TG] [Toks2 _]]]".
    iDestruct (guards_transitive_left with "Kκ0 Act") as "KAct".
    iDestruct (guards_later_absorb_1 with "KAct") as "KAct'".
    iMod (proph_obs_sat with "PROPH Obs") as "%Sat". { set_solver. }
    destruct Sat as [π [Hsub _]].
    iDestruct "I" as "[#GC I]".
    iDestruct "I" as (na_mask at_mask) "[%Hm [[Ilifetimes ϝIncl] [Iown Iat]]]".
    iMod (cna_inv_acc_with_lifetime_guard with "Inv Iown Ilifetimes TG £1 KAct' Toks")
      as "[Iown [Ilifetimes [Toks [>Tok Closer]]]]"; [set_solver|set_solver|].
    iDestruct (guards_transitive_right with "TG Kκ0") as "TG0".
    iMod (llftl_bor_idx_acc_guarded_later with "LFT Bor Tok TG0 £2 Toks") as "[C BClose]";
      [solve_ndisj|].
    iMod (lc_fupd_elim_later with "£3 C") as "C".
    iDestruct "C" as (x'' d' g') "(#⧖' & gho & %Hpred)".
    iMod persistent_time_receipt_0 as "⧖0".
    iModIntro. iExists -[x''; (ns, c)], (mask ∖ ↑ns). iFrame "L".
    iSplitL "Iown Ilifetimes ϝIncl Iat".
    { iFrame "GC". iExists (na_mask ∖ ↑ns), at_mask. iFrame "Iown Iat ϝIncl".
      iSplit. { iPureIntro. split; last by set_solver. apply mask_lemma; set_solver. }
      unfold invctx_to_multiset. simpl. rewrite gmultiset_disj_union_assoc. iFrame. }
    iSplitL "gho BClose Closer Toks2 ⧖0".
    { iSplitL "gho"; [|iSplitL; [|done]].
      - rewrite tctx_val_val. iExists (S d' `max` g'). iSplit; [done|].
        iSplit; [done|].
        iDestruct (ty_gho_own_depth_mono with "gho") as "[$ _]"; lia.
      - rewrite tctx_val_val. iExists 0%nat. iFrame "⧖0". iSplit; [done|].
        iExists i. iFrame "BClose Closer Toks2". }
    iApply (proph_obs_impl with "Obs").
    intros π0 Ha. apply Ha. trivial.
  Qed.

  (** Close a local invariant: the open tokens go back to the context ([L ⇝ L']). *)
  Lemma typed_local_inv_close {𝔄 ℭ} (p1 p2 : path) (ty : type 𝔄) (pred: abstracted_syn_type 𝔄 → ~~ℭ → Prop) E L L' Il ϝ 𝛼 κ κl :
    llctx_release L κl L' →
    typed_ctx_instr E L
      (InvCtx (InvCtx_open κ :: Il) ϝ 𝛼)
      +[p1 ◁ᵥ tracked_ty ty; p2 ◁ᵥ local_closer_ty κ κl ty pred]
      GhostOp
      L' (InvCtx Il ϝ 𝛼)
      (λ _, +[])
      (λ post '-[v; (N, c)], λ mask π,
        pred (syn_abstract v) c ∧ post -[] (mask ∪ ↑N) π
      ).
  Proof.
    intros Hrel. apply typed_ctx_instr_ghost_op.
    iIntros (tid post mask iκs [v [[ns c] []]]) "#LFT #LCNT #TIME #PROPH #UNIQ #E L I (p1 & p2 & _) #Obs ⧗ _".
    iDestruct (tctx_val_elim with "p1") as (vp1 Hp1 w1 d [-> Hw1]) "[#⧖ gho1]".
    iDestruct (tctx_val_elim with "p2") as (vp2 Hp2 w2 d2 [-> Hw2]) "[_ Cl]".
    iDestruct "Cl" as (i) "(BClose & Toks2 & Closer)".
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗ ⧖") as "[#⧖S _]";
      [solve_ndisj|].
    iMod (proph_obs_sat with "PROPH Obs") as "%Sat". { set_solver. }
    iDestruct ("BClose" with "[gho1]") as "BC".
    { iNext. iExists v, d, d. iFrame "gho1".
      iSplit. { iApply (persistent_time_receipt_mono with "⧖S"). lia. }
      iPureIntro. destruct Sat as [π [? ?]]. done. }
    iMod (fupd_mask_mono with "BC") as "[Tok Toks]"; first done.
    iDestruct "I" as "[#GC I]".
    iDestruct "I" as (na_mask at_mask) "[%Hm [[Ilifetimes ϝIncl] [Iown Iat]]]".
    iMod (cna_close with "Closer [Tok] Iown Ilifetimes") as (κs') "[[%LtsEq %Hdisj] [Iown Ilifetimes]]";
      [solve_ndisj|by iNext|].
    iDestruct (llctx_release_sound with "L Toks Toks2") as "L"; first done.
    unfold invctx_to_multiset in LtsEq. simpl in LtsEq.
    assert (invctx_to_multiset Il ⊎ list_to_set_disj iκs = κs') as LtsEq2 by multiset_solver.
    rewrite <- LtsEq2.
    iModIntro. iExists -[], (mask ∪ ↑ns). iFrame "GC". iFrame.
    iSplit. { iPureIntro. split; set_solver. }
    iSplit; [done|].
    iApply (proph_obs_impl with "Obs"). intros π Ha. apply Ha.
  Qed.
End local_invariants.

Global Hint Resolve local_inv_ty_resolve : lrust_typing.
