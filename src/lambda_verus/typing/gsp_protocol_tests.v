(** * Tests of the [gsp] library ([typing/gsp_protocol.v])

On the arena of [typing/gsp_laws.v] (an owner that may move slots, and slot permissions):
- two lends of slots out of one registered share of the owner; both lenders and both
  borrowers abandon their borrows; the lifetime ends; the owner unregisters its share and
  moves a slot ([test_arena_lends_unregister_move]);
- a guard of another slot by the share and its slot permission ([test_arena_guard_other]);
- a second lend of a lent slot is refuted ([test_arena_double_lend]);
- a lazy lend: the owner unregisters and settles the pending lend; the lender takes its
  element from its claim ([test_arena_lazy_settle]).
On the slot map: a lend of a slot without share, while the other slots are guarded and
withdrawn ([test_slot_map_lend_guard_withdraw]). *)

From iris.proofmode Require Import tactics.
From lrust.prophecy Require Import prophecy.
From lrust.lifetime Require Import lifetime_full.
From lrust.typing Require Import gsp_protocol.
Require Import guarding.guard.
From iris.prelude Require Import options.

Notation AP := (xo (gset nat * gmap nat nat) * option (gmap nat nat))%type.

Definition tNL : namespace := nroot .@ "gsp_test".

Lemma tNL_disj : (∅ : coPset) ## ↑tNL ∧ (↑tNL : coPset) ## ↑Nllft.
Proof. split; [set_solver|]. rewrite /tNL /Nllft. solve_ndisj. Qed.

Lemma nat_two (w : nat) : ∃ w', w' ≠ w.
Proof. exists (S w). lia. Qed.

Section arena_tests.
  Context `{!invGS Σ, !prophG Σ, !llft_logicGS Σ, !gspG Σ nat nat AP}.

  (** The stored resources: a token that the component has the value [v]. *)
  Definition tg (k v : nat) : iProp Σ := True.

  Local Lemma arena_lends_any N i π :
    ∀ v0 : nat, vsp_lends (ArenaOwn N ∅) (ArenaSlot i v0) i v0 (ArenaSlot i) π.
  Proof. intros v0. apply arena_lends; [by rewrite dom_empty_L|apply nat_two]. Qed.

  (* Ending a lifetime, with a credit for the step. *)
  Local Lemma end_lft α :
    □ (@[α] ={↑Nllft}[∅]▷=∗ [†α]) -∗ @[α] -∗ £ 1 ={⊤}=∗ [†α].
  Proof.
    iIntros "#Kill Alive £". iApply (fupd_mask_mono (↑Nllft)); [done|].
    iMod ("Kill" with "Alive") as "H". iApply (lc_fupd_add_later with "£"). iNext. done.
  Qed.

  Lemma test_arena_lends_unregister_move γ N v0 v1 :
    0 ∈ N → 1 ∈ N →
    llft_ctx -∗ proph_ctx -∗ gsp_sto γ tg ∅ tNL -∗ gsp_own γ (ArenaOwn N ∅) -∗
    gsp_own γ (ArenaSlot 0 v0) -∗ gsp_own γ (ArenaSlot 1 v1) -∗ £ 3 ={⊤}=∗
      ∃ v, gsp_own γ (ArenaOwn N {[0 := v]}) ∗ ▷ tg 0 v.
  Proof.
    iIntros (H0 H1) "#LFT #PROPH #Sto Own S0 S1 [£1 [£2 £3]]".
    iMod (llftl_begin with "LFT") as (α) "[Alive #Kill]"; [done|].
    (* the owner registers its element and shares it at [α] *)
    iMod (gsp_register _ _ _ _ _ _ α with "Sto Own") as (i) "Reg"; [done|].
    iMod (llftl_borrow_shared ⊤ α (gsp_reg γ i (ArenaOwn N ∅) α) with "[$Reg]") as "[#GReg Inh]"; [done|].
    iDestruct (guards_remove_later_rhs with "GReg") as "#GReg'".
    (* the lenders borrow their slot permissions at [α] *)
    iMod (llftl_borrow ⊤ α (∃ v, gsp_own γ (ArenaSlot 0 v)) with "LFT [S0]") as "[B0 _]";
      [done|iNext; by iExists v0|].
    iMod (llftl_borrow ⊤ α (∃ v, gsp_own γ (ArenaSlot 1 v)) with "LFT [S1]") as "[B1 _]";
      [done|iNext; by iExists v1|].
    (* two lends from one share *)
    iMod lc_zero as "Z0". iMod lc_zero as "Z1".
    iMod (gsp_lend ⊤ γ tg ∅ tNL α i (ArenaOwn N ∅) α 0 (ArenaSlot 0) 0 (@[α])
      with "LFT PROPH Sto [] GReg' [] Z0 £1 B0 [] Alive") as "[_ Alive]"; [done|..].
    { iApply proph_obs_true. intros π. apply arena_lends_any. }
    { iApply guards_refl. }
    { iApply guards_refl. }
    iMod (gsp_lend ⊤ γ tg ∅ tNL α i (ArenaOwn N ∅) α 1 (ArenaSlot 1) 0 (@[α])
      with "LFT PROPH Sto [] GReg' [] Z1 £2 B1 [] Alive") as "[_ Alive]"; [done|..].
    { iApply proph_obs_true. intros π. apply arena_lends_any. }
    { iApply guards_refl. }
    { iApply guards_refl. }
    (* the borrows are abandoned; the lifetime ends *)
    iMod (end_lft with "Kill Alive £3") as "#Dead".
    iMod ("Inh" with "Dead") as ">Reg".
    (* the owner unregisters and moves slot [0] *)
    iMod (gsp_unregister with "LFT Sto Reg Dead") as "Own".
    { set_solver. }
    iPoseProof "Sto" as "(%Hγ & _)". destruct Hγ as [Hγ _].
    destruct (gsp_name_facts γ Hγ) as [Hp _].
    iMod (gsp_exchange_nondeterministic (ArenaOwn N ∅) ∅
      (λ (p : AP) (b : gmap nat nat), ∃ v, p = ArenaOwn N (<[0 := v]> ∅) ∧ b = {[0 := v]})
      (λ (q : AP) (t : gmap nat nat), (match t !! 0 with
              | Some v => (ArenaOwn N (<[0 := v]> ∅), {[0 := v]}, delete 0 t)
              | None => (ArenaOwn N ∅, ∅, t) end : AP * gmap nat nat * gmap nat nat)) γ tg ∅ tNL ⊤ with "PROPH Sto [] Own []")
      as (p2 b2 Hok) "[Own Gb]"; [set_solver|set_solver| |by rewrite big_sepM_empty|].
    { iApply proph_obs_true. intros π. apply arena_move; [done|by rewrite dom_empty_L]. }
    destruct Hok as (v & -> & ->). iModIntro. iExists v. rewrite insert_empty. iFrame "Own".
    by rewrite big_sepM_singleton.
  Qed.

  (** A registered share of the owner and a slot permission guard the slot (in any state,
      in particular while other slots are lent). *)
  Lemma test_arena_guard_other γ i N α v1 :
    proph_ctx -∗ gsp_sto γ tg ∅ tNL -∗
    (gsp_reg γ i (ArenaOwn N ∅) α ∗ gsp_own γ (ArenaSlot 1 v1) &&{⊤}&&> ▷ tg 1 v1).
  Proof.
    iIntros "#PROPH #Sto". rewrite -(big_sepM_singleton (λ k v, tg k v) 1 v1).
    iApply (gsp_guard_reg_own with "PROPH Sto"); [set_solver|set_solver|].
    iApply proph_obs_true. intros π. apply (vsp_lends_guard _ _ _ _ (ArenaSlot 1)).
    apply arena_lends_any.
  Qed.

  (** A second lend of a lent slot is refuted. *)
  Lemma test_arena_double_lend γ κ i N α n v' :
    llft_ctx -∗ proph_ctx -∗ gsp_sto γ tg ∅ tNL -∗ gsp_lent γ 0 κ (ArenaSlot 0) -∗
    (@[κ] &&{↑NllftG; n}&&> gsp_reg γ i (ArenaOwn N ∅) α) -∗ κ ⊑ α -∗ £ n -∗ £ 1 -∗
    special_open κ -∗ gsp_own γ (ArenaSlot 0 v') ={⊤}=∗ False.
  Proof.
    iIntros "#LFT #PROPH #Sto L1 #Ga #Incl Lc £1 Tok F".
    iMod (gsp_lend_start with "LFT PROPH Sto [] Ga Incl Lc £1 Tok F") as "[_ L2]"; [done| |].
    { iApply proph_obs_true. intros π. apply arena_lends_any. }
    iDestruct (gsp_lent_excl with "L1 L2") as %[].
  Qed.

  (** A lazy lend; the lender abandons its borrow, the lifetime ends; the owner unregisters
      (and settles the pending lend), and the lender gets its element back from its claim. *)
  Lemma test_arena_lazy_settle γ N v0 :
    llft_ctx -∗ proph_ctx -∗ gsp_sto γ tg ∅ tNL -∗ gsp_own γ (ArenaOwn N ∅) -∗
    gsp_own γ (ArenaSlot 0 v0) -∗ £ 8 ={⊤}=∗
      gsp_own γ (ArenaOwn N ∅) ∗ ∃ v, gsp_own γ (ArenaSlot 0 v).
  Proof.
    iIntros "#LFT #PROPH #Sto Own S0 (£1 & £2 & £3 & £4 & £5 & £6 & £7 & £8)".
    iMod (llftl_begin with "LFT") as (α) "[Alive #Kill]"; [done|].
    iMod (gsp_register _ _ _ _ _ _ α with "Sto Own") as (i) "Reg"; [done|].
    iMod (llftl_borrow_shared ⊤ α (gsp_reg γ i (ArenaOwn N ∅) α) with "[$Reg]") as "[#GReg Inh]";
      [done|].
    iDestruct (guards_remove_later_rhs with "GReg") as "#GReg'".
    iMod (llftl_borrow ⊤ α (gsp_own_uniq γ tg ∅ tNL 0 (ArenaSlot 0) (λ _, True%I))
      with "LFT [S0]") as "[B0 InhL]"; [done|iNext; iLeft; iExists v0; by iFrame|].
    iMod lc_zero as "Z0".
    iCombine "£3 £4 £5 £6" as "£4'".
    iMod (gsp_lend_lazy ⊤ γ tg ∅ tNL α i (ArenaOwn N ∅) α 0 (ArenaSlot 0) 0 (@[α]) True%I
      (λ _, True%I) with "LFT PROPH Sto [] GReg' [] Z0 £1 £2 [£4'] B0 [] Alive [] []")
      as "[_ Alive]"; [set_solver|..].
    { iApply proph_obs_true. intros π. apply arena_lends_any. }
    { iApply guards_refl. }
    { by rewrite !lc_split. }
    { iApply guards_refl. }
    { iIntros (v) "_ _". by iModIntro. }
    { iIntros "!> _ _". iModIntro. iExists 0. done. }
    iMod (end_lft with "Kill Alive £7") as "#Dead".
    iMod ("Inh" with "Dead") as ">Reg".
    iMod (gsp_unregister with "LFT Sto Reg Dead") as "$".
    { set_solver. }
    iMod (fupd_mask_mono (↑Nllft) with "(InhL Dead)") as "U"; [done|].
    iMod (lc_fupd_elim_later with "£8 U") as "U".
    iMod (gsp_own_uniq_settle with "Sto U") as (v) "[F _]".
    { have : (↑NllftUsr ∪ ↑NllftUsr2 : coPset) ⊆ ↑Nllft by rewrite /NllftUsr /NllftUsr2 /Nllft; solve_ndisj.
      set_solver. }
    iModIntro. by iExists v.
  Qed.
End arena_tests.

Section slot_map_tests.
  Context `{!invGS Σ, !prophG Σ, !llft_logicGS Σ, !gspG Σ nat nat (option (gmap nat nat))}.

  Definition sg (k v : nat) : iProp Σ := True.

  Local Lemma slot_map_withdraws j (w : nat) π :
    vsp_withdraws (SlotPerm j w) (Some ∅) {[j := w]} π.
  Proof.
    intros q t1 Hrel. simpl in Hrel.
    destruct (pmap_op_Some _ _ _ Hrel) as (m1 & m2 & [= <-] & -> & Hd & ->).
    exists m2. split_and!.
    - simpl. by rewrite pmap_op_comm pmap_op_unit.
    - by apply map_disjoint_sym.
    - by rewrite map_union_comm.
  Qed.

  (** A lend of slot [0] (no share); meanwhile slot [1] is guarded and slot [2] withdrawn. *)
  Lemma test_slot_map_lend_guard_withdraw γ κ (v1 v2 : nat) G :
    Timeless G →
    llft_ctx -∗ proph_ctx -∗ gsp_sto γ sg ∅ tNL -∗ £ 1 -∗
    &{κ} (∃ v, gsp_own γ (SlotPerm 0 v)) -∗ (G &&{↑NllftG}&&> @[κ]) -∗ G -∗
    gsp_own γ (SlotPerm 1 v1) -∗ gsp_own γ (SlotPerm 2 v2) ={⊤}=∗
      &{κ} (∃ v, sg 0 v) ∗ G ∗ gsp_own γ (SlotPerm 1 v1) ∗ gsp_own γ (Some ∅) ∗ ▷ sg 2 v2.
  Proof.
    iIntros (HG) "#LFT #PROPH #Sto £1 B0 #Gk G S1 S2".
    iMod (gsp_lend_unit ⊤ γ sg ∅ tNL κ 0 (SlotPerm 0) G with "LFT PROPH Sto [] £1 B0 Gk G")
      as "[$ $]"; [done| |].
    { iApply proph_obs_true. intros π v. apply slot_map_lends. }
    iPoseProof "Sto" as "(%Hγ & _)". destruct Hγ as [Hγ _].
    destruct (gsp_name_facts γ Hγ) as [Hp _].
    (* a guard of slot [1] *)
    have Ht1 : γ ∈ (⊤ : coPset) by set_solver.
    have Ht2 : (↑prophN : coPset) ⊆ ⊤ by set_solver.
    iDestruct (gsp_guard (SlotPerm 1 v1) {[1 := v1]} γ ⊤ sg ∅ tNL Ht1 Ht2
      with "PROPH Sto []") as "#Gd".
    { iApply proph_obs_true. intros π. apply slot_map_guards. }
    iMod (guards_open with "Gd S1") as "[M Hcl]"; [done|].
    iEval (rewrite big_sepM_singleton) in "M".
    iMod ("Hcl" with "[M]") as "$".
    { by rewrite big_sepM_singleton. }
    (* a withdrawal of slot [2] *)
    iMod (gsp_withdraw (SlotPerm 2 v2) (Some ∅) {[2 := v2]} γ sg ∅ tNL ⊤ with "PROPH Sto [] S2")
      as "[$ M2]"; [set_solver|set_solver| |].
    { iApply proph_obs_true. intros π. apply slot_map_withdraws. }
    iModIntro. by rewrite big_sepM_singleton.
  Qed.
End slot_map_tests.
