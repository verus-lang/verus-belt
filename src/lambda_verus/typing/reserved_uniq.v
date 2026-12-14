(** * Reservations of two-phase borrows

[reserved_uniq_ty κ κ' ty] ([&rsv{κ, κ'} ty]) is the type of a two-phase borrow in its first
phase (the _reservation_; see [design_docs/two-phase-borrows.md]). It is created by
[type_two_phase_borrow_place_instr] ([place_two_phase.v]): the place is borrowed at [κ] (the
unique borrow [b1], whose inheritance stays in the place, which becomes reserved-blocked,
[RsvBlocked ty κ κ']), and the body of [b1] is borrowed again at [κ' ⊑ κ] and shared at
once ([uniq_body_share_tok], a lifetime-logic reborrow of [b1]). The reservation holds:
- the shared view of the referent at [κ'] (the guard of its bytes and its sharing
  predicate: [rsv_view]), which the reserved-blocked place also holds, so that
  both can read during the first phase;
- a guard, by [@[κ']], of the token of the prophecy variable of [b1] (for
  [ty_shr_guard_proph]);
- the inheritance of the borrow at [κ'], which gives back the body of [b1] (at the same
  value, depths and index) once [κ'] has ended.

Its refinement is that of [&uniq{κ} ty] (the current value and the prophecy variable of
[b1]), so that, when [κ'] ends, the reservation becomes [&uniq{κ} ty] at the same value
([unblock_tctx_reserved_uniq]). Its ownership is not used by moves out of places (it is a
value type, [◁ᵥ]). *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export type uniq_bor shr_bor.
From lrust.typing Require Import type_context programs lft_contexts uniq_util own value_ctx.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅: syn_type.

Section reserved_uniq.
  Context `{!typeG Σ}.

  (** The shared view of a reservation: the referent [x0] shared at [κ'], and the token of
      the prophecy variable of the borrow guarded by [@[κ']]. *)
  Definition rsv_view {𝔄} (κ': lft) (ty: type 𝔄) (l: loc) (x0: ~~𝔄) (ξi: positive)
      (d g: nat) (tid: thread_id) : iProp Σ :=
    vbytes_shr κ' (g+1) ty l x0 ∗ ty.(ty_shr) κ' x0 d g tid ∗
    (@[κ'] &&{↑NllftG; 1}&&> 1:[uniq_prvar x0 ξi]).

  Global Instance rsv_view_persistent {𝔄} κ' (ty: type 𝔄) l x0 ξi d g tid :
    Persistent (rsv_view κ' ty l x0 ξi d g tid).
  Proof. apply _. Qed.

  Program Definition reserved_uniq_ty {𝔄} (κ κ': lft) (ty: type 𝔄) : type (uniq_borₛ 𝔄) := {|
    ty_lfts := κ' :: κ :: ty.(ty_lfts);
    ty_E := ty.(ty_E) ++ ty_outlives_E ty κ ++ [κ' ⊑ₑ κ];

    ty_gho_own (x : ~~ (uniq_borₛ 𝔄)) d g tid :=
      match x with
        (l, x0, ξi, d', g', idx) =>
          κ ⊑ ty_lft ty ∗ κ' ⊑ κ ∗ ⌜ty_vvalid ty l x0⌝ ∗ ⌜S d' ≤ d ∧ g' ≤ g⌝ ∗
          rsv_view κ' ty l x0 ξi d' g' tid ∗
          ([†κ'] ={lazyB}=∗ uniq_body ty x0 ξi d' g' idx κ tid l)
      end;
    ty_gho_res (x : ~~ (uniq_borₛ 𝔄)) d g tid :=
      match x with
        (l, x0, ξi, d', g', idx) =>
          κ ⊑ ty_lft ty ∗ κ' ⊑ κ ∗ ⌜ty_vvalid ty l x0⌝ ∗ ⌜S d' ≤ d ∧ g' ≤ g⌝ ∗
          rsv_view κ' ty l x0 ξi d' g' tid ∗
          ([†κ'] ={lazyB}=∗ uniq_body ty x0 ξi d' g' idx κ tid l)
      end;
    ty_gho_pers (x : ~~ (uniq_borₛ 𝔄)) d g tid :=
      match x with
        (l, x0, ξi, d', g', idx) =>
          κ ⊑ ty_lft ty ∗ κ' ⊑ κ ∗ ⌜ty_vvalid ty l x0⌝ ∗ ⌜S d' ≤ d ∧ g' ≤ g⌝ ∗
          rsv_view κ' ty l x0 ξi d' g' tid
      end;

    ty_meta := syn_meta _; ty_val := syn_val; ty_meta_eq := eq_refl; ty_val_eq _ := eq_refl;
    ty_fval := syn_fval; ty_fval_eq _ := eq_refl;

    (* Everything is already shared: the sharing predicate is the persistent predicate,
       at any lifetime. *)
    ty_shr κ0 (x : ~~ (uniq_borₛ 𝔄)) d g tid :=
      match x with
        (l, x0, ξi, d', g', idx) =>
          κ ⊑ ty_lft ty ∗ κ' ⊑ κ ∗ ⌜ty_vvalid ty l x0⌝ ∗ ⌜S d' ≤ d ∧ g' ≤ g⌝ ∗
          rsv_view κ' ty l x0 ξi d' g' tid
      end;
  |}%I.
  Next Obligation.
    intros 𝔄 κ κ' ty d0 g0 d1 g1 x tid ??. destruct x as [[[[[l x0] ξi] d'] g'] idx]. simpl.
    iIntros "($ & $ & $ & %Le & $ & $)". iSplit; [iPureIntro; lia|].
    iIntros "($ & $ & $ & _ & $ & $)". done.
  Qed.
  Next Obligation.
    intros 𝔄 κ κ' ty d0 g0 d1 g1 x tid ??. destruct x as [[[[[l x0] ξi] d'] g'] idx]. simpl.
    iIntros "($ & $ & $ & %Le & $)". iPureIntro; lia.
  Qed.
  Next Obligation.
    intros. destruct x as [[[[[l x0] ξi] d'] g'] idx]. simpl. apply _.
  Qed.
  Next Obligation.
    intros. destruct x as [[[[[l x0] ξi] d'] g'] idx]. simpl.
    iIntros "($ & $ & $ & $ & $ & _)".
  Qed.
  Next Obligation.
    intros. destruct x as [[[[[l x0] ξi] d'] g'] idx]. simpl. apply _.
  Qed.
  Next Obligation.
    intros 𝔄 κ κ' ty κ0 κ1 x n d g tid. destruct x as [[[[[l x0] ξi] d'] g'] idx]. simpl.
    iIntros "_ ($ & $ & $ & %Le & $)". iPureIntro; lia.
  Qed.
  Next Obligation.
    intros 𝔄 κ κ' ty κ0 d g d1 g1 x tid ??. destruct x as [[[[[l x0] ξi] d'] g'] idx]. simpl.
    iIntros "($ & $ & $ & %Le & $)". iPureIntro; lia.
  Qed.
  Next Obligation.
    intros 𝔄 κ κ' ty E κ0 x d g tid G ??. destruct x as [[[[[l x0] ξi] d'] g'] idx]. simpl.
    iIntros "_ _ #Pers _ G _ !>". iApply step_fupdN_full_intro. by iFrame.
  Qed.
  Next Obligation.
    intros 𝔄 κ κ' ty κ0 x n d g tid R. destruct x as [[[[[l x0] ξi] d'] g'] idx]. simpl.
    iIntros "#LFT #Incl0 (#Inclκ & #Inclκ' & _ & [%Le1 %Le2] & #Pt & #Shr & #TokG)".
    iAssert (κ0 ⊑ κ')%I as "#Hκ0κ'".
    { iApply (llftl_incl_trans with "Incl0"). iApply llftl_intersect_incl_l. }
    iAssert (κ' ⊑ ty_lft ty)%I as "#Incl'".
    { iApply (llftl_incl_trans with "Inclκ' Inclκ"). }
    iDestruct (ty_shr_guard_proph ty κ' x0 n d' g' tid R with "LFT Incl' Shr") as "GP".
    iApply (bi.laterN_le (d' * (g' + 2))). { nia. }
    iNext. iIntros "#Rκ".
    iAssert (R &&{↑NllftG; n}&&> @[κ'])%I as "#Rκ'".
    { iApply (guards_transitive_left with "Rκ Hκ0κ'"). }
    iDestruct ("GP" with "Rκ'") as "#GP'".
    iDestruct (proph_grd_mono _ _ (n + (d+1)*(g+1)) with "GP'") as "#GP''"; [nia|].
    iApply (proph_grd_eq _ _ (λ π, (vπ x0 π, (π (uniq_prvar x0 ξi)).1)));
      [intros π; rewrite ?vπ_uniq_bor; done|].
    iApply (proph_grd_pair with "GP''").
    iApply (proph_grd_map _ _ fst (λ π, π (uniq_prvar x0 ξi))).
    iPoseProof (proph_grd_tok R (n + (d+1)*(g+1)) (uniq_prvar x0 ξi) with "[]") as "T".
    { iApply (lguards_weaken_later _ _ _ (n + 1)); [nia|].
      iApply (guards_transitive_additive with "Rκ' TokG"). }
    iExact "T".
  Qed.
  Next Obligation.
    intros 𝔄 κ κ' ty x d g tid. destruct x as [[[[[l x0] ξi] d'] g'] idx]. simpl. auto.
  Qed.
  Next Obligation.
    intros. destruct x as [[[[[l x0] ξi] d'] g'] idx]. simpl.
    iIntros "($ & $ & $ & $ & $ & _)".
  Qed.
  Next Obligation.
    intros 𝔄 κ κ' ty E κ0 x d g tid G ??. destruct x as [[[[[l x0] ξi] d'] g'] idx]. simpl.
    iIntros "_ _ _ G R !>". iApply step_fupdN_full_intro. iModIntro.
    iDestruct "R" as "(#A & #B & #C & #D & #V & R)". iFrame "G". iSplitR; [by iFrame "#"|].
    iIntros "_ !> !>". by iFrame "#∗".
  Qed.
  Next Obligation. solve_vt_nil. Qed.
End reserved_uniq.

Notation "&rsv{ κ , κ' }" := (reserved_uniq_ty κ κ') (format "&rsv{ κ ,  κ' }")
  : lrust_type_scope.

Section reserved_uniq_rules.
  Context `{!typeG Σ}.

  (** When [κ'] ends, the reservation becomes the unique borrow, at the same value: the
      inheritance gives back its body. *)
  Lemma unblock_tctx_reserved_uniq {𝔄 𝔄l 𝔄l'} E L κ κ' (ty: type 𝔄) p
      (T: tctx 𝔄l) (T': tctx 𝔄l') f :
    unblock_tctx E L κ' T T' f →
    unblock_tctx E L κ' (p ◁ᵥ &rsv{κ, κ'} ty +:: T) (p ◁ᵥ &uniq{κ} ty +:: T')
      (λ π '(a -:: xl), λ '(a' -:: xl'), a' = a ∧ f π xl xl').
  Proof.
    iIntros (Un ?? [a xl] ?) "LFT LCNT TIME PROPH UNIQ E L G #†κ /=[p T]".
    iDestruct "p" as (v Hp w d fv [Hv Hfv]) "(Cells & ⧖' & Gho)".
    destruct a as [[[[[l x0] ξi] d'] g'] idx].
    iDestruct "Gho" as "(#Inclκ & _ & %Hvv & %Le & _ & Inh)".
    iMod (fupd_mask_mono with "(Inh †κ)") as "Body"; [solve_ndisj|].
    iMod (Un with "LFT LCNT TIME PROPH UNIQ E L G †κ T") as (d0 xl') "[⧖ Upd]". iModIntro.
    iExists d0, ((l, x0, ξi, d', g', idx) -:: xl'). iFrame "⧖". iApply (step_fupdN_wand with "Upd").
    iIntros "!> >($ & $ & Obs) !>". iSplitR "Obs".
    - iExists v. iSplit; [done|]. iExists w, d, fv. iFrame "Cells ⧖'". iSplit; [done|].
      by iFrame "Inclκ Body".
    - iApply (proph_obs_impl with "Obs"). done.
  Qed.

  (** The reservation can read: it gives a shared reference to the current value of the
      referent at [κ'] (with the same MiniRust value). *)
  Lemma tctx_reserved_uniq_shr {𝔄} E L κ κ' (ty: type 𝔄) p :
    tctx_incl E L +[p ◁ᵥ &rsv{κ, κ'} ty] +[p ◁ᵥ &rsv{κ, κ'} ty; p ◁ᵥ &shr{κ'} ty]
      (λ post '-[a], post -[a; (uniq_bor_loc a, uniq_bor_current a)]).
  Proof.
    split; [by intros ??? [?[]]|].
    iIntros (??[a[]]???) "_ _ _ _ _ _ $ /=[p _] Obs !>".
    iDestruct (tctx_val_elim with "p") as "(%v & %Hp & %w & %d & [-> %Hw] & #⧖ & Gho)".
    destruct a as [[[[[l x0] ξi] d'] g'] idx].
    iDestruct (ty_gho_pers_impl with "Gho") as "#Pers".
    iDestruct "Pers" as "(_ & _ & %Hvv & [%Le1 %Le2] & #Pt & #Shr & _)".
    iExists -[(l, x0, ξi, d', g', idx); (l, x0)]. iFrame "Obs". iSplitL "Gho".
    { by iApply (tctx_val_intro with "⧖ Gho"). }
    iSplitL; [|done].
    iApply (tctx_val_intro with "⧖ [] "); [done| |].
    { by rewrite -ty_val_eq /= -Hw -ty_val_eq. }
    destruct d as [|d]; [lia|]. rewrite /= /by_succ. iSplit; [done|]. iSplit.
    { iApply (shr_ty_own_mono with "Pt"). lia. }
    iApply (ty_shr_depth_mono with "Shr"); lia.
  Qed.
End reserved_uniq_rules.
