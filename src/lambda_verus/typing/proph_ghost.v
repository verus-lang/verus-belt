From lrust.typing Require Export type.
From lrust.typing Require Import programs value_ctx ghost shr_bor lft_contexts uniq_cmra.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅 ℭ 𝔇: syn_type.

(** * Prophecy variables of ghost values

[proph_ghost_ty 𝔄] is vstd's [ProphecyGhost<T>] (for [T] of the syntactic type [𝔄]): a
tracked, zero-sized prophecy variable of a ghost value of [𝔄]. Its indep value [x] is a
witness of the inhabitation of [~~𝔄] and the id of the variable [pg_var x] (of the
syntactic type [ghostₛ 𝔄], [proph_ghost_prvar]); its value [vπ x π] is the value of the
variable, [π (pg_var x)] ([proph_ghost_value]: vstd's prophetic [value]). It owns the token
of the variable (and its trivial constraint); its sharing predicate at [κ] is a guard of the
token by [@[κ]], so that the value of a shared one can be a dependency of the resolution of
another one. The variable is resolved to a ghost value ([typed_proph_ghost_resolve]) or to a
function of the values of other ones, through shared references
([typed_proph_ghost_resolve_dependent], [..._2], [..._3]). *)

Section proph_ghost.
  Context `{!typeG Σ}.

  (** The prophecy variable of a value of [proph_ghostₛ 𝔄]. *)
  Definition pg_var {𝔄} (x: ~~(proph_ghostₛ 𝔄)) : proph_var := proph_ghost_prvar x.1 x.2.

  (** The value of a prophecy variable of a ghost value (vstd's [value]) is the value of its
      variable. *)
  Lemma proph_ghost_value {𝔄} (x: ~~(proph_ghostₛ 𝔄)) π : vπ x π = π (pg_var x).
  Proof. done. Qed.

  Lemma proph_ghost_ξl {𝔄} (x: ~~(proph_ghostₛ 𝔄)) : ξl x = [pg_var x].
  Proof. done. Qed.

  Definition proph_ghost_own {𝔄} (x: ~~(proph_ghostₛ 𝔄)) : iProp Σ :=
    1:[pg_var x] ∗ proph_constr (pg_var x) (λ _, True%type).

  Program Definition proph_ghost_ty {𝔄} : type (proph_ghostₛ 𝔄) := {|
    ty_lfts := [];
    ty_E := [];
    ty_gho_pers x d g tid := True%I;
    ty_gho_own x d g tid := proph_ghost_own x;
    ty_gho_res x d g tid := proph_ghost_own x;
    ty_meta := syn_meta _; ty_val := syn_val; ty_meta_eq := eq_refl; ty_val_eq _ := eq_refl;
    ty_fval := syn_fval; ty_fval_eq _ := eq_refl;
    ty_shr κ x d g tid := (@[κ] &&{↑NllftG; g+1}&&> 1:[pg_var x])%I;
  |}%I.
  Next Obligation. intros. iIntros "H". iFrame "H". iIntros "$". Qed.
  Next Obligation. intros. iIntros. done. Qed.
  Next Obligation. intros. iIntros. done. Qed.
  Next Obligation.
    intros. iIntros "#Incl #G".
    iApply (lguards_weaken_later _ _ _ (n + (g + 1))); [lia|].
    iApply (guards_transitive_additive with "Incl G").
  Qed.
  Next Obligation.
    intros. iIntros "#G". iApply (lguards_weaken_later with "G"). lia.
  Qed.
  Next Obligation.
    intros. iIntros "#LFT _ _ _ G Bor".
    iMod (llftl_bor_guard with "LFT Bor") as "#Gb"; [solve_ndisj|].
    iModIntro. iApply step_fupdN_intro; [done|]. iIntros "!> !>". iFrame "G".
    iApply (lguards_weaken_later _ _ _ 1); [lia|]. iApply (guards_weaken_rhs_sep_l with "Gb").
  Qed.
  Next Obligation.
    intros. iIntros "_ _ #G". iApply bi.laterN_intro. iIntros "#R".
    iDestruct (guards_transitive_additive with "R G") as "RG".
    iApply proph_grd_mono; [|iApply (proph_grd_tok with "RG")]. nia.
  Qed.
  Next Obligation. intros. iIntros "$". Qed.
  Next Obligation. by iIntros. Qed.
  Next Obligation.
    intros. iIntros "#LFT _ _ G P".
    iMod (llftl_borrow _ κ with "LFT [P]") as "[Bor Inh]"; [solve_ndisj|iNext; iExact "P"|].
    iMod (llftl_bor_guard with "LFT Bor") as "#Gb"; [solve_ndisj|].
    iModIntro. iApply step_fupdN_intro; [done|]. iIntros "!> !>". iFrame "G Inh".
    iApply (lguards_weaken_later _ _ _ 1); [lia|]. iApply (guards_weaken_rhs_sep_l with "Gb").
  Qed.
  Next Obligation. solve_vtable_nil. Qed.
  Next Obligation. solve_ty_check_triv. Qed.

  Global Instance proph_ghost_send {𝔄} : Send (@proph_ghost_ty 𝔄).
  Proof. done. Qed.

  Global Instance proph_ghost_sync {𝔄} : Sync (@proph_ghost_ty 𝔄).
  Proof. done. Qed.

  Lemma proph_ghost_resolve {𝔄} E L : resolve E L (@proph_ghost_ty 𝔄) (const (const True)).
  Proof. apply resolve_just. Qed.

  Global Instance proph_ghost_res_own {𝔄} : ResOwn (@proph_ghost_ty 𝔄).
  Proof. done. Qed.

  (** The resolution of the variable of [x] to a prophecy [wπ] that depends on variables
      whose tokens are guarded by [G] with [n] laters (paid by [n] later credits). *)
  Lemma proph_ghost_resolve_guarded {𝔄} (x: ~~(proph_ghostₛ 𝔄)) (wπ: proph (~~𝔄)) ζl G n :
    wπ ./ ζl →
    proph_ctx -∗ (∀ ζ, ⌜ζ ∈ ζl⌝ -∗ G &&{↑NllftG; n}&&> 1:[ζ]) -∗ £ n -∗
      proph_ghost_own x -∗ G ={⊤}=∗ ⟨π, vπ x π = wπ π⟩ ∗ G.
  Proof.
    iIntros (Dep) "#PROPH #Gs £ [ξ #C] G".
    iDestruct (combine_guard_proph_vars with "Gs") as "#Gt".
    iApply (proph_resolve_guarded ⊤ (↑NllftG) n G (pg_var x) wπ _ 1
      with "PROPH Gt £ C [] ξ G").
    - apply prophN_sub_NllftG.
    - set_solver.
    - by apply indep_remove_dupes.
    - by iApply proph_obs_true.
  Qed.

  (** The ownership of a value at the MiniRust value [()] of a ghost operation. *)
  Local Lemma proph_ghost_val_own {𝔄} tid (x: ~~(proph_ghostₛ 𝔄)) :
    proph_ghost_own x ==∗ tctx_elt_interp tid (MLitV (VTuple []) ◁ᵥ proph_ghost_ty) x.
  Proof.
    iIntros "O". iMod persistent_time_receipt_0 as "⧖". rewrite tctx_val_val.
    iExists 0%nat. by iFrame.
  Qed.

  (** A shared reference to a prophecy variable of a ghost value at an alive lifetime gives
      a guard of its token by the lifetime context, with [S d] laters for the depth [d] of
      the reference. *)
  Local Lemma proph_ghost_shr_guard {𝔄} E L κ tid p (y: ~~(at_thin_ptrₛ (proph_ghostₛ 𝔄))) :
    lctx_lft_alive E L κ →
    lcnt_ctx -∗ elctx_interp E -∗ llctx_interp L -∗
    tctx_elt_interp tid (p ◁ᵥ &shr{κ} proph_ghost_ty) y -∗
      ∃ d, ⧖d ∗ (llctx_interp L &&{↑NllftG; S d}&&> 1:[pg_var y.2]) ∗ llctx_interp L ∗
        tctx_elt_interp tid (p ◁ᵥ &shr{κ} proph_ghost_ty) y.
  Proof.
    iIntros (Alv) "#LCNT #E L p".
    iDestruct (tctx_val_elim with "p") as (vp Hp w d [-> Hw]) "[#⧖ #Own]".
    iDestruct (Alv with "LCNT L E") as "#Alv".
    destruct d as [|d]; [done|]. iPoseProof "Own" as "(_ & _ & _ & Shr)".
    iExists (S d). iSplitR; [done|]. iSplitR; [|iFrame "L p"].
    iApply (lguards_weaken_later _ _ _ (0 + (S d + 1))); [lia|].
    iApply (guards_transitive_additive with "Alv Shr").
  Qed.

  (** A fresh prophecy variable of a ghost value of [𝔄] (vstd's [new]), given a witness [w]
      of the inhabitation of [~~𝔄]: its value is arbitrary. *)
  Lemma typed_proph_ghost_new {𝔄} E L I (w: ~~𝔄) :
    typed_instr E L I +[] GhostOp (λ v, +[v ◁ᵥ @proph_ghost_ty 𝔄])
      (λ post '-[], λ mask π, ∀ x, post -[x] mask π).
  Proof.
    apply typed_instr_ghost_op.
    iIntros (tid post mask iκs []) "_ _ _ #PROPH _ _ $ $ _ #Obs _ _".
    iMod (proph_intro (proph_ghost_tyi w) ∅ with "PROPH") as (i) "(_ & ξ & C)"; [solve_ndisj|].
    iMod (proph_ghost_val_own tid ((w, i) : ~~(proph_ghostₛ 𝔄)) with "[$ξ $C]") as "X".
    iModIntro. iExists -[(w, i)]. iFrame "X".
    iApply (proph_obs_impl with "Obs"). intros π Ha. apply Ha.
  Qed.

  (** The resolution to a ghost value (vstd's [resolve]): the variable is consumed. *)
  Lemma typed_proph_ghost_resolve {𝔄} E L I p1 p2 (ty: type 𝔄) :
    typed_instr E L I +[p1 ◁ᵥ @proph_ghost_ty 𝔄; p2 ◁ᵥ ghost_ty ty] GhostOp (λ _, +[])
      (λ post '-[x; v], λ mask π, vπ x π = v → post -[] mask π).
  Proof.
    apply typed_instr_ghost_op.
    iIntros (tid post mask iκs [x [v []]]) "_ _ _ #PROPH _ _ $ $ [p1 _] #Obs _ _".
    iDestruct (tctx_val_elim with "p1") as (vp Hp w d [-> Hw]) "[_ O]".
    iMod (lc_zero) as "£".
    iMod (proph_ghost_resolve_guarded x (λ _, v) [] True%I 0 with "PROPH [] £ O [//]")
      as "[#Res _]"; [done| |].
    { iIntros (ζ Hζ). by apply elem_of_nil in Hζ. }
    iModIntro. iExists -[]. iSplit; [done|].
    iCombine "Obs Res" as "O". iApply (proph_obs_impl with "O"). intros π [Ha Hb]. by apply Ha.
  Qed.

  (** The resolution to a function of the value of another variable, borrowed shared at an
      alive lifetime (vstd's [resolve_dependent]). *)
  Lemma typed_proph_ghost_resolve_dependent {𝔄 𝔅} E L I κ p1 p2 (f: ~~𝔅 → ~~𝔄) :
    lctx_lft_alive E L κ →
    typed_instr E L I
      +[p1 ◁ᵥ @proph_ghost_ty 𝔄; p2 ◁ᵥ &shr{κ} (@proph_ghost_ty 𝔅)] GhostOp
      (λ _, +[p2 ◁ᵥ &shr{κ} (@proph_ghost_ty 𝔅)])
      (λ post '-[x; y], λ mask π, vπ x π = f (@vπ (proph_ghostₛ 𝔅) y.2 π) → post -[y] mask π).
  Proof.
    intros Alv. apply typed_instr_ghost_op.
    iIntros (tid post mask iκs [x [y []]]) "_ #LCNT #TIME #PROPH _ #E L $ (p1 & p2 & _) #Obs ⧗ _".
    iDestruct (tctx_val_elim with "p1") as (vp Hp w d [-> Hw]) "[_ O]".
    iDestruct (proph_ghost_shr_guard with "LCNT E L p2") as (d2) "(#⧖ & #G & L & p2)";
      [done|].
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗ ⧖") as "[_ £]";
      [solve_ndisj|].
    iDestruct (lc_weaken (S d2) with "£") as "£"; [unfold advance_credits; nia|].
    iMod (proph_ghost_resolve_guarded x (λ π, f (@vπ (proph_ghostₛ 𝔅) y.2 π)) [pg_var y.2] _ (S d2)
      with "PROPH [] £ O L") as "[#Res L]".
    { apply proph_dep_constr, proph_dep_one. }
    { iIntros (ζ ->%elem_of_list_singleton). done. }
    iModIntro. iExists -[y]. iFrame "L". iSplitL; [by iFrame|].
    iCombine "Obs Res" as "O". iApply (proph_obs_impl with "O"). intros π [Ha Hb]. by apply Ha.
  Qed.

  (** The resolution to a function of the values of two other variables (vstd's
      [resolve_dependent_2]; they may be the same variable). *)
  Lemma typed_proph_ghost_resolve_dependent_2 {𝔄 𝔅 ℭ} E L I κ1 κ2 p1 p2 p3
      (f: ~~𝔅 → ~~ℭ → ~~𝔄) :
    lctx_lft_alive E L κ1 → lctx_lft_alive E L κ2 →
    typed_instr E L I
      +[p1 ◁ᵥ @proph_ghost_ty 𝔄; p2 ◁ᵥ &shr{κ1} (@proph_ghost_ty 𝔅);
        p3 ◁ᵥ &shr{κ2} (@proph_ghost_ty ℭ)] GhostOp
      (λ _, +[p2 ◁ᵥ &shr{κ1} (@proph_ghost_ty 𝔅); p3 ◁ᵥ &shr{κ2} (@proph_ghost_ty ℭ)])
      (λ post '-[x; y; z], λ mask π,
        vπ x π = f (@vπ (proph_ghostₛ 𝔅) y.2 π) (@vπ (proph_ghostₛ ℭ) z.2 π) → post -[y; z] mask π).
  Proof.
    intros Alv1 Alv2. apply typed_instr_ghost_op.
    iIntros (tid post mask iκs [x [y [z []]]])
      "_ #LCNT #TIME #PROPH _ #E L $ (p1 & p2 & p3 & _) #Obs ⧗ _".
    iDestruct (tctx_val_elim with "p1") as (vp Hp w d [-> Hw]) "[_ O]".
    iDestruct (proph_ghost_shr_guard with "LCNT E L p2") as (d2) "(#⧖2 & #G2 & L & p2)";
      [done|].
    iDestruct (proph_ghost_shr_guard with "LCNT E L p3") as (d3) "(#⧖3 & #G3 & L & p3)";
      [done|].
    iAssert (⧖(d2 `max` d3))%I as "#⧖".
    { rewrite persistent_time_receipt_sep. iFrame "⧖2 ⧖3". }
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗ ⧖") as "[_ £]";
      [solve_ndisj|].
    iDestruct (lc_weaken (S (d2 `max` d3)) with "£") as "£"; [unfold advance_credits; nia|].
    iMod (proph_ghost_resolve_guarded x (λ π, f (@vπ (proph_ghostₛ 𝔅) y.2 π) (@vπ (proph_ghostₛ ℭ) z.2 π))
      [pg_var y.2; pg_var z.2] _ (S (d2 `max` d3)) with "PROPH [] £ O L") as "[#Res L]".
    { apply (proph_dep_constr2 f _ _ [pg_var y.2] [pg_var z.2]); apply proph_dep_one. }
    { iIntros (ζ Hζ). rewrite elem_of_cons elem_of_list_singleton in Hζ.
      destruct Hζ as [->| ->].
      - iApply (lguards_weaken_later with "G2"). lia.
      - iApply (lguards_weaken_later with "G3"). lia. }
    iModIntro. iExists -[y; z]. iFrame "L". iSplitL; [by iFrame|].
    iCombine "Obs Res" as "O". iApply (proph_obs_impl with "O"). intros π [Ha Hb]. by apply Ha.
  Qed.

  (** The resolution to a function of the values of three other variables (vstd's
      [resolve_dependent_3], which vstd derives from [resolve_dependent_2]; here from the
      same resolution lemma [proph_ghost_resolve_guarded]). *)
  Lemma typed_proph_ghost_resolve_dependent_3 {𝔄 𝔅 ℭ 𝔇} E L I κ1 κ2 κ3 p1 p2 p3 p4
      (f: ~~𝔅 → ~~ℭ → ~~𝔇 → ~~𝔄) :
    lctx_lft_alive E L κ1 → lctx_lft_alive E L κ2 → lctx_lft_alive E L κ3 →
    typed_instr E L I
      +[p1 ◁ᵥ @proph_ghost_ty 𝔄; p2 ◁ᵥ &shr{κ1} (@proph_ghost_ty 𝔅);
        p3 ◁ᵥ &shr{κ2} (@proph_ghost_ty ℭ); p4 ◁ᵥ &shr{κ3} (@proph_ghost_ty 𝔇)] GhostOp
      (λ _, +[p2 ◁ᵥ &shr{κ1} (@proph_ghost_ty 𝔅); p3 ◁ᵥ &shr{κ2} (@proph_ghost_ty ℭ);
              p4 ◁ᵥ &shr{κ3} (@proph_ghost_ty 𝔇)])
      (λ post '-[x; y; z; u], λ mask π,
        vπ x π = f (@vπ (proph_ghostₛ 𝔅) y.2 π) (@vπ (proph_ghostₛ ℭ) z.2 π) (@vπ (proph_ghostₛ 𝔇) u.2 π) → post -[y; z; u] mask π).
  Proof.
    intros Alv1 Alv2 Alv3. apply typed_instr_ghost_op.
    iIntros (tid post mask iκs [x [y [z [u []]]]])
      "_ #LCNT #TIME #PROPH _ #E L $ (p1 & p2 & p3 & p4 & _) #Obs ⧗ _".
    iDestruct (tctx_val_elim with "p1") as (vp Hp w d [-> Hw]) "[_ O]".
    iDestruct (proph_ghost_shr_guard with "LCNT E L p2") as (d2) "(#⧖2 & #G2 & L & p2)";
      [done|].
    iDestruct (proph_ghost_shr_guard with "LCNT E L p3") as (d3) "(#⧖3 & #G3 & L & p3)";
      [done|].
    iDestruct (proph_ghost_shr_guard with "LCNT E L p4") as (d4) "(#⧖4 & #G4 & L & p4)";
      [done|].
    iAssert (⧖(d2 `max` d3 `max` d4))%I as "#⧖".
    { rewrite !persistent_time_receipt_sep. iFrame "⧖2 ⧖3 ⧖4". }
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗ ⧖") as "[_ £]";
      [solve_ndisj|].
    iDestruct (lc_weaken (S (d2 `max` d3 `max` d4)) with "£") as "£";
      [unfold advance_credits; nia|].
    iMod (proph_ghost_resolve_guarded x (λ π, f (@vπ (proph_ghostₛ 𝔅) y.2 π) (@vπ (proph_ghostₛ ℭ) z.2 π) (@vπ (proph_ghostₛ 𝔇) u.2 π))
      [pg_var y.2; pg_var z.2; pg_var u.2] _ (S (d2 `max` d3 `max` d4))
      with "PROPH [] £ O L") as "[#Res L]".
    { apply (proph_dep_constr3 f _ _ _ [pg_var y.2] [pg_var z.2] [pg_var u.2]);
        apply proph_dep_one. }
    { iIntros (ζ Hζ). rewrite !elem_of_cons elem_of_nil in Hζ.
      destruct Hζ as [->|[->|[->|[]]]].
      - iApply (lguards_weaken_later with "G2"). lia.
      - iApply (lguards_weaken_later with "G3"). lia.
      - iApply (lguards_weaken_later with "G4"). lia. }
    iModIntro. iExists -[y; z; u]. iFrame "L". iSplitL; [by iFrame|].
    iCombine "Obs Res" as "O". iApply (proph_obs_impl with "O"). intros π [Ha Hb]. by apply Ha.
  Qed.
End proph_ghost.

Global Hint Resolve proph_ghost_resolve : lrust_typing.
