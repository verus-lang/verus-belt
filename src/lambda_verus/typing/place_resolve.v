(** * Resolving and dropping places

  This file adds general rules for giving up a place element (see
  [design_docs/verus-belt-phase3-design.md], section "Resolve and drop").

  The resolution of a place to a readable state (any context, the root unique borrow
  included) is [type_resolve_place_instr] of [place_res_rslv.v]; giving up the resolved
  place afterwards is forgetting it ([tctx_incl_resolve_head]). This file has the program
  steps paid by later credits ([ctask], [skipn]) used by it, and:

  ** Places rooted at a unique borrow

  [tctx_drop_vplace_uniq] gives up [p ◁ₗ{κ} lt] (a place rooted at the value of a unique
  borrow, [vplace.v]) whose leaves are blocked or of prophecy-independent types
  ([lty_blk_plain]), without a program step: the prophecy variable of the borrow is
  pre-resolved, through its reservation, to the current value of the place (the blocked
  leaves at the final values of their reborrows). With other unblocked leaves, the place is
  given up in a step by [type_giveup_vplace_uniq_instr] ([place_res_rslv.v]).

  ** Places rooted at an owned location

  [lty_resolve] resolves a place [p ◁ₗown{n} lt], with a resolution condition per unblocked leaf ([lty_resolve], from [resolve] of
  the leaf's type; moved-out leaves [Moved ty] and uninitialized leaves [OfTy (↯ n)] need
  nothing; the rules for structs, owned pointers and the slice place types are instances of
  those of [lty_rslv], below); blocked and shared-blocked
  leaves are forgotten (their lender keeps the borrow, and gets the contents back at the
  end of the lifetime). [type_drop_oplace_instr] frees the memory of the place and,
  recursively, the pointees of its unfolded owned pointers ([OwnPtrLty], [drop_boxes]),
  resolving the leaves as above, for places none of whose leaves (outside the pointees) is
  blocked or shared ([lty_freeb]): the memory of such a leaf is lent, so it must not be
  freed (a pointee with a blocked leaf is leaked instead, [own_freeb]). The pointee of a box
  node may be unsized (a slice place, possibly split or with moved-out elements, or a struct
  with an unsized tail): its block has the size of its value, computed at runtime from the
  metadata of the wide pointer in memory ([size_expr], MiniRust's [ComputeSize]); an owned place
  of an unsized type is dropped by [type_drop_oplace_fat_instr]
  ([design_docs/nested-box-slice-places.md]). Owned pointers in
  unblocked leaves ([OfTy (own_ty …)]) are resolved by their type and their pointees
  leaked. [type_uninit_oplace_instr] is the same, but keeps the
  memory of the place, as an uninitialized place [OfTy (↯ n)] (e.g. a box whose fields have
  all been moved out, to be re-used).

  ** Places below shared references

  These are plain [p ◁ &shr{κ} ty] elements (see [place_shr.v]); they are dropped as
  any element ([resolve_just]). *)

From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From lrust.lang Require Import proofmode.
From lrust.lang.lib Require Import new_delete.
From lrust.util Require Import update.
From lrust.typing Require Export type ltype lpath place_own pctx_xacc.
From lrust.typing Require Import type_context programs lft_contexts uniq_util uniq_bor own shr_bor bytes_layout value_ctx unit uninit freeable_util gmb_cells pctx_retype.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅: syn_type.

(** * Tasks paid by later credits, one batch per program step *)

Section ctask.
  Context `{!typeG Σ}.

  (** [ctask c k R]: [R] can be obtained given [k] batches of [c] later credits. *)
  Fixpoint ctask (c k: nat) (R: iProp Σ) : iProp Σ :=
    match k with
    | O => |={⊤}=> R
    | S k => |={⊤}=> (£c -∗ ctask c k R)
    end%I.

  Lemma ctask_fupd c k R : (|={⊤}=> ctask c k R) ⊢ ctask c k R.
  Proof. destruct k; simpl; iIntros ">$". Qed.

  Lemma ctask_mono c k R R' : (R ={⊤}=∗ R') -∗ ctask c k R -∗ ctask c k R'.
  Proof.
    induction k as [|k IH]; simpl; iIntros "W >T"; [by iApply "W"|].
    iIntros "!> £". iApply (IH with "W"). by iApply "T".
  Qed.

  Lemma ctask_sep c k1 k2 R1 R2 :
    ctask c k1 R1 -∗ ctask c k2 R2 -∗ ctask c (k1 + k2) (R1 ∗ R2).
  Proof.
    induction k1 as [|k1 IH]; simpl.
    - iIntros "R1 T2". iApply (ctask_mono with "[R1] T2"). iIntros "R2". iMod "R1". by iFrame.
    - iIntros "T1 T2". iMod "T1". iIntros "!> £". iApply (IH with "[T1 £] T2"). by iApply "T1".
  Qed.

  (** A sequence of [k] program steps. *)
  Fixpoint skipn (k: nat) : expr :=
    match k with O => #☠ | S k => Skip;; skipn k end%E.

  Global Instance skipn_closed k : Closed [] (skipn k).
  Proof. induction k; simpl; [done|]. by apply _. Qed.

  (** Each step gives a batch of later credits (from the persistent time receipt). *)
  Lemma wp_skipn_ctask k c D R Φ :
    c ≤ advance_credits D →
    time_ctx -∗ ⧖D -∗ ctask c k R -∗ (R -∗ Φ #☠) -∗ WP skipn k {{ Φ }}.
  Proof.
    iIntros (Hc) "#TIME ⧖ T HΦ". iInduction k as [|k IH] forall (D Hc); simpl.
    - iMod "T". iApply wp_value. by iApply "HΦ".
    - iMod "T". wp_bind Skip.
      iApply (wp_persistent_time_receipt with "TIME ⧖"); [solve_ndisj|].
      iIntros "£ ⧖S". wp_let. wp_let.
      iApply ("IH" $! (S D) with "[] ⧖S [T £] HΦ").
      { iPureIntro. etrans; [done|]. apply advance_credits_mono. lia. }
      iApply "T". by iApply (lc_weaken with "£").
  Qed.
End ctask.

(** * Resolving a place rooted at a unique borrow value

  A place [p ◁ₗ{κ} lt], i.e. [p ◁ₗ UniqLty lt κ] ([vplace.v]): the root is the node value
  of the borrow ([uniq_nval]), whose referent is in [Uniq κ] mode. *)

Section vplace_uniq.
  Context `{!typeG Σ}.

  (** A compound body at a leaf refinement (that of a blocked leaf, [uniq_blocked_uniq]): the
      prophecy variable of the borrow is pre-resolved, through its reservation, to the
      denotation of the refinement (the final value of the reborrow of a blocked leaf), which
      depends only on the reserved variables. *)
  Lemma cpd_leaf_preresolve {𝔄} κ ξi (ty: type 𝔄) p node lr d g tid l (x: ~~𝔄) G :
    Timeless G → (∀ ζl, place_rfn_rsv lr ζl → place_rfn_den lr ./ ζl) →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[κ]) -∗ G -∗
    cpd_own κ ξi ty p node (inl lr) d g tid l ={⊤}=∗
      ⟨π, (π (uniq_prvar x ξi)).1 = place_rfn_den lr π⟩ ∗ G.
  Proof.
    iIntros (? Hlr) "#LFT #PROPH #UNIQ #Gκ G U".
    iDestruct "U" as (x₀' κp γ γf idx' ζl)
      "(#Inclp & %Hr & %Hcm & _ & Tok & [%tπ0 [Gh _]] & Tf & ⧗o & #Bor)".
    iMod (cpd_rtok_rsv with "LFT PROPH UNIQ Gκ G Tok Bor") as "[Tok G]"; [solve_ndisj|].
    set r : prfn 𝔄 := inl lr.
    have Hdep: prfn_den r ./ ζl.
    { rewrite prfn_rsv_inl in Hr. intros π π' Heq. rewrite /r !prfn_den_inl. by apply (Hlr ζl). }
    iMod (proph_idx_bor_gen_preresolve_rsv ⊤ κ (uniq_prvar x₀' ξi) (uniq_cell x₀' d g γ) idx'
      ζl _ (λ uπ, ∀ π, (uπ π).1 = prfn_den r π) G
      with "LFT PROPH UNIQ Gκ [Gh Tf] G Tok Bor") as (uπ Huπ) "[#Obs' $]"; [solve_ndisj| |].
    { iIntros (wπ) "#Ow Body".
      iDestruct (bi.later_or with "Body") as "[Body|[>Tf' _]]"; last first.
      { iDestruct (cpd_tok_excl with "Tf Tf'") as "[]". }
      rewrite cpd_body_cell.
      iMod (bi.later_exist_except_0 with "Body") as (p1) "Body".
      iMod (bi.later_exist_except_0 with "Body") as (r1) "Body".
      iMod (bi.later_exist_except_0 with "Body") as (t1) "(Ok & >%Hb1 & >%Hw & >%Hbd & >Gh' & Upd)".
      iDestruct (ghost_var_agree with "Gh Gh'") as %(<- & <- & ->)%lstate_t_inj.
      iModIntro. iExists (λ π, (prfn_den r π, (bt_bytes (t1 π), (1%positive, (1%positive, 1%positive))))).
      iSplit.
      { iPureIntro. intros π π' Heq.
        by rewrite /= (Hdep π π' Heq) ((proj1 Hbd) ζl Hr π π' Heq). }
      iSplit; [iPureIntro; intros π; done|].
      iSplitR.
      { iApply (proph_obs_impl with "Ow")=> π Hcs. eapply pc_cstr_uniq_ext; [| |exact Hcs];
          first [done|by rewrite /= Hw|by rewrite /= Hb1]. }
      iNext. iLeft. rewrite cpd_body_cell. iExists _, _, t1. iFrame "Ok Gh' Upd".
      iPureIntro. split_and!; first [exact Hbd|intros π; done|done]. }
    iModIntro. iApply (proph_obs_impl with "Obs'")=> π Heq.
    rewrite (uniq_prvar_app_irrel x x₀') Heq (Huπ π) /r prfn_den_inl. done.
  Qed.

  (** Give up the root borrow while every leaf of the referent is blocked or has a
      prophecy-independent value ([lty_blk_plain]), and the referent has no opened node
      ([lty_no_opened]): its prophecy
      variable is pre-resolved, through its reservation, to the current value of the place
      (the blocked leaves at the final values of their reborrows, the unblocked leaves at their
      current values, which go back to the lender); the denotation depends only on the
      reserved variables ([lty_blk_plain_dep]). A leaf referent (of a prophecy-independent type)
      is reserved at no variable first; a blocked one is pre-resolved to the final value of its
      reborrow ([cpd_leaf_preresolve]). The value is the denotation of the refinement of the
      body ([prfn_den]), whose byte state is pinned at the blocked leaves to the final bytes of
      their reborrows ([prfn_bpins_t], [design_docs/union-cells-and-byte-prophecies.md], §6.4,
      §13.4). *)
  Lemma tctx_drop_vplace_uniq {𝔄} E L p κ (lt: lty 𝔄) :
    lctx_lft_alive E L κ → lty_no_opened lt = true → lty_blk_plain lt →
    tctx_incl E L +[p ◁ₗ UniqLty lt κ] +[]
      (λ post '-[x], λ mask π,
        uniq_bor_future x.1 π = prfn_den (lty_rfn lt (uniq_bor_current x.1) x.2 []) π →
        post -[] mask π).
  Proof.
    intros Alv Hnb Hb. split.
    { intros ?? Eq [? []] ??. split=> H ?; apply Eq; by apply H. }
    iIntros (G tid [x []] mask post ?) "#LFT #LCNT #PROPH #UNIQ #E #GL G [T _] Obs".
    destruct x as [[[[[[l x₀] ξi] d'] g'] idx] ζm].
    iDestruct "T" as (v ? ? D) "(_ & _ & %d & %g & %Hle & -> & _ & _ & _ & _ & _ & #Incl & %d1 & %g1 & %Hle1 & Own)".
    leaf_open "GL" with "G" as "[L back]"; [set_solver|].
    iDestruct (Alv with "LCNT L E") as "#Lκ". iMod ("back" with "L") as "G".
    iDestruct (guards_transitive with "GL Lκ") as "#Gκ".
    have [Hnc|Hc] : ¬ lty_is_cpd lt ∨ lty_is_cpd lt by (destruct (lty_is_cpd_dec lt); tauto).
    { (* A leaf referent, of a prophecy-independent type. *)
      destruct lt as [ty| | | | | | | | | | | | | | | |𝔄o lto tyo κo κlo| |Aa ka Hka tya wa lta|𝔅s ELs ltss| |]; try (exfalso; apply Hnc; exact I); try done;
        try (match goal with Hn: ¬ lty_is_cpd (ShrBlocked ?lt' _) |- _ =>
          destruct (lty_ofty_case lt') as [[? ->]|Ho]; [|by exfalso; apply Hn] end); simpl in Hb.
      (* A blocked or shared-blocked referent: pre-resolved through its
         reservation. *)
      2: (iEval (rewrite /ltype_own /= /uniq_blocked_uniq /=) in "Own";
        destruct (blk_rfn x₀ ζm []) eqn:Hbr; [by iDestruct "Own" as "[]"|]).
      3: (iEval (rewrite /ltype_own /= /shr_blocked_uniq /=) in "Own"; iDestruct "Own" as "[_ Own]").
      2,3: (iMod (cpd_leaf_preresolve _ _ _ _ _ _ _ _ _ _ x₀ with "LFT PROPH UNIQ Gκ G Own")
          as "[#Obs' $]"; [first [by intros ?[??]|by intros ?????; apply Hb]|];
        iModIntro; iExists -[]; iSplit; [done|];
        iCombine "Obs Obs'" as "Obs"; iApply (proph_obs_impl with "Obs")=> π [Hπ Heq];
        apply Hπ; rewrite uniq_bor_future_eq Heq /= prfn_den_inl;
        try (match goal with Hb': blk_rfn _ _ _ = _ |- _ => rewrite Hb' end); done).
      rewrite /ltype_own /= /leaf_uniq /ofty_uniq.
      iDestruct "Own" as (x idx' ->) "(_ & %κp & %γ & _ & (Gh & Tok) & _ & #Bor)".
      iMod (proph_idx_bor_gen_reserve ⊤ κ _ _ idx' [] 1%Qp with "LFT PROPH UNIQ Gκ G [] Tok Bor")
        as "(Tok & _ & G)"; [solve_ndisj|done|].
      iMod (proph_idx_bor_gen_preresolve_rsv ⊤ κ (uniq_prvar x₀ ξi) (uniq_cell x₀ d1 g1 γ) idx'
        [] _ (λ uπ, ∀ π, (uπ π).1 = vπ x₀ π) G with "LFT PROPH UNIQ Gκ [Gh] G Tok Bor")
        as (uπ Huπ) "[#Obs' $]"; [solve_ndisj| |].
      { iIntros (wπ) "#Ow Body". rewrite !uniq_gbody_cell.
        iMod (bi.later_exist_except_0 with "Body") as (p1) "Body".
        iMod (bi.later_exist_except_0 with "Body") as (r1) "(Ok & >%Hw & >[%tπ1 Gh'] & C)".
        iDestruct (ghost_var_agree with "Gh Gh'") as %(<- & <- & <-)%lstate_t_inj.
        iMod (bi.later_exist_except_0 with "C") as (fv) "[[B >%Hfv] Lz]".
        iMod (bi.later_exist_except_0 with "B") as (fbs) "[>%Hfb B]".
        iModIntro. iExists (uniq_cellπ x₀ fbs d1 g1 γ).
        iSplit. { iPureIntro. intros π π' _. by rewrite /uniq_cellπ (Hb x₀ π π'). }
        iSplit; [done|]. iSplitR.
        { iApply (proph_obs_impl with "Ow")=> π Hcs. eapply pc_cstr_uniq_ext; [| |exact Hcs].
          - by rewrite /= (prfn_den_ok_inl_1 _ _ Hw).
          - by rewrite /= Hfb. }
        iNext. rewrite uniq_gbody_cell. iExists _, _. iFrame "Ok Gh'".
        iSplit; [iPureIntro; by apply prfn_den_ok_inl|].
        iExists fv. iFrame "Lz". iSplitL; [|done]. iExists fbs. by iFrame. }
      iModIntro. iExists -[]. iSplit; [done|].
      iCombine "Obs Obs'" as "Obs". iApply (proph_obs_impl with "Obs")=> π [Hπ Heq].
      apply Hπ. rewrite uniq_bor_future_eq Heq Huπ /= prfn_den_inl. done. }
    rewrite /ltype_own ltype_own_uniq_cpd //. iDestruct "Own" as "[[_ Own] _]".
    iDestruct "Own" as (x₀' κp γ γf idx' ζl) "(#Inclp & %Hr & %Hcm & _ & Tok & [%tπ0 [Gh _]] & Tf & ⧗o & #Bor)".
    iMod (cpd_rtok_rsv with "LFT PROPH UNIQ Gκ G Tok Bor") as "[Tok G]"; [solve_ndisj|].
    set r : prfn 𝔄 := lty_rfn lt x₀ ζm [].
    have Hdep: prfn_den r ./ ζl by apply lty_blk_plain_dep.
    iMod (proph_idx_bor_gen_preresolve_rsv ⊤ κ (uniq_prvar x₀' ξi) (uniq_cell x₀' d1 g1 γ) idx'
      ζl _ (λ uπ, ∀ π, (uπ π).1 = prfn_den r π) G
      with "LFT PROPH UNIQ Gκ [Gh Tf] G Tok Bor") as (uπ Huπ) "[#Obs' $]"; [solve_ndisj| |].
    { iIntros (wπ) "#Ow Body".
      iDestruct (bi.later_or with "Body") as "[Body|[>Tf' _]]"; last first.
      { iDestruct (cpd_tok_excl with "Tf Tf'") as "[]". }
      rewrite cpd_body_cell.
      iMod (bi.later_exist_except_0 with "Body") as (p1) "Body".
      iMod (bi.later_exist_except_0 with "Body") as (r1) "Body".
      iMod (bi.later_exist_except_0 with "Body") as (t1) "(Ok & >%Hb1 & >%Hw & >%Hbd & >Gh' & Upd)".
      iDestruct (ghost_var_agree with "Gh Gh'") as %(<- & <- & ->)%lstate_t_inj.
      (* The new controller: the denotation of the contents, which depends only on the reserved
         variables; the tree is pinned ([prfn_bok]). *)
      iModIntro. iExists (λ π, (prfn_den r π, (bt_bytes (t1 π), (1%positive, (1%positive, 1%positive))))).
      iSplit.
      { iPureIntro. intros π π' Heq.
        by rewrite /= (Hdep π π' Heq) ((proj1 Hbd) ζl Hr π π' Heq). }
      iSplit; [iPureIntro; intros π; done|].
      iSplitR.
      { iApply (proph_obs_impl with "Ow")=> π Hcs. eapply pc_cstr_uniq_ext; [| |exact Hcs];
          first [done|by rewrite /= Hw|by rewrite /= Hb1]. }
      iNext. iLeft. rewrite cpd_body_cell. iExists _, _, t1. iFrame "Ok Gh' Upd".
      iPureIntro. split_and!; first [exact Hbd|intros π; done|done]. }
    iModIntro. iExists -[]. iSplit; [done|].
    iCombine "Obs Obs'" as "Obs". iApply (proph_obs_impl with "Obs")=> π [Hπ Heq].
    apply Hπ. rewrite uniq_bor_future_eq (uniq_prvar_app_irrel x₀ x₀') Heq (Huπ π). done.
  Qed.

End vplace_uniq.

(** * Resolving places in [Owned] mode

  [lty_resolve E L lt Φ]: the [Owned m] interpretation of [lt] at the refinement of a
  value [x] can be resolved (consumed) to the condition [Φ x] on the current value, in
  [m + d*(g+1)] steps (as [resolve] for types, plus one step per owned pointer above,
  for the laters of the ghost ownership). Only unblocked leaves contribute; the other
  leaves are forgotten ([lty_resolve_just]): a blocked leaf's lender keeps its borrow,
  and a shared-blocked leaf's value is persistent. The memory owned by the place is
  given back ([lty_omem], at the metadata of the refinement: the memory of the place itself
  if no leaf is blocked, and the pointees of its owned pointers), so that it can be freed
  ([type_drop_oplace_instr]). *)

Section lty_mem.
  Context `{!typeG Σ}.

  (** The size of a place at the metadata [pm] of its position ([syn_msize]: [lty_size] for a
      sized type; [lty_sized] is in [typing/pctx_xacc.v]). *)
  Definition lty_msize {𝔄} (lt: lty 𝔄) (pm: ptr_meta) : nat := syn_msize 𝔄 pm.
  (** The length of a slice of metadata [pm]. *)
  Definition pm_slen (pm: ptr_meta) : nat := if pm is PMLen n then n else 0.

  (** The memory of a place (outside the pointees of its owned pointers) is owned, at a position
      whose metadata is given ([lty_mfreeb]: the pointee of an owned pointer, the tail of a
      struct with an unsized tail there, the parts of a slice place) or at a static position
      ([lty_freeb]: also of a sized type): no leaf is blocked or shared, no struct has its padding
      lent, no union or opened node is
      unfolded, the children at static positions (the fields of a struct but its tail, the
      payload of an enum, the elements of an [ArrayLty]) are [lty_freeb], and the tail of a
      struct has valid pointers ([syn_vsized]: not a slice of unsized elements). A slice place
      owns the memory of its elements; an unsized leaf (at a fat position) holds the root bytes
      of its value. *)
  Fixpoint lty_mfreeb {𝔄} (lt: lty 𝔄) : bool :=
    match lt with
    | @OfTy _ _ 𝔄' _ | @MaybeMoved _ _ 𝔄' _ _ => syn_vsized 𝔄'
    | OwnPtrLty _ _ | UniqLty _ _ | ShrLty _ _ | OfRes _ | ResUniqLty _ _ | Moved _ => true
    | @GStructLty _ _ 𝔄l _ u lts =>
        (if u then default true (syn_vsized <$> last 𝔄l) else true) &&
        (fix go {𝔅l} (lts: hlist lty 𝔅l) : bool :=
          match lts with
          | +[] => true
          | lt +:: lts' =>
              (if u && hnilb lts' then lty_mfreeb lt else lty_sized lt && lty_mfreeb lt) && go lts'
          end) _ lts
    | SumLty _ _ _ lt' => lty_sized lt' && lty_mfreeb lt'
    | ArrayLty _ lt' => lty_sized lt' && lty_mfreeb lt'
    (* The elements are folded first ([design_docs/slice-unfold-d8-design.md] §7.3, E9). *)
    | SliceLty lt' => lty_ofty lt'
    (* Not supported: a split at [EndLength] is joined before its memory is freed. *)
    | ConcatLty lt1 lt2 px => negb (px_end px) && lty_mfreeb lt1 && lty_mfreeb lt2
    | AsSliceLty _ _ lt' => lty_mfreeb lt'
    (* Not supported: an unfolded union is folded back before its memory is freed. *)
    | UnionLty _ _ _ => false
    | UniqBlocked _ _ | ShrBlocked _ _ | DropBlocked _ _ => false
    (* Only below unique borrows. *)
    | OpenedLty _ _ _ _ => false
    (* Not supported: a part seen as an array is seen as a slice part before its memory is
       freed. *)
    | AsArrayLty _ _ _ _ => false
    (* Not supported: an enum at any variant is freed after a case on its variant or after its
       elaborated drop. *)
    | SumAnyLty _ _ => false
    (* Not supported: a focused slice place is unfocused before its memory is freed. *)
    | SliceAtLty _ _ _ => false
    end.

  Definition lty_freeb {𝔄} (lt: lty 𝔄) : bool := lty_sized lt && lty_mfreeb lt.

  (** The fields of a struct: those at static positions are [lty_freeb], the tail [lty_mfreeb]. *)
  Definition fields_mfreeb (u: bool) : ∀ {𝔅l}, hlist lty 𝔅l → bool :=
    fix go {𝔅l} (lts: hlist lty 𝔅l) : bool :=
      match lts with
      | +[] => true
      | lt +:: lts' => (if u && hnilb lts' then lty_mfreeb lt else lty_freeb lt) && go lts'
      end.

  Lemma lty_sized_sized {𝔄} (lt: lty 𝔄) : lty_sized lt = true → syn_sized 𝔄.
  Proof. intros H. by apply Is_true_true. Qed.

  Lemma lty_freeb_sized {𝔄} (lt: lty 𝔄) : lty_freeb lt = true → syn_sized 𝔄.
  Proof. intros [H _]%andb_true_iff. by apply Is_true_true. Qed.
  Lemma lty_freeb_mfreeb {𝔄} (lt: lty 𝔄) : lty_freeb lt = true → lty_mfreeb lt = true.
  Proof. by intros [_ ?]%andb_true_iff. Qed.

  (** The pointee of an owned pointer [OwnPtrLty n lt] is freed when the place is dropped if
      its memory is owned and, for a sized pointee, its size is [n] (the block of an unsized
      pointee has the size of its value, [oroot_frm]). *)
  Definition own_freeb {𝔄} (n: nat) (lt: lty 𝔄) : bool :=
    lty_mfreeb lt && (if lty_sized lt then bool_decide (n = lty_size lt) else true).


  Lemma mem_bytes_mem_cell l n : mem_bytes l n -∗ mem_cell l n.
  Proof.
    iIntros "(%bs & Hbs & %Hbs)". iExists (MTuple [] n 1), (fv_lift (VTuple [])).
    iSplit; [iPureIntro; split; [apply mty_wf_tuple_nil; [apply is_pow2_1|apply Nat.divide_1_l]|done]|].
    iApply (gcont_of_bytes with "Hbs"). rewrite decode_value_tuple decide_True //.
  Qed.

  Lemma pad_cell_mem_cell l n : pad_cell l n -∗ mem_cell l n.
  Proof. apply mem_bytes_mem_cell. Qed.

  (** The memory owned by a place in [Owned m] mode, at the metadata [pm] of its position: the
      bytes of the place itself (unless a leaf is blocked or shared) and the memory of the
      pointees of its owned pointers that are freed by [drop_boxes]; the right to free a
      pointee is under [m] laters, as in [own_node]. The children at static positions are at
      [PMThin], if their type is sized (otherwise they own nothing here); the fields of a
      struct are at its offsets at [pm], the tail of a struct with an unsized tail at the
      metadata of the struct, the parts of a slice place at their lengths. A leaf is aligned to its type, so that a sized place is aligned to its type when
      it has no blocked leaf ([lty_omem_aligned]): [Free] checks it. *)
  Fixpoint lty_omem_gen (M: thin_ptr → nat → iProp Σ) {𝔄} (m: nat) (lt: lty 𝔄) {struct lt} :
      ptr_meta → thin_ptr → iProp Σ :=
    match lt in lty 𝔄 return ptr_meta → thin_ptr → iProp Σ with
    (* A maybe-moved leaf, as the leaf of its type (it is sized, [lty_wfg]). *)
    | @OfTy _ _ 𝔄' _ | @MaybeMoved _ _ 𝔄' _ _ => λ pm l,
        if syn_vsized 𝔄' then M l (syn_msize 𝔄' pm) ∗ ⌜thin_ptr_aligned l (syn_align 𝔄')⌝ else True
    | OfRes _ | UniqLty _ _ | ShrLty _ _ | ResUniqLty _ _ | Moved _ =>
        λ pm l, M l (lty_msize lt pm) ∗ ⌜thin_ptr_aligned l (lty_align lt)⌝
    (* The cell of a pointer of the metadata of the pointee (a fat pointer for a slice,
       [own_node]), the facts and the block of a freed pointee at that metadata. *)
    | @OwnPtrLty _ _ 𝔄' n lt' => λ _ l, ∃ (l': thin_ptr) (pm': ptr_meta), ptr_vcell l l' pm' ∗
        ⌜pm_kind pm' = syn_kind 𝔄'⌝ ∗
        if own_freeb n lt' then
          ⌜oroot_okm 𝔄' l' pm'⌝ ∗ ▷^m oroot_frm 𝔄' n pm' l' ∗ lty_omem_gen M (m + 1) lt' pm' l'
        else True
    | @GStructLty _ _ 𝔄l Lay u lts => λ pm l,
        (fix go {𝔅l} (offsets: list nat) (lts: hlist lty 𝔅l) {struct lts} : iProp Σ :=
          match lts with
          | +[] => True
          | lt +:: lts' => match offsets with
              | [] => False
              | o :: offsets' =>
                  (if u && hnilb lts' then lty_omem_gen M m lt pm (l +ₗ o)
                   else if lty_sized lt then lty_omem_gen M m lt PMThin (l +ₗ o) else True) ∗
                  go offsets' lts'
              end
          end) _ (struct_goffsets Lay u 𝔄l pm) lts ∗
        struct_vpad Lay u 𝔄l pm l
    | @SumLty _ _ 𝔄l EL tyl i lt' => λ _ l,
        enum_rest EL 𝔄l i l ∗
        if lty_sized lt' then lty_omem_gen M m lt' PMThin (l +ₗ enum_offset EL 𝔄l i) else True
    (* The elements of a slice place, at the stride of an array: the cells of folded elements,
       otherwise the memory of each element as for [ArrayLty]. *)
    | @SliceLty _ _ 𝔅 lt' => λ pm l,
        [∗ list] j ↦ _ ∈ seq 0 (pm_slen pm),
          if lty_ofty lt' then M (l +ₗ (j * syn_bsize 𝔅)%nat) (syn_bsize 𝔅)
          else if lty_sized lt' then lty_omem_gen M m lt' PMThin (l +ₗ (j * syn_bsize 𝔅)%nat)
          else True
    | @ArrayLty _ _ 𝔅 n lt' => λ pm l, ⌜pm = PMLen n⌝ ∗
        [∗ list] j ↦ _ ∈ seq 0 n,
          if lty_sized lt' then lty_omem_gen M m lt' PMThin (l +ₗ (j * syn_bsize 𝔅)%nat) else True
    | @ConcatLty _ _ 𝔅 lt1 lt2 px => λ pm l, ⌜px_ok px ∧ px_len px (pm_slen pm) ≤ pm_slen pm⌝ ∗
        lty_omem_gen M m lt1 (PMLen (px_len px (pm_slen pm))) l ∗
        lty_omem_gen M m lt2 (PMLen (pm_slen pm - px_len px (pm_slen pm))) (l +ₗ (px_len px (pm_slen pm) * syn_bsize 𝔅)%nat)
    | @AsSliceLty _ _ 𝔅 n _ _ lt' => λ _ l,
        lty_omem_gen M m lt' (PMLen n) l ∗ struct_pad (array_lay n 𝔅) (replicate n 𝔅) l
    | UniqBlocked _ _ | ShrBlocked _ _ | DropBlocked _ _ => λ _ _, True
    (* Not freed ([lty_mfreeb]). *)
    | UnionLty _ _ _ | OpenedLty _ _ _ _ | AsArrayLty _ _ _ _ | SumAnyLty _ _ | SliceAtLty _ _ _ =>
        λ _ _, True
    end%I.

  (** The memory of the fields [lts] of a struct (at [l], at the offsets [offsets]; the tail at
      [pm] if [u]). *)
  Definition fields_omem (M: thin_ptr → nat → iProp Σ) (m: nat) (l: thin_ptr) (u: bool) (pm: ptr_meta) :
      ∀ {𝔅l}, list nat → hlist lty 𝔅l → iProp Σ :=
    fix go {𝔅l} (offsets: list nat) (lts: hlist lty 𝔅l) {struct lts} : iProp Σ :=
      match lts with
      | +[] => True
      | lt +:: lts' => match offsets with
          | [] => False
          | o :: offsets' =>
              (if u && hnilb lts' then lty_omem_gen M m lt pm (l +ₗ o)
               else if lty_sized lt then lty_omem_gen M m lt PMThin (l +ₗ o) else True) ∗
              go offsets' lts'
          end
      end%I.

  Lemma lty_omem_struct M m {𝔄l} Lay u (lts: hlist lty 𝔄l) pm l :
    lty_omem_gen M m (GStructLty Lay u lts) pm l =
      (fields_omem M m l u pm (struct_goffsets Lay u 𝔄l pm) lts ∗ struct_vpad Lay u 𝔄l pm l)%I.
  Proof. done. Qed.

  (** The memory, with leaves that may embed cells ([lty_omem]), or with plain bytes
      ([lty_omemb]). *)
  Local Notation lty_omem := (lty_omem_gen mem_cell).
  Local Notation lty_omemb := (lty_omem_gen mem_bytes).

  Lemma cbytes_mem_cell {𝔄} (ty: type 𝔄) x l :
    cbytes ty x l -∗ mem_cell l (syn_bsize 𝔄) ∗ ⌜thin_ptr_aligned l (syn_align 𝔄)⌝.
  Proof.
    iIntros "Bytes". iDestruct (bytes_own_fval with "Bytes") as %[fv Hfv].
    iDestruct (bytes_own_aligned with "Bytes") as %Hal.
    iSplit; [|by rewrite -(ty_align_eq ty)].
    rewrite /cbytes (bytes_own_gcont _ _ _ fv) //. iExists _, fv. iFrame. iPureIntro.
    split; [apply ty_mty_wf|]. by rewrite -(ty_bsize_eq ty).
  Qed.

  (** The root bytes of a value of a type with valid pointers, at the size of its metadata. *)
  Lemma rbytes_mem_cell {𝔄} (ty: type 𝔄) x l :
    syn_vsized 𝔄 →
    rbytes ty x l -∗ mem_cell l (syn_msize 𝔄 (syn_pmeta x)) ∗ ⌜thin_ptr_aligned l (syn_align 𝔄)⌝.
  Proof.
    iIntros (Hv) "(%fv & %Hfv & %Hal & C)".
    iSplit; [|iPureIntro; rewrite -(ty_align_eq ty); by eapply ty_align_vmty_aligned].
    iExists _, (fv_top fv). iFrame. iPureIntro. rewrite -ty_vmty_eq /syn_vmty. split.
    - apply lm_wf_vmty, syn_meta_wf.
    - rewrite syn_msize_vmty //. apply syn_kind_pmeta.
  Qed.

  (** A pointer cell of metadata of the kind of [𝔄] (a fat pointer for a slice), at the static
      size of a box of [𝔄]. *)
  Lemma ptr_vcell_mem_bytes_box {𝔄} l l' pm :
    pm_kind pm = syn_kind 𝔄 → ptr_vcell l l' pm -∗ mem_bytes l (syn_bsize (boxₛ 𝔄)).
  Proof.
    iIntros (Hk) "(%bs & Hbs & %Hbs & _)". iExists bs. iFrame. iPureIntro.
    rewrite (ptr_vbytes_length _ _ _ Hbs) Hk syn_bsize_box. done.
  Qed.

  (** A pointer cell of the metadata of a value of [𝔄] (a fat pointer for a slice), at the
      static size of a unique borrow of [𝔄]. *)
  Lemma ptr_vcell_mem_cell_uniq {𝔄} l l' (x: ~~𝔄) :
    ptr_vcell l l' (syn_pmeta x) -∗
      mem_cell l (syn_bsize (uniq_borₛ 𝔄)) ∗ ⌜thin_ptr_aligned l (syn_align (uniq_borₛ 𝔄))⌝.
  Proof.
    iIntros "(%bs & Hbs & %Hbs & %Hal)". rewrite syn_align_uniq_bor. iSplit; [|done].
    iApply pad_cell_mem_cell. iExists bs. iFrame. iPureIntro.
    rewrite (ptr_vbytes_length _ _ _ Hbs) syn_kind_pmeta syn_bsize_uniq_bor. done.
  Qed.

  (** A big separating conjunction indexed by the positions of a list only. *)
  Lemma big_sepL_pos_irrel {A B} (xs: list A) (ys: list B) (Φ: nat → iProp Σ) :
    length xs = length ys → ([∗ list] j ↦ _ ∈ xs, Φ j) ⊣⊢ [∗ list] j ↦ _ ∈ ys, Φ j.
  Proof.
    revert ys Φ. induction xs as [|x xs IH]; intros [|y ys] Φ Hl; simplify_eq/=; [done|].
    rewrite (IH ys (λ j, Φ (S j))) //.
  Qed.

  Lemma big_sepL_to_seq {A} (xs: list A) (Φ: nat → A → iProp Σ) (Ψ: nat → iProp Σ) :
    (∀ j x, xs !! j = Some x → Φ j x ⊢ Ψ j) →
    ([∗ list] j ↦ x ∈ xs, Φ j x) ⊢ [∗ list] j ↦ _ ∈ seq 0 (length xs), Ψ j.
  Proof.
    intros HΦ. rewrite -(big_sepL_pos_irrel xs); [|by rewrite length_seq].
    apply big_sepL_mono. intros j x Hx. by apply HΦ.
  Qed.

  Lemma hnilb_nil {𝔅l} (lts: hlist lty 𝔅l) : hnilb lts = if 𝔅l is [] then true else false.
  Proof. by destruct lts. Qed.

  Lemma fields_omem_cons M m l u pm o offsets {𝔄 𝔅l} (lt: lty 𝔄) (lts: hlist lty 𝔅l) :
    fields_omem M m l u pm (o :: offsets) (lt +:: lts) =
      ((if u && hnilb lts then lty_omem_gen M m lt pm (l +ₗ o)
        else if lty_sized lt then lty_omem_gen M m lt PMThin (l +ₗ o) else True) ∗
       fields_omem M m l u pm offsets lts)%I.
  Proof. done. Qed.

  Lemma fields_omem_false_pm M m l pm pm' offsets {𝔅l} (lts: hlist lty 𝔅l) :
    fields_omem M m l false pm offsets lts = fields_omem M m l false pm' offsets lts.
  Proof.
    induction lts as [|𝔅 𝔅l lt lts IH] in offsets |- *; [done|]. destruct offsets; [done|].
    rewrite !fields_omem_cons IH. done.
  Qed.

  Local Lemma fields_owned_omem {iv: bool} {col} o {𝔄l} (lts: hlist lty 𝔄l) (f: bool → bool) u m pm offsets rs d g tid l :
    HForall (λ 𝔄 lt, ∀ v m r d g l,
      ltype_own_cogcp col o false v iv lt (Owned m) (lty_pat lt) r d g tid l ⊢ lty_omem m lt (prfn_pmeta r) l) lts →
    pm = default PMThin (last (prfns_pmeta rs)) ∨ hnilb lts = true →
    fields_node offsets (hmap_lastb (λ _ b lt, ltype_own_cogcp col o false (f b) iv lt (Owned m)) true lts)
      (hcmap (λ _ lt, lty_pat lt) lts) rs d g tid l ⊢
    fields_omem mem_cell m l u pm offsets lts.
  Proof.
    intros Hall. induction Hall as [|𝔅 𝔅l lt lts Hlt _ IH] in offsets, rs |- *; intros Hpm;
      [by iIntros|].
    destruct offsets as [|o0 offsets]; [by iIntros "[]"|]. destruct rs as [r rs].
    rewrite fields_omem_cons. cbn [fields_node hmap_lastb]. iIntros "[F1 F2]".
    have Hl : length (prfns_pmeta rs) = length 𝔅l by rewrite /prfns_pmeta length_plist_to_list.
    change (match lts with +[] => true | _ => false end) with (hnilb lts).
    iSplitL "F1".
    - destruct (hnilb lts) eqn:Hn.
      + have Hrs : prfns_pmeta rs = [].
        { apply length_zero_iff_nil. rewrite Hl. rewrite hnilb_nil in Hn. by destruct 𝔅l. }
        destruct Hpm as [->|?]; [|done]. rewrite prfns_pmeta_cons Hrs /=.
        destruct u; simpl; [by iApply Hlt|].
        destruct (lty_sized lt) eqn:Hs; [|done]. rewrite -(prfn_pmeta_sized r (lty_sized_sized _ Hs)). by iApply Hlt.
      + rewrite andb_false_r. destruct (lty_sized lt) eqn:Hs; [|done].
        rewrite -(prfn_pmeta_sized r (lty_sized_sized _ Hs)). by iApply Hlt.
    - iApply (IH with "F2"). destruct (hnilb lts) eqn:Hn; [by right|left].
      destruct Hpm as [->|?]; [|done]. rewrite prfns_pmeta_cons. cbn [ptl].
      destruct (prfns_pmeta rs) eqn:E; [|done]. rewrite hnilb_nil in Hn. destruct 𝔅l; [done|].
      simpl in Hl. lia.
  Qed.

  (** The memory of any place, at a fat position or not, at the metadata of its refinement. *)
  Lemma ltype_own_ogcp_omem {iv: bool} {col} o {𝔄} v (lt: lty 𝔄) m r d g tid l :
    ltype_own_cogcp col o false v iv lt (Owned m) (lty_pat lt) r d g tid l ⊢ lty_omem m lt (prfn_pmeta r) l.
  Proof.
    revert col o iv v m r d g l.
    induction 𝔄, lt as [𝔄 ty|𝔄 ty α|𝔄 lt κ' IH|𝔄 n lt IH|𝔄l Lay u lts IH|𝔄 ty α|
      𝔄l EL tyl i lt IH|𝔄 lt κ' IH|𝔄 ty|𝔄 lt κ' IH|𝔄 ty|𝔄 lt IH|𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2|𝔄 n Hn ty0 lt IH|𝔄l UL tyl i lt IH|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX] using lty_ind'; intros col o iv v m r d g l;
      try by (cbn [ltype_own_gcp lty_omem_gen]; iIntros).
    - (* OfTy *)
      cbn [ltype_own_gcp lty_omem_gen lty_pat]. destruct v.
      + rewrite /gleaf_own /= /rleaf_owned_s. destruct r as [lr|]; [|by iIntros "[]"].
        rewrite prfn_pmeta_inl /rofty_rel /rofty_owned.
        iIntros "(%x & _ & %Hpm & B & _)". destruct (syn_vsized 𝔄) eqn:Hv; [|done].
        rewrite -Hpm. iApply (rbytes_mem_cell with "B"). by rewrite Hv.
      + rewrite /= /leaf_owned_s. destruct r as [lr|]; [|by iIntros "[]"].
        rewrite prfn_pmeta_inl /leaf_owned /ofty_owned.
        iIntros "(%x & _ & B & _)". iDestruct (cbytes_sized with "B") as %Hs.
        rewrite syn_vsized_sized' // syn_msize_sized //. by iApply cbytes_mem_cell.
    - (* UniqLty *)
      destruct r as [|[[l' r'] ξi]].
      { destruct col; rewrite /= /uniq_node ?/uniq_col_node; [iIntros "[[]|[]]"|iIntros "[]"]. }
      iAssert (ltype_own_cogcp col o false v iv (UniqLty lt κ') (Owned m) (lty_pat (UniqLty lt κ'))
        (inr (l', r', ξi)) d g tid l -∗ ptr_vcell l l' (prfn_pmeta r'))%I as "P".
      { destruct col; rewrite /= /uniq_node ?/uniq_col_node; [iIntros "[[$ _]|(_ & $ & _)]"|iIntros "[$ _]"]. }
      iIntros "H". iDestruct ("P" with "H") as "Pt". by iApply ptr_vcell_mem_cell_uniq.
    - (* OwnPtrLty *)
      rewrite /= /own_node. destruct r as [|[[l' bs] r']]; [by iIntros "[]"|].
      iIntros "(Pt & %Hvr & _ & _ & Fr & %tπ' & _ & _ & O)". iDestruct (ltype_bown_own with "O") as "O".
      iExists l', (prfn_pmeta r'). iFrame "Pt".
      iSplit; [iPureIntro; apply syn_kind_pmeta|].
      destruct (own_freeb n lt); [|done].
      rewrite oroot_ok_m in Hvr. rewrite oroot_fr_m. iFrame "Fr". iSplit; [done|]. by iApply IH.
    - (* GStructLty *)
      rewrite lty_omem_struct /=. destruct r as [|rs]; [by iIntros "[]"|]. rewrite /struct_node.
      iIntros "[F Pad]". rewrite prfn_pmeta_gstruct. iSplitR "Pad"; last first.
      { destruct u; [done|]. iExact "Pad". }
      iAssert (fields_omem mem_cell m l u (default PMThin (last (prfns_pmeta rs)))
        (struct_goffsets Lay u 𝔄l (if u then default PMThin (last (prfns_pmeta rs)) else PMThin))
        lts) with "[F]" as "F".
      { destruct v.
        - iApply (fields_owned_omem o _ (λ b, u && b) with "F");
            [exact (HForall_impl _ _ _ (λ _ _ H, H col o iv) IH)|by left].
        - iEval (rewrite -(hmap_lastb_const (λ _ lt, ltype_own_cogcp col o false false iv lt (Owned m)) true)) in "F".
          iApply (fields_owned_omem o _ (λ _, false) with "F");
            [exact (HForall_impl _ _ _ (λ _ _ H, H col o iv) IH)|by left]. }
      destruct u; [done|]. by rewrite (fields_omem_false_pm _ _ _ _ PMThin).
    - (* SumLty *)
      rewrite /= /sum_node. destruct r as [|s]; [by iIntros "[]"|].
      destruct (psum_proj i s) as [r'|] eqn:Hr; [|by iIntros "[]"]. iIntros "(Rest & O)".
      iFrame "Rest". destruct (lty_sized lt) eqn:Hs; [|done].
      rewrite -(prfn_pmeta_sized r' (lty_sized_sized _ Hs)). by iApply IH.
    - (* ShrLty *)
      rewrite /= /leaf_owned_s /leaf_owned.
      destruct r as [lr|]; [|by iIntros "[[] _]"]. iIntros "[(%x & _ & Pt & _) _]".
      by iApply cbytes_mem_cell.
    - (* OfRes *)
      rewrite /= /res_leaf. destruct r as [lr|]; [|by iIntros "[]"].
      iIntros "(%x & _ & Pt & _)". iDestruct (cbytes_sized with "Pt") as %Hs.
      rewrite /lty_msize syn_msize_sized //. by iApply cbytes_mem_cell.
    - (* ResUniqLty *)
      rewrite /= /res_node. destruct r as [|[[l' r'] ξi]]; [by iIntros "[]"|].
      iIntros "[Pt _]". by iApply ptr_vcell_mem_cell_uniq.
    - (* Moved *)
      rewrite /= /moved_leaf. destruct r as [lr|]; [|by iIntros "[]"].
      iIntros "(Pt & %Hal & %Hs & _)". rewrite /lty_msize syn_msize_sized //. iSplit.
      + iApply pad_cell_mem_cell. iDestruct "Pt" as (bs) "(Hbs & %Hl & _)". iExists bs.
        rewrite -(ty_bsize_eq ty). by iFrame.
      + by rewrite /lty_align -(ty_align_eq ty).
    - (* SliceLty *)
      rewrite /= /slice_node. destruct r as [|es]; [by iIntros "[]"|].
      rewrite ?prfn_pmeta_slice /elems_node /= ?length_fmap. iApply big_sepL_to_seq.
      intros j e _. destruct (lty_ofty_case lt) as [[ty ->]|Hn].
      + cbn. rewrite /leaf_owned_s. destruct e as [lr|]; [|by iIntros "[]"].
        rewrite /leaf_owned /ofty_owned. iIntros "(%x & _ & B & _)".
        iDestruct (cbytes_mem_cell with "B") as "[$ _]".
      + rewrite Hn. destruct (lty_sized lt) eqn:Hs; [|by iIntros].
        rewrite -(prfn_pmeta_sized e (lty_sized_sized _ Hs)) /pat_nth /=. iApply (IH _ true iv false).
    - (* ArrayLty *)
      rewrite /= /array_node. destruct r as [|es]; [by iIntros "[]"|].
      rewrite ?prfn_pmeta_slice /= ?length_fmap. iIntros "[%Hl E]". subst n. iSplit; [done|].
      rewrite /elems_node. iApply (big_sepL_to_seq with "E").
      intros j e Hj. destruct (lty_sized lt) eqn:Hs; [|by iIntros].
      rewrite -(prfn_pmeta_sized e (lty_sized_sized _ Hs)) /pat_nth /= lookup_replicate_2;
        [|by apply lookup_lt_Some in Hj].
      iApply IH.
    - (* ConcatLty *)
      rewrite /= /concat_node. destruct r as [|es]; [by iIntros "[]"|].
      rewrite ?prfn_pmeta_slice /= ?length_fmap. iIntros "([%Hok %Hle] & O1 & O2)". iSplit; [done|].
      iSplitL "O1".
      + iDestruct (IH1 with "O1") as "O1". rewrite prfn_pmeta_slice_join length_take.
        by rewrite Nat.min_l.
      + iDestruct (IH2 with "O2") as "O2". by rewrite prfn_pmeta_slice_join length_drop.
    - (* AsSliceLty *)
      rewrite /= /asslice_node. destruct r as [|rs]; [by iIntros "[]"|].
      iIntros "[O $]". iDestruct (IH with "O") as "O".
      by rewrite prfn_pmeta_slice length_parray_to_list.
    - (* MaybeMoved: the leaf of the value of its flag *)
      rewrite ltype_own_maybe_moved. iIntros "(%b & _ & O)". destruct b.
      + iApply (IHMo col o iv v m r d g l with "O").
      + destruct r as [lr|]; [|by iDestruct "O" as "[]"]. cbn [ltype_own_cogcp lty_omem_gen].
        rewrite /moved_leaf. iDestruct "O" as "(Pt & %Hal & %Hs & _)".
        rewrite prfn_pmeta_inl syn_vsized_sized' // syn_msize_sized //. iSplit.
        * iApply pad_cell_mem_cell. iDestruct "Pt" as (bs) "(Hbs & %Hl & _)". iExists bs.
          rewrite -(ty_bsize_eq tyM). by iFrame.
        * by rewrite -(ty_align_eq tyM).
  Qed.

  Lemma ltype_own_gcp_omem {iv: bool} {𝔄} v (lt: lty 𝔄) m r d g tid l :
    ltype_own_gcp false v iv lt (Owned m) (lty_pat lt) r d g tid l ⊢ lty_omem m lt (prfn_pmeta r) l.
  Proof. apply ltype_own_ogcp_omem. Qed.

  Lemma ltype_owned_omem {𝔄} (lt: lty 𝔄) m r d g tid l :
    ltype_own (Owned m) lt r d g tid l ⊢ lty_omem m lt (prfn_pmeta r) l.
  Proof. apply ltype_own_gcp_omem. Qed.

  Lemma ltype_vown_omem {𝔄} v (lt: lty 𝔄) m r d g tid l :
    ltype_vown v (Owned m) lt r d g tid l ⊢ lty_omem m lt (prfn_pmeta r) l.
  Proof. apply ltype_own_gcp_omem. Qed.
End lty_mem.

Notation lty_omem := (lty_omem_gen mem_cell).
Notation lty_omemb := (lty_omem_gen mem_bytes).

Definition lty_sresolve `{!typeG Σ} {𝔄} (E: elctx) (L: llctx) (lt: lty 𝔄)
    (Φ: ~~𝔄 → proph_asn → Prop) : Prop :=
  ∀ G F m x ζm q d g tid l, Timeless G → ↑Nllft ∪ ↑prophN ∪ ↑uniqN ∪ ↑gmbN ⊆ F →
    llft_ctx -∗ lcnt_ctx -∗ proph_ctx -∗ uniq_ctx -∗ time_ctx -∗ elctx_interp E -∗
    (G &&{↑NllftG}&&> llctx_interp L) -∗ G -∗
    ltype_own (Owned m) lt (lty_rfn lt x ζm q) d g tid l ={F}=∗
      lty_omem m lt (prfn_pmeta (lty_rfn lt x ζm q)) l ∗
      |={F}▷=>^(m + d*(g+1)) |={F}=> ⟨π, Φ x π⟩ ∗ G.

(** The same at a fat position (the pointee of an owned pointer, whose unsized leaves hold root
    bytes, [ltype_vown]). *)
Definition lty_fresolve `{!typeG Σ} {𝔄} (E: elctx) (L: llctx) (lt: lty 𝔄)
    (Φ: ~~𝔄 → proph_asn → Prop) : Prop :=
  ∀ G F m x ζm q d g tid l, Timeless G → ↑Nllft ∪ ↑prophN ∪ ↑uniqN ∪ ↑gmbN ⊆ F →
    llft_ctx -∗ lcnt_ctx -∗ proph_ctx -∗ uniq_ctx -∗ time_ctx -∗ elctx_interp E -∗
    (G &&{↑NllftG}&&> llctx_interp L) -∗ G -∗
    ltype_vown true (Owned m) lt (lty_rfn lt x ζm q) d g tid l ={F}=∗
      lty_omem m lt (prfn_pmeta (lty_rfn lt x ζm q)) l ∗
      |={F}▷=>^(m + d*(g+1)) |={F}=> ⟨π, Φ x π⟩ ∗ G.

Definition lty_resolve `{!typeG Σ} {𝔄} (E: elctx) (L: llctx) (lt: lty 𝔄)
    (Φ: ~~𝔄 → proph_asn → Prop) : Prop :=
  lty_sresolve E L lt Φ ∧ lty_fresolve E L lt Φ.

Section lty_resolve.
  Context `{!typeG Σ}.

  (** For a place that is not a leaf, or of a sized type, the interpretation at a fat position is
      the interpretation. *)
  Lemma lty_resolve_intro {𝔄} E L (lt: lty 𝔄) Φ :
    lty_fatb lt = false ∨ syn_sized 𝔄 → lty_sresolve E L lt Φ → lty_resolve E L lt Φ.
  Proof.
    intros Hl Rslv. split; [done|].
    iIntros (G F m x ζm q d g tid l ??) "LFT LCNT PROPH UNIQ TIME E L G Own".
    iAssert (ltype_own (Owned m) lt (lty_rfn lt x ζm q) d g tid l) with "[Own]" as "Own".
    { destruct Hl as [Hl|Hs]; [by rewrite ltype_vown_nonleaf|].
      have ?: Sized 𝔄 := Hs. by rewrite ltype_vown_sized. }
    iApply (Rslv with "LFT LCNT PROPH UNIQ TIME E L G Own"); done.
  Qed.

  (** Any place can be forgotten. *)
  Lemma lty_resolve_just {𝔄} E L (lt: lty 𝔄) : lty_resolve E L lt (λ _ _, True).
  Proof.
    split; iIntros (G F m x ζm q d g tid l ??) "_ _ _ _ _ _ _ G Own";
      [iDestruct (ltype_owned_omem with "Own") as "$"|iDestruct (ltype_vown_omem with "Own") as "$"];
      iModIntro; iApply step_fupdN_full_intro; iFrame "G"; by iApply proph_obs_true.
  Qed.

  Lemma lty_resolve_ofty {𝔄} E L (ty: type 𝔄) Φ :
    resolve E L ty Φ → lty_resolve E L (OfTy ty) Φ.
  Proof.
    intros Rslv. split.
    - iIntros (G F m x ζm q d g tid l ??) "LFT LCNT PROPH UNIQ TIME E L G Own".
      rewrite /ltype_own /= /leaf_owned_s /leaf_owned /=.
      iDestruct "Own" as (x' Hx) "[Pt Gho]". simpl in Hx. subst x'.
      iDestruct (cbytes_sized with "Pt") as %Hs.
      iSplitL "Pt".
      { iModIntro. rewrite prfn_pmeta_inl /= syn_vsized_sized' // syn_msize_sized //.
        by iApply cbytes_mem_cell. }
      iModIntro. iApply step_fupdN_add.
      iApply (step_fupdN_wand with "[Gho]"); [by iApply step_fupdN_intro|].
      iIntros "Gho". iApply fupd_step_fupdN_front.
      iApply (Rslv with "LFT LCNT PROPH UNIQ TIME E L G Gho"); done.
    - iIntros (G F m x ζm q d g tid l ??) "LFT LCNT PROPH UNIQ TIME E L G Own".
      rewrite /ltype_vown /= /rofty_rel /rofty_owned.
      iDestruct "Own" as (x' Hx _) "[B Gho]". simpl in Hx. subst x'.
      iSplitL "B".
      { iModIntro. rewrite prfn_pmeta_inl /=. destruct (syn_vsized 𝔄) eqn:Hv; [|done].
        iApply (rbytes_mem_cell with "B"). by rewrite Hv. }
      iModIntro. iApply step_fupdN_add.
      iApply (step_fupdN_wand with "[Gho]"); [by iApply step_fupdN_intro|].
      iIntros "Gho". iApply fupd_step_fupdN_front.
      iApply (Rslv with "LFT LCNT PROPH UNIQ TIME E L G Gho"); done.
  Qed.

  (** The elements of a slice place, each resolved by [resolve] of its type (as leaves). *)
  Local Lemma elems_resolve {𝔅} `{!Sized 𝔅} E L (ty: type 𝔅) Φ G F m (xs: list (~~𝔅)) ζm q
      d g tid l :
    resolve E L ty Φ → Timeless G → ↑Nllft ∪ ↑prophN ∪ ↑uniqN ∪ ↑gmbN ⊆ F →
    ⊢ llft_ctx -∗ lcnt_ctx -∗ proph_ctx -∗ uniq_ctx -∗ time_ctx -∗ elctx_interp E -∗
      (G &&{↑NllftG}&&> llctx_interp L) -∗ G -∗
      ([∗ list] j ↦ x ∈ xs, ltype_own (Owned m) (OfTy ty) (lty_rfn (OfTy ty) x ζm q) d g tid
        (l +ₗ (j * syn_bsize 𝔅)%nat)) ={F}=∗
      ([∗ list] j ↦ _ ∈ xs, mem_cell (l +ₗ (j * syn_bsize 𝔅)%nat) (syn_bsize 𝔅)) ∗
        |={F}▷=>^(m + d*(g+1)) |={F}=> ⟨π, Forall (λ x, Φ x π) xs⟩ ∗ G.
  Proof.
    intros Rslv. induction xs as [|x xs IH] in l, G |- *; intros ??.
    - iIntros "_ _ _ _ _ _ _ G _ !>". iSplit; [done|]. iApply step_fupdN_full_intro.
      iFrame "G". iApply proph_obs_true=> π. constructor.
    - iIntros "#LFT #LCNT #PROPH #UNIQ #TIME #E #L G Own". rewrite !big_sepL_cons.
      iDestruct "Own" as "[Own1 Own2]". rewrite Nat.mul_0_l shift_thin_ptr_0_nat.
      iMod (fractional.frac_split_guard_in_half with "G L") as (γ) "[H1 [H2 [#Gh #Back]]]";
        [solve_ndisj|].
      iMod (proj1 (lty_resolve_ofty E L ty Φ Rslv) with "LFT LCNT PROPH UNIQ TIME E Gh H1 Own1")
        as "[M1 Upd1]"; [done..|].
      iMod (IH _ (l +ₗ syn_bsize 𝔅) with "LFT LCNT PROPH UNIQ TIME E Gh H2 [Own2]") as "[M2 Upd2]";
        [done..| |].
      { iApply (big_sepL_mono with "Own2"). intros j y _. by rewrite shift_thin_ptr_assoc_nat. }
      iSplitL "M1 M2".
      { iModIntro. iSplitL "M1".
        - rewrite /= prfn_pmeta_inl /= syn_vsized_sized' // syn_msize_sized //.
          iDestruct "M1" as "[$ _]".
        - iApply (big_sepL_mono with "M2"). intros j y _. by rewrite shift_thin_ptr_assoc_nat. }
      iCombine "Upd1 Upd2" as "Upd". iModIntro.
      iApply (step_fupdN_wand with "Upd"). iIntros "[>[Obs1 H1] >[Obs2 H2]]".
      iMod (fupd_mask_mono with "(Back H1 H2)") as "$"; [solve_ndisj|].
      iModIntro. iCombine "Obs1 Obs2" as "Obs". iApply (proph_obs_impl with "Obs")=> π [??].
      by constructor.
  Qed.

  (** A slice place of folded elements: every element is resolved. *)
  Lemma lty_resolve_slice {𝔅} `{!Sized 𝔅} E L (ty: type 𝔅) Φ :
    resolve E L ty Φ → lty_resolve E L (SliceLty (OfTy ty)) (λ xs π, Forall (λ x, Φ x π) xs).
  Proof.
    intros Rslv. apply lty_resolve_intro; [by left|].
    iIntros (G F m xs ζm q d g tid l ??) "LFT LCNT PROPH UNIQ TIME E L G Own".
    rewrite /ltype_own lty_rfn_slice_ofty /= /slice_node /elems_node big_sepL_fmap.
    iMod (elems_resolve E L ty Φ G F m xs ζm q d g tid l Rslv with
      "LFT LCNT PROPH UNIQ TIME E L G Own") as "[M $]"; [done..|].
    iModIntro. rewrite length_fmap.
    iDestruct (big_sepL_pos_irrel xs (seq 0 (length xs))
      (λ j, mem_cell (l +ₗ (j * syn_bsize 𝔅)%nat) (syn_bsize 𝔅)) with "M") as "M";
      [by rewrite length_seq|]. by rewrite length_fmap.
  Qed.

End lty_resolve.

(** * Freeing the pointees of the owned pointers of a place *)

Section drop_boxes.
  Context `{!typeG Σ}.

  (** The size of the pointee of a pointer (to a value of [𝔄]) stored at the address [e]: the
      static size of a sized type, else MiniRust's [ComputeSize] of the layout of [𝔄] at the
      metadata of the (wide) pointer ([lm_strategy]): from the length of a slice
      ([ls_size_align_msize]), or from the vtable of a trait object ([wp_size_of_pm]). *)
  Definition size_expr (𝔄: syn_type) (e: expr) : expr :=
    if syn_sized 𝔄 then #(syn_bsize 𝔄)
    else UnOp (SizeOfOp (lm_strategy (syn_meta 𝔄))) (UnOp MetaOp (Load Na1Ord (ptr_mty (syn_kind 𝔄)) e)).

  Global Instance size_expr_closed 𝔄 e : Closed [] e → Closed [] (size_expr 𝔄 e).
  Proof. rewrite /size_expr. destruct (syn_sized 𝔄); apply _. Qed.

  (** The alignment of the pointee of a pointer (to a value of [𝔄]) stored at the address [e]:
      the static alignment of a sized type, else MiniRust's [ComputeAlign] of the layout of [𝔄]
      at the metadata of the pointer: the static alignment for a slice, the alignment in the
      vtable for a trait object ([wp_align_of_pm]). *)
  Definition align_expr (𝔄: syn_type) (e: expr) : expr :=
    if syn_sized 𝔄 then #(syn_align 𝔄)
    else UnOp (AlignOfOp (lm_strategy (syn_meta 𝔄))) (UnOp MetaOp (Load Na1Ord (ptr_mty (syn_kind 𝔄)) e)).

  Global Instance align_expr_closed 𝔄 e : Closed [] e → Closed [] (align_expr 𝔄 e).
  Proof. rewrite /align_expr. destruct (syn_sized 𝔄); apply _. Qed.

  (** The paths of the splits in the nodes of a place visited by [drop_boxes] are closed
      ([px_closed]; from the well-formedness of the place, [lty_wfg_dclosed]). *)
  Fixpoint lty_dclosed {𝔄} (lt: lty 𝔄) : Prop :=
    match lt with
    | OwnPtrLty _ lt' | SumLty _ _ _ lt' | SliceLty lt' | ArrayLty _ lt' | AsSliceLty _ _ lt' =>
        lty_dclosed lt'
    | GStructLty _ _ lts =>
        (fix go {𝔅l} (lts: hlist lty 𝔅l) : Prop :=
          match lts with +[] => True | lt' +:: lts' => lty_dclosed lt' ∧ go lts' end) _ lts
    | ConcatLty l r px => px_closed px ∧ lty_dclosed l ∧ lty_dclosed r
    | _ => True
    end.

  Fixpoint ltys_dclosed {𝔅l} (lts: hlist lty 𝔅l) : Prop :=
    match lts with +[] => True | lt' +:: lts' => lty_dclosed lt' ∧ ltys_dclosed lts' end.

  Lemma lty_dclosed_struct {𝔄l} Lay u (lts: hlist lty 𝔄l) :
    lty_dclosed (GStructLty Lay u lts) ↔ ltys_dclosed lts.
  Proof. cbn [lty_dclosed]. induction lts; simpl; by rewrite ?IHlts. Qed.

  Lemma lty_wfg_dclosed {𝔄} s (lt: lty 𝔄) : lty_wfg s lt → lty_dclosed lt.
  Proof.
    revert s.
    induction 𝔄, lt as [| | | 𝔄 n lt IH|𝔄l Lay u lts IH| |𝔄l EL tyl i lt IH| | | | |𝔄 lte IHe|𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2|𝔄 n Hn ty0 lt IH|𝔄l UL tyl i lt IH|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX] using lty_ind';
      intros s Hw; try done.
    - destruct Hw as (_ & _ & _ & H). by eapply IH.
    - rewrite lty_dclosed_struct. rewrite lty_wfg_struct in Hw. destruct Hw as (_ & _ & _ & _ & _ & Hw).
      clear -IH Hw. induction IH as [|𝔅 𝔅l lt lts Hl _ IHl]; [done|].
      destruct Hw as [H1 H2]. split; [by eapply Hl|by apply IHl].
    - destruct Hw as (_ & _ & _ & _ & H). by eapply IH.
    - destruct Hw as (_ & _ & _ & _ & H & _). by eapply IHe.
    - destruct Hw as (_ & _ & _ & _ & H). by eapply IH.
    - destruct Hw as (_ & _ & (_ & _ & Hc) & _ & H1 & H2). split_and!; [done|by eapply IH1|by eapply IH2].
    - destruct Hw as (_ & _ & _ & _ & H). by eapply IH.
  Qed.

  (** The metadata of a pointer (to a value of [𝔄]) stored at the address [e]. *)
  Definition meta_expr (𝔄: syn_type) (e: expr) : expr :=
    UnOp MetaOp (Load Na1Ord (ptr_mty (syn_kind 𝔄)) e).

  Global Instance meta_expr_closed 𝔄 e : Closed [] e → Closed [] (meta_expr 𝔄 e).
  Proof. rewrite /meta_expr. apply _. Qed.

  (** The address of field [j] (of type [𝔅], the last one if [b]) of a struct of layout [Lay]
      and fields [𝔄l] at the address computed by [e], with the metadata computed by [em]: its
      static offset, but the tail of a trait-object kind at MiniRust's tail offset, the end of
      the head rounded up to the alignment of the tail at the metadata ([tail_offset_of_align], as
      [PETail]). *)
  Definition field_addr_expr (e em: expr) (Lay: struct_layout) (u: bool) (𝔄l: syn_typel)
      (j: nat) (𝔅: syn_type) (b: bool) : expr :=
    if u && b && bool_decide (syn_kind 𝔅 = MKVtable) then
      (e +ₗ tail_offset_of_align (sl_size (struct_hlay Lay (syn_mty <$> take j 𝔄l)))
        (UnOp (AlignOfOp (lm_strategy (syn_meta 𝔅))) em))%E
    else (e +ₗ #(struct_goffset Lay u 𝔄l PMThin j))%E.

  Global Instance field_addr_expr_closed e em Lay u 𝔄l j 𝔅 b :
    Closed [] e → Closed [] em → Closed [] (field_addr_expr e em Lay u 𝔄l j 𝔅 b).
  Proof.
    intros ? Hm. rewrite /field_addr_expr. case_match; [|apply _].
    have ?: Closed [] (tail_offset_of_align (sl_size (struct_hlay Lay (syn_mty <$> take j 𝔄l)))
      (UnOp (AlignOfOp (lm_strategy (syn_meta 𝔅))) em)).
    { apply tail_offset_of_align_closed. move: Hm. by rewrite /Closed /=. }
    apply _.
  Qed.

  (** The program that frees the pointees of the owned pointers of a place (whose
      memory starts at the address computed by [e], with the metadata computed by [em]),
      innermost first. The address of a pointee is computed again from [e] for each access
      (as [pctx_expr]): the memory of the place is only freed afterwards. The block of an
      unsized pointee has the size of its value ([size_expr]); the fields of a struct are at
      [field_addr_expr], with the metadata of the struct; the elements of a slice place are
      at the stride of an array. The metadata is only used at the tails of a trait-object
      kind (the other children are given [#☠]). *)
  Fixpoint drop_boxes {𝔄} (lt: lty 𝔄) (e em: expr) : expr :=
    match lt with
    | @OwnPtrLty _ _ 𝔄' n lt' =>
        if own_freeb n lt' then
          (drop_boxes lt' (ptr_load_expr 𝔄' e) (meta_expr 𝔄' e);;
           new_delete.delete [size_expr 𝔄' e; align_expr 𝔄' e; ptr_load_expr 𝔄' e])%E
        else (#☠)%E
    | @GStructLty _ _ 𝔄l Lay u lts =>
        (fix go {𝔅l} (j: nat) (lts: hlist lty 𝔅l) {struct lts} : expr :=
          match lts with
          | +[] => (#☠)%E
          | @hcons _ _ 𝔅 _ lt lts' =>
              (drop_boxes lt (field_addr_expr e em Lay u 𝔄l j 𝔅 (hnilb lts')) em;;
               go (S j) lts')%E
          end) _ 0%nat lts
    | @SumLty _ _ 𝔄l EL _ i lt' => drop_boxes lt' (e +ₗ #(enum_offset EL 𝔄l i))%E (#☠)%E
    | @ArrayLty _ _ 𝔅 n lt' =>
        (fix go (j k: nat) {struct k} : expr :=
          match k with
          | O => (#☠)%E
          | S k => (drop_boxes lt' (e +ₗ #(j * syn_bsize 𝔅)%nat) #☠;; go (S j) k)%E
          end) 0%nat n
    | @ConcatLty _ _ 𝔅 lt1 lt2 px =>
        if px_end px then (#☠)%E
        else (drop_boxes lt1 e #☠;; drop_boxes lt2 (e +ₗ px_expr px (syn_bsize 𝔅)) #☠)%E
    | AsSliceLty _ _ lt' => drop_boxes lt' e (#☠)%E
    | _ => (#☠)%E
    end.

  (** The program freeing the pointees of the fields [lts] of a struct of layout [Lay] and
      fields [𝔄l] (at the address computed by [e], with the metadata computed by [em]), the
      first of them being field [j]. *)
  Definition fields_drop (e em: expr) (Lay: struct_layout) (u: bool) (𝔄l: syn_typel) :
      ∀ {𝔅l}, nat → hlist lty 𝔅l → expr :=
    fix go {𝔅l} (j: nat) (lts: hlist lty 𝔅l) {struct lts} : expr :=
      match lts with
      | +[] => (#☠)%E
      | @hcons _ _ 𝔅 _ lt lts' =>
          (drop_boxes lt (field_addr_expr e em Lay u 𝔄l j 𝔅 (hnilb lts')) em;; go (S j) lts')%E
      end.

  (** The program freeing the pointees of the elements [j], …, [j + k - 1] of place [lt] of a
      slice place at the address computed by [e]. *)
  Definition elems_drop {𝔅} (e: expr) (lt: lty 𝔅) : nat → nat → expr :=
    fix go (j k: nat) {struct k} : expr :=
      match k with
      | O => (#☠)%E
      | S k => (drop_boxes lt (e +ₗ #(j * syn_bsize 𝔅)%nat) #☠;; go (S j) k)%E
      end.

  Lemma fields_drop_cons {𝔄 𝔅l} e em Lay u 𝔄l j (lt: lty 𝔄) (lts: hlist lty 𝔅l) :
    fields_drop e em Lay u 𝔄l j (lt +:: lts) =
      (drop_boxes lt (field_addr_expr e em Lay u 𝔄l j 𝔄 (hnilb lts)) em;;
       fields_drop e em Lay u 𝔄l (S j) lts)%E.
  Proof. done. Qed.

  Lemma elems_drop_S {𝔅} e (lt: lty 𝔅) j n :
    elems_drop e lt j (S n) =
      (drop_boxes lt (e +ₗ #(j * syn_bsize 𝔅)%nat) #☠;; elems_drop e lt (S j) n)%E.
  Proof. done. Qed.

  Lemma drop_boxes_struct {𝔄l} Lay u (lts: hlist lty 𝔄l) e em :
    drop_boxes (GStructLty Lay u lts) e em = fields_drop e em Lay u 𝔄l 0 lts.
  Proof. done. Qed.

  Lemma drop_boxes_array {𝔅} n (lt: lty 𝔅) e em :
    drop_boxes (ArrayLty n lt) e em = elems_drop e lt 0 n.
  Proof. done. Qed.

  Local Lemma fields_drop_closed_aux e em Lay u 𝔄l {𝔅l} (lts: hlist lty 𝔅l) j :
    HForall (λ _ lt, ∀ e em, Closed [] e → Closed [] em → Closed [] (drop_boxes lt e em)) lts →
    Closed [] e → Closed [] em →
    Closed [] (fields_drop e em Lay u 𝔄l j lts).
  Proof.
    intros Hall ??. induction Hall as [|𝔅 𝔅l lt lts Hlt _ IH] in j |- *; [simpl; apply _|].
    rewrite fields_drop_cons. change (hlist lty 𝔅l) in lts.
    have ?: Closed [] (drop_boxes lt (field_addr_expr e em Lay u 𝔄l j 𝔅 (hnilb lts)) em)
      by apply Hlt; [apply _|done].
    have ?: Closed [] (fields_drop e em Lay u 𝔄l (S j) lts) by apply IH.
    apply _.
  Qed.

  Local Lemma elems_drop_closed_aux {𝔅} e (lt: lty 𝔅) j k :
    (∀ e em, Closed [] e → Closed [] em → Closed [] (drop_boxes lt e em)) → Closed [] e →
    Closed [] (elems_drop e lt j k).
  Proof.
    intros Hlt ?. induction k as [|k IH] in j |- *; [simpl; apply _|]. rewrite elems_drop_S.
    have ?: Closed [] (drop_boxes lt (e +ₗ #(j * syn_bsize 𝔅)%nat)%E (#☠)%E) by apply Hlt; apply _.
    have ?: Closed [] (elems_drop e lt (S j) k) by apply IH.
    apply _.
  Qed.

  Lemma drop_boxes_closed {𝔄} (lt: lty 𝔄) e em :
    lty_dclosed lt → Closed [] e → Closed [] em → Closed [] (drop_boxes lt e em).
  Proof.
    intros Hdc. revert Hdc e em.
    induction 𝔄, lt as [| | | 𝔄 n lt IH|𝔄l Lay u lts IH| |𝔄l EL tyl i lt IH| | | | | |𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2|𝔄 n Hn ty0 lt IH|𝔄l UL tyl i lt IH|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX] using lty_ind';
      intros Hdc e em ??; simpl; try done.
    - destruct (own_freeb n lt); [|done].
      have ?: Closed [] (drop_boxes lt (ptr_load_expr 𝔄 e)%E (meta_expr 𝔄 e)).
      { apply IH; [done|apply _|apply _]. }
      have ?: Closed [] (size_expr 𝔄 e) by apply size_expr_closed.
      have ?: Closed [] (align_expr 𝔄 e) by apply align_expr_closed.
      have ?: Closed [] (ptr_load_expr 𝔄 e) by apply _.
      apply _.
    - rewrite -/(fields_drop e em Lay u 𝔄l 0 lts). apply fields_drop_closed_aux; [|done|done].
      have Hd : ltys_dclosed lts by apply (proj1 (lty_dclosed_struct Lay u lts) Hdc).
      clear -IH Hd. induction IH as [|𝔅 𝔅l lt lts Hl _ IHl]; constructor.
      + intros e' em' ??. apply Hl; [apply Hd|done|done].
      + apply IHl, Hd.
    - apply IH; [done|apply _|apply _].
    - rewrite -/(elems_drop e lt 0 n). apply elems_drop_closed_aux; [|done]. intros. by apply IH.
    - destruct Hdc as (Hc & Hd1 & Hd2). destruct (px_end px) eqn:Hend; [done|].
      have ?: Closed [] (drop_boxes lt1 e (#☠)%E) by apply IH1; [done|done|apply _].
      have ?: Closed [] (drop_boxes lt2 (e +ₗ px_expr px (syn_bsize 𝔄))%E (#☠)%E).
      { apply IH2; [done| |apply _]. have := px_expr_closed px (syn_bsize 𝔄) Hend Hc. apply _. }
      apply _.
    - apply IH; [done|done|apply _].
  Qed.

  Lemma elems_drop_closed {𝔅} e (lt: lty 𝔅) j k :
    lty_dclosed lt → Closed [] e → Closed [] (elems_drop e lt j k).
  Proof. intros. apply elems_drop_closed_aux; [intros; by apply drop_boxes_closed|done]. Qed.

  Lemma fields_drop_closed {𝔅l} e em Lay u 𝔄l j (lts: hlist lty 𝔅l) :
    ltys_dclosed lts → Closed [] e → Closed [] em → Closed [] (fields_drop e em Lay u 𝔄l j lts).
  Proof.
    intros Hd ??. induction lts as [|𝔅 𝔅l lt lts IH] in j, Hd |- *; [simpl; apply _|].
    destruct Hd as [Hd1 Hd2]. rewrite fields_drop_cons.
    have ?: Closed [] (fields_drop e em Lay u 𝔄l (S j) lts) by apply IH.
    have ?: Closed [] (drop_boxes lt (field_addr_expr e em Lay u 𝔄l j 𝔅 (hnilb lts)) em)
      by apply drop_boxes_closed; [done|apply _|done].
    apply _.
  Qed.

  Lemma wp_delete_bytes bs (n: Z) (a: nat) l E :
    ↑naN ⊆ E → n = length bs → is_pow2 a →
    {{{ l ↦b bs ∗ (†l…(length bs) ∗ alloc_align l a ∨ ⌜n = 0⌝) }}} new_delete.delete [ #n; #a; #l] @ E
    {{{ RET #☠; True }}}.
  Proof.
    iIntros (?? Ha Φ) "(H↦ & H†) HΦ". have ? := is_pow2_pos _ Ha. wp_lam. wp_op. case_bool_decide.
    - wp_if. by iApply "HΦ".
    - wp_if. iDestruct "H†" as "[[H† Hal]|%]"; [|lia].
      iApply (wp_free_bytes with "[$H↦ $H† Hal]"); [done|done|by rewrite Nat2Z.id|lia|by rewrite Nat2Z.id|].
      iIntros "!> _". by iApply "HΦ".
  Qed.

  (** The alignment of a place is that of its type ([lty_align]), and so is that of its
      memory (if it is sized and no leaf is blocked or shared). *)
  Lemma lty_align_pow2 {𝔄} (lt: lty 𝔄) : is_pow2 (lty_align lt).
  Proof. apply mty_align_pow2, syn_mty_wf. Qed.

  Lemma lty_omem_aligned M {𝔄} m (lt: lty 𝔄) pm l :
    lty_freeb lt = true → lty_omem_gen M m lt pm l ⊢ ⌜thin_ptr_aligned l (lty_align lt)⌝.
  Proof.
    intros Hf. have Hs := lty_freeb_sized lt Hf. have Hm := lty_freeb_mfreeb lt Hf.
    destruct lt; cbn [lty_omem_gen lty_mfreeb] in Hm |- *; try done;
      first [by iIntros "[_ $]"
            |by apply syn_sized_slice in Hs
            |(rewrite syn_vsized_sized' //; by iIntros "[_ $]")
            |(iIntros "(%l' & %pm' & Pt & _)"; rewrite /lty_align ?syn_align_at_thin_ptr ?syn_align_box;
              by iApply ptr_vcell_aligned)
            |(rewrite /struct_vpad; destruct u; by iIntros "[_ [_ $]]")
            |by iIntros "[(%b1 & %b2 & _ & _ & _ & $ & _) _]"
            |by iIntros "[_ [_ $]]"].
  Qed.

  Lemma mem_bytes_app (l: thin_ptr) n1 n2 :
    mem_bytes l n1 ∗ mem_bytes (l +ₗ n1) n2 ⊢ mem_bytes l (n1 + n2).
  Proof.
    iIntros "[(%bs1 & B1 & %H1) (%bs2 & B2 & %H2)]". iExists (bs1 ++ bs2).
    rewrite heap_mapsto_bytes_app H1. iFrame. iPureIntro. rewrite length_app. lia.
  Qed.

  (** The memory of [n] elements of size [sz] at the stride [sz]. *)
  Lemma mem_bytes_elems (l: thin_ptr) n sz :
    ([∗ list] j ↦ _ ∈ seq 0 n, mem_bytes (l +ₗ (j * sz)%nat) sz) ⊢ mem_bytes l (n * sz).
  Proof.
    induction n as [|n IH] in l |- *.
    - iIntros "_". iExists []. rewrite heap_mapsto_bytes_nil. by iSplit.
    - cbn [seq]. rewrite big_sepL_cons. iIntros "[B Bs]". rewrite Nat.mul_0_l shift_thin_ptr_0_nat.
      rewrite (big_sepL_pos_irrel (seq 1 n) (seq 0 n)); [|by rewrite !length_seq].
      rewrite (_: (S n * sz) = sz + n * sz)%nat; [|lia].
      iApply (mem_bytes_app with "[$B Bs]"). iApply IH.
      iApply (big_sepL_mono with "Bs"). intros j _ _. by rewrite shift_thin_ptr_assoc_nat.
  Qed.


  Local Lemma big_sepL_forget Reg {A} (xs: list A) (P Q: nat → iProp Σ) :
    (∀ j, greg_open Reg -∗ P j ={lazyE}=∗ greg_open Reg ∗ Q j) →
    greg_open Reg -∗ ([∗ list] j ↦ _ ∈ xs, P j) ={lazyE}=∗ greg_open Reg ∗ [∗ list] j ↦ _ ∈ xs, Q j.
  Proof.
    intros HPQ. induction xs as [|x xs IH] in P, Q, HPQ |- *; iIntros "O Ps"; [by iFrame|].
    rewrite !big_sepL_cons. iDestruct "Ps" as "[P Ps]".
    iMod (HPQ with "O P") as "[O $]". iApply (IH with "O Ps"). intros j. apply HPQ.
  Qed.

  Local Lemma fields_omem_forget Reg {𝔅l} m (lts: hlist lty 𝔅l) u pm offsets l :
    HForall (λ 𝔄 lt, ∀ m pm l,
      greg_open Reg -∗ lty_omem m lt pm l ={lazyE}=∗ greg_open Reg ∗ lty_omemb m lt pm l) lts →
    greg_open Reg -∗ fields_omem mem_cell m l u pm offsets lts ={lazyE}=∗
      greg_open Reg ∗ fields_omem mem_bytes m l u pm offsets lts.
  Proof.
    intros Hall. induction Hall as [|𝔄 𝔅l lt lts Hlt _ IH] in offsets |- *; iIntros "O M";
      [by iFrame|].
    destruct offsets as [|o offsets]; [done|]. iDestruct "M" as "[M1 M2]". cbn.
    iAssert (|={lazyE}=> greg_open Reg ∗ (if u && hnilb lts then lty_omemb m lt pm (l +ₗ o)
      else if lty_sized lt then lty_omemb m lt PMThin (l +ₗ o) else True))%I
      with "[O M1]" as ">[O $]".
    { destruct (u && hnilb lts); [by iApply (Hlt with "O M1")|].
      destruct (lty_sized lt); [by iApply (Hlt with "O M1")|by iFrame]. }
    by iApply (IH with "O M2").
  Qed.

  Lemma lty_omem_forget Reg {𝔄} m (lt: lty 𝔄) pm l :
    greg_open Reg -∗ lty_omem m lt pm l ={lazyE}=∗ greg_open Reg ∗ lty_omemb m lt pm l.
  Proof.
    revert m pm l.
    induction 𝔄, lt as [𝔄 ty| |𝔄 lt κ' IH|𝔄 n lt IH|𝔄l Lay u lts IH| |𝔄l EL tyl i lt IH|𝔄 lt κ' IH|𝔄 ty|𝔄 lt κ' IH|𝔄 ty|𝔄 lt IH|𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2|𝔄 n Hn ty0 lt IH|𝔄l UL tyl i lt IH|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX]
      using lty_ind'; intros m pm l; rewrite ?lty_omem_struct; iIntros "O M"; cbn [lty_omem_gen];
      try (iModIntro; by iFrame).
    all: try by (iDestruct "M" as "[M %]"; iMod (mem_cell_forget with "O M") as "[$ $]").
    - destruct (syn_vsized 𝔄); [|by iFrame].
      iDestruct "M" as "[M %]". by iMod (mem_cell_forget with "O M") as "[$ $]".
    - iDestruct "M" as (l' pm') "(Pt & %Hk & M)".
      destruct (own_freeb n lt); [|iModIntro; iFrame "O"; iExists l', pm'; by iFrame].
      iDestruct "M" as "(% & Fr & M)". iMod (IH with "O M") as "[$ M]". iModIntro.
      iExists l', pm'. by iFrame.
    - iDestruct "M" as "[M $]". by iApply (fields_omem_forget with "O M").
    - iDestruct "M" as "(Rest & M)". iFrame "Rest".
      destruct (lty_sized lt); [by iApply (IH with "O M")|by iFrame].
    - iApply (big_sepL_forget with "O M"). intros j. iIntros "O M".
      destruct (lty_ofty lt); [by iApply (mem_cell_forget with "O M")|].
      destruct (lty_sized lt); [by iApply (IH with "O M")|by iFrame].
    - iDestruct "M" as "[$ M]". iApply (big_sepL_forget with "O M"). intros j. iIntros "O M".
      destruct (lty_sized lt); [by iApply (IH with "O M")|by iFrame].
    - iDestruct "M" as "($ & M1 & M2)". iMod (IH1 with "O M1") as "[O $]". by iApply (IH2 with "O M2").
    - iDestruct "M" as "[M $]". by iApply (IH with "O M").
    - destruct (syn_vsized 𝔄); [|by iFrame].
      iDestruct "M" as "[M %]". by iMod (mem_cell_forget with "O M") as "[$ $]".
  Qed.

  Lemma lty_omem_forget_gc E {𝔄} m (lt: lty 𝔄) pm l :
    lazyE ∪ ↑gcellsN ⊆ E →
    gcells_ctx -∗ £ 1 -∗ lty_omem m lt pm l ={E}=∗ lty_omemb m lt pm l.
  Proof.
    iIntros (?) "#GC Lc M". iApply (gcells_open_with with "GC Lc [] M"); [done|].
    iIntros (Reg) "O M". by iApply (lty_omem_forget with "O M").
  Qed.

  Lemma mem_bytes_fields l (fs: list (nat * mty)) :
    ([∗ list] f ∈ fs, mem_bytes (l +ₗ Z.of_nat f.1) (mty_size f.2)) ⊢
    ∃ bss, ⌜∀ j f bs, fs !! j = Some f → bss !! j = Some bs → length bs = mty_size f.2⌝ ∗
      [∗ list] f; bs ∈ fs; bss, (l +ₗ Z.of_nat f.1) ↦b bs.
  Proof.
    induction fs as [|f fs IH]; simpl.
    - iIntros "_". iExists []. iSplit; [|done]. iPureIntro. intros ???. by rewrite lookup_nil.
    - iIntros "[(%bs & B & %Hl) Fs]". iDestruct (IH with "Fs") as (bss) "[%Hls Fs]".
      iExists (bs :: bss). iFrame. iPureIntro. intros [|j] f' bs'; simpl; [|apply Hls].
      by intros [= <-] [= <-].
  Qed.

  (** The memory of the fields of a struct and its padding make the memory of the
      struct. *)
  Lemma mem_bytes_struct l Lay 𝔄l :
    ([∗ list] f ∈ struct_fields Lay 𝔄l, mem_bytes (l +ₗ Z.of_nat f.1) (mty_size f.2)) ∗
    pad_own l (struct_fields Lay 𝔄l) (struct_size Lay 𝔄l) ⊢ mem_bytes l (struct_size Lay 𝔄l).
  Proof.
    iIntros "[Fs Pad]". iDestruct (mem_bytes_fields with "Fs") as (bss) "[%Hls Fs]".
    iApply (bytes_fields_pad with "[$Fs $Pad]"); [apply struct_fields_disjoint|
      apply struct_fields_bounds|done].
  Qed.

  (** The MiniRust types of the fields of [gstructₛ L u 𝔅l] at the metadata [pm]: their
      static MiniRust types, but the tail (for [u = true]) at its value-dependent MiniRust
      type. *)
  Fixpoint fmtys (u: bool) (pm: ptr_meta) (𝔅l: syn_typel) : list mty :=
    match 𝔅l with
    | [] => []
    | 𝔅 :: 𝔅l' =>
        (if u && (if 𝔅l' is [] then true else false) then lm_vmty (syn_meta 𝔅) pm else syn_mty 𝔅)
        :: fmtys u pm 𝔅l'
    end.

  Lemma fmtys_false pm 𝔅l : fmtys false pm 𝔅l = syn_mty <$> 𝔅l.
  Proof. induction 𝔅l as [|𝔅 𝔅l IH]; [done|]. by rewrite /= IH. Qed.

  Lemma fmtys_snoc pm 𝔅l 𝔗 :
    fmtys true pm (𝔅l ++ [𝔗]) = (syn_mty <$> 𝔅l) ++ [lm_vmty (syn_meta 𝔗) pm].
  Proof.
    induction 𝔅l as [|𝔅 𝔅l IH]; [done|]. rewrite /= IH. by destruct 𝔅l.
  Qed.

  Lemma lm_vmty_sized 𝔄 pm : syn_sized 𝔄 → lm_vmty (syn_meta 𝔄) pm = syn_mty 𝔄.
  Proof. rewrite /syn_sized /syn_mty. by destruct (syn_meta 𝔄). Qed.

  (** The value-dependent MiniRust type of a struct with a tail is the tuple of its fields at
      [fmtys]. *)
  Lemma lm_vmty_tstruct L 𝔄l pm :
    ∃ sz al, lm_vmty (syn_meta (tstructₛ L 𝔄l)) pm =
      MTuple (zip (tstruct_goffsets L 𝔄l pm) (fmtys true pm 𝔄l)) sz al.
  Proof.
    destruct (last 𝔄l) as [𝔗|] eqn:E; last first.
    { apply last_None in E as ->. rewrite /tstruct_goffsets /=. eexists _, _.
      rewrite /struct_mty /sl_mty /=. by rewrite zip_with_nil_r. }
    apply last_Some in E as [𝔄l' ->].
    rewrite syn_meta_tstruct tstruct_goffsets_snoc fmtys_snoc.
    destruct (syn_sized 𝔗) eqn:Hs.
    - have Hs' : syn_sized 𝔗 by rewrite Hs.
      rewrite tail_align_nodyn; [|by rewrite syn_kind_sized].
      have Hs'' : syn_sized (structₛ (tail_sized_layout (tstruct_lay L 𝔄l') (syn_mty 𝔗)) (𝔄l' ++ [𝔗])).
      { done. }
      rewrite (lm_vmty_sized 𝔗) // lm_vmty_sized //.
      rewrite syn_mty_struct /struct_fields struct_offsets_tail_sized fmap_app /=. by eexists _, _.
    - cbn [lm_vmty]. eexists _, _. rewrite /sl_mty /tail_sized_layout /=.
      by rewrite tail_align_lm.
  Qed.

  Lemma mem_bytes_gstruct l L u 𝔄l pm :
    ([∗ list] f ∈ zip (struct_goffsets L u 𝔄l pm) (fmtys u pm 𝔄l),
      mem_bytes (l +ₗ Z.of_nat f.1) (mty_size f.2)) ∗ struct_vpad L u 𝔄l pm l ⊢
    mem_bytes l (syn_msize (gstructₛ L u 𝔄l) pm).
  Proof.
    destruct u.
    - destruct (lm_vmty_tstruct L 𝔄l pm) as (sz & al & Hm).
      have Hwf := lm_wf_vmty _ pm (syn_meta_wf (tstructₛ L 𝔄l)). rewrite Hm in Hwf.
      apply mty_wf_tuple_inv in Hwf as (Hd & Hb & _).
      rewrite /struct_vpad /= Hm /=. iIntros "[Fs [Pad _]]".
      iDestruct (mem_bytes_fields with "Fs") as (bss) "[%Hls Fs]".
      by iApply (bytes_fields_pad with "[$Fs $Pad]").
    - rewrite /= fmtys_false. iIntros "[Fs [Pad _]]". iApply mem_bytes_struct. by iFrame.
  Qed.

  (** The load of a pointer of metadata [pm] from its cell, and its address, stripping a later. *)
  Lemma wp_ptr_load_pm_later {𝔄} E (e: expr) (l l': thin_ptr) (pm: ptr_meta) (P: iProp Σ) :
    pm_kind pm = syn_kind 𝔄 →
    WP e @ E {{ w, ⌜w = #l⌝ ∗ ▷ P }} -∗ ptr_vcell l l' pm -∗
    WP ptr_load_expr 𝔄 e @ E {{ w, ⌜w = #l'⌝ ∗ P ∗ ptr_vcell l l' pm }}.
  Proof.
    iIntros (Hk) "WP (%bs & Hbs & %Hbs & %Hal)". rewrite /ptr_load_expr.
    iApply (wp_root_pm _ _ _ pm); [done|]. wp_bind e. iApply (wp_wand with "WP").
    iIntros (v) "[-> P]". rewrite /ptr_vbytes Hk in Hbs.
    iApply (wp_load_na with "Hbs"); [by rewrite mty_align_ptr_mty|exact Hbs|solve_check_value_triv|].
    iIntros "!> Hbs". iSplit; [done|]. iFrame "P". iExists bs. iFrame. iPureIntro.
    by rewrite /ptr_vbytes Hk.
  Qed.

  (** [drop_boxes lt e] frees the pointees of the owned pointers of the place (those in
      [lty_omem]) and gives back the bytes of the place itself, at the metadata [pm] of its
      position (of the kind of the pointers to its type). [e] computes the address of the place,
      using some resource [R], in at least [k] steps; the rights to free the pointees are under
      [m] laters, with [m ≤ k + 1]: the pointee of an owned pointer is freed after its address
      has been computed again, i.e. after [k + 1] steps. *)
  Definition drop_ev E (e: expr) (k: nat) (l: thin_ptr) (R: iProp Σ) : iProp Σ :=
    ∀ Ψ (P: iProp Σ), R -∗ ▷^k P -∗ (R -∗ P -∗ Ψ #l) -∗ WP e @ E {{ Ψ }}.

  Local Lemma drop_ev_offset E e k l R (o: nat) :
    (⊢ drop_ev E e k l R) → ⊢ drop_ev E (e +ₗ #o)%E (k + 1) (l +ₗ o) R.
  Proof.
    iIntros (Hev Ψ P) "R P HΨ". wp_bind e.
    iApply (Hev $! _ (▷ P)%I with "R [P]"); [by rewrite bi.laterN_add|]. iIntros "R P".
    wp_op. by iApply ("HΨ" with "R P").
  Qed.

  Local Lemma drop_ev_px E e k l R px n0 sz :
    px_end px = false → px_ok px → (⊢ drop_ev E e k l R) →
    ⊢ drop_ev E (e +ₗ px_expr px sz)%E (k + 1) (l +ₗ (px_len px n0 * sz)%nat) R.
  Proof.
    iIntros (Hend Hok Hev Ψ P) "R P HΨ". wp_bind e.
    iApply (Hev $! _ (▷ P)%I with "R [P]"); [by rewrite bi.laterN_add|]. iIntros "R P".
    destruct px as [n|p|]; simpl; [| |done].
    - wp_op. by iApply ("HΨ" with "R P").
    - destruct Hok as (z & Hev' & Hz).
      wp_bind p. iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->".
      wp_op. wp_op. rewrite Hev' /=.
      rewrite /int_in_range /= in Hz.
      rewrite (_: (l +ₗ z * sz) = (l +ₗ (Z.to_nat z * sz)%nat)); [by iApply ("HΨ" with "R P")|].
      f_equal. rewrite Nat2Z.inj_mul Z2Nat.id; [done|lia].
  Qed.

  (** [em] computes the metadata [pm] (computed again for each use, as [e] in [drop_ev], in
      at least [k] steps, using [R]), with the vtables of [pm] ([pm_vtable_own]). *)
  Definition drop_mev E (em: expr) (k: nat) (pm: ptr_meta) (R: iProp Σ) : iProp Σ :=
    ∀ Ψ (P: iProp Σ), R -∗ ▷^k P -∗ (R -∗ P -∗ pm_vtable_own pm -∗ Ψ (MLitV (pm_mval pm))) -∗
      WP em @ E {{ Ψ }}.

  (** The metadata of the pointer in the cell at [l] (whose address is computed by [e]); the
      vtables of its metadata are in the resource, under the laters of the steps. *)
  Local Lemma drop_mev_meta {𝔄} E e k (l l': thin_ptr) pm R :
    pm_kind pm = syn_kind 𝔄 → (⊢ drop_ev E e k l R) →
    ⊢ drop_mev E (meta_expr 𝔄 e) (k + 2) pm (R ∗ ptr_vcell l l' pm ∗ ▷^(k + 2) pm_vtable_own pm).
  Proof.
    iIntros (Hk Hev Ψ P) "(R & Pt & #Vtable) P HΨ". rewrite /meta_expr.
    iAssert (▷^(k + 2) (P ∗ pm_vtable_own pm))%I with "[P]" as "PV"; [by iSplitL "P"|].
    iEval (rewrite bi.laterN_add) in "PV".
    wp_bind (Load _ _ _).
    iApply (wp_wand with "[R Pt PV]").
    { iApply (wp_ptr_vload_pm (𝔄:=𝔄) E e l l' pm R (▷ (P ∗ pm_vtable_own pm))%I Hk with "[R PV] Pt").
      iApply (Hev $! _ (▷ ▷ (P ∗ pm_vtable_own pm))%I with "R PV"). iIntros "R PV". by iFrame. }
    iIntros (w) "(-> & R & Pt & PV)".
    eapply (tac_wp_pure []); [apply (pure_un_op _ _ (pm_mval pm)); by destruct pm|done|tc_solve|].
    simpl. iApply wp_value. iDestruct "PV" as "[P #Vtable']".
    iApply ("HΨ" with "[$R $Pt $Vtable] P Vtable'").
  Qed.

  (** The address of a tail of a trait-object kind ([field_addr_expr]): the end [hend] of the
      head rounded up to the alignment [a] of the tail at the metadata computed by [em]. *)
  Local Lemma drop_ev_tail E e em k km l R hend lm pm (a: nat) :
    lm_kind lm = pm_kind pm → lm_valid lm → mty_align (lm_vmty lm pm) = a → (0 < a)%nat →
    int_in_range usize (hend + a)%nat → (⊢ drop_ev E e k l R) → (⊢ drop_mev E em km pm R) →
    ⊢ drop_ev E (e +ₗ tail_offset_of_align hend (UnOp (AlignOfOp (lm_strategy lm)) em))%E (k + 1)
      (l +ₗ align_up hend a) R.
  Proof.
    iIntros (Hk Hv Ha Ha0 Hr Hev Hmev Ψ P) "R P HΨ". wp_bind e.
    iApply (Hev $! _ (▷ P)%I with "R [P]"); [by rewrite bi.laterN_add|]. iIntros "R P".
    wp_bind (tail_offset_of_align _ _).
    iApply (wp_tail_offset_of_align _ _ _ a R with "[R] [P HΨ]"); [done|done| |].
    - wp_bind em. iApply (Hmev $! _ True%I with "R []"); [by iApply bi.laterN_intro|].
      iIntros "R _ #Vtable". iApply (wp_wand with "[]"); [by iApply wp_align_of_mval|].
      iIntros (?) "->". rewrite Ha. by iFrame.
    - iIntros "R". wp_op. by iApply ("HΨ" with "R P").
  Qed.

  Lemma tail_mfacts_okm 𝔄 l pm : oroot_okm 𝔄 l pm → tail_mfacts 𝔄 l pm.
  Proof. intros (Hr & [Hs|(_ & Hpv & Hal & _)] & _) Hk; [by rewrite syn_kind_sized in Hk|done]. Qed.

  Lemma tail_mfacts_sized 𝔄 l pm : syn_sized 𝔄 → tail_mfacts 𝔄 l pm.
  Proof. intros Hs. apply tail_mfacts_nvt. by rewrite syn_kind_sized. Qed.

  (** The offset of a field other than a tail of a trait-object kind does not depend on the
      metadata ([struct_goffset_field_static]). *)
  Lemma struct_goffset_drop Lay u 𝔄l j 𝔄 𝔅l (la: hlist lty 𝔅l) pm pm' :
    drop j 𝔄l = 𝔄 :: 𝔅l → u && hnilb la && bool_decide (syn_kind 𝔄 = MKVtable) = false →
    struct_goffset Lay u 𝔄l pm j = struct_goffset Lay u 𝔄l pm' j.
  Proof.
    intros Hd Hc.
    have Hj : length (take j 𝔄l) = j.
    { rewrite length_take. have := f_equal length Hd. rewrite length_drop /=. lia. }
    rewrite -(take_drop j 𝔄l) Hd. move: (take j 𝔄l) Hj => 𝔄lb <-.
    by apply (struct_goffset_field_static Lay u 𝔄lb 𝔄 𝔅l la).
  Qed.

  (** [tail_mstep] for the last field [j] of a struct. *)
  Lemma tail_mstep_drop Lay 𝔄l j 𝔄 (l: thin_ptr) pm :
    drop j 𝔄l = [𝔄] → syn_kind 𝔄 = MKVtable → tail_mfacts (gstructₛ Lay true 𝔄l) l pm →
    lm_valid (syn_meta 𝔄) ∧ ∃ a: nat, mty_align (lm_vmty (syn_meta 𝔄) pm) = a ∧ (0 < a)%nat ∧
      int_in_range usize (sl_size (struct_hlay Lay (syn_mty <$> take j 𝔄l)) + a)%nat ∧
      align_up (sl_size (struct_hlay Lay (syn_mty <$> take j 𝔄l))) a =
        struct_goffset Lay true 𝔄l pm j ∧
      tail_mfacts 𝔄 (l +ₗ align_up (sl_size (struct_hlay Lay (syn_mty <$> take j 𝔄l))) a) pm.
  Proof.
    intros Hd. have E : 𝔄l = take j 𝔄l ++ [𝔄] by rewrite -Hd take_drop.
    have Hj : length (take j 𝔄l) = j.
    { rewrite length_take. have := f_equal length Hd. rewrite length_drop /=. lia. }
    move: (take j 𝔄l) E Hj => 𝔄lb E <-. rewrite E. apply tail_mstep.
  Qed.

  Lemma field_addr_expr_tail e em Lay 𝔄l j 𝔅 :
    syn_kind 𝔅 = MKVtable →
    field_addr_expr e em Lay true 𝔄l j 𝔅 true =
      (e +ₗ tail_offset_of_align (sl_size (struct_hlay Lay (syn_mty <$> take j 𝔄l)))
        (UnOp (AlignOfOp (lm_strategy (syn_meta 𝔅))) em))%E.
  Proof. intros Hk. rewrite /field_addr_expr /= bool_decide_true //. Qed.

  Lemma field_addr_expr_static e em Lay u 𝔄l j 𝔅 b :
    u && b && bool_decide (syn_kind 𝔅 = MKVtable) = false →
    field_addr_expr e em Lay u 𝔄l j 𝔅 b = (e +ₗ #(struct_goffset Lay u 𝔄l PMThin j))%E.
  Proof. intros Hc. rewrite /field_addr_expr Hc //. Qed.

  Local Lemma wp_fields_drop E {𝔅l} (lts: hlist lty 𝔅l) m k km (l: thin_ptr) (e em: expr)
      (R: iProp Σ) Ψ Lay u 𝔄l j pm :
    ↑naN ⊆ E → drop j 𝔄l = 𝔅l →
    HForall (λ 𝔄 lt, ∀ m k km pm (l: thin_ptr) (e em: expr) (R: iProp Σ) Φ,
      lty_dclosed lt → lty_mfreeb lt = true → pm_kind pm = syn_kind 𝔄 → Closed [] e →
      Closed [] em → m ≤ k + 1 → (⊢ drop_ev E e k l R) →
      (syn_kind 𝔄 = MKVtable → ⊢ drop_mev E em km pm R) → tail_mfacts 𝔄 l pm →
      R -∗ lty_omemb m lt pm l -∗
      (R -∗ mem_bytes l (lty_msize lt pm) -∗ Φ #☠) -∗
      WP drop_boxes lt e em @ E {{ Φ }}) lts →
    ltys_dclosed lts → fields_mfreeb u lts = true →
    (u = true → match last 𝔅l with Some 𝔗 => syn_vsized 𝔗 ∧ pm_kind pm = syn_kind 𝔗 | None => True end) →
    Closed [] e → Closed [] em → m ≤ k + 1 → (⊢ drop_ev E e k l R) →
    (syn_kind (gstructₛ Lay u 𝔄l) = MKVtable → ⊢ drop_mev E em km pm R) →
    tail_mfacts (gstructₛ Lay u 𝔄l) l pm →
    R -∗ fields_omem mem_bytes m l u pm (drop j (struct_goffsets Lay u 𝔄l pm)) lts -∗
    (R -∗ ([∗ list] f ∈ zip (drop j (struct_goffsets Lay u 𝔄l pm)) (fmtys u pm 𝔅l),
        mem_bytes (l +ₗ Z.of_nat f.1) (mty_size f.2)) -∗ Ψ #☠) -∗
    WP fields_drop e em Lay u 𝔄l j lts @ E {{ Ψ }}.
  Proof.
    intros ? Hj Hall. induction Hall as [|𝔄 𝔅l lt lts Hlt _ IH] in j, Hj, Ψ |- *;
      intros Hd Hf Hu ?? Hm Hev Hmev Htf; iIntros "R M HΨ".
    - rewrite /fields_drop. iApply wp_value. iApply ("HΨ" with "R").
      by destruct (drop j (struct_goffsets Lay u 𝔄l pm)).
    - have Hjl : j < length 𝔄l.
      { have := f_equal length Hj. rewrite length_drop /=. lia. }
      have Hj' : drop (S j) 𝔄l = 𝔅l.
      { by rewrite -Nat.add_1_r -drop_drop Hj. }
      rewrite (drop_S _ (struct_goffset Lay u 𝔄l pm j)); last first.
      { by apply struct_goffset_lookup. }
      set o := struct_goffset Lay u 𝔄l pm j. cbn [fields_mfreeb] in Hf.
      apply andb_true_iff in Hf as [Hf1 Hf2]. iDestruct "M" as "[M1 M2]". destruct Hd as [Hd1 Hd2].
      rewrite fields_drop_cons. have ? := fields_drop_closed e em Lay u 𝔄l (S j) lts Hd2 _ _.
      have Hca : Closed [] (field_addr_expr e em Lay u 𝔄l j 𝔄 (hnilb lts)) by apply _.
      wp_bind (drop_boxes _ _ _).
      (* The field: the tail at [pm] (at the tail offset at [pm] if it has a trait-object kind),
         or a sized field at [PMThin]. *)
      iAssert (∀ Φ, (R -∗ mem_bytes (l +ₗ o) (mty_size (if u && (if 𝔅l is [] then true else false)
          then lm_vmty (syn_meta 𝔄) pm else syn_mty 𝔄)) -∗ Φ #☠) -∗
        WP drop_boxes lt (field_addr_expr e em Lay u 𝔄l j 𝔄 (hnilb lts)) em @ E {{ Φ }})%I
        with "[R M1]" as "W".
      { iIntros (Φ) "HΦ".
        destruct (u && hnilb lts && bool_decide (syn_kind 𝔄 = MKVtable)) eqn:Hc.
        - (* the tail of a trait-object kind *)
          apply andb_true_iff in Hc as [[-> Hn]%andb_true_iff Hk%bool_decide_eq_true].
          destruct lts as [|? ? ? ?]; [|done]. cbn [hnilb andb] in Hf1 |- *. simpl in Hu.
          destruct (Hu eq_refl) as [Hv Hkp].
          have Hks : syn_kind (gstructₛ Lay true 𝔄l) = MKVtable.
          { have Hel : 𝔄l = take j 𝔄l ++ [𝔄] by rewrite -Hj take_drop.
            cbn [syn_kind]. rewrite {1}Hel fmap_app /= last_snoc. done. }
          destruct (tail_mstep_drop Lay 𝔄l j 𝔄 l pm Hj Hk Htf)
            as (Hlv & a & Ha & Ha0 & Hr & Hoffset & Htf').
          have Hev' := drop_ev_tail E e em k km l R _ (syn_meta 𝔄) pm a
            ltac:(by rewrite -syn_kind_meta Hkp) Hlv Ha Ha0 Hr Hev (Hmev Hks).
          rewrite Hoffset -/o in Hev' Htf'. rewrite field_addr_expr_tail // in Hca |- *.
          iApply (Hlt m (k + 1) km pm (l +ₗ o) _ em R _ Hd1 Hf1 Hkp Hca _ ltac:(lia) Hev'
            (λ _, Hmev Hks) Htf' with "R M1").
          iIntros "R B". iApply ("HΦ" with "R"). by rewrite /lty_msize syn_msize_vmty.
        - (* a static offset *)
          have Ho' : o = struct_goffset Lay u 𝔄l PMThin j by apply (struct_goffset_drop Lay u 𝔄l j 𝔄 𝔅l lts).
          rewrite field_addr_expr_static // -Ho'.
          have Hev' := drop_ev_offset E e k l R o Hev.
          rewrite hnilb_nil in Hf1 Hc |- *. destruct u, 𝔅l; simpl in Hf1, Hc |- *.
          + simpl in Hu. destruct (Hu eq_refl) as [Hv Hk].
            apply bool_decide_eq_false in Hc.
            iApply (Hlt m (k + 1) km pm (l +ₗ o) (e +ₗ #o)%E em R _ Hd1 Hf1 Hk _ _ ltac:(lia) Hev'
              (λ H, False_rect _ (Hc H)) (tail_mfacts_nvt _ _ _ Hc) with "R M1").
            iIntros "R B". iApply ("HΦ" with "R"). by rewrite /lty_msize syn_msize_vmty.
          + apply andb_true_iff in Hf1 as [Hs Hf1]. rewrite Hs. have Hs0 := lty_sized_sized _ Hs.
            iApply (Hlt m (k + 1) km PMThin (l +ₗ o) (e +ₗ #o)%E em R _ Hd1 Hf1
              (eq_sym (syn_kind_sized _ Hs0)) _ _ ltac:(lia) Hev'
              (λ Hk0, ltac:(by rewrite syn_kind_sized in Hk0)) (tail_mfacts_sized _ _ _ Hs0) with "R M1").
            iIntros "R B". iApply ("HΦ" with "R").
            by rewrite /lty_msize (syn_msize_sized _ _ Hs0).
          + apply andb_true_iff in Hf1 as [Hs Hf1]. rewrite Hs. have Hs0 := lty_sized_sized _ Hs.
            iApply (Hlt m (k + 1) km PMThin (l +ₗ o) (e +ₗ #o)%E em R _ Hd1 Hf1
              (eq_sym (syn_kind_sized _ Hs0)) _ _ ltac:(lia) Hev'
              (λ Hk0, ltac:(by rewrite syn_kind_sized in Hk0)) (tail_mfacts_sized _ _ _ Hs0) with "R M1").
            iIntros "R B". iApply ("HΦ" with "R").
            by rewrite /lty_msize (syn_msize_sized _ _ Hs0).
          + apply andb_true_iff in Hf1 as [Hs Hf1]. rewrite Hs. have Hs0 := lty_sized_sized _ Hs.
            iApply (Hlt m (k + 1) km PMThin (l +ₗ o) (e +ₗ #o)%E em R _ Hd1 Hf1
              (eq_sym (syn_kind_sized _ Hs0)) _ _ ltac:(lia) Hev'
              (λ Hk0, ltac:(by rewrite syn_kind_sized in Hk0)) (tail_mfacts_sized _ _ _ Hs0) with "R M1").
            iIntros "R B". iApply ("HΦ" with "R").
            by rewrite /lty_msize (syn_msize_sized _ _ Hs0). }
      iApply "W". iIntros "R B1". wp_seq.
      iApply (IH with "R M2"); [done|..]; try done.
      { intros Hu'. specialize (Hu Hu'). simpl in Hu. by destruct 𝔅l. }
      iIntros "R Bs". iApply ("HΨ" with "R"). simpl. iFrame.
  Qed.

  Local Lemma wp_elems_drop E {𝔅} (lt: lty 𝔅) m k (l: thin_ptr) (e: expr) (R: iProp Σ) Ψ j n :
    ↑naN ⊆ E →
    (∀ m k (l: thin_ptr) (e: expr) (R: iProp Σ) Φ, Closed [] e → m ≤ k + 1 → (⊢ drop_ev E e k l R) →
      R -∗ lty_omemb m lt PMThin l -∗
      (R -∗ mem_bytes l (syn_bsize 𝔅) -∗ Φ #☠) -∗
      WP drop_boxes lt e (#☠)%E @ E {{ Φ }}) →
    lty_dclosed lt → Closed [] e → m ≤ k + 1 → (⊢ drop_ev E e k l R) →
    R -∗ ([∗ list] i ↦ _ ∈ seq 0 n, lty_omemb m lt PMThin (l +ₗ ((j + i) * syn_bsize 𝔅)%nat)) -∗
    (R -∗ ([∗ list] i ↦ _ ∈ seq 0 n, mem_bytes (l +ₗ ((j + i) * syn_bsize 𝔅)%nat) (syn_bsize 𝔅))
      -∗ Ψ #☠) -∗
    WP elems_drop e lt j n @ E {{ Ψ }}.
  Proof.
    intros ? Hlt Hd ? Hm Hev. induction n as [|n IH] in j, Ψ |- *; iIntros "R M HΨ".
    - rewrite /elems_drop /=. iApply wp_value. by iApply ("HΨ" with "R").
    - cbn [seq]. rewrite !big_sepL_cons Nat.add_0_r. iDestruct "M" as "[M1 M2]".
      rewrite elems_drop_S. have ? := elems_drop_closed e lt (S j) n Hd _.
      have Hev' := drop_ev_offset E e k l R (j * syn_bsize 𝔅) Hev.
      wp_bind (drop_boxes _ _ _).
      iApply (Hlt m (k + 1) (l +ₗ (j * syn_bsize 𝔅)%nat) (e +ₗ #(j * syn_bsize 𝔅)%nat)%E R _ _
        ltac:(lia) Hev' with "R M1"). iIntros "R B1". wp_seq.
      rewrite (big_sepL_pos_irrel (seq 1 n) (seq 0 n)); [|by rewrite !length_seq].
      iApply (IH _ (S j) with "R [M2]").
      { iApply (big_sepL_mono with "M2"). intros i _ _. by rewrite Nat.add_succ_r. }
      iIntros "R Bs". iApply ("HΨ" with "R"). iFrame "B1".
      rewrite (big_sepL_pos_irrel (seq 1 n) (seq 0 n)); [|by rewrite !length_seq].
      iApply (big_sepL_mono with "Bs"). intros i _ _. by rewrite Nat.add_succ_r.
  Qed.

  Lemma wp_drop_boxes {𝔄} (lt: lty 𝔄) m k km pm (l: thin_ptr) (e em: expr) (R: iProp Σ) E Φ :
    ↑naN ⊆ E → lty_dclosed lt → lty_mfreeb lt = true → pm_kind pm = syn_kind 𝔄 → Closed [] e →
    Closed [] em → m ≤ k + 1 → (⊢ drop_ev E e k l R) →
    (syn_kind 𝔄 = MKVtable → ⊢ drop_mev E em km pm R) → tail_mfacts 𝔄 l pm →
    R -∗ lty_omemb m lt pm l -∗
    (R -∗ mem_bytes l (lty_msize lt pm) -∗ Φ #☠) -∗
    WP drop_boxes lt e em @ E {{ Φ }}.
  Proof.
    intros ?. revert m k km pm l e em R Φ.
    induction 𝔄, lt as [𝔄 ty| |𝔄 lt κ' IH|𝔄 n lt IH|𝔄l Lay u lts IH| |𝔄l EL tyl i lt IH|𝔄 lt κ' IH|𝔄 ty|𝔄 lt κ' IH|𝔄 ty|𝔄 lte IHe|𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2|𝔄 n Hn ty0 lt IH|𝔄l UL tyl i lt IH|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX]
      using lty_ind'; intros m k km pm l e em R Φ Hdc Hf Hk Hce Hcem Hm Hev Hmev Htf;
      cbn [lty_mfreeb] in Hf; try done;
      rewrite ?lty_omem_struct ?drop_boxes_struct ?drop_boxes_array; cbn [drop_boxes];
      iIntros "R M HΦ".
    - (* OfTy *)
      iApply wp_value. cbn [lty_omem_gen]. rewrite Hf. iDestruct "M" as "[M _]".
      by iApply ("HΦ" with "R M").
    - (* UniqLty *) iApply wp_value. iDestruct "M" as "[M _]". by iApply ("HΦ" with "R M").
    - (* OwnPtrLty *)
      cbn [lty_omem_gen]. iDestruct "M" as (l' pm') "(Pt & %Hk' & M)".
      rewrite (_ : lty_msize (OwnPtrLty n lt) pm = syn_bsize (boxₛ 𝔄)); [|done].
      destruct (own_freeb n lt) eqn:Hfb; last first.
      { iApply wp_value. iApply ("HΦ" with "R"). by iApply (ptr_vcell_mem_bytes_box with "Pt"). }
      iDestruct "M" as (Hok) "[Fr M]". apply andb_true_iff in Hfb as [Hf' Hn].
      iEval (rewrite /oroot_frm) in "Fr". iDestruct "Fr" as "[Fr #Vtable]".
      (* The vtables of the pointee, for the metadata of the pointee ([meta_expr]). *)
      iAssert (▷^(k + 2) pm_vtable_own pm')%I as "#Vtk".
      { iApply (bi.laterN_le (S m)); [lia|]. by rewrite -bi.laterN_later. }
      set R' := (R ∗ ptr_vcell l l' pm' ∗ ▷^(k + 2) pm_vtable_own pm')%I.
      have Hev': ⊢ drop_ev E (ptr_load_expr 𝔄 e) (k + 1) l' R'.
      { iIntros (Ψ P) "(R & Pt & Vk) P HΨ".
        iApply (wp_wand with "[R Pt P]").
        { iApply (wp_ptr_load_pm_later (𝔄:=𝔄) E e l l' pm' (R ∗ P)%I with "[R P] Pt"); [done|].
          iApply (Hev $! _ (▷ P)%I with "R [P]"); [by rewrite bi.laterN_add|].
          iIntros "R P". by iFrame. }
        iIntros (w) "(-> & [R P] & Pt)". iApply ("HΨ" with "[$R $Pt $Vk] P"). }
      have Hmev' := drop_mev_meta (𝔄:=𝔄) E e k l l' pm' R Hk' Hev.
      have Htf' := tail_mfacts_okm 𝔄 l' pm' Hok.
      have ?: Closed [] (meta_expr 𝔄 e) by apply _.
      have ?: Closed [] (size_expr 𝔄 e) by apply size_expr_closed.
      have ?: Closed [] (align_expr 𝔄 e) by apply align_expr_closed.
      have ?: Closed [] (ptr_load_expr 𝔄 e) by apply _.
      destruct (lty_sized lt) eqn:Hs.
      + (* a sized pointee *)
        apply bool_decide_eq_true in Hn.
        wp_bind (drop_boxes lt (ptr_load_expr 𝔄 e) _).
        iApply (IH (m + 1) (k + 1) (k + 2) pm' l' (ptr_load_expr 𝔄 e) (meta_expr 𝔄 e) R'
          _ Hdc Hf' Hk' _ _ ltac:(lia) Hev' (λ _, Hmev') Htf' with "[$R $Pt $Vtk] M").
        iIntros "(R & Pt & _) (%bs & Pt' & %Hl)". wp_seq.
        rewrite /size_expr /align_expr. rewrite /lty_sized in Hs. rewrite Hs.
        have Hs0 : syn_sized 𝔄 by rewrite Hs. rewrite /lty_size in Hn.
        rewrite /lty_msize (syn_msize_sized _ _ Hs0) in Hl.
        wp_bind (ptr_load_expr _ _). iApply (Hev' with "[$R $Pt $Vtk] [Fr]").
        { iApply (bi.laterN_le with "Fr"). lia. }
        iIntros "(R & Pt & _) Fr".
        iEval (rewrite (syn_msize_sized _ _ Hs0) (syn_malign_sized _ _ Hs0) -Hn
          freeable_sz_full) in "Fr".
        iApply (wp_delete_bytes bs with "[Pt' Fr]");
          [done|by rewrite Hl -Hn|apply (lty_align_pow2 lt)|..].
        { iFrame "Pt'". rewrite Hl -Hn /lty_align. iDestruct "Fr" as "[$|%]"; by iRight. }
        iIntros "!> _". iApply ("HΦ" with "R"). by iApply (ptr_vcell_mem_bytes_box with "Pt").
      + (* an unsized pointee: the size from the metadata in the cell (and the vtable of a
           trait object, in the facts of the pointee) *)
        rewrite /lty_sized in Hs. destruct Hok as (Hr & [Hs'|(HK & Hpv & Hal' & Hv)] & _);
          [by rewrite Hs in Hs'|].
        wp_bind (drop_boxes lt (ptr_load_expr 𝔄 e) _).
        iApply (IH (m + 1) (k + 1) (k + 2) pm' l' (ptr_load_expr 𝔄 e) (meta_expr 𝔄 e) R'
          _ Hdc Hf' Hk' _ _ ltac:(lia) Hev' (λ _, Hmev') Htf' with "[$R $Pt $Vtk] M").
        iIntros "(R & Pt & _) (%bs & Pt' & %Hl)". wp_seq.
        rewrite /size_expr /align_expr Hs.
        (* [ComputeSize] *)
        wp_bind (UnOp _ _).
        iApply (wp_wand with "[R Pt]").
        { iApply (wp_size_of_pm (𝔄:=𝔄) _ _ l' l' pm' (R ∗ ptr_vcell l l' pm')%I with "[R Pt]");
            [done|done|done|done|].
          iApply (wp_wand with "[R Pt]").
          { iApply (wp_ptr_vload_pm (𝔄:=𝔄) _ _ _ _ _ R (▷ pm_vtable_own pm')%I Hk' with "[R] Pt").
            iApply (Hev $! _ (▷ ▷ pm_vtable_own pm')%I with "R [Vtable]").
            { iDestruct (bi.laterN_le m (k + 2) with "Vtable") as "Vtable2"; [lia|].
              iEval (rewrite bi.laterN_add) in "Vtable2". iExact "Vtable2". }
            iIntros "R Vtable'". by iFrame. }
          iIntros (?) "(-> & R & Pt & Vtable')". by iFrame. }
        iIntros (?) "[-> [R Pt]]".
        (* [ComputeAlign] *)
        wp_bind (UnOp _ _).
        iApply (wp_wand with "[R Pt]").
        { iApply (wp_align_of_pm (𝔄:=𝔄) _ _ l' l' pm' (R ∗ ptr_vcell l l' pm')%I with "[R Pt]");
            [done|done|done|done|].
          iApply (wp_wand with "[R Pt]").
          { iApply (wp_ptr_vload_pm (𝔄:=𝔄) _ _ _ _ _ R (▷ pm_vtable_own pm')%I Hk' with "[R] Pt").
            iApply (Hev $! _ (▷ ▷ pm_vtable_own pm')%I with "R [Vtable]").
            { iDestruct (bi.laterN_le m (k + 2) with "Vtable") as "Vtable2"; [lia|].
              iEval (rewrite bi.laterN_add) in "Vtable2". iExact "Vtable2". }
            iIntros "R Vtable'". by iFrame. }
          iIntros (?) "(-> & R & Pt & Vtable')". by iFrame. }
        iIntros (?) "[-> [R Pt]]".
        wp_bind (ptr_load_expr _ _). iApply (Hev' with "[$R $Pt $Vtk] [Fr]").
        { iApply (bi.laterN_le with "Fr"). lia. }
        iIntros "(R & Pt & _) Fr". rewrite /syn_malign Hs freeable_sz_full.
        rewrite /lty_msize in Hl.
        iApply (wp_delete_bytes bs with "[Pt' Fr]");
          [done|by rewrite Hl|apply mty_align_pow2, lm_wf_vmty, syn_meta_wf|..].
        { iFrame "Pt'". rewrite Hl. iDestruct "Fr" as "[$|%]"; by iRight. }
        iIntros "!> _". iApply ("HΦ" with "R"). by iApply (ptr_vcell_mem_bytes_box with "Pt").
    - (* GStructLty *)
      apply andb_true_iff in Hf as [Hu Hf]. iDestruct "M" as "[M Pad]".
      have Hd := proj1 (lty_dclosed_struct Lay u lts) Hdc.
      iApply (wp_fields_drop _ _ _ _ _ _ _ _ _ _ Lay u 𝔄l 0 pm with "R M [Pad HΦ]");
        [done|apply drop_0|done|done|done| |done..|].
      { intros ->. destruct (last 𝔄l) as [𝔗|] eqn:Elast; [|done]. simpl in Hu.
        split; [by rewrite Hu|]. rewrite Hk /= fmap_last Elast. done. }
      iIntros "R Bs". iApply ("HΦ" with "R"). iApply mem_bytes_gstruct. by iFrame.
    - (* SumLty *)
      apply andb_true_iff in Hf as [Hs Hf].
      have Hb := enum_offset_bound EL 𝔄l i.
      have Hsz: lty_msize (SumLty EL tyl i lt) pm = (enum_offset EL 𝔄l i + (lty_size lt +
          (enum_size EL 𝔄l - (enum_offset EL 𝔄l i + lty_size lt))))%nat.
      { rewrite /lty_msize (_: syn_msize (enumₛ EL 𝔄l) pm = syn_bsize (enumₛ EL 𝔄l)); [|done].
        rewrite syn_bsize_enum /lty_size. lia. }
      rewrite Hsz. cbn [lty_omem_gen]. rewrite Hs.
      iDestruct "M" as "(Rest & M)".
      have Hev2 := drop_ev_offset E e k l R (enum_offset EL 𝔄l i) Hev.
      have Hs0 := lty_sized_sized _ Hs.
      iApply (IH m (k + 1) 0 PMThin (l +ₗ enum_offset EL 𝔄l i) (e +ₗ #(enum_offset EL 𝔄l i))%E (#☠)%E R _
        Hdc Hf (eq_sym (syn_kind_sized _ Hs0)) _ _ ltac:(lia) Hev2
        (λ Hk0, ltac:(by rewrite syn_kind_sized in Hk0)) (tail_mfacts_sized _ _ _ Hs0) with "R M [-]").
      iIntros "R Pt". iApply ("HΦ" with "R [-]"). rewrite /lty_msize (syn_msize_sized _ _ Hs0).
      iDestruct "Rest" as (b1 b2) "(B1 & B2 & %Hr & _)". destruct Hr as (H1 & H2 & _).
      iApply mem_bytes_app. iSplitL "B1"; [iExists b1; by iFrame|].
      iApply mem_bytes_app. iFrame "Pt". iExists b2. rewrite shift_thin_ptr_assoc_nat. iFrame.
      iPureIntro. rewrite /lty_size. lia.
    - (* ShrLty *) iApply wp_value. iDestruct "M" as "[M _]". by iApply ("HΦ" with "R M").
    - (* OfRes *) iApply wp_value. iDestruct "M" as "[M _]". by iApply ("HΦ" with "R M").
    - (* ResUniqLty *) iApply wp_value. iDestruct "M" as "[M _]". by iApply ("HΦ" with "R M").
    - (* Moved *) iApply wp_value. iDestruct "M" as "[M _]". by iApply ("HΦ" with "R M").
    - (* SliceLty *)
      cbn [lty_mfreeb] in Hf. cbn [lty_omem_gen]. rewrite Hf.
      iApply wp_value. iApply ("HΦ" with "R"). destruct pm as [|n|]; [done| |done].
      by iApply mem_bytes_elems.
    - (* ArrayLty *)
      apply andb_true_iff in Hf as [Hs Hf]. cbn [lty_omem_gen]. iDestruct "M" as (->) "M".
      rewrite Hs.
      have Hs0 := lty_sized_sized _ Hs.
      have Hlt : ∀ m' k' (l'': thin_ptr) e' (R': iProp Σ) Φ', Closed [] e' → m' ≤ k' + 1 →
        (⊢ drop_ev E e' k' l'' R') → R' -∗ lty_omemb m' lt PMThin l'' -∗
        (R' -∗ mem_bytes l'' (syn_bsize 𝔄) -∗ Φ' #☠) -∗ WP drop_boxes lt e' (#☠)%E @ E {{ Φ' }}.
      { intros m' k' l'' e' R' Φ' ?? Hev''. iIntros "R M HΦ".
        iApply (IH m' k' 0 with "R M"); [done|done|exact (eq_sym (syn_kind_sized _ Hs0))|..]; try done.
        { intros Hk0. by rewrite syn_kind_sized in Hk0. }
        { by apply tail_mfacts_sized. }
        iIntros "R B". iApply ("HΦ" with "R"). by rewrite /lty_msize (syn_msize_sized _ _ Hs0). }
      iApply (wp_elems_drop E lt m k l e R _ 0 n ltac:(done) Hlt Hdc ltac:(done) Hm Hev with "R M").
      iIntros "R Bs". iApply ("HΦ" with "R"). by iApply mem_bytes_elems.
    - (* ConcatLty *)
      apply andb_true_iff in Hf as [[Hend Hf1]%andb_true_iff Hf2]. apply negb_true_iff in Hend.
      cbn [drop_boxes]. rewrite Hend. cbn [lty_omem_gen].
      iDestruct "M" as ([Hok Hle]) "[M1 M2]".
      destruct pm as [|k0|]; [done| |done]. simpl in Hle.
      destruct Hdc as (Hc & Hd1 & Hd2).
      have ? := px_expr_closed px (syn_bsize 𝔄) Hend Hc.
      have ?: Closed [] (drop_boxes lt2 (e +ₗ px_expr px (syn_bsize 𝔄))%E (#☠)%E)
        by apply drop_boxes_closed; [done|apply _|apply _].
      wp_bind (drop_boxes lt1 e _).
      iApply (IH1 m k 0 (PMLen (px_len px k0)) l e (#☠)%E R _ Hd1 Hf1 eq_refl _ _ Hm Hev
        (λ H, ltac:(done)) (λ H, ltac:(done)) with "R M1"). iIntros "R B1". wp_seq.
      have Hev2 := drop_ev_px E e k l R px k0 (syn_bsize 𝔄) Hend Hok Hev.
      iApply (IH2 m (k + 1) 0 (PMLen (k0 - px_len px k0)) (l +ₗ (px_len px k0 * syn_bsize 𝔄)%nat)
        (e +ₗ px_expr px (syn_bsize 𝔄))%E (#☠)%E R _ Hd2 Hf2 eq_refl _ _ ltac:(lia) Hev2
        (λ H, ltac:(done)) (λ H, ltac:(done)) with "R M2").
      iIntros "R B2".
      iApply ("HΦ" with "R"). rewrite /lty_msize /=.
      rewrite (_: (k0 * syn_bsize 𝔄)%nat = (px_len px k0 * syn_bsize 𝔄 + (k0 - px_len px k0) * syn_bsize 𝔄)%nat);
        [|nia].
      iApply mem_bytes_app. iFrame.
    - (* AsSliceLty *)
      cbn [lty_omem_gen]. iDestruct "M" as "[M _]".
      iApply (IH m k 0 with "R M"); try done; [by intros ?..|]. iIntros "R B".
      iApply ("HΦ" with "R"). rewrite /lty_msize /= syn_bsize_array. done.
    - (* MaybeMoved *)
      iApply wp_value. cbn [lty_omem_gen]. rewrite Hf. iDestruct "M" as "[M _]".
      by iApply ("HΦ" with "R M").
  Qed.
End drop_boxes.

(** * Resolving and dropping places rooted at an owned location *)

Section oplace.
  Context `{!typeG Σ}.

  (** Dropping an owned place: the unblocked leaves are resolved, the pointees of the
      owned pointers of the place are freed ([drop_boxes], recursively, if their memory
      is owned, [own_freeb]), and the memory of the place is freed ([Free] of its bytes).
      The pointees of owned pointers in unblocked leaves ([OfTy (own_ty …)]) are
      leaked. No leaf of the place itself may be blocked or shared ([lty_freeb]): their
      memory is lent. *)

  (** The size of the pointee of a fat pointer [e] (to a value of [𝔄]): MiniRust's [ComputeSize]
      of its layout at its metadata. *)
  Definition root_size_expr (𝔄: syn_type) (e: expr) : expr :=
    UnOp (SizeOfOp (lm_strategy (syn_meta 𝔄))) (UnOp MetaOp e).

  (** The alignment of the pointee of a fat pointer [e] (to a value of [𝔄]): MiniRust's
      [ComputeAlign] of its layout at its metadata. *)
  Definition root_align_expr (𝔄: syn_type) (e: expr) : expr :=
    UnOp (AlignOfOp (lm_strategy (syn_meta 𝔄))) (UnOp MetaOp e).

  (** Dropping an owned place of an unsized type (a slice place, a trait object, or a struct
      with an unsized tail), as [type_drop_oplace_instr]: the block of the root has the size and
      the alignment of its value, computed from the metadata of the root pointer
      ([root_size_expr], [root_align_expr]; for a trait object from its vtable, in the facts of
      the root); the address of the place is that of
      the fat pointer ([shr_root_expr]). *)
  Lemma type_drop_oplace_fat_gen {𝔄} E L I p n (lt: lty 𝔄) (Φ: ~~𝔄 → blk_map → proph_asn → Prop) :
    syn_kind 𝔄 ≠ MKThin → lty_mfreeb lt = true →
    (∀ G F m x ζm d g tid l, Timeless G → ↑Nllft ∪ ↑prophN ∪ ↑uniqN ∪ ↑gmbN ⊆ F →
      llft_ctx -∗ lcnt_ctx -∗ proph_ctx -∗ uniq_ctx -∗ time_ctx -∗ elctx_interp E -∗
      (G &&{↑NllftG}&&> llctx_interp L) -∗ G -∗
      ltype_vown true (Owned m) lt (lty_rfn lt x ζm []) d g tid l ={F}=∗
        lty_omem m lt (prfn_pmeta (lty_rfn lt x ζm [])) l ∗
        |={F}▷=>^(m + d*(g+1)) |={F}=> ⟨π, Φ x ζm π⟩ ∗ G) →
    typed_instr E L I +[p ◁ₗown{n} lt]
      (drop_boxes lt (shr_root_expr 𝔄 p) (UnOp MetaOp p);;
        new_delete.delete [root_size_expr 𝔄 p; root_align_expr 𝔄 p; shr_root_expr 𝔄 p])%E
      (λ _, +[]) (λ post '-[x], λ mask π, Φ x.1.2 x.2 π → post -[] mask π).
  Proof.
    iIntros (HK Hf Rslv tid post mask iκs [x []])
      "#LFT #LCNT #TIME #PROPH #UNIQ #E L I [(%v & %Hp & Own) _] Obs".
    destruct x as [[[l bs0] x₀] ζm].
    iDestruct "Own" as (Hwf D d g) "(#⧖ & _ & -> & %Hvr & Vp & %Hle & Fr & Own)".
    have Hok : lty_pmok lt by apply (lty_pmok_of_wf (POwn n PHole) lt Hwf).
    rewrite oroot_ok_m in Hvr. rewrite oroot_fr_m.
    have Hns : ¬ syn_sized 𝔄 by intros ?%syn_kind_sized; congruence.
    iEval (rewrite /oroot_frm) in "Fr". iDestruct "Fr" as "[Fr #Vtable]".
    destruct Hvr as (Hr & [?|(_ & Hpv & Hal & Hv)] & Hk); [done|].
    set pm := syn_pmeta x₀ in Hr Hpv Hal Hk Hp |- *.
    have Hpm : prfn_pmeta (lty_rfn lt x₀ ζm []) = pm by apply lty_rfn_pmeta.
    iMod (llctx_interp_make_guarded with "L") as (γ) "[H1 [H2 [#Ghalf #Halfback]]]";
      [solve_ndisj|].
    iApply (wp_persistent_time_receipt with "TIME ⧖"); [solve_ndisj|]. iIntros "£ _".
    iDestruct (lc_weaken (1 + (advance_credits D - 1)) with "£") as "[£1 £]";
      [rewrite /advance_credits; lia|].
    iDestruct (vroot_bown_vown with "Own") as "Own".
    iMod (Rslv _ (⊤∖↑advN) with "LFT LCNT PROPH UNIQ TIME E Ghalf H1 Own") as "[M Upd]";
      [solve_ndisj|].
    iMod (lc_step_fupdN_elim_later with "[£] Upd") as "Upd".
    { iApply (lc_weaken with "£"). rewrite /advance_credits. nia. }
    iDestruct (invctx_interp_gcells with "I") as "[#GC I]".
    rewrite Hpm.
    iMod (lty_omem_forget_gc with "GC £1 M") as "M"; [solve_ndisj|].
    iMod "Upd" as "[Obs' H1]".
    iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
    have ?: Closed [] p by eapply eval_path_closed.
    (* The resource of the evaluations: the vtables of the root (persistent). *)
    have Hev: ⊢ drop_ev (⊤∖↑advN) (shr_root_expr 𝔄 p) 0 l (▷ pm_vtable_own pm).
    { iIntros (Ψ P) "Vtable P HΨ". iApply (wp_wand with "[P]").
      { iApply (wp_root_pm (𝔄:=𝔄) _ p l pm P); [done|].
        iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->". by iFrame. }
      iIntros (?) "[-> P]". by iApply ("HΨ" with "Vtable P"). }
    have Hmev: ⊢ drop_mev (⊤∖↑advN) (UnOp MetaOp p) 1 pm (▷ pm_vtable_own pm).
    { iIntros (Ψ P) "#Vtable P HΨ". wp_bind p.
      iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->".
      eapply (tac_wp_pure []); [apply (pure_un_op _ _ (pm_mval pm)); by destruct pm|done|tc_solve|].
      simpl. iApply wp_value. iApply ("HΨ" with "Vtable P Vtable"). }
    have ?: Closed [] (shr_root_expr 𝔄 p) by apply _.
    have ?: Closed [] (UnOp MetaOp p) by apply _.
    have ?: Closed [] (root_size_expr 𝔄 p) by rewrite /root_size_expr; apply _.
    have ?: Closed [] (root_align_expr 𝔄 p) by rewrite /root_align_expr; apply _.
    wp_bind (drop_boxes lt _ _).
    iApply (wp_drop_boxes lt 1 0 1 pm l (shr_root_expr 𝔄 p) (UnOp MetaOp p) _ (⊤∖↑advN) _
      ltac:(solve_ndisj) (lty_wfg_dclosed _ _ Hwf) Hf Hk _ _ ltac:(lia) Hev (λ _, Hmev)
      (λ _, conj Hr (conj Hpv Hal)) with "Vtable M").
    iIntros "_ (%bs & Pt & %Hl)". wp_seq.
    (* [ComputeSize] *)
    rewrite /root_size_expr. wp_bind (UnOp _ _).
    iApply (wp_wand with "[]").
    { iApply (wp_size_of_pm (𝔄:=𝔄) _ _ l l pm True%I); [done|done|done|done|].
      iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->". iSplit; [done|]. iSplit; [done|]. by iNext. }
    iIntros (?) "[-> _]".
    (* [ComputeAlign] *)
    rewrite /root_align_expr. wp_bind (UnOp _ _).
    iApply (wp_wand with "[]").
    { iApply (wp_align_of_pm (𝔄:=𝔄) _ _ l l pm True%I); [done|done|done|done|].
      iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->". iSplit; [done|]. iSplit; [done|]. by iNext. }
    iIntros (?) "[-> _]".
    wp_bind (shr_root_expr _ _). iApply (Hev with "[//] [//]"). iIntros "_ _".
    have Hsf : syn_sized 𝔄 = false.
    { apply not_true_iff_false. intros Ht. apply Hns. by rewrite Ht. }
    rewrite /syn_malign Hsf freeable_sz_full. rewrite /lty_msize in Hl.
    iApply (wp_delete_bytes bs with "[Pt Fr]");
      [solve_ndisj|by rewrite Hl|apply mty_align_pow2, lm_wf_vmty, syn_meta_wf|..].
    { iFrame "Pt". rewrite Hl. iDestruct "Fr" as "[$|%]"; by iRight. }
    iIntros "!> _". iExists -[]. iFrame "L I". iSplit; [done|].
    iCombine "Obs Obs'" as "Obs". iApply (proph_obs_impl with "Obs")=>/= ?[Imp ?]. by apply Imp.
  Qed.

  Lemma type_drop_oplace_fat_instr {𝔄} E L I p n (lt: lty 𝔄) Φ :
    syn_kind 𝔄 ≠ MKThin → lty_mfreeb lt = true → lty_resolve E L lt Φ →
    typed_instr E L I +[p ◁ₗown{n} lt]
      (drop_boxes lt (shr_root_expr 𝔄 p) (UnOp MetaOp p);;
        new_delete.delete [root_size_expr 𝔄 p; root_align_expr 𝔄 p; shr_root_expr 𝔄 p])%E
      (λ _, +[]) (λ post '-[x], λ mask π, Φ x.1.2 π → post -[] mask π).
  Proof.
    intros HK Hf Rslv. apply (type_drop_oplace_fat_gen _ _ _ _ _ lt (λ x _, Φ x)); [done..|].
    intros. apply (proj2 Rslv); done.
  Qed.

  (** Giving up the contents of an owned place, which becomes uninitialized: as
      [type_drop_oplace_instr] (the unblocked leaves are resolved, e.g. moved-out leaves
      [Moved ty] and uninitialized leaves [OfTy (↯ n)] with nothing, [lty_resolve_just];
      the pointees of the unfolded owned pointers are freed), but the memory of the place
      itself is kept, as the bytes of [↯{a} n] at the alignment [a] of the place (the
      taggers of the enums of the place are forgotten). E.g. a box all of whose fields have
      been moved out becomes a box of [↯{a} n] again, which can be re-used or freed
      ([type_drop_oplace_instr]). *)
  Lemma type_uninit_oplace_instr {𝔄} E L I p n (lt: lty 𝔄) Φ :
    lty_freeb lt = true → n = lty_size lt → lty_resolve E L lt Φ →
    typed_instr E L I +[p ◁ₗown{n} lt] (drop_boxes lt p #☠;; Skip)%E
      (λ _, +[p ◁ₗown{n} OfTy (↯{lty_align lt} n)])
      (λ post '-[x], λ mask π, Φ x.1.2 π →
        ∀ bs, length bs = n → post -[(((x.1.1.1, inr <$> bs), ()), [])] mask π).
  Proof.
    iIntros (Hf -> Rslv tid post mask iκs [x []])
      "#LFT #LCNT #TIME #PROPH #UNIQ #E L I [(%v & %Hp & Own) _] Obs".
    destruct x as [[[l bs0] x₀] ζm].
    iDestruct "Own" as (Hwf D d g) "(#⧖ & _ & -> & %Hvr & Vp & %Hle & Fr & Own)".
    have Hsz := lty_freeb_sized lt Hf. have ? : Sized 𝔄 := Hsz.
    iAssert (ltype_vown true (Owned 1) lt (lty_rfn lt x₀ ζm []) d g tid l) with "[Own]" as "Own";
      [by iApply vroot_bown_vown|].
    iEval (rewrite ltype_vown_sized) in "Own".
    rewrite oroot_val_sized in Hp. rewrite oroot_ok_sized -/(lty_size lt) in Hvr.
    iEval (rewrite oroot_fr_sized -/(lty_size lt)) in "Fr".
    iMod (llctx_interp_make_guarded with "L") as (γ) "[H1 [H2 [#Ghalf #Halfback]]]";
      [solve_ndisj|].
    iApply (wp_persistent_time_receipt with "TIME ⧖"); [solve_ndisj|]. iIntros "£ _".
    iDestruct (lc_weaken (1 + (advance_credits D - 1)) with "£") as "[£1 £]";
      [rewrite /advance_credits; lia|].
    iMod (proj1 Rslv _ (⊤∖↑advN) with "LFT LCNT PROPH UNIQ TIME E Ghalf H1 Own") as "[M Upd]";
      [solve_ndisj|].
    iMod (lc_step_fupdN_elim_later with "[£] Upd") as "Upd".
    { iApply (lc_weaken with "£"). rewrite /advance_credits. nia. }
    iDestruct (invctx_interp_gcells with "I") as "[#GC I]".
    rewrite (prfn_pmeta_sized _ Hsz).
    iMod (lty_omem_forget_gc with "GC £1 M") as "M"; [solve_ndisj|].
    iDestruct (lty_omem_aligned with "M") as %Hal; [done|].
    iMod "Upd" as "[Obs' H1]".
    iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
    have ?: Closed [] p by eapply eval_path_closed.
    wp_bind (drop_boxes lt p _).
    have Hev: ⊢ drop_ev (⊤∖↑advN) p 0 l True.
    { iIntros (Ψ P) "_ P HΨ". wp_bind p. iApply wp_wand; [by iApply wp_eval_path|].
      iIntros (?) "->". by iApply ("HΨ" with "[//] P"). }
    iApply (wp_drop_boxes lt 1 0 0 PMThin l p (#☠)%E True%I (⊤∖↑advN) _ ltac:(solve_ndisj)
      (lty_wfg_dclosed _ _ Hwf) (lty_freeb_mfreeb lt Hf) (eq_sym (syn_kind_sized _ Hsz)) _ _
      ltac:(lia) Hev (λ Hk0, ltac:(by rewrite syn_kind_sized in Hk0))
      (tail_mfacts_sized _ _ _ Hsz) with "[//] M").
    iIntros "_ (%bs & Pt & %Hl)". rewrite /lty_msize syn_msize_sized // -/(lty_size lt) in Hl. iMod cumulative_time_receipt_0 as "⧗". wp_seq. wp_seq.
    set 𝔅' := uninitₛ (lty_size lt) (lty_align lt).
    iAssert (ltype_own_ogcp false false true false (OfTy (↯{lty_align lt} (lty_size lt))) (Owned 1)
      PatLeaf (inl (PlaceIn (() : ~~ 𝔅'))) d g tid l)%I with "[Pt]" as "H".
    { rewrite (ltype_own_gcp_sized (𝔄:=𝔅')). cbn [ltype_own_cogcp].
      rewrite /leaf_own /leaf_owned_s /leaf_owned /ofty_owned.
      iExists (). iSplit; [done|]. iSplitL; [|iNext; by rewrite /= /syn_vtable_own /=].
      iApply (bytes_own_of_bytes with "Pt").
      { rewrite /ty_align /= /uninit_align. destruct (_ && _); [done|apply thin_ptr_aligned_1]. }
      exists (VTuple []). split; [done|].
      rewrite decode_value_tuple decide_True //. }
    rewrite ltype_own_bown. iDestruct "H" as (tπ) "H".
    iDestruct (ltype_obown_ofty_plain with "H") as %(bs' & Hbs & Hlbs); [by intros []; eexists|].
    iDestruct (ltype_obown_ofty_nomarks with "H") as %Hnm.
    iExists -[(((l, inr <$> bs'), ()), [])]. iFrame "L I". iSplitR "Obs Obs'".
    { iSplit; [|done]. iExists _. iSplit; [done|]. iSplit; [iPureIntro; solve_lty_wf|].
      iExists D, d, g. iFrame "⧖ ⧗".
      rewrite oroot_ok_sized oroot_fr_sized.
      have Hal' : syn_align 𝔅' = syn_align 𝔄.
      { rewrite /syn_align /= uninit_align_divide //; [apply (lty_align_pow2 lt)|].
        apply mty_align_divide, syn_mty_wf. }
      rewrite Hal'. iSplit; [done|]. iSplit; [done|].
      iSplit. { iDestruct "Vp" as "[%Ha _]". apply lm_vmty_aligned in Ha. rewrite vptr_ok_Sized Hal'. done. }
      iSplit; [done|]. iFrame "Fr".
      iExists tπ. iFrame "H". iPureIntro. split=> π.
      - rewrite Hbs prfn_breg_in //.
      - rewrite Hnm Hbs length_fmap. apply bmark_ok_none. }
    iCombine "Obs Obs'" as "Obs". iApply (proph_obs_impl with "Obs")=>/= ?[Imp ?].
    apply Imp; [done|]. by rewrite Hlbs ty_vsize_sized ty_bsize_eq.
  Qed.
End oplace.

(** * Resolving and dropping owned places with nested unique borrows

    [lty_rslv E L lt Φ] generalizes [lty_resolve] (of [place_resolve.v]): the property [Φ]
    may also depend on the blocking map and the path of the place (the denotation of a
    blocked leaf is the final value of its reborrow, recorded in the blocking map). A
    nested unique borrow whose referent has only blocked (or prophecy-independent) leaves
    is resolved by pre-resolving its prophecy variable to the denotation of its referent,
    through its reservation (as [tctx_drop_vplace_uniq]); its inner
    borrows and the reborrows of its leaves are kept by their lenders. *)

Definition lty_srslv `{!typeG Σ} {𝔄} (E: elctx) (L: llctx) (lt: lty 𝔄)
    (Φ: ~~𝔄 → blk_map → lpath → proph_asn → Prop) : Prop :=
  ∀ G F m x ζm q d g tid l, Timeless G → ↑Nllft ∪ ↑prophN ∪ ↑uniqN ∪ ↑gmbN ⊆ F →
    llft_ctx -∗ lcnt_ctx -∗ proph_ctx -∗ uniq_ctx -∗ time_ctx -∗ elctx_interp E -∗
    (G &&{↑NllftG}&&> llctx_interp L) -∗ G -∗
    ltype_own (Owned m) lt (lty_rfn lt x ζm q) d g tid l ={F}=∗
      lty_omem m lt (prfn_pmeta (lty_rfn lt x ζm q)) l ∗
      |={F}▷=>^(m + d*(g+1)) |={F}=> ⟨π, Φ x ζm q π⟩ ∗ G.

(** At a fat position, as [lty_fresolve]. *)
Definition lty_frslv `{!typeG Σ} {𝔄} (E: elctx) (L: llctx) (lt: lty 𝔄)
    (Φ: ~~𝔄 → blk_map → lpath → proph_asn → Prop) : Prop :=
  ∀ G F m x ζm q d g tid l, Timeless G → ↑Nllft ∪ ↑prophN ∪ ↑uniqN ∪ ↑gmbN ⊆ F →
    llft_ctx -∗ lcnt_ctx -∗ proph_ctx -∗ uniq_ctx -∗ time_ctx -∗ elctx_interp E -∗
    (G &&{↑NllftG}&&> llctx_interp L) -∗ G -∗
    ltype_vown true (Owned m) lt (lty_rfn lt x ζm q) d g tid l ={F}=∗
      lty_omem m lt (prfn_pmeta (lty_rfn lt x ζm q)) l ∗
      |={F}▷=>^(m + d*(g+1)) |={F}=> ⟨π, Φ x ζm q π⟩ ∗ G.

Definition lty_rslv `{!typeG Σ} {𝔄} (E: elctx) (L: llctx) (lt: lty 𝔄)
    (Φ: ~~𝔄 → blk_map → lpath → proph_asn → Prop) : Prop :=
  lty_srslv E L lt Φ ∧ lty_frslv E L lt Φ.

Section lty_rslv.
  Context `{!typeG Σ}.

  Lemma lty_rslv_of {𝔄} E L (lt: lty 𝔄) Φ :
    lty_resolve E L lt Φ → lty_rslv E L lt (λ x _ _, Φ x).
  Proof. intros [Rslv FRslv]. split; intros ??????????; [apply Rslv|apply FRslv]. Qed.

  Lemma lty_rslv_intro {𝔄} E L (lt: lty 𝔄) Φ :
    lty_fatb lt = false ∨ syn_sized 𝔄 → lty_srslv E L lt Φ → lty_rslv E L lt Φ.
  Proof.
    intros Hl Rslv. split; [done|].
    iIntros (G F m x ζm q d g tid l ??) "LFT LCNT PROPH UNIQ TIME E L G Own".
    iAssert (ltype_own (Owned m) lt (lty_rfn lt x ζm q) d g tid l) with "[Own]" as "Own".
    { destruct Hl as [Hl|Hs]; [by rewrite ltype_vown_nonleaf|].
      have ?: Sized 𝔄 := Hs. by rewrite ltype_vown_sized. }
    iApply (Rslv with "LFT LCNT PROPH UNIQ TIME E L G Own"); done.
  Qed.

  (** The resolution of the fields of a struct (field [j] at the path [fcode j ++ q]). *)
  Fixpoint fields_rslv_pred' {𝔄l} :
      plist (λ 𝔄, ~~𝔄 → blk_map → lpath → proph_asn → Prop) 𝔄l →
      plist (~~) 𝔄l → blk_map → lpath → nat → proph_asn → Prop :=
    match 𝔄l with
    | [] => λ _ _ _ _ _ _, True
    | _ :: _ => λ '(Φ -:: Φl) '(x -:: xl) ζm q j π,
        Φ x ζm (fcode j ++ q) π ∧ fields_rslv_pred' Φl xl ζm q (S j) π
    end.

  (** The fields of a struct (field [j] at the path [fcode j ++ q]), the last one at the flag
      [f true] of a fat position and the others at [f false]. The tail of a struct with an
      unsized tail ([u]) gives its memory at the metadata [pm] of its refinement. *)
  Local Lemma fields_rslv {𝔄l} E L (lts: hlist lty 𝔄l) Φl (f: bool → bool) u pm G F m offsets xs
      ζm q j d g tid l :
    HForall_1 (λ _ lt Φ, lty_rslv E L lt Φ) lts Φl → Timeless G →
    ↑Nllft ∪ ↑prophN ∪ ↑uniqN ∪ ↑gmbN ⊆ F →
    u = false ∨ pm = default PMThin (last (prfns_pmeta (fields_rfn ζm q lts j xs))) ∨
      hnilb lts = true →
    ⊢ llft_ctx -∗ lcnt_ctx -∗ proph_ctx -∗ uniq_ctx -∗ time_ctx -∗ elctx_interp E -∗
      (G &&{↑NllftG}&&> llctx_interp L) -∗ G -∗
      fields_node offsets (hmap_lastb (λ _ b lt, ltype_own_gcp false (f b) false lt (Owned m)) true lts)
        (hcmap (λ _ lt, lty_pat lt) lts) (fields_rfn ζm q lts j xs) d g tid l ={F}=∗
      fields_omem mem_cell m l u pm offsets lts ∗
        |={F}▷=>^(m + d*(g+1)) |={F}=> ⟨π, fields_rslv_pred' Φl xs ζm q j π⟩ ∗ G.
  Proof.
    intros Hall. induction Hall as [|𝔅 𝔅l lt Φ lts Φl Hlt _ IH] in offsets, xs, j, G |- *;
      intros ?? Hpm.
    - iIntros "_ _ _ _ _ _ _ G _ !>". iSplit; [done|]. iApply step_fupdN_full_intro.
      iFrame "G". by iApply proph_obs_true.
    - destruct offsets as [|o offsets]; [by iIntros "_ _ _ _ _ _ _ _ []"|]. destruct xs as [x xs].
      iIntros "#LFT #LCNT #PROPH #UNIQ #TIME #E #L G [Own1 Own2]".
      change (match lts with +[] => true | _ => false end) with (hnilb lts).
      iMod (fractional.frac_split_guard_in_half with "G L") as (γ) "[H1 [H2 [#Gh #Back]]]";
        [solve_ndisj|].
      iAssert (|={F}=> lty_omem m lt (prfn_pmeta (lty_rfn lt x ζm (fcode j ++ q))) (l +ₗ o) ∗
        |={F}▷=>^(m + d*(g+1)) |={F}=> ⟨π, Φ x ζm (fcode j ++ q) π⟩ ∗ _)%I
        with "[H1 Own1]" as ">[M1 Upd1]".
      { destruct (f (hnilb lts)).
        - iApply (proj2 Hlt with "LFT LCNT PROPH UNIQ TIME E Gh H1 Own1"); done.
        - iApply (proj1 Hlt with "LFT LCNT PROPH UNIQ TIME E Gh H1 Own1"); done. }
      iMod (IH with "LFT LCNT PROPH UNIQ TIME E Gh H2 Own2") as "[M2 Upd2]"; [done..| |].
      { destruct (hnilb lts) eqn:Hn; [by do 2 right|].
        destruct Hpm as [?|[->|Hpm]]; [by left| |done]. right. left.
        rewrite fields_rfn_cons prfns_pmeta_cons.
        destruct lts as [|? ? lt' lts']; [done|]. by rewrite fields_rfn_cons prfns_pmeta_cons last_cons_cons. }
      iSplitL "M1 M2".
      { iModIntro. rewrite fields_omem_cons. iFrame "M2".
        destruct (hnilb lts) eqn:Hn.
        - destruct u; simpl.
          + destruct Hpm as [?|[->|?]]; [done| |done]. destruct lts; [|done]. done.
          + destruct (lty_sized lt) eqn:Hs; [|done].
            by rewrite (prfn_pmeta_sized _ (lty_sized_sized _ Hs)).
        - rewrite andb_false_r. destruct (lty_sized lt) eqn:Hs; [|done].
          by rewrite (prfn_pmeta_sized _ (lty_sized_sized _ Hs)). }
      iCombine "Upd1 Upd2" as "Upd". iModIntro.
      iApply (step_fupdN_wand with "Upd"). iIntros "[>[Obs1 H1] >[Obs2 H2]]".
      iMod (fupd_mask_mono with "(Back H1 H2)") as "$"; [solve_ndisj|].
      iModIntro. by iCombine "Obs1 Obs2" as "?".
  Qed.

  (** A struct, also with an unsized tail (at a fat position, its tail is at one). *)
  Lemma lty_rslv_struct {𝔄l} E L Lay u (lts: hlist lty 𝔄l) Φl :
    HForall_1 (λ _ lt Φ, lty_rslv E L lt Φ) lts Φl →
    lty_rslv E L (GStructLty Lay u lts) (λ x ζm q π, fields_rslv_pred' Φl x ζm q 0 π).
  Proof.
    intros Rslv.
    have Hpm : ∀ (xs: plist (~~) 𝔄l) ζm q, u = false ∨
      (if u then default PMThin (last (prfns_pmeta (fields_rfn ζm q lts 0 xs))) else PMThin) =
        default PMThin (last (prfns_pmeta (fields_rfn ζm q lts 0 xs))) ∨ hnilb lts = true.
    { intros. destruct u; [by right; left|by left]. }
    split; iIntros (G F m x ζm q d g tid l ??) "LFT LCNT PROPH UNIQ TIME E L G Own";
      rewrite lty_rfn_struct lty_omem_struct.
    - rewrite /ltype_own /=. iDestruct "Own" as "[Own Pad]".
      iFrame "Pad". rewrite prfn_pmeta_gstruct.
      rewrite -(hmap_lastb_const (λ _ lt, ltype_own_gcp false false false lt (Owned m)) true).
      iApply (fields_rslv _ _ _ _ (λ _, false) with "LFT LCNT PROPH UNIQ TIME E L G Own"); done.
    - rewrite /ltype_vown /=. iDestruct "Own" as "[Own Pad]".
      iFrame "Pad". rewrite prfn_pmeta_gstruct.
      iApply (fields_rslv _ _ _ _ (λ b, u && b) with "LFT LCNT PROPH UNIQ TIME E L G Own"); done.
  Qed.

  Local Lemma big_sepL_imap_eq {A B} (f: nat → A → B) (xs: list A) (Φ: nat → B → iProp Σ) :
    ([∗ list] k ↦ y ∈ imap f xs, Φ k y) ⊣⊢ [∗ list] k ↦ x ∈ xs, Φ k (f k x).
  Proof.
    induction xs as [|x xs IH] in f, Φ |- *; [done|]. rewrite imap_cons !big_sepL_cons.
    by rewrite (IH (λ k, f (S k)) (λ k, Φ (S k))).
  Qed.

  (** The elements [xs] of a slice place, from element [j] on (element [j + k] at the path
      [fcode (j + k) ++ q]). *)
  Local Lemma elems_rslv {𝔄} E L (lt: lty 𝔄) Φ G F m (xs: list (~~𝔄)) ζm q j d g tid l :
    lty_rslv E L lt Φ → Timeless G → ↑Nllft ∪ ↑prophN ∪ ↑uniqN ∪ ↑gmbN ⊆ F →
    ⊢ llft_ctx -∗ lcnt_ctx -∗ proph_ctx -∗ uniq_ctx -∗ time_ctx -∗ elctx_interp E -∗
      (G &&{↑NllftG}&&> llctx_interp L) -∗ G -∗
      ([∗ list] k ↦ x ∈ xs, ltype_own (Owned m) lt (lty_rfn lt x ζm (fcode (j + k) ++ q)) d g tid
        (l +ₗ ((j + k) * syn_bsize 𝔄)%nat)) ={F}=∗
      ([∗ list] k ↦ _ ∈ xs, if lty_sized lt then
        lty_omem m lt PMThin (l +ₗ ((j + k) * syn_bsize 𝔄)%nat) else True) ∗
        |={F}▷=>^(m + d*(g+1)) |={F}=>
          ⟨π, ∀ k x, xs !! k = Some x → Φ x ζm (fcode (j + k) ++ q) π⟩ ∗ G.
  Proof.
    intros Rslv. induction xs as [|x xs IH] in j, G |- *; intros ??.
    - iIntros "_ _ _ _ _ _ _ G _ !>". iSplit; [done|]. iApply step_fupdN_full_intro.
      iFrame "G". by iApply proph_obs_true.
    - iIntros "#LFT #LCNT #PROPH #UNIQ #TIME #E #L G Own". rewrite !big_sepL_cons.
      iDestruct "Own" as "[Own1 Own2]".
      iMod (fractional.frac_split_guard_in_half with "G L") as (γ) "[H1 [H2 [#Gh #Back]]]";
        [solve_ndisj|].
      iMod (proj1 Rslv with "LFT LCNT PROPH UNIQ TIME E Gh H1 Own1") as "[M1 Upd1]"; [done..|].
      iMod (IH _ (S j) with "LFT LCNT PROPH UNIQ TIME E Gh H2 [Own2]") as "[M2 Upd2]"; [done..| |].
      { iApply (big_sepL_mono with "Own2"). intros k y _. by rewrite Nat.add_succ_r. }
      iSplitL "M1 M2".
      { iModIntro. iSplitL "M1".
        - destruct (lty_sized lt) eqn:Hs; [|done].
          by rewrite (prfn_pmeta_sized _ (lty_sized_sized _ Hs)).
        - iApply (big_sepL_mono with "M2"). intros k y _. by rewrite Nat.add_succ_r. }
      iCombine "Upd1 Upd2" as "Upd". iModIntro.
      iApply (step_fupdN_wand with "Upd"). iIntros "[>[Obs1 H1] >[Obs2 H2]]".
      iMod (fupd_mask_mono with "(Back H1 H2)") as "$"; [solve_ndisj|].
      iModIntro. iCombine "Obs1 Obs2" as "Obs". iApply (proph_obs_impl with "Obs")=> π [H1 H2].
      intros [|k] y Hy; simpl in Hy.
      + by injection Hy as <-.
      + rewrite Nat.add_succ_r. by apply H2.
  Qed.

  (** An array place: its elements (element [j] at the path [fcode j ++ q]). *)
  Lemma lty_rslv_array {𝔄} E L n (lt: lty 𝔄) Φ :
    lty_rslv E L lt Φ →
    lty_rslv E L (ArrayLty n lt) (λ xs ζm q π, ∀ j x, xs !! j = Some x → Φ x ζm (fcode j ++ q) π).
  Proof.
    intros Rslv. apply lty_rslv_intro; [by left|].
    iIntros (G F m xs ζm q d g tid l ??) "LFT LCNT PROPH UNIQ TIME E L G Own".
    rewrite /ltype_own /= /array_node /elems_node. iDestruct "Own" as "[%Hn Own]".
    rewrite length_app length_imap length_fmap -length_app take_drop in Hn. subst n.
    rewrite take_ge // drop_ge //= app_nil_r big_sepL_imap_eq prfn_pmeta_slice length_imap.
    iMod (elems_rslv _ _ _ _ _ _ _ xs ζm q 0 with "LFT LCNT PROPH UNIQ TIME E L G [Own]")
      as "[M $]"; [done..| |].
    { iApply (big_sepL_mono with "Own"). intros k y Hy. simpl.
      rewrite /pat_nth /= lookup_replicate_2 //. by apply lookup_lt_Some in Hy. }
    iModIntro. iSplit; [done|].
    iApply (big_sepL_pos_irrel xs (seq 0 (length xs)) with "M"). by rewrite length_seq.
  Qed.

  Lemma lty_rsshape_fatb {𝔄} (lt: lty 𝔄) : lty_rsshape lt → lty_fatb lt = false.
  Proof. induction 𝔄, lt using lty_ind'; simpl; try done. Qed.

  (** A split slice place: its parts (at the paths [fcode 0 ++ q] and [fcode 1 ++ q]). *)
  Lemma lty_rslv_concat {𝔄} E L (lt1 lt2: lty (sliceₛ 𝔄)) px Φ1 Φ2 :
    lty_rsshape lt1 → lty_rsshape lt2 → lty_rslv E L lt1 Φ1 → lty_rslv E L lt2 Φ2 →
    lty_rslv E L (ConcatLty lt1 lt2 px) (λ xs ζm q π,
      Φ1 (take (px_len px (length xs)) xs) ζm (fcode 0 ++ q) π ∧ Φ2 (drop (px_len px (length xs)) xs) ζm (fcode 1 ++ q) π).
  Proof.
    intros Hs1 Hs2 Rslv1 Rslv2. apply lty_rslv_intro; [by left|].
    iIntros (G F m xs ζm q d g tid l ??) "#LFT #LCNT #PROPH #UNIQ #TIME #E #L G Own".
    rewrite /ltype_own /= /concat_node. iDestruct "Own" as "([%Hok %Hle] & Own1 & Own2)".
    rewrite (lty_rsshape_rshape lt1 Hs1) (lty_rsshape_rshape lt2 Hs2). cbn [slice_join].
    rewrite (ltype_own_gcp_nonleaf false true lt1); [|by apply lty_rsshape_fatb].
    rewrite (ltype_own_gcp_nonleaf false true lt2); [|by apply lty_rsshape_fatb].
    set r1 := lty_rfn lt1 (take (px_len px (length xs)) xs) ζm (fcode 0 ++ q).
    set r2 := lty_rfn lt2 (drop (px_len px (length xs)) xs) ζm (fcode 1 ++ q).
    have Hl1 : length (prfn_list r1) = px_len px (length xs).
    { rewrite length_lty_rfn_rsshape // length_take.
      rewrite length_app !length_lty_rfn_rsshape // -length_app take_drop in Hle. lia. }
    have Hlen : length (prfn_list r1) + length (prfn_list r2) = length xs.
    { rewrite length_app !length_lty_rfn_rsshape // -length_app take_drop in Hle.
      rewrite Hl1 /r2 length_lty_rfn_rsshape // length_drop. lia. }
    rewrite (_: length (prfn_list r1 ++ prfn_list r2) = length xs); [|by rewrite length_app].
    rewrite take_app_length' // drop_app_length' //.
    rewrite -!lty_rfn_rsshape //.
    iMod (fractional.frac_split_guard_in_half with "G L") as (γ) "[H1 [H2 [#Gh #Back]]]";
      [solve_ndisj|].
    iMod (proj1 Rslv1 with "LFT LCNT PROPH UNIQ TIME E Gh H1 Own1") as "[M1 Upd1]"; [done..|].
    iMod (proj1 Rslv2 with "LFT LCNT PROPH UNIQ TIME E Gh H2 Own2") as "[M2 Upd2]"; [done..|].
    iSplitL "M1 M2".
    { iModIntro. rewrite length_fmap length_app.
      rewrite (_: px_len px (length (prfn_list r1) + length (prfn_list r2)) = length (prfn_list r1));
        [|by rewrite Hlen Hl1].
      iSplit; [iPureIntro; split; [done|lia]|].
      rewrite (lty_rfn_rsshape lt1) // (lty_rfn_rsshape lt2) // !prfn_pmeta_slice.
      iFrame "M1".
      rewrite (_: length (prfn_list r1) + length (prfn_list r2) - length (prfn_list r1) =
        length (prfn_list r2)); [|lia]. by rewrite Hl1. }
    iCombine "Upd1 Upd2" as "Upd". iModIntro.
    iApply (step_fupdN_wand with "Upd"). iIntros "[>[Obs1 H1] >[Obs2 H2]]".
    iMod (fupd_mask_mono with "(Back H1 H2)") as "$"; [solve_ndisj|].
    iModIntro. by iCombine "Obs1 Obs2" as "?".
  Qed.

  (** An array viewed as a slice place: the slice place (at the path [fcode 0 ++ q]). *)
  Lemma lty_rslv_asslice {𝔄} E L n `{!ArrayLen n} (ty: type 𝔄) (lt: lty (sliceₛ 𝔄)) Φ :
    lty_rsshape lt → lty_rslv E L lt Φ →
    lty_rslv E L (AsSliceLty n ty lt) (λ xs ζm q π, Φ (array_to_list xs) ζm (fcode 0 ++ q) π).
  Proof.
    intros Hs Rslv. apply lty_rslv_intro; [by left|].
    iIntros (G F m xs ζm q d g tid l ??) "LFT LCNT PROPH UNIQ TIME E L G Own".
    rewrite /ltype_own /= /asslice_node. iDestruct "Own" as "[Own $]".
    set r := lty_rfn lt (array_to_list xs) ζm (fcode 0 ++ q).
    have Hl : length (prfn_list r) = n.
    { by rewrite length_lty_rfn_rsshape // length_array_to_list. }
    rewrite parray_to_list_set // -lty_rfn_rsshape //.
    iMod (proj1 Rslv with "LFT LCNT PROPH UNIQ TIME E L G Own") as "[M $]"; [done..|].
    iModIntro. by rewrite (lty_rfn_rsshape lt) // prfn_pmeta_slice Hl.
  Qed.

  Lemma lty_rslv_own {𝔄} E L n (lt: lty 𝔄) Φ :
    lty_rslv E L lt Φ → lty_rslv E L (OwnPtrLty n lt) (λ x ζm q π, Φ x.2 ζm (false :: q) π).
  Proof.
    intros Rslv. apply lty_rslv_intro; [by left|].
    iIntros (G F m x ζm q d g tid l ??) "LFT LCNT PROPH UNIQ TIME E L G Own".
    rewrite /ltype_own /=. destruct x as [[l' bs] x]. iDestruct "Own" as "(Pt & %Hvr & Vp & %Hd & Fr & %tπ' & _ & _ & Own)".
    iDestruct (ltype_bown_own with "Own") as "Own".
    iMod (proj2 Rslv with "LFT LCNT PROPH UNIQ TIME E L G Own") as "[M Upd]"; [done..|].
    iSplitL "Pt Fr M".
    { iModIntro. iExists l', _. iFrame "Pt". iSplit; [iPureIntro; apply syn_kind_pmeta|].
      destruct (own_freeb n lt); [|done]. rewrite oroot_ok_m in Hvr. rewrite oroot_fr_m.
      by iFrame. }
    iModIntro. iApply (step_fupdN_nmono with "Upd"). destruct d; [done|]. simpl. nia.
  Qed.

  (** ** The rules of [lty_resolve] for compound places, as instances of those of [lty_rslv] *)

  Lemma lty_resolve_of_rslv {𝔄} E L (lt: lty 𝔄) Φ' (Φ: ~~𝔄 → proph_asn → Prop) :
    lty_rslv E L lt Φ' → (∀ x ζm q π, Φ' x ζm q π → Φ x π) → lty_resolve E L lt Φ.
  Proof.
    intros [Rslv FRslv] Imp. split.
    - iIntros (G F m x ζm q d g tid l ??) "LFT LCNT PROPH UNIQ TIME E L G Own".
      iMod (Rslv with "LFT LCNT PROPH UNIQ TIME E L G Own") as "[$ Upd]"; [done..|].
      iModIntro. iApply (step_fupdN_wand with "Upd"). iIntros ">[Obs $] !>".
      iApply (proph_obs_impl with "Obs"). apply Imp.
    - iIntros (G F m x ζm q d g tid l ??) "LFT LCNT PROPH UNIQ TIME E L G Own".
      iMod (FRslv with "LFT LCNT PROPH UNIQ TIME E L G Own") as "[$ Upd]"; [done..|].
      iModIntro. iApply (step_fupdN_wand with "Upd"). iIntros ">[Obs $] !>".
      iApply (proph_obs_impl with "Obs"). apply Imp.
  Qed.

  (** The resolution of the fields of a struct, with a property for each field. *)
  Fixpoint fields_rslv_pred {𝔄l} :
      plist (λ 𝔄, ~~𝔄 → proph_asn → Prop) 𝔄l → plist (~~) 𝔄l → proph_asn → Prop :=
    match 𝔄l with
    | [] => λ _ _ _, True
    | _ :: _ => λ '(Φ -:: Φl) '(x -:: xl) π, Φ x π ∧ fields_rslv_pred Φl xl π
    end.

  Lemma lty_resolve_struct {𝔄l} E L Lay u (lts: hlist lty 𝔄l) Φl :
    HForall_1 (λ _ lt Φ, lty_resolve E L lt Φ) lts Φl →
    lty_resolve E L (GStructLty Lay u lts) (λ x π, fields_rslv_pred Φl x π).
  Proof.
    intros Rslv. eapply (lty_resolve_of_rslv _ _ _ (λ (x: ~~(gstructₛ Lay u 𝔄l)) ζm q π, fields_rslv_pred'
      (pmap (G:=λ 𝔄, ~~𝔄 → blk_map → lpath → proph_asn → Prop) (λ _ Φ x _ _, Φ x) Φl)
      x ζm q 0 π)).
    - apply lty_rslv_struct. induction Rslv; constructor; [by apply lty_rslv_of|done].
    - intros x ζm q π. generalize 0%nat.
      induction Rslv as [|𝔅 𝔅l lt Φ lts Φl _ _ IH] in x |- *; [done|].
      destruct x as [x xs]. intros j [? ?]. split; [done|]. by eapply IH.
  Qed.

  (** An owned pointer: its pointee, at a fat position, is resolved (with its memory, for a
      freed pointee). *)
  Lemma lty_resolve_own {𝔄} E L n (lt: lty 𝔄) Φ :
    lty_resolve E L lt Φ → lty_resolve E L (OwnPtrLty n lt) (λ x π, Φ x.2 π).
  Proof.
    intros Rslv. eapply lty_resolve_of_rslv.
    - by apply lty_rslv_own, lty_rslv_of.
    - done.
  Qed.

  Lemma lty_resolve_array {𝔄} E L n (lt: lty 𝔄) Φ :
    lty_resolve E L lt Φ → lty_resolve E L (ArrayLty n lt) (λ xs π, Forall (λ x, Φ x π) xs).
  Proof.
    intros Rslv. eapply lty_resolve_of_rslv.
    - by apply lty_rslv_array, lty_rslv_of.
    - intros ????. rewrite Forall_lookup. eauto.
  Qed.

  Lemma lty_resolve_concat {𝔄} E L (lt1 lt2: lty (sliceₛ 𝔄)) px Φ1 Φ2 :
    lty_rsshape lt1 → lty_rsshape lt2 → lty_resolve E L lt1 Φ1 → lty_resolve E L lt2 Φ2 →
    lty_resolve E L (ConcatLty lt1 lt2 px) (λ xs π,
      Φ1 (take (px_len px (length xs)) xs) π ∧ Φ2 (drop (px_len px (length xs)) xs) π).
  Proof.
    intros ?? Rslv1 Rslv2. eapply lty_resolve_of_rslv.
    - by apply lty_rslv_concat; [| |apply lty_rslv_of, Rslv1|apply lty_rslv_of, Rslv2].
    - done.
  Qed.

End lty_rslv.

Section oplace_rslv.
  Context `{!typeG Σ}.

  Lemma type_drop_oplace_deep_instr {𝔄} E L I p n (nz: Z) {az: Z} (lt: lty 𝔄) Φ :
    lty_freeb lt = true → n = lty_size lt → nz = Z.of_nat n → az = Z.of_nat (lty_align lt) →
    lty_rslv E L lt Φ →
    typed_instr E L I +[p ◁ₗown{n} lt] (drop_boxes lt p #☠;; new_delete.delete [ #nz; #az; p])%E
      (λ _, +[]) (λ post '-[x], λ mask π, Φ x.1.2 x.2 [] π → post -[] mask π).
  Proof.
    iIntros (Hf -> -> -> Rslv tid post mask iκs [x []])
      "#LFT #LCNT #TIME #PROPH #UNIQ #E L I [(%v & %Hp & Own) _] Obs".
    destruct x as [[[l bs0] x₀] ζm].
    iDestruct "Own" as (Hwf D d g) "(#⧖ & _ & -> & %Hvr & Vp & %Hle & Fr & Own)".
    have Hsz := lty_freeb_sized lt Hf. have ? : Sized 𝔄 := Hsz.
    iAssert (ltype_vown true (Owned 1) lt (lty_rfn lt x₀ ζm []) d g tid l) with "[Own]" as "Own";
      [by iApply vroot_bown_vown|].
    iEval (rewrite ltype_vown_sized) in "Own".
    rewrite oroot_val_sized in Hp. rewrite oroot_ok_sized -/(lty_size lt) in Hvr.
    iEval (rewrite oroot_fr_sized -/(lty_size lt)) in "Fr".
    iMod (llctx_interp_make_guarded with "L") as (γ) "[H1 [H2 [#Ghalf #Halfback]]]";
      [solve_ndisj|].
    iApply (wp_persistent_time_receipt with "TIME ⧖"); [solve_ndisj|]. iIntros "£ _".
    iDestruct (lc_weaken (1 + (advance_credits D - 1)) with "£") as "[£1 £]";
      [rewrite /advance_credits; lia|].
    iMod (proj1 Rslv _ (⊤∖↑advN) with "LFT LCNT PROPH UNIQ TIME E Ghalf H1 Own") as "[M Upd]";
      [solve_ndisj|].
    iMod (lc_step_fupdN_elim_later with "[£] Upd") as "Upd".
    { iApply (lc_weaken with "£"). rewrite /advance_credits. nia. }
    iDestruct (invctx_interp_gcells with "I") as "[#GC I]".
    rewrite (prfn_pmeta_sized _ Hsz).
    iMod (lty_omem_forget_gc with "GC £1 M") as "M"; [solve_ndisj|].
    iMod "Upd" as "[Obs' H1]".
    iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
    have ?: Closed [] p by eapply eval_path_closed.
    wp_bind (drop_boxes lt p _).
    have Hev: ⊢ drop_ev (⊤∖↑advN) p 0 l True.
    { iIntros (Ψ P) "_ P HΨ". wp_bind p. iApply wp_wand; [by iApply wp_eval_path|].
      iIntros (?) "->". by iApply ("HΨ" with "[//] P"). }
    iApply (wp_drop_boxes lt 1 0 0 PMThin l p (#☠)%E True%I (⊤∖↑advN) _ ltac:(solve_ndisj)
      (lty_wfg_dclosed _ _ Hwf) (lty_freeb_mfreeb lt Hf) (eq_sym (syn_kind_sized _ Hsz)) _ _
      ltac:(lia) Hev (λ Hk0, ltac:(by rewrite syn_kind_sized in Hk0))
      (tail_mfacts_sized _ _ _ Hsz) with "[//] M").
    iIntros "_ (%bs & Pt & %Hl)". rewrite /lty_msize syn_msize_sized // -/(lty_size lt) in Hl. wp_seq.
    wp_bind p. iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->".
    iEval (rewrite freeable_sz_full) in "Fr".
    iApply (wp_delete_bytes bs with "[Pt Fr]");
      [solve_ndisj|by rewrite Hl|apply (lty_align_pow2 lt)|..].
    { iFrame "Pt". rewrite Hl /lty_align. iDestruct "Fr" as "[$|%]"; by iRight. }
    iIntros "!> _". iExists -[]. iFrame "L I". iSplit; [done|].
    iCombine "Obs Obs'" as "Obs". iApply (proph_obs_impl with "Obs")=>/= ?[Imp ?]. by apply Imp.
  Qed.
  (** An unsized owned place ([type_drop_oplace_fat_instr]). *)
  Lemma type_drop_oplace_fat_deep_instr {𝔄} E L I p n (lt: lty 𝔄) Φ :
    syn_kind 𝔄 ≠ MKThin → lty_mfreeb lt = true → lty_rslv E L lt Φ →
    typed_instr E L I +[p ◁ₗown{n} lt]
      (drop_boxes lt (shr_root_expr 𝔄 p) (UnOp MetaOp p);;
        new_delete.delete [root_size_expr 𝔄 p; root_align_expr 𝔄 p; shr_root_expr 𝔄 p])%E
      (λ _, +[]) (λ post '-[x], λ mask π, Φ x.1.2 x.2 [] π → post -[] mask π).
  Proof.
    intros HK Hf Rslv. apply (type_drop_oplace_fat_gen _ _ _ _ _ lt (λ x ζm, Φ x ζm [])); [done..|].
    intros. apply (proj2 Rslv); done.
  Qed.
End oplace_rslv.

Section oplace_drop.
  Context `{!typeG Σ}.

  (** Dropping an owned place whose unblocked leaves are resolved ([lty_resolve]): an
      instance of [type_drop_oplace_deep_instr]. *)
  Lemma type_drop_oplace_instr {𝔄} E L I p n (nz: Z) {az: Z} (lt: lty 𝔄) Φ :
    lty_freeb lt = true → n = lty_size lt → nz = Z.of_nat n → az = Z.of_nat (lty_align lt) →
    lty_resolve E L lt Φ →
    typed_instr E L I +[p ◁ₗown{n} lt] (drop_boxes lt p #☠;; new_delete.delete [ #nz; #az; p])%E
      (λ _, +[]) (λ post '-[x], λ mask π, Φ x.1.2 π → post -[] mask π).
  Proof.
    intros Hf Hn Hnz Haz Rslv tid post mask iκs xl.
    iIntros "LFT LCNT TIME PROPH UNIQ E L I T Obs".
    iApply (type_drop_oplace_deep_instr _ _ _ _ _ _ lt (λ x _ _, Φ x)
      with "LFT LCNT TIME PROPH UNIQ E L I T Obs"); [done..|by apply lty_rslv_of].
  Qed.
End oplace_drop.
