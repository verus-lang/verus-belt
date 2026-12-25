From iris.proofmode Require Import proofmode.
From iris.algebra Require Import gmap.
From lrust.typing Require Export type programs cont int unit uninit value_ctx own shr_bor uniq_util
  uniq_bor place_own place_puniq place_resolve place_write place_read subtype ghost tracked.
From lrust.typing Require Import tyapply.
From lrust.typing Require Import ra proph_protocol protocol protocol_borrow.
From lrust.lang Require Import lang notation new_delete.
Set Default Proof Using "Type".

(** * A mutex as a storage protocol, with a unique borrow of its contents

The protocol stores one integer (at the key [()]). An element has a mutex part and a guard
part, each of which is absent ([None]) or present:
- the mutex part is [Unlocked v] (the mutex is unlocked and stores [v]) or [Locked] (the flag
  of a locked mutex);
- the guard part is [Held v] (a lock holder, the stored value is [v]) or [HeldOut] (a lock
  holder whose value is lent to a unique borrow).

Two mutex parts or two guard parts do not compose (the composite is [inl ()], which is related
to no store); [Unlocked v] alone stores [v], [Locked ⋅ Held v] stores [v] and
[Locked ⋅ HeldOut] stores nothing.

The program: allocate the protocol at [Unlocked 0]; lock it ([Unlocked 0] → [Locked ⋅ Held 0])
and split off the guard [Held 0]; put the guard in a box (the argument of the program, a box
of size [0]) and borrow it mutably at [κ]; borrow the stored value mutably
([typed_sp_borrow_mut] with [upd := Held]), write [7] through the borrow and resolve it; end [κ]; take the guard (now [Held 7]) out of the box; join it with
the mutex part and unlock ([Locked ⋅ Held 7] → [Unlocked 7]); lock again and withdraw the
stored value, which is [7]: the program returns it, and its specification says that it is
[7]. The value [7] comes back to the protocol through the prophecy of the borrow of the guard:
its final value is [Held] of the final value of the borrow of the stored value, which is
resolved to [7]. *)

Implicit Type 𝔄 𝔅: syn_type.

(** ** The protocol *)

Local Definition Oₛ : syn_type := optionₛ (optionₛ (intₛ i32)).
(** An element: [inl ()] (invalid) or a mutex part and a guard part. *)
Local Definition MXₛ : syn_type := sumₛ unitₛ (prodₛ Oₛ Oₛ).

Local Definition mx_join (a b : ~~ Oₛ) : option (~~ Oₛ) :=
  match a, b with None, _ => Some b | _, None => Some a | _, _ => None end.

Local Definition mx_op (a b : ~~ MXₛ) : ~~ MXₛ :=
  match a, b with
  | inr (m1, g1), inr (m2, g2) =>
      match mx_join m1 m2, mx_join g1 g2 with
      | Some m, Some g => inr (m, g)
      | _, _ => inl ()
      end
  | _, _ => inl ()
  end.

Local Definition mx_rel (a : ~~ MXₛ) (t : gmap () Z) (_ : proph_asn) : Prop :=
  match a with
  | inr (Some (Some v), None) => t = {[() := v]}
  | inr (Some None, Some (Some v)) => t = {[() := v]}
  | inr (Some None, Some None) => t = ∅
  | _ => False
  end.

Definition Unlocked (v : Z) : ~~ MXₛ := inr (Some (Some v), None).
Definition Locked : ~~ MXₛ := inr (Some None, None).
Definition Held (v : Z) : ~~ MXₛ := inr (None, Some (Some v)).
Definition HeldOut : ~~ MXₛ := inr (None, Some None).

Global Program Instance mutex_sp : VerusSP () (~~ (intₛ i32)) (~~ MXₛ) := {|
  vsp_op := mx_op;
  vsp_rel := mx_rel;
  vsp_unit := inr (None, None);
|}.
Next Obligation. by intros [[]|[[[?|]|] [[?|]|]]] [[]|[[[?|]|] [[?|]|]]]. Qed.
Next Obligation.
  by intros [[]|[[[?|]|] [[?|]|]]] [[]|[[[?|]|] [[?|]|]]] [[]|[[[?|]|] [[?|]|]]].
Qed.
Next Obligation. by intros [[]|[[[?|]|] [[?|]|]]]. Qed.

Lemma mutex_const (x : ~~ MXₛ) π1 π2 : vπ x π1 = vπ x π2.
Proof. by destruct x as [[]|[[[?|]|] [[?|]|]]]. Qed.

(** The laws used by the program. *)
Lemma mutex_alloc v π : vsp_rel (Unlocked v) {[() := v]} π.
Proof. done. Qed.

Lemma mutex_lock v π : vsp_updates (Unlocked v) (vsp_op Locked (Held v)) π.
Proof. by intros [[]|[[[?|]|] [[?|]|]]] t. Qed.

Lemma mutex_unlock v π : vsp_updates (vsp_op Locked (Held v)) (Unlocked v) π.
Proof. by intros [[]|[[[?|]|] [[?|]|]]] t. Qed.

(** [Held v] lends [v] ([HeldOut]); the frame contains [Locked]. *)
Lemma mutex_lend v π : vsp_withdraws (Held v) HeldOut {[() := v]} π.
Proof.
  intros [[]|[[[?|]|] [[?|]|]]] t; try done. simpl. intros ->. exists ∅.
  split_and!; [done|solve_map_disjoint|by rewrite left_id_L].
Qed.

Lemma mutex_return v' π : vsp_deposits HeldOut {[() := v']} (Held v') π.
Proof.
  intros [[]|[[[?|]|] [[?|]|]]] t; try done. simpl. intros ->. exists {[() := v']}.
  split_and!; [done|solve_map_disjoint|by rewrite left_id_L].
Qed.

Lemma mutex_take v π :
  vsp_withdraws (vsp_op Locked (Held v)) (vsp_op Locked HeldOut) {[() := v]} π.
Proof.
  intros [[]|[[[?|]|] [[?|]|]]] t; try done. simpl. intros ->. exists ∅.
  split_and!; [done|solve_map_disjoint|by rewrite left_id_L].
Qed.

(** ** The program *)

Section sp_mutex.
  Context `{!typeG Σ} `{MXG: !inG Σ (authUR (vra_carUR (vsp_vra () (~~ (intₛ i32)) (~~ MXₛ))))}.

  (** The ghost types of the stored integers and of the protocol elements (no ownership). *)
  Program Definition gint : ghost_type (intₛ i32) := {| gt_gho _ _ := True%I |}.
  Next Obligation. done. Qed.
  Next Obligation. done. Qed.
  Next Obligation. done. Qed.
  Next Obligation. solve_gt_check_triv. Qed.

  Program Definition gmx : ghost_type MXₛ := {| gt_gho _ _ := True%I |}.
  Next Obligation. apply mutex_const. Qed.
  Next Obligation. by intros [[]|[[[?|]|] [[?|]|]]]. Qed.
  Next Obligation. done. Qed.
  Next Obligation. solve_gt_check_triv. Qed.

  Local Notation srt := (storage_resource_ty mutex_const gint).
  Local Notation trk := (tracked_ty gint).
  Local Notation gelt := (ghost_ty gmx).
  Local Notation gz := (ghost_ty gint).

  (** The referent of the box [b]: uninitialized, then the guard. *)
  Local Notation b_un := ((PEVal "b") .*{uninit_lmₛ (ulm_sz 0 1)}).
  Local Notation b_gd := ((PEVal "b") .*{ghostₛ (positiveₛ * MXₛ)}).

  (** A tracked integer (its ghost type has no ownership). *)
  Lemma tracked_gint_new E L I (c : Z) :
    typed_instr E L I +[] GhostOp (λ v, +[v ◁ᵥ trk]) (λ post '-[], post -[c]).
  Proof.
    iIntros (tid post mask iκs []) "_ _ _ _ _ _ $ $ _ Obs".
    iMod persistent_time_receipt_0 as "⧖".
    iApply wp_ghost_op. iIntros "!> !>". iExists -[c]. iFrame "Obs". iSplit; [|done].
    rewrite tctx_val_val. iExists 0%nat. by iFrame.
  Qed.

  (*
  ```
  fn sp_mutex(b: Box<MaybeUninit<Tracked<Guard>>>) -> Tracked<i32> {   // b: of size 0
      let tracked r = Mutex::new(0);              // Unlocked 0
      let tracked h = r.lock();                    // r: Locked, h: Held 0
      *b = h;
      'κ: {
          let q = &mut *b;
          let m = q.deref_mut();                   // m: &'κ mut Tracked<i32>
          *m = 7;
      }
      let tracked h = *b;                          // Held 7
      r.unlock(h);                                 // Unlocked 7
      let tracked h = r.lock();                    // Locked, Held 7
      h.take()                                     // 7
  }
  ```
  *)
  Definition sp_mutex_b : expr := (
    let: "u0" := GhostOp in                 (* ghost: Unlocked 0 *)
    let: "s0" := GhostOp in                 (* tracked: 0 *)
    let: "r" := GhostOp in                  (* r = SP_Alloc(u0, s0) *)
    let: "lk" := GhostOp in                 (* ghost: Locked ⋅ Held 0 *)
    let: "r" := GhostOp in                  (* lock: r = SP_Update(r, lk) *)
    let: "pm" := GhostOp in                 (* ghost: Locked *)
    let: "pg" := GhostOp in                 (* ghost: Held 0 *)
    let: "h" := GhostOp in                  (* h = SP_Split(r, pm, pg) *)
    pe_addr b_un <-{zst_mty} "h";;         (* *b = h *)
    Newlft;;                                (* κ *)
    let: "q" := &ᵘ (pe_ptr b_gd) in       (* q: &'κ mut guard *)
    let: "lent" := GhostOp in               (* ghost: HeldOut *)
    let: "s" := GhostOp in                  (* ghost: 0 *)
    let: "m" := GhostRet ["q"] in           (* m = SP_BorrowMut(q, lent, s) *)
    let: "t7" := GhostOp in                 (* tracked: 7 *)
    Skip;;                                  (* m as a place *)
    pe_addr ((PEVal "m") .*{trackedₛ (intₛ i32)}) <-{zst_mty} "t7";;  (* *m = 7 *)
    Skip;;                                  (* resolve m *)
    Endlft;;                                (* end κ: unblock *b *)
    let: "h" := !ᵐ{zst_mty} (pe_addr b_gd) in  (* move the guard out of b *)
    (#☠;; delete [ #0; #1; "b"]);;           (* drop b *)
    let: "r" := GhostOp in                  (* r = SP_Join(r, h) *)
    let: "ul" := GhostOp in                 (* ghost: Unlocked 7 *)
    let: "r" := GhostOp in                  (* unlock: r = SP_Update(r, ul) *)
    let: "lk2" := GhostOp in                (* ghost: Locked ⋅ Held 7 *)
    let: "r" := GhostOp in                  (* lock: r = SP_Update(r, lk2) *)
    let: "lo" := GhostOp in                 (* ghost: Locked ⋅ HeldOut *)
    let: "s7" := GhostOp in                 (* ghost: 7 *)
    let: "w" := GhostOp in                  (* w = SP_Withdraw(r, lo, s7) *)
    Skip;;                                  (* drop r *)
    jump: "return" ["w"])%E.

  Definition ret_t : predl_trans' [trackedₛ (intₛ i32)] (trackedₛ (intₛ i32)) :=
    λ post '-[z], post z.

  Lemma sp_mutex_type ϝ (k vb: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 1, +[vhd v ◁ᵥ trk] } ret_t]
        +[vb ◁ᵥ own_ty 0 (↯{1} 0)]
        (subst "return" k (subst "b" vb sp_mutex_b))
        (λ post '-[_], λ mask π, post 7%Z mask π).
  Proof using MXG.
    (* [GhostOp] is unfolded, so that [pe_simpl_subst] can reflect the body *)
    rewrite /sp_mutex_b /GhostOp. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_let. { apply (ghost_constant _ _ _ gmx (Unlocked 0)). }
      { solve_typing. } { reflexivity. }
      iIntros (vu0). pe_simpl_subst.
      tyapply type_let. { apply (tracked_gint_new _ _ _ 0). }
      { solve_typing. } { reflexivity. }
      iIntros (vs0). pe_simpl_subst.
      tyapply type_let. { apply (typed_sp_alloc mutex_const gint () vu0 vs0 gmx). }
      { solve_typing. } { reflexivity. }
      iIntros (vr). pe_simpl_subst.
      (* lock *)
      tyapply type_let. { apply (ghost_constant _ _ _ gmx (vsp_op Locked (Held 0))). }
      { solve_typing. } { reflexivity. }
      iIntros (vlk). pe_simpl_subst.
      tyapply type_let. { apply (typed_sp_update mutex_const gint vr vlk gmx). }
      { solve_typing. } { reflexivity. }
      iIntros (vr1). pe_simpl_subst.
      tyapply type_let. { apply (ghost_constant _ _ _ gmx Locked). }
      { solve_typing. } { reflexivity. }
      iIntros (vpm). pe_simpl_subst.
      tyapply type_let. { apply (ghost_constant _ _ _ gmx (Held 0)). }
      { solve_typing. } { reflexivity. }
      iIntros (vpg). pe_simpl_subst.
      tyapply type_let. { apply (typed_sp_split mutex_const gint vr1 vpm vpg gmx). }
      { solve_typing. } { reflexivity. }
      iIntros (vh). pe_simpl_subst.
      (* *b = h, through b as an owned place *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_; _]). apply tctx_own_to_oplace. }
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vb vh (POwn 0 PHole) (OfTy (↯{1} 0)) srt);
          [by apply pctx_wty_strong|apply uninit_resolve|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply (type_newlft []). iIntros (κ).
      (* q = &mut *b, at κ *)
      tyapply type_let.
      { apply (type_borrow_place_instr _ _ _ vb (POwn 0 PHole) κ srt); [done|solve_typing..]. }
      { solve_typing. } { simpl. reflexivity. }
      iIntros (vq). pe_simpl_subst.
      (* m = q.deref_mut() *)
      tyapply type_let. { apply (ghost_constant _ _ _ gmx HeldOut). }
      { solve_typing. } { reflexivity. }
      iIntros (vlent). pe_simpl_subst.
      tyapply type_let. { apply (ghost_constant _ _ _ gint 0%Z). }
      { solve_typing. } { reflexivity. }
      iIntros (vs). pe_simpl_subst.
      tylet (apply (typed_sp_borrow_mut mutex_const gint () Held Held κ vq vlent vs gmx);
          [done|solve_typing]).
      iIntros (vm). pe_simpl_subst.
      (* *m = 7, through m as a place; resolve m *)
      tyapply type_let. { apply (tracked_gint_new _ _ _ 7). }
      { solve_typing. } { reflexivity. }
      iIntros (vtable7). pe_simpl_subst.
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vm κ trk). }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vm vtable7 (PUniq κ PHole) (OfTy trk) trk);
          [by apply pctx_wty_same|apply resolve_just|solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_vplace_to_uniq. }
      tyapply type_seq.
      { apply (type_resolve_val_instr vm (&uniq{κ} trk)). apply uniq_bor.uniq_resolve. solve_typing. }
      { solve_typing. } { reflexivity. }
      (* end κ: unblock *b *)
      tyapply (type_endlft _ _ _ _ κ).
      { solve_typing. }
      { apply (unblock_tctx_oplace _ _ _ PHole srt); [solve_typing|].
        apply unblock_tctx_cons_just, unblock_tctx_nil. }
      (* move the guard out of b; drop b *)
      tyapply type_let. { apply (type_move_place_instr _ _ _ vb (POwn 0 PHole) srt); solve_typing. }
      { solve_typing. } { reflexivity. }
      iIntros (vh2). pe_simpl_subst.
      tyseq (apply (type_drop_oplace_instr _ _ _ vb 0 0 (Moved srt) (const (const True)));
          [done|done|done|done|apply lty_resolve_just]).
      (* unlock *)
      tyapply type_let. { apply (typed_sp_join mutex_const gint vr1 vh2). }
      { solve_typing. } { reflexivity. }
      iIntros (vr2). pe_simpl_subst.
      tyapply type_let. { apply (ghost_constant _ _ _ gmx (Unlocked 7)). }
      { solve_typing. } { reflexivity. }
      iIntros (vul). pe_simpl_subst.
      tyapply type_let. { apply (typed_sp_update mutex_const gint vr2 vul gmx). }
      { solve_typing. } { reflexivity. }
      iIntros (vr3). pe_simpl_subst.
      (* lock again, and take the stored value *)
      tyapply type_let. { apply (ghost_constant _ _ _ gmx (vsp_op Locked (Held 7))). }
      { solve_typing. } { reflexivity. }
      iIntros (vlk2). pe_simpl_subst.
      tyapply type_let. { apply (typed_sp_update mutex_const gint vr3 vlk2 gmx). }
      { solve_typing. } { reflexivity. }
      iIntros (vr4). pe_simpl_subst.
      tyapply type_let. { apply (ghost_constant _ _ _ gmx (vsp_op Locked HeldOut)). }
      { solve_typing. } { reflexivity. }
      iIntros (vlo). pe_simpl_subst.
      tyapply type_let. { apply (ghost_constant _ _ _ gint 7%Z). }
      { solve_typing. } { reflexivity. }
      iIntros (vs7). pe_simpl_subst.
      tyapply type_let. { apply (typed_sp_withdraw mutex_const gint () vr4 vlo vs7 gmx). }
      { solve_typing. } { reflexivity. }
      iIntros (vw). pe_simpl_subst.
      tyapply type_seq. { apply (type_resolve_val_instr vr4 srt). apply resolve_just. }
      { solve_typing. } { reflexivity. }
      ty_jump_ret.
    }
    intros post [[lb junk] []] mask π Hspec. rewrite /trans_upper /trans_tail /ret_t /=.
    split; [done|]. intros γ. split; [apply (mutex_lock 0 π)|]. split; [done|].
    rewrite /trans_lower /=. intros _ fb _.
    intros [[[[[l1 [γ1 p1]] ξ1] d1] g1] idx1] Hc1. simpl in Hc1. injection Hc1 as -> ->.
    split; [apply mutex_lend|]. split; [intros; apply mutex_return|].
    intros [[[[[l2 c2] ξ2] d2] g2] idx2] Hc2 Hf2 Hl2 _ fb0 _. simpl in Hc2, Hl2. subst c2 l2.
    intros d3 g3 idx3 Hres.
    intros [x4 [x5 []]] (_ & _ & Hx4 & <- & _). simpl in Hx4.
    rewrite /oplace_blk_fin /= in Hx4.
    rewrite !uniq_bor_future_eq in Hf2.
    rewrite Hf2 (uniq_prvar_app_irrel (𝔄:=trackedₛ (intₛ i32)) 0%Z 7%Z ξ2 π) in Hx4.
    have H7 : (π (uniq_prvar (𝔄:=trackedₛ (intₛ i32)) 7%Z ξ2)).1 = 7%Z := Hres.
    rewrite H7 in Hx4.
    destruct x4 as [[lx [γx ax]] bmx]. simpl in Hx4. injection Hx4 as -> ->.
    intros _. split; [done|]. split; [apply (mutex_unlock 7 π)|].
    split; [apply (mutex_lock 7 π)|]. split; [apply (mutex_take 7 π)|]. by intros _.
  Qed.
End sp_mutex.

Print Assumptions sp_mutex_type.
