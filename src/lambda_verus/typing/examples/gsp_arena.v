From iris.proofmode Require Import proofmode.
From iris.algebra Require Import gmap.
From lrust.typing Require Export type programs cont int unit uninit value_ctx own shr_bor uniq_util
  uniq_bor place_own place_shr place_share place_puniq place_resolve place_write place_read subtype
  ghost tracked place_fat.
From lrust.typing Require Import tyapply.
From lrust.typing Require Import ra proph_protocol protocol gsp_laws gsp_protocol gsp_uniq gsp_typing.
From lrust.lang Require Import lang notation new_delete.
Set Default Proof Using "Type".

(** * A one-slot arena: an owner that moves the slot, and a unique borrow of the slot

The protocol stores one integer (at the key [()]). An element has an owner part and a
permission part, each of which is absent ([None]) or present:
- the owner part is [OwnHere] (the slot holds its contents) or [OwnMoved w] (the owner has
  moved the contents out, at the value [w] of the permission);
- the permission part is [Slot v] (the permission of the slot, at the value [v]) or
  [SlotAny] (the permission, whose value is not recorded).

Two owner parts or two permission parts do not compose (the composite is [inl ()], which is
related to no store). A valid composite has exactly one owner part and one permission part:
[OwnHere ⋅ Slot v] stores [v], [OwnHere ⋅ SlotAny] stores some value, [OwnMoved v ⋅ Slot v]
and [OwnMoved w ⋅ SlotAny] store nothing.

The slot is lent mutably ([&mut arena[0]]) out of the shared owner and the owned permission
[Slot v], with the value-recording map [Slot] of the permission: the lending law is
[vsp_lends OwnHere (Slot v) () v Slot] ([arena_lends]). The lend is from an owned element
([typed_gsp_lend_owned_with_shr]); the permission becomes a claim object, which the end of
the lifetime unblocks into [Slot v'], where [v'] is the final value of the borrow. The owner
then takes the contents out together with the permission ([arena_take]).

The program: allocate the protocol at [OwnHere ⋅ Slot 0] and split it into the owner and the
permission; put the owner in a box (the argument of the program, a box of size [0]); at
[κ], share the owner, lend the slot out of the shared owner and the permission, write [7]
through the borrow and resolve it; end [κ] (the permission is [Slot 7]); take the owner out
of its box, join it with the permission and take the contents out. The program returns the
contents, which are [7]. *)

Implicit Type 𝔄 𝔅: syn_type.

(** ** The protocol *)

Local Definition Oₛ : syn_type := optionₛ (optionₛ (intₛ i32)).
(** An element: [inl ()] (invalid) or an owner part and a permission part. *)
Local Definition ARₛ : syn_type := sumₛ unitₛ (prodₛ Oₛ Oₛ).

Local Definition ar_join (a b : ~~ Oₛ) : option (~~ Oₛ) :=
  match a, b with None, _ => Some b | _, None => Some a | _, _ => None end.

Local Definition ar_op (a b : ~~ ARₛ) : ~~ ARₛ :=
  match a, b with
  | inr (o1, s1), inr (o2, s2) =>
      match ar_join o1 o2, ar_join s1 s2 with
      | Some o, Some s => inr (o, s)
      | _, _ => inl ()
      end
  | _, _ => inl ()
  end.

Local Definition ar_rel (a : ~~ ARₛ) (t : gmap () Z) (_ : proph_asn) : Prop :=
  match a with
  | inr (Some None, Some (Some v)) => t = {[() := v]}
  | inr (Some None, Some None) => ∃ v, t = {[() := v]}
  | inr (Some (Some w), Some (Some v)) => w = v ∧ t = ∅
  | inr (Some (Some _), Some None) => t = ∅
  | _ => False
  end.

Definition OwnHere : ~~ ARₛ := inr (Some None, None).
Definition OwnMoved (w : Z) : ~~ ARₛ := inr (Some (Some w), None).
Definition Slot (v : Z) : ~~ ARₛ := inr (None, Some (Some v)).
Definition SlotAny : ~~ ARₛ := inr (None, Some None).

Global Program Instance arena1_sp : VerusSP () (~~ (intₛ i32)) (~~ ARₛ) := {|
  vsp_op := ar_op;
  vsp_rel := ar_rel;
  vsp_unit := inr (None, None);
|}.
Next Obligation. by intros [[]|[[[?|]|] [[?|]|]]] [[]|[[[?|]|] [[?|]|]]]. Qed.
Next Obligation.
  by intros [[]|[[[?|]|] [[?|]|]]] [[]|[[[?|]|] [[?|]|]]] [[]|[[[?|]|] [[?|]|]]].
Qed.
Next Obligation. by intros [[]|[[[?|]|] [[?|]|]]]. Qed.

Lemma arena_const (x : ~~ ARₛ) π1 π2 : vπ x π1 = vπ x π2.
Proof. by destruct x as [[]|[[[?|]|] [[?|]|]]]. Qed.

(** The laws used by the program. *)
Lemma arena_alloc v π : vsp_rel (vsp_op OwnHere (Slot v)) {[() := v]} π.
Proof. done. Qed.

(** The slot is lent with the value-recording map [Slot]: after the lend, the permission
    records the written value. *)
Lemma arena_lends v π : vsp_lends OwnHere (Slot v) () v Slot π.
Proof.
  split_and!.
  - intros [[]|[[[?|]|] [[?|]|]]] t; try done. simpl. by intros ->.
  - apply vsp_excl_of_frames. intros p' q t w Hrel.
    destruct p' as [[]|[[[u|]|] [[?|]|]]];
      try by destruct q as [[]|[[[?|]|] [[?|]|]]].
    + exists (Slot u), ∅. split; [done|]. by rewrite lookup_empty.
    + exists (Slot (w + 1)), {[() := (w + 1)%Z]}. split; [done|].
      rewrite lookup_singleton. intros [= ?]. lia.
    + exists (vsp_op OwnHere (Slot (w + 1))), {[() := (w + 1)%Z]}. split; [done|].
      rewrite lookup_singleton. intros [= ?]. lia.
  - intros [[]|[[[?|]|] [[?|]|]]] t v'; try done. simpl. intros ->.
    by rewrite insert_singleton.
Qed.

(** The owner moves the contents out, with the permission: the value is that of the
    permission. *)
Lemma arena_take v π :
  vsp_withdraws (vsp_op OwnHere (Slot v)) (vsp_op (OwnMoved v) (Slot v)) {[() := v]} π.
Proof.
  intros [[]|[[[?|]|] [[?|]|]]] t; try done. simpl. intros ->. exists ∅.
  split_and!; [done|done|apply map_disjoint_empty_l|by rewrite left_id].
Qed.

(** ** The program *)

Section gsp_arena.
  Context `{!typeG Σ} `{ARG: !gspG Σ () (~~ (intₛ i32)) (~~ ARₛ)}.

  (** The ghost types of the stored integers and of the protocol elements (no ownership). *)
  Program Definition gint : ghost_type (intₛ i32) := {| gt_gho _ _ := True%I |}.
  Next Obligation. done. Qed.
  Next Obligation. done. Qed.
  Next Obligation. done. Qed.
  Next Obligation. solve_gt_check_triv. Qed.

  Program Definition gar : ghost_type ARₛ := {| gt_gho _ _ := True%I |}.
  Next Obligation. apply arena_const. Qed.
  Next Obligation. by intros [[]|[[[?|]|] [[?|]|]]]. Qed.
  Next Obligation. done. Qed.
  Next Obligation. solve_gt_check_triv. Qed.

  Local Notation gst := (gsp_sty gint).
  Local Notation trk := (tracked_ty gint).
  Local Notation lent κ := (gsp_lent_ty gint () Slot κ).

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
  fn gsp_arena(o: Box<MaybeUninit<Tracked<Owner>>>) -> Tracked<i32> {   // o: of size 0
      let tracked r = Arena::new(0);              // OwnHere ⋅ Slot 0
      let tracked h = r.split();                   // r: OwnHere, h: Slot 0
      *o = r;
      'κ: {
          let so = &*o;
          let m = &mut so[h];                      // m: &'κ mut Tracked<i32>; h: lent
          *m = 7;
      }                                            // h: Slot 7
      let tracked r = *o;
      let tracked a = r.join(h);                   // OwnHere ⋅ Slot 7
      let tracked w = a.take();                    // a: OwnMoved 7 ⋅ Slot 7; w = 7
      w
  }
  ```
  *)
  Definition gsp_arena_b : expr := (
    let: "a0" := GhostOp in                 (* ghost: OwnHere ⋅ Slot 0 *)
    let: "s0" := GhostOp in                 (* tracked: 0 *)
    let: "r" := GhostOp in                  (* r = GSP_Alloc(a0, s0) *)
    let: "po" := GhostOp in                 (* ghost: OwnHere *)
    let: "ps" := GhostOp in                 (* ghost: Slot 0 *)
    let: "h" := GhostOp in                  (* h = GSP_Split(r, po, ps) *)
    pe_addr ((PEVal "o") .*{uninit_lmₛ (ulm_sz 0 1)}) <-{zst_mty} "r";;  (* *o = r *)
    Newlft;;                                (* κ *)
    let: "so" := &ˢ (pe_ptr ((PEVal "o") .*{ghostₛ (positiveₛ * intₛ i32)%ST})) in
                                            (* so: &'κ owner *)
    let: "s" := GhostOp in                  (* ghost: 0 *)
    let: "m" := GhostRet ["so"] in          (* m = GSP_LendOwnedWithShr(so, h, s) *)
    let: "t7" := GhostOp in                 (* tracked: 7 *)
    Skip;;                                  (* m as a place *)
    pe_addr ((PEVal "m") .*{trackedₛ (intₛ i32)}) <-{zst_mty} "t7";;  (* *m = 7 *)
    Skip;;                                  (* resolve m *)
    Endlft;;                                (* end κ: unblock *o and h *)
    let: "r" := !ᵐ{zst_mty} (pe_addr ((PEVal "o") .*{ghostₛ (positiveₛ * intₛ i32)%ST})) in
                                            (* move the owner out of o *)
    let: "a" := GhostOp in                  (* a = GSP_Join(r, h) *)
    let: "pw" := GhostOp in                 (* ghost: OwnMoved 7 ⋅ Slot 7 *)
    let: "sw" := GhostOp in                 (* ghost: 7 *)
    let: "w" := GhostOp in                  (* w = GSP_Withdraw(a, pw, sw) *)
    Skip;;                                  (* drop a *)
    (#☠;; delete [ #0; #1; "o"]);;           (* drop o *)
    jump: "return" ["w"])%E.

  Definition ret_t : predl_trans' [trackedₛ (intₛ i32)] (trackedₛ (intₛ i32)) :=
    λ post '-[z], post z.

  Lemma gsp_arena_type ϝ (k vo: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 1, +[vhd v ◁ᵥ trk] } ret_t]
        +[vo ◁ᵥ own_ty 0 (↯{1} 0)]
        (subst "return" k (subst "o" vo gsp_arena_b))
        (λ post '-[_], λ mask π, post 7%Z mask π).
  Proof using ARG.
    rewrite /gsp_arena_b /GhostOp. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_let. { apply (ghost_constant _ _ _ gar (vsp_op OwnHere (Slot 0))). }
      { solve_typing. } { reflexivity. }
      iIntros (va0). pe_simpl_subst.
      tyapply type_let. { apply (tracked_gint_new _ _ _ 0). }
      { solve_typing. } { reflexivity. }
      iIntros (vs0). pe_simpl_subst.
      tyapply type_let. { apply (typed_gsp_alloc gint () va0 vs0 gar). }
      { solve_typing. } { reflexivity. }
      iIntros (vr). pe_simpl_subst.
      tyapply type_let. { apply (ghost_constant _ _ _ gar OwnHere). }
      { solve_typing. } { reflexivity. }
      iIntros (vpo). pe_simpl_subst.
      tyapply type_let. { apply (ghost_constant _ _ _ gar (Slot 0)). }
      { solve_typing. } { reflexivity. }
      iIntros (vps). pe_simpl_subst.
      tyapply type_let. { apply (typed_gsp_split gint vr vpo vps gar). }
      { solve_typing. } { reflexivity. }
      iIntros (vh). pe_simpl_subst.
      (* *o = r, through o as an owned place *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_; _]). apply tctx_own_to_oplace. }
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vo vr (POwn 0 PHole) (OfTy (↯{1} 0)) gst);
          [by apply pctx_wty_strong|apply uninit_resolve|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply (type_newlft []). iIntros (κ).
      (* so = &*o, at κ *)
      tyapply type_let.
      { eapply (type_share_place_instr _ _ _ vo (POwn 0 PHole) κ (OfTy gst) gst);
          [done|apply lty_sleaf_ofty; solve_typing|simpl; solve_typing..]. }
      { solve_typing. } { simpl. reflexivity. }
      iIntros (vso). pe_simpl_subst.
      (* m = &mut so[h], from the owned permission *)
      tyapply type_let. { apply (ghost_constant _ _ _ gint 0%Z). }
      { solve_typing. } { reflexivity. }
      iIntros (vs). pe_simpl_subst.
      tylet (apply (typed_gsp_lend_owned_with_shr gint () Slot κ vso vh vs); solve_typing).
      iIntros (vm). pe_simpl_subst.
      (* *m = 7, through m as a place; resolve m *)
      tyapply type_let. { apply (tracked_gint_new _ _ _ 7). }
      { solve_typing. } { reflexivity. }
      iIntros (vtable7). pe_simpl_subst.
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vm κ trk). }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vm vtable7 (PUniq κ PHole) (OfTy trk) trk);
          [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_vplace_to_uniq. }
      tyapply type_seq.
      { apply (type_resolve_val_instr vm (&uniq{κ} trk)). apply uniq_bor.uniq_resolve. solve_typing. }
      { solve_typing. } { reflexivity. }
      (* end κ: unblock h (into the permission at the written value) and *o *)
      tyapply (type_endlft_gen _ _ _ _ κ).
      { solve_typing. }
      { eapply (unblock_tctx_gsp_lent gint () Slot κ vh).
        eapply (unblock_tctx_oplace_shr _ _ _ PHole gst). apply unblock_tctx_nil. }
      (* r = *o; a = r.join(h) *)
      tyapply type_let. { apply (type_move_place_instr _ _ _ vo (POwn 0 PHole) gst); solve_typing. }
      { solve_typing. } { reflexivity. }
      iIntros (vr2). pe_simpl_subst.
      tyapply type_let. { apply (typed_gsp_join gint vr2 vh). }
      { solve_typing. } { reflexivity. }
      iIntros (va). pe_simpl_subst.
      (* w = a.take() *)
      tylet (apply (ghost_constant _ _ _ gar (vsp_op (OwnMoved 7) (Slot 7)))).
      iIntros (vpw). pe_simpl_subst.
      tyapply type_let. { apply (ghost_constant _ _ _ gint 7%Z). }
      { solve_typing. } { reflexivity. }
      iIntros (vsw). pe_simpl_subst.
      tyapply type_let. { apply (typed_gsp_withdraw gint () va vpw vsw gar). }
      { solve_typing. } { reflexivity. }
      iIntros (vw). pe_simpl_subst.
      tyapply type_seq. { apply (type_resolve_val_instr va gst). apply resolve_just. }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_drop_oplace_instr _ _ _ vo 0 0 (Moved gst) (const (const True)));
          [done|done|done|done|apply lty_resolve_just]).
      ty_jump_ret.
    }
    intros post [[lo junk] []] mask π Hspec. rewrite /trans_upper /trans_tail /ret_t /=.
    split; [done|]. intros γ. split; [done|]. rewrite /trans_lower /=. intros _.
    intros fb _. split; [done|]. split; [apply arena_lends|].
    intros [[[[[l0 c0] ξ0] d0] g0] i0] _ _ _ fb0 _ d g idx Hres [x' [x2 []]] [Hrel [-> _]].
    destruct x' as [γ' p']. destruct Hrel as [Hγ (v' & Hp & Hv)]. simpl in *. subst.
    rewrite /uniq_prvar /uniq_cell_tyi in Hv.
    match type of Hv with context [PrVar (_ ↾ ?i) _] =>
      match type of Hres with context [PrVar (_ ↾ ?j) _] =>
        rewrite (proof_irrel i j) in Hv end end.
    rewrite Hres in Hv. subst v'. simpl.
    split; [done|]. split; [apply arena_take|]. done.
  Qed.
End gsp_arena.

Print Assumptions gsp_arena_type.
