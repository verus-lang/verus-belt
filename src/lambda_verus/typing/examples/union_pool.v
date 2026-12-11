From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit value_ctx function struct union union_val
  own shr_bor uniq_bor uniq_util place_own place_puniq place_resolve place_read place_write place_share
  place_share_comp place_proj_base place_union.
From lrust.typing Require Import tyapply place_fat.
From lrust.prophecy Require Import pbrel.
From lrust.lang Require Import lang notation new_delete.
Set Default Proof Using "Type".

(** * Unions with several valid fields: field shares at independent lifetimes, writes into
    invalid unions ([typing/place_union.v], [design_docs/union-counting.md] §5.2–§5.4)

The union [U { x: u32, y: u32 }] in a box [u], at the [repr(C)] union layout. The union has no
cells, so several of its fields can be valid at once: (U) unfolds it into the leaves of its
valid fields [x] and [y] (they overlap; the node of the union counts the valid fields at each
byte).
- [share_xy], [share_yx]: [let a = &u.x; let b = &u.y;] at independent lifetimes [α] and [β]:
  two shares of the leaves of the fields ([type_share_place_instr] at [PUnionF], the other field
  a sibling); the lifetimes end in both orders ([unblock_tctx_oplace_shr]) and the union is
  folded back (F).
- [read_y_shared_x]: [let a = &u.x; let v = u.y;]: a read of [y] while [x] is shared
  ([type_read_place_instr] at [PUnionF], the shared field a sibling).
- [reset_x]: [u.x = n] after both fields are invalidated (IL): a write into an all-invalid
  unfolded union ((W0), [type_write_union_empty_instr]).
- [share_whole_xy]: [&*u] with [u] unfolded at both fields: the union is shared as a whole
  ([type_share_place_comp_instr]) at its exact value. *)

Section union_pool_example.
  Context `{!typeG Σ}.

  (** The valid fields of a cell-free union are apart ([uapart]). *)
  Local Ltac solve_uapart :=
    let i := fresh "i" in let j := fresh "j" in let Hc := fresh "Hc" in
    intros i j ? ? ? Hc; exfalso; apply Hc; repeat (inv_fin i; [done|intros i]); inv_fin i.

  Notation u32t := (int_ty u32).
  Local Definition Ul : syn_typel := [intₛ u32; intₛ u32].
  Local Definition UL := c_union_layout (syn_mty <$> Ul).
  Local Definition Uₛ := unionₛ UL Ul.
  Local Definition Ut := union_ty UL +[u32t; u32t].
  (** Both fields valid. *)
  Local Notation Uxy := (+[Some u32t; Some u32t] : hlist (λ 𝔄, option (type 𝔄)) Ul).
  (** The field [x] (index 0) and the field [y] (index 1) of the union in the box [u], with the
      other field's place [o] as the sibling. *)
  Local Notation Fx o := (PUnionF UL +[u32t; u32t]
    (+[None; o] : hlist (λ 𝔄, option (lty 𝔄)) Ul) 0%fin (0%Z: ~~ (intₛ u32)) PHole).
  Local Notation Fy o := (PUnionF UL +[u32t; u32t]
    (+[o; None] : hlist (λ 𝔄, option (lty 𝔄)) Ul) 1%fin (0%Z: ~~ (intₛ u32)) PHole).
  Local Notation Kx o := (POwn 4 (Fx o)).
  Local Notation Ky o := (POwn 4 (Fy o)).

  Definition ret_u : predl_trans' [boxₛ Uₛ] (boxₛ Uₛ) := λ post '-[u], post u.
  Definition ret_u32 : predl_trans' [intₛ u32] (intₛ u32) := λ post '-[z], post z.

  (*
  ```
  fn share_xy(u: Box<U>) -> Box<U> { { let a = &u.x; { let b = &u.y; } } u }
  ```
  (requires [x] and [y] valid) [β] (of [&u.y]) ends before [α] (of [&u.x]).
  *)
  Definition share_xy : expr := (
    (Skip;; Skip);;                                              (* u at x, y *)
    Newlft;;                                                     (* α *)
    let: "a" := &ˢ ("u" +ₗ #(union_off UL Ul 0)) in            (* &u.x at α *)
    Newlft;;                                                     (* β *)
    let: "b" := &ˢ ("u" +ₗ #(union_off UL Ul 1)) in            (* &u.y at β *)
    Endlft;;                                                     (* end β: unblock u.y *)
    Endlft;;                                                     (* end α: unblock u.x *)
    (Skip;; Skip);;                                              (* fold u *)
    jump: "return" ["u"])%E.

  Lemma share_xy_type ϝ (k vu: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ own_ty 4 Ut] } ret_u]
        +[vu ◁ᵥ own_ty 4 Ut]
        (subst "return" k (subst "u" vu share_xy))
        (λ post '-[u], λ mask π, upat_p u.2.2 = [true; true] ∧ post u mask π)%type.
  Proof.
    rewrite /share_xy. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl; [apply tctx_own_to_oplace|].
      (* (U) at x, y *)
      tyapply type_seq.
      { apply (type_unfold_oplace_union_instr (UL:=UL) _ _ _ vu 4 PHole +[u32t; u32t] [true; true]);
          [solve_uapart|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply (type_newlft [ϝ]). iIntros (α).
      (* &u.x at α *)
      tyapply type_let.
      { apply (type_share_place_instr _ _ _ vu (Kx (Some (OfTy u32t))) α (OfTy u32t) u32t);
          [done|apply lty_sleaf_ofty; solve_typing|simpl; solve_typing..]. }
      { solve_typing. } { reflexivity. }
      iIntros (va). simpl_subst.
      tyapply (type_newlft [ϝ]). iIntros (β).
      (* &u.y at β *)
      tyapply type_let.
      { eapply (typed_instr_tr_impl _ _ _ _ _ _ _ (λ (post: predl [at_locₛ (intₛ u32); oplaceₛ Uₛ]) '(-[x]: plist (~~) [oplaceₛ Uₛ]),
          post -[(pctx_vloc (Ky None)
          (lty_size (OfTy u32t)) x.1, pctx_get (Ky None) x.1); x])); last first.
        { apply (type_share_place_instr _ _ _ vu (Ky (Some (ShrBlocked (OfTy u32t) α))) β
            (OfTy u32t) u32t); [done|apply lty_sleaf_ofty; solve_typing|simpl; solve_typing..]. }
        done. }
      { solve_typing. } { reflexivity. }
      iIntros (vb). simpl_subst.
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { simpl. eapply unblock_tctx_impl; last first.
        { apply unblock_tctx_cons_just.
          eapply (unblock_tctx_oplace_shr vu 4 β
            (Fy (Some (ShrBlocked (OfTy u32t) α))) u32t).
          apply unblock_tctx_cons_just. apply unblock_tctx_nil. }
        intros π xl xl' H. exact H. }
      (* end α *)
      tyapply (type_endlft _ _ _ _ α).
      { solve_typing. }
      { simpl. eapply unblock_tctx_impl; last first.
        { apply unblock_tctx_cons_just.
          eapply (unblock_tctx_oplace_shr vu 4 α
            (Fx (Some (OfTy u32t))) u32t).
          apply unblock_tctx_cons_just. apply unblock_tctx_nil. }
        intros π xl xl' H. exact H. }
      (* (F) *)
      tyapply type_seq.
      { apply (type_fold_oplace_union_instr (UL:=UL) _ _ _ vu 4 PHole +[u32t; u32t] Uxy).
        solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]).
        apply tctx_oplace_to_own. }
      (* the dead shared references are dropped *)
      tyapply typed_body_tctx_incl.
      { apply (tctx_incl_tail _ _ +[]). eapply tctx_incl_trans; apply tctx_incl_resolve_head. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [[lb [cs [o0 [o1 []]]]] []] mask π.
    rewrite /trans_upper /trans_tail /trans_lower /ret_u. cbn - [union_merge syn_val syn_fval syn_fbytes_ok].
    intros [Hpat Hp]. split; [done|].
    intros [? [? [? []]]] H1 [? [? [? []]]] H2. simpl in *. destruct_and!. subst. exact Hp.
  Qed.

  (*
  ```
  fn share_yx(u: Box<U>) -> Box<U> { { let b; { let a = &u.x; b = &u.y; } } u }
  ```
  (requires [x] and [y] valid) As [share_xy], with [α] (of [&u.x]) ending before [β] (of
  [&u.y]).
  *)
  Definition share_yx : expr := (
    (Skip;; Skip);;                                              (* u at x, y *)
    Newlft;;                                                     (* β *)
    Newlft;;                                                     (* α *)
    let: "a" := &ˢ ("u" +ₗ #(union_off UL Ul 0)) in            (* &u.x at α *)
    let: "b" := &ˢ ("u" +ₗ #(union_off UL Ul 1)) in            (* &u.y at β *)
    Endlft;;                                                     (* end α: unblock u.x *)
    Endlft;;                                                     (* end β: unblock u.y *)
    (Skip;; Skip);;                                              (* fold u *)
    jump: "return" ["u"])%E.

  Lemma share_yx_type ϝ (k vu: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ own_ty 4 Ut] } ret_u]
        +[vu ◁ᵥ own_ty 4 Ut]
        (subst "return" k (subst "u" vu share_yx))
        (λ post '-[u], λ mask π, upat_p u.2.2 = [true; true] ∧ post u mask π)%type.
  Proof.
    rewrite /share_yx. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl; [apply tctx_own_to_oplace|].
      (* (U) at x, y *)
      tyapply type_seq.
      { apply (type_unfold_oplace_union_instr (UL:=UL) _ _ _ vu 4 PHole +[u32t; u32t] [true; true]);
          [solve_uapart|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply (type_newlft [ϝ]). iIntros (β).
      tyapply (type_newlft [ϝ]). iIntros (α).
      (* &u.x at α *)
      tyapply type_let.
      { apply (type_share_place_instr _ _ _ vu (Kx (Some (OfTy u32t))) α (OfTy u32t) u32t);
          [done|apply lty_sleaf_ofty; solve_typing|simpl; solve_typing..]. }
      { solve_typing. } { reflexivity. }
      iIntros (va). simpl_subst.
      (* &u.y at β *)
      tyapply type_let.
      { eapply (typed_instr_tr_impl _ _ _ _ _ _ _ (λ (post: predl [at_locₛ (intₛ u32); oplaceₛ Uₛ]) '(-[x]: plist (~~) [oplaceₛ Uₛ]),
          post -[(pctx_vloc (Ky None)
          (lty_size (OfTy u32t)) x.1, pctx_get (Ky None) x.1); x])); last first.
        { apply (type_share_place_instr _ _ _ vu (Ky (Some (ShrBlocked (OfTy u32t) α))) β
            (OfTy u32t) u32t); [done|apply lty_sleaf_ofty; solve_typing|simpl; solve_typing..]. }
        done. }
      { solve_typing. } { reflexivity. }
      iIntros (vb). simpl_subst.
      (* end α *)
      tyapply (type_endlft _ _ _ _ α).
      { solve_typing. }
      { simpl. eapply unblock_tctx_impl; last first.
        { apply unblock_tctx_cons_just.
          eapply (unblock_tctx_oplace_shr vu 4 α
            (Fx (Some (ShrBlocked (OfTy u32t) β))) u32t).
          apply unblock_tctx_cons_just. apply unblock_tctx_nil. }
        intros π xl xl' H. exact H. }
      (* end β *)
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { simpl. eapply unblock_tctx_impl; last first.
        { apply unblock_tctx_cons_just.
          eapply (unblock_tctx_oplace_shr vu 4 β
            (Fy (Some (OfTy u32t))) u32t).
          apply unblock_tctx_cons_just. apply unblock_tctx_nil. }
        intros π xl xl' H. exact H. }
      (* (F) *)
      tyapply type_seq.
      { apply (type_fold_oplace_union_instr (UL:=UL) _ _ _ vu 4 PHole +[u32t; u32t] Uxy).
        solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_oplace_to_own. }
      (* the dead shared references are dropped *)
      tyapply typed_body_tctx_incl.
      { apply (tctx_incl_tail _ _ +[]). eapply tctx_incl_trans; apply tctx_incl_resolve_head. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [[lb [cs [o0 [o1 []]]]] []] mask π.
    rewrite /trans_upper /trans_tail /trans_lower /ret_u. cbn - [union_merge syn_val syn_fval syn_fbytes_ok].
    intros [Hpat Hp]. split; [done|].
    intros [? [? [? []]]] H1 [? [? [? []]]] H2. simpl in *. destruct_and!. subst. exact Hp.
  Qed.

  (*
  ```
  fn read_y_shared_x(u: Box<U>) -> u32 { let v = { let a = &u.x; u.y }; drop(u); v }
  ```
  (requires [x] and [y] valid) [y] is read while [x] is shared.
  *)
  Definition read_y_shared_x : expr := (
    (Skip;; Skip);;                                              (* u at x, y *)
    Newlft;;                                                     (* α *)
    let: "a" := &ˢ ("u" +ₗ #(union_off UL Ul 0)) in            (* &u.x at α *)
    let: "v" := !ᶜ{MInt u32} ("u" +ₗ #(union_off UL Ul 1)) in  (* u.y *)
    Endlft;;                                                     (* end α: unblock u.x *)
    (Skip;; Skip);;                                              (* fold u *)
    (#☠;; delete [ #4; #4; "u"]);;                               (* drop u *)
    jump: "return" ["v"])%E.

  Lemma read_y_shared_x_type ϝ (k vu: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 1, +[vhd v ◁ᵥ u32t] } ret_u32]
        +[vu ◁ᵥ own_ty 4 Ut]
        (subst "return" k (subst "u" vu read_y_shared_x))
        (λ post '-[(_, u)], λ mask π, ∃ a b, u.2 = -[Some a; Some b] ∧ post b mask π)%type.
  Proof.
    rewrite /read_y_shared_x. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl; [apply tctx_own_to_oplace|].
      (* (U) at x, y *)
      tyapply type_seq.
      { apply (type_unfold_oplace_union_instr (UL:=UL) _ _ _ vu 4 PHole +[u32t; u32t] [true; true]);
          [solve_uapart|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply (type_newlft [ϝ]). iIntros (α).
      (* &u.x at α *)
      tyapply type_let.
      { apply (type_share_place_instr _ _ _ vu (Kx (Some (OfTy u32t))) α (OfTy u32t) u32t);
          [done|apply lty_sleaf_ofty; solve_typing|simpl; solve_typing..]. }
      { solve_typing. } { reflexivity. }
      iIntros (va). simpl_subst.
      (* u.y, while u.x is shared *)
      tyapply type_let.
      { eapply (typed_instr_tr_impl _ _ _ _ _ _ _ (λ (post: predl [intₛ u32; oplaceₛ Uₛ])
          '(-[x]: plist (~~) [oplaceₛ Uₛ]), post -[pctx_get (Ky None) x.1; x])); last first.
        { apply (type_read_place_instr _ _ _ vu (Ky (Some (ShrBlocked (OfTy u32t) α))) (OfTy u32t)
            u32t static); [by constructor|apply _|solve_typing]. }
        done. }
      { solve_typing. } { reflexivity. }
      iIntros (vv). simpl_subst.
      (* end α *)
      tyapply (type_endlft _ _ _ _ α).
      { solve_typing. }
      { simpl. eapply unblock_tctx_impl; last first.
        { apply unblock_tctx_cons_just.
          eapply (unblock_tctx_oplace_shr vu 4 α
            (Fx (Some (OfTy u32t))) u32t).
          apply unblock_tctx_cons_just. apply unblock_tctx_nil. }
        intros π xl xl' H. exact H. }
      (* (F) *)
      tyapply type_seq.
      { apply (type_fold_oplace_union_instr (UL:=UL) _ _ _ vu 4 PHole +[u32t; u32t] Uxy).
        solve_typing. }
      { solve_typing. } { reflexivity. }
      (* drop u *)
      tyapply type_seq.
      { apply (type_drop_oplace_instr _ _ _ vu 4 4 (OfTy Ut) (const (const True)));
          [done|done|done|done|apply lty_resolve_just]. }
      { solve_typing. } { reflexivity. }
      (* the dead shared reference is dropped *)
      tyapply typed_body_tctx_incl.
      { apply (tctx_incl_tail _ _ +[]). apply tctx_incl_resolve_head. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [[lb [cs [o0 [o1 []]]]] []] mask π.
    rewrite /trans_upper /trans_tail /trans_lower /ret_u32. cbn - [union_merge syn_val syn_fval syn_fbytes_ok].
    intros (a & b & [= -> ->] & Hp). split; [done|].
    intros [? [? [? []]]] H1 _. simpl in *. destruct_and!. subst. exact Hp.
  Qed.

  (*
  ```
  fn reset_x(u: Box<U>, n: u32) -> Box<U> { u.x = n; u }
  ```
  Both fields are invalidated (IL), the union is unfolded with no valid field (U), and [x] is
  written ((W0)): [x] is then the only valid field.
  *)
  Definition reset_x : expr := (
    (Skip;; Skip);;                                              (* invalidate u.x *)
    (Skip;; Skip);;                                              (* invalidate u.y *)
    (Skip;; Skip);;                                              (* u with no valid field *)
    ("u" +ₗ #(union_off UL Ul 0)) <-{MInt u32} "n";;            (* u.x = n *)
    (Skip;; Skip);;                                              (* fold u *)
    jump: "return" ["u"])%E.

  Lemma reset_x_type ϝ (k vu vn: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ own_ty 4 Ut] } ret_u]
        +[vu ◁ᵥ own_ty 4 Ut; vn ◁ᵥ u32t]
        (subst "return" k (subst "u" vu (subst "n" vn reset_x)))
        (λ post '-[((l, _), u); n], λ mask π, ∀ fb, syn_fbytes_ok n fb →
          ∀ fbu, post ((l, fbu), ((union_merge UL Ul u.1 0%fin fb, ponly (Xl:=Ul) 0%fin (Some n)) : ~~Uₛ)) mask π)%type.
  Proof.
    rewrite /reset_x. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_own_to_oplace. }
      (* (IL) at x and y *)
      tyapply type_seq.
      { apply (type_union_invalidate_leaf_oplace_instr (UL:=UL) _ _ _ vu 4 PHole +[u32t; u32t] 0%fin);
          [apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_union_invalidate_leaf_oplace_instr (UL:=UL) _ _ _ vu 4 PHole +[u32t; u32t] 1%fin);
          [apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* (U) with no valid field *)
      tyapply type_seq.
      { apply (type_unfold_oplace_union_instr (UL:=UL) _ _ _ vu 4 PHole +[u32t; u32t] [false; false]);
          [solve_uapart|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* (W0) u.x = n *)
      tyapply type_seq.
      { apply (type_write_union_empty_instr (UL:=UL) _ _ _ vu vn (POwn 4 PHole) +[u32t; u32t]
          [false; false] 0%fin); solve_typing. }
      { solve_typing. } { reflexivity. }
      (* (F) *)
      tyapply type_seq.
      { apply (type_fold_oplace_union_instr (UL:=UL) _ _ _ vu 4 PHole +[u32t; u32t]
          (+[Some u32t; None] : hlist (λ 𝔄, option (type 𝔄)) Ul)). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_oplace_to_own. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [[[l bs] u] [n []]] mask π.
    rewrite /trans_upper /trans_tail /trans_lower /ret_u. cbn - [union_merge syn_val syn_fval syn_fbytes_ok].
    intros Hp. split; [done|]. split; [by apply uothers_nocell_of_l|]. intros fb Hfb _. by apply Hp.
  Qed.

  (** [&*u] for [u: Box<U>] unfolded at both fields: the union is shared as a whole at the exact
      value of the place. *)
  Lemma share_whole_xy α I p :
    let K := POwn 4 (PHole (𝔅:=Uₛ)) in
    let lt := UnionLty UL +[u32t; u32t] (uleaves +[u32t; u32t] [true; true]) in
    typed_instr [] [α ⊑ₗ []] I +[p ◁ₗ pctx_plug K lt]
      (skips (lty_scnt lt) (&ˢ (pctx_vptr K p))%E)
      (λ v, +[v ◁ᵥ &shr{α} (lty_fold lt); p ◁ₗ pctx_plug K (ShrBlocked lt α)])
      (λ post '-[x], post -[(pctx_vloc K (lty_size lt) x.1, pctx_get K x.1); x]).
  Proof.
    intros K lt.
    have HS : Sized Uₛ by vm_compute.
    eapply typed_instr_tr_eq.
    { apply (type_share_place_comp_instr _ _ _ p K lt α);
        [apply (@scomp_sized _ _ _ _ _ _ _ HS); [done|done| | ]|simpl; solve_typing..].
      - subst lt. cbn [lty_shrinb]. split_and!; try done.
      - subst lt. cbn [lty_shr_bor_ok]. cbn. split_and!; try done; solve_typing. }
    intros post [[[l0 [rc ys]] ζm] []] mask π Hp y Hy.
    rewrite /shr_comp_val (syn_kind_sized _ HS) in Hy. subst K lt.
    cbn [pctx_get lty_rfn fst snd] in *.
    destruct ys as [o0 [o1 []]]. move: Hy. case_decide as Hpat; intros Hy; last first.
    { by rewrite /prfn_dummy prfn_sval_inl in Hy. }
    destruct o0 as [a|], o1 as [b|]; try done.
    apply prfn_sval_union_lookup in Hy as [Hc Hj].
    destruct y as [c [z0 [z1 []]]]. simpl in Hc. subst c.
    have H0 := Hj 0%fin. have H1 := Hj 1%fin. cbn in H0, H1.
    destruct z0, z1; try done. injection H0 as <-. injection H1 as <-. exact Hp.
  Qed.
End union_pool_example.
