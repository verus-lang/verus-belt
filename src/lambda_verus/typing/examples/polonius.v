From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int bool unit value_ctx own uniq_bor
  uniq_util uninit sum subtype place_own place_puniq place_resolve place_read place_write minirust_ops
  function place_deep place_forget.
From lrust.typing Require Import tyapply place_res_ops.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * Polonius-only borrow patterns, by eternalizing a local lifetime

Two functions rejected by NLL and accepted by Polonius, where a reborrow of [*x] is returned on
one path and [x] is used again on the other. The reborrow is taken at a fresh local lifetime
[κ = α ⊓ Λ] ([type_newlft [α]]). On the returning path [κ] is made eternal
([type_eternalize]: [α ⊑ κ] is added to [E]), the reborrow is coerced from [&uniq{κ}] to
[&uniq{α}] ([uniq_ty_subtype]) and [x] is given up ([tctx_drop_vplace_uniq]); on the other
path [κ] is ended ([type_endlft]), which unblocks [*x].
- [c2]: the reborrow is direct, its referent is read before the branch;
- [get_default]: the reborrow is passed to a call of a function [g] at the lifetime [κ]
  (a function value of type [fn<β>(&uniq{β} i32) → Option<&uniq{β} i32>] with the
  specification [g_spec]); the result is stored in an owned slot [t] and matched on; on the
  [None] path the result holds no borrow and [t] is forgotten before [κ] ends. *)

Section polonius.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Notation i32ₛ := (intₛ i32).

  (*
  ```
  fn c2<'a>(x: &'a mut i32) -> &'a mut i32 {
      let r = &mut *x;
      if *r > 0 { return r }
      *x = 0;
      x
  }
  ```
  *)
  Definition c2 : expr := (
    Skip;;                                          (* x as a place *)
    Newlft;;
    let: "r" := &ᵘ (pe_ptr ((PEVal "x") .*{i32ₛ})) in (* &mut *x, at 'b *)
    Skip;;                                          (* r as a place *)
    let: "v" := !ᶜ{MInt i32} (pe_addr ((PEVal "r") .*{i32ₛ})) in (* *r *)
    let: "zero" := MLit (VInt 0) in
    let: "c" := "v" > "zero" in
    if: "c" then
      jump: "return" ["r"]                          (* 'b eternal, x given up *)
    else
      Skip;;                                        (* resolve r *)
      Endlft;;                                      (* 'b ends, *x unblocked *)
      let: "zero'" := MLit (VInt 0) in
      pe_addr ((PEVal "x") .*{i32ₛ}) <-{MInt i32} "zero'";; (* *x = 0 *)
      jump: "return" ["x"])%E.

  Definition ret_uniq : predl_trans' [uniq_borₛ i32ₛ] (uniq_borₛ i32ₛ) :=
    λ post '-[r], post r.

  (** The result is [x] reborrowed: its current value is [*x] if positive, [0] otherwise, and
      its final value is the final value of [*x]. *)
  Definition c2_spec : predl_trans' [uniq_borₛ i32ₛ] (uniq_borₛ i32ₛ) :=
    λ post '-[m], λ mask π, ∀ r: ~~ (uniq_borₛ i32ₛ),
      uniq_bor_current r =
        (if bool_decide (uniq_bor_current (𝔄:=i32ₛ) m > 0)%Z then uniq_bor_current (𝔄:=i32ₛ) m else 0%Z) →
      uniq_bor_future (𝔄:=i32ₛ) m π = uniq_bor_future r π →
      post r mask π.

  Lemma c2_type ϝ α (k vx: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} i32t] } ret_uniq]
        +[vx ◁ᵥ &uniq{α} i32t]
        (subst "return" k (subst "x" vx c2)) c2_spec.
  Proof.
    rewrite /c2. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyseq (apply (type_uniq_to_vplace_instr _ _ _ vx α i32t)).
      tyapply (type_newlft [α]).
      iIntros (κ).
      tylet (apply (type_borrow_place_instr _ _ _ vx (PUniq α PHole) κ i32t);
        [done|solve_typing|simpl; solve_typing..]).
      iIntros (vr). pe_simpl_subst.
      tyseq (apply (type_uniq_to_vplace_instr _ _ _ vr κ i32t)).
      tyapply type_let.
      { apply (type_read_place_instr _ _ _ vr (PUniq κ PHole) (OfTy i32t) i32t static);
          [simpl; apply lty_rleaf_ofty|apply _|solve_typing|solve_typing]. }
      { simpl. solve_typing. } { simpl. reflexivity. }
      iIntros (vv). pe_simpl_subst.
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_tail. eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_vplace_to_uniq. }
      tylet (apply (type_val_int_instr i32); apply (bool_decide_unpack _); by vm_compute).
      iIntros (v0). pe_simpl_subst.
      iApply (type_gt i32 vv v0); [solve_typing|].
      iIntros (vc). pe_simpl_subst.
      tyapply typed_body_impl; last first.
      { iApply (type_if_val vc). { solve_typing. }
      - (* return r: 'b is made eternal, r coerced to 'a, x given up *)
        tyapply typed_body_tctx_incl.
        { apply (tctx_incl_frame_l +[_] +[] +[_]). apply tctx_drop_vplace_uniq; [solve_typing|done|done]. }
        tyapply (type_eternalize κ [α]).
        tyapply typed_body_tctx_incl.
        { eapply (tctx_incl_frame_r +[_] +[_]).
          apply (tctx_subtype_val (&uniq{κ} i32t) (&uniq{α} i32t) idₛ).
          - apply uniq_ty_subtype. { etrans; [apply lctx_lft_incl_intersect;
              [apply lctx_lft_incl_refl|apply lctx_lft_incl_static]|].
            apply lctx_lft_incl_external. set_solver. } apply eqtype_refl.
          - done.
          - done. }
        ty_jump_ret.
      - (* r resolved; 'b ends, *x unblocked; *x = 0; return x *)
        tyseq (apply (type_resolve_val_instr vr (&uniq{κ} i32t)); apply uniq_bor.uniq_resolve;
          solve_typing).
        tyapply (type_endlft _ _ _ _ κ). { solve_typing. }
        { apply (unblock_tctx_vplace_uniq _ _ α (PUniq α PHole) i32t); [done|solve_typing|].
          apply unblock_tctx_nil. }
        tylet (apply (type_val_int_instr i32); apply (bool_decide_unpack _); by vm_compute).
        iIntros (v0'). pe_simpl_subst.
        tyseq (eapply (type_write_place_instr _ _ _ vx v0' (PUniq α PHole) (OfTy i32t) i32t);
          [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]).
        tyapply typed_body_tctx_incl. { apply tctx_vplace_to_uniq. }
        ty_jump_ret. }
      intros ???? H. simpl. exact H.
    }
    intros post [m []] mask π Hspec.
    rewrite /trans_upper /trans_tail /trans_lower /ret_uniq /=.
    destruct m as [[[[[l x] ξ] dm] gm] im].
    intros [[[[[l1 y] ζ] d1] g1] i1] Hc d g idx. simpl in *. subst y.
    move: Hspec. rewrite /c2_spec /uniq_bor_future /=. intros Hspec.
    case_bool_decide.
    - intros Hf. apply Hspec; [done|]. by rewrite Hf.
    - intros _ [[x' bm] []] (Hx' & _) _ fb _ d0 g0 idx0. rewrite Hx'.
      apply Hspec; [done|].
      apply (uniq_prvar_app_irrel (𝔄:=i32ₛ) x 0%Z ξ π).
  Qed.

  Local Definition RL := tagged_layout [zst_mty; ptr_mty MKThin].
  Local Definition opt_ref α := (enum_ty RL +[(); &uniq{α} i32t])%T.
  Local Definition opt_refl : syn_typel := [unitₛ; uniq_borₛ i32ₛ].
  Local Definition opt_refₛ := (enumₛ RL opt_refl)%ST.
  (** The slot of the result of [g]: uninitialized memory at its layout. *)
  Local Notation U := (↯{syn_align opt_refₛ} (syn_bsize opt_refₛ))%T.

  Local Notation g_ty gspec := ((fn<β>(∅; &uniq{β} i32t) → opt_ref β) gspec)%T.

  (*
  ```
  fn g<'b>(x: &'b mut i32) -> Option<&'b mut i32>;   // Some(x) if *x > 0, None otherwise
  fn get_default<'a>(x: &'a mut i32) -> &'a mut i32 {
      match g(&mut *x) { Some(v) => v, None => { *x = 0; x } }
  }
  ```
  *)
  Definition get_default : expr := (
    Skip;;                                          (* x as a place *)
    Newlft;;
    let: "r" := &ᵘ (pe_ptr ((PEVal "x") .*{i32ₛ})) in (* &mut *x, at 'b *)
    letcall: "o" := "g" ["r"] in                    (* g::<'b>(r) *)
    pe_addr (PEAt "t") <-{syn_mty opt_refₛ} "o";;    (* the result in its slot t *)
    case: (GetDiscr (syn_mty opt_refₛ) (pe_addr (PEAt "t"))) of
    [ Seq Skip Skip;;                               (* None: t forgotten *)
      Endlft;;                                      (* 'b ends, *x unblocked *)
      let: "zero" := MLit (VInt 0) in
      pe_addr ((PEVal "x") .*{i32ₛ}) <-{MInt i32} "zero";; (* *x = 0 *)
      jump: "return" ["x"];
      let: "v" := !ᵐ{syn_mty (uniq_borₛ i32ₛ)} (pe_addr ((PEAt "t") .as[1] .[enum_off RL opt_refl 1])) in (* Some(v) *)
      Seq Skip Skip;;                               (* t forgotten *)
      jump: "return" ["v"]                          (* 'b eternal, x given up *)
    ])%E.

  Definition ret_ut : predl_trans' [uniq_borₛ i32ₛ; oplaceₛ (uninitₛ (syn_bsize opt_refₛ) (syn_align opt_refₛ))]
      (uniq_borₛ i32ₛ) := λ post '-[r; _], post r.

  (** [g] returns its argument if its referent is positive; otherwise it returns [None] and
      resolves its argument. *)
  Definition g_spec : fn_spec [uniq_borₛ i32ₛ] opt_refₛ () :=
    λ _ post _ '-[m], λ mask π,
      if bool_decide (uniq_bor_current (𝔄:=i32ₛ) m > 0)%Z
      then post (pinj (Xl:=opt_refl) 1%fin m) mask π
      else (uniq_bor_future (𝔄:=i32ₛ) m π = uniq_bor_current (𝔄:=i32ₛ) m →
        post (pinj (Xl:=opt_refl) 0%fin ()) mask π).

  (** The same specification as [c2]. *)
  Definition get_default_spec : predl_trans' [exec_funₛ (); uniq_borₛ i32ₛ;
      oplaceₛ (uninitₛ (syn_bsize opt_refₛ) (syn_align opt_refₛ))] (uniq_borₛ i32ₛ) :=
    λ post '-[_; m; _], c2_spec post -[m].

  Lemma get_default_type ϝ α n (k vg vx vt: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} i32t; vt ◁ₗown{n} OfTy U] } ret_ut]
        +[vg ◁ᶠ g_ty g_spec; vx ◁ᵥ &uniq{α} i32t; vt ◁ₗown{n} OfTy U]
        (subst "return" k (subst "g" vg (subst "x" vx (subst "t" vt get_default))))
        get_default_spec.
  Proof.
    rewrite /get_default. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyseq (apply (type_uniq_to_vplace_instr _ _ _ vx α i32t)).
      tyapply (type_newlft [α]).
      iIntros (κ).
      tylet (apply (type_borrow_place_instr _ _ _ vx (PUniq α PHole) κ i32t);
        [done|solve_typing|simpl; solve_typing..]).
      iIntros (vr). pe_simpl_subst.
      iApply (type_letcall κ (λ β, FP ∅ +[&uniq{β} i32t]%T (opt_ref β) AtomicClosed)).
      { solve_typing. } { apply lctx_ictx_alive_nil. solve_typing. }
      { solve_typing. } { solve_typing. }
      iIntros (vo). pe_simpl_subst.
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vt vo (PLocal n PHole) (OfTy U) (opt_ref κ));
          [apply pctx_wty_strong|apply uninit_resolve|solve_typing]; try done.
        rewrite !ty_align_eq. symmetry. exact (f_equal snd (syn_layout_uninit opt_refₛ)). }
      { simpl. solve_typing. } { simpl. reflexivity. }
      simpl.
      tyapply typed_body_impl; last first.
      { iApply (type_case_vplace_deep _ _ _ _ vt (PLocal n PHole) +[(); &uniq{κ} i32t]%T _ _ _ -[_; _]);
          [simpl; solve_typing|].
        iSplitL; [|iSplitL; [|done]].
        - (* None: t forgotten; 'b ends, *x unblocked; *x = 0; return x *)
          simpl.
          tyseq (apply (type_forget_oplace_uninit_instr _ _ _ vt n PHole
            (SumLty RL +[(); &uniq{κ} i32t]%T 0%fin (OfTy ()))); [done|solve_lty_forget]).
          simpl.
          tyapply (type_endlft _ _ _ _ κ). { solve_typing. }
          { apply unblock_tctx_cons_just.
            apply (unblock_tctx_vplace_uniq _ _ α (PUniq α PHole) i32t); [done|solve_typing|].
            apply unblock_tctx_nil. }
          tylet (apply (type_val_int_instr i32); apply (bool_decide_unpack _); by vm_compute).
          iIntros (v0). pe_simpl_subst.
          tyseq (eapply (type_write_place_instr _ _ _ vx v0 (PUniq α PHole) (OfTy i32t) i32t);
            [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]).
          tyapply typed_body_tctx_incl.
          { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_vplace_to_uniq. }
          ty_jump_ret.
        - (* Some(v): v moved out, t forgotten; 'b made eternal, v coerced to 'a, x given up *)
          simpl.
          tylet (apply (type_move_place_instr _ _ _ vt
            (PLocal n (PSum RL +[(); &uniq{κ} i32t]%T 1%fin inhabitant PHole)) (&uniq{κ} i32t)); solve_typing).
          iIntros (vv). pe_simpl_subst.
          tyseq (apply (type_forget_oplace_uninit_instr _ _ _ vt n PHole
            (SumLty RL +[(); &uniq{κ} i32t]%T 1%fin (Moved (&uniq{κ} i32t)))); [done|solve_lty_forget]).
          simpl.
          tyapply typed_body_tctx_incl.
          { apply (tctx_incl_frame_l +[_] +[] +[_; _]). apply tctx_drop_vplace_uniq; [solve_typing|done|done]. }
          tyapply (type_eternalize κ [α]).
          tyapply typed_body_tctx_incl.
          { eapply tctx_incl_tail, (tctx_incl_frame_r +[_] +[_]).
            apply (tctx_subtype_val (&uniq{κ} i32t) (&uniq{α} i32t) idₛ).
            - apply uniq_ty_subtype; [|apply eqtype_refl].
              etrans; [apply lctx_lft_incl_intersect;
                [apply lctx_lft_incl_refl|apply lctx_lft_incl_static]|].
              apply lctx_lft_incl_external. set_solver.
            - done.
            - done. }
          ty_jump_ret. }
      intros ???? H. simpl. exact H.
    }
    intros post [f [m [t []]]] mask π Hspec.
    rewrite /trans_upper /trans_tail /trans_lower /ret_ut /g_spec /=.
    destruct m as [[[[[l x] ξ] dm] gm] im].
    intros [[[[[l1 y] ζ] d1] g1] i1] Hc. simpl in *. subst y.
    move: Hspec. rewrite /get_default_spec /c2_spec /uniq_bor_future /=. intros Hspec.
    case_bool_decide.
    - intros _ fb _ bs _ Hf. apply Hspec; [done|]. by rewrite Hf.
    - intros _ _ fb _ bs _ [t' [[x' bm] []]] (_ & Hx' & _) _ fb' _ d g idx. simpl in Hx'.
      rewrite Hx'. apply Hspec; [done|].
      apply (uniq_prvar_app_irrel (𝔄:=i32ₛ) x 0%Z ξ π).
  Qed.
End polonius.
