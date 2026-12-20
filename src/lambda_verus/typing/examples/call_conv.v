From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int uninit value_ctx own place_own
  place_resolve place_read place_write storage function call_conv.
From lrust.typing Require Import tyapply.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * MiniRust's calling convention ([typing/call_conv.v])

```
fn id(x: i32) -> i32 { x }
fn call_id(f: fn(i32) -> i32) -> i32 { let y = 5; let z; z = f(y); z }
```

[id] is the MiniRust function with the return local [_0] ([ret]) and the argument local
[_1] ([xl]): its frame allocates both, stores the argument into [xl] ([type_arg_local]),
copies [xl] into [ret], and on return loads [ret] and frees the locals. [call_id] reads the
argument from the local [y], calls [f] and writes the result into the local [z]
([type_letcall_place]). *)

Section call_conv_example.
  Context `{!typeG Σ}.
  Notation i32t := (int_ty i32).

  Definition id_f : val :=
    fn: ["x"] :=
      let: "ret" := storage_live 4 4 in
      let: "xl" := storage_live 4 4 in pe_addr (PEAt "xl") <-{MInt i32} "x";;
      let: "v" := !ᶜ{MInt i32} (pe_addr (PEAt "xl")) in
      pe_addr (PEAt "ret") <-{MInt i32} "v";;
      let: "r" := !ᶜ{MInt i32} (pe_addr (PEAt "ret")) in
      (#☠;; storage_dead 4 4 "xl");;
      (#☠;; storage_dead 4 4 "ret");;
      return: ["r"].

  Definition id_spec : fn_spec [intₛ i32] (intₛ i32) () :=
    λ _ post _ '-[z], λ mask π, post z mask π.

  Lemma id_f_type : typed_val id_f ((fn(∅; i32t) → i32t) id_spec) (id_f, ()).
  Proof.
    unfold id_f. unlock.
    opose proof (@type_fn _ _ _ [intₛ i32] (intₛ i32) () false ()
      (λ _, FP ∅ +[i32t]%T i32t%T AtomicClosed) id_spec _ [BNamed "x"] _ _ _) as H.
    unlock in H. apply H. clear H.
    intros [] ϝ k ku wl. destruct wl as [vx []]. pe_simpl_subst.
    change (Alloc #4%nat #4%nat) with (storage_live 4 4).
    tyapply typed_body_impl; last first. {
      tylet (apply (type_storage_live_instr 4 4);
          [lia|by apply int_in_range_isize_small|by exists (S (S O))|by apply Nat.Lcm0.mod_divide]).
      iIntros (vret). pe_simpl_subst.
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_trans; [eapply (tctx_incl_frame_r +[_] +[_]); apply tctx_own_to_oplace|].
        apply tctx_incl_swap. }
      iApply (type_arg_local _ _ _ _ +[vret ◁ₗown{4} OfTy (↯{4} 4)] i32t 4 4 vx "xl");
        [lia|by apply int_in_range_isize_small|by exists (S (S O))|by apply Nat.Lcm0.mod_divide|done..|].
      iIntros (vxl). pe_simpl_subst.
      tylet (apply (type_read_place_instr _ _ _ vxl (PLocal 4 PHole) (OfTy i32t) i32t static);
          [by constructor|apply _|solve_typing|solve_typing]).
      iIntros (vv). pe_simpl_subst.
      tyseq (eapply (type_write_place_instr _ _ _ vret vv (PLocal 4 PHole) (OfTy (↯{4} 4)) i32t);
          [by apply pctx_wty_strong|apply resolve_just|solve_typing]).
      simpl.
      tylet (apply (type_read_place_instr _ _ _ vret (PLocal 4 PHole) (OfTy i32t) i32t static);
          [by constructor|apply _|solve_typing|solve_typing]).
      iIntros (vr). pe_simpl_subst.
      tyseq (apply (type_storage_dead_instr _ _ _ vxl 4 4 (OfTy i32t) (const (const True)));
          [done|done|done|apply lty_resolve_just]).
      tyseq (apply (type_storage_dead_instr _ _ _ vret 4 4 (OfTy i32t) (const (const True)));
          [done|done|done|apply lty_resolve_just]).
      tyexact type_jump.
      { apply fn_cctx_ret. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [z []] mask π Hp. rewrite /trans_upper /trans_tail /fn_spec_opt /id_spec /= in Hp |- *.
    by intros.
  Qed.

  Definition call_id : expr := (
    let: "y" := storage_live 4 4 in
    let: "five" := MLit (VInt 5) in
    pe_addr (PEAt "y") <-{MInt i32} "five";;
    let: "z" := storage_live 4 4 in
    let: "_a" := !ᶜ{MInt i32} (pe_addr (PEAt "y")) in
    letcall: "_v" := "f" ["_a"] in
    pe_addr (PEAt "z") <-{MInt i32} "_v";;
    let: "r" := !ᶜ{MInt i32} (pe_addr (PEAt "z")) in
    (#☠;; storage_dead 4 4 "z");;
    (#☠;; storage_dead 4 4 "y");;
    jump: "return" ["r"])%E.

  Definition ret_i32 : predl_trans' [intₛ i32] (intₛ i32) := λ post '-[r], post r.

  Lemma call_id_type ϝ (k vf: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 1, +[vhd v ◁ᵥ i32t] } ret_i32]
        +[vf ◁ᶠ (fn(∅; i32t) → i32t) id_spec] (subst "return" k (subst "f" vf call_id))
        (λ post '-[_], λ mask π, post 5%Z mask π).
  Proof.
    rewrite /call_id. pe_simpl_subst.
    change (Alloc #4%nat #4%nat) with (storage_live 4 4).
    tyapply typed_body_impl; last first. {
      tylet (apply (type_storage_live_instr 4 4);
          [lia|by apply int_in_range_isize_small|by exists (S (S O))|by apply Nat.Lcm0.mod_divide]).
      iIntros (vy). pe_simpl_subst.
      tyapply typed_body_tctx_incl. { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_own_to_oplace. }
      tyapply type_let.
      { apply (type_val_int_instr i32). apply (bool_decide_unpack _); by vm_compute. }
      { solve_typing. } { reflexivity. }
      iIntros (v5). pe_simpl_subst.
      tyseq (eapply (type_write_place_instr _ _ _ vy v5 (PLocal 4 PHole) (OfTy (↯{4} 4)) i32t);
          [by apply pctx_wty_strong|apply resolve_just|solve_typing]).
      simpl.
      tylet (apply (type_storage_live_instr 4 4);
          [lia|by apply int_in_range_isize_small|by exists (S (S O))|by apply Nat.Lcm0.mod_divide]).
      iIntros (vz). pe_simpl_subst.
      tyapply typed_body_tctx_incl. { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_own_to_oplace. }
      iApply (typed_body_tctx_incl _ _ _
        (+[vy ◁ₗ pctx_plug (PLocal 4 PHole) (OfTy i32t); vf ◁ᶠ (fn(∅; i32t) → i32t) id_spec;
          vz ◁ₗ pctx_plug (PLocal 4 (PHole (𝔅:=uninitₛ 4 4))) (OfTy (↯{4} 4))] h++ +[])).
      { eapply tctx_extract_ctx_elt.
        { eapply tctx_extract_elt_further. apply tctx_extract_elt_here_exact. }
        eapply tctx_extract_ctx_elt.
        { eapply tctx_extract_elt_further. apply tctx_extract_elt_here_exact. }
        eapply tctx_extract_ctx_elt; [apply tctx_extract_elt_here_exact|apply tctx_extract_ctx_nil]. }
      iApply (type_letcall_place () (λ _, FP ∅ +[i32t]%T i32t%T AtomicClosed) id_spec i32t vf vy vz
        (PLocal 4 PHole) (OfTy i32t) static (PLocal 4 PHole) (OfTy (↯{4} 4))
        (pctx_retype (PLocal 4 PHole) (intₛ i32)) (pctx_reset (PLocal 4 PHole)) (const (const True))
        [] ϝ +[]); [done|by constructor|solve_typing|solve_typing|solve_typing|
        apply lctx_ictx_alive_nil; solve_typing|solve_typing|by apply pctx_wty_strong|
        apply resolve_just|solve_typing|done|done|].
      tylet (apply (type_read_place_instr _ _ _ vz (PLocal 4 PHole) (OfTy i32t) i32t static);
          [by constructor|apply _|solve_typing|solve_typing]).
      iIntros (vr). pe_simpl_subst.
      tyseq (apply (type_storage_dead_instr _ _ _ vz 4 4 (OfTy i32t) (const (const True)));
          [done|done|done|apply lty_resolve_just]).
      tyseq (apply (type_storage_dead_instr _ _ _ vy 4 4 (OfTy i32t) (const (const True)));
          [done|done|done|apply lty_resolve_just]).
      ty_jump_ret.
    }
    intros post [xf []] mask π Hp. rewrite /trans_upper /trans_tail /ret_i32 /id_spec /= in Hp |- *.
    by intros.
  Qed.
End call_conv_example.

