From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export type programs cont own uninit value_ctx place_own
  place_resolve place_read place_write storage function.
From lrust.typing Require Import tyapply.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * MiniRust's calling convention, as composite rules over the primitive call

The arguments and the result of a VerusBelt function are values ([type_fn], [type_letcall] of
[typing/function.v]): [BetaS] substitutes the argument values into the body. MiniRust passes
them through memory (spec/lang/step/terminators.md):
- the caller evaluates each argument ([eval_argument]: a [ByValue] argument is a value
  expression, e.g. the typed load of a place), calls the function, and on return stores the
  result into its return place (the [StackPopAction] of [Return], a typed store at the
  caller's type);
- the callee's frame ([create_frame]) allocates its return local and its argument locals
  ([StorageLive]) and stores each argument value into its local (a typed store at the
  caller's type, which resets the padding); on [Return] it loads its return local (a typed
  load at the callee's type) and frees its locals ([StorageDead]).
[type_arg_local] is the callee side for one argument: the storage of the local
([storage_live], [type_storage_live_instr]) and the strong write of the argument into it
([type_write_place_instr], [pctx_wty_strong]); the local is then an owned place
[vx ◁ₗown{n} OfTy ty]. [type_letcall_place] is the caller side for a function of one
argument: the argument is read from a place ([type_read_place_instr]), the function is called
([type_letcall]) and the result is written into a place ([type_write_place_instr]). The
return local of the callee is an ordinary local ([type_storage_live_instr], a write, and at
the return a read and [type_storage_dead_instr]); see [typing/examples/call_conv.v]. The
deinitialization of the caller's return place before the call
([prepare_for_inplace_passing]) is not modeled: the callee cannot reach that place (there
are no [InPlace] arguments). *)

Section call_conv.
  Context `{!typeG Σ}.

  (** The callee's local for an argument [va] of type [ty]: [n] bytes aligned to [a] (the
      layout of [ty], a sized type), allocated and initialized with [va]. *)
  Lemma type_arg_local {𝔄 𝔅l ℭ} E L I (C: cctx ℭ) (T: tctx 𝔅l) (ty: type 𝔄) n a
      (va: val) (xb: string) e tr :
    (0 < n)%nat → int_in_range isize n → is_pow2 a → Nat.divide a n →
    ty_bsize ty = n → ty_align ty = a → syn_kind 𝔄 = MKThin →
    Closed (xb :b: []) e →
    (∀ vx: val, typed_body E L I C (vx ◁ₗown{n} OfTy ty +:: T) (subst xb vx e) tr) -∗
    typed_body E L I C (va ◁ᵥ ty +:: T)
      (let: xb := storage_live n a in pe_addr (PEAt xb) <-{ty_mty ty} va;; e)
      (λ post '(b -:: xl) mask π, ∀ l fb, syn_sbytes b fb →
        tr post ((((l, list_inserts 0 fb (replicate n (inr Uninit))), b), []) -:: xl) mask π)%type.
  Proof.
    intros ??????? He. iIntros "e". rewrite /storage_live.
    iApply typed_body_impl; last first.
    { iApply (type_let +[] (λ v, +[v ◁ᵥ own_ty n (↯{a} n)%T])); [|apply type_storage_live_instr; done|solve_typing|reflexivity|].
      { rewrite /Closed /write /= !andb_True.
        split_and!; try done; [apply bool_decide_pack; set_solver|apply is_closed_of_val]. }
      iIntros (vx). cbn [subst'].
    have -> : subst xb vx (pe_addr (PEAt xb) <-{ty_mty ty} va;; e)%E =
      (pe_addr (PEAt vx) <-{ty_mty ty} va;; subst xb vx e)%E.
    { rewrite /write subst_step_eq. cbn [subst_step List.map].
      rewrite (subst_step_eq _ _ (Rec _ _ _)). cbn [subst_step].
      rewrite bool_decide_true; [|split; [done|by rewrite elem_of_list_singleton]].
      rewrite (subst_step_eq _ _ (Store _ _ _ _)). cbn [subst_step].
      rewrite pe_addr_subst; [|by right]. cbn [pe_subst].
      rewrite (subst_step_eq _ _ (Var xb)). cbn [subst_step]. rewrite bool_decide_true //.
      rewrite (is_closed_nil_subst (of_val va)) //. apply is_closed_of_val. }
    iApply (typed_body_tctx_incl _ _ _
      (+[vx ◁ₗ pctx_plug (PLocal n (PHole (𝔅:=uninitₛ n a))) (OfTy (↯{a} n)); va ◁ᵥ ty] h++ T)).
    { eapply (tctx_incl_frame_r +[_] +[_]). apply tctx_own_to_oplace. }
    have Hs : pctx_wty (PLocal n PHole) (OfTy (↯{a} n)) ty (pctx_retype (PLocal n PHole) 𝔄) (pctx_reset (PLocal n PHole)).
    { apply pctx_wty_strong; [done|done| | |].
      - rewrite H3 ty_bsize_eq. done.
      - rewrite H4 ty_align_eq. symmetry. by apply uninit_align_divide.
      - by rewrite H5. }
    have Hw := type_write_place_instr E L I vx va (PLocal n PHole) (OfTy (↯{a} n)) ty _ _
      (const (const True)) Hs ltac:(apply resolve_just) ltac:(solve_typing).
    have Hv : pctx_vexpr (PLocal n (PHole (𝔅:=uninitₛ n a))) vx = pe_addr (PEAt vx) := eq_refl.
    rewrite Hv in Hw.
    iApply (type_let' _ _ _ _ T _ _ BAnon _ (subst xb vx e) _ _
      ltac:(apply subst_is_closed; [apply is_closed_of_val|done]) Hw).
    iIntros (?). iApply "e". }
    intros post [b xl] mask π Hp. cbn. intros l _ _ fb Hfb. by apply Hp.
  Qed.

  (** A call [vf(p)] whose argument is read from the place [p] at [K] (a copy, MiniRust's
      [ByValue] load of a place) and whose result is written into the place [d] at [Kd]. *)
  Lemma type_letcall_place {A 𝔄 𝔅 ℭ 𝔄p 𝔅d 𝔄d 𝔄d' ℭl 𝔈} (x: A) (fp: A → fn_params [𝔄] 𝔅)
      (spec: fn_spec [𝔄] 𝔅 ℭ) (ty: type 𝔄) (vf p d: path) (K: pctx 𝔄 𝔄p) `{!PctxVRoot K}
      (lt: lty 𝔄) κs (Kd: pctx 𝔅d 𝔄d) `{!PctxNoShr Kd, !PctxVRoot Kd} (ltd: lty 𝔅d)
      (Kd': pctx 𝔅 𝔄d') fd Φ Il ϝ' (T: tctx ℭl) e tr E L (C: cctx 𝔈) :
    (fp x).(fp_ityl) = +[ty] →
    pctx_rleaf K lt ty κs → Copy ty → lctx_lft_alive E L (ty_lft ty) →
    lctx_lft_alive E L (pctx_lft K ⊓ κs) →
    Forall (lctx_lft_alive E L) L.*1.*1 →
    lctx_ictx_alive E L (InvCtx Il ϝ' (fp_atomic_state (fp x))) →
    (∀ϝ, elctx_sat (map (λ κ, ϝ ⊑ₑ κ) L.*1.*1 ++ E) L (fp_E (fp x) ϝ)) →
    pctx_wty Kd ltd (fp x).(fp_oty) Kd' fd → lty_wres E L ltd Φ →
    lctx_lft_alive E L (pctx_lft Kd) →
    Closed [] vf → pctx_pclosed K → Closed [] p → pctx_pclosed Kd → Closed [] d → Closed [] e →
    typed_body E L (InvCtx Il ϝ' (fp_atomic_state (fp x))) C
      (d ◁ₗ pctx_plug Kd' (OfTy (fp x).(fp_oty)) +:: p ◁ₗ pctx_plug K lt +:: T) e tr -∗
    typed_body E L (InvCtx Il ϝ' (fp_atomic_state (fp x))) C
      (p ◁ₗ pctx_plug K lt +:: vf ◁ᶠ fn false fp spec +:: d ◁ₗ pctx_plug Kd ltd +:: T)
      (let: "_a" := !ᶜ{ty_mty ty} (pctx_vexpr K p) in
        letcall: "_v" := vf ["_a"] in
        pctx_vexpr Kd d <-{ty_mty (fp x).(fp_oty)} "_v";; e)
      (λ post '(xp -:: xf -:: xd -:: xl) mask π,
        spec xf.2 (λ b mask π, Φ (pctx_get Kd xd.1) π → ∀ fb, syn_sbytes b fb →
            tr post ((pctx_bset Kd' (fd xd.1 b) 0 fb, xd.2) -:: xp -:: xl) mask π)
          (λ _ _, False) -[pctx_get K xp.1] mask π)%type.
  Proof.
    intros Hty Hl Hcp Alv Alv' HL Hic Hsat Hw Hwres Alvd Hvf HK Hp HKd Hd He. iIntros "e".
    iApply typed_body_impl; last first.
    { have Hr : typed_instr E L (InvCtx Il ϝ' (fp_atomic_state (fp x))) +[p ◁ₗ pctx_plug K lt]
        (!ᶜ{ty_mty ty} (pctx_vexpr K p)) (λ v, +[v ◁ᵥ ty; p ◁ₗ pctx_plug K lt])
        (λ post '-[y], post -[pctx_get K y.1; y]) by apply (type_read_place_instr _ _ _ _ _ _ _ κs).
      iApply (typed_body_tctx_incl id _ _ (+[p ◁ₗ pctx_plug K lt] h++
        (vf ◁ᶠ fn false fp spec +:: d ◁ₗ pctx_plug Kd ltd +:: T))); [apply tctx_incl_refl|].
      have Hc : Closed ("_a" :b: []) (letcall: "_v" := vf ["_a"] in
        pctx_vexpr Kd d <-{ty_mty (fp x).(fp_oty)} "_v";; e)%E.
      { rewrite /Closed /write /= !andb_True. split_and!; try done; try by apply is_closed_weaken_nil.
        apply pe_places_closed, pctx_place_closed. split; [done|]. by apply is_closed_weaken_nil. }
      iApply (type_let' _ _ _ _ (vf ◁ᶠ fn false fp spec +:: d ◁ₗ pctx_plug Kd ltd +:: T) _ _
        "_a" _ _ _ _ Hc Hr).
      iIntros (va). cbn [subst'].
      rewrite subst_step_eq. cbn [subst_step List.map].
      rewrite (subst_step_eq _ _ (Rec _ _ _)) (subst_step_eq _ _ (Rec (BNamed "_k") _ _)).
      cbn [subst_step].
      rewrite bool_decide_true; [|split; [done|set_solver]].
      rewrite (is_closed_subst ["_v"] (_ ;; e)%E); [|rewrite /write /= !andb_True; split_and!; try done;
        try by apply is_closed_weaken_nil|set_solver]; last first.
      { apply pe_places_closed, pctx_place_closed. split; [done|]. by apply is_closed_weaken_nil. }
      rewrite bool_decide_true; [|split; [done|set_solver]].
      rewrite subst_step_eq. cbn [subst_step List.map].
      rewrite (is_closed_nil_subst vf) //.
      rewrite (subst_step_eq _ _ (Var "_a")). cbn [subst_step]. rewrite bool_decide_true //.
      rewrite (is_closed_subst ["_k"] _ "_a" va); [|done|set_solver].
      rewrite (is_closed_subst ["_k"] _ "_a" va); [|done|set_solver].
      have Hcb : Closed ("_v" :b: []) (pctx_vexpr Kd d <-{ty_mty (fp x).(fp_oty)} "_v";; e)%E.
      { rewrite /Closed /write /= !andb_True. split_and!; try done; try by apply is_closed_weaken_nil.
        apply pe_places_closed, pctx_place_closed. split; [done|]. by apply is_closed_weaken_nil. }
      iApply (@type_letcall _ _ _ _ _ _ _ _ _ x fp spec vf [of_val va] _ Il ϝ'
        (+[va ◁ᵥ ty; p ◁ₗ pctx_plug K lt] h++ vf ◁ᶠ fn false fp spec +:: d ◁ₗ pctx_plug Kd ltd +:: T)
        (p ◁ₗ pctx_plug K lt +:: d ◁ₗ pctx_plug Kd ltd +:: T) "_v" _ _ _ E L C _ Hcb Hvf
        ltac:(repeat constructor; apply is_closed_of_val) HL Hic _ Hsat).
      Unshelve.
      2: { rewrite Hty. eapply tctx_extract_ctx_elt.
        { eapply tctx_extract_elt_further. eapply tctx_extract_elt_further.
          apply tctx_extract_elt_here_exact. }
        eapply tctx_extract_ctx_elt; [apply tctx_extract_elt_here_exact|apply tctx_extract_ctx_nil]. }
      iIntros (vr). cbn [subst'].
      rewrite /write subst_step_eq. cbn [subst_step List.map].
      rewrite (subst_step_eq _ _ (Rec _ _ _)). cbn [subst_step].
      rewrite bool_decide_true; [|split; [done|set_solver]].
      rewrite (is_closed_nil_subst e) //.
      rewrite (subst_step_eq _ _ (Store _ _ _ _)). cbn [subst_step].
      rewrite (is_closed_nil_subst (pctx_vexpr Kd d)); [|by apply pctx_vexpr_closed].
      rewrite (subst_step_eq _ _ (Var "_v")). cbn [subst_step]. rewrite bool_decide_true //.
      have Hw' := type_write_place_instr E L (InvCtx Il ϝ' (fp_atomic_state (fp x))) d vr Kd ltd
        (fp x).(fp_oty) Kd' fd Φ Hw Hwres Alvd.
      iApply (typed_body_tctx_incl _ _ _ (+[d ◁ₗ pctx_plug Kd ltd; vr ◁ᵥ (fp x).(fp_oty)] h++
        (p ◁ₗ pctx_plug K lt +:: T))).
      { eapply tctx_extract_ctx_elt.
        { eapply tctx_extract_elt_further. eapply tctx_extract_elt_further.
          apply tctx_extract_elt_here_exact. }
        eapply tctx_extract_ctx_elt; [apply tctx_extract_elt_here_exact|apply tctx_extract_ctx_nil]. }
      iApply (type_let' _ _ _ _ (p ◁ₗ pctx_plug K lt +:: T) _ _ BAnon _ e _ _ He (Hw' _ _)).
      iIntros (?). iApply "e". }
    by intros post (xp & xf & xd & xl) mask π Hpost.
  Qed.
End call_conv.

