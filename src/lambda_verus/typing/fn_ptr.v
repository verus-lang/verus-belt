From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export type type_context programs value_ctx function pptr bool.
From lrust.typing Require Import bytes_layout minirust_ops subtype.
From lrust.lifetime Require Import lifetime_full.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅: syn_type.

(** * Function pointers

(See [design_docs/function-pointers.md].) A function pointer [fn_ptr_ty fty] is a pointer to a
function allocation ([FnAlloc], notation [&ᶠ]) of the function heap, whose closure has the
function type [fty]. Its value is [(l, fx)]: the location [l] of the allocation and the value
[fx] of the function (its closure [fx.1] and its function value [fx.2]). It is a plain,
[Copy] value type ([at_thin_ptrₛ (exec_funₛ ℭ)]: the MiniRust value [VPtr l], with the null niche),
whose ownership is the persistent points-to [l ↦ᶠ fx.1] of the function heap and the
(persistent) ownership of the function.
- [type_fn_alloc_instr]: [&ᶠ p] turns a function [p ◁ᶠ fn ..] into a new function pointer;
- [type_fn_load_instr]: [*ᶠ p] reads the function of a function pointer ([f :=ᶠ *p] goes
  from [p ◁ᵥ fn_ptr_ty fty] to [f ◁ᶠ fty]);
- [type_letcall_ptr]: a call through a function pointer ([letcallptr:]);
- [type_fn_ptr_eq_instr]: two function pointers are equal iff they are the same allocation;
- [tctx_fn_ptr_to_ptr]: a function pointer is a raw pointer ([ptr_ty]), for the comparisons
  of addresses and the transmutes of [typing/minirust_ops.v];
- [fn_ptr_subtype]: [fn_ptr_ty] is covariant in its function type. *)

Section fn_ptr.
  Context `{!typeG Σ}.

  Program Definition fn_ptr_ty {ℭ} (fty: type (exec_funₛ ℭ)) : type (at_thin_ptrₛ (exec_funₛ ℭ)) :=
    {| pt_gho (x: ~~ (at_thin_ptrₛ (exec_funₛ ℭ))) tid :=
         (x.1 ↦ᶠ x.2.1 ∗ □ fun_own fty x.2 tid x.2.1)%I ;
    |}%I.
  Next Obligation. done. Qed.
  Next Obligation. done. Qed.
  Next Obligation. done. Qed.
  Next Obligation. intros. iIntros "_ _ !%". rewrite /syn_mty /= ?/ptr_mty. by destruct v. Qed.

  Global Instance fn_ptr_ty_ne {ℭ} : NonExpansive (@fn_ptr_ty ℭ).
  Proof.
    intros n fty1 fty2 Eq. apply ty_of_st_ne, st_of_pt_ne. constructor=> x tid /=.
    rewrite /fun_own. repeat f_equiv. by apply Eq.
  Qed.

  Global Instance fn_ptr_copy {ℭ} (fty: type (exec_funₛ ℭ)) : Copy (fn_ptr_ty fty).
  Proof.
    split. - apply _. - typeclasses eauto.
    - intros. by apply copy_shr_st.
  Qed.

  Global Instance fn_ptr_send {ℭ} (fty: type (exec_funₛ ℭ)) : Send fty → Send (fn_ptr_ty fty).
  Proof.
    intros Hs tid tid' x d g. simpl. rewrite /fun_own.
    iSplit; iIntros "[$ #H] !>"; iDestruct "H" as (d') "(% & ⧖ & G)"; iExists d';
      iFrame "⧖"; (iSplit; [done|]); by rewrite (Hs tid tid').
  Qed.

  Global Instance fn_ptr_sync {ℭ} (fty: type (exec_funₛ ℭ)) : Send fty → Sync (fn_ptr_ty fty).
  Proof.
    intros Hs. apply sync_st. intros tid tid' x d g. apply (fn_ptr_send fty Hs).
  Qed.

  Lemma fn_ptr_resolve {ℭ} (fty: type (exec_funₛ ℭ)) E L :
    resolve E L (fn_ptr_ty fty) (const (const True)).
  Proof. apply resolve_just. Qed.

  (** The MiniRust value of a function pointer: its location. *)
  Lemma fn_ptr_ty_val {ℭ} (fty: type (exec_funₛ ℭ)) x :
    ptr_valid x.1 → (fn_ptr_ty fty).(ty_val) x = Some (VPtr x.1).
  Proof. intros. rewrite -ty_val_eq. by apply syn_val_at_thin_ptr. Qed.

  Lemma fn_ptr_ty_val_inv {ℭ} (fty: type (exec_funₛ ℭ)) x w :
    (fn_ptr_ty fty).(ty_val) x = Some w → w = VPtr x.1 ∧ ptr_valid x.1.
  Proof. rewrite -ty_val_eq. intros Hw. by apply syn_val_at_thin_ptr in Hw. Qed.
End fn_ptr.

Global Hint Resolve fn_ptr_resolve : lrust_typing.

Section typing.
  Context `{!typeG Σ}.

  (** The ownership of a function, after a step (its body is under a later). *)
  Local Lemma fn_gho_later {A 𝔄l 𝔅 ℭ} u (fp: A → fn_params 𝔄l 𝔅) (spec: fn_spec 𝔄l 𝔅 ℭ)
      fx d tid :
    (fn u fp spec).(ty_gho_own) fx d d tid ⊢ ▷ (fn u fp spec).(ty_gho_own) fx d d tid.
  Proof.
    rewrite /= /tc_opaque. iIntros "(%fb & %kb & %kub & %bl & %e & %H & % & #B)".
    iExists fb, kb, kub, bl, e, H. iSplit; [done|]. by iNext.
  Qed.

  (** [&ᶠ p]: a function becomes a pointer to a new function allocation of its closure. The
      function stays (its ownership is persistent). The location is chosen by the machine
      (demonically). *)
  Lemma type_fn_alloc_instr {A 𝔄l 𝔅 ℭ} u (fp: A → fn_params 𝔄l 𝔅) (spec: fn_spec 𝔄l 𝔅 ℭ)
      p E L I :
    typed_instr E L I +[p ◁ᶠ fn u fp spec] (FnAlloc p)
      (λ v, +[v ◁ᵥ fn_ptr_ty (fn u fp spec); p ◁ᶠ fn u fp spec])
      (λ post '-[fx], λ mask π, ∀ l, post -[(l, fx); fx] mask π).
  Proof.
    iIntros (tid post mask iκs [fx []]) "_ _ _ _ _ _ $ $ [p _] Obs".
    wp_bind p. iApply (wp_fun with "p"). iIntros (d Hp) "#⧖ #Gho".
    iAssert (⌜∃ fb kb kub bl e H, fx.1 = @RecV fb (kb :: kub :: bl) e H⌝)%I
      as %(fb & kb & kub & bl & e & H & Hx).
    { iClear "⧖". simpl. rewrite /tc_opaque.
      iDestruct "Gho" as (fb kb kub bl e H) "[%Hx _]". iPureIntro. eauto 10. }
    iDestruct (fn_gho_later with "Gho") as "#Gho'". iClear "Gho". iRename "Gho'" into "Gho".
    rewrite Hx /=.
    iApply wp_fn_alloc; [done|]. iIntros "!>" (l) "[%Hl #Hf]".
    iExists -[(l, fx); fx]. iSplitR "Obs".
    - iSplitL; [|iSplitL; [|done]].
      + iExists _. iSplit; [done|].
        rewrite -(val_own_intro_sep _ _ _ _ (VPtr l) d); [|done|by apply fn_ptr_ty_val].
        iSplit; [done|]. simpl. iSplit; [by rewrite Hx|]. iModIntro. iExists d.
        iFrame "⧖". iSplit; [done|]. iApply "Gho".
      + iExists _. iSplit; [done|]. iExists d. iFrame "⧖". iSplit; [done|]. iApply "Gho".
    - iApply (proph_obs_impl with "Obs"). auto.
  Qed.

  (** [f :=ᶠ *p]: the closure of a function pointer, with the function type of the pointer.
      The pointer stays (it is [Copy]). *)
  Lemma type_fn_load_instr {ℭ} (fty: type (exec_funₛ ℭ)) p E L I :
    typed_instr E L I +[p ◁ᵥ fn_ptr_ty fty] (FnLoad p)
      (λ f, +[f ◁ᶠ fty; p ◁ᵥ fn_ptr_ty fty])
      (λ post '-[x], post -[x.2; x]).
  Proof.
    iIntros (tid post mask iκs [x []]) "_ _ _ _ _ _ $ $ [p _] Obs".
    wp_bind p. iApply (wp_val with "p"). iIntros (w d Hp Hw) "#⧖ #Own".
    have [Hw' Hl] := fn_ptr_ty_val_inv _ _ _ Hw. subst w.
    iDestruct "Own" as "[Hf #Hfun]".
    iApply (wp_fn_load with "Hf"). iIntros "!> _".
    iExists -[x.2; x]. iFrame "Obs". iSplitL; [|iSplitL; [|done]].
    - rewrite tctx_fun_val. iApply "Hfun".
    - iExists _. iSplit; [done|].
      rewrite -(val_own_intro_sep _ _ _ _ _ d); [|done|done]. iSplit; [done|]. simpl. iSplit; [done|]. iModIntro. iApply "Hfun".
  Qed.

  (** A function pointer is a raw pointer ([ptr_ty]): the same MiniRust value. *)
  Lemma tctx_fn_ptr_to_ptr {ℭ} (fty: type (exec_funₛ ℭ)) p E L :
    tctx_incl E L +[p ◁ᵥ fn_ptr_ty fty] +[p ◁ᵥ ptr_ty] (λ post '-[x], post -[x.1]).
  Proof.
    split; [by intros ??? [? []]|].
    iIntros (G tid [x []] mask post ?) "_ _ _ _ _ _ $ [T _] Obs".
    iDestruct (tctx_val_elim with "T") as (v Hp w d [-> Hw]) "[⧖ _]".
    have [Hw' Hl] := fn_ptr_ty_val_inv _ _ _ Hw. subst w.
    iModIntro. iExists -[x.1]. iFrame "Obs". iSplit; [|done].
    iApply (tctx_val_intro with "⧖ [-]"); [done|by apply ptr_ty_val|done].
  Qed.

  (** The equality of two function pointers: they are equal iff they are the same allocation
      (the addresses of different functions are different, [heap_fn_addr_ne]). *)
  Lemma type_fn_ptr_eq_instr {ℭ} (fty: type (exec_funₛ ℭ)) p1 p2 E L I :
    typed_instr E L I +[p1 ◁ᵥ fn_ptr_ty fty; p2 ◁ᵥ fn_ptr_ty fty] (p1 = p2)
      (λ v, +[v ◁ᵥ bool_ty]) (λ post '-[x1; x2], post -[bool_decide (x1.1 = x2.1)]).
  Proof.
    iIntros (tid post mask iκs [x1 [x2 []]]) "_ _ _ _ _ _ $ $ (p1 & p2 & _) Obs".
    wp_bind p1. iApply (wp_val with "p1"). iIntros (w1 d1 _ Hw1) "_ [Hf1 _]".
    have [-> _] := fn_ptr_ty_val_inv _ _ _ Hw1.
    wp_bind p2. iApply (wp_val with "p2"). iIntros (w2 d2 _ Hw2) "_ [Hf2 _]".
    have [-> _] := fn_ptr_ty_val_inv _ _ _ Hw2.
    iMod persistent_time_receipt_0 as "⧖".
    iApply (wp_fn_eq_thin_ptr with "Hf1 Hf2"). iIntros "!>".
    iExists -[bool_decide (x1.1 = x2.1)]. iFrame "Obs". iSplit; [|done].
    rewrite tctx_val_val. iExists 0%nat. iFrame "⧖". iPureIntro. apply bool_ty_val.
  Qed.

  (** A call through a function pointer ([letcallptr: b := p ql in e], that is
      [let: "_f" :=ᶠ *p in letcall: b := "_f" ql in e]): [type_letcall] with the function
      pointer [p ◁ᵥ fn_ptr_ty (fn false fp spec)] (consumed) instead of the function. The
      specification is that of the pointee, at its function value [trp.2.2]. *)
  Lemma type_letcall_ptr {A 𝔄l 𝔅 ℭ ℭl 𝔇l 𝔈} x (fp: A → fn_params 𝔄l 𝔅)
      (spec: fn_spec 𝔄l 𝔅 ℭ) p ql ql' Il ϝ' (T: tctx ℭl) (T': tctx 𝔇l) b e trx tr E L
      (C: cctx 𝔈) `{!IntoPlistc ql ql', !Closed (b :b: []) e} :
    TCForall (Closed []) ql → Forall (lctx_lft_alive E L) L.*1.*1 →
    lctx_ictx_alive E L (InvCtx Il ϝ' (fp_atomic_state (fp x))) →
    tctx_extract_ctx E L (p ◁ᵥ fn_ptr_ty (fn false fp spec) +::
      hzip_with (λ _ ty q, q ◁ᵥ ty) (fp x).(fp_ityl) ql') T T' trx →
    (∀ϝ, elctx_sat (map (λ κ, ϝ ⊑ₑ κ) L.*1.*1 ++ E) L (fp_E (fp x) ϝ)) →
    (∀ret: val, typed_body E L (InvCtx Il ϝ' (fp_atomic_state (fp x))) C
      (ret ◁ᵥ (fp x).(fp_oty) +:: T') (subst' b ret e) tr) -∗
    typed_body E L (InvCtx Il ϝ' (fp_atomic_state (fp x))) C T (letcallptr: b := p ql in e)
      (trx ∘ (λ post '(trp -:: adl) mask π,
        let '(al, dl) := psep adl in
          (spec trp.2.2) (λ b mask π, tr post (b -:: dl) mask π) (λ _ _, False%type)
            al mask π)).
  Proof.
    move=> Clql ?? Ex ?. iIntros "e". iApply (typed_body_tctx_incl trx); [done|].
    iApply typed_body_impl; last first.
    { iApply (type_let' +[p ◁ᵥ fn_ptr_ty (fn false fp spec)] _ _ _
        (hzip_with (λ _ ty q, q ◁ᵥ ty) (fp x).(fp_ityl) ql' h++ T')).
      - rewrite /Closed /= !andb_True. split; [|split; [|done]].
        + eapply Is_true_eq_left, forallb_forall, List.Forall_forall, Forall_impl;
            [by apply TCForall_Forall|]=> ??.
          eapply Is_true_eq_true, is_closed_weaken=>//. set_solver+.
        + eapply is_closed_weaken; [done|]. set_solver+.
      - apply type_fn_load_instr.
      - iIntros (f).
        have ->: subst' "_f" f (letcall: b := "_f" ql in e)%E =
          ((λ: ["_k"], call: f (map (subst "_f" f) ql) → "_k")%E
            [subst "_f" f (Rec "_k" [b] e)]) by done.
        have ->: map (subst "_f" f) ql = ql.
        { clear -Clql. elim Clql; [done|]=>/= ????->. by rewrite is_closed_nil_subst. }
        rewrite (is_closed_nil_subst (Rec "_k" [b] e)); last first.
        { simpl. eapply is_closed_weaken; [done|]. set_solver+. }
        iApply (typed_body_tctx_incl _ _ _ (f ◁ᶠ fn false fp spec +::
          (hzip_with (λ _ ty q, q ◁ᵥ ty) (fp x).(fp_ityl) ql' h++ T')));
          [apply tctx_incl_tail, tctx_incl_resolve_head|].
        iApply (type_letcall x fp spec (of_val f) ql ql' Il ϝ' _ T' b e id tr);
          [done|done|apply tctx_incl_refl|done|iApply "e"]. }
    intros post [trp adl] mask π. simpl. done.
  Qed.
End typing.

(** ** Covariance

A function pointer of [fty] is a function pointer of [fty'] if [fty] is a subtype of [fty'] by
a map [f] that keeps the closure ([(f ~~$ₛ x).1 = x.1]): the function heap stores the closure,
which stays, and the function value is mapped by [f] ([at_thin_ptr_mapₛ f]). For example, with
[fn_subtype_E] (a weaker callee context, at the same specification), [drop_fn_ptr_live] in
[typing/drop_box.v]. *)
Section fn_ptr_subtype.
  Context `{!typeG Σ}.

  Local Lemma fn_ptr_subtype_gen {ℭ ℭ'} (fty: type (exec_funₛ ℭ)) (fty': type (exec_funₛ ℭ'))
      (f: exec_funₛ ℭ →ₛ exec_funₛ ℭ') (g: at_thin_ptrₛ (exec_funₛ ℭ) →ₛ at_thin_ptrₛ (exec_funₛ ℭ'))
      E L :
    (∀x, g ~~$ₛ x = (x.1, f ~~$ₛ x.2)) → (∀x, (f ~~$ₛ x).1 = x.1) →
    subtype E L fty fty' f → subtype E L (fn_ptr_ty fty) (fn_ptr_ty fty') g.
  Proof.
    move=> Hg Hf Sub. apply subtype_plain_type.
    { apply syn_bincl_same; [done|by intros ??|]. intros x. by rewrite Hg. }
    iIntros "L". iDestruct (Sub with "L") as "#Sub". iIntros "!> #E".
    iDestruct ("Sub" with "E") as "(_ & _ & #InOwn & _)".
    iSplit; [simpl; iApply lft_incl_refl|].
    iIntros ([l fx] tid) "#[Hf #Fun]". rewrite Hg /= Hf.
    iSplit; [|iIntros "_"; by iFrame "Hf Fun"].
    iFrame "Hf". iModIntro. iDestruct "Fun" as (d) "(% & ⧖ & Own)". iExists d.
    rewrite Hf. iFrame "⧖". iSplit; [done|]. by iDestruct ("InOwn" with "Own") as "[$ _]".
  Qed.

  Lemma fn_ptr_subtype {ℭ ℭ'} (fty: type (exec_funₛ ℭ)) (fty': type (exec_funₛ ℭ'))
      (f: exec_funₛ ℭ →ₛ exec_funₛ ℭ') E L :
    (∀x, (f ~~$ₛ x).1 = x.1) →
    subtype E L fty fty' f → subtype E L (fn_ptr_ty fty) (fn_ptr_ty fty') (at_thin_ptr_mapₛ f).
  Proof. apply fn_ptr_subtype_gen. by intros [??]. Qed.

  Lemma fn_ptr_eqtype {ℭ ℭ'} (fty: type (exec_funₛ ℭ)) (fty': type (exec_funₛ ℭ'))
      (f: exec_funₛ ℭ →ₛ exec_funₛ ℭ') (g: exec_funₛ ℭ' →ₛ exec_funₛ ℭ) E L :
    (∀x, (f ~~$ₛ x).1 = x.1) → (∀x, (g ~~$ₛ x).1 = x.1) →
    eqtype E L fty fty' f g →
    eqtype E L (fn_ptr_ty fty) (fn_ptr_ty fty') (at_thin_ptr_mapₛ f) (at_thin_ptr_mapₛ g).
  Proof. move=> ?? [??]. split; by apply fn_ptr_subtype. Qed.

  Lemma fn_ptr_subtype_id {ℭ} (fty fty': type (exec_funₛ ℭ)) E L :
    subtype E L fty fty' idₛ → subtype E L (fn_ptr_ty fty) (fn_ptr_ty fty') idₛ.
  Proof. apply fn_ptr_subtype_gen; by intros [??]. Qed.

  Lemma fn_ptr_eqtype_id {ℭ} (fty fty': type (exec_funₛ ℭ)) E L :
    eqtype E L fty fty' idₛ idₛ → eqtype E L (fn_ptr_ty fty) (fn_ptr_ty fty') idₛ idₛ.
  Proof. move=> [??]. split; by apply fn_ptr_subtype_id. Qed.

  (** [tctx_subtype_val] at [fn_ptr_subtype]. *)
  Lemma tctx_fn_ptr_subtype {ℭ ℭ' 𝔄l} (fty: type (exec_funₛ ℭ)) (fty': type (exec_funₛ ℭ'))
      (f: exec_funₛ ℭ →ₛ exec_funₛ ℭ') (T: tctx 𝔄l) p E L :
    (∀x, (f ~~$ₛ x).1 = x.1) → subtype E L fty fty' f →
    tctx_incl E L (p ◁ᵥ fn_ptr_ty fty +:: T) (p ◁ᵥ fn_ptr_ty fty' +:: T)
      (λ post '(a -:: al), post (at_thin_ptr_mapₛ f ~~$ₛ a -:: al)).
  Proof.
    move=> ??. apply tctx_subtype_val; [by apply fn_ptr_subtype|by rewrite -!ty_mty_eq|].
    intros _ [??]. by rewrite -!ty_fval_eq.
  Qed.
End fn_ptr_subtype.
