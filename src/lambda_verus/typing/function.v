Import EqNotations.
From lrust.typing Require Export type.
From lrust.typing Require Import programs cont value_ctx.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

(** * Function types on MiniRust values

[fn u fp spec] is the function type: the arguments and the result of a function are
MiniRust values ([w ◁ᵥ ty], [typing/value_ctx.v]) of the types of [fp]. A box of bytes is passed
as a value of type [own_ty n ty]; a shared reference as a value of type [&shr{κ} ty]
(the root of a shared place, [typing/place_pshr.v]); a unique borrow as a value of type
[&uniq{κ} ty]. The function value itself is a closure ([RecV]) typed by the
function value element [f ◁ᶠ fn fp spec] ([typing/type_context.v]): closures have no
MiniRust value (a pointer to a function is [fn_ptr_ty], [typing/fn_ptr.v]). The
specification is a predicate transformer on the values of the arguments and
the result ([fn_spec]), not on boxes of them.

Unwinding ([design_docs/unwinding.md]): a function takes a return and an unwind
continuation ([fnrec:]); the unwind continuation has no argument. The flag [u] (may unwind)
says whether the body may jump to the unwind continuation ([fn_cctx]); the specification
has a postcondition for each path ([fn_spec]).

Rules: [type_call] ([call: p ql → k ⇝ ku], [u = false]), [type_call_unwind]
([u = true], [ku] in the continuation context), [type_letcall], [type_fnrec], [type_fn]. *)

Implicit Type (𝔄 𝔅: syn_type) (𝔄l 𝔅l: syn_typel).

Fixpoint subst_plv {𝔄l} (bl: plistc binder 𝔄l) (vl: plistc val 𝔄l) (e: expr) : expr :=
  match 𝔄l, bl, vl with
  | [], _, _ => e
  | _::_, b -:: bl', v -:: vl' => subst' b v (subst_plv bl' vl' e)
  end.

Global Instance do_subst_plv {𝔄l} (bl vl: plistc _ 𝔄l) e :
  DoSubstL bl (map of_val vl) e (subst_plv bl vl e).
Proof.
  rewrite /DoSubstL. induction 𝔄l, bl, vl; [done|]=>/=. by rewrite IH𝔄l.
Qed.

Section fn_params.
  Context `{!typeG Σ} {𝔄l: syn_typel} {𝔅: syn_type}.

  (** [fp_live]: [None] gives the body the implied bounds of the argument and result types
      ([tyl_E], [tyl_outlives_E], [ty_E], [ty_outlives_E]); [Some κs] gives it only
      [ϝ ⊑ κ] for [κ ∈ κs], and the other lifetimes of the types may be dead at the call
      (they dangle). *)
  Record fn_params :=
    FPg {
      fp_E_ex: lft → elctx;
      fp_ityl: typel 𝔄l;
      fp_oty: type 𝔅;
      fp_atomic_state: invctx_atomic_state;
      fp_live: option (list lft)
    }.

  Definition fn_params_dist n fp fp' : Prop :=
    (∀ϝ, fp.(fp_E_ex) ϝ = fp'.(fp_E_ex) ϝ) ∧ fp.(fp_live) = fp'.(fp_live) ∧
    fp.(fp_ityl) ≡{n}≡ fp'.(fp_ityl) ∧ fp.(fp_oty) ≡{n}≡ fp'.(fp_oty).

  Definition fp_E (fp: fn_params) ϝ : elctx :=
    fp.(fp_E_ex) ϝ ++
    match fp.(fp_live) with
    | None => tyl_E fp.(fp_ityl) ++ tyl_outlives_E fp.(fp_ityl) ϝ ++
              fp.(fp_oty).(ty_E) ++ ty_outlives_E fp.(fp_oty) ϝ
    | Some κs => (λ κ, ϝ ⊑ₑ κ) <$> κs
    end.

  Global Instance fp_E_ne n : Proper (fn_params_dist n ==> (=) ==> (=)) fp_E.
  Proof.
    rewrite /fp_E. move=> ?? Eq ??->. move: Eq=> [->[->[Eqi Eqo]]].
    f_equiv. case_match; [done|]. do 2 (f_equiv; [by rewrite Eqi|]). by rewrite Eqo.
  Qed.

  (** The continuations of a function body. Its final postcondition is on [option] of the
      result: [Some b] for a return with [b], [None] for unwinding. *)
  Definition tr_ret {𝔄} : predl_trans' [𝔄] (optionₛ 𝔄) :=
    λ post '-[a], λ mask π, post (Some a) mask π.
  Definition tr_unwind {𝔄} : predl_trans' [] (optionₛ 𝔄) :=
    λ post _, λ mask π, post None mask π.
End fn_params.

Arguments fn_params {_ _} _ _.

(** [FP E ityl oty st]: a function with the implied bounds; [FPlive E κs ityl oty st]: a
    function where only the lifetimes [κs] are live. *)
Notation FP E ityl oty st := (FPg E ityl oty st None).
Notation FPlive E κs ityl oty st := (FPg E ityl oty st (Some κs)).

Global Instance elctx_empty : Empty (lft → elctx) := λ _, [].

(** A specification: for the value [c] of the function, the postcondition of the return
    path (on the result) and the postcondition of the unwind path (no value) give a
    precondition on the arguments. *)
Notation fn_spec 𝔄l 𝔅 ℭ := ((~~ℭ) → pred' (~~𝔅) → (Mask → proph_asn → Prop) → predl 𝔄l).

(** The specification as a predicate transformer on the final postcondition of the body. *)
Definition fn_spec_opt {𝔄l 𝔅} (spec: pred' (~~𝔅) → (Mask → proph_asn → Prop) → predl 𝔄l)
  : predl_trans' 𝔄l (optionₛ 𝔅) :=
  λ post, spec (λ b, post (Some b)) (post None).

(** The continuation context of a function body: the return continuation [k], and the
    unwind continuation [ku] if the function may unwind. *)
Definition fn_cctx `{!typeG Σ} {𝔅} (u: bool) (ϝ: lft) (I: invctx) (oty: type 𝔅) (k ku: val)
  : cctx (optionₛ 𝔅) :=
  k ◁cont{[ϝ ⊑ₗ []], I, λ v: vec val 1, +[vhd v ◁ᵥ oty] } tr_ret ::
  if u then (ku ◁cont{[ϝ ⊑ₗ []], I, (λ _: vec val 0, +[])} tr_unwind) :: nil else [].

Section fn_cctx.
  Context `{!typeG Σ} {𝔅: syn_type}.

  Lemma fn_cctx_ret u ϝ I (oty: type 𝔅) k ku :
    k ◁cont{[ϝ ⊑ₗ []], I, λ v: vec val 1, +[vhd v ◁ᵥ oty] } tr_ret ∈ fn_cctx u ϝ I oty k ku.
  Proof. apply elem_of_list_here. Qed.

  Lemma fn_cctx_unwind ϝ I (oty: type 𝔅) k ku :
    ku ◁cont{[ϝ ⊑ₗ []], I, (λ _: vec val 0, +[])} tr_unwind ∈ fn_cctx true ϝ I oty k ku.
  Proof. apply elem_of_list_further, elem_of_list_here. Qed.
End fn_cctx.

Section fn.
  Context `{!typeG Σ} {A: Type} {𝔄l 𝔅}.

  Program Definition fn {ℭ} (u: bool) (fp: A → fn_params 𝔄l 𝔅) (spec: fn_spec 𝔄l 𝔅 ℭ)
    : type (exec_funₛ ℭ) :=
    {|
      pt_gho (x: ~~ (exec_funₛ ℭ)) tid := tc_opaque
        (∃fb kb kub (bl: plistc _ _) e H, ⌜fst x = @RecV fb (kb :: kub :: bl) e H⌝ ∗
              ▷ □ ∀y ϝ k ku (wl: plistc _ _),
                typed_body (fp_E (fp y) ϝ) [ϝ ⊑ₗ []] (InvCtx [] ϝ (fp_atomic_state (fp y)))
                  (fn_cctx u ϝ (InvCtx [] ϝ (fp_atomic_state (fp y))) (fp y).(fp_oty) k ku)
                  (hzip_with (λ _ ty (w: val), w ◁ᵥ ty) (fp y).(fp_ityl) wl)
                  (subst' fb (RecV fb (kb :: kub :: bl) e) $ subst' kb k $ subst' kub ku $
                    subst_plv bl wl e)
                  (fn_spec_opt (spec (snd x)))
        );
    |}%I.
  Next Obligation. rewrite /tc_opaque. apply _. Qed.
  Next Obligation. done. Qed.
  Next Obligation. done. Qed.
  Next Obligation. done. Qed.
  Next Obligation. solve_pt_check_triv. Qed.
End fn.

(** [fn< p >( E; ity, .. ) → oty]: a function that does not unwind; [fn↯< p >(..) → oty]:
    a function that may unwind. *)
Notation "fn< p > ( E ; ity , .. , ity' ) → oty" :=
  (fn false (λ p, FP E%EL (ity%T +:: .. (+[ity'%T]) ..) oty%T AtomicClosed))
  (at level 99, p pattern, oty at level 200, format
    "fn< p > ( E ;  ity ,  .. ,  ity' )  →  oty") : lrust_type_scope.
Notation "fn< p > ( E ) → oty" := (fn false (λ p, FP E%EL +[] oty%T AtomicClosed))
  (at level 99, p pattern, oty at level 200, format
    "fn< p > ( E )  →  oty") : lrust_type_scope.
Notation "fn( E ; ity , .. , ity' ) → oty" :=
  (fn false (λ _: (), FP E%EL (ity%T +:: .. (+[ity'%T]) ..) oty%T AtomicClosed))
  (at level 99, oty at level 200, format
    "fn( E ;  ity ,  .. ,  ity' )  →  oty") : lrust_type_scope.
Notation "fn( E ) → oty" := (fn false (λ _: (), FP E%EL +[] oty%T AtomicClosed))
  (at level 99, oty at level 200, format "fn( E )  →  oty") : lrust_type_scope.
Notation "fn↯< p > ( E ; ity , .. , ity' ) → oty" :=
  (fn true (λ p, FP E%EL (ity%T +:: .. (+[ity'%T]) ..) oty%T AtomicClosed))
  (at level 99, p pattern, oty at level 200, format
    "fn↯< p > ( E ;  ity ,  .. ,  ity' )  →  oty") : lrust_type_scope.
Notation "fn↯( E ; ity , .. , ity' ) → oty" :=
  (fn true (λ _: (), FP E%EL (ity%T +:: .. (+[ity'%T]) ..) oty%T AtomicClosed))
  (at level 99, oty at level 200, format
    "fn↯( E ;  ity ,  .. ,  ity' )  →  oty") : lrust_type_scope.

(** [fn< p >(live κs; E; ity, ..) → oty]: a function where only the lifetimes [κs] are live
    ([FPlive]); the other lifetimes of the argument and result types may be dead at the call. *)
Notation "fn< p > ( 'live' κs ; E ; ity , .. , ity' ) → oty" :=
  (fn false (λ p, FPlive E%EL κs (ity%T +:: .. (+[ity'%T]) ..) oty%T AtomicClosed))
  (at level 99, p pattern, oty at level 200, format
    "fn< p > ( 'live'  κs ;  E ;  ity ,  .. ,  ity' )  →  oty") : lrust_type_scope.
Notation "fn< p > ( 'live' κs ; E ) → oty" :=
  (fn false (λ p, FPlive E%EL κs +[] oty%T AtomicClosed))
  (at level 99, p pattern, oty at level 200, format
    "fn< p > ( 'live'  κs ;  E )  →  oty") : lrust_type_scope.
Notation "fn↯< p > ( 'live' κs ; E ; ity , .. , ity' ) → oty" :=
  (fn true (λ p, FPlive E%EL κs (ity%T +:: .. (+[ity'%T]) ..) oty%T AtomicClosed))
  (at level 99, p pattern, oty at level 200, format
    "fn↯< p > ( 'live'  κs ;  E ;  ity ,  .. ,  ity' )  →  oty") : lrust_type_scope.

Section typing.
  Context `{!typeG Σ}.

  Global Instance fn_send {A 𝔄l 𝔅 ℭ} u (fp: A → fn_params 𝔄l 𝔅) (spec: fn_spec 𝔄l 𝔅 ℭ) :
    Send (fn u fp spec).
  Proof. done. Qed.

  Global Instance fn_sync {A 𝔄l 𝔅 ℭ} u (fp: A → fn_params 𝔄l 𝔅) (spec: fn_spec 𝔄l 𝔅 ℭ) :
    Sync (fn u fp spec).
  Proof. apply sync_st. iIntros; iSplit; iIntros "?"; done. Qed.

  Lemma fn_resolve {A 𝔄l 𝔅 ℭ} u (fp: A → fn_params 𝔄l 𝔅) (spec: fn_spec 𝔄l 𝔅 ℭ) E L :
    resolve E L (fn u fp spec) (const (const True)).
  Proof. apply resolve_just. Qed.

  Local Lemma wp_app_hasty_val {𝔄l} vl r (f: val) (pl: plistc _ 𝔄l) (tyl: typel 𝔄l) vπl tid
      (Φ: val → iProp Σ) :
    tctx_interp tid (hzip_with (λ _ ty q, q ◁ᵥ ty) tyl pl) vπl -∗
    (∀wl: plistc _ _,
      tctx_interp tid (hzip_with (λ _ ty (w: val), w ◁ᵥ ty) tyl wl) vπl -∗
      WP f (of_val r :: map of_val (vl ++ wl))%V {{ Φ }}) -∗
    WP f (of_val r :: map of_val vl ++ pl) {{ Φ }}.
  Proof.
    move: tyl pl vπl vl. elim=> [|???? IH].
    { iIntros "* _ Wp". iSpecialize ("Wp" $! -[] with "[//]"). by rewrite !right_id. }
    iIntros ([p pl'][??]vl) "/= [p pl'] ToWp".
    have ->: App f (of_val r :: map of_val vl ++ p :: pl') =
      fill_item (AppRCtx f (r :: vl) pl') p by done.
    iDestruct "p" as (w Hw) "p".
    iApply wp_bind. iApply (wp_wand with "[]"); [by iApply wp_eval_path|].
    iIntros (? ->).
    have ->: fill_item (AppRCtx f (r :: vl) pl') w =
      App f (of_val r :: map of_val (vl ++ [w]) ++ pl') by rewrite map_app -assoc.
    iApply (IH with "pl'"). iIntros (?) "pl'". rewrite -assoc.
    iApply ("ToWp" $! (_-::_)). iFrame "pl'". iExists w. iFrame "p".
    by rewrite eval_path_of_val.
  Qed.

  Local Lemma invctx_interp_call Il ϝ' 𝛼 tid mask ϝ iκs :
      ϝ ⊑ ϝ' -∗
      ϝ ⊑ lft_intersect_list (fmap invctx_elt_unwrap Il) -∗
      invctx_interp tid mask iκs (InvCtx Il ϝ' 𝛼) -∗ ∃ iκs',
      invctx_interp tid mask iκs' (InvCtx [] ϝ 𝛼) ∗
          (∀ mask', invctx_interp tid mask' iκs' (InvCtx [] ϝ 𝛼) -∗
            invctx_interp tid mask' iκs (InvCtx Il ϝ' 𝛼)).
  Proof.
      unfold invctx_interp, invctx_interp_core.
      iIntros "#Incl1 #InclList".
      iDestruct 1 as "[#GC I]".
      iDestruct "I" as (na_mask at_mask) "[#masks [[cna_lifetimes #Incl] [cna_own ato]]]".
      iExists (fmap invctx_elt_unwrap Il ++ iκs).
      iSplitL.
       - iFrame "GC". iExists na_mask, at_mask. iFrame "masks cna_own ato".
         unfold invctx_to_multiset. simpl. rewrite gmultiset_disj_union_left_id.
         rewrite list_to_set_disj_app. iFrame "cna_lifetimes".
         rewrite lft_intersect_list_app.
         iApply llftl_incl_glb; first by done.
         iApply (guards_transitive with "Incl1 Incl").
       - iDestruct 1 as "[_ I]".
         iDestruct "I" as (na_mask' at_mask') "[#masks' [[cna_lifetimes #Incl'] [cna_own ato]]]".
         iFrame. iFrame "#".
         unfold invctx_to_multiset. simpl. rewrite gmultiset_disj_union_left_id.
         rewrite list_to_set_disj_app. iFrame "cna_lifetimes".
  Qed.

  (** The semantic core of a call: [k] and [ku] are the return and the unwind continuations of
      the caller; the latter is only used if the callee may unwind ([u]). *)
  Lemma type_call_iris' {A 𝔄l 𝔅 ℭ} u L κl x (fp: A → fn_params 𝔄l 𝔅) (spec: fn_spec 𝔄l 𝔅 ℭ)
      p ql ql' (k ku: expr) E xl efun tid
        (post: ~~ 𝔅 → (Mask → (proph_asn → Prop))) (post_u: Mask → proph_asn → Prop)
        (mask: Mask) Il ϝ' iκs G :
    AsVal k → AsVal ku → IntoPlistc ql ql' → Timeless G →
    lctx_ictx_alive E L (InvCtx Il ϝ' (fp_atomic_state (fp x))) →
    (∀ϝ, elctx_sat (map (λ κ, ϝ ⊑ₑ κ) κl ++ E) L (fp_E (fp x) ϝ)) →
    llft_ctx -∗ lcnt_ctx -∗ time_ctx -∗ proph_ctx -∗ uniq_ctx -∗ elctx_interp E -∗
    (G &&{↑NllftG}&&> llctx_interp L) -∗
    (G &&{↑NllftG}&&> @[lft_intersect_list κl]) -∗ G -∗
    invctx_interp tid mask iκs (InvCtx Il ϝ' (fp_atomic_state (fp x))) -∗
    tctx_elt_interp tid (p ◁ᶠ fn u fp spec) efun -∗
    tctx_interp tid (hzip_with (λ _ ty q, q ◁ᵥ ty) (fp x).(fp_ityl) ql') xl -∗
    ⟨π, (spec efun.2) post post_u xl mask π⟩ -∗
    ((∀(ret: val) (mask': Mask) w, G -∗
      invctx_interp tid mask' iκs (InvCtx Il ϝ' (fp_atomic_state (fp x))) -∗
      tctx_elt_interp tid (ret ◁ᵥ (fp x).(fp_oty)) w -∗ ⟨π, post w mask' π⟩ -∗
      WP k [of_val ret] {{ _, cont_postcondition }}) ∧
     (if u then ∀(mask': Mask), G -∗
      invctx_interp tid mask' iκs (InvCtx Il ϝ' (fp_atomic_state (fp x))) -∗
      ⟨π, post_u mask' π⟩ -∗ WP ku [] {{ _, cont_postcondition }} else True)) -∗
    WP (call: p ql → k ⇝ ku) {{ _, cont_postcondition }}.
  Proof.
    move=> [k' <-] [ku' <-] -> TimelessG IctxAlv ToEfp.
    iIntros "#LFT #LCNT TIME PROPH UNIQ E #GguardsL #Gguardsκl G ii p ql Obs k".
    iMod (llftl_begin' with "LFT") as (ϝ) "[ϝ %ϝnonempty]"; [done|].
    iMod (open_count_deposit (ϝ, []) with "LCNT [ϝ]") as "ϝ"; [solve_ndisj| |].
    { iExists ϝ. iFrame "ϝ". iPureIntro. split; [by rewrite /= left_id|done]. }
    iApply fupd_wp.
    leaf_open "GguardsL" with "G" as "[L back]"; first by solve_ndisj.
    iDestruct (ToEfp ϝ with "L") as "#EfpPre".
    iDestruct (lctx_ictx_alive_L_guards_ϝ _ _ _ _ _ IctxAlv with "LCNT L E") as "#Lguardsϝ'".
    iDestruct (lctx_ictx_alive_L_guards_list _ _ _ _ _ IctxAlv with "LCNT L E") as "#LguardsIl".
    iMod ("back" with "L") as "G".
    iMod (llftl_borrow_shared _ ϝ with "G") as "[fGuardsG' ToG]"; first by solve_ndisj.
    iDestruct (guards_remove_later_rhs with "fGuardsG'") as "#fGuardsG". iClear "fGuardsG'".
    iDestruct (guards_transitive with "fGuardsG Gguardsκl") as "Borκl".
    iDestruct (guards_transitive with "fGuardsG GguardsL") as "fGuardsL".
    iDestruct ("EfpPre" with "[$E]") as "#Efp".
    { clear ToEfp. iClear "EfpPre". iClear "Gguardsκl". iInduction κl as [|κ κl] "IH"; [done|]=>/=.
      iSplit. { iApply (llftl_incl_trans with "Borκl []"). iApply llftl_intersect_incl_l. }
      iApply "IH". iModIntro. iApply llftl_incl_trans; [done|].
      iApply llftl_intersect_incl_r. }
    iModIntro. wp_apply (wp_fun with "p"). iIntros (d) "% _".
    iDestruct 1 as (fb kb kub bl e Hclosed) "[%Hrec #e]".
    have ->: (λ: ["_r"], Skip;; k' ["_r"])%E = (λ: ["_r"], Skip;; k' ["_r"])%V by unlock.
    have ->: (λ: [], Skip;; ku' [])%E = (λ: [], Skip;; ku' [])%V by unlock.
    iApply (wp_app_hasty_val [_] with "ql")=>/=. iIntros (wl) "ityl".
    rewrite Hrec. wp_rec.
    iDestruct (invctx_interp_call Il ϝ' _ tid mask ϝ iκs with "[] [] ii") as (iκs') "[ii iiback]".
      { iApply (guards_transitive with "fGuardsL Lguardsϝ'"). }
      { iApply (guards_transitive with "fGuardsL LguardsIl"). }
    iApply ("e" $! x ϝ _ _ wl tid xl mask
      (λ ob: option (~~𝔅), match ob with Some b => post b | None => post_u end)
      with "LFT LCNT TIME PROPH UNIQ Efp [ϝ] ii [ToG k iiback] ityl [Obs]").
    { iSplitL; [|done]. iFrame "ϝ". iPureIntro. exists ϝ. by rewrite /= left_id. }
    rewrite /fn_cctx cctx_interp_cons. iSplit.
    - iDestruct "k" as "[k _]".
      iIntros (v' [b []] mask'). inv_vec v'=> v'.
      iIntros "[[_ ϝ] _] Invctx [oty ?] Obs". wp_rec. wp_bind Skip.
      iMod (open_count_withdraw with "LCNT ϝ") as ">R"; [solve_ndisj|].
      iDestruct "R" as (κ0) "(%Eq & ϝ & _)". rewrite /= left_id in Eq. subst κ0.
      iDestruct (llftl_end' with "LFT ϝ") as "†ϝ"; first by trivial.
      iApply (wp_mask_mono _ (↑Nllft)); [done|].
      iApply (wp_step_fupd with "†ϝ"); [set_solver|]. wp_seq. iIntros "†ϝ !>".
      wp_seq. iMod ("ToG" with "†ϝ") as "> G".
      iDestruct ("iiback" with "Invctx") as "Invctx".
      iApply ("k" with "G Invctx oty Obs").
    - destruct u; last by rewrite cctx_interp_nil.
      rewrite cctx_interp_singleton. iDestruct "k" as "[_ ku]".
      iIntros (v' [] mask'). inv_vec v'.
      iIntros "[[_ ϝ] _] Invctx _ Obs". wp_rec. wp_bind Skip.
      iMod (open_count_withdraw with "LCNT ϝ") as ">R"; [solve_ndisj|].
      iDestruct "R" as (κ0) "(%Eq & ϝ & _)". rewrite /= left_id in Eq. subst κ0.
      iDestruct (llftl_end' with "LFT ϝ") as "†ϝ"; first by trivial.
      iApply (wp_mask_mono _ (↑Nllft)); [done|].
      iApply (wp_step_fupd with "†ϝ"); [set_solver|]. wp_seq. iIntros "†ϝ !>".
      wp_seq. iMod ("ToG" with "†ϝ") as "> G".
      iDestruct ("iiback" with "Invctx") as "Invctx".
      iApply ("ku" with "G Invctx Obs").
    - iApply (proph_obs_impl with "Obs")=> π. by rewrite /fn_spec_opt.
  Qed.

  (** A call of a function that does not unwind, from a thread with an empty lifetime
      context and no open invariants (as in a new thread, see [typing/spawn.v]). *)
  Lemma type_call_iris {A 𝔄l 𝔅 ℭ} x xl κl post (mask: Mask) (fp: A → fn_params 𝔄l 𝔅)
      (spec: fn_spec 𝔄l 𝔅 ℭ) p ql ql' (k ku: expr) E efun tid G :
    AsVal k → AsVal ku → IntoPlistc ql ql' → Timeless G →
    (∀ϝ, elctx_sat (map (λ κ, ϝ ⊑ₑ κ) κl ++ E) [] (fp_E (fp x) ϝ)) →
    llft_ctx -∗ lcnt_ctx -∗ time_ctx -∗ proph_ctx -∗ uniq_ctx -∗ elctx_interp E -∗
    (G &&{↑NllftG}&&> @[lft_intersect_list κl]) -∗ G -∗
    invctx_interp tid mask [] (InvCtx [] static (fp_atomic_state (fp x))) -∗
    tctx_elt_interp tid (p ◁ᶠ fn false fp spec) efun -∗
    tctx_interp tid (hzip_with (λ _ ty q, q ◁ᵥ ty) (fp x).(fp_ityl) ql') xl -∗
    ⟨π, (spec efun.2) post (λ _ _, False%type) xl mask π⟩ -∗
    (∀(ret: val) (mask': Mask) w, G -∗
      invctx_interp tid mask' [] (InvCtx [] static (fp_atomic_state (fp x))) -∗
      tctx_elt_interp tid (ret ◁ᵥ (fp x).(fp_oty)) w -∗ ⟨π, post w mask' π⟩ -∗
      WP k [of_val ret] {{ _, cont_postcondition }}) -∗
    WP (call: p ql → k ⇝ ku) {{ _, cont_postcondition }}.
  Proof.
    iIntros (?????) "LFT LCNT TIME PROPH UNIQ E #Guardsκl G Invctx p ql Obs k".
    iApply (type_call_iris' false [] with "LFT LCNT TIME PROPH UNIQ E [] Guardsκl G Invctx p ql Obs").
      - split.
        + unfold lctx_lft_alive. iIntros "_ _ _". setoid_rewrite static_alive_true.
          iApply guards_true.
        + intros κ Hnotin. simpl in Hnotin. rewrite elem_of_nil in Hnotin. contradiction.
      - done.
      - iApply guards_true.
      - iSplit; [|done]. iIntros (???) "G I ret Obs". iApply ("k" with "G I ret Obs").
  Qed.

  (** A call of a function that does not unwind ([fn false]): the unwind continuation [ku] is
      arbitrary (a dummy for [call: p ql → k]); the unwind postcondition is [False]. *)
  Lemma type_call {A 𝔄l 𝔅 ℭl 𝔇l 𝔈l 𝔉 ℭ} x (fp: A → fn_params 𝔄l 𝔅) (spec: fn_spec 𝔄l 𝔅 ℭ)
      p ql ql' (k: val) (ku: expr) trx trk tri E L (C: cctx 𝔉) Il ϝ' (T: tctx ℭl)
      (T': tctx 𝔇l) (Tk: vec val 1 → tctx 𝔈l) :
    AsVal ku → IntoPlistc ql ql' → Forall (lctx_lft_alive E L) L.*1.*1 →
    lctx_ictx_alive E L (InvCtx Il ϝ' (fp_atomic_state (fp x))) →
    tctx_extract_ctx E L (p ◁ᶠ fn false fp spec +::
      hzip_with (λ _ ty q, q ◁ᵥ ty) (fp x).(fp_ityl) ql') T T' trx →
    (∀ϝ, elctx_sat (map (λ κ, ϝ ⊑ₑ κ) L.*1.*1 ++ E) L (fp_E (fp x) ϝ)) →
    k ◁cont{L, (InvCtx Il ϝ' (fp_atomic_state (fp x))), Tk} trk ∈ C →
    (∀ret: val, tctx_incl E L (ret ◁ᵥ (fp x).(fp_oty) +:: T') (Tk [#ret]) tri) →
    ⊢ typed_body E L (InvCtx Il ϝ' (fp_atomic_state (fp x))) C T (call: p ql → k ⇝ ku) (trx ∘
      (λ post '(trp -:: adl), λ mask π,
      let '(al, dl) := psep adl in
        (spec trp.2) (λ (b: ~~ 𝔅) mask π, tri (trk post) (b -:: dl) mask π) (λ _ _, False%type)
          al mask π)).
  Proof.
    move=> ?? Alv ???? InTk. iApply typed_body_tctx_incl; [done|].
    iIntros (?[? adπl]mask post iκs). move: (papp_ex adπl)=> [aπl[dπl->]].
    iIntros "#LFT #LCNT TIME #PROPH #UNIQ #E L I C /=(p & ql & T') Obs".
    iDestruct (lctx_lft_alive_tok_list with "LCNT L E") as "#Alv"; [done|].
    iApply (type_call_iris' false with "LFT LCNT TIME PROPH UNIQ E [] Alv L I p ql [Obs]");
      [done|done|..].
    { iApply guards_refl. }
    { iApply proph_obs_eq; [|done]=>/= ?. by rewrite papp_sepl papp_sepr. }
    iSplit; [|done].
    iIntros (ret mask' ?) "L I ret Obs".
    iMod (proj2 (InTk _) _ _ (_-::_) with "LFT LCNT PROPH UNIQ E [] L [$ret $T'] Obs")
      as (?) "(L & Tk & Obs)". { iApply guards_refl. }
    have ->: [ret: expr] = map of_val ([#ret]) by done.
    iApply ("C" with "[%//] L I Tk Obs").
  Qed.

  (** A call of a function that may unwind ([fn true]): the caller provides an unwind
      continuation [ku], without arguments, whose context is the caller's context minus the
      function and the arguments. *)
  Lemma type_call_unwind {A 𝔄l 𝔅 ℭl 𝔇l 𝔈l 𝔊l 𝔉 ℭ} x (fp: A → fn_params 𝔄l 𝔅)
      (spec: fn_spec 𝔄l 𝔅 ℭ) p ql ql' (k ku: val) trx trk tri trku triu E L (C: cctx 𝔉)
      Il ϝ' (T: tctx ℭl) (T': tctx 𝔇l) (Tk: vec val 1 → tctx 𝔈l) (Tku: vec val 0 → tctx 𝔊l) :
    IntoPlistc ql ql' → Forall (lctx_lft_alive E L) L.*1.*1 →
    lctx_ictx_alive E L (InvCtx Il ϝ' (fp_atomic_state (fp x))) →
    tctx_extract_ctx E L (p ◁ᶠ fn true fp spec +::
      hzip_with (λ _ ty q, q ◁ᵥ ty) (fp x).(fp_ityl) ql') T T' trx →
    (∀ϝ, elctx_sat (map (λ κ, ϝ ⊑ₑ κ) L.*1.*1 ++ E) L (fp_E (fp x) ϝ)) →
    k ◁cont{L, (InvCtx Il ϝ' (fp_atomic_state (fp x))), Tk} trk ∈ C →
    (∀ret: val, tctx_incl E L (ret ◁ᵥ (fp x).(fp_oty) +:: T') (Tk [#ret]) tri) →
    ku ◁cont{L, (InvCtx Il ϝ' (fp_atomic_state (fp x))), Tku} trku ∈ C →
    tctx_incl E L T' (Tku [#]) triu →
    ⊢ typed_body E L (InvCtx Il ϝ' (fp_atomic_state (fp x))) C T (call: p ql → k ⇝ ku) (trx ∘
      (λ post '(trp -:: adl), λ mask π,
      let '(al, dl) := psep adl in
        (spec trp.2) (λ (b: ~~ 𝔅) mask π, tri (trk post) (b -:: dl) mask π)
          (λ mask π, triu (trku post) dl mask π) al mask π)).
  Proof.
    move=> ? Alv ??? InK InTk InKu InTku. iApply typed_body_tctx_incl; [done|].
    iIntros (?[? adπl]mask post iκs). move: (papp_ex adπl)=> [aπl[dπl->]].
    iIntros "#LFT #LCNT TIME #PROPH #UNIQ #E L I C /=(p & ql & T') Obs".
    iDestruct (lctx_lft_alive_tok_list with "LCNT L E") as "#Alv"; [done|].
    iApply (type_call_iris' true with "LFT LCNT TIME PROPH UNIQ E [] Alv L I p ql [Obs]");
      [done|done|..].
    { iApply guards_refl. }
    { iApply proph_obs_eq; [|done]=>/= ?. by rewrite papp_sepl papp_sepr. }
    iSplit.
    - iIntros (ret mask' ?) "L I ret Obs".
      iMod (proj2 (InTk _) _ _ (_-::_) with "LFT LCNT PROPH UNIQ E [] L [$ret $T'] Obs")
        as (?) "(L & Tk & Obs)". { iApply guards_refl. }
      have ->: [ret: expr] = map of_val ([#ret]) by done.
      iApply ("C" $! _ InK with "L I Tk Obs").
    - iIntros (mask') "L I Obs".
      iMod (proj2 InTku _ _ _ with "LFT LCNT PROPH UNIQ E [] L T' Obs")
        as (?) "(L & Tku & Obs)". { iApply guards_refl. }
      have ->: ([]: list expr) = map of_val ([#]: vec val 0) by done.
      iApply ("C" $! _ InKu with "L I Tku Obs").
  Qed.

  (** A call of a function that does not unwind, with the return continuation in place. *)
  Lemma type_letcall {A 𝔄l 𝔅 ℭ ℭl 𝔇l 𝔈} x (fp: A → fn_params 𝔄l 𝔅) (spec: fn_spec 𝔄l 𝔅 ℭ)
      p ql ql' Il ϝ' (T: tctx ℭl) (T': tctx 𝔇l) b e trx tr E L (C: cctx 𝔈)
      `{!IntoPlistc ql ql', !Closed (b :b: []) e, !Closed [] p} :
    TCForall (Closed []) ql → Forall (lctx_lft_alive E L) L.*1.*1 →
    lctx_ictx_alive E L (InvCtx Il ϝ' (fp_atomic_state (fp x))) →
    tctx_extract_ctx E L (p ◁ᶠ fn false fp spec +::
      hzip_with (λ _ ty q, q ◁ᵥ ty) (fp x).(fp_ityl) ql') T T' trx →
    (∀ϝ, elctx_sat (map (λ κ, ϝ ⊑ₑ κ) L.*1.*1 ++ E) L (fp_E (fp x) ϝ)) →
    (∀ret: val, typed_body E L (InvCtx Il ϝ' (fp_atomic_state (fp x))) C
      (ret ◁ᵥ (fp x).(fp_oty) +:: T') (subst' b ret e) tr) -∗
    typed_body E L (InvCtx Il ϝ' (fp_atomic_state (fp x))) C T (letcall: b := p ql in e)
      (trx ∘ (λ post '(trp -:: adl) mask π,
        let '(al, dl) := psep adl in
          (spec trp.2) (λ b mask π, tr post (b -:: dl) mask π) (λ _ _, False%type) al mask π)).
  Proof.
    move=> Clql ????. iIntros "e". iApply type_cont_norec.
    - eapply is_closed_weaken; [done|]. set_solver+.
    - rewrite /Closed /= !andb_True. split.
      + by eapply is_closed_weaken, list_subseteq_nil.
      + eapply Is_true_eq_left, forallb_forall, List.Forall_forall, Forall_impl;
        [by apply TCForall_Forall|]=> ??.
        eapply Is_true_eq_true, is_closed_weaken=>//. set_solver+.
    - iIntros (k).
      have ->: subst' "_k" k (call: p ql → "_k")%E = subst "_k" k p $
        (λ: ["_r"], Skip;; k ["_r"])%E :: (λ: [], Skip;; (λ: [], #☠) [])%E ::
          map (subst "_k" k) ql by done.
      rewrite is_closed_nil_subst; [|done].
      have ->: map (subst "_k" k) ql = ql.
      { clear -Clql. elim Clql; [done|]=>/= ????->. by rewrite is_closed_nil_subst. }
      iApply typed_body_proper; last first.
      { iApply type_call=>//; [constructor|]=> v.
        have {1}->: v = vhd [#v] by done. move: [#v]=> ?. apply tctx_incl_refl. }
      done.
    - iIntros (? ret). inv_vec ret=> ret. rewrite /subst_v /=.
      rewrite (is_closed_subst []); [| |set_solver+]; last first.
      { apply subst'_is_closed; [|done]. apply is_closed_of_val. }
      iApply "e".
  Qed.

  Lemma type_fnrec {A 𝔄l 𝔅 ℭ} u tr (fp: A → fn_params 𝔄l 𝔅) (spec: fn_spec 𝔄l 𝔅 ℭ) fb e bl bl'
      `{Into: !IntoPlistc bl bl',
        Cl: !Closed (fb :b: ("return" :: "unwind" :: bl)%binder +b+ []) e} :
    (∀x ϝ (f: val) k ku (wl: plistc _ 𝔄l),
        ⊢ typed_body (fp_E (fp x) ϝ) [ϝ ⊑ₗ []] (InvCtx [] ϝ (fp_atomic_state (fp x)))
            (fn_cctx u ϝ (InvCtx [] ϝ (fp_atomic_state (fp x))) (fp x).(fp_oty) k ku)
            (f ◁ᶠ fn u fp spec +:: hzip_with (λ _ ty (v: val), v ◁ᵥ ty) (fp x).(fp_ityl) wl)
            (subst' fb f $ subst "return" k $ subst "unwind" ku $ subst_plv bl' wl e)
            (λ post '(tr' -:: al), λ mask π,
              tr'.2 = tr ∧ fn_spec_opt (spec tr) post al mask π)%type) →
    typed_val (fnrec: fb bl := e)%V (fn u fp spec)
      (@RecV fb ("return" :: "unwind" :: bl)%binder e Cl, tr).
  Proof.
    move: Cl. rewrite Into. iIntros (? Body ????????) "_ _ _ _ _ _ $$ _ Obs".
    iMod persistent_time_receipt_0 as "#⧖". iApply wp_value.
    iExists -[((@RecV fb ("return" :: "unwind" :: bl')%binder e Cl)%V, tr)].
    iFrame "Obs". iSplit; [|done]. iLöb as "IH". iExists _.
    iSplit; [by rewrite/= decide_True_pi|]. iExists 0%nat. iSplit; [done|]. iFrame "⧖".
    iExists fb, "return", "unwind", bl', e, _. iSplit; [done|].
    iIntros "!>!> *%%%%% LFT LCNT TIME PROPH UNIQ Efp L I C T ?".
    iApply (Body _ _ (RecV _ _ _) $! _ (_-::_) with
        "LFT LCNT TIME PROPH UNIQ Efp L I C [T IH]").
    { iSplit; last by iFrame "T". iApply "IH". }
    by iApply proph_obs_impl; [|done]=>/= ??.
  Qed.

  Lemma type_fn {A 𝔄l 𝔅 ℭ} u tr (fp: A → fn_params 𝔄l 𝔅) (spec: fn_spec 𝔄l 𝔅 ℭ) e bl bl'
      `{!IntoPlistc bl bl', !Closed ("return" :: "unwind" :: bl +b+ []) e} :
    (∀x ϝ k ku (wl: plistc _ 𝔄l),
        ⊢ typed_body (fp_E (fp x) ϝ) [ϝ ⊑ₗ []] (InvCtx [] ϝ (fp_atomic_state (fp x)))
            (fn_cctx u ϝ (InvCtx [] ϝ (fp_atomic_state (fp x))) (fp x).(fp_oty) k ku)
            (hzip_with (λ _ ty (v: val), v ◁ᵥ ty) (fp x).(fp_ityl) wl)
            (subst "return" k $ subst "unwind" ku $ subst_plv bl' wl e)
            (fn_spec_opt (spec tr))) →
    typed_val (fn: bl := e)%V (fn u fp spec) (RecV <> ("return" :: "unwind" :: bl)%binder e, tr).
  Proof.
    move=> Body.
    eapply type_fnrec; [apply _|]=> *.
    iApply typed_body_impl; last first.
    { iApply typed_body_tctx_incl; [|iApply Body]. apply tctx_incl_resolve_head. }
    by move=>/= ?[??]??[_ ?].
  Qed.
End typing.

Global Hint Resolve fn_resolve : lrust_typing.

(** ** Weakening the lifetime context of a function

A body typed under the external lifetime context [fp_E (fp y) ϝ] is also typed under any
context that satisfies it. So a function whose body has fewer assumptions (e.g. a live list,
[FPlive]) can be used where one with more (e.g. the implied bounds, [FP]) is expected. *)
Section fn_weaken_E.
  Context `{!typeG Σ}.

  Lemma fn_gho_weaken_E {A 𝔄l 𝔅 ℭ} u (fp fp': A → fn_params 𝔄l 𝔅) (spec: fn_spec 𝔄l 𝔅 ℭ)
      x d g tid :
    (∀y, (fp' y).(fp_ityl) = (fp y).(fp_ityl) ∧ (fp' y).(fp_oty) = (fp y).(fp_oty) ∧
         (fp' y).(fp_atomic_state) = (fp y).(fp_atomic_state)) →
    (∀y ϝ, elctx_sat (fp_E (fp' y) ϝ) [] (fp_E (fp y) ϝ)) →
    ty_gho_own (fn u fp spec) x d g tid -∗ ty_gho_own (fn u fp' spec) x d g tid.
  Proof.
    move=> Eq Sat. rewrite /= /tc_opaque.
    iIntros "(%fb & %kb & %kub & %bl & %e & %H & %Hx & #Body)".
    iExists fb, kb, kub, bl, e, H. iSplit; [done|]. iIntros "!> !>" (y ϝ k ku wl).
    destruct (Eq y) as (Hi & Ho & Ha). rewrite Hi Ho Ha.
    iIntros (tid' xl mask post iκs) "LFT LCNT TIME PROPH UNIQ #E".
    iApply ("Body" with "LFT LCNT TIME PROPH UNIQ [E]").
    iDestruct (Sat y ϝ with "[]") as "#S"; [by rewrite /llctx_interp|]. by iApply "S".
  Qed.

  Lemma fn_subtype_E {A 𝔄l 𝔅 ℭ} u (fp fp': A → fn_params 𝔄l 𝔅) (spec: fn_spec 𝔄l 𝔅 ℭ) E L :
    (∀y, (fp' y).(fp_ityl) = (fp y).(fp_ityl) ∧ (fp' y).(fp_oty) = (fp y).(fp_oty) ∧
         (fp' y).(fp_atomic_state) = (fp y).(fp_atomic_state)) →
    (∀y ϝ, elctx_sat (fp_E (fp' y) ϝ) [] (fp_E (fp y) ϝ)) →
    subtype E L (fn u fp spec) (fn u fp' spec) idₛ.
  Proof.
    move=> Eq Sat. apply subtype_plain_type; [apply syn_bincl_id|].
    iIntros "_ !> _". iSplit; [iApply lft_incl_refl|].
    iIntros (x tid) "#Gho". iSplit; [|iIntros "_"; iExact "Gho"].
    by iApply (fn_gho_weaken_E _ _ _ _ _ 0%nat 0%nat).
  Qed.

  Lemma tctx_fn_weaken_E {A 𝔄l 𝔅 ℭ} u (fp fp': A → fn_params 𝔄l 𝔅) (spec: fn_spec 𝔄l 𝔅 ℭ)
      E L p :
    (∀y, (fp' y).(fp_ityl) = (fp y).(fp_ityl) ∧ (fp' y).(fp_oty) = (fp y).(fp_oty) ∧
         (fp' y).(fp_atomic_state) = (fp y).(fp_atomic_state)) →
    (∀y ϝ, elctx_sat (fp_E (fp' y) ϝ) [] (fp_E (fp y) ϝ)) →
    tctx_incl E L +[p ◁ᶠ fn u fp spec] +[p ◁ᶠ fn u fp' spec] (λ post '-[x], post -[x]).
  Proof.
    move=> Eq Sat. split; [by intros ??? [? []]|].
    iIntros (G tid [x []] mask post ?) "_ _ _ _ _ _ $ [T _] Obs".
    iDestruct "T" as (v Hp d Hv) "[⧖ Gho]".
    iModIntro. iExists -[x]. iFrame "Obs". iSplit; [|done].
    iExists v. iSplit; [done|]. iExists d. iSplit; [done|]. iFrame "⧖".
    by iApply fn_gho_weaken_E.
  Qed.
End fn_weaken_E.

(** ** Functions that do not unwind as functions that may unwind

The body of a function that does not unwind ([fn false]) is typed with the continuation
context of a function that may unwind ([fn true]), whose unwind continuation it never uses
([typed_body_cctx_mono]); its specification [spec] must follow from [spec'] (e.g. [spec']
also has a postcondition for the unwind path, [spec] ignores it). *)
Section fn_unwind.
  Context `{!typeG Σ}.

  Lemma fn_gho_unwind {A 𝔄l 𝔅 ℭ} (fp: A → fn_params 𝔄l 𝔅) (spec spec': fn_spec 𝔄l 𝔅 ℭ)
      x d g tid :
    (∀ c post post_u al mask π, spec' c post post_u al mask π → spec c post post_u al mask π) →
    ty_gho_own (fn false fp spec) x d g tid -∗ ty_gho_own (fn true fp spec') x d g tid.
  Proof.
    move=> Imp. rewrite /= /tc_opaque.
    iIntros "(%fb & %kb & %kub & %bl & %e & %H & %Hx & #Body)".
    iExists fb, kb, kub, bl, e, H. iSplit; [done|]. iIntros "!> !>" (y ϝ k ku wl).
    iApply typed_body_impl; last first.
    { iApply typed_body_cctx_mono; [|iApply "Body"]. rewrite /fn_cctx. set_solver. }
    intros post xl mask π. rewrite /fn_spec_opt. apply Imp.
  Qed.

  Lemma fn_unwind_subtype {A 𝔄l 𝔅 ℭ} (fp: A → fn_params 𝔄l 𝔅) (spec spec': fn_spec 𝔄l 𝔅 ℭ)
      E L :
    (∀ c post post_u al mask π, spec' c post post_u al mask π → spec c post post_u al mask π) →
    subtype E L (fn false fp spec) (fn true fp spec') idₛ.
  Proof.
    move=> Imp. apply subtype_plain_type; [apply syn_bincl_id|].
    iIntros "_ !> _". iSplit; [iApply lft_incl_refl|].
    iIntros (x tid) "#Gho". iSplit; [|iIntros "_"; iExact "Gho"].
    by iApply (fn_gho_unwind _ _ _ _ 0%nat 0%nat).
  Qed.

  Lemma typed_val_fn_unwind {A 𝔄l 𝔅 ℭ} (fp: A → fn_params 𝔄l 𝔅) (spec spec': fn_spec 𝔄l 𝔅 ℭ)
      v a :
    (∀ c post post_u al mask π, spec' c post post_u al mask π → spec c post post_u al mask π) →
    typed_val v (fn false fp spec) a → typed_val v (fn true fp spec') a.
  Proof. intros Imp. apply typed_val_mono. intros. by apply fn_gho_unwind. Qed.
End fn_unwind.
