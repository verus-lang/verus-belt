From iris.proofmode Require Import proofmode.
From lrust.typing Require Import type lft_contexts.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

Implicit Type (𝔄 𝔅 ℭ: syn_type) (𝔄l 𝔅l ℭl 𝔇l: syn_typel).

Definition path := expr.
Bind Scope expr_scope with path.

(** Type context elements. An element [TCtx_sem p Φ] gives an interpretation [Φ] to the
    value of the path [p]: a MiniRust value of a type ([p ◁ᵥ ty], [typing/value_ctx.v]), a
    function value ([p ◁ᶠ ty], below), or a place ([typing/vplace.v]). *)
Inductive tctx_elt `{!typeG Σ} 𝔄 : Type :=
| TCtx_sem (p: path) (Φ: ~~𝔄 → thread_id → val → iProp Σ).

Notation tctx := (hlist tctx_elt).

(* [pred] is used by [Nat] *)
Notation pred' A := (A → Mask → proph_asn → Prop) (only parsing).
Notation predl 𝔄l := (pred' (plist indep_interp_of_syn_type 𝔄l)).
Notation predl_trans 𝔄l 𝔅l := (predl 𝔅l → predl 𝔄l).
Notation predl_trans' 𝔄l 𝔅 := (pred' (~~𝔅) → predl 𝔄l).

Global Instance pred'_equiv A : Equiv (pred' A) :=
  pointwise_relation _ (pointwise_relation _ (pointwise_relation _ (↔))).
Global Instance predl_trans_equiv 𝔄l 𝔅l : Equiv (predl_trans 𝔄l 𝔅l) :=
  pointwise_relation _ (pointwise_relation _ (pointwise_relation _ (pointwise_relation _ (↔)))).
Global Instance predl_trans'_equiv 𝔄l 𝔅 : Equiv (predl_trans' 𝔄l 𝔅) :=
  pointwise_relation _ (pointwise_relation _ (pointwise_relation _ (pointwise_relation _ (↔)))).

(*Notation predₛ 𝔄 := (funₛ 𝔄 (funₛ maskₛ (funₛ proph_asnₛ Propₛ)))%ST.
Notation predlₛ 𝔄l := (predₛ (Π! 𝔄l))%ST.
Notation predl_trans'ₛ 𝔄l 𝔅 := (funₛ (predₛ 𝔅) (predlₛ 𝔄l))%ST.*)

Definition trans_app {𝔄l 𝔅l ℭl 𝔇l} (tr: predl_trans 𝔄l 𝔅l) (tr': predl_trans ℭl 𝔇l)
  : predl_trans (𝔄l ++ ℭl) (𝔅l ++ 𝔇l) := λ post acl π,
  let '(al, cl) := psep acl in tr (λ bl π, tr' (λ dl π, post (bl -++ dl) π) cl π) al π.

Global Instance trans_app_proper {𝔄l 𝔅l ℭl 𝔇l} tr tr' :
  Proper ((≡) ==> (≡)) tr →
  Proper ((≡) ==> (≡)) tr' →
  Proper ((≡) ==> (≡)) (@trans_app 𝔄l 𝔅l ℭl 𝔇l tr tr').
Proof. intros Htr Htr' ????. unfold trans_app. apply Htr=>?. apply Htr'=>? //. Qed.

Definition trans_lower {𝔄l 𝔅l ℭl} (tr: predl_trans 𝔄l 𝔅l)
  : predl_trans (ℭl ++ 𝔄l) (ℭl ++ 𝔅l) := λ post cal,
  let '(cl, al) := psep cal in tr (λ bl, post (cl -++ bl)) al.

Definition trans_upper {𝔄l 𝔅l ℭl} (tr: predl_trans 𝔄l 𝔅l)
  : predl_trans (𝔄l ++ ℭl) (𝔅l ++ ℭl) := λ post acl,
  let '(al, cl) := psep acl in tr (λ bl, post (bl -++ cl)) al.

Definition trans_tail {ℭ 𝔄l 𝔅l} (tr: predl_trans 𝔄l 𝔅l)
  : predl_trans (ℭ :: 𝔄l) (ℭ :: 𝔅l) :=
  λ post '(c -:: al), tr (λ bl, post (c -:: bl)) al.

Section eval_path.
  Context `{!lrustGS Σ}.

  Fixpoint eval_path (p: path) : option val := match p with
    | BinOp OffsetOp e (#(VInt n))%E => match eval_path e with
        Some #(VPtr l) => Some #(l +ₗ n) | _ => None end
    | e => to_val e end.

  Lemma eval_path_of_val (v: val) : eval_path v = Some v.
  Proof. case v; [|done]. move=>/= *. by rewrite (decide_True_pi _). Qed.

  Lemma wp_eval_path E p v :
    eval_path p = Some v → ⊢ WP p @ E {{ v', ⌜v' = v⌝ }}.
  Proof.
    move: v. elim: p=>//.
    - move=> > ?? /of_to_val ?. by iApply wp_value.
    - case=>// e Wp. case=>//. case=>//= ?. move: Wp.
      case (eval_path e)=>//. case=>//. case=>// ? Wp _ ?[=<-].
      wp_bind e. iApply wp_wand; [by iApply Wp|]. iIntros. subst. by wp_op.
    - move=> > [= <-]. by iApply wp_value.
  Qed.

  Lemma eval_path_closed p v : eval_path p = Some v → Closed [] p.
  Proof.
    move: v. elim p=>//.
    - move=> >. rewrite /eval_path=> /of_to_val <-. apply is_closed_of_val.
    - case=>// e IH. case=>//. case=>//= ? _. move: IH. case (eval_path e)=>//.
      case=>//. case=>// ? IH ? _. move: (IH _ eq_refl). apply _.
  Qed.
End eval_path.

Section type_context.
  Context `{!typeG Σ}.

  (** Type Context Element Interpretation *)
  Definition tctx_elt_interp {𝔄} (tid: thread_id) (t: tctx_elt 𝔄) (x: ~~ 𝔄)
    : iProp Σ := match t with
    | TCtx_sem _ p Φ => ∃v, ⌜eval_path p = Some v⌝ ∗ Φ x tid v
     end%I.

  (** A function value: the closure [v] of the value [x] of a function type
      ([exec_funₛ], whose values carry their closure). Closures have no MiniRust value, so
      they are not typed by [◁ᵥ]. *)
  Definition fun_own {ℭ} (ty: type (exec_funₛ ℭ)) (x: ~~ (exec_funₛ ℭ)) (tid: thread_id)
      (v: val) : iProp Σ :=
    ∃ d, ⌜v = x.1⌝ ∗ ⧖d ∗ ty.(ty_gho_own) x d d tid.

  (* Block tctx_elt_interp from reducing with simpl when t is a constructor. *)
  Global Arguments tctx_elt_interp : simpl never.
End type_context.

Notation "p ◁ᶠ ty" := (TCtx_sem _ p (fun_own ty%T)) (at level 55).

(** Type Context Interpretation *)
Notation tctx_interp tid :=
  (big_sepHL_1 (λ 𝔄 t x, tctx_elt_interp (𝔄:=𝔄) tid t x)).

Section lemmas.
  Context `{!typeG Σ}.
  
  Lemma tctx_fun_val {ℭ} tid (v: val) (ty: type (exec_funₛ ℭ)) x :
    tctx_elt_interp tid (v ◁ᶠ ty) x ⊣⊢ ∃d, ⌜v = x.1⌝ ∗ ⧖d ∗ ty.(ty_gho_own) x d d tid.
  Proof.
    rewrite /tctx_elt_interp eval_path_of_val. iSplit.
    - iIntros "(%v' & %Hv & H)". by simplify_eq.
    - iIntros "H". iExists v. by iFrame.
  Qed.

  Lemma wp_fun {ℭ} E tid p (ty: type (exec_funₛ ℭ)) x Φ :
    tctx_elt_interp tid (p ◁ᶠ ty) x -∗
    (∀d, ⌜eval_path p = Some x.1⌝ -∗ ⧖d -∗ ty.(ty_gho_own) x d d tid -∗ Φ x.1) -∗
    WP p @ E {{ Φ }}.
  Proof.
    iIntros "(%v & %Hp & %d & -> & ⧖ & Gho) ToΦ".
    iApply (wp_wand with "[]"); [by iApply wp_eval_path|].
    iIntros (? ->). by iApply ("ToΦ" with "[//] ⧖ Gho").
  Qed.

  (** resolveing a Type Context *)

  Definition resolve_tctx {𝔄l} (E: elctx) (L: llctx) (T: tctx 𝔄l)
    (Φ: plist indep_interp_of_syn_type 𝔄l → proph_asn → Prop → Prop) : Prop :=
    ∀G F tid xl, Timeless G → ↑Nllft ∪ ↑prophN ∪ ↑uniqN ∪ ↑gmbN ⊆ F → llft_ctx -∗ lcnt_ctx -∗ proph_ctx -∗ uniq_ctx -∗ time_ctx -∗
      elctx_interp E -∗ (G &&{↑NllftG}&&> llctx_interp L) -∗ G -∗ tctx_interp tid T xl ={F}=∗
        ∃d, ⧖d ∗ |={F}▷=>^(d*(d+1)) |={F}=>
          ⟨ π , ∀φ, Φ xl π φ → φ ⟩ ∗ G.
          (*⟨π, ∀φ, Φ (xl -$ π) φ → φ⟩ ∗ G.*)

  Lemma resolve_tctx_just {𝔄l} E L (T: tctx 𝔄l) : resolve_tctx E L T (const (const id)).
  Proof.
    move=> *. iMod persistent_time_receipt_0 as "⧖". iIntros "_ _ _ _ _ _ _ $ _!>". iExists _.
    iFrame "⧖". iApply step_fupdN_full_intro. 
    iModIntro. iApply proph_obs_true. done.
  Qed.

  Lemma resolve_tctx_nil E L : resolve_tctx E L +[] (const (const id)).
  Proof. apply resolve_tctx_just. Qed.
  
  Lemma resolve_tctx_cons_just {𝔄 𝔅l} E L (t: tctx_elt 𝔄) (T: tctx 𝔅l) Φ :
    resolve_tctx E L T Φ → resolve_tctx E L (t +:: T) (λ '(_ -:: bl), Φ bl).
  Proof.
    iIntros (Rslv ???[??]??) "LFT LCNT PROPH UNIQ TIME E L G /=[_ T]".
    by iApply (Rslv with "LFT LCNT PROPH UNIQ TIME E L G T").
  Qed.

  (** Type Context Inclusion *)

  Definition tctx_incl {𝔄l 𝔅l} (E: elctx) (L: llctx) (T: tctx 𝔄l) (T': tctx 𝔅l)
    (tr: predl_trans 𝔄l 𝔅l) : Prop :=
    Proper ((≡) ==> (≡)) tr ∧
    ∀G tid xl mask post, Timeless G →
      llft_ctx -∗ lcnt_ctx -∗ proph_ctx -∗ uniq_ctx -∗ elctx_interp E -∗
      (G &&{↑NllftG}&&> llctx_interp L) -∗ G -∗
      tctx_interp tid T xl -∗ ⟨π, tr post xl mask π⟩
      ={⊤}=∗
      ∃xl', G ∗ tctx_interp tid T' xl' ∗ ⟨π, post xl' mask π⟩.

  Lemma tctx_incl_impl {𝔄l 𝔅l} (T: tctx 𝔄l) (T': tctx 𝔅l)
                       (tr tr': predl_trans 𝔄l 𝔅l) E L :
    tctx_incl E L T T' tr' → (∀post xl mask π, tr post xl mask π → tr' post xl mask π) →
    Proper ((≡) ==> (≡)) tr →
    tctx_incl E L T T' tr.
  Proof.
    move=> [? In] Imp. split; [done|].
    iIntros (??????) "LFT LCNT PROPH UNIQ E #L G T #Obs".
    iMod (In with "LFT LCNT PROPH UNIQ E L G T []") as "$"; [|done].
    iApply proph_obs_impl; [|done]=>/= ?. apply Imp.
  Qed.

  Lemma tctx_incl_ext {𝔄l 𝔅l} (T: tctx 𝔄l) (T': tctx 𝔅l) tr tr' E L :
    tctx_incl E L T T' tr' → (∀post xl mask π, tr post xl mask π ↔ tr' post xl mask π) →
    tctx_incl E L T T' tr.
  Proof.
    move=> In Eq. eapply tctx_incl_impl; [done| |].
    - move=> ????. by rewrite Eq.
    - move=> ??????. rewrite !Eq. by apply In.
 Qed.

  Lemma tctx_incl_refl {𝔄l} (T: tctx 𝔄l) E L : tctx_incl E L T T id.
  Proof. split; [by apply _|]. move=> ?? vπl ?. iIntros. iExists vπl. by iFrame. Qed.

  Lemma tctx_incl_trans {𝔄l 𝔅l ℭl} tr tr' (T1: tctx 𝔄l) (T2: tctx 𝔅l) (T3: tctx ℭl) E L :
    tctx_incl E L T1 T2 tr → tctx_incl E L T2 T3 tr' → tctx_incl E L T1 T3 (tr ∘ tr').
  Proof.
    move=> In In'. split.
    { eapply compose_proper; [apply In|apply In']. }
    iIntros "*". iIntros (timelessG). iIntros "#LFT #LCNT #PROPH #UNIQ #E #L G T Obs".
    destruct In as [? In]. destruct In' as [? In'].
    iMod (In with "LFT LCNT PROPH UNIQ E L G T Obs") as (?) "(G & T & Obs)".
    iMod (In' with "LFT LCNT PROPH UNIQ E L G T Obs") as (vπl'') "(?&?&?)".
    iExists vπl''. by iFrame.
  Qed.

  Lemma tctx_incl_app {𝔄l 𝔅l ℭl 𝔇l}
    (T1: tctx 𝔄l) (T1': tctx 𝔅l) (T2: tctx ℭl) (T2': tctx 𝔇l) tr tr' E L :
    tctx_incl E L T1 T1' tr → tctx_incl E L T2 T2' tr' →
    tctx_incl E L (T1 h++ T2) (T1' h++ T2') (trans_app tr tr').
  Proof.
    move=> [? In1] [? In2]. split; [apply _|].
    move=>?? vπl ??. move: (papp_ex vπl)=> [?[?->]].
    iIntros (timelessG) "#LFT #LCNT #PROPH #UNIQ #E #L G [T1 T2] Obs".
    iMod (In1 with "LFT LCNT PROPH UNIQ E L G T1 [Obs]") as (wπl) "(G & T1' & Obs)".
    { iApply proph_obs_eq; [|done]=> ?.
      rewrite /trans_app.
      (* rewrite papply_app *)
      rewrite papp_sepl.
      rewrite papp_sepr.
      done. }
    iMod (In2 with "LFT LCNT PROPH UNIQ E L G T2 Obs") as (wπl') "(G & T2' &?)".
    iExists (wπl -++ wπl'). iFrame "G T1' T2'".
    iApply proph_obs_eq; [|done]=>/= ?. (*by rewrite papply_app.*) done.
  Qed.

  Lemma tctx_incl_frame_l {𝔄l 𝔅l ℭl} (T: tctx 𝔄l) (T': tctx 𝔅l) (Tf: tctx ℭl) tr E L :
    tctx_incl E L T T' tr → tctx_incl E L (Tf h++ T) (Tf h++ T') (trans_lower tr).
  Proof.
    move=> ?. eapply tctx_incl_ext.
    { apply tctx_incl_app; [|done]. apply tctx_incl_refl. }
    done.
  Qed.
  Lemma tctx_incl_frame_r {𝔄l 𝔅l ℭl} (T: tctx 𝔄l) (T': tctx 𝔅l) (Tf: tctx ℭl) tr E L :
    tctx_incl E L T T' tr → tctx_incl E L (T h++ Tf) (T' h++ Tf) (trans_upper tr).
  Proof.
    move=> ?. eapply tctx_incl_ext.
    { apply tctx_incl_app; [done|]. apply tctx_incl_refl. }
    done.
  Qed.
  Lemma tctx_incl_tail {𝔄 𝔄l 𝔅l} (t: tctx_elt 𝔄) (T1: tctx 𝔄l) (T2: tctx 𝔅l) tr E L :
    tctx_incl E L T1 T2 tr → tctx_incl E L (t +:: T1) (t +:: T2) (trans_tail tr).
  Proof.
    move=> ?. eapply tctx_incl_ext. { by apply (tctx_incl_frame_l _ _ +[_]). }
    by move=> ?[??].
  Qed.

  Lemma tctx_incl_swap {𝔄 𝔅 𝔄l} (t: tctx_elt 𝔄) (t': tctx_elt 𝔅) (T: tctx 𝔄l) E L :
    tctx_incl E L (t +:: t' +:: T) (t' +:: t +:: T)
      (λ post '(a -:: b -:: al), post (b -:: a -:: al)).
  Proof.
    split; [by intros ??? [? [? ?]]|].
    iIntros (??(vπ & vπ' & wπl)???) "_ _ _ _ _ _ $ (?&?&?) ?!>".
    iExists (vπ' -:: vπ -:: wπl). iFrame.
  Qed.

  Lemma tctx_incl_resolve_head {𝔄 𝔅l} (t: tctx_elt 𝔄) (T: tctx 𝔅l) E L :
    tctx_incl E L (t +:: T) T (λ post '(_ -:: bl), post bl).
  Proof.
    split; [by intros ??? [? ?]|].
    iIntros (??[??]???) "_ _ _ _ _ _ $ [_ T] ? !>". iExists _. by iFrame "T".
  Qed.

  Lemma tctx_incl_resolve_lower {𝔄l 𝔅l} (T: tctx 𝔄l) (T': tctx 𝔅l) E L :
    tctx_incl E L (T h++ T') T (λ post abl, post (psepl abl)).
  Proof.
    split; [by intros ????|].
    move=> ?? abπl ??. move: (papp_ex abπl)=> [aπl[?->]].
    iIntros "_ _ _ _ _ _ _ $ [T _] ? !>". iExists aπl. iFrame "T".
    iApply proph_obs_eq; [|done]=> ?. by rewrite/= papp_sepl.
  Qed.

  (* Extracting from a type context. *)

  Definition tctx_extract_elt {𝔄 𝔄l 𝔅l} E L (t: tctx_elt 𝔄)
    (T: tctx 𝔄l) (T': tctx 𝔅l) (tr: predl_trans 𝔄l (𝔄 :: 𝔅l)) : Prop :=
    tctx_incl E L T (t +:: T') tr.

  Lemma tctx_extract_elt_further {𝔄 𝔅 𝔄l 𝔅l}
    (t: tctx_elt 𝔄) (t': tctx_elt 𝔅) (T: tctx 𝔄l) (T': tctx 𝔅l) tr E L :
    tctx_extract_elt E L t T T' tr →
    tctx_extract_elt E L t (t' +:: T) (t' +:: T')
      (λ post '(b -:: al), tr (λ '(a -:: bl), post (a -:: b -:: bl)) al).
  Proof.
    move=> ?. eapply tctx_incl_ext.
    { eapply tctx_incl_trans; by [eapply tctx_incl_tail|apply tctx_incl_swap]. }
    move=> ?[??]/=. f_equal.
  Qed.

  Lemma tctx_extract_elt_here_exact {𝔄 𝔄l} (t: tctx_elt 𝔄) (T: tctx 𝔄l) E L :
    tctx_extract_elt E L t (t +:: T) T id.
  Proof. apply tctx_incl_refl. Qed.

  Definition tctx_extract_ctx {𝔄l 𝔅l ℭl} E L (T: tctx 𝔄l)
    (T1: tctx 𝔅l) (T2: tctx ℭl) (tr: predl_trans 𝔅l (𝔄l ++ ℭl)) : Prop :=
    tctx_incl E L T1 (T h++ T2) tr.

  Lemma tctx_extract_ctx_eq {𝔄l 𝔅l ℭl} tr tr' E L
                            (T: tctx 𝔄l) (T1: tctx 𝔅l) (T2: tctx ℭl) :
    tctx_extract_ctx E L T T1 T2 tr' → tr = tr' → tctx_extract_ctx E L T T1 T2 tr.
  Proof. by move=> ?->. Qed.

  Lemma tctx_extract_ctx_nil {𝔄l} (T: tctx 𝔄l) E L :
    tctx_extract_ctx E L +[] T T id.
  Proof. apply tctx_incl_refl. Qed.

  Lemma tctx_extract_ctx_elt {𝔄 𝔄l 𝔅l ℭl 𝔇l}
      (t: tctx_elt 𝔄) (T: tctx 𝔄l) (T1: tctx 𝔅l) (T2: tctx ℭl) (T3: tctx 𝔇l)
      tr tr' E L :
    tctx_extract_elt E L t T1 T2 tr → tctx_extract_ctx E L T T2 T3 tr' →
    tctx_extract_ctx E L (t +:: T) T1 T3 (tr ∘ trans_tail tr').
  Proof. move=> ??. eapply tctx_incl_trans; by [|apply tctx_incl_tail]. Qed.

  Lemma tctx_extract_ctx_incl {𝔄l 𝔅l ℭl} (T: tctx 𝔄l) (T': tctx 𝔅l) (Tx: tctx ℭl) tr E L :
    tctx_extract_ctx E L T' T Tx tr →
    tctx_incl E L T T' (λ post, tr (λ bcl, post (psepl bcl))).
  Proof.
    move=> Ex. eapply tctx_incl_ext.
    { eapply tctx_incl_trans; [apply Ex|apply tctx_incl_resolve_lower]. }
    done.
  Qed.

  (** resolveing for Unblocking *)

  (* [κ] is a dummy parameter for automation *)
  Definition resolve_unblock_tctx {𝔄l 𝔅l} (E: elctx) (L: llctx) (κ: lft)
      (T: tctx 𝔄l) (T': tctx 𝔅l) (tr: predl_trans 𝔄l 𝔅l) : Prop :=
    ∀G tid xl post mask, Timeless G → llft_ctx -∗ lcnt_ctx -∗ proph_ctx -∗ uniq_ctx -∗ time_ctx -∗ elctx_interp E -∗ 
      (G &&{↑NllftG}&&> llctx_interp L) -∗ G -∗
      tctx_interp tid T xl -∗ ⟨π, tr post xl mask π⟩ ={⊤}=∗
        ∃d xl', ⧖d ∗ |={⊤}▷=>^(d*(d+1)) |={⊤}=>
          G ∗ tctx_interp tid T' xl' ∗ ⟨π, post xl' mask π⟩.

  Lemma resolve_unblock_tctx_impl {𝔄l 𝔅l} (tr tr': predl_trans 𝔄l 𝔅l) T T' E L κ :
    resolve_unblock_tctx E L κ T T' tr' → (∀post al mask π, tr post al mask π → tr' post al mask π) →
    resolve_unblock_tctx E L κ T T' tr.
  Proof.
    iIntros (RslvU Imp ??????) "LFT LCNT PROPH UNIQ TIME E L G T Obs".
    iApply (RslvU with "LFT LCNT PROPH UNIQ TIME E L G T [Obs]").
    iApply proph_obs_impl; [|done]=>/= ?. apply Imp.
  Qed.

  Lemma resolve_unblock_tctx_nil κ E L : resolve_unblock_tctx E L κ +[] +[] id.
  Proof.
    iIntros (??[]???) "/= _ _ _ _ _ _ _ $ _ $". iMod persistent_time_receipt_0 as "⧖".
    iExists 0%nat. by iFrame "⧖".
  Qed.

  (** Nothing resolved: the context is kept. *)
  Lemma resolve_unblock_tctx_just {𝔄l} κ E L (T: tctx 𝔄l) : resolve_unblock_tctx E L κ T T id.
  Proof.
    iIntros (G tid xl post mask ?) "_ _ _ _ _ _ _ $ T Obs". iMod persistent_time_receipt_0 as "⧖".
    iModIntro. iExists 0%nat, xl. by iFrame.
  Qed.

  Lemma resolve_unblock_tctx_cons_keep {𝔄 𝔅l ℭl} (t: tctx_elt 𝔄)
      (T: tctx 𝔅l) (T': tctx ℭl) tr κ E L :
    resolve_unblock_tctx E L κ T T' tr →
    resolve_unblock_tctx E L κ (t +:: T) (t +:: T') (trans_tail tr).
  Proof.
    iIntros (RslvU ??[vπ ?]???) "LFT LCNT PROPH UNIQ TIME E L G /=[t T] Obs".
    iMod (RslvU with "LFT LCNT PROPH UNIQ TIME E L G T Obs") as (d vπl') "[⧖ Upd]". iModIntro.
    iExists d, (vπ -:: vπl'). iFrame "⧖". iApply (step_fupdN_wand with "Upd").
    iIntros ">($&$&?) !>". iFrame.
  Qed.

  (** Unblocking a Type Context *)
  
  Definition unblock_tctx {𝔄l 𝔄l'} (E: elctx) (L: llctx) (κ: lft) (T: tctx 𝔄l) (T': tctx 𝔄l')
    (f: proph_asn → plist indep_interp_of_syn_type 𝔄l → plist indep_interp_of_syn_type 𝔄l' → Prop) : Prop :=
    ∀G tid xl, Timeless G → llft_ctx -∗ lcnt_ctx -∗ time_ctx -∗ proph_ctx -∗ uniq_ctx -∗ elctx_interp E -∗
      (G &&{↑NllftG}&&> llctx_interp L) -∗ G -∗ [†κ] -∗
      tctx_interp tid T xl ={⊤}=∗ ∃d xl', ⧖d ∗ |={⊤}▷=> |={⊤}▷=>^(d*(d+1)) |={⊤}=>
        G ∗ tctx_interp tid T' xl' ∗ ⟨π, f π xl xl'⟩.

  Lemma unblock_tctx_nil κ E L : unblock_tctx E L κ +[] +[] (λ _ _ _, True).
  Proof.
    iIntros (??[]?) "_ _ _ _ _ _ _ $ _ _". iMod persistent_time_receipt_0 as "⧖". iExists 0%nat, -[].
    iIntros "{$⧖}!>!>!>!>!>". iSplit; [done|]. by iApply proph_obs_true.
  Qed.

  (** Nothing unblocked: the context is kept. *)
  Lemma unblock_tctx_just {𝔄l} κ E L (T: tctx 𝔄l) : unblock_tctx E L κ T T (λ _ xl xl', xl' = xl).
  Proof.
    iIntros (G tid xl ?) "_ _ _ _ _ _ _ $ _ T". iMod persistent_time_receipt_0 as "⧖".
    iExists 0%nat, xl. iIntros "{$⧖}!>!>!>!>!>". iFrame "T". by iApply proph_obs_true.
  Qed.

  Lemma unblock_tctx_cons_just {𝔄 𝔄l 𝔄l'} (t: tctx_elt 𝔄) (T: tctx 𝔄l) (T': tctx 𝔄l') κ E L f :
    unblock_tctx E L κ T T' f →
    unblock_tctx E L κ (t +:: T) (t +:: T')
        (λ π '(x -:: xl), λ '(x' -:: xl'), x = x' ∧ f π xl xl').
  Proof.
    iIntros (Un ?? [x xl] ?) "LFT LCNT TIME PROPH UNIQ E L G †κ /=[t T]".
    iMod (Un with "LFT LCNT TIME PROPH UNIQ E L G †κ T") as (d xl') "[⧖ Upd]". iModIntro.
    iExists d, (x -:: xl'). iFrame "⧖". iApply (step_fupdN_wand with "Upd").
    iIntros "!> >($&$&Obs) !>". iFrame "t". iApply (proph_obs_impl with "Obs"); split; trivial.
  Qed.

End lemmas.

Ltac solve_extract :=
  eapply tctx_extract_ctx_eq; [solve_typing|];
  rewrite /trans_tail /compose /=; by reflexivity.

Ltac solve_resolve_unblock :=
  eapply resolve_unblock_tctx_impl; [solve_typing|]=> ??;
  rewrite /trans_tail /=; by exact id.

Global Hint Resolve resolve_tctx_nil : lrust_typing.
(* Mysteriously, registering [resolve_tctx_cons_*] with [Global Hint Resolve]
  does not help automation in some situations,
  but the following hints let automation work *)

Global Hint Resolve tctx_extract_elt_here_exact | 2 : lrust_typing.
(* We need [eapply] to use [tctx_extract_elt_further] *)
Global Hint Extern 50 (tctx_extract_elt _ _ _ _ _ _) =>
  eapply tctx_extract_elt_further : lrust_typing.

Global Hint Resolve tctx_extract_ctx_nil tctx_extract_ctx_elt
  tctx_extract_ctx_incl : lrust_typing.

Global Hint Resolve resolve_unblock_tctx_nil : lrust_typing.
Global Hint Resolve resolve_unblock_tctx_cons_keep | 20 : lrust_typing.

Global Hint Resolve unblock_tctx_nil : lrust_typing.

Global Hint Opaque resolve_tctx tctx_incl tctx_extract_elt tctx_extract_ctx
  resolve_unblock_tctx unblock_tctx : lrust_typing.
