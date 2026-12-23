Require Import guarding.internal.na_invariants_fork.
From guarding Require Import guard.
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Export weakestpre.
From iris.program_logic Require Import ectx_lifting.
From iris.base_logic.lib Require Import invariants.
From lrust.lang Require Export lang heap time.
From lrust.lang Require Import tactics.
From lrust.util Require Import update atomic_lock_counter.
Set Default Proof Using "Type".
Import uPred.

Open Scope Z_scope.

Class lrustGS Σ := LRustGS {
  lrustGS_invGS : invGS Σ;
  #[global] lrustGS_na_invGS :: na_invG Σ;
  #[global] lrustGS_atomic_lock_ctr_invGS :: alc_logicG Σ;
  #[global] lrustGS_gen_heapGS :: heapGS Σ;
  #[global] lrustGS_gen_timeGS :: timeGS Σ
}.

Global Program Instance lrustGS_irisGS `{!lrustGS Σ} : irisGS lrust_lang Σ := {
  iris_invGS := lrustGS_invGS;
  state_interp σ stepcnt κs _ := (@heap_ctx Σ _ lrustGS_invGS lrustGS_na_invGS lrustGS_atomic_lock_ctr_invGS σ ∗ time_interp stepcnt)%I;
  fork_post _ := True%I;
  num_laters_per_step n := (sum_advance_credits (n + 1))%nat
}.
Next Obligation.
  intros. iIntros "/= [$ H]". by iMod (time_interp_step with "H") as "$".
Qed.

Global Opaque iris_invGS.

Ltac inv_bin_op_eval :=
  repeat match goal with
  | H : bin_op_eval _ (ConstructWideOp _) _ _ _ |- _ => inversion H; clear H; simplify_eq/=
  | H : bin_op_eval _ ?c _ _ _ |- _ => is_constructor c; inversion H; clear H; simplify_eq/=
  end.

Local Hint Extern 0 (atomic _) => solve_atomic : core.
Local Hint Extern 0 (base_reducible _ _) => eexists _, _, _, _; simpl : core.

Local Hint Constructors head_step bin_op_eval : core.
Local Hint Resolve to_of_val : core.

Class AsRec (e : expr) (f : binder) (xl : list binder) (erec : expr) :=
  as_rec : e = Rec f xl erec.
Global Instance AsRec_rec f xl e : AsRec (Rec f xl e) f xl e := eq_refl.
Global Instance AsRec_rec_locked_val v f xl e :
  AsRec (of_val v) f xl e → AsRec (of_val (locked v)) f xl e.
Proof. by unlock. Qed.

Class DoSubst (x : binder) (es : expr) (e er : expr) :=
  do_subst : subst' x es e = er.
Global Hint Extern 0 (DoSubst _ _ _ _) =>
  rewrite /DoSubst; simpl_subst; reflexivity : typeclass_instances.

Class DoSubstL (xl : list binder) (esl : list expr) (e er : expr) :=
  do_subst_l : subst_l xl esl e = Some er.
Global Instance do_subst_l_nil e : DoSubstL [] [] e e.
Proof. done. Qed.
Global Instance do_subst_l_cons x xl es esl e er er' :
  DoSubstL xl esl e er' → DoSubst x es er' er →
  DoSubstL (x :: xl) (es :: esl) e er.
Proof. rewrite /DoSubstL /DoSubst /= => -> <- //. Qed.
Global Instance do_subst_vec xl (vsl : vec val (length xl)) e :
  DoSubstL xl (of_val <$> vec_to_list vsl) e (subst_v xl vsl e).
Proof. by rewrite /DoSubstL subst_v_eq. Qed.

Section lifting.
Context `{!lrustGS Σ}.
Implicit Types P Q : iProp Σ.
Implicit Types e : expr.
Implicit Types ef : option expr.

Local Open Scope nat_scope.

Lemma sqr_bound (n: nat) :
    (2 ^ (S n) * 2^ (S n) ≤ (sum_advance_credits (n + 1))).
Proof.
  destruct n.
  - cbn; lia.
  - rewrite Nat.add_1_r.
    cbn [sum_advance_credits Nat.pow].
    rewrite /advance_credits.
    nia.
Qed.

Lemma Sexp_le_exp_S_lemma (n: nat) :
    (S (2 ^ (S n))) ≤ (2 ^ (S (S n))).
Proof.
    cbn.
    assert (2 ^ n ≥ 1) as H1; last by lia.
    induction n; cbn; nia.
Qed.
    
Lemma sqr_bound' (n: nat) :
    ((2 ^ (S (S n))) * ((2^ (S (S n)))) ≤ (sum_advance_credits (n + 1))).
Proof.
  destruct n.
  - cbn; lia.
  - rewrite Nat.add_1_r.
    cbn [sum_advance_credits Nat.pow].
    rewrite /advance_credits.
    nia.
Qed.

Lemma sqr_bound'' (n: nat) :
    (S (2 ^ (S n)) * (S (2^ (S n))) ≤ (sum_advance_credits (n + 1))).
Proof.
    assert (0 ≤ S (2 ^ (S n))) as H1. { nia. }
    assert (∀ x y z, 0 ≤ x → x ≤ y → y * y ≤ z → x * x ≤ z) as H. { intros. nia. }
    apply (H _ _ _ H1 (Sexp_le_exp_S_lemma n) (sqr_bound' n)).
Qed.

Lemma wp_step_fupdN_time_receipt n m E1 E2 e P Φ :
  TCEq (to_val e) None → E2 ⊆ E1 → ↑advN ∪ ↑timeN ⊆ E1 →
  time_ctx -∗ ⧖n -∗
    (⧗m ∧ ((|={E1∖E2,∅}=> |={∅}▷=>^(S ((n + m) * (n + m))) |={∅,E1∖E2}=> P) ∗
           WP e @ E2 {{ v, P ={E1}=∗ Φ v }})) -∗
  WP e @ E1 {{ Φ }}.
Proof.
  iIntros (???) "#TIME #Hn H".
  iApply (wp_step_fupdN (S ((n + m) * (n + m))) _ _ E2)=>//. iSplit.
  - iIntros "* [_ Ht]". iMod (time_receipt_le with "TIME Ht Hn [H]") as "[% ?]"=>//.
    + iDestruct "H" as "[$ _]".
    + iApply fupd_mask_weaken.
      2: { iIntros "_ !> !% /=". 
           have Hx := sqr_bound ns.
           nia.
      }
      set_solver.
  - iDestruct "H" as "[_ $]".
Qed.

Lemma wp_step_fupdN_time_receipt' n m E1 E2 e P Φ :
  TCEq (to_val e) None → E2 ⊆ E1 → ↑advN ∪ ↑timeN ⊆ E1 →
  time_ctx -∗ ⧖n -∗
    (⧗m ∧ ((|={E1∖E2,∅}=> |={∅}▷=>^((S ((S (n + m)) * S (n + m)))) |={∅,E1∖E2}=> P) ∗
           WP e @ E2 {{ v, P ={E1}=∗ Φ v }})) -∗
  WP e @ E1 {{ Φ }}.
Proof.
  iIntros (???) "#TIME #Hn H".
  iApply (wp_step_fupdN (S (((S (n + m)) * S (n + m)))) _ _ E2)=>//. iSplit.
  - iIntros "* [_ Ht]". iMod (time_receipt_le with "TIME Ht Hn [H]") as "[% ?]"=>//.
    + iDestruct "H" as "[$ _]".
    + iApply fupd_mask_weaken.
      2: { iIntros "_ !> !% /=". 
           have Hx := sqr_bound'' ns.
           nia.
      }
      set_solver.
  - iDestruct "H" as "[_ $]".
Qed.

Lemma wp_step_fupdN_persistent_time_receipt n E1 E2 e P Φ :
  TCEq (to_val e) None → E2 ⊆ E1 → ↑advN ∪ ↑timeN ⊆ E1 →
  time_ctx -∗ ⧖n -∗ (|={E1∖E2,∅}=> |={∅}▷=>^(S (n * n)) |={∅, E1∖E2}=> P) -∗
  WP e @ E2 {{ v, P ={E1}=∗ Φ v }} -∗
  WP e @ E1 {{ Φ }}.
Proof. 
  iIntros (???) "#TIME #Hn HP Hwp".
  iApply (wp_step_fupdN_time_receipt _ _ E1 E2 with "TIME Hn [> -]")=>//.
  iMod cumulative_time_receipt_0 as "$". iFrame. by rewrite -plus_n_O.
Qed.


Lemma wp_step_fupdN_persistent_time_receipt' n E1 E2 e P Φ :
  TCEq (to_val e) None → E2 ⊆ E1 → ↑advN ∪ ↑timeN ⊆ E1 →
  time_ctx -∗ ⧖n -∗ (|={E1∖E2,∅}=> |={∅}▷=>^(S ((S n) * (S n))) |={∅, E1∖E2}=> P) -∗
  WP e @ E2 {{ v, P ={E1}=∗ Φ v }} -∗
  WP e @ E1 {{ Φ }}.
Proof. 
  iIntros (???) "#TIME #Hn HP Hwp".
  iApply (wp_step_fupdN_time_receipt' _ _ E1 E2 with "TIME Hn [> -]")=>//.
  iMod cumulative_time_receipt_0 as "$". iFrame. by rewrite -plus_n_O.
Qed.

Lemma wp_cumulative_time_receipt_linear E e Φ d :
  TCEq (to_val e) None → ↑advN ∪ ↑timeN ⊆ E →
  time_ctx -∗
  ⧖d -∗
  (⧗(S (S d)) -∗ WP e @ (E∖↑advN) {{ v, Φ v }}) -∗
  WP e @ E {{ Φ }}. 
Proof.
  rewrite !wp_unfold /wp_pre /=. iIntros (-> ?) "#TIME ⧖ Hwp".
  iIntros (?????) "[Hσ Ht]".
  iMod (step_cumulative_time_receipt with "TIME Ht ⧖") as "[%ns1 [Ht [EnFalse [⧗ Hclose]]]]"=>//. { solve_ndisj. }
  replace (d + 2) with (S (S d)) by lia.
  (* iDestruct "⧗" as "[⧗ ⧗1 ]". *)
  iDestruct ("Hwp" with "⧗") as "Hwp".
  iMod ("Hwp" $! _ (ns-1)%nat _ [] 0%nat with "[$]") as "[$ Hwp]".
  iIntros "!>" (e2 σ2 efs stp) "credit".
  iDestruct "credit" as "[Hc1 credit]".
  rewrite (sum_advance_credits_ge1 (ns+1)); last by lia.
  iDestruct "credit" as "[credit1 credit2]".
  iCombine "credit2 Hc1" as "credit2".
  replace (ns - 1 + 1)%nat with ns by lia.
  replace (ns + 1 - 1)%nat with ns by lia.
  iMod ("Hwp" $! e2 σ2 efs stp with "credit2") as "Hwp".
  iIntros "!> !>". iMod "Hwp". iModIntro.
  iApply (step_fupdN_nmono (sum_advance_credits (ns))); first by lia.
  iApply (step_fupdN_wand with "Hwp"). iIntros ">([$ Ht] & Hwp & $)".
  replace (S (ns - 1))%nat with ns by lia.
  iMod ("Hclose" with "[EnFalse Ht credit1]") as "?". {
    iFrame. iApply (lc_weaken with "credit1"). 
    rewrite !Nat.add_1_r.
    cbn [Nat.pow].
    opose proof (advance_credits_mono (2 * 2 ^ ns) (2 * (2 * 2 ^ ns)) _);nia.
  }
  iFrame.
  iApply (wp_wand with "[Hwp]"); [iApply (wp_mask_mono with "Hwp"); solve_ndisj|].
  iIntros "!> % H". by iApply "H".
Qed.

Lemma wp_cumulative_time_receipt2 E e Φ :
  TCEq (to_val e) None → ↑advN ∪ ↑timeN ⊆ E →
  time_ctx -∗
  (⧗2 -∗ WP e @ (E∖↑advN) {{ v, Φ v }}) -∗
  WP e @ E {{ Φ }}. 
Proof.
  iIntros (??) "#TIME Hwp". iMod persistent_time_receipt_0 as "⧖".
  by iApply (wp_cumulative_time_receipt_linear with "TIME ⧖").
Qed.

Lemma wp_cumulative_time_receipt1 E e Φ :
  TCEq (to_val e) None → ↑advN ∪ ↑timeN ⊆ E →
  time_ctx -∗ 
  (⧗1 -∗ WP e @ (E∖↑advN) {{ v, Φ v }}) -∗
  WP e @ E {{ Φ }}.
Proof.
  iIntros (??) "#TIME Hwp". iApply (wp_cumulative_time_receipt2 with "TIME"); [done|].
  iIntros "⧗". iDestruct (cumulative_time_receipt_sep 1 1 with "⧗") as "[⧗ _]". by iApply "Hwp".
Qed.

Lemma wp_persistent_time_receipt n E e Φ :
  TCEq (to_val e) None → ↑advN ∪ ↑timeN ⊆ E →
  time_ctx -∗
  ⧖n -∗
  (£(advance_credits n) -∗ ⧖(S n) -∗ WP e @ (E∖↑advN) {{ v, Φ v }}) -∗
  WP e @ E {{ Φ }}.
Proof.
  intros tceq Hmask. iIntros "#TIME #⧖ Hwp".
  iApply wp_cumulative_time_receipt1; trivial.
  iIntros "⧗".
  iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗ ⧖") as "[⧖S £]"; first by solve_ndisj.
  replace (n+1)%nat with (S n) by lia.
  iApply ("Hwp" with "£ ⧖S").
Qed.

(** A persistent time receipt at a pure step, whose continuation is at the full mask [E] (in
    [wp_persistent_time_receipt], the rest of the expression is at [E∖↑advN]): the expression
    after the step may use time receipts again. The credits are given before the step: they
    are spent by an update [Hpre] (at [E∖↑advN]) that gives the premise [φ] of the pure step,
    and some [R] for the continuation (at the full mask [E]). E.g. [φ] is the alignment of a
    location, known by opening a guard. *)
Lemma wp_pure_persistent_time_receipt_pre n E e1 e2 (φ : Prop) (R : iProp Σ) Φ :
  TCEq (to_val e1) None → PureExec φ 1 e1 e2 → ↑advN ∪ ↑timeN ⊆ E →
  time_ctx -∗ ⧖n -∗
  (£(advance_credits n) ={E∖↑advN}=∗ ⌜φ⌝ ∗ R) -∗
  (R -∗ ⧖(S n) -∗ WP e2 @ E {{ Φ }}) -∗
  WP e1 @ E {{ Φ }}.
Proof.
  intros Htv Hpe ?. have He : to_val e1 = None by inversion Htv.
  iIntros "#TIME #⧖ Hpre Hwp". iEval (rewrite wp_unfold /wp_pre /= He).
  iIntros (σ1 ns κ κs nt) "[Hσ Ht]".
  iMod persistent_time_receipt_0 as "⧖0".
  iMod (step_cumulative_time_receipt with "TIME Ht ⧖0") as "[%ns1 [Ht [EnFalse [[_ ⧗ ] Hclose]]]]"=>//.
  { solve_ndisj. }
  replace 2 with (1+1) by lia.
  iDestruct "⧗" as "[⧗ _]".
  iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗ ⧖") as "[⧖S £]";
    first by solve_ndisj.
  iMod ("Hpre" with "£") as (Hφ) "R".
  have [Hsafe Hdet] : pure_step e1 e2 by apply nsteps_once_inv, Hpe.
  iMod (fupd_mask_subseteq ∅) as "Hclose'"; [set_solver|].
  iModIntro. iSplit; [iPureIntro; by apply reducible_no_obs_reducible|].
  iIntros (e2' σ2 efs Hstep) "credit".
  destruct (Hdet _ _ _ _ _ Hstep) as (-> & -> & -> & ->).
  iDestruct "credit" as "[_ credit]".
  rewrite (sum_advance_credits_ge1 (ns+1)); last by lia.
  iDestruct "credit" as "[credit1 _]".
  iIntros "!> !> !>". iApply step_fupdN_intro; [done|]. iNext.
  iMod "Hclose'" as "_". iMod (time_interp_step with "Ht") as "Ht".
  replace (S (ns - 1))%nat with ns by lia.
  iMod ("Hclose" with "[EnFalse Ht credit1]") as "Ht".
  { iFrame. iApply (lc_weaken with "credit1").
    rewrite !Nat.add_1_r. cbn [Nat.pow]. nia. }
  iModIntro. iFrame "Hσ Ht". iSplitL; [|done].
  replace (n + 1)%nat with (S n) by lia. iApply ("Hwp" with "R ⧖S").
Qed.

(** Base axioms for core primitives of the language: Stateless reductions *)
Lemma wp_fork E e :
  {{{ ▷ WP e {{ _, True }} }}} Fork e @ E {{{ RET MLitV unitV; True }}}.
Proof.
  iIntros (?) "?HΦ". iApply wp_lift_atomic_base_step; [done|].
  iIntros (σ1 stepcnt κ κs n) "[Hσ Ht] !>"; iSplit; first by eauto.
  iNext; iIntros (v2 σ2 efs Hstep); inv_head_step. iFrame.
  iMod (time_interp_step with "Ht") as "$". iIntros "credit". by iApply "HΦ".
Qed.

(** Pure reductions *)
Local Ltac solve_exec_safe :=
  intros; destruct_and?; subst; do 3 eexists; econstructor; simpl; eauto with lia.
Local Ltac solve_exec_puredet :=
  simpl; intros; destruct_and?; inv_head_step; inv_bin_op_eval; done.
Local Ltac solve_pure_exec :=
  intros ?; apply nsteps_once, pure_base_step_pure_step;
    constructor; [solve_exec_safe | solve_exec_puredet].

Global Instance pure_rec e f xl erec erec' el :
  AsRec e f xl erec →
  TCForall AsVal el →
  Closed (f :b: xl +b+ []) erec →
  DoSubstL (f :: xl) (e :: el) erec erec' →
  PureExec True 1 (App e el) erec'.
Proof.
  rewrite /AsRec /DoSubstL=> -> /TCForall_Forall Hel ??. solve_pure_exec.
  eapply Forall_impl; [exact Hel|]. intros e' [v <-]. rewrite to_of_val; eauto.
Qed.

Close Scope nat_scope.

(** The comparisons ([BinOpOrd]) of two values that [val_cmp] compares (integers,
    Booleans, thin and wide pointers) are deterministic. *)
Lemma pure_ord op o v1 v2 c :
  bin_op_ord op = Some o → val_cmp v1 v2 = Some c →
  PureExec True 1 (BinOp op (MLit v1) (MLit v2)) (MLit (ord_result o c)).
Proof.
  intros Ho Hc _. apply nsteps_once, pure_base_step_pure_step. constructor.
  - intros σ. do 3 eexists. econstructor. by eapply BinOpOrd.
  - intros σ κ e' σ' efs Hstep. inv_head_step.
    match goal with H : bin_op_eval _ _ _ _ _ |- _ => inversion H; clear H; simplify_eq/= end;
      try congruence; done.
Qed.

Global Instance pure_le n1 n2 :
  PureExec True 1 (BinOp LeOp (MLit (VInt n1)) (MLit (VInt n2)))
                  (MLit (VBool (bool_decide (n1 ≤ n2)))).
Proof. rewrite -ord_result_le. by apply pure_ord. Qed.

Global Instance pure_lt n1 n2 :
  PureExec True 1 (BinOp LtOp (MLit (VInt n1)) (MLit (VInt n2)))
                  (MLit (VBool (bool_decide (n1 < n2)))).
Proof. rewrite -ord_result_lt. by apply pure_ord. Qed.

Global Instance pure_gt n1 n2 :
  PureExec True 1 (BinOp GtOp (MLit (VInt n1)) (MLit (VInt n2)))
                  (MLit (VBool (bool_decide (n1 > n2)%Z))).
Proof. rewrite -ord_result_gt. by apply pure_ord. Qed.

Global Instance pure_ge n1 n2 :
  PureExec True 1 (BinOp GeOp (MLit (VInt n1)) (MLit (VInt n2)))
                  (MLit (VBool (bool_decide (n1 >= n2)%Z))).
Proof. rewrite -ord_result_ge. by apply pure_ord. Qed.

Global Instance pure_cmp n1 n2 :
  PureExec True 1 (BinOp CmpOp (MLit (VInt n1)) (MLit (VInt n2))) (MLit (VInt (cmp_int n1 n2))).
Proof. rewrite -ord_result_cmp. by apply pure_ord. Qed.

(** The ordering comparisons of Booleans ([false < true]). *)
Global Instance pure_ord_bool op o b1 b2 :
  TCEq (bin_op_ord op) (Some o) →
  PureExec True 1 (BinOp op (MLit (VBool b1)) (MLit (VBool b2)))
    (MLit (ord_result o (Z.compare (bool_to_Z b1) (bool_to_Z b2)))).
Proof. rewrite TCEq_eq. intros. by apply pure_ord. Qed.

(** MiniRust's integer operations ([IntOp]), when they are not UB. *)
Lemma pure_int_op op it z1 z2 r :
  int_bin_op_eval op it z1 z2 = Some r →
  PureExec True 1 (BinOp (IntOp op it) (MLit (VInt z1)) (MLit (VInt z2)))
    (MLit (VInt (int_wrap it r))).
Proof.
  intros Hr _. apply nsteps_once, pure_base_step_pure_step. constructor.
  - intros σ. do 3 eexists. econstructor. by econstructor.
  - intros σ κ e' σ' efs Hstep. inv_head_step.
    match goal with H : bin_op_eval _ _ _ _ _ |- _ => inversion H; clear H; simplify_eq/= end.
    done.
Qed.

Global Instance pure_int_ovf op it z1 z2 :
  PureExec True 1 (BinOp (IntOvfOp op it) (MLit (VInt z1)) (MLit (VInt z2)))
    (MLit (int_ovf_result op it z1 z2)).
Proof.
  intros _. apply nsteps_once, pure_base_step_pure_step. constructor.
  - intros σ. do 3 eexists. econstructor. by econstructor.
  - intros σ κ e' σ' efs Hstep. inv_head_step.
    match goal with H : bin_op_eval _ _ _ _ _ |- _ => inversion H; clear H; simplify_eq/= end.
    done.
Qed.

(** [PtrOffsetFrom] without [inbounds] (no condition on the memory). *)
Lemma pure_offset_from nonneg l1 l2 :
  (nonneg = true → 0 ≤ ptr_distance false l1 l2) →
  PureExec True 1 (BinOp (OffsetFromOp false nonneg) (MLit (VPtr l1)) (MLit (VPtr l2)))
    (MLit (VInt (ptr_distance false l1 l2))).
Proof.
  intros Hnn _. apply nsteps_once, pure_base_step_pure_step. constructor.
  - intros σ. do 3 eexists. econstructor. by econstructor.
  - intros σ κ e' σ' efs Hstep. inv_head_step.
    match goal with H : bin_op_eval _ _ _ _ _ |- _ => inversion H; clear H; simplify_eq/= end.
    done.
Qed.

(** Whether the address of a pointer is a multiple of [a] ([AlignedOp]). *)
Global Instance pure_aligned l a :
  PureExec True 1 (BinOp AlignedOp (MLit (VPtr l)) (MLit (VInt a)))
    (MLit (VBool (bool_decide (a | l.2)%Z))).
Proof.
  intros _. apply nsteps_once, pure_base_step_pure_step. constructor.
  - intros σ. do 3 eexists. econstructor. by econstructor.
  - intros σ κ e' σ' efs Hstep. inv_head_step.
    match goal with H : bin_op_eval _ _ _ _ _ |- _ => inversion H; clear H; simplify_eq/= end.
    done.
Qed.

(** MiniRust's unary operators ([UnOp]), when they are not UB, and their result passes the
    check in every state (e.g. any operator but a transmutation, or a transmutation to a type
    without safe pointers). *)
Lemma pure_un_op op v v' :
  un_op_eval op v = Some v' → (∀ σ, un_op_check σ op v') →
  PureExec True 1 (UnOp op (MLit v)) (MLit v').
Proof.
  intros Hv Hc _. apply nsteps_once, pure_base_step_pure_step. constructor.
  - intros σ. do 3 eexists. econstructor; [done|apply Hc].
  - intros σ κ e' σ' efs Hstep. inv_head_step; [done|].
    match goal with H : vt_op_eval _ _ _ = Some _ |- _ => apply vt_op_eval_un_op in H end.
    by simplify_eq.
Qed.

Global Instance pure_ne_int n1 n2 :
  PureExec True 1 (BinOp NeOp (MLit (VInt n1)) (MLit (VInt n2)))
    (MLit (VBool (bool_decide (n1 ≠ n2)))).
Proof. rewrite -ord_result_ne. by apply pure_ord. Qed.

Lemma bool_to_Z_inj b1 b2 : bool_to_Z b1 = bool_to_Z b2 ↔ b1 = b2.
Proof. by destruct b1, b2. Qed.

Global Instance pure_ne_bool b1 b2 :
  PureExec True 1 (BinOp NeOp (MLit (VBool b1)) (MLit (VBool b2)))
    (MLit (VBool (bool_decide (b1 ≠ b2)))).
Proof.
  rewrite -(bool_decide_ext _ _ (not_iff_compat (bool_to_Z_inj b1 b2))) -ord_result_ne.
  by apply pure_ord.
Qed.

Global Instance pure_eq_int n1 n2 :
  PureExec True 1 (BinOp EqOp (MLit (VInt n1)) (MLit (VInt n2)))
    (MLit (VBool (bool_decide (n1 = n2)))).
Proof. rewrite -ord_result_eq. by apply pure_ord. Qed.

Global Instance pure_eq_bool b1 b2 :
  PureExec True 1 (BinOp EqOp (MLit (VBool b1)) (MLit (VBool b2)))
    (MLit (VBool (bool_decide (b1 = b2)))).
Proof. rewrite -(bool_decide_ext _ _ (bool_to_Z_inj b1 b2)) -ord_result_eq. by apply pure_ord. Qed.

(** The comparisons of thin pointers at valid addresses: by their addresses (MiniRust's
    [compare_ptr]). *)
Lemma pure_ord_ptr op o l1 l2 φ c :
  bin_op_ord op = Some o → (φ → ptr_valid l1 ∧ ptr_valid l2) →
  ord_result o (Z.compare l1.2 l2.2) = c →
  PureExec φ 1 (BinOp op (MLit (VPtr l1)) (MLit (VPtr l2))) (MLit c).
Proof.
  intros Ho Hv <- Hφ. destruct (Hv Hφ). apply (pure_ord _ o); [done|by apply addr_cmp_valid|done].
Qed.

Global Instance pure_ptr_ord op o l1 l2 :
  TCEq (bin_op_ord op) (Some o) →
  PureExec (ptr_valid l1 ∧ ptr_valid l2) 1 (BinOp op (MLit (VPtr l1)) (MLit (VPtr l2)))
    (MLit (ord_result o (Z.compare l1.2 l2.2))).
Proof. rewrite TCEq_eq. intros. by apply (pure_ord_ptr _ o). Qed.

Global Instance pure_ptr_eq l1 l2 :
  PureExec (ptr_valid l1 ∧ ptr_valid l2) 1 (BinOp EqOp (MLit (VPtr l1)) (MLit (VPtr l2)))
    (MLit (VBool (bool_decide (l1.2 = l2.2)))).
Proof. apply (pure_ord_ptr _ OrdEq); [done|done|]. apply ord_result_eq. Qed.

Global Instance pure_ptr_ne l1 l2 :
  PureExec (ptr_valid l1 ∧ ptr_valid l2) 1 (BinOp NeOp (MLit (VPtr l1)) (MLit (VPtr l2)))
    (MLit (VBool (bool_decide (l1.2 ≠ l2.2)))).
Proof. apply (pure_ord_ptr _ OrdNe); [done|done|]. apply ord_result_ne. Qed.

(** The comparisons of wide pointers with lengths: lexicographically by the address and the
    length. *)
Global Instance pure_wptr_ord op o l1 l2 n1 n2 :
  TCEq (bin_op_ord op) (Some o) →
  PureExec (ptr_valid l1 ∧ ptr_valid l2) 1
    (BinOp op (MLit (VWPtr l1 (VMLen n1))) (MLit (VWPtr l2 (VMLen n2))))
    (MLit (ord_result o (match Z.compare l1.2 l2.2 with Eq => Z.compare n1 n2 | c => c end))).
Proof.
  rewrite TCEq_eq. intros ? [??]. apply pure_ord; [done| |done].
  cbn [val_cmp meta_cmp]. rewrite addr_cmp_valid //=. by destruct (l1.2 ?= l2.2).
Qed.

(** The wide pointers at a raw pointer type (not checked). *)
Global Instance pure_wide_len k l n :
  PureExec True 1 (BinOp (ConstructWideOp (PTRaw k)) (MLit (VPtr l)) (MLit (VInt n)))
    (MLit (VWPtr l (VMLen n))).
Proof.
  intros _. apply nsteps_once, pure_base_step_pure_step. constructor.
  - intros σ. do 3 eexists. econstructor. by econstructor.
  - solve_exec_puredet.
Qed.

Global Instance pure_wide_vt k l vt :
  PureExec True 1 (BinOp (ConstructWideOp (PTRaw k)) (MLit (VPtr l)) (MLit (VPtr vt)))
    (MLit (VWPtr l (VMVt vt))).
Proof.
  intros _. apply nsteps_once, pure_base_step_pure_step. constructor.
  - intros σ. do 3 eexists. econstructor. by econstructor.
  - solve_exec_puredet.
Qed.

(** The address and the metadata of a pointer ([GetThinPointer], [GetMetadata]). *)
Global Instance pure_thin_ptr l : PureExec True 1 (UnOp ThinPtrOp (MLit (VPtr l))) (MLit (VPtr l)).
Proof. by apply pure_un_op. Qed.
Global Instance pure_thin_wptr l m :
  PureExec True 1 (UnOp ThinPtrOp (MLit (VWPtr l m))) (MLit (VPtr l)).
Proof. by apply pure_un_op. Qed.
Global Instance pure_meta_thin l : PureExec True 1 (UnOp MetaOp (MLit (VPtr l))) (MLit (VTuple [])).
Proof. by apply pure_un_op. Qed.
Global Instance pure_meta_len l n :
  PureExec True 1 (UnOp MetaOp (MLit (VWPtr l (VMLen n)))) (MLit (VInt n)).
Proof. by apply pure_un_op. Qed.
Global Instance pure_meta_vt l vt :
  PureExec True 1 (UnOp MetaOp (MLit (VWPtr l (VMVt vt)))) (MLit (VPtr vt)).
Proof. by apply pure_un_op. Qed.

Global Instance pure_mult z1 z2 :
  PureExec True 1 (BinOp MultOp (MLit $ VInt z1) (MLit $ VInt z2)) (MLit $ VInt $ z1 * z2).
Proof. solve_pure_exec. Qed.

Global Instance pure_offset l z  :
  PureExec True 1 (BinOp OffsetOp (MLit $ VPtr l) (MLit $ VInt z)) (MLit $ VPtr $ l +ₗ z).
Proof. solve_pure_exec. Qed.

Global Instance pure_case i e el :
  PureExec (0 ≤ i ∧ el !! (Z.to_nat i) = Some e) 1 (Case (MLit $ VInt i) el) e | 10.
Proof. solve_pure_exec. Qed.

Global Instance pure_if b e1 e2 :
  PureExec True 1 (If (MLit (VBool b)) e1 e2) (if b then e1 else e2) | 1.
Proof. destruct b; solve_pure_exec. Qed.

(** [assume #true] (MiniRust's [Assume] intrinsic, when the condition holds). *)
Global Instance pure_assume :
  PureExec True 1 (assume (MLit (VBool true))) (MLit unitV).
Proof. rewrite /assume. apply (pure_if true). Qed.

(** [Abort] steps to itself ([AbortS]). *)
Global Instance pure_abort : PureExec True 1 Abort Abort.
Proof. solve_pure_exec. Qed.

Lemma wp_nd_int E :
  {{{ True }}} NdInt @ E
  {{{ z, RET MLitV (VInt z); True }}}.
Proof.
  iIntros (? _) "Φ". iApply wp_lift_atomic_base_step_no_fork; auto.
  iIntros (σ1 stepcnt κ κs n') "[σ t] !>"; iSplit. { unshelve auto. apply 0. }
  iNext; iIntros (v2 σ2 efs Hstep); inv_head_step.
  iMod (time_interp_step with "t") as "$". iFrame "σ". iIntros "credit".
  by iDestruct ("Φ" with "[//]") as "$".
Qed.

(** [PtrOffset { inbounds: true }]: the resource [P] shows that the range between [l] and
    [l +ₗ z] is live ([signed_deref]). *)
Lemma wp_offset_inb E P l z :
  (∀ σ, heap_ctx σ -∗ P -∗ ⌜signed_deref (loc_alive σ) l z⌝) →
  {{{ P }}} BinOp OffsetInbOp (MLit (VPtr l)) (MLit (VInt z)) @ E
  {{{ RET MLitV (VPtr (l +ₗ z)); P }}}.
Proof.
  iIntros (Halive Φ) "HP HΦ". iApply wp_lift_atomic_base_step_no_fork; auto.
  iIntros (σ1 stepcnt κ κs n') "[σ t] !>".
  iDestruct (Halive with "σ HP") as %Hd. iSplit.
  { iPureIntro. do 4 eexists. econstructor. by econstructor. }
  iNext; iIntros (v2 σ2 efs Hstep); inv_head_step.
  iMod (time_interp_step with "t") as "$". iFrame "σ". iIntros "credit".
  inv_bin_op_eval. iModIntro. iSplit; [done|]. by iApply "HΦ".
Qed.

(** [PtrOffsetFrom { inbounds: true, nonneg }]: [P] shows that the range between the
    pointers is live. *)
Lemma wp_offset_from_inb E P nonneg l1 l2 :
  int_in_range isize (ptr_distance true l1 l2) →
  (nonneg = true → 0 ≤ ptr_distance true l1 l2) →
  (∀ σ, heap_ctx σ -∗ P -∗ ⌜signed_deref (loc_alive σ) l1 (- ptr_distance true l1 l2) ∧
    signed_deref (loc_alive σ) l2 (ptr_distance true l1 l2)⌝) →
  {{{ P }}} BinOp (OffsetFromOp true nonneg) (MLit (VPtr l1)) (MLit (VPtr l2)) @ E
  {{{ RET MLitV (VInt (ptr_distance true l1 l2)); P }}}.
Proof.
  iIntros (Hr Hnn Halive Φ) "HP HΦ". iApply wp_lift_atomic_base_step_no_fork; auto.
  iIntros (σ1 stepcnt κ κs n') "[σ t] !>".
  iDestruct (Halive with "σ HP") as %[Hd1 Hd2]. iSplit.
  { iPureIntro. do 4 eexists. econstructor. by econstructor. }
  iNext; iIntros (v2 σ2 efs Hstep); inv_head_step.
  iMod (time_interp_step with "t") as "$". iFrame "σ". iIntros "credit".
  match goal with H : bin_op_eval _ _ _ _ _ |- _ => inversion H; clear H; simplify_eq/= end.
  iModIntro. iSplit; [done|]. by iApply "HΦ".
Qed.

(** The equality of two pointers to allocated bytes is that of the locations: the blocks
    are disjoint ([heap_ctx_addr_ne]). *)
Lemma wp_eq_loc E (l1 : loc) (l2: loc) b1 b2 P Φ :
  (P -∗ ▷ l1 ↦b [b1]) →
  (P -∗ ▷ l2 ↦b [b2]) →
  (P -∗ ▷ Φ (MLitV (VBool (bool_decide (l1 = l2))))) →
  P -∗ WP BinOp EqOp (MLit (VPtr l1)) (MLit (VPtr l2)) @ E {{ Φ }}.
Proof.
  iIntros (Hl1 Hl2 Hpost) "HP".
  iApply wp_lift_atomic_base_step_no_fork; [done|].
  iIntros (σ1 stepcnt κ κs n') "[Hσ1 Ht]".
  iMod (time_interp_step with "Ht") as "$".
  iAssert (▷ ⌜ptr_valid l1⌝ ∧ ▷ ⌜ptr_valid l2⌝ ∧ (heap_ctx σ1 ∗ P))%I with "[Hσ1 HP]"
    as "(Hv1 & Hv2 & Hσ1 & HP)".
  { iSplit; [|iSplit; [|iFrame]].
    - iDestruct (Hl1 with "HP") as "H". iDestruct (heap_ctx_ptr_valid with "Hσ1") as "Hv".
      iNext. by iApply "Hv".
    - iDestruct (Hl2 with "HP") as "H". iDestruct (heap_ctx_ptr_valid with "Hσ1") as "Hv".
      iNext. by iApply "Hv". }
  iMod "Hv1" as %Hv1. iMod "Hv2" as %Hv2.
  iModIntro. iSplitR.
  { iPureIntro. repeat eexists. econstructor. eapply BinOpOrd; [done|]. by apply addr_cmp_valid. }
  iAssert ((▷ l1 ↦b [b1]) ∧ (▷ l2 ↦b [b2]) ∧ ▷ Φ (MLitV (VBool (bool_decide (l1 = l2)))))%I
    with "[HP]" as "HP".
  { iSplit; last iSplit; [by iApply Hl1|by iApply Hl2|by iApply Hpost]. }
  clear Hl1 Hl2. iNext. iIntros (e2 σ2 efs Hs) "£".
  inv_head_step. inv_bin_op_eval. iSplitR=>//.
  match goal with H : addr_cmp _ _ = Some _ |- _ => rewrite addr_cmp_valid // in H; injection H as <- end.
  iDestruct "Hσ1" as (hF) "(HB & HhF & %REL & ato)".
  iAssert (⌜is_Some (σ2.(st_mem) !! l1)⌝ ∧ ⌜is_Some (σ2.(st_mem) !! l2)⌝ ∧
    (heap_maps_ctx σ2.(st_mem) ∗ Φ (MLitV (VBool (bool_decide (l1 = l2))))))%I
    with "[HB HP]" as "(%H1 & %H2 & HB & HΦ)".
  { iSplit; [|iSplit].
    - iDestruct "HP" as "[Hl _]".
      iDestruct (bytes_ctx_lookup with "HB Hl") as %[[ls [? _]] _]. by eauto.
    - iDestruct "HP" as "[_ [Hl _]]".
      iDestruct (bytes_ctx_lookup with "HB Hl") as %[[ls [? _]] _]. by eauto.
    - iFrame "HB". iDestruct "HP" as "[_ [_ $]]". }
  have -> : bool_decide ((l1.2 ?= l2.2) = Eq) = bool_decide (l1 = l2).
  { apply bool_decide_ext. rewrite Z.compare_eq_iff.
    destruct l1 as [b1' a1], l2 as [b2' a2]; simpl in *. split; [|by intros [= _ ->]].
    intros <-. f_equal. destruct REL as [Hdisj _]. by eapply (Hdisj _ _ a1). }
  iFrame "HΦ". iExists hF. by iFrame.
Qed.

(** Proof rules for working on the n-ary argument list. *)
Lemma wp_app_ind E f (el : list expr) (Ql : vec (val → iProp Σ) (length el)) vs Φ :
  AsVal f →
  ([∗ list] eQ ∈ zip el Ql, WP eQ.1 @ E {{ eQ.2 }}) -∗
    (∀ vl : vec val (length el), ([∗ list] vQ ∈ zip vl Ql, vQ.2 $ vQ.1) -∗
                    WP App f (of_val <$> vs ++ vl) @ E {{ Φ }}) -∗
    WP App f ((of_val <$> vs) ++ el) @ E {{ Φ }}.
Proof.
  intros [vf <-]. revert vs Ql.
  induction el as [|e el IH]=>/= vs Ql; inv_vec Ql; simpl.
  - iIntros "_ H". iSpecialize ("H" $! [#]). rewrite !app_nil_r /=. by iApply "H".
  - iIntros (Q Ql) "[He Hl] HΦ".
    change (App (of_val vf) ((of_val <$> vs) ++ e :: el))
      with (fill_item (AppRCtx vf vs el) e).
    iApply wp_bind. iApply (wp_wand with "He"). iIntros (v) "HQ /=".
    rewrite cons_middle (assoc app) -(fmap_app _ _ [v]).
    iApply (IH _ _ with "Hl"). iIntros "* Hvl". rewrite -assoc.
    iApply ("HΦ" $! (v:::vl)). iFrame.
Qed.

Lemma wp_app_vec E f el (Ql : vec (val → iProp Σ) (length el)) Φ :
  AsVal f →
  ([∗ list] eQ ∈ zip el Ql, WP eQ.1 @ E {{ eQ.2 }}) -∗
    (∀ vl : vec val (length el), ([∗ list] vQ ∈ zip vl Ql, vQ.2 $ vQ.1) -∗
                    WP App f (of_val <$> (vl : list val)) @ E {{ Φ }}) -∗
    WP App f el @ E {{ Φ }}.
Proof. iIntros (Hf). by iApply (wp_app_ind _ _ _ _ []). Qed.

Lemma wp_app (Ql : list (val → iProp Σ)) E f el Φ :
  length Ql = length el → AsVal f →
  ([∗ list] eQ ∈ zip el Ql, WP eQ.1 @ E {{ eQ.2 }}) -∗
    (∀ vl : list val, ⌜length vl = length el⌝ -∗
            ([∗ list] k ↦ vQ ∈ zip vl Ql, vQ.2 $ vQ.1) -∗
             WP App f (of_val <$> (vl : list val)) @ E {{ Φ }}) -∗
    WP App f el @ E {{ Φ }}.
Proof.
  iIntros (Hlen Hf) "Hel HΦ". rewrite -(vec_to_list_to_vec Ql).
  generalize (list_to_vec Ql). rewrite Hlen. clear Hlen Ql=>Ql.
  iApply (wp_app_vec with "Hel"). iIntros (vl) "Hvl".
  iApply ("HΦ" with "[%] Hvl"). by rewrite length_vec_to_list.
Qed.

Close Scope nat_scope.

(** * The MiniRust layer *)

Local Ltac heap_split :=
  iDestruct "Hσ" as (hF) "(HB & HhF & %REL & ato)".

(** ** Value-level expressions *)
Global Instance pure_mk_tuple (vs : list Value) :
  PureExec True 1 (MkTuple (MLit <$> vs)) (MLit (VTuple vs)).
Proof.
  intros _. apply nsteps_once, pure_base_step_pure_step. constructor.
  - intros σ. do 3 eexists. constructor.
    apply Forall2_fmap_l, Forall_Forall2_diag, Forall_true. done.
  - intros ????? Hstep. inv_head_step.
    match goal with H : Forall2 _ _ ?vs' |- _ =>
      rename H into Hvs; rename vs' into ws; assert (ws = vs) as -> end;
      [|done].
    revert ws Hvs. induction vs as [|v vs IH]; intros ws Hvs;
      inversion Hvs; simplify_eq/=; [done|]. f_equal. by apply IH.
Qed.

(** The binding step of an array repeat ([array_repeat]): the value is substituted for each
    of the [n] copies. *)
Lemma pure_array_repeat_bind n w :
  PureExec True 1 (App (Rec BAnon [BNamed "_r"] (MkTuple (replicate n (Var "_r")))) [MLit w])
    (MkTuple (replicate n (MLit w))).
Proof.
  apply (pure_rec _ BAnon [BNamed "_r"] (MkTuple (replicate n (Var "_r"))));
    [done|by constructor; [exists (MLitV w)|constructor]|apply _|].
  assert (map (subst "_r" (MLit w)) (replicate n (Var "_r")) = replicate n (MLit w)) as Hm.
  { induction n as [|n IH]; [done|]. simpl. by rewrite IH. }
  rewrite /DoSubstL /=. change (subst "_r" (MLit w) (MkTuple ?el)) with (MkTuple (map (subst "_r" (MLit w)) el)).
  by rewrite Hm.
Qed.

Local Ltac solve_pure_exec' :=
  intros ?; apply nsteps_once, pure_base_step_pure_step;
    constructor; [intros; destruct_and?; subst; do 3 eexists; econstructor; eauto
                 |intros; inv_head_step; done].

Global Instance pure_proj i vs v :
  PureExec (vs !! i = Some v) 1 (Proj i (MLit (VTuple vs))) (MLit v).
Proof.
  intros ?. apply nsteps_once, pure_base_step_pure_step. constructor.
  - intros σ. do 3 eexists. by econstructor.
  - intros ????? Hstep. inv_head_step. by simplify_eq.
Qed.

Global Instance pure_mk_variant t v :
  PureExec True 1 (MkVariant t (MLit v)) (MLit (VVariant t v)).
Proof. solve_pure_exec'. Qed.

Global Instance pure_mk_union fs chs sz al i o fm v :
  PureExec (fs !! i = Some (o, fm) ∧ val_wf fm v) 1 (MkUnion (MUnion fs chs sz al) i (MLit v))
    (MLit (VUnion (union_chunks chs (list_inserts o (encode_value fm v) (replicate sz Uninit))))).
Proof.
  intros [??]. apply nsteps_once, pure_base_step_pure_step. constructor.
  - intros σ. do 3 eexists. by econstructor.
  - intros ????? Hstep. inv_head_step. by simplify_eq.
Qed.

(** [GetDiscr] at a location aligned to the enum unfolds into the expression of the
    discriminator ([discr_expr]); its WP rules are in [lang/proofmode.v]. *)
Global Instance pure_get_discr vars d sz al l :
  PureExec (loc_aligned l al) 1 (GetDiscr (MEnum vars d sz al) (MLit (VPtr l))) (discr_expr d l).
Proof. solve_pure_exec'. Qed.

Global Instance pure_variant_tag t v :
  PureExec True 1 (VariantTag (MLit (VVariant t v))) (MLit (VInt t)).
Proof. solve_pure_exec'. Qed.

Global Instance pure_variant_data t v :
  PureExec True 1 (VariantData (MLit (VVariant t v))) (MLit v).
Proof. solve_pure_exec'. Qed.

(** ** Allocation and deallocation of bytes *)
(** An allocation returns a fresh, aligned, valid range of addresses ([ptr_valid_range]),
    with the token of its alignment ([alloc_align], needed by [Free]); one for which there is
    no free range does not return ([AllocOomS]). The size must be an [isize]. *)
Lemma wp_alloc_bytes E (n a : Z) :
  0 < n → int_in_range isize n → is_pow2 (Z.to_nat a) → 0 < a →
  {{{ True }}} Alloc (MLit $ VInt n) (MLit $ VInt a) @ E
  {{{ l (sz: nat), RET MLitV (VPtr l); ⌜n = sz⌝ ∗ ⌜loc_aligned l (Z.to_nat a)⌝ ∗
      ⌜ptr_valid_range l sz⌝ ∗ †l…sz ∗ alloc_align l (Z.to_nat a) ∗ l ↦b replicate sz Uninit }}}.
Proof.
  iIntros (???? Φ) "_ HΦ". iLöb as "IH". iApply wp_lift_base_step; [done|].
  iIntros (σ1 stepcnt κ κs n') "[Hσ Ht]". iApply fupd_mask_intro; [set_solver|].
  iIntros "Hclose". iSplit.
  { iPureIntro. destruct (decide (∃ l, alloc_ok σ1 n a l)) as [[l Hl]|].
    - eexists _, _, _, _. by apply AllocS.
    - eexists _, _, _, _. by apply AllocOomS. }
  iNext; iIntros (e2 σ2 efs Hstep) "credit". iMod "Hclose" as "_". inv_head_step.
  - match goal with H : alloc_ok _ _ _ _ |- _ => destruct H as (? & ? & ? & ? & ? & ? & ? & ?) end.
    iMod (heap_alloc_bytes _ _ _ (Z.to_nat a) with "Hσ") as "[$ Hl]"; [done..|].
    iMod (time_interp_step with "Ht") as "$". iModIntro. iSplit; [|done].
    iApply wp_value. iApply ("HΦ" $! _ (Z.to_nat n)). iFrame. iPureIntro.
    split_and!; [lia|done|done].
  - iMod (time_interp_step with "Ht") as "Ht". iModIntro. iFrame "Hσ Ht".
    iSplitL; [|done]. iApply "IH". by iNext.
Qed.

Lemma wp_free_bytes E (n a : Z) l bs :
  ↑naN ⊆ E → n = length bs → is_pow2 (Z.to_nat a) → 0 < a →
  {{{ ▷ l ↦b bs ∗ ▷ †l…(length bs) ∗ alloc_align l (Z.to_nat a) }}}
    Free (MLit $ VInt n) (MLit $ VInt a) (MLit $ VPtr l) @ E
  {{{ RET MLitV unitV; True }}}.
Proof.
  iIntros (???? Φ) "(>Hmt & >Hf & #Ha) HΦ". iApply wp_lift_atomic_base_step_no_fork; auto.
  iIntros (σ1 stepcnt κ κs n') "[Hσ Ht]".
  iDestruct (heap_align_lookup with "Hσ Ha") as %?.
  iMod (heap_free_bytes _ _ _ n with "Hσ Hmt Hf") as "(% & % & Hσ)"=>//.
  iMod (time_interp_step with "Ht") as "$".
  iModIntro; iSplit; first by iPureIntro; do 4 eexists; eapply FreeS.
  iNext; iIntros (v2 σ2 efs Hstep); inv_head_step. iIntros "credit".
  iModIntro; iSplit=> //. iFrame. iApply "HΦ"; auto.
Qed.

(** ** Function pointers *)
(** [&ᶠ (rec: f xl := e)]: a new function allocation of the closure, at a valid address. An
    allocation for which there is no address does not return ([FnAllocOomS]). *)
Lemma wp_fn_alloc E f xl e `{Hc : !Closed (f :b: xl +b+ []) e} :
  {{{ True }}} FnAlloc (Rec f xl e) @ E
  {{{ l, RET MLitV (VPtr l); ⌜ptr_valid l⌝ ∗ l ↦ᶠ RecV f xl e }}}.
Proof.
  iIntros (Φ) "_ HΦ". iLöb as "IH". iApply wp_lift_base_step; [done|].
  iIntros (σ1 stepcnt κ κs n') "[Hσ Ht]". iApply fupd_mask_intro; [set_solver|].
  iIntros "Hclose". iSplit.
  { iPureIntro. destruct (decide (∃ a, fn_addr_ok σ1 a)) as [[a Ha]|].
    - eexists _, _, _, _. apply (FnAllocS _ _ _ _ (fresh_block σ1) a); [|done].
      apply fresh_block_unused.
    - eexists _, _, _, _. by apply FnAllocOomS. }
  iNext; iIntros (e2 σ2 efs Hstep) "credit". iMod "Hclose" as "_". inv_head_step.
  - match goal with H : Closed _ e |- _ => assert (H = Hc) as -> by apply proof_irrel end.
    match goal with Ha : fn_addr_ok _ ?a |- _ => have [Hv _] := Ha end.
    iMod (heap_fn_alloc with "Hσ") as "[$ Hf]"; [done..|].
    iMod (time_interp_step with "Ht") as "$". iModIntro. iSplit; [|done].
    iApply wp_value. iApply "HΦ". iFrame. iPureIntro. move: Hv. by rewrite /ptr_valid /ptr_valid_range.
  - iMod (time_interp_step with "Ht") as "Ht". iModIntro. iFrame "Hσ Ht".
    iSplitL; [|done]. iApply "IH". by iNext.
Qed.

(** A new function allocation is at a different address than an existing one [l0] (so
    [&ᶠ f == &ᶠ f] is [false]). *)
Lemma wp_fn_alloc_ne E f xl e `{Hc : !Closed (f :b: xl +b+ []) e} l0 f0 :
  {{{ l0 ↦ᶠ f0 }}} FnAlloc (Rec f xl e) @ E
  {{{ l, RET MLitV (VPtr l); ⌜ptr_valid l ∧ l.2 ≠ l0.2⌝ ∗ l ↦ᶠ RecV f xl e }}}.
Proof.
  iIntros (Φ) "#Hf0 HΦ". iLöb as "IH". iApply wp_lift_base_step; [done|].
  iIntros (σ1 stepcnt κ κs n') "[Hσ Ht]". iApply fupd_mask_intro; [set_solver|].
  iDestruct (heap_fn_lookup with "Hσ Hf0") as %Hl0.
  iIntros "Hclose". iSplit.
  { iPureIntro. destruct (decide (∃ a, fn_addr_ok σ1 a)) as [[a Ha]|].
    - eexists _, _, _, _. apply (FnAllocS _ _ _ _ (fresh_block σ1) a); [|done].
      apply fresh_block_unused.
    - eexists _, _, _, _. by apply FnAllocOomS. }
  iNext; iIntros (e2 σ2 efs Hstep) "credit". iMod "Hclose" as "_". inv_head_step.
  - match goal with H : Closed _ e |- _ => assert (H = Hc) as -> by apply proof_irrel end.
    match goal with Ha : fn_addr_ok _ ?a |- _ => have [Hv [_ Hne]] := Ha end.
    iMod (heap_fn_alloc with "Hσ") as "[$ Hf]"; [done..|].
    iMod (time_interp_step with "Ht") as "$". iModIntro. iSplit; [|done].
    iApply wp_value. iApply "HΦ". iFrame. iPureIntro. split.
    + move: Hv. by rewrite /ptr_valid /ptr_valid_range.
    + simpl. intros ->. by eapply Hne.
  - iMod (time_interp_step with "Ht") as "Ht". iModIntro. iFrame "Hσ Ht".
    iSplitL; [|done]. iApply "IH". by iNext.
Qed.

(** [*ᶠ #l]: the closure of the function allocation at [l]. *)
Lemma wp_fn_load E l f :
  {{{ l ↦ᶠ f }}} FnLoad (MLit (VPtr l)) @ E {{{ RET f; True }}}.
Proof.
  iIntros (Φ) "Hf HΦ". iApply wp_lift_atomic_base_step_no_fork; auto.
  iIntros (σ1 stepcnt κ κs n') "[Hσ Ht] !>".
  iDestruct (heap_fn_lookup with "Hσ Hf") as %Hl.
  iSplit. { iPureIntro. eexists _, _, _, _. by apply FnLoadS. }
  iNext; iIntros (e2 σ2 efs Hstep) "credit"; inv_head_step.
  iMod (time_interp_step with "Ht") as "$". iModIntro. iSplit; [done|].
  iFrame "Hσ". by iApply "HΦ".
Qed.

(** The equality of two function pointers is that of the allocations: different functions
    have different addresses ([heap_fn_addr_ne]). *)
Lemma wp_fn_eq_loc E l1 l2 f1 f2 Φ :
  l1 ↦ᶠ f1 -∗ l2 ↦ᶠ f2 -∗ ▷ Φ (MLitV (VBool (bool_decide (l1 = l2)))) -∗
  WP BinOp EqOp (MLit (VPtr l1)) (MLit (VPtr l2)) @ E {{ Φ }}.
Proof.
  iIntros "#Hf1 #Hf2 HΦ". iApply wp_lift_atomic_base_step_no_fork; [done|].
  iIntros (σ1 stepcnt κ κs n') "[Hσ1 Ht]".
  iDestruct (heap_fn_addr_ne with "Hσ1 Hf1 Hf2") as %Hne.
  iDestruct (heap_fn_valid with "Hσ1 Hf1") as %?.
  iDestruct (heap_fn_valid with "Hσ1 Hf2") as %?.
  iMod (time_interp_step with "Ht") as "$".
  iModIntro. iSplitR.
  { iPureIntro. repeat eexists. econstructor. eapply BinOpOrd; [done|]. by apply addr_cmp_valid. }
  iNext. iIntros (e2 σ2 efs Hs) "£".
  inv_head_step. inv_bin_op_eval. iSplitR=>//.
  match goal with H : addr_cmp _ _ = Some _ |- _ => rewrite addr_cmp_valid // in H; injection H as <- end.
  have -> : bool_decide ((l1.2 ?= l2.2) = Eq) = bool_decide (l1 = l2).
  { apply bool_decide_ext. rewrite Z.compare_eq_iff. split; [by intros []%Hne|by intros ->]. }
  by iFrame.
Qed.

(** ** Vtables *)
Local Instance VPtr_inj : Inj (=) (=) VPtr.
Proof. by intros ?? [=]. Qed.

(** [VtAlloc sz al (ms)]: a new vtable, at a valid address. A vtable for which there is no
    address does not return ([VtAllocOomS]). *)
Lemma wp_vt_alloc E sz al ms :
  is_pow2 al → Nat.divide al sz →
  {{{ True }}} VtAlloc sz al (MLit (VTuple (VPtr <$> ms))) @ E
  {{{ l, RET MLitV (VPtr l); ⌜ptr_valid l⌝ ∗ l ↦ᵛᵗ VTable sz al ms }}}.
Proof.
  iIntros (Hal Hsz Φ) "_ HΦ". iLöb as "IH". iApply wp_lift_base_step; [done|].
  iIntros (σ1 stepcnt κ κs n') "[Hσ Ht]". iApply fupd_mask_intro; [set_solver|].
  iIntros "Hclose". iSplit.
  { iPureIntro. destruct (decide (∃ a, fn_addr_ok σ1 a)) as [[a Ha]|].
    - eexists _, _, _, _. apply (VtAllocS _ _ _ (fresh_block σ1) a); [done|done| |done].
      apply fresh_block_unused.
    - eexists _, _, _, _. by apply VtAllocOomS. }
  iNext; iIntros (e2 σ2 efs Hstep) "credit". iMod "Hclose" as "_". inv_head_step.
  - match goal with Ha : fn_addr_ok _ ?a |- _ => have [Hv _] := Ha end.
    iMod (heap_vt_alloc with "Hσ") as "[$ Hf]"; [done..|].
    iMod (time_interp_step with "Ht") as "$". iModIntro. iSplit; [|done].
    iApply wp_value. iApply "HΦ". iFrame. iPureIntro. move: Hv. by rewrite /ptr_valid /ptr_valid_range.
  - iMod (time_interp_step with "Ht") as "Ht". iModIntro. iFrame "Hσ Ht".
    iSplitL; [|done]. iApply "IH". by iNext.
Qed.

(** [wp_vt_alloc] with a registry keyed by blocks of the function heap: the invariant [N]
    holds a set [X] of such blocks (each with a persistent points-to of the function heap) and
    [R X]; at the step of the allocation the new block is not in [X], and the persistent
    update adds it to the registry, giving [Q l]. *)
Lemma wp_vt_alloc_inv E N (R : gset minirust.block → iProp Σ) (Q : loc → iProp Σ) sz al ms :
  ↑N ⊆ E → is_pow2 al → Nat.divide al sz →
  {{{ inv N (∃ X, R X ∗ [∗ set] b ∈ X, ∃ e : Z * fn_entry, b ↪[heap_fns_name]□ e) ∗
      □ (∀ X l, R X -∗ ⌜l.1 ∉ X⌝ -∗ l ↦ᵛᵗ VTable sz al ms ==∗ R ({[l.1]} ∪ X) ∗ Q l) }}}
    VtAlloc sz al (MLit (VTuple (VPtr <$> ms))) @ E
  {{{ l, RET MLitV (VPtr l); ⌜ptr_valid l⌝ ∗ l ↦ᵛᵗ VTable sz al ms ∗ Q l }}}.
Proof.
  iIntros (HN Hal Hsz Φ) "#[Inv Upd] HΦ". iLöb as "IH". iApply wp_lift_base_step; [done|].
  iIntros (σ1 stepcnt κ κs n') "[Hσ Ht]".
  iInv N as (X) "[R >#Hb]" "Hcl".
  iAssert ⌜∀ b, σ1.(st_fns) !! b = None → b ∉ X⌝%I as %HX.
  { iIntros (b Hb Hin). iDestruct (big_sepS_elem_of with "Hb") as (e) "He"; [done|].
    iDestruct (heap_fe_lookup with "Hσ He") as %He. iPureIntro. congruence. }
  iApply fupd_mask_intro; [set_solver|]. iIntros "Hclose". iSplit.
  { iPureIntro. destruct (decide (∃ a, fn_addr_ok σ1 a)) as [[a Ha]|].
    - eexists _, _, _, _. apply (VtAllocS _ _ _ (fresh_block σ1) a); [done|done| |done].
      apply fresh_block_unused.
    - eexists _, _, _, _. by apply VtAllocOomS. }
  iNext; iIntros (e2 σ2 efs Hstep) "credit". iMod "Hclose" as "_". inv_head_step.
  - match goal with Ha : fn_addr_ok _ ?a |- _ => have [Hv _] := Ha end.
    match goal with Hu : block_unused _ ?b |- _ => have Hb' := HX b (proj2 (proj2 Hu)) end.
    iMod (heap_vt_alloc with "Hσ") as "[$ #Hf]"; [done..|].
    iMod ("Upd" with "R [] Hf") as "[R Q]"; [by iPureIntro|].
    iMod ("Hcl" with "[R]") as "_".
    { iNext. iExists _. iFrame "R". rewrite big_sepS_insert; [|done]. iFrame "Hb".
      iExists _. iExact "Hf". }
    iMod (time_interp_step with "Ht") as "$". iModIntro. iSplit; [|done].
    iApply wp_value. iApply "HΦ". iFrame "Hf Q". iPureIntro. move: Hv. by rewrite /ptr_valid /ptr_valid_range.
  - iMod ("Hcl" with "[R]") as "_". { iNext. iExists X. by iFrame "R Hb". }
    iMod (time_interp_step with "Ht") as "Ht". iModIntro. iFrame "Hσ Ht".
    iSplitL; [|done]. iApply ("IH" with "HΦ").
Qed.

(** The operators that read the vtable at [l] ([SizeOfOp], [AlignOfOp] of a layout with a
    trait object, [VtMethodOp i]). *)
Lemma wp_vt_op E l vt op v v' :
  vt_op_eval (λ l', if decide (l' = l) then Some vt else None) op v = Some v' →
  {{{ l ↦ᵛᵗ vt }}} UnOp op (MLit v) @ E {{{ RET MLitV v'; True }}}.
Proof.
  iIntros (Hop Φ) "Hv HΦ". iApply wp_lift_atomic_base_step_no_fork; auto.
  iIntros (σ1 stepcnt κ κs n') "[Hσ Ht] !>".
  iDestruct (heap_vt_lookup with "Hσ Hv") as %Hl.
  have Hop' : vt_op_eval (vt_lookup σ1) op v = Some v'.
  { revert Hop. apply vt_op_eval_mono. intros l' t. case_decide; [|done]. intros [= <-]. by subst. }
  iSplit. { iPureIntro. eexists _, _, _, _. by apply UnOpVtS. }
  iNext; iIntros (e2 σ2 efs Hstep) "credit"; inv_head_step.
  - exfalso. have := vt_op_eval_un_op _ _ _ _ Hop'. intros; congruence.
  - iMod (time_interp_step with "Ht") as "$". iModIntro. iSplit; [done|].
    iFrame "Hσ". by iApply "HΦ".
Qed.

Lemma wp_vt_size E l vt :
  {{{ l ↦ᵛᵗ vt }}} UnOp (SizeOfOp LSDyn) (MLit (VPtr l)) @ E
  {{{ RET MLitV (VInt (Z.of_nat vt.(vt_size))); True }}}.
Proof. apply wp_vt_op. by rewrite /= decide_True. Qed.

Lemma wp_vt_align E l vt :
  {{{ l ↦ᵛᵗ vt }}} UnOp (AlignOfOp LSDyn) (MLit (VPtr l)) @ E
  {{{ RET MLitV (VInt (Z.of_nat vt.(vt_align))); True }}}.
Proof. apply wp_vt_op. by rewrite /= decide_True. Qed.

Lemma wp_vt_method E l vt i m :
  vt.(vt_methods) !! i = Some m →
  {{{ l ↦ᵛᵗ vt }}} UnOp (VtMethodOp i) (MLit (VPtr l)) @ E {{{ RET MLitV (VPtr m); True }}}.
Proof. intros Hm. apply wp_vt_op. by rewrite /= decide_True /= ?Hm. Qed.

(** ** Typed loads *)
(** The check of a value [v] loaded at [m] ([check_value]) in the heap of the step that reads
    it: from [P] and the heap interpretation, at the mask [E] of the load; gives back [Q]. *)
Definition check_upd (E : coPset) (m : mty) (v : Value) (P Q : iProp Σ) : iProp Σ :=
  ∀ σ, P -∗ heap_ctx σ ={E}=∗ ⌜check_value σ m v⌝ ∗ heap_ctx σ ∗ Q.

Lemma check_upd_pure E m v P : (∀ σ, check_value σ m v) → ⊢ check_upd E m v P P.
Proof. iIntros (Hc σ) "P σ !>". iSplit; [iPureIntro; apply Hc|]. iFrame. Qed.

(** The same for the bytes [bs] copied at [m] by a [MemCopy] ([bytes_check]). *)
Definition bytes_check_upd (E : coPset) (m : mty) (bs : list abyte) (P Q : iProp Σ) : iProp Σ :=
  ∀ σ, P -∗ heap_ctx σ ={E}=∗ ⌜bytes_check σ m bs⌝ ∗ heap_ctx σ ∗ Q.

Lemma bytes_check_upd_pure E m bs P : (∀ σ, bytes_check σ m bs) → ⊢ bytes_check_upd E m bs P P.
Proof. iIntros (Hc σ) "P σ !>". iSplit; [iPureIntro; apply Hc|]. iFrame. Qed.

(** The bytes of a value: the check of the value. *)
Lemma bytes_check_upd_of E m bs v P Q :
  decode_value m bs = Some v → check_upd E m v P Q -∗ bytes_check_upd E m bs P Q.
Proof.
  iIntros (Hd) "Chk". iIntros (σ) "P σ". iMod ("Chk" with "P σ") as "(%Hc & $ & $)".
  iPureIntro. intros w Hw. by rewrite Hd in Hw; simplify_eq.
Qed.

(** [ConstructWidePointer(pt)]: the check of the wide pointer at [MPtr pt] is given by the
    closure [check_upd]. *)
Lemma wp_construct_wide_chk E pt l mv vm P Q :
  val_vmeta mv = Some vm →
  {{{ P ∗ check_upd E (MPtr pt) (VWPtr l vm) P Q }}}
    BinOp (ConstructWideOp pt) (MLit (VPtr l)) (MLit mv) @ E
  {{{ RET MLitV (VWPtr l vm); Q }}}.
Proof.
  iIntros (Hm Φ) "(P & Chk) HΦ". iApply wp_lift_atomic_base_step_no_fork; auto.
  iIntros (σ1 stepcnt κ κs n') "[Hσ Ht]".
  iMod ("Chk" with "P Hσ") as "(%Hc & Hσ & Q)". iModIntro. iSplit.
  { iPureIntro. do 4 eexists. econstructor. by econstructor. }
  iNext; iIntros (v2 σ2 efs Hstep); inv_head_step.
  iMod (time_interp_step with "Ht") as "$". iFrame "Hσ". iIntros "credit".
  inv_bin_op_eval. iModIntro. iSplit; [done|]. by iApply "HΦ".
Qed.

Lemma wp_load_sc_chk E l m bs v P Q :
  loc_aligned l (mty_align m) → decode_value m bs = Some v →
  {{{ ▷ l ↦b bs ∗ P ∗ check_upd E m v P Q }}} Load ScOrd m (MLit $ VPtr l) @ E
  {{{ RET MLitV v; l ↦b bs ∗ Q }}}.
Proof.
  iIntros (Hal Hdec Φ) "(>Hbs & P & Chk) HΦ". have Hlen := decode_value_length _ _ _ Hdec.
  iApply wp_lift_atomic_base_step_no_fork; auto.
  iIntros (σ1 stepcnt κ κs n') "[Hσ Ht]".
  iMod ("Chk" with "P Hσ") as "(%Hc & Hσ & Q)". iModIntro. heap_split.
  iDestruct (bytes_ctx_lookup with "HB Hbs") as %Hrange.
  have Hrange' := Hrange.
  iSplit. { iPureIntro. eexists _, _, _, _. by eapply LoadScS. }
  iNext; iIntros (e2 σ2 efs Hstep) "credit"; inv_head_step.
  match goal with H : mem_range _ _ _ ?bs' |- _ =>
    have Heq := mem_range_det _ _ _ _ _ _ Hrange' H ltac:(lia) end. subst.
  match goal with H : decode_value _ _ = Some _ |- _ => rewrite Hdec in H; simplify_eq end.
  iMod (time_interp_step with "Ht") as "$". iModIntro. iSplit; [done|].
  iSplitR "HΦ Hbs Q"; [by iFrame|]. iApply "HΦ". by iFrame.
Qed.

Lemma wp_load_sc E l m bs v :
  loc_aligned l (mty_align m) → decode_value m bs = Some v → (∀ σ, check_value σ m v) →
  {{{ ▷ l ↦b bs }}} Load ScOrd m (MLit $ VPtr l) @ E
  {{{ RET MLitV v; l ↦b bs }}}.
Proof.
  iIntros (Hal Hdec Hc Φ) "Hbs HΦ".
  iApply (wp_load_sc_chk _ _ _ _ _ True%I True%I with "[$Hbs]"); [done|done| |].
  { iSplit; [done|]. by iApply check_upd_pure. }
  iIntros "!> [Hbs _]". by iApply "HΦ".
Qed.

Lemma wp_load_na_chk E l m bs v P Q :
  loc_aligned l (mty_align m) → decode_value m bs = Some v →
  {{{ ▷ l ↦b bs ∗ P ∗ check_upd E m v P Q }}} Load Na1Ord m (MLit $ VPtr l) @ E
  {{{ RET MLitV v; l ↦b bs ∗ Q }}}.
Proof.
  iIntros (Hal Hdec Φ) "(>Hbs & P & Chk) HΦ". have Hlen := decode_value_length _ _ _ Hdec.
  iApply wp_lift_base_step; auto.
  iIntros (σ1 stepcnt κ κs n) "[Hσ Ht]". heap_split.
  iMod (bytes_ctx_read_begin with "HB Hbs") as "(%Hrange & HB & Hbs)".
  have Hrange' := Hrange.
  iApply fupd_mask_intro; first set_solver. iIntros "Hclose". iSplit.
  { iPureIntro. eexists _, _, _, _. by eapply LoadNa1S. }
  iNext; iIntros (e2 σ2 efs Hstep); inv_head_step. iMod "Hclose" as "_".
  iMod (time_interp_step with "Ht") as "$". iIntros "credit !>".
  iSplitR "HΦ Hbs P Chk".
  { iExists hF. rewrite -Hlen. iFrame. iPureIntro.
    eapply heap_freeable_rel_dom; [|done]. intros ?. by rewrite is_Some_mem_alter. }
  iSplit; last done.
  clear dependent σ1 hF. iApply wp_lift_atomic_base_step_no_fork; auto.
  iIntros (σ1 stepcnt' κ' κs' n') "[Hσ Ht]".
  iMod ("Chk" with "P Hσ") as "(%Hc & Hσ & Q)".
  iMod (time_interp_step with "Ht") as "$". heap_split.
  iMod (bytes_ctx_read_end with "HB Hbs") as "(%Hrange & HB & Hbs)".
  have Hrange' := Hrange.
  iModIntro; iSplit.
  { iPureIntro. eexists _, _, _, _. by eapply LoadNa2S. }
  iNext. iIntros (e2 σ2 efs Hstep) "credit2 !>"; inv_head_step.
  match goal with H : mem_range _ _ _ ?bs' |- _ =>
    have Heq := mem_range_det _ _ _ _ _ _ Hrange' H ltac:(lia) end. subst.
  match goal with H : decode_value _ _ = Some _ |- _ => rewrite Hdec in H; simplify_eq end.
  iSplit; [done|]. iSplitR "HΦ Hbs Q".
  { iExists hF. rewrite -Hlen. iFrame. iPureIntro.
    eapply heap_freeable_rel_dom; [|done]. intros ?. by rewrite is_Some_mem_alter. }
  iApply "HΦ". by iFrame.
Qed.

Lemma wp_load_na E l m bs v :
  loc_aligned l (mty_align m) → decode_value m bs = Some v → (∀ σ, check_value σ m v) →
  {{{ ▷ l ↦b bs }}} Load Na1Ord m (MLit $ VPtr l) @ E
  {{{ RET MLitV v; l ↦b bs }}}.
Proof.
  iIntros (Hal Hdec Hc Φ) "Hbs HΦ".
  iApply (wp_load_na_chk _ _ _ _ _ True%I True%I with "[$Hbs]"); [done|done| |].
  { iSplit; [done|]. by iApply check_upd_pure. }
  iIntros "!> [Hbs _]". by iApply "HΦ".
Qed.

(** ** Typed stores *)
Lemma wp_store_sc E l m bs e v :
  ↑naN ⊆ E → loc_aligned l (mty_align m) → IntoVal e (MLitV v) → val_wf m v →
  length bs = mty_size m →
  {{{ ▷ l ↦b bs }}} Store ScOrd m (MLit $ VPtr l) e @ E
  {{{ RET MLitV unitV; l ↦b encode_value m v }}}.
Proof.
  iIntros (? Hal <- Hwf Hlen Φ) ">Hbs HΦ".
  iApply wp_lift_atomic_base_step_no_fork; auto.
  iIntros (σ1 stepcnt κ κs n') "[Hσ Ht]". heap_split.
  have Hlen' : length (encode_value m v) = length bs by rewrite length_encode_value.
  iMod (bytes_ctx_write _ _ _ _ (encode_value m v) with "HB Hbs") as "(%Hrange & HB & Hbs)"; [done..|].
  have Hrange' := Hrange.
  iModIntro. iSplit. { iPureIntro. eexists _, _, _, _. eapply StoreScS; eauto. }
  iNext; iIntros (e2 σ2 efs Hstep) "credit"; inv_head_step.
  iMod (time_interp_step with "Ht") as "$". iModIntro. iSplit; [done|].
  iSplitR "HΦ Hbs".
  { iExists hF. iFrame. iPureIntro.
    eapply heap_freeable_rel_dom; [|done]. intros ?. simpl.
      by rewrite (is_Some_mem_write _ _ _ _ _ _ Hrange' Hlen'). }
  by iApply "HΦ".
Qed.

Lemma wp_store_na E l m bs e v :
  ↑naN ⊆ E → loc_aligned l (mty_align m) → IntoVal e (MLitV v) → val_wf m v →
  length bs = mty_size m →
  {{{ ▷ l ↦b bs }}} Store Na1Ord m (MLit $ VPtr l) e @ E
  {{{ RET MLitV unitV; l ↦b encode_value m v }}}.
Proof.
  iIntros (? Hal <- Hwf Hlen Φ) ">Hbs HΦ".
  iApply wp_lift_base_step; auto.
  iIntros (σ1 stepcnt κ κs n) "[Hσ Ht]". heap_split.
  iMod (bytes_ctx_write_begin with "HB Hbs") as "(%Hrange & HB & Hbs)"; [done|].
  have Hrange' := Hrange.
  iApply fupd_mask_intro; first set_solver. iIntros "Hclose". iSplit.
  { iPureIntro. eexists _, _, _, _. eapply StoreNa1S; eauto. }
  iNext; iIntros (e2 σ2 efs Hstep); inv_head_step. iMod "Hclose" as "_".
  iMod (time_interp_step with "Ht") as "$". iIntros "credit !>".
  iSplitR "HΦ Hbs".
  { iExists hF. rewrite -Hlen. iFrame. iPureIntro.
    eapply heap_freeable_rel_dom; [|done]. intros ?. by rewrite is_Some_mem_alter. }
  iSplit; last done.
  clear dependent σ1 hF. iApply wp_lift_atomic_base_step_no_fork; auto.
  iIntros (σ1 stepcnt' κ' κs' n') "[Hσ Ht]".
  iMod (time_interp_step with "Ht") as "$". heap_split.
  match goal with H : val_wf m ?w |- _ => rename w into v end.
  have Hlen' : length (encode_value m v) = length bs by rewrite length_encode_value.
  iMod (bytes_ctx_write_end _ _ _ _ (encode_value m v) with "HB Hbs") as "(%Hrange & HB & Hbs)";
    [done..|].
  have Hrange' := Hrange.
  iModIntro; iSplit.
  { iPureIntro. eexists _, _, _, _. eapply StoreNa2S; eauto. }
  iNext. iIntros (e2 σ2 efs Hstep) "credit2 !>"; inv_head_step.
  iSplit; [done|]. iSplitR "HΦ Hbs".
  { iExists hF. iFrame. iPureIntro.
    eapply heap_freeable_rel_dom; [|done]. intros ?. simpl.
      by rewrite (is_Some_mem_write _ _ _ _ _ _ Hrange' Hlen'). }
  by iApply "HΦ".
Qed.

(** ** Byte-level copy *)
(** The check of the copied bytes is given by the closure [bytes_check_upd] (run in the heap of
    the second step). *)
Lemma wp_memcopy_chk E l1 l2 bs1 bs2 (m : mty) P Q :
  ↑naN ⊆ E → loc_aligned l1 (mty_align m) → loc_aligned l2 (mty_align m) →
  length bs1 = mty_size m → length bs2 = mty_size m →
  {{{ ▷ l1 ↦b bs1 ∗ ▷ l2 ↦b bs2 ∗ P ∗ bytes_check_upd E m bs2 P Q }}}
    MemCopy Na1Ord m (MLit $ VPtr l1) (MLit $ VPtr l2) @ E
  {{{ RET MLitV unitV; l1 ↦b bs2 ∗ l2 ↦b bs2 ∗ Q }}}.
Proof.
  iIntros (? Hal1 Hal2 Hlen1 Hlen2 Φ) "(>Hbs1 & >Hbs2 & P & Chk) HΦ".
  iApply wp_lift_base_step; auto.
  iIntros (σ1 stepcnt κ κs n') "[Hσ Ht]". heap_split.
  iEval (rewrite heap_mapsto_bytes_stw) in "Hbs1".
  iMod (bytes_ctx_lookup_1 with "HB Hbs1") as "(%Hrange1 & HB & Hbs1)"; [done|].
  iEval (rewrite -heap_mapsto_bytes_stw) in "Hbs1".
  have Hrange1' := Hrange1.
  iMod (bytes_ctx_read_begin with "HB Hbs2") as "(%Hrange2 & HB & Hbs2)".
  have Hrange2' := Hrange2.
  iMod (bytes_ctx_write_begin with "HB Hbs1") as "(%Hrange1b & HB & Hbs1)"; [done|].
  iApply fupd_mask_intro; first set_solver. iIntros "Hclose". iSplit.
  { iPureIntro. eexists _, _, _, _. eapply MemCopyNa1S; eauto. }
  iNext; iIntros (e2 σ2 efs Hstep); inv_head_step. iMod "Hclose" as "_".
  iMod (time_interp_step with "Ht") as "$". iIntros "credit !>".
  iSplitR "HΦ Hbs1 Hbs2 P Chk".
  { iEval (rewrite ?Hlen1 ?Hlen2) in "HB". iExists hF. iFrame. iPureIntro.
    eapply heap_freeable_rel_dom; [|done]. intros ?. by rewrite !is_Some_mem_alter. }
  iSplit; last done.
  clear dependent σ1 hF. iApply wp_lift_atomic_base_step_no_fork; auto.
  iIntros (σ1 stepcnt' κ' κs' n'') "[Hσ Ht]".
  iMod ("Chk" with "P Hσ") as "(%Hc & Hσ & Q)".
  iMod (time_interp_step with "Ht") as "$". heap_split.
  iMod (bytes_ctx_lookup_1 with "HB Hbs1") as "(%Hrange1 & HB & Hbs1)"; [done|].
  have Hrange1' := Hrange1.
  iMod (bytes_ctx_read_end with "HB Hbs2") as "(%Hrange2 & HB & Hbs2)".
  have Hrange2' := Hrange2.
  have Hlen' : length bs2 = length bs1 by lia.
  iMod (bytes_ctx_write_end _ _ _ _ bs2 with "HB Hbs1") as "(%Hrange1b & HB & Hbs1)"; [done..|].
  iModIntro; iSplit.
  { iPureIntro. eexists _, _, _, _. eapply MemCopyNa2S; eauto. }
  iNext. iIntros (e2 σ2 efs Hstep) "credit2 !>"; inv_head_step.
  match goal with H : mem_range is_reading_S _ l2 ?bs' |- _ =>
    have Heq := mem_range_det _ _ _ _ _ _ Hrange2' H ltac:(lia) end. subst.
  iSplit; [done|]. iSplitR "HΦ Hbs1 Hbs2 Q".
  { iEval (rewrite ?Hlen1 ?Hlen2) in "HB". iExists hF. iFrame. iPureIntro.
    eapply heap_freeable_rel_dom; [|done]. intros ?.
    simpl. rewrite is_Some_mem_write'; [by rewrite !is_Some_mem_alter|].
    intros i Hi. rewrite is_Some_mem_alter.
    destruct (mem_range_lookup_1 _ _ _ _ i Hrange1') as (?&?&Hl&_); [lia|]. eexists. exact Hl. }
  iApply "HΦ". iFrame.
Qed.

Lemma wp_memcopy E l1 l2 bs1 bs2 (m : mty) :
  ↑naN ⊆ E → loc_aligned l1 (mty_align m) → loc_aligned l2 (mty_align m) →
  length bs1 = mty_size m → length bs2 = mty_size m → (∀ σ, bytes_check σ m bs2) →
  {{{ ▷ l1 ↦b bs1 ∗ ▷ l2 ↦b bs2 }}}
    MemCopy Na1Ord m (MLit $ VPtr l1) (MLit $ VPtr l2) @ E
  {{{ RET MLitV unitV; l1 ↦b bs2 ∗ l2 ↦b bs2 }}}.
Proof.
  iIntros (? Hal1 Hal2 Hlen1 Hlen2 Hc Φ) "[Hbs1 Hbs2] HΦ".
  iApply (wp_memcopy_chk _ _ _ _ _ _ True%I True%I with "[$Hbs1 $Hbs2]"); [done..| |].
  { iSplit; [done|]. by iApply bytes_check_upd_pure. }
  iIntros "!> (? & ? & _)". iApply "HΦ". iFrame.
Qed.

(** ** Guarded loads and copies

The bytes are only guarded ([G &&{↑naN; d}&&> l ↦b bs], e.g. by the lifetime token of
a shared reference). An atomic load opens the guard around its single step. A
non-atomic load (or copy) deposits [G] in the bank of guarded reads of the byte region
for the duration of the read ([bytes_ctx_read_begin_guarded]); this costs [£d] to look
at the bytes and [£d] that stay with [G] in the bank. *)
Lemma wp_load_sc_guarded E l m bs v G d :
  ↑naN ⊆ E → loc_aligned l (mty_align m) → decode_value m bs = Some v →
  (∀ σ, check_value σ m v) →
  {{{ (G &&{↑naN; d}&&> l ↦b bs) ∗ G ∗ £d }}} Load ScOrd m (MLit $ VPtr l) @ E
  {{{ RET MLitV v; G }}}.
Proof.
  iIntros (? Hal Hdec Hc Φ) "(#Guard & G & £) HΦ". have Hlen := decode_value_length _ _ _ Hdec.
  iApply wp_lift_atomic_base_step_no_fork; auto.
  iIntros (σ1 stepcnt κ κs n') "[Hσ Ht]". heap_split. have Hc1 := Hc σ1.
  iMod (guards_open_later with "Guard G") as "Open"; [done|].
  iMod (lc_fupd_elim_laterN with "£ Open") as ">[Hbs Back]".
  iDestruct (bytes_ctx_lookup with "HB Hbs") as %Hrange.
  iMod ("Back" with "Hbs") as "G".
  have Hrange' := Hrange.
  iModIntro. iSplit. { iPureIntro. eexists _, _, _, _. by eapply LoadScS. }
  iNext; iIntros (e2 σ2 efs Hstep) "credit"; inv_head_step.
  match goal with H : mem_range _ _ _ ?bs' |- _ =>
    have Heq := mem_range_det _ _ _ _ _ _ Hrange' H ltac:(lia) end. subst.
  match goal with H : decode_value _ _ = Some _ |- _ => rewrite Hdec in H; simplify_eq end.
  iMod (time_interp_step with "Ht") as "$". iModIntro. iSplit; [done|].
  iSplitR "HΦ G"; [by iFrame|]. by iApply "HΦ".
Qed.

(** A guarded load: [G] guards some [P] that contains a fraction of bytes [bs] with [Ψ bs],
    which all decode to some value; [Ψ] may give the alignment of [l] (known once the guard is
    opened, e.g. below a shared reference). The result is the value of the bytes of one of the
    openings. *)
(** A guarded load: the guard [G] of [P] is opened in the first step (and closed at the
    second), and [P] holds bytes [bs] with [Ψ bs]; the check of the loaded value is given by
    the closure [check_upd] (run in the heap of the second step). *)
Lemma wp_load_na_guarded_ex_chk E l m G P (Ψ : list abyte → Prop) d (Q : Value → iProp Σ) :
  ↑naN ⊆ E → (∀ bs, Ψ bs → loc_aligned l (mty_align m)) →
  (∀ bs, Ψ bs → is_Some (decode_value m bs)) →
  {{{ (G &&{↑naN; d}&&> P) ∗ □ (P -∗ ∃ bs, ⌜Ψ bs⌝ ∗ l ↦b bs ∗ (l ↦b bs -∗ P)) ∗
      G ∗ £(2*d) ∗
      (∀ v, ⌜∃ bs, Ψ bs ∧ decode_value m bs = Some v⌝ -∗ check_upd E m v True (Q v)) }}}
    Load Na1Ord m (MLit $ VPtr l) @ E
  {{{ v, RET MLitV v; ⌜∃ bs, Ψ bs ∧ decode_value m bs = Some v⌝ ∗ G ∗ Q v }}}.
Proof.
  iIntros (? Hal HΨ Φ) "(#Guard & #HP & G & £ & Chk) HΦ".
  iApply wp_lift_base_step; auto.
  iIntros (σ1 stepcnt κ κs n) "[Hσ Ht]". heap_split.
  iMod (bytes_ctx_read_begin_guarded _ _ _ Ψ (mty_size m) with "£ Guard HP G HB")
    as (i bs) "(%HΨbs & %Hrange & HB & Tok)";
    [done|intros bs' Hb'; destruct (HΨ bs' Hb') as [? Hd']; by eapply decode_value_length|].
  destruct (HΨ _ HΨbs) as [v Hdec]. have Hlen := decode_value_length _ _ _ Hdec.
  have {}Hal := Hal _ HΨbs. have Hrange' := Hrange.
  iApply fupd_mask_intro; first set_solver. iIntros "Hclose". iSplit.
  { iPureIntro. eexists _, _, _, _. by eapply LoadNa1S. }
  iNext; iIntros (e2 σ2 efs Hstep); inv_head_step. iMod "Hclose" as "_".
  iMod (time_interp_step with "Ht") as "$". iIntros "credit !>".
  iSplitR "HΦ Tok credit Chk".
  { iExists hF. rewrite -Hlen. iFrame. iPureIntro.
    eapply heap_freeable_rel_dom; [|done]. intros ?. by rewrite is_Some_mem_alter. }
  iSplit; last done.
  clear dependent σ1 hF. iApply wp_lift_atomic_base_step_no_fork; auto.
  iIntros (σ1 stepcnt' κ' κs' n') "[Hσ Ht]".
  iMod ("Chk" $! v with "[%] [//] Hσ") as "(%Hc & Hσ & Q)"; [by exists bs|].
  iMod (time_interp_step with "Ht") as "$". heap_split.
  iMod (bytes_ctx_read_end_guarded with "HB Tok") as "(%Hrange & HB & G)".
  iMod (lc_fupd_elim_later with "credit G") as "G".
  have Hrange' := Hrange.
  iModIntro; iSplit.
  { iPureIntro. eexists _, _, _, _. by eapply LoadNa2S. }
  iNext. iIntros (e2 σ2 efs Hstep) "credit2 !>"; inv_head_step.
  match goal with H : mem_range _ _ _ ?bs' |- _ =>
    have Heq := mem_range_det _ _ _ _ _ _ Hrange' H ltac:(lia) end. subst.
  match goal with H : decode_value _ _ = Some _ |- _ => rewrite Hdec in H; simplify_eq end.
  iSplit; [done|]. iSplitR "HΦ G Q".
  { iExists hF. rewrite -Hlen. iFrame. iPureIntro.
    eapply heap_freeable_rel_dom; [|done]. intros ?. by rewrite is_Some_mem_alter. }
  iApply "HΦ". iFrame "G Q". iPureIntro. eauto.
Qed.
Lemma wp_load_na_guarded_ex E l m G P (Ψ : list abyte → Prop) d :
  ↑naN ⊆ E → (∀ bs, Ψ bs → loc_aligned l (mty_align m)) →
  (∀ bs, Ψ bs → is_Some (decode_value m bs)) →
  (∀ bs v σ, Ψ bs → decode_value m bs = Some v → check_value σ m v) →
  {{{ (G &&{↑naN; d}&&> P) ∗ □ (P -∗ ∃ bs, ⌜Ψ bs⌝ ∗ l ↦b bs ∗ (l ↦b bs -∗ P)) ∗
      G ∗ £(2*d) }}}
    Load Na1Ord m (MLit $ VPtr l) @ E
  {{{ v, RET MLitV v; ⌜∃ bs, Ψ bs ∧ decode_value m bs = Some v⌝ ∗ G }}}.
Proof.
  iIntros (? Hal HΨ Hc Φ) "(Guard & HP & G & £) HΦ".
  iApply (wp_load_na_guarded_ex_chk _ _ _ _ _ _ _ (λ _, True%I) with "[$Guard $HP $G $£]");
    [done..| |].
  { iIntros (v) "%Hv". destruct Hv as (bs & Hb & Hd). iApply check_upd_pure. intros σ.
    by eapply Hc. }
  iIntros "!>" (v) "(Hv & G & _)". iApply "HΦ". by iFrame.
Qed.
(** The same, when the bytes all decode to [v]. *)
Lemma wp_load_na_guarded_gen_chk E l m v G P (Ψ : list abyte → Prop) d Q :
  ↑naN ⊆ E → (∀ bs, Ψ bs → loc_aligned l (mty_align m)) →
  (∀ bs, Ψ bs → decode_value m bs = Some v) →
  {{{ (G &&{↑naN; d}&&> P) ∗ □ (P -∗ ∃ bs, ⌜Ψ bs⌝ ∗ l ↦b bs ∗ (l ↦b bs -∗ P)) ∗
      G ∗ £(2*d) ∗ check_upd E m v True Q }}}
    Load Na1Ord m (MLit $ VPtr l) @ E
  {{{ RET MLitV v; G ∗ Q }}}.
Proof.
  iIntros (? Hal HΨ Φ) "(Guard & HP & G & £ & Chk) HΦ".
  iApply (wp_load_na_guarded_ex_chk _ _ _ _ _ _ _ (λ _, Q) with "[$Guard $HP $G $£ Chk]");
    [done|done|intros bs Hb; by rewrite (HΨ bs Hb)| |].
  { iIntros (w) "%Hw". destruct Hw as (bs & Hb & Hd). rewrite HΨ in Hd; [|done].
    injection Hd as <-. iExact "Chk". }
  iIntros "!>" (w) "[(%bs & %Hb & %Hd) GQ]". rewrite HΨ in Hd; [|done]. injection Hd as <-.
  by iApply "HΦ".
Qed.
Lemma wp_load_na_guarded_gen E l m v G P (Ψ : list abyte → Prop) d :
  ↑naN ⊆ E → (∀ bs, Ψ bs → loc_aligned l (mty_align m)) →
  (∀ bs, Ψ bs → decode_value m bs = Some v) → (∀ σ, check_value σ m v) →
  {{{ (G &&{↑naN; d}&&> P) ∗ □ (P -∗ ∃ bs, ⌜Ψ bs⌝ ∗ l ↦b bs ∗ (l ↦b bs -∗ P)) ∗
      G ∗ £(2*d) }}}
    Load Na1Ord m (MLit $ VPtr l) @ E
  {{{ RET MLitV v; G }}}.
Proof.
  iIntros (? Hal HΨ Hc Φ) "(Guard & HP & G & £) HΦ".
  iApply (wp_load_na_guarded_gen_chk _ _ _ _ _ _ _ _ True%I with "[$Guard $HP $G $£]");
    [done..| |].
  { by iApply check_upd_pure. }
  iIntros "!> [G _]". by iApply "HΦ".
Qed.

Lemma wp_load_na_guarded_chk E l m bs v G d Q :
  ↑naN ⊆ E → loc_aligned l (mty_align m) → decode_value m bs = Some v →
  {{{ (G &&{↑naN; d}&&> l ↦b bs) ∗ G ∗ £(2*d) ∗ check_upd E m v True Q }}}
    Load Na1Ord m (MLit $ VPtr l) @ E
  {{{ RET MLitV v; G ∗ Q }}}.
Proof.
  iIntros (? Hal Hdec Φ) "(#Guard & G & £ & Chk) HΦ".
  iApply (wp_load_na_guarded_gen_chk _ _ _ _ _ _ (.= bs) with "[$Guard $G $£ $Chk]");
    [done|by intros ? ->|by intros ? ->| |done].
  iIntros "!> Pt". iExists bs. iFrame. iSplit; [done|]. by iIntros "$".
Qed.

Lemma wp_load_na_guarded E l m bs v G d :
  ↑naN ⊆ E → loc_aligned l (mty_align m) → decode_value m bs = Some v →
  (∀ σ, check_value σ m v) →
  {{{ (G &&{↑naN; d}&&> l ↦b bs) ∗ G ∗ £(2*d) }}} Load Na1Ord m (MLit $ VPtr l) @ E
  {{{ RET MLitV v; G }}}.
Proof.
  iIntros (? Hal Hdec Hc Φ) "(#Guard & G & £) HΦ".
  iApply (wp_load_na_guarded_gen _ _ _ _ _ _ (.= bs) with "[$Guard $G $£]");
    [done|by intros ? ->|by intros ? ->|done| |done].
  iIntros "!> Pt". iExists bs. iFrame. iSplit; [done|]. by iIntros "$".
Qed.

(** The in-bounds offset [off ≥ 0] of [l] (the loads of [discr_expr]): the allocation witness
    of [l] and the non-empty bytes at [l +ₗ off] show that the range is live. *)
Lemma heap_ctx_offset_inb σ l (off : Z) bs :
  0 ≤ off → bs ≠ [] →
  heap_ctx σ -∗ loc_in_alloc l -∗ (l +ₗ off) ↦b bs -∗ ⌜signed_deref (loc_alive σ) l off⌝.
Proof.
  iIntros (? Hne) "Hσ #Hw Hbs". destruct bs as [|b bs]; [done|].
  rewrite heap_mapsto_bytes_cons. iDestruct "Hbs" as "[Hb _]".
  iDestruct (heap_ctx_offset_alive with "Hσ Hw Hb") as %Hal; [done|].
  iPureIntro. intros i Hi. rewrite /loc_alive.
  rewrite (_ : (l.1, l.2 + Z.min off 0 + i) = l +ₗ i); [apply Hal; lia|].
  rewrite /shift_loc /=. f_equal. lia.
Qed.

Lemma wp_offset_inb_bytes E l (off : Z) bs :
  0 ≤ off → bs ≠ [] →
  {{{ loc_in_alloc l ∗ (l +ₗ off) ↦b bs }}} BinOp OffsetInbOp (MLit (VPtr l)) (MLit (VInt off)) @ E
  {{{ RET MLitV (VPtr (l +ₗ off)); (l +ₗ off) ↦b bs }}}.
Proof.
  iIntros (?? Φ) "H HΦ".
  iApply (wp_offset_inb _ (loc_in_alloc l ∗ (l +ₗ off) ↦b bs)%I with "H").
  { iIntros (σ) "Hσ [Hw Hbs]". by iApply (heap_ctx_offset_inb with "Hσ Hw Hbs"). }
  iIntros "!> [_ Hbs]". by iApply "HΦ".
Qed.

(** The in-bounds offset through a guard: the opening of the guard around the step gives the
    allocation witness of [l] and non-empty bytes at [l +ₗ off]. *)
Lemma wp_offset_inb_guarded E l (off : Z) G P (Ψ : list abyte → Prop) d :
  ↑naN ⊆ E → 0 ≤ off → (∀ bs, Ψ bs → bs ≠ []) →
  {{{ (G &&{↑naN; d}&&> P) ∗
      □ (P -∗ ∃ bs, ⌜Ψ bs⌝ ∗ loc_in_alloc l ∗ (l +ₗ off) ↦b bs ∗ ((l +ₗ off) ↦b bs -∗ P)) ∗
      G ∗ £d }}}
    BinOp OffsetInbOp (MLit (VPtr l)) (MLit (VInt off)) @ E
  {{{ RET MLitV (VPtr (l +ₗ off)); G }}}.
Proof.
  iIntros (? ? HΨ Φ) "(#Guard & #HP & G & £) HΦ".
  iApply wp_lift_atomic_base_step_no_fork; auto.
  iIntros (σ1 stepcnt κ κs n') "[σ t]".
  iMod (guards_open_later with "Guard G") as "Open"; [done|].
  iMod (lc_fupd_elim_laterN with "£ Open") as ">[HPx Back]".
  iDestruct ("HP" with "HPx") as (bs Hbs) "(#Hw & Hbs & Cl)".
  iDestruct (heap_ctx_offset_inb with "σ Hw Hbs") as %Hd; [done|by apply HΨ|].
  iMod ("Back" with "(Cl Hbs)") as "G".
  iModIntro. iSplit.
  { iPureIntro. do 4 eexists. econstructor. by econstructor. }
  iNext; iIntros (v2 σ2 efs Hstep); inv_head_step.
  iMod (time_interp_step with "t") as "$". iFrame "σ". iIntros "credit".
  inv_bin_op_eval. iModIntro. iSplit; [done|]. by iApply "HΦ".
Qed.

(** A guarded copy: the guard [G] of [P] is opened in the first step (and closed at the
    second), and [P] holds bytes [bs] with [Ψ bs]; the check of the copied bytes is given by
    the closure [bytes_check_upd] (run in the heap of the second step). *)
Lemma wp_memcopy_guarded_gen_chk E l1 l2 bs1 (m : mty) G P (Ψ : list abyte → Prop) d Q :
  ↑naN ⊆ E → loc_aligned l1 (mty_align m) → (∀ bs, Ψ bs → loc_aligned l2 (mty_align m)) →
  length bs1 = mty_size m → (∀ bs, Ψ bs → length bs = mty_size m) →
  {{{ ▷ l1 ↦b bs1 ∗ (G &&{↑naN; d}&&> P) ∗
      □ (P -∗ ∃ bs, ⌜Ψ bs⌝ ∗ l2 ↦b bs ∗ (l2 ↦b bs -∗ P)) ∗ G ∗ £(2*d) ∗
      (∀ bs, ⌜Ψ bs⌝ -∗ bytes_check_upd E m bs True Q) }}}
    MemCopy Na1Ord m (MLit $ VPtr l1) (MLit $ VPtr l2) @ E
  {{{ bs2, RET MLitV unitV; ⌜Ψ bs2⌝ ∗ l1 ↦b bs2 ∗ G ∗ Q }}}.
Proof.
  iIntros (? Hal1 Hal2 Hlen1 HΨ Φ) "(>Hbs1 & #Guard & #HP & G & £ & Chk) HΦ".
  iApply wp_lift_base_step; auto.
  iIntros (σ1 stepcnt κ κs n') "[Hσ Ht]". heap_split.
  iEval (rewrite heap_mapsto_bytes_stw) in "Hbs1".
  iMod (bytes_ctx_lookup_1 with "HB Hbs1") as "(%Hrange1 & HB & Hbs1)"; [done|].
  iEval (rewrite -heap_mapsto_bytes_stw) in "Hbs1".
  have Hrange1' := Hrange1.
  iMod (bytes_ctx_read_begin_guarded _ _ _ Ψ (length bs1) with "£ Guard HP G HB")
    as (i bs2) "(%HΨbs & %Hrange2 & HB & Tok)"; [done|intros ??; rewrite Hlen1; by apply HΨ|].
  have Hlen2 : length bs2 = length bs1 by rewrite Hlen1; apply HΨ.
  have {}Hal2 := Hal2 _ HΨbs.
  have Hrange2' := Hrange2.
  iMod (bytes_ctx_write_begin with "HB Hbs1") as "(%Hrange1b & HB & Hbs1)"; [done|].
  iApply fupd_mask_intro; first set_solver. iIntros "Hclose". iSplit.
  { iPureIntro. eexists _, _, _, _. eapply MemCopyNa1S; eauto. }
  iNext; iIntros (e2 σ2 efs Hstep); inv_head_step. iMod "Hclose" as "_".
  iMod (time_interp_step with "Ht") as "$". iIntros "credit !>".
  iSplitR "HΦ Hbs1 Tok credit Chk".
  { iEval (rewrite ?Hlen1 ?Hlen2) in "HB". iExists hF. iFrame. iPureIntro.
    eapply heap_freeable_rel_dom; [|done]. intros ?. by rewrite !is_Some_mem_alter. }
  iSplit; last done.
  clear dependent σ1 hF. iApply wp_lift_atomic_base_step_no_fork; auto.
  iIntros (σ1 stepcnt' κ' κs' n'') "[Hσ Ht]".
  iMod ("Chk" $! bs2 with "[//] [//] Hσ") as "(%Hc & Hσ & Q)".
  iMod (time_interp_step with "Ht") as "$". heap_split.
  iMod (bytes_ctx_lookup_1 with "HB Hbs1") as "(%Hrange1 & HB & Hbs1)"; [done|].
  have Hrange1' := Hrange1.
  iMod (bytes_ctx_read_end_guarded with "HB Tok") as "(%Hrange2 & HB & G)".
  iMod (lc_fupd_elim_later with "credit G") as "G".
  have Hrange2' := Hrange2.
  have Hlen' : length bs2 = length bs1 by lia.
  iMod (bytes_ctx_write_end _ _ _ _ bs2 with "HB Hbs1") as "(%Hrange1b & HB & Hbs1)"; [done..|].
  iModIntro; iSplit.
  { iPureIntro. eexists _, _, _, _. eapply MemCopyNa2S; eauto. }
  iNext. iIntros (e2 σ2 efs Hstep) "credit2 !>"; inv_head_step.
  match goal with H : mem_range is_reading_S _ l2 ?bs' |- _ =>
    have Heq := mem_range_det _ _ _ _ _ _ Hrange2' H ltac:(lia) end. subst.
  iSplit; [done|]. iSplitR "HΦ Hbs1 G Q".
  { iEval (rewrite ?Hlen' ?Hlen1) in "HB". iExists hF. iFrame. iPureIntro.
    eapply heap_freeable_rel_dom; [|done]. intros ?.
    simpl. rewrite is_Some_mem_write'; [by rewrite !is_Some_mem_alter|].
    intros i' Hi. rewrite is_Some_mem_alter.
    destruct (mem_range_lookup_1 _ _ _ _ i' Hrange1') as (?&?&Hl&_); [lia|]. eexists. exact Hl. }
  iApply "HΦ". by iFrame.
Qed.

Lemma wp_memcopy_guarded_gen E l1 l2 bs1 (m : mty) G P (Ψ : list abyte → Prop) d :
  ↑naN ⊆ E → loc_aligned l1 (mty_align m) → (∀ bs, Ψ bs → loc_aligned l2 (mty_align m)) →
  length bs1 = mty_size m → (∀ bs, Ψ bs → length bs = mty_size m) →
  (∀ bs σ, Ψ bs → bytes_check σ m bs) →
  {{{ ▷ l1 ↦b bs1 ∗ (G &&{↑naN; d}&&> P) ∗
      □ (P -∗ ∃ bs, ⌜Ψ bs⌝ ∗ l2 ↦b bs ∗ (l2 ↦b bs -∗ P)) ∗ G ∗ £(2*d) }}}
    MemCopy Na1Ord m (MLit $ VPtr l1) (MLit $ VPtr l2) @ E
  {{{ bs2, RET MLitV unitV; ⌜Ψ bs2⌝ ∗ l1 ↦b bs2 ∗ G }}}.
Proof.
  iIntros (? Hal1 Hal2 Hlen1 HΨ Hc Φ) "(Hbs1 & Guard & HP & G & £) HΦ".
  iApply (wp_memcopy_guarded_gen_chk _ _ _ _ _ _ _ _ _ True%I with "[$Hbs1 $Guard $HP $G $£]");
    [done..| |].
  { iIntros (bs Hb). iApply bytes_check_upd_pure. intros σ. by apply Hc. }
  iIntros "!>" (bs2) "(? & ? & ? & _)". iApply "HΦ". iFrame.
Qed.

Lemma wp_memcopy_guarded E l1 l2 bs1 bs2 (m : mty) G d :
  ↑naN ⊆ E → loc_aligned l1 (mty_align m) → loc_aligned l2 (mty_align m) →
  length bs1 = mty_size m → length bs2 = mty_size m → (∀ σ, bytes_check σ m bs2) →
  {{{ ▷ l1 ↦b bs1 ∗ (G &&{↑naN; d}&&> l2 ↦b bs2) ∗ G ∗ £(2*d) }}}
    MemCopy Na1Ord m (MLit $ VPtr l1) (MLit $ VPtr l2) @ E
  {{{ RET MLitV unitV; l1 ↦b bs2 ∗ G }}}.
Proof.
  iIntros (? Hal1 Hal2 Hlen1 Hlen2 Hc Φ) "(Hbs1 & #Guard & G & £) HΦ".
  iApply (wp_memcopy_guarded_gen _ _ _ _ _ _ _ (.= bs2) with "[$Hbs1 $Guard $G $£]");
    [done|done|by intros ? ->|done|by intros ? ->|by intros ?? ->| |].
  { iIntros "!> Pt". iExists bs2. iFrame. iSplit; [done|]. by iIntros "$". }
  iIntros "!>" (bs) "(-> & ? & ?)". iApply "HΦ". iFrame.
Qed.

(** ** Typed compare-and-exchange

[MCAS m l e1 e2] compares the value decoded at [m] from the bytes at [l] with [e1], by
equality of [Value]s (so padding is not compared), and if they are equal writes the
encoding of [e2]. It is atomic. *)
Lemma wp_mcas_chk E l m bs v e1 v1 e2 v2 P Q :
  ↑naN ⊆ E → loc_aligned l (mty_align m) → IntoVal e1 (MLitV v1) → IntoVal e2 (MLitV v2) →
  val_wf m v2 →
  decode_value m bs = Some v →
  {{{ ▷ l ↦b bs ∗ P ∗ check_upd E m v P Q }}} MCAS m (MLit $ VPtr l) e1 e2 @ E
  {{{ b, RET MLitV (VBool b);
      ((⌜b = true ∧ v = v1⌝ ∗ l ↦b encode_value m v2) ∨ (⌜b = false ∧ v ≠ v1⌝ ∗ l ↦b bs)) ∗
      Q }}}.
Proof.
  iIntros (? Hal <- <- Hwf Hdec Φ) "(>Hbs & P & Chk) HΦ". have Hlen := decode_value_length _ _ _ Hdec.
  iApply wp_lift_atomic_base_step_no_fork; auto.
  iIntros (σ1 stepcnt κ κs n') "[Hσ Ht]".
  iMod ("Chk" with "P Hσ") as "(%Hc & Hσ & Q)". heap_split.
  destruct (decide (v = v1)) as [<-|Hne].
  - have Hlen' : length (encode_value m v2) = length bs by rewrite length_encode_value.
    iMod (bytes_ctx_write _ _ _ _ (encode_value m v2) with "HB Hbs") as "(%Hrange & HB & Hbs)";
      [done..|].
    have Hrange' := Hrange.
    iModIntro. iSplit.
    { iPureIntro. eexists _, _, _, _. eapply MCasSucS; [done|by rewrite to_of_val|by rewrite to_of_val|done|
        by eapply mem_range_impl; [|done]|lia|done|done]. }
    iNext; iIntros (e2' σ2 efs Hstep) "credit"; inv_head_step.
    + match goal with H : mem_range is_reading _ _ ?bs' |- _ =>
        have Heq := mem_range_det _ _ _ _ _ _ Hrange' H ltac:(lia) end. subst.
      match goal with H : decode_value _ _ = Some _ |- _ => rewrite Hdec in H end. congruence.
    + iMod (time_interp_step with "Ht") as "$". iModIntro. iSplit; [done|].
      iSplitR "HΦ Hbs Q".
      { iExists hF. iFrame. iPureIntro.
        eapply heap_freeable_rel_dom; [|done]. intros ?. simpl.
          by rewrite (is_Some_mem_write _ _ _ _ _ _ Hrange' Hlen'). }
      iApply "HΦ". iFrame "Q". iLeft. by iFrame.
    + exfalso. match goal with H : ¬ mem_range _ _ _ ?bs' |- _ => apply H end.
      match goal with H : mem_range is_reading _ _ ?bs' |- _ =>
        have Heq := mem_range_det _ _ _ _ _ _ Hrange' H ltac:(lia) end. by subst.
  - iDestruct (bytes_ctx_lookup with "HB Hbs") as %Hrange.
    have Hrange' := Hrange.
    iModIntro. iSplit.
    { iPureIntro. eexists _, _, _, _. eapply MCasFailS; by rewrite ?to_of_val. }
    iNext; iIntros (e2' σ2 efs Hstep) "credit"; inv_head_step;
      match goal with H : mem_range _ _ _ ?bs' |- _ =>
        have Heq := mem_range_det _ _ _ _ _ _ Hrange' H ltac:(lia) end; subst;
      match goal with H : decode_value _ _ = Some _ |- _ => rewrite Hdec in H; injection H as -> end;
      try done.
    iMod (time_interp_step with "Ht") as "$". iModIntro. iSplit; [done|].
    iSplitR "HΦ Hbs Q"; [by iFrame|]. iApply "HΦ". iFrame "Q". iRight. by iFrame.
Qed.

Lemma wp_mcas E l m bs v e1 v1 e2 v2 :
  ↑naN ⊆ E → loc_aligned l (mty_align m) → IntoVal e1 (MLitV v1) → IntoVal e2 (MLitV v2) →
  val_wf m v2 →
  decode_value m bs = Some v → (∀ σ, check_value σ m v) →
  {{{ ▷ l ↦b bs }}} MCAS m (MLit $ VPtr l) e1 e2 @ E
  {{{ b, RET MLitV (VBool b);
      (⌜b = true ∧ v = v1⌝ ∗ l ↦b encode_value m v2) ∨ (⌜b = false ∧ v ≠ v1⌝ ∗ l ↦b bs) }}}.
Proof.
  iIntros (? Hal ?? Hwf Hdec Hc Φ) "Hbs HΦ".
  iApply (wp_mcas_chk _ _ _ _ _ _ _ _ _ True%I True%I with "[$Hbs]"); [done..| |].
  { iSplit; [done|]. by iApply check_upd_pure. }
  iIntros "!>" (b) "[H _]". by iApply "HΦ".
Qed.

End lifting.
