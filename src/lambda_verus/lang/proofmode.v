From iris.proofmode Require Import coq_tactics reduction.
From iris.proofmode Require Export tactics.
From iris.program_logic Require Export weakestpre.
From iris.program_logic Require Import lifting.
From lrust.lang Require Export tactics lifting.
From guarding Require Import guard.
Set Default Proof Using "Type".
Import uPred.

Lemma tac_wp_value `{!lrustGS Σ} Δ E Φ e v :
  IntoVal e v →
  envs_entails Δ (Φ v) → envs_entails Δ (WP e @ E {{ Φ }}).
Proof. rewrite envs_entails_unseal=> ? ->. by apply wp_value. Qed.

Ltac wp_value_head := eapply tac_wp_value; [tc_solve|reduction.pm_prettify].

Lemma tac_wp_pure `{!lrustGS Σ} K Δ Δ' E e1 e2 φ n Φ :
  PureExec φ n e1 e2 →
  φ →
  MaybeIntoLaterNEnvs n Δ Δ' →
  envs_entails Δ' (WP fill K e2 @ E {{ Φ }}) →
  envs_entails Δ (WP fill K e1 @ E {{ Φ }}).
Proof.
  rewrite envs_entails_unseal=> ??? HΔ'. rewrite into_laterN_env_sound /=.
  rewrite -wp_bind HΔ' -wp_pure_step_later //. rewrite -wp_bind_inv. f_equiv.
  by iIntros.
Qed. 

Tactic Notation "wp_pure" open_constr(efoc) :=
  iStartProof;
  lazymatch goal with
  | |- envs_entails _ (wp ?s ?E ?e ?Q) => reshape_expr e ltac:(fun K e' =>
    unify e' efoc;
    eapply (tac_wp_pure K);
    [simpl; tc_solve                (* PureExec *)
    |try done                       (* The pure condition for PureExec *)
    |tc_solve                       (* IntoLaters *)
    |simpl_subst; try wp_value_head (* new goal *)])
   || fail "wp_pure: cannot find" efoc "in" e "or" efoc "is not a reduct"
  | _ => fail "wp_pure: not a 'wp'"
  end.

Lemma tac_wp_eq_thin_ptr `{!lrustGS Σ} K Δ Δ' E i1 i2 l1 l2 b1 b2 Φ :
  MaybeIntoLaterNEnvs 1 Δ Δ' →
  envs_lookup i1 Δ' = Some (false, l1 ↦b [b1])%I →
  envs_lookup i2 Δ' = Some (false, l2 ↦b [b2])%I →
  envs_entails Δ' (WP fill K (MLit (VBool (bool_decide (l1 = l2)))) @ E {{ Φ }}) →
  envs_entails Δ (WP fill K (BinOp EqOp (MLit (VPtr l1)) (MLit (VPtr l2))) @ E {{ Φ }}).
Proof.
  rewrite envs_entails_unseal=> ? /envs_lookup_sound /=. rewrite sep_elim_l=> ?.
  move /envs_lookup_sound; rewrite sep_elim_l=> ? HΔ. rewrite -wp_bind.
  rewrite into_laterN_env_sound /=. 
  iApply wp_eq_thin_ptr; trivial; by apply entails_wand, later_mono.
Qed.

Tactic Notation "wp_eq_thin_ptr" :=
  iStartProof;
  lazymatch goal with
  | |- envs_entails _ (wp ?s ?E ?e ?Q) =>
     reshape_expr e ltac:(fun K e' => eapply (tac_wp_eq_thin_ptr K));
       [tc_solve|iAssumptionCore|iAssumptionCore|simpl; try wp_value_head]
  | _ => fail "wp_pure: not a 'wp'"
  end.

Tactic Notation "wp_rec" := wp_pure (App _ _).
Tactic Notation "wp_lam" := wp_rec.
Tactic Notation "wp_let" := wp_lam.
Tactic Notation "wp_seq" := wp_let.
Tactic Notation "wp_op" := wp_pure (BinOp _ _ _) || wp_eq_thin_ptr.
Tactic Notation "wp_if" := wp_pure (If _ _ _).
Tactic Notation "wp_case" := wp_pure (Case _ _); try wp_value_head.

Lemma tac_wp_bind `{!lrustGS Σ} K Δ E Φ e :
  envs_entails Δ (WP e @ E {{ v, WP fill K (of_val v) @ E {{ Φ }} }})%I →
  envs_entails Δ (WP fill K e @ E {{ Φ }}).
Proof. rewrite envs_entails_unseal=> ->. apply: wp_bind. Qed.

Ltac wp_bind_core K :=
  lazymatch eval hnf in K with
  | [] => idtac
  | _ => apply (tac_wp_bind K); simpl
  end.

Tactic Notation "wp_bind" open_constr(efoc) :=
  iStartProof;
  lazymatch goal with
  | |- envs_entails _ (wp ?s ?E ?e ?Q) => first
    [ reshape_expr e ltac:(fun K e' =>
        match e' with
        | efoc => unify e' efoc; wp_bind_core K
        end)
    | fail "wp_bind: cannot find" efoc "in" e ]
  | _ => fail "wp_bind: not a 'wp'"
  end.

Section heap.
Context `{!lrustGS Σ}.
Implicit Types P Q : iProp Σ.
Implicit Types Φ : val → iProp Σ.
Implicit Types Δ : envs (uPredI (iResUR Σ)).

Lemma tac_wp_nd_int `{!lrustGS Σ} K Δ Δ' E Φ :
  MaybeIntoLaterNEnvs 1 Δ Δ' →
  (∀z, envs_entails Δ' (WP fill K (MLit (VInt z)) @ E {{ Φ }})) →
  envs_entails Δ (WP fill K NdInt @ E {{ Φ }}).
Proof.
  rewrite envs_entails_unseal=> ? HΔ'. rewrite into_laterN_env_sound /=.
  rewrite -wp_bind /=. iIntros "Δ'". iApply (wp_nd_int with "[//]")=>/=. iNext.
  iIntros. by iApply HΔ'.
Qed.

End heap.

Tactic Notation "wp_apply" open_constr(lem) :=
  iPoseProofCore lem as false (fun H =>
    lazymatch goal with
    | |- envs_entails _ (wp ?s ?E ?e ?Q) =>
      reshape_expr e ltac:(fun K e' =>
        wp_bind_core K; iApplyHyp H; try iNext; simpl) ||
      lazymatch iTypeOf H with
      | Some (_,?P) => fail "wp_apply: cannot apply" P
      end
    | _ => fail "wp_apply: not a 'wp'"
    end).

Tactic Notation "wp_nd_int" ident(z) :=
  iStartProof;
  lazymatch goal with
  | |- envs_entails _ (wp ?s ?E ?e ?Q) => reshape_expr e ltac:(fun K e' =>
    unify e' NdInt;
    eapply (tac_wp_nd_int K);
    [tc_solve                                   (* IntoLaters *)
    |iIntros (z); simpl_subst; try wp_value_head (* new goal *)])
   || fail "wp_nd_int: cannot find NdInt in" e
  | _ => fail "wp_nd_int: not a 'wp'"
  end.

(** * Reading discriminants

[GetDiscr (MEnum vars d sz al) #l] runs the discriminator [d] at [l] ([discr_expr]): a
non-atomic typed load of the integer of each branch on the path, at the in-bounds offset of
the branch ([OffsetInbOp]). [wp_get_discr_gen] is the general rule, for a reader [rd] of the
integers whose loads are given by [R] ([R n] for [n] more loads at most); [wp_get_discr] is
the rule for owned bytes, in chunks, and [wp_get_discr_guarded] for guarded ones. The
location must be aligned to the enum (the step of [GetDiscr] checks it, [GetDiscrS]), and so
must the loads of the discriminator, which they are at a location aligned to a well-formed
enum ([discr_aligned_enum]). The in-bounds offsets need the allocation witness of [l]
([thin_ptr_in_alloc]) and the bytes read, which are not empty: the reads of a well-formed enum
have a positive size ([discr_reads_pos_enum]). *)
Section get_discr.
  Context `{!lrustGS Σ}.

  (** The reads of the discriminator [d] at [l] are aligned. *)
  Definition discr_aligned (d : discr) (l : thin_ptr) : Prop :=
    ∀ offset it, (offset, it) ∈ discr_reads d → thin_ptr_aligned (l +ₗ Z.of_nat offset) (mty_align (MInt it)).

  Lemma discr_aligned_enum vars d sz al l :
    mty_wf (MEnum vars d sz al) → thin_ptr_aligned l al → discr_aligned d l.
  Proof.
    intros (_ & _ & _ & _ & _ & Hrd)%mty_wf_enum_inv Hl offset it Hin.
    destruct (proj1 (Forall_forall _ _) Hrd _ Hin) as [Ho Ha]. by eapply thin_ptr_aligned_field.
  Qed.

  Lemma discr_aligned_fb offset it fb ch l :
    discr_aligned (DBranch offset it fb ch) l → discr_aligned fb l.
  Proof. intros H offset' it' Hr. apply H, elem_of_discr_reads_branch. by right; left. Qed.

  Lemma discr_aligned_child offset it fb ch k r c l :
    ch !! k = Some (r, c) → discr_aligned (DBranch offset it fb ch) l → discr_aligned c l.
  Proof.
    intros Hk H offset' it' Hr. apply H, elem_of_discr_reads_branch. right; right.
    exists (r, c). split; [by eapply elem_of_list_lookup_2|done].
  Qed.

  (** The reads of the discriminator [d] have a positive size. *)
  Definition discr_reads_pos (d : discr) : Prop :=
    ∀ offset it, (offset, it) ∈ discr_reads d → (0 < int_size it)%nat.

  Lemma discr_reads_pos_enum vars d sz al : mty_wf (MEnum vars d sz al) → discr_reads_pos d.
  Proof.
    intros Hwf offset it. apply mty_wf_enum_inv in Hwf as [(_ & Hu & _) _].
    by eapply discr_uniform_pb_reads_pos.
  Qed.

  Lemma discr_reads_pos_fb offset it fb ch :
    discr_reads_pos (DBranch offset it fb ch) → discr_reads_pos fb.
  Proof. intros H offset' it' Hr. apply (H offset' it'), elem_of_discr_reads_branch. by right; left. Qed.

  Lemma discr_reads_pos_child offset it fb ch k r c :
    ch !! k = Some (r, c) → discr_reads_pos (DBranch offset it fb ch) → discr_reads_pos c.
  Proof.
    intros Hk H offset' it' Hr. apply (H offset' it'), elem_of_discr_reads_branch. right; right.
    exists (r, c). split; [by eapply elem_of_list_lookup_2|done].
  Qed.

  Lemma discr_expr_closed d l : is_closed [] (discr_expr d l).
  Proof.
    induction d as [t| |offset it fb ch IHfb IH] using discr_ind'; simpl; [done|done|].
    rewrite !andb_True. split; [|done].
    induction IH as [|[[lo hi] c] ch Hc _ IHch]; simpl; [by apply is_closed_weaken_nil|].
    rewrite !andb_True. split_and!; try done; by apply is_closed_weaken_nil.
  Qed.

  (** The selection of a child, once the integer [z] is read. *)
  Definition discr_test_at (z lo hi : Z) : expr :=
    Case (BinOp LeOp (MLit (VInt lo)) (MLit (VInt z)))
      [MLit (VBool false); BinOp LeOp (MLit (VInt z)) (MLit (VInt (hi - 1)))].
  Fixpoint discr_sel (z : Z) (ch : list ((Z * Z) * discr)) (fb : discr) (l : thin_ptr) : expr :=
    match ch with
    | [] => discr_expr fb l
    | ((lo, hi), c) :: ch => Case (discr_test_at z lo hi) [discr_sel z ch fb l; discr_expr c l]
    end.

  Lemma subst_discr_sel (z : Z) (ch : list ((Z * Z) * discr)) fb l :
    subst "z" (MLit (VInt z))
      ((fix go ch := match ch with
        | [] => discr_expr fb l
        | ((lo, hi), c) :: ch => Case (discr_test lo hi) [go ch; discr_expr c l]
        end) ch) = discr_sel z ch fb l.
  Proof.
    induction ch as [|[[lo hi] c] ch IH]; simpl; [by rewrite is_closed_nil_subst; [|apply discr_expr_closed]|].
    rewrite -IH. rewrite (_ : ∀ e el, subst "z" (MLit (VInt z)) (Case e el) =
      Case (subst "z" (MLit (VInt z)) e) (map (subst "z" (MLit (VInt z))) el)); [|done].
    rewrite /= (is_closed_nil_subst (discr_expr c l)); [done|apply discr_expr_closed].
  Qed.

  Lemma wp_discr_sel E (z : Z) (ch : list ((Z * Z) * discr)) fb l Φ :
    WP (match list_find (λ c, (c.1.1 ≤ z < c.1.2)%Z) ch with
        | Some (_, (_, c)) => discr_expr c l | None => discr_expr fb l end) @ E {{ Φ }} -∗
    WP discr_sel z ch fb l @ E {{ Φ }}.
  Proof.
    induction ch as [|[[lo hi] c] ch IH]; simpl; [by iIntros|]. iIntros "H".
    wp_bind (Case (discr_test_at _ _ _) _). rewrite /discr_test_at.
    wp_bind (BinOp _ _ _). wp_op. case_bool_decide.
    - wp_case. wp_op. case_bool_decide; wp_case.
      + rewrite decide_True; [done|lia].
      + rewrite decide_False; [|lia]. iApply IH.
        by destruct (list_find _ ch) as [[? [? ?]]|].
    - wp_case. wp_case. rewrite decide_False; [|lia]. iApply IH.
      by destruct (list_find _ ch) as [[? [? ?]]|].
  Qed.

  Lemma discr_depth_branch offset it fb ch k r c :
    ch !! k = Some (r, c) →
    (discr_depth fb < discr_depth (DBranch offset it fb ch) ∧
     discr_depth c < discr_depth (DBranch offset it fb ch))%nat.
  Proof.
    simpl. intros Hk. split; [lia|].
    cut (discr_depth c ≤ (fix go ch : nat := match ch with [] => 0%nat
      | (_, c) :: ch => Nat.max (discr_depth c) (go ch) end) ch)%nat; [lia|].
    revert k Hk. induction ch as [|[r' c'] ch IH]; intros [|k] Hk; simplify_eq/=; [lia|].
    specialize (IH k Hk). lia.
  Qed.

  Lemma wp_discr_expr_gen E d l (rd : nat → IntType → option Z) (rdok : nat → IntType → Prop)
      (R : nat → iProp Σ) t n Φ :
    discr_eval rd d = Some t → (discr_depth d ≤ n)%nat →
    (∀ offset it, (offset, it) ∈ discr_reads d → rdok offset it) →
    □ (∀ offset it z k, ⌜rdok offset it⌝ -∗ ⌜rd offset it = Some z⌝ -∗ R (S k) -∗
        WP Load Na1Ord (MInt it) (BinOp OffsetInbOp (MLit (VPtr l)) (MLit (VInt offset))) @ E {{ v, ⌜v = MLitV (VInt z)⌝ ∗ R k }}) -∗
    R n -∗ (∀ k, R k -∗ Φ (MLitV (VInt t))) -∗
    WP discr_expr d l @ E {{ Φ }}.
  Proof.
    iIntros (Hd Hn Hrd) "#Hload HR HΦ".
    iInduction d as [t'| |offset it fb ch] "IH" using discr_ind' forall (n Hd Hn Hrd).
    - simplify_eq/=. wp_value_head. by iApply "HΦ".
    - done.
    - rewrite discr_eval_branch in Hd. destruct (rd offset it) as [z|] eqn:Hz; simplify_eq/=.
      destruct n as [|n]; [lia|].
      have Hcl := discr_expr_closed (DBranch offset it fb ch) l.
      simpl in Hcl. apply andb_True in Hcl as [Hcl _].
      iApply (wp_bind (fill [AppRCtx (@RecV BAnon [BNamed "z"] _ Hcl) [] []])).
      iApply (wp_wand with "(Hload [%] [//] HR)").
      { apply Hrd, elem_of_discr_reads_branch. by left. }
      iIntros (v) "[-> HR] /=".
      set body := (fix go (ch : list ((Z * Z) * discr)) : expr := match ch with
        | [] => discr_expr fb l
        | ((lo, hi), c) :: ch => Case (discr_test lo hi) [go ch; discr_expr c l] end) ch.
      have Hpe : PureExec True 1 (App (Rec BAnon [BNamed "z"] body) [MLit (VInt z)])
          (subst "z" (MLit (VInt z)) body).
      { apply (pure_rec _ BAnon [BNamed "z"] body); [done| |exact Hcl|].
        - constructor; [|constructor]. by eexists (MLitV _).
        - rewrite /DoSubstL /=. reflexivity. }
      iApply (wp_pure_step_later _ _ _ _ _ _ _ Hpe); [done|].
      iIntros "!> _". rewrite subst_discr_sel. iApply wp_discr_sel.
      destruct (list_find _ ch) as [[k [r c]]|] eqn:Hf.
      + apply list_find_Some in Hf as (Hk & _ & _).
        have [_ Hc] := discr_depth_branch offset it fb ch k r c Hk.
        iDestruct (big_sepL_lookup _ _ k with "IH1") as "IHc"; [done|].
        iDestruct "IHc" as "#IHc". iApply ("IHc" with "[%] [%] [%] HR HΦ"); [done|simpl in *; lia|].
        intros offset' it' Hr'. apply Hrd, elem_of_discr_reads_branch. right; right.
        exists (r, c). split; [by eapply elem_of_list_lookup_2|done].
      + have [Hfb _] : (discr_depth fb < discr_depth (DBranch offset it fb ch) ∧ True)%nat.
        { split; [simpl; lia|done]. }
        iApply ("IH" with "[%] [%] [%] HR HΦ"); [done|simpl in *; lia|].
        intros offset' it' Hr'. apply Hrd, elem_of_discr_reads_branch. by right; left.
  Qed.

  Lemma wp_get_discr_gen E vars d sz al l (rd : nat → IntType → option Z)
      (rdok : nat → IntType → Prop) (R : nat → iProp Σ) t n Φ :
    thin_ptr_aligned l al → discr_eval rd d = Some t → (discr_depth d ≤ n)%nat →
    (∀ offset it, (offset, it) ∈ discr_reads d → rdok offset it) →
    □ (∀ offset it z k, ⌜rdok offset it⌝ -∗ ⌜rd offset it = Some z⌝ -∗ R (S k) -∗
        WP Load Na1Ord (MInt it) (BinOp OffsetInbOp (MLit (VPtr l)) (MLit (VInt offset))) @ E {{ v, ⌜v = MLitV (VInt z)⌝ ∗ R k }}) -∗
    R n -∗ (∀ k, R k -∗ Φ (MLitV (VInt t))) -∗
    WP GetDiscr (MEnum vars d sz al) (MLit (VPtr l)) @ E {{ Φ }}.
  Proof.
    iIntros (Hal Hd Hn Hrd) "#Hload HR HΦ". wp_pure (GetDiscr _ _).
    by iApply (wp_discr_expr_gen with "Hload HR HΦ").
  Qed.

  (** A discriminator gives [t] whatever the integers read are, as long as each one
      satisfies [ok] (a reader per read: e.g. when each read opens a guard anew). *)
  Fixpoint discr_eval_all (ok : nat → IntType → Z → Prop) (d : discr) (t : Z) : Prop :=
    match d with
    | DKnown t' => t' = t
    | DInvalid => False
    | DBranch offset it fb ch => ∀ z, ok offset it z →
        (fix go ch := match ch with
          | [] => discr_eval_all ok fb t
          | ((lo, hi), c) :: ch => if decide (lo ≤ z < hi)%Z then discr_eval_all ok c t else go ch
          end) ch
    end.

  Lemma discr_eval_all_branch ok fb ch t (z : Z) :
    (fix go ch := match ch with
      | [] => discr_eval_all ok fb t
      | ((lo, hi), c) :: ch => if decide (lo ≤ z < hi)%Z then discr_eval_all ok c t else go ch
      end) ch =
    match list_find (λ c, (c.1.1 ≤ z < c.1.2)%Z) ch with
    | Some (_, (_, c)) => discr_eval_all ok c t | None => discr_eval_all ok fb t end.
  Proof.
    induction ch as [|[[lo hi] c] ch IH]; simpl; [done|]. case_decide; [done|].
    rewrite IH. by destruct (list_find _ ch) as [[??]|].
  Qed.

  (** The discriminator after the step of [GetDiscr]. *)
  Lemma wp_discr_expr_rel E d l (rdok : nat → IntType → Prop)
      (ok : nat → IntType → Z → Prop) (R : nat → iProp Σ) t n Φ :
    discr_eval_all ok d t → (discr_depth d ≤ n)%nat →
    (∀ offset it, (offset, it) ∈ discr_reads d → rdok offset it) →
    □ (∀ offset it k, ⌜rdok offset it⌝ -∗ R (S k) -∗
        WP Load Na1Ord (MInt it) (BinOp OffsetInbOp (MLit (VPtr l)) (MLit (VInt offset))) @ E
          {{ v, ∃ z, ⌜v = MLitV (VInt z) ∧ ok offset it z⌝ ∗ R k }}) -∗
    R n -∗ (∀ k, R k -∗ Φ (MLitV (VInt t))) -∗
    WP discr_expr d l @ E {{ Φ }}.
  Proof.
    iIntros (Hd Hn Hrd) "#Hload HR HΦ".
    iInduction d as [t'| |offset it fb ch] "IH" using discr_ind' forall (n Hd Hn Hrd).
    - simplify_eq/=. wp_value_head. by iApply "HΦ".
    - done.
    - destruct n as [|n]; [simpl in Hn; lia|].
      have Hcl := discr_expr_closed (DBranch offset it fb ch) l.
      simpl in Hcl. apply andb_True in Hcl as [Hcl _].
      iApply (wp_bind (fill [AppRCtx (@RecV BAnon [BNamed "z"] _ Hcl) [] []])).
      iApply (wp_wand with "(Hload [%] HR)").
      { apply Hrd, elem_of_discr_reads_branch. by left. }
      iIntros (v) "(%z & [-> %Hz] & HR) /=".
      cbn [discr_eval_all] in Hd. specialize (Hd z Hz). rewrite discr_eval_all_branch in Hd.
      set body := (fix go (ch : list ((Z * Z) * discr)) : expr := match ch with
        | [] => discr_expr fb l
        | ((lo, hi), c) :: ch => Case (discr_test lo hi) [go ch; discr_expr c l] end) ch.
      have Hpe : PureExec True 1 (App (Rec BAnon [BNamed "z"] body) [MLit (VInt z)])
          (subst "z" (MLit (VInt z)) body).
      { apply (pure_rec _ BAnon [BNamed "z"] body); [done| |exact Hcl|].
        - constructor; [|constructor]. by eexists (MLitV _).
        - rewrite /DoSubstL /=. reflexivity. }
      iApply (wp_pure_step_later _ _ _ _ _ _ _ Hpe); [done|].
      iIntros "!> _". rewrite subst_discr_sel. iApply wp_discr_sel.
      destruct (list_find _ ch) as [[k [r c]]|] eqn:Hf.
      + apply list_find_Some in Hf as (Hk & _ & _).
        have [_ Hc] := discr_depth_branch offset it fb ch k r c Hk.
        iDestruct (big_sepL_lookup _ _ k with "IH1") as "IHc"; [done|].
        iDestruct "IHc" as "#IHc". iApply ("IHc" with "[%] [%] [%] HR HΦ"); [done|simpl in *; lia|].
        intros offset' it' Hr'. apply Hrd, elem_of_discr_reads_branch. right; right.
        exists (r, c). split; [by eapply elem_of_list_lookup_2|done].
      + have [Hfb _] : (discr_depth fb < discr_depth (DBranch offset it fb ch) ∧ True)%nat.
        { split; [simpl; lia|done]. }
        iApply ("IH" with "[%] [%] [%] HR HΦ"); [done|simpl in *; lia|].
        intros offset' it' Hr'. apply Hrd, elem_of_discr_reads_branch. by right; left.
  Qed.

  Lemma wp_get_discr_rel E vars d sz al l (rdok : nat → IntType → Prop)
      (ok : nat → IntType → Z → Prop) (R : nat → iProp Σ) t n Φ :
    thin_ptr_aligned l al → discr_eval_all ok d t → (discr_depth d ≤ n)%nat →
    (∀ offset it, (offset, it) ∈ discr_reads d → rdok offset it) →
    □ (∀ offset it k, ⌜rdok offset it⌝ -∗ R (S k) -∗
        WP Load Na1Ord (MInt it) (BinOp OffsetInbOp (MLit (VPtr l)) (MLit (VInt offset))) @ E
          {{ v, ∃ z, ⌜v = MLitV (VInt z) ∧ ok offset it z⌝ ∗ R k }}) -∗
    R n -∗ (∀ k, R k -∗ Φ (MLitV (VInt t))) -∗
    WP GetDiscr (MEnum vars d sz al) (MLit (VPtr l)) @ E {{ Φ }}.
  Proof.
    iIntros (Hal Hd Hn Hrd) "#Hload HR HΦ". wp_pure (GetDiscr _ _).
    by iApply (wp_discr_expr_rel with "Hload HR HΦ").
  Qed.

  (** A discriminator gives [t] whatever is read, if each value read is that of the
      reader [rd] once [φ] holds (e.g. [φ] is known at each opening of a guard of bytes
      fixed outside the guard), and some reader gives [t] (for a discriminator that
      reads nothing). *)
  Lemma discr_eval_all_fixed (φ : Prop) rd d t :
    (∃ rd0, discr_eval rd0 d = Some t) → (φ → discr_eval rd d = Some t) →
    discr_eval_all (λ offset it z, φ ∧ rd offset it = Some z) d t.
  Proof.
    have Haux : φ → ∀ d, discr_eval rd d = Some t →
      discr_eval_all (λ offset it z, φ ∧ rd offset it = Some z) d t.
    { intros Hφ d0. induction d0 as [t'| |offset it fb ch IHfb IH] using discr_ind'.
      - by intros [= ->].
      - done.
      - intros Hev. cbn [discr_eval_all]. intros z [_ Hz]. rewrite discr_eval_all_branch.
        rewrite discr_eval_branch Hz /= in Hev.
        destruct (list_find _ ch) as [[k [r c]]|] eqn:Hf.
        + apply list_find_Some in Hf as (Hk & _ & _). by apply (Forall_lookup_1 _ _ _ _ IH Hk).
        + by apply IHfb. }
    intros [rd0 H0] Hφd. destruct d as [t'| |offset it fb ch]; [by injection H0|done|].
    cbn [discr_eval_all]. intros z Hz. have Hd := Haux (proj1 Hz) _ (Hφd (proj1 Hz)).
    cbn [discr_eval_all] in Hd. by apply Hd.
  Qed.

  (** The load of a discriminator read: at the in-bounds offset [offset] of [l], from the
      allocation witness of [l] and the non-empty bytes read; owned, or through a guard (an
      opening for the offset step and the guarded load). *)
  Lemma wp_load_na_inb E l (offset : nat) m bs v :
    thin_ptr_aligned (l +ₗ offset) (mty_align m) → decode_value m bs = Some v → bs ≠ [] →
    (∀ σ, check_value σ m v) →
    {{{ thin_ptr_in_alloc l ∗ (l +ₗ offset) ↦b bs }}}
      Load Na1Ord m (BinOp OffsetInbOp (MLit (VPtr l)) (MLit (VInt offset))) @ E
    {{{ RET MLitV v; (l +ₗ offset) ↦b bs }}}.
  Proof.
    iIntros (Hal Hdec Hne Hc Φ) "H HΦ". wp_bind (BinOp _ _ _).
    iApply (wp_offset_inb_bytes with "H"); [lia|done|]. iIntros "!> Hbs".
    by iApply (wp_load_na with "Hbs").
  Qed.

  Lemma wp_load_na_inb_guarded E l (offset : nat) m v G P (Ψ : list abyte → Prop) d :
    ↑naN ⊆ E → (∀ bs, Ψ bs → thin_ptr_aligned (l +ₗ offset) (mty_align m)) →
    (∀ bs, Ψ bs → decode_value m bs = Some v) → (∀ bs, Ψ bs → bs ≠ []) →
    (∀ σ, check_value σ m v) →
    {{{ (G &&{↑naN; d}&&> P) ∗
        □ (P -∗ ∃ bs, ⌜Ψ bs⌝ ∗ thin_ptr_in_alloc l ∗ (l +ₗ offset) ↦b bs ∗ ((l +ₗ offset) ↦b bs -∗ P)) ∗
        G ∗ £(3 * d) }}}
      Load Na1Ord m (BinOp OffsetInbOp (MLit (VPtr l)) (MLit (VInt offset))) @ E
    {{{ RET MLitV v; G }}}.
  Proof.
    iIntros (? Hal Hdec Hne Hc Φ) "(#Guard & #HP & G & £) HΦ".
    rewrite (_ : (3 * d = d + 2 * d)%nat); [|lia]. iDestruct "£" as "[£o £]".
    wp_bind (BinOp _ _ _).
    iApply (wp_offset_inb_guarded _ _ _ G P Ψ d with "[$G $£o $Guard $HP]"); [done|lia|done|].
    iIntros "!> G".
    iApply (wp_load_na_guarded_gen _ _ _ v G P Ψ d with "[$G $£ $Guard] HΦ"); [done|done|done|done|].
    iIntros "!> HPx". iDestruct ("HP" with "HPx") as (bs Hbs) "(_ & Hbs & Cl)".
    iExists bs. by iFrame.
  Qed.

  (** The reader of the integers in chunks [(offset, bytes)] of the bytes of an enum. *)
  Fixpoint chunks_reader (cs : list (nat * list abyte)) (offset : nat) (it : IntType) : option Z :=
    match cs with
    | [] => None
    | (o, bs) :: cs =>
        if decide (o ≤ offset ∧ offset + int_size it ≤ o + length bs)%nat
        then decode_int it (list_slice (offset - o) (int_size it) bs)
        else chunks_reader cs offset it
    end.

  Definition chunks_own (l : thin_ptr) (cs : list (nat * list abyte)) : iProp Σ :=
    [∗ list] c ∈ cs, (l +ₗ (c.1 : nat)) ↦b c.2.

  Lemma heap_mapsto_bytes_split l bs k n :
    (k + n ≤ length bs)%nat →
    l ↦b bs ⊣⊢ l ↦b take k bs ∗ (l +ₗ k) ↦b list_slice k n bs ∗ (l +ₗ (k + n)%nat) ↦b drop (k + n) bs.
  Proof.
    intros Hk. transitivity (l ↦b (take k bs ++ list_slice k n bs ++ drop (k + n) bs))%I.
    { by rewrite /list_slice -{1}(take_drop k bs) -{1}(take_drop n (drop k bs)) drop_drop. }
    rewrite !heap_mapsto_bytes_app shift_thin_ptr_assoc_nat /list_slice !length_take length_drop.
    do 3 f_equiv; [f_equal; lia|]. do 2 f_equal. lia.
  Qed.

  Lemma chunks_reader_acc l cs offset it z :
    chunks_reader cs offset it = Some z →
    chunks_own l cs -∗ ∃ bs, ⌜decode_value (MInt it) bs = Some (VInt z)⌝ ∗ (l +ₗ offset) ↦b bs ∗
      ((l +ₗ offset) ↦b bs -∗ chunks_own l cs).
  Proof.
    rewrite /chunks_own. induction cs as [|[o bs] cs IH]; simpl; [done|].
    case_decide as Hin; last first.
    { iIntros (Hz) "[Hc Hcs]". iDestruct (IH Hz with "Hcs") as (bs') "(? & ? & Cl)".
      iExists bs'. iFrame. iIntros "H". iFrame. by iApply "Cl". }
    iIntros (Hz) "[Hc $]".
    have Hsp := heap_mapsto_bytes_split (l +ₗ o) bs (offset - o) (int_size it) ltac:(lia).
    rewrite shift_thin_ptr_assoc_nat (_ : (o + (offset - o) = offset)%nat) in Hsp; [|lia].
    iDestruct (Hsp with "Hc") as "(Ht & Hs & Hd)".
    iExists (list_slice (offset - o) (int_size it) bs). iSplit; [by rewrite /= Hz|].
    iFrame "Hs". iIntros "Hs". iApply Hsp. iFrame.
  Qed.

  (** Owned chunks. *)
  Lemma wp_get_discr E vars d sz al l cs t Φ :
    mty_wf (MEnum vars d sz al) → thin_ptr_aligned l al →
    discr_eval (chunks_reader cs) d = Some t →
    thin_ptr_in_alloc l -∗ chunks_own l cs -∗ (chunks_own l cs -∗ Φ (MLitV (VInt t))) -∗
    WP GetDiscr (MEnum vars d sz al) (MLit (VPtr l)) @ E {{ Φ }}.
  Proof.
    iIntros (Hwf Hal Hd) "#Hw Hcs HΦ".
    iApply (wp_get_discr_gen _ _ _ _ _ _ _
      (λ offset it, thin_ptr_aligned (l +ₗ offset) (mty_align (MInt it)) ∧ (0 < int_size it)%nat)
      (λ _, chunks_own l cs) _ (discr_depth d) with "[] Hcs [HΦ]"); [done|done|done| | |by iIntros (k)].
    { intros offset it Hr. split; [by eapply (discr_aligned_enum vars d sz al)|].
      by eapply discr_reads_pos_enum. }
    iIntros "!>" (offset it z k [Hoffset Hpos] Hz) "Hcs".
    iDestruct (chunks_reader_acc with "Hcs") as (bs) "(%Hbs & Hbs & Cl)"; [done|].
    iApply (wp_load_na_inb with "[$Hw $Hbs]"); [done|done| |solve_check_value_triv|].
    { intros ->. apply decode_value_length in Hbs. simpl in Hbs. lia. }
    iIntros "!> Hbs". iSplit; [done|]. by iApply "Cl".
  Qed.

  (** Guarded chunks: [P] holds chunks of bytes ([Ψ cs]) from which [rd] reads. *)
  Lemma wp_get_discr_guarded E vars d sz al l G P (Ψ : list (nat * list abyte) → Prop) rd
      dg n t Φ :
    ↑naN ⊆ E → mty_wf (MEnum vars d sz al) → thin_ptr_aligned l al →
    discr_eval rd d = Some t → (discr_depth d ≤ n)%nat →
    (∀ cs offset it z, Ψ cs → rd offset it = Some z → chunks_reader cs offset it = Some z) →
    thin_ptr_in_alloc l -∗ (G &&{↑naN; dg}&&> P) -∗
    □ (P -∗ ∃ cs, ⌜Ψ cs⌝ ∗ chunks_own l cs ∗ (chunks_own l cs -∗ P)) -∗
    G -∗ £(3 * dg * n) -∗ (G -∗ Φ (MLitV (VInt t))) -∗
    WP GetDiscr (MEnum vars d sz al) (MLit (VPtr l)) @ E {{ Φ }}.
  Proof.
    iIntros (? Hwf Hal Hd Hn Hrd) "#Hw #Guard #HP G £ HΦ".
    iApply (wp_get_discr_gen _ _ _ _ _ _ rd
      (λ offset it, thin_ptr_aligned (l +ₗ offset) (mty_align (MInt it)) ∧ (0 < int_size it)%nat)
      (λ k, G ∗ £(3 * dg * k))%I _ n with "[] [$G $£] [HΦ]");
      [done|done|done| | |by iIntros (k) "[G _]"; iApply "HΦ"].
    { intros offset it Hr. split; [by eapply (discr_aligned_enum vars d sz al)|].
      by eapply discr_reads_pos_enum. }
    iIntros "!>" (offset it z k [Hoffset Hpos] Hz) "[G £]".
    rewrite (_ : (3 * dg * S k = 3 * dg + 3 * dg * k)%nat); [|lia].
    iDestruct "£" as "[£ £']".
    iApply (wp_load_na_inb_guarded _ _ _ _ (VInt z) G P
      (λ bs, decode_value (MInt it) bs = Some (VInt z)) dg with "[$G $£ $Guard]");
      [done|intros ??; exact Hoffset|done| |solve_check_value_triv| |].
    { intros bs Hbs ->. apply decode_value_length in Hbs. simpl in Hbs. lia. }
    { iIntros "!> HPx". iDestruct ("HP" with "HPx") as (cs Hcs) "[Hcs Cl]".
      iDestruct (chunks_reader_acc with "Hcs") as (bs) "(%Hbs & Hbs & Cl')"; [by eapply Hrd|].
      iExists bs. iFrame "Hw Hbs". iSplit; [done|]. iIntros "Hbs". iApply "Cl". by iApply "Cl'". }
    iIntros "!> G". iSplit; [done|]. iFrame.
  Qed.

  (** Guarded bytes fixed outside the guard (frozen: each opening of the guard gives [φ]
      and the bytes of the reads of the reader [rd]): each read of the discriminator reads
      the integer of [rd], whatever its depth (the first read gives [φ]), with the allocation
      witness of [l]. Each read is an in-bounds offset and a guarded load, each paid with the
      later credits of a time receipt ([⧖n]). After the step of [GetDiscr]. *)
  Lemma wp_discr_expr_frozen E d l G P rd (φ : Prop) dg n t Φ :
    ↑advN ∪ ↑timeN ⊆ E → ↑naN ⊆ E ∖ ↑advN → (2 * dg ≤ advance_credits n)%nat →
    (φ → discr_aligned d l) → discr_reads_pos d →
    (∃ rd0, discr_eval rd0 d = Some t) → (φ → discr_eval rd d = Some t) →
    time_ctx -∗ ⧖n -∗ (G &&{↑naN; dg}&&> P) -∗
    □ (P -∗ ⌜φ⌝ ∗ ∀ offset it z, ⌜(0 < int_size it)%nat⌝ -∗ ⌜rd offset it = Some z⌝ -∗ thin_ptr_in_alloc l ∗
        ∃ bs, ⌜decode_value (MInt it) bs = Some (VInt z)⌝ ∗ (l +ₗ offset) ↦b bs ∗
          ((l +ₗ offset) ↦b bs -∗ P)) -∗
    G -∗ (G -∗ Φ (MLitV (VInt t))) -∗
    WP discr_expr d l @ E {{ Φ }}.
  Proof.
    iIntros (?? Hdg Hal Hpos Hd0 Hd) "#TIME #⧖ #Guard #HP G HΦ".
    iInduction d as [t'| |offset it fb ch] "IH" using discr_ind' forall (Hal Hpos Hd0 Hd).
    - destruct Hd0 as [rd0 Hrd0]. simplify_eq/=. wp_value_head. by iApply "HΦ".
    - by destruct Hd0 as [? ?].
    - have Hcl := discr_expr_closed (DBranch offset it fb ch) l.
      simpl in Hcl. apply andb_True in Hcl as [Hcl _].
      have Hp : (0 < int_size it)%nat by apply (Hpos offset it), elem_of_discr_reads_branch; left.
      iApply (wp_bind (fill [AppRCtx (@RecV BAnon [BNamed "z"] _ Hcl) [] []])).
      iApply (wp_bind (fill [LoadCtx Na1Ord (MInt it)])).
      iApply (wp_persistent_time_receipt with "TIME ⧖"); [done|]. iIntros "£ _".
      iDestruct (lc_weaken dg with "£") as "£"; [lia|].
      iApply (wp_offset_inb_guarded _ _ _ G P
        (λ bs, ∃ z, rd offset it = Some z ∧ decode_value (MInt it) bs = Some (VInt z)) dg
        with "[$G $£ $Guard]"); [done|lia| | |].
      { intros bs (z & _ & Hbs) ->. apply decode_value_length in Hbs. simpl in Hbs. lia. }
      { iIntros "!> HPx". iDestruct ("HP" with "HPx") as (Hφ) "Acc".
        have Hev := Hd Hφ. rewrite discr_eval_branch in Hev.
        destruct (rd offset it) as [z|] eqn:Hz; [|done].
        iDestruct ("Acc" $! offset it z Hp Hz) as "[Hw (%bs & %Hbs & Hbs & Cl)]".
        iExists bs. iFrame "Hw Hbs Cl". iPureIntro. by exists z. }
      iIntros "!> G /=".
      iApply (wp_persistent_time_receipt with "TIME ⧖"); [done|]. iIntros "£ _".
      iDestruct (lc_weaken (2 * dg) with "£") as "£"; [done|].
      iApply (wp_load_na_guarded_ex _ _ _ G P
        (λ bs, φ ∧ ∃ z, rd offset it = Some z ∧
          decode_value (MInt it) bs = Some (VInt z)) dg with "[$G $£ $Guard]"); [done| |..].
      { intros bs [Hφ _]. apply Hal; [done|]. apply elem_of_discr_reads_branch. by left. }
      { intros bs (_ & z & _ & ->). by eexists. }
      { intros bs v σ _ _. apply check_value_triv. by left. }
      { iIntros "!> HPx". iDestruct ("HP" with "HPx") as (Hφ) "Acc".
        have Hev := Hd Hφ. rewrite discr_eval_branch in Hev.
        destruct (rd offset it) as [z|] eqn:Hz; [|done].
        iDestruct ("Acc" $! offset it z Hp Hz) as "[_ (%bs & %Hbs & Hbs & Cl)]".
        iExists bs. iFrame "Hbs Cl". iPureIntro. split; [done|by exists z]. }
      iIntros "!>" (v) "[%Hv G] /=". destruct Hv as (bs & (Hφ & z & Hz & Hd') & Hd'').
      rewrite Hd' in Hd''. injection Hd'' as <-.
      have Hev := Hd Hφ. rewrite discr_eval_branch Hz /= in Hev.
      set body := (fix go (ch : list ((Z * Z) * discr)) : expr := match ch with
        | [] => discr_expr fb l
        | ((lo, hi), c) :: ch => Case (discr_test lo hi) [go ch; discr_expr c l] end) ch.
      have Hpe : PureExec True 1 (App (Rec BAnon [BNamed "z"] body) [MLit (VInt z)])
          (subst "z" (MLit (VInt z)) body).
      { apply (pure_rec _ BAnon [BNamed "z"] body); [done| |exact Hcl|].
        - constructor; [|constructor]. by eexists (MLitV _).
        - rewrite /DoSubstL /=. reflexivity. }
      iApply (wp_pure_step_later _ _ _ _ _ _ _ Hpe); [done|].
      iIntros "!> _". rewrite subst_discr_sel. iApply wp_discr_sel.
      revert Hev. destruct (list_find _ ch) as [[k [r c]]|] eqn:Hf; intros Hev.
      + apply list_find_Some in Hf as (Hk & _ & _).
        iDestruct (big_sepL_lookup _ _ k with "IH1") as "IHc"; [done|].
        iDestruct "IHc" as "#IHc".
        iApply ("IHc" with "[%] [%] [%] [%] G HΦ");
          [intros ?; by eapply discr_aligned_child, Hal|by eapply discr_reads_pos_child|
           by exists rd|by intros _].
      + iApply ("IH" with "[%] [%] [%] [%] G HΦ");
          [intros ?; by eapply discr_aligned_fb, Hal|by eapply discr_reads_pos_fb|
           by exists rd|by intros _].
  Qed.

  Lemma wp_get_discr_frozen E vars d sz al l G P cs (φ : Prop) dg n t Φ :
    ↑advN ∪ ↑timeN ⊆ E → ↑naN ⊆ E ∖ ↑advN → (2 * dg ≤ advance_credits n)%nat →
    mty_wf (MEnum vars d sz al) → thin_ptr_aligned l al →
    (∃ rd0, discr_eval rd0 d = Some t) → (φ → discr_eval (chunks_reader cs) d = Some t) →
    thin_ptr_in_alloc l -∗ time_ctx -∗ ⧖n -∗ (G &&{↑naN; dg}&&> P) -∗
    □ (P -∗ ⌜φ⌝ ∗ chunks_own l cs ∗ (chunks_own l cs -∗ P)) -∗
    G -∗ (G -∗ Φ (MLitV (VInt t))) -∗
    WP GetDiscr (MEnum vars d sz al) (MLit (VPtr l)) @ E {{ Φ }}.
  Proof.
    iIntros (??? Hwf Hal ??) "#Hw #TIME #⧖ #Guard #HP G HΦ". wp_pure (GetDiscr _ _).
    iApply (wp_discr_expr_frozen _ _ _ _ _ (chunks_reader cs) with "TIME ⧖ Guard [] G HΦ");
      [done|done|done| |by eapply discr_reads_pos_enum|done|done|].
    - intros _. by apply (discr_aligned_enum vars d sz al).
    - iIntros "!> HPx". iDestruct ("HP" with "HPx") as (Hφ) "[Hcs Cl]". iSplit; [done|].
      iIntros (offset it z _ Hz). iFrame "Hw".
      iDestruct (chunks_reader_acc with "Hcs") as (bs) "(%Hbs & Hbs & Cl')";
        [done|]. iExists bs. iFrame "Hbs". iSplit; [done|]. iIntros "Hbs". iApply "Cl".
      by iApply "Cl'".
  Qed.
End get_discr.

(** ** Intrinsics: [Abort] (MiniRust's [Abort]) does not return, so it satisfies every
    postcondition. *)
Section intrinsics.
  Context `{!lrustGS Σ}.

  Lemma wp_abort E Φ : ⊢ WP Abort @ E {{ Φ }}.
  Proof. iLöb as "IH". wp_pure _. iApply "IH". Qed.
End intrinsics.
