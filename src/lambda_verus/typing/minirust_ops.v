From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type int bool value_ctx pptr rptr.
From lrust.typing Require Import programs freeable_util struct.
From lrust.lang Require Import notation proofmode.
Set Default Proof Using "Type".
Open Scope Z_scope.

(** * Typing rules of MiniRust's operators and intrinsics

The rules of the operators of [lang/minirust_ops.v] (see [design_docs/minirust-ops.md], with
the table of the operators that have a rule, and of those that have none and why) on the
values [p ◁ᵥ ty] of the integers [int_ty it], the Booleans [bool_ty], the raw pointers
[ptr_ty] and [rptr_ty k]. The values of MiniRust are unbounded integers; an operation that is
UB on overflow (the unchecked arithmetic, the division and the remainder) or on a zero divisor
has the absence of UB as a precondition of its specification, which the verifier proves (the
proof gets it from the prophecy observation, [proph_obs_sat]); the wrapping operations give
the wrapped result ([int_wrap]). Both operands are consumed, as in lambda-Rust (the values
here are [Copy]: duplicate them before with [copy_val_tctx_incl] to keep them). The
comparisons of integers have a [let] form ([type_lt] for [type_lt_instr], etc.); the other
rules are used with [type_let]. The in-bounds pointer operations ([OffsetInbOp],
[OffsetFromOp true]) need the bytes between the pointers to be live: their rules take a box
([own_ty]) or a permission ([points_to_ty]) of the bytes, whose freeable permission shows it. *)

Section minirust_ops.
  Context `{!typeG Σ}.

  Lemma int_ty_val_inv it z w :
    (int_ty it).(ty_val) z = Some w → w = VInt z ∧ int_in_range it z.
  Proof. rewrite -ty_val_eq /=. case_decide; [|done]. by intros [= <-]. Qed.

  Lemma bool_ty_val b : bool_ty.(ty_val) b = Some (VBool b).
  Proof. by rewrite -ty_val_eq. Qed.

  Lemma ptr_ty_val_inv l w : ptr_ty.(ty_val) l = Some w → w = VPtr l ∧ ptr_valid l.
  Proof. rewrite -ty_val_eq /=. case_decide; [|done]. by intros [= <-]. Qed.

  Lemma ptr_ty_val l : ptr_valid l → ptr_ty.(ty_val) l = Some (VPtr l).
  Proof. intros. rewrite -ty_val_eq /=. by rewrite decide_True. Qed.

  (** The wrapping into a type that has a value is in its range (a signed type of size 0 has
      no value). *)
  Lemma int_wrap_in_range_of it z z0 : int_in_range it z0 → int_in_range it (int_wrap it z).
  Proof.
    intros Hz0. destruct (int_size it) as [|n] eqn:Hs; [|apply int_wrap_in_range; lia].
    move: Hz0. rewrite /int_wrap /int_in_range /int_modulus Hs /= Z.mod_1_r.
    destruct (int_signed it); simpl; lia.
  Qed.

  (** A small non-negative integer is in the range of every integer type of non-zero size
      (e.g. [usize], [isize], whose size [PTR_SIZE] is abstract). *)
  Lemma int_in_range_small it z : (0 < int_size it)%nat → 0 ≤ z < 128 → int_in_range it z.
  Proof.
    intros Hs Hz. have HM : 256 ≤ int_modulus it.
    { rewrite /int_modulus. rewrite -{1}(Z.pow_1_r 256). apply Z.pow_le_mono_r; lia. }
    rewrite /int_in_range. destruct (int_signed it); [|lia].
    have := Z.div_le_mono 256 (int_modulus it) 2 ltac:(lia) HM.
    have -> : 256 / 2 = 128 by done. lia.
  Qed.

  (** A Boolean constant (MiniRust's [Constant::Bool]). *)
  Lemma type_val_bool_instr (b: bool) E L I :
    typed_instr E L I +[] (MLit (VBool b)) (λ v, +[v ◁ᵥ bool_ty]) (λ post _, post -[b]).
  Proof.
    iIntros (?????) "_ _ _ _ _ _ $$ _ Obs". iMod persistent_time_receipt_0 as "⧖".
    iApply wp_value. iExists -[b]. iFrame "Obs". iSplit; [|done].
    rewrite tctx_val_val. iExists 0%nat. iFrame "⧖". iPureIntro. apply bool_ty_val.
  Qed.

  (** Weakening the specification of an instruction. *)
  Local Lemma typed_instr_wkn {𝔄l 𝔅l} E L I (T: tctx 𝔄l) e (T': val → tctx 𝔅l) tr tr' :
    (∀ post xl mask π, tr' post xl mask π → tr post xl mask π) →
    typed_instr E L I T e T' tr → typed_instr E L I T e T' tr'.
  Proof.
    iIntros (Himp Hty tid post mask iκs xl) "LFT LCNT TIME PROPH UNIQ E L I T Obs".
    iApply (Hty with "LFT LCNT TIME PROPH UNIQ E L I T"). iApply (proph_obs_impl with "Obs").
    intros π. apply Himp.
  Qed.

  (** A binary operation [op] whose result [f x1 x2] (of the type [ty]) needs [P x1 x2]. *)
  Local Lemma type_bin_op_instr {𝔄 𝔅 ℭ} `{!NoCell 𝔄, !NoCell 𝔅, !NoCell ℭ}
      (ty1: type 𝔄) (ty2: type 𝔅) (ty: type ℭ) op (f: ~~𝔄 → ~~𝔅 → ~~ℭ)
      (P: ~~𝔄 → ~~𝔅 → Prop) tr p1 p2 E L I :
    (∀ x1 x2 w1 w2, ty1.(ty_val) x1 = Some w1 → ty2.(ty_val) x2 = Some w2 → P x1 x2 →
      ∃ w, PureExec True 1 (BinOp op (MLit w1) (MLit w2)) (MLit w) ∧
        ty.(ty_val) (f x1 x2) = Some w) →
    (∀ x d tid, ⊢ ty.(ty_gho_own) x d d tid) →
    (∀ post x1 x2 mask π, tr post -[x1; x2] mask π → P x1 x2 ∧ post -[f x1 x2] mask π) →
    typed_instr E L I +[p1 ◁ᵥ ty1; p2 ◁ᵥ ty2] (BinOp op p1 p2) (λ v, +[v ◁ᵥ ty]) tr.
  Proof.
    iIntros (Hop Hgho Htr tid post mask iκs [x1 [x2 []]]) "_ _ _ #PROPH _ _ $$ (p1 & p2 & _) #Obs".
    iMod (proph_obs_sat with "PROPH Obs") as %[π0 [HP _]%Htr]; [solve_ndisj|].
    wp_bind p1. iApply (wp_val with "p1"). iIntros (w1 d1 _ Hw1) "_ _".
    wp_bind p2. iApply (wp_val with "p2"). iIntros (w2 d2 _ Hw2) "_ _". simpl.
    destruct (Hop x1 x2 w1 w2 Hw1 Hw2 HP) as (w & Hpure & Hw).
    iMod persistent_time_receipt_0 as "⧖".
    eapply (tac_wp_pure []); [apply Hpure|done|tc_solve|simpl; iApply wp_value].
    iExists -[f x1 x2]. iSplit.
    - iSplit; [|done]. rewrite tctx_val_val. iExists 0%nat. iFrame "⧖".
      iSplit; [done|]. iApply Hgho.
    - iApply proph_obs_impl; [|done]=> π /Htr [_ ?]. done.
  Qed.

  (** A unary operation [op] whose result [f x] (of the type [ty]) needs [P x]. *)
  Local Lemma type_un_op_instr {𝔄 𝔅} `{!NoCell 𝔄, !NoCell 𝔅}
      (ty1: type 𝔄) (ty: type 𝔅) op (f: ~~𝔄 → ~~𝔅) (P: ~~𝔄 → Prop) tr p E L I :
    (∀ x w, ty1.(ty_val) x = Some w → P x →
      ∃ w', un_op_eval op w = Some w' ∧ ty.(ty_val) (f x) = Some w') →
    (∀ x d tid, ⊢ ty.(ty_gho_own) x d d tid) →
    (∀ post x mask π, tr post -[x] mask π → P x ∧ post -[f x] mask π) →
    (∀ σ y w, ty.(ty_val) y = Some w → un_op_check σ op w) →
    typed_instr E L I +[p ◁ᵥ ty1] (UnOp op p) (λ v, +[v ◁ᵥ ty]) tr.
  Proof.
    iIntros (Hop Hgho Htr Hck tid post mask iκs [x []]) "_ _ _ #PROPH _ _ $$ (p & _) #Obs".
    iMod (proph_obs_sat with "PROPH Obs") as %[π0 [HP _]%Htr]; [solve_ndisj|].
    wp_bind p. iApply (wp_val with "p"). iIntros (w d _ Hw) "_ _". simpl.
    destruct (Hop x w Hw HP) as (w' & Hev & Hw').
    iMod persistent_time_receipt_0 as "⧖".
    eapply (tac_wp_pure []); [apply pure_un_op; [done|intros σ; by eapply Hck]|done|tc_solve|simpl; iApply wp_value].
    iExists -[f x]. iSplit.
    - iSplit; [|done]. rewrite tctx_val_val. iExists 0%nat. iFrame "⧖".
      iSplit; [done|]. iApply Hgho.
    - iApply proph_obs_impl; [|done]=> π /Htr [_ ?]. done.
  Qed.

  (** ** Integer operations ([IntOp op it]): the result is [int_wrap it r] for the result
      [r] of [int_bin_op_eval], if it is not UB. *)
  Lemma type_int_op_instr op it p1 p2 E L I :
    typed_instr E L I +[p1 ◁ᵥ int_ty it; p2 ◁ᵥ int_ty it] (BinOp (IntOp op it) p1 p2)
      (λ v, +[v ◁ᵥ int_ty it])
      (λ post '-[z1; z2], λ mask π, ∃ r, int_bin_op_eval op it z1 z2 = Some r ∧
        post -[int_wrap it r] mask π).
  Proof.
    eapply (type_bin_op_instr (int_ty it) (int_ty it) (int_ty it) _ (λ z1 z2, int_wrap it (default 0 (int_bin_op_eval op it z1 z2)))
      (λ z1 z2, is_Some (int_bin_op_eval op it z1 z2))).
    - intros z1 z2 w1 w2 [-> ?]%int_ty_val_inv [-> _]%int_ty_val_inv [r Hr].
      eexists. split; [by apply pure_int_op|]. rewrite Hr /=.
      apply int_ty_val. by eapply int_wrap_in_range_of.
    - done.
    - intros post z1 z2 mask π (r & Hr & ?). rewrite Hr /=. by eexists.
  Qed.

  (** The specialized rules: an operation [op] with the result [z] of [it] if [P] holds. *)
  Local Lemma type_int_op_spec_instr op it (f: Z → Z → Z) (P: Z → Z → Prop) tr p1 p2 E L I :
    (∀ z1 z2, int_in_range it z1 → int_in_range it z2 → P z1 z2 →
      ∃ r, int_bin_op_eval op it z1 z2 = Some r ∧ int_wrap it r = f z1 z2) →
    (∀ post z1 z2 mask π, tr post -[z1; z2] mask π → P z1 z2 ∧ post -[f z1 z2] mask π) →
    typed_instr E L I +[p1 ◁ᵥ int_ty it; p2 ◁ᵥ int_ty it] (BinOp (IntOp op it) p1 p2)
      (λ v, +[v ◁ᵥ int_ty it]) tr.
  Proof.
    intros Hf Htr. eapply (type_bin_op_instr (int_ty it) (int_ty it) (int_ty it) _ f P); [|done|done].
    intros z1 z2 w1 w2 [-> ?]%int_ty_val_inv [-> ?]%int_ty_val_inv HP.
    destruct (Hf z1 z2) as (r & Hr & <-); [done..|].
    eexists. split; [by apply pure_int_op|]. apply int_ty_val. by eapply int_wrap_in_range_of.
  Qed.

  (** *** Wrapping arithmetic ([Add], [Sub], [Mul]) *)
  Lemma type_add_instr it p1 p2 E L I :
    typed_instr E L I +[p1 ◁ᵥ int_ty it; p2 ◁ᵥ int_ty it] (BinOp (IntOp IAdd it) p1 p2)
      (λ v, +[v ◁ᵥ int_ty it]) (λ post '-[z1; z2], post -[int_wrap it (z1 + z2)]).
  Proof.
    apply (type_int_op_spec_instr _ _ (λ z1 z2, int_wrap it (z1 + z2)) (λ _ _, True)); [|done].
    intros. by eexists.
  Qed.

  Lemma type_sub_instr it p1 p2 E L I :
    typed_instr E L I +[p1 ◁ᵥ int_ty it; p2 ◁ᵥ int_ty it] (BinOp (IntOp ISub it) p1 p2)
      (λ v, +[v ◁ᵥ int_ty it]) (λ post '-[z1; z2], post -[int_wrap it (z1 - z2)]).
  Proof.
    apply (type_int_op_spec_instr _ _ (λ z1 z2, int_wrap it (z1 - z2)) (λ _ _, True)); [|done].
    intros. by eexists.
  Qed.

  Lemma type_mul_instr it p1 p2 E L I :
    typed_instr E L I +[p1 ◁ᵥ int_ty it; p2 ◁ᵥ int_ty it] (BinOp (IntOp IMul it) p1 p2)
      (λ v, +[v ◁ᵥ int_ty it]) (λ post '-[z1; z2], post -[int_wrap it (z1 * z2)]).
  Proof.
    apply (type_int_op_spec_instr _ _ (λ z1 z2, int_wrap it (z1 * z2)) (λ _ _, True)); [|done].
    intros. by eexists.
  Qed.

  (** *** Unchecked arithmetic: UB on overflow, so the result must be in the range of [it]. *)
  Lemma type_add_unchecked_instr it p1 p2 E L I :
    typed_instr E L I +[p1 ◁ᵥ int_ty it; p2 ◁ᵥ int_ty it] (BinOp (IntOp IAddUnchecked it) p1 p2)
      (λ v, +[v ◁ᵥ int_ty it])
      (λ post '-[z1; z2], λ mask π, int_in_range it (z1 + z2) ∧ post -[z1 + z2] mask π).
  Proof.
    apply (type_int_op_spec_instr _ _ (λ z1 z2, z1 + z2) (λ z1 z2, int_in_range it (z1 + z2)));
      [|done].
    intros z1 z2 _ _ ?. eexists. rewrite /= decide_True //. split; [done|]. by apply int_wrap_id.
  Qed.

  Lemma type_sub_unchecked_instr it p1 p2 E L I :
    typed_instr E L I +[p1 ◁ᵥ int_ty it; p2 ◁ᵥ int_ty it] (BinOp (IntOp ISubUnchecked it) p1 p2)
      (λ v, +[v ◁ᵥ int_ty it])
      (λ post '-[z1; z2], λ mask π, int_in_range it (z1 - z2) ∧ post -[z1 - z2] mask π).
  Proof.
    apply (type_int_op_spec_instr _ _ (λ z1 z2, z1 - z2) (λ z1 z2, int_in_range it (z1 - z2)));
      [|done].
    intros z1 z2 _ _ ?. eexists. rewrite /= decide_True //. split; [done|]. by apply int_wrap_id.
  Qed.

  Lemma type_mul_unchecked_instr it p1 p2 E L I :
    typed_instr E L I +[p1 ◁ᵥ int_ty it; p2 ◁ᵥ int_ty it] (BinOp (IntOp IMulUnchecked it) p1 p2)
      (λ v, +[v ◁ᵥ int_ty it])
      (λ post '-[z1; z2], λ mask π, int_in_range it (z1 * z2) ∧ post -[z1 * z2] mask π).
  Proof.
    apply (type_int_op_spec_instr _ _ (λ z1 z2, z1 * z2) (λ z1 z2, int_in_range it (z1 * z2)));
      [|done].
    intros z1 z2 _ _ ?. eexists. rewrite /= decide_True //. split; [done|]. by apply int_wrap_id.
  Qed.

  (** *** Division and remainder: UB on a zero divisor and on overflow ([int::MIN / -1]).
      They truncate towards zero ([Z.quot], [Z.rem]). *)
  Lemma type_div_instr it p1 p2 E L I :
    typed_instr E L I +[p1 ◁ᵥ int_ty it; p2 ◁ᵥ int_ty it] (BinOp (IntOp IDiv it) p1 p2)
      (λ v, +[v ◁ᵥ int_ty it])
      (λ post '-[z1; z2], λ mask π, z2 ≠ 0 ∧ int_in_range it (z1 ÷ z2) ∧ post -[z1 ÷ z2] mask π).
  Proof.
    apply (type_int_op_spec_instr _ _ (λ z1 z2, z1 ÷ z2)
      (λ z1 z2, z2 ≠ 0 ∧ int_in_range it (z1 ÷ z2))); [|naive_solver].
    intros z1 z2 _ _ ?. eexists. rewrite /= decide_True //. split; [done|].
    apply int_wrap_id. naive_solver.
  Qed.

  Lemma type_div_exact_instr it p1 p2 E L I :
    typed_instr E L I +[p1 ◁ᵥ int_ty it; p2 ◁ᵥ int_ty it] (BinOp (IntOp IDivExact it) p1 p2)
      (λ v, +[v ◁ᵥ int_ty it])
      (λ post '-[z1; z2], λ mask π, z2 ≠ 0 ∧ int_in_range it (z1 ÷ z2) ∧ Z.rem z1 z2 = 0 ∧
        post -[z1 ÷ z2] mask π).
  Proof.
    apply (type_int_op_spec_instr _ _ (λ z1 z2, z1 ÷ z2)
      (λ z1 z2, z2 ≠ 0 ∧ int_in_range it (z1 ÷ z2) ∧ Z.rem z1 z2 = 0)); [|naive_solver].
    intros z1 z2 _ _ ?. eexists. rewrite /= decide_True //. split; [done|].
    apply int_wrap_id. naive_solver.
  Qed.

  (** The remainder of an integer of [it] is in the range of [it]: it has the sign of the
      dividend, and is not larger in absolute value. *)
  Lemma int_in_range_rem it z1 z2 : int_in_range it z1 → int_in_range it (Z.rem z1 z2).
  Proof.
    intros Hz. destruct (decide (z2 = 0)) as [->|Hz2]; [by replace (Z.rem z1 0) with z1 by (destruct z1; done)|].
    have Habs : Z.abs (Z.rem z1 z2) ≤ Z.abs z1.
    { rewrite -Z.rem_abs //. apply Z.rem_le; lia. }
    have Hsgn : 0 ≤ z1 → 0 ≤ Z.rem z1 z2 by intros; apply Z.rem_nonneg.
    have Hsgn' : z1 ≤ 0 → Z.rem z1 z2 ≤ 0.
    { intros. rewrite -(Z.opp_involutive z1) Z.rem_opp_l; [|done].
      have : 0 ≤ Z.rem (- z1) z2 by apply Z.rem_nonneg; lia. lia. }
    move: Hz. rewrite /int_in_range. destruct (int_signed it); lia.
  Qed.

  Lemma type_rem_instr it p1 p2 E L I :
    typed_instr E L I +[p1 ◁ᵥ int_ty it; p2 ◁ᵥ int_ty it] (BinOp (IntOp IRem it) p1 p2)
      (λ v, +[v ◁ᵥ int_ty it])
      (λ post '-[z1; z2], λ mask π, z2 ≠ 0 ∧ int_in_range it (z1 ÷ z2) ∧
        post -[Z.rem z1 z2] mask π).
  Proof.
    apply (type_int_op_spec_instr _ _ (λ z1 z2, Z.rem z1 z2)
      (λ z1 z2, z2 ≠ 0 ∧ int_in_range it (z1 ÷ z2))); [|naive_solver].
    intros z1 z2 ? _ ?. eexists. rewrite /= decide_True //. split; [done|].
    apply int_wrap_id. by apply int_in_range_rem.
  Qed.

  (** *** Shifts: the wrapping shifts take the shift amount modulo [int_bits it]; the
      unchecked ones are UB on an amount out of [[0, int_bits it)]. *)
  Lemma type_shl_instr it p1 p2 E L I :
    typed_instr E L I +[p1 ◁ᵥ int_ty it; p2 ◁ᵥ int_ty it] (BinOp (IntOp IShl it) p1 p2)
      (λ v, +[v ◁ᵥ int_ty it])
      (λ post '-[z1; z2], post -[int_wrap it (Z.shiftl z1 (z2 `mod` int_bits it))]).
  Proof.
    apply (type_int_op_spec_instr _ _ (λ z1 z2, int_wrap it (Z.shiftl z1 (z2 `mod` int_bits it)))
      (λ _ _, True)); [|done].
    intros. by eexists.
  Qed.

  Lemma type_shr_instr it p1 p2 E L I :
    typed_instr E L I +[p1 ◁ᵥ int_ty it; p2 ◁ᵥ int_ty it] (BinOp (IntOp IShr it) p1 p2)
      (λ v, +[v ◁ᵥ int_ty it])
      (λ post '-[z1; z2], post -[int_wrap it (Z.shiftr z1 (z2 `mod` int_bits it))]).
  Proof.
    apply (type_int_op_spec_instr _ _ (λ z1 z2, int_wrap it (Z.shiftr z1 (z2 `mod` int_bits it)))
      (λ _ _, True)); [|done].
    intros. by eexists.
  Qed.

  Lemma type_shl_unchecked_instr it p1 p2 E L I :
    typed_instr E L I +[p1 ◁ᵥ int_ty it; p2 ◁ᵥ int_ty it] (BinOp (IntOp IShlUnchecked it) p1 p2)
      (λ v, +[v ◁ᵥ int_ty it])
      (λ post '-[z1; z2], λ mask π, 0 ≤ z2 < int_bits it ∧
        post -[int_wrap it (Z.shiftl z1 z2)] mask π).
  Proof.
    apply (type_int_op_spec_instr _ _ (λ z1 z2, int_wrap it (Z.shiftl z1 z2))
      (λ z1 z2, 0 ≤ z2 < int_bits it)); [|done].
    intros z1 z2 _ _ ?. eexists. rewrite /= decide_True //.
  Qed.

  (** An arithmetic right shift stays in the range. *)
  Lemma int_in_range_shiftr it z k : 0 ≤ k → int_in_range it z → int_in_range it (Z.shiftr z k).
  Proof.
    intros Hk Hz. rewrite Z.shiftr_div_pow2 //.
    have Hp : 0 < 2 ^ k by apply Z.pow_pos_nonneg.
    have Hlo : z < 0 → z ≤ z / 2 ^ k.
    { intros. apply Z.div_le_lower_bound; [done|]. have : 1 ≤ 2 ^ k by lia. nia. }
    have Hhi : 0 ≤ z → z / 2 ^ k ≤ z.
    { intros. apply Z.div_le_upper_bound; [done|]. have : 1 ≤ 2 ^ k by lia. nia. }
    have Hneg : z < 0 → z / 2 ^ k < 0 by intros; apply Z.div_lt_upper_bound; lia.
    have Hpos : 0 ≤ z → 0 ≤ z / 2 ^ k by intros; apply Z.div_pos; lia.
    move: Hz. rewrite /int_in_range. destruct (int_signed it); intros; destruct (decide (0 ≤ z)); lia.
  Qed.

  Lemma type_shr_unchecked_instr it p1 p2 E L I :
    typed_instr E L I +[p1 ◁ᵥ int_ty it; p2 ◁ᵥ int_ty it] (BinOp (IntOp IShrUnchecked it) p1 p2)
      (λ v, +[v ◁ᵥ int_ty it])
      (λ post '-[z1; z2], λ mask π, 0 ≤ z2 < int_bits it ∧ post -[Z.shiftr z1 z2] mask π).
  Proof.
    apply (type_int_op_spec_instr _ _ (λ z1 z2, Z.shiftr z1 z2)
      (λ z1 z2, 0 ≤ z2 < int_bits it)); [|done].
    intros z1 z2 ? _ ?. eexists. rewrite /= decide_True //. split; [done|].
    apply int_wrap_id, int_in_range_shiftr; [lia|done].
  Qed.

  (** *** Bitwise operations (on the two's complement representations) *)
  Lemma type_bitand_instr it p1 p2 E L I :
    typed_instr E L I +[p1 ◁ᵥ int_ty it; p2 ◁ᵥ int_ty it] (BinOp (IntOp IBitAnd it) p1 p2)
      (λ v, +[v ◁ᵥ int_ty it]) (λ post '-[z1; z2], post -[int_wrap it (Z.land z1 z2)]).
  Proof.
    apply (type_int_op_spec_instr _ _ (λ z1 z2, int_wrap it (Z.land z1 z2)) (λ _ _, True));
      [|done].
    intros. by eexists.
  Qed.

  Lemma type_bitor_instr it p1 p2 E L I :
    typed_instr E L I +[p1 ◁ᵥ int_ty it; p2 ◁ᵥ int_ty it] (BinOp (IntOp IBitOr it) p1 p2)
      (λ v, +[v ◁ᵥ int_ty it]) (λ post '-[z1; z2], post -[int_wrap it (Z.lor z1 z2)]).
  Proof.
    apply (type_int_op_spec_instr _ _ (λ z1 z2, int_wrap it (Z.lor z1 z2)) (λ _ _, True));
      [|done].
    intros. by eexists.
  Qed.

  Lemma type_bitxor_instr it p1 p2 E L I :
    typed_instr E L I +[p1 ◁ᵥ int_ty it; p2 ◁ᵥ int_ty it] (BinOp (IntOp IBitXor it) p1 p2)
      (λ v, +[v ◁ᵥ int_ty it]) (λ post '-[z1; z2], post -[int_wrap it (Z.lxor z1 z2)]).
  Proof.
    apply (type_int_op_spec_instr _ _ (λ z1 z2, int_wrap it (Z.lxor z1 z2)) (λ _ _, True));
      [|done].
    intros. by eexists.
  Qed.

  (** *** Arithmetic with overflow ([IntWithOverflow]): the two components of its result
      (the wrapped result and the overflow flag), as Rust's MIR uses them
      ([CheckedAdd]: the flag is asserted to be false). *)
  Local Lemma type_int_overflow_proj_instr {𝔅} `{!NoCell 𝔅} (ty: type 𝔅) op it i
      (f: Z → Z → ~~𝔅) p1 p2 E L I :
    (∀ z1 z2, int_in_range it z1 → int_in_range it z2 →
      ∃ w, [VInt (int_wrap it (int_overflow_op_eval op z1 z2));
            VBool (bool_decide (¬ int_in_range it (int_overflow_op_eval op z1 z2)))] !! i = Some w ∧
        ty.(ty_val) (f z1 z2) = Some w) →
    (∀ x d tid, ⊢ ty.(ty_gho_own) x d d tid) →
    typed_instr E L I +[p1 ◁ᵥ int_ty it; p2 ◁ᵥ int_ty it]
      (Proj i (BinOp (IntOvfOp op it) p1 p2))
      (λ v, +[v ◁ᵥ ty]) (λ post '-[z1; z2], post -[f z1 z2]).
  Proof.
    iIntros (Hf Hgho tid post mask iκs [z1 [z2 []]]) "_ _ _ _ _ _ $$ (p1 & p2 & _) Obs".
    wp_bind p1. iApply (wp_val with "p1"). iIntros (w1 d1 _ [-> ?]%int_ty_val_inv) "_ _".
    wp_bind p2. iApply (wp_val with "p2"). iIntros (w2 d2 _ [-> ?]%int_ty_val_inv) "_ _". simpl.
    destruct (Hf z1 z2) as (w & Hi & Hw); [done..|].
    iMod persistent_time_receipt_0 as "⧖".
    eapply (tac_wp_pure [ProjCtx i]); [apply pure_int_overflow|done|tc_solve|simpl].
    eapply (tac_wp_pure []); [by apply pure_proj|done|tc_solve|simpl; iApply wp_value].
    iExists -[f z1 z2]. iFrame "Obs". iSplit; [|done]. rewrite tctx_val_val. iExists 0%nat.
    iFrame "⧖". iSplit; [done|]. iApply Hgho.
  Qed.

  Lemma type_int_overflow_res_instr op it p1 p2 E L I :
    typed_instr E L I +[p1 ◁ᵥ int_ty it; p2 ◁ᵥ int_ty it]
      (Proj 0 (BinOp (IntOvfOp op it) p1 p2))
      (λ v, +[v ◁ᵥ int_ty it]) (λ post '-[z1; z2], post -[int_wrap it (int_overflow_op_eval op z1 z2)]).
  Proof.
    apply (type_int_overflow_proj_instr (int_ty it) op it 0
      (λ z1 z2, int_wrap it (int_overflow_op_eval op z1 z2))); [|done].
    intros z1 z2 ? _. eexists. split; [done|].
    apply int_ty_val. by eapply int_wrap_in_range_of.
  Qed.

  Lemma type_int_overflow_flag_instr op it p1 p2 E L I :
    typed_instr E L I +[p1 ◁ᵥ int_ty it; p2 ◁ᵥ int_ty it]
      (Proj 1 (BinOp (IntOvfOp op it) p1 p2))
      (λ v, +[v ◁ᵥ bool_ty])
      (λ post '-[z1; z2], post -[bool_decide (¬ int_in_range it (int_overflow_op_eval op z1 z2))]).
  Proof.
    apply (type_int_overflow_proj_instr bool_ty op it 1
      (λ z1 z2, bool_decide (¬ int_in_range it (int_overflow_op_eval op z1 z2)))); [|done].
    intros z1 z2 _ _. eexists. split; [done|]. apply bool_ty_val.
  Qed.

  (** The same, without a precondition. *)
  Local Lemma type_int_rel_op_instr {𝔅} `{!NoCell 𝔅} it op (ty: type 𝔅) (f: Z → Z → ~~𝔅)
      (r: Z → Z → Value) p1 p2 E L I :
    (∀ z1 z2, PureExec True 1 (BinOp op (MLit (VInt z1)) (MLit (VInt z2))) (MLit (r z1 z2))) →
    (∀ z1 z2, ty.(ty_val) (f z1 z2) = Some (r z1 z2)) →
    (∀ x d tid, ⊢ ty.(ty_gho_own) x d d tid) →
    typed_instr E L I +[p1 ◁ᵥ int_ty it; p2 ◁ᵥ int_ty it] (BinOp op p1 p2)
      (λ v, +[v ◁ᵥ ty]) (λ post '-[z1; z2], post -[f z1 z2]).
  Proof.
    iIntros (Hop Hv Hgho tid post mask iκs [z1 [z2 []]]) "_ _ _ _ _ _ $$ (p1 & p2 & _) Obs".
    wp_bind p1. iApply (wp_val with "p1"). iIntros (w1 d1 _ Hw1) "_ _".
    apply int_ty_val_inv in Hw1 as [-> _].
    wp_bind p2. iApply (wp_val with "p2"). iIntros (w2 d2 _ Hw2) "_ _".
    apply int_ty_val_inv in Hw2 as [-> _]. simpl.
    iMod persistent_time_receipt_0 as "⧖".
    eapply (tac_wp_pure []); [apply (Hop z1 z2)|done|tc_solve|simpl; iApply wp_value].
    iExists -[f z1 z2]. iFrame "Obs". iSplit; [|done]. rewrite tctx_val_val. iExists 0%nat.
    iFrame "⧖". iSplit; [iPureIntro; by apply Hv|]. iApply Hgho.
  Qed.

  (** ** Comparisons *)

  (** The three-way comparison of integers (MiniRust's [Cmp]): an [i8]. *)
  Lemma type_cmp_instr it p1 p2 E L I :
    typed_instr E L I +[p1 ◁ᵥ int_ty it; p2 ◁ᵥ int_ty it] (BinOp CmpOp p1 p2)
      (λ v, +[v ◁ᵥ int_ty i8]) (λ post '-[z1; z2], post -[cmp_int z1 z2]).
  Proof.
    apply (type_int_rel_op_instr it CmpOp (int_ty i8) cmp_int (λ z1 z2, VInt (cmp_int z1 z2))).
    - intros. apply _.
    - intros z1 z2. apply int_ty_val. rewrite /cmp_int.
      repeat case_decide; apply (bool_decide_unpack _); by vm_compute.
    - done.
  Qed.

  (** The equality of Booleans. *)
  Lemma type_bool_eq_instr p1 p2 E L I :
    typed_instr E L I +[p1 ◁ᵥ bool_ty; p2 ◁ᵥ bool_ty] (p1 = p2) (λ v, +[v ◁ᵥ bool_ty])
      (λ post '-[b1; b2], post -[bool_decide (b1 = b2)]).
  Proof.
    eapply (type_bin_op_instr bool_ty bool_ty bool_ty _ (λ b1 b2, bool_decide (b1 = b2)) (λ _ _, True));
      [|done|done].
    intros b1 b2 w1 w2 Hw1 Hw2 _. rewrite bool_ty_val in Hw1. rewrite bool_ty_val in Hw2.
    simplify_eq. eexists. split; [apply _|apply bool_ty_val].
  Qed.

  Lemma type_bool_ne_instr p1 p2 E L I :
    typed_instr E L I +[p1 ◁ᵥ bool_ty; p2 ◁ᵥ bool_ty] (p1 ≠ p2) (λ v, +[v ◁ᵥ bool_ty])
      (λ post '-[b1; b2], post -[bool_decide (b1 ≠ b2)]).
  Proof.
    eapply (type_bin_op_instr bool_ty bool_ty bool_ty _ (λ b1 b2, bool_decide (b1 ≠ b2)) (λ _ _, True));
      [|done|done].
    intros b1 b2 w1 w2 Hw1 Hw2 _. rewrite bool_ty_val in Hw1. rewrite bool_ty_val in Hw2.
    simplify_eq. eexists. split; [apply _|apply bool_ty_val].
  Qed.

  (** The order of Booleans ([false < true]). *)
  Lemma type_bool_lt_instr p1 p2 E L I :
    typed_instr E L I +[p1 ◁ᵥ bool_ty; p2 ◁ᵥ bool_ty] (p1 < p2) (λ v, +[v ◁ᵥ bool_ty])
      (λ post '-[b1; b2], post -[negb b1 && b2]).
  Proof.
    eapply (type_bin_op_instr bool_ty bool_ty bool_ty _ (λ b1 b2, negb b1 && b2) (λ _ _, True)); [|done|done].
    intros b1 b2 w1 w2 Hw1 Hw2 _. rewrite bool_ty_val in Hw1. rewrite bool_ty_val in Hw2.
    simplify_eq. eexists. split; [by apply (pure_ord_bool LtOp OrdLt)|].
    rewrite -bool_ty_val. by destruct b1, b2.
  Qed.

  (** The comparisons of thin raw pointers (MiniRust's [compare_ptr]): by their addresses,
      deterministically; the provenance is ignored. Allocations are disjoint, so two
      pointers into live allocations have the same address iff they are equal. *)
  Local Lemma type_ptr_ord_instr op o {ℭ} `{!NoCell ℭ} (ty: type ℭ) (f: comparison → ~~ℭ)
      p1 p2 E L I :
    bin_op_ord op = Some o → (∀ c, ty.(ty_val) (f c) = Some (ord_result o c)) →
    (∀ x d tid, ⊢ ty.(ty_gho_own) x d d tid) →
    typed_instr E L I +[p1 ◁ᵥ ptr_ty; p2 ◁ᵥ ptr_ty] (BinOp op p1 p2) (λ v, +[v ◁ᵥ ty])
      (λ post '-[l1; l2], post -[f (Z.compare l1.2 l2.2)]).
  Proof.
    intros Ho Hf Hg.
    eapply (type_bin_op_instr ptr_ty ptr_ty ty _ (λ l1 l2, f (Z.compare l1.2 l2.2)) (λ _ _, True));
      [|exact Hg|done].
    intros l1 l2 w1 w2 [-> ?]%ptr_ty_val_inv [-> ?]%ptr_ty_val_inv _. eexists.
    split; [apply pure_ord; [done|by apply addr_cmp_valid]|apply Hf].
  Qed.

  Local Lemma type_ptr_bool_instr op o (f: comparison → bool) p1 p2 E L I :
    bin_op_ord op = Some o → (∀ c, ord_result o c = VBool (f c)) →
    typed_instr E L I +[p1 ◁ᵥ ptr_ty; p2 ◁ᵥ ptr_ty] (BinOp op p1 p2) (λ v, +[v ◁ᵥ bool_ty])
      (λ post '-[l1; l2], post -[f (Z.compare l1.2 l2.2)]).
  Proof.
    intros Ho Hf. apply (type_ptr_ord_instr op o bool_ty f); [done| |done].
    intros c. by rewrite bool_ty_val Hf.
  Qed.

  Lemma type_ptr_eq_instr p1 p2 E L I :
    typed_instr E L I +[p1 ◁ᵥ ptr_ty; p2 ◁ᵥ ptr_ty] (p1 = p2) (λ v, +[v ◁ᵥ bool_ty])
      (λ post '-[l1; l2], post -[bool_decide (l1.2 = l2.2)]).
  Proof.
    eapply typed_instr_wkn; [|by apply (type_ptr_bool_instr _ OrdEq (λ c, bool_decide (c = Eq)))].
    intros post [l1 [l2 []]] mask π. simpl. by rewrite (bool_decide_ext _ _ (Z.compare_eq_iff _ _)).
  Qed.

  Lemma type_ptr_ne_instr p1 p2 E L I :
    typed_instr E L I +[p1 ◁ᵥ ptr_ty; p2 ◁ᵥ ptr_ty] (p1 ≠ p2) (λ v, +[v ◁ᵥ bool_ty])
      (λ post '-[l1; l2], post -[bool_decide (l1.2 ≠ l2.2)]).
  Proof.
    eapply typed_instr_wkn; [|by apply (type_ptr_bool_instr _ OrdNe (λ c, bool_decide (c ≠ Eq)))].
    intros post [l1 [l2 []]] mask π. simpl.
    by rewrite (bool_decide_ext _ _ (not_iff_compat (Z.compare_eq_iff _ _))).
  Qed.

  Lemma type_ptr_lt_instr p1 p2 E L I :
    typed_instr E L I +[p1 ◁ᵥ ptr_ty; p2 ◁ᵥ ptr_ty] (p1 < p2) (λ v, +[v ◁ᵥ bool_ty])
      (λ post '-[l1; l2], post -[bool_decide (l1.2 < l2.2)]).
  Proof.
    eapply typed_instr_wkn; [|by apply (type_ptr_bool_instr _ OrdLt (λ c, bool_decide (c = Lt)))].
    intros post [l1 [l2 []]] mask π. simpl. by rewrite (bool_decide_ext _ _ (Z.compare_lt_iff _ _)).
  Qed.

  Lemma type_ptr_le_instr p1 p2 E L I :
    typed_instr E L I +[p1 ◁ᵥ ptr_ty; p2 ◁ᵥ ptr_ty] (p1 ≤ p2) (λ v, +[v ◁ᵥ bool_ty])
      (λ post '-[l1; l2], post -[bool_decide (l1.2 ≤ l2.2)]).
  Proof.
    eapply typed_instr_wkn; [|by apply (type_ptr_bool_instr _ OrdLe (λ c, bool_decide (c ≠ Gt)))].
    intros post [l1 [l2 []]] mask π. simpl. by rewrite (bool_decide_ext _ _ (Z.compare_le_iff _ _)).
  Qed.

  Lemma type_ptr_gt_instr p1 p2 E L I :
    typed_instr E L I +[p1 ◁ᵥ ptr_ty; p2 ◁ᵥ ptr_ty] (p1 > p2) (λ v, +[v ◁ᵥ bool_ty])
      (λ post '-[l1; l2], post -[bool_decide (l1.2 > l2.2)]).
  Proof.
    eapply typed_instr_wkn; [|by apply (type_ptr_bool_instr _ OrdGt (λ c, bool_decide (c = Gt)))].
    intros post [l1 [l2 []]] mask π. simpl.
    have -> : bool_decide ((l1.2 ?= l2.2) = Gt) = bool_decide (l1.2 > l2.2).
    { apply bool_decide_ext. rewrite Z.compare_gt_iff. lia. }
    done.
  Qed.

  Lemma type_ptr_ge_instr p1 p2 E L I :
    typed_instr E L I +[p1 ◁ᵥ ptr_ty; p2 ◁ᵥ ptr_ty] (p1 ≥ p2) (λ v, +[v ◁ᵥ bool_ty])
      (λ post '-[l1; l2], post -[bool_decide (l1.2 >= l2.2)]).
  Proof.
    eapply typed_instr_wkn; [|by apply (type_ptr_bool_instr _ OrdGe (λ c, bool_decide (c ≠ Lt)))].
    intros post [l1 [l2 []]] mask π. simpl.
    have -> : bool_decide ((l1.2 ?= l2.2) ≠ Lt) = bool_decide (l1.2 >= l2.2).
    { apply bool_decide_ext. rewrite Z.compare_ge_iff. lia. }
    done.
  Qed.

  (** The value of a three-way comparison, an [i8]. *)
  Lemma cmp_val c : (int_ty i8).(ty_val) (match c with Lt => -1 | Eq => 0 | Gt => 1 end) =
    Some (ord_result OrdCmp c).
  Proof. destruct c; apply int_ty_val; apply (bool_decide_unpack _); by vm_compute. Qed.

  (** The three-way comparison of thin raw pointers: [-1], [0] or [1], that of the
      addresses. *)
  Lemma type_ptr_cmp_instr p1 p2 E L I :
    typed_instr E L I +[p1 ◁ᵥ ptr_ty; p2 ◁ᵥ ptr_ty] (BinOp CmpOp p1 p2)
      (λ v, +[v ◁ᵥ int_ty i8]) (λ post '-[l1; l2], post -[cmp_int l1.2 l2.2]).
  Proof.
    eapply typed_instr_wkn;
      [|apply (type_ptr_ord_instr _ OrdCmp (int_ty i8) (λ c, match c with Lt => -1 | Eq => 0 | Gt => 1 end))].
    - intros post [l1 [l2 []]] mask π. simpl.
      have := ord_result_cmp l1.2 l2.2. simpl. by intros [= ->].
    - done.
    - apply cmp_val.
    - done.
  Qed.

  (** The comparisons of wide raw pointers with a length (MiniRust's [compare_ptr]):
      lexicographically by the address and the length. *)
  Definition wptr_cmp (x1 x2 : thin_ptr * ptr_meta) : comparison :=
    match Z.compare x1.1.2 x2.1.2 with
    | Eq => Z.compare (Z.of_nat (pm_len x1.2)) (Z.of_nat (pm_len x2.2))
    | c => c
    end.

  Lemma wptr_cmp_eq x1 x2 : wptr_cmp x1 x2 = Eq ↔ x1.1.2 = x2.1.2 ∧ pm_len x1.2 = pm_len x2.2.
  Proof.
    rewrite /wptr_cmp. destruct (Z.compare_spec x1.1.2 x2.1.2) as [H|H|H].
    - rewrite Z.compare_eq_iff. lia.
    - split; [done|lia].
    - split; [done|lia].
  Qed.

  Local Lemma type_wptr_ord_instr op o {ℭ} `{!NoCell ℭ} (ty: type ℭ) (f: comparison → ~~ℭ)
      p1 p2 E L I :
    bin_op_ord op = Some o → (∀ c, ty.(ty_val) (f c) = Some (ord_result o c)) →
    (∀ x d tid, ⊢ ty.(ty_gho_own) x d d tid) →
    typed_instr E L I +[p1 ◁ᵥ rptr_ty MKLen; p2 ◁ᵥ rptr_ty MKLen] (BinOp op p1 p2)
      (λ v, +[v ◁ᵥ ty]) (λ post '-[x1; x2], post -[f (wptr_cmp x1 x2)]).
  Proof.
    intros Ho Hf Hg.
    eapply (type_bin_op_instr (rptr_ty MKLen) (rptr_ty MKLen) ty _ (λ x1 x2, f (wptr_cmp x1 x2))
      (λ _ _, True)); [|exact Hg|done].
    intros [l1 pm1] [l2 pm2] w1 w2 Hw1 Hw2 _. rewrite -ty_val_eq in Hw1. rewrite -ty_val_eq in Hw2.
    apply syn_val_rptr in Hw1 as (Hk1 & -> & ? & _). apply syn_val_rptr in Hw2 as (Hk2 & -> & ? & _).
    destruct pm1, pm2; simpl in Hk1, Hk2; try done. eexists.
    split; [apply (pure_ord _ o _ _ (wptr_cmp (l1, PMLen n) (l2, PMLen n0))); [done|]|apply Hf].
    simpl. rewrite addr_cmp_valid //=. rewrite /wptr_cmp /=. by destruct (l1.2 ?= l2.2).
  Qed.

  (** A Boolean comparison ([f] of the [ord_result] of [op]) of wide raw pointers. *)
  Lemma type_wptr_rel_instr op o (f: comparison → bool) p1 p2 E L I :
    bin_op_ord op = Some o → (∀ c, ord_result o c = VBool (f c)) →
    typed_instr E L I +[p1 ◁ᵥ rptr_ty MKLen; p2 ◁ᵥ rptr_ty MKLen] (BinOp op p1 p2)
      (λ v, +[v ◁ᵥ bool_ty]) (λ post '-[x1; x2], post -[f (wptr_cmp x1 x2)]).
  Proof.
    intros Ho Hf. apply (type_wptr_ord_instr op o bool_ty f); [done| |done].
    intros c. by rewrite bool_ty_val Hf.
  Qed.

  Lemma type_wptr_eq_instr p1 p2 E L I :
    typed_instr E L I +[p1 ◁ᵥ rptr_ty MKLen; p2 ◁ᵥ rptr_ty MKLen] (p1 = p2)
      (λ v, +[v ◁ᵥ bool_ty])
      (λ post '-[x1; x2], post -[bool_decide (x1.1.2 = x2.1.2 ∧ pm_len x1.2 = pm_len x2.2)]).
  Proof.
    eapply typed_instr_wkn; [|apply (type_wptr_rel_instr _ OrdEq (λ c, bool_decide (c = Eq)))].
    - intros post [x1 [x2 []]] mask π. by rewrite /= (bool_decide_ext _ _ (wptr_cmp_eq x1 x2)).
    - done.
    - done.
  Qed.

  Lemma type_wptr_ne_instr p1 p2 E L I :
    typed_instr E L I +[p1 ◁ᵥ rptr_ty MKLen; p2 ◁ᵥ rptr_ty MKLen] (p1 ≠ p2)
      (λ v, +[v ◁ᵥ bool_ty])
      (λ post '-[x1; x2], post -[bool_decide (¬ (x1.1.2 = x2.1.2 ∧ pm_len x1.2 = pm_len x2.2))]).
  Proof.
    eapply typed_instr_wkn; [|apply (type_wptr_rel_instr _ OrdNe (λ c, bool_decide (c ≠ Eq)))].
    - intros post [x1 [x2 []]] mask π.
      by rewrite /= (bool_decide_ext _ _ (not_iff_compat (wptr_cmp_eq x1 x2))).
    - done.
    - done.
  Qed.

  (** The three-way comparison of wide raw pointers. *)
  Lemma type_wptr_cmp_instr p1 p2 E L I :
    typed_instr E L I +[p1 ◁ᵥ rptr_ty MKLen; p2 ◁ᵥ rptr_ty MKLen] (BinOp CmpOp p1 p2)
      (λ v, +[v ◁ᵥ int_ty i8])
      (λ post '-[x1; x2], post -[match wptr_cmp x1 x2 with Lt => -1 | Eq => 0 | Gt => 1 end]).
  Proof.
    apply (type_wptr_ord_instr _ OrdCmp (int_ty i8)
      (λ c, match c with Lt => -1 | Eq => 0 | Gt => 1 end)); [done|apply cmp_val|done].
  Qed.

  (** ** Pointer arithmetic *)

  (** [PtrOffset { inbounds: false }] ([+ₗ]) on a raw pointer: the result must be a valid
      pointer. *)
  Lemma type_ptr_offset_instr p1 p2 E L I :
    typed_instr E L I +[p1 ◁ᵥ ptr_ty; p2 ◁ᵥ int_ty isize] (p1 +ₗ p2) (λ v, +[v ◁ᵥ ptr_ty])
      (λ post '-[l; z], λ mask π, ptr_valid (l +ₗ z) ∧ post -[l +ₗ z] mask π).
  Proof.
    eapply (type_bin_op_instr ptr_ty (int_ty isize) ptr_ty _ (λ l z, l +ₗ z) (λ l z, ptr_valid (l +ₗ z))); [|done|done].
    intros l z w1 w2 [-> _]%ptr_ty_val_inv [-> _]%int_ty_val_inv ?. eexists.
    split; [apply _|by apply ptr_ty_val].
  Qed.

  (** [PtrOffsetFrom { inbounds: false, nonneg }]: the distance in bytes, wrapped into
      [isize] (UB if it is negative and [nonneg]). *)
  Lemma type_ptr_offset_from_instr nonneg p1 p2 E L I :
    typed_instr E L I +[p1 ◁ᵥ ptr_ty; p2 ◁ᵥ ptr_ty] (BinOp (OffsetFromOp false nonneg) p1 p2)
      (λ v, +[v ◁ᵥ int_ty isize])
      (λ post '-[l1; l2], λ mask π, (nonneg = true → 0 ≤ ptr_distance false l1 l2) ∧
        post -[ptr_distance false l1 l2] mask π).
  Proof.
    eapply (type_bin_op_instr ptr_ty ptr_ty (int_ty isize) _ (λ l1 l2, ptr_distance false l1 l2)
      (λ l1 l2, nonneg = true → 0 ≤ ptr_distance false l1 l2)); [|done|done].
    intros l1 l2 w1 w2 [-> _]%ptr_ty_val_inv [-> _]%ptr_ty_val_inv ?. eexists.
    split; [by apply pure_offset_from|]. apply int_ty_val, int_wrap_in_range, PTR_SIZE_pos.
  Qed.

  (** [PointerExposeProvenance]: the address of a (valid) pointer, a [usize]. *)
  Lemma type_expose_instr p E L I :
    typed_instr E L I +[p ◁ᵥ ptr_ty] (UnOp ExposeOp p) (λ v, +[v ◁ᵥ int_ty usize])
      (λ post '-[l], post -[l.2]).
  Proof.
    eapply (type_un_op_instr ptr_ty (int_ty usize) _ (λ l, l.2) (λ _, True)); [|done|done|done].
    intros l w [-> Hl]%ptr_ty_val_inv _.
    have ? : int_in_range usize l.2.
    { move: Hl. rewrite /ptr_valid /ptr_valid_range /int_in_range /=. lia. }
    eexists. split; [by rewrite /= decide_True|]. by apply int_ty_val.
  Qed.

  (** [GetThinPointer] of a raw pointer: its address, a thin raw pointer. *)
  Lemma type_thin_ptr_instr k p E L I :
    typed_instr E L I +[p ◁ᵥ rptr_ty k] (UnOp ThinPtrOp p) (λ v, +[v ◁ᵥ ptr_ty])
      (λ post '-[x], post -[x.1]).
  Proof.
    eapply (type_un_op_instr (rptr_ty k) ptr_ty _ (λ x, x.1) (λ _, True)); [|done|done|done].
    intros [l pm] w Hw _. rewrite -ty_val_eq in Hw. apply syn_val_rptr in Hw as (_ & -> & Hl & _).
    eexists. split; [|by apply ptr_ty_val]. by destruct pm.
  Qed.

  (** [ComputeSize] of a slice of [n] elements of size [esz]: [n * esz], if it is a
      [usize]. *)
  Lemma type_size_of_slice_instr esz al p E L I :
    typed_instr E L I +[p ◁ᵥ int_ty usize] (UnOp (SizeOfOp (LSSlice esz al)) p)
      (λ v, +[v ◁ᵥ int_ty usize])
      (λ post '-[n], λ mask π, int_in_range usize (n * esz) ∧ post -[n * esz] mask π).
  Proof.
    eapply (type_un_op_instr (int_ty usize) (int_ty usize) _ (λ n, n * esz) (λ n, int_in_range usize (n * esz)));
      [|done|done|done].
    intros n w [-> Hn]%int_ty_val_inv ?. eexists. split; [|by apply int_ty_val].
    rewrite /= decide_True; [|move: Hn; rewrite /int_in_range /=; lia].
    simpl. do 2 f_equal. rewrite Nat2Z.inj_mul Z2Nat.id //. move: Hn; rewrite /int_in_range /=; lia.
  Qed.


  (** ** More comparisons of Booleans and pointers *)

  (** The Boolean of an ordering comparison of Booleans. *)
  Local Lemma type_bool_ord_instr op o (f: bool → bool → bool) p1 p2 E L I :
    bin_op_ord op = Some o →
    (∀ b1 b2, ord_result o (Z.compare (bool_to_Z b1) (bool_to_Z b2)) = VBool (f b1 b2)) →
    typed_instr E L I +[p1 ◁ᵥ bool_ty; p2 ◁ᵥ bool_ty] (BinOp op p1 p2) (λ v, +[v ◁ᵥ bool_ty])
      (λ post '-[b1; b2], post -[f b1 b2]).
  Proof.
    intros Ho Hf. eapply (type_bin_op_instr bool_ty bool_ty bool_ty _ f (λ _ _, True)); [|done|done].
    intros b1 b2 w1 w2 Hw1 Hw2 _. rewrite bool_ty_val in Hw1. rewrite bool_ty_val in Hw2.
    simplify_eq. eexists. split; [apply pure_ord; [done|done]|]. rewrite Hf. apply bool_ty_val.
  Qed.

  Lemma type_bool_le_instr p1 p2 E L I :
    typed_instr E L I +[p1 ◁ᵥ bool_ty; p2 ◁ᵥ bool_ty] (p1 ≤ p2) (λ v, +[v ◁ᵥ bool_ty])
      (λ post '-[b1; b2], post -[implb b1 b2]).
  Proof. apply (type_bool_ord_instr _ OrdLe); [done|]. by intros [] []. Qed.

  Lemma type_bool_gt_instr p1 p2 E L I :
    typed_instr E L I +[p1 ◁ᵥ bool_ty; p2 ◁ᵥ bool_ty] (p1 > p2) (λ v, +[v ◁ᵥ bool_ty])
      (λ post '-[b1; b2], post -[b1 && negb b2]).
  Proof. apply (type_bool_ord_instr _ OrdGt); [done|]. by intros [] []. Qed.

  Lemma type_bool_ge_instr p1 p2 E L I :
    typed_instr E L I +[p1 ◁ᵥ bool_ty; p2 ◁ᵥ bool_ty] (p1 ≥ p2) (λ v, +[v ◁ᵥ bool_ty])
      (λ post '-[b1; b2], post -[implb b2 b1]).
  Proof. apply (type_bool_ord_instr _ OrdGe); [done|]. by intros [] []. Qed.

  (** The three-way comparison of Booleans ([false < true]): an [i8]. *)
  Lemma type_bool_cmp_instr p1 p2 E L I :
    typed_instr E L I +[p1 ◁ᵥ bool_ty; p2 ◁ᵥ bool_ty] (BinOp CmpOp p1 p2)
      (λ v, +[v ◁ᵥ int_ty i8]) (λ post '-[b1; b2], post -[cmp_int (bool_to_Z b1) (bool_to_Z b2)]).
  Proof.
    eapply (type_bin_op_instr bool_ty bool_ty (int_ty i8) _
      (λ b1 b2, cmp_int (bool_to_Z b1) (bool_to_Z b2)) (λ _ _, True)); [|done|done].
    intros b1 b2 w1 w2 Hw1 Hw2 _. rewrite bool_ty_val in Hw1. rewrite bool_ty_val in Hw2.
    simplify_eq. eexists. split; [apply pure_ord; [done|done]|]. rewrite ord_result_cmp.
    apply int_ty_val. by destruct b1, b2.
  Qed.

  (** ** Arithmetic with overflow: the tuple itself, as a struct of the result and the flag
      at MiniRust's layout [int_overflow_layout it] (the value of a struct is the tuple of its
      fields). *)
  Lemma type_int_overflow_instr op it p1 p2 E L I :
    typed_instr E L I +[p1 ◁ᵥ int_ty it; p2 ◁ᵥ int_ty it] (BinOp (IntOvfOp op it) p1 p2)
      (λ v, +[v ◁ᵥ struct_ty (int_overflow_layout it) +[int_ty it; bool_ty]])
      (λ post '-[z1; z2], post -[-[int_wrap it (int_overflow_op_eval op z1 z2);
        bool_decide (¬ int_in_range it (int_overflow_op_eval op z1 z2))]]).
  Proof.
    eapply (type_bin_op_instr (int_ty it) (int_ty it) (struct_ty (int_overflow_layout it) +[int_ty it; bool_ty]) _
      (λ z1 z2, -[int_wrap it (int_overflow_op_eval op z1 z2);
        bool_decide (¬ int_in_range it (int_overflow_op_eval op z1 z2))]) (λ _ _, True)).
    - intros z1 z2 w1 w2 [-> ?]%int_ty_val_inv [-> _]%int_ty_val_inv _. eexists.
      split; [apply pure_int_overflow|]. rewrite -ty_val_eq /= decide_True //.
      by eapply int_wrap_in_range_of.
    - intros. simpl. iSplit; [done|iSplit; done].
    - done.
  Qed.

  (** ** Pointer arithmetic within an allocation

      [PtrOffset { inbounds: true }] and [PtrOffsetFrom { inbounds: true }] are UB unless the
      bytes between the pointers are live. A box ([own_ty]) or a permission ([points_to_ty])
      owns the freeable permission of the bytes of its pointee, which shows that they are
      live. [thin_ptr_in_range l0 n l]: [l] is in the range of the [n] bytes at [l0], or just past
      its end. *)
  Definition thin_ptr_in_range (l0: thin_ptr) (n: nat) (l: thin_ptr) : Prop :=
    l.1 = l0.1 ∧ l0.2 ≤ l.2 ≤ l0.2 + n.

  Local Lemma signed_deref_in_range (alive: thin_ptr → Prop) l0 (n: nat) l z :
    (∀ i, 0 ≤ i < n → alive (l0 +ₗ i)) → thin_ptr_in_range l0 n l → thin_ptr_in_range l0 n (l +ₗ z) →
    signed_deref alive l z.
  Proof.
    intros Ha [Hb Hl] [_ Hl'] i Hi. simpl in Hl'.
    have Hx := Ha (l.2 + Z.min z 0 + i - l0.2) ltac:(lia).
    destruct l0 as [b0 a0], l as [b a]. rewrite /shift_thin_ptr /= in Hx |- *. simpl in *. subst.
    by replace (a + Z.min z 0 + i) with (a0 + (a + Z.min z 0 + i - a0)) by lia.
  Qed.


  (** The bytes of a box are live and at valid addresses. *)
  Lemma own_ty_gho_alive {𝔄} `{!Sized 𝔄} n (ty: type 𝔄) x d g tid σ :
    heap_ctx σ -∗ (own_ty n ty).(ty_gho_own) x d g tid -∗
      ⌜∀ i, 0 ≤ i < ty_bsize ty → thin_ptr_alive σ (x.1.1 +ₗ i)⌝.
  Proof.
    iIntros "σ Own". destruct d as [|d]; [done|].
    iDestruct "Own" as "(_ & (F & _) & _)". rewrite own_blk_sized ?own_al_sized ty_vsize_sized.
    iDestruct (freeable_sz_alive with "σ F") as %Ha. iPureIntro. intros i Hi. apply Ha. lia.
  Qed.

  (** The rules for a value [po ◁ᵥ tyo] that owns the [sz] bytes at [lo y]. *)
  Local Lemma type_offset_inb_gen_instr {𝔅} `{!NoCell 𝔅} (tyo: type 𝔅) (lo: ~~𝔅 → thin_ptr) (sz: nat)
      p1 p2 po E L I :
    (∀ y d tid σ, heap_ctx σ -∗ tyo.(ty_gho_own) y d d tid -∗
      ⌜∀ i, 0 ≤ i < sz → thin_ptr_alive σ (lo y +ₗ i)⌝) →
    (∀ y d tid, tyo.(ty_gho_own) y d d tid -∗ ⌜ptr_valid_range (lo y) sz⌝) →
    typed_instr E L I +[p1 ◁ᵥ ptr_ty; p2 ◁ᵥ int_ty isize; po ◁ᵥ tyo]
      (BinOp OffsetInbOp p1 p2) (λ v, +[v ◁ᵥ ptr_ty; po ◁ᵥ tyo])
      (λ post '-[l; z; y], λ mask π, thin_ptr_in_range (lo y) sz l ∧
        thin_ptr_in_range (lo y) sz (l +ₗ z) ∧ post -[l +ₗ z; y] mask π).
  Proof.
    iIntros (Halive Hvalid tid post mask iκs [l [z [y []]]])
      "_ _ _ #PROPH _ _ $$ (p1 & p2 & po & _) #Obs".
    iMod (proph_obs_sat with "PROPH Obs") as %[π0 (Hr1 & Hr2 & _)]; [solve_ndisj|].
    iDestruct (tctx_val_elim with "po") as (vo Hpo wo d [-> Hwo]) "[#⧖o Own]".
    iDestruct (Hvalid with "Own") as %Hvr.
    wp_bind p1. iApply (wp_val with "p1"). iIntros (w1 d1 _ [-> _]%ptr_ty_val_inv) "_ _".
    wp_bind p2. iApply (wp_val with "p2"). iIntros (w2 d2 _ [-> _]%int_ty_val_inv) "_ _". simpl.
    iMod persistent_time_receipt_0 as "⧖".
    iApply (wp_offset_inb _ (tyo.(ty_gho_own) y d d tid) with "Own").
    { iIntros (σ) "σ Own". iDestruct (Halive with "σ Own") as %Ha.
      iPureIntro. by eapply signed_deref_in_range. }
    iIntros "!> Own". iExists -[l +ₗ z; y]. iSplit.
    - iSplitL "⧖"; [|iSplitL; [|done]].
      + rewrite tctx_val_val. iExists 0%nat. iFrame "⧖". iPureIntro.
        apply ptr_ty_val. move: Hr2 Hvr. rewrite /thin_ptr_in_range /ptr_valid /ptr_valid_range /=. lia.
      + by iApply (tctx_val_intro with "⧖o Own").
    - iApply proph_obs_impl; [|done]=> π [_ [_ ?]]. done.
  Qed.

  Local Lemma type_offset_from_inb_gen_instr {𝔅} `{!NoCell 𝔅} (tyo: type 𝔅) (lo: ~~𝔅 → thin_ptr)
      (sz: nat) nonneg p1 p2 po E L I :
    (∀ y d tid σ, heap_ctx σ -∗ tyo.(ty_gho_own) y d d tid -∗
      ⌜∀ i, 0 ≤ i < sz → thin_ptr_alive σ (lo y +ₗ i)⌝) →
    typed_instr E L I +[p1 ◁ᵥ ptr_ty; p2 ◁ᵥ ptr_ty; po ◁ᵥ tyo]
      (BinOp (OffsetFromOp true nonneg) p1 p2) (λ v, +[v ◁ᵥ int_ty isize; po ◁ᵥ tyo])
      (λ post '-[l1; l2; y], λ mask π, thin_ptr_in_range (lo y) sz l1 ∧
        thin_ptr_in_range (lo y) sz l2 ∧ int_in_range isize (l1.2 - l2.2) ∧
        (nonneg = true → l2.2 ≤ l1.2) ∧ post -[l1.2 - l2.2; y] mask π).
  Proof.
    iIntros (Halive tid post mask iκs [l1 [l2 [y []]]])
      "_ _ _ #PROPH _ _ $$ (p1 & p2 & po & _) #Obs".
    iMod (proph_obs_sat with "PROPH Obs") as %[π0 (Hr1 & Hr2 & Hisz & Hnn & _)]; [solve_ndisj|].
    iDestruct (tctx_val_elim with "po") as (vo Hpo wo d [-> Hwo]) "[#⧖o Own]".
    wp_bind p1. iApply (wp_val with "p1"). iIntros (w1 d1 _ [-> _]%ptr_ty_val_inv) "_ _".
    wp_bind p2. iApply (wp_val with "p2"). iIntros (w2 d2 _ [-> _]%ptr_ty_val_inv) "_ _". simpl.
    iMod persistent_time_receipt_0 as "⧖".
    iApply (wp_offset_from_inb _ (tyo.(ty_gho_own) y d d tid) with "Own").
    - exact Hisz.
    - rewrite /ptr_distance. intros ?%Hnn. lia.
    - iIntros (σ) "σ Own". iDestruct (Halive with "σ Own") as %Ha. iPureIntro.
      rewrite /ptr_distance. destruct Hr1 as [Hb1 ?], Hr2 as [Hb2 ?].
      split; (eapply signed_deref_in_range; [done|split; [done|lia]|]);
        rewrite /thin_ptr_in_range /=; split; [done|lia|done|lia].
    - iIntros "!> Own". iExists -[l1.2 - l2.2; y]. iSplit.
      + iSplitL "⧖"; [|iSplitL; [|done]].
        * rewrite tctx_val_val. iExists 0%nat. iFrame "⧖". iPureIntro.
          apply int_ty_val. exact Hisz.
        * by iApply (tctx_val_intro with "⧖o Own").
      + iApply proph_obs_impl; [|done]=> π [_ [_ [_ [_ ?]]]]. done.
  Qed.

  (** [PtrOffset { inbounds: true }] on a raw pointer [l] with the permission of the bytes
      at [l0]: [l] and the result must be in the range of the bytes (or just past it). *)
  Lemma type_offset_inb_perm_instr {𝔄} `{!Sized 𝔄} (ty: type 𝔄) p1 p2 perm E L I :
    typed_instr E L I +[p1 ◁ᵥ ptr_ty; p2 ◁ᵥ int_ty isize; perm ◁ᵥ points_to_ty ty]
      (BinOp OffsetInbOp p1 p2) (λ v, +[v ◁ᵥ ptr_ty; perm ◁ᵥ points_to_ty ty])
      (λ post '-[l; z; ((l0, bs), x)], λ mask π, thin_ptr_in_range l0 (ty_bsize ty) l ∧
        thin_ptr_in_range l0 (ty_bsize ty) (l +ₗ z) ∧ post -[l +ₗ z; ((l0, bs), x)] mask π).
  Proof.
    eapply typed_instr_wkn; [|eapply (type_offset_inb_gen_instr (points_to_ty ty) bx_thin_ptr (ty_bsize ty))].
    - by intros post [l [z [[[l0 bs] x] []]]] mask π.
    - intros. iApply (own_ty_gho_alive (ty_bsize ty) ty).
    - intros. iApply (own_ty_gho_valid (ty_bsize ty) ty).
  Qed.

  (** [PtrOffsetFrom { inbounds: true }] of raw pointers into the bytes of a permission:
      the distance must be an [isize] (and non-negative for [nonneg]). *)
  Lemma type_offset_from_inb_perm_instr {𝔄} `{!Sized 𝔄} (ty: type 𝔄) nonneg p1 p2 perm E L I :
    typed_instr E L I +[p1 ◁ᵥ ptr_ty; p2 ◁ᵥ ptr_ty; perm ◁ᵥ points_to_ty ty]
      (BinOp (OffsetFromOp true nonneg) p1 p2) (λ v, +[v ◁ᵥ int_ty isize; perm ◁ᵥ points_to_ty ty])
      (λ post '-[l1; l2; ((l0, bs), x)], λ mask π, thin_ptr_in_range l0 (ty_bsize ty) l1 ∧
        thin_ptr_in_range l0 (ty_bsize ty) l2 ∧ int_in_range isize (l1.2 - l2.2) ∧
        (nonneg = true → l2.2 ≤ l1.2) ∧ post -[l1.2 - l2.2; ((l0, bs), x)] mask π).
  Proof.
    eapply typed_instr_wkn; [|eapply (type_offset_from_inb_gen_instr (points_to_ty ty) bx_thin_ptr (ty_bsize ty))].
    - by intros post [l1 [l2 [[[l0 bs] x] []]]] mask π.
    - intros. iApply (own_ty_gho_alive (ty_bsize ty) ty).
  Qed.

  (** The same, with a box (kept) instead of a permission. *)
  Lemma type_offset_from_inb_own_instr {𝔄} `{!Sized 𝔄} n (ty: type 𝔄) nonneg p1 p2 pb E L I :
    typed_instr E L I +[p1 ◁ᵥ ptr_ty; p2 ◁ᵥ ptr_ty; pb ◁ᵥ own_ty n ty]
      (BinOp (OffsetFromOp true nonneg) p1 p2) (λ v, +[v ◁ᵥ int_ty isize; pb ◁ᵥ own_ty n ty])
      (λ post '-[l1; l2; ((l0, bs), x)], λ mask π, thin_ptr_in_range l0 (ty_bsize ty) l1 ∧
        thin_ptr_in_range l0 (ty_bsize ty) l2 ∧ int_in_range isize (l1.2 - l2.2) ∧
        (nonneg = true → l2.2 ≤ l1.2) ∧ post -[l1.2 - l2.2; ((l0, bs), x)] mask π).
  Proof.
    eapply typed_instr_wkn; [|eapply (type_offset_from_inb_gen_instr (own_ty n ty) bx_thin_ptr (ty_bsize ty))].
    - by intros post [l1 [l2 [[[l0 bs] x] []]]] mask π.
    - intros. iApply own_ty_gho_alive.
  Qed.

  (** [PtrOffset { inbounds: true }] on a box (which is kept): an offset in [[0, size]]
      gives a raw pointer into (or just past) its pointee. *)
  Lemma type_offset_inb_own_instr {𝔄} `{!Sized 𝔄} n (ty: type 𝔄) p1 p2 E L I :
    typed_instr E L I +[p1 ◁ᵥ own_ty n ty; p2 ◁ᵥ int_ty isize] (BinOp OffsetInbOp p1 p2)
      (λ v, +[p1 ◁ᵥ own_ty n ty; v ◁ᵥ ptr_ty])
      (λ post '-[((l, bs), x); z], λ mask π, 0 ≤ z ≤ ty_bsize ty ∧ post -[((l, bs), x); l +ₗ z] mask π).
  Proof.
    iIntros (tid post mask iκs [[[l bs] x] [z []]]) "_ _ _ #PROPH _ _ $$ (p1 & p2 & _) #Obs".
    iMod (proph_obs_sat with "PROPH Obs") as %[π0 [Hz _]]; [solve_ndisj|].
    iDestruct (tctx_val_elim with "p1") as (v1 Hp1 w1 d1 [-> Hw1]) "[#⧖1 Own]".
    have Hw1' := Hw1. inv_ptr_val Hw1'.
    iDestruct (own_ty_gho_valid with "Own") as %Hvr0.
    wp_bind p1. iApply wp_wand; [by iApply wp_eval_path|]. iIntros (? ->).
    wp_bind p2. iApply (wp_val with "p2"). iIntros (w2 d2 _ [-> _]%int_ty_val_inv) "_ _". simpl.
    iMod persistent_time_receipt_0 as "⧖".
    iApply (wp_offset_inb _ ((own_ty n ty).(ty_gho_own) ((l, bs), x) d1 d1 tid) with "Own").
    { iIntros (σ) "σ Own". iDestruct (own_ty_gho_alive with "σ Own") as %Ha.
      iPureIntro. eapply (signed_deref_in_range _ l); [done|..];
        rewrite /thin_ptr_in_range /shift_thin_ptr; cbn [fst snd]; (split; [done|lia]). }
    iIntros "!> Own". iExists -[((l, bs), x); l +ₗ z]. iSplit.
    - iSplitL "Own"; [|iSplitL; [|done]].
      + by iApply (tctx_val_intro with "⧖1 Own").
      + rewrite tctx_val_val. iExists 0%nat. iFrame "⧖". iPureIntro.
        apply ptr_ty_val. move: Hvr0 Hz. rewrite /ptr_valid /ptr_valid_range /=. lia.
    - iApply proph_obs_impl; [|done]=> π [_ ?]. done.
  Qed.

  (** ** Pointer metadata ([GetMetadata]) *)
  Lemma type_meta_thin_instr p E L I :
    typed_instr E L I +[p ◁ᵥ ptr_ty] (UnOp MetaOp p) (λ v, +[v ◁ᵥ ()])
      (λ post '-[_], post -[()]).
  Proof.
    eapply (type_un_op_instr ptr_ty unit_ty _ (λ _, ()) (λ _, True)); [|done|done|done].
    intros l w [-> _]%ptr_ty_val_inv _. by eexists.
  Qed.

  (** The metadata of a fat raw pointer: its length. *)
  Lemma type_meta_rptr_instr p E L I :
    typed_instr E L I +[p ◁ᵥ rptr_ty MKLen] (UnOp MetaOp p) (λ v, +[v ◁ᵥ int_ty usize])
      (λ post '-[x], post -[Z.of_nat (pm_len x.2)]).
  Proof.
    eapply (type_un_op_instr (rptr_ty MKLen) (int_ty usize) _ (λ x, Z.of_nat (pm_len x.2))
      (λ _, True)); [|done|done|done].
    intros [l pm] w Hw _. rewrite -ty_val_eq in Hw. apply syn_val_rptr in Hw as (Hk & -> & _ & Hn).
    destruct pm as [|m|]; [done| |done]. eexists. split; [done|]. by apply int_ty_val.
  Qed.

  (** ** Size and alignment ([ComputeSize], [ComputeAlign]) of the layout [ls], from the
      metadata [p ◁ᵥ ty] (the value [()] for a sized type, the length of a slice); UB if
      [ls_size_align] fails, so its success is a precondition. *)
  Local Lemma type_size_align_gen_instr {𝔄} `{!NoCell 𝔄} (sz_of: bool) ls (ty: type 𝔄) p E L I :
    typed_instr E L I +[p ◁ᵥ ty] (UnOp (if sz_of then SizeOfOp ls else AlignOfOp ls) p)
      (λ v, +[v ◁ᵥ int_ty usize])
      (λ post '-[x], λ mask π, ∀ w, ty.(ty_val) x = Some w → ∃ sz al,
        ls_size_align no_vtables ls w = Some (sz, al) ∧ int_in_range usize (if sz_of then sz else al) ∧
        post -[Z.of_nat (if sz_of then sz else al)] mask π).
  Proof.
    iIntros (tid post mask iκs [x []]) "_ _ _ #PROPH _ _ $$ (p & _) #Obs".
    wp_bind p. iApply (wp_val_own with "p"). iIntros (w) "Own". simpl.
    rewrite val_own_nocell. iDestruct "Own" as (w' d [[= <-] Hw]) "_".
    iMod (proph_obs_sat with "PROPH Obs") as %[π0 Hpre]; [solve_ndisj|].
    destruct (Hpre w Hw) as (sz & al & Hs & Hr & _).
    iMod persistent_time_receipt_0 as "⧖".
    eapply (tac_wp_pure []);
      [apply (pure_un_op _ _ (VInt (Z.of_nat (if sz_of then sz else al))));
        [destruct sz_of; by rewrite /= Hs|by destruct sz_of]|done|tc_solve|simpl; iApply wp_value].
    iExists -[Z.of_nat (if sz_of then sz else al)]. iSplit.
    - iSplit; [|done]. rewrite tctx_val_val. iExists 0%nat. iFrame "⧖". iPureIntro.
      destruct sz_of; by apply int_ty_val.
    - iApply proph_obs_impl; [|done]=> π Hπ. destruct (Hπ w Hw) as (sz' & al' & Hs' & _ & ?).
      rewrite Hs in Hs'. by simplify_eq.
  Qed.

  Lemma type_size_of_instr {𝔄} `{!NoCell 𝔄} ls (ty: type 𝔄) p E L I :
    typed_instr E L I +[p ◁ᵥ ty] (UnOp (SizeOfOp ls) p) (λ v, +[v ◁ᵥ int_ty usize])
      (λ post '-[x], λ mask π, ∀ w, ty.(ty_val) x = Some w → ∃ sz al,
        ls_size_align no_vtables ls w = Some (sz, al) ∧ int_in_range usize sz ∧ post -[Z.of_nat sz] mask π).
  Proof. apply (type_size_align_gen_instr true). Qed.

  Lemma type_align_of_instr {𝔄} `{!NoCell 𝔄} ls (ty: type 𝔄) p E L I :
    typed_instr E L I +[p ◁ᵥ ty] (UnOp (AlignOfOp ls) p) (λ v, +[v ◁ᵥ int_ty usize])
      (λ post '-[x], λ mask π, ∀ w, ty.(ty_val) x = Some w → ∃ sz al,
        ls_size_align no_vtables ls w = Some (sz, al) ∧ int_in_range usize al ∧ post -[Z.of_nat al] mask π).
  Proof. apply (type_size_align_gen_instr false). Qed.

  (** A sized type: its size and alignment, from the metadata [()]. *)
  Lemma type_size_of_sized_instr (sz al: nat) p E L I :
    int_in_range usize sz →
    typed_instr E L I +[p ◁ᵥ ()] (UnOp (SizeOfOp (LSSized sz al)) p) (λ v, +[v ◁ᵥ int_ty usize])
      (λ post '-[_], post -[Z.of_nat sz]).
  Proof.
    intros Hr. eapply typed_instr_wkn; [|apply type_size_of_instr].
    intros post [[] []] mask π Hpost w [= <-]. by exists sz, al.
  Qed.

  Lemma type_align_of_sized_instr (sz al: nat) p E L I :
    int_in_range usize al →
    typed_instr E L I +[p ◁ᵥ ()] (UnOp (AlignOfOp (LSSized sz al)) p) (λ v, +[v ◁ᵥ int_ty usize])
      (λ post '-[_], post -[Z.of_nat al]).
  Proof.
    intros Hr. eapply typed_instr_wkn; [|apply type_align_of_instr].
    intros post [[] []] mask π Hpost w [= <-]. by exists sz, al.
  Qed.

  (** A slice: the alignment of its elements. *)
  Lemma type_align_of_slice_instr (esz al: nat) p E L I :
    int_in_range usize al →
    typed_instr E L I +[p ◁ᵥ int_ty usize] (UnOp (AlignOfOp (LSSlice esz al)) p)
      (λ v, +[v ◁ᵥ int_ty usize]) (λ post '-[_], post -[Z.of_nat al]).
  Proof.
    intros Hr. eapply typed_instr_wkn; [|apply type_align_of_instr].
    move=> post [n []] mask π Hpost w /int_ty_val_inv [-> Hn].
    exists (Z.to_nat n * esz)%nat, al. rewrite /= decide_True //.
    move: Hn. rewrite /int_in_range /=. lia.
  Qed.

  (** A struct with an unsized tail of layout [t] whose metadata is a length (a slice, or a
      struct with such a tail): MiniRust's [compute_size_and_align]. *)
  Lemma type_size_of_tail_instr H t p E L I :
    typed_instr E L I +[p ◁ᵥ int_ty usize] (UnOp (SizeOfOp (LSTail H t)) p)
      (λ v, +[v ◁ᵥ int_ty usize])
      (λ post '-[n], λ mask π, ∃ sz al, ls_size_align no_vtables (LSTail H t) (VInt n) = Some (sz, al) ∧
        int_in_range usize sz ∧ post -[Z.of_nat sz] mask π).
  Proof.
    eapply typed_instr_wkn; [|apply type_size_of_instr].
    by move=> post [n []] mask π Hpost w /int_ty_val_inv [-> _].
  Qed.

  Lemma type_align_of_tail_instr H t p E L I :
    typed_instr E L I +[p ◁ᵥ int_ty usize] (UnOp (AlignOfOp (LSTail H t)) p)
      (λ v, +[v ◁ᵥ int_ty usize])
      (λ post '-[n], λ mask π, ∃ sz al, ls_size_align no_vtables (LSTail H t) (VInt n) = Some (sz, al) ∧
        int_in_range usize al ∧ post -[Z.of_nat al] mask π).
  Proof.
    eapply typed_instr_wkn; [|apply type_align_of_instr].
    by move=> post [n []] mask π Hpost w /int_ty_val_inv [-> _].
  Qed.

  (** ** Transmutes ([CastOp::Transmute]) *)

  (** A transmute from [ty1] to [ty2] (of the same size): the bytes of the value of [x] must
      represent [f x] at [ty2] (if [P x]); UB otherwise. The values of [ty2] own nothing
      ([GhostTrivial]) and pass the check of [ty_mty ty2] in every state (e.g. [ty_mty ty2] has
      no safe pointers). *)
  Lemma type_transmute_instr {𝔄 𝔅} `{!NoCell 𝔄, !NoCell 𝔅} (ty1: type 𝔄) (ty2: type 𝔅)
      `{!GhostTrivial ty2} (f: ~~𝔄 → ~~𝔅) (P: ~~𝔄 → Prop) p E L I :
    ty_bsize ty1 = ty_bsize ty2 →
    (∀ x w, ty1.(ty_val) x = Some w → P x → ty_bytes ty2 (f x) (encode_value (ty_mty ty1) w)) →
    (∀ σ y w, ty2.(ty_val) y = Some w → check_value σ (ty_mty ty2) w) →
    typed_instr E L I +[p ◁ᵥ ty1] (UnOp (TransmuteOp (ty_mty ty1) (ty_mty ty2)) p)
      (λ v, +[v ◁ᵥ ty2]) (λ post '-[x], λ mask π, P x ∧ post -[f x] mask π).
  Proof.
    intros Hsz Hb Hck. eapply (type_un_op_instr ty1 ty2 _ f P); [|intros; apply ghost_trivial|done|exact Hck].
    intros x w Hw HP. destruct (Hb x w Hw HP) as (w' & Hw' & Hd). exists w'.
    split; [|done]. rewrite transmute_eval; [done|apply ty_mty_wf|by eapply ty_val_wf|exact Hsz].
  Qed.

  (** An integer of size 1 to [bool]: it must be [0] or [1]. *)
  Lemma type_transmute_int_bool_instr it p E L I :
    int_size it = 1%nat →
    typed_instr E L I +[p ◁ᵥ int_ty it] (UnOp (TransmuteOp (MInt it) MBool) p)
      (λ v, +[v ◁ᵥ bool_ty])
      (λ post '-[z], λ mask π, (z = 0 ∨ z = 1) ∧ post -[bool_decide (z = 1)] mask π).
  Proof.
    intros Hs. apply (type_transmute_instr (int_ty it) bool_ty); [by rewrite /ty_bsize /= Hs| |done].
    intros z w [-> _]%int_ty_val_inv Hz. exists (VBool (bool_decide (z = 1))).
    split; [apply bool_ty_val|]. rewrite int_ty_mty /= /encode_int /int_modulus Hs.
    by destruct Hz as [->| ->].
  Qed.

  (** [bool] to an integer of size 1: [0] or [1] (MiniRust's [b as u8]). *)
  Lemma type_transmute_bool_int_instr it p E L I :
    int_size it = 1%nat →
    typed_instr E L I +[p ◁ᵥ bool_ty] (UnOp (TransmuteOp MBool (MInt it)) p)
      (λ v, +[v ◁ᵥ int_ty it]) (λ post '-[b], post -[bool_to_Z b]).
  Proof.
    intros Hs. eapply typed_instr_wkn;
      [|apply (type_transmute_instr bool_ty (int_ty it) bool_to_Z (λ _, True));
        [by rewrite /ty_bsize /= Hs| |done]].
    { by intros post [b []] mask π. }
    intros b w Hw _. rewrite bool_ty_val in Hw. simplify_eq.
    have Hr : int_in_range it (bool_to_Z b).
    { rewrite /int_in_range /int_modulus Hs. change (256 ^ Z.of_nat 1) with 256. destruct b, (int_signed it); simpl; apply (bool_decide_unpack _); by vm_compute. }
    exists (VInt (bool_to_Z b)). split; [by apply int_ty_val|].
    have -> : encode_value (ty_mty bool_ty) (VBool b) = encode_int u8 (bool_to_Z b) by destruct b.
    rewrite int_ty_mty /= decode_encode_int_wrap; [|by rewrite Hs|lia]. by rewrite int_wrap_id.
  Qed.

  (** The bytes of a pointer decode, at an integer type of the size of a pointer, to its
      address, wrapped: the integer decoding ignores provenance ([byte_of]). *)
  Lemma decode_int_encode_ptr it l :
    int_size it = PTR_SIZE → ptr_valid l → decode_int it (encode_ptr l) = Some (int_wrap it l.2).
  Proof.
    intros Hs. destruct l as [b a]. rewrite /ptr_valid /ptr_valid_range /int_modulus /=. intros Ha.
    have E : decode_int it (encode_ptr (b, a)) = decode_int it (encode_int it a).
    { rewrite /decode_int length_encode_ptr length_encode_int Hs.
      rewrite mapM_byte_of_encode_ptr /encode_int mapM_byte_of_Init; [|apply le_digits_range].
      rewrite /int_modulus Hs Z.mod_small //. lia. }
    rewrite E decode_encode_int_wrap //. rewrite Hs. apply PTR_SIZE_pos.
  Qed.

  (** The bytes of an integer of the size of a pointer decode to a pointer without
      provenance at its address, wrapped into [usize], if it is not null. *)
  Lemma decode_ptr_encode_int it z :
    int_size it = PTR_SIZE → int_wrap usize z ≠ 0 →
    decode_ptr (encode_int it z) = Some (addr_ptr (int_wrap usize z)).
  Proof.
    intros Hs Hz. have HM : int_modulus it = int_modulus usize by rewrite /int_modulus Hs.
    have Hw : int_wrap usize z = z `mod` int_modulus usize by done.
    have Hu := Z.mod_pos_bound z (int_modulus it) (int_modulus_pos it).
    rewrite /decode_ptr length_encode_int Hs decide_True //.
    rewrite {1}/encode_int mapM_byte_of_Init; [|apply le_digits_range].
    cbn [mbind option_bind]. rewrite le_value_digits; [|done].
    rewrite HM -Hw decide_False //. f_equal.
    rewrite /encode_int. by destruct (le_digits _ _).
  Qed.

  (** An integer of the size of a pointer to a raw pointer: the pointer without provenance
      ([addr_ptr], MiniRust's [ThinPointer { addr, provenance: None }]) at its address,
      wrapped into [usize] (MiniRust's [Transmute]); UB if the address is null, since [MPtr]
      is non-null (a limitation: MiniRust allows a null raw pointer). *)
  Lemma type_transmute_int_ptr_instr it p E L I :
    int_size it = PTR_SIZE →
    typed_instr E L I +[p ◁ᵥ int_ty it] (UnOp (TransmuteOp (MInt it) (ptr_mty MKThin)) p)
      (λ v, +[v ◁ᵥ ptr_ty])
      (λ post '-[z], λ mask π, int_wrap usize z ≠ 0 ∧
        post -[addr_ptr (int_wrap usize z)] mask π).
  Proof.
    intros Hs. apply (type_transmute_instr (int_ty it) ptr_ty (λ z, addr_ptr (int_wrap usize z))
      (λ z, int_wrap usize z ≠ 0)); [by rewrite /ty_bsize /= Hs| |intros ????; apply check_value_raw].
    intros z w [-> _]%int_ty_val_inv Hz. exists (VPtr (addr_ptr (int_wrap usize z))).
    split.
    - apply ptr_ty_val. have := int_wrap_in_range usize z PTR_SIZE_pos.
      rewrite /ptr_valid /ptr_valid_range /int_in_range /=. lia.
    - rewrite int_ty_mty /= /decode_pval /= decode_ptr_encode_int //.
  Qed.

  (** A pointer without provenance (MiniRust's [Constant::PointerWithoutProvenance]) at a
      valid (non-null) address. *)
  Lemma type_ptr_without_provenance_instr a E L I :
    ptr_valid (addr_ptr a) →
    typed_instr E L I +[] (MLit (VPtr (addr_ptr a))) (λ v, +[v ◁ᵥ ptr_ty])
      (λ post _, post -[addr_ptr a]).
  Proof.
    iIntros (Ha ?????) "_ _ _ _ _ _ $$ _ Obs". iMod persistent_time_receipt_0 as "⧖".
    iApply wp_value. iExists -[addr_ptr a]. iFrame "Obs". iSplit; [|done].
    rewrite tctx_val_val. iExists 0%nat. iFrame "⧖". iPureIntro. by apply ptr_ty_val.
  Qed.

  (** A pointer to an integer of the size of a pointer: its address, wrapped (MiniRust's
      integer decoding ignores the provenance of the bytes). *)
  Lemma type_transmute_ptr_int_instr it p E L I :
    int_size it = PTR_SIZE →
    typed_instr E L I +[p ◁ᵥ ptr_ty] (UnOp (TransmuteOp (ptr_mty MKThin) (MInt it)) p)
      (λ v, +[v ◁ᵥ int_ty it]) (λ post '-[l], post -[int_wrap it l.2]).
  Proof.
    intros Hs. eapply typed_instr_wkn;
      [|apply (type_transmute_instr ptr_ty (int_ty it) (λ l, int_wrap it l.2) (λ _, True));
        [by rewrite /ty_bsize /= Hs| |done]].
    { by intros post [l []] mask π. }
    intros l w [-> Hl]%ptr_ty_val_inv _. exists (VInt (int_wrap it l.2)).
    split. { apply int_ty_val, int_wrap_in_range. rewrite Hs. apply PTR_SIZE_pos. }
    rewrite int_ty_mty /= decode_int_encode_ptr //.
  Qed.

  (** ** Unary integer operations and casts *)
  Lemma type_neg_instr it p E L I :
    typed_instr E L I +[p ◁ᵥ int_ty it] (UnOp (IntUnOp INeg it) p) (λ v, +[v ◁ᵥ int_ty it])
      (λ post '-[z], post -[int_wrap it (- z)]).
  Proof.
    eapply (type_un_op_instr (int_ty it) (int_ty it) _ (λ z, int_wrap it (- z)) (λ _, True)); [|done|done|done].
    intros z w [-> ?]%int_ty_val_inv _. eexists. split; [done|].
    apply int_ty_val. by eapply int_wrap_in_range_of.
  Qed.

  Lemma type_bitnot_instr it p E L I :
    typed_instr E L I +[p ◁ᵥ int_ty it] (UnOp (IntUnOp IBitNot it) p) (λ v, +[v ◁ᵥ int_ty it])
      (λ post '-[z], post -[int_wrap it (Z.lnot z)]).
  Proof.
    eapply (type_un_op_instr (int_ty it) (int_ty it) _ (λ z, int_wrap it (Z.lnot z)) (λ _, True)); [|done|done|done].
    intros z w [-> ?]%int_ty_val_inv _. eexists. split; [done|].
    apply int_ty_val. by eapply int_wrap_in_range_of.
  Qed.

  Lemma count_ones_bounds it z : 0 ≤ count_ones it z ≤ 8 * Z.of_nat (int_size it).
  Proof.
    rewrite /count_ones.
    have H : ∀ n k, 0 ≤ foldr (λ i acc, (if Z.testbit z (Z.of_nat i) then 1 else 0) + acc) 0
      (seq k n) ≤ Z.of_nat n.
    { induction n as [|n IH]; intros k; simpl; [lia|].
      specialize (IH (S k)). destruct (Z.testbit z k); lia. }
    have := H (8 * int_size it)%nat 0%nat. lia.
  Qed.

  (** [CountOnes] (the [ctpop] intrinsic): a [u32]. *)
  Lemma type_count_ones_instr it p E L I :
    (int_size it ≤ 16)%nat →
    typed_instr E L I +[p ◁ᵥ int_ty it] (UnOp (IntUnOp ICountOnes it) p) (λ v, +[v ◁ᵥ int_ty u32])
      (λ post '-[z], post -[count_ones it z]).
  Proof.
    intros Hs. eapply (type_un_op_instr (int_ty it) (int_ty u32) _ (λ z, count_ones it z) (λ _, True)); [|done|done|done].
    intros z w [-> ?]%int_ty_val_inv _. eexists. split; [done|]. apply int_ty_val.
    have := count_ones_bounds it z. rewrite /int_in_range /int_modulus /=. lia.
  Qed.

  (** [CastOp::IntToInt]: the integer wrapped into the new type. *)
  Lemma type_int_cast_instr it it' p E L I :
    (0 < int_size it')%nat →
    typed_instr E L I +[p ◁ᵥ int_ty it] (UnOp (IntCastOp it') p) (λ v, +[v ◁ᵥ int_ty it'])
      (λ post '-[z], post -[int_wrap it' z]).
  Proof.
    intros Hs. eapply (type_un_op_instr (int_ty it) (int_ty it') _ (λ z, int_wrap it' z) (λ _, True)); [|done|done|done].
    intros z w [-> ?]%int_ty_val_inv _. eexists. split; [done|].
    apply int_ty_val. by apply int_wrap_in_range.
  Qed.

  (** [CastOp::Transmute] between integer types of the same size: the bytes of the integer,
      read at the new type, which is its wrapping. *)
  Lemma type_transmute_int_instr it it' p E L I :
    int_size it = int_size it' → (0 < int_size it')%nat →
    typed_instr E L I +[p ◁ᵥ int_ty it] (UnOp (TransmuteOp (MInt it) (MInt it')) p)
      (λ v, +[v ◁ᵥ int_ty it']) (λ post '-[z], post -[int_wrap it' z]).
  Proof.
    intros Hsz Hs. eapply (type_un_op_instr (int_ty it) (int_ty it') _ (λ z, int_wrap it' z) (λ _, True));
      [|done|done|done].
    intros z w Hw _. have Hwf := ty_val_wf _ _ _ Hw. apply int_ty_val_inv in Hw as [-> ?].
    eexists. split.
    - rewrite transmute_eval; [|apply (ty_mty_wf (int_ty it))|done|by rewrite /ty_bsize /= Hsz].
      by rewrite /= decode_encode_int_wrap.
    - apply int_ty_val. by apply int_wrap_in_range.
  Qed.

  (** ** Intrinsics *)

  (** [Assume]: the condition must hold (it is UB otherwise). *)
  Lemma type_assume_instr p E L I :
    typed_instr E L I +[p ◁ᵥ bool_ty] (assume p) (λ _, +[])
      (λ post '-[b], λ mask π, b = true ∧ post -[] mask π).
  Proof.
    iIntros (tid post mask iκs [b []]) "_ _ _ #PROPH _ _ $$ (p & _) #Obs".
    iMod (proph_obs_sat with "PROPH Obs") as %[π0 [-> _]]; [solve_ndisj|].
    rewrite /assume. wp_bind p. iApply (wp_val with "p"). iIntros (w d _ Hw) "_ _".
    rewrite bool_ty_val in Hw. simplify_eq. simpl. wp_pure _.
    iExists -[]. iSplit; [done|]. iApply proph_obs_impl; [|done]=> π [_ ?]. done.
  Qed.

  (** [Abort]: the machine stops (without UB), so it has every specification. *)
  Lemma type_abort {𝔄l 𝔅} (C: cctx 𝔅) (T: tctx 𝔄l) E L I :
    ⊢ typed_body E L I C T Abort (λ _ _ _ _, True%type).
  Proof. iIntros (?????) "_ _ _ _ _ _ _ _ _ _ _". iApply wp_abort. Qed.

  (** ** Comparisons: a [bool_ty]. *)
  Lemma type_lt_instr it p1 p2 E L I :
    typed_instr E L I +[p1 ◁ᵥ int_ty it; p2 ◁ᵥ int_ty it] (p1 < p2) (λ v, +[v ◁ᵥ bool_ty])
      (λ post '-[z1; z2], post -[bool_decide (z1 < z2)]).
  Proof.
    apply (type_int_rel_op_instr it LtOp bool_ty (λ z1 z2, bool_decide (z1 < z2))
      (λ z1 z2, VBool (bool_decide (z1 < z2)))).
    - intros. apply _.
    - intros. apply bool_ty_val.
    - done.
  Qed.

  Lemma type_lt {𝔄l 𝔅l ℭ} it p1 p2 x e trx tr E L I (C: cctx ℭ) (T: tctx 𝔄l) (T': tctx 𝔅l) :
    Closed (x :b: []) e → tctx_extract_ctx E L +[p1 ◁ᵥ int_ty it; p2 ◁ᵥ int_ty it] T T' trx →
    (∀v: val, typed_body E L I C (v ◁ᵥ bool_ty +:: T') (subst' x v e) tr) -∗
    typed_body E L I C T (let: x := p1 < p2 in e)
      (trx ∘ (λ post '(z1 -:: z2 -:: bl), tr post (bool_decide (z1 < z2) -:: bl))).
  Proof.
    iIntros (? Extr) "?". iApply type_let; [by apply type_lt_instr|solve_typing| |done].
    destruct Extr as [Htrx _]=>?? /=. apply Htrx. by case=> [?[??]].
  Qed.

  Lemma type_le_instr it p1 p2 E L I :
    typed_instr E L I +[p1 ◁ᵥ int_ty it; p2 ◁ᵥ int_ty it] (p1 ≤ p2) (λ v, +[v ◁ᵥ bool_ty])
      (λ post '-[z1; z2], post -[bool_decide (z1 ≤ z2)]).
  Proof.
    apply (type_int_rel_op_instr it LeOp bool_ty (λ z1 z2, bool_decide (z1 ≤ z2))
      (λ z1 z2, VBool (bool_decide (z1 ≤ z2)))).
    - intros. apply _.
    - intros. apply bool_ty_val.
    - done.
  Qed.

  Lemma type_le {𝔄l 𝔅l ℭ} it p1 p2 x e trx tr E L I (C: cctx ℭ) (T: tctx 𝔄l) (T': tctx 𝔅l) :
    Closed (x :b: []) e → tctx_extract_ctx E L +[p1 ◁ᵥ int_ty it; p2 ◁ᵥ int_ty it] T T' trx →
    (∀v: val, typed_body E L I C (v ◁ᵥ bool_ty +:: T') (subst' x v e) tr) -∗
    typed_body E L I C T (let: x := p1 ≤ p2 in e)
      (trx ∘ (λ post '(z1 -:: z2 -:: bl), tr post (bool_decide (z1 ≤ z2) -:: bl))).
  Proof.
    iIntros (? Extr) "?". iApply type_let; [by apply type_le_instr|solve_typing| |done].
    destruct Extr as [Htrx _]=>?? /=. apply Htrx. by case=> [?[??]].
  Qed.

  Lemma type_gt_instr it p1 p2 E L I :
    typed_instr E L I +[p1 ◁ᵥ int_ty it; p2 ◁ᵥ int_ty it] (p1 > p2) (λ v, +[v ◁ᵥ bool_ty])
      (λ post '-[z1; z2], post -[bool_decide (z1 > z2)]).
  Proof.
    apply (type_int_rel_op_instr it GtOp bool_ty (λ z1 z2, bool_decide (z1 > z2))
      (λ z1 z2, VBool (bool_decide (z1 > z2)))).
    - intros. apply _.
    - intros. apply bool_ty_val.
    - done.
  Qed.

  Lemma type_gt {𝔄l 𝔅l ℭ} it p1 p2 x e trx tr E L I (C: cctx ℭ) (T: tctx 𝔄l) (T': tctx 𝔅l) :
    Closed (x :b: []) e → tctx_extract_ctx E L +[p1 ◁ᵥ int_ty it; p2 ◁ᵥ int_ty it] T T' trx →
    (∀v: val, typed_body E L I C (v ◁ᵥ bool_ty +:: T') (subst' x v e) tr) -∗
    typed_body E L I C T (let: x := p1 > p2 in e)
      (trx ∘ (λ post '(z1 -:: z2 -:: bl), tr post (bool_decide (z1 > z2) -:: bl))).
  Proof.
    iIntros (? Extr) "?". iApply type_let; [by apply type_gt_instr|solve_typing| |done].
    destruct Extr as [Htrx _]=>?? /=. apply Htrx. by case=> [?[??]].
  Qed.

  Lemma type_ge_instr it p1 p2 E L I :
    typed_instr E L I +[p1 ◁ᵥ int_ty it; p2 ◁ᵥ int_ty it] (p1 ≥ p2) (λ v, +[v ◁ᵥ bool_ty])
      (λ post '-[z1; z2], post -[bool_decide (z1 >= z2)]).
  Proof.
    apply (type_int_rel_op_instr it GeOp bool_ty (λ z1 z2, bool_decide (z1 >= z2))
      (λ z1 z2, VBool (bool_decide (z1 >= z2)))).
    - intros. apply _.
    - intros. apply bool_ty_val.
    - done.
  Qed.

  Lemma type_ge {𝔄l 𝔅l ℭ} it p1 p2 x e trx tr E L I (C: cctx ℭ) (T: tctx 𝔄l) (T': tctx 𝔅l) :
    Closed (x :b: []) e → tctx_extract_ctx E L +[p1 ◁ᵥ int_ty it; p2 ◁ᵥ int_ty it] T T' trx →
    (∀v: val, typed_body E L I C (v ◁ᵥ bool_ty +:: T') (subst' x v e) tr) -∗
    typed_body E L I C T (let: x := p1 ≥ p2 in e)
      (trx ∘ (λ post '(z1 -:: z2 -:: bl), tr post (bool_decide (z1 >= z2) -:: bl))).
  Proof.
    iIntros (? Extr) "?". iApply type_let; [by apply type_ge_instr|solve_typing| |done].
    destruct Extr as [Htrx _]=>?? /=. apply Htrx. by case=> [?[??]].
  Qed.

  Lemma type_int_eq_instr it p1 p2 E L I :
    typed_instr E L I +[p1 ◁ᵥ int_ty it; p2 ◁ᵥ int_ty it] (p1 = p2) (λ v, +[v ◁ᵥ bool_ty])
      (λ post '-[z1; z2], post -[bool_decide (z1 = z2)]).
  Proof.
    apply (type_int_rel_op_instr it EqOp bool_ty (λ z1 z2, bool_decide (z1 = z2))
      (λ z1 z2, VBool (bool_decide (z1 = z2)))).
    - intros. apply _.
    - intros. apply bool_ty_val.
    - done.
  Qed.

  Lemma type_int_eq {𝔄l 𝔅l ℭ} it p1 p2 x e trx tr E L I (C: cctx ℭ) (T: tctx 𝔄l) (T': tctx 𝔅l) :
    Closed (x :b: []) e → tctx_extract_ctx E L +[p1 ◁ᵥ int_ty it; p2 ◁ᵥ int_ty it] T T' trx →
    (∀v: val, typed_body E L I C (v ◁ᵥ bool_ty +:: T') (subst' x v e) tr) -∗
    typed_body E L I C T (let: x := p1 = p2 in e)
      (trx ∘ (λ post '(z1 -:: z2 -:: bl), tr post (bool_decide (z1 = z2) -:: bl))).
  Proof.
    iIntros (? Extr) "?". iApply type_let; [by apply type_int_eq_instr|solve_typing| |done].
    destruct Extr as [Htrx _]=>?? /=. apply Htrx. by case=> [?[??]].
  Qed.

  Lemma type_int_ne_instr it p1 p2 E L I :
    typed_instr E L I +[p1 ◁ᵥ int_ty it; p2 ◁ᵥ int_ty it] (p1 ≠ p2) (λ v, +[v ◁ᵥ bool_ty])
      (λ post '-[z1; z2], post -[bool_decide (z1 ≠ z2)]).
  Proof.
    apply (type_int_rel_op_instr it NeOp bool_ty (λ z1 z2, bool_decide (z1 ≠ z2))
      (λ z1 z2, VBool (bool_decide (z1 ≠ z2)))).
    - intros. apply _.
    - intros. apply bool_ty_val.
    - done.
  Qed.

  Lemma type_int_ne {𝔄l 𝔅l ℭ} it p1 p2 x e trx tr E L I (C: cctx ℭ) (T: tctx 𝔄l) (T': tctx 𝔅l) :
    Closed (x :b: []) e → tctx_extract_ctx E L +[p1 ◁ᵥ int_ty it; p2 ◁ᵥ int_ty it] T T' trx →
    (∀v: val, typed_body E L I C (v ◁ᵥ bool_ty +:: T') (subst' x v e) tr) -∗
    typed_body E L I C T (let: x := p1 ≠ p2 in e)
      (trx ∘ (λ post '(z1 -:: z2 -:: bl), tr post (bool_decide (z1 ≠ z2) -:: bl))).
  Proof.
    iIntros (? Extr) "?". iApply type_let; [by apply type_int_ne_instr|solve_typing| |done].
    destruct Extr as [Htrx _]=>?? /=. apply Htrx. by case=> [?[??]].
  Qed.
End minirust_ops.
