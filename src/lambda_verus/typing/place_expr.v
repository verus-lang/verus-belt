(** * Place expressions: MiniRust's evaluation of places

  MiniRust's [PlaceExpr] ([spec/lang/syntax.md]) and its evaluation [eval_place]
  ([spec/lang/step/expressions.md]) for VerusBelt's places
  ([design_docs/place-expressions.md]). A place context [pctx] of [typing/lpath.v] is
  translated to a [place_expr] ([pctx_place]); a place expression is evaluated to the address
  of the place ([pe_addr], MiniRust's [place.ptr.thin_pointer]) or to the pointer to it
  ([pe_ptr], MiniRust's [place.ptr], used by [AddrOf]), by structural recursion. Every step
  decides from its own type whether its pointer is fat (of kind [MKLen]) or thin: a pointer
  stored in memory is loaded at the kind of its own referent ([PEDeref]), a field keeps the
  metadata only if it is the unsized tail of a struct ([PEField] of kind [MKLen], MiniRust's
  [widen(root.ptr.metadata)]), and the other steps drop it ([widen(None)]).

  The weakest precondition of these programs is [pe_wp]: the WPs of the root and of the loads,
  with a flag [m] (the metadata of the place is needed) that is the only difference between
  the two programs ([wp_pe], one induction). *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export ltype.

(** ** Syntax *)

(** MiniRust's [PlaceExpr] for VerusBelt's places: the steps of a place, the root innermost.
    [k] is the metadata kind of the referent of the step. *)
Inductive place_expr : Type :=
(** [Local]: the value [e] of a local (a value root, see [PEDeref]). *)
| PELocal (e: expr)
(** [Deref {operand: Load {source: p}}]: the referent, of kind [k], of the pointer stored at
    the place [p] (of the value [e] itself for [p = PELocal e]). *)
| PEDeref (k: meta_kind) (p: place_expr)
(** [Field]: at the offset [off]; [k ≠ MKThin]: an unsized tail, which keeps the metadata of
    [p]. *)
| PEField (off: nat) (k: meta_kind) (p: place_expr)
(** [Downcast]: the variant [i] (the same pointer). *)
| PEDowncast (i: nat) (p: place_expr)
(* VerusBelt's slice places ([design_docs/layout-meta-and-slices.md], §8; no MiniRust
   counterpart): *)
(** The first [px] elements of the slice [p]. *)
| PESubL (px: plen) (p: place_expr)
(** The elements from [px] on of the slice [p], of elements of size [sz]. *)
| PESubR (px: plen) (sz: nat) (p: place_expr)
(** The element of a slice of one element ([Index 0]). *)
| PEElem (p: place_expr)
(** An array of [n] elements as a slice. *)
| PEUnsize (n: nat) (p: place_expr)
(** A part of [k] elements of a slice as an array of [k] elements (the same address). *)
| PEAsArray (p: place_expr).

(** The place at the address [e]: the referent of the thin pointer [e]. *)
Notation PEAt e := (PEDeref MKThin (PELocal e)).

(** The metadata kind of a place. *)
Definition pe_kind (p: place_expr) : meta_kind :=
  match p with
  | PEDeref k _ | PEField _ k _ => k
  | PESubL _ _ | PESubR _ _ _ | PEUnsize _ _ => MKLen
  | PELocal _ | PEDowncast _ _ | PEElem _ | PEAsArray _ => MKThin
  end.

(** ** Programs *)

(** The address of the referent of a pointer value [v] of kind [k] (MiniRust's
    [thin_pointer]): the value itself, or the address [Proj 0 v] of a wide pointer. *)
Definition ptr_addr (k: meta_kind) (v: expr) : expr :=
  match k with MKThin => v | MKLen | MKVt => Proj 0 v end.

(** The number of elements [px]: a constant, the value of its path ([#0] if it has none; a
    path whose length is owned has a value, [px_ok]), or, for [EndLength k], the length of
    the split slice less [k], from the pointer ["f"] to the split slice (bound by the
    programs of [PESubL] and [PESubR]). *)
Definition px_cnt (px: plen) : expr :=
  match px with
  | ConstLength n => #n
  | VariableLength p => match eval_path p with Some v => of_val v | None => #0%nat end
  | EndLength k => BinOp (IntOp ISub usize) (Proj 1 "f") #k
  end.

(** The offset of the right part of a split slice of elements of size [sz]: [px] times
    [sz]. *)
Definition px_expr (px: plen) (sz: nat) : expr :=
  match px with
  | ConstLength n => #(n * sz)%nat
  | VariableLength p =>
      ((match eval_path p with Some v => of_val v | None => #0%nat end) * #sz)%E
  | EndLength k => (BinOp (IntOp ISub usize) (Proj 1 "f") #k * #sz)%E
  end.

(** MiniRust's [Load {source: q}] of a pointer of kind [k] ([q] is a place, or a value
    root). *)
Definition pe_load (k: meta_kind) (pa: expr) (q: place_expr) : expr :=
  match q with PELocal e => e | _ => Load Na1Ord (ptr_mty k) pa end.

(** MiniRust's [ptr.widen(root.ptr.metadata)] after the offset [off] of a field: the pointer
    [v] is evaluated once. *)
Definition widen (v off: expr) : expr :=
  (let: "f" := v in MkTuple [Proj 0 "f" +ₗ off; Proj 1 "f"])%E.

(** The pointer [v] to a slice, without its first [px] elements of size [sz]. *)
Definition sub_ptr (v: expr) (px: plen) (sz: nat) : expr :=
  (let: "f" := v in
   MkTuple [Proj 0 "f" +ₗ px_expr px sz; BinOp (IntOp ISub usize) (Proj 1 "f") (px_cnt px)])%E.

(** MiniRust's [place.ptr.thin_pointer] ([pe_addr]) and [place.ptr] ([AddrOf], [pe_ptr]: thin
    or wide by the kind of the place). An [EndLength] split reads the metadata of the split
    slice: its parts are computed from the pointer ["f"] to it. *)
Fixpoint pe_addr (p: place_expr) : expr :=
  match p with
  | PELocal e => e  (* junk: a value root is not in memory *)
  | PEDeref k q => ptr_addr k (pe_load k (pe_addr q) q)
  | PEField off _ q => (pe_addr q +ₗ #off)%E
  | PEDowncast _ q | PESubL _ q | PEElem q | PEUnsize _ q | PEAsArray q => pe_addr q
  | PESubR px sz q =>
      if px_end px then (let: "f" := pe_ptr q in Proj 0 "f" +ₗ px_expr px sz)%E
      else (pe_addr q +ₗ px_expr px sz)%E
  end
with pe_ptr (p: place_expr) : expr :=
  match p with
  | PELocal e => e
  | PEDeref k q => pe_load k (pe_addr q) q
  | PEField off MKThin q => (pe_addr q +ₗ #off)%E
  | PEField off (MKLen | MKVt) q => widen (pe_ptr q) #off
  | PEDowncast _ q | PEElem q | PEAsArray q => pe_addr q
  | PESubL px q =>
      if px_end px then (let: "f" := pe_ptr q in MkTuple [Proj 0 "f"; px_cnt px])%E
      else MkTuple [pe_addr q; px_cnt px]
  | PESubR px sz q => sub_ptr (pe_ptr q) px sz
  | PEUnsize n q => MkTuple [pe_addr q; #n]
  end.

(** ** Syntactic lemmas *)

Lemma pe_ptr_thin p : pe_kind p = MKThin → pe_ptr p = pe_addr p.
Proof. destruct p as [|[] ?|? [] ?| | | | | |]; done. Qed.

(** A place whose root is not a value: a [PEDeref] of it loads the pointer. *)
Definition pe_nonlocal (p: place_expr) : Prop := match p with PELocal _ => False | _ => True end.

Lemma pe_local_dec p : {e | p = PELocal e} + {pe_nonlocal p}.
Proof. destruct p; [left; by eexists|right; done..]. Qed.

Lemma pe_load_nl k a q : pe_nonlocal q → pe_load k a q = Load Na1Ord (ptr_mty k) a.
Proof. by destruct q. Qed.

Lemma pe_addr_deref_nl k q :
  pe_nonlocal q → pe_addr (PEDeref k q) = ptr_addr k (Load Na1Ord (ptr_mty k) (pe_addr q)).
Proof. by destruct q. Qed.

Lemma pe_ptr_deref_nl k q :
  pe_nonlocal q → pe_ptr (PEDeref k q) = Load Na1Ord (ptr_mty k) (pe_addr q).
Proof. by destruct q. Qed.

Fixpoint pe_closed (X: list string) (p: place_expr) : Prop :=
  match p with
  | PELocal e => is_closed X e
  | PEDeref _ q | PEField _ _ q | PEDowncast _ q | PESubL _ q | PESubR _ _ q | PEElem q
  | PEUnsize _ q | PEAsArray q => pe_closed X q
  end.

(** The programs of the lengths are closed but for the pointer ["f"] of an [EndLength]. *)
Lemma px_expr_closed px sz : px_end px = false → Closed [] (px_expr px sz).
Proof.
  intros He. destruct px as [n|p|k]; rewrite /px_expr /Closed /=; [done| |done].
  destruct (eval_path p); simpl; rewrite ?andb_True; split; [|done..].
  apply is_closed_of_val.
Qed.

Lemma px_cnt_closed px : px_end px = false → Closed [] (px_cnt px).
Proof.
  intros He. destruct px as [n|p|k]; rewrite /px_cnt /Closed /=; [done| |done].
  destruct (eval_path p); [apply is_closed_of_val|done].
Qed.

Lemma px_expr_closed_f px sz : Closed ["f"] (px_expr px sz).
Proof.
  destruct px as [n|p|k]; rewrite /px_expr /Closed /=; [done| |done].
  destruct (eval_path p); simpl; rewrite ?andb_True; split; [|done..].
  apply is_closed_weaken_nil, is_closed_of_val.
Qed.

Lemma px_cnt_closed_f px : Closed ["f"] (px_cnt px).
Proof.
  destruct px as [n|p|k]; rewrite /px_cnt /Closed /=; [done| |done].
  destruct (eval_path p); [apply is_closed_weaken_nil, is_closed_of_val|done].
Qed.

Lemma ptr_addr_closed X k e : is_closed X e → is_closed X (ptr_addr k e).
Proof. by destruct k. Qed.

Lemma pe_load_closed X k a q : pe_closed X q → is_closed X a → is_closed X (pe_load k a q).
Proof. destruct q; simpl; auto. Qed.

Local Lemma px_closed_f X px sz :
  is_closed ("f" :: X) (px_expr px sz) ∧ is_closed ("f" :: X) (px_cnt px).
Proof.
  split; (eapply is_closed_weaken; [first [apply px_expr_closed_f|apply px_cnt_closed_f]|set_solver]).
Qed.

Lemma pe_progs_closed X p : pe_closed X p → is_closed X (pe_addr p) ∧ is_closed X (pe_ptr p).
Proof.
  have Hf := px_closed_f X.
  induction p as [e|k q IH|off k q IH|i q IH|px q IH|px sz q IH|q IH|n q IH|q IH]; simpl;
    intros Hc; [by split|..]; destruct (IH Hc) as [IHa IHp];
    rewrite /widen /sub_ptr; repeat case_match; simpl; rewrite ?andb_True; split_and!;
    try done; try (by apply ptr_addr_closed, pe_load_closed); try (by apply pe_load_closed);
    try (by apply (proj1 (Hf _ _))); try (by apply (proj2 (Hf _ 0)));
    try (by apply is_closed_weaken_nil, px_cnt_closed); by apply is_closed_weaken_nil, px_expr_closed.
Qed.

Lemma pe_addr_closed X p : pe_closed X p → is_closed X (pe_addr p).
Proof. apply pe_progs_closed. Qed.

Lemma pe_ptr_closed X p : pe_closed X p → is_closed X (pe_ptr p).
Proof. apply pe_progs_closed. Qed.

(** The expression at the root. *)
Fixpoint pe_root (p: place_expr) : expr :=
  match p with
  | PELocal e => e
  | PEDeref _ q | PEField _ _ q | PEDowncast _ q | PESubL _ q | PESubR _ _ q | PEElem q
  | PEUnsize _ q | PEAsArray q => pe_root q
  end.

(** The address of a place whose root is not a value is not a value. *)
Lemma pe_addr_not_val p : to_val (pe_root p) = None → to_val (pe_addr p) = None.
Proof.
  induction p as [e|k q IH|off k q IH|i q IH|px q IH|px sz q IH|q IH|n q IH|q IH]; simpl;
    try done; intros H; try by apply IH.
  - destruct k, q; done.
  - by destruct (px_end px).
Qed.

(** ** Weakest preconditions *)

Section pe_wp.
  Context `{!lrustGS Σ}.

  (** The weakest precondition of the evaluation of the place [p] to a location and a metadata,
      in terms of the WPs of its root and of its loads. [m]: the metadata of [p] is needed (for
      [pe_ptr], not for [pe_addr]); the pure conditions guarded by [m] are those of the
      metadata computations of [pe_ptr]. An [EndLength] split needs the metadata of the split
      slice, for the address of its right part and for the pointer of its left part. *)
  Fixpoint pe_wp (m: bool) (E: coPset) (p: place_expr) (Φ: loc → ptr_meta → iProp Σ) : iProp Σ :=
    match p with
    | PELocal e => WP e @ E {{ v, ∃ l: loc, ⌜v = #l⌝ ∗ Φ l PMThin }}
    | PEDeref k q =>
        let Ψ := (λ v, ∃ l pm, ⌜v = MLitV (ptr_value l pm) ∧ pm_kind pm = k⌝ ∗ Φ l pm)%I in
        match q with
        | PELocal e => WP e @ E {{ Ψ }}
        | _ => pe_wp false E q (λ l _, WP Load Na1Ord (ptr_mty k) #l @ E {{ Ψ }})
        end
    | PEField off k q =>
        pe_wp (m && bool_decide (k ≠ MKThin)) E q (λ l pm,
          ⌜m → k ≠ MKThin → pm_kind pm = k⌝ ∗
          Φ (l +ₗ off) (if k is MKThin then PMThin else pm))
    | PEDowncast _ q | PEElem q | PEAsArray q => pe_wp false E q (λ l _, Φ l PMThin)
    | PESubL px q => pe_wp (m && px_end px) E q (λ l pm, ⌜m → px_ok px⌝ ∗
        ⌜m && px_end px → ∃ n', pm = PMLen n' ∧ px_len px n' ≤ n' ∧ int_in_range usize n'⌝ ∗
        Φ l (PMLen (px_len px (match pm with PMLen n => n | _ => 0 end))))
    | PESubR px sz q =>
        pe_wp (m || px_end px) E q (λ l pm, let n := match pm with PMLen n => n | _ => 0 end in
          ⌜px_ok px⌝ ∗
          ⌜m || px_end px → ∃ n', pm = PMLen n' ∧ px_len px n' ≤ n' ∧ int_in_range usize n'⌝ ∗
          Φ (l +ₗ (px_len px n * sz)%nat) (PMLen (n - px_len px n)))
    | PEUnsize n q => pe_wp false E q (λ l _, Φ l (PMLen n))
    end%I.

  Lemma pe_wp_mono m E p Φ Ψ :
    (∀ l pm, Φ l pm -∗ Ψ l pm) -∗ pe_wp m E p Φ -∗ pe_wp m E p Ψ.
  Proof.
    iIntros "HΦ". iInduction p as [e|k q|off k q|i q|px q|px sz q|q|n q|q] "IH" forall (m Φ Ψ);
      simpl.
    - iIntros "WP". iApply (wp_wand with "WP"). iIntros (v) "(%l & -> & H)".
      iExists l. iSplit; [done|]. by iApply "HΦ".
    - iAssert (∀ v, (∃ l pm, ⌜v = MLitV (ptr_value l pm) ∧ pm_kind pm = k⌝ ∗ Φ l pm) -∗
        (∃ l pm, ⌜v = MLitV (ptr_value l pm) ∧ pm_kind pm = k⌝ ∗ Ψ l pm))%I
        with "[HΦ]" as "HΨ".
      { iIntros (v) "(%l & %pm & % & H)". iExists l, pm. iSplit; [done|]. by iApply "HΦ". }
      destruct q; [iIntros "WP"; iApply (wp_wand with "WP"); iApply "HΨ"|..];
        iApply "IH"; iIntros (l pm) "WP"; iApply (wp_wand with "WP"); iApply "HΨ".
    - iApply "IH". iIntros (l pm) "[$ H]". by iApply "HΦ".
    - iApply "IH". iIntros (l pm) "H". by iApply "HΦ".
    - iApply "IH". iIntros (l pm) "($ & $ & H)". by iApply "HΦ".
    - iApply "IH". iIntros (l pm) "($ & $ & H)". by iApply "HΦ".
    - iApply "IH". iIntros (l pm) "H". by iApply "HΦ".
    - iApply "IH". iIntros (l pm) "H". by iApply "HΦ".
    - iApply "IH". iIntros (l pm) "H". by iApply "HΦ".
  Qed.

  (** The flag only adds pure conditions. *)
  Lemma pe_wp_flag_le (m1 m2: bool) E p Φ : (m2 → m1) → pe_wp m1 E p Φ -∗ pe_wp m2 E p Φ.
  Proof.
    induction p as [e|k q IH|off k q IH|i q IH|px q IH|px sz q IH|q IH|n q IH|q IH] in m1, m2, Φ |- *;
      intros Hm; simpl; try by iIntros "$".
    - iIntros "H". iApply (IH (m1 && bool_decide (k ≠ MKThin))).
      { revert Hm. destruct m1, m2, (bool_decide _); naive_solver. }
      iApply (pe_wp_mono with "[] H"). iIntros (l pm) "[%Hg $]". iPureIntro.
      intros ??. by apply Hg; [apply Hm|].
    - iIntros "H". iApply (IH (m1 && px_end px)); [destruct m1, m2, (px_end px); naive_solver|].
      iApply (pe_wp_mono with "[] H"). iIntros (l pm) "(%Hg & %Hg' & $)". iPureIntro.
      split; intros ?; [by apply Hg, Hm|]. apply Hg'. destruct m1, m2, (px_end px); naive_solver.
    - iIntros "H". iApply (IH (m1 || px_end px)); [destruct m1, m2, (px_end px); naive_solver|].
      iApply (pe_wp_mono with "[] H").
      iIntros (l pm) "($ & %Hg & $)". iPureIntro. intros ?. apply Hg. destruct m1, m2, (px_end px); naive_solver.
  Qed.

  Lemma wp_ptr_addr E k e (Φ: val → iProp Σ) :
    WP e @ E {{ v, ∃ l pm, ⌜v = MLitV (ptr_value l pm) ∧ pm_kind pm = k⌝ ∗ Φ #l }} -∗
    WP ptr_addr k e @ E {{ Φ }}.
  Proof.
    iIntros "WP". destruct k; simpl.
    - iApply (wp_wand with "WP"). iIntros (v) "(%l & %pm & [-> %Hk] & H)".
      by destruct pm.
    - wp_bind e. iApply (wp_wand with "WP"). iIntros (v) "(%l & %pm & [-> %Hk] & H)".
      destruct pm as [|n|]; [done| |done]. simpl.
      eapply (tac_wp_pure []); [apply (pure_proj 0 [VPtr l; VInt (Z.of_nat n)] (VPtr l))
        |done|tc_solve|].
      simpl. by iApply wp_value.
    - wp_bind e. iApply (wp_wand with "WP"). iIntros (v) "(%l & %pm & [-> %Hk] & H)".
      destruct pm as [| |vt m]; [done|done|]. simpl.
      eapply (tac_wp_pure []); [apply (pure_proj 0 [VPtr l; VPtr vt] (VPtr l))
        |done|tc_solve|].
      simpl. by iApply wp_value.
  Qed.

  Lemma wp_px_expr E px n sz (Φ: val → iProp Σ) (l: loc) :
    px_end px = false → px_ok px → Φ #(l +ₗ (px_len px n * sz)%nat) -∗ WP #l +ₗ px_expr px sz @ E {{ Φ }}.
  Proof.
    iIntros (He Hok) "H". destruct px as [k|p|k]; simpl; [| |done].
    - wp_op. done.
    - destruct Hok as (z & Hev & Hz). rewrite Hev /=. wp_op. wp_op.
      rewrite /int_in_range /= in Hz. rewrite Nat2Z.inj_mul Z2Nat.id; [done|lia].
  Qed.

  Lemma wp_px_cnt E px n (Φ: val → iProp Σ) :
    px_end px = false → px_ok px → Φ #(px_len px n) -∗ WP px_cnt px @ E {{ Φ }}.
  Proof.
    iIntros (He Hok) "H". destruct px as [k|p|k]; simpl; [| |done].
    - by iApply wp_value.
    - destruct Hok as (z & Hev & Hz). rewrite Hev /=. iApply wp_value.
      rewrite /int_in_range /= in Hz. rewrite Z2Nat.id; [done|lia].
  Qed.

  Lemma pe_wp_deref_nl m E k q Φ :
    pe_nonlocal q →
    pe_wp m E (PEDeref k q) Φ = pe_wp false E q (λ l _, WP Load Na1Ord (ptr_mty k) #l @ E
      {{ v, ∃ l pm, ⌜v = MLitV (ptr_value l pm) ∧ pm_kind pm = k⌝ ∗ Φ l pm }})%I.
  Proof. by destruct q. Qed.

  Lemma wp_pe E p :
    (∀ Φ, pe_wp false E p (λ l _, Φ #l) -∗ WP pe_addr p @ E {{ Φ }}) ∧
    (∀ Φ, pe_wp true E p (λ l pm, Φ (MLitV (ptr_value l pm))) -∗ WP pe_ptr p @ E {{ Φ }}).
  Proof.
    induction p as [e|k q IH|off k q IH|i q IH|px q IH|px sz q IH|q IH|n q IH|q IH];
      [|destruct IH as [IHa IHp]..]; split; iIntros (Φ) "H";
      [simpl|simpl|destruct (pe_local_dec q) as [[e ->]|Hq]|destruct (pe_local_dec q) as [[e ->]|Hq]
      |simpl..].
    - iApply (wp_wand with "H"). by iIntros (v) "(%l & -> & $)".
    - iApply (wp_wand with "H"). by iIntros (v) "(%l & -> & $)".
    - simpl. by iApply wp_ptr_addr.
    - rewrite pe_wp_deref_nl // pe_addr_deref_nl //. iApply wp_ptr_addr.
      wp_bind (pe_addr q). iApply IHa. iApply (pe_wp_mono with "[] H"). by iIntros (l _) "H".
    - simpl. iApply (wp_wand with "H"). by iIntros (v) "(%l & %pm & [-> _] & $)".
    - rewrite pe_wp_deref_nl // pe_ptr_deref_nl //.
      wp_bind (pe_addr q). iApply IHa. iApply (pe_wp_mono with "[] H"). iIntros (l _) "H".
      iApply (wp_wand with "H"). by iIntros (v) "(%l' & %pm & [-> _] & $)".
    - wp_bind (pe_addr q). iApply IHa. iApply (pe_wp_mono with "[] H").
      iIntros (l pm) "[_ H]". wp_op. done.
    - destruct k.
      + wp_bind (pe_addr q). iApply IHa. iApply (pe_wp_mono with "[] H").
        iIntros (l pm) "[_ H]". wp_op. done.
      + rewrite /widen. wp_bind (pe_ptr q). iApply IHp. iApply (pe_wp_mono with "[] H").
        iIntros (l pm) "[%Hk H]". have {}Hk := Hk I ltac:(done).
        destruct pm as [|len|]; [done| |done]. simpl. wp_pure _. simpl.
        wp_bind (Proj 0 _).
        eapply (tac_wp_pure []); [apply (pure_proj 0 [VPtr l; VInt (Z.of_nat len)] (VPtr l))
          |done|tc_solve|]. simpl. iApply wp_value. wp_op.
        eapply (tac_wp_pure [MkTupleCtx [MLitV (VPtr (l +ₗ off))] []]);
          [apply (pure_proj 1 [VPtr l; VInt (Z.of_nat len)] (VInt (Z.of_nat len)))
          |done|tc_solve|]. simpl.
        eapply (tac_wp_pure []); [apply (pure_mk_tuple [VPtr (l +ₗ off); VInt (Z.of_nat len)])
          |done|tc_solve|]. simpl. by iApply wp_value.
      + rewrite /widen. wp_bind (pe_ptr q). iApply IHp. iApply (pe_wp_mono with "[] H").
        iIntros (l pm) "[%Hk H]". have {}Hk := Hk I ltac:(done).
        destruct pm as [| |vt mv]; [done|done|]. simpl. wp_pure _. simpl.
        wp_bind (Proj 0 _).
        eapply (tac_wp_pure []); [apply (pure_proj 0 [VPtr l; VPtr vt] (VPtr l))
          |done|tc_solve|]. simpl. iApply wp_value. wp_op.
        eapply (tac_wp_pure [MkTupleCtx [MLitV (VPtr (l +ₗ off))] []]);
          [apply (pure_proj 1 [VPtr l; VPtr vt] (VPtr vt))
          |done|tc_solve|]. simpl.
        eapply (tac_wp_pure []); [apply (pure_mk_tuple [VPtr (l +ₗ off); VPtr vt])
          |done|tc_solve|]. simpl. by iApply wp_value.
    - iApply IHa. iApply (pe_wp_mono with "[] H"). by iIntros (l pm) "H".
    - iApply IHa. iApply (pe_wp_mono with "[] H"). by iIntros (l pm) "H".
    - iApply IHa. iApply (pe_wp_mono with "[] H"). by iIntros (l pm) "(_ & _ & H)".
    - destruct (px_end px) eqn:He.
      + destruct px as [| |k]; try done. simpl.
        wp_bind (pe_ptr q). iApply IHp. iApply (pe_wp_mono with "[] H").
        iIntros (l pm) "(_ & %Hn & H)". destruct (Hn I) as (n & -> & Hle & Hr).
        have Hk := px_len_end_le _ _ Hle. rewrite bool_decide_true //. simpl. wp_pure _. simpl.
        wp_bind (Proj 0 _).
        eapply (tac_wp_pure []); [apply (pure_proj 0 [VPtr l; VInt (Z.of_nat n)] (VPtr l))
          |done|tc_solve|]. simpl. iApply wp_value. wp_bind (Proj 1 _).
        eapply (tac_wp_pure []); [apply (pure_proj 1 [VPtr l; VInt (Z.of_nat n)] (VInt (Z.of_nat n)))
          |done|tc_solve|]. simpl. iApply wp_value.
        eapply (tac_wp_pure [MkTupleCtx [MLitV (VPtr l)] []]);
          [apply (pure_int_op ISub usize _ _ (Z.of_nat n - Z.of_nat k)); done|done|tc_solve|]. simpl.
        rewrite int_wrap_id; [|rewrite /int_in_range /= in Hr |- *; lia].
        rewrite -Nat2Z.inj_sub //.
        eapply (tac_wp_pure []); [apply (pure_mk_tuple [VPtr l; VInt (Z.of_nat (n - k))])
          |done|tc_solve|]. simpl. by iApply wp_value.
      + wp_bind (pe_addr q). iApply IHa. iApply (pe_wp_mono with "[] H").
        iIntros (l pm) "(%Hok & _ & H)". have {}Hok := Hok I. simpl.
        set n := match pm with PMLen n => n | _ => 0%nat end.
        wp_bind (px_cnt px). iApply (wp_px_cnt _ _ n); [done|done|].
        eapply (tac_wp_pure []); [apply (pure_mk_tuple [VPtr l; VInt (Z.of_nat (px_len px n))])
          |done|tc_solve|]. simpl. by iApply wp_value.
    - destruct (px_end px) eqn:He.
      + destruct px as [| |k]; try done. simpl.
        wp_bind (pe_ptr q). iApply IHp. iApply (pe_wp_mono with "[] H").
        iIntros (l pm) "(_ & %Hn & H)". destruct (Hn I) as (n & -> & Hle & Hr).
        have Hk := px_len_end_le _ _ Hle. rewrite bool_decide_true //. simpl. wp_pure _. simpl.
        wp_bind (Proj 0 _).
        eapply (tac_wp_pure []); [apply (pure_proj 0 [VPtr l; VInt (Z.of_nat n)] (VPtr l))
          |done|tc_solve|]. simpl. iApply wp_value.
        wp_bind (Proj 1 _).
        eapply (tac_wp_pure []); [apply (pure_proj 1 [VPtr l; VInt (Z.of_nat n)] (VInt (Z.of_nat n)))
          |done|tc_solve|]. simpl. iApply wp_value.
        eapply (tac_wp_pure [BinOpLCtx MultOp #sz; BinOpRCtx OffsetOp (MLitV (VPtr l))]);
          [apply (pure_int_op ISub usize _ _ (Z.of_nat n - Z.of_nat k)); done|done|tc_solve|]. simpl.
        rewrite int_wrap_id; [|rewrite /int_in_range /= in Hr |- *; lia].
        rewrite -Nat2Z.inj_sub //.
        wp_op. wp_op. by rewrite -Nat2Z.inj_mul.
      + wp_bind (pe_addr q). iApply IHa. iApply (pe_wp_mono with "[] H").
        iIntros (l pm) "(%Hok & _ & H)". by iApply (wp_px_expr _ _ (match pm with PMLen n => n | _ => 0%nat end)).
    - rewrite /sub_ptr. destruct (px_end px) eqn:He.
      + destruct px as [| |k]; try done. simpl.
        wp_bind (pe_ptr q). iApply IHp. iApply (pe_wp_mono with "[] H").
        iIntros (l pm) "(_ & %Hn & H)". destruct (Hn I) as (n & -> & Hle & Hr).
        have Hk := px_len_end_le _ _ Hle. rewrite bool_decide_true //. simpl. wp_pure _. simpl.
        wp_bind (Proj 0 _).
        eapply (tac_wp_pure []); [apply (pure_proj 0 [VPtr l; VInt (Z.of_nat n)] (VPtr l))
          |done|tc_solve|]. simpl. iApply wp_value.
        wp_bind (Proj 1 _).
        eapply (tac_wp_pure []); [apply (pure_proj 1 [VPtr l; VInt (Z.of_nat n)] (VInt (Z.of_nat n)))
          |done|tc_solve|]. simpl. iApply wp_value.
        wp_bind (BinOp OffsetOp _ _).
        eapply (tac_wp_pure [BinOpLCtx MultOp #sz; BinOpRCtx OffsetOp (MLitV (VPtr l))]);
          [apply (pure_int_op ISub usize _ _ (Z.of_nat n - Z.of_nat k)); done|done|tc_solve|]. simpl.
        rewrite int_wrap_id; [|rewrite /int_in_range /= in Hr |- *; lia].
        rewrite -Nat2Z.inj_sub //.
        wp_op. wp_op.
        wp_bind (Proj 1 _).
        eapply (tac_wp_pure []); [apply (pure_proj 1 [VPtr l; VInt (Z.of_nat n)] (VInt (Z.of_nat n)))
          |done|tc_solve|]. simpl. iApply wp_value.
        wp_bind (Proj 1 _).
        eapply (tac_wp_pure []); [apply (pure_proj 1 [VPtr l; VInt (Z.of_nat n)] (VInt (Z.of_nat n)))
          |done|tc_solve|]. simpl. iApply wp_value.
        eapply (tac_wp_pure [BinOpRCtx (IntOp ISub usize) (MLitV (VInt (Z.of_nat n))); MkTupleCtx [MLitV (VPtr (l +ₗ Z.of_nat (n - k) * Z.of_nat sz))] []]);
          [apply (pure_int_op ISub usize _ _ (Z.of_nat n - Z.of_nat k)); done|done|tc_solve|]. simpl.
        rewrite int_wrap_id; [|rewrite /int_in_range /= in Hr |- *; lia].
        rewrite -Nat2Z.inj_sub //.
        eapply (tac_wp_pure [MkTupleCtx [MLitV (VPtr (l +ₗ Z.of_nat (n - k) * Z.of_nat sz))] []]);
          [apply (pure_int_op ISub usize _ _ (Z.of_nat n - Z.of_nat (n - k))); done
          |done|tc_solve|]. simpl.
        rewrite int_wrap_id; [|rewrite /int_in_range /= in Hr |- *; lia].
        rewrite -Nat2Z.inj_sub; [|lia]. rewrite -Nat2Z.inj_mul.
        eapply (tac_wp_pure []);
          [apply (pure_mk_tuple [VPtr (l +ₗ ((n - k) * sz)%nat); VInt (Z.of_nat (n - (n - k)))])
          |done|tc_solve|]. simpl. by iApply wp_value.
      + have ? : Closed (BAnon :b: [BNamed "f"] +b+ [])
          (MkTuple [Proj 0 "f" +ₗ px_expr px sz; BinOp (IntOp ISub usize) (Proj 1 "f") (px_cnt px)]).
        { rewrite /Closed /= !andb_True. split_and!; try done; apply is_closed_weaken_nil;
            [by apply px_expr_closed|by apply px_cnt_closed]. }
        wp_bind (pe_ptr q). iApply IHp. iApply (pe_wp_mono with "[] H").
        iIntros (l pm) "(%Hok & %Hn & H)". destruct (Hn I) as (len & -> & Hle & Hr).
        simpl. wp_pure _. unfold subst; fold subst. cbn [List.map]. unfold subst; fold subst.
        rewrite bool_decide_true // (is_closed_nil_subst (px_expr _ _)) ?(is_closed_nil_subst (px_cnt _));
          [|by apply px_cnt_closed|by apply px_expr_closed].
        wp_bind (Proj 0 _).
        eapply (tac_wp_pure []); [apply (pure_proj 0 [VPtr l; VInt (Z.of_nat len)] (VPtr l))
          |done|tc_solve|]. simpl. iApply wp_value. wp_bind (BinOp OffsetOp _ _).
        iApply (wp_px_expr _ _ len); [done|done|].
        wp_bind (Proj 1 _).
        eapply (tac_wp_pure []);
          [apply (pure_proj 1 [VPtr l; VInt (Z.of_nat len)] (VInt (Z.of_nat len)))
          |done|tc_solve|]. simpl. iApply wp_value.
        wp_bind (px_cnt px). iApply (wp_px_cnt _ _ len); [done|done|].
        eapply (tac_wp_pure [MkTupleCtx [MLitV (VPtr (l +ₗ (px_len px len * sz)%nat))] []]);
          [apply (pure_int_op ISub usize _ _ (Z.of_nat len - Z.of_nat (px_len px len))); done
          |done|tc_solve|]. simpl.
        rewrite int_wrap_id; [|rewrite /int_in_range /= in Hr |- *; lia].
        rewrite -Nat2Z.inj_sub //.
        eapply (tac_wp_pure []);
          [apply (pure_mk_tuple [VPtr (l +ₗ (px_len px len * sz)%nat); VInt (Z.of_nat (len - px_len px len))])
          |done|tc_solve|]. simpl. by iApply wp_value.
    - iApply IHa. iApply (pe_wp_mono with "[] H"). by iIntros (l pm) "H".
    - iApply IHa. iApply (pe_wp_mono with "[] H"). by iIntros (l pm) "H".
    - iApply IHa. iApply (pe_wp_mono with "[] H"). by iIntros (l pm) "H".
    - wp_bind (pe_addr q). iApply IHa. iApply (pe_wp_mono with "[] H").
      iIntros (l pm) "H". simpl.
      eapply (tac_wp_pure []); [apply (pure_mk_tuple [VPtr l; VInt (Z.of_nat n)])
        |done|tc_solve|]. simpl. by iApply wp_value.
    - iApply IHa. iApply (pe_wp_mono with "[] H"). by iIntros (l pm) "H".
    - iApply IHa. iApply (pe_wp_mono with "[] H"). by iIntros (l pm) "H".
  Qed.

  Lemma wp_pe_addr E p Φ : pe_wp false E p (λ l _, Φ #l) -∗ WP pe_addr p @ E {{ Φ }}.
  Proof. apply wp_pe. Qed.

  Lemma wp_pe_ptr E p Φ :
    pe_wp true E p (λ l pm, Φ (MLitV (ptr_value l pm))) -∗ WP pe_ptr p @ E {{ Φ }}.
  Proof. apply wp_pe. Qed.
End pe_wp.
