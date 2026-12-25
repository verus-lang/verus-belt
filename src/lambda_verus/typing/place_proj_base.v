(** * Deep projections: infrastructure ([design_docs/deep-projection-rules.md])

- Combinators for instructions ([typed_instr]): sequencing, [let], framing, and the type
  context inclusions before and after an instruction.
- The syntax of projections ([proj]: a field, a dereference, a runtime index, a constant
  index, a sub-array), the context of the index paths ([idx_tctx]) and its values ([idx_vals]).
- The elaboration of a projection sequence against a type ([proj_ctx]): the context [K'] of
  the projected place inside the type, the type of the projected place, and the value, the
  update and the bounds of the projection in list normal form ([!!!], [<[_ := _]>]; a
  sub-array by [pctx_get]/[pctx_set] of its context [Kss]). The correctness
  lemmas [proj_ctx_get], [proj_ctx_set] relate them to [pctx_get], [pctx_set] of [K']; [proj_ctx_vin] and [proj_ctx_fold] give the facts used by the shared
  views. *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export type ltype lpath vplace int slice_ty programs.
From lrust.typing Require Import type_context lft_contexts value_ctx own uniq_bor shr_bor minirust_ops uniq_util bytes_comb.
From lrust.lifetime Require Import lifetime_full.
Set Default Proof Using "Type".

Implicit Type (𝔄 𝔅 ℭ: syn_type) (𝔄l 𝔅l: syn_typel).

(** ** Combinators for instructions *)

Section typed_instr_comb.
  Context `{!typeG Σ}.

  Lemma typed_instr_seq {𝔄l 𝔅l ℭl} E L I (T1: tctx 𝔄l) (T2: tctx 𝔅l) (T3: val → tctx ℭl)
      e1 e2 tr1 tr2 :
    Closed [] e2 → typed_instr E L I T1 e1 (const T2) tr1 → typed_instr E L I T2 e2 T3 tr2 →
    typed_instr E L I T1 (e1;; e2) T3 (λ post, tr1 (tr2 post)).
  Proof.
    iIntros (? H1 H2 tid post mask iκs xl) "#LFT #LCNT #TIME #PROPH #UNIQ #E L I T Obs".
    wp_bind e1. iApply (wp_wand with "[L I T Obs]").
    { iApply (H1 with "LFT LCNT TIME PROPH UNIQ E L I T Obs"). }
    iIntros (v) "(%xl' & L & I & T & Obs)". wp_seq.
    iApply (H2 with "LFT LCNT TIME PROPH UNIQ E L I T Obs").
  Qed.

  Lemma typed_instr_let {𝔄l 𝔅l ℭl} E L I (T1: tctx 𝔄l) (T2: val → tctx 𝔅l)
      (T3: val → tctx ℭl) (x: binder) e1 e2 tr1 tr2 :
    Closed (x :b: []) e2 → typed_instr E L I T1 e1 T2 tr1 →
    (∀ v, typed_instr E L I (T2 v) (subst' x v e2) T3 tr2) →
    typed_instr E L I T1 (let: x := e1 in e2) T3 (λ post, tr1 (tr2 post)).
  Proof.
    iIntros (? H1 H2 tid post mask iκs xl) "#LFT #LCNT #TIME #PROPH #UNIQ #E L I T Obs".
    wp_bind e1. iApply (wp_wand with "[L I T Obs]").
    { iApply (H1 with "LFT LCNT TIME PROPH UNIQ E L I T Obs"). }
    iIntros (v) "(%xl' & L & I & T & Obs)". wp_let.
    iApply (H2 with "LFT LCNT TIME PROPH UNIQ E L I T Obs").
  Qed.

  (** A context [Tf] that the instruction does not use is kept. *)
  Lemma typed_instr_frame {𝔄l 𝔅l ℭl} E L I (T: tctx 𝔄l) (T': val → tctx 𝔅l) (Tf: tctx ℭl)
      e tr :
    typed_instr E L I T e T' tr →
    typed_instr E L I (T h++ Tf) e (λ v, T' v h++ Tf) (trans_upper tr).
  Proof.
    iIntros (H tid post mask iκs xl) "#LFT #LCNT #TIME #PROPH #UNIQ #E L I T Obs".
    move: (papp_ex xl)=> [al [cl ->]]. iDestruct "T" as "[T Tf]".
    iApply (wp_wand with "[L I T Obs]").
    { iApply (H with "LFT LCNT TIME PROPH UNIQ E L I T").
      iApply proph_obs_eq; [|done]=> ?. by rewrite /trans_upper papp_sepl papp_sepr. }
    iIntros (v) "(%bl & L & I & T & Obs)". iExists (bl -++ cl). iFrame "L I T Tf Obs".
  Qed.

  (** A type context inclusion before an instruction, and after it. *)
  Lemma typed_instr_incl_l {𝔄l 𝔅l ℭl} E L I (T0: tctx 𝔄l) (T1: tctx 𝔅l) (T2: val → tctx ℭl)
      e tr0 tr :
    tctx_incl E L T0 T1 tr0 → typed_instr E L I T1 e T2 tr →
    typed_instr E L I T0 e T2 (λ post, tr0 (tr post)).
  Proof.
    iIntros ([_ In] H tid post mask iκs xl) "#LFT #LCNT #TIME #PROPH #UNIQ #E L I T Obs".
    iMod (llctx_interp_make_guarded with "L") as (γ) "[H1 [H2 [#Gd #Back]]]"; [solve_ndisj|].
    iMod (In with "LFT LCNT PROPH UNIQ E Gd H1 T Obs") as (xl') "(H1 & T & Obs)".
    iMod (fupd_mask_mono with "(Back H1 H2)") as "L"; [solve_ndisj|].
    iApply (H with "LFT LCNT TIME PROPH UNIQ E L I T Obs").
  Qed.

  Lemma typed_instr_incl_r {𝔄l 𝔅l ℭl} E L I (T0: tctx 𝔄l) (T1: val → tctx 𝔅l) (T2: val → tctx ℭl)
      e tr tr1 :
    typed_instr E L I T0 e T1 tr → (∀ v, tctx_incl E L (T1 v) (T2 v) tr1) →
    typed_instr E L I T0 e T2 (λ post, tr (tr1 post)).
  Proof.
    iIntros (H In tid post mask iκs xl) "#LFT #LCNT #TIME #PROPH #UNIQ #E L I T Obs".
    iApply wp_fupd. iApply (wp_wand with "[L I T Obs]").
    { iApply (H with "LFT LCNT TIME PROPH UNIQ E L I T Obs"). }
    iIntros (v) "(%xl' & L & I & T & Obs)". destruct (In v) as [_ In'].
    iMod (llctx_interp_make_guarded with "L") as (γ) "[H1 [H2 [#Gd #Back]]]"; [solve_ndisj|].
    iMod (In' with "LFT LCNT PROPH UNIQ E Gd H1 T Obs") as (xl'') "(H1 & T & Obs)".
    iMod (fupd_mask_mono with "(Back H1 H2)") as "L"; [solve_ndisj|].
    iModIntro. iExists xl''. iFrame.
  Qed.

  Lemma typed_instr_tr_eq {𝔄l 𝔅l} E L I (T: tctx 𝔄l) e (T': val → tctx 𝔅l) tr tr' :
    typed_instr E L I T e T' tr → (∀ post xl mask π, tr' post xl mask π → tr post xl mask π) →
    typed_instr E L I T e T' tr'.
  Proof.
    iIntros (Hty Himp tid post mask iκs xl) "LFT LCNT TIME PROPH UNIQ E L I T Obs".
    iApply (Hty with "LFT LCNT TIME PROPH UNIQ E L I T"). iApply (proph_obs_impl with "Obs").
    intros π. apply Himp.
  Qed.

  (** The path of the first context element evaluates, so it is closed. *)
  Lemma typed_instr_path_closed {𝔄 𝔄l 𝔅l} E L I p (Φ: ~~𝔄 → thread_id → val → iProp Σ)
      (T: tctx 𝔄l) e (T': val → tctx 𝔅l) tr :
    (Closed [] p → typed_instr E L I (TCtx_sem 𝔄 p Φ +:: T) e T' tr) →
    typed_instr E L I (TCtx_sem 𝔄 p Φ +:: T) e T' tr.
  Proof.
    iIntros (H tid post mask iκs [x xl]) "LFT LCNT TIME PROPH UNIQ E L I [Hp T] Obs".
    iDestruct "Hp" as (v Hv) "Hp".
    iApply (H (eval_path_closed _ _ Hv) with "LFT LCNT TIME PROPH UNIQ E L I [Hp T] Obs").
    iFrame "T". iExists v. by iFrame.
  Qed.
End typed_instr_comb.

(** ** Projections *)

(** A projection of a place (as MiniRust's [PlaceExpr] projections, without [Downcast]): a
    field of a struct, the dereference of an owned pointer, a unique borrow or a shared
    reference (chosen by the type), the element at the value of a path [pi ◁ᵥ int_ty usize]
    of an array or a slice, the element at a constant index, the sub-array of the elements
    [from, to) of an array (or [from, n - to) at [from_end], MIR's [Subslice]). *)
Inductive proj := PjField (i: nat) | PjDeref | PjIndex (pi: path) | PjConstIndex (k: nat)
  | PjSubslice (from to: nat) (from_end: bool).

(** The length of the sub-array of [PjSubslice from to fe] of an array of length [n]. *)
Definition sub_len (n from to: nat) (fe: bool) : nat := if fe then n - from - to else to - from.

(** The witness of the array of a sub-array context: the inhabitant at every element. *)
Definition sub_wit {𝔄} `{!Inhabited (~~𝔄)} (k: nat) : ~~(arrayₛ k 𝔄) :=
  preplicate (F:=~~) k inhabitant.

(** The paths of the runtime indices, in order. *)
Fixpoint proj_paths (pjs: list proj) : list path :=
  match pjs with
  | [] => []
  | PjIndex pi :: pjs => pi :: proj_paths pjs
  | _ :: pjs => proj_paths pjs
  end.

(** The values of the index paths (as [Z.to_nat] of their models). *)
Fixpoint idx_vals {n} : plist (~~) (replicate n (intₛ usize)) → list nat :=
  match n with
  | O => λ _, []
  | S n => λ zs, Z.to_nat (phd zs) :: idx_vals (ptl zs)
  end.

(** The models of the index paths, given back by the joins: [Z.of_nat (px_len …)]. *)
Fixpoint idx_models (pis: list path) : plist (~~) (replicate (length pis) (intₛ usize)) :=
  match pis with
  | [] => -[]
  | pi :: pis => Z.of_nat (px_len (VariableLength pi) 0) -:: idx_models pis
  end.

(** The models are in the range of [usize] (non-negative). *)
Fixpoint idx_nonneg {n} : plist (~~) (replicate n (intₛ usize)) → Prop :=
  match n with
  | O => λ _, True
  | S n => λ zs, (0 ≤ phd zs)%Z ∧ idx_nonneg (ptl zs)
  end.

(** The index paths have the given values. *)
Definition proj_idx_ok (pis: list path) (ks: list nat) : Prop :=
  Forall2 (λ pi k, px_len (VariableLength pi) 0 = k) pis ks.

Section idx_tctx.
  Context `{!typeG Σ}.

  Fixpoint idx_tctx (pis: list path) : tctx (replicate (length pis) (intₛ usize)) :=
    match pis with
    | [] => +[]
    | pi :: pis => pi ◁ᵥ int_ty usize +:: idx_tctx pis
    end.

  (** Their values are those of the paths, and in the range of [usize]. *)
  Lemma idx_tctx_ok tid (pis: list path) zs :
    tctx_interp tid (idx_tctx pis) zs -∗ ⌜proj_idx_ok pis (idx_vals zs) ∧ idx_nonneg zs⌝.
  Proof.
    induction pis as [|pi pis IH]; simpl; [iIntros; iPureIntro; split; [constructor|done]|].
    destruct zs as [z zs]. iIntros "[Ti T]".
    iDestruct (tctx_val_elim with "Ti") as (v Hp w d [-> Hw]) "_".
    apply int_ty_val_inv in Hw as [-> Hr].
    iDestruct (IH with "T") as %[??]. iPureIntro. split; [constructor; [|done]|].
    - by rewrite /px_len Hp.
    - split; [|done]. simpl. move: Hr. rewrite /int_in_range /=. lia.
  Qed.

  (** The paths of the index elements evaluate, so they are closed. *)
  Lemma idx_tctx_closed tid (pis: list path) zs :
    tctx_interp tid (idx_tctx pis) zs -∗
    ⌜Forall (λ pi, Closed [] pi) pis⌝ ∗ tctx_interp tid (idx_tctx pis) zs.
  Proof.
    induction pis as [|pi pis IH]; simpl; [iIntros "$"; iPureIntro; constructor|].
    destruct zs as [z zs]. iIntros "[Ti T]".
    iDestruct (IH with "T") as (Hc) "$".
    rewrite /tctx_elt_interp. iDestruct "Ti" as (v Hp) "Ti".
    iSplit; [iPureIntro; constructor; [by eapply eval_path_closed|done]|].
    iExists v. by iFrame.
  Qed.

  (** The same for any first element. *)
  Lemma typed_instr_idx_closed {𝔄 𝔅l} E L I (t: tctx_elt 𝔄) pis e (T': val → tctx 𝔅l) tr :
    (Forall (λ pi, Closed [] pi) pis → typed_instr E L I (t +:: idx_tctx pis) e T' tr) →
    typed_instr E L I (t +:: idx_tctx pis) e T' tr.
  Proof.
    iIntros (H tid post mask iκs [x xl]) "LFT LCNT TIME PROPH UNIQ E L I [Ht T] Obs".
    iDestruct (idx_tctx_closed with "T") as (Hc) "T".
    iApply (H Hc with "LFT LCNT TIME PROPH UNIQ E L I [Ht T] Obs"). iFrame "T". iExact "Ht".
  Qed.

  (** The facts of a place [p ◁ₗ lt] with index elements: [p] and the paths of the index
      elements are closed, and [lt] is well-formed. *)
  Lemma typed_instr_vplace_closed {𝔄 𝔅l} E L I p (lt: lty 𝔄) pis e (T': val → tctx 𝔅l) tr :
    (Closed [] p → lty_wf lt → Forall (λ pi, Closed [] pi) pis →
      typed_instr E L I (p ◁ₗ lt +:: idx_tctx pis) e T' tr) →
    typed_instr E L I (p ◁ₗ lt +:: idx_tctx pis) e T' tr.
  Proof.
    iIntros (H tid post mask iκs [x xl]) "LFT LCNT TIME PROPH UNIQ E L I [Hp T] Obs".
    iDestruct "Hp" as (v Hv) "Hp". iDestruct (vplace_own_unfold with "Hp") as "[%Hwf Hp]".
    iDestruct (idx_tctx_closed with "T") as (Hc) "T".
    iApply (H (eval_path_closed _ _ Hv) Hwf Hc with "LFT LCNT TIME PROPH UNIQ E L I [Hp T] Obs").
    iFrame "T". iExists v. iSplit; [done|]. iApply vplace_own_unfold. by iFrame.
  Qed.
End idx_tctx.

(** The lengths of the paths of the goal at the list length [0] ([px_len_var]). *)
Ltac px_len_var0 :=
  repeat match goal with
  | |- context [px_len (VariableLength ?p) ?n] =>
      tryif constr_eq n 0 then fail else rewrite (px_len_var p n 0)
  end.

Lemma proj_idx_ok_cons pi pis ks :
  proj_idx_ok (pi :: pis) ks → px_len (VariableLength pi) 0 = hd 0 ks ∧ proj_idx_ok pis (tail ks).
Proof. inversion 1; subst. by split. Qed.

Lemma idx_models_eq pis zs :
  proj_idx_ok pis (idx_vals zs) → idx_nonneg zs → idx_models pis = zs.
Proof.
  induction pis as [|pi pis IH]; [by destruct zs|]. destruct zs as [z zs].
  intros Hok [Hz Hzs]. inversion Hok as [|?? k ks Hk Hok']; subst. simpl in *.
  rewrite Hk Z2Nat.id // (IH zs) //.
Qed.

(** ** List normal forms *)

Lemma hd_take1_drop {A} (w: A) (xs: list A) k `{!Inhabited A} :
  k < length xs → hd w (take 1 (drop k xs)) = xs !!! k.
Proof.
  intros Hk. destruct (lookup_lt_is_Some_2 xs k Hk) as [x Hx].
  rewrite (drop_S xs x k Hx) (list_lookup_total_correct xs k x Hx). done.
Qed.

Lemma set_take1_drop {A} (xs: list A) k (y: A) :
  k < length xs →
  take k xs ++ (y :: tail (take 1 (drop k xs))) ++ drop 1 (drop k xs) = <[k := y]> xs.
Proof.
  intros Hk. destruct (lookup_lt_is_Some_2 xs k Hk) as [x Hx].
  rewrite (drop_S xs x k Hx) /= drop_0 insert_take_drop //.
Qed.

(** ** The elaboration of a projection sequence *)

(** The context of the element at the index [px] of a slice: the right part of the split at
    [px], whose left part of length 1 is the element. *)
Notation Kidx ty px w K :=
  (PConcatR (SliceLty ty) (PConcatL (PElem w K) (SliceLty ty) (ConstLength 1)) px).

(** The context of the sub-array of [k] elements from [from] of a slice: the left part of
    length [k] of the right part of the split at [from], seen as an array. *)
Notation Ksub ty from k w K :=
  (PConcatR (SliceLty ty) (PConcatL (PAsArray k ty w K) (SliceLty ty) (ConstLength k))
    (ConstLength from)).

(** The context of the sub-array of [k] elements from [from] of an array of length [n]: the
    array as the slice place of its elements, split at [from] and at [from + k], the part of
    [k] elements seen as an array. *)
Notation Kss n ty from k := (PAsSlice n ty (Ksub ty from k (sub_wit k) PHole)).

Section proj_ctx.
  Context `{!typeG Σ}.

  (** A field of a struct whose fields are sized but the unsized tail is sized or the tail. *)
  Lemma struct_field_sized_or_tail (u: bool) {𝔄lb 𝔄la: syn_typel} {𝔄: syn_type} :
    Forall Sized (if u then removelast (𝔄lb ++ 𝔄 :: 𝔄la) else 𝔄lb ++ 𝔄 :: 𝔄la) →
    syn_sized 𝔄 = true ∨ (u = true ∧ 𝔄la = []).
  Proof.
    intros Hz. destruct u; [destruct 𝔄la as [|𝔄' 𝔄la]; [by right|]|]; left; apply Is_true_true_1.
    - rewrite removelast_app // /= Forall_app Forall_cons in Hz. by destruct Hz as (_ & ? & _).
    - rewrite Forall_app Forall_cons in Hz. by destruct Hz as (_ & ? & _).
  Qed.
  Local Arguments px_len : simpl never.

  (** [proj_ctx pjs T K' ty g s o]: the projections [pjs] of a place of type [T] reach the
      hole of [K'] (a context inside [T], with folded siblings), of type [ty]. As functions
      of the values [ks] of the runtime indices (in the order of [proj_paths pjs]), [g ks x]
      is the value of the hole in a place of value [x], [s ks x y] the value after the hole
      is set to [y], and [o ks x] the bounds of the indices; they are in list normal form
      (a sub-array through [Kss]; [proj_ctx_get], [proj_ctx_set]). A relation, not a function: whether a [type] is a
      struct cannot be decided. *)
  Inductive proj_ctx : list proj → ∀ {𝔄}, type 𝔄 → ∀ {𝔅}, pctx 𝔅 𝔄 → type 𝔅 →
      (list nat → ~~𝔄 → ~~𝔅) → (list nat → ~~𝔄 → ~~𝔅 → ~~𝔄) → (list nat → ~~𝔄 → Prop) → Prop :=
  | pj_nil {𝔄} (ty: type 𝔄) :
      proj_ctx [] ty PHole ty (λ _ x, x) (λ _ _ y, y) (λ _ _, True)
  (* A field of a struct, or of a struct with an unsized tail ([u = true]; its last field is
     the tail). The fields are sized but the unsized tail. *)
  | pj_field {𝔄lb 𝔄 𝔄la 𝔅} L (u: bool) (tyb: typel 𝔄lb) (ty: type 𝔄) (tya: typel 𝔄la) pjs
      (K: pctx 𝔅 𝔄) tyh g s o :
      proj_ctx pjs ty K tyh g s o →
      Forall Sized (if u then removelast (𝔄lb ++ 𝔄 :: 𝔄la) else 𝔄lb ++ 𝔄 :: 𝔄la) →
      let Kf := GPField L u (hmap (λ _, OfTy) tyb) PHole (hmap (λ _, OfTy) tya) in
      proj_ctx (PjField (length 𝔄lb) :: pjs) (gstruct_ty L u (tyb h++ ty +:: tya))
        (GPField L u (hmap (λ _, OfTy) tyb) K (hmap (λ _, OfTy) tya)) tyh
        (λ ks x, g ks (pctx_get Kf x)) (λ ks x y, pctx_set Kf x (s ks (pctx_get Kf x) y))
        (λ ks x, o ks (pctx_get Kf x))
  | pj_own {𝔄 𝔅} `{!Sized 𝔄} n (ty: type 𝔄) pjs (K: pctx 𝔅 𝔄) tyh g s o :
      proj_ctx pjs ty K tyh g s o →
      proj_ctx (PjDeref :: pjs) (own_ty n ty) (POwn n K) tyh
        (λ ks x, g ks x.2) (λ ks x y, (x.1, s ks x.2 y)) (λ ks x, o ks x.2)
  | pj_uniq {𝔄 𝔅} κ (ty: type 𝔄) pjs (K: pctx 𝔅 𝔄) tyh g s o :
      proj_ctx pjs ty K tyh g s o →
      proj_ctx (PjDeref :: pjs) (&uniq{κ} ty)%T (PUniq κ K) tyh
        (λ ks x, g ks (uniq_bor_current x))
        (λ ks x y, uniq_bor_set_current x (s ks (uniq_bor_current x) y))
        (λ ks x, o ks (uniq_bor_current x))
  | pj_shr {𝔄 𝔅} κ (ty: type 𝔄) pjs (K: pctx 𝔅 𝔄) tyh g s o :
      proj_ctx pjs ty K tyh g s o →
      proj_ctx (PjDeref :: pjs) (&shr{κ} ty)%T (PShr κ K) tyh
        (λ ks x, g ks x.2) (λ ks x y, (x.1, s ks x.2 y)) (λ ks x, o ks x.2)
  | pj_index_array {𝔄 𝔅} `{!Sized 𝔄} `{!Inhabited (~~𝔄)} n `{!ArrayLen n} (ty: type 𝔄) pi pjs (K: pctx 𝔅 𝔄) tyh g s o :
      proj_ctx pjs ty K tyh g s o →
      proj_ctx (PjIndex pi :: pjs) (array_ty n ty)
        (PAsSlice n ty (Kidx ty (VariableLength pi) inhabitant K)) tyh
        (λ ks x, g (tail ks) (array_to_list x !!! hd 0 ks))
        (λ ks x y, parray_set n x
          (<[hd 0 ks := s (tail ks) (array_to_list x !!! hd 0 ks) y]> (array_to_list x)))
        (λ ks x, hd 0 ks < n ∧ o (tail ks) (array_to_list x !!! hd 0 ks))
  | pj_index_slice {𝔄 𝔅} `{!Sized 𝔄} `{!Inhabited (~~𝔄)} (ty: type 𝔄) pi pjs (K: pctx 𝔅 𝔄) tyh g s o :
      proj_ctx pjs ty K tyh g s o →
      proj_ctx (PjIndex pi :: pjs) (slice_ty ty)
        (Kidx ty (VariableLength pi) inhabitant K) tyh
        (λ ks xs, g (tail ks) (xs !!! hd 0 ks))
        (λ ks xs y, <[hd 0 ks := s (tail ks) (xs !!! hd 0 ks) y]> xs)
        (λ ks xs, hd 0 ks < length xs ∧ o (tail ks) (xs !!! hd 0 ks))
  | pj_cindex_array {𝔄 𝔅} `{!Sized 𝔄} `{!Inhabited (~~𝔄)} n `{!ArrayLen n} (ty: type 𝔄) k pjs (K: pctx 𝔅 𝔄) tyh g s o :
      proj_ctx pjs ty K tyh g s o →
      proj_ctx (PjConstIndex k :: pjs) (array_ty n ty)
        (PAsSlice n ty (Kidx ty (ConstLength k) inhabitant K)) tyh
        (λ ks x, g ks (array_to_list x !!! k))
        (λ ks x y, parray_set n x (<[k := s ks (array_to_list x !!! k) y]> (array_to_list x)))
        (λ ks x, k < n ∧ o ks (array_to_list x !!! k))
  | pj_cindex_slice {𝔄 𝔅} `{!Sized 𝔄} `{!Inhabited (~~𝔄)} (ty: type 𝔄) k pjs (K: pctx 𝔅 𝔄) tyh g s o :
      proj_ctx pjs ty K tyh g s o →
      proj_ctx (PjConstIndex k :: pjs) (slice_ty ty) (Kidx ty (ConstLength k) inhabitant K) tyh
        (λ ks xs, g ks (xs !!! k)) (λ ks xs y, <[k := s ks (xs !!! k) y]> xs)
        (λ ks xs, k < length xs ∧ o ks (xs !!! k))
  (* The sub-array of the [k = sub_len n from to fe] elements from [from] of an array
     ([Kss]), nonempty (its shared view is made from those of its elements). Its value and
     update are those of [Kss]. *)
  | pj_subslice_array {𝔄 𝔅} `{!Sized 𝔄} `{!Inhabited (~~𝔄)} n `{!ArrayLen n} (ty: type 𝔄)
      from to fe k `{!ArrayLen k} pjs (K: pctx 𝔅 (arrayₛ k 𝔄)) tyh g s o :
      sub_len n from to fe = k → 0 < k →
      proj_ctx pjs (array_ty k ty) K tyh g s o →
      proj_ctx (PjSubslice from to fe :: pjs) (array_ty n ty)
        (PAsSlice n ty (Ksub ty from k (sub_wit k) K)) tyh
        (λ ks x, g ks (pctx_get (Kss n ty from k) x))
        (λ ks x y, pctx_set (Kss n ty from k) x (s ks (pctx_get (Kss n ty from k) x) y))
        (λ ks x, from + k ≤ n ∧ o ks (pctx_get (Kss n ty from k) x))
  (* The rest of a slice after its first [from] elements ([PjSubslice from 0 true]): the right
     part of the split of the slice at [from]. *)
  | pj_subslice_slice {𝔄 𝔅} `{!Sized 𝔄} (ty: type 𝔄) from pjs (K: pctx 𝔅 (sliceₛ 𝔄)) tyh g s o :
      proj_ctx pjs (slice_ty ty) K tyh g s o →
      proj_ctx (PjSubslice from 0 true :: pjs) (slice_ty ty)
        (PConcatR (SliceLty ty) K (ConstLength from)) tyh
        (λ ks xs, g ks (drop from xs)) (λ ks xs y, take from xs ++ s ks (drop from xs) y)
        (λ ks xs, from ≤ length xs ∧ o ks (drop from xs))
  (* The element [k] from the end of a slice ([PjConstIndex k] elaborated from the end, as
     rustc's [ConstantIndex] with [from_end]): the element after the split at [EndLength k]. *)
  | pj_cindex_slice_end {𝔄 𝔅} `{!Sized 𝔄} `{!Inhabited (~~𝔄)} (ty: type 𝔄) k pjs (K: pctx 𝔅 𝔄)
      tyh g s o :
      0 < k →
      proj_ctx pjs ty K tyh g s o →
      proj_ctx (PjConstIndex k :: pjs) (slice_ty ty) (Kidx ty (EndLength k) inhabitant K) tyh
        (λ ks xs, g ks (xs !!! (length xs - k)))
        (λ ks xs y, <[length xs - k := s ks (xs !!! (length xs - k)) y]> xs)
        (λ ks xs, k ≤ length xs ∧ o ks (xs !!! (length xs - k)))
  (* A slice without its first [from] and its last [to] elements ([PjSubslice from to true],
     [0 < to]): the left part, before the split at [EndLength to], of the right part of the
     split of the slice at [from]. *)
  | pj_subslice_slice_end {𝔄 𝔅} `{!Sized 𝔄} (ty: type 𝔄) from to pjs (K: pctx 𝔅 (sliceₛ 𝔄))
      tyh g s o :
      0 < to →
      proj_ctx pjs (slice_ty ty) K tyh g s o →
      proj_ctx (PjSubslice from to true :: pjs) (slice_ty ty)
        (PConcatR (SliceLty ty) (PConcatL K (SliceLty ty) (EndLength to)) (ConstLength from)) tyh
        (λ ks xs, g ks (take (length xs - from - to) (drop from xs)))
        (λ ks xs y, take from xs ++ s ks (take (length xs - from - to) (drop from xs)) y ++
          drop (length xs - to) xs)
        (λ ks xs, from + to ≤ length xs ∧ o ks (take (length xs - from - to) (drop from xs))).

  (** The normal forms are correct. *)
  Lemma proj_ctx_get {𝔄 𝔅} pjs (T: type 𝔄) (K: pctx 𝔅 𝔄) ty g s o :
    proj_ctx pjs T K ty g s o → ∀ ks x, proj_idx_ok (proj_paths pjs) ks → o ks x →
    pctx_get K x = g ks x.
  Proof.
    induction 1 as [| | | | |??????????????? IH|????????????? IH|??????????????? IH|
      ????????????? IH|?????????????????? Hsl Hk0 Hc IH|??????????? Hc IH|
      ???????????? Hk Hc IH|???????????? Hto Hc IH]; intros ks x Hks Ho; simpl in *;
      try by eauto.
    - destruct (proj_idx_ok_cons _ _ _ Hks) as [Hk Hks']. destruct Ho as [Hn Ho].
      rewrite (px_len_var _ _ 0) Hk hd_take1_drop; [by apply IH|by rewrite length_array_to_list].
    - destruct (proj_idx_ok_cons _ _ _ Hks) as [Hk Hks']. destruct Ho as [Hn Ho].
      rewrite (px_len_var _ _ 0) Hk hd_take1_drop; [by apply IH|done].
    - destruct Ho as [Hn Ho]. rewrite hd_take1_drop; [by apply IH|by rewrite length_array_to_list].
    - destruct Ho as [Hn Ho]. rewrite hd_take1_drop; [by apply IH|done].
    - destruct Ho as [Hn Ho]. by apply IH.
    - destruct Ho as [Hn Ho]. by apply IH.
    - destruct Ho as [Hn Ho]. rewrite px_len_end // (hd_take1_drop inhabitant); [by apply IH|len_unify; lia].
    - destruct Ho as [Hn Ho]. have Hf : ∀ n, px_len (ConstLength from) n = from by done.
      rewrite !Hf length_drop px_len_end; [by apply IH|len_unify; lia].
  Qed.

  Lemma proj_ctx_set {𝔄 𝔅} pjs (T: type 𝔄) (K: pctx 𝔅 𝔄) ty g s o :
    proj_ctx pjs T K ty g s o → ∀ ks x y, proj_idx_ok (proj_paths pjs) ks → o ks x →
    pctx_set K x y = s ks x y.
  Proof.
    induction 1 as [| | | | |??????????????? IH|????????????? IH|??????????????? IH|
      ????????????? IH|?????????????????? Hsl Hk0 Hc IH|??????????? Hc IH|
      ???????????? Hk Hc IH|???????????? Hto Hc IH]; intros ks x y Hks Ho; simpl in *;
      try done; try (by rewrite (IHproj_ctx ks)).
    - destruct (proj_idx_ok_cons _ _ _ Hks) as [Hk Hks']. destruct Ho as [Hn Ho].
      have Hl: hd 0 ks < length (array_to_list x) by rewrite length_array_to_list.
      rewrite (px_len_var _ _ 0) Hk (hd_take1_drop inhabitant) // (IH (tail ks)) // set_take1_drop //.
    - destruct (proj_idx_ok_cons _ _ _ Hks) as [Hk Hks']. destruct Ho as [Hn Ho].
      rewrite (px_len_var _ _ 0) Hk (hd_take1_drop inhabitant) // (IH (tail ks)) // set_take1_drop //.
    - destruct Ho as [Hn Ho].
      have Hl: k < length (array_to_list x) by rewrite length_array_to_list.
      rewrite (hd_take1_drop inhabitant) // (IH ks) // set_take1_drop //.
    - destruct Ho as [Hn Ho].
      rewrite (hd_take1_drop inhabitant) // (IH ks) // set_take1_drop //.
    - destruct Ho as [Hn Ho]. rewrite (IH ks) //.
    - destruct Ho as [Hn Ho]. rewrite (IH ks) //.
    - destruct Ho as [Hn Ho]. rewrite px_len_end // (hd_take1_drop inhabitant); [|len_unify; lia].
      rewrite (IH ks) //. apply set_take1_drop. len_unify; lia.
    - destruct Ho as [Hn Ho]. have Hf : ∀ n, px_len (ConstLength from) n = from by done.
      rewrite !Hf length_drop px_len_end; [|len_unify; lia]. rewrite (IH ks) // drop_drop.
      do 3 f_equal. len_unify; lia.
  Qed.
  (** The paths of the splits of the context of a projection are the paths of its index
      projections. *)
  Lemma proj_ctx_pclosed pjs {𝔄} (ty: type 𝔄) {𝔅} (K: pctx 𝔅 𝔄) tyh g s o :
    proj_ctx pjs ty K tyh g s o → Forall (λ pi, Closed [] pi) (proj_paths pjs) → pctx_pclosed K.
  Proof.
    induction 1; cbn [proj_paths pctx_pclosed px_closed]; rewrite ?Forall_cons ?pctx_pclosed_app;
      cbn [pctx_pclosed px_closed]; naive_solver.
  Qed.
End proj_ctx.
