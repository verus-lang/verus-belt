(** * The node of an unfolded union of leaves at a backend

  The node of an unfolded union whose valid fields are leaves ([UnionLty UL tyl (uofty os)])
  and the leaf of its folded type [union_ty UL (uftys tyl os)], at a backend [bk]
  ([union_cnode]), at the same byte tree:
  - [union_uofty_unfold_b]: the unfold allocates the storage of the node ([bk_alloc]),
    deposits the bytes of the leaf at count 0 and issues the tokens of the valid fields
    ([bkslots_issue_all]); the frozen bytes of the leaf are split into those of its valid
    entries ([bytes_frz_g_union_split_all]). The valid fields that may embed cells must be
    apart from the other valid fields ([uapart], recorded by the node).
  - [union_uofty_fold_b]: the fold retires the tokens of the fields and withdraws the bytes of
    the storage; the frozen bytes of the entries are joined
    ([bytes_frz_g_union_fold_all]).
  - [union_uofty_drop_b]: a cell-free valid field is invalidated: its tokens are retired and
    its ghost ownership is leaked. *)

From stdpp Require Import finite.
From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type ltype lpath union bytes_backend bytes_exact.
From lrust.typing Require Import bytes_layout pctx_tree lty_forget place_res_view place_res_ops place_share_comp.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅: syn_type.

(** ** Issuing and retiring the tokens of several ranges *)

Section bkslots_all.
  Context `{!typeG Σ}.

  (** The number of the ranges [js] (those that satisfy [P]) that contain [i]. *)
  Definition rcount {A} (P: A → Prop) `{!∀ j, Decision (P j)} (o n: A → nat) (js: list A)
      (i: nat) : nat :=
    length (filter (λ j, P j ∧ o j ≤ i < o j + n j)%nat js).

  Lemma rcount_cons {A} (P: A → Prop) `{!∀ j, Decision (P j)} o n j js i :
    rcount P o n (j :: js) i =
      ((if decide (P j ∧ o j ≤ i < o j + n j)%nat then 1 else 0) + rcount P o n js i)%nat.
  Proof. rewrite /rcount filter_cons. by case_decide. Qed.

  Lemma bkslots_issue_all {A} γ bk l fbs (c: nat → nat) (js: list A) (P: A → Prop)
      `{!∀ j, Decision (P j)} (o n: A → nat) :
    (∀ j, j ∈ js → P j → (o j + n j ≤ length fbs)%nat) →
    bkslots γ l fbs (λ i, Some (c i)) ⊣⊢
      bkslots γ l fbs (λ i, Some (c i + rcount P o n js i)%nat) ∗
      [∗ list] j ∈ js, if decide (P j) then bkfbytes (γ :: bk) (l +ₗ o j) (list_slice (o j) (n j) fbs)
        else emp.
  Proof.
    induction js as [|j js IH] in c |- *; intros Hjs.
    - rewrite big_sepL_nil right_id. apply bkslots_ext=> i _. rewrite /rcount /=. f_equal. lia.
    - rewrite big_sepL_cons.
      set c' := (λ i, c i + (if decide (P j ∧ o j ≤ i < o j + n j)%nat then 1 else 0))%nat.
      have Hc : bkslots γ l fbs (λ i, Some (c i + rcount P o n (j :: js) i)%nat) ⊣⊢
          bkslots γ l fbs (λ i, Some (c' i + rcount P o n js i)%nat).
      { apply bkslots_ext=> i _. rewrite rcount_cons /c'. f_equal. lia. }
      rewrite Hc. destruct (decide (P j)) as [Hp|Hp].
      + rewrite (bkslots_issue γ bk l fbs _ (o j) (n j)); [|by apply Hjs; [left|]|by intros; eexists].
        rewrite (bkslots_ext γ l fbs _ (λ i, Some (c' i))); last first.
        { intros i _. rewrite /c' /bytes_backend.in_range.
          case_bool_decide as H1; destruct (decide (P j ∧ o j ≤ i < o j + n j)%nat) as [H2|H2];
            simpl.
          all: first [f_equal; lia|exfalso; naive_solver]. }
        rewrite (IH c'); [|intros j' ??; apply Hjs; [by right|done]].
        iSplit; [iIntros "[[$ $] $]"|iIntros "[$ [$ $]]"].
      + rewrite (bkslots_ext γ l fbs (λ i, Some (c i)) (λ i, Some (c' i))); last first.
        { intros i _. rewrite /c'. case_decide; [naive_solver|]. f_equal. lia. }
        rewrite (IH c'); [|intros j' ??; apply Hjs; [by right|done]].
        rewrite left_id. done.
  Qed.

  (** The tokens of several ranges agree with the stored bytes. *)
  Lemma bkslots_agree_all {A} γ bk l fbs f (js: list A) (P: A → Prop) `{!∀ j, Decision (P j)}
      (o n: A → nat) (fbsf: A → list fbyte) :
    (∀ j, j ∈ js → P j → (o j + n j ≤ length fbs)%nat ∧ length (fbsf j) = n j) →
    bkslots γ l fbs f -∗
    ([∗ list] j ∈ js, if decide (P j) then bkfbytes (γ :: bk) (l +ₗ o j) (fbsf j) else emp) -∗
    ⌜∀ j, j ∈ js → P j → fbsf j = list_slice (o j) (n j) fbs⌝.
  Proof.
    induction js as [|j js IH]; iIntros (Hjs) "S Ts".
    { iPureIntro. intros ? []%elem_of_nil. }
    rewrite big_sepL_cons. iDestruct "Ts" as "[T Ts]".
    iDestruct (IH with "S Ts") as %H2; [intros j' ??; apply Hjs; [by right|done]|].
    destruct (decide (P j)) as [Hp|Hp]; last first.
    { iPureIntro. intros j' [->|Hj']%elem_of_cons ?; [done|by apply H2]. }
    destruct (Hjs j (elem_of_list_here _ _) Hp) as [Hle Hl].
    iDestruct (bkslots_agree with "S T") as %H1; [lia|].
    iPureIntro. intros j' [->|Hj']%elem_of_cons Hp'; [|by apply H2].
    apply list_eq=> i. rewrite /list_slice.
    destruct (decide (i < n j)%nat) as [Hi|Hi]; last first.
    { rewrite !lookup_ge_None_2 // ?length_take; lia. }
    destruct (lookup_lt_is_Some_2 (fbsf j) i) as [fb Hfb]; [lia|].
    rewrite Hfb lookup_take // lookup_drop. symmetry. by apply (H1 i fb).
  Qed.
End bkslots_all.

(** ** The frozen bytes of a union and of its valid entries *)

Lemma NoDup_omap_inj {A B} (f: A → option B) (l: list A) :
  NoDup l → (∀ x y b, f x = Some b → f y = Some b → x = y) → NoDup (omap f l).
Proof.
  induction 1 as [|x l Hx Hl IH]; intros Hinj; [constructor|].
  change (omap f (x :: l)) with (match f x with Some b => b :: omap f l | None => omap f l end).
  destruct (f x) as [b|] eqn:Hfx; [|by apply IH]. constructor; [|by apply IH].
  intros (y & Hy & Hfy)%elem_of_list_omap. apply Hx. by rewrite (Hinj x y b).
Qed.

Section union_split.
  Context `{!typeG Σ}.

  (** The frozen bytes of a union (without their plain bytes): the chunks are those of the
      bytes, the bytes outside the valid fields are plain, and the frozen bytes of each valid
      entry at its field (its cells, [gcells_union]). *)
  Lemma bytes_frz_g_union_split_all {UL 𝔄l} (ty: type (unionₛ UL 𝔄l)) (tyl: typel 𝔄l) x l fbs :
    bytes_frz_g ty l x fbs ⊢
      ⌜x.1 = union_fchunks UL 𝔄l fbs ∧ length fbs = union_size UL 𝔄l ∧
        thin_ptr_aligned l (syn_align (unionₛ UL 𝔄l)) ∧
        ∀ k fb, fbs !! k = Some fb →
          (∀ j: fin (length 𝔄l), is_Some (x.2 -!! j) →
            ¬ (union_offset UL 𝔄l j ≤ k < union_offset UL 𝔄l j + syn_bsize (𝔄l !!ₗ j))%nat) →
          is_plain fb⌝ ∗
      [∗ list] j ∈ fin_enum (length 𝔄l), oprop (λ y, bytes_frz_g (tyl +!! j)
        (l +ₗ union_offset UL 𝔄l j) y (fslice (union_offset UL 𝔄l j) (𝔄l !!ₗ j) fbs)) (x.2 -!! j).
  Proof.
    iIntros "[%Hal (%R & %fv & ((%Hlen & %fv1 & %Hfv1 & %Hrep) & %HR & %Hfv) & C)]".
    rewrite -ty_fval_eq in Hfv Hfv1. rewrite Hfv in Hfv1. injection Hfv1 as <-.
    rewrite -ty_mty_eq in Hrep. rewrite ty_align_eq in Hal.
    destruct (union_frepr_chunks _ _ _ _ _ _ Hfv Hrep) as (Hc & Hl & ces & ->).
    destruct (union_frepr_entries _ _ _ _ _ _ Hfv Hrep) as (ces' & [= <-] & Hnd & _).
    iSplit.
    { iPureIntro. split_and!; [done|done|done|]. intros k fb Hk Hout.
      destruct (union_frepr_plain _ _ _ _ _ _ k fb Hfv Hrep Hk) as [|(i & y & fvy & Hy & _ & _ & Hr)];
        [done|]. exfalso. by apply (Hout i); [rewrite Hy; eexists|]. }
    (* The cell entries of the valid fields are among those of the union. *)
    set ce := (λ j: fin (length 𝔄l), y ← x.2 -!! j; fvy ← syn_fval y;
      if decide (fv_cells fvy = []) then None else Some (fin_to_nat j, fvy)).
    have Hsub : omap ce (fin_enum (length 𝔄l)) ⊆+ ces.
    { apply NoDup_submseteq.
      - apply NoDup_omap_inj; [apply NoDup_fin_enum|]. intros i j [k fvk].
        rewrite /ce. destruct (x.2 -!! i) as [yi|], (x.2 -!! j) as [yj|]; simpl; try done.
        destruct (syn_fval yi), (syn_fval yj); simpl; try done. repeat case_decide; try done.
        intros [= <- _] [= Hk _]. by apply fin_to_nat_inj.
      - intros e (j & _ & He)%elem_of_list_omap. move: He. rewrite /ce.
        destruct (x.2 -!! j) as [y|] eqn:Hy; [|done]. simpl.
        destruct (union_frepr_field _ _ _ _ _ _ j y Hfv Hrep Hy) as (fvy & Hfy & _ & ces2 & [= <-] & Hor).
        rewrite Hfy /=. case_decide as Hc0; [done|]. intros [= <-].
        destruct Hor as [|]; [done|done]. }
    rewrite -ty_mty_eq syn_mty_union gcells_union.
    iDestruct (big_sepL_submseteq _ _ _ Hsub with "C") as "C". rewrite big_sepL_omap.
    iApply (big_sepL_impl with "C"). iIntros "!>" (k j _) "C".
    rewrite /ce. destruct (x.2 -!! j) as [y|] eqn:Hy; [|done]. simpl.
    destruct (union_frepr_field _ _ _ _ _ _ j y Hfv Hrep Hy) as (fvy & Hfy & Hry & _).
    rewrite Hfy /=.
    iAssert (gcells (l +ₗ union_offset UL 𝔄l j) (syn_mty (𝔄l !!ₗ j)) fvy) with "[C]" as "C".
    { case_decide as Hc0.
      - destruct (fv_nocells_lift _ _ _ _ Hry Hc0) as [v ->]. iApply gcells_lift.
      - simpl. by rewrite union_fields_lookup. }
    iSplit; [iPureIntro; rewrite ty_align_eq; by apply thin_ptr_aligned_union_field|].
    iExists R, fvy. rewrite -ty_mty_eq -ty_fval_eq. iFrame "C". iPureIntro.
    split_and!; [|done|done]. split.
    - rewrite ty_bsize_eq /fslice /list_slice length_take length_drop.
      have := union_offset_bound UL 𝔄l j. rewrite /union_size in Hl |- *. lia.
    - exists fvy. rewrite -ty_fval_eq -ty_mty_eq. done.
  Qed.
End union_split.

(** ** Unions of leaves *)

Section union_leaves.
  Context `{!typeG Σ}.

  (** The fields of [tyl] valid in [vm], as folded types. *)
  Fixpoint usel {𝔄l} (tyl: typel 𝔄l) (vm: list bool) : hlist (λ 𝔄, option (type 𝔄)) 𝔄l :=
    match tyl in hlist _ 𝔄l return hlist (λ 𝔄, option (type 𝔄)) 𝔄l with
    | +[] => +[]
    | ty +:: tyl' => (if default false (head vm) then Some ty else None) +:: usel tyl' (tail vm)
    end.

  (** The unfolded union of the leaves [OfTy (tyl +!! j)] at the fields valid in [vm]. *)
  Definition uleaves {𝔄l} (tyl: typel 𝔄l) (vm: list bool) : hlist (λ 𝔄, option (lty 𝔄)) 𝔄l :=
    uofty (usel tyl vm).

  Lemma uftys_usel {𝔄l} (tyl: typel 𝔄l) vm : uftys tyl (usel tyl vm) = tyl.
  Proof.
    rewrite /uftys. induction tyl as [|𝔄 𝔄l ty tyl IH] in vm |- *; [done|].
    cbn [usel hlist_to_plist hzip_with]. rewrite IH. by destruct (default false (head vm)).
  Qed.

  Lemma uofty_fold {𝔄l} (os: hlist (λ 𝔄, option (type 𝔄)) 𝔄l) :
    hmap (λ _ ol, match ol with Some lt => Some (lty_fold lt) | None => None end) (uofty os) = os.
  Proof.
    rewrite /uofty. induction os as [|𝔄 𝔄l o os IH]; [done|]. cbn [hmap]. rewrite IH.
    by destruct o.
  Qed.

  Lemma lty_fold_union_uofty {UL 𝔄l} (tyl: typel 𝔄l) os :
    lty_fold (UnionLty UL tyl (uofty os)) = union_ty UL (uftys tyl os).
  Proof. cbn [lty_fold]. by rewrite uofty_fold. Qed.

  Lemma lty_fold_union_leaves {UL 𝔄l} (tyl: typel 𝔄l) vm :
    lty_fold (UnionLty UL tyl (uleaves tyl vm)) = union_ty UL tyl.
  Proof. by rewrite /uleaves lty_fold_union_uofty uftys_usel. Qed.

  Lemma hcmap_uofty {𝔄l} (os: hlist (λ 𝔄, option (type 𝔄)) 𝔄l) :
    hcmap (λ _ ol, bool_decide (is_Some ol)) (uofty os) =
      hcmap (λ _ o, bool_decide (is_Some o)) os.
  Proof.
    rewrite /uofty. induction os as [|𝔄 𝔄l o os IH]; [done|]. cbn [hmap hcmap]. rewrite IH.
    by destruct o.
  Qed.

  Lemma hcmap_usel {𝔄l} (tyl: typel 𝔄l) vm :
    length vm = length 𝔄l → hcmap (λ _ o, bool_decide (is_Some o)) (usel tyl vm) = vm.
  Proof.
    induction tyl as [|𝔄 𝔄l ty tyl IH] in vm |- *; [by destruct vm|].
    destruct vm as [|b vm]; [done|]. intros [= Hl]. cbn [usel hcmap head tail default].
    rewrite IH //. by destruct b.
  Qed.

  Lemma hcmap_is_Some_lookup {F: syn_type → Type} {𝔄l} (os: hlist (λ 𝔄, option (F 𝔄)) 𝔄l) j :
    hcmap (λ _ o, bool_decide (is_Some o)) os !! fin_to_nat j = Some true ↔ is_Some (os +!! j).
  Proof.
    rewrite hcmap_lookup. split; [intros [= H]; by apply bool_decide_eq_true in H|].
    intros H. by rewrite bool_decide_eq_true_2.
  Qed.

  Lemma upat_p_length {F: syn_type → Type} {𝔄l} (xs: plist (λ 𝔄, option (F 𝔄)) 𝔄l) :
    length (upat_p xs) = length 𝔄l.
  Proof. induction 𝔄l as [|𝔄 𝔄l IH]; [done|]. destruct xs as [o xs]. by rewrite /= IH. Qed.

  Lemma upat_p_uin {𝔄l} (xs: plist (λ 𝔅, option (~~𝔅)) 𝔄l) : upat_p (uin_entries xs) = upat_p xs.
  Proof.
    rewrite /uin_entries. induction 𝔄l as [|𝔄 𝔄l IH]; [done|]. destruct xs as [o xs].
    cbn [upat_p pmap]. rewrite IH. by destruct o.
  Qed.

  Lemma uentries_rfn_uofty {𝔄l} (os: hlist (λ 𝔄, option (type 𝔄)) 𝔄l) ζm q xs :
    upat_p xs = hcmap (λ _ o, bool_decide (is_Some o)) os →
    uentries_rfn (uofty os) ζm q xs = uin_entries xs.
  Proof.
    intros Hp. apply plist_eq_lookup=> j. rewrite uentries_rfn_lookup uofty_hlookup uin_entries_lookup.
    have [H1 _] := proj1 (upat_p_eq _ _) Hp j.
    destruct (os +!! j), (xs -!! j) eqn:Hx; try done.
    exfalso. by destruct (H1 (ex_intro _ _ eq_refl)).
  Qed.

  Lemma lty_rfn_union_uofty {UL 𝔄l} (tyl: typel 𝔄l) os (y: ~~(unionₛ UL 𝔄l)) ζm q :
    upat_p y.2 = hcmap (λ _ o, bool_decide (is_Some o)) os →
    lty_rfn (UnionLty UL tyl (uofty os)) y ζm q = inr (y.1, uin_entries y.2).
  Proof.
    intros Hp. rewrite lty_rfn_union hcmap_uofty decide_True //. by rewrite uentries_rfn_uofty.
  Qed.

  Lemma pat_nth_uofty {𝔄l} UL (tyl: typel 𝔄l) os (j: fin (length 𝔄l)) :
    pat_nth (pat_sum (lty_pat (UnionLty UL tyl (uofty os)))) j = PatLeaf.
  Proof. rewrite /pat_nth /= hcmap_lookup uofty_hlookup. by destruct (os +!! j). Qed.

  Lemma lty_num_receipts_union_uofty {UL 𝔄l} (tyl: typel 𝔄l) os (T: type (unionₛ UL 𝔄l)) :
    lty_num_receipts (UnionLty UL tyl (uofty os)) = lty_num_receipts (OfTy T).
  Proof.
    fun_ext=> e. fun_ext=> mm. cbn [lty_num_receipts]. rewrite /uofty. clear.
    induction os as [|𝔄 𝔄l o os IH]; [done|]. cbn [hmap hsum]. rewrite IH. by destruct o.
  Qed.

  Lemma pat_blk_union_uofty {UL 𝔄l} (tyl: typel 𝔄l) os :
    pat_blk_lfts (lty_pat (UnionLty UL tyl (uofty os))) = [].
  Proof.
    cbn [lty_pat]. rewrite uofty_pat. change (pat_blk_lfts (PatSum ?p)) with (pat_blk_lfts p).
    rewrite pat_blk_lfts_struct fmap_replicate. by induction (length 𝔄l).
  Qed.

  Lemma uofty_ileaf {𝔄l} (os: hlist (λ 𝔄, option (type 𝔄)) 𝔄l) :
    HForall (λ _ ol, ∀ lt, ol = Some lt → lty_ileafb lt = true) (uofty os).
  Proof.
    rewrite /uofty. induction os as [|𝔄 𝔄l o os IH]; constructor; [|done].
    destruct o; [|done]. by intros ? [= <-].
  Qed.

  (** A union of leaves has no exclusive bytes. *)
  Lemma ults_excl_uofty {𝔄l} (os: hlist (λ 𝔄, option (type 𝔄)) 𝔄l) :
    Forall (λ ks, ks = []) (ults_excl (uofty os)).
  Proof.
    rewrite /ults_excl /uofty. induction os as [|𝔄 𝔄l o os IH]; [constructor|].
    constructor; [by destruct o|done].
  Qed.

  Lemma ults_vexcl_uofty {𝔄l} (os: hlist (λ 𝔄, option (type 𝔄)) 𝔄l) rs :
    Forall (λ ks, ks = []) (ults_vexcl (uofty os) rs).
  Proof.
    rewrite /ults_vexcl /uofty. revert rs. induction os as [|𝔄 𝔄l o os IH]; intros rs; [constructor|].
    destruct rs as [r rs]. simpl. constructor; [by destruct o as [?|], r|apply IH].
  Qed.

  Lemma lty_excl_union_uofty {UL 𝔄l} (tyl: typel 𝔄l) os :
    lty_excl (UnionLty UL tyl (uofty os)) = [].
  Proof. rewrite lty_excl_union. apply union_excl_nil, ults_excl_uofty. Qed.

  Lemma lty_xexcl_union_uofty {UL 𝔄l} (tyl: typel 𝔄l) os :
    lty_xexcl (UnionLty UL tyl (uofty os)) = λ _, [].
  Proof. apply functional_extensionality=> m. exact (lty_excl_union_uofty tyl os). Qed.

  (** The entries of a union whose valid fields are leaves: their refinements are values. *)
  Lemma prfn_rsv_uin {UL 𝔄l} rc (xs: plist (λ 𝔅, option (~~𝔅)) 𝔄l) ζl :
    prfn_rsv (𝔄:=unionₛ UL 𝔄l) (inr (rc, uin_entries xs)) ζl.
  Proof.
    apply prfn_rsv_union_all=> j r. rewrite uin_entries_lookup.
    destruct (xs -!! j); [|done]. intros [= <-]. apply prfn_rsv_in.
  Qed.

  Lemma prfn_bmask_uin {UL 𝔄l} rc (xs: plist (λ 𝔅, option (~~𝔅)) 𝔄l) n π :
    prfn_bmask (𝔄:=unionₛ UL 𝔄l) (inr (rc, uin_entries xs)) n π = replicate n None.
  Proof.
    apply prfn_bmask_union_none=> j a. rewrite uin_entries_lookup.
    destruct (xs -!! j); [|done]. intros [= <-]. apply prfn_bmask_inl.
  Qed.

  (** Fewer valid fields are apart. *)
  Lemma uapart_mono UL 𝔄l (vm vm': list bool) :
    (∀ j: fin (length 𝔄l), vm' !! fin_to_nat j = Some true → vm !! fin_to_nat j = Some true) →
    uapart UL 𝔄l vm → uapart UL 𝔄l vm'.
  Proof. intros H Ha i j ? Hi Hj. apply Ha; auto. Qed.

  (** A single valid field is apart. *)
  Lemma uapart_one UL 𝔄l (vm: list bool) (i: fin (length 𝔄l)) :
    (∀ j: fin (length 𝔄l), vm !! fin_to_nat j = Some true → j = i) → uapart UL 𝔄l vm.
  Proof. intros H j j' Hne Hj Hj' _. exfalso. apply Hne. by rewrite (H j Hj) (H j' Hj'). Qed.

  Lemma union_msep_uin UL {𝔄l} (xs: plist (λ 𝔅, option (~~𝔅)) 𝔄l) :
    union_msep UL (uin_entries xs).
  Proof.
    intros i j rj _ _. rewrite uin_entries_lookup. destruct (xs -!! j); [|done].
    intros [= <-] π k _. rewrite prfn_bmask_inl.
    destruct (decide (k < syn_bsize (𝔄l !!ₗ j))%nat).
    - by rewrite lookup_replicate_2.
    - rewrite (proj1 (lookup_replicate_None _ _ _)); [done|lia].
  Qed.
End union_leaves.

(** ** The node of a union of leaves and the leaf of its folded type *)

Section union_node.
  Context `{!typeG Σ}.

  (** The leaf of a union is the node of the union of the leaves of its valid entries, at the
      same byte tree, if its valid fields that may embed cells are apart from the others
      ([uapart]): the storage of the node is allocated with the bytes of the leaf and the
      fields hold the tokens of their bytes. *)
  Lemma union_uofty_unfold_b E bk o v iv m {UL 𝔄l} (tyl: typel 𝔄l)
      (os: hlist (λ 𝔄, option (type 𝔄)) 𝔄l) (y: ~~(unionₛ UL 𝔄l)) ζm q tπ d g tid l :
    ↑bkN ⊆ E → upat_p y.2 = hcmap (λ _ o, bool_decide (is_Some o)) os →
    uapart UL 𝔄l (hcmap (λ _ o, bool_decide (is_Some o)) os) →
    bk_wf bk -∗
    bleaf (leaf_bownb bk false m (union_ty UL (uftys tyl os)) PatLeaf) (inl (PlaceIn y)) tπ d g tid l
      ={E}=∗
    ltype_obownb bk o false v iv (UnionLty UL tyl (uofty os)) m
      (lty_pat (UnionLty UL tyl (uofty os))) (lty_rfn (UnionLty UL tyl (uofty os)) y ζm q)
      tπ d g tid l.
  Proof.
    iIntros (HE Hp Hap) "#BK (%bπ & %Ht & %x & %fbs & -> & %Hb & B & Gho)".
    rewrite (lty_rfn_union_uofty _ _ y) //. destruct y as [rc ys]. cbn [fst snd] in Hp |- *.
    set vm := hcmap (λ _ o, bool_decide (is_Some o)) os in Hp Hap |- *.
    have Hvm : ∀ j: fin (length 𝔄l), vm !! fin_to_nat j = Some true ↔ is_Some (os +!! j).
    { intros j. apply hcmap_is_Some_lookup. }
    have Hys : ∀ j, is_Some (ys -!! j) ↔ is_Some (os +!! j) by apply upat_p_eq.
    rewrite /ofty_owned_atb bkfrz_b bytes_frz_b_g. iDestruct "B" as "[Bs Fz]".
    iDestruct (bytes_frz_g_union_split_all _ (uftys tyl os) with "Fz")
      as "([%Hc (%Hl & %Hal & %Hpl)] & Fs)". cbn [fst snd] in Hc. cbn [fst snd] in Hpl.
    iDestruct (union_ty_own_laterN_split with "Gho") as "Gho".
    (* The storage of the node: the bytes of the leaf at count 0, then the tokens of the
       valid fields. *)
    iMod (bk_alloc E bk l (length fbs)) as (γ Hγ) "[#Sto Em]".
    rewrite -(bkslots_none γ l fbs).
    iMod (fupd_mask_subseteq {[γ]}) as "Cl"; [apply singleton_subseteq_l; by apply HE|].
    iMod (bkslots_deposit γ bk l fbs (λ _, None) 0 (length fbs) with "Sto [$Em Bs]") as "Sl";
      [lia|done| |].
    { by rewrite shift_thin_ptr_0 /list_slice drop_0 take_ge. }
    iMod "Cl" as "_".
    rewrite (bkslots_ext γ l fbs _ (λ _, Some 0%nat)); last first.
    { intros i Hi. rewrite /bytes_backend.in_range bool_decide_true //. lia. }
    rewrite (bkslots_issue_all γ bk l fbs (λ _, 0%nat) (fin_enum (length 𝔄l)) (λ j, is_Some (os +!! j))
      (union_offset UL 𝔄l) (λ j, syn_bsize (𝔄l !!ₗ j))); last first.
    { intros j _ _. have := union_offset_bound UL 𝔄l j. lia. }
    iDestruct "Sl" as "[Sl Toks]".
    cbn [ltype_obownb]. rewrite /union_cnode.
    change (hmap _ (uofty os)) with (ults_bcs o false m (uofty os)).
    rewrite ults_bcs_vm hcmap_uofty -/vm.
    iModIntro. iSplit; [iPureIntro; by rewrite upat_p_uin|]. iSplit; [done|].
    iExists γ, fbs, (λ (j: fin (length 𝔄l)) (_: proph_asn), bt_leaf (fslice (union_offset UL 𝔄l j) (𝔄l !!ₗ j) fbs)).
    iSplit.
    { iPureIntro. split_and!.
      - done.
      - done.
      - intros π. rewrite Ht Hb /=. split_and!; [done| |done]. by intros j _.
      - split; [|by exists fbs].
        intros k fb Hk Hf. apply (Hpl k fb Hk). intros j Hj. apply Hf, Hvm, Hys, Hj.
      - split; intros π; rewrite Ht Hb /=; [by rewrite prfn_uchunks_uin|by rewrite bt_marks_leaf].
      - intros ζl _. apply (proph_dep_const_fun _ (bt_leaf fbs)). intros π. by rewrite Ht Hb.
      - apply union_msep_uin.
      - intros j ks _ Hks. rewrite (Forall_lookup_1 _ _ _ _ (ults_vexcl_uofty os _) Hks). constructor. }
    iSplit; [done|]. iFrame "Sto".
    iSplitL "Sl".
    { rewrite union_excl_nil; [|apply ults_vexcl_uofty].
      iApply (bkslots_ext with "Sl"). intros i _.
      rewrite /uslots. case_decide as Hin; [by apply not_elem_of_nil in Hin|].
      f_equal. rewrite /rcount /ucover /=. f_equal. apply list_filter_iff. intros j.
      by rewrite Hvm. }
    iCombine "Toks Fs Gho" as "C". rewrite -!big_sepL_sep.
    iApply (big_sepL_impl with "C"). iIntros "!>" (k j _) "(T & F & G)".
    rewrite /uchild /ults_bcs hmap_hlookup uofty_hlookup uin_entries_lookup.
    have Hj := Hys j. move: Hj.
    destruct (os +!! j) as [ty|] eqn:Ej, (ys -!! j) as [yj|] eqn:Eyj; intros Hj.
    - rewrite pat_nth_uofty. cbn [ltype_obownb leaf_bownb].
      iEval (rewrite uftys_hlookup Ej /=) in "F G".
      case_decide as Hd; [|exfalso; apply Hd; by eexists]. rewrite Eyj /=.
      iExists (λ _, fslice (union_offset UL 𝔄l j) (𝔄l !!ₗ j) fbs). iSplit; [done|].
      iExists yj, _. iSplit; [done|]. iSplit; [done|].
      rewrite /ofty_owned_atb bkfrz_b bytes_frz_b_g /fslice. iFrame.
    - exfalso. by destruct (proj2 Hj (mk_is_Some _ _ eq_refl)).
    - exfalso. by destruct (proj1 Hj (mk_is_Some _ _ eq_refl)).
    - done.
  Qed.

  Local Lemma list_slice_eq_lookup' {A} o n (xs ys: list A) k :
    list_slice o n xs = list_slice o n ys → (o ≤ k < o + n)%nat → xs !! k = ys !! k.
  Proof.
    intros H Hk. pose proof (f_equal (λ zs: list A, (zs !! (k - o)%nat : option A)) H) as H'.
    cbv beta in H'. rewrite /list_slice !lookup_take in H'; [|lia..]. rewrite !lookup_drop in H'.
    by replace (o + (k - o))%nat with k in H' by lia.
  Qed.

  (** The node of a union of leaves is the leaf of its folded type, at a tree without marks
      that has the bytes of the node's tree: the tokens of the fields are retired and the bytes
      of the storage withdrawn. The valid fields that may embed cells are apart from the
      others ([uapart]). *)
  Lemma union_uofty_fold_b E bk o v iv m {UL 𝔄l} (tyl: typel 𝔄l)
      (os: hlist (λ 𝔄, option (type 𝔄)) 𝔄l) (y: ~~(unionₛ UL 𝔄l)) ζm q tπ d g tid l :
    ↑bkN ⊆ E →
    bk_wf bk -∗
    ltype_obownb bk o false v iv (UnionLty UL tyl (uofty os)) m
      (lty_pat (UnionLty UL tyl (uofty os))) (lty_rfn (UnionLty UL tyl (uofty os)) y ζm q)
      tπ d g tid l ={E}=∗
    ∃ fbs, ⌜upat_p y.2 = hcmap (λ _ o, bool_decide (is_Some o)) os ∧
      uapart UL 𝔄l (hcmap (λ _ o, bool_decide (is_Some o)) os) ∧
      ∀ π, bt_bytes (tπ π) = fbs ∧ bt_marks (tπ π) = replicate (length fbs) None⌝ ∗
    bleaf (leaf_bownb bk false m (union_ty UL (uftys tyl os)) PatLeaf) (inl (PlaceIn y))
      (λ _, bt_leaf fbs) d g tid l.
  Proof.
    iIntros (HE) "#BK N". destruct y as [rc ys].
    destruct (decide (upat_p ys = hcmap (λ _ o, bool_decide (is_Some o)) os)) as [Hp|Hn]; last first.
    { rewrite lty_rfn_union hcmap_uofty decide_False //; cbn [ltype_obownb];
        rewrite /union_cnode /prfn_dummy; by iDestruct "N" as "[]". }
    rewrite (lty_rfn_union_uofty _ _ (rc, ys)) //. cbn [fst snd] in Hp |- *.
    set vm := hcmap (λ _ o, bool_decide (is_Some o)) os in Hp |- *.
    have Hvm : ∀ j: fin (length 𝔄l), vm !! fin_to_nat j = Some true ↔ is_Some (os +!! j).
    { intros j. apply hcmap_is_Some_lookup. }
    have Hys : ∀ j, is_Some (ys -!! j) ↔ is_Some (os +!! j) by apply upat_p_eq.
    cbn [ltype_obownb]. rewrite /union_cnode.
    change (hmap _ (uofty os)) with (ults_bcs o false m (uofty os)).
    rewrite ults_bcs_vm hcmap_uofty -/vm.
    iDestruct "N" as "(_ & %Hap & %γ & %fbs & %tπs & (%Hlen & %Hal & %Htp & %Hfr & %Hcp & _) &
      %Hγ & #Sto & Sl & F)".
    rewrite union_excl_nil; [|apply ults_vexcl_uofty].
    set P := (λ j: fin (length 𝔄l), is_Some (os +!! j)).
    set rc0 := rcount P (union_offset UL 𝔄l) (λ j, syn_bsize (𝔄l !!ₗ j)) (fin_enum (length 𝔄l)).
    rewrite (bkslots_ext γ l fbs _ (λ i, Some (0 + rc0 i)%nat)); last first.
    { intros i _. rewrite /uslots. case_decide as Hin; [by apply not_elem_of_nil in Hin|]. f_equal.
      rewrite /rc0 /rcount /ucover /=. f_equal. apply list_filter_iff. intros j. by rewrite Hvm. }
    (* The fields: their bytes, frozen bytes and ghost parts. *)
    set Φ := (λ (j: fin (length 𝔄l)) (fb: list fbyte), oprop (λ yj,
      ⌜(∀ π, tπs j π = bt_leaf fb) ∧ length fb = syn_bsize (𝔄l !!ₗ j) ∧ is_Some (syn_fval yj)⌝ ∗
      bkfbytes (γ :: bk) (l +ₗ union_offset UL 𝔄l j) fb ∗
      bytes_frz_g (uftys tyl os +!! j) (l +ₗ union_offset UL 𝔄l j) yj fb ∗
      ▷^m (uftys tyl os +!! j).(ty_gho_own) yj d g tid)%I (ys -!! j)).
    iAssert ([∗ list] j ∈ fin_enum (length 𝔄l), ∃ fb, Φ j fb)%I with "[F]" as "F".
    { iApply (big_sepL_impl with "F"). iIntros "!>" (k j _) "C".
      rewrite /uchild /ults_bcs hmap_hlookup uofty_hlookup uin_entries_lookup /Φ uftys_hlookup.
      have Hj := Hys j. move: Hj.
      destruct (os +!! j) as [ty|] eqn:Ej, (ys -!! j) as [yj|] eqn:Eyj; intros Hj; try done.
      - rewrite pat_nth_uofty. cbn [ltype_obownb leaf_bownb].
        iDestruct "C" as (bπ Ht x fb ->) "(%Hb & B & G)". iExists fb. simpl.
        rewrite bytes_frz_b_g. iDestruct "B" as "[B Fz]".
        iDestruct (bytes_frz_g_length with "Fz") as %Hl.
        iDestruct (bytes_frz_g_fval with "Fz") as %[fv Hfv]. rewrite -ty_fval_eq in Hfv.
        iFrame. iPureIntro. split_and!; [intros π; by rewrite Ht Hb|done|by eexists]. }
    iDestruct (big_sepL_plist_choice (F:=λ _, list fbyte) Φ with "F") as (fbl) "F".
    set fbf := (λ j: fin (length 𝔄l), fbl -!! j).
    iAssert (⌜∀ j yj, ys -!! j = Some yj → (∀ π, tπs j π = bt_leaf (fbf j)) ∧
        length (fbf j) = syn_bsize (𝔄l !!ₗ j) ∧ is_Some (syn_fval yj)⌝ ∗
      ([∗ list] j ∈ fin_enum (length 𝔄l), if decide (P j) then
        bkfbytes (γ :: bk) (l +ₗ union_offset UL 𝔄l j) (fbf j) else emp) ∗
      ([∗ list] j ∈ fin_enum (length 𝔄l), oprop (λ yj,
        bytes_frz_g (uftys tyl os +!! j) (l +ₗ union_offset UL 𝔄l j) yj (fbf j)) (ys -!! j)) ∗
      ([∗ list] j ∈ fin_enum (length 𝔄l),
        ▷^m oprop (λ yj, (uftys tyl os +!! j).(ty_gho_own) yj d g tid) (ys -!! j)))%I
      with "[F]" as "(%Hf & T & Fz & G)".
    { iAssert ([∗ list] j ∈ fin_enum (length 𝔄l), ⌜match ys -!! j with Some yj =>
          (∀ π, tπs j π = bt_leaf (fbf j)) ∧ length (fbf j) = syn_bsize (𝔄l !!ₗ j) ∧
          is_Some (syn_fval yj) | None => True end⌝ ∗
        (if decide (P j) then bkfbytes (γ :: bk) (l +ₗ union_offset UL 𝔄l j) (fbf j) else emp) ∗
        oprop (λ yj, bytes_frz_g (uftys tyl os +!! j) (l +ₗ union_offset UL 𝔄l j) yj (fbf j)) (ys -!! j) ∗
        ▷^m oprop (λ yj, (uftys tyl os +!! j).(ty_gho_own) yj d g tid) (ys -!! j))%I
        with "[F]" as "F".
      { iApply (big_sepL_impl with "F"). iIntros "!>" (k j _) "C". rewrite /Φ /fbf /P.
        have Hj := Hys j. move: Hj.
        destruct (ys -!! j) as [yj|]; intros Hj; simpl.
        - case_decide as Hd; [|exfalso; apply Hd, Hj; by eexists]. iDestruct "C" as "($ & $ & $ & $)".
        - case_decide as Hd; [exfalso; by destruct (proj2 Hj Hd)|]. iSplit; [done|].
          iSplitR; [done|]. iSplitR; [done|]. by iApply bi.laterN_intro. }
      iDestruct (big_sepL_sep with "F") as "[P F]". iDestruct (big_sepL_fin_pure with "P") as %HP.
      iDestruct (big_sepL_sep with "F") as "[$ F]". iDestruct (big_sepL_sep with "F") as "[$ $]".
      iPureIntro. intros j yj Hyj. have := HP j. by rewrite Hyj. }
    have Hrange : ∀ j, j ∈ fin_enum (length 𝔄l) → P j →
        (union_offset UL 𝔄l j + syn_bsize (𝔄l !!ₗ j) ≤ length fbs)%nat ∧
        length (fbf j) = syn_bsize (𝔄l !!ₗ j).
    { intros j _ Hj. split; [have := union_offset_bound UL 𝔄l j; lia|].
      apply Hys in Hj as [yj Hyj]. by destruct (Hf j yj Hyj) as (_ & ? & _). }
    iDestruct (bkslots_agree_all γ bk l fbs _ (fin_enum (length 𝔄l)) P (union_offset UL 𝔄l)
      (λ j, syn_bsize (𝔄l !!ₗ j)) fbf Hrange with "Sl T") as %Hag.
    have Hfj : ∀ j, P j → fbf j = fslice (union_offset UL 𝔄l j) (𝔄l !!ₗ j) fbs.
    { intros j Hj. apply Hag; [apply elem_of_fin_enum|done]. }
    (* The tokens are retired and the bytes withdrawn. *)
    iAssert ([∗ list] j ∈ fin_enum (length 𝔄l), if decide (P j) then bkfbytes (γ :: bk)
      (l +ₗ union_offset UL 𝔄l j) (list_slice (union_offset UL 𝔄l j) (syn_bsize (𝔄l !!ₗ j)) fbs)
      else emp)%I with "[T]" as "T".
    { iApply (big_sepL_impl with "T"). iIntros "!>" (k j _) "T".
      case_decide as Hj; [|done]. by rewrite (Hfj j Hj). }
    iCombine "Sl T" as "Sl".
    rewrite -(bkslots_issue_all γ bk l fbs (λ _, 0%nat) (fin_enum (length 𝔄l)) P
      (union_offset UL 𝔄l) (λ j, syn_bsize (𝔄l !!ₗ j))); last first.
    { intros j Hj HPj. by apply Hrange. }
    iMod (fupd_mask_subseteq {[γ]}) as "Cl"; [apply singleton_subseteq_l; by apply HE|].
    iMod (bkslots_withdraw γ bk l fbs _ 0 (length fbs) with "Sto Sl") as "[_ Bs]"; [lia|done|].
    iMod "Cl" as "_". rewrite shift_thin_ptr_0 /list_slice drop_0 take_ge //.
    (* The bytes of the tree. *)
    have Hbt : ∀ π, bt_bytes (tπ π) = fbs.
    { intros π. destruct (Htp π) as (Hlt & Hsl & Hfr'). apply list_eq=> k.
      destruct (decide (∃ j: fin (length 𝔄l), vm !! fin_to_nat j = Some true ∧
        (union_offset UL 𝔄l j ≤ k < union_offset UL 𝔄l j + syn_bsize (𝔄l !!ₗ j))%nat))
        as [(j & Hv & Hr)|Hnf].
      - apply (list_slice_eq_lookup' (union_offset UL 𝔄l j) (syn_bsize (𝔄l !!ₗ j))); [|done].
        have := Hsl j Hv. rewrite /fslice. intros ->. apply Hvm in Hv as Hj.
        destruct (proj2 (Hys j) Hj) as [yj Hyj]. destruct (Hf j yj Hyj) as (Ht & _).
        rewrite Ht /=. rewrite (Hfj j Hj) /fslice //.
      - apply Hfr'. intros j Hv Hr. apply Hnf. by exists j. }
    have Hrc : rc = union_fchunks UL 𝔄l fbs.
    { destruct Hcp as [Hcp1 _]. specialize (Hcp1 inhabitant).
      rewrite prfn_uchunks_uin Hbt in Hcp1. done. }
    iModIntro. iExists fbs. iSplit.
    { iPureIntro. split_and!; [done|done|]. intros π. split; [done|].
      by rewrite -(Hbt π) (proj2 Hcp π). }
    iExists (λ _, fbs). iSplit; [done|]. iExists (rc, ys), fbs. iSplit; [done|]. iSplit; [done|].
    rewrite /ofty_owned_atb bkfrz_b bytes_frz_b_g. iFrame "Bs".
    iSplitL "Fz".
    - rewrite Hrc. iApply bytes_frz_g_union_fold_all.
      + done.
      + done.
      + intros k fb Hk Hout. apply (proj1 Hfr k fb Hk). intros j Hv. apply Hout, Hys, Hvm, Hv.
      + intros i j Hij Hi Hj Hc. apply Hap; [done|by apply Hvm, Hys|by apply Hvm, Hys|done].
      + intros j yj Hyj. by destruct (Hf j yj Hyj) as (_ & _ & ?).
      + iApply (big_sepL_impl with "Fz"). iIntros "!>" (k j _) "Fz".
        have Hj := Hys j. move: Hj. destruct (ys -!! j) as [yj|] eqn:Eyj; intros Hj; [|done]. simpl.
        rewrite (Hfj j); [|by apply Hj].
        iDestruct (bytes_frz_g_gcont_g_ex with "Fz") as (fv Hfv) "[_ C]".
        rewrite -ty_fval_eq in Hfv. rewrite Hfv -ty_mty_eq. done.
    - by iApply union_ty_own_laterN_all.
  Qed.
End union_node.
