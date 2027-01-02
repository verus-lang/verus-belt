(** * Place types on bytes

  The places own bytes: a leaf [OfTy ty] at [l]
  owns bytes that represent its value ([cbytes], [ty_bytes]); the cell of a pointer
  node owns the bytes of the pointer ([ptr_cell]); a sum node owns the bytes of its tag
  and of its padding; the parent types are [own_ty], [&uniq] and
  [&shr]; sizes are byte sizes ([lty_size lt = syn_bsize 𝔄]).

  * Place types (ltypes)

  This file ports the idea of RefinedRust's place types ([ltype]s, see
  [rust_typing/ltypes.v] of the RefinedRust development and §5.2 of the paper)
  to VerusBelt, on top of prophetic borrows ([util/proph_bor.v]). It only
  contains the model (definitions and basic laws); the typing rules are in the [place_*.v]
  files.

  ** Syntax

  [lty 𝔄] is a closed syntax of place types, indexed by the syntactic type
  [𝔄] of the values stored at the place:
  - [OfTy ty]: the place contains a value of type [ty];
  - [UniqBlocked ty κ]: the place is blocked (e.g. reborrowed) until [κ] ends,
    afterwards it contains a value of type [ty];
  - [UniqLty lt κ]: the place contains a unique borrow [&uniq{κ}] whose
    referent has place type [lt];
  - [OwnPtrLty n lt]: the place contains an owned pointer ([own_ty n]) whose
    pointee has place type [lt];
  - [StructLty L lts]: a struct of layout [L] whose fields have the place types [lts];
  - [ShrBlocked lt κ]: the place [lt] is shared until [κ] ends (its value does not change
    and it can still be read), afterwards it is the place [lt] again. The leaf
    [ShrBlocked (OfTy ty) κ] is interpreted as [shr_blocked_owned] (RefinedRust's
    [ShrBlockedLtype]); a compound [lt] below [ShrBlocked] as [shrblk_node]: the shared view
    of its folded type and an inheritance that gives back the interpretation of [lt]
    ([design_docs/shrblocked-lty.md] §2.2);
  - [SumLty EL tyl i lt]: an enum of layout [EL] at the variant [i], whose payload has
    the place type [lt] ([sum_node]: the rest of the bytes, [enum_rest], and the payload at
    [enum_offset EL 𝔄l i]; RefinedRust's [EnumLtype]). Its folded type is [enum_ty EL tyl]
    with the type of variant [i] replaced by the folded type of [lt] ([hlist_set]), so that
    folding needs no side condition; its refinement is the refinement of the payload
    ([prfn_sum]);
  - [ShrLty lt κ]: the place contains a shared reference [&shr{κ}] whose referent is
    viewed as the place type [lt] (a read-only view, the context step [PShr] of
    [typing/lpath.v]): it is the leaf of its folded type [&shr{κ} (lty_fold lt)], together
    with the variants of the sums of [lt] at the (unchanging) referent ([lty_vin]);
  - [OfRes ty], [ResUniqLty lt κ]: resolved places ([typing/place_res.v]);
  - [Moved ty]: the place has been moved out of (Rust's moved-out state): it owns plain
    bytes of the size of [ty], its value is irrelevant ([moved_leaf]); at a position whose
    bytes are valid (the validity flag of [ltype_own_ogcp], below the payload of an enum) they
    are valid at the reads of [ty] (a move leaves the bytes of the moved value); its folded type is
    [ty] (for the lifetimes only: it is not simple, [lty_uok], so it is never folded);
    it has no interpretation in [Uniq] mode and in views.
  [lty_core] replaces [UniqBlocked ty κ] by [OfTy ty] and [ShrBlocked lt κ] by the core of [lt]
  (pointwise otherwise), as
  RefinedRust's [lty_core]; [lty_fold] is the type of the place once folded
  ([OfTy]/[UniqBlocked] leaves are their type, the constructors are [&uniq],
  [own_ty] and [struct_ty]).

  ** Place refinements and states

  Refinements are place refinements ([typing/lstate.v]): [PlaceIn x] (a current
  value) or [PlaceProph x₀ f fb] (a prophecy, e.g. the final value of a
  reborrow); compound places have structured refinements ([prfn_struct]): the
  refinement of [UniqLty lt κ] is [(l', r, ξi)] (the referent location, the
  referent's refinement and the borrow's prophecy variable id), [OwnPtrLty]
  has [(l', r)], [StructLty] has the [plist] of the refinements of its fields
  ([prfn_fields_in]). A place type [lt] is interpreted as
  its core (a [Σ]-dependent parameter) together with a [Σ]-independent
  _blocking pattern_ [lty_pat lt : lpat]; the pair of a pattern and a
  refinement is the _state_ of a place.

  ** Interpretation

  [ltype_own k lt r d g tid l] (notation [l ◁ₗ[tid, k, d, g] r @ lt]) is
  indexed by depths [d g], exactly as [ty_gho_own]. Borrow kinds
  ([bor_kind]):
  - [Owned m]: the place is owned. For [OfTy ty] this is the ownership of [ty] at the
    location ([cbytes] and [ty_gho_own]); [m] is the number of laters
    guarding the ghost parts (one per enclosing [own_ty]). [UniqBlocked ty κ]
    holds an inheritance that gives back _pending_ ownership
    ([uniq_blocked_owned]): once [κ] is dead, the contents are obtained by a lazy
    update ([guarded_upd]) for the lifetime of [ty]. This makes blocking through a unique
    borrow possible, since the contents of a unique borrow are lazy.
  - [Uniq κ ξi]: the place is the referent of a unique borrow at lifetime [κ]
    with prophecy variable id [ξi].
    - For [OfTy ty] this is the existing [uniq_body], so that
      [UniqLty (OfTy ty) κ] and [OfTy (&uniq{κ} ty)] are equivalent.
    - For [UniqBlocked ty κ'] the borrow itself is blocked (an inheritance giving
      back the [OfTy ty] borrow), as in RefinedRust.
    - For compound place types, the place is held by the _same kind_ of borrow
      as [&uniq] ([cpd_own]): a generalized prophetic borrow whose body is a
      pinned, state-indexed body ([cpd_body] of [uniq_util.v]), whose state is
      pinned by the ghost variable whose name is in the value of the borrow's
      prophecy variable ([cell_γ]). The body of [&uniq] is the instance of
      [cpd_body] with the leaf [leaf_contents] as node; a compound place uses the
      node of its core instead. Its body ([cpd_gbody]) is the disjunction of the
      compound body and of the body of [&uniq] together with a token [cpd_tok]
      held by the owner of the compound place: once the place is folded back
      ([struct_ofty_fold_uniq]), the token is given up, which allows the closing
      view shift of the folded borrow to convert the [&uniq] body back into the
      compound body.

  ** Unfolding

  At [Owned m], [StructLty L (hmap (λ _ ty, OfTy ty) tyl)] is [ltype_eq] to
  [OfTy (struct_ty L tyl)]; [OwnPtrLty n (OfTy ty)] is
  [ltype_eq] to [OfTy (own_ty n ty)] at [Owned 0] ([ownptr_ofty_unfold]);
  and [UniqLty (OfTy ty) κ] is equivalent to [OfTy (&uniq{κ} ty)] together with
  two cumulative time receipts ([uniq_ofty_unfold_bown], [uniq_ofty_fold_bown]). At [Uniq] mode, a struct is
  unfolded _behind an existing unique borrow_ ([struct_ofty_unfold_uniq]): the body
  of the borrow is switched (with a lifetime guard, without a new borrow and
  without changing the prophecy variable) from the leaf [struct_ty L tyl] to the
  node [StructLty L (hmap (λ _ ty, OfTy ty) tyl)], and back ([struct_ofty_fold_uniq]). The
  closing view shift of the unfolding converts the compound body back into the
  [&uniq] body at the same state: a leaf sees a state with a structured
  refinement as blocked at the pattern lifetime [κp] ([norm_pat]), whose
  inheritance unblocks the components (the membership condition [pat_ok κp]
  makes their blocked lifetimes end before [κp]).

  Owned pointers behind a unique borrow are folded back with shifted receipts (see
  [ltype_owned_bytes_unblock]). A unique borrow behind a unique borrow is folded back
  lazily, by folding the nested compound place inside the lazy update of the leaf
  ([cpd_own_unblock_fold]); this relies on the nested membership condition (the
  blocked lifetimes of the nested place are included in the pattern lifetime of the
  outer borrow, see [pat_blk_lfts]) and on the two cumulative time receipts held by
  the node of [UniqLty]. *)

From Coq Require Import Eqdep_dec.
From stdpp Require Import finite.
From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From iris.algebra.lib Require Import dfrac_agree.
From lrust.typing Require Export type struct union.
From lrust.typing Require Import uniq_util uniq_bor own shr_bor bytes_layout unit freeable_util sum gmb_cells pbrel_nodes bytes_comb.
From lrust.typing Require Export bytes_exact bytes_backend.
From lrust.typing Require Export slice_ty type_context tstruct_ty.
From lrust.lifetime Require Import lifetime_full guarded_bor.
From guarding.lib Require fractional.
From lrust.prophecy Require Import pbrel.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅 ℭ: syn_type.

(** * Borrow kinds *)

Inductive bor_kind :=
| Owned (m: nat)
| Uniq (κ: lft) (ξi: positive).

(** * Lengths of the parts of slice places

The length of the left part of a split slice place ([ConcatLty]): a constant, the value of
a path [p] ([design_docs/layout-meta-and-slices.md], §8.1), or all but the last [k] elements
of the split slice ([EndLength k], whose split point is computed from the metadata of the
slice: Rust's slice patterns with elements after a [..], [design_docs/subslice.md], §3.3 C).
A path is a closed expression whose value never changes ([eval_path]). [px_len px n] is the
length of the left part of a split of [n] elements, a pure function of the place type and
[n]; a split is in range when [px_len px n ≤ n] (for [EndLength k]: [k ≤ n]; a list of fewer
than [k] elements has no such split, its [px_len] exceeds its length). The place owns the
fact [px_ok px] that the value of [p] is a [usize] (the ownership of [p ◁ᵥ int_ty usize],
which owns nothing else). *)
Inductive plen := ConstLength (n: nat) | VariableLength (p: path) | EndLength (k: nat).

Definition px_len (px: plen) (n: nat) : nat :=
  match px with
  | ConstLength k => k
  | VariableLength p =>
      match eval_path p with Some (MLitV (VInt z)) => Z.to_nat z | _ => 0%nat end
  | EndLength k => if bool_decide (k ≤ n) then n - k else S n
  end.

Definition px_ok (px: plen) : Prop :=
  match px with
  | ConstLength _ | EndLength _ => True
  | VariableLength p => ∃ z, eval_path p = Some (MLitV (VInt z)) ∧ int_in_range usize z
  end.

(** The path of a split is a closed expression (as every path of a type context, whose value is
    known, [eval_path_closed]): the place programs evaluate it ([px_cnt]). *)
Definition px_closed (px: plen) : Prop :=
  match px with
  | ConstLength _ | EndLength _ => True
  | VariableLength p => Closed [] p
  end.

Lemma px_ok_closed px : px_ok px → px_closed px.
Proof. destruct px as [|p|]; [done| |done]. intros (z & Hp & _). by eapply eval_path_closed. Qed.

(** The split point is computed from the metadata of the split slice. *)
Definition px_end (px: plen) : bool := match px with EndLength _ => true | _ => false end.

(** The length of a split that is not [EndLength] does not depend on the length of the split
    list. *)
Lemma px_len_nend px n m : px_end px = false → px_len px n = px_len px m.
Proof. by destruct px. Qed.

Lemma px_len_end k n : k ≤ n → px_len (EndLength k) n = n - k.
Proof. intros. rewrite /= bool_decide_true //. Qed.

Lemma px_len_end_le k n : px_len (EndLength k) n ≤ n → k ≤ n.
Proof. rewrite /=. case_bool_decide; lia. Qed.

(** The length of a path does not depend on the length of the split list. *)
Lemma px_len_var p n m : px_len (VariableLength p) n = px_len (VariableLength p) m.
Proof. done. Qed.

(** [px_len_norm x]: the lengths [length L] of lists [L] built from [x] (by the rewrite
    lemmas of [plen_len]) as [length x] in the arguments of [px_len] in the goal, then
    [len_unify]. *)
Create HintDb plen_len.
Global Hint Rewrite @length_app @length_take @length_drop : plen_len.

(** [len_unify]: the lengths [@length A x] of the variables [x] of a type [list B] (in the
    goal and the hypotheses) at [B], for [lia] (after a [change] of the type of [x]). *)
Ltac len_unify :=
  repeat match goal with
  | H : context [@length ?A ?x] |- _ =>
      is_var x; lazymatch type of x with
      | list ?B => tryif constr_eq A B then fail else change (@length A x) with (@length B x) in H
      end
  | |- context [@length ?A ?x] =>
      is_var x; lazymatch type of x with
      | list ?B => tryif constr_eq A B then fail else change (@length A x) with (@length B x)
      end
  end.

Ltac px_len_norm x :=
  repeat match goal with
  | |- context [px_len ?px (@length ?A ?L)] =>
      tryif constr_eq L x then fail else
        (let H := fresh "Hlen" in
         assert (H: @length A L = length x) by (autorewrite with plen_len; len_unify; lia);
         rewrite H; clear H)
  end;
  len_unify.

(** * The element refinements of an array

  A part of [k] elements of a slice place seen as an array ([AsArrayLty]) is refined by the
  list of the refinements of the elements of its array refinement [r] ([arr_split]): those of the
  fields for a structured [r]; for a leaf, its current value split into the elements, and for a
  prophetic leaf the elements of its denotation and the chunks of its byte prophecy. The
  array refinement is recovered from the list ([arr_join]) given its shape ([rshape]: the shape of
  the refinements of the place type of the array, [lty_rshape]); [arr_join_split]. *)

(** The bytes [fbs] of the element [j] of an array of elements of size [sz]. *)
Definition fb_chunk (sz j: nat) (fbs: list fbyte) : list fbyte := take sz (drop (j * sz) fbs).

Definition arr_split {𝔄 k} (r: prfn (arrayₛ k 𝔄)) : list (prfn 𝔄) :=
  match r with
  | inl (PlaceIn x) => (λ y, inl (PlaceIn y)) <$> array_to_list x
  | inl (PlaceProph x₀ f fb) => imap (λ j y, inl (PlaceProph y
      (λ π, default (vπ y π) (parray_to_list (f π) !! j)) (λ π, fb_chunk (syn_bsize 𝔄) j (fb π))))
      (array_to_list x₀)
  | inr rs => parray_to_list rs
  end.

(** The element refinements of a part of value [xs] seen as an array of refinement [r]: those
    of [r], or, for a value of another length (which the part does not own), the values. *)
Definition arr_rfn {𝔄} (k: nat) (xs: list (~~𝔄)) (r: prfn (arrayₛ k 𝔄)) : list (prfn 𝔄) :=
  if decide (length xs = k) then arr_split r else (λ x, inl (PlaceIn x)) <$> xs.

(** The byte prophecy of a prophetic leaf is no longer than the size of its witness (as
    [PlaceGhostB]). *)
Definition prfn_fit {𝔄} (r: prfn 𝔄) : Prop :=
  match r with inl (PlaceProph x₀ _ fb) => ∀ π, length (fb π) ≤ syn_vbsize x₀ | _ => True end.

(** The shapes of refinements: a current value, a prophetic leaf (with a byte prophecy of the
    size of its witness), a structured refinement, any (with a byte prophecy no longer than
    its witness), a blocked leaf (a current value or a prophetic leaf). *)
Inductive rshape := RSIn | RSProph | RSStruct | RSAny | RSBlk.

Definition rshape_ok {𝔄} (sh: rshape) (r: prfn 𝔄) : Prop :=
  match sh with
  | RSIn => ∃ x, r = inl (PlaceIn x)
  | RSProph => ∃ x₀ f fb, r = inl (PlaceProph x₀ f fb) ∧ ∀ π, length (fb π) = syn_vbsize x₀
  | RSStruct => ∃ rs, r = inr rs
  | RSAny => prfn_fit r
  | RSBlk => (∃ x, r = inl (PlaceIn x)) ∨
      ∃ x₀ f fb, r = inl (PlaceProph x₀ f fb) ∧ ∀ π, length (fb π) = syn_vbsize x₀
  end.

Lemma rshape_ok_fit {𝔄} sh (r: prfn 𝔄) : rshape_ok sh r → prfn_fit r.
Proof.
  destruct sh; simpl; [by intros [? ->]| |by intros [? ->]|done|].
  - intros (x₀ & f & fb & -> & Hl) π. by rewrite Hl.
  - intros [[? ->]|(x₀ & f & fb & -> & Hl)]; [done|]. intros π. by rewrite Hl.
Qed.

(** The byte prophecy of a prophetic leaf. *)
Definition prfn_fb {𝔄} (e: prfn 𝔄) : proph (list fbyte) :=
  match e with inl (PlaceProph _ _ fb) => fb | _ => λ _, [] end.

(** The current values of the elements, if every element is refined by its current value. *)
Definition prfns_in {𝔄} (es: list (prfn 𝔄)) : option (list (~~𝔄)) :=
  mapM (λ e: prfn 𝔄, match e with inl (PlaceIn x) => Some x | _ => None end) es.

Definition arr_join {𝔄} (k: nat) (sh: rshape) (w: ~~(arrayₛ k 𝔄)) (es: list (prfn 𝔄))
    : prfn (arrayₛ k 𝔄) :=
  match sh with
  | RSIn => inl (@PlaceIn (arrayₛ k 𝔄) (parray_set k w (prfn_wit <$> es)))
  | RSProph => inl (@PlaceProph (arrayₛ k 𝔄) (parray_set k w (prfn_wit <$> es))
      (λ π, parray_set k (vπ w π) ((λ e, prfn_den e π) <$> es)) (λ π, concat ((λ e, prfn_fb e π) <$> es)))
  | RSBlk => if prfns_in es then inl (@PlaceIn (arrayₛ k 𝔄) (parray_set k w (prfn_wit <$> es)))
      else inl (@PlaceProph (arrayₛ k 𝔄) (parray_set k w (prfn_wit <$> es))
        (λ π, parray_set k (vπ w π) ((λ e, prfn_den e π) <$> es)) (λ π, concat ((λ e, prfn_fb e π) <$> es)))
  | _ => inr (parray_set k (pmap (G:=λ 𝔅, prfn 𝔅) (λ _ x, inl (PlaceIn x)) w) es)
  end.

(** * The element refinements of a slice place

  A slice place is refined by the list of the refinements of its elements ([prfn_list]): those
  of a structured refinement, and for an unblocked leaf (a part of a split slice that is a leaf
  of a slice type) its current value split into the elements. The refinement of a part of a
  split slice is recovered from the list ([slice_join]) given its shape ([rshape]): a current
  value if every element is one, and a structured refinement otherwise (at which a leaf is
  [False]); [slice_join_list]. *)
Definition prfn_list {𝔄} (r: prfn (sliceₛ 𝔄)) : list (prfn 𝔄) :=
  match r with
  | inl (PlaceIn xs) => (λ x, inl (PlaceIn x)) <$> xs
  | inl _ => []
  | inr es => es
  end.


Definition slice_join {𝔄} (sh: rshape) (es: list (prfn 𝔄)) : prfn (sliceₛ 𝔄) :=
  match sh with
  | RSIn => match prfns_in es with
      | Some xs => inl (@PlaceIn (sliceₛ 𝔄) xs)
      | None => inr es
      end
  | _ => inr es
  end.

Lemma prfns_in_fmap {𝔄} (xs: list (~~𝔄)) : prfns_in ((λ x, inl (PlaceIn x)) <$> xs) = Some xs.
Proof. induction xs as [|x xs IH]; [done|]. by rewrite /prfns_in /= -/(prfns_in _) IH. Qed.

Lemma prfns_in_Some {𝔄} (es: list (prfn 𝔄)) xs :
  prfns_in es = Some xs → es = (λ x, inl (PlaceIn x)) <$> xs.
Proof.
  revert xs. induction es as [|e es IH]; intros xs; [by intros [= <-]|].
  rewrite /prfns_in /=. destruct e as [[x|]|]; try done. simpl.
  destruct (mapM _ es) as [xs'|] eqn:E; [|done]. intros [= <-]. simpl. f_equal. by apply IH.
Qed.

Lemma slice_join_list {𝔄} sh (es: list (prfn 𝔄)) : prfn_list (slice_join sh es) = es.
Proof.
  destruct sh; try done. simpl. destruct (prfns_in es) as [xs|] eqn:E; [|done].
  by rewrite /= (prfns_in_Some es xs E).
Qed.

(** The refinements of slice places that [prfn_list] does not lose: not a prophetic leaf. *)
Definition prfn_sjok {𝔄} (r: prfn (sliceₛ 𝔄)) : Prop :=
  match r with inl (PlaceProph _ _ _) => False | _ => True end.

Lemma slice_join_sjok {𝔄} sh (es: list (prfn 𝔄)) : prfn_sjok (slice_join sh es).
Proof. destruct sh; try done. simpl. by destruct (prfns_in es). Qed.

(** The refinement of a part has the reservations and the witness of its element
    refinements. *)
Lemma slice_join_cases {𝔄} sh (es: list (prfn 𝔄)) :
  slice_join sh es = inr es ∨
  ∃ xs, es = (λ x, inl (PlaceIn x)) <$> xs ∧ slice_join sh es = inl (@PlaceIn (sliceₛ 𝔄) xs).
Proof.
  destruct sh; try (by left). simpl. destruct (prfns_in es) as [xs|] eqn:E; [|by left].
  right. exists xs. split; [by apply prfns_in_Some|done].
Qed.

Lemma prfn_rsv_slice_join {𝔄} sh (es: list (prfn 𝔄)) ζl :
  prfn_rsv (slice_join sh es) ζl ↔ prfn_rsv (𝔄:=sliceₛ 𝔄) (inr es) ζl.
Proof.
  destruct (slice_join_cases sh es) as [->|(xs & -> & ->)]; [done|].
  rewrite prfn_rsv_inl /=. split; [|done]. intros _. apply Forall_fmap, Forall_true=> x.
  by rewrite /= prfn_rsv_inl.
Qed.

Lemma prfn_wit_slice_join {𝔄} sh (es: list (prfn 𝔄)) :
  prfn_wit (slice_join sh es) = prfn_wit (𝔄:=sliceₛ 𝔄) (inr es).
Proof.
  destruct (slice_join_cases sh es) as [->|(xs & -> & ->)]; [done|].
  rewrite prfn_wit_in /= -list_fmap_compose. symmetry. rewrite -{2}(list_fmap_id xs).
  apply list_fmap_ext=> ? x _ /=. by rewrite prfn_wit_in.
Qed.

Lemma prfn_pmeta_slice_join {𝔄} sh (es: list (prfn 𝔄)) :
  prfn_pmeta (slice_join sh es) = PMLen (length es).
Proof. by rewrite /prfn_pmeta prfn_wit_slice_join -/(prfn_pmeta _) prfn_pmeta_slice. Qed.

Lemma array_len_le n m : ArrayLen n → m ≤ n → ArrayLen m.
Proof. rewrite /ArrayLen. lia. Qed.

(** The name of a drop flag ([design_docs/maybe-moved.md] §2): a ghost name, bound by
    [typed_body_dflag_new] ([typing/drop_flag.v]). *)
Notation dflag_id := gname.

(** The field types of a folded union: [fos +!! j] where it is [Some], else [tyl +!! j]. *)
Definition uftys `{!typeG Σ} {𝔄l} (tyl: typel 𝔄l) (fos: hlist (λ 𝔄, option (type 𝔄)) 𝔄l)
    : typel 𝔄l :=
  hzip_with (λ _ o ty, default ty o) fos (hlist_to_plist tyl).

Lemma uftys_hlookup `{!typeG Σ} {𝔄l} (tyl: typel 𝔄l) fos (j: fin (length 𝔄l)) :
  uftys tyl fos +!! j = default (tyl +!! j) (fos +!! j).
Proof.
  induction tyl as [|𝔄 𝔄l ty tyl IH]; [inv_fin j|]. inv_hlist fos=> o fos.
  inv_fin j; [done|]. intros j. apply IH.
Qed.

(** * Syntax of place types *)

Section lty.
  Context `{!typeG Σ}.

  Inductive lty : syn_type → Type :=
  | OfTy {𝔄} (ty: type 𝔄) : lty 𝔄
  | UniqBlocked {𝔄} (ty: type 𝔄) (κ: lft) : lty 𝔄
  | UniqLty {𝔄} (lt: lty 𝔄) (κ: lft) : lty (uniq_borₛ 𝔄)
  | OwnPtrLty {𝔄} (n: nat) (lt: lty 𝔄) : lty (boxₛ 𝔄)
  (* A struct ([u = false]) or a struct whose last field is unsized ([u = true], its tail;
     [design_docs/layout-meta-and-slices.md], §13.4). *)
  | GStructLty {𝔄l} (L: struct_layout) (u: bool) (lts: hlist lty 𝔄l)
      : lty (gstructₛ L u 𝔄l)
  | ShrBlocked {𝔄} (lt: lty 𝔄) (κ: lft) : lty 𝔄
  | SumLty {𝔄l} (EL: enum_layout) (tyl: typel 𝔄l) (i: fin (length 𝔄l))
      (lt: lty (𝔄l !!ₗ i))
      : lty (enumₛ EL 𝔄l)
  | ShrLty {𝔄} (lt: lty 𝔄) (κ: lft) : lty (at_thin_ptrₛ 𝔄)
  | OfRes {𝔄} (ty: type 𝔄) : lty 𝔄
  | ResUniqLty {𝔄} (lt: lty 𝔄) (κ: lft) : lty (uniq_borₛ 𝔄)
  | Moved {𝔄} (ty: type 𝔄) : lty 𝔄
  (* Slice places ([design_docs/layout-meta-and-slices.md], §8;
     [design_docs/slice-unfold-design.md]): any number of elements, each of place type [lt]
     (folded elements: [SliceLty (OfTy ty)]); exactly [n] elements, each of place type [lt]; a
     slice split after [px_len px] elements; an array [[ty; n]] viewed as the slice place
     [lt]. *)
  | SliceLty {𝔄} (lt: lty 𝔄) : lty (sliceₛ 𝔄)
  | ArrayLty {𝔄} (n: nat) (lt: lty 𝔄) : lty (sliceₛ 𝔄)
  | ConcatLty {𝔄} (l r: lty (sliceₛ 𝔄)) (px: plen) : lty (sliceₛ 𝔄)
  | AsSliceLty {𝔄} (n: nat) `{!ArrayLen n} (ty: type 𝔄) (lt: lty (sliceₛ 𝔄)) : lty (arrayₛ n 𝔄)
  (* An unfolded union of layout [UL] ([design_docs/union-counting.md], §3): one optional
     child per field ([None] for an invalid field); [tyl] gives the types of the invalid
     fields in the folded type ([uftys]). Its bytes are in a counting storage, whose tokens
     the valid fields hold ([union_cnode]). *)
  | UnionLty {𝔄l} (UL: union_layout) (tyl: typel 𝔄l)
      (lts: hlist (λ 𝔄, option (lty 𝔄)) 𝔄l) : lty (unionₛ UL 𝔄l)
  (* An opened subplace ([design_docs/opened-lty-nested-plan.md]) of folded type [ty] below a
     unique borrow: its contents [lt] (any place type, at an owned position for the lenders),
     with the open tokens of the keys [κl], which keep [κo] alive ([opened_node] takes [κo]
     and [κl] from the pattern [PatOpened κo κl _], [lty_pat] makes them agree). *)
  | OpenedLty {𝔄} (lt: lty 𝔄) (ty: type 𝔄) (κo: lft) (κl: list (lft * list lft)) : lty 𝔄
  (* A drop-blocked leaf ([design_docs/elaborated-drop.md], §3.1): the memory of a moved-out
     leaf [Moved ty] lent to a droppable borrow at [α] ([&uniq_droppable{α} ty]); its value and
     its byte state are those of the leaf before the borrow, and it becomes [Moved ty] once
     [α] has ended ([drop_blocked_bleaf]). *)
  | DropBlocked {𝔄} (ty: type 𝔄) (α: lft) : lty 𝔄
  (* A part of exactly [k] elements of a slice place, seen as the array place [lt] (of folded
     type [array_ty k ty]); [w] is a default array value (for the values of other
     lengths, which it does not own). *)
  | AsArrayLty {𝔄} (k: nat) `{!ArrayLen k} (ty: type 𝔄) (w: ~~(arrayₛ k 𝔄))
      (lt: lty (arrayₛ k 𝔄)) : lty (sliceₛ 𝔄)
  (* An enum of layout [EL] at the variant [j] of its value, whose payload has the place type
     [lts +!! j] ([sum_any_node]: the rest of the bytes of variant [j] and its payload; the
     place types of the other variants own nothing). Its folded type is computed from [lts].
     Only at owned positions ([lty_wfg]): it has no interpretation in [Uniq] mode nor in views,
     and its components have no opened nodes ([lty_otoks]). There is no context step into a
     component: a component is reached after a case on the variant
     ([design_docs/multi-variant-sum.md]). *)
  | SumAnyLty {𝔄l} (EL: enum_layout) (lts: hlist lty 𝔄l) : lty (enumₛ EL 𝔄l)
  (* A maybe-moved leaf ([design_docs/maybe-moved.md]): [OfTy ty] if the drop flag named [φ]
     is [true], [Moved ty] otherwise; it holds half of the token of [φ] (the flag element
     [f ◁ᵇ{φ, true} _] of [typing/drop_flag.v] holds the other half). Only at owned positions
     outside views and opened contents ([lty_wfg]), of a sized type. *)
  | MaybeMoved {𝔄} (φ: dflag_id) (ty: type 𝔄) : lty 𝔄
  (* A uniform slice place with one focused element ([design_docs/slice-unfold-design.md],
     §3.4): every element has the place type [lt] but the element [px_len px 0], which has
     [lt_x]; the element paths are those of [SliceLty lt]. *)
  | SliceAtLty {𝔄} (lt: lty 𝔄) (px: plen) (lt_x: lty 𝔄) : lty (sliceₛ 𝔄).

  Fixpoint lty_core {𝔄} (lt: lty 𝔄) : lty 𝔄 :=
    match lt in lty 𝔄 return lty 𝔄 with
    | OfTy ty => OfTy ty
    | UniqBlocked ty _ => OfTy ty
    | UniqLty lt κ => UniqLty (lty_core lt) κ
    | OwnPtrLty n lt => OwnPtrLty n (lty_core lt)
    | GStructLty L u lts => GStructLty L u (hmap (λ _ lt, lty_core lt) lts)
    | ShrBlocked lt _ => lty_core lt
    | @SumLty _ EL tyl i lt => @SumLty _ EL tyl i (lty_core lt)
    | ShrLty lt κ => ShrLty (lty_core lt) κ
    | OfRes ty => OfRes ty
    | ResUniqLty lt κ => ResUniqLty (lty_core lt) κ
    | Moved ty => Moved ty
    | SliceLty lt => SliceLty (lty_core lt)
    | ArrayLty n lt => ArrayLty n (lty_core lt)
    | ConcatLty l r px => ConcatLty (lty_core l) (lty_core r) px
    | AsSliceLty n ty lt => AsSliceLty n ty (lty_core lt)
    | UnionLty UL tyl lts => UnionLty UL tyl
        (hmap (λ _ ol, match ol with Some lt => Some (lty_core lt) | None => None end) lts)
    | OpenedLty lt ty κo κl => OpenedLty (lty_core lt) ty κo κl
    | DropBlocked ty _ => Moved ty
    | AsArrayLty k ty w lt => AsArrayLty k ty w (lty_core lt)
    | SumAnyLty EL lts => SumAnyLty EL (hmap (λ _ lt, lty_core lt) lts)
    | MaybeMoved φ ty => MaybeMoved φ ty
    | SliceAtLty lt px lt_x => SliceAtLty (lty_core lt) px (lty_core lt_x)
    end.

  Fixpoint lty_pat {𝔄} (lt: lty 𝔄) : lpat :=
    match lt with
    | OfTy _ => PatLeaf
    | UniqBlocked _ κ => PatUniqBlocked κ
    | UniqLty lt _ => PatUniq (lty_pat lt)
    | OwnPtrLty _ lt => PatOwn (lty_pat lt)
    | GStructLty _ _ lts => PatStruct (hcmap (λ _ lt, lty_pat lt) lts)
    | ShrBlocked lt κ => PatShrBlocked κ (lty_pat lt)
    | SumLty _ _ _ lt => PatSum (lty_pat lt)
    | ShrLty _ _ => PatLeaf
    | OfRes _ => PatLeaf
    | ResUniqLty lt _ => PatUniq (lty_pat lt)
    | Moved _ => PatLeaf
    | SliceLty lt => PatStruct [lty_pat lt]
    | SliceAtLty lt _ lt_x => PatStruct [lty_pat lt; lty_pat lt_x]
    | ArrayLty n lt => PatStruct (replicate n (lty_pat lt))
    | ConcatLty l r _ => PatStruct [lty_pat l; lty_pat r]
    | AsSliceLty _ _ lt => PatStruct [lty_pat lt]
    | UnionLty _ _ lts =>
        PatSum (PatStruct (hcmap (λ _ ol, match ol with Some lt => lty_pat lt | None => PatLeaf end) lts))
    | OpenedLty lt _ κo κl => PatOpened κo κl (lty_pat lt)
    | DropBlocked _ _ => PatLeaf
    | AsArrayLty _ _ _ lt => PatStruct [lty_pat lt]
    | SumAnyLty _ lts => PatSum (PatStruct (hcmap (λ _ lt, lty_pat lt) lts))
    | MaybeMoved _ _ => PatLeaf
    end.

  (** The pattern of the element [j] (of a struct or a slice place). *)
  Definition pat_nth (p: lpat) (j: nat) : lpat := default PatLeaf (pat_struct p !! j).

  (** The lifetimes kept alive by the opened nodes of a pattern ([PatOpened κo _ _]), also
      behind unique borrows (as [pat_blk_lfts]). *)
  Fixpoint pat_okeys (p: lpat) : list lft :=
    match p with
    | PatUniq p' | PatOwn p' | PatSum p' => pat_okeys p'
    | PatStruct ps =>
        (fix go ps := match ps with [] => [] | p :: ps => pat_okeys p ++ go ps end) ps
    | PatOpened κo _ p' => κo :: pat_okeys p'
    | _ => []
    end.

  Lemma pat_okeys_struct ps : pat_okeys (PatStruct ps) = concat (pat_okeys <$> ps).
  Proof.
    cbn [pat_okeys]. induction ps as [|p ps IH]; [done|]. simpl. f_equal. exact IH.
  Qed.

  (** The induction principle of patterns, with the induction hypotheses for the fields of
      structs. *)
  Lemma lpat_ind' (P: lpat → Prop) :
    P PatLeaf → (∀ α, P (PatUniqBlocked α)) → (∀ p, P p → P (PatUniq p)) →
    (∀ p, P p → P (PatOwn p)) → (∀ ps, Forall P ps → P (PatStruct ps)) →
    (∀ α p, P p → P (PatShrBlocked α p)) → (∀ p, P p → P (PatSum p)) →
    (∀ κo κl p, P p → P (PatOpened κo κl p)) →
    ∀ p, P p.
  Proof.
    intros H1 H2 H3 H4 H5 H6 H7 H8. refine (fix FIX p := match p with
      | PatLeaf => H1 | PatUniqBlocked α => H2 α | PatUniq p => H3 p (FIX p)
      | PatOwn p => H4 p (FIX p)
      | PatStruct ps => H5 ps ((fix go ps : Forall P ps := match ps with
          | [] => @List.Forall_nil _ P | p :: ps => @List.Forall_cons _ P p ps (FIX p) (go ps) end) ps)
      | PatShrBlocked α p => H6 α p (FIX p) | PatSum p => H7 p (FIX p)
      | PatOpened κo κl p => H8 κo κl p (FIX p) end).
  Qed.

  Lemma pat_okeys_blk_lfts p : pat_okeys p ⊆ pat_blk_lfts p.
  Proof.
    induction p as [|α|p IH|p IH|ps IH|α p IH|p IH|κo κl p IH] using lpat_ind';
      try set_solver.
    rewrite pat_okeys_struct pat_blk_lfts_struct.
    induction IH as [|p ps Hp _ IHps]; [done|]. simpl. intros x. rewrite !elem_of_app.
    intros [H|H]; [left; by apply Hp|right; by apply IHps].
  Qed.

  Lemma pat_okeys_uniq p : pat_okeys (pat_uniq p) ⊆ pat_okeys p.
  Proof. destruct p; try reflexivity; apply list_subseteq_nil. Qed.
  Lemma pat_okeys_own p : pat_okeys (pat_own p) ⊆ pat_okeys p.
  Proof. destruct p; try reflexivity; apply list_subseteq_nil. Qed.
  Lemma pat_okeys_sum p : pat_okeys (pat_sum p) ⊆ pat_okeys p.
  Proof. destruct p; try reflexivity; apply list_subseteq_nil. Qed.
  Lemma pat_okeys_nth p j : pat_okeys (pat_nth p j) ⊆ pat_okeys p.
  Proof.
    rewrite /pat_nth. destruct p as [| | | |ps| | | ]; try apply list_subseteq_nil.
    rewrite pat_okeys_struct /=.
    induction ps as [|p ps IH] in j |- *; [apply list_subseteq_nil|].
    destruct j as [|j]; simpl; [by apply list_subseteq_app_l|apply list_subseteq_app_r, IH].
  Qed.

  (** The keys of the opened nodes of [lt] at the pattern [p], with the lifetimes they keep
      alive: the pattern is followed as by the interpretation in [Owned] mode
      ([ltype_own_ogcp] at [c = false]), through the bodies of unique borrows, owned pointers,
      the fields of structs ([PatLeaf] when missing), sums, unions, and the parts and elements
      of slice places (the [n] elements of [ArrayLty n]); an opened node at
      [PatOpened κo κl p'] contributes [(κo, κl)]. Shared references and resolved unique
      borrows (views) have none. *)
  Fixpoint lty_otoks {𝔄} (lt: lty 𝔄) (p: lpat) {struct lt} : list (lft * list lkey) :=
    match lt with
    | UniqLty lt' _ => lty_otoks lt' (pat_uniq p)
    | OwnPtrLty _ lt' => lty_otoks lt' (pat_own p)
    | GStructLty _ _ lts =>
        concat (imap (λ j f, f (pat_nth p j)) (hcmap (λ _ lt, lty_otoks lt) lts))
    | SumLty _ _ _ lt' => lty_otoks lt' (pat_sum p)
    | UnionLty _ _ lts =>
        concat (imap (λ j f, f (pat_nth (pat_sum p) j))
          (hcmap (λ _ ol, match ol with Some lt => lty_otoks lt | None => λ _, [] end) lts))
    | ArrayLty n lt' => concat ((λ j, lty_otoks lt' (pat_nth p j)) <$> seq 0 n)
    | ConcatLty lt1 lt2 _ => lty_otoks lt1 (pat_nth p 0) ++ lty_otoks lt2 (pat_nth p 1)
    | AsSliceLty _ _ lt' | AsArrayLty _ _ _ lt' => lty_otoks lt' (pat_nth p 0)
    (* The focused element only: the other elements have no opened nodes ([lty_colok]). *)
    | SliceAtLty _ _ lt_x => lty_otoks lt_x (pat_nth p 1)
    | OpenedLty lt' _ _ _ =>
        match p with PatOpened κo κl p' => (κo, κl) :: lty_otoks lt' p' | _ => [] end
    | _ => []
    end.

  (** No opened nodes, at any pattern (the components of [SumAnyLty]). *)
  Definition lty_no_open {𝔄} (lt: lty 𝔄) : Prop := ∀ p, lty_otoks lt p = [].

  (** The keys of the fields [lts] at the patterns [ps] ([PatLeaf] when missing). *)
  Definition ltys_otoks {𝔅l} (lts: hlist lty 𝔅l) (ps: list lpat) : list (lft * list lkey) :=
    concat (imap (λ j f, f (default PatLeaf (ps !! j))) (hcmap (λ _ lt, lty_otoks lt) lts)).

  Lemma lty_otoks_struct {𝔅l} L u (lts: hlist lty 𝔅l) p :
    lty_otoks (GStructLty L u lts) p = ltys_otoks lts (pat_struct p).
  Proof. done. Qed.

  (** The keys of the optional fields [lts] of a union at the patterns [ps]. *)
  Definition ultys_otoks {𝔅l} (lts: hlist (λ 𝔅, option (lty 𝔅)) 𝔅l) (ps: list lpat)
      : list (lft * list lkey) :=
    concat (imap (λ j f, f (default PatLeaf (ps !! j)))
      (hcmap (λ _ ol, match ol with Some lt => lty_otoks lt | None => λ _, [] end) lts)).

  Lemma lty_otoks_union {𝔅l} UL tyl (lts: hlist (λ 𝔅, option (lty 𝔅)) 𝔅l) p :
    lty_otoks (UnionLty UL tyl lts) p = ultys_otoks lts (pat_struct (pat_sum p)).
  Proof. done. Qed.

  Lemma ultys_otoks_cons {𝔅 𝔅l} (ol: option (lty 𝔅)) (lts: hlist (λ 𝔅, option (lty 𝔅)) 𝔅l) ps :
    ultys_otoks (ol +:: lts) ps =
      match ol with Some lt => lty_otoks lt (default PatLeaf (head ps)) | None => [] end ++
      ultys_otoks lts (tail ps).
  Proof.
    rewrite /ultys_otoks /=. f_equal; [by destruct ps, ol|].
    f_equal. apply imap_ext=> j f _. by destruct ps.
  Qed.

  (** The keys of the fields, none of which has any. *)
  Lemma ultys_otoks_zero {𝔅l} (lts: hlist (λ 𝔅, option (lty 𝔅)) 𝔅l) ps :
    (∀ j, match lts +!! j with
          | Some lt => lty_otoks lt (default PatLeaf (ps !! fin_to_nat j)) = [] | None => True end) →
    ultys_otoks lts ps = [].
  Proof.
    induction lts as [|X Xl ol lts IH] in ps |- *; [done|]. intros H.
    rewrite ultys_otoks_cons IH.
    - have := H 0%fin. destruct ol; simpl; [|done]. rewrite app_nil_r. by destruct ps.
    - intros j. have := H (FS j). simpl. destruct (lts +!! j); [|done]. by destruct ps.
  Qed.

  Lemma ltys_otoks_nil ps : ltys_otoks +[] ps = [].
  Proof. done. Qed.

  (** As [fields_node]: the head field at the head pattern. *)
  Lemma ltys_otoks_cons {𝔅 𝔅l} (lt: lty 𝔅) (lts: hlist lty 𝔅l) ps :
    ltys_otoks (lt +:: lts) ps = lty_otoks lt (default PatLeaf (head ps)) ++ ltys_otoks lts (tail ps).
  Proof.
    rewrite /ltys_otoks /=. f_equal; [by destruct ps|].
    f_equal. apply imap_ext=> j f _. by destruct ps.
  Qed.

  (** The type of a place, once folded. (A split slice folds to its left part: the parts
      have the same folded type, which its interpretation requires.) *)
  Fixpoint lty_fold {𝔄} (lt: lty 𝔄) : type 𝔄 :=
    match lt in lty 𝔄 return type 𝔄 with
    | OfTy ty => ty
    | UniqBlocked ty _ => ty
    | UniqLty lt κ => uniq_ty κ (lty_fold lt)
    | OwnPtrLty n lt => own_ty n (lty_fold lt)
    | GStructLty L u lts => gstruct_ty L u (hmap (λ _ lt, lty_fold lt) lts)
    | ShrBlocked lt _ => lty_fold lt
    | @SumLty _ EL tyl i lt => @enum_ty _ _ _ EL (hlist_set tyl i (lty_fold lt))
    | ShrLty lt κ => shr_ty κ (lty_fold lt)
    | OfRes ty => ty
    | ResUniqLty lt κ => uniq_ty κ (lty_fold lt)
    | Moved ty => ty
    | SliceLty lt => slice_ty (lty_fold lt)
    | SliceAtLty lt _ _ => slice_ty (lty_fold lt)
    | ArrayLty _ lt => slice_ty (lty_fold lt)
    | ConcatLty l _ _ => lty_fold l
    | AsSliceLty n ty _ => array_ty n ty
    | UnionLty UL tyl lts => union_ty UL (uftys tyl
        (hmap (λ _ ol, match ol with Some lt => Some (lty_fold lt) | None => None end) lts))
    | OpenedLty _ ty _ _ => ty
    | DropBlocked ty _ => ty
    | AsArrayLty _ ty _ _ => slice_ty ty
    | SumAnyLty EL lts => enum_ty EL (hmap (λ _ lt, lty_fold lt) lts)
    | MaybeMoved _ ty => ty
    end.

  (** The shape of the refinements of a place ([lty_rfn_lshape]): the current value of an
      unblocked leaf, a prophetic blocked leaf, a structured refinement of a compound place;
      any for a sum or a union (whose refinement is a constant at another variant). *)
  Fixpoint lty_rshape {𝔄} (lt: lty 𝔄) : rshape :=
    match lt with
    | OfTy _ | ShrLty _ _ | OfRes _ | Moved _ | DropBlocked _ _ | MaybeMoved _ _ => RSIn
    | UniqBlocked _ _ => RSBlk
    | ShrBlocked lt' _ | OpenedLty lt' _ _ _ => lty_rshape lt'
    | SumLty _ _ _ _ | UnionLty _ _ _ => RSAny
    | _ => RSStruct
    end.

  (** The refinement [r] has the shape of the refinements of [lt]. *)
  Definition prfn_lshape {𝔄} (lt: lty 𝔄) (r: prfn 𝔄) : Prop := rshape_ok (lty_rshape lt) r.

  (** The size in bytes is determined by the syntactic type. *)
  Definition lty_size {𝔄} (lt: lty 𝔄) : nat := syn_bsize 𝔄.
  (** So is the alignment. *)
  Definition lty_align {𝔄} (lt: lty 𝔄) : nat := syn_align 𝔄.

  (** Leaves (unblocked, blocked or shared-blocked). *)
  Definition lty_leafb {𝔄} (lt: lty 𝔄) : bool :=
    match lt with OfTy _ | UniqBlocked _ _ | ShrBlocked _ _ => true | _ => false end.

  (** An unblocked leaf [OfTy ty] (the contents of a shared-blocked leaf). *)
  Definition lty_ofty {𝔄} (lt: lty 𝔄) : bool := if lt is OfTy _ then true else false.

  Lemma lty_ofty_case {𝔄} (lt: lty 𝔄) : (∃ ty, lt = OfTy ty) ∨ lty_ofty lt = false.
  Proof. destruct lt; try (by right). left. by eexists. Qed.

  (** The leaves interpreted as leaves of their folded types: the leaves but the shared-blocked
      compound places. *)
  Definition lty_ileafb {𝔄} (lt: lty 𝔄) : bool :=
    match lt with ShrBlocked lt' _ => lty_ofty lt' | _ => lty_leafb lt end.

  (** The referents of nested unique borrows whose views keep a guard of the token of the
      borrow ([view_uniq]): the unblocked leaves, whose body in [Uniq] mode is not a compound
      body (that of a blocked or shared-blocked leaf is,
      [uniq_blocked_uniq], [shr_blocked_uniq]). *)
  Definition lty_tokleafb {𝔄} (lt: lty 𝔄) : bool := lty_ofty lt.

  (** The whole referents of resolved unique borrows ([ResUniqLty lt κ']), and what the node of
      the borrow keeps of its body ([res_upers]): an unblocked leaf or a shared reference keeps
      the shared view of its value, the observation of the resolution and the persistent
      component of the body ([Some true], the resolved disjunct of the resolved ownership of
      [&uniq{κ'} ty]); a compound referent keeps the observation of the resolution at the
      denotation of its refinement ([Some false]); the other leaves are
      never whole referents of a resolved borrow ([None]: the node is [False]). *)
  Definition lty_ruleaf {𝔄} (lt: lty 𝔄) : option bool :=
    match lt with
    | OfTy _ | ShrLty _ _ => Some true
    | UniqBlocked _ _ | OfRes _ | ResUniqLty _ _ | Moved _ | DropBlocked _ _
    | MaybeMoved _ _ => None
    | ShrBlocked lt' _ => if lty_ofty lt' then None else Some false
    | _ => Some false
    end.

  (** The slice place types ([lty_sshape] of [typing/lpath.v]), as a boolean. *)
  Fixpoint lty_sshapeb {𝔄} (lt: lty 𝔄) : bool :=
    match lt with
    | SliceLty _ | ArrayLty _ _ | SliceAtLty _ _ _ => true
    | AsArrayLty k _ _ _ => bool_decide (0 < k)
    | ConcatLty lt1 lt2 _ => lty_sshapeb lt1 && lty_sshapeb lt2
    | _ => false
    end.

  (** The last field of a struct is a slice place type. *)
  Fixpoint ltys_lsshapeb {𝔅l} (lts: hlist lty 𝔅l) : bool :=
    match lts with
    | +[] => false
    | lt +:: lts' => match lts' with +[] => lty_sshapeb lt | _ => ltys_lsshapeb lts' end
    end.

  (** The unsized compound places that are shared as a whole at a fat position
      ([shrblk_facts]): the slice place types, and the structs with an unsized tail whose last
      field is one. *)
  Definition lty_ushapeb {𝔄} (lt: lty 𝔄) : bool :=
    match lt with
    | GStructLty _ u lts => u && ltys_lsshapeb lts
    | _ => lty_sshapeb lt
    end.

  Lemma lty_sshapeb_ushapeb {𝔄} (lt: lty 𝔄) : lty_sshapeb lt = true → lty_ushapeb lt = true.
  Proof. by destruct lt. Qed.

  (** The places whose interpretation depends on the flag of a fat position
      ([ltype_own_ogcp]): the leaves, the structs with an unsized tail whose last field is
      one (the tail of a fat position is at a fat position,
      [design_docs/layout-meta-and-slices.md] §13.5), and the shared-blocked places of
      [lty_ushapeb] (unsized only at a fat position, [shrblk_facts]). *)
  Fixpoint lty_fatb {𝔄} (lt: lty 𝔄) : bool :=
    match lt with
    | OfTy _ | UniqBlocked _ _ | MaybeMoved _ _ => true
    | ShrBlocked lt' _ => lty_ofty lt' || lty_ushapeb lt'
    | GStructLty _ u lts => u && (fix go {𝔅l} (lts: hlist lty 𝔅l) : bool :=
        match lts with
        | +[] => false
        | lt +:: lts' => match lts' with +[] => lty_fatb lt | _ => go lts' end
        end) _ lts
    (* An opened node is transparent. *)
    | OpenedLty lt' _ _ _ => lty_fatb lt'
    | _ => false
    end.

  Lemma lty_sshapeb_fatb {𝔄} (lt: lty 𝔄) : lty_sshapeb lt = true → lty_fatb lt = false.
  Proof. by destruct lt. Qed.

  (** The induction principle, with the induction hypotheses for the fields of
      structs. *)
  Lemma lty_ind' (P : ∀ 𝔄, lty 𝔄 → Prop) :
    (∀ 𝔄 (ty: type 𝔄), P _ (OfTy ty)) →
    (∀ 𝔄 (ty: type 𝔄) κ, P _ (UniqBlocked ty κ)) →
    (∀ 𝔄 (lt: lty 𝔄) κ, P _ lt → P _ (UniqLty lt κ)) →
    (∀ 𝔄 n (lt: lty 𝔄), P _ lt → P _ (OwnPtrLty n lt)) →
    (∀ 𝔄l L u (lts: hlist lty 𝔄l), HForall P lts → P _ (GStructLty L u lts)) →
    (∀ 𝔄 (lt: lty 𝔄) κ, P _ lt → P _ (ShrBlocked lt κ)) →
    (∀ 𝔄l EL (tyl: typel 𝔄l) i (lt: lty (𝔄l !!ₗ i)), P _ lt →
      P _ (SumLty EL tyl i lt)) →
    (∀ 𝔄 (lt: lty 𝔄) κ, P _ lt → P _ (ShrLty lt κ)) →
    (∀ 𝔄 (ty: type 𝔄), P _ (OfRes ty)) →
    (∀ 𝔄 (lt: lty 𝔄) κ, P _ lt → P _ (ResUniqLty lt κ)) →
    (∀ 𝔄 (ty: type 𝔄), P _ (Moved ty)) →
    (∀ 𝔄 (lt: lty 𝔄), P _ lt → P _ (SliceLty lt)) →
    (∀ 𝔄 n (lt: lty 𝔄), P _ lt → P _ (ArrayLty n lt)) →
    (∀ 𝔄 (l r: lty (sliceₛ 𝔄)) px, P _ l → P _ r → P _ (ConcatLty l r px)) →
    (∀ 𝔄 n `{!ArrayLen n} (ty: type 𝔄) (lt: lty (sliceₛ 𝔄)), P _ lt → P _ (AsSliceLty n ty lt)) →
    (∀ 𝔄l UL (tyl: typel 𝔄l) (lts: hlist (λ 𝔄, option (lty 𝔄)) 𝔄l),
      HForall (λ _ ol, ∀ lt, ol = Some lt → P _ lt) lts → P _ (UnionLty UL tyl lts)) →
    (∀ 𝔄 (lt: lty 𝔄) ty κo κl, P _ lt → P _ (OpenedLty lt ty κo κl)) →
    (∀ 𝔄 (ty: type 𝔄) α, P _ (DropBlocked ty α)) →
    (∀ 𝔄 k `{!ArrayLen k} (ty: type 𝔄) w (lt: lty (arrayₛ k 𝔄)), P _ lt →
      P _ (AsArrayLty k ty w lt)) →
    (∀ 𝔄l EL (lts: hlist lty 𝔄l), HForall P lts → P _ (SumAnyLty EL lts)) →
    (* A maybe-moved leaf, from the two leaves it may be. *)
    (∀ 𝔄 φ (ty: type 𝔄), P _ (OfTy ty) → P _ (Moved ty) → P _ (MaybeMoved φ ty)) →
    (∀ 𝔄 (lt: lty 𝔄) px (lt_x: lty 𝔄), P _ lt → P _ lt_x → P _ (SliceAtLty lt px lt_x)) →
    ∀ 𝔄 (lt: lty 𝔄), P _ lt.
  Proof.
    intros H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22.
    refine (fix FIX 𝔄 lt := match lt with
      | OfTy ty => H1 _ ty | UniqBlocked ty κ => H2 _ ty κ
      | UniqLty lt κ => H3 _ lt κ (FIX _ lt) | OwnPtrLty n lt => H4 _ n lt (FIX _ lt)
      | GStructLty L u lts => H5 _ L u lts ((fix go {𝔄l} (lts: hlist lty 𝔄l) : HForall P lts :=
          match lts with +[] => HForall_nil _ | lt +:: lts' => HForall_cons _ _ _ (FIX _ lt) (go lts') end) _ lts)
      | ShrBlocked lt κ => H6 _ lt κ (FIX _ lt) | @SumLty _ EL tyl i lt => H7 _ EL tyl i lt (FIX _ lt)
      | ShrLty lt κ => H8 _ lt κ (FIX _ lt) | OfRes ty => H9 _ ty
      | ResUniqLty lt κ => H10 _ lt κ (FIX _ lt) | Moved ty => H11 _ ty
      | SliceLty lt => H12 _ lt (FIX _ lt) | ArrayLty n lt => H13 _ n lt (FIX _ lt)
      | ConcatLty l r px => H14 _ l r px (FIX _ l) (FIX _ r)
      | AsSliceLty n ty lt => H15 _ n _ ty lt (FIX _ lt)
      | UnionLty UL tyl lts => H16 _ UL tyl lts ((fix go {𝔄l} (lts: hlist (λ 𝔄, option (lty 𝔄)) 𝔄l)
          : HForall (λ _ ol, ∀ lt, ol = Some lt → P _ lt) lts :=
          match lts with
          | +[] => HForall_nil _
          | ol +:: lts' => HForall_cons _ _ _
              (match ol return ∀ lt, ol = Some lt → P _ lt with
               | Some lt0 => λ lt e, match e in _ = ol'
                   return match ol' with Some lt' => P _ lt' | None => True end with
                   | eq_refl => FIX _ lt0 end
               | None => λ lt e, False_rect _ (match e in _ = ol'
                   return match ol' with Some _ => False | None => True end with
                   | eq_refl => I end)
               end) (go lts')
          end) _ lts)
      | OpenedLty lt ty κo κl => H17 _ lt ty κo κl (FIX _ lt)
      | DropBlocked ty α => H18 _ ty α
      | AsArrayLty k ty w lt => H19 _ k _ ty w lt (FIX _ lt)
      | SumAnyLty EL lts => H20 _ EL lts ((fix go {𝔄l} (lts: hlist lty 𝔄l) : HForall P lts :=
          match lts with +[] => HForall_nil _ | lt +:: lts' => HForall_cons _ _ _ (FIX _ lt) (go lts') end) _ lts)
      | MaybeMoved φ ty => H21 _ φ ty (H1 _ ty) (H11 _ ty)
      | SliceAtLty lt px lt_x => H22 _ lt px lt_x (FIX _ lt) (FIX _ lt_x)
      end).
  Qed.

  Lemma ltys_otoks_app {𝔅l ℭl} (lts: hlist lty 𝔅l) (lts': hlist lty ℭl) ps :
    ltys_otoks (lts h++ lts') ps = ltys_otoks lts (take (length 𝔅l) ps) ++
      ltys_otoks lts' (drop (length 𝔅l) ps).
  Proof.
    induction lts as [|??? lts IH] in ps |- *; [done|].
    destruct ps as [|p ps]; rewrite /= !ltys_otoks_cons /= IH /=; by rewrite ?take_nil ?drop_nil app_assoc.
  Qed.

  (** At [PatLeaf], there are no opened nodes. *)
  Lemma lty_otoks_leaf {𝔄} (lt: lty 𝔄) : lty_otoks lt PatLeaf = [].
  Proof.
    induction lt using lty_ind'; try (simpl; rewrite ?IHlt ?IHlt1 ?IHlt2; done).
    - rewrite lty_otoks_struct /=.
      induction H as [|?? lt lts Hlt _ IH]; [done|]. by rewrite ltys_otoks_cons /= Hlt IH.
    - simpl. induction (seq 0 n) as [|j js IHj]; [done|]. by rewrite /= IHj /pat_nth /= IHlt.
    - rewrite lty_otoks_union /=. clear tyl.
      induction H as [|?? ol lts Hol _ IH]; [done|]. rewrite ultys_otoks_cons /= IH.
      destruct ol as [lt|]; [by rewrite (Hol lt eq_refl)|done].
  Qed.

  (** The lifetimes of the keys are those of the opened nodes of the pattern. *)
  Lemma lty_otoks_okeys {𝔄} (lt: lty 𝔄) p : (lty_otoks lt p).*1 ⊆ pat_okeys p.
  Proof.
    induction lt as [| |𝔄 lt κ IH|𝔄 n lt IH|𝔄l L u lts IH| |𝔄l EL tyl i lt IH|𝔄 lt κ IH| |𝔄 lt κ IH| | |𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2|𝔄 n Hn ty lt IH|𝔄l UL tyl ults IHu|𝔄 lt ty κo κl IH| |Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX] in p |- *
      using lty_ind'; try (simpl; apply list_subseteq_nil).
    - etrans; [apply IH|apply pat_okeys_uniq].
    - etrans; [apply IH|apply pat_okeys_own].
    - rewrite lty_otoks_struct.
      assert (∀ ps, (ltys_otoks lts ps).*1 ⊆ concat (pat_okeys <$> ps)) as Hg.
      { induction IH as [|?? lt lts Hlt _ IHl]; intros ps; [apply list_subseteq_nil|].
        rewrite ltys_otoks_cons.
        destruct ps as [|p' ps]; simpl; rewrite fmap_app; apply list_subseteq_app_iff_l; split.
        + rewrite lty_otoks_leaf. apply list_subseteq_nil.
        + apply IHl.
        + apply list_subseteq_app_l, Hlt.
        + apply list_subseteq_app_r, IHl. }
      etrans; [apply Hg|]. destruct p; try (simpl; apply list_subseteq_nil).
      by rewrite pat_okeys_struct.
    - etrans; [apply IH|apply pat_okeys_sum].
    - simpl. induction (seq 0 n) as [|j js IHj]; [apply list_subseteq_nil|].
      rewrite /= fmap_app. apply list_subseteq_app_iff_l. split; [|done].
      etrans; [apply IH|apply pat_okeys_nth].
    - simpl. rewrite fmap_app. apply list_subseteq_app_iff_l.
      split; (etrans; [first [apply IH1|apply IH2]|apply pat_okeys_nth]).
    - etrans; [apply IH|apply pat_okeys_nth].
    - rewrite lty_otoks_union.
      assert (∀ ps, (ultys_otoks ults ps).*1 ⊆ concat (pat_okeys <$> ps)) as Hg.
      { clear tyl. induction IHu as [|?? ol lts' Hol _ IHl]; intros ps; [apply list_subseteq_nil|].
        rewrite ultys_otoks_cons.
        destruct ol as [lt|]; destruct ps as [|p' ps]; simpl.
        + rewrite lty_otoks_leaf /=. apply IHl.
        + rewrite fmap_app. apply list_subseteq_app_iff_l.
          split; [apply list_subseteq_app_l, (Hol lt eq_refl)|apply list_subseteq_app_r, IHl].
        + apply IHl.
        + apply list_subseteq_app_r, IHl. }
      etrans; [apply Hg|]. destruct p as [| | | | | |q| ]; try (simpl; apply list_subseteq_nil).
      destruct q as [| | | |ps| | | ]; cbn [pat_sum pat_struct]; try (simpl; apply list_subseteq_nil).
      change (pat_okeys (PatSum (PatStruct ps))) with (pat_okeys (PatStruct ps)).
      by rewrite pat_okeys_struct.
    - destruct p; try (simpl; apply list_subseteq_nil). simpl. by apply list_subseteq_skip.
    - etrans; [apply IHa|apply pat_okeys_nth].
    - etrans; [apply IHX|apply pat_okeys_nth].
  Qed.

  (** A pattern without blocked lifetimes has no opened nodes. *)
  Lemma lty_otoks_nil {𝔄} (lt: lty 𝔄) p : pat_blk_lfts p = [] → lty_otoks lt p = [].
  Proof.
    intros Hp. have Hk := lty_otoks_okeys lt p. have Hb := pat_okeys_blk_lfts p.
    rewrite Hp in Hb. apply list_nil_subseteq in Hb. rewrite Hb in Hk.
    apply list_nil_subseteq in Hk. by apply fmap_nil_inv in Hk.
  Qed.

  Lemma lty_size_fold {𝔄} (lt: lty 𝔄) : lty_size lt = ty_bsize (lty_fold lt).
  Proof. by rewrite ty_bsize_eq. Qed.

  Lemma lty_size_ty {𝔄} (lt: lty 𝔄) (ty: type 𝔄) : lty_size lt = ty_bsize ty.
  Proof. by rewrite ty_bsize_eq. Qed.

  (** The folded type of a sum place whose payload is the leaf of its variant. *)
  (** The pattern of the payload of variant [j] of an enum at any variant. *)
  Lemma pat_nth_sumany {EL 𝔄l} (lts: hlist lty 𝔄l) (j: fin (length 𝔄l)) :
    pat_nth (pat_sum (lty_pat (SumAnyLty EL lts))) j = lty_pat (lts +!! j).
  Proof. by rewrite /pat_nth /= hcmap_lookup. Qed.

  Lemma lty_fold_sum_ofty {EL 𝔄l} (tyl: typel 𝔄l) i :
    lty_fold (SumLty EL tyl i (OfTy (tyl +!! i))) = enum_ty EL tyl.
  Proof. by rewrite /= hlist_set_hlookup. Qed.

  Lemma lty_size_sum_ofty {EL 𝔄l} (tyl: typel 𝔄l) i :
    lty_size (SumLty EL tyl i (OfTy (tyl +!! i))) = ty_bsize (enum_ty EL tyl).
  Proof. by rewrite lty_size_fold lty_fold_sum_ofty. Qed.

  (** The parts of the split slices of [lt] have the same folded type, and the slice place of
      an array folds to the slice of its element type (the condition of simplicity of slice
      places, [lty_uok], for unblocking). *)
  Fixpoint lty_feq {𝔄} (lt: lty 𝔄) : Prop :=
    match lt with
    | OwnPtrLty _ lt | SumLty _ _ _ lt | SliceLty lt | ArrayLty _ lt => lty_feq lt
    | UnionLty _ _ lts =>
        foldr and True (hcmap (λ _ ol, match ol with Some lt => lty_feq lt | None => True end) lts)
    | GStructLty _ _ lts => (fix go {𝔅l} (lts: hlist lty 𝔅l) : Prop :=
        match lts with +[] => True | lt +:: lts' => lty_feq lt ∧ go lts' end) _ lts
    | ConcatLty lt1 lt2 _ | SliceAtLty lt1 _ lt2 => lty_feq lt1 ∧ lty_feq lt2 ∧ lty_fold lt1 = lty_fold lt2
    | AsSliceLty _ ty lt => lty_feq lt ∧ lty_fold lt = slice_ty ty
    | AsArrayLty k ty _ lt => lty_feq lt ∧ lty_fold lt = array_ty k ty
    | _ => True
    end.

  (** The facts recorded by the [Uniq] interpretation of a compound place: the fold
      equations of the slice places ([AsSliceLty], [ArrayLty], [ConcatLty]) and of a struct
      with an unsized tail. *)
  Definition lty_ufeq {𝔄} (lt: lty 𝔄) : Prop :=
    match lt with
    | AsSliceLty _ _ _ | SliceLty _ | ArrayLty _ _ | ConcatLty _ _ _ | AsArrayLty _ _ _ _
    | SliceAtLty _ _ _ => lty_feq lt
    | GStructLty _ u _ => if u then lty_feq lt else True
    | _ => True
    end.

  (** The compound places: their interpretation in [Uniq] mode is a compound body
      ([cpd_own], [lty_is_cpd]). *)
  Definition lty_cpdb {𝔄} (lt: lty 𝔄) : bool :=
    match lt with
    | GStructLty _ _ _ | OwnPtrLty _ _ | UniqLty _ _ | SumLty _ _ _ _
    | SliceLty _ | ArrayLty _ _ | ConcatLty _ _ _ | AsSliceLty _ _ _
    | OpenedLty _ _ _ _ | AsArrayLty _ _ _ _ | UnionLty _ _ _ | SumAnyLty _ _ | SliceAtLty _ _ _ => true
    | ShrBlocked lt' _ => negb (lty_ofty lt')
    | _ => false
    end.

  (** The value [x] is of the variants of the sums of [lt]. This is the information that
      the place type of the referent of a shared reference ([ShrLty]) carries beyond its
      folded type: the referent does not change, so a case analysis below a shared
      reference can record the variant. It also carries the equations of the folded types
      of the slice places ([ConcatLty]: the two parts have the same folded type;
      [AsSliceLty n ty lt]: [lt] folds to [slice_ty ty]), which the shared views of the slice
      steps need ([shr_pctx_view] of [place_pshr.v]). *)
  Fixpoint lty_vin {𝔄} (lt: lty 𝔄) : ~~𝔄 → Prop :=
    match lt in lty 𝔄 return ~~𝔄 → Prop with
    | OfTy _ | UniqBlocked _ _ | OfRes _ | Moved _ | DropBlocked _ _
    | MaybeMoved _ _ => λ _, True
    | ShrBlocked lt _ => lty_vin lt
    | UniqLty lt _ | ResUniqLty lt _ => λ x, lty_vin lt (uniq_bor_current x)
    | OwnPtrLty _ lt => λ x, lty_vin lt x.2
    | GStructLty _ _ lts => λ x,
        (fix go {𝔅l} (lts: hlist lty 𝔅l) : plist (~~) 𝔅l → Prop :=
           match lts with
           | +[] => λ _, True
           | lt +:: lts' => λ xs, lty_vin lt (phd xs) ∧ go lts' (ptl xs)
           end) _ lts x
    | SumLty _ _ i lt => λ x,
        match psum_proj i x with Some y => lty_vin lt y | None => False end
    | ShrLty lt _ => λ x, lty_vin lt (snd x)
    | SliceLty lt => λ xs, Forall (lty_vin lt) xs
    | SliceAtLty lt px lt_x => λ xs, px_ok px ∧ px_len px 0 < length xs ∧
        lty_fold lt_x = lty_fold lt ∧ ∀ j x, xs !! j = Some x → if decide (j = px_len px 0) then lty_vin lt_x x else lty_vin lt x
    | ArrayLty n lt => λ xs, length xs = n ∧ Forall (lty_vin lt) xs
    | ConcatLty l r px => λ xs, px_ok px ∧ px_len px (length xs) ≤ length xs ∧ lty_fold l = lty_fold r ∧
        lty_vin l (take (px_len px (length xs)) xs) ∧ lty_vin r (drop (px_len px (length xs)) xs)
    | AsSliceLty n ty lt => λ xs, lty_fold lt = slice_ty ty ∧ lty_vin lt (array_to_list xs)
    (* An unfolded union below a shared reference: the valid fields are valid entries, at
       which the value is in their place types (the referent does not change); the other
       fields may be valid or not. *)
    | UnionLty _ _ lts => λ x,
        (fix go {𝔅l} (lts: hlist (λ 𝔅, option (lty 𝔅)) 𝔅l) : plist (λ 𝔅, option (~~𝔅)) 𝔅l → Prop :=
           match lts with
           | +[] => λ _, True
           | ol +:: lts' => λ xs,
               match ol, phd xs with
               | Some lt, Some y => lty_vin lt y
               | Some _, None => False
               | None, _ => True
               end ∧ go lts' (ptl xs)
           end) _ lts x.2
    (* A part of a slice place seen as an array: nonempty, of sized elements (the guard of its
       bytes is made from those of its elements, [shr_view_array_of_elems] of [place_pshr.v]). *)
    | @AsArrayLty 𝔄' k _ ty w lt => λ xs, 0 < k ∧ syn_sized 𝔄' ∧ length xs = k ∧
        lty_fold lt = array_ty k ty ∧ lty_vin lt (parray_set k w xs)
    (* No opened node below a shared reference, nor an enum at any variant (owned positions
       only). *)
    | OpenedLty _ _ _ _ | SumAnyLty _ _ => λ _, False
    end.

  (** [lty_vin] at the current value of a refinement (of a leaf). *)
  Definition prfn_vin {𝔄} (P: ~~𝔄 → Prop) (r: prfn 𝔄) : Prop :=
    match r with inl (PlaceIn x) => P x | _ => True end.
End lty.
(** A struct: a [GStructLty] at [u = false]. *)
Notation StructLty L lts := (GStructLty L false lts).
Global Arguments lty_ind' {_ _} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _.

(** The case analysis of the contents of a shared-blocked node in the goal: an unblocked leaf
    (substituted), or a compound place ([lty_ofty lt = false], rewritten). *)
Ltac shrblk_case :=
  lazymatch goal with |- context [lty_ofty ?lt] =>
    let Hn := fresh "Hn" in let ty := fresh "ty" in
    destruct (lty_ofty_case lt) as [[ty ->]|Hn]; [simpl|rewrite Hn /=] end.

(** * Interpretation *)

Section ltype_own.
  Context `{!typeG Σ}.
  Implicit Types (bπ: proph (list fbyte)) (tπ: proph btree) (fbs: list fbyte).

  (** ** Metadata observations ([design_docs/byte-prophecies.md], §10.5)

      The denotation of a refinement has the metadata of its witness. This is pure for a
      sized type and for the current value of a leaf; for a blocked leaf at a fat position
      ([uniq_blocked_fat_owned_b], [uniq_blocked_uniq]) and for a compound place in [Uniq] mode ([cpd_own]) it
      is stored, as it comes from the constraint of a prophecy variable. *)
  Definition place_rfn_mobs {𝔄} (lr: place_rfn 𝔄) : iProp Σ :=
    ⟨π, sem_pmeta (place_rfn_den lr π) = syn_pmeta (place_rfn_wit lr)⟩.
  Definition prfn_mobs {𝔄} (r: prfn 𝔄) : iProp Σ :=
    ⟨π, sem_pmeta (prfn_den r π) = prfn_pmeta r⟩.

  Global Instance place_rfn_mobs_persistent {𝔄} (lr: place_rfn 𝔄) : Persistent (place_rfn_mobs lr).
  Proof. rewrite /place_rfn_mobs. apply _. Qed.
  Global Instance place_rfn_mobs_timeless {𝔄} (lr: place_rfn 𝔄) : Timeless (place_rfn_mobs lr).
  Proof. rewrite /place_rfn_mobs. apply _. Qed.
  Global Instance prfn_mobs_persistent {𝔄} (r: prfn 𝔄) : Persistent (prfn_mobs r).
  Proof. rewrite /prfn_mobs. apply _. Qed.
  Global Instance prfn_mobs_timeless {𝔄} (r: prfn 𝔄) : Timeless (prfn_mobs r).
  Proof. rewrite /prfn_mobs. apply _. Qed.

  Lemma prfn_mobs_inl {𝔄} (lr: place_rfn 𝔄) : prfn_mobs (inl lr) ⊣⊢ place_rfn_mobs lr.
  Proof. by rewrite /prfn_mobs /place_rfn_mobs prfn_den_inl prfn_pmeta_inl. Qed.

  Lemma place_rfn_mobs_in {𝔄} (x: ~~𝔄) : ⊢ place_rfn_mobs (PlaceIn x).
  Proof. iApply proph_obs_true=> π. by rewrite /= sem_pmeta_vπ. Qed.

  Lemma place_rfn_mobs_sized {𝔄} (lr: place_rfn 𝔄) : syn_sized 𝔄 → ⊢ place_rfn_mobs lr.
  Proof. intros ?. iApply proph_obs_true=> π. by rewrite sem_pmeta_sized // syn_pmeta_sized. Qed.

  Lemma prfn_mobs_sized {𝔄} (r: prfn 𝔄) : syn_sized 𝔄 → ⊢ prfn_mobs r.
  Proof. intros ?. iApply proph_obs_true=> π. by rewrite sem_pmeta_sized // prfn_pmeta_sized. Qed.

  Lemma place_rfn_mobs_sized_sep {𝔄} `{!Sized 𝔄} (lr: place_rfn 𝔄) (P: iProp Σ) :
    place_rfn_mobs lr ∗ P ⊣⊢ P.
  Proof. iSplit; [by iIntros "[_ $]"|]. iIntros "$". by iApply place_rfn_mobs_sized. Qed.

  Lemma prfn_mobs_in {𝔄} (x: ~~𝔄) : ⊢ prfn_mobs (inl (PlaceIn x)).
  Proof. rewrite prfn_mobs_inl. iApply place_rfn_mobs_in. Qed.

  Lemma prfn_mobs_vπ_b {𝔄} (r: prfn 𝔄) (x: ~~𝔄) :
    (∀ π, prfn_den r π = vπ x π) → prfn_pmeta r = syn_pmeta x → ⊢ prfn_mobs r.
  Proof.
    intros Hd Hpm. iApply proph_obs_true=> π.
    by rewrite Hd sem_pmeta_vπ Hpm.
  Qed.

  (** The observation for a new refinement, from the premise of the closers
      ([design_docs/constrained-prophecies.md]). *)
  Lemma prfn_mobs_change {𝔄} (r r': prfn 𝔄) :
    prfn_pmeta r' = prfn_pmeta r →
    ⟨π, sem_pmeta (prfn_den r' π) = sem_pmeta (prfn_den r π)⟩ -∗ prfn_mobs r -∗ prfn_mobs r'.
  Proof.
    iIntros (Hpm) "H O". rewrite /prfn_mobs Hpm.
    iDestruct (proph_obs_and with "H O") as "O". iApply (proph_obs_impl with "O").
    by intros π [-> ->].
  Qed.

  (** ** Leaves in [Uniq] mode *)

  (** A leaf in [Uniq] mode: the body of a unique borrow at the value [x] of the leaf, which has
      the metadata of the refinement (for a slice, the fixed length of the borrow, a valid
      length; as [cpd_meta] for a compound place), so that the pointer to it has the metadata of the
      refinement ([uniq_node]). *)
  Definition ofty_uniq {𝔄} (κ: lft) (ξi: positive) (ty: type 𝔄) (lr: place_rfn 𝔄)
      (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    ∃ x idx, place_rfn_rel lr x ∗ ⌜syn_pmeta x = syn_pmeta (place_rfn_wit lr) ∧ pm_valid (syn_pmeta x)⌝ ∗
      uniq_body ty x ξi d g idx κ tid l.

  (** The shared view of a leaf: the current value of the leaf (the witness of its
      refinement) shared at [κ'] (a guard of its bytes and its sharing predicate), the view of
      [shr_blocked_uniq]. It is persistent. *)
  Definition shr_lview {𝔄} (κ': lft) (ty: type 𝔄) (lr: place_rfn 𝔄) (d g: nat)
      (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    vbytes_shr κ' (g+1) ty l (place_rfn_wit lr) ∗ ty.(ty_shr) κ' (place_rfn_wit lr) d g tid.

  Global Instance shr_lview_persistent {𝔄} κ' (ty: type 𝔄) lr d g tid l :
    Persistent (shr_lview κ' ty lr d g tid l).
  Proof. apply _. Qed.

  (** ** Bytes at a backend ([typing/bytes_backend.v])

      The byte-indexed interpretation is parameterized by the backend [bk] of its bytes
      ([design_docs/union-counting.md], §3.1): [[]] for the bytes in memory, [γ :: bk] for the
      tokens of the counting storage [γ] of an unfolded union, which stores its bytes at [bk].
      The byte owners use [bkfrz] (frozen bytes) and [bkmt] (plain bytes), which are the
      memory predicates [bytes_frz] and [↦b] at [[]]. *)
  Definition bkfrz {𝔄} (bk: bkend) (ty: type 𝔄) (l: thin_ptr) (x: ~~𝔄) (fbs: list fbyte) : iProp Σ :=
    match bk with [] => bytes_frz ty l x fbs | _ :: _ => bytes_frz_b bk ty l x fbs end.
  Definition bkmt (bk: bkend) (l: thin_ptr) (bs: list abyte) : iProp Σ :=
    match bk with [] => l ↦b bs | _ :: _ => bkbytes bk l bs end.

  Lemma bkfrz_b {𝔄} bk (ty: type 𝔄) l x fbs : bkfrz bk ty l x fbs ⊣⊢ bytes_frz_b bk ty l x fbs.
  Proof. destruct bk; [by rewrite bytes_frz_b_nil|done]. Qed.
  Lemma bkmt_b bk l bs : bkmt bk l bs ⊣⊢ bkbytes bk l bs.
  Proof. destruct bk; [by rewrite bkbytes_nil|done]. Qed.
  Global Instance bkfrz_timeless {𝔄} bk (ty: type 𝔄) l x fbs : Timeless (bkfrz bk ty l x fbs).
  Proof. destruct bk; apply _. Qed.
  Global Instance bkmt_timeless bk l bs : Timeless (bkmt bk l bs).
  Proof. destruct bk; apply _. Qed.

  (** ** Leaves with a byte state ([design_docs/byte-prophecies.md], §5.3): exact bytes
      for an unblocked leaf, a byte state related to the refinement for a blocked leaf,
      the frozen bytes for a shared-blocked leaf. *)
  Definition ofty_owned_atb {𝔄} (bk: bkend) (m: nat) (ty: type 𝔄) (x: ~~𝔄) fbs (d g: nat)
      (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    bkfrz bk ty l x fbs ∗ ▷^m ty.(ty_gho_own) x d g tid.
  Notation ofty_owned_at := (ofty_owned_atb []).
  Definition rofty_owned_at {𝔄} (m: nat) (ty: type 𝔄) (x: ~~𝔄) fbs (d g: nat) (tid: thread_id)
      (l: thin_ptr) : iProp Σ :=
    vbytes_frz ty l x fbs ∗ ▷^m ty.(ty_gho_own) x d g tid.

  (** An unblocked leaf: exact bytes. *)
  Definition ofty_rel_bb {𝔄} (bk: bkend) (m: nat) (ty: type 𝔄) (lr: place_rfn 𝔄) bπ (d g: nat)
      (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    ∃ x fbs, place_rfn_rel lr x ∗ ⌜∀ π, bπ π = fbs⌝ ∗ ofty_owned_atb bk m ty x fbs d g tid l.
  Notation ofty_rel_b := (ofty_rel_bb []).
  Definition rofty_rel_b {𝔄} (m: nat) (ty: type 𝔄) (lr: place_rfn 𝔄) bπ (d g: nat)
      (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    ∃ x fbs, place_rfn_rel lr x ∗ ⌜syn_pmeta x = syn_pmeta (place_rfn_wit lr)⌝ ∗
      ⌜∀ π, bπ π = fbs⌝ ∗ rofty_owned_at m ty x fbs d g tid l.

  (** A shared-blocked leaf: the frozen bytes [fbs] of its byte state, which the inheritance
      gives back, their length and (as an observation) their relation to the prophetic value;
      a guard of these bytes in memory ([bytes_xgrd]; at a backend [bk ≠ []] the guard of the
      backend's bytes, [bkfbytes_guard], gives it). *)
  Definition shr_blocked_owned_bb {𝔄} (bk: bkend) (m: nat) (ty: type 𝔄) (α: lft)
      (lr: place_rfn 𝔄) bπ (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    ∃ x fbs, place_rfn_rel lr x ∗ ⌜∀ π, bπ π = fbs⌝ ∗
      (⌜syn_sized 𝔄 ∧ length fbs = syn_bsize 𝔄⌝ ∗ ⟨π, pbrel (vπ x π) fbs⟩) ∗
      bytes_xgrd (llft_alive α) (↑NllftG) 1 ty l x fbs ∗ ty.(ty_shr) α x d g tid ∗
      ([†α] ={lazyB}=∗ ofty_owned_atb bk m ty x fbs d g tid l).
  Notation shr_blocked_owned_b := (shr_blocked_owned_bb []).
  Definition rshr_blocked_owned_b {𝔄} (m: nat) (ty: type 𝔄) (α: lft) (lr: place_rfn 𝔄) bπ
      (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    ∃ x fbs, place_rfn_rel lr x ∗ ⌜syn_pmeta x = syn_pmeta (place_rfn_wit lr)⌝ ∗
      ⌜∀ π, bπ π = fbs⌝ ∗ (⌜length fbs = syn_vbsize x⌝ ∗ ⟨π, pbrel (vπ x π) fbs⟩) ∗
      vbytes_xgrd (llft_alive α) (↑NllftG) 1 ty l x fbs ∗ ty.(ty_shr) α x d g tid ∗
      ([†α] ={lazyB}=∗ rofty_owned_at m ty x fbs d g tid l).

  (** A blocked leaf at a fat position: as [uniq_blocked_owned_b], with root bytes of the
      metadata of the refinement. *)
  Definition uniq_blocked_fat_owned_b {𝔄} (m: nat) (ty: type 𝔄) (α: lft) (lr: place_rfn 𝔄)
      (bπ: proph (list fbyte)) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    ⟨π, pbrel (place_rfn_den lr π) (bπ π)⟩ ∗ ⌜place_rfn_bdep lr bπ⌝ ∗
    ⌜∀ π, length (bπ π) = syn_vbsize (place_rfn_wit lr)⌝ ∗ ⌜place_rfn_bpin lr bπ⌝ ∗
    place_rfn_mobs lr ∗
    ([†α] ={lazyB}=∗ ∃ fv fbs, rfbytes_at ty (syn_pmeta (place_rfn_wit lr)) l fv fbs ∗
      guarded_upd lazyE @[ty_lft ty]
        (∃ d' g', ⧖((m + S d') `max` g') ∗ ofty_gho_b m ty lr bπ fv fbs d' g' tid)).

  (** ** Shared-blocked leaves in [Owned] mode

      A leaf shared at [α] (by a shared borrow of the place, see [typing/place_shr.v]):
      its value [x] does not change; the points-to and the ownership predicate are
      lent to [α] (a full borrow, which has been turned into a guard of the points-to
      and the sharing predicate of [ty] at [α]), and the inheritance gives them back
      once [α] has ended. The sharing predicate gives the guards of its prophecy tokens
      ([ty_shr_guard_proph]) when the place is resolved while the leaf is shared. The sharing
      information is persistent, so the leaf can still be read while [α] is alive. As in RefinedRust's [ShrBlockedLtype]. *)
  Definition shr_blocked_owned {𝔄} (m: nat) (ty: type 𝔄) (α: lft) (lr: place_rfn 𝔄)
      (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    ∃ bπ, shr_blocked_owned_b m ty α lr bπ d g tid l.

  (** ** Shared-blocked compound places

      The shared view of the value [y] of type [ty] at [l], at the lifetime [κ]: the
      ownership predicate of [&shr{κ} ty] without its later. The bytes are at the
      value-dependent MiniRust type ([vbytes_shr]: the array of the elements, for a slice);
      for a sized type they are [bytes_shr] ([shr_view_sized] of [typing/place_pshr.v]). *)
  Definition shr_view {𝔄} (κ: lft) (ty: type 𝔄) (y: ~~𝔄) (d g: nat) (tid: thread_id)
      (l: thin_ptr) : iProp Σ :=
    vbytes_shr κ (g+1) ty l y ∗ ty.(ty_shr) κ y d g tid.

  Global Instance shr_view_persistent {𝔄} κ (ty: type 𝔄) y d g tid l :
    Persistent (shr_view κ ty y d g tid l) := _.

  (** The shared view of a place shared as a whole, at its refinement [r]: the shared view of a
      value of [r] as it is in memory ([prfn_sval]: the witness of [r], up to the depths and
      indices of its nested unique borrows). *)
  Definition shr_sview {𝔄} (κ: lft) (ty: type 𝔄) (r: prfn 𝔄) (d g: nat) (tid: thread_id)
      (l: thin_ptr) : iProp Σ :=
    ∃ y, ⌜prfn_sval r y⌝ ∗ shr_view κ ty y d g tid l.

  Global Instance shr_sview_persistent {𝔄} κ (ty: type 𝔄) r d g tid l :
    Persistent (shr_sview κ ty r d g tid l) := _.

  (** At the byte tree [tπ] of the place, with a guard of the frozen bytes [fbs] of the shared
      value that needs one later; for a sized place, [fbs] are the bytes of the tree (from which
      the share of an enclosing union gets the chunks of its field). *)
  Definition shr_zsview {𝔄} (κ: lft) (ty: type 𝔄) (r: prfn 𝔄) (tπ: proph btree) (d g: nat)
      (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    ∃ y fbs, ⌜prfn_sval r y⌝ ∗ ⌜syn_sized 𝔄 → ∀ π, bt_bytes (tπ π) = fbs⌝ ∗
      shr_view κ ty y d g tid l ∗ vbytes_xgrd (llft_alive κ) (↑NllftG) 1 ty l y fbs.

  Global Instance shr_zsview_persistent {𝔄} κ (ty: type 𝔄) r tπ d g tid l :
    Persistent (shr_zsview κ ty r tπ d g tid l) := _.

  Lemma shr_zsview_sview {𝔄} κ (ty: type 𝔄) r tπ d g tid l :
    shr_zsview κ ty r tπ d g tid l ⊢ shr_sview κ ty r d g tid l.
  Proof. iIntros "(%y & %fbs & % & _ & V & _)". iExists y. by iFrame "V". Qed.

  (** The facts of a node at a byte tree [tπ] that the closers of the bodies of unique borrows
      and the folds need ([typing/bown_obs.v]): the dependencies of the byte state, the lengths
      and the pins of its bytes and the byte observation; and the
      sizedness of the place, unless
      [b] (a shared-blocked place of [lty_ushapeb] at a fat position: the pointee of a box,
      the referent of a unique borrow, the tail of a struct there), and then that the metadata of
      the refinement is that of its denotations ([prfn_fmeta]: for a structured refinement of a
      slice, its length). *)
  Definition prfn_inr {𝔄} (r: prfn 𝔄) : Prop := if r is inr _ then True else False.

  Definition prfn_fmeta {𝔄} (r: prfn 𝔄) : Prop := ∀ π, sem_pmeta (prfn_den r π) = prfn_pmeta r.

  Lemma prfn_fmeta_sized {𝔄} (r: prfn 𝔄) : syn_sized 𝔄 → prfn_fmeta r.
  Proof. intros ? π. by rewrite sem_pmeta_sized // prfn_pmeta_sized. Qed.

  Definition shrblk_facts {𝔄} (b: bool) (r: prfn 𝔄) (tπ: proph btree) : iProp Σ :=
    ⌜(syn_sized 𝔄 ∨ b = true) ∧ prfn_inr r ∧ (b = true → prfn_fmeta r)⌝ ∗ ⌜prfn_bdep r tπ⌝ ∗ ⌜∀ π, prfn_blen r (bt_bytes (tπ π)) ∧ prfn_bpins_t r (tπ π) π⌝ ∗
    ⟨π, pbrel (prfn_den r π) (bt_bytes (tπ π))⟩.

  Global Instance shrblk_facts_persistent {𝔄} b (r: prfn 𝔄) tπ : Persistent (shrblk_facts b r tπ).
  Proof. apply _. Qed.

  Lemma shr_view_depth_mono {𝔄} κ (ty: type 𝔄) y d g d' g' tid l :
    d ≤ d' → g ≤ g' → shr_view κ ty y d g tid l -∗ shr_view κ ty y d' g' tid l.
  Proof.
    iIntros (??) "#(Pt & Shr)". iSplit; [iApply (vbytes_grd_later_mono with "Pt"); lia|].
    by iApply (ty_shr_depth_mono with "Shr").
  Qed.

  Lemma shr_sview_depth_mono {𝔄} κ (ty: type 𝔄) r d g d' g' tid l :
    d ≤ d' → g ≤ g' → shr_sview κ ty r d g tid l -∗ shr_sview κ ty r d' g' tid l.
  Proof.
    iIntros (??) "(%y & % & V)". iExists y. iSplit; [done|]. by iApply (shr_view_depth_mono with "V").
  Qed.

  Lemma shr_zsview_depth_mono {𝔄} κ (ty: type 𝔄) r tπ d g d' g' tid l :
    d ≤ d' → g ≤ g' → shr_zsview κ ty r tπ d g tid l -∗ shr_zsview κ ty r tπ d' g' tid l.
  Proof.
    iIntros (??) "(%y & %fbs & % & % & V & Z)". iExists y, fbs. do 2 (iSplit; [done|]). iFrame "Z".
    by iApply (shr_view_depth_mono with "V").
  Qed.

  (** A compound place [lt] shared at [α] ([ShrBlocked lt α], [design_docs/shrblocked-lty.md]
      §2.2), at the byte tree [tπ]: the shared view of its folded type [ty] at a value of its
      refinement as it is in memory, with a guard of its frozen bytes (for a sized place, the
      bytes of [tπ]) that needs one later ([shr_zsview]), the facts of its node at [tπ], and an
      inheritance that gives back the interpretation [F] of [lt] at the same refinement and tree
      (at some smaller depths) once [α] has ended. The value of the place does not change while
      it is shared. *)
  Definition shrblk_bown {𝔄} (b: bool) (α: lft) (ty: type 𝔄)
      (F: prfn 𝔄 → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ)
      (r: prfn 𝔄) (tπ: proph btree) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    shrblk_facts b r tπ ∗ shr_zsview α ty r tπ d g tid l ∗
    ([†α] ={lazyB}=∗ ∃ d' g', ⌜d' ≤ d ∧ g' ≤ g⌝ ∗ F r tπ d' g' tid l).

  (** The node of a shared-blocked compound place at its pattern [PatShrBlocked α p], with
      the interpretation [child] of its contents. *)
  Definition shrblk_bnode {𝔄} (b: bool) (ty: type 𝔄)
      (child: lpat → prfn 𝔄 → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ)
      (p: lpat) (r: prfn 𝔄) (tπ: proph btree) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    match p with
    | PatShrBlocked α p' => shrblk_bown b α ty (child p') r tπ d g tid l
    | _ => False
    end%I.
  Definition shrblk_node {𝔄} (b: bool) (ty: type 𝔄)
      (child: lpat → prfn 𝔄 → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ)
      (p: lpat) (r: prfn 𝔄) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    ∃ tπ, shrblk_bnode b ty child p r tπ d g tid l.

  Lemma shrblk_bnode_inl {𝔄} b (ty: type 𝔄) child p lr tπ d g tid l :
    shrblk_bnode b ty child p (inl lr) tπ d g tid l ⊢ False.
  Proof. destruct p; try (by iIntros "[]"). by iIntros "[[[_ [[] _]] _] _]". Qed.

  Lemma shrblk_bnode_sized {𝔄} b (ty: type 𝔄) child p r tπ d g tid l :
    shrblk_bnode b ty child p r tπ d g tid l ⊢ ⌜syn_sized 𝔄 ∨ b = true⌝.
  Proof. destruct p; try (by iIntros "[]"). by iIntros "[[[$ _] _] _]". Qed.

  Lemma shrblk_bnode_depth_mono {𝔄} b (ty: type 𝔄) child p r tπ d g d' g' tid l :
    d ≤ d' → g ≤ g' → shrblk_bnode b ty child p r tπ d g tid l ⊢ shrblk_bnode b ty child p r tπ d' g' tid l.
  Proof.
    intros ??. destruct p; try done. iIntros "($ & #V & Inh)".
    iSplit; [by iApply (shr_zsview_depth_mono with "V")|]. iIntros "†".
    iMod ("Inh" with "†") as (d1 g1 ?) "F". iModIntro. iExists d1, g1. iFrame. iPureIntro. lia.
  Qed.

  (** For a sized place the flag does not matter. *)
  Lemma shrblk_bnode_sized_b {𝔄} b b' (ty: type 𝔄) child p r tπ d g tid l :
    syn_sized 𝔄 →
    shrblk_bnode b ty child p r tπ d g tid l ⊣⊢ shrblk_bnode b' ty child p r tπ d g tid l.
  Proof.
    intros Hs. destruct p; try done. rewrite /= /shrblk_bown /shrblk_facts.
    iSplit; iIntros "[[[_ [%H1 _]] $] $]"; iPureIntro;
      (split_and!; [by left|exact H1|intros _; by apply prfn_fmeta_sized]).
  Qed.
  Lemma shrblk_node_sized_b {𝔄} b b' (ty: type 𝔄) child p r d g tid l :
    syn_sized 𝔄 →
    shrblk_node b ty child p r d g tid l ⊣⊢ shrblk_node b' ty child p r d g tid l.
  Proof. intros Hs. rewrite /shrblk_node. by setoid_rewrite (shrblk_bnode_sized_b b b'). Qed.

  (** The leaves of place types in [Owned] mode: [leaf_owned], and shared-blocked
      leaves. (The leaf bodies of unique borrows, [leaf_contents], do not use shared-blocked
      leaves: a shared-blocked leaf is only part of compound places; a shared whole referent of a
      unique borrow is the [Uniq]-mode leaf [shr_blocked_uniq].) *)
  Definition leaf_owned_s {𝔄} (c: bool) (m: nat) (ty: type 𝔄) (p: lpat) (r: prfn 𝔄)
      (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    match r with
    | inr _ => False
    | inl lr =>
        match p with
        | PatShrBlocked α _ =>
            if c then ∃ x, place_rfn_rel lr x ∗ ofty_owned m ty x d g tid l
            else shr_blocked_owned m ty α lr d g tid l
        | _ => leaf_owned c m ty p (inl lr) d g tid l
        end
    end%I.

  (** ** Leaves at fat positions ([design_docs/layout-meta-and-slices.md], §13.5)

      A _fat position_ of a place is a position whose type may be unsized: the pointee of an
      owned pointer (e.g. the root owned pointer of a place rooted at an owned location,
      [oplace_own]), and the tail of a struct with an unsized tail at a fat position. A leaf at a fat
      position holds the root bytes of its value ([rbytes]: at the value-dependent MiniRust
      type, the array of the elements for a slice), as the root of the body of a unique borrow
      does ([leaf_root_b] of [uniq_util.v]); a blocked leaf gives back root bytes of the
      metadata of its refinement, and a shared-blocked leaf keeps the value-dependent guard
      of its bytes ([vbytes_shr]). For a sized type these are the leaves of [leaf_owned_s]
      ([rleaf_owned_s_sized]).
      The flag only matters in [Owned] mode: in [Uniq] mode a leaf is the body of a unique
      borrow, which is value-dependent already. *)
  Definition rofty_owned {𝔄} (m: nat) (ty: type 𝔄) (x: ~~𝔄) (d g: nat)
      (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    rbytes ty x l ∗ ▷^m ty.(ty_gho_own) x d g tid.

  Definition uniq_blocked_fat_owned {𝔄} (m: nat) (ty: type 𝔄) (α: lft) (lr: place_rfn 𝔄)
      (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    ∃ bπ, uniq_blocked_fat_owned_b m ty α lr bπ tid l.

  Definition rshr_blocked_owned {𝔄} (m: nat) (ty: type 𝔄) (α: lft) (lr: place_rfn 𝔄)
      (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    ∃ bπ, rshr_blocked_owned_b m ty α lr bπ d g tid l.

  (** An unblocked leaf at a fat position: its value has the metadata of the refinement (as
      [ofty_uniq]; for a sized type this is trivial). *)
  Definition rofty_rel {𝔄} (m: nat) (ty: type 𝔄) (lr: place_rfn 𝔄) (d g: nat) (tid: thread_id)
      (l: thin_ptr) : iProp Σ :=
    ∃ x, place_rfn_rel lr x ∗ ⌜syn_pmeta x = syn_pmeta (place_rfn_wit lr)⌝ ∗
      rofty_owned m ty x d g tid l.

  Definition rleaf_owned_s {𝔄} (c: bool) (m: nat) (ty: type 𝔄) (p: lpat) (r: prfn 𝔄)
      (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    match r with
    | inr _ => False
    | inl lr =>
        match p with
        | PatShrBlocked α _ => if c then rofty_rel m ty lr d g tid l else rshr_blocked_owned m ty α lr d g tid l
        | PatUniqBlocked α => if c then rofty_rel m ty lr d g tid l else uniq_blocked_fat_owned m ty α lr tid l
        | _ => rofty_rel m ty lr d g tid l
        end
    end%I.

  (** The leaves of [leaf_owned_s] and [rleaf_owned_s] with a byte state, at the backend
      [bk]. A blocked leaf is exclusive ([lty_excl]): it owns bytes in memory,
      also in the core interpretation. *)
  Definition leaf_bownb {𝔄} (bk: bkend) (c: bool) (m: nat) (ty: type 𝔄) (p: lpat) (r: prfn 𝔄) bπ
      (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    match r with
    | inr _ => False
    | inl lr =>
        match p with
        | PatShrBlocked α _ =>
            if c then ofty_rel_bb bk m ty lr bπ d g tid l
            else shr_blocked_owned_bb bk m ty α lr bπ d g tid l
        | PatUniqBlocked α => if c then ofty_rel_b m ty lr bπ d g tid l else uniq_blocked_owned_b m ty α lr bπ tid l
        | _ => ofty_rel_bb bk m ty lr bπ d g tid l
        end
    end%I.
  Notation leaf_bown := (leaf_bownb []).
  Definition rleaf_bown {𝔄} (c: bool) (m: nat) (ty: type 𝔄) (p: lpat) (r: prfn 𝔄) bπ
      (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    match r with
    | inr _ => False
    | inl lr =>
        match p with
        | PatShrBlocked α _ =>
            if c then rofty_rel_b m ty lr bπ d g tid l else rshr_blocked_owned_b m ty α lr bπ d g tid l
        | PatUniqBlocked α => if c then rofty_rel_b m ty lr bπ d g tid l else uniq_blocked_fat_owned_b m ty α lr bπ tid l
        | _ => rofty_rel_b m ty lr bπ d g tid l
        end
    end%I.

  (** The byte state of a leaf: its bytes, without marks. *)
  Definition bleaf {𝔄} (F: prfn 𝔄 → proph (list fbyte) → nat → nat → thread_id → thin_ptr → iProp Σ)
      (r: prfn 𝔄) (tπ: proph btree) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    ∃ bπ, ⌜∀ π, tπ π = bt_leaf (bπ π)⌝ ∗ F r bπ d g tid l.

  (** A resolved leaf and a moved-out leaf: exact bytes. *)
  Definition res_bleafb {𝔄} (bk: bkend) (m: nat) (ty: type 𝔄) (r: prfn 𝔄) (tπ: proph btree)
      (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    match r with
    | inr _ => False
    | inl lr => ∃ x fbs, place_rfn_rel lr x ∗ ⌜∀ π, tπ π = bt_leaf fbs⌝ ∗ bkfrz bk ty l x fbs ∗
        ▷^m (∃ d' g', ⌜d' ≤ d ∧ g' ≤ g⌝ ∗ ty.(ty_gho_res) x d' g' tid)
    end%I.
  Notation res_bleaf := (res_bleafb []).
  (** The byte witness of a moved-out leaf:
      the fancy bytes [fbs] the value had when it was moved out (a constant list, not memory),
      related to the denotation of its refinement. In byte mode the byte state of a moved-out
      leaf is its witness; its memory is plain bytes of its size. *)
  Definition moved_wit {𝔄} (lr: place_rfn 𝔄) (fbs: list fbyte) : Prop :=
    ∀ π, pbrel (place_rfn_den lr π) fbs.
  (** The bytes of a moved-out leaf at a position whose bytes are valid ([iv = true], below
      the payload of an enum: [pctx_hinv]): they are valid at the reads of its type
      ([pb_reads_ok]; a move leaves the bytes of the moved value, which decode). *)
  Definition moved_rd (iv: bool) (𝔄: syn_type) (bs: list abyte) : Prop :=
    if iv then pb_reads_ok (syn_pbytes 𝔄) bs else True.
  Definition moved_bleafb {𝔄} (bk: bkend) (iv: bool) (ty: type 𝔄) (r: prfn 𝔄) (tπ: proph btree)
      (l: thin_ptr) : iProp Σ :=
    match r with
    | inr _ => False
    | inl lr => ∃ bs fbs, ⌜∀ π, tπ π = bt_leaf fbs⌝ ∗ ⌜moved_wit lr fbs⌝ ∗
        (bkmt bk l bs ∗ ⌜length bs = ty_bsize ty⌝) ∗ ⌜thin_ptr_aligned l (ty_align ty)⌝ ∗ ⌜syn_sized 𝔄⌝ ∗
        ⌜moved_rd iv 𝔄 bs⌝
    end%I.
  Notation moved_bleaf := (moved_bleafb []).

  (** [n] bytes of memory at [l], which may embed cells (the memory of a leaf whose value
      embeds cells: the contents ([gcont]) of a value of size [n]); before the memory is
      freed, the cells are dropped ([mem_cell_forget]). *)
  Definition mem_cell (l: thin_ptr) (n: nat) : iProp Σ :=
    ∃ m fv, ⌜mty_wf m ∧ mty_size m = n⌝ ∗ gcont l m fv.
  (** Plain bytes of memory (without cells; the cells of the memory of a place are dropped
      before it is freed, [lty_omem_forget] of [typing/place_resolve.v]). *)
  Definition mem_bytes (l: thin_ptr) (n: nat) : iProp Σ := ∃ bs, l ↦b bs ∗ ⌜length bs = n⌝.

  (** Memory of a value of [𝔄] whose plain bytes are valid at the reads of [𝔄]: contents at the
      MiniRust type of [𝔄] (which may embed cells; their bytes decode once the cells are
      dropped, [mem_cellv_forget]), or plain bytes valid at the reads ([pb_reads_ok]; e.g.
      the bytes left by a move). *)
  Definition mem_cellv (𝔄: syn_type) (l: thin_ptr) : iProp Σ :=
    (∃ fv, gcont l (syn_mty 𝔄) fv) ∨
    (∃ bs, l ↦b bs ∗ ⌜length bs = syn_bsize 𝔄 ∧ pb_reads_ok (syn_pbytes 𝔄) bs⌝).

  (** Dropping the cells of memory, with the registry opened. *)
  Lemma mem_cell_forget Reg l n :
    greg_open Reg -∗ mem_cell l n ={lazyE}=∗ greg_open Reg ∗ mem_bytes l n.
  Proof.
    iIntros "O (%m & %fv & [%Hw <-] & C)".
    iMod (gcont_forget_open with "O C") as "[$ (%bs & Hbs & %Hl)]"; [done|].
    iModIntro. iExists bs. by iFrame.
  Qed.

  (** The lender of a drop-blocked leaf ([DropBlocked ty α]) of type [𝔄] at [l]: once [α] has
      ended, the memory of the leaf, which may still embed cells and whose bytes are valid at
      the reads of [𝔄] ([mem_cellv]); the registry of the cells and a later credit, to drop
      them ([unblock_tctx_oplace_drop]). *)
  Definition drop_lender (α: lft) (𝔄: syn_type) (l: thin_ptr) : iProp Σ :=
    gcells_ctx ∗ £ 1 ∗ ([†α] ={↑Nllft}=∗ ▷ mem_cellv 𝔄 l).

  (** A drop-blocked leaf: the byte state and the facts of a moved-out leaf
      ([moved_bleaf]), its memory lent ([drop_lender]). *)
  Definition drop_blocked_bleaf {𝔄} (ty: type 𝔄) (α: lft) (r: prfn 𝔄) (tπ: proph btree)
      (l: thin_ptr) : iProp Σ :=
    match r with
    | inr _ => False
    | inl lr => ∃ fbs, ⌜∀ π, tπ π = bt_leaf fbs⌝ ∗ ⌜moved_wit lr fbs⌝ ∗
        drop_lender α 𝔄 l ∗ ⌜thin_ptr_aligned l (ty_align ty)⌝ ∗ ⌜syn_sized 𝔄⌝
    end%I.

  (** ** Byte cells of nodes *)

  (** The rest of the bytes of an enum at variant [i] (its taggers and its padding: the
      bytes before and after the payload, from which, with any valid payload, the
      discriminator reads [i], [enum_rest_ok]), and padding bytes. *)
  Definition enum_rest (EL: enum_layout) (𝔅l: syn_typel) (i: fin (length 𝔅l)) (l: thin_ptr)
      : iProp Σ :=
    ∃ b1 b2, l ↦b b1 ∗ (l +ₗ (enum_offset EL 𝔅l i + syn_bsize (𝔅l !!ₗ i))%nat) ↦b b2 ∗
      ⌜enum_rest_ok EL 𝔅l i b1 b2⌝ ∗ ⌜thin_ptr_aligned l (syn_align (enumₛ EL 𝔅l))⌝ ∗
      enum_wit EL 𝔅l l.
  (** A guard of the rest, with its bytes fixed outside the guard (below a shared
      reference, the rest cannot change: it is never in a cell). *)
  Definition enum_rest_grd (G: iProp Σ) (n: nat) (EL: enum_layout) (𝔅l: syn_typel)
      (i: fin (length 𝔅l)) (l: thin_ptr) : iProp Σ :=
    ∃ b1 b2, G &&{↑NllftG; n}&&> enum_rest_at EL 𝔅l i l b1 b2.
  Global Instance enum_rest_grd_persistent G n EL 𝔅l i l :
    Persistent (enum_rest_grd G n EL 𝔅l i l).
  Proof. apply _. Qed.
  Definition pad_cell (l: thin_ptr) (n: nat) : iProp Σ := ∃ bs, l ↦b bs ∗ ⌜length bs = n⌝.


  (** A MiniRust value of a value of [ty]. *)
  Definition val_rep {𝔄} (ty: type 𝔄) (x: ~~𝔄) (v: val) : Prop :=
    ∃ w, v = MLitV w ∧ ty.(ty_val) x = Some w.

  (** ** Nodes in [Owned] mode, given the interpretations of the children *)

  (** A valid pointer to a value points to its bytes. *)
  Lemma ty_vvalid_vbsize {𝔄} (ty: type 𝔄) l x : ty_vvalid ty l x → ptr_valid_range l (syn_vbsize x).
  Proof.
    destruct (decide (syn_sized 𝔄)) as [Hs|Hs].
    - have ? : Sized 𝔄 := Hs. rewrite ty_vvalid_sized_syn syn_vbsize_sized //.
    - destruct (syn_unsized _ Hs) as [[𝔅 ->]|[[m ->]|[(H & 𝔄l & ->)|[[m ->]|[𝔐 ->]]]]]; intros Hv%ty_vvalid_range;
        [|by rewrite /ty_vsize -ty_vmty_eq in Hv..].
      rewrite /ty_vsize -ty_vmty_eq in Hv.
      destruct (decide (syn_sized 𝔅)) as [H𝔅|H𝔅].
      + by rewrite syn_vmty_slice // mty_size_array in Hv.
      + exfalso. apply (syn_sized_slice 𝔅). apply (ptr_valid_range_sized l).
        move: Hv. rewrite /syn_vmty /syn_bsize /syn_mty /syn_sized /= in H𝔅 |- *.
        by destruct (syn_meta 𝔅).
  Qed.

  (** The types whose values are at the size of their value-dependent MiniRust type: all but
      the slices of unsized elements (which have no valid pointers, [ty_vvalid_vbsize]). *)
  Definition syn_vsized (𝔄: syn_type) : bool :=
    match 𝔄 with sliceₛ 𝔅 => syn_sized 𝔅 | _ => true end.

  Lemma syn_vsized_sized' 𝔄 : syn_sized 𝔄 → syn_vsized 𝔄 = true.
  Proof. destruct 𝔄; try done. intros H. by apply syn_sized_slice in H. Qed.

  Lemma syn_vsized_sized 𝔄 : syn_sized 𝔄 → syn_vsized 𝔄.
  Proof. destruct 𝔄; try done. intros H. by apply syn_sized_slice in H. Qed.

  (** The type of a value, as a boolean of [syn_vsized] (for the facts of the pointer cells
      of a path, [pctx_ptrs]). *)
  Definition syn_vsized_of {𝔄} (x: ~~𝔄) : bool := syn_vsized 𝔄.

  (** A type with valid pointers is [syn_vsized]. *)
  Lemma ty_vvalid_vsized {𝔄} (ty: type 𝔄) l x : ty_vvalid ty l x → syn_vsized 𝔄.
  Proof.
    destruct (decide (syn_sized 𝔄)) as [Hs|Hs]; [intros _; by apply syn_vsized_sized|].
    destruct (syn_unsized _ Hs) as [[𝔅 ->]|[[m ->]|[(H & 𝔄l & ->)|[[m ->]|[𝔐 ->]]]]]; intros Hv%ty_vvalid_range;
      [|done..].
    rewrite /ty_vsize -ty_vmty_eq in Hv. rewrite /syn_vsized.
    destruct (decide (syn_sized 𝔅)) as [H𝔅|H𝔅]; [done|].
    exfalso. apply (syn_sized_slice 𝔅). apply (ptr_valid_range_sized l).
    move: Hv. rewrite /syn_vmty /syn_bsize /syn_mty /syn_sized /= in H𝔅 |- *.
    by destruct (syn_meta 𝔅).
  Qed.

  (** Back: a pointer to the bytes of a value of valid metadata is valid. *)
  Lemma ty_vvalid_intro_vbsize {𝔄} (ty: type 𝔄) l x :
    syn_vsized 𝔄 → ptr_valid_range l (syn_vbsize x) → pm_valid (syn_pmeta x) → ty_vvalid ty l x.
  Proof.
    intros H𝔄 Hl Hpm. destruct (decide (syn_sized 𝔄)) as [Hs|Hs].
    - have ? : Sized 𝔄 := Hs. rewrite ty_vvalid_sized_syn. by rewrite syn_vbsize_sized in Hl.
    - rewrite ty_vvalid_unsized //. split; [|done].
      destruct (syn_unsized _ Hs) as [[𝔅 ->]|[[m ->]|[(H & 𝔄l & ->)|[[m ->]|[𝔐 ->]]]]].
      all: rewrite /ty_vsize -ty_vmty_eq.
      + by rewrite syn_vmty_slice // mty_size_array.
      + by rewrite /syn_vbsize in Hl.
      + by rewrite /syn_vbsize in Hl.
      + by rewrite /syn_vbsize in Hl.
      + by rewrite /syn_vbsize in Hl.
  Qed.

  (** The facts and the block of the root owned pointer of a place, whose pointee at [l] has
      the value [x], as for the pointee of [own_ty n]: the pointee is at a valid range of
      addresses for the size of its value ([syn_vbsize]) and, for a slice (whose bytes are those
      of its elements: none for an empty slice), of a valid length and aligned; the box owns its
      block, of the size [n] (the size of the value for a slice, as [own_blk]). They only depend
      on the metadata of [x] ([oroot_ok_pmeta], [oroot_fr_pmeta]); for a sized pointee they are
      [ptr_valid_range l (syn_bsize 𝔄)] and [freeable_sz n (syn_bsize 𝔄) (syn_align 𝔄) l] ([oroot_ok_sized],
      [oroot_fr_sized]). The root pointer itself has the metadata of [x] (a fat pointer for a
      slice). The alignment of the block ([syn_malign], as [own_al]) is that of [𝔄] for a sized
      pointee, and the value-dependent one (of the vtable, for a trait object) otherwise. *)
  Definition syn_malign (𝔄: syn_type) (pm: ptr_meta) : nat :=
    if syn_sized 𝔄 then syn_align 𝔄 else mty_align (lm_vmty (syn_meta 𝔄) pm).

  Lemma syn_malign_sized 𝔄 pm : syn_sized 𝔄 → syn_malign 𝔄 pm = syn_align 𝔄.
  Proof. rewrite /syn_malign. destruct (syn_sized 𝔄); [done|intros []]. Qed.

  Definition oroot_ok {𝔄} (l: thin_ptr) (x: ~~𝔄) : Prop :=
    ptr_valid_range l (syn_vbsize x) ∧
    (syn_sized 𝔄 ∨ syn_kind 𝔄 ≠ MKThin ∧ pm_valid (syn_pmeta x) ∧
      thin_ptr_aligned l (mty_align (syn_vmty x)) ∧ syn_vsized 𝔄).
  Definition oroot_blk {𝔄} (n: nat) (x: ~~𝔄) : nat := if syn_sized 𝔄 then n else syn_vbsize x.
  Definition oroot_fr {𝔄} (n: nat) (x: ~~𝔄) (l: thin_ptr) : iProp Σ :=
    freeable_sz (oroot_blk n x) (syn_vbsize x) (syn_malign 𝔄 (syn_pmeta x)) l ∗ ▷ pm_vtable_own (syn_pmeta x).
  (* Opaque to the proof mode, so that the later of the vtable stays when laters are stripped
     from a context. *)
  Global Typeclasses Opaque oroot_fr.

  (** The value-dependent alignment gives the static one, which divides it. *)
  Lemma lm_vmty_aligned 𝔄 l pm :
    thin_ptr_aligned l (mty_align (lm_vmty (syn_meta 𝔄) pm)) → thin_ptr_aligned l (syn_align 𝔄).
  Proof.
    apply thin_ptr_aligned_divide. rewrite /syn_align /syn_mty -lm_align_mty.
    apply lm_align_divide_vmty.
  Qed.

  (** Without a trait object, the value-dependent alignment is the static one. *)
  Lemma lm_vmty_aligned_nodyn 𝔄 l pm :
    syn_kind 𝔄 ≠ MKVtable →
    thin_ptr_aligned l (mty_align (lm_vmty (syn_meta 𝔄) pm)) ↔ thin_ptr_aligned l (syn_align 𝔄).
  Proof.
    intros Hk. by rewrite lm_vmty_align ?syn_kind_nodyn // /syn_align /syn_mty lm_align_mty.
  Qed.

  Lemma oroot_ok_pmeta {𝔄} l (x x': ~~𝔄) :
    syn_pmeta x' = syn_pmeta x → oroot_ok l x' ↔ oroot_ok l x.
  Proof. intros H. by rewrite /oroot_ok /syn_vmty (syn_vbsize_pmeta x' x) // H. Qed.

  Lemma oroot_fr_pmeta {𝔄} n (x x': ~~𝔄) l :
    syn_pmeta x' = syn_pmeta x → oroot_fr n x' l = oroot_fr n x l.
  Proof. intros H. by rewrite /oroot_fr /oroot_blk (syn_vbsize_pmeta x' x) H. Qed.

  Lemma oroot_ok_sized {𝔄} `{!Sized 𝔄} l (x: ~~𝔄) :
    oroot_ok l x ↔ ptr_valid_range l (syn_bsize 𝔄).
  Proof.
    rename select (Sized 𝔄) into Hs. rewrite /oroot_ok syn_vbsize_sized //.
    split; [by intros []|]. intros ?. split; [done|by left].
  Qed.

  Lemma oroot_fr_sized {𝔄} `{!Sized 𝔄} n (x: ~~𝔄) l :
    oroot_fr n x l ⊣⊢ freeable_sz n (syn_bsize 𝔄) (syn_align 𝔄) l.
  Proof.
    rename select (Sized 𝔄) into Hs.
    rewrite /oroot_fr /oroot_blk syn_vbsize_sized // syn_malign_sized // syn_pmeta_sized // /pm_vtable_own /= bi.later_emp bi.sep_emp.
    move: Hs. rewrite /Sized. by destruct (syn_sized 𝔄).
  Qed.

  (** ** Open tokens of the opened nodes

      An opened node ([OpenedLty]) holds the open tokens of its keys ([lft_open]). Each
      opened node has two holders of such tokens: the node itself, and the outermost unique
      borrow node above it, which holds the tokens of the opened nodes of its body ([utok],
      outside its body), or, at an opened node below no unique borrow, the node itself twice
      ([lft_open_m]). The flag [o] of the interpretation ([ltype_own_ogcp]) says that an
      enclosing unique borrow node already holds the outer tokens (inside the body of a
      unique borrow). Each unique borrow node at lifetime [κ'] also holds the persistent
      inclusions [κo ⊑ κ'] of the lifetimes [κo] kept alive by the opened nodes of its body
      ([oincl]), whether it holds their tokens or not. *)
  Definition otoks (xs: list (lft * list lkey)) : iProp Σ := [∗ list] x ∈ xs, lft_open x.1 x.2.

  Definition oincl (κ: lft) (p: lpat) : iProp Σ := [∗ list] κo ∈ pat_okeys p, κo ⊑ κ.

  Global Instance oincl_persistent κ p : Persistent (oincl κ p).
  Proof. apply _. Qed.

  (** The outer tokens of the opened nodes of [lt] at [p] if no enclosing unique borrow node
      holds them ([o = false]). *)
  Definition utok {𝔄} (o: bool) (lt: lty 𝔄) (p: lpat) : iProp Σ :=
    if o then emp%I else otoks (lty_otoks lt p).
  Global Arguments utok : simpl never.

  (** The tokens of an opened node: one set, and a second one (the outer tokens) if no
      enclosing unique borrow node holds them ([o = false]). *)
  Definition lft_open_m (o: bool) (κo: lft) (κl: list lkey) : iProp Σ :=
    if o then lft_open κo κl else (lft_open κo κl ∗ lft_open κo κl)%I.

  Lemma otoks_app xs xs' : otoks (xs ++ xs') ⊣⊢ otoks xs ∗ otoks xs'.
  Proof. apply big_sepL_app. Qed.

  Lemma otoks_nil : otoks [] ⊣⊢ emp.
  Proof. done. Qed.

  Lemma otoks_cons x xs : otoks (x :: xs) ⊣⊢ lft_open x.1 x.2 ∗ otoks xs.
  Proof. done. Qed.

  Global Instance otoks_perm : Proper ((≡ₚ) ==> (⊣⊢)) otoks.
  Proof. intros ?? H. by rewrite /otoks H. Qed.

  Lemma utok_true {𝔄} (lt: lty 𝔄) p : utok true lt p = emp%I.
  Proof. done. Qed.

  Lemma utok_false {𝔄} (lt: lty 𝔄) p : utok false lt p = otoks (lty_otoks lt p).
  Proof. done. Qed.

  Lemma utok_nil {𝔄} o (lt: lty 𝔄) p : pat_blk_lfts p = [] → utok o lt p ⊣⊢ emp.
  Proof. intros H. destruct o; [done|]. by rewrite utok_false lty_otoks_nil. Qed.

  Lemma utok_leaf {𝔄} o (lt: lty 𝔄) : utok o lt PatLeaf ⊣⊢ emp.
  Proof. by apply utok_nil. Qed.

  Lemma oincl_leaf κ : oincl κ PatLeaf ⊣⊢ emp.
  Proof. done. Qed.

  Lemma lft_open_m_false κo κl : lft_open_m false κo κl ⊣⊢ lft_open κo κl ∗ lft_open κo κl.
  Proof. done. Qed.

  (** One set of tokens of an opened node. *)
  Lemma lft_open_m_one o κo κl : lft_open_m o κo κl ⊢ lft_open κo κl.
  Proof. destruct o; [done|]. iIntros "[$ _]". Qed.

  (** The tokens of an opened node, with the outer tokens split off. *)
  Lemma lft_open_m_split κo κl : lft_open_m false κo κl ⊣⊢ lft_open_m true κo κl ∗ lft_open κo κl.
  Proof. done. Qed.

  (** The node of a unique borrow in memory: the cell of a pointer of the metadata of its
      referent ([ptr_vcell] at [prfn_pmeta r']: a fat pointer for a slice, MiniRust's wide
      pointer), the validity of the addresses of the referent at the size of its value
      ([ty_vvalid]), and the referent ([design_docs/layout-meta-and-slices.md], §14). For a
      sized referent, [ptr_cell] and [ptr_valid_range l' (syn_bsize 𝔅)]. The referent is at
      the byte state [tπ'] pinned in the state of its body ([ltype_uown_t]). [T], outside the
      laters, holds the inclusions and the outer tokens of the opened nodes of the
      referent ([oincl], [utok]). *)
  Definition uniq_node {𝔅} (m: nat) (κ': lft) (ty: type 𝔅) (T: iProp Σ)
      (child: positive → prfn 𝔅 → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ)
      (r: prfn (uniq_borₛ 𝔅)) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    match r with
    | inl _ => False
    | inr (l', r', ξi) => ptr_vcell l l' (prfn_pmeta r') ∗ ∃ tπ',
        ⌜ty_vvalid ty l' (prfn_wit r')⌝ ∗ vptr_ok l' (prfn_wit r') ∗ ⧗(2 + m) ∗ time_ctx ∗ T ∗
        ▷^m (κ' ⊑ ty_lft ty ∗
          ∃ d' g', ⌜S d' ≤ d ∧ g' ≤ g⌝ ∗ child ξi r' tπ' d' g' tid l')
    end%I.

  (** The node of an owned pointer in memory: the cell of a pointer of the metadata of its
      pointee ([ptr_vcell] at [prfn_pmeta r']: a fat pointer for a slice), the facts and the
      block of the pointee at its value ([oroot_ok], [oroot_fr], as for the root owned pointer
      of a place), and the pointee, at a fat position, at a byte tree whose bytes are the bytes
      [bs] recorded in the refinement, overlaid with the byte prophecies of the prophetic leaves
      of the pointee ([prfn_breg]), and which keep the current bytes of its reserved leaves
      ([bt_marks], [bmark_ok]). For a sized pointee, [ptr_cell],
      [ptr_valid_range l' (syn_bsize 𝔅)] and [freeable_sz n (syn_bsize 𝔅) (syn_align 𝔅) l']. *)
  Definition own_node {𝔅} (m: nat) (n: nat)
      (child: prfn 𝔅 → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ)
      (r: prfn (boxₛ 𝔅)) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    match r with
    | inl _ => False
    | inr (l', bs, r') =>
        ptr_vcell l l' (prfn_pmeta r') ∗ ⌜oroot_ok l' (prfn_wit r')⌝ ∗ vptr_ok l' (prfn_wit r') ∗ ⌜d ≠ 0%nat⌝ ∗
        ▷^m (oroot_fr n (prfn_wit r') l') ∗
        ∃ tπ', ⌜∀ π, bt_bytes (tπ' π) = prfn_breg r' bs π⌝ ∗
          ⌜∀ π, bmark_ok (bt_marks (tπ' π)) bs⌝ ∗ child r' tπ' (pred d) g tid l'
    end%I.

  (** The fields of a struct, at their offsets [offsets], given the interpretations [cs] of
      the field places (with the patterns [ps], [PatLeaf] when missing) at their
      refinements [rs]. *)
  Fixpoint fields_node {𝔅l} (offsets: list nat)
      (cs: hlist (λ 𝔅, lpat → prfn 𝔅 → nat → nat → thread_id → thin_ptr → iProp Σ) 𝔅l)
      (ps: list lpat) {struct cs} : plist (λ 𝔅, prfn 𝔅) 𝔅l → nat → nat → thread_id → thin_ptr → iProp Σ :=
    match cs in hlist _ 𝔅l return plist (λ 𝔅, prfn 𝔅) 𝔅l → nat → nat → thread_id → thin_ptr → iProp Σ with
    | +[] => λ _ _ _ _ _, True
    | c +:: cs' => λ rs d g tid l,
        match offsets with
        | [] => False
        | o :: offsets' => c (default PatLeaf (head ps)) (phd rs) d g tid (l +ₗ o) ∗
            fields_node offsets' cs' (tail ps) (ptl rs) d g tid l
        end
    end%I.

  (** The pure part of the padding [bs] of a struct ([struct_vpad_at]): its length and the
      alignment of the location. *)
  Definition struct_vpad_ok (L: struct_layout) (u: bool) (𝔅l: syn_typel) (pm: ptr_meta)
      (l: thin_ptr) (bs: list abyte) : Prop :=
    length bs = (if u then mty_size (lm_vmty (syn_meta (gstructₛ L true 𝔅l)) pm)
      else struct_size L 𝔅l) ∧
    thin_ptr_aligned l (syn_align (gstructₛ L u 𝔅l)).

  (** The node of a struct: its fields, at the offsets of its layout, and its padding. The
      padding has no ghost ownership, so the node does not depend on the mode. *)
  Definition struct_node {𝔅l} (L: struct_layout) (u: bool)
      (cs: hlist (λ 𝔅, lpat → prfn 𝔅 → nat → nat → thread_id → thin_ptr → iProp Σ) 𝔅l)
      (ps: list lpat) (r: prfn (gstructₛ L u 𝔅l)) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    match r with
    | inl _ => False
    | inr rs => fields_node (struct_goffsets L u 𝔅l (prfn_pmeta r)) cs ps rs d g tid l ∗
        struct_vpad L u 𝔅l (prfn_pmeta r) l
    end%I.

  (** The node of an enum at variant [i]: the rest of the bytes ([enum_rest]) and the
      payload at its offset. The rest has no ghost ownership, so the node does not depend
      on the mode. *)
  Definition sum_node (EL: enum_layout) {𝔅l} (tyl: typel 𝔅l) (i: fin (length 𝔅l))
      (child: prfn (𝔅l !!ₗ i) → nat → nat → thread_id → thin_ptr → iProp Σ)
      (r: prfn (enumₛ EL 𝔅l)) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    match r with
    | inl _ => False
    | inr s =>
        match psum_proj i s with
        | None => False
        | Some r' => enum_rest EL 𝔅l i l ∗ child r' d g tid (l +ₗ enum_offset EL 𝔅l i)
        end
    end%I.

  (** The node of an enum at the variant [j] of its refinement, with a child for every variant
      ([cs +!! j], at the pattern [pat_nth p j]): the rest of the bytes of variant [j] and the
      payload, as [sum_node] at [j]. *)
  Definition sum_any_node (EL: enum_layout) {𝔅l}
      (cs: hlist (λ 𝔅, lpat → prfn 𝔅 → nat → nat → thread_id → thin_ptr → iProp Σ) 𝔅l)
      (p: lpat) (r: prfn (enumₛ EL 𝔅l)) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    match r with
    | inl _ => False
    | inr s => let 'xinj j r' := to_xsum s in
        enum_rest EL 𝔅l j l ∗ (cs +!! j) (pat_nth p j) r' d g tid (l +ₗ enum_offset EL 𝔅l j)
    end%I.

  (** The nodes of slice places ([design_docs/layout-meta-and-slices.md], §8.4). The
      refinement of a slice place is the list of the refinements of its elements; element [j]
      is at the offset [j * syn_bsize 𝔅] (the stride of an array, [array_offset_eq]), with the
      interpretation [child j]. The nodes are [False] at an unstructured refinement. They
      have no ghost ownership of their own, so they do not depend on the mode. *)
  Definition elems_node {𝔅} (child: nat → prfn 𝔅 → nat → nat → thread_id → thin_ptr → iProp Σ)
      (es: list (prfn 𝔅)) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    [∗ list] j ↦ e ∈ es, child j e d g tid (l +ₗ (j * syn_bsize 𝔅)%nat).

  (** Elements of any number. *)
  Definition slice_node {𝔅} (child: nat → prfn 𝔅 → nat → nat → thread_id → thin_ptr → iProp Σ)
      (r: prfn (sliceₛ 𝔅)) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    match r with
    | inl _ => False
    | inr es => elems_node child es d g tid l
    end%I.

  (** Elements of any number, the element [px_len px 0] by [cx], the others by [c]. *)
  Definition sliceat_node {𝔅} (px: plen)
      (c cx: prfn 𝔅 → nat → nat → thread_id → thin_ptr → iProp Σ)
      (r: prfn (sliceₛ 𝔅)) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    match r with
    | inl _ => False
    | inr es => ⌜px_ok px ∧ px_len px 0 < length es⌝ ∗
        elems_node (λ j, if decide (j = px_len px 0) then cx else c) es d g tid l
    end%I.

  (** Exactly [n] elements. *)
  Definition array_node {𝔅} (n: nat)
      (child: nat → prfn 𝔅 → nat → nat → thread_id → thin_ptr → iProp Σ)
      (r: prfn (sliceₛ 𝔅)) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    match r with
    | inl _ => False
    | inr es => ⌜length es = n⌝ ∗ elems_node child es d g tid l
    end%I.

  (** A slice split after [px_len px] elements: the left part [cl] (the first [px_len px]
      elements) and the right part [cr] (the rest), at the offset of its first element, at the
      refinements of the shapes [sl] and [sr] of their element refinements ([slice_join]); the
      pure fact [px_ok px] (the ownership of the path of a [VariableLength]). (That the parts
      have the same folded type is not a part of the interpretation, which would then depend on
      the type of a hole in a part, see [pctx_own]; it is a condition of simplicity,
      [lty_uok].) *)
  Definition concat_node {𝔅} (px: plen) (sl sr: rshape)
      (cl cr: prfn (sliceₛ 𝔅) → nat → nat → thread_id → thin_ptr → iProp Σ)
      (r: prfn (sliceₛ 𝔅)) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    match r with
    | inl _ => False
    | inr es => ⌜px_ok px ∧ px_len px (length es) ≤ length es⌝ ∗
        cl (slice_join sl (take (px_len px (length es)) es)) d g tid l ∗
        cr (slice_join sr (drop (px_len px (length es)) es)) d g tid (l +ₗ (px_len px (length es) * syn_bsize 𝔅)%nat)
    end%I.

  (** An array viewed as a slice place [child] (at the list of the refinements of the fields
      of the array), with the padding of the array (none, but it holds the alignment of the
      array). (That [child] folds to the slice of the element type is a condition of
      simplicity, [lty_uok].) *)
  Definition asslice_node {𝔅} (n: nat)
      (child: prfn (sliceₛ 𝔅) → nat → nat → thread_id → thin_ptr → iProp Σ)
      (r: prfn (arrayₛ n 𝔅)) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    match r with
    | inl _ => False
    | inr rs => child (inr (parray_to_list rs)) d g tid l ∗
        struct_pad (array_lay n 𝔅) (replicate n 𝔅) l
    end%I.

  (** A nonempty part of [k] elements of a slice place seen as an array [child], at the array
      refinement of the shape [sh] of the refinements of [child] ([arr_join]); [w] is a default
      array value. The part is nonempty ([lty_wfg]): an empty array refinement does not record
      the refinement of a blocked leaf ([arr_join_split]). *)
  Definition asarray_node {𝔅} (k: nat) (sh: rshape) (w: ~~(arrayₛ k 𝔅))
      (child: prfn (arrayₛ k 𝔅) → nat → nat → thread_id → thin_ptr → iProp Σ)
      (r: prfn (sliceₛ 𝔅)) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    match r with
    | inl _ => False
    | inr es => ⌜0 < k ∧ arr_split (arr_join k sh w es) = es⌝ ∗ child (arr_join k sh w es) d g tid l
    end%I.

  (** ** Nodes with a byte state ([design_docs/byte-prophecies.md], §5.3,
      [design_docs/btree-removal.md]): the bytes of the region of the node (up to the next
      pointer) and the marks of its reserved leaves *)

  (** ** Pointer nodes: the bytes of the pointer *)

  (** The cell [ptr_vcell_at] of a pointer at the backend [bk]. *)
  Definition ptr_vcell_atb (bk: bkend) (l: thin_ptr) (l': thin_ptr) (pm: ptr_meta) (bs: list abyte) : iProp Σ :=
    match bk with
    | [] => ptr_vcell_at l l' pm bs
    | _ :: _ => bkbytes bk l bs ∗ ⌜ptr_vbytes l' pm bs⌝ ∗ ⌜thin_ptr_aligned l PTR_ALIGN⌝
    end.
  Lemma ptr_vcell_atb_eq bk l l' pm bs :
    ptr_vcell_atb bk l l' pm bs ⊣⊢ bkmt bk l bs ∗ ⌜ptr_vbytes l' pm bs⌝ ∗ ⌜thin_ptr_aligned l PTR_ALIGN⌝.
  Proof. by destruct bk. Qed.

  (** The bytes of a pointer (the region ends there). *)
  Definition ptr_bcellb (bk: bkend) (l: thin_ptr) (l': thin_ptr) (pm: ptr_meta) (tπ: proph btree)
      : iProp Σ :=
    ∃ bs, ⌜∀ π, tπ π = bt_leaf (inr <$> bs)⌝ ∗ ptr_vcell_atb bk l l' pm bs.
  Notation ptr_bcell := (ptr_bcellb []).

  (** The referent of a nested unique borrow is the region of another body, at the byte state
      [tπ'] pinned in the state of that body. [T] is as for [uniq_node]. *)
  Definition uniq_bnodeb {𝔅} (bk: bkend) (m: nat) (κ': lft) (ty: type 𝔅) (T: iProp Σ)
      (child: positive → prfn 𝔅 → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ)
      (r: prfn (uniq_borₛ 𝔅)) (tπ: proph btree) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    match r with
    | inl _ => False
    | inr (l', r', ξi) => ∃ tπ', ptr_bcellb bk l l' (prfn_pmeta r') tπ ∗ ⌜ty_vvalid ty l' (prfn_wit r')⌝ ∗ vptr_ok l' (prfn_wit r') ∗ ⧗(2 + m) ∗
        time_ctx ∗ T ∗ ▷^m (κ' ⊑ ty_lft ty ∗
          ∃ d' g', ⌜S d' ≤ d ∧ g' ≤ g⌝ ∗ child ξi r' tπ' d' g' tid l')
    end%I.
  Notation uniq_bnode := (uniq_bnodeb []).
  (** The pointee of a box starts a region of its own, at the byte state [tπ']: its bytes are
      those recorded in the refinement, overlaid with the byte prophecies of its prophetic
      leaves ([prfn_breg]), and its marks keep the current bytes of its reserved leaves. *)
  Definition own_bnodeb {𝔅} (bk: bkend) (m: nat) (n: nat)
      (child: prfn 𝔅 → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ)
      (r: prfn (boxₛ 𝔅)) (tπ: proph btree) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    match r with
    | inl _ => False
    | inr (l', bs, r') => ∃ tπ',
        ptr_bcellb bk l l' (prfn_pmeta r') tπ ∗ ⌜oroot_ok l' (prfn_wit r')⌝ ∗ vptr_ok l' (prfn_wit r') ∗ ⌜d ≠ 0%nat⌝ ∗
        ▷^m (oroot_fr n (prfn_wit r') l') ∗ ⌜∀ π, bt_bytes (tπ' π) = prfn_breg r' bs π⌝ ∗
        ⌜∀ π, bmark_ok (bt_marks (tπ' π)) bs⌝ ∗ child r' tπ' (pred d) g tid l'
    end%I.
  Notation own_bnode := (own_bnodeb []).
  (** What the node of a resolved unique borrow at [κ'] keeps of its body ([lty_ruleaf]): for a
      leaf referent at [r'], the guard of its bytes and its sharing predicate at [κ'], the
      observation of the resolution of the prophecy variable and the persistent
      component of the body, at the depths and index of the body; for a compound referent,
      the observation of the resolution at the denotation of [r']. *)
  Definition res_upers {𝔅} (k: option bool) (κ': lft) (ty: type 𝔅) (r': prfn 𝔅) (ξi: positive)
      (d g: nat) (tid: thread_id) (l': thin_ptr) : iProp Σ :=
    match k with
    | None => False
    | Some false => ⟨π, (π (uniq_prvar (prfn_wit r') ξi)).1 = prfn_den r' π⟩
    | Some true => ∃ d' g' idx, ⌜S d' ≤ d ∧ g' ≤ g⌝ ∗
        vbytes_shr κ' 1 ty l' (prfn_wit r') ∗ ty.(ty_shr) κ' (prfn_wit r') d' g' tid ∗
        ⟨π, (π (uniq_prvar (prfn_wit r') ξi)).1 = vπ (prfn_wit r') π⟩ ∗
        uniq_body_pers_component ty (prfn_wit r') ξi d' g' idx κ' tid l'
    end%I.

  Global Instance res_upers_persistent {𝔅} k κ' (ty: type 𝔅) r' ξi d g tid l' :
    Persistent (res_upers k κ' ty r' ξi d g tid l').
  Proof. destruct k as [[]|]; apply _. Qed.

  Lemma res_upers_depth_mono {𝔅} k κ' (ty: type 𝔅) r' ξi d g d' g' tid l' :
    d ≤ d' → g ≤ g' → res_upers k κ' ty r' ξi d g tid l' ⊢ res_upers k κ' ty r' ξi d' g' tid l'.
  Proof.
    intros ??. destruct k as [[]|]; [|done|done].
    iIntros "(%d1 & %g1 & %idx & %Hle & H)". iExists d1, g1, idx. iFrame. iPureIntro. lia.
  Qed.

  Definition res_bnodeb {𝔅} (bk: bkend) (m: nat) (κ': lft) (ty: type 𝔅) (k: option bool)
      (child: prfn 𝔅 → nat → nat → thread_id → thin_ptr → iProp Σ)
      (r: prfn (uniq_borₛ 𝔅)) (tπ: proph btree) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    match r with
    | inl _ => False
    | inr (l', r', ξi) =>
        ptr_bcellb bk l l' (prfn_pmeta r') tπ ∗ ⌜ty_vvalid ty l' (prfn_wit r')⌝ ∗ vptr_ok l' (prfn_wit r') ∗
        ▷^m (κ' ⊑ ty_lft ty ∗ res_upers k κ' ty r' ξi d g tid l' ∗
          ∃ d' g', ⌜S d' ≤ d ∧ g' ≤ g⌝ ∗ child r' d' g' tid l')
    end%I.
  Notation res_bnode := (res_bnodeb []).

  (** The byte tree of a struct: the trees [tπs] of the fields at their offsets [offsets], over
      the padding [bs] (a list of the size of the struct). *)
  Definition struct_tree (offsets: list nat) (tπs: list (proph btree)) (bs: list abyte)
      : proph btree :=
    λ π, bt_fill offsets ((λ tπ, tπ π) <$> tπs) (inr <$> bs).

  Fixpoint fields_bnode {𝔅l} (offsets: list nat)
      (cs: hlist (λ 𝔅, lpat → prfn 𝔅 → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ) 𝔅l)
      (ps: list lpat) {struct cs} :
      plist (λ 𝔅, prfn 𝔅) 𝔅l → list (proph btree) → nat → nat → thread_id → thin_ptr → iProp Σ :=
    match cs in hlist _ 𝔅l return
      plist (λ 𝔅, prfn 𝔅) 𝔅l → list (proph btree) → nat → nat → thread_id → thin_ptr → iProp Σ with
    | +[] => λ _ bπs _ _ _ _, ⌜bπs = []⌝
    | c +:: cs' => λ rs bπs d g tid l,
        match offsets, bπs with
        | o :: offsets', bπ :: bπs' => c (default PatLeaf (head ps)) (phd rs) bπ d g tid (l +ₗ o) ∗
            fields_bnode offsets' cs' (tail ps) (ptl rs) bπs' d g tid l
        | _, _ => False
        end
    end%I.

  (** The padding [struct_vpad_at] at the backend [bk]. *)
  Definition pad_own_atb (bk: bkend) (l: thin_ptr) (fs: list (nat * mty)) (sz: nat) (bs: list abyte)
      : iProp Σ :=
    ⌜length bs = sz⌝ ∗
      [∗ list] i ↦ b ∈ bs, if decide (in_field fs i) then emp else bkmt bk (l +ₗ i) [b].
  Definition struct_vpad_atb (bk: bkend) (L: struct_layout) (u: bool) (𝔄l: syn_typel)
      (pm: ptr_meta) (l: thin_ptr) (bs: list abyte) : iProp Σ :=
    match bk with
    | [] => struct_vpad_at L u 𝔄l pm l bs
    | _ :: _ =>
      (if u then
        pad_own_atb bk l (mty_tfields (lm_vmty (syn_meta (gstructₛ L true 𝔄l)) pm))
          (mty_size (lm_vmty (syn_meta (gstructₛ L true 𝔄l)) pm)) bs ∗
        ⌜thin_ptr_aligned l (syn_align (gstructₛ L true 𝔄l))⌝
      else pad_own_atb bk l (struct_fields L 𝔄l) (struct_size L 𝔄l) bs ∗
        ⌜thin_ptr_aligned l (syn_align (structₛ L 𝔄l))⌝)%I
    end.

  Definition struct_bnodeb {𝔅l} (bk: bkend) (L: struct_layout) (u: bool)
      (cs: hlist (λ 𝔅, lpat → prfn 𝔅 → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ) 𝔅l)
      (ps: list lpat) (r: prfn (gstructₛ L u 𝔅l)) (tπ: proph btree) (d g: nat) (tid: thread_id)
      (l: thin_ptr) : iProp Σ :=
    match r with
    | inl _ => False
    | inr rs => ∃ tπs bs, ⌜∀ π, tπ π = struct_tree (struct_goffsets L u 𝔅l (prfn_pmeta r)) tπs bs π⌝ ∗
        fields_bnode (struct_goffsets L u 𝔅l (prfn_pmeta r)) cs ps rs tπs d g tid l ∗
        struct_vpad_atb bk L u 𝔅l (prfn_pmeta r) l bs
    end%I.
  Notation struct_bnode := (struct_bnodeb []).

  (** ** Enums and unions at a variant: the rest around the payload *)

  (** The rest [enum_rest_at] at the backend [bk]. *)
  Definition enum_rest_atb (bk: bkend) (EL: enum_layout) (𝔅l: syn_typel) (i: fin (length 𝔅l))
      (l: thin_ptr) (b1 b2: list abyte) : iProp Σ :=
    match bk with
    | [] => enum_rest_at EL 𝔅l i l b1 b2
    | _ :: _ => bkbytes bk l b1 ∗ bkbytes bk (l +ₗ (enum_offset EL 𝔅l i + syn_bsize (𝔅l !!ₗ i))%nat) b2 ∗
        ⌜enum_rest_ok EL 𝔅l i b1 b2⌝ ∗ ⌜thin_ptr_aligned l (syn_align (enumₛ EL 𝔅l))⌝ ∗
        enum_wit EL 𝔅l l
    end%I.

  Definition sum_bnodeb (bk: bkend) (EL: enum_layout) {𝔅l} (tyl: typel 𝔅l) (i: fin (length 𝔅l))
      (child: prfn (𝔅l !!ₗ i) → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ)
      (r: prfn (enumₛ EL 𝔅l)) (tπ: proph btree) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    match r with
    | inl _ => False
    | inr s =>
        match psum_proj i s with
        | None => False
        | Some r' => ∃ b1 b2 tπ', ⌜∀ π, tπ π = bt_mid (inr <$> b1) (tπ' π) (inr <$> b2)⌝ ∗
            enum_rest_atb bk EL 𝔅l i l b1 b2 ∗ child r' tπ' d g tid (l +ₗ enum_offset EL 𝔅l i)
        end
    end%I.
  Notation sum_bnode := (sum_bnodeb []).
  (** As [sum_bnode] at the variant [j] of the refinement, with the child [cs +!! j]. *)
  Definition sum_any_bnodeb (bk: bkend) (EL: enum_layout) {𝔅l}
      (cs: hlist (λ 𝔅, lpat → prfn 𝔅 → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ) 𝔅l)
      (p: lpat) (r: prfn (enumₛ EL 𝔅l)) (tπ: proph btree) (d g: nat) (tid: thread_id) (l: thin_ptr)
      : iProp Σ :=
    match r with
    | inl _ => False
    | inr s => let 'xinj j r' := to_xsum s in
        ∃ b1 b2 tπ', ⌜∀ π, tπ π = bt_mid (inr <$> b1) (tπ' π) (inr <$> b2)⌝ ∗
          enum_rest_atb bk EL 𝔅l j l b1 b2 ∗
          (cs +!! j) (pat_nth p j) r' tπ' d g tid (l +ₗ enum_offset EL 𝔅l j)
    end%I.
  Notation sum_any_bnode := (sum_any_bnodeb []).

  (** ** Unfolded unions ([UnionLty], [design_docs/union-counting.md], §3.2)

      The bytes of an unfolded union are in a counting storage [γ] ([guarding/lib/vcounting.v])
      that stores them at the backend [bk] of the union. The node holds a slot per byte
      ([bkslots]): the counter of the byte, at the number of valid fields that cover it
      ([ucover]), or the empty counter at an exclusive byte (a byte of a blocked leaf of a field,
      [union_excl], [lty_excl]: the leaf owns it in memory). The valid fields are at the
      backend [γ :: bk]: they hold the tokens of their bytes. *)

  (** The exclusive bytes [Xs !! j] of the fields at their offsets (those in the range of
      the field). *)
  Definition union_excl (UL: union_layout) (𝔅l: syn_typel) (Xs: list (list nat)) : list nat :=
    concat (imap (λ j ks, (λ k, union_offset UL 𝔅l j + k)%nat <$>
      filter (λ k, k < default 0%nat ((syn_bsize <$> 𝔅l) !! j))%nat ks) Xs).

  (** The exclusive bytes of a place, relative to its location: the bytes of its blocked and
      drop-blocked leaves, which own their bytes in memory at any backend. [m] is the length of
      a slice place when it is known ([Some n]: the slice place of an array of [n] elements,
      [AsSliceLty n], and its parts); at an unknown length ([None]) a slice place counts the
      exclusive bytes of its arrays of known length and of the focused elements only. The left
      part of a split of [n] elements has [px_len px n `min` n] of them, as [take]. *)
  Fixpoint slty_excl (m: option nat) {𝔄} (lt: lty 𝔄) : list nat :=
    match lt with
    | @UniqBlocked _ _ 𝔅 _ _ | @DropBlocked _ _ 𝔅 _ _ => seq 0 (syn_bsize 𝔅)
    | ShrBlocked lt' _ | OpenedLty lt' _ _ _ => slty_excl m lt'
    | AsSliceLty n _ lt' => slty_excl (Some n) lt'
    | AsArrayLty _ _ _ lt' => slty_excl None lt'
    | @GStructLty _ _ 𝔅l L u lts =>
        concat (zip_with (λ o ks, (λ k, o + k)%nat <$> ks) (struct_goffsets L u 𝔅l PMThin)
          (hcmap (λ _ lt, slty_excl None lt) lts))
    | @SumLty _ _ 𝔅l EL _ i lt' => (λ k, enum_offset EL 𝔅l i + k)%nat <$> slty_excl None lt'
    | @SliceLty _ _ 𝔅 lt' =>
        match m with
        | Some n => concat ((λ j, (λ k, j * syn_bsize 𝔅 + k)%nat <$> slty_excl None lt') <$> seq 0 n)
        | None => []
        end
    | @ArrayLty _ _ 𝔅 n lt' =>
        concat ((λ j, (λ k, j * syn_bsize 𝔅 + k)%nat <$> slty_excl None lt') <$> seq 0 n)
    | @ConcatLty _ _ 𝔅 l r px =>
        match m with
        | Some n => slty_excl (Some (px_len px n `min` n)) l ++
            ((λ k, px_len px n * syn_bsize 𝔅 + k)%nat <$> slty_excl (Some (n - px_len px n)) r)
        | None => slty_excl None l ++ ((λ k, px_len px 0 * syn_bsize 𝔅 + k)%nat <$> slty_excl None r)
        end
    | @SliceAtLty _ _ 𝔅 lt0 px lt_x =>
        match m with
        | Some n => ((λ k, px_len px 0 * syn_bsize 𝔅 + k)%nat <$> slty_excl None lt_x) ++
            concat ((λ j, if decide (j = px_len px 0) then [] else
              (λ k, j * syn_bsize 𝔅 + k)%nat <$> slty_excl None lt0) <$> seq 0 n)
        | None => (λ k, px_len px 0 * syn_bsize 𝔅 + k)%nat <$> slty_excl None lt_x
        end
    | @UnionLty _ _ 𝔅l UL _ lts => union_excl UL 𝔅l
        (hcmap (λ _ ol, match ol with Some lt => slty_excl None lt | None => [] end) lts)
    (* An enum at any variant: the exclusive bytes of every component at its offset (those of
       the variant of the value are [slty_vexcl]). *)
    | @SumAnyLty _ _ 𝔅l EL lts =>
        concat (imap (λ j ks, (λ k, enum_offset EL 𝔅l j + k)%nat <$> ks) (hcmap (λ _ lt, slty_excl None lt) lts))
    | _ => []
    end.

  (** The exclusive bytes of a place of a sized type, or of a slice place of unknown length. *)
  Notation lty_excl lt := (slty_excl None lt).

  (** The exclusive bytes of a place as a function of its length (the exclusive bytes [Xh] of
      the hole of a context, [pctx_excl]). *)
  Definition lty_xexcl {𝔄} (lt: lty 𝔄) : option nat → list nat := λ m, slty_excl m lt.

  Lemma lty_xexcl_ext {𝔄} (lt lt': lty 𝔄) :
    (∀ m, slty_excl m lt = slty_excl m lt') → lty_xexcl lt = lty_xexcl lt'.
  Proof. intros H. apply functional_extensionality=> m. apply H. Qed.

  (** A place of a sized type is not a slice place: its exclusive bytes do not depend on the
      length. *)
  Lemma slty_excl_sized {𝔄} (lt: lty 𝔄) m : syn_sized 𝔄 → slty_excl m lt = lty_excl lt.
  Proof.
    induction lt; intros Hs; cbn [slty_excl]; try done; try by rewrite IHlt.
    all: exfalso; by apply (syn_sized_slice _ Hs).
  Qed.

  Lemma lty_xexcl_sized {𝔄} (lt: lty 𝔄) : syn_sized 𝔄 → lty_xexcl lt = λ _, lty_excl lt.
  Proof. intros Hs. apply functional_extensionality=> m. by apply slty_excl_sized. Qed.

  Lemma lty_xexcl_nil {𝔄} (lt: lty 𝔄) : (∀ m, slty_excl m lt = []) → lty_xexcl lt = λ _, [].
  Proof. intros H. apply functional_extensionality=> m. apply H. Qed.

  Lemma lty_xexcl_sized_eq {𝔄} (lt lt': lty 𝔄) :
    syn_sized 𝔄 → lty_excl lt = lty_excl lt' → lty_xexcl lt = lty_xexcl lt'.
  Proof. intros Hs H. by rewrite !lty_xexcl_sized // H. Qed.

  Local Lemma concat_seq_shift (E: list nat) (sz a b k: nat) :
    (λ x, a * sz + x)%nat <$> concat ((λ j, (λ x, j * sz + x)%nat <$> E) <$> seq b k) =
    concat ((λ j, (λ x, j * sz + x)%nat <$> E) <$> seq (a + b) k).
  Proof.
    induction k as [|k IH] in b |- *; [done|]. rewrite /= fmap_app -Nat.add_succ_r -IH.
    f_equal. rewrite -list_fmap_compose. apply list_fmap_ext=> ??? /=. lia.
  Qed.

  (** A split of a uniform slice place has the exclusive bytes of the whole. *)
  Lemma slty_excl_concat_slice {𝔄} (lt: lty 𝔄) px m :
    slty_excl m (ConcatLty (SliceLty lt) (SliceLty lt) px) = slty_excl m (SliceLty lt).
  Proof.
    destruct m as [n|]; cbn [slty_excl]; [|done].
    destruct (decide (px_len px n ≤ n)) as [Ha|Ha].
    - rewrite (Nat.min_l _ _ Ha) concat_seq_shift Nat.add_0_r.
      have -> : seq 0 n = seq 0 (px_len px n) ++ seq (0 + px_len px n) (n - px_len px n).
      { rewrite -seq_app. f_equal. lia. }
      by rewrite fmap_app concat_app.
    - rewrite Nat.min_r; [|lia]. by rewrite (_ : n - px_len px n = 0); [rewrite /= app_nil_r|lia].
  Qed.

  Lemma lty_xexcl_concat_slice {𝔄} (lt: lty 𝔄) px :
    lty_xexcl (ConcatLty (SliceLty lt) (SliceLty lt) px) = lty_xexcl (SliceLty lt).
  Proof. apply lty_xexcl_ext=> m. apply slty_excl_concat_slice. Qed.

  Lemma lty_xexcl_asslice_eq {𝔄} n `{!ArrayLen n} (ty: type 𝔄) (lt lt': lty (sliceₛ 𝔄)) :
    lty_xexcl lt' = lty_xexcl lt → lty_xexcl (AsSliceLty n ty lt') = lty_xexcl (AsSliceLty n ty lt).
  Proof. intros H. apply lty_xexcl_ext=> m. exact (f_equal (λ f, f (Some n)) H). Qed.

  (** The exclusive bytes of the fields of a union, relative to the fields. *)
  Definition ults_excl {𝔅l} (lts: hlist (λ 𝔅, option (lty 𝔅)) 𝔅l) : list (list nat) :=
    hcmap (λ _ ol, match ol with Some lt => lty_excl lt | None => [] end) lts.

  Lemma lty_excl_union {𝔅l} UL (tyl: typel 𝔅l) (lts: hlist (λ 𝔅, option (lty 𝔅)) 𝔅l) :
    lty_excl (UnionLty UL tyl lts) = union_excl UL 𝔅l (ults_excl lts).
  Proof. done. Qed.

  (** The exclusive bytes of a place at its refinement [r] ([design_docs/vexcl-design.md]): as
      [slty_excl], with the children at the refinements that the interpretation gives them
      ([ltype_obownb]), and an enum at any variant at the variant of [r] ([sum_any_bnodeb]:
      the other components own nothing). Only the structure of [r] is read. At a refinement of
      another shape (where the interpretation of a compound place is [False]) the value is the
      static one, [slty_excl]. *)
  Fixpoint slty_vexcl (m: option nat) {𝔄} (lt: lty 𝔄) {struct lt} : prfn 𝔄 → list nat :=
    match lt in lty 𝔄 return prfn 𝔄 → list nat with
    | @UniqBlocked _ _ 𝔅 _ _ | @DropBlocked _ _ 𝔅 _ _ => λ _, seq 0 (syn_bsize 𝔅)
    | ShrBlocked lt' _ | OpenedLty lt' _ _ _ => slty_vexcl m lt'
    | AsSliceLty n _ lt' => λ r, match r with
        | inr rs => slty_vexcl (Some n) lt' (inr (parray_to_list rs))
        | inl _ => slty_excl (Some n) lt'
        end
    | @AsArrayLty _ _ 𝔅 k _ _ w lt' => λ r, slty_vexcl None lt' (arr_join k (lty_rshape lt') w (prfn_list r))
    | @GStructLty _ _ 𝔅l L u lts => λ r, match r with
        | inr rs => concat (zip_with (λ o ks, (λ k, o + k)%nat <$> ks) (struct_goffsets L u 𝔅l PMThin)
            (hcmap (λ _ fr, fr.1 fr.2) (hzip_with (G:=λ 𝔅, prfn 𝔅) (λ _, pair)
              (hmap (G:=λ 𝔅, prfn 𝔅 → list nat) (λ _ lt, slty_vexcl None lt) lts) rs)))
        | inl _ => slty_excl m (GStructLty L u lts)
        end
    | @SumLty _ _ 𝔅l EL tyl i lt' => λ r, match r with
        | inr s => match psum_proj i s with
            | Some r' => (λ k, enum_offset EL 𝔅l i + k)%nat <$> slty_vexcl None lt' r'
            | None => slty_excl m (SumLty EL tyl i lt')
            end
        | inl _ => slty_excl m (SumLty EL tyl i lt')
        end
    | @SumAnyLty _ _ 𝔅l EL lts => λ r, match r with
        | inr s => let 'xinj j r' := to_xsum s in
            (λ k, enum_offset EL 𝔅l j + k)%nat <$>
              (hmap (G:=λ 𝔅, prfn 𝔅 → list nat) (λ _ lt, slty_vexcl None lt) lts +!! j) r'
        | inl _ => slty_excl m (SumAnyLty EL lts)
        end
    | @SliceLty _ _ 𝔅 lt' => λ r,
        match m with
        | Some n => concat ((λ j, (λ k, j * syn_bsize 𝔅 + k)%nat <$>
            match prfn_list r !! j with Some e => slty_vexcl None lt' e | None => slty_excl None lt' end)
              <$> seq 0 n)
        | None => []
        end
    | @ArrayLty _ _ 𝔅 n lt' => λ r,
        concat ((λ j, (λ k, j * syn_bsize 𝔅 + k)%nat <$>
          match prfn_list r !! j with Some e => slty_vexcl None lt' e | None => slty_excl None lt' end)
            <$> seq 0 n)
    | @ConcatLty _ _ 𝔅 l r px => λ rr,
        let es := prfn_list rr in
        match m with
        | Some n => slty_vexcl (Some (px_len px n `min` n)) l
              (slice_join (lty_rshape l) (take (px_len px (length es)) es)) ++
            ((λ k, px_len px n * syn_bsize 𝔅 + k)%nat <$> slty_vexcl (Some (n - px_len px n)) r
              (slice_join (lty_rshape r) (drop (px_len px (length es)) es)))
        | None => slty_vexcl None l (slice_join (lty_rshape l) (take (px_len px (length es)) es)) ++
            ((λ k, px_len px 0 * syn_bsize 𝔅 + k)%nat <$>
              slty_vexcl None r (slice_join (lty_rshape r) (drop (px_len px (length es)) es)))
        end
    | @SliceAtLty _ _ 𝔅 lt0 px lt_x => λ r,
        let es := prfn_list r in
        let ex := match es !! px_len px 0 with Some e => slty_vexcl None lt_x e | None => slty_excl None lt_x end in
        match m with
        | Some n => ((λ k, px_len px 0 * syn_bsize 𝔅 + k)%nat <$> ex) ++
            concat ((λ j, if decide (j = px_len px 0) then [] else
              (λ k, j * syn_bsize 𝔅 + k)%nat <$>
                match es !! j with Some e => slty_vexcl None lt0 e | None => slty_excl None lt0 end)
              <$> seq 0 n)
        | None => (λ k, px_len px 0 * syn_bsize 𝔅 + k)%nat <$> ex
        end
    | @UnionLty _ _ 𝔅l UL tyl lts => λ r, match r with
        | inr (_, rs) => union_excl UL 𝔅l
            (hcmap (λ _ fo, fo.1 fo.2) (hzip_with (G:=λ 𝔅, option (prfn 𝔅)) (λ _, pair)
              (hmap (G:=λ 𝔅, option (prfn 𝔅) → list nat) (λ _ ol, match ol with
                | Some lt => λ or, match or with Some r' => slty_vexcl None lt r' | None => slty_excl None lt end
                | None => λ _, [] end) lts) rs))
        | inl _ => slty_excl m (UnionLty UL tyl lts)
        end
    | _ => λ _, []
    end.

  (** The exclusive bytes of the valid fields [lts] of a union at their refinements [rs]. *)
  Definition ults_vexcl {𝔅l} (lts: hlist (λ 𝔅, option (lty 𝔅)) 𝔅l)
      (rs: plist (λ 𝔅, option (prfn 𝔅)) 𝔅l) : list (list nat) :=
    hcmap (λ _ fo, fo.1 fo.2) (hzip_with (G:=λ 𝔅, option (prfn 𝔅)) (λ _, pair)
      (hmap (G:=λ 𝔅, option (prfn 𝔅) → list nat) (λ _ ol, match ol with
        | Some lt => λ or, match or with Some r' => slty_vexcl None lt r' | None => slty_excl None lt end
        | None => λ _, [] end) lts) rs).

  (** The same at a refinement of the union ([ults_excl] at a refinement of another shape). *)
  Definition ults_rvexcl {UL 𝔅l} (lts: hlist (λ 𝔅, option (lty 𝔅)) 𝔅l) (r: prfn (unionₛ UL 𝔅l))
      : list (list nat) :=
    match r with inr (_, rs) => ults_vexcl lts rs | inl _ => ults_excl lts end.

  Lemma hcmap_hzip_hmap_lookup {F G: syn_type → Type} {Y} (f: ∀ X, F X → G X → Y) {Xl}
      (xl: hlist F Xl) (yl: plist G Xl) (j: fin (length Xl)) :
    hcmap (λ _ fr, fr.1 fr.2) (hzip_with (G:=G) (λ _, pair) (hmap (G:=λ X, G X → Y) f xl) yl) !! fin_to_nat j =
      Some (f _ (xl +!! j) (yl -!! j)).
  Proof.
    revert yl. induction xl as [|X Xl x xl IH]; intros yl; inv_fin j; [|intros j]; destruct yl; [done|apply IH].
  Qed.

  Lemma hcmap_hzip_hmap_lookup_inv {F G: syn_type → Type} {Y} (f: ∀ X, F X → G X → Y) {Xl}
      (xl: hlist F Xl) (yl: plist G Xl) i y :
    hcmap (λ _ fr, fr.1 fr.2) (hzip_with (G:=G) (λ _, pair) (hmap (G:=λ X, G X → Y) f xl) yl) !! i = Some y →
    ∃ j: fin (length Xl), fin_to_nat j = i ∧ y = f _ (xl +!! j) (yl -!! j).
  Proof.
    revert i yl. induction xl as [|X Xl x xl IH]; intros i yl; [done|]. destruct yl as [y0 yl], i as [|i]; simpl.
    - intros [= <-]. by exists 0%fin.
    - intros (j & <- & ->)%IH. by exists (FS j).
  Qed.

  Lemma ults_vexcl_lookup {𝔅l} (lts: hlist (λ 𝔅, option (lty 𝔅)) 𝔅l) rs (j: fin (length 𝔅l)) :
    ults_vexcl lts rs !! fin_to_nat j = Some (match lts +!! j with
      | Some lt => match rs -!! j with Some r' => slty_vexcl None lt r' | None => lty_excl lt end
      | None => [] end).
  Proof. rewrite /ults_vexcl hcmap_hzip_hmap_lookup. by destruct (lts +!! j). Qed.

  Lemma ults_vexcl_lookup_inv {𝔅l} (lts: hlist (λ 𝔅, option (lty 𝔅)) 𝔅l) rs i ks :
    ults_vexcl lts rs !! i = Some ks → ∃ j: fin (length 𝔅l), fin_to_nat j = i ∧ ks = match lts +!! j with
      | Some lt => match rs -!! j with Some r' => slty_vexcl None lt r' | None => lty_excl lt end
      | None => [] end.
  Proof.
    rewrite /ults_vexcl. intros (j & <- & ->)%hcmap_hzip_hmap_lookup_inv. exists j. split; [done|].
    by destruct (lts +!! j).
  Qed.

  Lemma slty_vexcl_union {𝔅l} m UL (tyl: typel 𝔅l) (lts: hlist (λ 𝔅, option (lty 𝔅)) 𝔅l) r :
    slty_vexcl m (UnionLty UL tyl lts) r = union_excl UL 𝔅l (ults_rvexcl lts r).
  Proof. by destruct r as [|[]]. Qed.

  (** The exclusive bytes of a place at the length [m] of the hole of a context, at the
      refinement [r] of the hole (the [Xh] of a frame). *)
  Definition lty_vxexcl {𝔄} (lt: lty 𝔄) (r: prfn 𝔄) : option nat → list nat := λ m, slty_vexcl m lt r.

  (** No enum at any variant, outside the pointees of pointers: the exclusive bytes do not
      depend on the refinement ([slty_vexcl_static]). *)
  Fixpoint lty_sumany_free {𝔄} (lt: lty 𝔄) : Prop :=
    match lt with
    | SumAnyLty _ _ => False
    | ShrBlocked lt' _ | OpenedLty lt' _ _ _ | AsSliceLty _ _ lt' | AsArrayLty _ _ _ lt'
    | SumLty _ _ _ lt' | SliceLty lt' | ArrayLty _ lt' => lty_sumany_free lt'
    | GStructLty _ _ lts => foldr and True (hcmap (λ _ lt, lty_sumany_free lt) lts)
    | ConcatLty l r _ | SliceAtLty l _ r => lty_sumany_free l ∧ lty_sumany_free r
    | UnionLty _ _ lts => foldr and True
        (hcmap (λ _ ol, match ol with Some lt => lty_sumany_free lt | None => True end) lts)
    | _ => True
    end.

  Local Lemma hcmap_hzip_hmap {F G: syn_type → Type} {Y} (f: ∀ X, F X → G X → Y)
      (g: ∀ X, F X → Y) (P: ∀ X, F X → Prop) {Xl} (xl: hlist F Xl) (yl: plist G Xl) :
    HForall P xl → (∀ X x y, P X x → f X x y = g X x) →
    hcmap (λ _ fr, fr.1 fr.2) (hzip_with (G:=G) (λ _, pair) (hmap (G:=λ X, G X → Y) f xl) yl) =
      hcmap g xl.
  Proof.
    intros HP Hf. revert yl. induction HP as [|X Xl x xl Hx HP IH]; intros yl; [done|].
    destruct yl as [y yl]. cbn. f_equal; [by apply Hf|apply IH].
  Qed.

  Local Lemma hcmap_hzip_hmap_sub {F G: syn_type → Type} (f: ∀ X, F X → G X → list nat)
      (g: ∀ X, F X → list nat) (P: ∀ X, F X → Prop) {Xl} (xl: hlist F Xl) (yl: plist G Xl) :
    HForall P xl → (∀ X x y, P X x → f X x y ⊆ g X x) →
    Forall2 (⊆) (hcmap (λ _ fr, fr.1 fr.2) (hzip_with (G:=G) (λ _, pair) (hmap (G:=λ X, G X → list nat) f xl) yl))
      (hcmap g xl).
  Proof.
    intros HP Hf. revert yl. induction HP as [|X Xl x xl Hx HP IH]; intros yl; [constructor|].
    destruct yl as [y yl]. cbn. constructor; [by apply Hf|apply IH].
  Qed.

  Local Lemma shift_sub (o: nat) (A B: list nat) : A ⊆ B → (λ k, o + k)%nat <$> A ⊆ (λ k, o + k)%nat <$> B.
  Proof. intros H k (k0 & -> & Hk)%elem_of_list_fmap. apply elem_of_list_fmap. eauto. Qed.

  Local Lemma concat_sub (A B: list (list nat)) : Forall2 (⊆) A B → concat A ⊆ concat B.
  Proof.
    induction 1 as [|a b A B Hab _ IH]; [done|]. cbn [concat].
    intros k [Hk|Hk]%elem_of_app; apply elem_of_app; [left; by apply Hab|right; by apply IH].
  Qed.

  Local Lemma concat_zip_shift_sub (offs: list nat) (A B: list (list nat)) :
    Forall2 (⊆) A B →
    concat (zip_with (λ o ks, (λ k, o + k)%nat <$> ks) offs A) ⊆
      concat (zip_with (λ o ks, (λ k, o + k)%nat <$> ks) offs B).
  Proof.
    intros H. apply concat_sub. revert offs. induction H as [|a b A B Hab _ IH]; intros [|o offs];
      cbn; constructor; [by apply shift_sub|apply IH].
  Qed.

  Local Lemma concat_fmap_sub {X} (f g: X → list nat) (l: list X) :
    (∀ x, x ∈ l → f x ⊆ g x) → concat (f <$> l) ⊆ concat (g <$> l).
  Proof.
    intros H. apply concat_sub. induction l as [|x l IH]; cbn; constructor.
    - apply H. by left.
    - apply IH. intros y Hy. apply H. by right.
  Qed.

  Lemma union_excl_sub UL 𝔅l (A B: list (list nat)) :
    Forall2 (⊆) A B → union_excl UL 𝔅l A ⊆ union_excl UL 𝔅l B.
  Proof.
    intros HAB k Hk. rewrite /union_excl in Hk |- *.
    apply elem_of_list_In, in_concat in Hk as (ks & Hks & Hk). apply elem_of_list_In in Hks, Hk.
    apply elem_of_lookup_imap in Hks as (j & ks0 & -> & Hj).
    destruct (Forall2_lookup_l _ _ _ _ _ HAB Hj) as (ks1 & Hj1 & Hsub).
    apply elem_of_list_In, in_concat. eexists. split.
    { apply elem_of_list_In, elem_of_lookup_imap. eauto. }
    apply elem_of_list_In. apply elem_of_list_fmap in Hk as (k0 & -> & Hk0).
    apply elem_of_list_fmap. exists k0. split; [done|].
    apply elem_of_list_filter in Hk0 as [Hlt Hk0]. apply elem_of_list_filter. split; [done|by apply Hsub].
  Qed.

  Lemma union_excl_eq UL 𝔅l (A B: list (list nat)) : A = B → union_excl UL 𝔅l A = union_excl UL 𝔅l B.
  Proof. by intros ->. Qed.

  (** Without enums at any variant, the exclusive bytes do not depend on the refinement. *)
  Lemma slty_vexcl_static {𝔄} (lt: lty 𝔄) : lty_sumany_free lt → ∀ m r, slty_vexcl m lt r = slty_excl m lt.
  Proof.
    induction 𝔄, lt as [𝔄 ty|𝔄 ty α|𝔄 lt κ' IH|𝔄 n lt IH|𝔄l L u lts IH|𝔄 ltc α IHc|𝔄l EL tyl i lt IH|𝔄 lt κ' IH|𝔄 ty|𝔄 lt κ' IH|𝔄 ty|𝔄 lt0 IH0|𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2|𝔄 n Hn ty0 lt IH|𝔄l UL tyl ults IHu|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX]
      using lty_ind'; intros Hf mx r; cbn [lty_sumany_free] in Hf; try done; cbn [slty_vexcl slty_excl].
    - destruct r as [|rs]; [done|]. f_equal. f_equal.
      apply (hcmap_hzip_hmap _ _ (λ _ lt, lty_sumany_free lt ∧ ∀ m r, slty_vexcl m lt r = slty_excl m lt)).
      + apply foldr_and_hcmap in Hf. apply HForall_hlookup_iff=> j.
        have Hj := HForall_hlookup _ _ j Hf. split; [done|]. by apply (HForall_hlookup _ _ j IH).
      + intros ??? [_ H]. apply H.
    - by apply IHc.
    - destruct r as [|s]; [done|]. destruct (psum_proj i s); [|done]. by rewrite IH.
    - destruct mx; [|done]. f_equal. apply list_fmap_ext=> ? j _. f_equal.
      destruct (prfn_list r !! j); [by apply IH0|done].
    - f_equal. apply list_fmap_ext=> ? j _. f_equal. destruct (prfn_list r !! j); [by apply IH|done].
    - destruct Hf as [Hf1 Hf2]. destruct mx; by rewrite IH1 // IH2.
    - destruct r as [|rs]; [done|]. by apply IH.
    - destruct r as [|[rc rs]]; [done|]. f_equal.
      apply (hcmap_hzip_hmap _ _ (λ _ ol, match ol with
        | Some lt => lty_sumany_free lt ∧ ∀ m r, slty_vexcl m lt r = slty_excl m lt | None => True end)).
      + apply foldr_and_hcmap in Hf. apply HForall_hlookup_iff=> j.
        have Hj := HForall_hlookup _ _ j Hf. have Hu := HForall_hlookup _ _ j IHu. cbn in Hj, Hu.
        destruct (ults +!! j) as [lt|]; [|done]. split; [done|]. by apply Hu.
      + intros ? [lt|] [y|]; cbn; [intros [_ H]; apply H|done..].
    - by apply IHo.
    - by apply IHa.
    - destruct Hf as [Hf1 Hf2].
      have -> : match prfn_list r !! px_len pxS 0 with Some e => slty_vexcl None ltX e
        | None => slty_excl None ltX end = slty_excl None ltX
        by destruct (prfn_list r !! px_len pxS 0); [by apply IHX|].
      destruct mx; [|done]. f_equal. f_equal. apply list_fmap_ext=> ? j _. case_decide; [done|].
      f_equal. destruct (prfn_list r !! j); [by apply IHS|done].
  Qed.

  (** The exclusive bytes at a refinement are among the static ones ([slty_excl] of an enum at
      any variant has those of every component). *)
  Lemma slty_vexcl_sub {𝔄} (lt: lty 𝔄) m r : slty_vexcl m lt r ⊆ slty_excl m lt.
  Proof.
    revert m r.
    induction 𝔄, lt as [𝔄 ty|𝔄 ty α|𝔄 lt κ' IH|𝔄 n lt IH|𝔄l L u lts IH|𝔄 ltc α IHc|𝔄l EL tyl i lt IH|𝔄 lt κ' IH|𝔄 ty|𝔄 lt κ' IH|𝔄 ty|𝔄 lt0 IH0|𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2|𝔄 n Hn ty0 lt IH|𝔄l UL tyl ults IHu|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX]
      using lty_ind'; intros mx r; try done; cbn [slty_vexcl slty_excl].
    - destruct r as [|rs]; [done|]. apply concat_zip_shift_sub.
      apply (hcmap_hzip_hmap_sub _ _ (λ _ lt, ∀ m r, slty_vexcl m lt r ⊆ slty_excl m lt)); [done|].
      intros ??? H. apply H.
    - apply IHc.
    - destruct r as [|s]; [done|]. destruct (psum_proj i s); [|done]. by apply shift_sub.
    - destruct mx; [|done]. apply concat_fmap_sub=> j _. apply shift_sub.
      destruct (prfn_list r !! j); [apply IH0|done].
    - apply concat_fmap_sub=> j _. apply shift_sub. destruct (prfn_list r !! j); [apply IH|done].
    - destruct mx; intros k [Hk|Hk]%elem_of_app; apply elem_of_app;
        [left; exact (IH1 _ _ k Hk)|right; exact (shift_sub _ _ _ (IH2 _ _) k Hk)
        |left; exact (IH1 _ _ k Hk)|right; exact (shift_sub _ _ _ (IH2 _ _) k Hk)].
    - destruct r as [|rs]; [done|]. apply IH.
    - destruct r as [|[rc rs]]; [done|]. apply union_excl_sub.
      apply (hcmap_hzip_hmap_sub _ _ (λ _ ol, match ol with
        | Some lt => ∀ m r, slty_vexcl m lt r ⊆ slty_excl m lt | None => True end)).
      + apply HForall_hlookup_iff=> j. have Hu := HForall_hlookup _ _ j IHu. cbn in Hu.
        destruct (ults +!! j) as [lt|]; [|done]. intros ??. by apply Hu.
      + intros ? [lt|] [y|]; cbn; [intros H; apply H|done..].
    - apply IHo.
    - apply IHa.
    - destruct r as [|s]; [done|]. destruct (to_xsum s) as [j r'] eqn:Hs.
      intros k Hk. apply elem_of_list_In, in_concat. eexists. split.
      { apply elem_of_list_In, elem_of_lookup_imap. exists j, (slty_excl None (ltss +!! j)). split; [done|].
        rewrite hcmap_lookup. done. }
      apply elem_of_list_In. move: Hk. apply shift_sub. rewrite hmap_hlookup.
      have := HForall_hlookup _ _ j IHs. intros H. apply H.
    - destruct mx.
      + intros k [Hk|Hk]%elem_of_app; apply elem_of_app; [left|right].
        * move: Hk. apply shift_sub. destruct (prfn_list r !! px_len pxS 0); [apply IHX|done].
        * move: Hk. apply concat_fmap_sub=> j _. case_decide; [done|]. apply shift_sub.
          destruct (prfn_list r !! j); [apply IHS|done].
      + apply shift_sub. destruct (prfn_list r !! px_len pxS 0); [apply IHX|done].
  Qed.

  Lemma slty_vexcl_nil {𝔄} (lt: lty 𝔄) m r : slty_excl m lt = [] → slty_vexcl m lt r = [].
  Proof.
    intros H. have Hs := slty_vexcl_sub lt m r. rewrite H in Hs.
    destruct (slty_vexcl m lt r) as [|k ks] eqn:E; [done|]. exfalso. apply (not_elem_of_nil k), Hs. by left.
  Qed.

  (** The intersection of the lifetimes at which the bytes of a place are shared: those of
      its shared-blocked nodes, not below a pointer. *)
  Fixpoint lty_blft {𝔄} (lt: lty 𝔄) : lft :=
    match lt with
    | ShrBlocked _ α => α
    | GStructLty _ _ lts => foldr (λ κ κ', κ ⊓ κ') static (hcmap (λ _ lt, lty_blft lt) lts)
    | SumLty _ _ _ lt' | SliceLty lt' | ArrayLty _ lt' | AsSliceLty _ _ lt' | AsArrayLty _ _ _ lt' => lty_blft lt'
    | ConcatLty l r _ | SliceAtLty l _ r => lty_blft l ⊓ lty_blft r
    | UnionLty _ _ lts => foldr (λ κ κ', κ ⊓ κ') static
        (hcmap (λ _ ol, match ol with Some lt => lty_blft lt | None => static end) lts)
    | _ => static
    end.

  (** The intersection of [lty_blft] over the valid fields of a union. *)
  Definition ults_blft {𝔅l} (lts: hlist (λ 𝔅, option (lty 𝔅)) 𝔅l) : lft :=
    foldr (λ κ κ', κ ⊓ κ') static
      (hcmap (λ _ ol, match ol with Some lt => lty_blft lt | None => static end) lts).

  (** Whether the bytes of a place outside its exclusive bytes are tied to its byte tree in
      its view: for the sized leaves and shared-blocked places, the boxes, the sized structs
      of sized such places, the unions of such places, the arrays of such places of a sized
      type, their split slices (at [EndLength], whose offset is not static, only if the right
      part has no exclusive bytes) and the slice places of arrays of them. *)
  Fixpoint lty_vknown {𝔄} (lt: lty 𝔄) : bool :=
    match lt with
    | @OfTy _ _ 𝔅 _ | @UniqBlocked _ _ 𝔅 _ _ | @ShrBlocked _ _ 𝔅 _ _ =>
        syn_sized 𝔅
    | OwnPtrLty _ _ => true
    | @GStructLty _ _ 𝔅l L u lts =>
        syn_sized (gstructₛ L u 𝔅l) &&
          foldr andb true (hcmap (λ 𝔅 lt, syn_sized 𝔅 && lty_vknown lt) lts)
    | UnionLty _ _ lts => foldr andb true
        (hcmap (λ _ ol, match ol with Some lt => lty_vknown lt | None => true end) lts)
    | @ArrayLty _ _ 𝔅 _ lt' => syn_sized 𝔅 && lty_vknown lt'
    | ConcatLty l r px =>
        (negb (px_end px) || bool_decide (lty_excl r = [])) && lty_vknown l && lty_vknown r
    | AsSliceLty _ _ lt' => lty_vknown lt'
    | _ => false
    end.

  Definition ults_vknown {𝔅l} (lts: hlist (λ 𝔅, option (lty 𝔅)) 𝔅l) : bool :=
    foldr andb true (hcmap (λ _ ol, match ol with Some lt => lty_vknown lt | None => true end) lts).

  (** The number of valid fields ([vm]) whose range contains the byte [k]. *)
  Definition ucover (UL: union_layout) (𝔅l: syn_typel) (vm: list bool) (k: nat) : nat :=
    length (filter (λ j: fin (length 𝔅l), vm !! fin_to_nat j = Some true ∧
      union_offset UL 𝔅l j ≤ k < union_offset UL 𝔅l j + syn_bsize (𝔅l !!ₗ j))%nat
      (fin_enum (length 𝔅l))).

  (** The slots of the bytes of a union of valid fields [vm] and exclusive bytes [X]. *)
  Definition uslots (UL: union_layout) (𝔅l: syn_typel) (vm: list bool) (X: list nat)
      (k: nat) : option nat :=
    if decide (k ∈ X) then None else Some (ucover UL 𝔅l vm k).

  (** The byte [k] of a union is covered by no valid field ([vm]). *)
  Definition ufree (UL: union_layout) (𝔅l: syn_typel) (vm: list bool) (k: nat) : Prop :=
    ∀ j: fin (length 𝔅l), vm !! fin_to_nat j = Some true →
      ¬ (union_offset UL 𝔅l j ≤ k < union_offset UL 𝔅l j + syn_bsize (𝔅l !!ₗ j))%nat.

  (** The byte state [tπ] of an unfolded union, from the bytes [fbs] of its storage and the
      byte states [tπs] of the valid fields: at each valid field, the bytes of the field;
      elsewhere, the bytes of the storage. *)
  Definition union_tpin (UL: union_layout) (𝔅l: syn_typel) (fbs: list fbyte) (vm: list bool)
      (tπs: fin (length 𝔅l) → proph btree) (tπ: proph btree) : Prop :=
    ∀ π, length (bt_bytes (tπ π)) = length fbs ∧
      (∀ j: fin (length 𝔅l), vm !! fin_to_nat j = Some true →
        fslice (union_offset UL 𝔅l j) (𝔅l !!ₗ j) (bt_bytes (tπ π)) = bt_bytes (tπs j π)) ∧
      (∀ k, ufree UL 𝔅l vm k → bt_bytes (tπ π) !! k = fbs !! k).

  (** The byte state [tπ] of an unfolded union depends only on the byte states [tπs] of its
      valid fields [vm]. *)
  Definition union_tdep (𝔅l: syn_typel) (vm: list bool) (tπs: fin (length 𝔅l) → proph btree)
      (tπ: proph btree) : Prop :=
    ∀ ζl, (∀ j: fin (length 𝔅l), vm !! fin_to_nat j = Some true → tπs j ./ ζl) → tπ ./ ζl.

  (** The bytes [fbs] of the storage of a union outside its valid fields [vm]: plain, and
      those of its chunks [rc] (the chunks of some bytes [B] that agree with [fbs] there). *)
  Definition union_frest (UL: union_layout) (𝔅l: syn_typel) (rc: list (list fbyte))
      (vm: list bool) (fbs: list fbyte) : Prop :=
    (∀ k fb, fbs !! k = Some fb → ufree UL 𝔅l vm k → is_plain fb) ∧
    ∃ B, length B = length fbs ∧ rc = union_fchunks UL 𝔅l B ∧
      ∀ k, ufree UL 𝔅l vm k → B !! k = fbs !! k.

  (** The chunks [rc] of a union of field refinements [rs] agree with its byte state [tπ]:
      the chunks of its bytes are the chunks overlaid with the byte prophecies of the valid
      fields ([prfn_uchunks]); and the byte state has no marks ([bt_marks]: the current bytes
      of the reserved leaves of the fields are recorded neither by the chunks nor above the
      union). *)
  Definition union_cpins (UL: union_layout) {𝔅l} (rc: list (list fbyte))
      (rs: plist (λ 𝔅, option (prfn 𝔅)) 𝔅l) (tπ: proph btree) : Prop :=
    (∀ π, union_fchunks UL 𝔅l (bt_bytes (tπ π)) = prfn_uchunks (UL:=UL) rc rs π) ∧
    (∀ π, bt_marks (tπ π) = replicate (length (bt_bytes (tπ π))) None).

  (** The masks of the valid fields [rs] of a union ([prfn_bmask]) are [None] in the ranges
      of the other valid fields. *)
  Definition union_msep (UL: union_layout) {𝔅l} (rs: plist (λ 𝔅, option (prfn 𝔅)) 𝔅l) : Prop :=
    ∀ (i j: fin (length 𝔅l)) (rj: prfn (𝔅l !!ₗ j)), i ≠ j → is_Some (rs -!! i) → rs -!! j = Some rj →
      ∀ π k, (union_offset UL 𝔅l i ≤ union_offset UL 𝔅l j + k < union_offset UL 𝔅l i + syn_bsize (𝔅l !!ₗ i))%nat →
        mjoin (prfn_bmask rj (syn_bsize (𝔅l !!ₗ j)) π !! k) = None.

  (** The valid fields [vm] that may embed cells are apart from the other valid fields. *)
  Definition uapart (UL: union_layout) (𝔅l: syn_typel) (vm: list bool) : Prop :=
    ∀ i j: fin (length 𝔅l), i ≠ j → vm !! fin_to_nat i = Some true →
      vm !! fin_to_nat j = Some true → ¬ syn_nocell (𝔅l !!ₗ i) →
      (union_offset UL 𝔅l i + syn_bsize (𝔅l !!ₗ i) ≤ union_offset UL 𝔅l j ∨
       union_offset UL 𝔅l j + syn_bsize (𝔅l !!ₗ j) ≤ union_offset UL 𝔅l i)%nat.

  (** The exclusive bytes [Xs !! j] of each valid field [j] ([vm]) have no repetitions. *)
  Definition uxnd (vm: list bool) (Xs: list (list nat)) : Prop :=
    ∀ j ks, vm !! j = Some true → Xs !! j = Some ks → NoDup ks.

  (** The byte-indexed interpretation of a field at a backend. *)
  Definition ucfun (𝔅: syn_type) : Type :=
    bkend → lpat → prfn 𝔅 → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ.

  (** A field: valid ([Some]) at a refinement, or invalid. *)
  Definition uchild {𝔅} (oc: option (ucfun 𝔅)) (bk: bkend) (p: lpat) (or: option (prfn 𝔅))
      (tπ: proph btree) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    match oc, or with
    | Some c, Some r' => c bk p r' tπ d g tid l
    | None, None => True
    | _, _ => False
    end%I.

  (** The node of an unfolded union at the backend [bk], in byte-tree form: [cs] are the
      interpretations of the valid fields, [Xs] their exclusive bytes at the refinements of the
      fields ([ults_vexcl]), [p] the pattern of the fields. *)
  Definition union_cnode (UL: union_layout) {𝔅l} (bk: bkend) (cs: hlist (λ 𝔅, option (ucfun 𝔅)) 𝔅l)
      (Xs: plist (λ 𝔅, option (prfn 𝔅)) 𝔅l → list (list nat)) (p: lpat) (r: prfn (unionₛ UL 𝔅l))
      (tπ: proph btree) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    match r with
    | inl _ => False
    | inr (rc, rs) =>
        ⌜upat_p rs = hcmap (λ _ oc, bool_decide (is_Some oc)) cs⌝ ∗
        ⌜uapart UL 𝔅l (hcmap (λ _ oc, bool_decide (is_Some oc)) cs)⌝ ∗
        ∃ γ fbs (tπs: fin (length 𝔅l) → proph btree),
          ⌜length fbs = union_size UL 𝔅l ∧ thin_ptr_aligned l (syn_align (unionₛ UL 𝔅l)) ∧
            union_tpin UL 𝔅l fbs (hcmap (λ _ oc, bool_decide (is_Some oc)) cs) tπs tπ ∧
            union_frest UL 𝔅l rc (hcmap (λ _ oc, bool_decide (is_Some oc)) cs) fbs ∧
            union_cpins UL rc rs tπ ∧
            union_tdep 𝔅l (hcmap (λ _ oc, bool_decide (is_Some oc)) cs) tπs tπ ∧
            union_msep UL rs ∧ uxnd (hcmap (λ _ oc, bool_decide (is_Some oc)) cs) (Xs rs)⌝ ∗
          ⌜γ ∈ (↑bkN : coPset)⌝ ∗ vc_sto γ (bkb bk) ∗
          bkslots γ l fbs (uslots UL 𝔅l (hcmap (λ _ oc, bool_decide (is_Some oc)) cs) (union_excl UL 𝔅l (Xs rs))) ∗
          [∗ list] j ∈ fin_enum (length 𝔅l), uchild (cs +!! j) (γ :: bk) (pat_nth p j) (rs -!! j)
            (tπs j) d g tid (l +ₗ union_offset UL 𝔅l j)
    end%I.

  (** The node in [Owned] mode. *)
  Definition union_onode (UL: union_layout) {𝔅l} (bk: bkend) (cs: hlist (λ 𝔅, option (ucfun 𝔅)) 𝔅l)
      (Xs: plist (λ 𝔅, option (prfn 𝔅)) 𝔅l → list (list nat)) (p: lpat) (r: prfn (unionₛ UL 𝔅l))
      (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    ∃ tπ, union_cnode UL bk cs Xs p r tπ d g tid l.

  (** ** Slice places: the concatenation of the elements *)

  Definition elems_tree (tπs: list (proph btree)) : proph btree :=
    λ π, bt_concat ((λ tπ, tπ π) <$> tπs).

  Definition elems_bnode {𝔅}
      (child: nat → prfn 𝔅 → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ)
      (es: list (prfn 𝔅)) (tπs: list (proph btree)) (d g: nat) (tid: thread_id) (l: thin_ptr)
      : iProp Σ :=
    [∗ list] j ↦ e; tπ ∈ es; tπs, child j e tπ d g tid (l +ₗ (j * syn_bsize 𝔅)%nat).

  Definition slice_bnode {𝔅}
      (child: nat → prfn 𝔅 → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ)
      (r: prfn (sliceₛ 𝔅)) (tπ: proph btree) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    match r with
    | inl _ => False
    | inr es => ∃ tπs, ⌜∀ π, tπ π = elems_tree tπs π⌝ ∗ elems_bnode child es tπs d g tid l
    end%I.
  Definition sliceat_bnode {𝔅} (px: plen)
      (c cx: prfn 𝔅 → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ)
      (r: prfn (sliceₛ 𝔅)) (tπ: proph btree) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    match r with
    | inl _ => False
    | inr es => ⌜px_ok px ∧ px_len px 0 < length es⌝ ∗
        ∃ tπs, ⌜∀ π, tπ π = elems_tree tπs π⌝ ∗
          elems_bnode (λ j, if decide (j = px_len px 0) then cx else c) es tπs d g tid l
    end%I.
  Definition array_bnode {𝔅} (n: nat)
      (child: nat → prfn 𝔅 → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ)
      (r: prfn (sliceₛ 𝔅)) (tπ: proph btree) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    match r with
    | inl _ => False
    | inr es => ⌜length es = n⌝ ∗
        ∃ tπs, ⌜∀ π, tπ π = elems_tree tπs π⌝ ∗ elems_bnode child es tπs d g tid l
    end%I.
  Definition concat_bnode {𝔅} (px: plen) (sl sr: rshape)
      (cl cr: prfn (sliceₛ 𝔅) → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ)
      (r: prfn (sliceₛ 𝔅)) (tπ: proph btree) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    match r with
    | inl _ => False
    | inr es => ⌜px_ok px ∧ px_len px (length es) ≤ length es⌝ ∗
        ∃ tπ1 tπ2, ⌜∀ π, tπ π = bt_app (tπ1 π) (tπ2 π)⌝ ∗
          cl (slice_join sl (take (px_len px (length es)) es)) tπ1 d g tid l ∗
          cr (slice_join sr (drop (px_len px (length es)) es)) tπ2 d g tid (l +ₗ (px_len px (length es) * syn_bsize 𝔅)%nat)
    end%I.
  (** The padding of an array owns no bytes: the bytes are those of the slice place. *)
  Definition asslice_bnode {𝔅} (n: nat)
      (child: prfn (sliceₛ 𝔅) → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ)
      (r: prfn (arrayₛ n 𝔅)) (tπ: proph btree) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    match r with
    | inl _ => False
    | inr rs => child (inr (parray_to_list rs)) tπ d g tid l ∗
        struct_pad (array_lay n 𝔅) (replicate n 𝔅) l
    end%I.

  Definition asarray_bnode {𝔅} (k: nat) (sh: rshape) (w: ~~(arrayₛ k 𝔅))
      (child: prfn (arrayₛ k 𝔅) → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ)
      (r: prfn (sliceₛ 𝔅)) (tπ: proph btree) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    match r with
    | inl _ => False
    | inr es => ⌜0 < k ∧ arr_split (arr_join k sh w es) = es⌝ ∗ child (arr_join k sh w es) tπ d g tid l
    end%I.

  (** ** Compound places in [Uniq] mode *)

  (** The token of the owner of a compound place in [Uniq] mode. *)
  Definition cpd_tok (γf: gname) : iProp Σ := ghost_var γf 1 (lstate_triv (𝔄:=unitₛ) ()).

  Lemma cpd_tok_excl γf : cpd_tok γf -∗ cpd_tok γf -∗ False.
  Proof.
    iIntros "A B". iDestruct (ghost_var_valid_2 with "A B") as %[Hv _].
    by apply Qp.not_add_le_l in Hv.
  Qed.

  (** The body of a compound place in [Uniq] mode: the pinned body with the node
      [node] of the core, or (once folded, without the token) the body of [&uniq]
      at the folded type [ty]. *)
  Definition cpd_gbody {𝔄} (κp: lft) (γf: gname) (ty: type 𝔄) (pm: ptr_meta)
      (node: lpat → prfn 𝔄 → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ)
      (tid: thread_id) (l: thin_ptr) (c: ~~ (uniq_cellₛ 𝔄)) (wπ: proph (uniq_cellₛ 𝔄)) : iProp Σ :=
    cpd_body κp ty pm node tid l c wπ ∨ (cpd_tok γf ∗ uniq_gbody κp ty pm tid l c wπ).

  (** As [uniq_body], with the state [lstate p r] instead of the trivial state. The
      observer is reserved, for some [ζl] on which the prophetic leaves of [r] (e.g. the
      final values of the reborrows of blocked leaves) depend ([prfn_rsv]), so that the
      place can be resolved while some of its leaves are blocked. The refinement has the
      metadata of the body ([syn_pmeta x₀]: for a slice, the fixed length of the borrow, a
      valid length), and the referent is aligned ([cpd_meta]): the node of a slice place gives
      back the root bytes of the slice ([cpd_contents_eager]). *)
  Definition cpd_meta {𝔄} (ty: type 𝔄) (r: prfn 𝔄) (x₀: ~~𝔄) (l: thin_ptr) : Prop :=
    prfn_pmeta r = syn_pmeta x₀ ∧ pm_valid (syn_pmeta x₀) ∧ thin_ptr_aligned l (ty_align ty).

  (** The facts at a fat position that the fold of its node needs: the metadata of the
      refinement, its validity, and (for an unsized node) the alignment (as [cpd_meta]; the root
      facts of a box, [oroot_ok], give the alignment only for an unsized pointee). *)
  Definition fat_meta {𝔄} (ty: type 𝔄) (r: prfn 𝔄) (x₀: ~~𝔄) (l: thin_ptr) : Prop :=
    prfn_pmeta r = syn_pmeta x₀ ∧ pm_valid (syn_pmeta x₀) ∧
    (syn_sized 𝔄 ∨ thin_ptr_aligned l (ty_align ty)).

  Lemma cpd_fat_meta {𝔄} (ty: type 𝔄) r x₀ l : cpd_meta ty r x₀ l → fat_meta ty r x₀ l.
  Proof. intros (? & ? & ?). split_and!; [done|done|by right]. Qed.

  (** The root facts of a box give those of its pointee. *)
  Lemma oroot_fat_meta {𝔄} (ty: type 𝔄) (r: prfn 𝔄) l :
    oroot_ok l (prfn_wit r) → fat_meta ty r (prfn_wit r) l.
  Proof.
    intros [_ Hk]. split; [done|]. destruct Hk as [Hs|(_ & ? & Hal & _)].
    - split; [|by left]. move: Hs. rewrite /prfn_pmeta. intros Hs. by rewrite syn_pmeta_sized.
    - split; [done|]. right. rewrite ty_align_eq. by eapply lm_vmty_aligned.
  Qed.

  Lemma cpd_meta_change {𝔄} (ty: type 𝔄) r r' x₀ l :
    prfn_pmeta r' = prfn_pmeta r → cpd_meta ty r x₀ l → cpd_meta ty r' x₀ l.
  Proof. intros Hpm (Hm & Hv & Ha). split_and!; [by rewrite Hpm|done|done]. Qed.

  (** The owner's half of the state of a compound body, at the byte state [tπ] of the body,
      which depends only on the reserved variables of the refinement. *)
  Definition cpd_state (γ: gname) (p: lpat) {𝔄} (r: prfn 𝔄) (tπ: proph btree) : iProp Σ :=
    ghost_var γ (1/2) (lstate_t p r tπ) ∗ ⌜prfn_bdep r tπ⌝.

  (** The token of the owner of a compound body: the observer of the borrow reserved for [ζl],
      or unreserved with [ζl = []] (the token given back by the share of an enclosing place,
      [typing/place_share_comp.v], which cannot reserve it again without the lifetime of the
      borrow). The accesses that open the body reserve it again first ([cpd_rtok_rsv]). *)
  Definition cpd_rtok ξ (x: pv_val ξ) (idx: Idx) (ζl: list proph_var) : iProp Σ :=
    proph_bor_tok_rsv ξ x idx ζl ∨ ⌜ζl = []⌝ ∗ proph_bor_tok ξ x idx.


  Lemma cpd_rtok_rsv E κ ξ x idx ζl (P: pv_val ξ → pv_proph ξ → iProp Σ) G :
    Timeless G → ↑Nllft ∪ ↑prophN ⊆ E →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[κ]) -∗ G -∗
    cpd_rtok ξ x idx ζl -∗ proph_idx_bor_gen κ ξ idx P ={E}=∗ proph_bor_tok_rsv ξ x idx ζl ∗ G.
  Proof.
    iIntros (??) "#LFT #PROPH #UNIQ #Gk G [$|[-> Tok]] #Bor"; [done|].
    iMod (proph_idx_bor_gen_reserve E κ ξ x idx [] 1%Qp with "LFT PROPH UNIQ Gk G [] Tok Bor")
      as "($ & _ & $)"; done.
  Qed.

  Lemma cpd_rtok_unreserve E κ ξ x idx ζl (P: pv_val ξ → pv_proph ξ → iProp Σ) G :
    Timeless G → ↑Nllft ∪ ↑prophN ⊆ E →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[κ]) -∗ G -∗
    cpd_rtok ξ x idx ζl -∗ proph_idx_bor_gen κ ξ idx P ={E}=∗ proph_bor_tok ξ x idx ∗ G.
  Proof.
    iIntros (??) "#LFT #PROPH #UNIQ #Gk G [Tok|[_ $]] #Bor"; [|by iFrame].
    by iApply (proph_idx_bor_gen_unreserve with "LFT PROPH UNIQ Gk G Tok Bor").
  Qed.

  (** The owner of a compound body, at the tree [tπ] pinned in its state. *)
  Definition cpd_own_t {𝔄} (κ: lft) (ξi: positive) (ty: type 𝔄) (p: lpat)
      (node: lpat → prfn 𝔄 → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ)
      (r: prfn 𝔄) (tπ: proph btree) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    ∃ (x₀: ~~𝔄) (κp: lft) (γ γf: gname) (idx: Idx) (ζl: list proph_var),
      uniq_pat_lft κ κp ∗ ⌜prfn_rsv r ζl⌝ ∗ ⌜cpd_meta ty r x₀ l⌝ ∗ prfn_mobs r ∗
      cpd_rtok (uniq_prvar x₀ ξi) (uniq_cell x₀ d g γ) idx ζl ∗
      cpd_state γ p r tπ ∗ cpd_tok γf ∗ ⧗1 ∗
      proph_idx_bor_gen κ (uniq_prvar x₀ ξi) idx (cpd_gbody κp γf ty (syn_pmeta x₀) node tid l).

  (** The owner of a compound body, at some tree ([cpd_own_ex]). *)
  Definition cpd_own {𝔄} (κ: lft) (ξi: positive) (ty: type 𝔄) (p: lpat)
      (node: lpat → prfn 𝔄 → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ)
      (r: prfn 𝔄) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    ∃ (x₀: ~~𝔄) (κp: lft) (γ γf: gname) (idx: Idx) (ζl: list proph_var),
      uniq_pat_lft κ κp ∗ ⌜prfn_rsv r ζl⌝ ∗ ⌜cpd_meta ty r x₀ l⌝ ∗ prfn_mobs r ∗
      cpd_rtok (uniq_prvar x₀ ξi) (uniq_cell x₀ d g γ) idx ζl ∗
      (∃ tπ, cpd_state γ p r tπ) ∗ cpd_tok γf ∗ ⧗1 ∗
      proph_idx_bor_gen κ (uniq_prvar x₀ ξi) idx (cpd_gbody κp γf ty (syn_pmeta x₀) node tid l).

  Lemma cpd_own_ex {𝔄} κ ξi (ty: type 𝔄) p node r d g tid l :
    cpd_own κ ξi ty p node r d g tid l ⊣⊢ ∃ tπ, cpd_own_t κ ξi ty p node r tπ d g tid l.
  Proof.
    iSplit.
    - iIntros "(%x₀ & %κp & %γ & %γf & %idx & %ζl & ? & ? & ? & ? & ? & [%tπ ?] & ? & ? & ?)".
      iExists tπ, x₀, κp, γ, γf, idx, ζl. iFrame.
    - iIntros "(%tπ & %x₀ & %κp & %γ & %γf & %idx & %ζl & ? & ? & ? & ? & ? & ? & ? & ? & ?)".
      iExists x₀, κp, γ, γf, idx, ζl. iFrame.
  Qed.

  Lemma cpd_own_meta {𝔄} κ ξi (ty: type 𝔄) p node r d g tid l :
    cpd_own κ ξi ty p node r d g tid l -∗
    ⌜∃ x₀, cpd_meta ty r x₀ l⌝ ∗ cpd_own κ ξi ty p node r d g tid l.
  Proof.
    iIntros "(%x₀ & %κp & %γ & %γf & %idx & %ζl & ? & ? & %Hm & ?)". iSplit; [by iExists x₀|].
    iExists x₀, κp, γ, γf, idx, ζl. by iFrame.
  Qed.

  Lemma cpd_state_const γ p {𝔄} (r: prfn 𝔄) t :
    ghost_var γ (1/2) (lstate_t p r (λ _, t)) ⊢ cpd_state γ p r (λ _, t).
  Proof. iIntros "$". iPureIntro. by eapply prfn_bdep_const. Qed.

  Lemma cpd_own_t_dep {𝔄} κ ξi (ty: type 𝔄) p node r tπ d g tid l :
    cpd_own_t κ ξi ty p node r tπ d g tid l ⊢ ⌜prfn_bdep r tπ⌝.
  Proof. iIntros "(% & % & % & % & % & % & _ & _ & _ & _ & _ & [_ $] & _)". Qed.

  (** ** Leaves in [Uniq] mode at a blocked pattern *)

  (** The node of a leaf of type [ty] as a compound body of one node: the leaf at a fat
      position in [Owned 0] mode (the node [ltype_obown] of [OfTy ty] and of
      [UniqBlocked ty α]). *)
  Definition leaf_cnode {𝔄} (ty: type 𝔄) :
      lpat → prfn 𝔄 → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ :=
    λ p, bleaf (rleaf_bown false 0 ty p).

  (** A blocked leaf in [Uniq] mode (the whole referent of a unique borrow, reborrowed at
      [α]): a compound body of one node, the blocked leaf at a fat position
      ([uniq_blocked_fat_owned_b], whose inheritance gives back the referent once [α] has
      ended). The prophecy variable of the borrow stays with its owner, reserved on the variable
      of the reborrow (on which the refinement of the leaf depends), so that the borrow can be
      given up while the reborrow lives ([design_docs/blocked-referent-resolve.md]). The
      refinement of a reborrowed leaf is prophetic. At a current value ([PlaceIn]) it is a leaf
      from which nothing was lent: the phantom of the other elements of a slice whose element
      is reborrowed at the same position ([design_docs/slice-unfold-d8-design.md] §4.2), whose
      node holds the leaf (an [Owned] blocked leaf at its current value), with no reserved
      variable. *)
  Definition uniq_blocked_uniq {𝔄} (κ: lft) (ξi: positive) (ty: type 𝔄) (α: lft)
      (lr: place_rfn 𝔄) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    cpd_own κ ξi ty (PatUniqBlocked α) (leaf_cnode ty) (inl lr) d g tid l.

  (** A shared-blocked leaf in [Uniq] mode (the whole referent of a unique borrow, shared at
      [α] while the borrow is kept, [design_docs/blocked-referent-resolve.md] §3 (L)): a
      compound body of one node, the shared-blocked leaf at a fat position
      ([rshr_blocked_owned_b], whose inheritance gives back the referent once [α] has ended),
      next to its shared view ([shr_lview]: a guard of the bytes of the referent and its sharing
      predicate at [α]). The refinement is the current value, not prophetic: the observer of
      the borrow is unreserved or reserved on any variables, and the share of a place containing
      the borrow takes its token ([typing/place_share_comp.v]). *)
  Definition shr_blocked_uniq {𝔄} (κ: lft) (ξi: positive) (ty: type 𝔄) (α: lft)
      (lr: place_rfn 𝔄) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    match lr with
    | PlaceIn _ => shr_lview α ty lr d g tid l ∗
        cpd_own κ ξi ty (PatShrBlocked α PatLeaf) (leaf_cnode ty) (inl lr) d g tid l
    | PlaceProph _ _ _ => False
    end.

  (** A leaf in [Uniq] mode, at its pattern: unblocked ([ofty_uniq]), blocked
      ([uniq_blocked_uniq]) or shared-blocked ([shr_blocked_uniq]). *)
  Definition leaf_uniq {𝔄} (c: bool) (κ: lft) (ξi: positive) (ty: type 𝔄) (p: lpat)
      (r: prfn 𝔄) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    match r with
    | inr _ => False
    | inl lr =>
        match p with
        | PatUniqBlocked α =>
            if c then ofty_uniq κ ξi ty lr d g tid l else uniq_blocked_uniq κ ξi ty α lr d g tid l
        | PatShrBlocked α _ =>
            if c then ofty_uniq κ ξi ty lr d g tid l else shr_blocked_uniq κ ξi ty α lr d g tid l
        | _ => ofty_uniq κ ξi ty lr d g tid l
        end
    end%I.

  (** ** Leaves, in both modes ([c] selects the core interpretation) *)

  Definition leaf_own {𝔄} (c: bool) (k: bor_kind) (ty: type 𝔄) :
      lpat → prfn 𝔄 → nat → nat → thread_id → thin_ptr → iProp Σ :=
    match k with
    | Owned m => leaf_owned_s c m ty
    | Uniq κ ξi => leaf_uniq c κ ξi ty
    end.

  (** The leaves at a fat position ([v = true]) or not. *)
  Definition gleaf_own {𝔄} (c v: bool) (k: bor_kind) (ty: type 𝔄) :
      lpat → prfn 𝔄 → nat → nat → thread_id → thin_ptr → iProp Σ :=
    if v then
      match k with
      | Owned m => rleaf_owned_s c m ty
      | Uniq κ ξi => leaf_uniq c κ ξi ty
      end
    else leaf_own c k ty.

  (** The interpretation in [Uniq] mode at the tree pinned in the state of the body
      ([ltype_uown_t]): for a compound place [lt], its owner [cpd_own_t] at the tree (with the
      node [bnode], the [Owned 0] interpretation of [lt]); for a leaf (the interpretation
      [leaf]), the constant leaf tree (the denotation of a leaf refinement does not read it). *)
  Definition uown_t {𝔄} (lt: lty 𝔄)
      (bnode: lpat → prfn 𝔄 → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ)
      (leaf: lpat → prfn 𝔄 → nat → nat → thread_id → thin_ptr → iProp Σ)
      (κ: lft) (ξi: positive) (p: lpat) (r: prfn 𝔄) (tπ: proph btree) (d g: nat)
      (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    if lty_cpdb lt then (⌜lty_ufeq lt⌝ ∗ cpd_own_t κ ξi (lty_fold lt) p bnode r tπ d g tid l)%I
    else (leaf p r d g tid l ∗ ⌜∀ π, tπ π = bt_leaf []⌝)%I.

  (** ** Resolved places in [Owned] mode

      A resolved place ([OfRes], [ResUniqLty]) can be read but not written: it is the
      result of resolving the leaves and the unique borrows of an owned place (see
      [typing/place_res.v]). It is only part of the owned part of a place (it is never folded
      back for a lender, [lty_uok]; a resolved leaf may be in the contents of an opened node,
      where its byte state is the frozen bytes of its value, [res_bleaf]); in [Uniq] mode its
      interpretation is [False]. *)

  (** A resolved leaf ([OfRes ty]): the cells and the resolved ownership of the value
      ([ty_gho_res], see [resolve_keep]), at some smaller depths. *)
  Definition res_leaf {𝔄} (m: nat) (ty: type 𝔄) (r: prfn 𝔄) (d g: nat) (tid: thread_id)
      (l: thin_ptr) : iProp Σ :=
    match r with
    | inr _ => False
    | inl lr => ∃ x, place_rfn_rel lr x ∗ cbytes ty x l ∗
        ▷^m (∃ d' g', ⌜d' ≤ d ∧ g' ≤ g⌝ ∗ ty.(ty_gho_res) x d' g' tid)
    end%I.

  (** The recorded bytes above a place in a view: the locations, the chunks and the byte states
      of the unfolded unions above it in its region (between it and the nearest pointer above
      it, [union_vpin_at]). Only the bytes in the chunks are recorded (the chunks of the byte
      state are those of the union). *)
  Definition byte_segments : Type := list (thin_ptr * list (nat * nat) * proph (list fbyte)).

  (** The bytes [bs] at [l] are inside every segment of [segs] (at an offset [k]), whose bytes
      in its chunks are those of [bs], at [π]. *)
  Definition segs_agree (segs: byte_segments) (l: thin_ptr) (bs: list fbyte) (π: proph_asn) : Prop :=
    ∀ ls chs F, (ls, chs, F) ∈ segs → ∃ k: nat, l = ls +ₗ k ∧
      ∀ i b, bs !! i = Some b → in_ranges chs (k + i) → F π !! (k + i)%nat = Some b.

  (** The byte state [bπ] at [l] of a blocked leaf refined by its current value is constant and
      agrees with the segments [segs]. *)
  Definition segs_pin {𝔄} (segs: byte_segments) (lr: place_rfn 𝔄) (bπ: proph (list fbyte))
      (l: thin_ptr) : Prop :=
    match lr with
    | PlaceIn _ => (∀ π π', bπ π = bπ π') ∧ ∀ π, segs_agree segs l (bπ π) π
    | PlaceProph _ _ _ => True
    end.

  (** The view of a leaf of the referent of a resolved unique borrow, at the lifetime [κ]:
      - an unblocked leaf is shared at [κ]: a guard of its cells and its sharing predicate
        at [κ] (the ownership predicate of [&shr{κ} ty] without its later, [shr_view]);
      - a blocked leaf keeps its inheritance, in a borrow at [κ] (it is shared at [κ] once
        it has been unblocked);
      - a shared-blocked leaf (at [α]) is shared at [κ ⊓ α]: its value does not change,
        and it is shared at [α] already (it is readable while [α] is alive); it keeps no
        inheritance (nothing unblocks a view).
      The leaf may be unsized (the whole referent of a nested unique borrow, the tail of a
      struct with an unsized tail at a fat position): the
      guards are those of the value-dependent bytes ([vbytes_shr]) and the inheritance of a
      blocked leaf gives back the root bytes ([uniq_blocked_fat_owned_b]), as for a leaf at a fat
      position ([rleaf_bown]); for a sized type these are [bytes_shr] and
      [uniq_blocked_owned_b]. The borrow of the inheritance is at a byte state, as it comes from
      the byte-indexed interpretation of the referent of a unique borrow ([ltype_obown]), whose
      bytes the lender reads. A blocked leaf refined by its current value ([PlaceIn]: nothing
      was lent from it) keeps that its byte state is constant and agrees with the recorded bytes
      [segs] of the unfolded unions above it ([segs_pin]). *)
  Definition view_leaf {𝔄} (κ: lft) (m: nat) (segs: byte_segments) (ty: type 𝔄) (p: lpat)
      (r: prfn 𝔄) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    match r with
    | inr _ => False
    | inl lr =>
        match p with
        | PatUniqBlocked α =>
            ⌜ty_vvalid ty l (place_rfn_wit lr)⌝ ∗ ∃ bπ, ⌜segs_pin segs lr bπ l⌝ ∗
              &{κ} (uniq_blocked_fat_owned_b m ty α lr bπ tid l)
        | PatShrBlocked α _ => ∃ x, place_rfn_rel lr x ∗
            vbytes_shr (κ ⊓ α) (g+1) ty l x ∗
            ty.(ty_shr) (κ ⊓ α) x d g tid
        | _ => ∃ x, place_rfn_rel lr x ∗
            vbytes_shr κ (g+1) ty l x ∗ ty.(ty_shr) κ x d g tid
        end
    end%I.

  (** The view of a shared-blocked compound place (at [α], viewed at [κ]): its folded type
      [ty] shared at [κ ⊓ α] at a value of its refinement as it is in memory ([shr_sview]; it is
      shared at [α] already).
      What is below it is seen only through its folded type. (Unlike [view_leaf], it keeps no
      inheritance: nothing unblocks a view.) *)
  Definition view_shrblk {𝔄} (κ: lft) (ty: type 𝔄) (p: lpat) (r: prfn 𝔄) (d g: nat)
      (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    match p with
    | PatShrBlocked α _ => shr_sview (κ ⊓ α) ty r d g tid l
    | _ => False
    end%I.

  Global Instance view_shrblk_persistent {𝔄} κ (ty: type 𝔄) p r d g tid l :
    Persistent (view_shrblk κ ty p r d g tid l).
  Proof. destruct p; apply _. Qed.

  (** The view of a nested unique borrow (at [κ'], viewed at [κ]): the validity of its
      referent's location (as in [uniq_node]), a guard of its pointer cell (a pointer of the
      metadata of the refinement of the referent, [prfn_pmeta], as in [view_own]), and the view of
      its referent at [κ ⊓ κ'] (the referent itself stays with the lender of [κ'], its
      prophecy variable is not resolved). If its body is that of a leaf
      ([b], [lty_tokleafb]), the view also keeps a guard of the token of its prophecy
      variable at [κ ⊓ κ'] (or the observation of its resolution, as in the sharing predicate of
      [&uniq]) and the persistent component of its body, at some index (both
      from the sharing of [&uniq{κ'} ty] at [κ]), so that it can be folded to the sharing
      of [&uniq{κ'} ty] ([typing/place_res_ops.v]). (A compound
      body has a reserved prophecy variable, whose token is not available.) *)
  Definition view_uniq {𝔅} (κ κ': lft) (ty: type 𝔅) (b: bool)
      (child: prfn 𝔅 → nat → nat → thread_id → thin_ptr → iProp Σ)
      (r: prfn (uniq_borₛ 𝔅)) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    match r with
    | inl _ => False
    | inr (l', r', ξi) =>
        ⌜ty_vvalid ty l' (prfn_wit r')⌝ ∗ vptr_ok l' (prfn_wit r') ∗
        ptr_vgrd (@[κ]) (g+1) l l' (prfn_pmeta r') ∗ κ' ⊑ ty_lft ty ∗
        ∃ d' g', ⌜S d' ≤ d ∧ g' ≤ g⌝ ∗ child r' d' g' tid l' ∗
          (if b then ∃ (x0: ~~𝔅) idx,
             ((@[κ ⊓ κ'] &&{↑NllftG; g+1}&&> 1:[uniq_prvar x0 ξi]) ∨
              ⟨π, (π (uniq_prvar x0 ξi)).1 = vπ x0 π⟩) ∗
             uniq_body_pers_component ty x0 ξi d' g' idx κ' tid l'
           else True)
    end%I.

  (** The view of an owned pointer: a guard of its pointer cell (a pointer of the metadata of
      the refinement of the pointee, [prfn_pmeta]: a fat pointer for a slice), the facts of the
      pointee's location ([oroot_ok]: a valid range, as in the ownership of the box), the size
      of the bytes recorded in the box, and the view of its pointee. *)
  Definition view_own {𝔅} (κ: lft)
      (child: prfn 𝔅 → nat → nat → thread_id → thin_ptr → iProp Σ)
      (r: prfn (boxₛ 𝔅)) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    match r with
    | inl _ => False
    | inr (l', bs, r') =>
        ptr_vgrd (@[κ]) (g+1) l l' (prfn_pmeta r') ∗ ⌜d ≠ 0%nat⌝ ∗
        ⌜oroot_ok l' (prfn_wit r')⌝ ∗ vptr_ok l' (prfn_wit r') ∗ ⌜length bs = syn_vbsize (prfn_wit r')⌝ ∗
        child r' (pred d) g tid l'
    end%I.

  (** The view of a struct: the views of its fields, and a guard of its padding. *)
  Definition view_struct {𝔅l} (κ: lft) (L: struct_layout) (u: bool)
      (cs: hlist (λ 𝔅, lpat → prfn 𝔅 → nat → nat → thread_id → thin_ptr → iProp Σ) 𝔅l)
      (ps: list lpat) (r: prfn (gstructₛ L u 𝔅l)) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    match r with
    | inl _ => False
    | inr rs => fields_node (struct_goffsets L u 𝔅l (prfn_pmeta r)) cs ps rs d g tid l ∗
        ∃ bs, @[κ] &&{↑NllftG; g+1}&&> struct_vpad_at L u 𝔅l (prfn_pmeta r) l bs
    end%I.

  (** The view of an enum at variant [i]: a guard of the rest of its bytes, and the view
      of its payload. *)
  Definition view_sum (κ: lft) (EL: enum_layout) {𝔅l} (tyl: typel 𝔅l) (i: fin (length 𝔅l))
      (child: prfn (𝔅l !!ₗ i) → nat → nat → thread_id → thin_ptr → iProp Σ)
      (r: prfn (enumₛ EL 𝔅l)) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    match r with
    | inl _ => False
    | inr s =>
        match psum_proj i s with
        | None => False
        | Some r' =>
            enum_rest_grd (@[κ]) (g+1) EL 𝔅l i l ∗
            child r' d g tid (l +ₗ enum_offset EL 𝔅l i)
        end
    end%I.

  (** The view of an enum at the variant [j] of its refinement, with a child for every variant
      ([cs +!! j], at the pattern [pat_nth p j]), as [view_sum] at [j]. *)
  Definition view_sum_any (κ: lft) (EL: enum_layout) {𝔅l}
      (cs: hlist (λ 𝔅, lpat → prfn 𝔅 → nat → nat → thread_id → thin_ptr → iProp Σ) 𝔅l)
      (p: lpat) (r: prfn (enumₛ EL 𝔅l)) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    match r with
    | inl _ => False
    | inr s => let 'xinj j r' := to_xsum s in
        enum_rest_grd (@[κ]) (g+1) EL 𝔅l j l ∗
        (cs +!! j) (pat_nth p j) r' d g tid (l +ₗ enum_offset EL 𝔅l j)
    end%I.

  (** The view of an unfolded union: a field is viewed if it is valid. *)
  Definition uvchild {𝔅}
      (oc: option (byte_segments → lpat → prfn 𝔅 → nat → nat → thread_id → thin_ptr → iProp Σ))
      (segs: byte_segments) (p: lpat) (or: option (prfn 𝔅)) (d g: nat) (tid: thread_id)
      (l: thin_ptr) : iProp Σ :=
    match oc, or with Some f, Some r' => f segs p r' d g tid l | _, _ => True end%I.

  (** The chunks [rc] of a union, overlaid with the masks of its fields [rs], are the chunks
      of the bytes [bπ] of the size of the union, which agree with [fbs] outside [X]. *)
  Definition union_vpin_at (UL: union_layout) {𝔅l} (rc: list (list fbyte))
      (rs: plist (λ 𝔅, option (prfn 𝔅)) 𝔅l) (X: list nat) (fbs: list fbyte)
      (bπ: proph (list fbyte)) : Prop :=
    (∀ π, length (bπ π) = union_size UL 𝔅l) ∧
    (∀ π, union_fchunks UL 𝔅l (bπ π) = prfn_uchunks (UL:=UL) rc rs π) ∧
    (∀ π k, k ∉ X → bπ π !! k = fbs !! k).

  Definition union_vpin (UL: union_layout) {𝔅l} (rc: list (list fbyte))
      (rs: plist (λ 𝔅, option (prfn 𝔅)) 𝔅l) (X: list nat) (fbs: list fbyte) : Prop :=
    ∃ bπ: proph (list fbyte), union_vpin_at UL rc rs X fbs bπ.

  (** The bytes [fbs] of a union of valid fields [vm] are plain outside [X], except in the
      range of a valid field that may embed cells. *)
  Definition uplain_out (UL: union_layout) (𝔅l: syn_typel) (vm: list bool) (X: list nat)
      (fbs: list fbyte) : Prop :=
    ∀ k fb, fbs !! k = Some fb → k ∉ X →
      (∀ j: fin (length 𝔅l), vm !! fin_to_nat j = Some true → ¬ syn_nocell (𝔅l !!ₗ j) →
        ¬ (union_offset UL 𝔅l j ≤ k < union_offset UL 𝔅l j + syn_bsize (𝔅l !!ₗ j))%nat) →
      is_plain fb.

  (** The plain bytes of [fbs] at [l] outside [X]. *)
  Definition ubytes_out (l: thin_ptr) (X: list nat) (fbs: list fbyte) : iProp Σ :=
    [∗ list] k ↦ fb ∈ fbs, if decide (k ∈ X) then True else gfb (l +ₗ k) fb.

  (** The registry facts of the cells of [fv], at their entries in [R]. *)
  Definition greg (R: gmap positive (mty * list positive)) (fv: FValue) : iProp Σ :=
    ∀ g, ⌜g ∈ fv_cells fv⌝ → ∃ γ m cs, ⌜R !! g = Some (m, cs)⌝ ∗ gcell_reg g γ m.

  Global Instance greg_persistent R fv : Persistent (greg R fv).
  Proof. apply _. Qed.

  (** The bytes [fb] represent the fancy value of the witness of [r], which has no mask, in a
      registry with the registry facts of its cells. *)
  Definition lbfrepr {𝔄} (r: prfn 𝔄) (fb: list fbyte) : iProp Σ :=
    ∃ R fv, ⌜reg_wf R ∧ syn_fval (prfn_wit r) = Some fv ∧ frepr R (syn_vmty (prfn_wit r)) fb fv ∧
      ∀ n π, prfn_bmask r n π = replicate n None⌝ ∗ greg R fv.

  Global Instance lbfrepr_persistent {𝔄} (r: prfn 𝔄) fb : Persistent (lbfrepr r fb).
  Proof. apply _. Qed.

  (** [lbfrepr] but at a prophetic leaf refinement. *)
  Definition pbfrepr {𝔄} (r: prfn 𝔄) (F: list fbyte) : iProp Σ :=
    match r with inl (PlaceProph _ _ _) => True | _ => lbfrepr r F end%I.

  Global Instance pbfrepr_persistent {𝔄} (r: prfn 𝔄) F : Persistent (pbfrepr r F).
  Proof. destruct r as [[]|]; apply _. Qed.

  (** The valid fields [rs] of a union have no mask at the byte [p] of the union at [π]. *)
  Definition uunmasked (UL: union_layout) {𝔅l} (rs: plist (λ 𝔅, option (prfn 𝔅)) 𝔅l)
      (π: proph_asn) (p: nat) : Prop :=
    ∀ (j: fin (length 𝔅l)) rj, rs -!! j = Some rj → (union_offset UL 𝔅l j ≤ p)%nat →
      mjoin (prfn_bmask rj (syn_bsize (𝔅l !!ₗ j)) π !! (p - union_offset UL 𝔅l j)%nat) = None.

  (** The pure facts of the bytes [F] of an unfolded union of chunks [rc] and valid fields
      [rs]: the chunks are those of [F] where no valid field has a mask, the bytes that no
      valid field covers are plain, the masks of the fields are separated ([union_msep]) and
      the fields that may embed cells are apart from the other valid fields ([uapart]). *)
  Definition ubpure (UL: union_layout) {𝔅l} (rc: list (list fbyte))
      (rs: plist (λ 𝔅, option (prfn 𝔅)) 𝔅l) (F: list fbyte) : Prop :=
    length rc = length (union_chs UL 𝔅l) ∧
    (∀ k ch c, union_chs UL 𝔅l !! k = Some ch → rc !! k = Some c →
      length c = length (list_slice ch.1 ch.2 F)) ∧
    (∀ k ch c j b, union_chs UL 𝔅l !! k = Some ch → rc !! k = Some c → c !! j = Some b →
      (∀ π, uunmasked UL rs π (ch.1 + j)) → F !! (ch.1 + j)%nat = Some b) ∧
    (∀ k fb, F !! k = Some fb → ufree UL 𝔅l (upat_p rs) k → is_plain fb) ∧
    union_msep UL rs ∧ uapart UL 𝔅l (upat_p rs).

  (** The byte facts [fs] of the valid fields [rs] of sized types of a union, at their slices
      of the bytes [F] of the union. *)
  Definition ufields_bfacts (UL: union_layout) {𝔅l}
      (fs: hlist (λ 𝔅, option (prfn 𝔅 → list fbyte → iProp Σ)) 𝔅l)
      (rs: plist (λ 𝔅, option (prfn 𝔅)) 𝔅l) (F: list fbyte) : iProp Σ :=
    [∗ list] j ∈ fin_enum (length 𝔅l),
      match fs +!! j, rs -!! j with
      | Some f, Some rj => if syn_sized (𝔅l !!ₗ j)
          then f rj (list_slice (union_offset UL 𝔅l j) (syn_bsize (𝔅l !!ₗ j)) F) else True
      | _, _ => True
      end.

  (** The byte facts [fs] of the fields [rs] of a struct, at their offsets [offsets] in the bytes
      [F] of the struct. *)
  Fixpoint fields_bfacts {𝔅l} (offsets: list nat)
      (fs: hlist (λ 𝔅, prfn 𝔅 → list fbyte → iProp Σ) 𝔅l) {struct fs} :
      plist (λ 𝔅, prfn 𝔅) 𝔅l → list fbyte → iProp Σ :=
    match fs in hlist _ 𝔅l return plist (λ 𝔅, prfn 𝔅) 𝔅l → list fbyte → iProp Σ with
    | +[] => λ _ _, True
    | @hcons _ _ 𝔅 _ f fs' => λ rs F,
        f (phd rs) (list_slice (default 0%nat (head offsets)) (syn_bsize 𝔅) F) ∗
        fields_bfacts (tail offsets) fs' (ptl rs) F
    end%I.

  (** The byte facts of a struct without a tail whose fields are sized: its padding is plain,
      and the byte facts [fs] of its fields. *)
  Definition struct_bfacts (L: struct_layout) {𝔅l}
      (fs: hlist (λ 𝔅, prfn 𝔅 → list fbyte → iProp Σ) 𝔅l)
      (r: prfn (structₛ L 𝔅l)) (F: list fbyte) : iProp Σ :=
    if forallb syn_sized 𝔅l then
      match r with
      | inl _ => True
      | inr rs => ⌜∀ k fb, F !! k = Some fb → ¬ in_field (struct_fields L 𝔅l) k → is_plain fb⌝ ∗
          fields_bfacts (struct_goffsets L false 𝔅l PMThin) fs rs F
      end%I
    else True%I.

  (** The byte facts [fl] and [fr] of the parts of a split slice, at their bytes in the bytes
      [F] of the slice (as [concat_node]). *)
  Definition concat_bfacts {𝔅} (px: plen) (sl sr: rshape)
      (fl fr: prfn (sliceₛ 𝔅) → list fbyte → iProp Σ) (r: prfn (sliceₛ 𝔅)) (F: list fbyte)
      : iProp Σ :=
    match r with
    | inl _ => True
    | inr es => fl (slice_join sl (take (px_len px (length es)) es))
          (take (px_len px (length es) * syn_bsize 𝔅) F) ∗
        fr (slice_join sr (drop (px_len px (length es)) es))
          (drop (px_len px (length es) * syn_bsize 𝔅) F)
    end%I.

  (** The facts that a view keeps of the bytes [F] of a place [lt] at [r] in an unfolded
      union: the representation of its value at a sized unblocked or shared-blocked leaf (not
      at a prophetic refinement, [pbfrepr]), at a sized shared-blocked compound place and at a
      box ([lbfrepr]); at a struct without a tail its plain padding and the facts of its fields
      ([struct_bfacts]); at an unfolded union (whose refinement is not a constant, at which it
      is not owned) the pure facts of its bytes ([ubpure]) and the facts of its valid fields of
      sized types; at the slice places of arrays of sized elements their length and the facts of
      their elements; nothing elsewhere. *)
  Fixpoint lty_bfacts {𝔄} (lt: lty 𝔄) : prfn 𝔄 → list fbyte → iProp Σ :=
    match lt in lty 𝔄 return prfn 𝔄 → list fbyte → iProp Σ with
    | @OfTy _ _ 𝔅 _ => λ r F, if syn_sized 𝔅 then pbfrepr r F else True
    | @ShrBlocked _ _ 𝔅 lt' _ => λ r F,
        if syn_sized 𝔅 then (if lty_ofty lt' then pbfrepr r F else lbfrepr r F) else True
    | OwnPtrLty _ _ => lbfrepr
    | @GStructLty _ _ 𝔅l L u lts =>
        match u return prfn (gstructₛ L u 𝔅l) → list fbyte → iProp Σ with
        | false => struct_bfacts L (hmap (λ _ lt, lty_bfacts lt) lts)
        | true => λ _ _, True
        end
    | UnionLty UL tyl lts => λ r F, match r with
        | inl _ => False
        | inr s => ⌜ubpure UL s.1 s.2 F⌝ ∗
            ufields_bfacts UL (hmap (λ _ ol, match ol with
              | Some lt => Some (lty_bfacts lt) | None => None end) lts) s.2 F
        end
    | @ArrayLty _ _ 𝔅 n lt' => λ r F, if syn_sized 𝔅 then
        ⌜length (prfn_list r) = n⌝ ∗ [∗ list] j ↦ e ∈ prfn_list r,
          lty_bfacts lt' e (list_slice (j * syn_bsize 𝔅) (syn_bsize 𝔅) F) else True
    | @ConcatLty _ _ 𝔅 l r px => λ rr F, if syn_sized 𝔅 then
        concat_bfacts px (lty_rshape l) (lty_rshape r) (lty_bfacts l) (lty_bfacts r) rr F
        else True
    | AsSliceLty n ty lt' => λ r F, match r with
        | inl _ => True
        | inr rs => lty_bfacts lt' (inr (parray_to_list rs)) F
        end
    | _ => λ _ _, True
    end%I.

  Lemma fields_bfacts_persistent {𝔅l} offsets (fs: hlist (λ 𝔅, prfn 𝔅 → list fbyte → iProp Σ) 𝔅l)
      rs F :
    HForall (λ _ f, ∀ r F, Persistent (f r F)) fs → Persistent (fields_bfacts offsets fs rs F).
  Proof.
    intros H. revert offsets rs. induction H as [|𝔅 𝔅l f fs Hf _ IH]; intros offsets rs; simpl; apply _.
  Qed.

  Global Instance lty_bfacts_persistent {𝔄} (lt: lty 𝔄) r F : Persistent (lty_bfacts lt r F).
  Proof.
    revert r F. induction 𝔄, lt using lty_ind'; intros r' F; cbn [lty_bfacts]; try apply _.
    all: try (destruct (syn_sized _); [|apply _]); try (destruct (lty_ofty _)); try apply _.
    all: try (rewrite /concat_bfacts; case_match; apply _).
    all: try (case_match; apply _).
    - destruct u; [apply _|]. rewrite /struct_bfacts. destruct (forallb _ _); [|apply _].
      destruct r'; [apply _|]. apply bi.sep_persistent; [apply _|]. apply fields_bfacts_persistent.
      clear p. induction H as [|𝔅 𝔅l lt lts Hlt _ IH']; cbn [hmap]; [constructor|].
      constructor; [intros ??; apply Hlt|done].
    - destruct r' as [|s]; [apply _|]. apply bi.sep_persistent; [apply _|].
      apply big_sepL_persistent=> k j _. rewrite hmap_hlookup.
      rewrite HForall_hlookup_iff in H. specialize (H j).
      destruct (lts +!! j) as [lt|]; [|apply _]. case_match; [|apply _].
      destruct (syn_sized _); [|apply _]. by apply H.
  Qed.

  (** The byte facts ([bfs], [lty_bfacts]) of the valid fields [rs] of a union that may embed
      cells, at their slices of the bytes [fbs] of the union. *)
  Definition ubfacts (UL: union_layout) {𝔅l}
      (bfs: hlist (λ 𝔅, option (prfn 𝔅 → list fbyte → iProp Σ)) 𝔅l)
      (rs: plist (λ 𝔅, option (prfn 𝔅)) 𝔅l) (fbs: list fbyte) : iProp Σ :=
    [∗ list] j ∈ fin_enum (length 𝔅l),
      match bfs +!! j, rs -!! j with
      | Some f, Some rj => if syn_nocell (𝔅l !!ₗ j) then True
          else f rj (list_slice (union_offset UL 𝔅l j) (syn_bsize (𝔅l !!ₗ j)) fbs)
      | _, _ => True
      end.

  Global Instance ubfacts_persistent UL {𝔅l} (bfs: hlist (λ 𝔅, option (prfn 𝔅 → list fbyte → iProp Σ)) 𝔅l)
      rs fbs :
    (∀ j f r fb, bfs +!! j = Some f → Persistent (f r fb)) → Persistent (ubfacts UL bfs rs fbs).
  Proof.
    intros Hp. apply big_sepL_persistent=> k j.
    destruct (bfs +!! j) as [f|] eqn:Hf; [|apply _]. destruct (rs -!! j); [|apply _].
    destruct (syn_nocell _); [apply _|]. intros _. exact (Hp j f _ _ Hf).
  Qed.

  (** The view of an unfolded union, of exclusive bytes [Xs] of its fields, whose bytes are
      shared at [β]: the bytes [fbs] of the union, which agree with its chunks outside a set
      [X] of bytes, a guard of them there at [κ ⊓ β], the separation of the masks of the
      fields ([union_msep]), the apartness of the valid fields that may embed cells
      ([uapart]), a guard of the byte facts of the valid fields ([ubfacts]), and the views of
      the valid fields at their offsets, below the segment of the bytes [bπ] of the union
      ([union_vpin_at]). [X] is in the exclusive bytes if the bytes of the fields are known
      ([nu], [lty_vknown]). *)
  Definition view_union (κ β: lft) (UL: union_layout) {𝔅l} (Xs: list (list nat)) (nu: bool)
      (bfs: hlist (λ 𝔅, option (prfn 𝔅 → list fbyte → iProp Σ)) 𝔅l)
      (cs: hlist (λ 𝔅, option (byte_segments → lpat → prfn 𝔅 → nat → nat → thread_id →
        thin_ptr → iProp Σ)) 𝔅l)
      (segs: byte_segments) (p: lpat) (r: prfn (unionₛ UL 𝔅l)) (d g: nat) (tid: thread_id)
      (l: thin_ptr) : iProp Σ :=
    match r with
    | inl _ => False
    | inr (rc, rs) => ⌜upat_p rs = hcmap (λ _ oc, bool_decide (is_Some oc)) cs⌝ ∗
        ∃ X fbs bπ, ⌜(nu → ∀ k, k ∈ X → k ∈ union_excl UL 𝔅l Xs) ∧
            length fbs = union_size UL 𝔅l ∧ thin_ptr_aligned l (syn_align (unionₛ UL 𝔅l)) ∧
            union_vpin_at UL rc rs X fbs bπ ∧ uplain_out UL 𝔅l (upat_p rs) X fbs ∧
            union_msep UL rs ∧ uapart UL 𝔅l (upat_p rs)⌝ ∗
          (@[κ ⊓ β] &&{↑NllftG; g+1}&&> ubytes_out l X fbs) ∗
          (@[κ ⊓ β] &&{↑NllftG; g+1}&&> ubfacts UL bfs rs fbs) ∗
          [∗ list] j ∈ fin_enum (length 𝔅l),
            uvchild (cs +!! j) ((l, union_chs UL 𝔅l, bπ) :: segs) (pat_nth p j) (rs -!! j) d g tid
              (l +ₗ union_offset UL 𝔅l j)
    end%I.

  (** The view of the slice place of an array: the view of the slice place, and a guard of the
      padding of the array (none, but it holds the alignment of the array), as [view_struct]. *)
  Definition view_asslice {𝔅} (κ: lft) (n: nat)
      (child: prfn (sliceₛ 𝔅) → nat → nat → thread_id → thin_ptr → iProp Σ)
      (r: prfn (arrayₛ n 𝔅)) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    match r with
    | inl _ => False
    | inr rs => child (inr (parray_to_list rs)) d g tid l ∗
        (@[κ] &&{↑NllftG; g+1}&&> struct_pad (array_lay n 𝔅) (replicate n 𝔅) l)
    end%I.

  (** The view of the referent [lt] of a resolved unique borrow, at the lifetime [κ] (the
      lifetime of the resolved borrow, intersected with those of the nested unique
      borrows above), with [m] owned pointers above (for the inheritances of the blocked
      leaves), below the recorded bytes [segs] of the unfolded unions above it in its region
      ([byte_segments]). Persistent but for the borrows of the blocked leaves. *)
  Fixpoint lty_view {𝔄} (lt: lty 𝔄) (κ: lft) {struct lt} :
      nat → byte_segments → lpat → prfn 𝔄 → nat → nat → thread_id → thin_ptr → iProp Σ :=
    match lt in lty 𝔄 return
      nat → byte_segments → lpat → prfn 𝔄 → nat → nat → thread_id → thin_ptr → iProp Σ with
    | OfTy ty | UniqBlocked ty _ => λ m segs, view_leaf κ m segs ty
    (* A shared-blocked leaf, and a shared-blocked compound place. *)
    | ShrBlocked lt' _ => λ m segs,
        if lty_ofty lt' then view_leaf κ m segs (lty_fold lt') else view_shrblk κ (lty_fold lt')
    (* A pointer starts a region: its referent has no segments. *)
    | UniqLty lt' κ' => λ m _ p,
        view_uniq κ κ' (lty_fold lt') (lty_tokleafb lt') (lty_view lt' (κ ⊓ κ') 0 [] (pat_uniq p))
    | OwnPtrLty n lt' => λ m _ p,
        view_own κ (lty_view lt' κ (m + 1) [] (pat_own p))
    | GStructLty L u lts => λ m segs p,
        view_struct κ L u (hmap (λ _ lt, lty_view lt κ m segs) lts) (pat_struct p)
    | SumLty EL tyl i lt' => λ m segs p,
        view_sum κ EL tyl i (lty_view lt' κ m segs (pat_sum p))
    | UnionLty UL tyl lts => λ m segs p,
        view_union κ (ults_blft lts) UL (ults_excl lts) (ults_vknown lts)
          (hmap (λ _ ol, match ol with Some lt => Some (lty_bfacts lt) | None => None end) lts)
          (hmap (λ _ ol, match ol with Some lt => Some (lty_view lt κ m) | None => None end) lts)
          segs (pat_sum p)
    | ShrLty lt' κ' => λ m segs p r d g tid l,
        (view_leaf κ m segs (shr_ty κ' (lty_fold lt')) p r d g tid l ∗
          ⌜prfn_vin (λ x: ~~ (at_thin_ptrₛ _), lty_vin lt' x.2) r⌝)%I
    (* Slice places: the views of their elements, at the nodes of the slice places (which have
       no resources of their own but the padding of an array, guarded as for a struct). *)
    | SliceLty lt' => λ m segs p, slice_node (λ _, lty_view lt' κ m segs (pat_nth p 0))
    | SliceAtLty lt' px lt_x => λ m segs p,
        sliceat_node px (lty_view lt' κ m segs (pat_nth p 0)) (lty_view lt_x κ m segs (pat_nth p 1))
    | ArrayLty n lt' => λ m segs p, array_node n (λ j, lty_view lt' κ m segs (pat_nth p j))
    | ConcatLty lt1 lt2 px => λ m segs p,
        concat_node px (lty_rshape lt1) (lty_rshape lt2)
          (lty_view lt1 κ m segs (pat_nth p 0)) (lty_view lt2 κ m segs (pat_nth p 1))
    | AsSliceLty n ty lt' => λ m segs p, view_asslice κ n (lty_view lt' κ m segs (pat_nth p 0))
    | AsArrayLty k ty w lt' => λ m segs p,
        asarray_node k (lty_rshape lt') w (lty_view lt' κ m segs (pat_nth p 0))
    (* An enum at any variant: the view of the variant of the refinement. *)
    | SumAnyLty EL lts => λ m segs p,
        view_sum_any κ EL (hmap (λ _ lt, lty_view lt κ m segs) lts) (pat_sum p)
    | OfRes _ | ResUniqLty _ _ | Moved _ | DropBlocked _ _ | OpenedLty _ _ _ _
    | MaybeMoved _ _ => λ _ _ _ _ _ _ _ _, False%I
    end.

  (** A resolved unique borrow ([ResUniqLty lt κ']): its pointer cell, what it keeps of its
      body ([res_upers], at [lty_ruleaf lt]), and the view of its referent at [κ'] (the
      referent itself goes back to the lender at the end of [κ']). *)
  Definition res_node {𝔅} (m: nat) (κ': lft) (ty: type 𝔅) (k: option bool)
      (child: prfn 𝔅 → nat → nat → thread_id → thin_ptr → iProp Σ)
      (r: prfn (uniq_borₛ 𝔅)) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    match r with
    | inl _ => False
    | inr (l', r', ξi) =>
        ptr_vcell l l' (prfn_pmeta r') ∗ ⌜ty_vvalid ty l' (prfn_wit r')⌝ ∗ vptr_ok l' (prfn_wit r') ∗
        ▷^m (κ' ⊑ ty_lft ty ∗ res_upers k κ' ty r' ξi d g tid l' ∗
          ∃ d' g', ⌜S d' ≤ d ∧ g' ≤ g⌝ ∗ child r' d' g' tid l')
    end%I.

  (** ** Pointer nodes without their cells

      The node of a pointer ([own_node], [uniq_node], [res_node]) is the cell of the
      pointer together with the ownership of the pointer _value_, [own_nval], [uniq_nval],
      [res_nval]. The root of a place rooted at a value (a pointer
      that is not in memory, [typing/vplace.v]) is the [nval] of its root pointer. The
      [nval] keeps the validity of the addresses of the referent ([ty_vvalid], at the size of
      its value), which the MiniRust value of the pointer needs ([syn_val]). The [T] of a unique
      borrow is as for [uniq_node]. *)

  Definition uniq_nval {𝔅} (m: nat) (κ': lft) (ty: type 𝔅) (T: iProp Σ)
      (child: positive → prfn 𝔅 → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ)
      (r: prfn (uniq_borₛ 𝔅)) (d g: nat) (tid: thread_id) : iProp Σ :=
    match r with
    | inl _ => False
    | inr (l', r', ξi) => ∃ tπ', ⌜prfn_bdep r' tπ'⌝ ∗
        ⌜ty_vvalid ty l' (prfn_wit r')⌝ ∗ vptr_ok l' (prfn_wit r') ∗ ⧗(2 + m) ∗ time_ctx ∗ T ∗
        ▷^m (κ' ⊑ ty_lft ty ∗
          ∃ d' g', ⌜S d' ≤ d ∧ g' ≤ g⌝ ∗ child ξi r' tπ' d' g' tid l')
    end%I.

  (** The [nval] of a unique borrow at the root of a place rooted at a value: the value of the
      pointer is that of a pointer to its current referent, a fat pointer for a slice (whose
      length is that of the refinement of the referent, [prfn_pmeta]), and the validity of the
      addresses of the referent is that of its value ([ty_vvalid], at the size of the slice). *)
  Definition uniq_rnval {𝔅} (κ': lft) (ty: type 𝔅) (T: iProp Σ)
      (child: positive → prfn 𝔅 → nat → nat → thread_id → thin_ptr → iProp Σ)
      (r: prfn (uniq_borₛ 𝔅)) (d g: nat) (tid: thread_id) (v: val) : iProp Σ :=
    match r with
    | inl _ => False
    | inr (l', r', ξi) =>
        ⌜v = MLitV (ptr_value l' (prfn_pmeta r'))⌝ ∗ ⌜ty_vvalid ty l' (prfn_wit r')⌝ ∗ vptr_ok l' (prfn_wit r') ∗
        ⧗2 ∗ time_ctx ∗ T ∗ (κ' ⊑ ty_lft ty ∗
          ∃ d' g', ⌜S d' ≤ d ∧ g' ≤ g⌝ ∗ child ξi r' d' g' tid l')
    end%I.

  Definition own_nval {𝔅} (m: nat) (n: nat)
      (child: prfn 𝔅 → nat → nat → thread_id → thin_ptr → iProp Σ)
      (r: prfn (boxₛ 𝔅)) (d g: nat) (tid: thread_id) : iProp Σ :=
    match r with
    | inl _ => False
    | inr (l', _, r') =>
        ⌜oroot_ok l' (prfn_wit r')⌝ ∗ vptr_ok l' (prfn_wit r') ∗ ⌜d ≠ 0%nat⌝ ∗ ▷^m (oroot_fr n (prfn_wit r') l') ∗
        child r' (pred d) g tid l'
    end%I.

  Definition res_nval {𝔅} (m: nat) (κ': lft) (ty: type 𝔅) (k: option bool)
      (child: prfn 𝔅 → nat → nat → thread_id → thin_ptr → iProp Σ)
      (r: prfn (uniq_borₛ 𝔅)) (d g: nat) (tid: thread_id) : iProp Σ :=
    match r with
    | inl _ => False
    | inr (l', r', ξi) =>
        ⌜ty_vvalid ty l' (prfn_wit r')⌝ ∗ vptr_ok l' (prfn_wit r') ∗
        ▷^m (κ' ⊑ ty_lft ty ∗ res_upers k κ' ty r' ξi d g tid l' ∗
          ∃ d' g', ⌜S d' ≤ d ∧ g' ≤ g⌝ ∗ child r' d' g' tid l')
    end%I.

  (** ** Moved-out leaves

      A moved-out leaf ([Moved ty], the state of a Rust place whose value has been moved
      out): plain bytes of the size of [ty] (at a position whose bytes are valid, [iv = true],
      valid at the reads of [ty], [moved_rd]; otherwise any bytes), at a location aligned to [ty]
      (so that it can be re-initialized), of a sized type (the moved value had place bytes,
      [cbytes_sized]), and a byte witness ([moved_wit]: some fancy bytes related to its value,
      e.g. the bytes it had when it was moved out; its value is otherwise irrelevant). It is
      only part of the owned part of a place (it is not folded back, [lty_uok]); in [Uniq]
      mode its interpretation is [False]. *)
  Definition moved_cell (iv: bool) (𝔄: syn_type) (l: thin_ptr) (n: nat) : iProp Σ :=
    ∃ bs, l ↦b bs ∗ ⌜length bs = n⌝ ∗ ⌜moved_rd iv 𝔄 bs⌝.
  Definition moved_leaf {𝔄} (iv: bool) (ty: type 𝔄) (r: prfn 𝔄) (l: thin_ptr) : iProp Σ :=
    match r with
    | inr _ => False
    | inl lr => moved_cell iv 𝔄 l (ty_bsize ty) ∗ ⌜thin_ptr_aligned l (ty_align ty)⌝ ∗ ⌜syn_sized 𝔄⌝ ∗
        ⌜∃ fbs, moved_wit lr fbs⌝
    end%I.

  (** ** Drop flags

      The token of the drop flag named [φ] at the value [b] (true: initialized), of fraction
      [q] ([typing/drop_flag.v]): a maybe-moved leaf ([MaybeMoved φ ty]) holds half of it. *)
  Definition dflag_tok (φ: dflag_id) (q: Qp) (b: bool) : iProp Σ :=
    own φ (to_dfrac_agree (DfracOwn q) (Nat.b2n b : leibnizO nat)).
  Global Arguments dflag_tok _ _%_Qp _.

  (** A drop-blocked leaf ([DropBlocked ty α]): the facts of a moved-out leaf, its memory
      lent to a droppable borrow at [α] ([drop_lender]). Only in [Owned] mode. *)
  Definition drop_blocked_leaf {𝔄} (ty: type 𝔄) (α: lft) (r: prfn 𝔄) (l: thin_ptr) : iProp Σ :=
    match r with
    | inr _ => False
    | inl lr => drop_lender α 𝔄 l ∗ ⌜thin_ptr_aligned l (ty_align ty)⌝ ∗ ⌜syn_sized 𝔄⌝ ∗
        ⌜∃ fbs, moved_wit lr fbs⌝
    end%I.

  (** ** Opened nodes

      The node of an opened subplace ([OpenedLty]) at the pattern [PatOpened κo κl p']: the
      open tokens of [κl], which keep [κo] alive (two sets at [o = false], [lft_open_m]), and
      its contents at [p'] (transparent: the same refinement, location and byte state). At any
      other pattern it is [False]. *)
  Definition opened_node {𝔄} (o: bool)
      (child: lpat → prfn 𝔄 → nat → nat → thread_id → thin_ptr → iProp Σ)
      (p: lpat) (r: prfn 𝔄) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    match p with
    | PatOpened κo κl p' => lft_open_m o κo κl ∗ child p' r d g tid l
    | _ => False
    end%I.
  Definition opened_bnode {𝔄} (o: bool)
      (child: lpat → prfn 𝔄 → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ)
      (p: lpat) (r: prfn 𝔄) (tπ: proph btree) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    match p with
    | PatOpened κo κl p' => lft_open_m o κo κl ∗ child p' r tπ d g tid l
    | _ => False
    end%I.
  (** The core interpretation ([ltype_own_ogcp _ true]) does not depend on the pattern: the
      tokens are those of the place type. *)
  Definition opened_cnode {𝔄} (o: bool) (κo: lft) (κl: list (lft * list lft))
      (child: lpat → prfn 𝔄 → nat → nat → thread_id → thin_ptr → iProp Σ)
      (p: lpat) (r: prfn 𝔄) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    lft_open_m o κo κl ∗ child (pat_opened p) r d g tid l.
  Definition opened_cbnode {𝔄} (o: bool) (κo: lft) (κl: list (lft * list lft))
      (child: lpat → prfn 𝔄 → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ)
      (p: lpat) (r: prfn 𝔄) (tπ: proph btree) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    lft_open_m o κo κl ∗ child (pat_opened p) r tπ d g tid l.

  (** A leaf at a value with a MiniRust value (below [ShrLty]), and a resolved
      leaf at a value (as [res_leaf]). *)
  Definition vleaf {𝔄} (ty: type 𝔄) (r: prfn 𝔄) (d g: nat) (tid: thread_id) (v: val) : iProp Σ :=
    match r with
    | inr _ => False
    | inl lr => ∃ x, place_rfn_rel lr x ∗ ⌜val_rep ty x v⌝ ∗ ty.(ty_gho_own) x d g tid
    end%I.

  (** The leaf [OfTy ty] at a value: the value may contain cells, which are in transit with
      it ([gtransit], as for [p ◁ᵥ ty]). *)
  Definition vleaf_own {𝔄} (ty: type 𝔄) (r: prfn 𝔄) (d g: nat) (tid: thread_id) (v: val) : iProp Σ :=
    match r with
    | inr _ => False
    | inl lr => ∃ x, place_rfn_rel lr x ∗
        (∃ w fv, ⌜v = MLitV w ∧ ty.(ty_fval) x = Some fv⌝ ∗ gtransit (ty_mty ty) fv w) ∗
        ty.(ty_gho_own) x d g tid
    end%I.

  Lemma vleaf_own_intro_val {𝔄} (ty: type 𝔄) x w :
    ty.(ty_val) x = Some w →
    ⊢ ∃ w' fv, ⌜MLitV w = MLitV w' ∧ ty.(ty_fval) x = Some fv⌝ ∗ gtransit (ty_mty ty) fv w'.
  Proof.
    iIntros (Hw). iExists w, (fv_lift w). iSplit.
    - iPureIntro. split; [done|]. move: Hw. rewrite -ty_val_eq -ty_fval_eq. apply syn_fval_val.
    - iApply gtransit_lift. by eapply ty_val_wf.
  Qed.

  Lemma vleaf_own_elim_val {𝔄} (ty: type 𝔄) x w0 w fv :
    ty.(ty_val) x = Some w0 → ty.(ty_fval) x = Some fv → gtransit (ty_mty ty) fv w -∗ ⌜w = w0⌝.
  Proof.
    iIntros (Hw0 Hfv) "Tr". have Hf : ty.(ty_fval) x = Some (fv_lift w0).
    { move: Hw0. rewrite -ty_val_eq -ty_fval_eq. apply syn_fval_val. }
    rewrite Hfv in Hf. injection Hf as ->. by iApply gtransit_lift_inv.
  Qed.

  (** For a type whose values all have a MiniRust value (e.g. pointers), the two leaves
      agree. *)
  (** For a type without cells, the leaf at a value is the plain form (its MiniRust value). *)
  Lemma vleaf_own_vleaf {𝔄} `{!NoCell 𝔄} (ty: type 𝔄) r d g tid v :
    vleaf_own ty r d g tid v ⊣⊢ vleaf ty r d g tid v.
  Proof.
    destruct r as [lr|]; [|done]. rewrite /vleaf_own /vleaf. iSplit.
    - iIntros "(%x & Rel & (%w & %fv & [-> %Hfv] & Tr) & Gho)". iExists x. iFrame.
      have [w0 Hw0] : is_Some (ty.(ty_val) x).
      { rewrite ty_fval_nocell // in Hfv. apply fmap_Some in Hfv as (w0 & ? & _). by exists w0. }
      iDestruct (vleaf_own_elim_val with "Tr") as %->; [done|done|]. iPureIntro. by exists w0.
    - iIntros "(%x & Rel & %Hv & Gho)". iExists x. iFrame. destruct Hv as (w & -> & Hw).
      by iApply vleaf_own_intro_val.
  Qed.

  Definition vres_leaf {𝔄} (ty: type 𝔄) (r: prfn 𝔄) (d g: nat) (tid: thread_id) (v: val) : iProp Σ :=
    match r with
    | inr _ => False
    | inl lr => ∃ x, place_rfn_rel lr x ∗ ⌜val_rep ty x v⌝ ∗
        ∃ d' g', ⌜d' ≤ d ∧ g' ≤ g⌝ ∗ ty.(ty_gho_res) x d' g' tid
    end%I.

  (** [hmap] with a flag for each element: [b] for the last one, [false] for the others (the
      fields of a struct with an unsized tail at a fat position: its tail is at one). *)
  Fixpoint hmap_lastb {F G: syn_type → Type} (f: ∀ X, bool → F X → G X) (b: bool) {Xl}
      (xl: hlist F Xl) : hlist G Xl :=
    match xl with
    | +[] => +[]
    | x +:: xl' => f _ (match xl' with +[] => b | _ => false end) x +:: hmap_lastb f b xl'
    end.

  Lemma hmap_lastb_const {F G: syn_type → Type} (f: ∀ X, F X → G X) b {Xl} (xl: hlist F Xl) :
    hmap_lastb (λ X _ x, f X x) b xl = hmap f xl.
  Proof. induction xl as [|??? xl IH]; [done|]. by rewrite /= IH. Qed.

  Lemma hmap_lastb_app_last {F G: syn_type → Type} (f: ∀ X, bool → F X → G X) b {Xl Y}
      (xl: hlist F Xl) (y: F Y) :
    hmap_lastb f b (xl h++ +[y]) = hmap (λ X x, f X false x) xl h++ +[f _ b y].
  Proof. induction xl as [|??? xl IH]; [done|]. rewrite /= IH. by destruct xl. Qed.

  Lemma hmap_lastb_app_cons {F G: syn_type → Type} (f: ∀ X, bool → F X → G X) b {Xl Y Zl}
      (xl: hlist F Xl) (y: F Y) (zl: hlist F Zl) :
    hmap_lastb f b (xl h++ y +:: zl) = hmap (λ X x, f X false x) xl h++ hmap_lastb f b (y +:: zl).
  Proof. induction xl as [|??? xl IH]; [done|]. rewrite /= IH. by destruct xl. Qed.

  (** ** The interpretation

      By structural recursion on the place type, with the blocking pattern
      as an argument (only the core of the place type matters). The flag [v] says that the
      position is fat (the pointee of the root of an owned place, the tail of a fat
      position, [hmap_lastb], and the parts of a split slice): its leaves hold the
      value-dependent root bytes. The validity flag [iv] says that the bytes of the position are
      valid at the reads of its type (the payload of an enum, whose discriminator may read them;
      inherited by the fields of structs, the elements of slices and the contents of opened and
      shared-blocked nodes; [false] at the fields of unions, the pointees of pointers and the
      whole referents of unique borrows, [pctx_hinv]): a moved-out leaf there keeps valid bytes
      ([moved_leaf]). The flag [o]
      says that an enclosing unique borrow node holds the outer tokens of the opened nodes
      ([utok], [lft_open_m]): the bodies of unique borrows (the children of [uniq_node] and
      [uniq_bnode], and the nodes of [cpd_own]) are at [o = true]; at [o = false], a unique
      borrow node in [Owned] mode and a compound place in [Uniq] mode hold the outer tokens of
      their opened nodes ([utok]), and an opened node holds two sets of tokens. *)
  Fixpoint ltype_own_ogcp (o c v iv: bool) {𝔄} (lt: lty 𝔄) {struct lt} :
      bor_kind → lpat → prfn 𝔄 → nat → nat → thread_id → thin_ptr → iProp Σ :=
    match lt in lty 𝔄 return bor_kind → lpat → prfn 𝔄 → nat → nat → thread_id → thin_ptr → iProp Σ with
    | OfTy ty => λ k, if v then gleaf_own c true k ty else leaf_own c k ty
    | UniqBlocked ty _ => λ k, if v then gleaf_own c true k ty else leaf_own c k ty
    (* A shared-blocked leaf, at its pattern. A shared-blocked compound place: in [Owned]
       mode, the node [shrblk_node] over the byte-indexed interpretation of its contents (in a
       body, [o = true]: it has no opened nodes; the contents are not at a fat position: they
       are sized, or of [lty_ushapeb], which does not depend on the flag); it is sized, or of
       [lty_ushapeb] at a fat position; the core interpretation is that of its contents. In [Uniq]
       mode (the whole referent of a unique borrow, a fat position), a compound place whose
       node is the node of the shared-blocked place. *)
    | ShrBlocked lt' κs => λ k,
        if lty_ofty lt' then (if v then gleaf_own c true k (lty_fold lt') else leaf_own c k (lty_fold lt'))
        else match k with
        | Owned m => if c then λ p r d g tid l,
              (⌜syn_sized 𝔄 ∨ (v && lty_ushapeb lt') = true⌝ ∗
                ltype_own_ogcp o c false iv lt' (Owned m) (pat_shr p) r d g tid l)%I
            else shrblk_node (v && lty_ushapeb lt') (lty_fold lt') (ltype_obownb [] true false false iv lt' m)
        | Uniq κ ξi => λ p r d g tid l,
            (cpd_own κ ξi (lty_fold lt') p
              (shrblk_bnode (lty_ushapeb lt') (lty_fold lt') (ltype_obownb [] true false false false lt' 0)) r d g tid l ∗
              utok o (ShrBlocked lt' κs) p)%I
        end
    (* The node of a unique borrow holds the inclusions and, at [o = false], the outer tokens
       of the opened nodes of its body ([oincl], [utok]) at the pattern of its body (at that
       of the core of the body for the core interpretation, which does not depend on the
       pattern); the body is at [o = true]. *)
    | UniqLty lt' κ' => λ k p,
        match k with
        | Owned m => if c
            then uniq_node m κ' (lty_fold lt') (oincl κ' (lty_pat (lty_core lt')) ∗ utok o lt' (lty_pat (lty_core lt')))
              (λ ξi r' tπ' d' g' tid l',
                ∃ p', uown_t lt' (ltype_obownb [] true false true false lt' 0)
                  (ltype_own_ogcp true false false false lt' (Uniq κ' ξi)) κ' ξi p' r' tπ' d' g' tid l')%I
            else uniq_node m κ' (lty_fold lt') (oincl κ' (pat_uniq p) ∗ utok o lt' (pat_uniq p))
              (λ ξi r' tπ' d' g' tid l',
                uown_t lt' (ltype_obownb [] true false true false lt' 0)
                  (ltype_own_ogcp true false false false lt' (Uniq κ' ξi)) κ' ξi (pat_uniq p) r' tπ' d' g'
                  tid l')
        | Uniq κ ξi => λ r d g tid l,
            (cpd_own κ ξi (uniq_ty κ' (lty_fold lt')) p
              (λ p', uniq_bnode 0 κ' (lty_fold lt')
                (oincl κ' (pat_uniq p') ∗ utok true lt' (pat_uniq p'))
                (λ ξi', uown_t lt' (ltype_obownb [] true false true false lt' 0)
                  (ltype_own_ogcp true false false false lt' (Uniq κ' ξi')) κ' ξi' (pat_uniq p')))
              r d g tid l ∗ utok o (UniqLty lt' κ') p)%I
        end
    | OwnPtrLty n lt' => λ k p,
        match k with
        | Owned m => own_node m n (ltype_obownb [] o c true false lt' (m + 1) (pat_own p))
        | Uniq κ ξi => λ r d g tid l,
            (cpd_own κ ξi (own_ty n (lty_fold lt')) p
              (λ p', own_bnode 0 n
                (ltype_obownb [] true false true false lt' (0 + 1) (pat_own p'))) r d g tid l ∗
              utok o (OwnPtrLty n lt') p)%I
        end
    | GStructLty L u lts => λ k p,
        match k with
        | Owned m => struct_node L u
            (if v then hmap_lastb (λ _ b lt, ltype_own_ogcp o c (u && b) iv lt (Owned m)) true lts
             else hmap (λ _ lt, ltype_own_ogcp o c false iv lt (Owned m)) lts) (pat_struct p)
        (* Below a unique borrow, a struct with an unsized tail records the fold equations of
           its fields ([lty_feq]; those of the slice place of its tail), as [ConcatLty]. Its
           body is at a fat position (the referent of the borrow): its tail is at one
           ([hmap_lastb]), so that a leaf there holds the root bytes of its value. *)
        | Uniq κ ξi => if u then λ r d g tid l,
            (⌜lty_feq (GStructLty L u lts)⌝ ∗
              cpd_own κ ξi (gstruct_ty L u (hmap (λ _ lt, lty_fold lt) lts)) p
              (λ p', struct_bnode L u
                (hmap_lastb (λ _ b lt, ltype_obownb [] true false b false lt 0) true lts)
                (pat_struct p')) r d g tid l ∗ utok o (GStructLty L u lts) p)%I
          else λ r d g tid l,
            (cpd_own κ ξi (gstruct_ty L u (hmap (λ _ lt, lty_fold lt) lts)) p
              (λ p', struct_bnode L u
                (hmap_lastb (λ _ _ lt, ltype_obownb [] true false false false lt 0) true lts)
                (pat_struct p')) r d g tid l ∗ utok o (GStructLty L u lts) p)%I
        end
    | SumLty EL tyl i lt' => λ k p,
        match k with
        | Owned m => sum_node EL tyl i (ltype_own_ogcp o c false true lt' (Owned m) (pat_sum p))
        | Uniq κ ξi => λ r d g tid l,
            (cpd_own κ ξi (enum_ty EL (hlist_set tyl i (lty_fold lt'))) p
              (λ p', sum_bnode EL tyl i (ltype_obownb [] true false false true lt' 0 (pat_sum p'))) r d g tid l ∗
              utok o (SumLty EL tyl i lt') p)%I
        end
    (* An unfolded union: in [Owned] mode, the node over the byte-indexed interpretations of
       its valid fields ([union_onode]); in [Uniq] mode, a compound place whose node is that
       node, at the backend [[]] (the body is a region of its own). *)
    | UnionLty UL tyl lts => λ k p,
        match k with
        | Owned m => union_onode UL []
            (hmap (G:=λ 𝔅, option (ucfun 𝔅)) (λ _ ol, match ol with
               | Some lt => Some (λ bk', ltype_obownb bk' o c false false lt m) | None => None end) lts)
            (ults_vexcl lts) (pat_sum p)
        | Uniq κ ξi => λ r d g tid l,
            (cpd_own κ ξi (lty_fold (UnionLty UL tyl lts)) p
              (λ p', union_cnode UL []
                (hmap (G:=λ 𝔅, option (ucfun 𝔅)) (λ _ ol, match ol with
                   | Some lt => Some (λ bk', ltype_obownb bk' true false false false lt 0)
                   | None => None end) lts) (ults_vexcl lts) (pat_sum p'))
              r d g tid l ∗ utok o (UnionLty UL tyl lts) p)%I
        end
    (* A shared reference whose referent is viewed as [lt']: the leaf of its folded type,
       and the variants of the referent (which does not change). *)
    | ShrLty lt' κ' => λ k p r d g tid l,
        (leaf_own c k (shr_ty κ' (lty_fold lt')) p r d g tid l ∗
          ⌜prfn_vin (λ x: ~~ (at_thin_ptrₛ _), lty_vin lt' x.2) r⌝)%I
    (* Resolved places, only in [Owned] mode. *)
    | OfRes ty => λ k p r d g tid l,
        match k with
        | Owned m => res_leaf m ty r d g tid l
        | Uniq _ _ => False%I
        end
    | ResUniqLty lt' κ' => λ k p,
        match k with
        | Owned m => res_node m κ' (lty_fold lt') (lty_ruleaf lt') (λ r' d' g' tid l',
            if c then (∃ p', lty_view lt' κ' 0 [] p' r' d' g' tid l')%I
            else lty_view lt' κ' 0 [] (pat_uniq p) r' d' g' tid l')
        | Uniq _ _ => λ _ _ _ _ _, False%I
        end
    (* A moved-out leaf, only in [Owned] mode. *)
    | Moved ty => λ k p r d g tid l,
        match k with
        | Owned _ => moved_leaf iv ty r l
        | Uniq _ _ => False%I
        end
    (* A drop-blocked leaf, only in [Owned] mode. *)
    | DropBlocked ty α => λ k p r d g tid l,
        match k with
        | Owned _ => drop_blocked_leaf ty α r l
        | Uniq _ _ => False%I
        end
    (* Slice places: their nodes, and in [Uniq] mode compound places, as structs. The parts of
       a split slice are at a fat position (a leaf part holds the root bytes of its value). *)
    | SliceLty lt' => λ k p,
        match k with
        (* The elements have no opened nodes ([lty_colok]): they are at [o = true]. *)
        | Owned m => slice_node (λ _, ltype_own_ogcp true c false iv lt' (Owned m) (pat_nth p 0))
        (* Below a unique borrow, the fold equations, as for [ArrayLty]. *)
        | Uniq κ ξi => λ r d g tid l,
            (⌜lty_feq (SliceLty lt')⌝ ∗ cpd_own κ ξi (slice_ty (lty_fold lt')) p
              (λ p', slice_bnode (λ _, ltype_obownb [] true false false false lt' 0 (pat_nth p' 0)))
              r d g tid l ∗ utok o (SliceLty lt') p)%I
        end
    (* The focused element at the flag [o] (it may have opened nodes), the others at
       [o = true]. *)
    | SliceAtLty lt' px lt_x => λ k p,
        match k with
        | Owned m => sliceat_node px (ltype_own_ogcp true c false iv lt' (Owned m) (pat_nth p 0))
            (ltype_own_ogcp o c false iv lt_x (Owned m) (pat_nth p 1))
        | Uniq κ ξi => λ r d g tid l,
            (⌜lty_feq (SliceAtLty lt' px lt_x)⌝ ∗ cpd_own κ ξi (slice_ty (lty_fold lt')) p
              (λ p', sliceat_bnode px (ltype_obownb [] true false false false lt' 0 (pat_nth p' 0))
                (ltype_obownb [] true false false false lt_x 0 (pat_nth p' 1)))
              r d g tid l ∗ utok o (SliceAtLty lt' px lt_x) p)%I
        end
    | ArrayLty n lt' => λ k p,
        match k with
        | Owned m => array_node n (λ j, ltype_own_ogcp o c false iv lt' (Owned m) (pat_nth p j))
        (* Below a unique borrow (the root of a slice borrow), the fold equations, as for
           [AsSliceLty]. *)
        | Uniq κ ξi => λ r d g tid l,
            (⌜lty_feq (ArrayLty n lt')⌝ ∗ cpd_own κ ξi (slice_ty (lty_fold lt')) p
              (λ p', array_bnode n (λ j, ltype_obownb [] true false false false lt' 0 (pat_nth p' j)))
              r d g tid l ∗ utok o (ArrayLty n lt') p)%I
        end
    | ConcatLty lt1 lt2 px => λ k p,
        match k with
        | Owned m => concat_node px (lty_rshape lt1) (lty_rshape lt2)
            (ltype_own_ogcp o c true iv lt1 (Owned m) (pat_nth p 0))
            (ltype_own_ogcp o c true iv lt2 (Owned m) (pat_nth p 1))
        | Uniq κ ξi => λ r d g tid l,
            (⌜lty_feq (ConcatLty lt1 lt2 px)⌝ ∗ cpd_own κ ξi (lty_fold lt1) p
              (λ p', concat_bnode px (lty_rshape lt1) (lty_rshape lt2)
                (ltype_obownb [] true false true false lt1 0 (pat_nth p' 0))
                (ltype_obownb [] true false true false lt2 0 (pat_nth p' 1))) r d g tid l ∗
              utok o (ConcatLty lt1 lt2 px) p)%I
        end
    | AsSliceLty n ty lt' => λ k p,
        match k with
        | Owned m => asslice_node n
            (ltype_own_ogcp o c false iv lt' (Owned m) (pat_nth p 0))
        (* Below a unique borrow, the fold equations of the slice place ([lty_feq]) are
           recorded: the slice place is folded back for the lender ([lty_uok]), and the
           equations involve the hole of a context, which the generic accesses change only
           for one of the same folded type. *)
        | Uniq κ ξi => λ r d g tid l,
            (⌜lty_feq (AsSliceLty n ty lt')⌝ ∗ cpd_own κ ξi (array_ty n ty) p
              (λ p', asslice_bnode n
                (ltype_obownb [] true false false false lt' 0 (pat_nth p' 0))) r d g tid l ∗
              utok o (AsSliceLty n ty lt') p)%I
        end
    | AsArrayLty k ty w lt' => λ bk p,
        match bk with
        | Owned m => asarray_node k (lty_rshape lt') w
            (ltype_own_ogcp o c false iv lt' (Owned m) (pat_nth p 0))
        (* Below a unique borrow, the fold equations, as for [AsSliceLty]. *)
        | Uniq κ ξi => λ r d g tid l,
            (⌜lty_feq (AsArrayLty k ty w lt')⌝ ∗ cpd_own κ ξi (slice_ty ty) p
              (λ p', asarray_bnode k (lty_rshape lt') w
                (ltype_obownb [] true false false false lt' 0 (pat_nth p' 0))) r d g tid l ∗
              utok o (AsArrayLty k ty w lt') p)%I
        end
    (* An opened subplace (transparent for the flag of a fat position): in [Owned] mode
       inside the body of a unique borrow, in [Uniq] mode the whole referent of a unique
       borrow, a compound place whose node is the opened node (at a fat position). *)
    | OpenedLty lt' ty κo κl => λ k,
        match k with
        | Owned m => if c then opened_cnode o κo κl (ltype_own_ogcp o c v iv lt' (Owned m))
            else opened_node o (ltype_own_ogcp o c v iv lt' (Owned m))
        | Uniq κ ξi => λ p r d g tid l,
            (cpd_own κ ξi ty p (opened_bnode true (ltype_obownb [] true false true false lt' 0)) r d g tid l ∗
              utok o (OpenedLty lt' ty κo κl) p)%I
        end
    (* An enum at any variant: the node of the variant of the refinement, whose payload has no
       opened nodes at its pattern; in [Uniq] mode, a compound place whose node is that of the
       byte-indexed interpretation. *)
    | SumAnyLty EL lts => λ k p,
        match k with
        | Owned m => sum_any_node EL (hmap (λ _ lt q r d g tid l,
            ⌜lty_otoks lt q = []⌝ ∗ ltype_own_ogcp o c false true lt (Owned m) q r d g tid l)%I lts) (pat_sum p)
        | Uniq κ ξi => λ r d g tid l,
            (cpd_own κ ξi (enum_ty EL (hmap (λ _ lt, lty_fold lt) lts)) p
              (λ p', sum_any_bnode EL (hmap (λ _ lt q r tπ d g tid l,
                ⌜lty_otoks lt q = []⌝ ∗ ltype_obownb [] true false false true lt 0 q r tπ d g tid l)%I lts)
                (pat_sum p')) r d g tid l ∗
              utok o (SumAnyLty EL lts) p)%I
        end
    (* A maybe-moved leaf, only in [Owned] mode: half of the token of its flag at some [b],
       and the leaf [OfTy ty] if [b], [Moved ty] otherwise ([ltype_own_maybe_moved]). *)
    | MaybeMoved φ ty => λ k p r d g tid l,
        match k with
        | Owned _ => ∃ b, dflag_tok φ (1/2) b ∗
            if b then (if v then gleaf_own c true k ty else leaf_own c k ty) p r d g tid l
            else moved_leaf iv ty r l
        | Uniq _ _ => False
        end%I
    end

  (** The byte-indexed interpretation in [Owned] mode ([typing/ltype_bytes.v]): the nodes of
      [cpd_own] are at it. Its bytes are at the backend [bk] ([bkfrz], [bkmt]): the fields of an
      unfolded union are at the backend of its storage ([union_cnode]); the pointees of
      pointers are at [[]] (another region), and so are the exclusive leaves
      ([UniqBlocked], [DropBlocked], [lty_excl]) and the leaves at a fat position
      ([v = true], never below a union field). The interpretation [ltype_own_ogcp] is at [[]]. *)
  with ltype_obownb (bk: bkend) (o c v iv: bool) {𝔄} (lt: lty 𝔄) {struct lt} :
      nat → lpat → prfn 𝔄 → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ :=
    match lt in lty 𝔄 return
      nat → lpat → prfn 𝔄 → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ with
    | OfTy ty => λ m p, bleaf ((if v then rleaf_bown c m ty else leaf_bownb bk c m ty) p)
    | UniqBlocked ty _ => λ m p, bleaf ((if v then rleaf_bown c m ty else leaf_bownb bk c m ty) p)
    | ShrBlocked lt' _ => λ m p,
        if lty_ofty lt' then bleaf ((if v then rleaf_bown c m (lty_fold lt') else leaf_bownb bk c m (lty_fold lt')) p)
        else if c then λ r tπ d g tid l,
          (⌜syn_sized 𝔄 ∨ (v && lty_ushapeb lt') = true⌝ ∗
            ltype_obownb bk o c false iv lt' m (pat_shr p) r tπ d g tid l)%I
        else shrblk_bnode (v && lty_ushapeb lt') (lty_fold lt') (ltype_obownb bk true false false iv lt' m) p
    | UniqLty lt' κ' => λ m p, if c
        then uniq_bnodeb bk m κ' (lty_fold lt') (oincl κ' (lty_pat (lty_core lt')) ∗ utok o lt' (lty_pat (lty_core lt')))
          (λ ξi r' tπ' d' g' tid l',
            ∃ p', uown_t lt' (ltype_obownb [] true false true false lt' 0)
              (ltype_own_ogcp true false false false lt' (Uniq κ' ξi)) κ' ξi p' r' tπ' d' g' tid l')%I
        else uniq_bnodeb bk m κ' (lty_fold lt') (oincl κ' (pat_uniq p) ∗ utok o lt' (pat_uniq p))
          (λ ξi r' tπ' d' g' tid l',
            uown_t lt' (ltype_obownb [] true false true false lt' 0)
              (ltype_own_ogcp true false false false lt' (Uniq κ' ξi)) κ' ξi (pat_uniq p) r' tπ' d' g' tid l')
    | OwnPtrLty n lt' => λ m p, own_bnodeb bk m n (ltype_obownb [] o c true false lt' (m + 1) (pat_own p))
    | GStructLty L u lts => λ m p,
        struct_bnodeb bk L u
          (hmap_lastb (λ _ b lt, ltype_obownb bk o c (v && (u && b)) iv lt m) true lts) (pat_struct p)
    | SumLty EL tyl i lt' => λ m p, sum_bnodeb bk EL tyl i (ltype_obownb bk o c false true lt' m (pat_sum p))
    | UnionLty UL tyl lts => λ m p,
        union_cnode UL bk
          (hmap (G:=λ 𝔅, option (ucfun 𝔅)) (λ _ ol, match ol with
             | Some lt => Some (λ bk', ltype_obownb bk' o c false false lt m) | None => None end) lts)
          (ults_vexcl lts) (pat_sum p)
    | ShrLty lt' κ' => λ m p r tπ d g tid l,
        (bleaf (leaf_bownb bk c m (shr_ty κ' (lty_fold lt')) p) r tπ d g tid l ∗
          ⌜prfn_vin (λ x: ~~ (at_thin_ptrₛ _), lty_vin lt' x.2) r⌝)%I
    | OfRes ty => λ m p, res_bleafb bk m ty
    | ResUniqLty lt' κ' => λ m p, res_bnodeb bk m κ' (lty_fold lt') (lty_ruleaf lt') (λ r' d' g' tid l',
        if c then (∃ p', lty_view lt' κ' 0 [] p' r' d' g' tid l')%I
        else lty_view lt' κ' 0 [] (pat_uniq p) r' d' g' tid l')
    | Moved ty => λ m p r tπ d g tid l, moved_bleafb bk iv ty r tπ l
    | DropBlocked ty α => λ m p r tπ d g tid l, drop_blocked_bleaf ty α r tπ l
    | SliceLty lt' => λ m p, slice_bnode (λ _, ltype_obownb bk true c false iv lt' m (pat_nth p 0))
    | SliceAtLty lt' px lt_x => λ m p,
        sliceat_bnode px (ltype_obownb bk true c false iv lt' m (pat_nth p 0))
          (ltype_obownb bk o c false iv lt_x m (pat_nth p 1))
    | ArrayLty n lt' => λ m p, array_bnode n (λ j, ltype_obownb bk o c false iv lt' m (pat_nth p j))
    | ConcatLty lt1 lt2 px => λ m p,
        concat_bnode px (lty_rshape lt1) (lty_rshape lt2) (ltype_obownb bk o c true iv lt1 m (pat_nth p 0))
          (ltype_obownb bk o c true iv lt2 m (pat_nth p 1))
    | AsSliceLty n ty lt' => λ m p, asslice_bnode n (ltype_obownb bk o c false iv lt' m (pat_nth p 0))
    | AsArrayLty k ty w lt' => λ m p,
        asarray_bnode k (lty_rshape lt') w (ltype_obownb bk o c false iv lt' m (pat_nth p 0))
    | OpenedLty lt' _ κo κl => λ m, if c then opened_cbnode o κo κl (ltype_obownb bk o c v iv lt' m)
        else opened_bnode o (ltype_obownb bk o c v iv lt' m)
    | SumAnyLty EL lts => λ m p, sum_any_bnodeb bk EL (hmap (λ _ lt q r tπ d g tid l,
        ⌜lty_otoks lt q = []⌝ ∗ ltype_obownb bk o c false true lt m q r tπ d g tid l)%I lts) (pat_sum p)
    | MaybeMoved φ ty => λ m p r tπ d g tid l, (∃ b, dflag_tok φ (1/2) b ∗
        if b then bleaf ((if v then rleaf_bown c m ty else leaf_bownb bk c m ty) p) r tπ d g tid l
        else moved_bleafb bk iv ty r tπ l)%I
    end.
  Notation ltype_obown := (ltype_obownb []).

  Definition ltype_own (k: bor_kind) {𝔄} (lt: lty 𝔄) (r: prfn 𝔄) (d g: nat)
      (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    ltype_own_ogcp false false false false lt k (lty_pat lt) r d g tid l.

  (** The core interpretation. *)
  Definition ltype_own_core (k: bor_kind) {𝔄} (lt: lty 𝔄) (r: prfn 𝔄) (d g: nat)
      (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    match k with
    | Owned _ => ltype_own_ogcp false true false false lt k (lty_pat lt) r d g tid l
    | Uniq _ _ => ∃ p, ltype_own_ogcp false false false false lt k p r d g tid l
    end.

  (** The interpretation at a fat position ([v = true], [ltype_own_ogcp]) or not. *)
  Definition ltype_vown (v: bool) (k: bor_kind) {𝔄} (lt: lty 𝔄) (r: prfn 𝔄) (d g: nat)
      (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    ltype_own_ogcp false false v false lt k (lty_pat lt) r d g tid l.

  (** ** The interpretation at a value

      A place type whose root is a pointer ([OwnPtrLty], [UniqLty], [ResUniqLty]) or a leaf
      ([OfTy], [OfRes], [ShrLty]), at a value [v] (not in memory): the [nval] of the
      root pointer, in [Owned 0] mode, with the value of the pointer, or the leaf at the
      value. The other place types have no interpretation at a value. The referent of a unique
      borrow at the root is in [Uniq] mode at [o = false] ([ltype_own]): it holds the outer
      tokens of its opened nodes ([utok]). *)
  Definition lty_vown {𝔄} (lt: lty 𝔄) : prfn 𝔄 → nat → nat → thread_id → val → iProp Σ :=
    match lt in lty 𝔄 return prfn 𝔄 → nat → nat → thread_id → val → iProp Σ with
    | OfTy ty => vleaf_own ty
    | UniqLty lt' κ' => uniq_rnval κ' (lty_fold lt') (oincl κ' (lty_pat lt'))
        (λ ξi r' d' g' tid l', ltype_own (Uniq κ' ξi) lt' r' d' g' tid l')
    | OwnPtrLty n lt' => λ r d g tid v,
        ((match r with inr (l', _, r') => ⌜v = MLitV (ptr_value l' (prfn_pmeta r'))⌝ | inl _ => False end) ∗
         own_nval 0 n (ltype_vown true (Owned 1) lt') r d g tid)%I
    | ShrLty lt' κ' => λ r d g tid v,
        (vleaf (shr_ty κ' (lty_fold lt')) r d g tid v ∗
          ⌜prfn_vin (λ x: ~~ (at_thin_ptrₛ _), lty_vin lt' x.2) r⌝)%I
    | OfRes ty => vres_leaf ty
    | ResUniqLty lt' κ' => λ r d g tid v,
        ((match r with inr (l', _, _) => ⌜v = MLitV (VPtr l')⌝ | inl _ => False end) ∗
         res_nval 0 κ' (lty_fold lt') (lty_ruleaf lt') (lty_view lt' κ' 0 [] (lty_pat lt')) r d g tid)%I
    | _ => λ _ _ _ _ _, False%I
    end.
End ltype_own.

Notation lty_excl lt := (slty_excl None lt).

Lemma concat_fmap_nil_fun {A B} (f: A → list B) (l: list A) : (∀ a, f a = []) → concat (f <$> l) = [].
Proof. intros H. induction l as [|a l IH]; [done|]. by rewrite fmap_cons /= H IH. Qed.

(** Proofs that places without exclusive bytes at any length (no blocked leaves) have none:
    [slty_excl_nil] for [slty_excl m lt = []], [xexcl_solve] for [lty_xexcl lt' = lty_xexcl lt]
    when both sides are empty or [lt'] is a split of the uniform [lt] ([hole_xok_solve] in
    [typing/pctx_acc.v] for [hole_xok]). *)
Ltac slty_excl_nil :=
  cbn [slty_excl]; simpl;
  repeat (rewrite concat_fmap_nil_fun; [|intros ?; try case_decide; done]);
  rewrite ?app_nil_r; try done.
Ltac xexcl_solve :=
  try (progress hnf; intros _);
  first [done | solve [slty_excl_nil] | solve [rewrite ?lty_xexcl_concat_slice; done] |
    solve [apply lty_xexcl_ext; intros [?|]; slty_excl_nil]].

(** The interpretation outside the bodies of unique borrows ([o = false]). *)
Notation ofty_owned_at := (ofty_owned_atb []).
Notation ofty_rel_b := (ofty_rel_bb []).
Notation shr_blocked_owned_b := (shr_blocked_owned_bb []).
Notation leaf_bown := (leaf_bownb []).
Notation res_bleaf := (res_bleafb []).
Notation moved_bleaf := (moved_bleafb []).
Notation ptr_bcell := (ptr_bcellb []).
Notation uniq_bnode := (uniq_bnodeb []).
Notation own_bnode := (own_bnodeb []).
Notation res_bnode := (res_bnodeb []).
Notation struct_bnode := (struct_bnodeb []).
Notation sum_bnode := (sum_bnodeb []).
Notation sum_any_bnode := (sum_any_bnodeb []).
Notation ltype_obown := (ltype_obownb []).
Notation ltype_own_gcp := (ltype_own_ogcp false).
Notation ltype_bown := (ltype_obown false).

(** The interpretation at a position that is not fat (every position but the pointee of the
    root owned pointer of a place rooted at an owned location). *)
Notation ltype_own_cp c := (ltype_own_gcp c false).

(** The case analysis of the contents of the shared-blocked node in the goal: an unblocked leaf
    (substituted), or a compound place, whose goal [tac Hn] closes ([Hn: lty_ofty lt = false]). *)
Ltac shrblk_ccase tac :=
  lazymatch goal with |- context [ShrBlocked ?lt _] =>
    let Hn := fresh "Hn" in let ty := fresh "ty" in
    destruct (lty_ofty_case lt) as [[ty ->]|Hn]; [|tac Hn] end.

(** In the proof mode: the case analysis of the contents of the shared-blocked node in the goal;
    if it is not an unblocked leaf, the hypothesis [H] (its interpretation) is unfolded. *)
Ltac shrblk_icase H :=
  lazymatch goal with |- context [ShrBlocked ?lt _] =>
    let Hn := fresh "Hn" in let ty := fresh "ty" in
    destruct (lty_ofty_case lt) as [[ty ->]|Hn];
    [|iEval ((try rewrite /ltype_own); (try rewrite /ltype_vown);
       cbn [ltype_own_ogcp ltype_obownb lty_view]; rewrite Hn /=) in H] end.

Notation "l ◁ₗ[ tid , k , d , g ] r @ lt" := (ltype_own k lt r d g tid l)
  (at level 70, format "l  ◁ₗ[ tid ,  k ,  d ,  g ]  r  @  lt") : bi_scope.

(** * Laws *)

(** ** Maybe-moved leaves

    The interpretation of a maybe-moved leaf is, for the value [b] of its flag, that of the
    leaf [OfTy ty] if [b], of [Moved ty] otherwise, with half of the token of the flag. *)
(** The arguments of an induction hypothesis that the interpretation of a leaf ignores (e.g.
    the flags [o] and [iv] of [OfTy]). *)
Ltac mm_fill := first [exact false | exact 0%nat | exact PatLeaf | exact 1%positive | idtac].

(** The case of a maybe-moved leaf in a proof of [A lt ⊢ B lt] by induction on [lt], whose
    interpretations are unfolded: the cases of the two leaves it may be. *)
Ltac mm_case IHo IHm :=
  let b := fresh "b" in
  iIntros "(%b & T & H)"; iExists b; iFrame "T";
  destruct b; [unshelve (by iApply (IHo with "H")); mm_fill
              |unshelve (by iApply (IHm with "H")); mm_fill].



Section maybe_moved.
  Context `{!typeG Σ}.

  Lemma ltype_own_maybe_moved {iv: bool} o c v {𝔄} φ (ty: type 𝔄) m p r d g tid l :
    ltype_own_ogcp o c v iv (MaybeMoved φ ty) (Owned m) p r d g tid l ⊣⊢
      ∃ b, dflag_tok φ (1/2) b ∗
        ltype_own_ogcp o c v iv (if b then OfTy ty else Moved ty) (Owned m) p r d g tid l.
  Proof.
    cbn [ltype_own_ogcp]. iSplit; iIntros "(%b & T & H)"; iExists b; iFrame "T"; by destruct b.
  Qed.

  Lemma ltype_obown_maybe_moved {iv: bool} o c v {𝔄} φ (ty: type 𝔄) m p r tπ d g tid l :
    ltype_obown o c v iv (MaybeMoved φ ty) m p r tπ d g tid l ⊣⊢
      ∃ b, dflag_tok φ (1/2) b ∗
        ltype_obown o c v iv (if b then OfTy ty else Moved ty) m p r tπ d g tid l.
  Proof.
    cbn [ltype_obownb]. iSplit; iIntros "(%b & T & H)"; iExists b; iFrame "T"; by destruct b.
  Qed.

End maybe_moved.

(** The case of a maybe-moved leaf in a proof of [P lt -∗ Q] by induction on [lt], with the
    interpretation of the leaf in the hypothesis [H] (the token of the flag is dropped): the
    cases of the two leaves it may be. *)
Ltac mm_ihcase IHo IHm :=
  let b := fresh "b" in
  rewrite ?ltype_obown_maybe_moved ?ltype_own_maybe_moved;
  iDestruct "H" as (b) "[_ H]";
  destruct b; [unshelve (iApply (IHo with "H")); mm_fill; try done
              |unshelve (iApply (IHm with "H")); mm_fill; try done].

(** * Lemmas of the byte-indexed interpretation of place types in [Owned] mode

[design_docs/byte-prophecies.md] §5.3, §10.2–§10.5, [design_docs/btree-removal.md]:
[ltype_obown o c v lt m p r tπ d g tid l] (defined in [typing/ltype.v], mutually with
[ltype_own_ogcp]: the nodes of compound places in [Uniq] mode are at it, at [o = true]) is the
interpretation [ltype_own_ogcp o c v iv lt (Owned m) p r d g tid l] with the _byte state_
[tπ : proph btree] of the region of the place: the fancy bytes at [l] up to the next pointer,
and the marks of its reserved leaves:
- a leaf ([bleaf]): the byte state of the leaf, without marks; a leaf
  with contents, a resolved leaf, a moved-out leaf: its exact bytes (constant); a blocked leaf
  (its contents come back when its lifetime ends): any byte state, with the observation that
  it is related to the denotation of its refinement ([pbrel]), and with an inheritance that
  gives back exact bytes and the joint equalizer of the value and the bytes ([ofty_gho_b]); a
  shared-blocked leaf: its frozen bytes, which its inheritance gives back;
- the node of a box ([OwnPtrLty]) and of a unique borrow ([UniqLty], [ResUniqLty]): the bytes
  of the pointer ([ptr_bcell]; the pointee is in another region);
- a struct: its fields at their offsets, over its padding ([struct_tree]); an enum or a union
  unfolded at a variant: the rest before, the payload, the rest after ([bt_mid]); a slice: the
  concatenation of its elements ([elems_tree], [bt_app]).

[ltype_own_bown] is the equivalence [ltype_own_ogcp … ⊣⊢ ∃ tπ, ltype_obown … tπ]: the blocked
and shared-blocked leaves of [ltype_own_ogcp] are defined as [∃ bπ, …_b … bπ]. *)


Section ltype_bytes.
  Context `{!typeG Σ}.
  Implicit Types (tπ: proph btree) (fbs: list fbyte).

  (** ** Leaves *)

  Lemma ofty_owned_ex {𝔄} m (ty: type 𝔄) x d g tid l :
    ofty_owned m ty x d g tid l ⊣⊢ ∃ fbs, ofty_owned_at m ty x fbs d g tid l.
  Proof.
    rewrite /ofty_owned /ofty_owned_atb /cbytes bytes_own_frz. iSplit.
    - iIntros "[[%fbs B] G]". iExists fbs. iFrame.
    - iIntros "(%fbs & B & G)". iFrame.
  Qed.
  Lemma rofty_owned_ex {𝔄} m (ty: type 𝔄) x d g tid l :
    rofty_owned m ty x d g tid l ⊣⊢ ∃ fbs, rofty_owned_at m ty x fbs d g tid l.
  Proof.
    rewrite /rofty_owned /rofty_owned_at /rbytes vbytes_own_frz. iSplit.
    - iIntros "[[%fbs B] G]". iExists fbs. iFrame.
    - iIntros "(%fbs & B & G)". iFrame.
  Qed.

  Lemma ofty_rel_bown {𝔄} m (ty: type 𝔄) lr d g tid l :
    (∃ x, place_rfn_rel lr x ∗ ofty_owned m ty x d g tid l) ⊣⊢
    ∃ bπ, ofty_rel_b m ty lr bπ d g tid l.
  Proof.
    setoid_rewrite ofty_owned_ex. iSplit.
    - iIntros "(%x & Rel & %fbs & B)". iExists (λ _, fbs), x, fbs. by iFrame.
    - iIntros "(%bπ & %x & %fbs & Rel & _ & B)". iExists x. iFrame.
  Qed.
  Lemma rofty_rel_bown {𝔄} m (ty: type 𝔄) lr d g tid l :
    rofty_rel m ty lr d g tid l ⊣⊢ ∃ bπ, rofty_rel_b m ty lr bπ d g tid l.
  Proof.
    rewrite /rofty_rel /rofty_rel_b. setoid_rewrite rofty_owned_ex. iSplit.
    - iIntros "(%x & Rel & % & %fbs & B)". iExists (λ _, fbs), x, fbs. by iFrame.
    - iIntros "(%bπ & %x & %fbs & Rel & % & _ & B)". iExists x. by iFrame.
  Qed.

  Lemma rofty_rel_b_obs {𝔄} m (ty: type 𝔄) x bπ d g tid l :
    rofty_rel_b m ty (PlaceIn x) bπ d g tid l -∗ ⟨π, pbrel (vπ x π) (bπ π)⟩.
  Proof.
    iIntros "(%x' & %fbs & -> & _ & %Hb & B & _)". iDestruct (vbytes_frz_pbrel with "B") as %Hp.
    iApply proph_obs_true=> π. by rewrite Hb.
  Qed.
  Lemma uniq_blocked_owned_b_obs {𝔄} m (ty: type 𝔄) α lr bπ tid l :
    uniq_blocked_owned_b m ty α lr bπ tid l -∗ ⟨π, pbrel (place_rfn_den lr π) (bπ π)⟩.
  Proof. by iIntros "[$ _]". Qed.
  Lemma uniq_blocked_fat_owned_b_obs {𝔄} m (ty: type 𝔄) α lr bπ tid l :
    uniq_blocked_fat_owned_b m ty α lr bπ tid l -∗ ⟨π, pbrel (place_rfn_den lr π) (bπ π)⟩.
  Proof. by iIntros "[$ _]". Qed.
  Lemma rshr_blocked_owned_b_obs {𝔄} m (ty: type 𝔄) α x bπ d g tid l :
    rshr_blocked_owned_b m ty α (PlaceIn x) bπ d g tid l -∗ ⟨π, pbrel (vπ x π) (bπ π)⟩.
  Proof.
    iIntros "(%x' & %fbs & -> & _ & %Hb & [_ Hp] & _)". iApply (proph_obs_impl with "Hp")=> π. by rewrite Hb.
  Qed.

  Lemma leaf_owned_s_bown {𝔄} c m (ty: type 𝔄) p r d g tid l :
    leaf_owned_s c m ty p r d g tid l ⊣⊢ ∃ bπ, leaf_bown c m ty p r bπ d g tid l.
  Proof.
    destruct r as [lr|]; [|iSplit; [done|by iIntros "[% []]"]].
    rewrite /leaf_owned_s /leaf_bownb /leaf_owned.
    destruct p; try apply ofty_rel_bown; destruct c;
      first [apply ofty_rel_bown|done|by rewrite /uniq_blocked_owned bi.sep_exist_r].
  Qed.
  Lemma rleaf_owned_s_bown {𝔄} c m (ty: type 𝔄) p r d g tid l :
    rleaf_owned_s c m ty p r d g tid l ⊣⊢ ∃ bπ, rleaf_bown c m ty p r bπ d g tid l.
  Proof.
    destruct r as [lr|]; [|iSplit; [done|by iIntros "[% []]"]].
    rewrite /rleaf_owned_s /rleaf_bown.
    destruct p; try apply rofty_rel_bown; destruct c;
      first [apply rofty_rel_bown|done|by rewrite /uniq_blocked_fat_owned bi.sep_exist_r].
  Qed.

  Lemma bleaf_ex {𝔄} (F: prfn 𝔄 → proph (list fbyte) → nat → nat → thread_id → thin_ptr → iProp Σ)
      r d g tid l :
    (∃ bπ, F r bπ d g tid l) ⊣⊢ ∃ tπ, bleaf F r tπ d g tid l.
  Proof.
    rewrite /bleaf. iSplit.
    - iIntros "[%bπ H]". iExists (λ π, bt_leaf (bπ π)), bπ. by iFrame.
    - iIntros "(%tπ & %bπ & _ & H)". by iExists bπ.
  Qed.

  Lemma res_leaf_bown {𝔄} m (ty: type 𝔄) r d g tid l :
    res_leaf m ty r d g tid l ⊣⊢ ∃ tπ, res_bleaf m ty r tπ d g tid l.
  Proof.
    destruct r as [lr|]; [|iSplit; [done|by iIntros "[% []]"]].
    rewrite /res_leaf /res_bleafb /cbytes. setoid_rewrite bytes_own_frz. iSplit.
    - iIntros "(%x & Rel & [%fbs B] & G)". iExists (λ _, bt_leaf fbs), x, fbs. by iFrame.
    - iIntros "(%tπ & %x & %fbs & Rel & _ & B & G)". iExists x. by iFrame.
  Qed.
  Lemma moved_leaf_bown {𝔄} false (ty: type 𝔄) r l :
    moved_leaf false ty r l ⊣⊢ ∃ tπ, moved_bleaf false ty r tπ l.
  Proof.
    destruct r as [lr|]; [|iSplit; [done|by iIntros "[% []]"]].
    rewrite /moved_leaf /moved_bleafb /moved_cell. iSplit.
    - iIntros "((%bs & B & %Hl & %Hrd) & H1 & H2 & %Hw)". destruct Hw as [fbs Hw].
      iExists (λ _, bt_leaf fbs), bs, fbs. by iFrame.
    - iIntros "(%tπ & %bs & %fbs & _ & %Hw & [B %Hl] & $ & $ & %Hrd)". iFrame. iPureIntro. eauto.
  Qed.

  Lemma drop_blocked_leaf_bown {𝔄} (ty: type 𝔄) α r l :
    drop_blocked_leaf ty α r l ⊣⊢ ∃ tπ, drop_blocked_bleaf ty α r tπ l.
  Proof.
    destruct r as [lr|]; [|iSplit; [done|by iIntros "[% []]"]].
    rewrite /drop_blocked_leaf /drop_blocked_bleaf. iSplit.
    - iIntros "(B & H1 & H2 & %Hw)". destruct Hw as [fbs Hw].
      iExists (λ _, bt_leaf fbs), fbs. by iFrame.
    - iIntros "(%tπ & %fbs & _ & %Hw & B & $ & $)". iFrame. iPureIntro. eauto.
  Qed.

  Lemma ptr_vcell_bown l l' pm : ptr_vcell l l' pm ⊣⊢ ∃ tπ, ptr_bcell l l' pm tπ.
  Proof.
    rewrite /ptr_vcell /ptr_bcellb /ptr_vcell_at. iSplit.
    - iIntros "(%bs & H)". iExists (λ π, bt_leaf (inr <$> bs)), bs. by iFrame.
    - iIntros "(%tπ & %bs & _ & H)". by iExists bs.
  Qed.

  Lemma opened_node_bown {𝔄} o child bchild (p: lpat) (r: prfn 𝔄) d g tid l :
    (∀ p', child p' r d g tid l ⊣⊢ ∃ tπ, bchild p' r tπ d g tid l) →
    opened_node o child p r d g tid l ⊣⊢ ∃ tπ, opened_bnode o bchild p r tπ d g tid l.
  Proof.
    intros Hc. destruct p; rewrite /opened_node /opened_bnode;
      try (iSplit; [done|by iIntros "[% []]"]).
    rewrite Hc. iSplit.
    - iIntros "[$ [%tπ H]]". by iExists tπ.
    - iIntros "(%tπ & $ & H)". by iExists tπ.
  Qed.

  Lemma uniq_node_bown {𝔅} m κ' (ty: type 𝔅) T child r d g tid l :
    uniq_node m κ' ty T child r d g tid l ⊣⊢ ∃ tπ, uniq_bnode m κ' ty T child r tπ d g tid l.
  Proof.
    destruct r as [|[[l' r'] ξi]]; [iSplit; [done|by iIntros "[% []]"]|].
    rewrite /uniq_node /uniq_bnodeb. iSplit.
    - iIntros "(C & %tπ' & H)". rewrite ptr_vcell_bown.
      iDestruct "C" as (tπ) "C". iExists tπ, tπ'. iFrame.
    - iIntros "(%tπ & %tπ' & C & H)". iSplitL "C"; [|iExists tπ'; by iFrame].
      rewrite ptr_vcell_bown. by iExists tπ.
  Qed.
  Lemma own_node_bown {𝔅} m n (child: prfn 𝔅 → _) r d g tid l :
    own_node m n child r d g tid l ⊣⊢ ∃ tπ, own_bnode m n child r tπ d g tid l.
  Proof.
    destruct r as [|[[l' bs] r']]; [iSplit; [done|by iIntros "[% []]"]|].
    rewrite /own_node /own_bnodeb. iSplit.
    - iIntros "(C & $ & $ & $ & $ & [%tπ' H])". rewrite ptr_vcell_bown.
      iDestruct "C" as (tπ) "C". iExists tπ, tπ'. iFrame.
    - iIntros "(%tπ & %tπ' & C & $ & $ & $ & $ & H)". iSplitL "C"; [|by iExists tπ'].
      rewrite ptr_vcell_bown. by iExists tπ.
  Qed.
  Lemma res_node_bown {𝔅} m κ' (ty: type 𝔅) k child r d g tid l :
    res_node m κ' ty k child r d g tid l ⊣⊢ ∃ tπ, res_bnode m κ' ty k child r tπ d g tid l.
  Proof.
    destruct r as [|[[l' r'] ξi]]; [iSplit; [done|by iIntros "[% []]"]|].
    rewrite /res_node /res_bnodeb ptr_vcell_bown. iSplit.
    - iIntros "[[%tπ C] H]". iExists tπ. iFrame.
    - iIntros "(%tπ & C & H)". by iFrame.
  Qed.

  (** ** Structs: the fields over the padding *)

  Lemma pad_own_ex l fs sz : pad_own l fs sz ⊣⊢ ∃ bs, pad_own_at l fs sz bs.
  Proof. done. Qed.

  Lemma struct_vpad_ex L u 𝔄l pm l : struct_vpad L u 𝔄l pm l ⊣⊢ ∃ bs, struct_vpad_at L u 𝔄l pm l bs.
  Proof.
    rewrite /struct_vpad /struct_vpad_at /struct_pad. destruct u; rewrite pad_own_ex;
      (iSplit; [iIntros "[[%bs P] A]"; iExists bs; iFrame|iIntros "(%bs & P & A)"; iFrame]).
  Qed.

  Lemma fields_node_bown {𝔅l}
      (f: ∀ 𝔅, bool → lty 𝔅 → lpat → prfn 𝔅 → nat → nat → thread_id → thin_ptr → iProp Σ)
      (bf: ∀ 𝔅, bool → lty 𝔅 → lpat → prfn 𝔅 → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ)
      b (lts: hlist lty 𝔅l) offsets ps rs d g tid l :
    HForall (λ 𝔅 lt, ∀ b p r tid' l', f 𝔅 b lt p r d g tid' l' ⊣⊢ ∃ bπ, bf 𝔅 b lt p r bπ d g tid' l') lts →
    fields_node offsets (hmap_lastb f b lts) ps rs d g tid l ⊣⊢
      ∃ bπs, fields_bnode offsets (hmap_lastb bf b lts) ps rs bπs d g tid l.
  Proof.
    induction 1 as [|𝔅 𝔅l lt lts Hlt _ IH] in offsets, ps, rs |- *.
    { iSplit; [iIntros "_"; by iExists []|by iIntros]. }
    destruct offsets as [|o offsets]; cbn [fields_node fields_bnode hmap_lastb].
    { iSplit; [done|]. iIntros "(%bπs & H)". by destruct bπs. }
    rewrite Hlt IH. iSplit.
    - iIntros "[[%bπ A] [%bπs B]]". iExists (bπ :: bπs). iFrame.
    - iIntros "(%bπs & H)". destruct bπs as [|bπ bπs]; [done|].
      iDestruct "H" as "[A B]". iSplitL "A"; [by iExists bπ|by iExists bπs].
  Qed.

  Lemma struct_node_bown {𝔅l} L u
      (f: ∀ 𝔅, bool → lty 𝔅 → lpat → prfn 𝔅 → nat → nat → thread_id → thin_ptr → iProp Σ)
      (bf: ∀ 𝔅, bool → lty 𝔅 → lpat → prfn 𝔅 → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ)
      b (lts: hlist lty 𝔅l) ps r d g tid l :
    HForall (λ 𝔅 lt, ∀ b p r tid' l', f 𝔅 b lt p r d g tid' l' ⊣⊢ ∃ bπ, bf 𝔅 b lt p r bπ d g tid' l') lts →
    struct_node L u (hmap_lastb f b lts) ps r d g tid l ⊣⊢
      ∃ bπ, struct_bnode L u (hmap_lastb bf b lts) ps r bπ d g tid l.
  Proof.
    intros Hall. destruct r as [|rs]; [iSplit; [done|by iIntros "[% []]"]|].
    rewrite /struct_node /struct_bnodeb (fields_node_bown f bf) // struct_vpad_ex. iSplit.
    - iIntros "[[%bπs F] [%bs P]]".
      iExists (struct_tree (struct_goffsets L u 𝔅l (prfn_pmeta (inr rs))) bπs bs), bπs, bs. by iFrame.
    - iIntros "(%bπ & %bπs & %bs & _ & F & P)". iSplitL "F"; [by iExists bπs|by iExists bs].
  Qed.

  Lemma sum_node_bown EL {𝔅l} (tyl: typel 𝔅l) i child bchild r d g tid l :
    (∀ r' tid' l', child r' d g tid' l' ⊣⊢ ∃ bπ, bchild r' bπ d g tid' l') →
    sum_node EL tyl i child r d g tid l ⊣⊢ ∃ bπ, sum_bnode EL tyl i bchild r bπ d g tid l.
  Proof.
    intros Hc. destruct r as [|s]; [iSplit; [done|by iIntros "[% []]"]|].
    rewrite /sum_node /sum_bnodeb. destruct (psum_proj i s) as [r'|];
      [|iSplit; [done|by iIntros "[% []]"]].
    rewrite Hc /enum_rest. iSplit.
    - iIntros "[(%b1 & %b2 & R) [%bπ' C]]".
      iExists (λ π, bt_mid (inr <$> b1) (bπ' π) (inr <$> b2)), b1, b2, bπ'. by iFrame.
    - iIntros "(%bπ & %b1 & %b2 & %bπ' & _ & R & C)". iSplitL "R"; [by iExists b1, b2|by iExists bπ'].
  Qed.
  Lemma sum_any_node_pinj EL {𝔅l}
      (cs: hlist (λ 𝔅, lpat → prfn 𝔅 → nat → nat → thread_id → thin_ptr → iProp Σ) 𝔅l) p j (r': prfn (𝔅l !!ₗ j)) d g tid l :
    sum_any_node EL cs p (prfn_sum (EL:=EL) j r') d g tid l ⊣⊢
      enum_rest EL 𝔅l j l ∗ (cs +!! j) (pat_nth p j) r' d g tid (l +ₗ enum_offset EL 𝔅l j).
  Proof. by rewrite /sum_any_node /prfn_sum to_xsum_pinj. Qed.

  Lemma sum_any_bnode_pinj {bk} EL {𝔅l}
      (cs: hlist (λ 𝔅, lpat → prfn 𝔅 → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ) 𝔅l) p j (r': prfn (𝔅l !!ₗ j)) tπ d g tid l :
    sum_any_bnodeb bk EL cs p (prfn_sum (EL:=EL) j r') tπ d g tid l ⊣⊢
      ∃ b1 b2 tπ', ⌜∀ π, tπ π = bt_mid (inr <$> b1) (tπ' π) (inr <$> b2)⌝ ∗
        enum_rest_atb bk EL 𝔅l j l b1 b2 ∗ (cs +!! j) (pat_nth p j) r' tπ' d g tid (l +ₗ enum_offset EL 𝔅l j).
  Proof. by rewrite /sum_any_bnodeb /prfn_sum to_xsum_pinj. Qed.

  Lemma sum_any_node_bown EL {𝔅l}
      (cs: hlist (λ 𝔅, lpat → prfn 𝔅 → nat → nat → thread_id → thin_ptr → iProp Σ) 𝔅l)
      (bcs: hlist (λ 𝔅, lpat → prfn 𝔅 → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ) 𝔅l)
      p r d g tid l :
    (∀ j p' r' tid' l', (cs +!! j) p' r' d g tid' l' ⊣⊢ ∃ bπ, (bcs +!! j) p' r' bπ d g tid' l') →
    sum_any_node EL (𝔅l:=𝔅l) cs p r d g tid l ⊣⊢ ∃ bπ, sum_any_bnode EL bcs p r bπ d g tid l.
  Proof.
    intros Hc. destruct r as [|s]; [iSplit; [done|by iIntros "[% []]"]|].
    destruct (psum_pinj_surj s) as (j & r' & ->).
    rewrite (sum_any_node_pinj _ _ _ j) Hc /enum_rest. setoid_rewrite (sum_any_bnode_pinj _ _ _ j). iSplit.
    - iIntros "[(%b1 & %b2 & R) [%bπ' C]]".
      iExists (λ π, bt_mid (inr <$> b1) (bπ' π) (inr <$> b2)), b1, b2, bπ'. by iFrame.
    - iIntros "(%bπ & %b1 & %b2 & %bπ' & _ & R & C)". iSplitL "R"; [by iExists b1, b2|by iExists bπ'].
  Qed.

  Lemma big_sepL_bown {A} (P: nat → A → iProp Σ) (Q: nat → A → proph btree → iProp Σ)
      (xs: list A) :
    (∀ j x, P j x ⊣⊢ ∃ bπ, Q j x bπ) →
    ([∗ list] j ↦ x ∈ xs, P j x) ⊣⊢ ∃ bπs, [∗ list] j ↦ x; bπ ∈ xs; bπs, Q j x bπ.
  Proof.
    induction xs as [|x xs IH] in P, Q |- *; intros HP; simpl.
    { iSplit; [iIntros "_"; by iExists []|]. iIntros "(%bπs & H)".
      by iDestruct (big_sepL2_nil_inv_l with "H") as %->. }
    rewrite HP (IH (λ j, P (S j)) (λ j, Q (S j))); [|intros; apply HP].
    iSplit.
    - iIntros "[[%bπ A] [%bπs B]]". iExists (bπ :: bπs). rewrite big_sepL2_cons. iFrame.
    - iIntros "(%bπs0 & H)". iDestruct (big_sepL2_cons_inv_l with "H") as (bπ bπs ->) "[A B]".
      iSplitL "A"; [by iExists bπ|by iExists bπs].
  Qed.

  Lemma elems_node_bown {𝔅} (child: nat → prfn 𝔅 → nat → nat → thread_id → thin_ptr → iProp Σ)
      bchild es d g tid l :
    (∀ j e tid' l', child j e d g tid' l' ⊣⊢ ∃ bπ, bchild j e bπ d g tid' l') →
    elems_node child es d g tid l ⊣⊢ ∃ bπs, elems_bnode bchild es bπs d g tid l.
  Proof. intros Hc. by apply big_sepL_bown. Qed.

  Lemma slice_node_bown {𝔅} (child: nat → prfn 𝔅 → nat → nat → thread_id → thin_ptr → iProp Σ)
      bchild r d g tid l :
    (∀ j e tid' l', child j e d g tid' l' ⊣⊢ ∃ bπ, bchild j e bπ d g tid' l') →
    slice_node child r d g tid l ⊣⊢ ∃ bπ, slice_bnode bchild r bπ d g tid l.
  Proof.
    intros Hc. destruct r as [|es]; [iSplit; [done|by iIntros "[% []]"]|].
    rewrite /slice_node /slice_bnode (elems_node_bown child bchild) //. iSplit.
    - iIntros "[%bπs E]". iExists (elems_tree bπs), bπs. by iFrame.
    - iIntros "(%bπ & %bπs & _ & E)". by iExists bπs.
  Qed.
  (** A big separating conjunction with an exceptional element [k]: the resources [R] split off
      that element. *)
  Lemma big_sepL2_at_sep {A B} (k: nat) (Φ Ψ Ψ': nat → A → B → iProp Σ) (R: iProp Σ)
      (xs: list A) (ys: list B) :
    k < length xs → (∀ x y, Ψ k x y ⊣⊢ Ψ' k x y ∗ R) →
    ([∗ list] j ↦ x; y ∈ xs; ys, if decide (j = k) then Ψ j x y else Φ j x y) ⊣⊢
    ([∗ list] j ↦ x; y ∈ xs; ys, if decide (j = k) then Ψ' j x y else Φ j x y) ∗ R.
  Proof.
    revert k ys Φ Ψ Ψ'. induction xs as [|x xs IH]; intros k ys Φ Ψ Ψ' Hk HΨ; [simpl in Hk; lia|].
    destruct ys as [|y ys].
    { simpl. iSplit; [by iIntros "[]"|by iIntros "[[] _]"]. }
    rewrite !big_sepL2_cons. destruct k as [|k].
    - destruct (decide (0 = 0)) as [_|]; [|done]. rewrite HΨ.
      have HE : ∀ Θ: nat → A → B → iProp Σ,
          ([∗ list] j ↦ x0; y0 ∈ xs; ys, if decide (S j = 0) then Θ (S j) x0 y0 else Φ (S j) x0 y0) ⊣⊢
          [∗ list] j ↦ x0; y0 ∈ xs; ys, Φ (S j) x0 y0.
      { intros Θ. apply big_sepL2_proper=> j ?? _ _. destruct (decide (S j = 0)); [lia|done]. }
      rewrite !(HE Ψ). iSplit; [iIntros "[[$ $] $]"|iIntros "[[$ $] $]"].
    - destruct (decide (0 = S k)) as [|_]; [done|].
      have HE : ∀ Θ: nat → A → B → iProp Σ,
          ([∗ list] j ↦ x0; y0 ∈ xs; ys, if decide (S j = S k) then Θ (S j) x0 y0 else Φ (S j) x0 y0) ⊣⊢
          [∗ list] j ↦ x0; y0 ∈ xs; ys, if decide (j = k) then Θ (S j) x0 y0 else Φ (S j) x0 y0.
      { intros Θ. apply big_sepL2_proper=> j ?? _ _.
        destruct (decide (S j = S k)), (decide (j = k)); done || lia. }
      rewrite (HE Ψ) (HE Ψ') (IH k ys (λ j, Φ (S j)) (λ j, Ψ (S j)) (λ j, Ψ' (S j))); [|simpl in Hk; lia|done].
      iSplit; [iIntros "[$ [$ $]]"|iIntros "[[$ $] $]"].
  Qed.

  Lemma elems_bnode_at_sep {𝔅} k
      (c cx cx': prfn 𝔅 → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ)
      (R: iProp Σ) es tπs d g tid l :
    k < length es → (∀ e tπ l', cx e tπ d g tid l' ⊣⊢ cx' e tπ d g tid l' ∗ R) →
    elems_bnode (λ j, if decide (j = k) then cx else c) es tπs d g tid l ⊣⊢
    elems_bnode (λ j, if decide (j = k) then cx' else c) es tπs d g tid l ∗ R.
  Proof.
    intros Hk Hc. rewrite /elems_bnode.
    have HE : ∀ c0: prfn 𝔅 → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ,
        ([∗ list] j ↦ e; tπ ∈ es; tπs,
          (if decide (j = k) then c0 else c) e tπ d g tid (l +ₗ (j * syn_bsize 𝔅)%nat)) ⊣⊢
        [∗ list] j ↦ e; tπ ∈ es; tπs, if decide (j = k) then c0 e tπ d g tid (l +ₗ (j * syn_bsize 𝔅)%nat)
          else c e tπ d g tid (l +ₗ (j * syn_bsize 𝔅)%nat).
    { intros c0. apply big_sepL2_proper=> j ?? _ _. by destruct (decide _). }
    rewrite (HE cx) (HE cx').
    apply (big_sepL2_at_sep k (λ j e tπ, c e tπ d g tid (l +ₗ (j * syn_bsize 𝔅)%nat))
      (λ j e tπ, cx e tπ d g tid (l +ₗ (j * syn_bsize 𝔅)%nat))
      (λ j e tπ, cx' e tπ d g tid (l +ₗ (j * syn_bsize 𝔅)%nat))); [done|]. intros. apply Hc.
  Qed.

  (** The resources [R] of the focused element of a slice place. *)
  Lemma sliceat_bnode_sep {𝔅} px
      (c cx cx': prfn 𝔅 → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ)
      (R: iProp Σ) r tπ d g tid l :
    (∀ e tπ l', cx e tπ d g tid l' ⊣⊢ cx' e tπ d g tid l' ∗ R) →
    sliceat_bnode px c cx r tπ d g tid l ⊣⊢ sliceat_bnode px c cx' r tπ d g tid l ∗ R.
  Proof.
    intros Hc. destruct r as [|es]; [by rewrite /= left_absorb|]. rewrite /sliceat_bnode. iSplit.
    - iIntros "([%Hok %Hk] & %tπs & %Ht & E)".
      rewrite (elems_bnode_at_sep (px_len px 0) c cx cx' R es tπs) //.
      iDestruct "E" as "[E $]". iSplit; [done|]. iExists tπs. by iFrame.
    - iIntros "[([%Hok %Hk] & %tπs & %Ht & E) R]". iSplit; [done|]. iExists tπs. iSplit; [done|].
      rewrite (elems_bnode_at_sep (px_len px 0) c cx cx' R es tπs) //. iFrame.
  Qed.

  Lemma sliceat_node_bown {𝔅} px (c cx: prfn 𝔅 → nat → nat → thread_id → thin_ptr → iProp Σ)
      bc bcx r d g tid l :
    (∀ e tid' l', c e d g tid' l' ⊣⊢ ∃ bπ, bc e bπ d g tid' l') →
    (∀ e tid' l', cx e d g tid' l' ⊣⊢ ∃ bπ, bcx e bπ d g tid' l') →
    sliceat_node px c cx r d g tid l ⊣⊢ ∃ bπ, sliceat_bnode px bc bcx r bπ d g tid l.
  Proof.
    intros Hc Hcx. destruct r as [|es]; [iSplit; [done|by iIntros "[% []]"]|].
    rewrite /sliceat_node /sliceat_bnode
      (elems_node_bown _ (λ j, if decide (j = px_len px 0) then bcx else bc)); last first.
    { intros j e tid' l'. destruct (decide _); [apply Hcx|apply Hc]. }
    iSplit.
    - iIntros "[% [%bπs E]]". iExists (elems_tree bπs). iSplit; [done|]. iExists bπs. by iFrame.
    - iIntros "(%bπ & % & %bπs & _ & E)". iSplit; [done|]. by iExists bπs.
  Qed.
  Lemma array_node_bown {𝔅} n (child: nat → prfn 𝔅 → nat → nat → thread_id → thin_ptr → iProp Σ)
      bchild r d g tid l :
    (∀ j e tid' l', child j e d g tid' l' ⊣⊢ ∃ bπ, bchild j e bπ d g tid' l') →
    array_node n child r d g tid l ⊣⊢ ∃ bπ, array_bnode n bchild r bπ d g tid l.
  Proof.
    intros Hc. destruct r as [|es]; [iSplit; [done|by iIntros "[% []]"]|].
    rewrite /array_node /array_bnode (elems_node_bown child bchild) //. iSplit.
    - iIntros "[% [%bπs E]]". iExists (elems_tree bπs). iSplit; [done|]. iExists bπs. by iFrame.
    - iIntros "(%bπ & % & %bπs & _ & E)". iSplit; [done|]. by iExists bπs.
  Qed.
  Lemma concat_node_bown {𝔅} px sl sr (cl cr: prfn (sliceₛ 𝔅) → nat → nat → thread_id → thin_ptr → iProp Σ)
      bcl bcr r d g tid l :
    (∀ r' tid' l', cl r' d g tid' l' ⊣⊢ ∃ bπ, bcl r' bπ d g tid' l') →
    (∀ r' tid' l', cr r' d g tid' l' ⊣⊢ ∃ bπ, bcr r' bπ d g tid' l') →
    concat_node px sl sr cl cr r d g tid l ⊣⊢ ∃ bπ, concat_bnode px sl sr bcl bcr r bπ d g tid l.
  Proof.
    intros Hl Hr. destruct r as [|es]; [iSplit; [done|by iIntros "[% []]"]|].
    rewrite /concat_node /concat_bnode Hl Hr. iSplit.
    - iIntros "(% & [%bπ1 A] & [%bπ2 B])". iExists (λ π, bt_app (bπ1 π) (bπ2 π)). iSplit; [done|].
      iExists bπ1, bπ2. by iFrame.
    - iIntros "(%bπ & % & %bπ1 & %bπ2 & _ & A & B)". iSplit; [done|].
      iSplitL "A"; [by iExists bπ1|by iExists bπ2].
  Qed.
  Lemma asslice_node_bown {𝔅} n (child: prfn (sliceₛ 𝔅) → nat → nat → thread_id → thin_ptr → iProp Σ)
      bchild r d g tid l :
    (∀ r' tid' l', child r' d g tid' l' ⊣⊢ ∃ bπ, bchild r' bπ d g tid' l') →
    asslice_node n child r d g tid l ⊣⊢ ∃ bπ, asslice_bnode n bchild r bπ d g tid l.
  Proof.
    intros Hc. destruct r as [|rs]; [iSplit; [done|by iIntros "[% []]"]|].
    rewrite /asslice_node /asslice_bnode Hc. iSplit.
    - iIntros "[[%bπ C] P]". iExists bπ. iFrame.
    - iIntros "(%bπ & C & P)". by iFrame.
  Qed.
  Lemma asarray_node_bown {𝔅} k sh w
      (child: prfn (arrayₛ k 𝔅) → nat → nat → thread_id → thin_ptr → iProp Σ) bchild r d g tid l :
    (∀ r' tid' l', child r' d g tid' l' ⊣⊢ ∃ bπ, bchild r' bπ d g tid' l') →
    asarray_node k sh w child r d g tid l ⊣⊢ ∃ bπ, asarray_bnode k sh w bchild r bπ d g tid l.
  Proof.
    intros Hc. destruct r as [|es]; [iSplit; [done|by iIntros "[% []]"]|].
    rewrite /asarray_node /asarray_bnode Hc. iSplit.
    - iIntros "[% [%bπ C]]". iExists bπ. by iFrame.
    - iIntros "(%bπ & % & C)". iSplit; [done|]. by iExists bπ.
  Qed.

  (** ** The interpretation *)

  (** The equivalence with [ltype_own_ogcp] in [Owned] mode. *)
  Lemma ltype_own_bown {iv: bool} {o} c v {𝔄} (lt: lty 𝔄) m p r d g tid l :
    ltype_own_ogcp o c v iv lt (Owned m) p r d g tid l ⊣⊢ ∃ bπ, ltype_obown o c v iv lt m p r bπ d g tid l.
  Proof.
    revert o iv c v m p r d g tid l.
    induction 𝔄, lt as [𝔄 ty|𝔄 ty α|𝔄 lt κ IH|𝔄 n lt IH|𝔄l L u lts IH|𝔄 ltc α IHc|𝔄l EL tyl i lt IH|𝔄 lt κ IH|𝔄 ty|𝔄 lt κ IH|𝔄 ty|𝔄 lte IHe|𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2|𝔄 n Hn ty lt IH|𝔄l UL tyl ults IHu|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX]
      using lty_ind'; intros o iv c v m p r d g tid l; simpl.
    - rewrite -bleaf_ex. destruct v; [apply rleaf_owned_s_bown|apply leaf_owned_s_bown]; done.
    - rewrite -bleaf_ex. destruct v; [apply rleaf_owned_s_bown|apply leaf_owned_s_bown]; done.
    - destruct c; apply uniq_node_bown.
    - apply own_node_bown.
    - destruct v.
      + apply (struct_node_bown L u (λ _ b lt, ltype_own_ogcp o c (u && b) iv lt (Owned m))
          (λ _ b lt, ltype_obown o c (u && b) iv lt m)).
        eapply HForall_impl; [|exact IH]. intros 𝔅 lt' Hlt b p' r' tid' l'. apply Hlt.
      + rewrite -(hmap_lastb_const (λ _ lt, ltype_own_ogcp o c false iv lt (Owned m)) true).
        apply (struct_node_bown L u (λ _ _ lt, ltype_own_ogcp o c false iv lt (Owned m))
          (λ _ b lt, ltype_obown o c false iv lt m)).
        eapply HForall_impl; [|exact IH]. intros 𝔅 lt' Hlt b p' r' tid' l'. apply Hlt.
    - destruct (lty_ofty_case ltc) as [[ty ->]|Hn]; last first.
      { rewrite Hn /=. destruct c; [|done]. rewrite IHc. iSplit.
        - iIntros "[$ [%bπ H]]". by iExists bπ.
        - iIntros "(%bπ & $ & H)". by iExists bπ. }
      rewrite /= -bleaf_ex. destruct v; [apply rleaf_owned_s_bown|apply leaf_owned_s_bown]; done.
    - apply sum_node_bown=> *. apply IH.
    - rewrite leaf_owned_s_bown bleaf_ex. iSplit.
      + iIntros "[[%bπ A] B]". iExists bπ. iFrame.
      + iIntros "(%bπ & A & B)". by iFrame.
    - apply res_leaf_bown.
    - apply res_node_bown.
    - apply moved_leaf_bown.
    - apply slice_node_bown=> *. apply IHe.
    - apply array_node_bown=> *. apply IH.
    - apply concat_node_bown=> *; [apply IH1|apply IH2].
    - apply asslice_node_bown=> *. apply IH.
    - done.
    - destruct c; [|apply opened_node_bown=> *; apply IHo].
      rewrite /opened_cnode /opened_cbnode IHo. iSplit.
      + iIntros "[$ [%bπ H]]". by iExists bπ.
      + iIntros "(%bπ & $ & H)". by iExists bπ.
    - apply drop_blocked_leaf_bown.
    - apply asarray_node_bown=> *. apply IHa.
    - apply sum_any_node_bown=> j p' r' tid' l'. rewrite !hmap_hlookup /=.
      rewrite (HForall_hlookup _ _ _ IHs). iSplit; [iIntros "[$ [%bπ H]]"; by iExists bπ|].
      iIntros "(%bπ & $ & H)". by iExists bπ.
    - iSplit.
      + iIntros "(%b & T & H)". destruct b.
        * iDestruct (IHMo o iv c v m p r d g tid l with "H") as (bπ) "H". iExists bπ, true. by iFrame.
        * iDestruct (IHMm o iv c v m p r d g tid l with "H") as (bπ) "H". iExists bπ, false. by iFrame.
      + iIntros "(%bπ & %b & T & H)". iExists b. iFrame "T". destruct b.
        * iApply (IHMo o iv c v m p r d g tid l). by iExists bπ.
        * iApply (IHMm o iv c v m p r d g tid l). by iExists bπ.
    - apply sliceat_node_bown=> *; [apply IHS|apply IHX].
  Qed.

  (** ** Enums at any variant at the variant of their refinement

      The interpretation of [SumAnyLty EL lts] at a refinement of variant [j] is that of the sum
      place at variant [j] whose payload is [lts +!! j], without opened nodes ([sumany_sum_obown]). *)
  Lemma ltype_obown_sumany_pinj {iv: bool} {bk} o c v m {EL 𝔄l} (lts: hlist lty 𝔄l) p j r' tπ d g tid l :
    ltype_obownb bk o c v iv (SumAnyLty EL lts) m p (prfn_sum (EL:=EL) j r') tπ d g tid l ⊣⊢
      ∃ b1 b2 tπ', ⌜∀ π, tπ π = bt_mid (inr <$> b1) (tπ' π) (inr <$> b2)⌝ ∗
        enum_rest_atb bk EL 𝔄l j l b1 b2 ∗ ⌜lty_otoks (lts +!! j) (pat_nth (pat_sum p) j) = []⌝ ∗
        ltype_obownb bk o c false true (lts +!! j) m (pat_nth (pat_sum p) j) r' tπ' d g tid
          (l +ₗ enum_offset EL 𝔄l j).
  Proof. cbn [ltype_obownb]. etrans; [apply (sum_any_bnode_pinj EL)|]. by rewrite hmap_hlookup. Qed.

  Lemma ltype_own_sumany_pinj {iv: bool} o c v m {EL 𝔄l} (lts: hlist lty 𝔄l) p j r' d g tid l :
    ltype_own_ogcp o c v iv (SumAnyLty EL lts) (Owned m) p (prfn_sum (EL:=EL) j r') d g tid l ⊣⊢
      enum_rest EL 𝔄l j l ∗ ⌜lty_otoks (lts +!! j) (pat_nth (pat_sum p) j) = []⌝ ∗
        ltype_own_ogcp o c false true (lts +!! j) (Owned m) (pat_nth (pat_sum p) j) r' d g tid
          (l +ₗ enum_offset EL 𝔄l j).
  Proof. cbn [ltype_own_ogcp]. etrans; [apply (sum_any_node_pinj EL)|]. by rewrite hmap_hlookup. Qed.

  Lemma ltype_obown_sum_pinj {iv: bool} {bk} o c v m {EL 𝔄l} (tyl: typel 𝔄l) j (lt: lty (𝔄l !!ₗ j)) p r' tπ d g tid l :
    ltype_obownb bk o c v iv (SumLty EL tyl j lt) m p (prfn_sum (EL:=EL) j r') tπ d g tid l ⊣⊢
      ∃ b1 b2 tπ', ⌜∀ π, tπ π = bt_mid (inr <$> b1) (tπ' π) (inr <$> b2)⌝ ∗
        enum_rest_atb bk EL 𝔄l j l b1 b2 ∗
        ltype_obownb bk o c false true lt m (pat_sum p) r' tπ' d g tid (l +ₗ enum_offset EL 𝔄l j).
  Proof. by rewrite /= /sum_bnodeb /prfn_sum psum_proj_pinj. Qed.

  (** The core conversion between an enum at any variant and the sum place at the variant [j]
      of its refinement. *)
  Lemma sumany_sum_obown {iv: bool} {bk} o c v m {EL 𝔄l} (lts: hlist lty 𝔄l) (tyl: typel 𝔄l) p j r' tπ d g tid l :
    ltype_obownb bk o c v iv (SumAnyLty EL lts) m p (prfn_sum (EL:=EL) j r') tπ d g tid l ⊣⊢
      ⌜lty_otoks (lts +!! j) (pat_nth (pat_sum p) j) = []⌝ ∗
      ltype_obownb bk o c v iv (SumLty EL tyl j (lts +!! j)) m (PatSum (pat_nth (pat_sum p) j))
        (prfn_sum (EL:=EL) j r') tπ d g tid l.
  Proof.
    rewrite ltype_obown_sumany_pinj ltype_obown_sum_pinj /=. iSplit.
    - iIntros "(%b1 & %b2 & %tπ' & % & R & % & C)". iSplit; [done|]. iExists b1, b2, tπ'. by iFrame.
    - iIntros "(% & %b1 & %b2 & %tπ' & % & R & C)". iExists b1, b2, tπ'. by iFrame.
  Qed.

  (** A refinement of an enum at any variant is at some variant. *)
  Lemma prfn_enum_cases {EL 𝔄l} (r: prfn (enumₛ EL 𝔄l)) :
    (∃ lr, r = inl lr) ∨ ∃ j r', r = prfn_sum (EL:=EL) j r'.
  Proof.
    destruct r as [lr|s]; [left; by eexists|right].
    destruct (psum_pinj_surj s) as (j & r' & ->). by exists j, r'.
  Qed.


  (** A shared-blocked compound place is sized, or a place of [lty_ushapeb] at a fat position. *)
  Lemma ltype_bown_shrblk_sized {iv: bool} {o bk} c v {𝔄} (lt: lty 𝔄) α m p r tπ d g tid l :
    lty_ofty lt = false →
    ltype_obownb bk o c v iv (ShrBlocked lt α) m p r tπ d g tid l ⊢
      ⌜syn_sized 𝔄 ∨ (v && lty_ushapeb lt) = true⌝.
  Proof.
    intros Hn. rewrite /= Hn. destruct c; [by iIntros "[$ _]"|]. apply shrblk_bnode_sized.
  Qed.
  Lemma ltype_own_shrblk_sized {iv: bool} {o} c v {𝔄} (lt: lty 𝔄) α m p r d g tid l :
    lty_ofty lt = false →
    ltype_own_ogcp o c v iv (ShrBlocked lt α) (Owned m) p r d g tid l ⊢
      ⌜syn_sized 𝔄 ∨ (v && lty_ushapeb lt) = true⌝.
  Proof.
    intros Hn. rewrite ltype_own_bown. iIntros "[%tπ H]". by iApply ltype_bown_shrblk_sized.
  Qed.

  (** Not at a fat position, it is sized. *)
  Lemma ltype_bown_shrblk_sized_nf {iv: bool} {o bk} c {𝔄} (lt: lty 𝔄) α m p r tπ d g tid l :
    lty_ofty lt = false →
    ltype_obownb bk o c false iv (ShrBlocked lt α) m p r tπ d g tid l ⊢ ⌜syn_sized 𝔄⌝.
  Proof.
    intros Hn. iIntros "H". by iDestruct (ltype_bown_shrblk_sized with "H") as %[?|[=]].
  Qed.

  Lemma ltype_bown_shrblk_facts {iv: bool} {o bk} v {𝔄} (lt: lty 𝔄) α m p r tπ d g tid l :
    lty_ofty lt = false →
    ltype_obownb bk o false v iv (ShrBlocked lt α) m p r tπ d g tid l ⊢
      shrblk_facts (v && lty_ushapeb lt) r tπ.
  Proof. intros Hn. rewrite /= Hn. destruct p; try (by iIntros "[]"). by iIntros "[$ _]". Qed.

  (** The interpretation without a byte state. *)
  Lemma ltype_bown_own {iv: bool} {o} c v {𝔄} (lt: lty 𝔄) m p r bπ d g tid l :
    ltype_obown o c v iv lt m p r bπ d g tid l -∗ ltype_own_ogcp o c v iv lt (Owned m) p r d g tid l.
  Proof. rewrite ltype_own_bown. iIntros "B". by iExists bπ. Qed.

  (** The pointee of a root owned pointer (of a place rooted at a value or at an owned
      location) whose box value has the bytes [bs]: at a byte tree pinned to [bs], as the
      child of [own_bnode], in [Owned 1] mode at a fat position. *)
  Definition vroot_bown {𝔄} (lt: lty 𝔄) (r: prfn 𝔄) (bs: list fbyte) (d g: nat)
      (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    ∃ tπ, ⌜∀ π, bt_bytes (tπ π) = prfn_breg r bs π⌝ ∗ ⌜∀ π, bmark_ok (bt_marks (tπ π)) bs⌝ ∗
      ltype_obown false false true false lt 1 (lty_pat lt) r tπ d g tid l.

  Lemma vroot_bown_vown {𝔄} (lt: lty 𝔄) r bs d g tid l :
    vroot_bown lt r bs d g tid l ⊢ ltype_own_ogcp false false true false lt (Owned 1) (lty_pat lt) r d g tid l.
  Proof. iIntros "(%tπ & _ & _ & B)". by iApply ltype_bown_own. Qed.
End ltype_bytes.

(** The case of an induction on place types at [SumAnyLty EL lts] (with the induction hypothesis
    [IH] on [lts]), at the refinement [r]: [r] is at a variant [j] (the node is [False] at the
    other refinements), and [IHj] is the induction hypothesis at the payload [lts +!! j]. *)
Ltac sumany_case r j r' IH IHj :=
  destruct (prfn_enum_cases r) as [[? ->]|(j & r' & ->)];
    [try done; try by iIntros "[]"|];
  rewrite ?ltype_obown_sumany_pinj ?ltype_own_sumany_pinj ?sum_any_bnode_pinj ?sum_any_node_pinj
    ?hmap_hlookup; cbv beta;
  pose proof (HForall_hlookup _ _ j IH) as IHj; cbv beta in IHj.

Section ltype_lemmas.
  Context `{!typeG Σ}.
  Implicit Type (κ α: lft).

  (** ** Monotonicity of the nodes in their children *)

  (** ** Pointer nodes are their cells and their [nval]s *)

  Lemma fields_node_hmap_mono {𝔅l} offsets (lts: hlist lty 𝔅l)
      (f f': ∀ 𝔅, lty 𝔅 → lpat → prfn 𝔅 → nat → nat → thread_id → thin_ptr → iProp Σ)
      ps rs d g d' g' tid l :
    HForall (λ 𝔅 lt, ∀ p r tid' l', f 𝔅 lt p r d g tid' l' ⊢ f' 𝔅 lt p r d' g' tid' l') lts →
    fields_node offsets (hmap f lts) ps rs d g tid l ⊢ fields_node offsets (hmap f' lts) ps rs d' g' tid l.
  Proof.
    intros Hall. revert offsets ps rs. induction Hall as [|𝔅 𝔅l lt lts Hlt _ IH];
      intros offsets ps rs; simpl; [by iIntros|].
    destruct offsets as [|o offsets]; simpl; [by iIntros "[]"|].
    iIntros "[A B]". iSplitL "A"; [by iApply Hlt|by iApply IH].
  Qed.

  Lemma fields_node_app {𝔅l ℭl} offsets
      (cs1: hlist (λ 𝔅, lpat → prfn 𝔅 → nat → nat → thread_id → thin_ptr → iProp Σ) 𝔅l)
      (cs2: hlist (λ 𝔅, lpat → prfn 𝔅 → nat → nat → thread_id → thin_ptr → iProp Σ) ℭl)
      ps1 ps2 rs1 rs2 d g tid l :
    length ps1 = length 𝔅l →
    fields_node offsets (cs1 h++ cs2) (ps1 ++ ps2) (papp rs1 rs2) d g tid l ⊣⊢
      fields_node (take (length 𝔅l) offsets) cs1 ps1 rs1 d g tid l ∗
      fields_node (drop (length 𝔅l) offsets) cs2 ps2 rs2 d g tid l.
  Proof.
    revert offsets ps1. induction cs1 as [|𝔅 𝔅l c cs1 IH]; intros offsets ps1 Hlen.
    - destruct ps1; [|done]. by rewrite /= left_id.
    - destruct ps1 as [|p ps1]; [done|]. destruct rs1 as [r rs1].
      destruct offsets as [|o offsets]; simpl; [iSplit; [by iIntros "[]"|by iIntros "[[] _]"]|].
      rewrite IH; [|simpl in Hlen; lia]. by rewrite assoc.
  Qed.

  (** A distinguished field [c] (after the fields [cb], at the offset [o]). *)
  Lemma fields_node_field {𝔅lb 𝔅 𝔅la} offsets (o: nat)
      (cb: hlist (λ 𝔅, lpat → prfn 𝔅 → nat → nat → thread_id → thin_ptr → iProp Σ) 𝔅lb)
      (c: lpat → prfn 𝔅 → nat → nat → thread_id → thin_ptr → iProp Σ)
      (ca: hlist (λ 𝔅, lpat → prfn 𝔅 → nat → nat → thread_id → thin_ptr → iProp Σ) 𝔅la)
      psb p psa rsb r rsa d g tid l :
    length psb = length 𝔅lb → offsets !! length 𝔅lb = Some o →
    fields_node offsets (cb h++ c +:: ca) (psb ++ p :: psa) (papp (Yl:=𝔅 :: 𝔅la) rsb (r -:: rsa))
      d g tid l ⊣⊢
      fields_node (take (length 𝔅lb) offsets) cb psb rsb d g tid l ∗
      c p r d g tid (l +ₗ o) ∗
      fields_node (drop (S (length 𝔅lb)) offsets) ca psa rsa d g tid l.
  Proof.
    intros ? Ho. rewrite fields_node_app //. rewrite (drop_S _ o) //.
  Qed.

  Lemma struct_vpad_at_ok L u 𝔅l pm l bs :
    struct_vpad_at L u 𝔅l pm l bs ⊢ ⌜struct_vpad_ok L u 𝔅l pm l bs⌝.
  Proof. rewrite /struct_vpad_at /pad_own_at. by destruct u; iIntros "[[% _] %]". Qed.

  Lemma elems_node_mono {𝔅} (c1 c2: nat → prfn 𝔅 → nat → nat → thread_id → thin_ptr → iProp Σ)
      es d g d' g' tid l :
    (∀ j e tid' l', c1 j e d g tid' l' ⊢ c2 j e d' g' tid' l') →
    elems_node c1 es d g tid l ⊢ elems_node c2 es d' g' tid l.
  Proof. intros Hc. apply big_sepL_mono=> ???. apply Hc. Qed.

  Lemma slice_node_mono {𝔅} (c1 c2: nat → prfn 𝔅 → nat → nat → thread_id → thin_ptr → iProp Σ)
      r d g d' g' tid l :
    (∀ j e tid' l', c1 j e d g tid' l' ⊢ c2 j e d' g' tid' l') →
    slice_node c1 r d g tid l ⊢ slice_node c2 r d' g' tid l.
  Proof. intros Hc. destruct r as [|es]; [done|]. by apply elems_node_mono. Qed.

  Lemma array_node_mono {𝔅} n (c1 c2: nat → prfn 𝔅 → nat → nat → thread_id → thin_ptr → iProp Σ)
      r d g d' g' tid l :
    (∀ j e tid' l', c1 j e d g tid' l' ⊢ c2 j e d' g' tid' l') →
    array_node n c1 r d g tid l ⊢ array_node n c2 r d' g' tid l.
  Proof.
    intros Hc. destruct r as [|es]; [done|]. apply bi.sep_mono_r. by apply elems_node_mono.
  Qed.

  Lemma concat_node_mono {𝔅} px sl sr
      (cl1 cl2 cr1 cr2: prfn (sliceₛ 𝔅) → nat → nat → thread_id → thin_ptr → iProp Σ)
      r d g d' g' tid l :
    (∀ r' tid' l', cl1 r' d g tid' l' ⊢ cl2 r' d' g' tid' l') →
    (∀ r' tid' l', cr1 r' d g tid' l' ⊢ cr2 r' d' g' tid' l') →
    concat_node px sl sr cl1 cr1 r d g tid l ⊢ concat_node px sl sr cl2 cr2 r d' g' tid l.
  Proof.
    intros H1 H2. destruct r as [|es]; [done|]. rewrite /concat_node.
    iIntros "[$ [A B]]".
    iSplitL "A"; [by iApply H1|by iApply H2].
  Qed.

  Lemma sum_bnodeb_sum bk EL {𝔅l} (tyl: typel 𝔅l) i
      (c: prfn (𝔅l !!ₗ i) → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ) r bπ d g tid l :
    sum_bnodeb bk EL tyl i c (prfn_sum (EL:=EL) i r) bπ d g tid l ⊣⊢
      ∃ b1 b2 bπ', ⌜∀ π, bπ π = bt_mid (inr <$> b1) (bπ' π) (inr <$> b2)⌝ ∗
        enum_rest_atb bk EL 𝔅l i l b1 b2 ∗ c r bπ' d g tid (l +ₗ enum_offset EL 𝔅l i).
  Proof. rewrite /sum_bnodeb /prfn_sum. by rewrite psum_proj_pinj. Qed.

  Lemma sum_bnodeb_inv bk EL {𝔅l} (tyl: typel 𝔅l) i
      (c: prfn (𝔅l !!ₗ i) → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ) r bπ d g tid l :
    sum_bnodeb bk EL tyl i c r bπ d g tid l -∗ ∃ r', ⌜r = prfn_sum (EL:=EL) i r'⌝.
  Proof.
    destruct r as [?|s]; [by iIntros "[]"|]. rewrite /sum_bnodeb.
    case_match eqn:Hs; [|by iIntros "[]"]. iIntros "_".
    iExists _. iPureIntro. rewrite /prfn_sum. f_equal. f_equal.
    by apply psum_proj_Some.
  Qed.

  Lemma enum_rest_atb_eq bk EL 𝔅l i l b1 b2 :
    enum_rest_atb bk EL 𝔅l i l b1 b2 ⊣⊢
      bkmt bk l b1 ∗ bkmt bk (l +ₗ (enum_offset EL 𝔅l i + syn_bsize (𝔅l !!ₗ i))%nat) b2 ∗
        ⌜enum_rest_ok EL 𝔅l i b1 b2⌝ ∗ ⌜thin_ptr_aligned l (syn_align (enumₛ EL 𝔅l))⌝ ∗
        enum_wit EL 𝔅l l.
  Proof. by destruct bk. Qed.

  (** ** Unfolded unions *)

  Lemma upat_p_eq {𝔅l} {F G: syn_type → Type} (rs: plist (λ 𝔅, option (F 𝔅)) 𝔅l)
      (cs: hlist (λ 𝔅, option (G 𝔅)) 𝔅l) :
    upat_p rs = hcmap (λ _ oc, bool_decide (is_Some oc)) cs ↔
      ∀ j, is_Some (rs -!! j) ↔ is_Some (cs +!! j).
  Proof.
    induction cs as [|X Xl oc cs IH]; [split; [intros _ j; inv_fin j|done]|].
    destruct rs as [o rs]. cbn [upat_p hcmap]. split.
    - intros [= Ho Hrs] j. inv_fin j.
      + simpl. revert Ho. repeat case_bool_decide; naive_solver.
      + intros j. simpl. by apply IH.
    - intros H. f_equal.
      + apply bool_decide_ext. apply (H 0%fin).
      + apply IH. intros j. apply (H (FS j)).
  Qed.

  Lemma ucs_pat_ext {𝔅l} {F G: syn_type → Type} (cs: hlist (λ 𝔅, option (F 𝔅)) 𝔅l)
      (cs': hlist (λ 𝔅, option (G 𝔅)) 𝔅l) :
    (∀ j, is_Some (cs +!! j) ↔ is_Some (cs' +!! j)) →
    hcmap (λ _ oc, bool_decide (is_Some oc)) cs = hcmap (λ _ oc, bool_decide (is_Some oc)) cs'.
  Proof.
    revert cs'. induction cs as [|X Xl oc cs IH]=> cs'; inv_hlist cs'; [done|].
    intros oc' cs' H. cbn [hcmap]. f_equal.
    - apply bool_decide_ext. apply (H 0%fin).
    - apply IH. intros j. apply (H (FS j)).
  Qed.

  Lemma uchild_mono {𝔅} (oc oc': option (ucfun (Σ:=Σ) 𝔅)) d g d' g' tid :
    (is_Some oc ↔ is_Some oc') →
    (∀ c c', oc = Some c → oc' = Some c' →
      ∀ bk p r tπ l, c bk p r tπ d g tid l ⊢ c' bk p r tπ d' g' tid l) →
    ∀ bk p or tπ l, uchild oc bk p or tπ d g tid l ⊢ uchild oc' bk p or tπ d' g' tid l.
  Proof.
    intros Hs Hc bk p or tπ l.
    destruct oc as [c|], oc' as [c'|], or as [r|]; simpl; try (by iIntros "[]"); try (by iIntros "_").
    - by apply Hc.
    - exfalso. destruct (proj1 Hs) as [? [=]]. by eexists.
    - exfalso. destruct (proj2 Hs) as [? [=]]. by eexists.
  Qed.

  (** The node of an unfolded union is monotone in the interpretations of its fields. *)
  Lemma union_cnode_mono UL {𝔅l} bk (cs cs': hlist (λ 𝔅, option (ucfun (Σ:=Σ) 𝔅)) 𝔅l) Xs p r tπ
      d g d' g' tid l :
    (∀ j, is_Some (cs +!! j) ↔ is_Some (cs' +!! j)) →
    (∀ j c c', cs +!! j = Some c → cs' +!! j = Some c' →
      ∀ bk' p' r' tπ' l', c bk' p' r' tπ' d g tid l' ⊢ c' bk' p' r' tπ' d' g' tid l') →
    union_cnode UL bk cs Xs p r tπ d g tid l ⊢ union_cnode UL bk cs' Xs p r tπ d' g' tid l.
  Proof.
    intros Hs Hc. destruct r as [|[rc rs]]; [done|]. rewrite /union_cnode (ucs_pat_ext cs cs' Hs).
    iIntros "(%Hp & %Ha & %γ & %fbs & %tπs & %Hf & %Hγ & S & B & F)".
    iSplit; [done|]. iSplit; [done|]. iExists γ, fbs, tπs. iFrame "S B".
    iSplit; [done|]. iSplit; [done|]. iApply (big_sepL_mono with "F"). intros k j _.
    apply uchild_mono; [apply Hs|]. intros c c' E E'. by apply Hc.
  Qed.

  Lemma union_cnode_inv UL {𝔅l} bk (cs: hlist (λ 𝔅, option (ucfun (Σ:=Σ) 𝔅)) 𝔅l) Xs p r tπ d g tid l :
    union_cnode UL bk cs Xs p r tπ d g tid l -∗ ∃ rc rs, ⌜r = inr (rc, rs)⌝.
  Proof. destruct r as [|[rc rs]]; [by iIntros "[]"|]. iIntros "_". by iExists rc, rs. Qed.

  (** ** The core *)

  (** ** Depth monotonicity in [Owned] mode *)

  Lemma shr_blocked_owned_b_depth_mono {bk 𝔄} m (ty: type 𝔄) α lr bπ d g d' g' tid l :
    d ≤ d' → g ≤ g' →
    shr_blocked_owned_bb bk m ty α lr bπ d g tid l ⊢ shr_blocked_owned_bb bk m ty α lr bπ d' g' tid l.
  Proof.
    intros ??. iIntros "(%x & %fbs & Rel & % & #Ob & #Pt & #Shr & Inh)". iExists x, fbs.
    iFrame "Rel Ob". iSplit; [done|].
    iSplit; [iApply (bytes_xgrd_later_mono with "Pt"); lia|].
    iSplit; [iApply (ty_shr_depth_mono with "Shr"); lia|].
    iIntros "†α". iMod ("Inh" with "†α") as "[Pt' Gho]". iModIntro. iFrame "Pt'".
    iNext. iDestruct (ty_gho_own_depth_mono _ d g d' g' with "Gho") as "[$ _]"; done.
  Qed.
  Lemma rshr_blocked_owned_b_depth_mono {𝔄} m (ty: type 𝔄) α lr bπ d g d' g' tid l :
    d ≤ d' → g ≤ g' →
    rshr_blocked_owned_b m ty α lr bπ d g tid l ⊢ rshr_blocked_owned_b m ty α lr bπ d' g' tid l.
  Proof.
    intros ??. iIntros "(%x & %fbs & Rel & % & % & #Ob & #Pt & #Shr & Inh)". iExists x, fbs.
    iFrame "Rel Ob". do 2 (iSplit; [done|]).
    iSplit; [iApply (vbytes_xgrd_later_mono with "Pt"); lia|].
    iSplit; [iApply (ty_shr_depth_mono with "Shr"); lia|].
    iIntros "†α". iMod ("Inh" with "†α") as "[Pt' Gho]". iModIntro. iFrame "Pt'".
    iNext. iDestruct (ty_gho_own_depth_mono _ d g d' g' with "Gho") as "[$ _]"; done.
  Qed.

  Lemma leaf_bown_depth_mono {bk} c {𝔄} (ty: type 𝔄) m p r bπ d g d' g' tid l :
    d ≤ d' → g ≤ g' →
    leaf_bownb bk c m ty p r bπ d g tid l ⊢ leaf_bownb bk c m ty p r bπ d' g' tid l.
  Proof.
    intros ??. destruct r as [lr|]; [|done].
    have Hofty: ∀ bk', ofty_rel_bb bk' m ty lr bπ d g tid l ⊢ ofty_rel_bb bk' m ty lr bπ d' g' tid l.
    { intros bk'. iIntros "(%x & %fbs & H)". iExists x, fbs. iDestruct "H" as "($ & $ & $ & Gho)". iNext.
      iDestruct (ty_gho_own_depth_mono _ d g d' g' with "Gho") as "[$ _]"; done. }
    destruct p; try apply Hofty; destruct c; try apply Hofty; rewrite /=;
      first [by iIntros "$" | by apply shr_blocked_owned_b_depth_mono].
  Qed.

  Lemma rleaf_bown_depth_mono c {𝔄} (ty: type 𝔄) m p r bπ d g d' g' tid l :
    d ≤ d' → g ≤ g' →
    rleaf_bown c m ty p r bπ d g tid l ⊢ rleaf_bown c m ty p r bπ d' g' tid l.
  Proof.
    intros ??. destruct r as [lr|]; [|done].
    have Hofty: rofty_rel_b m ty lr bπ d g tid l ⊢ rofty_rel_b m ty lr bπ d' g' tid l.
    { iIntros "(%x & %fbs & H)". iExists x, fbs. iDestruct "H" as "($ & $ & $ & $ & Gho)". iNext.
      iDestruct (ty_gho_own_depth_mono _ d g d' g' with "Gho") as "[$ _]"; done. }
    destruct p; try apply Hofty; destruct c; try apply Hofty; rewrite /=;
      first [by iIntros "$" | by apply rshr_blocked_owned_b_depth_mono].
  Qed.

  Lemma fields_bnode_hmap_lastb_mono {𝔅l}
      (f f': ∀ 𝔅, bool → lty 𝔅 → lpat → prfn 𝔅 → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ)
      b (lts: hlist lty 𝔅l) offsets ps rs tπs d g d' g' tid l :
    HForall (λ 𝔅 lt, ∀ b p r tπ tid' l', f 𝔅 b lt p r tπ d g tid' l' ⊢ f' 𝔅 b lt p r tπ d' g' tid' l') lts →
    fields_bnode offsets (hmap_lastb f b lts) ps rs tπs d g tid l ⊢
      fields_bnode offsets (hmap_lastb f' b lts) ps rs tπs d' g' tid l.
  Proof.
    induction 1 as [|𝔅 𝔅l lt lts Hlt _ IH] in offsets, ps, rs, tπs |- *; [done|].
    destruct offsets as [|o offsets], tπs as [|tπ tπs]; cbn [fields_bnode hmap_lastb];
      try by iIntros "[]".
    iIntros "[A B]". iSplitL "A"; [by iApply Hlt|by iApply IH].
  Qed.

  Lemma ltype_bown_owned_depth_mono {iv: bool} {o bk} c v {𝔄} (lt: lty 𝔄) m p r tπ d g d' g' tid l :
    d ≤ d' → g ≤ g' →
    ltype_obownb bk o c v iv lt m p r tπ d g tid l ⊢ ltype_obownb bk o c v iv lt m p r tπ d' g' tid l.
  Proof.
    revert o bk iv c v m p r tπ d g d' g' tid l.
    induction 𝔄, lt as [𝔄 ty|𝔄 ty α|𝔄 lt κ IH|𝔄 n lt IH|𝔄l L u lts IH|𝔄 ltc α IHc|𝔄l EL tyl i lt IH|𝔄 lt κ IH|𝔄 ty|𝔄 lt κ IH|𝔄 ty|𝔄 lte IHe|𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2|𝔄 n Hn ty lt IH|𝔄l UL tyl ults IHu|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX]
      using lty_ind'; intros o bk iv c v m p r tπ d g d' g' tid l Hd Hg; simpl;
      try (shrblk_case; [|destruct c; [apply bi.sep_mono_r; by apply IHc|by apply shrblk_bnode_depth_mono]]);
      try (iIntros "(%bπ & % & H)"; iExists bπ; iSplit; [done|]; destruct v;
        [by iApply (rleaf_bown_depth_mono with "H")|by iApply (leaf_bown_depth_mono with "H")]).
    - (* UniqLty *)
      destruct r as [?|[[l' r'] ξi]]; [by destruct c|].
      destruct c; rewrite /uniq_bnodeb;
        iIntros "(%tπ' & H)"; iExists tπ'; iDestruct "H" as "($ & $ & $ & $ & $ & $ & H)"; iNext;
        iDestruct "H" as "($ & %d1 & %g1 & %Hle & C)";
        iExists d1, g1; iFrame; iPureIntro; lia.
    - (* OwnPtrLty *)
      destruct r as [?|[[l' bs] r']]; [done|]. rewrite /own_bnodeb.
      iIntros "(%tπ' & H)". iExists tπ'. iDestruct "H" as "($ & $ & $ & % & $ & $ & $ & C)".
      iSplit; [iPureIntro; lia|]. iApply (IH with "C"); lia.
    - (* GStructLty *)
      destruct r as [|rs]; [done|]. rewrite /struct_bnodeb.
      iIntros "(%tπs & %bs & % & A & P)". iExists tπs, bs. iFrame "P". iSplit; [done|].
      iApply (fields_bnode_hmap_lastb_mono with "A"). eapply HForall_impl; [|exact IH].
      intros 𝔅 lt Hlt b p' r' tπ' tid' l'. by apply Hlt.
    - (* SumLty *)
      destruct r as [?|s]; [done|]. rewrite /sum_bnodeb. case_match; [|done].
      iIntros "(%b1 & %b2 & %tπ' & % & R & C)". iExists b1, b2, tπ'. iFrame "R".
      iSplit; [done|]. by iApply (IH with "C").
    - (* ShrLty *)
      iIntros "[(%bπ & % & H) $]". iExists bπ. iSplit; [done|].
      by iApply (leaf_bown_depth_mono with "H").
    - (* OfRes *)
      destruct r as [lr|]; [|done]. rewrite /res_bleafb.
      iIntros "(%x & %fbs & H)". iExists x, fbs. iDestruct "H" as "($ & $ & $ & H)". iNext.
      iDestruct "H" as (d1 g1 ?) "H". iExists d1, g1. iFrame. iPureIntro. lia.
    - (* ResUniqLty *)
      destruct r as [?|[[l' r'] ξi]]; [done|]. rewrite /res_bnodeb.
      iIntros "($ & $ & $ & H)". iNext. iDestruct "H" as "($ & Up & %d1 & %g1 & %Hle & C)".
      iSplitL "Up"; [iApply (res_upers_depth_mono with "Up"); lia|].
      iExists d1, g1. iFrame. iPureIntro. lia.
    - (* Moved *) done.
    - (* SliceLty *)
      destruct r as [|es]; [done|]. rewrite /slice_bnode /elems_bnode.
      iIntros "(%tπs & % & E)". iExists tπs. iSplit; [done|].
      iApply (big_sepL2_mono with "E"). intros j e tπ' _ _. by apply IHe.
    - (* ArrayLty *)
      destruct r as [|es]; [done|]. rewrite /array_bnode /elems_bnode.
      iIntros "($ & %tπs & % & E)". iExists tπs. iSplit; [done|].
      iApply (big_sepL2_mono with "E"). intros j e tπ' _ _. by apply IH.
    - (* ConcatLty *)
      destruct r as [|es]; [done|]. rewrite /concat_bnode.
      iIntros "($ & %tπ1 & %tπ2 & % & A & B)". iExists tπ1, tπ2. iSplit; [done|].
      iSplitL "A"; [by iApply (IH1 with "A")|by iApply (IH2 with "B")].
    - (* AsSliceLty *)
      destruct r as [|rs]; [done|]. rewrite /asslice_bnode. iIntros "[A $]". by iApply (IH with "A").
    - (* UnionLty *)
      apply union_cnode_mono; [intros j; by rewrite !hmap_hlookup|].
      intros j f f'. rewrite !hmap_hlookup.
      destruct (ults +!! j) as [lt|] eqn:Ej; [|done]. intros [= <-] [= <-] bk' p' r' tπ' l'.
      by apply (HForall_hlookup _ _ j IHu lt Ej).
    - (* OpenedLty *)
      destruct c; [rewrite /opened_cbnode|rewrite /opened_bnode; destruct p; try done];
        apply bi.sep_mono_r; by apply IHo.
    - (* DropBlocked *) done.
    - (* AsArrayLty *)
      destruct r as [|es]; [done|]. rewrite /asarray_bnode. iIntros "[$ A]". by iApply (IHa with "A").
    - (* SumAnyLty *)
      sumany_case r j r' IHs IHj.
      iIntros "(%b1 & %b2 & %tπ' & % & R & % & C)". iExists b1, b2, tπ'. iFrame "R".
      iSplit; [done|]. iSplit; [done|]. by iApply (IHj with "C").
    - mm_case IHMo IHMm.
    - (* SliceAtLty *)
      destruct r as [|es]; [done|]. rewrite /sliceat_bnode /elems_bnode.
      iIntros "($ & %tπs & % & E)". iExists tπs. iSplit; [done|].
      iApply (big_sepL2_mono with "E"). intros j e tπ' _ _.
      destruct (decide _); [by apply IHX|by apply IHS].
  Qed.

  Lemma shrblk_bnode_mono {𝔄} b (ty: type 𝔄) child child' p r tπ d g tid l :
    (∀ p' r' tπ' d' g' tid' l', child p' r' tπ' d' g' tid' l' ⊢ child' p' r' tπ' d' g' tid' l') →
    shrblk_bnode b ty child p r tπ d g tid l ⊢ shrblk_bnode b ty child' p r tπ d g tid l.
  Proof.
    intros Hc. destruct p; try done. iIntros "($ & $ & Inh) †".
    iMod ("Inh" with "†") as (d1 g1 ?) "F". iModIntro. iExists d1, g1. iSplit; [done|].
    by iApply Hc.
  Qed.

  (** ** The validity flag

      A place at a position whose bytes are valid ([iv = true]) is a place at any position: the
      validity flag only adds the facts of moved-out leaves. *)
  Lemma ltype_bown_iv_false {o bk} c v {𝔄} (lt: lty 𝔄) iv m p r tπ d g tid l :
    ltype_obownb bk o c v iv lt m p r tπ d g tid l ⊢ ltype_obownb bk o c v false lt m p r tπ d g tid l.
  Proof.
    revert o bk iv c v m p r tπ d g tid l.
    induction 𝔄, lt as [𝔄 ty|𝔄 ty α|𝔄 lt κ IH|𝔄 n lt IH|𝔄l L u lts IH|𝔄 ltc α IHc|𝔄l EL tyl i lt IH|𝔄 lt κ IH|𝔄 ty|𝔄 lt κ IH|𝔄 ty|𝔄 lte IHe|𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2|𝔄 n Hn ty lt IH|𝔄l UL tyl ults IHu|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX]
      using lty_ind'; intros o bk iv c v m p r tπ d g tid l; simpl.
    1-4,7-10,16,18,20: done.
    - (* GStructLty *)
      destruct r as [|rs]; [done|]. rewrite /struct_bnodeb.
      iIntros "(%tπs & %bs & % & A & P)". iExists tπs, bs. iFrame "P". iSplit; [done|].
      iApply (fields_bnode_hmap_lastb_mono with "A"). eapply HForall_impl; [|exact IH].
      intros 𝔅 lt Hlt b p' r' tπ' tid' l'. by apply Hlt.
    - (* ShrBlocked *)
      destruct (lty_ofty ltc); [done|]. destruct c.
      + apply bi.sep_mono_r. by apply IHc.
      + apply shrblk_bnode_mono=> *. by apply IHc.
    - (* Moved *)
      destruct r as [lr|]; [|done]. rewrite /moved_bleafb.
      iIntros "(%bs & %fbs & H)". iExists bs, fbs. iDestruct "H" as "($ & $ & $ & $ & $ & _)".
    - (* SliceLty *)
      destruct r as [|es]; [done|]. rewrite /slice_bnode /elems_bnode.
      iIntros "(%tπs & % & E)". iExists tπs. iSplit; [done|].
      iApply (big_sepL2_mono with "E"). intros j e tπ' _ _. by apply IHe.
    - (* ArrayLty *)
      destruct r as [|es]; [done|]. rewrite /array_bnode /elems_bnode.
      iIntros "($ & %tπs & % & E)". iExists tπs. iSplit; [done|].
      iApply (big_sepL2_mono with "E"). intros j e tπ' _ _. by apply IH.
    - (* ConcatLty *)
      destruct r as [|es]; [done|]. rewrite /concat_bnode.
      iIntros "($ & %tπ1 & %tπ2 & % & A & B)". iExists tπ1, tπ2. iSplit; [done|].
      iSplitL "A"; [by iApply (IH1 with "A")|by iApply (IH2 with "B")].
    - (* AsSliceLty *)
      destruct r as [|rs]; [done|]. rewrite /asslice_bnode. iIntros "[A $]". by iApply (IH with "A").
    - (* OpenedLty *)
      destruct c; [rewrite /opened_cbnode|rewrite /opened_bnode; destruct p; try done];
        apply bi.sep_mono_r; by apply IHo.
    - (* AsArrayLty *)
      destruct r as [|es]; [done|]. rewrite /asarray_bnode. iIntros "[$ A]". by iApply (IHa with "A").
    - mm_case IHMo IHMm.
    - (* SliceAtLty *)
      destruct r as [|es]; [done|]. rewrite /sliceat_bnode /elems_bnode.
      iIntros "($ & %tπs & % & E)". iExists tπs. iSplit; [done|].
      iApply (big_sepL2_mono with "E"). intros j e tπ' _ _.
      destruct (decide _); [by apply IHX|by apply IHS].
  Qed.

  Lemma ltype_own_iv_false {o} c v {𝔄} (lt: lty 𝔄) iv k p r d g tid l :
    ltype_own_ogcp o c v iv lt k p r d g tid l ⊢ ltype_own_ogcp o c v false lt k p r d g tid l.
  Proof.
    destruct k as [m|κ ξi]; [|destruct lt; simpl; try done; by destruct (lty_ofty _)].
    rewrite !ltype_own_bown. iIntros "[%tπ H]". iExists tπ. by iApply ltype_bown_iv_false.
  Qed.

  (** The facts of moved-out leaves from the validity of their bytes. *)
  Lemma moved_rd_reads iv 𝔄 bs : pb_reads_ok (syn_pbytes 𝔄) bs → moved_rd iv 𝔄 bs.
  Proof. by destruct iv. Qed.

  (** ** Unblocking *)

  Definition lft_dead_list (κs: list lft) : iProp Σ := [∗ list] κ ∈ κs, [†κ].
  Global Instance lft_dead_list_persistent κs : Persistent (lft_dead_list κs) := _.

  (** The lifetime of (the folded type of) a sum place is included in the lifetime of
      its payload. *)
  (** (Stated without the layout, so that it applies to any [SumLty EL tyl i lt].) *)
  Lemma lty_lft_sum {𝔄l} (tyl: typel 𝔄l) i (lt: lty (𝔄l !!ₗ i)) :
    ⊢ lft_intersect_list (tyl_lfts (hlist_set tyl i (lty_fold lt))) ⊑ ty_lft (lty_fold lt).
  Proof.
    iPoseProof (lft_intersect_tyl_lfts_lookup_incl (hlist_set tyl i (lty_fold lt)) i) as "H".
    by rewrite hlookup_hlist_set.
  Qed.

  (** The lifetime of an array of length at least [1] is included in that of its element
      type. *)
  Lemma array_ty_lft_incl {𝔄} n `{!ArrayLen n} (ty: type 𝔄) :
    n ≠ 0 → ⊢ ty_lft (array_ty n ty) ⊑ ty_lft ty.
  Proof.
    intros ?. destruct n as [|n]; [done|]. rewrite array_ty_lfts /tyl_lfts /=.

    rewrite lft_intersect_list_app. iApply llftl_intersect_incl_l.
  Qed.

  (** ** Leaves at fat positions *)

  (** The last field of a struct with an unsized tail ([lty_fatb]). *)
  Fixpoint ltys_lfatb {𝔅l} (lts: hlist lty 𝔅l) : bool :=
    match lts with
    | +[] => false
    | lt +:: lts' => match lts' with +[] => lty_fatb lt | _ => ltys_lfatb lts' end
    end.

  Lemma lty_fatb_struct {𝔄l} L u (lts: hlist lty 𝔄l) :
    lty_fatb (GStructLty L u lts) = u && ltys_lfatb lts.
  Proof. destruct u; [|done]. simpl. induction lts as [|?? lt lts IH]; [done|]. simpl. by rewrite IH. Qed.

  Lemma lty_ushapeb_fatb {𝔄} (lt: lty 𝔄) : lty_ushapeb lt = true → lty_fatb lt = false.
  Proof.
    destruct lt; try (by intros; apply lty_sshapeb_fatb). rewrite lty_fatb_struct /=.
    destruct u; [|done]. simpl. clear. induction lts as [|?? lt lts IH]; [done|].
    destruct lts; [by apply lty_sshapeb_fatb|exact IH].
  Qed.

  (** A property of the last element of a list. *)
  Fixpoint hlast_prop {F: syn_type → Type} (P: ∀ X, F X → Prop) {Xl} (xl: hlist F Xl) : Prop :=
    match xl with
    | +[] => True
    | x +:: xl' => match xl' with +[] => P _ x | _ => hlast_prop P xl' end
    end.

  Lemma hmap_lastb_true {F G: syn_type → Type} (f: ∀ X, bool → F X → G X) {Xl} (xl: hlist F Xl) :
    hlast_prop (λ X x, f X true x = f X false x) xl → hmap_lastb f true xl = hmap (λ X, f X false) xl.
  Proof.
    induction xl as [|X Xl x xl IH]; [done|]. intros H. destruct xl as [|Y Yl y xl'].
    - simpl in *. by rewrite H.
    - change (f X false x +:: hmap_lastb f true (y +:: xl') =
        f X false x +:: hmap (λ X, f X false) (y +:: xl')). rewrite IH; [done|exact H].
  Qed.

  Lemma ltys_lfatb_hlast {𝔄l} (lts: hlist lty 𝔄l) (P: ∀ 𝔅, lty 𝔅 → Prop) :
    HForall (λ 𝔅 lt, lty_fatb lt = false → P 𝔅 lt) lts → ltys_lfatb lts = false → hlast_prop P lts.
  Proof.
    induction 1 as [|𝔅 𝔅l lt lts Hlt _ IH]; [done|]. destruct lts as [|lt' lts'].
    - by apply Hlt.
    - exact IH.
  Qed.

  (** The flag only matters for leaves, and for structs whose tail is one ([lty_fatb]). *)
  Lemma ltype_own_gcp_nonleaf {iv: bool} {o} c v {𝔄} (lt: lty 𝔄) :
    lty_fatb lt = false → ltype_own_ogcp o c v iv lt = ltype_own_ogcp o c false iv lt.
  Proof.
    destruct v; [|done]. revert iv c.
    induction 𝔄, lt as [| | | |𝔄l L u lts IH| | | | | | | | | | |𝔄l UL tyl ults IHu|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX] using lty_ind'; intros iv c Hf; try done;
      try (lazymatch goal with |- context [ShrBlocked _ _] =>
        cbn [lty_fatb] in Hf; apply orb_false_iff in Hf as [Hf1 Hf2];
        cbn [ltype_own_ogcp andb]; by rewrite Hf1 Hf2 end);
      last first.
    { simpl in Hf. simpl. fun_ext=> k. destruct k; [by rewrite IHo|done]. }
    rewrite lty_fatb_struct in Hf. simpl. fun_ext=> k. fun_ext=> p. destruct k as [m|]; [|done].
    f_equal. destruct u.
    - rewrite hmap_lastb_true //. apply (ltys_lfatb_hlast lts); [|done].
      eapply HForall_impl; [|exact IH]. intros 𝔅 lt H Hf'. simpl. by rewrite H.
    - apply (hmap_lastb_const (λ _ lt, ltype_own_ogcp o c false iv lt (Owned m))).
  Qed.

  Lemma ltype_bown_nonleaf {iv: bool} {o bk} c {𝔄} (lt: lty 𝔄) :
    lty_fatb lt = false → ltype_obownb bk o c true iv lt = ltype_obownb bk o c false iv lt.
  Proof.
    revert bk iv c.
    induction 𝔄, lt as [| | | |𝔄l L u lts IH| | | | | | | | | | |𝔄l UL tyl ults IHu|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX] using lty_ind'; intros bk iv c Hf; try done;
      try (lazymatch goal with |- context [ShrBlocked _ _] =>
        cbn [lty_fatb] in Hf; apply orb_false_iff in Hf as [Hf1 Hf2];
        cbn [ltype_obownb andb]; by rewrite Hf1 Hf2 end);
      last first.
    { simpl in Hf. simpl. by rewrite IHo. }
    rewrite lty_fatb_struct in Hf. simpl. fun_ext=> m. fun_ext=> p. f_equal. destruct u.
    - rewrite hmap_lastb_true //.
      + rewrite (hmap_lastb_const (λ _ lt, ltype_obownb bk o c false iv lt m)). done.
      + apply (ltys_lfatb_hlast lts); [|done].
        eapply HForall_impl; [|exact IH]. intros 𝔅 lt H Hf'. simpl. by rewrite H.
    - done.
  Qed.


  (** In [Uniq] mode (the whole referent of a unique borrow, whose validity flag is [false]) the
      validity flag is ignored. *)
  Lemma ltype_own_uniq_iv {o} c v {𝔄} (lt: lty 𝔄) iv κ ξi :
    ltype_own_ogcp o c v iv lt (Uniq κ ξi) = ltype_own_ogcp o c v false lt (Uniq κ ξi).
  Proof. destruct lt; simpl; try done; by destruct (lty_ofty _). Qed.

  (** In [Uniq] mode the flag of a fat position is ignored. *)
  Lemma ltype_own_gcp_uniq {iv: bool} {o} c v {𝔄} (lt: lty 𝔄) κ ξi :
    ltype_own_ogcp o c v iv lt (Uniq κ ξi) = ltype_own_ogcp o c false iv lt (Uniq κ ξi).
  Proof. destruct v; [|done]. by destruct lt. Qed.


  Lemma rofty_owned_sized {𝔄} `{!Sized 𝔄} m (ty: type 𝔄) x d g tid l :
    rofty_owned m ty x d g tid l ⊣⊢ ofty_owned m ty x d g tid l.
  Proof. by rewrite /rofty_owned /ofty_owned rbytes_sized. Qed.
  Lemma rofty_owned_at_sized {𝔄} `{!Sized 𝔄} m (ty: type 𝔄) x fbs d g tid l :
    rofty_owned_at m ty x fbs d g tid l ⊣⊢ ofty_owned_at m ty x fbs d g tid l.
  Proof. by rewrite /rofty_owned_at /ofty_owned_atb vbytes_frz_sized. Qed.
  Lemma rfbytes_at_sized {𝔄} `{!Sized 𝔄} (ty: type 𝔄) (x₀: ~~𝔄) l fv fbs :
    rfbytes_at ty (syn_pmeta x₀) l fv fbs ⊣⊢ fbytes_at ty l fv fbs.
  Proof. iSplit; [iApply rfbytes_at_fbytes_at|iApply fbytes_at_rfbytes_at]. Qed.

  (** For a sized type, the leaves at a fat position are the leaves. *)
  (** For a sized type the metadata equation of a value is trivial. *)
  Lemma pmeta_eq_sized_sep {𝔄} `{!Sized 𝔄} (x y: ~~𝔄) (P: iProp Σ) :
    ⌜syn_pmeta x = syn_pmeta y⌝ ∗ P ⊣⊢ P.
  Proof.
    rewrite !(syn_pmeta_sized _ sized). iSplit; [iIntros "[_ $]"|by iIntros "$"].
  Qed.

  Lemma rofty_rel_sized {𝔄} `{!Sized 𝔄} m (ty: type 𝔄) lr d g tid l :
    rofty_rel m ty lr d g tid l ⊣⊢ ∃ x, place_rfn_rel lr x ∗ ofty_owned m ty x d g tid l.
  Proof.
    rewrite /rofty_rel. setoid_rewrite rofty_owned_sized. by setoid_rewrite pmeta_eq_sized_sep.
  Qed.

  Lemma uniq_blocked_fat_owned_sized {𝔄} `{!Sized 𝔄} m (ty: type 𝔄) α lr tid l :
    uniq_blocked_fat_owned m ty α lr tid l ⊣⊢ uniq_blocked_owned m ty α lr tid l.
  Proof.
    rewrite /uniq_blocked_fat_owned /uniq_blocked_owned /uniq_blocked_fat_owned_b /uniq_blocked_owned_b.
    setoid_rewrite rfbytes_at_sized. setoid_rewrite place_rfn_mobs_sized_sep.
    have Hsz: ∀ φ: Prop, (⌜φ ∧ syn_sized 𝔄⌝ : iProp Σ) ⊣⊢ ⌜φ⌝.
    { intros φ. iSplit; iPureIntro; [by intros [??]|intros ?; split; [done|exact sized]]. }
    setoid_rewrite Hsz. by setoid_rewrite (syn_vbsize_sized (place_rfn_wit lr) sized).
  Qed.

  Lemma rleaf_owned_s_sized {𝔄} `{!Sized 𝔄} c m (ty: type 𝔄) p r d g tid l :
    rleaf_owned_s c m ty p r d g tid l ⊣⊢ leaf_owned_s c m ty p r d g tid l.
  Proof.
    destruct r as [lr|]; [|done]. rewrite /rleaf_owned_s /leaf_owned_s /leaf_owned.
    destruct p; try (by rewrite rofty_rel_sized); destruct c;
      try (by rewrite rofty_rel_sized).
    - apply uniq_blocked_fat_owned_sized.
    - rewrite /rshr_blocked_owned /shr_blocked_owned /rshr_blocked_owned_b /shr_blocked_owned_bb.
      setoid_rewrite rofty_owned_at_sized. setoid_rewrite vbytes_xgrd_sized.
      have Hl : ∀ (x: ~~𝔄) (n: nat), (⌜n = syn_vbsize x⌝ : iProp Σ) ⊣⊢ ⌜syn_sized 𝔄 ∧ n = syn_bsize 𝔄⌝.
      { intros x n. rewrite syn_vbsize_sized; [|exact sized]. iSplit; iPureIntro; [|by intros [_ ?]].
        intros ?. split; [exact sized|done]. }
      setoid_rewrite Hl. by setoid_rewrite pmeta_eq_sized_sep.
  Qed.

  Lemma hlast_prop_last {F: syn_type → Type} (P: syn_type → Prop) {Xl} (xl: hlist F Xl) :
    hlast_prop (λ X _, P X) xl ↔ from_option P True (last Xl).
  Proof. induction xl as [|X Xl x xl IH]; [done|]. destruct xl as [|Y Yl y xl']; [done|]. exact IH. Qed.

  Lemma hlast_prop_impl2 {F: syn_type → Type} (P Q R: ∀ X, F X → Prop) {Xl} (xl: hlist F Xl) :
    (∀ X x, P X x → Q X x → R X x) → HForall P xl → hlast_prop Q xl → hlast_prop R xl.
  Proof.
    intros HR. induction 1 as [|X Xl x xl Hx _ IH]; [done|].
    destruct xl as [|Y Yl y xl']; [simpl; by apply HR|]. exact IH.
  Qed.

  (** The last field of a sized struct with an unsized tail is sized. *)
  Lemma tstruct_last_sized {𝔄l} L (lts: hlist lty 𝔄l) :
    syn_sized (gstructₛ L true 𝔄l) → hlast_prop (λ 𝔅 _, syn_sized 𝔅) lts.
  Proof.
    intros Hs. apply hlast_prop_last. destruct (last 𝔄l) as [𝔗|] eqn:E; [|done]. simpl.
    apply last_Some in E as [𝔄lb ->]. by rewrite syn_sized_tstruct in Hs.
  Qed.

  (** The fields of a struct at a fat position, when the flag does not matter for the last. *)
  Lemma fields_node_hmap_lastb {𝔅l}
      (f: ∀ 𝔅, bool → lty 𝔅 → lpat → prfn 𝔅 → nat → nat → thread_id → thin_ptr → iProp Σ)
      (lts: hlist lty 𝔅l) offsets ps rs d g tid l :
    hlast_prop (λ 𝔅 lt, ∀ p r d g tid l, f 𝔅 true lt p r d g tid l ⊣⊢ f 𝔅 false lt p r d g tid l) lts →
    fields_node offsets (hmap_lastb f true lts) ps rs d g tid l ⊣⊢
      fields_node offsets (hmap (λ 𝔅, f 𝔅 false) lts) ps rs d g tid l.
  Proof.
    induction lts as [|𝔅 𝔅l lt lts IH] in offsets, ps, rs |- *; [done|]. intros H.
    destruct offsets as [|o offsets]; [done|]. destruct lts as [|𝔅' 𝔅l' lt' lts'].
    - simpl in *. by rewrite H.
    - change (fields_node (o :: offsets) (f 𝔅 false lt +:: hmap_lastb f true (lt' +:: lts')) ps rs
        d g tid l ⊣⊢ fields_node (o :: offsets) (f 𝔅 false lt +:: hmap (λ 𝔅, f 𝔅 false) (lt' +:: lts'))
        ps rs d g tid l).
      cbn [fields_node]. rewrite IH //.
  Qed.

  Lemma ltype_own_gcp_sized {iv: bool} {o 𝔄} `{!Sized 𝔄} c v (lt: lty 𝔄) k p r d g tid l :
    ltype_own_ogcp o c v iv lt k p r d g tid l ⊣⊢ ltype_own_ogcp o c false iv lt k p r d g tid l.
  Proof.
    destruct v; [|done]. revert iv c k p r d g tid l.
    induction 𝔄, lt as [| | | |𝔄l L u lts IH| | | | | | | | | | |𝔄l UL tyl ults IHu|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX] using lty_ind';
      intros iv c k p r d g tid l; try done;
      try (simpl; shrblk_case; [destruct k; try done; apply rleaf_owned_s_sized|
        rename select (Sized _) into Hs; destruct k; [destruct c|done];
        [iSplit; iIntros "[_ $]"; iPureIntro; by left|by apply shrblk_node_sized_b]]);
      try (simpl; destruct k; try done; apply rleaf_owned_s_sized);
      try (simpl; destruct k; [|done]; apply bi.exist_proper=> b; apply bi.sep_proper; [done|];
        destruct b; simpl; [apply rleaf_owned_s_sized|done]);
      last first.
    { destruct k as [m|]; [|done]. simpl. destruct c.
      - rewrite /opened_cnode. by rewrite IHo.
      - rewrite /opened_node. destruct p; try done. by rewrite IHo. }
    destruct k as [m|]; [|done]. simpl. destruct r as [|rs]; [done|]. rewrite /struct_node.
    destruct u; last first.
    { by rewrite (hmap_lastb_const (λ _ lt, ltype_own_ogcp o c false iv lt (Owned m))). }
    rewrite (fields_node_hmap_lastb (λ _ b lt, ltype_own_ogcp o c b iv lt (Owned m))) //.
    eapply hlast_prop_impl2; [|exact IH|by apply (tstruct_last_sized L)].
    intros 𝔅 lt H Hz p' r' d' g' tid' l'. have ? : Sized 𝔅 := Hz. by apply H.
  Qed.

  Lemma ltype_vown_sized {𝔄} `{!Sized 𝔄} v k (lt: lty 𝔄) r d g tid l :
    ltype_vown v k lt r d g tid l ⊣⊢ ltype_own k lt r d g tid l.
  Proof. apply ltype_own_gcp_sized. Qed.

  Lemma ltype_vown_nonleaf v k {𝔄} (lt: lty 𝔄) :
    lty_fatb lt = false → ltype_vown v k lt = ltype_own k lt.
  Proof. intros H. rewrite /ltype_vown /ltype_own. by rewrite ltype_own_gcp_nonleaf. Qed.

  (** ** The outer tokens of the opened nodes

      Outside the bodies of unique borrows ([o = false]), the interpretation is the one in a
      body ([o = true]) with the outer tokens of the opened nodes at the pattern
      ([otoks (lty_otoks lt p)], [ltype_own_ogcp_split]). *)

  Lemma otoks_concat_seq (f: nat → list (lft * list lkey)) {A} (es: list A) k :
    otoks (concat (f <$> seq k (length es))) ⊣⊢ [∗ list] j ↦ _ ∈ es, otoks (f (k + j)).
  Proof.
    induction es as [|e es IH] in k |- *; [done|].
    rewrite /= otoks_app IH Nat.add_0_r. f_equiv.
    apply big_sepL_proper=> j _ _. by rewrite Nat.add_succ_r.
  Qed.

  Lemma uniq_bnode_otoks {bk 𝔅} m κ' (ty: type 𝔅) T X child r tπ d g tid l :
    uniq_bnodeb bk m κ' ty (T ∗ X) child r tπ d g tid l ⊣⊢
      uniq_bnodeb bk m κ' ty T child r tπ d g tid l ∗ X.
  Proof.
    destruct r as [|[[l' r'] ξi]]; [by rewrite left_absorb|]. rewrite /uniq_bnodeb. iSplit.
    - iIntros "(%tπ' & $ & $ & $ & $ & $ & [$ $] & $)".
    - iIntros "[(%tπ' & $ & $ & $ & $ & $ & $ & $) $]".
  Qed.

  Lemma uniq_bnode_split {bk 𝔅} m κ' (ty: type 𝔅) {𝔄} (lt: lty 𝔄) p child r tπ d g tid l :
    uniq_bnodeb bk m κ' ty (oincl κ' p ∗ utok false lt p) child r tπ d g tid l ⊣⊢
      uniq_bnodeb bk m κ' ty (oincl κ' p ∗ utok true lt p) child r tπ d g tid l ∗
        otoks (lty_otoks lt p).
  Proof. by rewrite utok_true utok_false !uniq_bnode_otoks right_id. Qed.

  (** The keys of the fields of a union, field by field. *)
  Lemma ultys_otoks_big {𝔅l} (lts: hlist (λ 𝔅, option (lty 𝔅)) 𝔅l) ps :
    otoks (ultys_otoks lts ps) ⊣⊢ [∗ list] j ∈ fin_enum (length 𝔅l),
      otoks (match lts +!! j with
             | Some lt => lty_otoks lt (default PatLeaf (ps !! fin_to_nat j)) | None => [] end).
  Proof.
    revert ps. induction lts as [|𝔅 𝔅l ol lts IH]=> ps.
    { by rewrite /ultys_otoks /= otoks_nil. }
    rewrite ultys_otoks_cons otoks_app IH /= big_sepL_fmap.
    f_equiv; [by destruct ps, ol|]. apply big_sepL_proper=> k j _ /=. by destruct ps.
  Qed.

  Lemma ultys_otoks_big_nth {𝔅l} (lts: hlist (λ 𝔅, option (lty 𝔅)) 𝔅l) p :
    otoks (ultys_otoks lts (pat_struct p)) ⊣⊢ [∗ list] j ∈ fin_enum (length 𝔅l),
      otoks (match lts +!! j with Some lt => lty_otoks lt (pat_nth p j) | None => [] end).
  Proof. apply ultys_otoks_big. Qed.

  (** The outer tokens of the fields of an unfolded union. *)
  Lemma union_cnode_otoks UL {𝔅l} bk (f f': ∀ 𝔅, lty 𝔅 → ucfun (Σ:=Σ) 𝔅)
      (lts: hlist (λ 𝔅, option (lty 𝔅)) 𝔅l) Xs p r tπ d g tid l :
    HForall (λ _ ol, ∀ lt, ol = Some lt → ∀ bk' q r tπ d g tid l,
      f _ lt bk' q r tπ d g tid l ⊣⊢ f' _ lt bk' q r tπ d g tid l ∗ otoks (lty_otoks lt q)) lts →
    union_cnode UL bk (hmap (G:=λ 𝔅, option (ucfun 𝔅))
        (λ _ ol, match ol with Some lt => Some (f _ lt) | None => None end) lts) Xs p r tπ d g tid l ⊣⊢
      union_cnode UL bk (hmap (G:=λ 𝔅, option (ucfun 𝔅))
        (λ _ ol, match ol with Some lt => Some (f' _ lt) | None => None end) lts) Xs p r tπ d g tid l ∗
      otoks (ultys_otoks lts (pat_struct p)).
  Proof.
    intros Hf. destruct r as [|[rc rs]]; [by rewrite /= left_absorb|].
    set cs := hmap (G:=λ 𝔅, option (ucfun 𝔅))
      (λ _ ol, match ol with Some lt => Some (f _ lt) | None => None end) lts.
    set cs' := hmap (G:=λ 𝔅, option (ucfun 𝔅))
      (λ _ ol, match ol with Some lt => Some (f' _ lt) | None => None end) lts.
    have Hpat : hcmap (λ _ oc, bool_decide (is_Some oc)) cs = hcmap (λ _ oc, bool_decide (is_Some oc)) cs'.
    { apply ucs_pat_ext. intros j. rewrite /cs /cs' !hmap_hlookup. by destruct (lts +!! j). }
    have Hj : ∀ j bk' q or tπ' l', uchild (cs +!! j) bk' q or tπ' d g tid l' ⊣⊢
        uchild (cs' +!! j) bk' q or tπ' d g tid l' ∗
          otoks (match lts +!! j with Some lt => lty_otoks lt q | None => [] end).
    { intros j bk' q or tπ' l'. rewrite /cs /cs' !hmap_hlookup /uchild.
      destruct (lts +!! j) as [lt|] eqn:Ej, or; rewrite ?otoks_nil ?right_id ?left_absorb //.
      by apply (HForall_hlookup _ _ j Hf lt Ej). }
    rewrite /union_cnode Hpat ultys_otoks_big_nth. setoid_rewrite Hj.
    iSplit.
    - iIntros "(% & % & %γ & %fbs & %tπs & % & % & S & B & F)".
      iDestruct (big_sepL_sep with "F") as "[F T]". iFrame "T".
      iSplit; [done|]. iSplit; [done|]. iExists γ, fbs, tπs. by iFrame.
    - iIntros "[(% & % & %γ & %fbs & %tπs & % & % & S & B & F) T]".
      iSplit; [done|]. iSplit; [done|]. iExists γ, fbs, tπs. iFrame "S B".
      iSplit; [done|]. iSplit; [done|]. iApply big_sepL_sep. by iFrame.
  Qed.

  Local Lemma fields_bnode_split {iv: bool} {bk 𝔅l} (lts: hlist lty 𝔅l) (f: bool → bool) m offsets ps rs tπs
      d g tid l :
    HForall (λ 𝔅 lt, ∀ v p r tπ d g tid l,
      ltype_obownb bk false false v iv lt m p r tπ d g tid l ⊣⊢
        ltype_obownb bk true false v iv lt m p r tπ d g tid l ∗ otoks (lty_otoks lt p)) lts →
    fields_bnode offsets (hmap_lastb (λ _ b lt, ltype_obownb bk false false (f b) iv lt m) true lts)
      ps rs tπs d g tid l ⊣⊢
    fields_bnode offsets (hmap_lastb (λ _ b lt, ltype_obownb bk true false (f b) iv lt m) true lts)
      ps rs tπs d g tid l ∗ otoks (ltys_otoks lts ps).
  Proof.
    induction 1 as [|𝔅 𝔅l lt lts Hlt _ IH] in offsets, ps, rs, tπs |- *.
    { destruct tπs; rewrite /= ltys_otoks_nil otoks_nil right_id //. }
    destruct offsets as [|o0 offsets], tπs as [|tπ0 tπs]; cbn [fields_bnode hmap_lastb];
      try by rewrite left_absorb.
    rewrite Hlt IH ltys_otoks_cons otoks_app.
    iSplit; [iIntros "[[$ $] [$ $]]"|iIntros "[[$ $] [$ $]]"].
  Qed.

  Lemma ltype_obown_split {iv: bool} {bk 𝔄} v (lt: lty 𝔄) m p r tπ d g tid l :
    ltype_obownb bk false false v iv lt m p r tπ d g tid l ⊣⊢
      ltype_obownb bk true false v iv lt m p r tπ d g tid l ∗ otoks (lty_otoks lt p).
  Proof.
    revert bk iv v m p r tπ d g tid l.
    induction 𝔄, lt as [𝔄 ty|𝔄 ty α|𝔄 lt κ IH|𝔄 n lt IH|𝔄l L u lts IH|𝔄 ltc α IHc|𝔄l EL tyl i lt IH|𝔄 lt κ IH|𝔄 ty|𝔄 lt κ IH|𝔄 ty|𝔄 lte IHe|𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2|𝔄 n Hn ty lt IH|𝔄l UL tyl ults IHu|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX]
      using lty_ind'; intros bk iv v m p r tπ d g tid l;
      try (by rewrite /= otoks_nil right_id).
    - rewrite /=. apply (uniq_bnode_split _ _ _ lt (pat_uniq p)).
    - destruct r as [|[[l' bs] r']]; [by rewrite /= left_absorb|].
      rewrite /= /own_bnodeb. setoid_rewrite IH. iSplit; [iIntros "(%tπ' & $ & $ & $ & $ & $ & $ & $ & $ & $)"|
        iIntros "[(%tπ' & $ & $ & $ & $ & $ & $ & $ & $) $]"].
    - destruct r as [|rs]; [by rewrite /= left_absorb|].
      rewrite lty_otoks_struct /= /struct_bnodeb.
      setoid_rewrite (fields_bnode_split lts (λ b, v && (u && b)) m);
        [|eapply HForall_impl; [|exact IH]; intros ?? H; intros; apply H].
      iSplit; [iIntros "(%tπs & %bs & $ & [$ $] & $)"|iIntros "[(%tπs & %bs & $ & $ & $) $]"].
    - destruct r as [|s]; [by rewrite /= left_absorb|]. rewrite /= /sum_bnodeb.
      destruct (psum_proj i s); [|by rewrite left_absorb]. setoid_rewrite IH.
      iSplit; [iIntros "(%b1 & %b2 & %tπ' & $ & $ & $ & $)"|
        iIntros "[(%b1 & %b2 & %tπ' & $ & $ & $) $]"].
    - destruct r as [|es]; [by rewrite /= left_absorb|]. rewrite /= /array_bnode /elems_bnode.
      setoid_rewrite IH. setoid_rewrite big_sepL2_sep. iSplit.
      + iIntros "(% & %tπs & $ & $ & X)". subst n.
        rewrite big_sepL2_const_sepL_l. iDestruct "X" as "[_ X]".
        rewrite (otoks_concat_seq _ es 0) /=. by iFrame.
      + iIntros "[(% & %tπs & $ & B) X]". subst n.
        iEval (rewrite (otoks_concat_seq _ es 0) /=) in "X".
        iDestruct (big_sepL2_length with "B") as %Hl. iFrame. rewrite big_sepL2_const_sepL_l.
        by iFrame.
    - destruct r as [|es]; [by rewrite /= left_absorb|]. rewrite /= /concat_bnode.
      setoid_rewrite IH1. setoid_rewrite IH2. rewrite otoks_app.
      iSplit; [iIntros "($ & %tπ1 & %tπ2 & $ & [$ $] & [$ $])"|
        iIntros "[($ & %tπ1 & %tπ2 & $ & $ & $) [$ $]]"].
    - destruct r as [|rs]; [by rewrite /= left_absorb|]. rewrite /= /asslice_bnode IH.
      iSplit; [iIntros "([$ $] & $)"|iIntros "[($ & $) $]"].
    - rewrite lty_otoks_union. cbn [ltype_obownb].
      apply (union_cnode_otoks UL _ (λ _ lt bk', ltype_obownb bk' false false false false lt m)
        (λ _ lt bk', ltype_obownb bk' true false false false lt m)).
      eapply HForall_impl; [|exact IHu]. intros 𝔅 ol H lt Hol. intros. by apply H.
    - rewrite /= /opened_bnode. destruct p as [| | | | | | |κo' κl' p']; try by rewrite left_absorb.
      rewrite IHo otoks_cons lft_open_m_split.
      iSplit; [iIntros "[[$ $] [$ $]]"|iIntros "[[$ $] [$ $]]"].
    - destruct r as [|es]; [by rewrite /= left_absorb|]. rewrite /= /asarray_bnode IHa.
      iSplit; [iIntros "($ & $ & $)"|iIntros "[($ & $) $]"].
    - (* SumAnyLty: its payloads have no opened nodes *)
      rewrite [lty_otoks (SumAnyLty _ _) _]/= otoks_nil right_id.
      sumany_case r j r' IHs IHj. iSplit.
      + iIntros "(%b1 & %b2 & %tπ' & % & R & %Ho & C)". iExists b1, b2, tπ'.
        iEval (rewrite IHj Ho otoks_nil right_id) in "C". by iFrame.
      + iIntros "(%b1 & %b2 & %tπ' & % & R & %Ho & C)". iExists b1, b2, tπ'.
        rewrite IHj Ho otoks_nil right_id. by iFrame.
    - (* SliceAtLty: the focused element holds the tokens *)
      rewrite /= (sliceat_bnode_sep _ _ _ (ltype_obownb bk true false false iv ltX m (pat_nth p 1))
        (otoks (lty_otoks ltX (pat_nth p 1)))) //.
  Qed.

  Lemma ltype_own_owned_split {iv: bool} {𝔄} v (lt: lty 𝔄) m p r d g tid l :
    ltype_own_ogcp false false v iv lt (Owned m) p r d g tid l ⊣⊢
      ltype_own_ogcp true false v iv lt (Owned m) p r d g tid l ∗ otoks (lty_otoks lt p).
  Proof.
    rewrite !ltype_own_bown. setoid_rewrite ltype_obown_split.
    iSplit; [iIntros "[%tπ [A $]]"; by iExists tπ|iIntros "[[%tπ A] $]"; by iExists tπ].
  Qed.

End ltype_lemmas.

(** * Inclusion and equality of place types *)

Section ltype_incl.
  Context `{!typeG Σ}.

  Definition ltype_incl' (k: bor_kind) {𝔄} (r1 r2: prfn 𝔄) (lt1 lt2: lty 𝔄) : iProp Σ :=
    □ ∀ d g tid l,
      match k with
      | Owned _ => ltype_own k lt1 r1 d g tid l ={⊤}=∗ ltype_own k lt2 r2 d g tid l
      | Uniq _ _ => ltype_own k lt1 r1 d g tid l -∗ ltype_own k lt2 r2 d g tid l
      end.

  Definition ltype_incl'_core (k: bor_kind) {𝔄} (r1 r2: prfn 𝔄) (lt1 lt2: lty 𝔄) : iProp Σ :=
    □ ∀ d g tid l,
      match k with
      | Owned _ => ltype_own_core k lt1 r1 d g tid l ={⊤}=∗ ltype_own_core k lt2 r2 d g tid l
      | Uniq _ _ => ltype_own_core k lt1 r1 d g tid l -∗ ltype_own_core k lt2 r2 d g tid l
      end.

  (** As in RefinedRust, inclusion also requires inclusion of the cores. In
      addition, the denotations of the refinements must agree. *)
  Definition ltype_incl (k: bor_kind) {𝔄} (r1 r2: prfn 𝔄) (lt1 lt2: lty 𝔄) : iProp Σ :=
    ⌜lty_size lt1 = lty_size lt2 ∧ prfn_den r1 = prfn_den r2⌝ ∗
    ltype_incl' k r1 r2 lt1 lt2 ∗ ltype_incl'_core k r1 r2 lt1 lt2.

  Definition ltype_eq (k: bor_kind) {𝔄} (r1 r2: prfn 𝔄) (lt1 lt2: lty 𝔄) : iProp Σ :=
    ltype_incl k r1 r2 lt1 lt2 ∗ ltype_incl k r2 r1 lt2 lt1.

  Global Instance ltype_incl_persistent k {𝔄} (r1 r2: prfn 𝔄) lt1 lt2 :
    Persistent (ltype_incl k r1 r2 lt1 lt2).
  Proof. destruct k; apply _. Qed.
  Global Instance ltype_eq_persistent k {𝔄} (r1 r2: prfn 𝔄) lt1 lt2 :
    Persistent (ltype_eq k r1 r2 lt1 lt2) := _.

End ltype_incl.

(** * Unfolding equations in [Owned] mode *)

Section unfold.
  Context `{!typeG Σ}.

  (** ** Structs *)

  (** The same at a byte state: the fields at constant byte states, their frozen bytes. *)
  Lemma fields_ofty_bown {iv: bool} {ob} c m {𝔄l} offsets (tyl: typel 𝔄l) (xs: plist (~~) 𝔄l) fbss d g tid l :
    fields_bnode offsets (hmap (λ _ lt, ltype_obown ob c false iv lt m) (hmap (λ _ ty, OfTy ty) tyl))
      (hcmap (λ _ lt, lty_pat lt) (hmap (λ _ ty, OfTy ty) tyl))
      (pmap (G:=λ 𝔅, (place_rfn 𝔅 + prfn_struct 𝔅)%type) (λ _ x, inl (PlaceIn x)) xs)
      ((λ fb, λ _: proph_asn, bt_leaf fb) <$> fbss) d g tid l ⊣⊢
    fields_bytes_frz l offsets tyl xs fbss ∗ ▷^m ty_gho_own (fields_ty tyl) xs d g tid.
  Proof.
    revert offsets fbss. induction tyl as [|𝔄 𝔄l ty tyl IH]; intros offsets fbss; simpl.
    - destruct fbss; simpl; iSplit; try (iIntros "%H"; done);
        try (iIntros "_"; iSplit; [done|by iApply bi.laterN_intro]); by iIntros "[% _]".
    - destruct offsets as [|o offsets], fbss as [|fb fbss]; simpl;
        try (iSplit; [by iIntros "[]"|by iIntros "[[] _]"]).
      destruct xs as [x xs]. rewrite IH bi.laterN_sep /bleaf /ofty_rel_bb /ofty_owned_atb /=. iSplit.
      + iIntros "[(%bπ & %Ht & %y & %fb' & -> & %Hb & B & G) [Bs Gs]]".
        rewrite (_: fb' = fb); [iFrame|]. pose proof (Ht inhabitant) as Ht'. rewrite Hb in Ht'. by injection Ht' as ->.
      + iIntros "[[B Bs] [G Gs]]". iFrame. iExists (λ _, fb). iSplit; [done|].
        iSplit; [done|]. iPureIntro. by intros.
  Qed.

  Lemma fields_ofty_bown_const {iv: bool} {ob} c m {𝔄l} offsets (tyl: typel 𝔄l) (xs: plist (~~) 𝔄l) bπs d g tid l :
    fields_bnode offsets (hmap (λ _ lt, ltype_obown ob c false iv lt m) (hmap (λ _ ty, OfTy ty) tyl))
      (hcmap (λ _ lt, lty_pat lt) (hmap (λ _ ty, OfTy ty) tyl))
      (pmap (G:=λ 𝔅, (place_rfn 𝔅 + prfn_struct 𝔅)%type) (λ _ x, inl (PlaceIn x)) xs)
      bπs d g tid l -∗ ⌜∃ fbss, bπs = (λ fb, λ _: proph_asn, bt_leaf fb) <$> fbss⌝.
  Proof.
    revert offsets bπs. induction tyl as [|𝔄 𝔄l ty tyl IH]; intros offsets bπs; simpl.
    - iIntros "->". by iExists [].
    - destruct offsets as [|o offsets], bπs as [|bπ bπs]; simpl; try by iIntros "[]".
      destruct xs as [x xs]. iIntros "[(%bπ' & %Ht & %y & %fb & _ & %Hb & _) F]".
      iDestruct (IH with "F") as %[fbss ->]. iPureIntro. exists (fb :: fbss). simpl. f_equal.
      fun_ext=> π. by rewrite Ht Hb.
  Qed.

  (** ** Sums *)

  Lemma enum_gho_own_pinj {EL 𝔄l} i (tyl: typel 𝔄l) x0 d g tid :
    ty_gho_own (enum_ty EL tyl) (pinj i x0) d g tid ⊣⊢ ty_gho_own (tyl +!! i) x0 d g tid.
  Proof. rewrite [ty_gho_own (enum_ty EL tyl)]/ty_gho_own /enum_ty /=. by rewrite to_xsum_pinj. Qed.

  (** The bytes of an enum at variant [i]: the rest of the bytes and the payload (the
      discriminator may read the payload at niches: its reads are plain bytes there,
      [enum_ly_valid]). *)
  Lemma cbytes_sum {EL 𝔄l} (ty: type (enumₛ EL 𝔄l)) i
      (tyi: type (𝔄l !!ₗ i)) y l :
    cbytes ty (pinj i y) l ⊣⊢ enum_rest EL 𝔄l i l ∗ cbytes tyi y (l +ₗ enum_offset EL 𝔄l i).
  Proof.
    have Hcells : ∀ fv, ty.(ty_fval) (pinj i y) = Some fv →
      ∃ fv', tyi.(ty_fval) y = Some fv' ∧
        ∀ l, gcells l (ty_mty ty) fv ⊣⊢ gcells (l +ₗ enum_offset EL 𝔄l i) (ty_mty tyi) fv'.
    { intros fv. rewrite -!ty_fval_eq -!ty_mty_eq syn_fval_pinj.
      destruct (syn_fval y) as [fv'|]; [|done]. intros [= <-]. exists fv'. split; [done|].
      intros l0. destruct (enum_vars_lookup EL 𝔄l i) as [tg Hv].
      rewrite syn_mty_enum gcells_enum Nat2Z.id Hv. done. }
    rewrite /cbytes /enum_rest. iSplit.
    - iIntros "B". iDestruct (bytes_own_aligned with "B") as %Hal. rewrite ty_align_eq in Hal.
      have Hal' : thin_ptr_aligned (l +ₗ enum_offset EL 𝔄l i) (ty_align tyi).
      { rewrite ty_align_eq. by apply thin_ptr_aligned_enum_payload. }
      have Hal0 : thin_ptr_aligned l (ty_align ty) by rewrite ty_align_eq.
      rewrite (bytes_own_fbytes ty l _ Hal0) (bytes_own_fbytes tyi _ y Hal'). setoid_rewrite ty_fbytes_syn.
      iDestruct "B" as "(%R & %fbs & %fv & Hfbs & (%Hfb & %HR & %Hfv) & C)". apply syn_fbytes_enum in Hfb.
      destruct Hfb as (b1 & fp & b2 & -> & Hr & Hp).
      destruct (Hcells fv Hfv) as (fv' & Hfv' & Hc). rewrite Hc.
      destruct Hr as (H1 & H2 & Hd). have Hlp := syn_fbytes_length _ _ _ Hp.
      iDestruct (enum_wit_gfbytes EL 𝔄l with "Hfbs") as "[Hfbs #W]".
      { rewrite !length_app !length_fmap Hlp. lia. }
      rewrite !gfbytes_app !gfbytes_bytes !length_fmap.
      iDestruct "Hfbs" as "(B1 & Bp & B2)".
      rewrite H1 Hlp shift_thin_ptr_assoc_nat.
      iSplitL "B1 B2"; [iExists b1, b2; iFrame "B1 B2 W"; by iPureIntro|].
      iExists R, fp, fv'. iFrame "Bp C". by iPureIntro.
    - iIntros "((%b1 & %b2 & B1 & B2 & %Hr & %Hal & _) & B)".
      have Hal' : thin_ptr_aligned (l +ₗ enum_offset EL 𝔄l i) (ty_align tyi).
      { rewrite ty_align_eq. by apply thin_ptr_aligned_enum_payload. }
      have Hal0 : thin_ptr_aligned l (ty_align ty) by rewrite ty_align_eq.
      rewrite (bytes_own_fbytes ty l _ Hal0).
      iDestruct (bytes_own_fbytes tyi _ y Hal' with "B") as "(%R & %fp & %fv' & Bp & (%Hp & %HR & %Hfv') & C)".
      rewrite ty_fbytes_syn in Hp. setoid_rewrite ty_fbytes_syn.
      have Hr' := Hr. destruct Hr' as (H1 & H2 & Hd). have Hlp := syn_fbytes_length _ _ _ Hp.
      have [fv Hfv] : is_Some (ty.(ty_fval) (pinj i y)).
      { rewrite -!ty_fval_eq syn_fval_pinj. rewrite -!ty_fval_eq in Hfv'. rewrite Hfv'. by eexists. }
      destruct (Hcells fv Hfv) as (fv'' & Hfv'' & Hc). rewrite Hfv' in Hfv''. injection Hfv'' as <-.
      iExists R, ((inr <$> b1) ++ fp ++ (inr <$> b2)), fv.
      rewrite !gfbytes_app !gfbytes_bytes !length_fmap H1 Hlp shift_thin_ptr_assoc_nat Hc.
      iFrame "B1 Bp B2 C". iPureIntro. split_and!; [|done|done]. apply syn_fbytes_enum.
      by exists b1, fp, b2.
  Qed.

  (** The frozen bytes of an enum at variant [i]: the rest of the bytes (plain, before and
      after the payload) and the payload, a slice of [fbs]. *)
  (** Reading the discriminant of an enum from its owned bytes ([GetDiscr] reads the plain
      bytes at the reads of the discriminator, possibly in the payload). *)
  Lemma wp_get_discr_cbytes {EL 𝔄l} E (ty: type (enumₛ EL 𝔄l)) (i: fin (length 𝔄l)) y l Φ :
    cbytes ty (pinj i y) l -∗
    (cbytes ty (pinj i y) l -∗ Φ (MLitV (VInt (Z.of_nat (fin_to_nat i))))) -∗
    WP GetDiscr (syn_mty (enumₛ EL 𝔄l)) (MLit (VPtr l)) @ E {{ Φ }}.
  Proof.
    rewrite /cbytes. iIntros "B HΦ". iDestruct (bytes_own_aligned with "B") as %Hal0.
    have Hal : thin_ptr_aligned l (syn_align (enumₛ EL 𝔄l)) by rewrite -(ty_align_eq ty).
    rewrite (bytes_own_fbytes ty l _ Hal0).
    iDestruct "B" as "(%R & %fbs & %fv & Hfbs & (%Hfb & %HR & %Hfv) & C)".
    iApply (wp_get_discr_fbytes with "Hfbs"); [done|by eapply ty_fbytes_discr|].
    iIntros "Hfbs". iApply "HΦ". iExists R, fbs, fv. iFrame. by iPureIntro.
  Qed.

  Lemma bytes_frz_sum {EL 𝔄l} (ty: type (enumₛ EL 𝔄l)) i (tyi: type (𝔄l !!ₗ i)) y l fbs :
    bytes_frz ty l (pinj i y) fbs -∗
      (enum_rest_at EL 𝔄l i l (fb_erase <$> take (enum_offset EL 𝔄l i) fbs)
        (fb_erase <$> drop (enum_offset EL 𝔄l i + syn_bsize (𝔄l !!ₗ i)) fbs) ∗
       bytes_frz tyi (l +ₗ enum_offset EL 𝔄l i) y
        (list_slice (enum_offset EL 𝔄l i) (syn_bsize (𝔄l !!ₗ i)) fbs)) ∗
      (enum_rest_at EL 𝔄l i l (fb_erase <$> take (enum_offset EL 𝔄l i) fbs)
        (fb_erase <$> drop (enum_offset EL 𝔄l i + syn_bsize (𝔄l !!ₗ i)) fbs) ∗
       bytes_frz tyi (l +ₗ enum_offset EL 𝔄l i) y
        (list_slice (enum_offset EL 𝔄l i) (syn_bsize (𝔄l !!ₗ i)) fbs) -∗
       bytes_frz ty l (pinj i y) fbs).
  Proof.
    have Hcells : ∀ fv, ty.(ty_fval) (pinj i y) = Some fv →
      ∃ fv', tyi.(ty_fval) y = Some fv' ∧
        ∀ l, gcells l (ty_mty ty) fv ⊣⊢ gcells (l +ₗ enum_offset EL 𝔄l i) (ty_mty tyi) fv'.
    { intros fv. rewrite -!ty_fval_eq -!ty_mty_eq syn_fval_pinj.
      destruct (syn_fval y) as [fv'|]; [|done]. intros [= <-]. exists fv'. split; [done|].
      intros l0. destruct (enum_vars_lookup EL 𝔄l i) as [tg Hv].
      rewrite syn_mty_enum gcells_enum Nat2Z.id Hv. done. }
    rewrite /bytes_frz. iIntros "[%Hal (%R & %fv & Hfbs & (%Hfb & %HR & %Hfv) & C)]".
    rewrite ty_align_eq in Hal. have Hal' := thin_ptr_aligned_enum_payload EL 𝔄l i l Hal.
    have Hfb' := Hfb. rewrite ty_fbytes_syn syn_fbytes_enum in Hfb'.
    destruct Hfb' as (b1 & fp & b2 & -> & Hr & Hp).
    destruct (Hcells fv Hfv) as (fv' & Hfv' & Hc).
    have Hr' := Hr. destruct Hr' as (H1 & H2 & Hd). have Hlp := syn_fbytes_length _ _ _ Hp.
    iDestruct (enum_wit_gfbytes EL 𝔄l with "Hfbs") as "[Hfbs #W]".
    { rewrite !length_app !length_fmap Hlp. lia. }
    set o := enum_offset EL 𝔄l i in H1 Hc |- *. set n := syn_bsize (𝔄l !!ₗ i) in Hlp |- *.
    have Ht : take o ((inr <$> b1) ++ fp ++ (inr <$> b2)) = inr <$> b1.
    { rewrite take_app_length' //. by rewrite length_fmap. }
    have Hdr : drop (o + n) ((inr <$> b1) ++ fp ++ (inr <$> b2)) = inr <$> b2.
    { rewrite -drop_drop drop_app_length'; [|by rewrite length_fmap].
      by rewrite drop_app_length'. }
    have Hs : list_slice o n ((inr <$> b1) ++ fp ++ (inr <$> b2)) = fp.
    { rewrite /list_slice drop_app_length'; [|by rewrite length_fmap].
      rewrite take_app_length' //. }
    rewrite Ht Hdr Hs !fb_erase_plain.
    iEval (rewrite !gfbytes_app !gfbytes_bytes !length_fmap H1 Hlp shift_thin_ptr_assoc_nat) in "Hfbs".
    iDestruct "Hfbs" as "(B1 & Bp & B2)". iEval (rewrite Hc) in "C".
    iSplitL "B1 B2 Bp C".
    - iSplitL "B1 B2"; [iFrame "B1 B2 W"; by iPureIntro|].
      iSplit; [by rewrite ty_align_eq|].
      iExists R, fv'. iFrame "Bp C". iPureIntro. split_and!; [|done|done].
      by rewrite ty_fbytes_syn.
    - iIntros "[(B1 & B2 & _) [_ (%R' & %fv'' & Bp & (_ & _ & %Hfv'') & C)]]".
      rewrite Hfv' in Hfv''. injection Hfv'' as <-. iSplit; [by rewrite ty_align_eq|].
      iExists R, fv. iEval (rewrite Hc). iFrame "C".
      iEval (rewrite !gfbytes_app !gfbytes_bytes !length_fmap H1 Hlp shift_thin_ptr_assoc_nat).
      by iFrame.
  Qed.

  Lemma bytes_grd_sum {EL 𝔄l} G n (ty: type (enumₛ EL 𝔄l)) i (tyi: type (𝔄l !!ₗ i)) y l :
    bytes_grd G (↑NllftG) n ty l (pinj i y) -∗
      enum_rest_grd G n EL 𝔄l i l ∗ bytes_grd G (↑NllftG) n tyi (l +ₗ enum_offset EL 𝔄l i) y.
  Proof.
    iIntros "(%Hv & %fbs & #G)".
    iDestruct (guards_weaken_rhs_wand _ _ _ _ (_ ∗ _) with "G []") as "#G'".
    { iIntros "!> Fz". iApply (bytes_frz_sum _ i tyi with "Fz"). }
    iSplit.
    - iExists _, _. iApply (guards_weaken_rhs_sep_l with "G'").
    - iSplit; [iPureIntro; eapply ptr_valid_range_shift; [done|]; rewrite !ty_bsize_eq; apply enum_offset_bound|].
      iExists _. iApply (guards_weaken_rhs_sep_r with "G'").
  Qed.

  Lemma enum_rest_grd_later_mono G n n' EL 𝔄l i l :
    n ≤ n' → enum_rest_grd G n EL 𝔄l i l -∗ enum_rest_grd G n' EL 𝔄l i l.
  Proof.
    iIntros (?) "(%b1 & %b2 & #G)". iExists b1, b2. by iApply (lguards_weaken_later with "G").
  Qed.

  (** ** Unions ([design_docs/unions.md], §5.2, §5.3) *)

  (** A guard of the bytes of a union with a [Some] entry [i] gives a guard of the bytes of
      the entry (as [bytes_grd_sum]). *)
  Lemma bytes_grd_union {UL 𝔄l} G n (ty: type (unionₛ UL 𝔄l)) i (tyi: type (𝔄l !!ₗ i)) x y l :
    x.2 -!! i = Some y →
    bytes_grd G (↑NllftG) n ty l x -∗ bytes_grd G (↑NllftG) n tyi (l +ₗ union_offset UL 𝔄l i) y.
  Proof.
    iIntros (Hy) "(%Hv & %fbs & #G)".
    iDestruct (guards_weaken_rhs_wand _ _ _ _ (bytes_frz tyi _ y _) with "G []") as "#G'".
    { iIntros "!> Fz". iApply (bytes_frz_union_field _ i tyi with "Fz"). done. }
    iSplit; [iPureIntro; eapply ptr_valid_range_shift; [done|]; rewrite !ty_bsize_eq; apply union_offset_bound|].
    iExists _. iApply "G'".
  Qed.

  (** The facts and the block of the root at the metadata [pm] of the pointee (they only depend
      on its metadata; for the nodes of owned pointers in the owned part of a context,
      [pctx_gown] of [typing/lpath.v]). *)
  Definition syn_msize (𝔄: syn_type) (pm: ptr_meta) : nat :=
    match 𝔄 with
    | sliceₛ 𝔅 => ((if pm is PMLen n then n else 0) * syn_bsize 𝔅)%nat
    | gstructₛ L u 𝔄l => if u then mty_size (lm_vmty (syn_meta (gstructₛ L u 𝔄l)) pm)
        else syn_bsize (gstructₛ L u 𝔄l)
    | pcellₛ lm => mty_size (lm_vmty (syn_meta (pcellₛ lm)) pm)
    | uninit_lmₛ lm => mty_size (lm_vmty (syn_meta (uninit_lmₛ lm)) pm)
    | dynₛ 𝔐 => mty_size (lm_vmty (syn_meta (dynₛ 𝔐)) pm)
    | 𝔄' => syn_bsize 𝔄'
    end.

  Lemma syn_vbsize_msize {𝔄} (x: ~~𝔄) : syn_vbsize x = syn_msize 𝔄 (syn_pmeta x).
  Proof. by destruct 𝔄. Qed.

  Lemma syn_msize_sized 𝔄 pm : syn_sized 𝔄 → syn_msize 𝔄 pm = syn_bsize 𝔄.
  Proof.
    intros Hs. destruct 𝔄; try done; first [by apply syn_sized_slice in Hs|idtac];
      simpl; try (destruct b; [|done]);
      move: Hs; rewrite /syn_bsize /syn_mty /syn_sized /=; match goal with |- _ → mty_size (lm_vmty ?m _) = _ => by destruct m end.
  Qed.

  (** The size at a metadata of the kind of the pointers to [𝔄] is that of the value-dependent
      MiniRust type (for a valid pointee, [syn_vsized]). *)
  Lemma syn_msize_vmty 𝔄 pm :
    syn_vsized 𝔄 → pm_kind pm = syn_kind 𝔄 → syn_msize 𝔄 pm = mty_size (lm_vmty (syn_meta 𝔄) pm).
  Proof.
    intros Hv Hk. destruct 𝔄; try done.
    - by match goal with b: bool |- _ => destruct b end.
    - match goal with |- context [sliceₛ ?𝔅] => move: Hv Hk; rewrite /= /slice_meta;
        rewrite /syn_sized /syn_bsize /syn_mty; destruct (syn_meta 𝔅) as [em| | | |] end;
        [|done..]. intros _.
      destruct pm as [|n|]; [done| |done]. intros _. cbn [lm_vmty]. by rewrite mty_size_array.
  Qed.

  (** MiniRust's [ComputeSize] ([SizeOfOp]) of the layout of [𝔄] ([lm_strategy]), at the
      metadata [pm] of a pointer to a valid pointee: the size [syn_msize 𝔄 pm] and the alignment
      ([design_docs/nested-box-slice-places.md]). *)
  Lemma ls_size_align_msize vtl 𝔄 pm l :
    syn_vsized 𝔄 → pm_kind pm = syn_kind 𝔄 → syn_kind 𝔄 ≠ MKVtable → ptr_valid_range l (syn_msize 𝔄 pm) →
    ls_size_align vtl (lm_strategy (syn_meta 𝔄)) (pm_mval pm) = Some (syn_msize 𝔄 pm, syn_align 𝔄).
  Proof.
    intros Hv Hk Hnd Hr. rewrite (syn_msize_vmty 𝔄 pm) // in Hr |- *.
    rewrite ls_size_align_lm;
      [|by rewrite -syn_kind_meta|by apply syn_kind_nodyn|by eapply lm_vmty_invalid_size].
    by rewrite /syn_align /syn_mty lm_align_mty.
  Qed.

  Definition oroot_okm (𝔄: syn_type) (l: thin_ptr) (pm: ptr_meta) : Prop :=
    ptr_valid_range l (syn_msize 𝔄 pm) ∧
    (syn_sized 𝔄 ∨ syn_kind 𝔄 ≠ MKThin ∧ pm_valid pm ∧
      thin_ptr_aligned l (mty_align (lm_vmty (syn_meta 𝔄) pm)) ∧ syn_vsized 𝔄) ∧
    pm_kind pm = syn_kind 𝔄.
  Definition oroot_frm (𝔄: syn_type) (n: nat) (pm: ptr_meta) (l: thin_ptr) : iProp Σ :=
    freeable_sz (if syn_sized 𝔄 then n else syn_msize 𝔄 pm) (syn_msize 𝔄 pm) (syn_malign 𝔄 pm) l ∗
      ▷ pm_vtable_own pm.
  Global Typeclasses Opaque oroot_frm.

  Lemma oroot_ok_m {𝔄} l (x: ~~𝔄) : oroot_ok l x ↔ oroot_okm 𝔄 l (syn_pmeta x).
  Proof. rewrite /oroot_ok /oroot_okm /syn_vmty syn_vbsize_msize syn_kind_pmeta. naive_solver. Qed.
  Lemma oroot_fr_m {𝔄} n (x: ~~𝔄) l : oroot_fr n x l = oroot_frm 𝔄 n (syn_pmeta x) l.
  Proof. by rewrite /oroot_fr /oroot_frm /oroot_blk syn_vbsize_msize. Qed.


  Lemma oroot_val_sized {𝔄} `{!Sized 𝔄} (x: ~~𝔄) l : ptr_value l (syn_pmeta x) = VPtr l.
  Proof. rename select (Sized 𝔄) into Hs. by rewrite syn_pmeta_sized. Qed.

  (** For an unsized pointee, the facts of [own_ty]. *)
  (** The pointee of a box is at a valid pointer for its value. *)
  Lemma oroot_ok_ty_vvalid {𝔄} (ty: type 𝔄) l (x: ~~𝔄) : oroot_ok l x → ty_vvalid ty l x.
  Proof.
    intros [Hl Hk]. apply ty_vvalid_intro_vbsize; [|done|].
    - destruct Hk as [?|(_ & _ & _ & ?)]; [by apply syn_vsized_sized|done].
    - destruct Hk as [Hs|(_ & ? & _)]; [|done]. have ? : Sized 𝔄 := Hs. by rewrite syn_pmeta_sized.
  Qed.

  Lemma oroot_ok_vvalid {𝔄} (ty: type 𝔄) l (x: ~~𝔄) :
    ty_vsize ty x = syn_vbsize x →
    oroot_ok l x ↔ ty_vvalid ty l x ∧
      (syn_sized 𝔄 ∨ syn_kind 𝔄 ≠ MKThin ∧ thin_ptr_aligned l (mty_align (ty_vmty ty x))).
  Proof.
    intros Hsz. split.
    - intros Hok. split; [by apply oroot_ok_ty_vvalid|].
      destruct Hok as [_ [?|(? & _ & ? & _)]]; [by left|right; split; [done|by rewrite -ty_vmty_eq]].
    - intros [Hv Hk]. have Hvs := ty_vvalid_vsized ty l x Hv. have Hpm := ty_vvalid_pm_valid ty l x Hv.
      split; [by apply (ty_vvalid_vbsize ty)|].
      destruct Hk as [?|[? Hal]]; [by left|right; split_and!; [done|done| |done]].
      by rewrite (ty_vmty_eq ty).
  Qed.

  Lemma oroot_fr_own_blk {𝔄} n (ty: type 𝔄) (x: ~~𝔄) l :
    ty_vsize ty x = syn_vbsize x →
    oroot_fr n x l = (freeable_sz (own_blk n ty x) (ty_vsize ty x) (own_al ty x) l ∗
      ▷ pm_vtable_own (syn_pmeta x))%I.
  Proof. intros Hsz. by rewrite /oroot_fr /oroot_blk /own_blk /own_al /syn_malign Hsz -(ty_vmty_eq ty) ty_align_eq. Qed.

  (** Root bytes are at the size of their value ([syn_vbsize]; a slice of unsized elements has
      no bytes). *)
  Lemma vbytes_own_vsize {𝔄} (ty: type 𝔄) l x : vbytes_own ty l x -∗ ⌜ty_vsize ty x = syn_vbsize x⌝.
  Proof.
    iIntros "B". destruct (decide (syn_sized 𝔄)) as [Hs|Hs].
    { iPureIntro. have ?: Sized 𝔄 := Hs. by rewrite ty_vsize_sized syn_vbsize_sized // ty_bsize_eq. }
    destruct (syn_unsized _ Hs) as [[𝔅 ->]|[[m ->]|[(H & 𝔄l & ->)|[[m ->]|[𝔐 ->]]]]];
      [|iPureIntro; by rewrite /ty_vsize -ty_vmty_eq..].
    destruct (decide (syn_sized 𝔅)) as [H𝔅|H𝔅].
    - iPureIntro. by rewrite /ty_vsize -ty_vmty_eq syn_vmty_slice // mty_size_array.
    - iExFalso. iDestruct "B" as (fv _ _ R fbs) "(_ & [%Hrep %HR] & _)".
      move: Hrep. rewrite -ty_vmty_eq /syn_vmty /syn_sized /= in H𝔅 |- *.
      destruct (syn_meta 𝔅); try done; intros Hrep; exfalso; simpl in Hrep;
        by eapply frepr_never_false.
  Qed.

  (** For a type that is sized or has a length, back. *)

  (** The same at exact bytes. *)
  Lemma vbytes_frz_vsize {𝔄} (ty: type 𝔄) l x fbs :
    vbytes_frz ty l x fbs -∗ ⌜ty_vsize ty x = syn_vbsize x⌝.
  Proof. iIntros "B". iApply vbytes_own_vsize. by iApply vbytes_frz_own. Qed.


  Lemma oroot_own_ty_frz {𝔄} n (ty: type 𝔄) l x fbs :
    vbytes_frz ty l x fbs -∗ ⌜oroot_ok l x⌝ -∗ oroot_fr n x l -∗
    vbytes_frz ty l x fbs ∗ freeable_sz (own_blk n ty x) (ty_vsize ty x) (own_al ty x) l ∗
      ⌜ty_vvalid ty l x⌝.
  Proof.
    iIntros "B % Fr". iDestruct (vbytes_frz_vsize with "B") as %Hsz.
    rewrite (oroot_ok_vvalid ty) // (oroot_fr_own_blk n ty) // in H |- *.
    iDestruct "Fr" as "[$ _]". iFrame. iPureIntro. naive_solver.
  Qed.

  (** Back, with the vtable of the metadata (from the ownership of the pointee,
      [ty_gho_own_pm_vtable], under the later of the pointee). *)
  Lemma oroot_own_ty_frz_inv {𝔄} n (ty: type 𝔄) l x fbs :
    syn_sized 𝔄 ∨ syn_kind 𝔄 ≠ MKThin →
    vbytes_frz ty l x fbs -∗ freeable_sz (own_blk n ty x) (ty_vsize ty x) (own_al ty x) l -∗
    ⌜ty_vvalid ty l x⌝ -∗
    ▷ pm_vtable_own (syn_pmeta x) -∗ vbytes_frz ty l x fbs ∗ ⌜oroot_ok l x⌝ ∗ oroot_fr n x l.
  Proof.
    iIntros (Hk) "B Fr % Vtable". iDestruct (vbytes_frz_vsize with "B") as %Hsz.
    iAssert ⌜thin_ptr_aligned l (mty_align (ty_vmty ty x))⌝%I as %Hal.
    { by iDestruct "B" as "[%Hal _]". }
    rewrite (oroot_ok_vvalid ty) // (oroot_fr_own_blk n ty) //.
    iFrame. iPureIntro. split; [done|naive_solver].
  Qed.

  (** ** Owned pointers *)

  (** ** Unique borrows

      [UniqLty (OfTy ty) κ] is equivalent to [OfTy (&uniq{κ} ty)] together with [2 + m]
      cumulative time receipts and the time context (held by the node, see
      [ltype_owned_bytes_unblock]), up to
      the depths and the borrow index stored in the [&uniq] value (which the place
      refinement does not contain, since they change when the borrow is
      reborrowed). *)

End unfold.

(** * Compound places in [Uniq] mode *)

Section cpd.
  Context `{!typeG Σ}.

  (** ** Structs *)

  Lemma pat_ok_struct κ p : pat_ok κ p -∗ [∗ list] p' ∈ pat_struct p, pat_ok κ p'.
  Proof.
    iIntros "Ok". destruct p as [| | | |ps| | | ]; simpl; try done.
    rewrite /pat_ok /=.
    iInduction ps as [|p ps] "IH"; simpl; [done|].
    rewrite big_sepL_app. iDestruct "Ok" as "[$ Ok]". by iApply "IH".
  Qed.

  Lemma lty_fold_ofty_fields {𝔄l} (tyl: typel 𝔄l) :
    hmap (λ _ lt, lty_fold lt) (hmap (λ _ ty, OfTy ty) tyl) = tyl.
  Proof. induction tyl as [|𝔄 𝔄l ty tyl IH]; [done|]. by rewrite /= IH. Qed.

  Lemma pat_blk_lfts_ofty_fields {𝔄l} (tyl: typel 𝔄l) :
    pat_blk_lfts (PatStruct (hcmap (λ _ lt, lty_pat lt) (hmap (λ _ ty, OfTy ty) tyl))) = [].
  Proof. induction tyl as [|𝔄 𝔄l ty tyl IH]; [done|]. exact IH. Qed.

  Lemma rofty_rel_b_bytes {𝔄} m (ty: type 𝔄) lr bπ d g tid l :
    rofty_rel_b m ty lr bπ d g tid l -∗
      ∃ fv fbs, rfbytes_at ty (syn_pmeta (place_rfn_wit lr)) l fv fbs ∗
        ofty_gho_b m ty lr bπ fv fbs d g tid.
  Proof.
    iIntros "(%x & %fbs & Rel & %Hpm & %Hb & B & G)".
    iAssert ⌜∃ fv, ty.(ty_fval) x = Some fv⌝%I as %[fv Hfv].
    { iDestruct "B" as "[_ (%R & %fv & _ & (_ & _ & %) & _)]". by iExists fv. }
    iExists fv, fbs. iSplitL "B".
    { iExists x. iSplit; [done|]. iSplit; [done|]. done. }
    iExists x. iFrame "G". iSplit; [done|].
    rewrite (_: bπ = λ _, fbs); [by iApply place_rfn_rel_brel|]. fun_ext=> π. apply Hb.
  Qed.

  (** A blocked pattern of a leaf: the leaf owns its bytes in memory at any backend
      ([leaf_bownb]). *)
  Definition pat_xleaf (p: lpat) : bool :=
    match p with PatUniqBlocked _ => true | _ => false end.

  (** The same at the backend [bk]: the plain bytes are in memory if the pattern is blocked
      ([pat_xleaf]), at [bk] otherwise, apart from the rest of the frozen bytes. *)
  Lemma leaf_bownb_bytes_unblock {𝔄} bk κ m (ty: type 𝔄) p lr bπ d g tid l :
    llft_ctx -∗ pat_ok κ p -∗ [†κ] -∗ ⧖((m + S d) `max` g) -∗
    leaf_bownb bk false m ty p (inl lr) bπ d g tid l ={lazyB}=∗
      ∃ fv fbs, bkfbytes (if pat_xleaf p then [] else bk) l fbs ∗ fbytes_g_at ty l fv fbs ∗
        guarded_upd lazyE @[ty_lft ty]
          (∃ d' g', ⧖((m + S d') `max` g') ∗ ofty_gho_b m ty lr bπ fv fbs d' g' tid).
  Proof.
    iIntros "#LFT #Ok #†κ #⧖ L".
    iAssert (∀ bk' d g, ⧖((m + S d) `max` g) -∗ ofty_rel_bb bk' m ty lr bπ d g tid l
      ={lazyB}=∗ ∃ fv fbs, bkfbytes bk' l fbs ∗ fbytes_g_at ty l fv fbs ∗
        guarded_upd lazyE @[ty_lft ty]
        (∃ d' g', ⧖((m + S d') `max` g') ∗ ofty_gho_b m ty lr bπ fv fbs d' g' tid))%I as "Hub".
    { iIntros (bk' d0 g0) "#⧖0 (%x & %fbs & Rel & %Hb & B & G)".
      rewrite bkfrz_b bytes_frz_b_g. iDestruct "B" as "[Bs B]".
      iDestruct (bytes_frz_g_fval with "B") as %[fv Hfv].
      iModIntro. iExists fv, fbs. iFrame "Bs". iSplitL "B"; [iExists x; by iFrame|].
      iApply guarded_upd_intro. iModIntro. iExists d0, g0. iFrame "⧖0".
      iExists x. iFrame "G". iSplit; [done|].
      rewrite (_: bπ = λ _, fbs); [by iApply place_rfn_rel_brel|]. fun_ext=> π. apply Hb. }
    destruct p as [|α| | | |α| | ]; try by iApply ("Hub" with "⧖ L").
    - iMod (pat_ok_dead with "LFT Ok †κ") as "[†α _]"; [apply lazyB_NllftG|].
      iDestruct "L" as "(_ & _ & _ & _ & L)". iMod ("L" with "†α") as (fv fbs) "[B U]".
      rewrite fbytes_at_g. iDestruct "B" as "[Bs B]". iModIntro. iExists fv, fbs.
      rewrite bkfbytes_nil. iFrame.
    - iMod (pat_ok_dead with "LFT Ok †κ") as "[†α _]"; [apply lazyB_NllftG|].
      iDestruct "L" as (x fbs) "(Rel & %Hb & _ & _ & _ & Inh)". iMod ("Inh" with "†α") as "O".
      iApply ("Hub" with "⧖"). iExists x, fbs. by iFrame.
  Qed.

  Lemma bkfbytes_x_if (b: bool) bk l fbs :
    bkfbytes (if b then [] else bk) l fbs ⊢ bkfbytes_x bk l fbs.
  Proof. destruct b; [rewrite bkfbytes_nil; apply bkfbytes_x_mem|apply bkfbytes_x_b]. Qed.

  (** The same for a leaf at a fat position: root bytes at the metadata of the refinement. *)
  Lemma rleaf_bown_bytes_unblock {𝔄} κ m (ty: type 𝔄) p lr bπ d g tid l :
    llft_ctx -∗ pat_ok κ p -∗ [†κ] -∗ ⧖((m + S d) `max` g) -∗
    rleaf_bown false m ty p (inl lr) bπ d g tid l ={lazyB}=∗
      ∃ fv fbs, rfbytes_at ty (syn_pmeta (place_rfn_wit lr)) l fv fbs ∗
        guarded_upd lazyE @[ty_lft ty]
          (∃ d' g', ⧖((m + S d') `max` g') ∗ ofty_gho_b m ty lr bπ fv fbs d' g' tid).
  Proof.
    iIntros "#LFT #Ok #†κ #⧖ L".
    iAssert (∀ d g, ⧖((m + S d) `max` g) -∗ rofty_rel_b m ty lr bπ d g tid l
      ={lazyB}=∗ ∃ fv fbs, rfbytes_at ty (syn_pmeta (place_rfn_wit lr)) l fv fbs ∗
        guarded_upd lazyE @[ty_lft ty]
        (∃ d' g', ⧖((m + S d') `max` g') ∗ ofty_gho_b m ty lr bπ fv fbs d' g' tid))%I as "Hub".
    { iIntros (d0 g0) "#⧖0 O". iDestruct (rofty_rel_b_bytes with "O") as (fv fbs) "[B G]".
      iModIntro. iExists fv, fbs. iFrame "B". iApply guarded_upd_intro. iModIntro.
      iExists d0, g0. by iFrame "⧖0". }
    destruct p as [|α| | | |α| | ]; try by iApply ("Hub" with "⧖ L").
    - iMod (pat_ok_dead with "LFT Ok †κ") as "[†α _]"; [apply lazyB_NllftG|].
      iDestruct "L" as "(_ & _ & _ & _ & _ & L)". by iMod ("L" with "†α").
    - iMod (pat_ok_dead with "LFT Ok †κ") as "[†α _]"; [apply lazyB_NllftG|].
      iDestruct "L" as (x fbs) "(Rel & %Hpm & %Hb & _ & _ & _ & Inh)".
      iMod ("Inh" with "†α") as "O".
      iApply ("Hub" with "⧖"). iExists x, fbs. by iFrame.
  Qed.

  (** Unfolding a struct behind a unique borrow: the body of the borrow is switched
      to the node of [StructLty L (hmap OfTy tyl)], keeping the prophecy variable,
      the value and the depths. *)
  Lemma struct_ofty_unfold_uniq {𝔄l} L (tyl: typel 𝔄l) κ ξi (xs: plist (~~) 𝔄l) d g tid l E G :
    Timeless G → ↑Nllft ∪ ↑prophN ⊆ E →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[κ]) -∗ G -∗
    ltype_own (Uniq κ ξi) (OfTy (struct_ty L tyl)) (inl (PlaceIn (𝔄:=structₛ L 𝔄l) xs))
      d g tid l ={E}=∗
    ltype_own (Uniq κ ξi) (StructLty L (hmap (λ _ ty, OfTy ty) tyl)) (prfn_fields_in L xs)
      d g tid l ∗ G.
  Proof.
    iIntros (??) "#LFT #PROPH #UNIQ #Gk G H". rewrite /ltype_own /= lty_fold_ofty_fields.
    iDestruct "H" as (x idx -> _) "(%κp & %γ & #Incl & (Gh & Tok) & ⧗ & #Bor)".
    iMod (ghost_var_alloc (lstate_triv (𝔄:=unitₛ) ())) as (γf) "Tf".
    set node := (λ p', struct_bnode L false
      (hmap_lastb (λ _ _ lt, ltype_obown true false false false lt 0) true (hmap (λ _ ty, OfTy ty) tyl))
      (pat_struct p')).
    set ty := struct_ty L tyl.
    set p := PatStruct (hcmap (λ _ lt, lty_pat lt) (hmap (λ _ ty, OfTy ty) tyl)).
    iMod (proph_idx_bor_gen_acc_rebody_guarded E κ (uniq_prvar (𝔄:=structₛ L 𝔄l) xs ξi)
      (uniq_cell (𝔄:=structₛ L 𝔄l) xs d g γ) idx (uniq_gbody κp ty (syn_pmeta (𝔄:=structₛ L 𝔄l) xs) tid l)
      (cpd_gbody κp γf ty (syn_pmeta (𝔄:=structₛ L 𝔄l) xs) node tid l) with "LFT UNIQ Gk Tok Bor G") as (wπ) "[Body Close]";
      [solve_ndisj|].
    iMod (uniq_gbody_triv_open_at with "Gh Body") as "(%Hw & %fbs & %Hb & Gh & Gh' & [>Pt U])".
    iAssert ⌜thin_ptr_aligned l (ty_align ty)⌝%I as %Hal; [by iDestruct "Pt" as "[$ _]"|].
    iAssert (▷ uniq_payload_at ty tid l xs fbs d g)%I with "[$Pt $U]" as "Pl".
    set r : prfn (structₛ L 𝔄l) := prfn_fields_in L xs.
    iMod (ghost_var_update_halves (lstate_t p r (λ _, bt_leaf fbs)) with "Gh Gh'") as "[Gh Gh']".
    iDestruct (cpd_state_const with "Gh") as "Gh".
    iSpecialize ("Close" $! (uniq_cell (𝔄:=structₛ L 𝔄l) xs d g γ) wπ).
    iMod (fupd_mask_mono with "(Close [] [Gh' Pl] [])") as (idx') "(Tok & #Bor' & G)";
      [solve_ndisj|iApply pc_upd_refl| | |].
    { iNext. iLeft. rewrite cpd_body_cell. iExists p, r, (λ _, bt_leaf fbs).
      iFrame "Gh'". iSplit; [by rewrite /pat_ok /p pat_blk_lfts_ofty_fields|].
      iSplit; [iPureIntro; intros π; by rewrite Hb|]. iSplit.
      { iPureIntro. intros π. by rewrite Hw /r prfn_den_fields_in. }
      iSplit; [iPureIntro; eapply prfn_bok_const; [done|intros; apply prfn_bpins_t_fields_in]|].
      iApply (cpd_contents_payload with "Pl"); [done|by rewrite /r prfn_den_fields_in|].
      iIntros (d' g') "[Gho Pt] !>". iExists (λ _, bt_leaf fbs). iSplit; [done|].
      rewrite vbytes_frz_sized (bytes_frz_struct L _ tyl).
      iDestruct "Pt" as (fbss bs ->) "[Pt Pad]".
      rewrite /node /p /struct_bnodeb /=. iExists ((λ fb, λ _: proph_asn, bt_leaf fb) <$> fbss), bs.
      rewrite (hmap_lastb_const (λ _ lt, ltype_obown true false false false lt 0)) fields_ofty_bown. iFrame.
      iPureIntro. intros π. rewrite /struct_tree -list_fmap_compose bt_fill_leaves. done. }
    { (* Back to the body of [&uniq], at the same state. *)
      iIntros "!>" (c2 w2) "Q". iModIntro. iNext.
      iDestruct "Q" as "[Q|[_ $]]". by iApply cpd_body_leaf. }
    (* Reserve for no prophecy variable: the leaves are not prophetic. *)
    iMod (proph_idx_bor_gen_reserve E κ _ _ idx' [] 1%Qp with "LFT PROPH UNIQ Gk G [] Tok Bor'")
      as "(Tok & _ & $)"; [solve_ndisj|done|].
    rewrite utok_nil; [|apply pat_blk_lfts_ofty_fields]. rewrite right_id.
    iModIntro. iExists xs, κp, γ, γf, idx', []. iFrame "∗#".
    iSplit; [iPureIntro; apply prfn_rsv_fields_in|]. iSplit; [iPureIntro; by split_and!|].
    by iApply prfn_mobs_sized.
  Qed.

  (** Folding back. The contents are forced (with a guard for the lifetime of the type and a
      later credit): the payload of the leaf holds its bytes eagerly. *)
  Lemma struct_ofty_fold_uniq {𝔄l} L (tyl: typel 𝔄l) κ ξi (xs: plist (~~) 𝔄l) d g tid l E G :
    Timeless G → ↑Nllft ∪ ↑prophN ∪ ↑uniqN ∪ ↑gmbN ⊆ E →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[κ]) -∗
    (G &&{↑NllftG}&&> @[ty_lft (struct_ty L tyl)]) -∗ G -∗ £1 -∗
    ltype_own (Uniq κ ξi) (StructLty L (hmap (λ _ ty, OfTy ty) tyl)) (prfn_fields_in L xs)
      d g tid l ={E}=∗
    ltype_own (Uniq κ ξi) (OfTy (struct_ty L tyl)) (inl (PlaceIn (𝔄:=structₛ L 𝔄l) xs))
      d g tid l ∗ G.
  Proof.
    iIntros (??) "#LFT #PROPH #UNIQ #Gk #Gty G £ H". rewrite /ltype_own /= lty_fold_ofty_fields.
    iDestruct "H" as "[H _]".
    iDestruct "H" as (x₀ κp γ γf idx ζl) "(#Incl & _ & _ & _ & Tok & [%tπ0 [Gh %Hdep0]] & Tf & ⧗ & #Bor)".
    iMod (cpd_rtok_unreserve with "LFT PROPH UNIQ Gk G Tok Bor") as "[Tok G]";
      [solve_ndisj|].
    set ty := struct_ty L tyl.
    have ?: Inhabited (~~(structₛ L 𝔄l)) := populate xs.
    iMod (fractional.frac_split_guard_in_half NllftG G G with "G []")
      as (γh) "[H1 [H2 [#Ghh #Back]]]"; [solve_ndisj|iApply guards_refl|].
    iDestruct (guards_transitive with "Ghh Gk") as "#Gh2".
    iDestruct (guards_transitive with "Ghh Gty") as "#Hty".
    iMod (proph_idx_bor_gen_acc_rebody_guarded E κ (uniq_prvar x₀ ξi) (uniq_cell x₀ d g γ) idx
      _ (uniq_gbody κp ty (syn_pmeta x₀) tid l)
      with "LFT UNIQ Gh2 Tok Bor H1") as (wπ) "[Body Close]"; [solve_ndisj|].
    iDestruct (bi.later_or with "Body") as "[Body|[>Tf' _]]"; last first.
    { iDestruct (cpd_tok_excl with "Tf Tf'") as "[]". }
    rewrite cpd_body_cell.
    iMod (bi.later_exist_except_0 with "Body") as (p) "Body".
    iMod (bi.later_exist_except_0 with "Body") as (r) "Body".
    iMod (bi.later_exist_except_0 with "Body") as (tπ) "(_ & _ & _ & _ & >Gh' & C)".
    iDestruct (ghost_var_agree with "Gh Gh'") as %(<- & <- & <-)%lstate_t_inj.
    iMod (lc_fupd_elim_later with "£ C") as "C".
    iDestruct (cpd_contents_guarded with "C") as "C".
    iMod (guarded_upd_run with "Hty H2 C") as "(H2 & #⧖ & (%tπ' & _ & C))"; [solve_ndisj|].
    rewrite /prfn_fields_in /struct_bnodeb /=.
    iDestruct "C" as (bπs bs Hbπ) "[F Pad]".
    rewrite (hmap_lastb_const (λ _ lt, ltype_obown true false false false lt 0)).
    iDestruct (fields_ofty_bown_const with "F") as %[fbss ->].
    rewrite fields_ofty_bown. iDestruct "F" as "[Pt Gho]".
    set fbs := fill_fields (zip (struct_offsets L 𝔄l) fbss) (inr <$> bs).
    iAssert (bytes_frz ty l xs fbs) with "[Pt Pad]" as "Pt".
    { rewrite (bytes_frz_struct L _ tyl). iExists fbss, bs. iFrame. done. }
    iDestruct (bytes_frz_pbrel with "Pt") as %Hpb.
    iMod (ghost_var_update_halves (lstate_triv (𝔄:=structₛ L 𝔄l) xs) with "Gh Gh'")
      as "[Gh Gh']".
    iSpecialize ("Close" $! (uniq_cell (𝔄:=structₛ L 𝔄l) xs d g γ)
      (uniq_cellπ (𝔄:=structₛ L 𝔄l) xs fbs d g γ)).
    iMod (fupd_mask_mono with "(Close [] [Gh' Pt Gho] [Tf])") as (idx') "(Tok & #Bor' & H1)";
      [solve_ndisj|iApply uniq_pc_upd_cellπ; [apply syn_pmeta_eq_sized|done]| | |].
    { iApply (uniq_gbody_triv_close _ _ _ _ _ _ fbs with "Gh'"); [by intros|by intros|]. iNext.
      iSplitL "Pt"; [by rewrite vbytes_frz_sized|]. iApply guarded_upd_intro. by iFrame. }
    { iIntros "!>" (c2 w2) "P". iModIntro. iNext. iRight. iFrame. }
    iMod (fupd_mask_mono with "(Back H1 H2)") as "$"; [solve_ndisj|].
    iModIntro. iExists xs, idx'. iSplit; [done|]. iSplit; [iPureIntro; by rewrite syn_pmeta_sized|].
    iApply (uniq_body_from_parts with "Incl [Gh Tok] ⧗ [Bor']").
    - rewrite /uniq_tokγ (uniq_bor_tok_retarget _ x₀). iFrame.
    - by rewrite /uniq_persγ (uniq_idx_bor_gen_retarget _ _ x₀).
  Qed.

  (** The observation that a new refinement [r'] has the semantic metadata of the old one
      [r] (the premise of [cpd_rebody] and of the closers of the accesses,
      [design_docs/constrained-prophecies.md]): trivial for a sized type and for the
      same denotation; for two current values of the same metadata. *)
  Lemma prfn_sem_sized {𝔄} (r r': prfn 𝔄) :
    syn_sized 𝔄 → ⊢@{iPropI Σ} ⟨π, sem_pmeta (prfn_den r' π) = sem_pmeta (prfn_den r π)⟩.
  Proof. intros ?. iApply proph_obs_true=> π. by rewrite !sem_pmeta_sized. Qed.

  Lemma prfn_sem_den {𝔄} (r r': prfn 𝔄) :
    (∀ π, prfn_den r' π = prfn_den r π) →
    ⊢@{iPropI Σ} ⟨π, sem_pmeta (prfn_den r' π) = sem_pmeta (prfn_den r π)⟩.
  Proof. intros Hr. iApply proph_obs_true=> π. by rewrite Hr. Qed.

  Lemma prfn_sem_refl {𝔄} (r: prfn 𝔄) :
    ⊢@{iPropI Σ} ⟨π, sem_pmeta (prfn_den r π) = sem_pmeta (prfn_den r π)⟩.
  Proof. by iApply prfn_sem_den. Qed.

  Lemma prfn_sem_in {𝔄} (x x': ~~𝔄) :
    syn_pmeta x' = syn_pmeta x →
    ⊢@{iPropI Σ} ⟨π, sem_pmeta (prfn_den (inl (PlaceIn x')) π) =
      sem_pmeta (prfn_den (inl (PlaceIn x)) π)⟩.
  Proof. intros Hx. iApply proph_obs_true=> π. by rewrite !prfn_den_in !sem_pmeta_vπ. Qed.

  (** [uniq_pc_upd_rfn] as an update of the controller. *)
  Lemma uniq_pc_upd_rfn_upd {𝔄} (x: ~~𝔄) d g γ d' g' wπ (r r': prfn 𝔄) tπ' :
    (∀ π, (wπ π).1 = prfn_den r π) →
    ⟨π, sem_pmeta (prfn_den r' π) = sem_pmeta (prfn_den r π)⟩ -∗
    ⟨π, pbrel (prfn_den r' π) (bt_bytes (tπ' π))⟩ -∗
    pc_upd (uniq_cell x d g γ) wπ (uniq_cell x d' g' γ)
      (λ π, (prfn_den r' π, (bt_bytes (tπ' π), (uniq_cell x d' g' γ).2.2))).
  Proof.
    iIntros (Hw) "Hsm Hb". iSplit; [by rewrite !cell_pmeta_uniq_cell|]. iIntros "O".
    by iApply (uniq_pc_upd_rfn with "O Hsm Hb").
  Qed.

  (** ** Switching the node of a compound place

      The node of the body of a compound place in [Uniq] mode is the interpretation of
      its core. When a subplace is unfolded (or folded), the core changes, so the body
      is switched to the new node ([node']), keeping the prophecy variable, the
      value, the ghost variable of the state and the reservation. The closing view
      shift of the new body goes back to the body of [&uniq] at the folded type, at
      the same state (as the closing view shift of [struct_ofty_unfold_uniq]): the contents
      of every state of the new body are also the contents of the leaf ([cpd_contents]);
      the token of the old body is given up for this. *)
  Lemma cpd_rebody {𝔄} κ ξi (ty: type 𝔄) p
      (node node': lpat → prfn 𝔄 → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ)
      (r: prfn 𝔄) d g tid l E G :
    Timeless G → ↑Nllft ∪ ↑prophN ⊆ E →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[κ]) -∗ G -∗
    cpd_own κ ξi ty p node r d g tid l ={E}=∗ ∃ κp (x₀: ~~𝔄) tπ,
      ⌜cpd_meta ty r x₀ l⌝ ∗ prfn_mobs r ∗ uniq_pat_lft κ κp ∗ ▷ pat_ok κp p ∗
      ▷ guarded_upd lazyE @[ty_lft ty]
        (⧖(S d `max` g) ∗ ∃ tπ', ⌜bt_agree tπ tπ'⌝ ∗ node p r tπ' d g tid l) ∗
      (∀ p' (r': prfn 𝔄) bπ' d' g',
         ⌜∀ ζl, prfn_rsv r ζl → prfn_rsv r' ζl⌝ -∗ ⌜prfn_pmeta r' = prfn_pmeta r⌝ -∗
         ⟨π, sem_pmeta (prfn_den r' π) = sem_pmeta (prfn_den r π)⟩ -∗
         ⟨π, pbrel (prfn_den r' π) (bt_bytes (bπ' π))⟩ -∗ ⌜prfn_bok r' bπ'⌝ -∗
         ▷ pat_ok κp p' -∗
         ▷ cpd_contents κp ty (syn_pmeta x₀) node' p' r' bπ' d' g' tid l ={E}=∗
         cpd_own κ ξi ty p' node' r' d' g' tid l ∗ G).
  Proof.
    iIntros (??) "#LFT #PROPH #UNIQ #Gk G".
    iIntros "(%x₀ & %κp & %γ & %γf & %idx & %ζl & #Incl & %Hr & %Hm & #Mo & Tok & [%tπ0 [Gh %Hdep0]] & Tf & ⧗ & #Bor)".
    iMod (cpd_rtok_rsv with "LFT PROPH UNIQ Gk G Tok Bor") as "[Tok G]"; [solve_ndisj|].
    iMod (proph_idx_bor_gen_rsv_acc with "LFT UNIQ Gk Tok Bor G") as (wπ) "[Body Close]";
      [solve_ndisj|].
    iDestruct (bi.later_or with "Body") as "[Body|[>Tf' _]]"; last first.
    { iDestruct (cpd_tok_excl with "Tf Tf'") as "[]". }
    rewrite cpd_body_cell.
    iMod (bi.later_exist_except_0 with "Body") as (p1) "Body".
    iMod (bi.later_exist_except_0 with "Body") as (r1) "Body".
    iMod (bi.later_exist_except_0 with "Body") as (t1) "(#Ok & _ & >%Hw & _ & >Gh' & Upd)".
    iDestruct (ghost_var_agree with "Gh Gh'") as %(<- & <- & ->)%lstate_t_inj.
    iModIntro. iExists κp, x₀, t1. iFrame "Incl Ok Mo". iSplit; [done|].
    iSplitL "Upd"; [iNext; by iApply cpd_contents_guarded|].
    iIntros (p' r' bπ' d' g' Hr' Hpm) "#Hsm #Hb %Hbd Ok' Upd'".
    iMod (ghost_var_update_halves (lstate_t p' r' bπ') with "Gh Gh'") as "[Gh Gh']".
    iMod (ghost_var_alloc (lstate_triv (𝔄:=unitₛ) ())) as (γf') "Tf'".
    iSpecialize ("Close" $! (uniq_cell x₀ d' g' γ)
      (λ π, (prfn_den r' π, (bt_bytes (bπ' π), (uniq_cell x₀ d' g' γ).2.2)))
      (cpd_gbody κp γf' ty (syn_pmeta x₀) node' tid l)).
    iMod (fupd_mask_mono with "(Close [] [Tf] [Gh' Ok' Upd'])") as (idx') "(Tok & #Bor' & $)";
      [solve_ndisj|by iApply (uniq_pc_upd_rfn_upd with "Hsm Hb")| | |].
    { (* Back to the body of [&uniq] at the same state, giving up the old token. *)
      iIntros "!>" (c2 w2) "Q". iModIntro. iNext. iRight. iFrame "Tf".
      iDestruct "Q" as "[Q|[_ $]]". by iApply cpd_body_leaf. }
    { iNext. iLeft. rewrite cpd_body_cell. iExists p', r', bπ'. iFrame "Ok' Gh' Upd'".
      iSplit; [done|]. iSplit; iPureIntro; [done|]. exact Hbd. }
    iAssert (cpd_state γ p' r' bπ') with "[Gh]" as "Gh".
    { iFrame. iPureIntro. apply (proj1 Hbd). }
    iModIntro. iExists x₀, κp, γ, γf', idx', ζl. iFrame "∗#".
    iSplit; [iPureIntro; by apply Hr'|]. iSplit.
    { iPureIntro. destruct Hm as (Hm & Hv & Ha). split_and!; [by rewrite Hpm|done|done]. }
    by iApply (prfn_mobs_change with "Hsm Mo").
  Qed.

  Lemma pat_ok_own κ p : pat_ok κ p -∗ pat_ok κ (pat_own p).
  Proof. iIntros "Ok". destruct p; simpl; try iApply pat_ok_leaf. done. Qed.

  Lemma pat_ok_sum κ p : pat_ok κ p -∗ pat_ok κ (pat_sum p).
  Proof. iIntros "Ok". destruct p; simpl; try iApply pat_ok_leaf. done. Qed.

  Lemma pat_ok_uniq κ p : pat_ok κ p -∗ pat_ok κ (pat_uniq p).
  Proof. iIntros "Ok". destruct p; simpl; try iApply pat_ok_leaf. done. Qed.

  Definition lty_is_cpd {𝔄} (lt: lty 𝔄) : Prop :=
    match lt with
    | GStructLty _ _ _ | OwnPtrLty _ _ | UniqLty _ _ | SumLty _ _ _ _
    | SliceLty _ | ArrayLty _ _ | ConcatLty _ _ _ | AsSliceLty _ _ _
    | OpenedLty _ _ _ _ | AsArrayLty _ _ _ _ | UnionLty _ _ _ | SumAnyLty _ _ | SliceAtLty _ _ _ => True
    (* A shared-blocked compound place (the whole referent of a unique borrow shared in the
       body of the borrow). *)
    | ShrBlocked lt' _ => lty_ofty lt' = false
    | _ => False
    end.

  (** A compound referent of a resolved unique borrow keeps nothing of its body. *)
  Lemma lty_ruleaf_cpd {𝔄} (lt: lty 𝔄) : lty_is_cpd lt → lty_ruleaf lt = Some false.
  Proof. destruct lt; simpl; try done. by intros ->. Qed.

  Lemma lty_is_cpd_dec {𝔄} (lt: lty 𝔄) : lty_is_cpd lt ∨ ¬ lty_is_cpd lt.
  Proof.
    destruct lt; simpl; try tauto. destruct (lty_ofty _); [by right|by left].
  Qed.

  (** An opened node. *)
  Definition lty_openedb {𝔄} (lt: lty 𝔄) : bool :=
    match lt with OpenedLty _ _ _ _ => true | _ => false end.

  (** ** No opened node

      [lty_no_opened lt]: [lt] has no opened node ([OpenedLty]), which is neither shared nor
      given up. (Every other whole referent of a unique borrow, the blocked ones included, can be
      resolved: a blocked or shared-blocked leaf is a compound body of one
      node, [uniq_blocked_uniq], [shr_blocked_uniq].) *)
  Fixpoint lty_no_opened {𝔄} (lt: lty 𝔄) : bool :=
    match lt with
    | UniqLty lt' _ | OwnPtrLty _ lt' | SumLty _ _ _ lt' | SliceLty lt' | ArrayLty _ lt'
    | AsSliceLty _ _ lt' | ShrBlocked lt' _ | AsArrayLty _ _ _ lt' => lty_no_opened lt'
    | SliceAtLty lt' _ lt_x => lty_no_opened lt' && lty_no_opened lt_x
    | UnionLty _ _ lts =>
        foldr andb true
          (hcmap (λ _ ol, match ol with Some lt => lty_no_opened lt | None => true end) lts)
    | OpenedLty _ _ _ _ => false
    | GStructLty _ _ lts | SumAnyLty _ lts => foldr andb true (hcmap (λ _ lt, lty_no_opened lt) lts)
    | ConcatLty lt1 lt2 _ => lty_no_opened lt1 && lty_no_opened lt2
    | _ => true
    end.



  (** ** Places folded back for a lender ([lty_uok])

      The referent of a unique borrow is folded back for its lender when the borrow ends
      ([cpd_contents_eager_fat], [ltype_owned_bytes_unblock]): every node of it must be
      foldable at its position. The positions ([ukind]) below a unique borrow: inside a
      referent, at a position that is not fat ([UIn]: the node is sized); at the root of the
      referent of a unique borrow, which is fat ([URoot]: also a slice place, or a struct with
      a slice tail); at the tail of such a struct ([UTail]: a slice place or a leaf of a slice
      of sized elements); at a part of a slice place ([UESl]: a slice place). Not below a unique
      borrow: [UNone]. The referent of a nested unique borrow is at [URoot], and slice
      places are allowed at any depth, with the fold equations of their parts. Moved-out,
      resolved and resolved-borrow
      nodes are not foldable. *)
  Inductive ukind := UNone | UIn | URoot | UTail | UESl.

  (** The list is empty. *)
  Definition hnilb {F: syn_type → Type} {Xl} (xl: hlist F Xl) : bool :=
    match xl with +[] => true | _ => false end.

  Lemma hnilb_app_cons {F: syn_type → Type} {Xl X Yl} (xl: hlist F Xl) (x: F X) (yl: hlist F Yl) :
    hnilb (xl h++ x +:: yl) = false.
  Proof. by destruct xl. Qed.


  (** A slice place of sized elements. *)
  Definition lty_esized {𝔄} (lt: lty 𝔄) : Prop :=
    match 𝔄 with sliceₛ 𝔅 => syn_sized 𝔅 | _ => False end.

  Definition uk_in (k: ukind) : ukind := if k is UNone then UNone else UIn.
  (** The pointee of an owned pointer is at a fat position ([own_node]). *)
  Definition uk_own (k: ukind) : ukind := if k is UNone then UNone else URoot.
  Definition uk_field (k: ukind) (u last: bool) : ukind :=
    match k with UNone => UNone | URoot => if u && last then UTail else UIn | _ => UIn end.
  Definition uk_slice (k: ukind) : ukind := if k is UNone then UNone else UESl.

  (** The node at a position of kind [k]. *)
  Definition lty_uknode (k: ukind) {𝔄} (lt: lty 𝔄) : Prop :=
    match k with
    | UNone => True
    | UIn => match lt with
        | OfTy _ | UniqBlocked _ _ | ShrBlocked _ _ | ShrLty _ _ | OwnPtrLty _ _ | SumLty _ _ _ _
        | UniqLty _ _ => True
        | GStructLty _ u _ => u = false
        (* The elements are sized, as in [lty_wf]. *)
        | @AsSliceLty _ _ 𝔅 _ _ ty lt' => lty_fold lt' = slice_ty ty ∧ syn_sized 𝔅
        (* A union is foldable for a lender when its valid fields are ([lty_uok]). *)
        | UnionLty _ _ _ => True
        (* An opened node is never folded by a lender (its fold-back is vacuous). *)
        | OpenedLty _ _ _ _ => True
        | SumAnyLty _ _ => True
        | _ => False
        end
    | URoot => match lt with
        | OfTy _ | UniqBlocked _ _ | ShrBlocked _ _ | ShrLty _ _ | OwnPtrLty _ _ | SumLty _ _ _ _
        | UniqLty _ _ => True
        | SliceLty _ | ArrayLty _ _ => lty_esized lt
        | SliceAtLty lt' _ lt_x => lty_esized lt ∧ lty_fold lt_x = lty_fold lt'
        | GStructLty _ u lts => if u then hnilb lts = false else True
        | @AsSliceLty _ _ 𝔅 _ _ ty lt' => lty_fold lt' = slice_ty ty ∧ syn_sized 𝔅
        | ConcatLty l r _ => lty_esized lt ∧ lty_fold l = lty_fold r
        | @AsArrayLty _ _ 𝔅 k _ ty _ lt' => lty_fold lt' = array_ty k ty ∧ syn_sized 𝔅
        | UnionLty _ _ _ => True
        | OpenedLty _ _ _ _ => True
        | SumAnyLty _ _ => True
        | _ => False
        end
    | UTail => match lt with
        | OfTy _ | UniqBlocked _ _ | ShrBlocked _ _ | SliceLty _ | ArrayLty _ _ => lty_esized lt
        | ConcatLty l r _ | SliceAtLty l _ r => lty_esized lt ∧ lty_fold l = lty_fold r
        | @AsArrayLty _ _ 𝔅 k _ ty _ lt' => lty_fold lt' = array_ty k ty ∧ syn_sized 𝔅
        | _ => False
        end
    | UESl => match lt with
        | SliceLty _ | ArrayLty _ _ => True
        | ConcatLty l r _ | SliceAtLty l _ r => lty_fold l = lty_fold r
        (* A part seen as an array of sized elements. *)
        | @AsArrayLty _ _ 𝔅 k _ ty _ lt' => lty_fold lt' = array_ty k ty ∧ syn_sized 𝔅
        | _ => False
        end
    end.

  (** The places whose byte state is observable ([ltype_bown_obs]: related to the denotation
      of their refinement by [pbrel]) at a position of kind [k]: the foldable ones ([lty_uok],
      [lty_uok_bok]), and also the moved-out and the resolved leaves and the resolved unique
      borrows of sized referents at a position that is not fat or at the root of a referent (the
      byte state of a moved-out leaf is its byte witness, [moved_wit]; that of a resolved leaf the
      frozen bytes of its value, [res_bleaf]; that of a resolved unique borrow its pointer bytes,
      [res_bnode]). *)
  Definition lty_bknode (k: ukind) {𝔄} (lt: lty 𝔄) : Prop :=
    match lt with
    | Moved _ | DropBlocked _ _ | OfRes _ => match k with UNone | UIn | URoot => True | _ => False end
    | @ResUniqLty _ _ 𝔅 _ _ =>
        match k with UNone => True | UIn | URoot => syn_sized 𝔅 | _ => False end
    | _ => lty_uknode k lt
    end.

  (** Foldable for a lender at a position of kind [k] (the referents of the unique borrows
      in [lt] at [URoot]). *)
  Fixpoint lty_uok (k: ukind) {𝔄} (lt: lty 𝔄) {struct lt} : Prop :=
    lty_uknode k lt ∧
    match lt with
    | OfTy _ | UniqBlocked _ _ | OfRes _ | Moved _ | DropBlocked _ _ | ShrLty _ _ | ResUniqLty _ _
    | MaybeMoved _ _ => True
    (* The contents of a shared-blocked place are sized, not at a fat position, or of
       [lty_ushapeb] at the position of the node. *)
    | ShrBlocked lt' _ => lty_uok (if lty_ushapeb lt' then k else uk_in k) lt'
    | UniqLty lt' _ => lty_uok URoot lt'
    | OwnPtrLty _ lt' => lty_uok (uk_own k) lt'
    | SumLty _ _ _ lt' => lty_uok (uk_in k) lt'
    | GStructLty _ u lts => (fix go {𝔅l} (lts: hlist lty 𝔅l) : Prop :=
        match lts with
        | +[] => True
        | lt' +:: lts' => lty_uok (uk_field k u (hnilb lts')) lt' ∧ go lts'
        end) _ lts
    | SliceLty lt' | ArrayLty _ lt' => lty_uok (uk_in k) lt'
    | SliceAtLty lt' _ lt_x => lty_uok (uk_in k) lt' ∧ lty_uok (uk_in k) lt_x
    | ConcatLty l r _ => lty_uok (uk_slice k) l ∧ lty_uok (uk_slice k) r
    | AsSliceLty _ _ lt' => lty_uok (uk_slice k) lt'
    | AsArrayLty _ _ _ lt' => lty_uok (uk_in k) lt'
    (* An unfolded union: its valid fields. *)
    | UnionLty _ _ lts =>
        foldr and True
          (hcmap (λ _ ol, match ol with Some lt => lty_uok (uk_in k) lt | None => True end) lts)
    (* The contents of an opened node need only their byte observation. *)
    | OpenedLty lt' _ _ _ => lty_uniq_bor_ok k lt'
    | SumAnyLty _ lts => foldr and True (hcmap (λ _ lt, lty_uok (uk_in k) lt) lts)
    end


  with lty_uniq_bor_ok (k: ukind) {𝔄} (lt: lty 𝔄) {struct lt} : Prop :=
    lty_bknode k lt ∧
    match lt with
    | OfTy _ | UniqBlocked _ _ | OfRes _ | Moved _ | DropBlocked _ _ | ShrLty _ _ | ResUniqLty _ _
    | MaybeMoved _ _ => True
    | ShrBlocked lt' _ => lty_uniq_bor_ok (if lty_ushapeb lt' then k else uk_in k) lt'
    | UniqLty lt' _ => lty_uok URoot lt'
    | OwnPtrLty _ lt' => lty_uniq_bor_ok (uk_own k) lt'
    | SumLty _ _ _ lt' => lty_uniq_bor_ok (uk_in k) lt'
    | GStructLty _ u lts => (fix go {𝔅l} (lts: hlist lty 𝔅l) : Prop :=
        match lts with
        | +[] => True
        | lt' +:: lts' => lty_uniq_bor_ok (uk_field k u (hnilb lts')) lt' ∧ go lts'
        end) _ lts
    | SliceLty lt' | ArrayLty _ lt' => lty_uniq_bor_ok (uk_in k) lt'
    | SliceAtLty lt' _ lt_x => lty_uniq_bor_ok (uk_in k) lt' ∧ lty_uniq_bor_ok (uk_in k) lt_x
    | ConcatLty l r _ => lty_uniq_bor_ok (uk_slice k) l ∧ lty_uniq_bor_ok (uk_slice k) r
    | AsSliceLty _ _ lt' => lty_uniq_bor_ok (uk_slice k) lt'
    | AsArrayLty _ _ _ lt' => lty_uniq_bor_ok (uk_in k) lt'
    | UnionLty _ _ lts => foldr and True
        (hcmap (λ _ ol, match ol with Some lt => lty_uniq_bor_ok (uk_in k) lt | None => True end) lts)
    | OpenedLty lt' _ _ _ => lty_uniq_bor_ok k lt'
    | SumAnyLty _ lts => foldr and True (hcmap (λ _ lt, lty_uniq_bor_ok (uk_in k) lt) lts)
    end.

  Fixpoint ltys_uok (k: ukind) (u: bool) {𝔄l} (lts: hlist lty 𝔄l) : Prop :=
    match lts with
    | +[] => True
    | lt' +:: lts' => lty_uok (uk_field k u (hnilb lts')) lt' ∧
        ltys_uok k u lts'
    end.

  Lemma ltys_uok_fix k u {𝔄l} (lts: hlist lty 𝔄l) :
    (fix go {𝔅l} (lts: hlist lty 𝔅l) : Prop :=
        match lts with
        | +[] => True
        | lt' +:: lts' => lty_uok (uk_field k u (hnilb lts')) lt' ∧ go lts'
        end) _ lts = ltys_uok k u lts.
  Proof. induction lts; simpl; by rewrite ?IHlts. Qed.

  Lemma lty_uok_struct k {𝔄l} L u (lts: hlist lty 𝔄l) :
    lty_uok k (GStructLty L u lts) ↔ lty_uknode k (GStructLty L u lts) ∧ ltys_uok k u lts.
  Proof. cbn [lty_uok]. by rewrite ltys_uok_fix. Qed.

  Fixpoint ltys_bok (k: ukind) (u: bool) {𝔄l} (lts: hlist lty 𝔄l) : Prop :=
    match lts with
    | +[] => True
    | lt' +:: lts' => lty_uniq_bor_ok (uk_field k u (hnilb lts')) lt' ∧
        ltys_bok k u lts'
    end.

  Lemma ltys_bok_fix k u {𝔄l} (lts: hlist lty 𝔄l) :
    (fix go {𝔅l} (lts: hlist lty 𝔅l) : Prop :=
        match lts with
        | +[] => True
        | lt' +:: lts' => lty_uniq_bor_ok (uk_field k u (hnilb lts')) lt' ∧ go lts'
        end) _ lts = ltys_bok k u lts.
  Proof. induction lts; simpl; by rewrite ?IHlts. Qed.

  Lemma lty_uniq_bor_ok_struct k {𝔄l} L u (lts: hlist lty 𝔄l) :
    lty_uniq_bor_ok k (GStructLty L u lts) ↔ lty_uknode k (GStructLty L u lts) ∧ ltys_bok k u lts.
  Proof. cbn [lty_uniq_bor_ok]. by rewrite ltys_bok_fix. Qed.

  Lemma lty_uok_node k {𝔄} (lt: lty 𝔄) : lty_uok k lt → lty_uknode k lt.
  Proof. destruct lt; by intros [? _]. Qed.

  Lemma lty_uniq_bor_ok_node k {𝔄} (lt: lty 𝔄) : lty_uniq_bor_ok k lt → lty_bknode k lt.
  Proof. destruct lt; by intros [? _]. Qed.

  Lemma lty_uknode_bknode k {𝔄} (lt: lty 𝔄) : lty_uknode k lt → lty_bknode k lt.
  Proof. destruct lt; try done; by destruct k. Qed.

  Lemma lty_uok_bok k {𝔄} (lt: lty 𝔄) : lty_uok k lt → lty_uniq_bor_ok k lt.
  Proof.
    revert k. induction 𝔄, lt as [| | |𝔄 n lt IH|𝔄l L u lts IH|𝔄 ltc α IHc|𝔄l EL tyl i lt IH| | | | |𝔄 lt IH|𝔄 n lt IH|𝔄 l r px IHl IHr|𝔄 n ? ty lt IH|𝔄l UL tyl ults IHu|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX]
      using lty_ind'; intros k [Hn H]; (split; [by apply lty_uknode_bknode|]); try done;
      try (by apply IH); try (by apply IHc); try (by apply IHa);
      try (destruct H as [H1 H2]; split; [by apply IH|done]).
    - rewrite ltys_bok_fix. rewrite ltys_uok_fix in H. clear Hn. revert H.
      induction IH as [|𝔄 𝔄l lt lts Hlt _ IHl]; [done|]. intros (H1 & H2).
      split; [by apply Hlt|by apply IHl].
    - destruct H. split; [by apply IHl|by apply IHr].
    - revert H. rewrite !foldr_and_hcmap !HForall_hlookup_iff. intros H j.
      have := H j. have := HForall_hlookup _ _ j IHu. destruct (ults +!! j); [|done].
      intros Hl Hj. by apply Hl.
    - revert H. rewrite !foldr_and_hcmap !HForall_hlookup_iff. intros H j.
      by apply (HForall_hlookup _ _ j IHs), H.
    - destruct H as [H1 H2]. split; [by apply IHS|by apply IHX].
  Qed.

  (** At a position that is not fat, the node is sized (no slice place, no struct with an
      unsized tail). *)
  Lemma lty_uknode_esl_fatb {𝔄} (lt: lty 𝔄) : lty_uknode UESl lt → lty_fatb lt = false.
  Proof. by destruct lt. Qed.

  Lemma lty_uok_uin_fatb {𝔄} (lt: lty 𝔄) :
    lty_is_cpd lt → lty_openedb lt = false → lty_uok UIn lt → lty_fatb lt = false.
  Proof.
    destruct lt; try done.
    - intros _ _ [Hu _]. simpl in Hu. by subst u.
    - intros Hc _ [_ Hu]. simpl in Hc |- *. rewrite Hc /=.
      destruct (lty_ushapeb lt) eqn:Hs; [|done]. destruct lt; simpl in Hs, Hu; try done;
        try by destruct Hu as [[] _].
      destruct Hu as [Hu _]. simpl in Hu. subst. discriminate.
  Qed.



  (** In [Uniq] mode, a compound place is a compound place whose node is the
      [Owned 0] interpretation in the body ([o = true], with the facts [lty_ufeq]), with the outer
      tokens of its opened nodes ([utok]). *)
  Lemma ltype_own_uniq_cpd {o 𝔄} (lt: lty 𝔄) κ ξi p r d g tid l :
    lty_is_cpd lt →
    ltype_own_ogcp o false false false lt (Uniq κ ξi) p r d g tid l ⊣⊢
      (⌜lty_ufeq lt⌝ ∗ cpd_own κ ξi (lty_fold lt) p (ltype_obown true false true false lt 0) r d g tid l) ∗
      utok o lt p.
  Proof.
    intros Hc. destruct lt; try done; try destruct u; rewrite /=;
      try (simpl in Hc; rewrite Hc); try (by rewrite assoc);
      (iSplit; [iIntros "[A B]"; by iFrame|iIntros "[[_ A] B]"; iFrame]).
  Qed.

  (** The same, for a place whose interpretation does not depend on the flag of a fat
      position ([lty_fatb]): the node is the [Owned 0] interpretation. *)
  Lemma ltype_own_cp_uniq_cpd {o 𝔄} (lt: lty 𝔄) κ ξi p r d g tid l :
    lty_is_cpd lt → lty_fatb lt = false →
    ltype_own_ogcp o false false false lt (Uniq κ ξi) p r d g tid l ⊣⊢
      (⌜lty_ufeq lt⌝ ∗ cpd_own κ ξi (lty_fold lt) p (ltype_obown true false false false lt 0) r d g tid l) ∗
      utok o lt p.
  Proof.
    intros Hc Hf. etrans; [by apply ltype_own_uniq_cpd|].
    by rewrite (ltype_bown_nonleaf false lt Hf).
  Qed.

  (** In [Uniq] mode, the outer tokens of the opened nodes are those of [utok], next to the
      interpretation in the body ([o = true]). *)
  Lemma ltype_own_uniq_split {𝔄} (lt: lty 𝔄) κ ξi p r d g tid l :
    ltype_own_ogcp false false false false lt (Uniq κ ξi) p r d g tid l ⊣⊢
      ltype_own_ogcp true false false false lt (Uniq κ ξi) p r d g tid l ∗ otoks (lty_otoks lt p).
  Proof.
    have [Hc|Hnc] := lty_is_cpd_dec lt.
    - rewrite !ltype_own_uniq_cpd // utok_true utok_false right_id. done.
    - destruct lt; simpl in Hnc; try (exfalso; by apply Hnc);
        try (destruct ushr; [by rewrite /= left_absorb|done]);
        try (apply not_false_is_true in Hnc; rewrite /= Hnc); by rewrite /= otoks_nil right_id.
  Qed.

  (** The interpretation at [o = false] is the interpretation in a body with the outer tokens
      of the opened nodes. *)
  Lemma ltype_own_ogcp_split {iv: bool} {𝔄} v (lt: lty 𝔄) k p r d g tid l :
    ltype_own_ogcp false false v iv lt k p r d g tid l ⊣⊢
      ltype_own_ogcp true false v iv lt k p r d g tid l ∗ otoks (lty_otoks lt p).
  Proof.
    destruct k as [m|κ ξi]; [apply ltype_own_owned_split|].
    rewrite !(ltype_own_gcp_uniq _ v) !(ltype_own_uniq_iv _ _ _ iv). apply ltype_own_uniq_split.
  Qed.

  Lemma lty_cpdb_is_cpd {𝔄} (lt: lty 𝔄) : lty_is_cpd lt → lty_cpdb lt = true.
  Proof. destruct lt; try done; simpl; by intros ->. Qed.
  Lemma lty_cpdb_not_cpd {𝔄} (lt: lty 𝔄) : ¬ lty_is_cpd lt → lty_cpdb lt = false.
  Proof. destruct lt; simpl; try tauto. destruct (lty_ofty _); tauto. Qed.

  (** The interpretation in [Uniq] mode at the tree pinned in the state of the body (the
      child of the node of a nested unique borrow, [uniq_bnode], in the body: [o = true]). *)
  Definition ltype_uown_t {𝔄} (lt: lty 𝔄) (κ: lft) (ξi: positive) : lpat → prfn 𝔄 →
      proph btree → nat → nat → thread_id → thin_ptr → iProp Σ :=
    uown_t lt (ltype_obown true false true false lt 0) (ltype_own_ogcp true false false false lt (Uniq κ ξi)) κ ξi.

  Lemma ltype_uown_t_ex {𝔄} (lt: lty 𝔄) κ ξi p r d g tid l :
    ltype_own_ogcp true false false false lt (Uniq κ ξi) p r d g tid l ⊣⊢
      ∃ tπ, ltype_uown_t lt κ ξi p r tπ d g tid l.
  Proof.
    rewrite /ltype_uown_t /uown_t.
    have [Hc|Hnc] := lty_is_cpd_dec lt.
    - rewrite (lty_cpdb_is_cpd _ Hc) ltype_own_uniq_cpd // utok_true right_id cpd_own_ex. iSplit.
      + iIntros "[$ [%tπ C]]". by iExists tπ.
      + iIntros "(%tπ & $ & C)". by iExists tπ.
    - rewrite (lty_cpdb_not_cpd _ Hnc). iSplit.
      + iIntros "C". iExists (λ _, bt_leaf []). by iFrame.
      + by iIntros "(%tπ & $ & _)".
  Qed.

  Lemma ltype_uown_t_dep {𝔄} (lt: lty 𝔄) κ ξi p r tπ d g tid l :
    ltype_uown_t lt κ ξi p r tπ d g tid l ⊢ ⌜prfn_bdep r tπ⌝.
  Proof.
    rewrite /ltype_uown_t /uown_t. destruct (lty_cpdb lt).
    - iIntros "[_ C]". by iApply cpd_own_t_dep.
    - iIntros "[_ %H]". iPureIntro. by eapply prfn_bdep_const.
  Qed.

  (** The fold of a node at a fat position in [Owned 0] mode at a byte tree (the node of the
      referent of a nested unique borrow, at the metadata and the alignment of the borrow,
      [cpd_meta]) into the root bytes and the ghost part of a value, whose value equalizes the
      denotation of the refinement at the tree, as a hypothesis of the fold of nested places. *)
  Definition owned0_unblock_fold {𝔄} (lt: lty 𝔄) (κ: lft) (tid: thread_id) : Prop :=
    ∀ iv p r tπ d g l (x₀: ~~𝔄) G, Timeless G → cpd_meta (lty_fold lt) r x₀ l →
    ⊢ llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗
      (G &&{↑NllftG}&&> @[ty_lft (lty_fold lt)]) -∗ pat_ok κ p -∗ [†κ] -∗ G -∗
      ⧖(S d `max` g) -∗ ltype_obown true false true iv lt 0 p r tπ d g tid l ={lazyE}=∗
        G ∗ ∃ x d' g', ▷ (prfn_den r :== vπ x) ∗ ⌜syn_pmeta x = syn_pmeta x₀⌝ ∗
          ⧖(S d' `max` g') ∗ rbytes (lty_fold lt) x l ∗ (lty_fold lt).(ty_gho_own) x d' g' tid.

  (** ** Unique borrows below a unique borrow

      The node of [UniqLty lt κ'] (with a simple [lt]) is folded back into the leaf
      [&uniq{κ'} (lty_fold lt)] inside a lazy update (with a guard for the lifetime
      of [&uniq{κ'} …], which includes [κ']), once the pattern lifetime [κ] of the
      outer borrow has ended: by the nested membership condition ([pat_ok κ p], see
      [pat_blk_lfts]), the blocked lifetimes of the nested place have ended too. The
      nested compound place is unreserved, its borrow is opened (and switched back to
      the body of [&uniq]), its contents are unblocked and folded
      ([ltype_owned_bytes_unblock], recursively), and the borrow is closed at the trivial
      state. The cumulative time receipts of the node ([2 + m] below [m] owned pointers)
      pay for the later credits needed to open the nested borrow (and to strip the [m]
      laters in front of it), and for the receipt of the outer leaf, [m + 1] more than
      the depth of the (unblocked) nested contents. *)

  Lemma cpd_own_unblock_fold_gen {𝔄} (ty: type 𝔄)
      (node: lpat → prfn 𝔄 → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ)
      (Φ: proph btree → ~~𝔄 → nat → nat → iProp Σ) κ κ' ξi p r tπ d g tid l G :
    (∀ tπ' x₀ G, Timeless G → cpd_meta ty r x₀ l →
      ⊢ llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗
        (G &&{↑NllftG}&&> @[ty_lft ty]) -∗ pat_ok κ p -∗ [†κ] -∗ G -∗
        ⧖(S d `max` g) -∗ node p r tπ' d g tid l ={lazyE}=∗
          G ∗ ∃ x d' g', Φ tπ' x d' g' ∗ ⌜syn_pmeta x = syn_pmeta x₀⌝ ∗
            ⧖(S d' `max` g') ∗ rbytes ty x l ∗ ty.(ty_gho_own) x d' g' tid) → Timeless G →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗
    (G &&{↑NllftG}&&> @[κ']) -∗ (G &&{↑NllftG}&&> @[ty_lft ty]) -∗
    pat_ok κ p -∗ [†κ] -∗ G -∗ £1 -∗
    cpd_own_t κ' ξi ty p node r tπ d g tid l ={lazyE}=∗
      G ∗ ∃ tπ' x d' g' idx, ⌜bt_agree tπ tπ'⌝ ∗ Φ tπ' x d' g' ∗ ⌜syn_pmeta x = prfn_pmeta r⌝ ∗
        ⧖(S d' `max` g') ∗ uniq_body ty x ξi d' g' idx κ' tid l.
  Proof.
    iIntros (Hfold ?) "#LFT #PROPH #UNIQ #Gκ' #Gty #Ok #†κ G £ Own".
    iDestruct "Own" as (x₀ κp γ γf idx ζl) "(#Incl & _ & %Hcm & _ & Tok & [Gh %Hdep0] & Tf & ⧗ & #Bor)".
    iMod (cpd_rtok_unreserve with "LFT PROPH UNIQ Gκ' G Tok Bor") as "[Tok G]";
      [rewrite /lazyE; solve_ndisj|].
    iMod (fractional.frac_split_guard_in_half NllftG G G with "G []")
      as (γh) "[H1 [H2 [#Ghh #Back]]]";
      [rewrite /lazyE; solve_ndisj|iApply guards_refl|].
    iDestruct (guards_transitive with "Ghh Gκ'") as "#Hκ'".
    iDestruct (guards_transitive with "Ghh Gty") as "#Hty".
    have ?: Inhabited (~~𝔄) := populate x₀.
    iMod (proph_idx_bor_gen_acc_rebody_guarded lazyE κ' (uniq_prvar x₀ ξi) (uniq_cell x₀ d g γ)
      idx _ (uniq_gbody κp ty (syn_pmeta x₀) tid l) with "LFT UNIQ Hκ' Tok Bor H1") as (wπ) "[Body Close]";
      [rewrite /lazyE; solve_ndisj|].
    iDestruct (bi.later_or with "Body") as "[Body|[>Tf' _]]"; last first.
    { iDestruct (cpd_tok_excl with "Tf Tf'") as "[]". }
    rewrite cpd_body_cell.
    iMod (lc_fupd_elim_later with "£ Body") as (p1 r1 t1) "(_ & _ & _ & _ & Gh' & Upd)".
    iDestruct (ghost_var_agree with "Gh Gh'") as %(<- & <- & <-)%lstate_t_inj.
    iDestruct (cpd_contents_guarded with "Upd") as "Upd".
    iMod (guarded_upd_run with "Hty H2 Upd") as "(H2 & #⧖1 & (%t1' & %Hag & N))"; [done|].
    iMod (Hfold _ x₀ with "LFT PROPH UNIQ Hty Ok †κ H2 ⧖1 N")
      as "[H2 (%x & %d2 & %g2 & Eqz & %Hpm & #⧖2 & Pt & Gho)]"; [done|].
    iMod (ghost_var_update_halves (lstate_triv x) with "Gh Gh'") as "[Gh Gh']".
    iMod (uniq_gbody_triv_close_ex κp ty γ tid l x d2 g2 d2 g2 γ with "Gh' [Pt Gho]")
      as (fbs Hfbs) "Body".
    { iNext. iApply (uniq_payload_intro with "[] Gho Pt").
      iApply (persistent_time_receipt_mono with "⧖2"). lia. }
    iSpecialize ("Close" $! (uniq_cell x d2 g2 γ) (uniq_cellπ x fbs d2 g2 γ)).
    iMod (fupd_mask_mono with "(Close [] [Body] [Tf])") as (idx') "(Tok & #Bor' & H1)";
      [rewrite /lazyE; solve_ndisj|by iApply uniq_pc_upd_cellπ| | |].
    { by rewrite -Hpm. }
    { iIntros "!>" (c2 w2) "P". iModIntro. iNext. iRight. iFrame. }
    iMod (fupd_mask_mono with "(Back H1 H2)") as "$"; [rewrite /lazyE; solve_ndisj|].
    iModIntro. iExists t1', x, d2, g2, idx'. iFrame "Eqz". iSplit; [done|].
    iSplit; [iPureIntro; destruct Hcm as [-> _]; done|].
    iSplit; [iApply (persistent_time_receipt_mono with "⧖2"); lia|].
    iApply (uniq_body_from_parts with "Incl [Gh Tok] ⧗ [Bor']").
    - rewrite /uniq_tokγ (uniq_bor_tok_retarget _ x₀). iFrame.
    - by rewrite /uniq_persγ Hpm (uniq_idx_bor_gen_retarget _ _ x₀).
  Qed.

  Lemma cpd_own_unblock_fold {𝔄} (lt: lty 𝔄) κ κ' ξi p r tπ d g tid l G :
    owned0_unblock_fold lt κ tid → Timeless G →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗
    (G &&{↑NllftG}&&> @[κ']) -∗ (G &&{↑NllftG}&&> @[ty_lft (lty_fold lt)]) -∗
    pat_ok κ p -∗ [†κ] -∗ G -∗ £1 -∗
    cpd_own_t κ' ξi (lty_fold lt) p (ltype_obown true false true false lt 0) r tπ d g tid l ={lazyE}=∗
      G ∗ ∃ x d' g' idx, ▷ (prfn_den r :== vπ x) ∗ ⌜syn_pmeta x = prfn_pmeta r⌝ ∗ ⧖(S d' `max` g') ∗
        uniq_body (lty_fold lt) x ξi d' g' idx κ' tid l.
  Proof.
    iIntros (Hfold ?) "#LFT #PROPH #UNIQ #Gκ' #Gty #Ok #†κ G £ Own".
    iMod (cpd_own_unblock_fold_gen (lty_fold lt) _ (λ t x _ _, ▷ (prfn_den r :== vπ x))%I
      with "LFT PROPH UNIQ Gκ' Gty Ok †κ G £ Own") as "[$ (%t & %x & %d' & %g' & %idx & %Hag & Eqz & H)]".
    { iIntros (tπ' x₀ G' ? Hm) "LFT' PROPH' UNIQ' Gty' Ok' †κ' G' ⧖ N".
      by iApply (Hfold with "LFT' PROPH' UNIQ' Gty' Ok' †κ' G' ⧖ N"). }
    iModIntro. iExists x, d', g', idx. iFrame.
  Qed.

  (** The fancy values of the values of compound and pointer types. *)
  Definition fields_fval {𝔄l} (xs: plist (~~) 𝔄l) : option (list FValue) :=
    mapM id (plist_to_list (pmap (λ _ x, syn_fval x) xs)).

  Lemma fields_fval_cons {𝔄 𝔄l} (x: ~~𝔄) (xs: plist (~~) 𝔄l) fv fvs :
    syn_fval x = Some fv → fields_fval xs = Some fvs →
    fields_fval (𝔄l:=𝔄 :: 𝔄l) (x -:: xs) = Some (fv :: fvs).
  Proof. rewrite /fields_fval /=. by intros -> ->. Qed.

  Lemma ty_fval_struct {𝔄l} L (ty: type (structₛ L 𝔄l)) xs fvs :
    fields_fval xs = Some fvs → fv_top <$> fvs = fvs → ty.(ty_fval) xs = Some (FVTuple fvs).
  Proof. rewrite -!ty_fval_eq /fields_fval /=. intros -> Ht. by rewrite /= Ht. Qed.

  Lemma ty_fval_pinj {EL 𝔄l} (ty: type (enumₛ EL 𝔄l)) i (tyi: type (𝔄l !!ₗ i)) y fv :
    tyi.(ty_fval) y = Some fv →
    ty.(ty_fval) (pinj i y) = Some (FVVariant (Z.of_nat (fin_to_nat i)) fv).
  Proof. rewrite -!ty_fval_eq syn_fval_pinj. by intros ->. Qed.

  (** The fancy value of a unique borrow of a valid referent (a fat pointer for a slice). *)
  Lemma ty_fval_uniq_bor_gen {𝔄} (ty: type (uniq_borₛ 𝔄)) l' x ξi d g idx :
    ptr_valid l' → pm_valid (syn_pmeta x) →
    ty.(ty_fval) (l', x, ξi, d, g, idx) = Some (fv_lift (ptr_value l' (syn_pmeta x))).
  Proof. intros. rewrite -ty_fval_eq (syn_fval_val _ (ptr_value l' (syn_pmeta x))) //. by apply syn_val_uniq_bor_gen. Qed.

  (** The bytes of a simple place in [Owned m] mode can be forced, once all its blocked
      lifetimes are dead (via the membership condition), with the mask [lazyB] and
      without a guard: they are the bytes of a value of the folded type. Its ghost part
      is folded back in a lazy update (as [ltype_owned_bytes_unblock]). *)
  (** ** Exact bytes of a node ([design_docs/byte-prophecies.md], §5.3)

      The joint equalizer of the denotation of a refinement and a byte state with a value and
      exact bytes ([place_rfn_brel] for a node). *)
  Definition prfn_beqz {𝔄} (r: prfn 𝔄) (bπ: proph btree) (x: ~~𝔄) (fbs: list fbyte)
      : iProp Σ :=
    (λ π, (prfn_den r π, bt_bytes (bπ π))) :== (λ π, (vπ x π, fbs)).

  Lemma proph_eqz_bconst {A B} (u v: proph A) (k: B) :
    u :== v -∗ (λ π, (u π, k)) :== (λ π, (v π, k)).
  Proof.
    iIntros "E". iDestruct (proph_eqz_pair with "E []") as "E"; [iApply proph_eqz_refl|].
    iApply (proph_eqz_eq with "E"); by fun_ext=> π.
  Qed.

  Lemma proph_eqz_bpair {A A' B B'} (u v: proph A) (b: proph B) (k: B)
      (u' v': proph A') (b': proph B') (k': B') :
    (λ π, (u π, b π)) :== (λ π, (v π, k)) -∗ (λ π, (u' π, b' π)) :== (λ π, (v' π, k')) -∗
    (λ π, ((u π, u' π), (b π, b' π))) :== (λ π, ((v π, v' π), (k, k'))).
  Proof.
    iIntros "E E'". iDestruct (proph_eqz_pair with "E E'") as "E".
    iDestruct (proph_eqz_constr (λ p: (A * B) * (A' * B'), ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      (λ q: (A * A') * (B * B'), ((q.1.1, q.2.1), (q.1.2, q.2.2))) with "E") as "E";
      [by intros [[??][??]]|].
    iApply (proph_eqz_eq with "E"); by fun_ext=> π.
  Qed.

  Lemma proph_eqz_bfst {A B} (u v: proph A) (b: proph B) (k: B) :
    (λ π, (u π, b π)) :== (λ π, (v π, k)) -∗ u :== v.
  Proof. iIntros "E". iApply (proph_eqz_fst_const with "E"). Qed.

  Lemma proph_eqz_bimpl {A A' B B'} (u v: proph A) (b: proph B) (k: B) (U V: proph A')
      (bb: proph B') (k': B') (h: A' → A) :
    (∀ π, v π = h (V π)) →
    (∀ π, u π = v π → b π = k → U π = V π ∧ bb π = k') →
    (λ π, (u π, b π)) :== (λ π, (v π, k)) -∗ (λ π, (U π, bb π)) :== (λ π, (V π, k')).
  Proof.
    intros Hh H. apply (proph_eqz_combine1 _ _ _ _ (λ p, (h p.1, k))).
    - intros π. by rewrite /= Hh.
    - intros π [= Hu Hb]. by destruct (H π Hu Hb) as [-> ->].
  Qed.

  Lemma prfn_beqz_eqz {𝔄} (r: prfn 𝔄) bπ x fbs :
    prfn_beqz r bπ x fbs -∗ prfn_den r :== vπ x.
  Proof. iApply proph_eqz_bfst. Qed.

  (** A leaf: the joint equalizer of its refinement. *)
  Lemma place_rfn_brel_beqz {𝔄} (lr: place_rfn 𝔄) (bπ: proph (list fbyte)) tπ x fbs :
    (∀ π, bt_bytes (tπ π) = bπ π) →
    place_rfn_brel lr bπ x fbs -∗ ▷ prfn_beqz (inl lr) tπ x fbs.
  Proof.
    iIntros (Ht) "B". iDestruct (place_rfn_brel_eqz with "B") as "B". iNext.
    rewrite /prfn_beqz prfn_den_inl. iApply (proph_eqz_eq with "B"); [|done].
    fun_ext=> π. by rewrite Ht.
  Qed.

  Lemma place_rfn_brel_beqz_leaf {𝔄} (lr: place_rfn 𝔄) (bπ: proph (list fbyte)) tπ x fbs :
    (∀ π, tπ π = bt_leaf (bπ π)) →
    place_rfn_brel lr bπ x fbs -∗ ▷ prfn_beqz (inl lr) tπ x fbs.
  Proof. intros Ht. apply place_rfn_brel_beqz. intros π. by rewrite Ht. Qed.

  (** The contents of the conclusion of the exact unblocking of a node, at the type [ty], the
      refinement [r] and the byte state [bπ]. *)
  Definition elem_bytes_unblock {𝔄} (bk: bkend) (m: nat) (ty: type 𝔄) (r: prfn 𝔄)
      (bπ: proph btree) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    ∃ fv fbs, bkfbytes_x bk l fbs ∗ fbytes_g_at ty l fv fbs ∗ guarded_upd lazyE @[ty_lft ty]
      (∃ x d' g', ⌜ty.(ty_fval) x = Some fv⌝ ∗ ▷ prfn_beqz r bπ x fbs ∗
        ⧖((m + S d') `max` g') ∗ ▷^m ty.(ty_gho_own) x d' g' tid).

  Lemma bk_wf_nil : ⊢ bk_wf [].
  Proof. done. Qed.

  (** At the backend [[]]: the exact bytes in memory. *)
  Lemma elem_bytes_unblock_nil {𝔄} m (ty: type 𝔄) r bπ tid l :
    elem_bytes_unblock [] m ty r bπ tid l ⊣⊢
      ∃ fv fbs, fbytes_at ty l fv fbs ∗ guarded_upd lazyE @[ty_lft ty]
        (∃ x d' g', ⌜ty.(ty_fval) x = Some fv⌝ ∗ ▷ prfn_beqz r bπ x fbs ∗
          ⧖((m + S d') `max` g') ∗ ▷^m ty.(ty_gho_own) x d' g' tid).
  Proof.
    rewrite /elem_bytes_unblock. setoid_rewrite fbytes_at_g. setoid_rewrite bkfbytes_x_nil.
    iSplit.
    - iIntros "(%fv & %fbs & B & G & U)". iExists fv, fbs. iFrame.
    - iIntros "(%fv & %fbs & [B G] & U)". iExists fv, fbs. iFrame.
  Qed.

  (** An opened node cannot coexist with the death of a lifetime that includes all the
      blocked lifetimes of its pattern ([lft_open_dead]): its fold-back is vacuous. *)
  Lemma opened_bnode_dead {𝔄} o child p (r: prfn 𝔄) bπ d g tid l κ E (P: iProp Σ) :
    ↑NllftG ⊆ E → pat_ok κ p -∗ [†κ] -∗ opened_bnode o child p r bπ d g tid l ={E}=∗ P.
  Proof.
    iIntros (?) "Ok †κ N". destruct p; try done. iDestruct "N" as "[O _]".
    iDestruct (lft_open_m_one with "O") as "O".
    rewrite /pat_ok /=. iDestruct "Ok" as "[Incl _]".
    by iMod (lft_open_dead with "O Incl †κ") as "[]".
  Qed.

  (** The bytes of a place at the backend [bk] (below unfolded unions): its plain bytes in
      memory or at [bk] ([bkfbytes_x]), apart from the rest of its frozen bytes. *)
  Definition owned_bytes_unblock {𝔄} (lt: lty 𝔄) (κ: lft) (tid: thread_id) : Prop :=
    ∀ bk iv m p r bπ d g l, ⊢ llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ bk_wf bk -∗ pat_ok κ p -∗
      [†κ] -∗ ⧖((m + S d) `max` g) -∗ ltype_obownb bk true false false iv lt m p r bπ d g tid l
      ={lazyB}=∗ elem_bytes_unblock bk m (lty_fold lt) r bπ tid l.

  Lemma pat_ok_struct_cons κ ps :
    pat_ok κ (PatStruct ps) -∗
      pat_ok κ (default PatLeaf (head ps)) ∗ pat_ok κ (PatStruct (tail ps)).
  Proof.
    destruct ps as [|p ps]; simpl; [iIntros "_"; rewrite /pat_ok /=; by iSplit|].
    rewrite /pat_ok /= big_sepL_app. by iIntros "[$ $]".
  Qed.

  Lemma pat_ok_pat_struct κ p : pat_ok κ p -∗ pat_ok κ (PatStruct (pat_struct p)).
  Proof.
    iIntros "Ok". destruct p as [| | | |ps| | | ]; simpl; try done; by rewrite /pat_ok /=.
  Qed.

  (** The padding of a struct at the backend [bk]: its bytes in memory or at [bk]. *)
  Lemma struct_vpad_atb_pad bk L 𝔄l pm l bs :
    struct_vpad_atb bk L false 𝔄l pm l bs ⊢
      ⌜length bs = struct_size L 𝔄l⌝ ∗ ⌜thin_ptr_aligned l (syn_align (structₛ L 𝔄l))⌝ ∗
      [∗ list] i ↦ b ∈ bs, if decide (in_field (struct_fields L 𝔄l) i) then emp
        else bkfbx bk (l +ₗ i) (inr b).
  Proof.
    destruct bk as [|γ bk]; simpl.
    - rewrite /struct_vpad_at /pad_own_at. iIntros "[[$ P] $]". iApply (big_sepL_mono with "P").
      iIntros (i b _) "H". case_decide; [done|]. by iLeft.
    - rewrite /pad_own_atb. iIntros "[[$ P] $]". iApply (big_sepL_mono with "P").
      iIntros (i b _) "H". case_decide; [done|]. iRight.
      rewrite /bkmt /bkbytes /bkfbytes /= shift_thin_ptr_0. by iDestruct "H" as "[$ _]".
  Qed.

  Local Lemma big_sepL_zip_fst_sepL2 {A B C} (Φ: A → C → iProp Σ) (fs: list (A * B)) (cs: list C) :
    length fs = length cs →
    ([∗ list] p ∈ zip fs.*1 cs, Φ p.1 p.2) ⊢ [∗ list] f; c ∈ fs; cs, Φ f.1 c.
  Proof.
    revert cs. induction fs as [|f fs IH]; intros [|c cs] Hl; simpl in *; try lia; [done|].
    iIntros "[$ H]". iApply (IH with "H"). lia.
  Qed.

  Local Lemma fields_lengths_zip (offsets: list nat) 𝔄l (fbss: list (list fbyte)) :
    length offsets = length 𝔄l → Forall2 (λ 𝔄 fbs, length fbs = syn_bsize 𝔄) 𝔄l fbss →
    Forall2 (λ (f: nat * mty) (fb: list fbyte), length fb = mty_size f.2)
      (zip offsets (syn_mty <$> 𝔄l)) fbss.
  Proof.
    intros Hl H. revert offsets Hl. induction H as [|𝔄 fb 𝔄l fbss Hfb _ IH]; intros [|o offsets] Hl;
      simpl in *; try lia; constructor; [done|]. apply IH. lia.
  Qed.

  (** The fields of a struct at the backend [bk]: the bytes of each field, and the joint
      equalizer of the denotations of the fields and their byte states. *)
  Local Lemma fields_bytes_unblock {iv: bool} bk κ tid {𝔄l} (lts: hlist lty 𝔄l) offsets m ps rs bπs d g l :
    HForall (λ _ lt, owned_bytes_unblock lt κ tid) lts →
    ⊢ llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ bk_wf bk -∗ pat_ok κ (PatStruct ps) -∗ [†κ] -∗
      ⧖((m + S d) `max` g) -∗
      fields_bnode offsets (hmap (λ _ lt, ltype_obownb bk true false false iv lt m) lts) ps rs bπs d g tid l
        ={lazyB}=∗
      ∃ fvs fbss, ([∗ list] p ∈ zip offsets fbss, bkfbytes_x bk (l +ₗ Z.of_nat p.1) p.2) ∗
        (∃ xs, ⌜fields_fval xs = Some fvs⌝ ∗
          fields_bytes_frz_g l offsets (hmap (λ _ lt, lty_fold lt) lts) xs fbss) ∗
        guarded_upd lazyE @[lft_intersect_list (tyl_lfts (hmap (λ _ lt, lty_fold lt) lts))]
          (∃ (ys: plist (~~) 𝔄l) d' g', ⌜fields_fval ys = Some fvs⌝ ∗
            ▷ ((λ π, (pmap (G:=proph_interp_of_syn_type) (λ 𝔅 (r: prfn 𝔅), prfn_den r π) rs,
                  (λ bπ, bt_bytes (bπ π)) <$> bπs)) :==
               (λ π, (pmap (G:=proph_interp_of_syn_type) (λ 𝔅 (y: ~~𝔅), vπ y π) ys, fbss))) ∗
            ⧖((m + S d') `max` g') ∗
            ▷^m (fields_ty (hmap (λ _ lt, lty_fold lt) lts)).(ty_gho_own) ys d' g' tid).
  Proof.
    intros Hall. revert offsets ps rs bπs.
    induction Hall as [|𝔅 𝔅l lt lts Hlt _ IH]; intros offsets ps rs bπs.
    - destruct rs. cbn [fields_bnode hmap]. iIntros "_ _ _ _ _ _ #⧖ %Hb". rewrite Hb. iModIntro. iExists [], [].
      iSplitR; [by rewrite zip_with_nil_r|]. iSplitR; [by iExists -[]|].
      iApply guarded_upd_intro. iModIntro. iExists -[], d, g. iFrame "⧖".
      iSplit; [done|]. iSplit; [iNext; iApply proph_eqz_refl|]. by iApply bi.laterN_intro.
    - destruct offsets as [|o offsets], bπs as [|bπ bπs]; [by iIntros "_ _ _ _ _ _ _ []"..|].
      destruct rs as [r rs].
      iIntros "#LFT #PROPH #UNIQ #BK Ok #†κ #⧖ [N1 N2]".
      iDestruct (pat_ok_struct_cons with "Ok") as "[Ok1 Ok2]".
      iMod (Hlt with "LFT PROPH UNIQ BK Ok1 †κ ⧖ N1") as (fv1 fbs1) "(Bs1 & B1 & U1)".
      iMod (IH with "LFT PROPH UNIQ BK Ok2 †κ ⧖ N2") as (fvs fbss) "(Bs2 & B2 & U2)".
      iModIntro. iExists (fv1 :: fvs), (fbs1 :: fbss). iSplitL "Bs1 Bs2"; [rewrite /=; iFrame|].
      iSplitL "B1 B2".
      { iDestruct "B1" as (x1 Hx1) "B1". iDestruct "B2" as (xs Hxs) "B2".
        iExists (x1 -:: xs). iFrame. iPureIntro. apply fields_fval_cons; [|done].
        by rewrite (ty_fval_eq (lty_fold lt)). }
      iDestruct (guarded_upd_weaken _ _
        @[lft_intersect_list (tyl_lfts (hmap (λ _ lt, lty_fold lt) (lt +:: lts)))]
        with "[] U1") as "U1".
      { simpl. rewrite lft_intersect_list_app. iApply llftl_intersect_incl_l. }
      iDestruct (guarded_upd_weaken _ _
        @[lft_intersect_list (tyl_lfts (hmap (λ _ lt, lty_fold lt) (lt +:: lts)))]
        with "[] U2") as "U2".
      { simpl. rewrite lft_intersect_list_app. iApply llftl_intersect_incl_r. }
      iDestruct (guarded_upd_sep with "U1 U2") as "U".
      iApply (guarded_upd_mono with "[] U").
      iIntros "[(%y1 & %d1 & %g1 & %Hy1 & Eqz1 & #⧖1 & Gho1)
        (%ys & %d2 & %g2 & %Hys & Eqz2 & #⧖2 & Gho2)] !>".
      iExists (y1 -:: ys), (d1 `max` d2), (g1 `max` g2).
      iSplit; [iPureIntro; apply fields_fval_cons; [by rewrite (ty_fval_eq (lty_fold lt))|done]|].
      iSplitL "Eqz1 Eqz2".
      { iNext. iDestruct (proph_eqz_bpair with "Eqz1 Eqz2") as "E".
        iDestruct (proph_eqz_constr (λ p: (𝔅 * plist proph_interp_of_syn_type 𝔅l) *
            (list fbyte * list (list fbyte)), (p.1.1 -:: p.1.2, p.2.1 :: p.2.2))
          (λ q, ((phd q.1, ptl q.1), (default [] (head q.2), tail q.2))) with "E") as "E";
          [by intros [[??][??]]|].
        iApply (proph_eqz_eq with "E"); by fun_ext=> π. }
      iCombine "⧖1 ⧖2" as "⧖3".
      iSplit. { iApply (persistent_time_receipt_mono with "⧖3"). lia. }
      rewrite /=. iNext. iSplitL "Gho1".
      + iDestruct (ty_gho_own_depth_mono _ _ _ (d1 `max` d2) (g1 `max` g2) with "Gho1")
          as "[$ _]"; lia.
      + iDestruct (ty_gho_own_depth_mono _ _ _ (d1 `max` d2) (g1 `max` g2) with "Gho2")
          as "[$ _]"; lia.
  Qed.

  (** The same at the backend [[]]: the frozen bytes of the fields. *)
  Local Lemma fields_bytes_frz_g_join {𝔄l} l offsets (tyl: typel 𝔄l) xs fbss :
    ([∗ list] p ∈ zip offsets fbss, gfbytes (l +ₗ Z.of_nat p.1) p.2) -∗ fields_bytes_frz_g l offsets tyl xs fbss -∗
    fields_bytes_frz l offsets tyl xs fbss.
  Proof.
    revert offsets fbss. induction tyl as [|𝔄 𝔄l ty tyl IH]; intros [|o offsets] [|fb fbss]; simpl;
      try (by iIntros "_ []"); try (by iIntros "_ %").
    iIntros "[B Bs] [G Gs]". iSplitL "B G"; [rewrite bytes_frz_g_split; iFrame|].
    iApply (IH with "Bs Gs").
  Qed.

  Local Lemma fields_bytes_unblock_nil {iv: bool} κ tid {𝔄l} (lts: hlist lty 𝔄l) offsets m ps rs bπs d g l :
    HForall (λ _ lt, owned_bytes_unblock lt κ tid) lts →
    ⊢ llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ pat_ok κ (PatStruct ps) -∗ [†κ] -∗
      ⧖((m + S d) `max` g) -∗
      fields_bnode offsets (hmap (λ _ lt, ltype_obown true false false iv lt m) lts) ps rs bπs d g tid l
        ={lazyB}=∗
      ∃ fvs fbss, (∃ xs, ⌜fields_fval xs = Some fvs⌝ ∗
          fields_bytes_frz l offsets (hmap (λ _ lt, lty_fold lt) lts) xs fbss) ∗
        guarded_upd lazyE @[lft_intersect_list (tyl_lfts (hmap (λ _ lt, lty_fold lt) lts))]
          (∃ (ys: plist (~~) 𝔄l) d' g', ⌜fields_fval ys = Some fvs⌝ ∗
            ▷ ((λ π, (pmap (G:=proph_interp_of_syn_type) (λ 𝔅 (r: prfn 𝔅), prfn_den r π) rs,
                  (λ bπ, bt_bytes (bπ π)) <$> bπs)) :==
               (λ π, (pmap (G:=proph_interp_of_syn_type) (λ 𝔅 (y: ~~𝔅), vπ y π) ys, fbss))) ∗
            ⧖((m + S d') `max` g') ∗
            ▷^m (fields_ty (hmap (λ _ lt, lty_fold lt) lts)).(ty_gho_own) ys d' g' tid).
  Proof.
    iIntros (Hall) "LFT PROPH UNIQ Ok †κ ⧖ N".
    iMod (fields_bytes_unblock [] with "LFT PROPH UNIQ [] Ok †κ ⧖ N") as (fvs fbss) "(Bs & (%xs & %Hxs & B) & U)";
      [done|by iApply bk_wf_nil|].
    iModIntro. iExists fvs, fbss. iFrame "U". iExists xs. iSplit; [done|].
    iApply (fields_bytes_frz_g_join with "[Bs] B").
    iApply (big_sepL_mono with "Bs"). intros. by rewrite bkfbytes_x_nil.
  Qed.

  (** ** Slice places

      The bytes of the elements of a slice place (of simple elements) can be forced in the
      same way ([slice_bytes_unblock], for each element type [ty] of the folded type
      [slice_ty ty]: the folded type of a slice place is unsized, its bytes are those of its
      elements): the exact bytes of the elements, with lazily the ghost parts of the elements
      and the joint equalizer of the slice place at its byte tree ([slice_elems_unblock]). An
      array viewed as a slice place ([AsSliceLty]) is then folded as the struct of its
      elements, and a part seen as an array ([AsArrayLty]) is unblocked as the array. *)
  Definition slice_elems_unblock {𝔅} (bk: bkend) (m: nat) (ty: type 𝔅) (es: list (prfn 𝔅))
      (bπ: proph btree) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    ∃ fvs fbss, bkfbytes_x bk l (concat fbss) ∗
      (∃ xs, ⌜length xs = length es ∧ mapM (ty_fval ty) xs = Some fvs⌝ ∗
        [∗ list] j ↦ x; fb ∈ xs; fbss, bytes_frz_g ty (l +ₗ (j * syn_bsize 𝔅)%nat) x fb) ∗
      guarded_upd lazyE @[tyl_lft (hreplicate (length es) ty)]
        (∃ (ys: list (~~𝔅)) d' g', ⌜mapM (ty_fval ty) ys = Some fvs⌝ ∗
          ▷ prfn_beqz (𝔄:=sliceₛ 𝔅) (inr es) bπ ys (concat fbss) ∗
          ⧖((m + S d') `max` g') ∗ ▷^m [∗ list] y ∈ ys, ty.(ty_gho_own) y d' g' tid).

  Definition slice_bytes_unblock {𝔄} : lty 𝔄 → lft → thread_id → Prop :=
    match 𝔄 return lty 𝔄 → lft → thread_id → Prop with
    | sliceₛ 𝔅 => λ lt κ tid, ∀ bk iv (ty: type 𝔅) m p r bπ d g l, lty_fold lt = slice_ty ty →
        prfn_sjok r → ArrayLen (length (prfn_list r)) →
        ⊢ llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ bk_wf bk -∗ pat_ok κ p -∗ [†κ] -∗
          ⧖((m + S d) `max` g) -∗ ltype_obownb bk true false true iv lt m p r bπ d g tid l
          ={lazyB}=∗ slice_elems_unblock bk m ty (prfn_list r) bπ tid l
    | _ => λ _ _ _, True
    end.

  (** Two element types of the same slice type have the same lifetimes, bytes and ghost
      ownership. *)
  Lemma elem_bytes_unblock_slice_eq {𝔄} bk m (ty0 ty: type 𝔄) r bπ tid l :
    slice_ty ty0 = slice_ty ty → elem_bytes_unblock bk m ty0 r bπ tid l ⊢ elem_bytes_unblock bk m ty r bπ tid l.
  Proof.
    intros Heq. have Hl : ty_lfts ty0 = ty_lfts ty := f_equal ty_lfts Heq.
    have Hg : ∀ x d g tid', ty0.(ty_gho_own) x d g tid' ⊣⊢ ty.(ty_gho_own) x d g tid'.
    { intros x d g tid'. have H := f_equal (λ t: type (sliceₛ 𝔄), t.(ty_gho_own) [x] d g tid') Heq.
      simpl in H. rewrite -(right_id emp%I bi_sep (ty0.(ty_gho_own) x d g tid')) H.
      by rewrite right_id. }
    have Hf : ∀ x, ty0.(ty_fval) x = ty.(ty_fval) x by intros; rewrite -!ty_fval_eq.
    rewrite /elem_bytes_unblock /fbytes_g_at Hl. iIntros "(%fv & %fbs & Bs & (%x & %Hx & B) & U)".
    iExists fv, fbs. iFrame "Bs". iSplitL "B".
    { iExists x. rewrite -Hf. iSplit; [done|]. iApply (bytes_frz_g_same with "B"). }
    iApply (guarded_upd_mono with "[] U").
    iIntros "(%y & %d' & %g' & %Hy & Eqz & ⧖ & Gho) !>". iExists y, d', g'. rewrite -Hf Hg.
    by iFrame.
  Qed.

  Lemma pat_ok_nth κ p j : pat_ok κ p -∗ pat_ok κ (pat_nth p j).
  Proof.
    iIntros "Ok". iDestruct (pat_ok_struct with "Ok") as "Ok". rewrite /pat_nth.
    destruct (pat_struct p !! j) eqn:Hj; simpl; [|iApply pat_ok_leaf].
    by iApply (big_sepL_lookup with "Ok").
  Qed.

  Lemma shift_thin_ptr_stride (l: thin_ptr) (k j sz: nat) :
    (l +ₗ (k * sz)%nat) +ₗ (j * sz)%nat = l +ₗ ((k + j) * sz)%nat.
  Proof. rewrite shift_thin_ptr_assoc. f_equal. lia. Qed.

  (** The bytes of a place at a fat position in [Owned m] mode (the referent of a unique
      borrow, or the tail of a struct with a slice tail there), at the metadata and the
      alignment of the borrow ([fat_meta]), at a byte state [bπ], can be forced, once all its
      blocked lifetimes are dead: they are exact root bytes of a value of the folded type
      ([rfbytes_at]), whose ghost part and joint equalizer are in a lazy update. *)
  Definition fat_bytes_unblock {𝔄} (lt: lty 𝔄) (κ: lft) (tid: thread_id) : Prop :=
    ∀ iv m p r bπ d g l (x₀: ~~𝔄), fat_meta (lty_fold lt) r x₀ l →
    ⊢ llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ pat_ok κ p -∗ [†κ] -∗ ⧖((m + S d) `max` g) -∗
      ltype_obown true false true iv lt m p r bπ d g tid l ={lazyB}=∗
      ∃ fv fbs, rfbytes_at (lty_fold lt) (syn_pmeta x₀) l fv fbs ∗
        guarded_upd lazyE @[ty_lft (lty_fold lt)]
        (∃ x d' g', ⌜(lty_fold lt).(ty_fval) x = Some fv⌝ ∗ ▷ prfn_beqz r bπ x fbs ∗
          ⧖((m + S d') `max` g') ∗ ▷^m (lty_fold lt).(ty_gho_own) x d' g' tid).

  (** ** The root bytes of a slice place

      A slice place directly below a unique borrow (the referent of [&uniq [T]]) is folded
      back into the root bytes of the slice ([rbytes], at the fixed length of the borrow):
      the bytes of its elements and the (empty) padding of the array of its elements. *)

  (** The padding of an array is empty: only its alignment. *)
  Lemma in_field_array n 𝔄 i :
    (i < n * syn_bsize 𝔄)%nat → in_field (struct_fields (array_lay n 𝔄) (replicate n 𝔄)) i.
  Proof.
    intros Hi. have Hsz : (0 < syn_bsize 𝔄)%nat by destruct (syn_bsize 𝔄); lia.
    set j := (i `div` syn_bsize 𝔄)%nat.
    have Hj : (j < n)%nat by apply Nat.div_lt_upper_bound; lia.
    exists ((j * syn_bsize 𝔄)%nat, syn_mty 𝔄). split.
    - apply elem_of_list_lookup_2 with j.
      rewrite /struct_fields struct_offsets_array fmap_replicate.
      apply lookup_array_fields. done.
    - simpl. rewrite -/(syn_bsize 𝔄). have := Nat.div_mod i (syn_bsize 𝔄).
      have := Nat.mod_upper_bound i (syn_bsize 𝔄). rewrite /j. lia.
  Qed.

  Lemma struct_pad_array n 𝔄 l :
    thin_ptr_aligned l (syn_align 𝔄) → ⊢ struct_pad (array_lay n 𝔄) (replicate n 𝔄) l.
  Proof.
    intros Hal. rewrite /struct_pad. iSplit; [|by rewrite syn_align_array].
    have Hsz : struct_size (array_lay n 𝔄) (replicate n 𝔄) = (n * syn_bsize 𝔄)%nat.
    { by rewrite /struct_size struct_lay_array_syn. }
    iExists (replicate (struct_size (array_lay n 𝔄) (replicate n 𝔄)) inhabitant).
    rewrite length_replicate. iSplit; [done|]. iApply big_sepL_intro. iIntros "!>" (i b Hb).
    apply lookup_replicate in Hb as [_ Hi]. rewrite Hsz in Hi.
    by rewrite decide_True; [|apply in_field_array].
  Qed.

  Lemma ltype_bown_snode_inl {iv: bool} {𝔄} (lt: lty 𝔄) v m p lr bπ d g tid l :
    lty_uknode UESl lt → ltype_obown true false v iv lt m p (inl lr) bπ d g tid l ⊢ False.
  Proof. destruct lt; try done; intros _; by iIntros "[]". Qed.

  Lemma ltype_bown_leafb {iv: bool} {𝔄} (lt: lty 𝔄) m p r tπ d g tid l :
    lty_ileafb lt = true →
    ltype_obown true false true iv lt m p r tπ d g tid l ⊢
      ∃ bπ, ⌜∀ π, bt_bytes (tπ π) = bπ π⌝ ∗ rleaf_bown false m (lty_fold lt) p r bπ d g tid l.
  Proof.
    destruct lt; try done; intros Hl; try done; simpl in Hl |- *; try rewrite Hl;
      first [iIntros "(%bπ & %Ht & H)"; iExists bπ; iFrame "H"; iPureIntro; intros π; by rewrite Ht
            |iIntros "(%bπ & %cur & %Ht & H)"; iExists bπ; iFrame "H"; iPureIntro; intros π; by rewrite Ht].
  Qed.

  Lemma parray_to_list_inj {A} {F: A → Type} {X} n (xs ys: plist F (replicate n X)) :
    parray_to_list xs = parray_to_list ys → xs = ys.
  Proof.
    intros H. rewrite -(parray_set_to_list n xs) -(parray_set_to_list n ys) H.
    apply parray_set_full. apply length_parray_to_list.
  Qed.

  Lemma parray_vπ_to_list {𝔄} n (x: ~~(arrayₛ n 𝔄)) π :
    parray_to_list (vπ (𝔄:=arrayₛ n 𝔄) x π) = vπ (𝔄:=sliceₛ 𝔄) (array_to_list x) π.
  Proof.
    induction n as [|n IH]; [by destruct x|]. destruct x as [x xs].
    rewrite /= parray_to_list_cons. f_equal. apply (IH xs).
  Qed.

  Lemma tyl_lfts_hreplicate_add {𝔄} (ty: type 𝔄) n1 n2 :
    tyl_lfts (hreplicate (n1 + n2) ty) = tyl_lfts (hreplicate n1 ty) ++ tyl_lfts (hreplicate n2 ty).
  Proof.
    induction n1 as [|n1 IH]; [done|]. rewrite /tyl_lfts /= -app_assoc. f_equal. exact IH.
  Qed.

  Lemma tyl_lft_hreplicate_S {𝔄} (ty: type 𝔄) n :
    tyl_lft (hreplicate (S n) ty) = ty_lft ty ⊓ tyl_lft (hreplicate n ty).
  Proof. by rewrite /tyl_lft /tyl_lfts /= lft_intersect_list_app. Qed.

  (** The lifetime of an element type is included in that of any number of elements. *)
  Lemma tyl_lft_hreplicate_incl {𝔄} (ty: type 𝔄) n : ⊢ ty_lft ty ⊑ tyl_lft (hreplicate n ty).
  Proof.
    induction n as [|n IH]; [iApply lft_incl_static|]. rewrite tyl_lft_hreplicate_S.
    iApply (llftl_incl_glb with "[] []"); [iApply lft_incl_refl|iApply IH].
  Qed.

  (** The contents of the elements of a slice, as the exact bytes of the elements of the slice
      of their values and, lazily, its ghost part and the joint equalizer. *)
  Local Lemma elems_bytes_list {𝔄} bk (ty: type 𝔄) m d g tid l k (es: list (prfn 𝔄)) bπs :
    ⧖((m + S d) `max` g) -∗
    ([∗ list] j ↦ e; bπ ∈ es; bπs, elem_bytes_unblock bk m ty e bπ tid (l +ₗ ((k + j) * syn_bsize 𝔄)%nat)) -∗
    ∃ fvs fbss, ([∗ list] j ↦ fb ∈ fbss, bkfbytes_x bk (l +ₗ ((k + j) * syn_bsize 𝔄)%nat) fb) ∗
      (∃ xs, ⌜length xs = length es ∧ mapM (ty_fval ty) xs = Some fvs⌝ ∗
        [∗ list] j ↦ x; fb ∈ xs; fbss, bytes_frz_g ty (l +ₗ ((k + j) * syn_bsize 𝔄)%nat) x fb) ∗
      guarded_upd lazyE @[tyl_lft (hreplicate (length es) ty)]
        (∃ ys d' g', ⌜mapM (ty_fval ty) ys = Some fvs⌝ ∗
          ▷ ((λ π, ((λ e, prfn_den e π) <$> es, (λ bπ, bt_bytes (bπ π)) <$> bπs)) :==
             (λ π, ((λ y, vπ y π) <$> ys, fbss))) ∗
          ⧖((m + S d') `max` g') ∗ ▷^m [∗ list] y ∈ ys, ty.(ty_gho_own) y d' g' tid).
  Proof.
    revert k bπs. induction es as [|e es IH]; intros k bπs; iIntros "#⧖ H".
    - iDestruct (big_sepL2_nil_inv_l with "H") as %->.
      iExists nil, nil. iSplitR; [done|]. iSplitR; [iExists nil; by iSplit|].
      iApply guarded_upd_intro. iModIntro. iExists nil, d, g. iFrame "⧖".
      iSplit; [done|]. iSplit; [iNext; iApply proph_eqz_refl|by iApply bi.laterN_intro].
    - iDestruct (big_sepL2_cons_inv_l with "H") as (bπ bπs' ->) "[(%fv1 & %fbs1 & Bs1 & B1 & U1) H]".
      rewrite Nat.add_0_r.
      iDestruct (IH (S k) bπs' with "⧖ [H]") as (fvs fbss) "(Bs2 & B2 & U2)".
      { iApply (big_sepL2_mono with "H"). intros j e' bπ' _ _. by rewrite Nat.add_succ_r. }
      iExists (fv1 :: fvs), (fbs1 :: fbss). iSplitL "Bs1 Bs2".
      { rewrite big_sepL_cons Nat.add_0_r. iFrame "Bs1".
        iApply (big_sepL_mono with "Bs2"). intros j fb _. by rewrite Nat.add_succ_r. }
      iSplitL "B1 B2".
      { iDestruct "B1" as (x1 Hx1) "B1". iDestruct "B2" as (xs [Hl Hxs]) "B2".
        iExists (x1 :: xs). rewrite big_sepL2_cons Nat.add_0_r. iFrame "B1".
        iSplit; [iPureIntro; split; [by rewrite /= Hl|by rewrite /= Hx1 Hxs]|].
        iApply (big_sepL2_mono with "B2"). intros j x fb _ _. by rewrite Nat.add_succ_r. }
      iDestruct (guarded_upd_weaken _ _ @[tyl_lft (hreplicate (length (e :: es)) ty)]
        with "[] U1") as "U1".
      { rewrite /= tyl_lft_hreplicate_S. iApply llftl_intersect_incl_l. }
      iDestruct (guarded_upd_weaken _ _ @[tyl_lft (hreplicate (length (e :: es)) ty)]
        with "[] U2") as "U2".
      { rewrite /= tyl_lft_hreplicate_S. iApply llftl_intersect_incl_r. }
      iDestruct (guarded_upd_sep with "U1 U2") as "U".
      iApply (guarded_upd_mono with "[] U").
      iIntros "[(%y1 & %d1 & %g1 & %Hy1 & Eqz1 & #⧖1 & Gho1)
        (%ys & %d2 & %g2 & %Hys & Eqz2 & #⧖2 & Gho2)] !>".
      iExists (y1 :: ys), (d1 `max` d2), (g1 `max` g2).
      iSplit; [iPureIntro; by rewrite /= Hy1 Hys|].
      iSplitL "Eqz1 Eqz2".
      { iNext. iDestruct (proph_eqz_bpair with "Eqz1 Eqz2") as "E".
        iDestruct (proph_eqz_constr (λ p: (𝔄 * list 𝔄) * (list fbyte * list (list fbyte)),
            (p.1.1 :: p.1.2, p.2.1 :: p.2.2))
          (λ q, ((default (vπ y1 inhabitant) (head q.1), tail q.1),
            (default [] (head q.2), tail q.2)))
          with "E") as "E"; [by intros [[??][??]]|].
        iApply (proph_eqz_eq with "E"); by fun_ext=> π. }
      iCombine "⧖1 ⧖2" as "⧖3".
      iSplit. { iApply (persistent_time_receipt_mono with "⧖3"). lia. }
      iNext. rewrite big_sepL_cons. iSplitL "Gho1".
      + iDestruct (ty_gho_own_depth_mono _ _ _ (d1 `max` d2) (g1 `max` g2) with "Gho1")
          as "[$ _]"; lia.
      + iApply (big_sepL_mono with "Gho2"). iIntros (j y _) "G".
        iDestruct (ty_gho_own_depth_mono _ _ _ (d1 `max` d2) (g1 `max` g2) with "G")
          as "[$ _]"; lia.
  Qed.

  (** The lengths of the bytes of the elements. *)
  Local Lemma elems_bytes_lengths {𝔄} (ty: type 𝔄) l (xs: list (~~𝔄)) fbss :
    ([∗ list] j ↦ x; fb ∈ xs; fbss, bytes_frz_g ty (l +ₗ (j * syn_bsize 𝔄)%nat) x fb) -∗
    ⌜Forall (λ fb, length fb = syn_bsize 𝔄) fbss ∧ length fbss = length xs⌝.
  Proof.
    iIntros "B". iDestruct (big_sepL2_length with "B") as %Hl'.
    iAssert ⌜∀ j fb, fbss !! j = Some fb → length fb = syn_bsize 𝔄⌝%I as %Hj.
    { iIntros (j fb Hj).
      destruct (lookup_lt_is_Some_2 xs j) as [x Hx]; [apply lookup_lt_Some in Hj; lia|].
      iDestruct (big_sepL2_lookup with "B") as "Bj"; [done|done|]. by iApply bytes_frz_g_length. }
    iPureIntro. split; [by apply Forall_lookup|done].
  Qed.

  (** The contents of the elements of a slice place, element by element, at the
      concatenation [elems_tree] of their byte states. *)
  Lemma slice_elems_unblock_of_elems {𝔄} bk (ty: type 𝔄) m d g tid l es bπ bπs :
    (∀ π, bπ π = elems_tree bπs π) →
    ⧖((m + S d) `max` g) -∗
    ([∗ list] j ↦ e; bπ' ∈ es; bπs, elem_bytes_unblock bk m ty e bπ' tid (l +ₗ (j * syn_bsize 𝔄)%nat)) -∗
    slice_elems_unblock bk m ty es bπ tid l.
  Proof.
    iIntros (Hbπ) "#⧖ E".
    iDestruct (elems_bytes_list bk ty m d g tid l 0 es bπs with "⧖ [E]") as (fvs fbss) "(Bs & B & U)"; [done|].
    iAssert ⌜Forall (λ fb, length fb = syn_bsize 𝔄) fbss ∧ length fbss = length es⌝%I
      as %[Hfl Hfn].
    { iDestruct "B" as (xs [Hl _]) "B". iDestruct (elems_bytes_lengths with "B") as %[? ?].
      iPureIntro. split; [done|lia]. }
    iExists fvs, fbss. iSplitL "Bs"; [by rewrite (bkfbytes_x_concat _ _ (syn_bsize 𝔄))|].
    iSplitL "B"; [done|].
    iApply (guarded_upd_mono with "[] U").
    iIntros "(%ys & %d' & %g' & %Hys & Eqz & ⧖' & Gho) !>". iExists ys, d', g'. iFrame "⧖' Gho".
    iSplit; [done|]. iNext.
    rewrite /prfn_beqz. iApply (proph_eqz_bimpl _ _ _ _ _ _ _ _ id with "Eqz"); [done|]. intros π Hu Hb.
    split; [exact Hu|by rewrite Hbπ -Hb /elems_tree /= -list_fmap_compose].
  Qed.

  Lemma mapM_app_Some {A B} (f: A → option B) xs1 xs2 ys1 ys2 :
    mapM f xs1 = Some ys1 → mapM f xs2 = Some ys2 → mapM f (xs1 ++ xs2) = Some (ys1 ++ ys2).
  Proof. rewrite !mapM_Some. by apply Forall2_app. Qed.

  (** The contents of the elements of the two parts of a split slice place. *)
  Lemma slice_elems_unblock_app {𝔄} bk (ty: type 𝔄) m tid l es1 es2 bπ1 bπ2 :
    slice_elems_unblock bk m ty es1 bπ1 tid l -∗
    slice_elems_unblock bk m ty es2 bπ2 tid (l +ₗ (length es1 * syn_bsize 𝔄)%nat) -∗
    slice_elems_unblock bk m ty (es1 ++ es2) (λ π, bt_app (bπ1 π) (bπ2 π)) tid l.
  Proof.
    iIntros "(%fvs1 & %fbss1 & Bs1 & B1 & U1) (%fvs2 & %fbss2 & Bs2 & B2 & U2)".
    iDestruct "B1" as (xs1 [Hl1 Hxs1]) "B1". iDestruct "B2" as (xs2 [Hl2 Hxs2]) "B2".
    iDestruct (elems_bytes_lengths with "B1") as %[Hf1 Hn1].
    have Hlc : length (concat fbss1) = (length es1 * syn_bsize 𝔄)%nat.
    { rewrite -Hl1 -Hn1. clear -Hf1. induction Hf1 as [|fb fbs Hfb _ IH]; [done|].
      rewrite /= length_app Hfb IH. lia. }
    iExists (fvs1 ++ fvs2), (fbss1 ++ fbss2). iSplitL "Bs1 Bs2".
    { rewrite concat_app bkfbytes_x_app Hlc. iFrame. }
    iSplitL "B1 B2".
    { iExists (xs1 ++ xs2). iSplit.
      { iPureIntro. split; [rewrite !length_app; lia|by apply mapM_app_Some]. }
      iApply (big_sepL2_app with "B1"). iApply (big_sepL2_mono with "B2").
      intros j x fb _ _. by rewrite shift_thin_ptr_stride Hl1. }
    iDestruct (guarded_upd_weaken _ _ @[tyl_lft (hreplicate (length (es1 ++ es2)) ty)]
      with "[] U1") as "U1".
    { rewrite length_app /tyl_lft tyl_lfts_hreplicate_add lft_intersect_list_app.
      iApply llftl_intersect_incl_l. }
    iDestruct (guarded_upd_weaken _ _ @[tyl_lft (hreplicate (length (es1 ++ es2)) ty)]
      with "[] U2") as "U2".
    { rewrite length_app /tyl_lft tyl_lfts_hreplicate_add lft_intersect_list_app.
      iApply llftl_intersect_incl_r. }
    iDestruct (guarded_upd_sep with "U1 U2") as "U".
    iApply (guarded_upd_mono with "[] U").
    iIntros "[(%ys1 & %d1 & %g1 & %Hy1 & Eqz1 & #⧖1 & Gho1)
      (%ys2 & %d2 & %g2 & %Hy2 & Eqz2 & #⧖2 & Gho2)] !>".
    iExists (ys1 ++ ys2), (d1 `max` d2), (g1 `max` g2).
    iSplit; [iPureIntro; by apply mapM_app_Some|].
    iSplitL "Eqz1 Eqz2".
    { iNext. rewrite /prfn_beqz. iDestruct (proph_eqz_bpair with "Eqz1 Eqz2") as "E".
      iApply (proph_eqz_bimpl
        (λ π, (prfn_den (𝔄:=sliceₛ 𝔄) (inr es1) π, prfn_den (𝔄:=sliceₛ 𝔄) (inr es2) π))
        (λ π, (vπ (𝔄:=sliceₛ 𝔄) ys1 π, vπ (𝔄:=sliceₛ 𝔄) ys2 π))
        (λ π, (bt_bytes (bπ1 π), bt_bytes (bπ2 π))) (concat fbss1, concat fbss2)
        _ _ _ _ (λ zs: sliceₛ 𝔄, (take (length ys1) zs, drop (length ys1) zs)) with "E").
      { intros π. rewrite /= fmap_app take_app_length' ?drop_app_length' ?length_fmap //. }
      intros π Hu Hb. injection Hu as Hu1 Hu2. injection Hb as Hb1 Hb2.
      rewrite /= concat_app -Hb1 -Hb2. split; [|done].
      simpl in Hu1, Hu2 |- *. rewrite !fmap_app. by f_equal. }
    iCombine "⧖1 ⧖2" as "⧖3".
    iSplit. { iApply (persistent_time_receipt_mono with "⧖3"). lia. }
    iNext. rewrite big_sepL_app. iSplitL "Gho1".
    - iApply (big_sepL_mono with "Gho1"). iIntros (j y _) "G".
      iDestruct (ty_gho_own_depth_mono _ _ _ (d1 `max` d2) (g1 `max` g2) with "G") as "[$ _]"; lia.
    - iApply (big_sepL_mono with "Gho2"). iIntros (j y _) "G".
      iDestruct (ty_gho_own_depth_mono _ _ _ (d1 `max` d2) (g1 `max` g2) with "G") as "[$ _]"; lia.
  Qed.

  Lemma length_arr_split {𝔄 k} (r: prfn (arrayₛ k 𝔄)) : length (arr_split r) = k.
  Proof.
    destruct r as [[x|x₀ f fb]|rs];
      by rewrite /= ?length_fmap ?length_imap ?length_array_to_list ?length_parray_to_list.
  Qed.

  (** The denotation of the elements of an array refinement. *)
  Lemma prfn_den_arr_split {𝔄 k} (r: prfn (arrayₛ k 𝔄)) π :
    prfn_den (𝔄:=sliceₛ 𝔄) (inr (arr_split r)) π = parray_to_list (prfn_den r π).
  Proof.
    destruct r as [lr|rs]; [|by rewrite /= parray_to_list_pmap].
    rewrite prfn_den_inl. destruct lr as [x|x₀ f fb]; simpl; apply list_eq=> j.
    - rewrite parray_vπ_to_list !list_lookup_fmap.
      destruct (array_to_list x !! j); simpl; [by rewrite prfn_den_inl|done].
    - rewrite list_lookup_fmap list_lookup_imap.
      destruct (array_to_list x₀ !! j) as [y|] eqn:Hj; simpl.
      + rewrite prfn_den_inl /=.
        have Hjk : j < k by rewrite -(length_array_to_list x₀); eapply lookup_lt_Some.
        have [z Hz] : is_Some (parray_to_list (F:=proph_interp_of_syn_type) (f π) !! j).
        { apply lookup_lt_is_Some_2. by rewrite length_parray_to_list. }
        rewrite Hz. done.
      + symmetry. apply lookup_ge_None. apply lookup_ge_None in Hj.
        rewrite length_array_to_list in Hj. by rewrite length_parray_to_list.
  Qed.

  (** Two element types of the same slice type. *)
  Lemma slice_elems_unblock_slice_eq {𝔄} bk m (ty0 ty: type 𝔄) es bπ tid l :
    slice_ty ty0 = slice_ty ty → slice_elems_unblock bk m ty0 es bπ tid l ⊢ slice_elems_unblock bk m ty es bπ tid l.
  Proof.
    intros Heq. have Hl : ty_lfts ty0 = ty_lfts ty.
    { have H := f_equal ty_lfts Heq. by rewrite !slice_ty_lfts in H. }
    have Hg : ∀ x d g tid', ty0.(ty_gho_own) x d g tid' ⊣⊢ ty.(ty_gho_own) x d g tid'.
    { intros x d g tid'. have H := f_equal (λ t: type (sliceₛ 𝔄), t.(ty_gho_own) [x] d g tid') Heq.
      simpl in H. rewrite -(right_id emp%I bi_sep (ty0.(ty_gho_own) x d g tid')) H.
      by rewrite right_id. }
    have Hm : ∀ xs, mapM (ty_fval ty0) xs = mapM (ty_fval ty) xs.
    { intros xs. f_equal. fun_ext=> y. by rewrite -!ty_fval_eq. }
    have Hlft : ∀ n, tyl_lft (hreplicate n ty0) = tyl_lft (hreplicate n ty).
    { induction n as [|n IH]; [done|]. by rewrite !tyl_lft_hreplicate_S IH Hl. }
    rewrite /slice_elems_unblock Hlft. iIntros "(%fvs & %fbss & Bs & (%xs & %Hxs & B) & U)".
    iExists fvs, fbss. iFrame "Bs". iSplitL "B".
    { iExists xs. rewrite -Hm. iSplit; [done|]. iApply (big_sepL2_mono with "B"). intros.
      by rewrite (bytes_frz_g_same ty ty0). }
    iApply (guarded_upd_mono with "[] U"). iIntros "(%ys & %d' & %g' & %Hys & Eqz & ⧖ & Gho) !>".
    iExists ys, d', g'. rewrite -Hm. iFrame "Eqz ⧖". iSplit; [done|]. iNext.
    iApply (big_sepL_mono with "Gho"). iIntros (???) "G". by rewrite Hg.
  Qed.

  (** An array of sized elements, as the elements of its array refinement. *)
  Lemma elem_bytes_unblock_array_split {𝔄} `{!Sized 𝔄} bk k `{!ArrayLen k} (ty: type 𝔄) m
      (r: prfn (arrayₛ k 𝔄)) bπ tid l :
    elem_bytes_unblock bk m (array_ty k ty) r bπ tid l ⊢ slice_elems_unblock bk m ty (arr_split r) bπ tid l.
  Proof.
    have Hfv : ∀ (x: ~~(arrayₛ k 𝔄)) fv, (array_ty k ty).(ty_fval) x = Some fv →
      ∃ fvs, fv = FVTuple fvs ∧ mapM (ty_fval ty) (array_to_list x) = Some fvs.
    { intros x fv Hx. rewrite -ty_fval_eq -syn_fval_array_to_list /= in Hx.
      apply fmap_Some in Hx as (fvs & Hfvs & ->). exists fvs. split; [done|].
      rewrite -Hfvs. f_equal. fun_ext=> y. by rewrite -ty_fval_eq. }
    iIntros "(%fv & %fbs & Bs & (%x & %Hx & B) & U)".
    destruct (Hfv x fv Hx) as (fvs & -> & Hxs).
    rewrite bytes_frz_g_array_split. iDestruct "B" as (fbss ->) "B".
    iExists fvs, fbss. iFrame "Bs". iSplitL "B".
    { iExists (array_to_list x). iFrame "B". iPureIntro.
      by rewrite length_array_to_list length_arr_split. }
    iDestruct (guarded_upd_weaken _ _ @[tyl_lft (hreplicate (length (arr_split r)) ty)]
      with "[] U") as "U".
    { rewrite /= length_arr_split array_ty_lfts /tyl_lft. iApply guards_refl. }
    iApply (guarded_upd_mono with "[] U").
    iIntros "(%y & %d' & %g' & %Hy & Eqz & ⧖' & Gho) !>".
    destruct (Hfv y _ Hy) as (fvs' & Hfe & Hys). injection Hfe as Hfe. subst fvs'.
    iExists (array_to_list y), d', g'. iSplit; [done|]. iFrame "⧖'". iSplitL "Eqz".
    { iNext. rewrite /prfn_beqz.
      iApply (proph_eqz_bimpl _ _ _ _ _ _ _ _
        (λ zs: sliceₛ 𝔄, parray_set k (vπ (𝔄:=arrayₛ k 𝔄) y inhabitant) zs) with "Eqz").
      { intros π. rewrite -parray_vπ_to_list.
        rewrite (parray_set_full _ _ (vπ (𝔄:=arrayₛ k 𝔄) y π)) ?length_parray_to_list //.
        by rewrite parray_set_to_list. }
      intros π Hu Hb. split; [|done]. by rewrite prfn_den_arr_split Hu parray_vπ_to_list. }
    iNext. by rewrite array_ty_own_slice.
  Qed.

  (** A slice place at a fat position (the referent of [&uniq [T]], or the tail of a struct
      there), from the bytes of its elements: the root bytes of the slice (at the fixed length
      of the borrow) are the bytes of its elements and the (empty) padding of the array of its
      elements. *)
  Lemma fat_bytes_unblock_slice {𝔄} `{!Sized 𝔄} (lt: lty (sliceₛ 𝔄)) κ tid :
    lty_uknode UESl lt → (∃ ty: type 𝔄, lty_fold lt = slice_ty ty) →
    slice_bytes_unblock lt κ tid → fat_bytes_unblock lt κ tid.
  Proof.
    iIntros (Hn [ty Hty] Hsb iv m p r bπ d g l x₀ (Hpm & Hpv & [[]%syn_sized_slice|Hal])) "#LFT #PROPH #UNIQ #Ok #†κ #⧖ N".
    destruct r as [lr|es].
    { by iDestruct (ltype_bown_snode_inl with "N") as "[]". }
    rewrite prfn_pmeta_slice in Hpm. rewrite -Hpm in Hpv |- *.
    have ? : ArrayLen (length es) by apply array_len_of_range.
    have Hm : ∀ ys, mapM (ty_fval ty) ys = mapM (@syn_fval 𝔄) ys.
    { intros ys. f_equal. fun_ext=> y. by rewrite -ty_fval_eq. }
    iMod (Hsb [] iv ty m p (inr es) bπ d g l Hty I with "LFT PROPH UNIQ [] Ok †κ [] N") as (fvs fbss) "(Bs & B & U)";
      [by iApply bk_wf_nil| |].
    { iApply (persistent_time_receipt_mono with "⧖"). lia. }
    iModIntro. iExists (FVTuple fvs), (concat fbss). rewrite Hty. iSplitL "Bs B".
    - iDestruct "B" as (xs [Hl Hxs]) "B". iExists xs.
      iSplit; [iPureIntro; by rewrite -ty_fval_eq /= -Hm Hxs|].
      iSplit; [iPureIntro; by rewrite /= Hl|].
      have ? : ArrayLen (length xs) by rewrite Hl.
      iDestruct (elems_bytes_lengths with "B") as %[Hfl _].
      rewrite vbytes_frz_slice_elems. iExists fbss. iSplit; [done|].
      rewrite (bkfbytes_x_concat _ _ (syn_bsize 𝔄)) //.
      iSplitL "Bs B".
      { iCombine "B Bs" as "BB". rewrite -big_sepL2_sep_sepL_r. iApply (big_sepL2_mono with "BB").
        iIntros (j x fb _ _) "[Gj Bj]". rewrite bytes_frz_g_split bkfbytes_x_nil. iFrame. }
      iApply struct_pad_array.
      move: Hal. by rewrite Hty slice_ty_align ty_align_eq.
    - iDestruct (guarded_upd_weaken _ _ @[ty_lft ty] with "[] U") as "U".
      { iApply tyl_lft_hreplicate_incl. }
      iApply (guarded_upd_mono with "[] U").
      iIntros "(%ys & %d' & %g' & %Hys & Eqz & ⧖' & Gho) !>". iExists ys, d', g'. iFrame "⧖' Gho Eqz".
      iPureIntro; by rewrite -ty_fval_eq /= -Hm Hys.
  Qed.

  (** The byte-indexed fields node of an appended list of fields. *)
  Lemma fields_bnode_app_gen {𝔅l ℭl} offsets
      (cs1: hlist (λ 𝔅, lpat → prfn 𝔅 → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ) 𝔅l)
      (cs2: hlist (λ 𝔅, lpat → prfn 𝔅 → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ) ℭl)
      ps rs1 rs2 bπs d g tid l :
    fields_bnode offsets (cs1 h++ cs2) ps (papp rs1 rs2) bπs d g tid l ⊣⊢
      fields_bnode (take (length 𝔅l) offsets) cs1 (take (length 𝔅l) ps) rs1 (take (length 𝔅l) bπs) d g tid l ∗
      fields_bnode (drop (length 𝔅l) offsets) cs2 (drop (length 𝔅l) ps) rs2 (drop (length 𝔅l) bπs) d g tid l.
  Proof.
    induction cs1 as [|𝔅 𝔅l c cs1 IH] in offsets, ps, rs1, bπs |- *; simpl.
    - rewrite take_0. iSplit; [by iIntros "$"|by iIntros "[_ $]"].
    - destruct rs1 as [r rs1]. destruct offsets as [|o offsets], bπs as [|bπ bπs]; simpl;
        try (iSplit; [by iIntros "[]"|by iIntros "[[] _]"]).
      destruct ps as [|p ps]; simpl; rewrite IH ?take_nil ?drop_nil; by rewrite assoc.
  Qed.

  Lemma pat_ok_struct_take_drop κ ps n :
    pat_ok κ (PatStruct ps) ⊣⊢
      pat_ok κ (PatStruct (take n ps)) ∗ pat_ok κ (PatStruct (drop n ps)).
  Proof. by rewrite /pat_ok !pat_blk_lfts_struct -big_sepL_app -concat_app -fmap_app take_drop. Qed.


  (** A struct with a slice tail at a fat position (the body of a unique borrow), from the
      bytes of its head fields and of its tail (at a fat position). *)
  Lemma fat_bytes_unblock_tstruct {𝔄lb 𝔅} L (lb: hlist lty 𝔄lb) (lt: lty (sliceₛ 𝔅)) κp tid :
    HForall (λ _ lt, owned_bytes_unblock lt κp tid) lb → fat_bytes_unblock lt κp tid → syn_sized 𝔅 →
    fat_bytes_unblock (GStructLty L true (lb h++ +[lt])) κp tid.
  Proof.
    iIntros (Hall Ht Hz iv m p r bπ d g l x₀ (Hpm & Hpv & _)) "#LFT #PROPH #UNIQ #Ok #†κ #⧖ N".
    destruct r as [lr|rs]; [done|].
    iDestruct "N" as (bπs bs Hbπ) "[N Pad]".
    iAssert ⌜length bs = mty_size (lm_vmty (syn_meta (tstructₛ L (𝔄lb ++ [sliceₛ 𝔅])))
      (prfn_pmeta (𝔄:=tstructₛ L (𝔄lb ++ [sliceₛ 𝔅])) (inr rs)))⌝%I as %Hbsl.
    { by iDestruct "Pad" as "[[% _] _]". }
    destruct (papp_ex (Xl:=𝔄lb) (Yl:=[sliceₛ 𝔅]) rs) as (rh & [e []] & ->).
    rewrite hmap_lastb_app_last fields_bnode_app_gen.
    change (struct_goffsets L true (𝔄lb ++ [sliceₛ 𝔅]) ?pm) with (tstruct_goffsets L (𝔄lb ++ [sliceₛ 𝔅]) pm).
    rewrite tstruct_goffsets_snoc ?tail_align_slice take_app_length' ?length_tstruct_offsets // drop_app_length' ?length_tstruct_offsets //.
    iDestruct "N" as "[NH NT]".
    destruct (drop (length 𝔄lb) bπs) as [|bπt [|]] eqn:Hdr;
      [by iDestruct "NT" as "[]"| |by iDestruct "NT" as "[_ %]"].
    iDestruct "NT" as "[NT _]".
    have Hbπs : bπs = take (length 𝔄lb) bπs ++ [bπt] by rewrite -Hdr take_drop.
    have ? : Sized 𝔅 := Hz.
    set tyl := hmap (λ _ lt, lty_fold lt) lb.
    set tyT := lty_fold lt.
    have Hf : lty_fold (GStructLty L true (lb h++ +[lt])) = tstruct_ty L (tyl h++ +[tyT]).
    { by rewrite /= hmap_app. }
    have Hlen : syn_pmeta x₀ = PMLen (length (plast x₀)) by apply syn_pmeta_tstruct_slice.
    set len := length (plast x₀).
    have Hpme : prfn_pmeta e = PMLen len.
    { rewrite -Hlen -Hpm /prfn_pmeta syn_pmeta_tstruct_slice.
      by rewrite /= plast_pmap /psnoc /plast papp_sepr /=. }
    rewrite Hlen in Hpv. have ? : ArrayLen len by apply array_len_of_range.
    iEval (cbn [struct_vpad_atb]; rewrite Hpm (struct_vpad_at_tstruct_slice L x₀ (syn_pmeta x₀))) in "Pad".
    iAssert ⌜thin_ptr_aligned l (syn_align (structₛ (tail_sized_layout (tstruct_lay L 𝔄lb)
      (syn_mty (arrayₛ len 𝔅))) (𝔄lb ++ [arrayₛ len 𝔅])))⌝%I as %Hal'.
    { by iDestruct "Pad" as "[_ $]". }
    iEval (rewrite Hf).
    iDestruct (pat_ok_pat_struct with "Ok") as "Ok'".
    iDestruct (pat_ok_struct_take_drop _ _ (length 𝔄lb) with "Ok'") as "[OkH OkT]".
    iDestruct (pat_ok_struct_cons with "OkT") as "[OkT1 _]".
    iMod (fields_bytes_unblock_nil with "LFT PROPH UNIQ OkH †κ [] NH") as (fvs fbss) "[BH UH]"; [done| |].
    { iApply (persistent_time_receipt_mono with "⧖"). lia. }
    iMod (Ht _ m _ e bπt d g _ (prfn_wit e) with "LFT PROPH UNIQ OkT1 †κ ⧖ NT") as (fvt fbt) "[BT UT]".
    { split_and!; [done|by change (pm_valid (prfn_pmeta e)); rewrite Hpme|]. right.
      rewrite ty_align_eq. have := tstruct_tail_aligned L 𝔄lb 𝔅 len l Hal'.
      by rewrite /tstruct_toffset syn_align_slice. }
    change (syn_pmeta (prfn_wit e)) with (prfn_pmeta e).
    iEval (rewrite syn_align_slice -/(tstruct_toffset L 𝔄lb (syn_align 𝔅))) in "BT".
    iDestruct "BH" as (xs Hxs) "BH". iDestruct "BT" as (xt Hxt Hpmt) "BT".
    iDestruct (fields_bytes_frz_top with "BH") as "[%Htop BH]"; [exact Hxs|].
    iDestruct (fields_bytes_frz_lengths with "BH") as %Hfl.
    iDestruct (fields_bytes_frz_sized with "BH") as %Hhs.
    iDestruct (vbytes_frz_pbrel with "BT") as %Hpt.
    rewrite Hpme in Hpmt. have Hlt : length xt = len.
    { move: Hpmt. rewrite /=. by intros [= ->]. }
    have Hfv : ∀ (ys: plist (~~) 𝔄lb) yt, fields_fval ys = Some fvs → tyT.(ty_fval) yt = Some fvt →
      (tstruct_ty L (tyl h++ +[tyT])).(ty_fval) (psnoc (X:=sliceₛ 𝔅) ys yt) = Some (FVTuple (fvs ++ [fvt])).
    { intros ys yt Hys Hyt. have Hyt' : syn_fval yt = Some fvt by rewrite (ty_fval_eq tyT).
      rewrite -ty_fval_eq syn_fval_tstruct_eq psepl_psnoc plast_psnoc.
      rewrite /fields_fval in Hys. rewrite Hys Hyt' /= Htop (syn_fval_top yt fvt) //. }
    set fbs := fill_fields (zip (tstruct_goffsets L (𝔄lb ++ [sliceₛ 𝔅]) PMThin) (fbss ++ [fbt])) (inr <$> bs).
    iModIntro. iExists (FVTuple (fvs ++ [fvt])), fbs. iSplitL "BH BT Pad".
    { iExists (psnoc (X:=sliceₛ 𝔅) xs xt). iSplit; [iPureIntro; by apply Hfv|].
      iSplit; [iPureIntro; by rewrite !syn_pmeta_tstruct_slice plast_psnoc Hlt|].
      have ? : ArrayLen (length (plast (psnoc (X:=sliceₛ 𝔅) xs xt))) by rewrite plast_psnoc Hlt.
      rewrite (vbytes_frz_tstruct_slice L tyl tyT l (psnoc (X:=sliceₛ 𝔅) xs xt))
        psepl_psnoc plast_psnoc.
      iExists fbss, fbt, bs. iFrame "BH BT". iSplit; [done|].
      rewrite (struct_vpad_at_tstruct_slice L (psnoc (X:=sliceₛ 𝔅) xs xt) (syn_pmeta x₀)).
      rewrite !syn_pmeta_tstruct_slice plast_psnoc Hlt -Hlen. done. }
    iDestruct (guarded_upd_weaken _ _ @[ty_lft (tstruct_ty L (tyl h++ +[tyT]))] with "[] UH") as "UH".
    { rewrite /= fields_ty_lfts tyl_lfts_app lft_intersect_list_app. iApply llftl_intersect_incl_l. }
    iDestruct (guarded_upd_weaken _ _ @[ty_lft (tstruct_ty L (tyl h++ +[tyT]))] with "[] UT") as "UT".
    { rewrite /= fields_ty_lfts tyl_lfts_app lft_intersect_list_app /tyl_lfts /= app_nil_r.
      iApply llftl_intersect_incl_r. }
    iDestruct (guarded_upd_sep with "UH UT") as "U".
    iApply (guarded_upd_mono with "[] U").
    iIntros "[(%ys & %d1 & %g1 & %Hys & Eqz1 & #⧖1 & Gho1) (%yt & %d2 & %g2 & %Hyt & Eqz2 & #⧖2 & Gho2)] !>".
    iExists (psnoc (X:=sliceₛ 𝔅) ys yt), (d1 `max` d2), (g1 `max` g2). iCombine "⧖1 ⧖2" as "⧖3".
    iSplit; [iPureIntro; by apply Hfv|]. iSplitL "Eqz1 Eqz2".
    { iNext. iDestruct (proph_eqz_bpair with "Eqz1 Eqz2") as "E".
      rewrite /prfn_beqz.
      iApply (proph_eqz_bimpl _ _ _ _ _ _ _ _
        (λ q, (psepl q, plast q)) with "E").
      { intros π. by rewrite /= !pmap_psnoc psepl_psnoc plast_psnoc. }
      intros π [= Hu1 Hu2] [= Hb1 Hb2].
      have Hbπ' : bπ π = bt_fill (tstruct_goffsets L (𝔄lb ++ [sliceₛ 𝔅]) PMThin)
          (((λ tπ, tπ π) <$> take (length 𝔄lb) bπs) ++ [bπt π]) (inr <$> bs).
      { by rewrite Hbπ /struct_tree {1}Hbπs fmap_app (struct_goffsets_slice L true _ _ _ PMThin). }
      split; [|by rewrite Hbπ' /fbs -Hb1 -Hb2 /= fmap_app -list_fmap_compose].
      cbn [prfn_den]. rewrite pmap_psnoc.
      etrans; [|symmetry; exact (pmap_psnoc _ ys yt)]. f_equal; [exact Hu1|exact Hu2]. }
    iSplit. { iApply (persistent_time_receipt_mono with "⧖3"). lia. }
    rewrite /= fields_ty_gho_own_app psepl_psnoc /psnoc papp_sepr /=. iNext. iSplitL "Gho1"; [|iSplitL; [|done]].
    - iDestruct (ty_gho_own_depth_mono _ _ _ (d1 `max` d2) (g1 `max` g2) with "Gho1") as "[$ _]"; lia.
    - iDestruct (ty_gho_own_depth_mono _ _ _ (d1 `max` d2) (g1 `max` g2) with "Gho2") as "[$ _]"; lia.
  Qed.

  (** The element type of a slice place at a part of a slice place. *)
  Local Lemma lty_uok_esl_elem_gen {𝔄} (lt: lty 𝔄) :
    match 𝔄 return lty 𝔄 → Prop with
    | sliceₛ 𝔅 => λ lt, lty_uok UESl lt → ∃ ty: type 𝔅, lty_fold lt = slice_ty ty
    | _ => λ _, True
    end lt.
  Proof.
    induction 𝔄, lt as [| | | | | | | | | | |𝔄 lte IHe|𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2| |𝔄l UL tyl ults IHu|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX]
      using lty_ind'; try done; try (destruct 𝔄; (done || (intros [H _]; exfalso; exact H))).
    - intros _. by exists (lty_fold lte).
    - intros _. by exists (lty_fold lt).
    - simpl in IH1 |- *. intros (_ & H1 & _). by apply IH1.
    - intros _. by exists tya.
    - intros _. by exists (lty_fold ltS).
  Qed.

  Lemma lty_uok_esl_elem {𝔄} (lt: lty (sliceₛ 𝔄)) :
    lty_uok UESl lt → ∃ ty: type 𝔄, lty_fold lt = slice_ty ty.
  Proof. apply (lty_uok_esl_elem_gen lt). Qed.

  (** A slice place at a fat position is one at a part of a slice place, of sized elements. *)
  Lemma lty_uok_fat_esl {𝔄} (lt: lty 𝔄) :
    lty_uok URoot lt ∨ lty_uok UTail lt → lty_uknode UESl lt → lty_uok UESl lt ∧ lty_esized lt.
  Proof. destruct lt; try done; intros [[Hn Hc]|[Hn Hc]] _; cbn in *; naive_solver. Qed.

  Lemma ltys_uok_uin k u {𝔄l} (lts: hlist lty 𝔄l) :
    (∀ b, uk_field k u b = UIn) → ltys_uok k u lts → HForall (λ _ lt, lty_uok UIn lt) lts.
  Proof.
    intros Hk. induction lts as [|𝔄 𝔄l lt lts IH]; [constructor|]. intros (H1 & H2).
    constructor; [by rewrite Hk in H1|by apply IH].
  Qed.

  Local Lemma hforall_owned κ tid {𝔄l} (lts: hlist lty 𝔄l) :
    HForall (λ _ lt, lty_uok UIn lt → owned_bytes_unblock lt κ tid) lts →
    HForall (λ _ lt, lty_uok UIn lt) lts → HForall (λ _ lt, owned_bytes_unblock lt κ tid) lts.
  Proof. induction 1 as [|𝔅 𝔅l lt lts H _ IH]; [constructor|]. inversion 1; simplify_eq/=. constructor; auto. Qed.

  Lemma lty_uok_tail_esized {𝔄} (lt: lty 𝔄) : lty_uok UTail lt → lty_esized lt.
  Proof. destruct lt; intros [H _]; cbn [lty_uknode] in H; try done; try exact H; first [exact (proj1 H)|exact (proj2 H)]. Qed.

  (** The fields of a struct with a slice tail at the root of a referent: head fields at a
      position that is not fat, and the tail. *)
  Lemma ltys_uok_troot_inv {𝔄l} (lts: hlist lty 𝔄l) :
    hnilb lts = false → ltys_uok URoot true lts →
    ∃ 𝔄lb 𝔅 (lb: hlist lty 𝔄lb) (lt: lty (sliceₛ 𝔅)),
      existT 𝔄l lts = existT (𝔄lb ++ [sliceₛ 𝔅]) (lb h++ +[lt]) ∧
      HForall (λ _ lt, lty_uok UIn lt) lb ∧ lty_uok UTail lt ∧ syn_sized 𝔅.
  Proof.
    induction lts as [|𝔄 𝔄l lt lts IH]; [done|]. intros _. destruct lts as [|lt' lts'].
    - intros [Hl _]. have Hz := lty_uok_tail_esized _ Hl.
      destruct 𝔄; try done. exists [], _, +[], lt. split_and!; [done|constructor|done|exact Hz].
    - intros (Hs & Ht). destruct (IH eq_refl Ht) as (𝔄lb & 𝔅 & lb & lt0 & Heq & Hb & He & Hz).
      exists (𝔄 :: 𝔄lb), 𝔅, (lt +:: lb), lt0. split_and!; [|by constructor|done|done].
      by apply (f_equal (λ s, existT (𝔄 :: projT1 s) (lt +:: projT2 s))) in Heq.
  Qed.

  (** A place at a fat position whose node does not depend on the flag. *)
  Lemma fat_bytes_unblock_owned {𝔄} (lt: lty 𝔄) κ tid :
    lty_fatb lt = false → owned_bytes_unblock lt κ tid → fat_bytes_unblock lt κ tid.
  Proof.
    iIntros (Hf Hb iv m p r bπ d g l x₀ _) "#LFT #PROPH #UNIQ #Ok #†κ #⧖ N".
    rewrite (ltype_bown_nonleaf false lt Hf).
    iMod (Hb [] iv m with "LFT PROPH UNIQ [] Ok †κ ⧖ N") as "E"; [by iApply bk_wf_nil|].
    rewrite elem_bytes_unblock_nil. iDestruct "E" as (fv fbs) "[B Upd]".
    iModIntro. iExists fv, fbs. iSplitL "B"; [by iApply fbytes_at_rfbytes_at|].
    iApply (guarded_upd_mono with "[] Upd").
    iIntros "(%x & %d' & %g' & %Hx & Eqz & ⧖' & Gho) !>". iExists x, d', g'. by iFrame.
  Qed.

  (** A leaf at a fat position: root bytes at the metadata of its refinement. *)
  Lemma fat_bytes_unblock_leaf {𝔄} (lt: lty 𝔄) κ tid : lty_ileafb lt = true → fat_bytes_unblock lt κ tid.
  Proof.
    iIntros (Hl iv m p r bπ d g l x₀ [Hpm _]) "#LFT #PROPH #UNIQ #Ok #†κ #⧖ N".
    iDestruct (ltype_bown_leafb lt with "N") as (bπ' Ht) "N"; [done|].
    destruct r as [lr|es]; [|done].
    rewrite -Hpm. rewrite prfn_pmeta_inl.
    iMod (rleaf_bown_bytes_unblock κ m with "LFT Ok †κ ⧖ N") as (fv fbs) "[B Upd]".
    iModIntro. iExists fv, fbs. iSplitL "B"; [done|]. iApply (guarded_upd_mono with "[] Upd").
    iIntros "(%d' & %g' & ⧖' & %x & %Hx & Rel & Gho) !>". iExists x, d', g'. iFrame.
    iSplit; [done|]. by iApply place_rfn_brel_beqz.
  Qed.

  (** The fold of a node at a fat position in [Owned m] mode, from its bytes (the pointee of a
      box): its value equalizes the denotation of its refinement at its tree. *)
  Lemma fat_bytes_unblock_fold_m {iv: bool} {𝔄} (lt: lty 𝔄) κ tid m p r tπ d g l (x₀: ~~𝔄) G :
    fat_bytes_unblock lt κ tid → fat_meta (lty_fold lt) r x₀ l → Timeless G →
    ⊢ llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗
      (G &&{↑NllftG}&&> @[ty_lft (lty_fold lt)]) -∗ pat_ok κ p -∗ [†κ] -∗ G -∗
      ⧖((m + S d) `max` g) -∗ ltype_obown true false true iv lt m p r tπ d g tid l ={lazyE}=∗
        G ∗ ∃ x fbs d' g', ▷ prfn_beqz r tπ x fbs ∗ ⌜syn_pmeta x = syn_pmeta x₀⌝ ∗
          ⧖((m + S d') `max` g') ∗ vbytes_frz (lty_fold lt) l x fbs ∗
          ▷^m (lty_fold lt).(ty_gho_own) x d' g' tid.
  Proof.
    iIntros (Hb Hm ?) "#LFT #PROPH #UNIQ #Gty #Ok #†κ G #⧖ N".
    iDestruct (Hb iv m p r tπ d g l x₀ Hm with "LFT PROPH UNIQ Ok †κ ⧖ N") as "X".
    iMod (fupd_mask_mono with "X") as (fv fbs) "[B Upd]"; [apply lazyB_lazyE|].
    iMod (guarded_upd_run with "Gty G Upd") as "[$ (%x & %d' & %g' & %Hx & Eqz & ⧖' & Gho)]";
      [done|].
    iDestruct "B" as (x' Hx' Hpm') "B".
    have Hpm : syn_pmeta x = syn_pmeta x' by apply (ty_pmeta_fval (lty_fold lt) x x' fv).
    iModIntro. iExists x, fbs, d', g'. iFrame "⧖' Gho Eqz".
    iSplit; [iPureIntro; by rewrite Hpm|].
    by rewrite (vbytes_frz_fval _ _ x' x); [|by rewrite Hx Hx'].
  Qed.

  (** The fold of a node at a fat position, from its bytes (the referent of a nested unique
      borrow): its value equalizes the denotation of its refinement at its tree. *)
  Lemma fat_bytes_unblock_fold {𝔄} (lt: lty 𝔄) κ tid :
    fat_bytes_unblock lt κ tid → owned0_unblock_fold lt κ tid.
  Proof.
    iIntros (Hb iv p r tπ d g l x₀ G ? Hm) "#LFT #PROPH #UNIQ #Gty #Ok #†κ G #⧖ N".
    iMod (fat_bytes_unblock_fold_m lt κ tid 0 with "LFT PROPH UNIQ Gty Ok †κ G ⧖ N")
      as "($ & %x & %fbs & %d' & %g' & Eqz & ? & ? & B & ?)"; [done|by apply cpd_fat_meta|].
    iModIntro. iExists x, d', g'. iFrame. iSplitL "Eqz"; [iNext; by iApply prfn_beqz_eqz|].
    by iApply vbytes_frz_own.
  Qed.

  (** A blocked leaf in [Uniq] mode once [α] has ended: its node is unblocked and the body is
      folded back ([cpd_own_unblock_fold]), at a value that the refinement equalizes. *)
  Lemma uniq_blocked_uniq_unblock {𝔄} κ ξi (ty: type 𝔄) α lr d g tid l G :
    Timeless G →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[κ]) -∗
    (G &&{↑NllftG}&&> @[ty_lft ty]) -∗ [†α] -∗ G -∗ £1 -∗
    uniq_blocked_uniq κ ξi ty α lr d g tid l ={lazyE}=∗
      G ∗ ∃ x d' g' idx, ▷ (place_rfn_den lr :== vπ x) ∗
        ⌜syn_pmeta x = syn_pmeta (place_rfn_wit lr) ∧ pm_valid (syn_pmeta x)⌝ ∗
        ⧖(S d' `max` g') ∗ uniq_body ty x ξi d' g' idx κ tid l.
  Proof.
    iIntros (?) "#LFT #PROPH #UNIQ #Gκ #Gty #†α G £ U".
    rewrite /uniq_blocked_uniq.
    iDestruct (cpd_own_meta with "U") as "[%Hm U]". destruct Hm as (x₀ & Hm0 & Hpv & _).
    iDestruct (cpd_own_ex with "U") as (tπ) "U".
    iMod (cpd_own_unblock_fold (UniqBlocked ty α) α κ ξi (PatUniqBlocked α)
      (inl lr) tπ d g tid l G with "LFT PROPH UNIQ Gκ Gty [] †α G £ U")
      as "[$ (%x & %d' & %g' & %idx & Eqz & %Hpm & ⧖' & Body)]".
    { apply fat_bytes_unblock_fold, fat_bytes_unblock_leaf. done. }
    { iApply pat_ok_uniq_blocked. iApply guards_refl. }
    iModIntro. iExists x, d', g', idx. iFrame "⧖' Body".
    iSplitL "Eqz"; [by rewrite prfn_den_inl|]. iPureIntro.
    split; [by rewrite Hpm prfn_pmeta_inl|]. by rewrite Hpm Hm0.
  Qed.

  (** A shared-blocked leaf in [Uniq] mode once [α] has ended: as [uniq_blocked_uniq_unblock],
      at the current value. *)
  Lemma shr_blocked_uniq_unblock {𝔄} κ ξi (ty: type 𝔄) α lr d g tid l G :
    Timeless G →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[κ]) -∗
    (G &&{↑NllftG}&&> @[ty_lft ty]) -∗ [†α] -∗ G -∗ £1 -∗
    shr_blocked_uniq κ ξi ty α lr d g tid l ={lazyE}=∗ G ∗ ofty_uniq κ ξi ty lr d g tid l.
  Proof.
    iIntros (?) "#LFT #PROPH #UNIQ #Gκ #Gty #†α G £ U".
    destruct lr as [y|x0 f fb]; [|done]. rewrite /shr_blocked_uniq. iDestruct "U" as "[_ U]".
    iDestruct (cpd_own_meta with "U") as "[%Hm U]". destruct Hm as (x₀ & Hm0 & Hpv & _).
    iDestruct (cpd_own_ex with "U") as (tπ) "U".
    iMod (cpd_own_unblock_fold_gen ty (leaf_cnode ty) (λ _ x d' g', ⌜x = y ∧ d' = d ∧ g' = g⌝)%I
      α κ ξi (PatShrBlocked α PatLeaf) (inl (PlaceIn y)) tπ d g tid l G
      with "LFT PROPH UNIQ Gκ Gty [] †α G £ U")
      as "[$ (%t & %x & %d' & %g' & %idx & _ & [-> [-> ->]] & %Hpm & ⧖' & Body)]".
    { iIntros (tπ' x₁ G' ? [Hm1 _]) "_ _ _ _ _ †α G' #⧖ N".
      iDestruct "N" as (bπ Ht x' fbs) "(%Hx & _ & %Hb & _ & _ & _ & Inh)".
      simpl in Hx. subst x'.
      iMod (fupd_mask_mono with "(Inh †α)") as "[Pt Gho]"; [apply lazyB_lazyE|].
      iModIntro. iFrame "G'". iExists y, d, g. iSplit; [done|].
      iSplit; [by rewrite prfn_pmeta_inl in Hm1|]. iFrame "⧖ Gho". by iApply vbytes_frz_own. }
    { rewrite /pat_ok /=. iSplit; [iApply guards_refl|done]. }
    iModIntro. iExists y, idx. iFrame "Body".
    iPureIntro. split; [done|]. split; [by rewrite Hpm prfn_pmeta_inl|]. by rewrite Hpm Hm0.
  Qed.


  Lemma leaf_uniq_unblock {𝔄} κ κ' ξi (ty: type 𝔄) p lr d g tid l G :
    Timeless G →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[κ']) -∗
    (G &&{↑NllftG}&&> @[ty_lft ty]) -∗ pat_ok κ p -∗ [†κ] -∗ G -∗ £1 -∗
    ⧖(S d `max` g) -∗ leaf_uniq false κ' ξi ty p (inl lr) d g tid l ={lazyE}=∗
      G ∗ ∃ x d' g' idx, ▷ (place_rfn_den lr :== vπ x) ∗
        ⌜syn_pmeta x = syn_pmeta (place_rfn_wit lr) ∧ pm_valid (syn_pmeta x)⌝ ∗
        ⧖(S d' `max` g') ∗ uniq_body ty x ξi d' g' idx κ' tid l.
  Proof.
    iIntros (?) "#LFT #PROPH #UNIQ #Gκ' #Gty' #Ok #†κ G £ #⧖ L".
    destruct p as [|α| | | |α| | ]; rewrite /leaf_uniq /=;
      try (iDestruct "L" as (x idx) "(Rel & Hm & Body)"; iModIntro; iFrame "G";
        iExists x, d, g, idx; iFrame "⧖ Hm Body"; by iApply place_rfn_rel_eqz).
    - iMod (pat_ok_dead with "LFT Ok †κ") as "[Dead _]"; [apply lazyE_NllftG|].
      by iApply (uniq_blocked_uniq_unblock with "LFT PROPH UNIQ Gκ' Gty' Dead G £ L").
    - iMod (pat_ok_dead with "LFT Ok †κ") as "[Dead _]"; [apply lazyE_NllftG|].
      iMod (shr_blocked_uniq_unblock with "LFT PROPH UNIQ Gκ' Gty' Dead G £ L") as "[$ L]".
      iDestruct "L" as (x idx) "(Rel & Hm & Body)". iModIntro.
      iExists x, d, g, idx. iFrame "⧖ Hm Body". by iApply place_rfn_rel_eqz.
  Qed.

  (** Folding back a place in [Uniq κ' ξi] mode at the tree pinned in its state (the referent
      of a nested unique borrow) into the body of [&uniq{κ'}], given the fold of its node. *)
  Lemma ltype_uniq_unblock_fold {𝔄} (lt: lty 𝔄) κ κ' ξi p r tπ d g tid l G :
    (lty_is_cpd lt → owned0_unblock_fold lt κ tid) → Timeless G →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗
    (G &&{↑NllftG}&&> @[κ']) -∗ (G &&{↑NllftG}&&> @[ty_lft (lty_fold lt)]) -∗
    pat_ok κ p -∗ [†κ] -∗ G -∗ £1 -∗ ⧖(S d `max` g) -∗
    ltype_uown_t lt κ' ξi p r tπ d g tid l ={lazyE}=∗
      G ∗ ∃ x d' g' idx, ▷ (prfn_den r :== vπ x) ∗ ⌜syn_pmeta x = prfn_pmeta r⌝ ∗
        ⧖(S d' `max` g') ∗ uniq_body (lty_fold lt) x ξi d' g' idx κ' tid l.
  Proof.
    iIntros (Hfold ?) "#LFT #PROPH #UNIQ #Gκ' #Gty #Ok #†κ G £ #⧖ C".
    rewrite /ltype_uown_t /uown_t.
    have [Hc|Hnc] := lty_is_cpd_dec lt.
    { rewrite (lty_cpdb_is_cpd _ Hc). iDestruct "C" as "[_ C]".
      iApply (cpd_own_unblock_fold _ _ _ _ _ _ _ _ _ _ _ _ (Hfold Hc) with
        "LFT PROPH UNIQ Gκ' Gty Ok †κ G £ C"). }
    rewrite (lty_cpdb_not_cpd _ Hnc). iDestruct "C" as "[C _]".
    destruct lt as [𝔅 ty|𝔅 ty α|𝔅 lt κ''|𝔅 n lt|𝔅l L u lts|𝔅 ltc α|𝔅l tyl i lt|𝔅 lt κ''|𝔅 ty|𝔅 lt κ''|𝔅 ty|𝔅 ty|𝔅 n lt|𝔅 lt1 lt2 px|𝔅 n Hn ty lt|𝔅l UL tyl ults|𝔄o lto tyo κo κlo| |Aa ka Hka tya wa lta|𝔅l EL lts| |];
      simpl in Hnc; try (exfalso; by apply Hnc);
      [| |destruct (lty_ofty_case ltc) as [[ty ->]|Hn']; [|by exfalso; apply Hnc]|iDestruct "C" as "[C _]"|
        by iDestruct "C" as "[]"|by iDestruct "C" as "[]"|by iDestruct "C" as "[]"|by iDestruct "C" as "[]"
        |by iDestruct "C" as "[]"];
      (destruct r as [lr|]; [|done];
        iMod (leaf_uniq_unblock with "LFT PROPH UNIQ Gκ' Gty Ok †κ G £ ⧖ C")
          as "[$ (%x & %d2 & %g2 & %idx & Rel & [%Hpmx _] & #⧖2 & Body)]";
        iModIntro; iExists x, d2, g2, idx; iFrame "⧖2 Body";
        iSplit; [by rewrite prfn_den_inl|];
        iPureIntro; by rewrite prfn_pmeta_inl).
  Qed.

  Lemma plist_eq_lookup {A} {F: A → Type} {Xl: list A} (xl yl: plist F Xl) :
    (∀ j, xl -!! j = yl -!! j) → xl = yl.
  Proof.
    induction Xl as [|X Xl IH]; [by destruct xl, yl|]. destruct xl as [x xl], yl as [y yl].
    intros H. f_equal; [apply (H 0%fin)|]. apply IH. intros j. apply (H (FS j)).
  Qed.

  Lemma pset_lookup_ne {A} {F: A → Type} {Xl: list A} (xl: plist F Xl) i j x :
    j ≠ i → pset xl i x -!! j = xl -!! j.
  Proof.
    induction Xl as [|X Xl IH] in xl, i, j, x |- *; [inv_fin i|]. destruct xl as [x0 xl].
    revert x j. inv_fin i.
    - intros x j. inv_fin j; [intros H; by exfalso|]. done.
    - intros i x j. inv_fin j; [done|]. intros j Hne. apply IH. intros ->. done.
  Qed.

  Lemma popt_fold_offset_fin_ind' {A B} {F: A → Type} (P: B → Prop) (f: ∀ X, nat → F X → B → B)
      {Xl: list A} offsets (xl: plist (λ X, option (F X)) Xl) b :
    P b → (∀ (j: fin (length Xl)) a b', xl -!! j = Some a → P b' →
      P (f (Xl !!ₗ j) (nth (fin_to_nat j) offsets 0%nat) a b')) →
    P (popt_fold_offset f offsets xl b).
  Proof.
    intros Hb. revert offsets xl. induction Xl as [|X Xl IH]; intros offsets xl Hf; [done|].
    destruct xl as [o xl].
    have Ht : P (popt_fold_offset f (tail offsets) xl b).
    { apply IH. intros j a b' Ha Hb'. have := Hf (FS j) a b' Ha Hb'. simpl.
      destruct offsets; simpl; [|done]. destruct (fin_to_nat j); done. }
    destruct o as [a|]; simpl; [|done].
    have := Hf 0%fin a _ eq_refl Ht. simpl. by destruct offsets.
  Qed.

  Lemma union_ty_own_laterN_all {𝔄l} UL (tyl: typel 𝔄l) m cs xs d g tid :
    ([∗ list] j ∈ fin_enum (length 𝔄l),
      ▷^m oprop (λ y, (tyl +!! j).(ty_gho_own) y d g tid) (xs -!! j)) ⊢
      ▷^m (union_ty UL tyl).(ty_gho_own) (cs, xs) d g tid.
  Proof.
    induction tyl as [|𝔄 𝔄l ty tyl IH] in xs |- *; [iIntros "_"; by iApply bi.laterN_intro|].
    destruct xs as [o xs]. rewrite /= big_sepL_fmap /=. iIntros "[A B]".
    iDestruct (IH xs with "B") as "B". iNext. iFrame.
  Qed.

  (** ** The lender fold of an unfolded union

      The valid fields are unblocked at the backend [γ :: bk] of the storage of the union; each
      byte of the union is then folded from its slot and the bytes of the valid fields that
      cover it ([ubyte_fold]); the value of the folded union has the valid entries of the
      fields, at the chunks of the folded bytes. *)

  Local Lemma length_omap_filter {A B} (f: A → option B) (P: A → Prop) `{∀ x, Decision (P x)} (l: list A) :
    (∀ x, x ∈ l → is_Some (f x) ↔ P x) → length (omap f l) = length (filter P l).
  Proof.
    induction l as [|x l IH]; intros Hf; [done|]. rewrite /= filter_cons.
    have Hx := Hf x (elem_of_list_here _ _).
    have IH' : length (omap f l) = length (filter P l).
    { apply IH. intros y Hy. apply Hf. by right. }
    destruct (f x) as [b|] eqn:E; case_decide; simpl; try rewrite IH' //.
    - exfalso. naive_solver.
    - exfalso. destruct (proj2 Hx) as [? ?]; [done|congruence].
  Qed.

  Local Lemma length_omap_le1 {A B} (f: A → option B) (l: list A) :
    NoDup l → (∀ x y, x ∈ l → y ∈ l → is_Some (f x) → is_Some (f y) → x = y) →
    (length (omap f l) ≤ 1)%nat.
  Proof.
    induction 1 as [|x l Hx Hl IH]; intros Hu; [simpl; lia|].
    destruct (f x) as [b|] eqn:E.
    - have H0 : length (omap f l) = length (filter (λ _, False) l).
      { apply length_omap_filter. intros y Hy. split; [|done]. intros Hs.
        have Heq := Hu x y (elem_of_list_here _ _) (elem_of_list_further _ _ _ Hy) ltac:(by eexists) Hs.
        by subst. }
      rewrite /= E /= H0.
      have -> : filter (λ _ : A, False) l = [].
      { clear. induction l as [|y l IH]; [done|]. rewrite filter_cons. by case_decide. }
      simpl. lia.
    - rewrite /= E. apply IH. intros a b Ha Hb. apply Hu; by right.
  Qed.

  Section popt.
    Context {A: Type} {F: A → Type}.

  End popt.


  Local Lemma fin_enum_S n : fin_enum (S n) = 0%fin :: (FS <$> fin_enum n).
  Proof. done. Qed.

  Lemma big_sepL_plist_choice {F: syn_type → Type} {𝔄l: syn_typel}
      (Φ: ∀ j: fin (length 𝔄l), F (𝔄l !!ₗ j) → iProp Σ) :
    ([∗ list] j ∈ fin_enum (length 𝔄l), ∃ a, Φ j a) ⊢
      ∃ xs: plist F 𝔄l, [∗ list] j ∈ fin_enum (length 𝔄l), Φ j (xs -!! j).
  Proof.
    induction 𝔄l as [|𝔄 𝔄l IH].
    - iIntros "_". by iExists -[].
    - cbn [length fin_enum]; rewrite !big_sepL_cons !big_sepL_fmap. iIntros "[[%a A] B]".
      iDestruct (IH (λ j, Φ (FS j)) with "B") as (xs) "B". iExists (a -:: xs). rewrite big_sepL_cons big_sepL_fmap. iFrame.
  Qed.

  Local Lemma big_sepL_plist_choice_dg {F: syn_type → Type} {𝔄l: syn_typel} m d0 g0
      (Φ: ∀ j: fin (length 𝔄l), F (𝔄l !!ₗ j) → nat → nat → iProp Σ) :
    (∀ j a d g d' g', d ≤ d' → g ≤ g' → Φ j a d g ⊢ Φ j a d' g') →
    ⧖((m + S d0) `max` g0) -∗
    ([∗ list] j ∈ fin_enum (length 𝔄l), ∃ a d g, Φ j a d g ∗ ⧖((m + S d) `max` g)) -∗
      ∃ (xs: plist F 𝔄l) d g, ([∗ list] j ∈ fin_enum (length 𝔄l), Φ j (xs -!! j) d g) ∗
        ⧖((m + S d) `max` g).
  Proof.
    intros Hm. induction 𝔄l as [|𝔄 𝔄l IH].
    - iIntros "⧖ _". iExists -[], d0, g0. by iFrame.
    - cbn [length fin_enum]; rewrite !big_sepL_cons !big_sepL_fmap. iIntros "#⧖ [(%a & %d1 & %g1 & A & #⧖1) B]".
      iDestruct (IH (λ j, Φ (FS j)) with "⧖ B") as (xs d2 g2) "[B #⧖2]"; [intros; by apply Hm|].
      iExists (a -:: xs), (d1 `max` d2), (g1 `max` g2). rewrite big_sepL_cons big_sepL_fmap. iSplitL.
      + iSplitL "A"; [iApply (Hm with "A"); lia|]. iApply (big_sepL_mono with "B").
        intros. iApply Hm; lia.
      + iCombine "⧖1 ⧖2" as "⧖'". iApply (persistent_time_receipt_mono with "⧖'"). lia.
  Qed.

  Local Lemma proph_eqz_fin {n} {A: fin n → Type} (u v: ∀ j, proph (A j)) :
    ([∗ list] j ∈ fin_enum n, u j :== v j) ⊢
      (λ π, λ j, u j π) :== (λ π, λ j, v j π).
  Proof.
    induction n as [|n IH].
    - iIntros "_". iApply (proph_eqz_eq (λ π j, u j π) _ (λ π j, u j π)); [done| |iApply proph_eqz_refl].
      fun_ext=> π. apply functional_extensionality_dep=> j. inv_fin j.
    - rewrite fin_enum_S big_sepL_cons !big_sepL_fmap. iIntros "[E0 Es]".
      iDestruct (IH (λ j, A (FS j)) (λ j, u (FS j)) (λ j, v (FS j)) with "Es") as "Es".
      iApply (proph_eqz_combine2 (u 0%fin) (v 0%fin) (λ π (j: fin n), u (FS j) π) (λ π (j: fin n), v (FS j) π)
        (λ π j, u j π) (λ π j, v j π) (λ q, q 0%fin) (λ q, λ j, q (FS j)) with "E0 Es");
        [done|done|]. intros π H0 Hs. apply functional_extensionality_dep=> j. inv_fin j; [done|].
      intros j. exact (equal_f_dep Hs j).
  Qed.

  Local Lemma guarded_upd_big_sepL {A} E P (Φ: A → iProp Σ) (l: list A) :
    ([∗ list] x ∈ l, guarded_upd E P (Φ x)) ⊢ guarded_upd E P ([∗ list] x ∈ l, Φ x).
  Proof.
    induction l as [|x l IH]; simpl.
    - iIntros "_". iApply guarded_upd_intro. by iModIntro.
    - iIntros "[U Us]". iDestruct (IH with "Us") as "Us". iApply (guarded_upd_sep with "U Us").
  Qed.



  Lemma elem_of_fin_enum {n} (j: fin n) : j ∈ fin_enum n.
  Proof.
    induction n as [|n IH]; [inv_fin j|]. inv_fin j; [by left|]. intros j. right.
    apply elem_of_list_fmap_1, IH.
  Qed.

  Lemma NoDup_fin_enum n : NoDup (fin_enum n).
  Proof.
    induction n as [|n IH]; [constructor|]. constructor.
    - intros (j & ? & _)%elem_of_list_fmap. done.
    - apply NoDup_fmap; [apply _|done].
  Qed.

  Lemma big_sepL_fin_pure {n} (P: fin n → Prop) :
    ([∗ list] j ∈ fin_enum n, ⌜P j⌝) ⊢@{iPropI Σ} ⌜∀ j, P j⌝.
  Proof.
    rewrite big_sepL_pure_1. iPureIntro. intros H j.
    have := elem_of_fin_enum j.
    intros [k Hk]%elem_of_list_lookup. by eapply H.
  Qed.



  Local Lemma syn_fval_union_entries {UL 𝔄l} cs (xs xs': plist (λ 𝔅, option (~~𝔅)) 𝔄l) :
    (∀ j, syn_fval <$> xs -!! j = syn_fval <$> xs' -!! j) →
    syn_fval (𝔄:=unionₛ UL 𝔄l) (cs, xs) = syn_fval (𝔄:=unionₛ UL 𝔄l) (cs, xs').
  Proof.
    intros H. rewrite !syn_fval_union /union.uentries /=. do 2 f_equal. apply plist_eq_lookup=> j.
    rewrite !plookup_pmap. have := H j. destruct (xs -!! j), (xs' -!! j); simpl; congruence.
  Qed.

  Lemma hcmap_lookup_inv {F: syn_type → Type} {Y} (f: ∀ X, F X → Y) {Xl} (xl: hlist F Xl) i y :
    hcmap f xl !! i = Some y → ∃ j: fin (length Xl), fin_to_nat j = i ∧ y = f _ (xl +!! j).
  Proof.
    induction xl as [|X Xl x xl IH] in i |- *; [done|]. destruct i as [|i]; simpl.
    - intros [= <-]. by exists 0%fin.
    - intros (j & <- & ->)%IH. by exists (FS j).
  Qed.

  Local Lemma list_slice_eq_lookup {A} o n (xs ys: list A) k :
    list_slice o n xs = list_slice o n ys → (o ≤ k < o + n)%nat → xs !! k = ys !! k.
  Proof.
    intros H Hk. pose proof (f_equal (λ zs: list A, (zs !! (k - o)%nat : option A)) H) as H'. cbv beta in H'.
    rewrite /list_slice !lookup_take in H'; [|lia..]. rewrite !lookup_drop in H'.
    by replace (o + (k - o))%nat with k in H' by lia.
  Qed.

  Local Lemma union_owned_bytes_unblock {𝔄l} UL (tyl: typel 𝔄l) (ults: hlist (λ 𝔅, option (lty 𝔅)) 𝔄l) κ tid :
    (∀ j lt, ults +!! j = Some lt → owned_bytes_unblock lt κ tid) →
    owned_bytes_unblock (UnionLty UL tyl ults) κ tid.
  Proof.
    intros HIH bk iv m p r bπ d g l.
    iIntros "#LFT #PROPH #UNIQ #BK #Ok #†κ #⧖ N".
    iDestruct (union_cnode_inv with "N") as %(rc & rs & ->).
    cbn [ltype_obownb]. rewrite /union_cnode.
    iDestruct "N" as "(%Hpat & %Hap & %γ & %fbs & %tπs & (%Hlen & %Hal & %Htp & %Hfr & %Hcp) & %Hγ & #Sto & Sl & F)".
    set cs := hmap (G:=λ 𝔅, option (ucfun 𝔅)) (λ _ ol, match ol with
      | Some lt => Some (λ bk', ltype_obownb bk' true false false false lt m) | None => None end) ults in Hpat Hap Htp Hfr |- *.
    set vm := hcmap (λ _ oc, bool_decide (is_Some oc)) cs in Hpat Hap Htp Hfr |- *.
    have Hvm : ∀ j: fin (length 𝔄l), vm !! fin_to_nat j = Some true ↔ is_Some (ults +!! j).
    { intros j. rewrite /vm hcmap_lookup /cs hmap_hlookup.
      destruct (ults +!! j) as [lt|].
      - rewrite bool_decide_true; [|by eexists]. split; [by eexists|done].
      - rewrite bool_decide_false; [|by intros []]. split; [intros [=]|by intros []]. }
    have Hrs : ∀ j, is_Some (rs -!! j) ↔ is_Some (ults +!! j).
    { intros j. rewrite (proj1 (upat_p_eq rs cs) Hpat j) /cs hmap_hlookup.
      destruct (ults +!! j); [split; intros _; eexists; reflexivity|split; intros [? ?]; done]. }
    set tyl' := uftys tyl (hmap (λ _ ol, match ol with Some lt => Some (lty_fold lt) | None => None end) ults).
    have HT : ∀ j lt, ults +!! j = Some lt → tyl' +!! j = lty_fold lt.
    { intros j lt E. by rewrite /tyl' uftys_hlookup hmap_hlookup E. }
    change (lty_fold (UnionLty UL tyl ults)) with (union_ty UL tyl').
    set Q := (λ (j: fin (length 𝔄l)) (rj: prfn (𝔄l !!ₗ j)) (fv: FValue) (fb: list fbyte),
      ∃ y d' g', ⌜(tyl' +!! j).(ty_fval) y = Some fv⌝ ∗ ▷ prfn_beqz rj (tπs j) y fb ∗
        ⧖((m + S d') `max` g') ∗ ▷^m (tyl' +!! j).(ty_gho_own) y d' g' tid)%I.
    set Ψ1 := (λ (j: fin (length 𝔄l)) (o: option (FValue * list fbyte * ~~(𝔄l !!ₗ j))),
      match rs -!! j, o with
      | Some rj, Some (fv, fb, y0) =>
          bkfbytes_x (γ :: bk) (l +ₗ union_offset UL 𝔄l j) fb ∗ ⌜(tyl' +!! j).(ty_fval) y0 = Some fv⌝ ∗
          bytes_frz_g (tyl' +!! j) (l +ₗ union_offset UL 𝔄l j) y0 fb ∗
          guarded_upd lazyE @[ty_lft (union_ty UL tyl')] (Q j rj fv fb)
      | None, None => True
      | _, _ => False
      end%I).
    iAssert (|={lazyB}=> [∗ list] j ∈ fin_enum (length 𝔄l), ∃ o, Ψ1 j o)%I with "[F]" as ">F".
    { iApply big_sepL_fupd. iApply (big_sepL_impl with "F"). iIntros "!>" (k j _) "C".
      rewrite /uchild /cs hmap_hlookup /Ψ1.
      destruct (ults +!! j) as [lt|] eqn:E; destruct (rs -!! j) as [rj|] eqn:Er; try done.
      - iDestruct (pat_ok_sum with "Ok") as "Ok1". iDestruct (pat_ok_nth _ _ j with "Ok1") as "Ok2".
        iMod (HIH j lt E (γ :: bk) false m _ rj (tπs j) d g (l +ₗ union_offset UL 𝔄l j)
          with "LFT PROPH UNIQ [] Ok2 †κ ⧖ C") as (fv fb) "(Bs & (%y0 & %Hy0 & B) & U)".
        { rewrite /=. by iFrame "Sto BK". }
        iModIntro. iExists (Some (fv, fb, y0)). rewrite /Q (HT j lt E). iFrame "Bs B". iSplit; [done|].
        iApply (guarded_upd_weaken with "[] U").
        { rewrite /= union_ty_lfts -(HT j lt E). iApply lft_intersect_tyl_lfts_lookup_incl. }
      - iModIntro. by iExists None. }
    iDestruct (big_sepL_plist_choice (F:=λ 𝔅, option (FValue * list fbyte * ~~𝔅)) Ψ1 with "F")
      as (xs0) "F".
    set Θ := (λ j: fin (length 𝔄l), match rs -!! j, xs0 -!! j with
      | Some rj, Some (fv, fb, y0) => length fb = syn_bsize (𝔄l !!ₗ j) ∧
          (tyl' +!! j).(ty_fval) y0 = Some fv ∧ (syn_nocell (𝔄l !!ₗ j) → Forall is_plain fb) ∧
          ∃ R, ty_fbytes R (tyl' +!! j) y0 fb
      | None, None => True
      | _, _ => False
      end).
    iAssert ([∗ list] j ∈ fin_enum (length 𝔄l), ⌜Θ j⌝ ∗
      (match xs0 -!! j with Some (_, fb, _) => bkfbytes_x (γ :: bk) (l +ₗ union_offset UL 𝔄l j) fb
        | None => emp end) ∗
      (match xs0 -!! j with Some (_, fb, y0) => bytes_frz_g (tyl' +!! j) (l +ₗ union_offset UL 𝔄l j) y0 fb
        | None => emp end) ∗
      guarded_upd lazyE @[ty_lft (union_ty UL tyl')]
        (match rs -!! j, xs0 -!! j with Some rj, Some (fv, fb, _) => Q j rj fv fb | _, _ => True end))%I
      with "[F]" as "F".
    { iApply (big_sepL_impl with "F"). iIntros "!>" (k j _) "C". rewrite /Ψ1 /Θ.
      destruct (rs -!! j) as [rj|], (xs0 -!! j) as [[[fv fb] y0]|]; try done.
      - iDestruct "C" as "(Bs & %Hy & B & U)".
        iAssert ⌜length fb = syn_bsize (𝔄l !!ₗ j) ∧ (syn_nocell (𝔄l !!ₗ j) → Forall is_plain fb) ∧
          ∃ R, ty_fbytes R (tyl' +!! j) y0 fb⌝%I as %(Hl & Hpl & HR).
        { iSplit; [by iApply bytes_frz_g_length|]. iSplit.
          - iIntros (Hn). by iApply (bytes_frz_g_nocell_plain with "B").
          - iDestruct "B" as "[_ (%R & %fv' & [%Hb _] & _)]". eauto. }
        iFrame. iPureIntro. done.
      - iSplit; [done|]. iSplitR; [done|]. iSplitR; [done|]. iApply guarded_upd_intro. by iModIntro. }
    iDestruct (big_sepL_sep with "F") as "[P F]". iDestruct (big_sepL_fin_pure with "P") as %HΘ.
    iDestruct (big_sepL_sep with "F") as "[B F]". iDestruct (big_sepL_sep with "F") as "[G U]".
    have Hxs : ∀ j, is_Some (rs -!! j) ↔ is_Some (xs0 -!! j).
    { intros j. have := HΘ j. rewrite /Θ. destruct (rs -!! j), (xs0 -!! j) as [[[??]?]|]; intros H; try done;
        split; intros [? ?]; try done; eexists; reflexivity. }
    set coverflow := (λ (k: nat) (j: fin (length 𝔄l)), match xs0 -!! j with
      | Some (_, fb, _) => if decide (union_offset UL 𝔄l j ≤ k)%nat then fb !! (k - union_offset UL 𝔄l j)%nat else None
      | None => None end).
    set cov := (λ k, omap (coverflow k) (fin_enum (length 𝔄l))).
    have Hcoverflow : ∀ k j, is_Some (coverflow k j) ↔ vm !! fin_to_nat j = Some true ∧
        (union_offset UL 𝔄l j ≤ k < union_offset UL 𝔄l j + syn_bsize (𝔄l !!ₗ j))%nat.
    { intros k j. rewrite Hvm -Hrs Hxs /coverflow. have := HΘ j. rewrite /Θ.
      destruct (rs -!! j), (xs0 -!! j) as [[[fv fb] y0]|]; try done.
      - intros (Hl & _). case_decide.
        + rewrite lookup_lt_is_Some Hl. split; [intros; split; [by eexists|lia]|intros [_ ?]; lia].
        + split; [by intros []|intros [_ ?]; lia].
      - intros _. split; [by intros []|by intros [[] _]]. }
    iClear "P".
    have Hoffset : ∀ j: fin (length 𝔄l), (union_offset UL 𝔄l j + syn_bsize (𝔄l !!ₗ j) ≤ length fbs)%nat.
    { intros j. rewrite Hlen. apply union_offset_bound. }
    iAssert ([∗ list] k ↦ _ ∈ fbs, [∗ list] c ∈ cov k, bkfbx (γ :: bk) (l +ₗ k) c)%I with "[B]" as "B".
    { iAssert ([∗ list] j ∈ fin_enum (length 𝔄l), [∗ list] k ↦ _ ∈ fbs,
        from_option (bkfbx (γ :: bk) (l +ₗ k)) emp (coverflow k j))%I with "[B]" as "B".
      { iApply (big_sepL_impl with "B"). iIntros "!>" (? j _) "B". rewrite /coverflow. have := HΘ j. rewrite /Θ.
        destruct (rs -!! j), (xs0 -!! j) as [[[fv fb] y0]|]; intros HΘj; try done.
        destruct HΘj as (Hl & _). rewrite -(bkfbytes_x_spread _ _ _ _ fbs); [done|]. rewrite Hl. apply Hoffset. }
      rewrite big_sepL_sepL. iApply (big_sepL_impl with "B"). iIntros "!>" (k ? _) "B".
      rewrite /cov big_sepL_omap. done. }
    have HbkN : (↑bkN : coPset) ⊆ lazyB by rewrite /lazyB /bkN; solve_ndisj.
    have Hs1 : ∀ k, k ∈ union_excl UL 𝔄l (ults_vexcl ults rs) → cov k ≠ [].
    { intros k. rewrite /union_excl. intros (ks & Hks & Hk)%elem_of_list_In%in_concat.
      apply elem_of_list_In, elem_of_lookup_imap in Hks as (i & ks' & -> & Hi).
      apply elem_of_list_In, elem_of_list_fmap in Hk as (k' & -> & Hk').
      apply elem_of_list_filter in Hk' as [Hk' Hin].
      destruct (ults_vexcl_lookup_inv _ _ _ _ Hi) as (j & <- & ->).
      rewrite list_lookup_fmap llookup_lookup /= in Hk'.
      destruct (ults +!! j) as [lt|] eqn:E; [|by apply elem_of_nil in Hin].
      have [c Hc] : is_Some (coverflow (union_offset UL 𝔄l j + k')%nat j).
      { apply Hcoverflow. split; [apply Hvm; rewrite E; by eexists|lia]. }
      intros Hnil. have : c ∈ cov (union_offset UL 𝔄l j + k')%nat.
      { apply elem_of_list_omap. exists j. split; [apply elem_of_fin_enum|done]. }
      rewrite Hnil. apply not_elem_of_nil. }
    have Hs2 : ∀ k, ucover UL 𝔄l vm k = length (cov k).
    { intros k. rewrite /ucover /cov. symmetry. apply length_omap_filter. intros j _. apply Hcoverflow. }
    have Hs3 : ∀ k, (length (cov k) ≤ 1)%nat ∨ Forall is_plain (cov k).
    { intros k. destruct (decide (∃ j, is_Some (coverflow k j) ∧ ¬ syn_nocell (𝔄l !!ₗ j)))
        as [(j & Hj & Hc)|Hnc].
      - (* A field that may embed cells covers the byte: it is apart from the other valid
           fields ([uapart]), so it is the only field there. *)
        left. apply length_omap_le1; [apply NoDup_fin_enum|]. intros i i' _ _ Hi Hi'.
        have Hone : ∀ i0, is_Some (coverflow k i0) → i0 = j.
        { intros i0 Hi0. destruct (decide (i0 = j)) as [|Hne]; [done|exfalso].
          apply Hcoverflow in Hi0 as [Hv0 Hr0]. apply Hcoverflow in Hj as [Hvj Hrj].
          destruct (Hap j i0 (not_eq_sym Hne) Hvj Hv0 Hc); lia. }
        by rewrite (Hone i Hi) (Hone i' Hi').
      - right. apply Forall_forall. intros c (j & _ & Hc)%elem_of_list_omap.
        have Hs : syn_nocell (𝔄l !!ₗ j).
        { destruct (syn_nocell (𝔄l !!ₗ j)) eqn:E; [done|]. exfalso. apply Hnc. exists j.
          split; [by rewrite Hc|]. intros Hx. by rewrite E in Hx. }
        move: Hc. rewrite /coverflow. have := HΘ j. rewrite /Θ.
        destruct (rs -!! j) eqn:Er, (xs0 -!! j) as [[[fv fb] y0]|]; intros HΘj; try done.
        destruct HΘj as (_ & _ & Hpl & _). case_decide; [|done]. intros Hc.
        exact (Forall_lookup_1 _ _ _ _ (Hpl Hs) Hc). }
    iMod (big_sepL_fupd with "[Sl B]") as "Bu".
    { iDestruct (big_sepL_sep_2 with "Sl B") as "SB". iApply (big_sepL_impl with "SB").
      iIntros "!>" (k fb Hk) "[S C]". iApply (ubyte_fold with "BK Sto S C").
      - done.
      - apply singleton_subseteq_l. by apply HbkN.
      - rewrite /uslots. case_decide; [|done]. intros _. by apply Hs1.
      - rewrite /uslots. case_decide; [done|]. intros n [= <-]. apply Hs2.
      - apply Hs3. }
    iDestruct (big_sepL_exist_list with "Bu") as (fbs_u) "[_ Bu]".
    iDestruct (big_sepL2_length with "Bu") as %Hlu.
    iDestruct (big_sepL2_sep with "Bu") as "[Hu Bu]". iDestruct (big_sepL2_pure_1 with "Hu") as %Hu.
    iClear "Hu". iDestruct (big_sepL2_const_sepL_r with "Bu") as "[_ Bu]".
    have Hslice : ∀ j rj fv fb y0, rs -!! j = Some rj → xs0 -!! j = Some (fv, fb, y0) →
      fb = fslice (union_offset UL 𝔄l j) (𝔄l !!ₗ j) fbs_u.
    { intros j rj fv fb y0 Er Ex. have := HΘ j. rewrite /Θ Er Ex. intros (Hl & _).
      apply list_eq=> i. rewrite /fslice /list_slice.
      destruct (decide (i < syn_bsize (𝔄l !!ₗ j))%nat) as [Hi|Hi]; last first.
      { rewrite !lookup_ge_None_2 // ?length_take; lia. }
      rewrite lookup_take // lookup_drop.
      destruct (lookup_lt_is_Some_2 fb i) as [c Hc]; [lia|]. rewrite Hc.
      have Hk : (union_offset UL 𝔄l j + i < length fbs)%nat by have := Hoffset j; lia.
      destruct (lookup_lt_is_Some_2 fbs _ Hk) as [fb0 Hfb0].
      destruct (lookup_lt_is_Some_2 fbs_u (union_offset UL 𝔄l j + i)) as [fbu Hfbu]; [lia|].
      rewrite Hfbu. destruct (Hu _ fb0 fbu Hfb0 Hfbu) as [Hall _].
      have Hin : c ∈ cov (union_offset UL 𝔄l j + i)%nat.
      { apply elem_of_list_omap. exists j. split; [apply elem_of_fin_enum|].
        rewrite /coverflow Ex decide_True; [|lia]. by replace (union_offset UL 𝔄l j + i - union_offset UL 𝔄l j)%nat with i by lia. }
      rewrite Forall_forall in Hall. by rewrite (Hall c Hin). }
    have Hfree : ∀ k, ufree UL 𝔄l vm k → fbs_u !! k = fbs !! k.
    { intros k Hf. destruct (decide (k < length fbs)%nat) as [Hk|Hk]; [|rewrite !lookup_ge_None_2 //; lia].
      destruct (lookup_lt_is_Some_2 fbs k Hk) as [fb0 Hfb0].
      destruct (lookup_lt_is_Some_2 fbs_u k) as [fbu Hfbu]; [lia|].
      rewrite Hfb0 Hfbu. f_equal. apply (Hu k fb0 fbu Hfb0 Hfbu).
      destruct (cov k) as [|c ?] eqn:Ec; [done|exfalso].
      have : c ∈ cov k by rewrite Ec; left.
      intros (j & _ & Hc)%elem_of_list_omap.
      have [Hv Hr] := proj1 (Hcoverflow k j) (mk_is_Some _ _ Hc). exact (Hf j Hv Hr). }
    have Hpfree : ∀ k fb, fbs_u !! k = Some fb → ufree UL 𝔄l vm k → is_plain fb.
    { intros k fb Hk Hf. rewrite Hfree // in Hk. exact (proj1 Hfr k fb Hk Hf). }
    set xs0' := pmap (λ X (o: option (FValue * list fbyte * ~~X)), (λ p, p.2) <$> o) xs0.
    set x0 : ~~(unionₛ UL 𝔄l) := (union_fchunks UL 𝔄l fbs_u, xs0').
    have Hxs0' : ∀ j, xs0' -!! j = (λ p, p.2) <$> xs0 -!! j.
    { intros j. by rewrite /xs0' plookup_pmap. }
    iAssert (bytes_frz_g (union_ty UL tyl') l x0 fbs_u) with "[G]" as "G".
    { have Hvx : ∀ j: fin (length 𝔄l), vm !! fin_to_nat j = Some true ↔ is_Some (xs0' -!! j).
      { intros j. by rewrite Hxs0' fmap_is_Some -Hxs Hrs Hvm. }
      rewrite /x0. iApply bytes_frz_g_union_fold_all.
      - lia.
      - done.
      - intros k fb Hk Hout. apply (Hpfree k fb Hk). intros j Hv. by apply Hout, Hvx.
      - intros i j Hij Hi Hj Hc. apply Hap; [done|by apply Hvx|by apply Hvx|done].
      - intros j y. rewrite Hxs0'. destruct (xs0 -!! j) as [[[fvj fbj] y0j]|] eqn:Ex; [|done].
        intros [= <-]. have [rj Er] : is_Some (rs -!! j) by apply Hxs; rewrite Ex; eexists.
        have := HΘ j. rewrite /Θ Er Ex. intros (_ & Hfv & _). rewrite -ty_fval_eq in Hfv. by eexists.
      - iApply (big_sepL_impl with "G"). iIntros "!>" (k j _) "Gj". rewrite Hxs0'.
        destruct (xs0 -!! j) as [[[fvj fbj] y0j]|] eqn:Ex; [|done].
        have [rj Er] : is_Some (rs -!! j) by apply Hxs; rewrite Ex; eexists.
        have -> : list_slice (union_offset UL 𝔄l j) (syn_bsize (𝔄l !!ₗ j)) fbs_u = fbj
          by rewrite (Hslice j rj fvj fbj y0j Er Ex).
        iDestruct (bytes_frz_g_gcont_g_ex with "Gj") as (fv Hfv) "[_ C]".
        rewrite -ty_fval_eq in Hfv. rewrite /= Hfv -ty_mty_eq. done. }
    iAssert ⌜∃ fv, (union_ty UL tyl').(ty_fval) x0 = Some fv⌝%I as %[fv Hfv].
    { by iApply bytes_frz_g_fval. }
    iModIntro. iExists fv, fbs_u. iFrame "Bu". iSplitL "G"; [iExists x0; by iFrame|].
    iDestruct (guarded_upd_big_sepL with "U") as "U".
    iApply (guarded_upd_mono with "[] U"). iIntros "Q !>".
    set Φ2 := (λ (j: fin (length 𝔄l)) (o: option (~~(𝔄l !!ₗ j))) (d' g': nat),
      match rs -!! j, xs0 -!! j, o with
      | Some rj, Some (fv, fb, _), Some y => ⌜(tyl' +!! j).(ty_fval) y = Some fv⌝ ∗
          ▷ prfn_beqz rj (tπs j) y fb ∗ ▷^m (tyl' +!! j).(ty_gho_own) y d' g' tid
      | None, None, None => True
      | _, _, _ => False
      end%I).
    iDestruct (big_sepL_plist_choice_dg (F:=λ 𝔅, option (~~𝔅)) m d g Φ2 with "⧖ [Q]")
      as (xs d' g') "[Φ #⧖']".
    { intros j o d1 g1 d2 g2 Hd Hg. rewrite /Φ2.
      destruct (rs -!! j), (xs0 -!! j) as [[[??]?]|], o; try done.
      iIntros "($ & $ & Gh)". iNext. iDestruct (ty_gho_own_depth_mono with "Gh") as "[$ _]"; done. }
    { iApply (big_sepL_impl with "Q"). iIntros "!>" (k j _) "Qj". rewrite /Φ2. have := HΘ j. rewrite /Θ.
      destruct (rs -!! j) as [rj|], (xs0 -!! j) as [[[fvj fbj] y0j]|]; intros HΘj; try (by destruct HΘj).
      - rewrite /Q. iDestruct "Qj" as (y d1 g1) "(%Hy & E & ⧖1 & Gh)". iExists (Some y), d1, g1. by iFrame.
      - iExists None, d, g. by iFrame "⧖". }
    iAssert ([∗ list] j ∈ fin_enum (length 𝔄l),
      ⌜match rs -!! j, xs0 -!! j, xs -!! j with
        | Some _, Some (fv, _, _), Some y => (tyl' +!! j).(ty_fval) y = Some fv
        | None, None, None => True | _, _, _ => False end⌝ ∗
      ▷ (match rs -!! j, xs0 -!! j, xs -!! j with
        | Some rj, Some (_, fb, _), Some y => prfn_beqz rj (tπs j) y fb | _, _, _ => True end) ∗
      ▷^m oprop (λ y, (tyl' +!! j).(ty_gho_own) y d' g' tid) (xs -!! j))%I with "[Φ]" as "Φ".
    { iApply (big_sepL_impl with "Φ"). iIntros "!>" (k j _) "Φj". rewrite /Φ2.
      by destruct (rs -!! j), (xs0 -!! j) as [[[??]?]|], (xs -!! j). }
    iDestruct (big_sepL_sep with "Φ") as "[P Φ]". iDestruct (big_sepL_fin_pure with "P") as %HΘ2.
    iClear "P". iDestruct (big_sepL_sep with "Φ") as "[E Gh]".
    iExists (union_fchunks UL 𝔄l fbs_u, xs), d', g'.
    iSplit.
    { iPureIntro. rewrite -Hfv -!ty_fval_eq /x0. apply syn_fval_union_entries=> j. rewrite Hxs0'.
      have := HΘ j. have := HΘ2 j. rewrite /Θ.
      destruct (rs -!! j), (xs0 -!! j) as [[[??]?]|], (xs -!! j); simpl; try done.
      rewrite -!ty_fval_eq. intros -> (_ & -> & _). done. }
    iSplitL "E"; last first.
    { iFrame "⧖'". by iApply union_ty_own_laterN_all. }
    iEval (rewrite -big_sepL_later) in "E". iNext.
    set fbsel := (λ j: fin (length 𝔄l),
      from_option (λ p: FValue * list fbyte * ~~(𝔄l !!ₗ j), p.1.2) [] (xs0 -!! j)).
    iAssert ([∗ list] j ∈ fin_enum (length 𝔄l),
      (λ π, (λ rj, (prfn_den rj π, bt_bytes (tπs j π))) <$> rs -!! j) :==
      (λ π, (λ y, (vπ y π, fbsel j)) <$> xs -!! j))%I with "[E]" as "E".
    { iApply (big_sepL_impl with "E"). iIntros "!>" (k j _) "Ej". have := HΘ j. have := HΘ2 j.
      rewrite /Θ /fbsel.
      destruct (rs -!! j) as [rj|], (xs0 -!! j) as [[[fvj fbj] y0j]|], (xs -!! j) as [y|];
        intros H2 H1; try (by destruct H1); try (by destruct H2).
      - rewrite /prfn_beqz /=.
        iApply (proph_eqz_constr (λ a, Some a) (default (vπ y inhabitant, fbj)) with "Ej"). done.
      - simpl. iApply proph_eqz_refl. }
    iDestruct (proph_eqz_fin with "E") as "E". rewrite /prfn_beqz.
    iApply (proph_eqz_combine1 _ _ _ _ (λ (q: (proph_interp_of_syn_type (unionₛ UL 𝔄l) * list fbyte)%type) j,
      (λ yv, (yv, fbsel j)) <$> (q.1.2 -!! j)) with "E").
    { intros π. apply functional_extensionality_dep=> j. simpl. rewrite plookup_pmap.
      by destruct (xs -!! j). }
    intros π Heq. have Hj := λ j, equal_f_dep Heq j. simpl in Hj.
    destruct (Htp π) as (Hlt & Hsl & Hfr').
    have Hbt : bt_bytes (bπ π) = fbs_u.
    { apply list_eq=> k.
      destruct (decide (∃ j: fin (length 𝔄l), vm !! fin_to_nat j = Some true ∧
        (union_offset UL 𝔄l j ≤ k < union_offset UL 𝔄l j + syn_bsize (𝔄l !!ₗ j))%nat))
        as [(j & Hv & Hr)|Hf].
      - have [rj Er] : is_Some (rs -!! j) by apply Hrs, Hvm.
        have [[[fvj fbj] y0j] Ex] : is_Some (xs0 -!! j) by apply Hxs; rewrite Er; eexists.
        have := HΘ2 j. rewrite Er Ex. destruct (xs -!! j) as [y|] eqn:Exs; [|done]. intros _.
        have := Hj j. rewrite Er Exs /fbsel Ex /=. intros [= _ Hb].
        apply (list_slice_eq_lookup (union_offset UL 𝔄l j) (syn_bsize (𝔄l !!ₗ j))); [|done].
        have := Hsl j Hv. rewrite /fslice. intros ->.
        rewrite Hb. exact (Hslice j rj fvj fbj y0j Er Ex).
      - have Hfk : ufree UL 𝔄l vm k. { intros j Hv Hr. apply Hf. by exists j. }
        rewrite Hfr' // Hfree //. }
    cbn [prfn_den]. rewrite Hbt. f_equal. cbn [vπ fst snd]. f_equal.
    - by rewrite -(proj1 (proj1 Hcp) π) Hbt.
    - apply plist_eq_lookup=> j. rewrite !plookup_pmap.
      have := Hj j. have := HΘ j. have := HΘ2 j. rewrite /Θ /fbsel.
      destruct (rs -!! j) as [rj|] eqn:Er, (xs0 -!! j) as [[[fvj fbj] y0j]|], (xs -!! j) as [y|];
        simpl; intros H2 H1 Hjj; try (by destruct H1); try (by destruct H2); rewrite Er /=; try done.
      injection Hjj as Hd _. f_equal. exact Hd.
  Qed.

  (** The sum case of [ltype_owned_bytes_unblock_gen]. *)
  Local Lemma sum_owned_bytes_unblock {EL 𝔄l} (tyl: typel 𝔄l) i (lt: lty (𝔄l !!ₗ i)) κ tid :
    owned_bytes_unblock lt κ tid → owned_bytes_unblock (SumLty EL tyl i lt) κ tid.
  Proof.
    intros IH bk iv m p r bπ d g l.
      iIntros "#LFT #PROPH #UNIQ #BK #Ok #†κ #⧖ N".
      iDestruct (sum_bnodeb_inv with "N") as %(r' & ->).
      iEval (cbn [ltype_obownb]; rewrite sum_bnodeb_sum) in "N".
      iDestruct "N" as (b1 b2 bπ' Hbπ) "(Rest & N)".
      iDestruct (pat_ok_sum with "Ok") as "Ok'".
      iMod (IH with "LFT PROPH UNIQ BK Ok' †κ ⧖ N") as (fv fp) "(Bs & B & U)".
      iAssert ⌜length fp = syn_bsize (𝔄l !!ₗ i)⌝%I as %Hfp.
      { iDestruct "B" as (y0 _) "B". by iApply bytes_frz_g_length. }
      rewrite enum_rest_atb_eq. iDestruct "Rest" as "(R1 & R2 & %Hr & %Hal & _)".
      have Hb1 : length b1 = enum_offset EL 𝔄l i by destruct Hr as (? & _).
      iModIntro. iExists (FVVariant (Z.of_nat (fin_to_nat i)) fv), ((inr <$> b1) ++ fp ++ (inr <$> b2)).
      iSplitL "R1 Bs R2".
      { rewrite !bkfbytes_x_app !length_fmap Hb1 Hfp shift_thin_ptr_assoc_nat !bkmt_b.
        iSplitL "R1"; [by iApply bkfbytes_x_b|]. iFrame "Bs". by iApply bkfbytes_x_b. }
      iSplitL "B".
      { iDestruct "B" as (y Hy) "B". iExists (pinj i y).
        iSplit; [iPureIntro; by eapply ty_fval_pinj|].
        by iApply (bytes_frz_g_sum _ i (lty_fold lt) with "B"). }
      iDestruct (guarded_upd_weaken with "[] U") as "U"; [iApply lty_lft_sum|].
      iApply (guarded_upd_mono with "[] U"). iIntros "(%y & %d' & %g' & %Hy & Eqz & ⧖1 & Gho) !>".
      iExists (pinj i y), d', g'. iSplit; [iPureIntro; by eapply ty_fval_pinj|].
      iFrame "⧖1". iSplitL "Eqz".
      { iNext. rewrite /prfn_beqz.
        iApply (proph_eqz_bimpl _ _ _ _ _ _ _ _ (λ s, psum_proj_or i s (vπ y inhabitant))
          with "Eqz").
        { intros π. by rewrite /= psum_map1_pinj psum_proj_or_pinj. }
        intros π Hu Hb. split; [|by rewrite Hbπ /= Hb].
        rewrite prfn_den_sum Hu /= psum_map1_pinj //. }
      by rewrite /= enum_gho_own_pinj hlookup_hlist_set.
  Qed.

  (** The exact bytes of a place in [Owned m] mode at a byte state, at a position below a
      unique borrow that is not fat ([UIn], [owned_bytes_unblock]), at a part of a slice place
      ([UESl], [slice_bytes_unblock]), or at a fat position ([URoot], [UTail],
      [fat_bytes_unblock]), can be forced once all its blocked lifetimes are dead. *)
  Local Lemma ltype_owned_bytes_unblock_gen {𝔄} (lt: lty 𝔄) κ tid :
    (lty_uok UIn lt → owned_bytes_unblock lt κ tid) ∧
    (lty_uok UESl lt → slice_bytes_unblock lt κ tid) ∧
    (lty_uok URoot lt ∨ lty_uok UTail lt → fat_bytes_unblock lt κ tid).
  Proof.
    induction 𝔄, lt as [𝔄 ty|𝔄 ty α|𝔄 lt κ' IH|𝔄 n lt IH|𝔄l L u lts IH|𝔄 ltc α IHc|𝔄l EL tyl i lt IH|𝔄 lt κ' IH|𝔄 ty|𝔄 lt κ' IH|𝔄 ty|𝔄 lte IHe|𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2|𝔄 n Hn ty0 lt IH|𝔄l UL tyl ults IHu|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX]
      using lty_ind';
      try (destruct IH as (IHA & IHB & IHC)); try (destruct IH1 as (IH1A & IH1B & IH1C));
      try (destruct IH2 as (IH2A & IH2B & IH2C)); try (destruct IHe as (IHeA & IHeB & IHeC)).
    - (* [OfTy] *)
      split_and!; [intros _ bk iv m p r bπ d g l| by intros [[] _]|intros _; by apply fat_bytes_unblock_leaf].
      iIntros "#LFT #PROPH #UNIQ #BK #Ok #†κ #⧖ (%bπl & %Ht & L)"; destruct r as [lr|]; [|done];
      iMod (leaf_bownb_bytes_unblock with "LFT Ok †κ ⧖ L") as (fv fbs) "(Bs & B & Upd)";
      iModIntro; iExists fv, fbs; iSplitL "Bs"; [by iApply bkfbytes_x_if|]; iFrame "B";
      iApply (guarded_upd_mono with "[] Upd");
      iIntros "(%d' & %g' & ⧖' & %x & %Hx & Rel & Gho) !>"; iExists x, d', g'; iFrame;
      iSplit; [done|]; by iApply place_rfn_brel_beqz_leaf.
    - (* [UniqBlocked] *)
      split_and!; [intros _ bk iv m p r bπ d g l| by intros [[] _]|intros _; by apply fat_bytes_unblock_leaf].
      iIntros "#LFT #PROPH #UNIQ #BK #Ok #†κ #⧖ (%bπl & %Ht & L)"; destruct r as [lr|]; [|done];
      iMod (leaf_bownb_bytes_unblock with "LFT Ok †κ ⧖ L") as (fv fbs) "(Bs & B & Upd)";
      iModIntro; iExists fv, fbs; iSplitL "Bs"; [by iApply bkfbytes_x_if|]; iFrame "B";
      iApply (guarded_upd_mono with "[] Upd");
      iIntros "(%d' & %g' & ⧖' & %x & %Hx & Rel & Gho) !>"; iExists x, d', g'; iFrame;
      iSplit; [done|]; by iApply place_rfn_brel_beqz_leaf.
    - (* A nested unique borrow: its bytes are its pointer, its referent is ghost. *)
      assert (HA : lty_uok UIn (UniqLty lt κ') → owned_bytes_unblock (UniqLty lt κ') κ tid).
      { intros [_ Hs] bk iv m p r bπ d g l.
      iIntros "#LFT #PROPH #UNIQ #BK #Ok #†κ #⧖ N".
      destruct r as [?|[[l' r'] ξi]]; [done|].
      iDestruct "N" as (tπ') "(B & %Hvr & #Vp & ⧗ & #TIME & _ & N)".
      iDestruct "B" as (bs Hbs) "Pt". rewrite ptr_vcell_atb_eq.
      iDestruct "Pt" as "(Pt & %Hpvb & %Hal)". have [Hl' Hpv] := ptr_vbytes_valid _ _ _ Hpvb.
      iModIntro. iExists (fv_lift (ptr_value l' (prfn_pmeta r'))), (inr <$> bs).
      iSplitL "Pt"; [rewrite bkmt_b; by iApply bkfbytes_x_b|]. iSplitR.
      { iExists (l', prfn_wit r', ξi, 0%nat, 0%nat, idx_dummy).
        iSplit; [iPureIntro; by apply ty_fval_uniq_bor_gen|]. by iApply bytes_frz_g_uniq_bor_gen. }
      iIntros (G ?) "#Gty G".
      iDestruct (cumulative_time_receipt_sep 1 (S m) with "⧗") as "[⧗a ⧗b]".
      iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗a ⧖") as "[_ £]";
        [rewrite /lazyE; solve_ndisj|].
      iDestruct (lc_weaken (m + 1) with "£") as "[£m £]"; [rewrite /advance_credits; nia|].
      iMod (lc_fupd_elim_laterN with "£m N") as "(#Incl' & %d1 & %g1 & %Hle & C)".
      iDestruct (pat_ok_uniq with "Ok") as "#Ok'".
      iAssert (G &&{↑NllftG}&&> @[κ'])%I as "#Gκ'".
      { iApply (guards_transitive with "Gty"). iApply llftl_intersect_incl_l. }
      iAssert (G &&{↑NllftG}&&> @[ty_lft (lty_fold lt)])%I as "#Gty'".
      { iApply (guards_transitive with "Gty"). iApply llftl_intersect_incl_r. }
      iMod (ltype_uniq_unblock_fold lt with "LFT PROPH UNIQ Gκ' Gty' Ok' †κ G £ [] C")
        as "[G (%x & %d1' & %g1' & %idx & Eqz & %Hpmx & #⧖1 & Body)]".
      { intros _. apply fat_bytes_unblock_fold. apply IHC; by left. }
      { iApply (persistent_time_receipt_mono with "⧖"). lia. }
      iMod (cumulative_persistent_time_receipt with "TIME ⧗b ⧖1") as "#⧖1'";
        [rewrite /lazyE; solve_ndisj|].
      iModIntro. iFrame "G".
      iExists (l', x, ξi, d1', g1', idx), (S d1' `max` d), (g1' `max` g).
      iSplit; [iPureIntro; rewrite -Hpmx; apply ty_fval_uniq_bor_gen; by rewrite ?Hpmx|].
      iSplitL "Eqz".
      { iNext. iAssert ((λ π, (prfn_den r' π, (π (uniq_prvar (prfn_wit r') ξi)).1)) :==
          vπ (𝔄:=uniq_borₛ 𝔄) (l', x, ξi, d1', g1', idx))%I
          with "[Eqz]" as "Eqz".
        { iApply (proph_eqz_prod with "[Eqz] []").
          - iApply (proph_eqz_eq with "Eqz"); done.
          - iApply (proph_eqz_eq with "[]"); [done| |iApply proph_eqz_refl].
            fun_ext=> π /=. apply (uniq_prvar_app_irrel (prfn_wit r') x ξi π). }
        iDestruct (proph_eqz_bconst _ _ (inr <$> bs) with "Eqz") as "Eqz".
        iApply (proph_eqz_eq with "Eqz"); fun_ext=> π; [|done].
        by rewrite /= Hbs. }
      iSplit. { iCombine "⧖ ⧖1'" as "⧖'". iApply (persistent_time_receipt_mono with "⧖'"). lia. }
      iApply bi.laterN_intro. iFrame "Incl' Body".
      rewrite (vptr_ok_pmeta l' x (prfn_wit r')); [|first [done|by rewrite Hpmx|by rewrite -Hpmx]].
      iFrame "Vp". iPureIntro.
      split; [erewrite ty_vvalid_pmeta; [exact Hvr|]; done|lia]. }
      split_and!; [exact HA|by intros [[] _]|].
      intros [Hs|[[] _]]. apply fat_bytes_unblock_owned; [done|]. by apply HA.
    - (* An owned pointer: its bytes are its (fat) pointer, its pointee (at a fat position) is
         ghost. *)
      assert (HA : lty_uok UIn (OwnPtrLty n lt) → owned_bytes_unblock (OwnPtrLty n lt) κ tid).
      { intros [_ Hs] bk iv m p r bπ d g l.
      iIntros "#LFT #PROPH #UNIQ #BK #Ok #†κ #⧖ N".
      destruct r as [lr|[[l' bs0] r']]; [done|].
      iDestruct "N" as "(%tπ' & Pt & %Hok & #Vp & %Hd & Fr & %Hpin & %Hpin2 & N)".
      iDestruct "Pt" as (bs Hbs) "Pt".
      rewrite ptr_vcell_atb_eq.
      iDestruct "Pt" as "(Pt & %Hpvb & %Hal)". have [Hl' Hpv] := ptr_vbytes_valid _ _ _ Hpvb.
      iDestruct (pat_ok_own with "Ok") as "Ok'".
      iModIntro. iExists (fv_lift (ptr_value l' (prfn_pmeta r'))), (inr <$> bs).
      iSplitL "Pt"; [rewrite bkmt_b; by iApply bkfbytes_x_b|]. iSplitR.
      { iExists ((l', bs0), prfn_wit r'). iSplit; [iPureIntro; rewrite -ty_fval_eq; apply syn_fval_val, (syn_val_at_thin_ptr_gen (l', prfn_wit r')); done|].
        by iApply bytes_frz_g_box_gen. }
      iIntros (G ?) "#Gty G".
      iAssert (⧖((m + 1 + S (pred d)) `max` g))%I as "#⧖'".
      { iApply (persistent_time_receipt_mono with "⧖"). lia. }
      iMod (fat_bytes_unblock_fold_m lt κ tid (m + 1) with "LFT PROPH UNIQ Gty Ok' †κ G ⧖' N")
        as "($ & %x & %fbs & %d' & %g' & Eqz & %Hpmx & #⧖1 & Pt' & Gho)";
        [apply IHC; by left|by apply oroot_fat_meta|].
      iModIntro. iExists ((l', fbs), x), (S d'), g'.
      iSplit; [iPureIntro; rewrite -ty_fval_eq; apply syn_fval_val, (syn_val_at_thin_ptr_gen (l', x)); rewrite /= /prfn_pmeta -Hpmx; split_and!; [done|done|by rewrite Hpmx]|].
      iSplitL "Eqz". { iNext.
        iAssert (prfn_den (𝔄:=boxₛ 𝔄) (inr (l', bs0, r')) :== vπ (𝔄:=boxₛ 𝔄) ((l', fbs), x))%I
          with "[Eqz]" as "Eqz".
        { iDestruct (proph_eqz_constr (λ p: 𝔄 * list fbyte, ((l', p.2), p.1))
            (λ q, (q.2, q.1.2)) with "Eqz") as "Eqz"; [by intros [??]|].
          iApply (proph_eqz_eq with "Eqz"); fun_ext=> π; [by rewrite /= Hpin|done]. }
        iDestruct (proph_eqz_bconst _ _ (inr <$> bs) with "Eqz") as "Eqz".
        rewrite /prfn_beqz. iApply (proph_eqz_eq with "Eqz"); fun_ext=> π; [by rewrite Hbs|done]. }
      iSplit. { iApply (persistent_time_receipt_mono with "⧖1"). lia. }
      rewrite /=. rewrite (oroot_ok_pmeta l' x (prfn_wit r')) // in Hok.
      iEval (rewrite (oroot_fr_pmeta n x (prfn_wit r')) //) in "Fr".
      rewrite (vptr_ok_pmeta l' x (prfn_wit r')) //. iFrame "Vp".
      iNext. iDestruct (oroot_own_ty_frz with "Pt' [//] Fr") as "($ & $ & $)".
      by rewrite (Nat.add_1_r m). }
      split_and!; [exact HA|by intros [[] _]|].
      intros [Hs|[[] _]]. apply fat_bytes_unblock_owned; [done|]. by apply HA.
    - (* A struct. *)
      assert (HA : lty_uok UIn (GStructLty L u lts) → owned_bytes_unblock (GStructLty L u lts) κ tid).
      { intros [Hu Hs] bk iv m p r bπ d g l. cbn [lty_uknode] in Hu. subst u.
      have Hall : HForall (λ _ lt, owned_bytes_unblock lt κ tid) lts.
      { rewrite ltys_uok_fix in Hs. apply (ltys_uok_uin UIn false) in Hs; [|done].
        eapply hforall_owned; [|exact Hs]. eapply HForall_impl; [|exact IH]. by intros ?? [? _]. }
      iIntros "#LFT #PROPH #UNIQ #BK #Ok #†κ #⧖ N".
      destruct r as [lr|rs]; [done|]. iDestruct "N" as (bπs bs Hbπ) "[N Pad]".
      rewrite (hmap_lastb_const (λ _ lt, ltype_obownb bk true false false iv lt m)).
      iDestruct (pat_ok_pat_struct with "Ok") as "Ok'".
      iMod (fields_bytes_unblock with "LFT PROPH UNIQ BK Ok' †κ ⧖ N") as (fvs fbss) "(Bs & B & U)"; [done|].
      iDestruct "B" as (xs0 Hxs0) "B".
      iDestruct (fields_bytes_frz_g_top with "B") as "[%Htop B]"; [exact Hxs0|].
      iAssert ⌜Forall2 (λ 𝔄 fbs, length fbs = syn_bsize 𝔄) 𝔄l fbss⌝%I as %Hfl.
      { by iApply fields_bytes_frz_g_lengths. }
      iDestruct (struct_vpad_atb_pad with "Pad") as "(%Hbsl & %Hal & Pad)".
      iModIntro. iExists (FVTuple fvs), (fill_fields (zip (struct_offsets L 𝔄l) fbss) (inr <$> bs)).
      iSplitL "Bs Pad".
      { have Hwf := syn_mty_wf (structₛ L 𝔄l). rewrite syn_mty_struct in Hwf.
        have Hfst : (struct_fields L 𝔄l).*1 = struct_offsets L 𝔄l.
        { rewrite /struct_fields fst_zip // length_fmap length_struct_offsets. lia. }
        rewrite -Hfst. iApply (bkfbytes_x_tuple_fold with "[Bs $Pad]"); [exact Hwf|done| |].
        - apply fields_lengths_zip; [apply length_struct_offsets|done].
        - iApply (big_sepL_zip_fst_sepL2 (λ o fb, bkfbytes_x bk (l +ₗ Z.of_nat o) fb) with "[Bs]").
          { rewrite /struct_fields length_zip_with length_fmap length_struct_offsets.
            rewrite -(Forall2_length _ _ _ Hfl). lia. }
          by rewrite Hfst. }
      iSplitL "B".
      { iExists xs0.
        iSplit; [iPureIntro; by apply ty_fval_struct|].
        by iApply (bytes_frz_g_struct L _ (hmap (λ _ lt, lty_fold lt) lts) with "B"). }
      iDestruct (guarded_upd_weaken _ _ @[ty_lft (lty_fold (StructLty L lts))] with "[] U")
        as "U".
      { rewrite /= fields_ty_lfts. iApply guards_refl. }
      iApply (guarded_upd_mono with "[] U").
      iIntros "(%ys & %d' & %g' & %Hys & Eqz & ⧖' & Gho) !>". iExists ys, d', g'.
      iSplit; [iPureIntro; by apply ty_fval_struct|]. iFrame "⧖' Gho". iNext.
      rewrite /prfn_beqz. iApply (proph_eqz_bimpl _ _ _ _ _ _ _ _ id with "Eqz"); [done|]. intros π Hu Hb.
      split; [exact Hu|by rewrite Hbπ /struct_tree -Hb /= -list_fmap_compose]. }
      split_and!; [exact HA|by intros [[] _]|].
      intros [Hs|[[] _]]. destruct u; last first.
      { apply fat_bytes_unblock_owned; [done|]. apply HA. exact (conj eq_refl (proj2 Hs)). }
      apply lty_uok_struct in Hs as [Hne Hs]. cbn [lty_uknode] in Hne.
      destruct (ltys_uok_troot_inv lts Hne Hs) as (𝔄lb & 𝔅 & lb & lt' & Heq & Hb & Ht & Hz).
      have E := f_equal (@projT1 _ _) Heq. simpl in E. subst.
      apply inj_pair2_eq_dec in Heq; [|intros ??; apply (decide (_ = _))]. subst.
      apply HForall_app in IH as [IHb IHt]. inversion IHt as [|? ? ? ? Ht' _]; simplify_eq/=.
      apply fat_bytes_unblock_tstruct; [|by apply Ht'; right|done].
      eapply hforall_owned; [|exact Hb]. eapply HForall_impl; [|exact IHb]. by intros ?? [? _].
    - (* [ShrBlocked] *)
      destruct (lty_ofty_case ltc) as [[ty ->]|Hn]; last first.
      { (* A compound place: once [α] has ended, its contents. *)
        destruct IHc as (IHcA & _ & IHcC).
        (* A place of [lty_ushapeb] at a fat position: its contents are at the same position. *)
        assert (HF : lty_ushapeb ltc = true → lty_uok URoot ltc ∨ lty_uok UTail ltc →
          fat_bytes_unblock (ShrBlocked ltc α) κ tid).
        { intros Hsh Hs iv m p r bπ d g l x₀ Hfm. iIntros "#LFT #PROPH #UNIQ #Ok #†κ #⧖ H".
          iEval (cbn [ltype_obownb]; rewrite Hn /=) in "H".
          destruct p as [| | | | |α' p'| | ]; try done.
          iDestruct "H" as "(_ & _ & Inh)".
          iEval (rewrite /pat_ok /=) in "Ok". iDestruct "Ok" as "[Hα Ok']".
          iMod (llftl_incl_dead_implies_dead with "LFT Hα †κ") as "†α"; [apply lazyB_NllftG|].
          iMod ("Inh" with "†α") as (d1 g1 [??]) "H".
          rewrite -(ltype_bown_nonleaf false ltc); [|by apply lty_ushapeb_fatb].
          iApply (IHcC Hs _ m p' r bπ d1 g1 l x₀ Hfm with "LFT PROPH UNIQ Ok' †κ [] H").
          iApply (persistent_time_receipt_mono with "⧖"). lia. }
        assert (HA : lty_uok UIn ltc → owned_bytes_unblock (ShrBlocked ltc α) κ tid).
        { intros Hs bk iv m p r bπ d g l. iIntros "#LFT #PROPH #UNIQ #BK #Ok #†κ #⧖ H".
          iEval (cbn [ltype_obownb]; rewrite Hn /=) in "H".
          destruct p as [| | | | |α' p'| | ]; try done.
          iDestruct "H" as "(_ & _ & Inh)".
          iEval (rewrite /pat_ok /=) in "Ok". iDestruct "Ok" as "[Hα Ok']".
          iMod (llftl_incl_dead_implies_dead with "LFT Hα †κ") as "†α"; [apply lazyB_NllftG|].
          iMod ("Inh" with "†α") as (d1 g1 [??]) "H".
          iApply (IHcA Hs bk _ m p' r bπ d1 g1 l with "LFT PROPH UNIQ BK Ok' †κ [] H").
          iApply (persistent_time_receipt_mono with "⧖"). lia. }
        split_and!; [intros [_ Hs]; apply HA; by destruct (lty_ushapeb ltc)|
          intros Hs; by destruct Hs as [[] _]|].
        intros Hs. simpl in Hs. destruct (lty_ushapeb ltc) eqn:Hsh.
        - apply HF; [done|]. by destruct Hs as [[_ ?]|[_ ?]]; [left|right].
        - apply fat_bytes_unblock_owned; [by rewrite /= Hn Hsh|]. apply HA.
          by destruct Hs as [[_ ?]|[_ ?]]. }
      split_and!; [intros _ bk iv m p r bπ d g l| by intros [[] _]|intros _; by apply fat_bytes_unblock_leaf].
      iIntros "#LFT #PROPH #UNIQ #BK #Ok #†κ #⧖ (%bπl & %Ht & L)"; destruct r as [lr|]; [|done];
      iMod (leaf_bownb_bytes_unblock with "LFT Ok †κ ⧖ L") as (fv fbs) "(Bs & B & Upd)";
      iModIntro; iExists fv, fbs; iSplitL "Bs"; [by iApply bkfbytes_x_if|]; iFrame "B";
      iApply (guarded_upd_mono with "[] Upd");
      iIntros "(%d' & %g' & ⧖' & %x & %Hx & Rel & Gho) !>"; iExists x, d', g'; iFrame;
      iSplit; [done|]; by iApply place_rfn_brel_beqz_leaf.
    - (* A sum. *)
      assert (HA : lty_uok UIn (SumLty EL tyl i lt) → owned_bytes_unblock (SumLty EL tyl i lt) κ tid).
      { intros [_ Hs]. apply sum_owned_bytes_unblock, IHA, Hs. }
      split_and!; [exact HA|by intros [[] _]|].
      intros [Hs|[[] _]]. apply fat_bytes_unblock_owned; [done|]. by apply HA.
    - (* A shared reference: a leaf with a view. *)
      assert (HA : lty_uok UIn (ShrLty lt κ') → owned_bytes_unblock (ShrLty lt κ') κ tid).
      { intros _ bk iv m p r bπ d g l.
      iIntros "#LFT #PROPH #UNIQ #BK #Ok #†κ #⧖ [(%bπl & %Ht & L) _]"; destruct r as [lr|]; [|done];
      iMod (leaf_bownb_bytes_unblock with "LFT Ok †κ ⧖ L") as (fv fbs) "(Bs & B & Upd)";
      iModIntro; iExists fv, fbs; iSplitL "Bs"; [by iApply bkfbytes_x_if|]; iFrame "B";
      iApply (guarded_upd_mono with "[] Upd");
      iIntros "(%d' & %g' & ⧖' & %x & %Hx & Rel & Gho) !>"; iExists x, d', g'; iFrame;
      iSplit; [done|]; by iApply place_rfn_brel_beqz_leaf. }
      split_and!; [exact HA|by intros [[] _]|].
      intros [Hs|[[] _]]. apply fat_bytes_unblock_owned; [done|]. by apply HA.
    - split_and!; [by intros [[] _]|by intros [[] _]|by intros [[[] _]|[[] _]]].
    - split_and!; [by intros [[] _]|by intros [[] _]|by intros [[[] _]|[[] _]]].
    - split_and!; [by intros [[] _]|by intros [[] _]|by intros [[[] _]|[[] _]]].
    - (* Elements of place type [lte]. *)
      assert (HB : lty_uok UESl (SliceLty lte) → slice_bytes_unblock (SliceLty lte) κ tid).
      { intros He.
      intros bk iv ty m p r bπ d g l Heq _ _. destruct r as [lr|es]; [by iIntros "_ _ _ _ _ _ _ []"|].
      iIntros "#LFT #PROPH #UNIQ #BK #Ok #†κ #⧖ (%bπs & %Hbπ & N)".
      iAssert (|={lazyB}=> [∗ list] j ↦ e; bπ' ∈ es; bπs,
        elem_bytes_unblock bk m ty e bπ' tid (l +ₗ (j * syn_bsize 𝔄)%nat))%I with "[N]" as ">E".
      { iApply big_sepL2_fupd. iApply (big_sepL2_impl with "N"). iIntros "!>" (j e bπ' _ _) "N".
      iDestruct (pat_ok_nth _ _ 0 with "Ok") as "Ok'".
      iMod (IHeA (proj2 He) with "LFT PROPH UNIQ BK Ok' †κ ⧖ N") as "E".
      iModIntro. by iApply (elem_bytes_unblock_slice_eq _ _ (lty_fold lte)). }
      iModIntro. by iApply (slice_elems_unblock_of_elems with "⧖ E"). }
      split_and!; [by intros [[] _]|exact HB|].
      intros Hs. destruct (lty_uok_fat_esl _ Hs I) as [He Hz]. have ? : Sized 𝔄 := Hz.
      apply fat_bytes_unblock_slice; [done|by apply lty_uok_esl_elem|by apply HB].
    - (* [n] elements of place type [lt]. *)
      assert (HB : lty_uok UESl (ArrayLty n lt) → slice_bytes_unblock (ArrayLty n lt) κ tid).
      { intros He.
      intros bk iv ty m p r bπ d g l Heq _ _. destruct r as [lr|es]; [by iIntros "_ _ _ _ _ _ _ []"|].
      iIntros "#LFT #PROPH #UNIQ #BK #Ok #†κ #⧖ [_ (%bπs & %Hbπ & N)]".
      iAssert (|={lazyB}=> [∗ list] j ↦ e; bπ' ∈ es; bπs,
        elem_bytes_unblock bk m ty e bπ' tid (l +ₗ (j * syn_bsize 𝔄)%nat))%I with "[N]" as ">E".
      { iApply big_sepL2_fupd. iApply (big_sepL2_impl with "N"). iIntros "!>" (j e bπ' _ _) "N".
      iDestruct (pat_ok_nth _ _ j with "Ok") as "Ok'".
      iMod (IHA (proj2 He) with "LFT PROPH UNIQ BK Ok' †κ ⧖ N") as "E".
      iModIntro. by iApply (elem_bytes_unblock_slice_eq _ _ (lty_fold lt)). }
      iModIntro. by iApply (slice_elems_unblock_of_elems with "⧖ E"). }
      split_and!; [by intros [[] _]|exact HB|].
      intros Hs. destruct (lty_uok_fat_esl _ Hs I) as [He Hz]. have ? : Sized 𝔄 := Hz.
      apply fat_bytes_unblock_slice; [done|by apply lty_uok_esl_elem|by apply HB].
    - (* A split slice: the elements of both parts. *)
      assert (HB : lty_uok UESl (ConcatLty lt1 lt2 px) → slice_bytes_unblock (ConcatLty lt1 lt2 px) κ tid).
      { intros He.
      destruct He as [Heq' [He1 He2]]. intros bk iv ty m p r bπ d g l Heq _ Hal.
      destruct r as [lr|es]; [by iIntros "_ _ _ _ _ _ _ []"|]. simpl in Hal.
      iIntros "#LFT #PROPH #UNIQ #BK #Ok #†κ #⧖ [%Hp (%bπ1 & %bπ2 & %Hbπ & N1 & N2)]".
      destruct Hp as (_ & Hk).
      iDestruct (pat_ok_nth _ _ 0 with "Ok") as "Ok1".
      iDestruct (pat_ok_nth _ _ 1 with "Ok") as "Ok2".
      iMod (IH1B He1 bk iv ty with "LFT PROPH UNIQ BK Ok1 †κ ⧖ N1") as "E1";
        [done|apply slice_join_sjok|rewrite slice_join_list; apply (array_len_le (length es)); [done|rewrite length_take; lia]|].
      iMod (IH2B He2 bk iv ty with "LFT PROPH UNIQ BK Ok2 †κ ⧖ N2") as "E2";
        [by rewrite -Heq'|apply slice_join_sjok|rewrite slice_join_list; apply (array_len_le (length es)); [done|rewrite length_drop; apply Nat.le_sub_l]|].
      rewrite !slice_join_list.
      iModIntro. have -> : bπ = (λ π, bt_app (bπ1 π) (bπ2 π)) by fun_ext=> π; apply Hbπ.
      iDestruct (slice_elems_unblock_app with "E1 [E2]") as "E"; [by rewrite length_take_le|].
      by rewrite take_drop. }
      split_and!; [by intros [[] _]|exact HB|].
      intros Hs. have Hn' : lty_uknode UESl (ConcatLty lt1 lt2 px).
      { destruct Hs as [[[_ ?] _]|[[_ ?] _]]; done. }
      destruct (lty_uok_fat_esl _ Hs Hn') as [He Hz]. have ? : Sized 𝔄 := Hz.
      apply fat_bytes_unblock_slice; [done|by apply lty_uok_esl_elem|by apply HB].
    - (* An array viewed as a slice: the struct of its elements. *)
      assert (HA : lty_uok UIn (AsSliceLty n ty0 lt) → owned_bytes_unblock (AsSliceLty n ty0 lt) κ tid).
      { intros Hs bk iv m p r bπ d g l.
      iIntros "#LFT #PROPH #UNIQ #BK #Ok #†κ #⧖ N".
      destruct Hs as [[Heq Hz] Hs]. have ? : Sized 𝔄 := Hz.
      destruct r as [lr|rs]; [done|]. iDestruct "N" as "[N Pad]".
      iDestruct (pat_ok_nth _ _ 0 with "Ok") as "Ok'".
      have Hf : lty_fatb lt = false by apply lty_uknode_esl_fatb, (lty_uok_node UESl).
      iMod (IHB Hs bk _ ty0 m (pat_nth p 0) (inr (parray_to_list rs)) bπ d g l with "LFT PROPH UNIQ BK Ok' †κ ⧖ [N]") as (fvs fbss) "(Bs & B & U)";
        [done|exact I|by rewrite /= length_parray_to_list|by rewrite (ltype_bown_nonleaf false lt Hf)|].
      cbn [prfn_list].
      set w0 : ~~(arrayₛ n 𝔄) := pmap (λ _ r, prfn_wit r) rs.
      have Hm : ∀ ys, mapM (ty_fval ty0) ys = mapM (@syn_fval 𝔄) ys.
      { intros ys. f_equal. fun_ext=> y. by rewrite -ty_fval_eq. }
      have Hfv : ∀ ys, length ys = n → mapM (ty_fval ty0) ys = Some fvs →
        (array_ty n ty0).(ty_fval) (parray_set n w0 ys) = Some (FVTuple fvs).
      { intros ys Hl Hys. rewrite -ty_fval_eq -syn_fval_array_to_list array_to_list_parray.
        rewrite parray_to_list_set //= -Hm Hys. done. }
      iDestruct "B" as (xs [Hl Hxs]) "B". rewrite length_parray_to_list in Hl.
      iModIntro. iExists (FVTuple fvs), (concat fbss). iFrame "Bs". iSplitL "B Pad".
      { iExists (parray_set n w0 xs). iSplit; [iPureIntro; by apply Hfv|].
        iDestruct "Pad" as "[_ %Hal]". iApply (bytes_frz_g_array_elems with "[B]"); [done|].
        by rewrite array_to_list_parray parray_to_list_set. }
      iDestruct (guarded_upd_weaken _ _ @[ty_lft (lty_fold (AsSliceLty n ty0 lt))] with "[] U")
        as "U".
      { rewrite /= array_ty_lfts /tyl_lft length_parray_to_list. iApply guards_refl. }
      iApply (guarded_upd_mono with "[] U").
      iIntros "(%ys & %d' & %g' & %Hys & Eqz & ⧖' & Gho) !>".
      have Hly : length ys = n.
      { rewrite -Hl. apply mapM_Some in Hys, Hxs. apply Forall2_length in Hys, Hxs. lia. }
      iExists (parray_set n w0 ys), d', g'.
      iSplit; [iPureIntro; by apply Hfv|]. iFrame "⧖'". iSplitL "Eqz".
      { iNext. rewrite /prfn_beqz.
        iApply (proph_eqz_bimpl _ _ _ _ _ _ _ _ (parray_to_list (F:=proph_interp_of_syn_type)) with "Eqz").
        { intros π. by rewrite parray_vπ_to_list array_to_list_parray parray_to_list_set. }
        intros π Hu Hb. split; [|done].
        apply parray_to_list_inj. rewrite -(prfn_den_arr_split (inr rs)). cbn [arr_split].
        by rewrite Hu parray_vπ_to_list
          array_to_list_parray parray_to_list_set. }
      iNext. rewrite /= array_ty_own_slice array_to_list_parray parray_to_list_set //. }
      split_and!; [exact HA|by intros [[] _]|].
      intros [Hs|[[] _]]. apply fat_bytes_unblock_owned; [done|]. by apply HA.
    - (* An unfolded union. *)
      assert (HA : lty_uok UIn (UnionLty UL tyl ults) →
        owned_bytes_unblock (UnionLty UL tyl ults) κ tid).
      { intros [_ Hs]. apply union_owned_bytes_unblock. intros j lt E.
        destruct (HForall_hlookup _ _ j IHu lt E) as (IHA & _ & _). apply IHA.
        revert Hs. rewrite foldr_and_hcmap HForall_hlookup_iff. intros Hs.
        have := Hs j. by rewrite E. }
      split_and!; [exact HA|by intros [[] _]|].
      intros [Hs|[[] _]]. apply fat_bytes_unblock_owned; [done|]. by apply HA.
    - (* [OpenedLty]: vacuous, the tokens keep the dead lifetime alive *)
      split_and!; [intros _ bk iv m p r bπ d g l; iIntros "_ _ _ _ Ok †κ _ N"
        |destruct 𝔄; try done; intros _ bk iv ty m p r bπ d g l _ _ _; iIntros "_ _ _ _ Ok †κ _ N"
        |intros _ iv m p r bπ d g l x₀ _; iIntros "_ _ _ Ok †κ _ N"];
        iApply (opened_bnode_dead with "Ok †κ N"); apply lazyB_NllftG.
    - split_and!; [by intros [[] _]|by intros [[] _]|by intros [[[] _]|[[] _]]].
    - (* A part seen as an array: the elements of the array. *)
      destruct IHa as (IHaA & _ & _).
      assert (HB : lty_uok UESl (AsArrayLty ka tya wa lta) →
        slice_bytes_unblock (AsArrayLty ka tya wa lta) κ tid).
      { intros [[Hfa Hz] Hs] bk ty iv m p r bπ d g l Heq _ _. have ? : Sized Aa := Hz.
        destruct r as [lr|es]; [by iIntros "_ _ _ _ _ _ _ []"|].
        iIntros "#LFT #PROPH #UNIQ #BK #Ok #†κ #⧖ [[_ %Hes] N]".
        iDestruct (pat_ok_nth _ _ 0 with "Ok") as "Ok'".
        iMod (IHaA Hs with "LFT PROPH UNIQ BK Ok' †κ ⧖ N") as "E".
        iModIntro. iRevert "E". rewrite Hfa. iIntros "E".
        iDestruct (elem_bytes_unblock_array_split with "E") as "E". iEval (rewrite Hes) in "E".
        by iApply (slice_elems_unblock_slice_eq _ _ tya with "E"). }
      split_and!; [by intros [[] _]|exact HB|].
      intros Hs. have Hn' : lty_uknode UESl (AsArrayLty ka tya wa lta).
      { destruct Hs as [[? _]|[? _]]; done. }
      destruct (lty_uok_fat_esl _ Hs Hn') as [He Hz]. have ? : Sized Aa := Hz.
      apply fat_bytes_unblock_slice; [done|by apply lty_uok_esl_elem|by apply HB].
    - (* [SumAnyLty]: the sum place at the variant of the refinement. *)
      assert (HA : lty_uok UIn (SumAnyLty ELs ltss) → owned_bytes_unblock (SumAnyLty ELs ltss) κ tid).
      { intros [_ Hs] bk iv m p r bπ d g l.
        iIntros "#LFT #PROPH #UNIQ #BK #Ok #†κ #⧖ N".
        destruct (prfn_enum_cases r) as [[? ->]|(j & r' & ->)]; [by iDestruct "N" as "[]"|].
        iEval (rewrite (sumany_sum_obown _ _ _ _ ltss (hmap (λ _ lt, lty_fold lt) ltss))) in "N".
        iDestruct "N" as "[_ N]".
        have Hj : lty_uok UIn (ltss +!! j).
        { revert Hs. rewrite foldr_and_hcmap HForall_hlookup_iff. intros Hs. apply (Hs j). }
        destruct (HForall_hlookup _ _ j IHs) as (IHj & _ & _).
        iMod (sum_owned_bytes_unblock (EL:=ELs) (hmap (λ _ lt, lty_fold lt) ltss) j _ κ tid (IHj Hj)
          with "LFT PROPH UNIQ BK [] †κ ⧖ N") as "E".
        { iDestruct (pat_ok_sum with "Ok") as "Ok'". iApply (pat_ok_nth with "Ok'"). }
        iModIntro. cbn [lty_fold]. by rewrite -hmap_hlookup hlist_set_hlookup. }
      split_and!; [exact HA|by intros [[] _]|].
      intros [Hs|[[] _]]. apply fat_bytes_unblock_owned; [done|]. by apply HA.
    - (* [MaybeMoved]: not below a unique borrow *)
      split_and!; [by intros [[] _]|by intros [[] _]|by intros [[[] _]|[[] _]]].
    - (* [SliceAtLty]: the elements, the focused one at its place type. *)
      destruct IHS as (IHSA & _ & _). destruct IHX as (IHXA & _ & _).
      assert (HB : lty_uok UESl (SliceAtLty ltS pxS ltX) →
        slice_bytes_unblock (SliceAtLty ltS pxS ltX) κ tid).
      { intros [Hn [HeS HeX]].
      intros bk iv ty m p r bπ d g l Heq _ _. destruct r as [lr|es]; [by iIntros "_ _ _ _ _ _ _ []"|].
      iIntros "#LFT #PROPH #UNIQ #BK #Ok #†κ #⧖ [_ (%bπs & %Hbπ & N)]".
      iAssert (|={lazyB}=> [∗ list] j ↦ e; bπ' ∈ es; bπs,
        elem_bytes_unblock bk m ty e bπ' tid (l +ₗ (j * syn_bsize 𝔄)%nat))%I with "[N]" as ">E".
      { iApply big_sepL2_fupd. iApply (big_sepL2_impl with "N"). iIntros "!>" (j e bπ' _ _) "N".
        destruct (decide _).
        - iDestruct (pat_ok_nth _ _ 1 with "Ok") as "Ok'".
          iMod (IHXA HeX with "LFT PROPH UNIQ BK Ok' †κ ⧖ N") as "E".
          iModIntro. iApply (elem_bytes_unblock_slice_eq _ _ (lty_fold ltX) with "E").
          simpl in Heq, Hn. by rewrite -Hn.
        - iDestruct (pat_ok_nth _ _ 0 with "Ok") as "Ok'".
          iMod (IHSA HeS with "LFT PROPH UNIQ BK Ok' †κ ⧖ N") as "E".
          iModIntro. by iApply (elem_bytes_unblock_slice_eq _ _ (lty_fold ltS)). }
      iModIntro. by iApply (slice_elems_unblock_of_elems with "⧖ E"). }
      split_and!; [by intros [[] _]|exact HB|].
      intros Hs. have Hn' : lty_uknode UESl (SliceAtLty ltS pxS ltX).
      { destruct Hs as [[[_ ?] _]|[[_ ?] _]]; done. }
      destruct (lty_uok_fat_esl _ Hs Hn') as [He Hz]. have ? : Sized 𝔄 := Hz.
      apply fat_bytes_unblock_slice; [done|by apply lty_uok_esl_elem|by apply HB].
  Qed.

  Lemma ltype_owned_bytes_unblock {𝔄} (lt: lty 𝔄) κ tid :
    lty_uok UIn lt → owned_bytes_unblock lt κ tid.
  Proof. apply ltype_owned_bytes_unblock_gen. Qed.

  Lemma ltype_fat_bytes_unblock {𝔄} (lt: lty 𝔄) κ tid :
    lty_uok URoot lt → fat_bytes_unblock lt κ tid.
  Proof. intros. apply ltype_owned_bytes_unblock_gen. by left. Qed.

  (** The contents of the body of a compound place at a fat position (the body of a unique
      borrow), from an eager node at the byte state [bπ] related to the refinement: as a lazy
      update of the node, and as the contents of the leaf of the folded type (blocked at
      [κp], at a structured refinement), whose exact bytes are forced with
      [ltype_owned_bytes_unblock] (at a position that is not fat) or [ltype_fat_bytes_unblock]
      (at the metadata and the alignment of the body, [cpd_meta]). *)
  (** The leaf view of an opened state is vacuous: blocked at [κo] (at an unstructured
      refinement, [norm_pat]) or at [κp], both kept alive by the tokens. *)
  Lemma opened_leaf_contents {𝔄} κp (ty: type 𝔄) pm κo κl p' r bπ d g tid l :
    pat_ok κp (PatOpened κo κl p') -∗ lft_open κo κl -∗ ⟨π, pbrel (prfn_den r π) (bt_bytes (bπ π))⟩ -∗
    leaf_contents κp ty pm (PatOpened κo κl p') r (prfn_den r) (λ π, bt_bytes (bπ π)) d g tid l.
  Proof.
    iIntros "#Ok Tok #Obs". iExists inhabitant.
    rewrite /pat_ok /=. iDestruct "Ok" as "[Incl _]".
    destruct r as [lr|rs]; rewrite /leaf_root_b /leaf_owned_lz /= /uniq_blocked_root;
      (iSplitL; [|done]); (iSplit; [by rewrite -prfn_place_b_den|]); iIntros "#†".
    - iMod (lft_open_dead with "Tok [] †") as "[]"; [apply lazyB_NllftG|iApply guards_refl].
    - iMod (lft_open_dead with "Tok Incl †") as "[]"; apply lazyB_NllftG.
  Qed.

  (** The contents of the body of a compound place whose node is an opened node: its leaf
      view is vacuous. *)
  Lemma cpd_contents_opened {𝔄} (lt: lty 𝔄) v (ty: type 𝔄) κp pm p r bπ d g tid l :
    lty_openedb lt = true →
    pat_ok κp p -∗ ⧖(S d `max` g) -∗ ⟨π, pbrel (prfn_den r π) (bt_bytes (bπ π))⟩ -∗
    ltype_obown true false v false lt 0 p r bπ d g tid l -∗
    cpd_contents κp ty pm (ltype_obown true false v false lt 0) p r bπ d g tid l.
  Proof.
    iIntros (Ho) "#Ok #⧖ #Obs N". destruct lt; try done.
    iSplit; [iApply guarded_upd_intro; iFrame "⧖"; iExists bπ; by iFrame|].
    rewrite /= /opened_bnode. destruct p; try (by iDestruct "N" as "[]").
    iDestruct "N" as "[Tok _]". iApply (opened_leaf_contents with "Ok Tok Obs").
  Qed.

  Lemma cpd_contents_eager_fat {𝔄} (lt: lty 𝔄) (x₀: ~~𝔄) κp p r bπ d g tid l :
    lty_is_cpd lt → lty_uok UIn lt ∨ (lty_uok URoot lt ∧ cpd_meta (lty_fold lt) r x₀ l) →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ pat_ok κp p -∗ ⧖(S d `max` g) -∗
    ⟨π, pbrel (prfn_den r π) (bt_bytes (bπ π))⟩ -∗
    ltype_obown true false true false lt 0 p r bπ d g tid l -∗
    cpd_contents κp (lty_fold lt) (syn_pmeta x₀) (ltype_obown true false true false lt 0) p r bπ d g tid l.
  Proof.
    intros Hc Hs. iIntros "#LFT #PROPH #UNIQ #Ok #⧖ #Obs N".
    destruct (lty_openedb lt) eqn:Ho; [by iApply (cpd_contents_opened with "Ok ⧖ Obs N")|].
    iSplit.
    { iApply guarded_upd_intro. iFrame "⧖". iExists bπ. by iFrame. }
    destruct r as [lr|rs].
    { destruct lt; try destruct u; try done;
        try (simpl in Hc; subst; cbn [ltype_obownb];
             by iDestruct (union_cnode_inv with "N") as %(? & ? & [=])).
      simpl in Hc. iEval (cbn [ltype_obownb]; rewrite Hc /=) in "N".
      by iDestruct (shrblk_bnode_inl with "N") as "[]". }
    iExists inhabitant. rewrite /leaf_root_b /leaf_owned_lz /=. iSplitL; [|done].
    iSplit; [done|]. iIntros "#†κ".
    destruct Hs as [Hs|[Hs Hm]].
    - rewrite (ltype_bown_nonleaf false lt (lty_uok_uin_fatb lt Hc Ho Hs)).
      iMod (ltype_owned_bytes_unblock lt κp tid Hs [] _ 0 with "LFT PROPH UNIQ [] Ok †κ ⧖ N")
        as "E"; [by iApply bk_wf_nil|].
      rewrite elem_bytes_unblock_nil. iDestruct "E" as (fv fbs) "[B Upd]".
      iModIntro. iExists fv, fbs. iSplitL "B"; [by iApply fbytes_at_rfbytes_at|].
      iApply (guarded_upd_mono with "[] Upd").
      iIntros "(%x & %d' & %g' & %Hx & Eqz & ⧖' & Gho) !>". iExists d', g'. iFrame "⧖'".
      iExists x. by iFrame.
    - iMod (ltype_fat_bytes_unblock lt κp tid Hs _ 0 p (inr rs) bπ d g l x₀ (cpd_fat_meta _ _ _ _ Hm)
        with "LFT PROPH UNIQ Ok †κ ⧖ N") as (fv fbs) "[B Upd]".
      iModIntro. iExists fv, fbs. iFrame "B". iApply (guarded_upd_mono with "[] Upd").
      iIntros "(%x & %d' & %g' & %Hx & Eqz & ⧖' & Gho) !>". iExists d', g'. iFrame "⧖'".
      iExists x. by iFrame.
  Qed.

  (** The same, for a node that does not depend on the flag of a fat position ([lty_fatb]):
      the node is the interpretation at a position that is not fat. *)
  Lemma cpd_contents_eager {𝔄} (lt: lty 𝔄) (x₀: ~~𝔄) κp p r bπ d g tid l :
    lty_is_cpd lt → lty_uok UIn lt ∨ (lty_uok URoot lt ∧ lty_fatb lt = false ∧ cpd_meta (lty_fold lt) r x₀ l) →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ pat_ok κp p -∗ ⧖(S d `max` g) -∗
    ⟨π, pbrel (prfn_den r π) (bt_bytes (bπ π))⟩ -∗
    ltype_obown true false false false lt 0 p r bπ d g tid l -∗
    cpd_contents κp (lty_fold lt) (syn_pmeta x₀) (ltype_obown true false false false lt 0) p r bπ d g tid l.
  Proof.
    intros Hc H. destruct (lty_openedb lt) eqn:Ho.
    { iIntros "_ _ _ Ok ⧖ Obs N". by iApply (cpd_contents_opened with "Ok ⧖ Obs N"). }
    have Hf : lty_fatb lt = false.
    { destruct H as [Hs|(_ & Hf & _)]; [by apply lty_uok_uin_fatb|done]. }
    rewrite -(ltype_bown_nonleaf false lt Hf). apply cpd_contents_eager_fat; [done|].
    destruct H as [?|(? & _ & ?)]; [by left|by right].
  Qed.

  (** ** A leaf as a compound body of one node *)

  (** The contents of a body of one node at an unblocked leaf, from the exact payload. *)
  Lemma cpd_contents_leaf_in {𝔄} κp (ty: type 𝔄) x fbs d g tid l :
    uniq_payload_at ty tid l x fbs d g -∗
    cpd_contents κp ty (syn_pmeta x) (leaf_cnode ty) PatLeaf (inl (PlaceIn x)) (λ _, bt_leaf fbs)
      d g tid l.
  Proof.
    iIntros "Pl". iSplit.
    - iDestruct "Pl" as "[Pt Upd]". iApply (guarded_upd_mono with "[Pt] Upd").
      iIntros "[$ Gho] !>". iExists (λ _, bt_leaf fbs). iSplit; [done|].
      iExists (λ _, fbs). iSplit; [done|]. iExists x, fbs. by iFrame.
    - rewrite leaf_contents_triv. iSplit; [done|]. iExists fbs. by iFrame.
  Qed.

  (** The contents of a body of one node at a blocked leaf, from the node. *)
  Lemma cpd_contents_blk_leaf {𝔄} κp (ty: type 𝔄) α lr tπ d g tid l :
    ⧖(S d `max` g) -∗ leaf_cnode ty (PatUniqBlocked α) (inl lr) tπ d g tid l -∗
    cpd_contents κp ty (syn_pmeta (place_rfn_wit lr)) (leaf_cnode ty) (PatUniqBlocked α) (inl lr)
      tπ d g tid l.
  Proof.
    iIntros "#⧖ N". iSplit.
    - iApply guarded_upd_intro. iModIntro. iFrame "⧖". iExists tπ. by iFrame "N".
    - iDestruct "N" as (bπ Ht) "(Obs & _ & _ & _ & _ & Inh)".
      have -> : (λ π, bt_bytes (tπ π)) = bπ by fun_ext=> π; rewrite Ht.
      rewrite /leaf_contents /leaf_root_b /leaf_owned_lz /uniq_blocked_root /=.
      iExists inhabitant. iSplitL; [|done]. iFrame "Obs".
      iIntros "†α". iMod ("Inh" with "†α") as (fv fbs) "[B Upd]". iModIntro.
      iExists fv, fbs. iFrame "B". iApply (guarded_upd_mono with "[] Upd").
      iIntros "(%d' & %g' & ⧖' & Gho) !>". iExists d', g'. iFrame.
  Qed.

  (** The contents of a body of one node at a shared-blocked leaf, from the node: the leaf view
      of the body is blocked at [α] ([norm_pat]), its inheritance that of the node. *)
  Lemma cpd_contents_shrblk_leaf {𝔄} κp (ty: type 𝔄) α p x tπ d g tid l :
    ⧖(S d `max` g) -∗ leaf_cnode ty (PatShrBlocked α p) (inl (PlaceIn x)) tπ d g tid l -∗
    cpd_contents κp ty (syn_pmeta x) (leaf_cnode ty) (PatShrBlocked α p) (inl (PlaceIn x))
      tπ d g tid l.
  Proof.
    iIntros "#⧖ N". iSplit.
    - iApply guarded_upd_intro. iModIntro. iFrame "⧖". iExists tπ. by iFrame "N".
    - iDestruct "N" as (bπ Ht x' fbs) "(%Hx & _ & %Hb & [_ #Ob] & _ & _ & Inh)".
      simpl in Hx. subst x'.
      have -> : (λ π, bt_bytes (tπ π)) = (λ _, fbs) by fun_ext=> π; rewrite Ht Hb.
      rewrite /leaf_contents /leaf_root_b /leaf_owned_lz /uniq_blocked_root /=.
      iExists inhabitant. iSplitL; [|done]. iFrame "Ob".
      iIntros "†α". iMod ("Inh" with "†α") as "[Pt Gho]".
      iDestruct "Pt" as "[% (%R & %fv & Pt1 & %HPt & Pt2)]".
      have Hfv: ty.(ty_fval) x = Some fv by destruct HPt as (_ & _ & ?).
      iModIntro. iExists fv, fbs. iSplitL "Pt1 Pt2".
      { rewrite (rfbytes_at_vbytes_frz _ _ _ x) //. iSplit; [done|].
        iSplit; [done|]. iExists R, fv. by iFrame. }
      iApply guarded_upd_intro. iModIntro. iExists d, g. iFrame "⧖".
      iApply ofty_gho_gho_b. iExists x. by iFrame.
  Qed.

  (** The body of a unique borrow of a leaf at its current value, as a compound body of one
      node (the leaf at a fat position in [Owned 0] mode), unreserved. *)
  Lemma ofty_uniq_cpd {𝔄} κ ξi (ty: type 𝔄) x d g tid l E G :
    Timeless G → ↑Nllft ∪ ↑prophN ⊆ E →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[κ]) -∗ G -∗
    ofty_uniq κ ξi ty (PlaceIn x) d g tid l ={E}=∗
    cpd_own κ ξi ty PatLeaf (leaf_cnode ty) (inl (PlaceIn x)) d g tid l ∗ G.
  Proof.
    iIntros (??) "#LFT #PROPH #UNIQ #Gk G H".
    iDestruct "H" as (x' idx -> [_ Hpv]) "(%κp & %γ & #Incl & (Gh & Tok) & ⧗ & #Bor)".
    iMod (ghost_var_alloc (lstate_triv (𝔄:=unitₛ) ())) as (γf) "Tf".
    iMod (proph_idx_bor_gen_acc_rebody_guarded E κ (uniq_prvar x ξi) (uniq_cell x d g γ) idx
      (uniq_gbody κp ty (syn_pmeta x) tid l) (cpd_gbody κp γf ty (syn_pmeta x) (leaf_cnode ty) tid l)
      with "LFT UNIQ Gk Tok Bor G") as (wπ) "[Body Close]"; [solve_ndisj|].
    iMod (uniq_gbody_triv_open_at with "Gh Body") as "(%Hw & %fbs & %Hb & Gh & Gh' & Pl)".
    iDestruct "Pl" as "[>Pt U]".
    iAssert ⌜thin_ptr_aligned l (ty_align ty)⌝%I as %Hal.
    { iDestruct "Pt" as "[%Hal _]". iPureIntro. by eapply ty_align_vmty_aligned. }
    iDestruct (vbytes_frz_pbrel with "Pt") as %Hpb.
    iMod (ghost_var_update_halves (lstate_t PatLeaf (inl (PlaceIn x)) (λ _, bt_leaf fbs))
      with "Gh Gh'") as "[Gh Gh']".
    iDestruct (cpd_state_const with "Gh") as "Gh".
    iSpecialize ("Close" $! (uniq_cell x d g γ) wπ).
    iMod (fupd_mask_mono with "(Close [] [Gh' Pt U] [])") as (idx') "(Tok & #Bor' & G)";
      [solve_ndisj| | | |].
    { iApply uniq_pc_upd; [done|]. iApply proph_obs_true=> π.
      rewrite Hw Hb sem_pmeta_vπ. split; [done|apply Hpb]. }
    { iNext. iLeft. rewrite cpd_body_cell. iExists PatLeaf, (inl (PlaceIn x)), (λ _, bt_leaf fbs).
      iFrame "Gh'". iSplit; [iApply pat_ok_leaf|].
      iSplit; [iPureIntro; intros π; by rewrite /= Hb|].
      iSplit; [iPureIntro; intros π; by rewrite Hw prfn_den_in|].
      iSplit; [iPureIntro; by eapply prfn_bok_in|].
      iApply (cpd_contents_leaf_in with "[$Pt $U]"). }
    { iIntros "!>" (c2 w2) "Q". iModIntro. iNext.
      iDestruct "Q" as "[Q|[_ $]]". by iApply cpd_body_leaf. }
    iModIntro. iFrame "G". iExists x, κp, γ, γf, idx', []. iFrame "∗#".
    iSplit; [iPureIntro; apply prfn_rsv_in|].
    iSplit; [iPureIntro; split_and!; [by rewrite prfn_pmeta_inl|done|done]|].
    iSplit; [iApply prfn_mobs_in|]. iRight. by iFrame.
  Qed.

  (** ** Unfolding and folding the root, generically *)

  (** As [cpd_unfold_uniq] (its general form), when the denotation of the compound place differs from that of the
      value of the leaf (e.g. a union unfolded at a field forgets its other entries): the
      payload of the leaf is first seen as the payload of a value [x'] (in [Q]) of the
      denotation of [r] (the leaf view of the compound body), with the byte state [T x' fbs] of
      the bytes [fbs] of the payload, and the prophetic value of the borrow is changed to that
      denotation. *)
  Lemma cpd_unfold_uniq_gen {𝔄} (lt: lty 𝔄) κ ξi x (Q: ~~𝔄 → list fbyte → Prop)
      (T: ~~𝔄 → list fbyte → btree) (r: prfn 𝔄) d g tid l E G :
    lty_is_cpd lt → lty_ufeq lt → pat_blk_lfts (lty_pat lt) = [] →
    (∃ rs, r = inr rs) → prfn_rsv r [] → (∀ t π, prfn_bpins_t r t π) →
    prfn_pmeta r = syn_pmeta x → pm_valid (syn_pmeta x) →
    (∀ x' fbs, Q x' fbs → (∀ π, prfn_den r π = vπ x' π) ∧
       bt_bytes (T x' fbs) = fbs ∧ syn_pmeta x' = syn_pmeta x) →
    (∀ d g fbs, uniq_payload_at (lty_fold lt) tid l x fbs d g ⊢
       ∃ x', ⌜Q x' fbs⌝ ∗ uniq_payload_at (lty_fold lt) tid l x' fbs d g) →
    (∀ x' d g fbs, Q x' fbs →
       ty_gho_own (lty_fold lt) x' d g tid ∗ vbytes_frz (lty_fold lt) l x' fbs ⊢
       |={lazyE}=> ∃ tπ', ⌜bt_agree (λ _, T x' fbs) tπ'⌝ ∗
         ltype_obown true false true false lt 0 (lty_pat lt) r tπ' d g tid l) →
    Timeless G → ↑Nllft ∪ ↑prophN ⊆ E →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[κ]) -∗ G -∗
    ltype_own (Uniq κ ξi) (OfTy (lty_fold lt)) (inl (PlaceIn x)) d g tid l ={E}=∗
    ltype_own (Uniq κ ξi) lt r d g tid l ∗ G.
  Proof.
    iIntros (Hc Hu Hp [rs ->] Hr Hbp Hpm Hpv HQ Hpay Hconv ??) "#LFT #PROPH #UNIQ #Gk G H".
    rewrite /ltype_own (ltype_own_uniq_cpd lt) //=.
    iDestruct "H" as (x' idx -> _) "(%κp & %γ & #Incl & (Gh & Tok) & ⧗ & #Bor)".
    iMod (ghost_var_alloc (lstate_triv (𝔄:=unitₛ) ())) as (γf) "Tf".
    set node := ltype_obown true false true false lt 0.
    set ty := lty_fold lt.
    iMod (proph_idx_bor_gen_acc_rebody_guarded E κ (uniq_prvar x ξi) (uniq_cell x d g γ) idx
      (uniq_gbody κp ty (syn_pmeta x) tid l) (cpd_gbody κp γf ty (syn_pmeta x) node tid l) with "LFT UNIQ Gk Tok Bor G")
      as (wπ) "[Body Close]"; [solve_ndisj|].
    iMod (uniq_gbody_triv_open_at with "Gh Body") as "(_ & %fbs & %Hb & Gh & Gh' & Pl)".
    iDestruct (bi.later_mono _ _ (Hpay _ _ _) with "Pl") as "Pl".
    iMod (bi.later_exist_except_0 with "Pl") as (x'') "[>%Hx'' [>Pt U]]".
    iAssert ⌜thin_ptr_aligned l (ty_align ty)⌝%I as %Hal.
    { iDestruct "Pt" as "[%Hal _]". iPureIntro. by eapply ty_align_vmty_aligned. }
    iDestruct (vbytes_frz_pbrel with "Pt") as %Hpb.
    iAssert (▷ uniq_payload_at ty tid l x'' fbs d g)%I with "[$Pt $U]" as "Pl".
    destruct (HQ x'' fbs Hx'') as (Hden & HT & Hpm').
    iMod (ghost_var_update_halves (lstate_t (lty_pat lt) (inr rs) (λ _, T x'' fbs)) with "Gh Gh'")
      as "[Gh Gh']".
    iDestruct (cpd_state_const with "Gh") as "Gh".
    iSpecialize ("Close" $! (uniq_cell x d g γ)
      (λ π, (prfn_den (inr rs) π, (wπ π).2))).
    iMod (fupd_mask_mono with "(Close [] [Gh' Pl] [])") as (idx') "(Tok & #Bor' & G)";
      [solve_ndisj| | | |].
    { iApply uniq_pc_upd; [done|]. iApply proph_obs_true=> π /=.
      rewrite Hden sem_pmeta_vπ Hpm' Hb. split; [done|apply Hpb]. }
    { iNext. iLeft. rewrite cpd_body_cell. iExists (lty_pat lt), (inr rs), (λ _, T x'' fbs).
      iFrame "Gh'". iSplit; [by rewrite /pat_ok Hp|].
      iSplit; [iPureIntro; intros π; by rewrite /= HT Hb|]. iSplit; [done|].
      iSplit; [iPureIntro; eapply prfn_bok_const; [done|intros π; apply Hbp]|].
      rewrite -Hpm'.
      iApply (cpd_contents_payload with "Pl"); [exact HT|exact Hden|]. iIntros (??) "[Gho Pt]".
      iApply Hconv; [done|]. iFrame. }
    { iIntros "!>" (c2 w2) "Q". iModIntro. iNext.
      iDestruct "Q" as "[Q|[_ $]]". by iApply cpd_body_leaf. }
    iMod (proph_idx_bor_gen_reserve E κ _ _ idx' [] 1%Qp with "LFT PROPH UNIQ Gk G [] Tok Bor'")
      as "(Tok & _ & $)"; [solve_ndisj|done|].
    rewrite (utok_nil _ _ _ Hp) right_id.
    iModIntro. iSplitR; [done|]. iExists x, κp, γ, γf, idx', []. iFrame "∗#".
    iSplit; [done|]. iSplit; [iPureIntro; by split_and!|].
    iApply (prfn_mobs_vπ_b _ x'' Hden). by rewrite Hpm Hpm'.
  Qed.

  (** As [cpd_fold_uniq] (its general form), for a conversion of the node into the payload of some value in [Q]
      (e.g. a union at the chunks of its bytes). *)
  Lemma cpd_fold_uniq_gen {𝔄} (lt: lty 𝔄) κ ξi (Q: ~~𝔄 → Prop) (r: prfn 𝔄) d g tid l E G :
    lty_is_cpd lt →
    (∀ x₀ bπ d g, cpd_meta (lty_fold lt) r x₀ l →
       ltype_obown true false true false lt 0 (lty_pat lt) r bπ d g tid l ⊢ |={lazyE}=> ∃ x fbs,
       ⌜Q x ∧ syn_pmeta x = prfn_pmeta r⌝ ∗
       ty_gho_own (lty_fold lt) x d g tid ∗ vbytes_frz (lty_fold lt) l x fbs) →
    Timeless G → lazyE ⊆ E →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[κ]) -∗
    (G &&{↑NllftG}&&> @[ty_lft (lty_fold lt)]) -∗ G -∗ £1 -∗
    ltype_own (Uniq κ ξi) lt r d g tid l ={E}=∗ ∃ x, ⌜Q x⌝ ∗
    ltype_own (Uniq κ ξi) (OfTy (lty_fold lt)) (inl (PlaceIn x)) d g tid l ∗ G.
  Proof.
    iIntros (Hc Hconv ? HE) "#LFT #PROPH #UNIQ #Gk #Gty G £ H".
    have ?: ↑Nllft ∪ ↑prophN ⊆ E. { etrans; [|done]. rewrite /lazyE. set_solver. }
    rewrite /ltype_own (ltype_own_uniq_cpd lt) //=.
    iDestruct "H" as "[H _]".
    iDestruct "H" as (_ x₀ κp γ γf idx ζl) "(#Incl & _ & %Hm & _ & Tok & [%tπ0 [Gh %Hdep0]] & Tf & ⧗ & #Bor)".
    iMod (cpd_rtok_unreserve with "LFT PROPH UNIQ Gk G Tok Bor") as "[Tok G]";
      [solve_ndisj|].
    set ty := lty_fold lt.
    have ?: Inhabited (~~𝔄) := populate x₀.
    iMod (fractional.frac_split_guard_in_half NllftG G G with "G []")
      as (γh) "[H1 [H2 [#Ghh #Back]]]"; [solve_ndisj|iApply guards_refl|].
    iDestruct (guards_transitive with "Ghh Gk") as "#Gh2".
    iDestruct (guards_transitive with "Ghh Gty") as "#Hty".
    iMod (proph_idx_bor_gen_acc_rebody_guarded E κ (uniq_prvar x₀ ξi) (uniq_cell x₀ d g γ) idx
      _ (uniq_gbody κp ty (syn_pmeta x₀) tid l)
      with "LFT UNIQ Gh2 Tok Bor H1") as (wπ) "[Body Close]"; [solve_ndisj|].
    iDestruct (bi.later_or with "Body") as "[Body|[>Tf' _]]"; last first.
    { iDestruct (cpd_tok_excl with "Tf Tf'") as "[]". }
    rewrite cpd_body_cell.
    iMod (bi.later_exist_except_0 with "Body") as (p) "Body".
    iMod (bi.later_exist_except_0 with "Body") as (r1) "Body".
    iMod (bi.later_exist_except_0 with "Body") as (t1) "(_ & _ & _ & _ & >Gh' & C)".
    iDestruct (ghost_var_agree with "Gh Gh'") as %(<- & <- & <-)%lstate_t_inj.
    iMod (lc_fupd_elim_later with "£ C") as "C".
    iDestruct (cpd_contents_guarded with "C") as "C".
    iMod (guarded_upd_run with "Hty H2 C") as "(H2 & #⧖ & (%t1' & _ & N))"; [done|].
    iDestruct (Hconv x₀ with "N") as "N"; [done|].
    iMod (fupd_mask_mono with "N") as (x fbs [HQ Hxpm]) "[Gho Pt]"; [done|].
    iDestruct (vbytes_frz_pbrel with "Pt") as %Hpb.
    have Hpm : syn_pmeta x = syn_pmeta x₀ by rewrite Hxpm (proj1 Hm).
    iMod (ghost_var_update_halves (lstate_triv x) with "Gh Gh'") as "[Gh Gh']".
    iSpecialize ("Close" $! (uniq_cell x d g γ) (uniq_cellπ x fbs d g γ)).
    iMod (fupd_mask_mono with "(Close [] [Gh' Gho Pt] [Tf])") as (idx') "(Tok & #Bor' & H1)";
      [solve_ndisj|by iApply uniq_pc_upd_cellπ| | |].
    { rewrite -Hpm. iApply (uniq_gbody_triv_close _ _ _ _ _ _ fbs with "Gh'"); [by intros|by intros|]. iNext.
      iFrame "Pt". iApply guarded_upd_intro. by iFrame. }
    { iIntros "!>" (c2 w2) "P". iModIntro. iNext. iRight. iFrame. }
    iMod (fupd_mask_mono with "(Back H1 H2)") as "$"; [solve_ndisj|].
    iModIntro. iExists x. iSplit; [done|]. iExists x, idx'. iSplit; [done|].
    iSplit; [iPureIntro; split; [done|]; rewrite Hxpm; by destruct Hm as (-> & ? & _)|].
    iApply (uniq_body_from_parts with "Incl [Gh Tok] ⧗ [Bor']").
    - rewrite /uniq_tokγ (uniq_bor_tok_retarget _ x₀). iFrame.
    - by rewrite /uniq_persγ Hpm (uniq_idx_bor_gen_retarget _ _ x₀).
  Qed.
  (** Unfolding a unique borrow of [lty_fold lt] into the compound place [lt] (with
      no blocked leaves), given a conversion of the payload into the node of [lt]; as
      [struct_ofty_unfold_uniq]. *)
  Lemma cpd_unfold_uniq {𝔄} (lt: lty 𝔄) κ ξi x (r: prfn 𝔄) d g tid l E G :
    lty_is_cpd lt → lty_ufeq lt → pat_blk_lfts (lty_pat lt) = [] →
    (∃ rs, r = inr rs) → prfn_rsv r [] → (∀ t π, prfn_bpins_t r t π) →
    (∀ π, prfn_den r π = vπ x π) →
    prfn_pmeta r = syn_pmeta x → pm_valid (syn_pmeta x) →
    (∀ d g fbs, ty_gho_own (lty_fold lt) x d g tid ∗ vbytes_frz (lty_fold lt) l x fbs ⊢
       |={lazyE}=> ∃ tπ', ⌜bt_agree (λ _, bt_leaf fbs) tπ'⌝ ∗
         ltype_obown true false true false lt 0 (lty_pat lt) r tπ' d g tid l) →
    Timeless G → ↑Nllft ∪ ↑prophN ⊆ E →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[κ]) -∗ G -∗
    ltype_own (Uniq κ ξi) (OfTy (lty_fold lt)) (inl (PlaceIn x)) d g tid l ={E}=∗
    ltype_own (Uniq κ ξi) lt r d g tid l ∗ G.
  Proof.
    intros Hc Hu Hp Hrs Hr Hbp Hden Hpm Hpv Hconv.
    apply (cpd_unfold_uniq_gen lt κ ξi x (λ x' _, x = x') (λ _ fbs, bt_leaf fbs));
      [done|done|done|done|done|done|done|done| |
       by iIntros (???) "P"; iExists x; iFrame| ].
    - intros ?? <-. split_and!; [|done|done]. intros π. apply Hden.
    - intros ???? <-. apply Hconv.
  Qed.

  (** Folding back, given a conversion of the node into the payload; as
      [struct_ofty_fold_uniq]. The contents are forced (with a guard for the lifetime of the
      folded type and a later credit). *)
  Lemma cpd_fold_uniq {𝔄} (lt: lty 𝔄) κ ξi x (r: prfn 𝔄) d g tid l E G :
    lty_is_cpd lt → syn_pmeta x = prfn_pmeta r →
    (∀ x₀ bπ d g, cpd_meta (lty_fold lt) r x₀ l →
       ltype_obown true false true false lt 0 (lty_pat lt) r bπ d g tid l ⊢ |={lazyE}=> ∃ fbs,
       ty_gho_own (lty_fold lt) x d g tid ∗ vbytes_frz (lty_fold lt) l x fbs) →
    Timeless G → lazyE ⊆ E →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[κ]) -∗
    (G &&{↑NllftG}&&> @[ty_lft (lty_fold lt)]) -∗ G -∗ £1 -∗
    ltype_own (Uniq κ ξi) lt r d g tid l ={E}=∗
    ltype_own (Uniq κ ξi) (OfTy (lty_fold lt)) (inl (PlaceIn x)) d g tid l ∗ G.
  Proof.
    iIntros (Hc Hxpm Hconv ??) "LFT PROPH UNIQ Gk Gty G £ H".
    iMod (cpd_fold_uniq_gen lt κ ξi (eq x) with "LFT PROPH UNIQ Gk Gty G £ H") as (? <-) "$";
      [done| |done|done].
    iIntros (x₀ bπ d' g' Hm) "N". iMod (Hconv with "N") as (fbs) "N"; [done|]. iModIntro.
    iExists x, fbs. by iFrame.
  Qed.
End cpd.

(** Solving the observation of [prfn_sem_sized] & co. by [done] (the spec pattern ["[//]"]) in
    the easy cases. *)
Ltac solve_prfn_sem :=
  first [ iApply prfn_sem_refl
        | iApply prfn_sem_sized; first [done | apply sized]
        | iApply prfn_sem_in; first [done | solve_pmeta] ].
Global Hint Extern 0 (environments.envs_entails _
  (proph_obs (λ π, sem_pmeta _ = sem_pmeta _))) => solve_prfn_sem : core.
