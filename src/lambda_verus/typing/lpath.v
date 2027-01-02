(** * Paths and place contexts

  Access to a subplace of a (nested) place type, in the style of the place
  contexts of RefinedRust (paper §5.3; [typed_place] in [rust_typing/programs.v]
  of the RefinedRust development). The subplaces are fields of (nested) structs,
  pointees of owned pointers, payloads of sums and fields of unions.

  - A _place context_ [K : pctx 𝔅 𝔄] is a place type of [𝔄] with a hole of
    type [𝔅]. It is given from the root: [PField L lb K la] is a struct of layout [L]
    whose field [length lb] is the context [K], the fields before it having the place
    types [lb] and those after it [la];
    [POwn n K] is an owned pointer whose pointee is the context [K]; [PSum EL tyl i w K] is
    an enum of layout [EL] at variant [i] whose payload is the context [K] (at
    [enum_offset EL 𝔄l i];
    [w] is a default payload value, only used by [pctx_get] for values of other
    variants, which are not owned: see [pctx_in]); [PUniq κ K] is a unique borrow at [κ]
    whose referent is the context [K] (a nested place, [UniqLty]); [PShr κ K] is a shared
    reference at [κ] whose referent is the context [K] (a read-only view, [ShrLty]: the
    plugged place is a leaf, nothing below it is owned, see [place_pshr.v]); [PResUniq κ K]
    is a resolved unique borrow at [κ] whose referent is the context [K] (a read-only view,
    [ResUniqLty], see [place_res.v]; only in the owned part of a place);
    [PUnionF UL tyl os i w K] is an unfolded union whose field [i] is the context [K], the
    other fields being the places [os] (the valid ones) or [None] ([UnionLty]).
    [pctx_plug K lt] plugs a place type into the hole.
  - The hole has a value ([pctx_get], [pctx_set] on values of the root), a
    _path_ from the root ([pctx_path], a list of field selectors, innermost
    first) and a
    location ([pctx_thin_ptr]), which depends on the size of the hole and (below an owned
    pointer) on the value of the root.
  - The refinement of a place is computed from the current value of the root and
    a _blocking map_ [ζm] from the paths of blocked leaves to the prophecy ids of
    their reborrows ([lty_rfn]); a blocked leaf is refined by the final value of
    its reborrow ([PlaceGhost]). The blocking map is stored in the value of a place
    element ([typing/vplace.v]). The refinement of a plugged place is the plugged
    refinement ([lty_rfn_plug], [pctx_rfn]); adding an entry for the path of the
    hole does not change the refinements of the rest ([pctx_rfn_blk_cons]).
  - In [Owned] mode, the ownership of a plugged place splits into the ownership
    of the hole and of the rest; the rest does not depend on
    the hole. Below [k] owned pointers, the hole is owned with [k] more laters
    ([pctx_mode]) at a depth decreased by [k] ([pctx_depth]). This needs the hole to be
    below no pointer step but owned pointers ([PctxOwnedPath]): below [PUniq] the hole
    is inside the borrow, which has to be opened ([pctx_acc] in [pctx_acc.v]); below
    [PShr] it is not owned ([PctxNoShr], needed by [pctx_acc] and [pctx_rfn_set]). The
    slice steps and the struct tails on the path must be well-formed ([PctxSwf]; it follows
    from the well-formedness [lty_wf] of the place, [typing/lty_wf.v]). *)

From stdpp Require Import finite.
From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export type ltype place_expr.
From lrust.typing Require Import uniq_util uniq_bor own bytes_layout freeable_util sum struct pbrel_nodes.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅 ℭ: syn_type.

(** The case [u = true] of a field step, excluded by a hypothesis (e.g. [pctx_no_sum]). *)
Ltac destr_tail := match goal with u: bool |- _ =>
  destruct u; [simpl in *; try contradiction; try (intros; contradiction)|simpl] end.

(** * Paths and blocking maps *)

(** A path from the root of a place: field selectors ([false] for field 0, [true]
    for field 1), innermost first. *)
Notation lpath := (list bool).

(** The value of a blocking map, as stored in a place element. *)
Notation blk_mapₛ := (listₛ (listₛ boolₛ * positiveₛ))%ST.
Notation blk_map := (list (list bool * positive)).

Fixpoint blk_lookup (ζm: blk_map) (q: lpath) : positive :=
  match ζm with
  | [] => 1%positive
  | (q', ζi) :: ζm' => if decide (q = q') then ζi else blk_lookup ζm' q
  end.

(** The entry of a blocking map at a path, if there is one. *)
Fixpoint blk_lookup_opt (ζm: blk_map) (q: lpath) : option positive :=
  match ζm with
  | [] => None
  | (q', ζi) :: ζm' => if decide (q = q') then Some ζi else blk_lookup_opt ζm' q
  end.

Lemma blk_lookup_opt_Some ζm q ζi : blk_lookup_opt ζm q = Some ζi → blk_lookup ζm q = ζi.
Proof.
  induction ζm as [|[q' ζi'] ζm IH]; [done|]. simpl. case_decide; [by intros [= ->]|apply IH].
Qed.

Lemma blk_lookup_opt_eq ζm ζm' q :
  blk_lookup_opt ζm q = blk_lookup_opt ζm' q → blk_lookup ζm q = blk_lookup ζm' q.
Proof.
  intros Heq. destruct (blk_lookup_opt ζm q) as [ζi|] eqn:E.
  - rewrite (blk_lookup_opt_Some _ _ _ E). symmetry. by apply blk_lookup_opt_Some.
  - have H : ∀ ζm, blk_lookup_opt ζm q = None → blk_lookup ζm q = 1%positive.
    { clear. induction ζm as [|[q' ζi'] ζm IH]; [done|]. simpl. by case_decide. }
    rewrite !H //.
Qed.

(** The syntactic types whose values do not depend on prophecies ([syn_pindep_indep]): the
    scalars, and the structs of such fields. *)
Fixpoint syn_pindep (𝔄: syn_type) : bool :=
  match 𝔄 with
  | intₛ _ | boolₛ | unitₛ | positiveₛ | thin_ptrₛ | fbytesₛ | rptrₛ _ | vtable_ptrₛ => true
  | gstructₛ _ _ 𝔄l => forallb syn_pindep 𝔄l
  | _ => false
  end.

(** The refinement of a blocked leaf of current value [x] at the path [q]: the prophecy of
    the entry of the blocking map at [q]. Without an entry (a blocked leaf from which nothing was
    lent), a leaf whose values do not depend on prophecies ([syn_pindep]) is refined by its
    current value; the other leaves always have an entry (a blocked leaf from which nothing was
    lent gets a fresh prophecy variable resolved to its current value), and without one they are
    refined by the prophecy of [blk_lookup]. *)
Definition blk_rfn {𝔄} (x: ~~𝔄) (ζm: blk_map) (q: lpath) : place_rfn 𝔄 :=
  match blk_lookup_opt ζm q with
  | Some ζi => PlaceGhost x ζi
  | None => if syn_pindep 𝔄 then PlaceIn x else PlaceGhost x (blk_lookup ζm q)
  end.

(** The selector of field [j] of a struct: [false :: replicate j true]. The selectors of the
    fields are suffix-free (no one is a suffix of another), so the paths below different fields
    differ ([fcode_suffix_ne]). Field [0] has the selector of the pointee of a pointer
    ([[false]]). *)
Definition fcode (j: nat) : lpath := false :: replicate j true.

Lemma fcode_suffix_ne (r s q: lpath) i j :
  i ≠ j → r ++ fcode i ++ q ≠ s ++ fcode j ++ q.
Proof.
  intros Hij Heq. rewrite !app_assoc in Heq. apply app_inv_tail in Heq.
  apply (f_equal reverse) in Heq. rewrite !reverse_app /fcode !reverse_cons
    !reverse_replicate in Heq.
  have Hlook : ∀ (a b: nat) (t: lpath), a < b →
    ((replicate a true ++ [false]) ++ t) !! a = Some false ∧
    ((replicate b true ++ [false]) ++ t) !! a = Some true.
  { intros a b t Hab. rewrite -!app_assoc. split.
    - rewrite lookup_app_r length_replicate // Nat.sub_diag //.
    - rewrite lookup_app_l ?length_replicate // lookup_replicate_2 //. }
  destruct (Nat.lt_total i j) as [Hlt|[?|Hlt]]; [|done|].
  - destruct (Hlook i j (reverse r) Hlt) as [H1 _]. destruct (Hlook i j (reverse s) Hlt) as [_ H2].
    rewrite Heq in H1. congruence.
  - destruct (Hlook j i (reverse s) Hlt) as [H1 _]. destruct (Hlook j i (reverse r) Hlt) as [_ H2].
    rewrite -Heq in H1. congruence.
Qed.

(** The paths of the position [rc] in the elements of a slice place at the path [q]
    ([rc ++ fcode j ++ q] for the element [j], [design_docs/slice-unfold-design.md], §3.1.2),
    except in the element [k] if [ko = Some k]. *)
Definition col_path (rc q: lpath) (ko: option nat) (p: lpath) : Prop :=
  ∃ j, ko ≠ Some j ∧ p = rc ++ fcode j ++ q.

Lemma col_path_alt rc q ko p :
  col_path rc q ko p ↔
    length rc + length q < length p ∧ ko ≠ Some (length p - length rc - length q - 1) ∧
    p = rc ++ fcode (length p - length rc - length q - 1) ++ q.
Proof.
  split.
  - intros (j & Hj & ->). rewrite !length_app /fcode /= length_replicate.
    have -> : length rc + (S (j + length q)) - length rc - length q - 1 = j by lia. split; [lia|done].
  - intros (_ & Hk & Hp). by eexists.
Qed.

Global Instance col_path_dec rc q ko p : Decision (col_path rc q ko p).
Proof.
  destruct (decide (length rc + length q < length p ∧ ko ≠ Some (length p - length rc - length q - 1) ∧
    p = rc ++ fcode (length p - length rc - length q - 1) ++ q)) as [H|H];
    [left; by apply col_path_alt|right; by rewrite col_path_alt].
Defined.

(** The blocking map without its entries at the paths of a column ([col_path]): when the
    position [rc] of the elements of a uniform slice place becomes blocked, the elements from
    which nothing was lent have no entry there (an entry of an earlier borrow, which has
    ended, is removed). *)
Definition blk_col_filter (rc q: lpath) (ko: option nat) (ζm: blk_map) : blk_map :=
  filter (λ e, ¬ col_path rc q ko e.1) ζm.

Lemma blk_lookup_opt_col_filter rc q ko ζm p :
  blk_lookup_opt (blk_col_filter rc q ko ζm) p =
    if decide (col_path rc q ko p) then None else blk_lookup_opt ζm p.
Proof.
  rewrite /blk_col_filter. induction ζm as [|[p' ζi] ζm IH]; [by case_decide|].
  rewrite filter_cons. destruct (decide (¬ col_path rc q ko (p', ζi).1)) as [Hp'|Hp']; simpl in Hp'.
  - cbn [blk_lookup_opt]. rewrite IH. destruct (decide (p = p')) as [->|Hne].
    + by rewrite (decide_False (P:=col_path rc q ko p')).
    + done.
  - rewrite IH. apply dec_stable in Hp'. destruct (decide (col_path rc q ko p)) as [|Hn]; [done|].
    cbn [blk_lookup_opt]. rewrite decide_False; [done|]. by intros ->.
Qed.

Lemma blk_lookup_opt_col_filter_out rc q ko ζm p :
  col_path rc q ko p → blk_lookup_opt (blk_col_filter rc q ko ζm) p = None.
Proof. intros H. rewrite blk_lookup_opt_col_filter. by case_decide. Qed.

Lemma blk_lookup_opt_col_filter_in rc q ko ζm p :
  ¬ col_path rc q ko p → blk_lookup_opt (blk_col_filter rc q ko ζm) p = blk_lookup_opt ζm p.
Proof. intros H. rewrite blk_lookup_opt_col_filter. by case_decide. Qed.

(** * Refinements of places *)

Section lty_rfn.
  Context `{!typeG Σ}.

  (** A refinement with a constant denotation. *)
  Definition prfn_dummy {𝔄} (x: ~~𝔄) : prfn 𝔄 :=
    inl (PlaceProph x (λ _, vπ x inhabitant) (λ _, [])).

  Lemma prfn_dummy_dep {𝔄} (x: ~~𝔄) ζl : prfn_den (prfn_dummy x) ./ ζl.
  Proof. rewrite prfn_den_inl. by intros ???. Qed.

  (** The reservation of the refinement of an unfolded union is that of its valid entries. *)
  Lemma prfn_rsv_union_all {UL 𝔄l} rc (rs: plist (λ 𝔅, option (prfn 𝔅)) 𝔄l) ζl :
    prfn_rsv (𝔄:=unionₛ UL 𝔄l) (inr (rc, rs)) ζl ↔ ∀ j r, rs -!! j = Some r → prfn_rsv r ζl.
  Proof.
    cbn [prfn_rsv]. simpl. clear UL. induction 𝔄l as [|X Xl IH];
      [split; [intros _ j; inv_fin j|done]|].
    destruct rs as [o rs]. simpl. rewrite IH. split.
    - intros [Ho Hrs] j. inv_fin j; [simpl; by intros r ->|]. intros j. apply Hrs.
    - intros H. split; [destruct o as [r|]; [by apply (H Fin.F1)|done]|].
      intros j. apply (H (FS j)).
  Qed.

  Lemma popt_fold_offset_ext {A B} {F: A → Type} (f g: ∀ X, nat → F X → B → B) {Xl: list A} offsets
      (xl: plist (λ X, option (F X)) Xl) b :
    (∀ j a, xl -!! j = Some a → ∀ o b', f _ o a b' = g _ o a b') →
    popt_fold_offset f offsets xl b = popt_fold_offset g offsets xl b.
  Proof.
    revert offsets. induction Xl as [|X Xl IH]; intros offsets Hfg; [done|]. destruct xl as [o xl].
    cbn. rewrite (IH xl); [|intros j a Hj; apply (Hfg (FS j)), Hj].
    destruct o as [a|]; [|done]. by apply (Hfg Fin.F1).
  Qed.

  (** The denotation of the refinement of an unfolded union depends on what its valid entries
      depend on. *)
  Lemma prfn_den_union_dep {UL 𝔄l} rc (rs: plist (λ 𝔅, option (prfn 𝔅)) 𝔄l) ζl :
    (∀ j r, rs -!! j = Some r → prfn_rsv r ζl ∧ prfn_den r ./ ζl) →
    prfn_den (𝔄:=unionₛ UL 𝔄l) (inr (rc, rs)) ./ ζl.
  Proof.
    intros H π π' Hπ. cbn [prfn_den]. rewrite /prfn_uchunks /=. f_equal.
    - apply popt_fold_offset_ext=> j r Hj o b. f_equal.
      apply (prfn_bmask_dep r _ _ (proj1 (H j r Hj)) π π' Hπ).
    - clear rc. induction 𝔄l as [|X Xl IH]; [done|]. destruct rs as [o rs]. cbn. f_equal.
      + destruct o as [r|]; [|done]. by rewrite (proj2 (H Fin.F1 r eq_refl) π π' Hπ).
      + apply IH. intros j r Hj. by apply (H (FS j)).
  Qed.

  Lemma length_arr_rfn {𝔄} k (xs: list (~~𝔄)) r : length (arr_rfn k xs r) = length xs.
  Proof. rewrite /arr_rfn. case_decide; [by rewrite length_arr_split|apply length_fmap]. Qed.
  Lemma arr_rfn_len {𝔄} k (xs: list (~~𝔄)) r : length xs = k → arr_rfn k xs r = arr_split r.
  Proof. intros ?. rewrite /arr_rfn. by case_decide. Qed.
  Lemma take_pad_eq {A} (xs ys: list A) k :
    length xs = k → length ys = k → take (length xs) ys ++ drop k xs = ys.
  Proof. intros Hx Hy. rewrite take_ge ?drop_ge; [by rewrite app_nil_r|lia..]. Qed.
  Lemma parray_set_array_to_list {𝔄} k (w a: ~~(arrayₛ k 𝔄)) : parray_set k w (array_to_list a) = a.
  Proof.
    rewrite array_to_list_parray (parray_set_full _ _ a) ?length_parray_to_list //.
    apply parray_set_to_list.
  Qed.
  Lemma length_take_pad' {A} (xs ys: list A) k :
    length ys = k → length (take (length xs) ys ++ drop k xs) = length xs.
  Proof. intros <-. rewrite length_app length_take length_drop. lia. Qed.

  (** The refinements of the entries [xs] of an unfolded union, from the refinement functions
      [fs] of its children ([None] for an invalid field), the first one being field [j]: the
      field [j] below the path [fcode j ++ q], [None] where the child or the entry is [None]. *)
  Fixpoint urfn_entries {𝔅l} (fs: hlist (λ 𝔅, option (~~𝔅 → blk_map → lpath → prfn 𝔅)) 𝔅l)
      (ζm: blk_map) (q: lpath) (j: nat) :
      plist (λ 𝔅, option (~~𝔅)) 𝔅l → plist (λ 𝔅, option (prfn 𝔅)) 𝔅l :=
    match fs in hlist _ 𝔅l return plist (λ 𝔅, option (~~𝔅)) 𝔅l → plist (λ 𝔅, option (prfn 𝔅)) 𝔅l with
    | +[] => λ _, -[]
    | ofn +:: fs' => λ xs,
        match ofn, phd xs with Some f, Some y => Some (f y ζm (fcode j ++ q)) | _, _ => None end
          -:: urfn_entries fs' ζm q (S j) (ptl xs)
    end.

  Lemma urfn_entries_lookup {𝔅l} (fs: hlist (λ 𝔅, option (~~𝔅 → blk_map → lpath → prfn 𝔅)) 𝔅l)
      ζm q j xs (k: fin (length 𝔅l)) :
    urfn_entries fs ζm q j xs -!! k =
      match fs +!! k, xs -!! k with
      | Some f, Some y => Some (f y ζm (fcode (j + k) ++ q))
      | _, _ => None
      end.
  Proof.
    induction fs as [|𝔅 𝔅l ofn fs IH] in j, xs, k |- *; [inv_fin k|]. destruct xs as [ox xs].
    inv_fin k; simpl.
    - by rewrite Nat.add_0_r.
    - intros k. rewrite IH. by rewrite Nat.add_succ_r.
  Qed.

  (** The refinement of a place [lt] at path [q], with current value [x] and blocking
      map [ζm]. *)
  Fixpoint lty_rfn {𝔄} (lt: lty 𝔄) : ~~𝔄 → blk_map → lpath → prfn 𝔄 :=
    match lt in lty 𝔄 return ~~𝔄 → blk_map → lpath → prfn 𝔄 with
    | OfTy _ => λ x _ _, inl (PlaceIn x)
    (* A blocked leaf: the prophecy of the entry of the blocking map at its path, or its
       current value without an entry ([blk_rfn]). *)
    | UniqBlocked _ _ => λ x ζm q, inl (blk_rfn x ζm q)
    (* A nested unique borrow: the referent location, the refinement of the
       referent (below the path [false :: q]) and the prophecy variable id. *)
    | UniqLty lt _ => λ x ζm q,
        inr (uniq_bor_thin_ptr x, lty_rfn lt (uniq_bor_current x) ζm (false :: q), uniq_bor_ξi x)
    (* A box: its location and bytes, and the refinement of the pointee (below the path
       [false :: q]). *)
    | OwnPtrLty _ lt => λ x ζm q, inr (x.1.1, x.1.2, lty_rfn lt x.2 ζm (false :: q))
    (* A struct: the refinements of the fields (field [j] below the path [fcode j ++ q]). *)
    | GStructLty _ _ lts => λ x ζm q, inr ((fix go {𝔅l} (lts: hlist lty 𝔅l) (j: nat) :
          plist (~~) 𝔅l → plist (λ 𝔅, prfn 𝔅) 𝔅l :=
        match lts in hlist _ 𝔅l return plist (~~) 𝔅l → plist (λ 𝔅, prfn 𝔅) 𝔅l with
        | +[] => λ _, -[]
        | lt +:: lts' => λ x, lty_rfn lt (phd x) ζm (fcode j ++ q) -:: go lts' (S j) (ptl x)
        end) _ lts 0 x)
    (* A shared-blocked place keeps the refinement of its contents. *)
    | ShrBlocked lt _ => lty_rfn lt
    (* A sum at variant [i]: the refinement of the payload (below the path
       [false :: q]) and the padding. (If the value is of another variant, the place is
       not owned, see [sum_node]; the refinement is a constant.) *)
    | SumLty _ _ i lt => λ x ζm q,
        match psum_proj i x with
        | Some y => prfn_sum i (lty_rfn lt y ζm (false :: q))
        | None => prfn_dummy x
        end
    (* An unfolded union: its chunks and the refinements of its valid entries (field [j] below
       the path [fcode j ++ q]), if its valid entries are those of the valid fields (otherwise
       the place is not owned, see [union_cnode]; the refinement is a constant). *)
    | UnionLty _ _ lts => λ x ζm q,
        if decide (upat_p x.2 = hcmap (λ _ ol, bool_decide (is_Some ol)) lts) then
          inr (x.1, urfn_entries
            (hmap (λ _ ol, match ol with Some lt => Some (lty_rfn lt) | None => None end) lts)
            ζm q 0 x.2)
        else prfn_dummy x
    (* A shared reference (whose referent does not change) keeps its value. *)
    | ShrLty _ _ => λ x _ _, inl (PlaceIn x)
    (* A resolved leaf keeps its value; a resolved unique borrow is refined as a nested
       unique borrow. *)
    | OfRes _ => λ x _ _, inl (PlaceIn x)
    | ResUniqLty lt _ => λ x ζm q,
        inr (uniq_bor_thin_ptr x, lty_rfn lt (uniq_bor_current x) ζm (false :: q), uniq_bor_ξi x)
    (* A moved-out leaf keeps its (irrelevant) value. *)
    | Moved _ => λ x _ _, inl (PlaceIn x)
    (* A drop-blocked leaf keeps its value. *)
    | DropBlocked _ _ => λ x _ _, inl (PlaceIn x)
    (* Slice places: the list of the refinements of the elements (element [j] below the path
       [fcode j ++ q], the parts of a split slice below [fcode 0 ++ q] and [fcode 1 ++ q]). The
       elements of [ArrayLty n lt] beyond the [n]-th ones (which it does not own) keep their
       values, so that the refinement has the length of the value. *)
    | SliceLty lt => λ xs ζm q, inr (imap (λ j x, lty_rfn lt x ζm (fcode j ++ q)) xs)
    (* The focused element [px_len px 0] at the place type [lt_x], at the path of the element. *)
    | SliceAtLty lt px lt_x => λ xs ζm q, inr (imap (λ j x, if decide (j = px_len px 0)
        then lty_rfn lt_x x ζm (fcode j ++ q) else lty_rfn lt x ζm (fcode j ++ q)) xs)
    | ArrayLty n lt => λ xs ζm q,
        inr (imap (λ j x, lty_rfn lt x ζm (fcode j ++ q)) (take n xs) ++
          ((λ x, inl (PlaceIn x)) <$> drop n xs))

    | ConcatLty lt1 lt2 px => λ xs ζm q,
        inr (prfn_list (lty_rfn lt1 (take (px_len px (length xs)) xs) ζm (fcode 0 ++ q)) ++
          prfn_list (lty_rfn lt2 (drop (px_len px (length xs)) xs) ζm (fcode 1 ++ q)))
    (* An array viewed as a slice: the refinements of its elements, as the fields of the
       array. *)
    | AsSliceLty n _ lt => λ xs ζm q,
        inr (parray_set n (pmap (G:=λ 𝔅, prfn 𝔅) (λ _ x, inl (PlaceIn x)) xs)
          (prfn_list (lty_rfn lt (array_to_list xs) ζm (fcode 0 ++ q))))
    (* A part seen as an array: the element refinements of the array refinement
       ([arr_split]); the elements beyond the [k]-th ones keep their values, as for
       [ArrayLty]. *)
    | AsArrayLty k _ w lt => λ xs ζm q,
        inr (arr_rfn k xs (lty_rfn lt (parray_set k w xs) ζm (fcode 0 ++ q)))
    (* An opened node is transparent (same value, same path). *)
    | OpenedLty lt _ _ _ => lty_rfn lt
    (* An enum at any variant: as a sum at the variant [j] of the value (the payloads of all
       variants are below the path [false :: q]). *)
    | SumAnyLty _ lts => λ x ζm q, let 'xinj j y := to_xsum x in
        prfn_sum j ((hmap (λ _ lt, lty_rfn lt) lts +!! j) y ζm (false :: q))
    (* A maybe-moved leaf keeps its value (the value it had when moved out, if moved out). *)
    | MaybeMoved _ _ => λ x _ _, inl (PlaceIn x)
    end.


  (** The refinements of the fields [lts] (the first one being field [j]). *)
  Definition fields_rfn (ζm: blk_map) (q: lpath) :
      ∀ {𝔅l}, hlist lty 𝔅l → nat → plist (~~) 𝔅l → plist (λ 𝔅, prfn 𝔅) 𝔅l :=
    fix go {𝔅l} (lts: hlist lty 𝔅l) (j: nat) :
        plist (~~) 𝔅l → plist (λ 𝔅, prfn 𝔅) 𝔅l :=
      match lts in hlist _ 𝔅l return plist (~~) 𝔅l → plist (λ 𝔅, prfn 𝔅) 𝔅l with
      | +[] => λ _, -[]
      | lt +:: lts' => λ x, lty_rfn lt (phd x) ζm (fcode j ++ q) -:: go lts' (S j) (ptl x)
      end.

  Lemma fields_rfn_cons {𝔄 𝔄l} (lt: lty 𝔄) (lts: hlist lty 𝔄l) ζm q j x :
    fields_rfn ζm q (lt +:: lts) j x =
      lty_rfn lt (phd x) ζm (fcode j ++ q) -:: fields_rfn ζm q lts (S j) (ptl x).
  Proof. done. Qed.

  Lemma lty_rfn_struct {𝔄l} L u (lts: hlist lty 𝔄l) x ζm q :
    lty_rfn (GStructLty L u lts) x ζm q = inr (fields_rfn ζm q lts 0 x).
  Proof. done. Qed.

  Lemma fields_rfn_ofty {𝔄l} (tyl: typel 𝔄l) ζm q j y :
    fields_rfn ζm q (hmap (λ _ ty, OfTy ty) tyl) j y =
      pmap (G:=λ 𝔅, prfn 𝔅) (λ _ x, inl (PlaceIn x)) y.
  Proof.
    induction tyl as [|𝔄 𝔄l ty tyl IH] in j, y |- *; [by destruct y|].
    destruct y as [x y]. by rewrite /= IH.
  Qed.

  Lemma lty_rfn_struct_ofty {𝔄l} Lay (tyl: typel 𝔄l) y ζm q :
    lty_rfn (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl)) y ζm q = prfn_fields_in Lay y.
  Proof. by rewrite lty_rfn_struct fields_rfn_ofty. Qed.

  (** The refinement of a slice place of folded elements: the values of its elements. *)
  Lemma imap_place_in {𝔄} (xs: list (~~𝔄)) :
    imap (λ _ x, inl (PlaceIn x) : prfn 𝔄) xs = (λ x, inl (PlaceIn x)) <$> xs.
  Proof. apply (imap_const (λ x, inl (PlaceIn x) : prfn 𝔄)). Qed.

  Lemma lty_rfn_slice_ofty {𝔄} (ty: type 𝔄) xs ζm q :
    lty_rfn (SliceLty (OfTy ty)) xs ζm q = inr ((λ x, inl (PlaceIn x)) <$> xs).
  Proof. by rewrite /= imap_place_in. Qed.

  Lemma fields_rfn_app {𝔄lb 𝔄la} (lb: hlist lty 𝔄lb) (la: hlist lty 𝔄la) ζm q j x :
    fields_rfn ζm q (lb h++ la) j x =
      papp (fields_rfn ζm q lb j (psepl x)) (fields_rfn ζm q la (j + length 𝔄lb) (psepr x)).
  Proof.
    induction lb as [|𝔄 𝔄lb lt lb IH] in j, x |- *; simpl; [by rewrite Nat.add_0_r|].
    destruct x as [x0 x]. simpl. by rewrite IH Nat.add_succ_r.
  Qed.

  Lemma lty_rfn_sum {EL 𝔄l} (tyl: typel 𝔄l) i (lt: lty (𝔄l !!ₗ i)) x ζm q :
    lty_rfn (SumLty EL tyl i lt) x ζm q =
      match psum_proj i x with
      | Some y => prfn_sum i (lty_rfn lt y ζm (false :: q))
      | None => prfn_dummy x
      end.
  Proof. done. Qed.

  (** The refinements of the entries of an unfolded union with children [lts]. *)
  Definition uentries_rfn {𝔅l} (lts: hlist (λ 𝔅, option (lty 𝔅)) 𝔅l) (ζm: blk_map) (q: lpath)
      (xs: plist (λ 𝔅, option (~~𝔅)) 𝔅l) : plist (λ 𝔅, option (prfn 𝔅)) 𝔅l :=
    urfn_entries (hmap (λ _ ol, match ol with Some lt => Some (lty_rfn lt) | None => None end) lts)
      ζm q 0 xs.

  Lemma uentries_rfn_lookup {𝔅l} (lts: hlist (λ 𝔅, option (lty 𝔅)) 𝔅l) ζm q xs k :
    uentries_rfn lts ζm q xs -!! k =
      match lts +!! k, xs -!! k with
      | Some lt, Some y => Some (lty_rfn lt y ζm (fcode k ++ q))
      | _, _ => None
      end.
  Proof.
    rewrite /uentries_rfn urfn_entries_lookup hmap_hlookup.
    by destruct (lts +!! k), (xs -!! k).
  Qed.

  Lemma lty_rfn_union {UL 𝔄l} (tyl: typel 𝔄l) (lts: hlist (λ 𝔅, option (lty 𝔅)) 𝔄l) x ζm q :
    lty_rfn (UnionLty UL tyl lts) x ζm q =
      if decide (upat_p x.2 = hcmap (λ _ ol, bool_decide (is_Some ol)) lts) then
        inr (x.1, uentries_rfn lts ζm q x.2)
      else prfn_dummy x.
  Proof. done. Qed.

  (** The refinement of a blocked leaf with an entry in the blocking map at its path: the
      prophecy of the entry. *)
  Lemma lty_rfn_ublk_entry {𝔄} (ty: type 𝔄) α x ζm q ζi :
    blk_lookup_opt ζm q = Some ζi → lty_rfn (UniqBlocked ty α) x ζm q = inl (PlaceGhost x ζi).
  Proof. intros H. by rewrite /= /blk_rfn H. Qed.

  Lemma blk_rfn_entry {𝔄} (x: ~~𝔄) ζm q ζi :
    blk_lookup_opt ζm q = Some ζi → blk_rfn x ζm q = PlaceGhost x ζi.
  Proof. intros H. by rewrite /blk_rfn H. Qed.

  (** A blocked leaf of a prophecy-independent type with no entry in the blocking map at its
      path keeps its current value. *)
  Lemma lty_rfn_ublk_none {𝔄} (ty: type 𝔄) α x ζm q :
    syn_pindep 𝔄 = true → blk_lookup_opt ζm q = None →
    lty_rfn (UniqBlocked ty α) x ζm q = inl (PlaceIn x).
  Proof. intros Hp H. by rewrite /= /blk_rfn H Hp. Qed.

  (** The witness of the refinement of a blocked leaf is its current value. *)
  Lemma blk_rfn_wit {𝔄} (x: ~~𝔄) ζm q : place_rfn_wit (blk_rfn x ζm q) = x.
  Proof. rewrite /blk_rfn. destruct (blk_lookup_opt ζm q); [done|]. by destruct (syn_pindep 𝔄). Qed.

  (** The refinement of a blocked leaf is its current value or the prophecy of its lookup. *)
  Lemma blk_rfn_cases {𝔄} (x: ~~𝔄) ζm q :
    blk_rfn x ζm q = PlaceIn x ∨ blk_rfn x ζm q = PlaceGhost x (blk_lookup ζm q).
  Proof.
    rewrite /blk_rfn. destruct (blk_lookup_opt ζm q) eqn:H.
    - right. by rewrite (blk_lookup_opt_Some _ _ _ H).
    - destruct (syn_pindep 𝔄); [by left|by right].
  Qed.

  Lemma prfn_pmeta_ublk {𝔄} (ty: type 𝔄) α x ζm q :
    prfn_pmeta (lty_rfn (UniqBlocked ty α) x ζm q) = syn_pmeta x.
  Proof. by rewrite /= prfn_pmeta_inl blk_rfn_wit. Qed.

  (** The entry consed by a borrow at the path [q]. *)
  Lemma blk_lookup_opt_cons_eq (ζm: blk_map) q ζi : blk_lookup_opt ((q, ζi) :: ζm) q = Some ζi.
  Proof. by rewrite /= decide_True. Qed.

  (** The refinement only depends on the entries of the blocking map below [q]. *)
  Lemma lty_rfn_blk_irrel {𝔄} (lt: lty 𝔄) x ζm ζm' q :
    (∀ r, blk_lookup_opt ζm (r ++ q) = blk_lookup_opt ζm' (r ++ q)) →
    lty_rfn lt x ζm q = lty_rfn lt x ζm' q.
  Proof.
    have Hsh : ∀ (s q: lpath), (∀ r, blk_lookup_opt ζm (r ++ q) = blk_lookup_opt ζm' (r ++ q)) →
      ∀ r, blk_lookup_opt ζm (r ++ s ++ q) = blk_lookup_opt ζm' (r ++ s ++ q).
    { intros s0 q0 Heq r. rewrite app_assoc. apply Heq. }
    revert x q. induction 𝔄, lt as [| |𝔄 lt κ IH|𝔄 n lt IH|𝔄l L u lts IH|𝔄 ltc α IHc|𝔄l EL tyl i lt IH| | |𝔄 lt κ IH| |𝔄 lte IHe|𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2|𝔄 n Hn ty lt IH|𝔄l UL tyl lts IH|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX]
      using lty_ind'; intros x q Heq; simpl; [done| | | | |by apply IHc| |done|done| |done| | | | | |first [done|by apply IHo|by rewrite IHo|idtac]|done| | |done| ].
    - have H0 := Heq []. simpl in H0. by rewrite /blk_rfn H0 (blk_lookup_opt_eq _ _ _ H0).
    - by rewrite (IH _ (false :: q)); [|apply (Hsh [false])].
    - by rewrite (IH _ (false :: q)); [|apply (Hsh [false])].
    - f_equal. change (plist (~~) 𝔄l) in x. clear L. generalize 0%nat. induction IH as [|𝔅 𝔅l lt lts Hlt _ IH'] in x |- *;
        intros j; [done|]. simpl. rewrite IH' (Hlt _ (fcode j ++ q)); [done|].
      by apply (Hsh (fcode j)).
    - destruct (psum_proj i x); [|done].
      by rewrite (IH _ (false :: q)); [|apply (Hsh [false])].
    - by rewrite (IH _ (false :: q)); [|apply (Hsh [false])].
    - f_equal. apply imap_ext=> j y _. apply IHe. by apply (Hsh (fcode j)).
    - f_equal. f_equal. apply imap_ext=> j y _. apply IH. by apply (Hsh (fcode j)).

    - rewrite (IH1 _ (fcode 0 ++ q)); [|by apply (Hsh (fcode 0))].
      by rewrite (IH2 _ (fcode 1 ++ q)); [|apply (Hsh (fcode 1))].
    - by rewrite (IH _ (fcode 0 ++ q)); [|apply (Hsh (fcode 0))].
    - case_decide; [|done]. do 2 f_equal. apply plist_eq_lookup=> k.
      rewrite !urfn_entries_lookup !hmap_hlookup.
      have Hk := HForall_hlookup _ _ k IH. destruct (lts +!! k) as [lt|]; [|done].
      cbn beta iota. case_match; [|done]. f_equal. apply (Hk lt eq_refl). by apply (Hsh (fcode (0 + k))).
    - by rewrite (IHa _ (fcode 0 ++ q)); [|apply (Hsh (fcode 0))].
    - destruct (to_xsum x) as [j y]. rewrite !hmap_hlookup. f_equal.
      apply (HForall_hlookup _ _ j IHs). by apply (Hsh [false]).
    - f_equal. apply imap_ext=> j y _.
      destruct (decide _); [apply IHX|apply IHS]; by apply (Hsh (fcode j)).
  Qed.

  (** The slice place types, whose refinements are structured, with the length of the value
      (not the leaves at a slice type). *)
  Fixpoint lty_sshape {𝔄} (lt: lty 𝔄) : Prop :=
    match lt with
    | SliceLty _ | ArrayLty _ _ | SliceAtLty _ _ _ => True
    (* A nonempty part seen as an array. *)
    | AsArrayLty k _ _ _ => 0 < k
    | ConcatLty lt1 lt2 _ => lty_sshape lt1 ∧ lty_sshape lt2
    | _ => False
    end.

  (** The parts of a split slice ([ltype_own_ogcp]): slice place types or leaf parts (refined
      by their current values, [prfn_list]), an unblocked leaf, or a shared-blocked leaf or
      slice place type. *)
  Definition lty_pshape {𝔄} (lt: lty 𝔄) : Prop :=
    match lt with
    | OfTy _ => True
    | ShrBlocked lt' _ => lty_ofty lt' = true ∨ lty_sshape lt'
    | _ => lty_sshape lt
    end.

  Lemma lty_sshape_pshape {𝔄} (lt: lty 𝔄) : lty_sshape lt → lty_pshape lt.
  Proof. by destruct lt. Qed.

  Lemma lty_ushapeb_slice {𝔅} (lt: lty (sliceₛ 𝔅)) : lty_ushapeb lt = lty_sshapeb lt.
  Proof. remember (sliceₛ 𝔅) as 𝔄 eqn:E. destruct lt; try done. Qed.

  Lemma lty_sshapeb_sshape {𝔄} (lt: lty 𝔄) : lty_sshapeb lt = true ↔ lty_sshape lt.
  Proof.
    induction 𝔄, lt using lty_ind'; simpl; try done; [|apply bool_decide_eq_true].
    rewrite andb_true_iff. naive_solver.
  Qed.


  (** The refinement of a leaf of current values ([lty_rshape]) is its current value. *)
  Lemma lty_rfn_rshape_in {𝔄} (lt: lty 𝔄) x ζm q :
    lty_rshape lt = RSIn → lty_rfn lt x ζm q = inl (PlaceIn x).
  Proof.
    revert x q. induction 𝔄, lt as [| | | | |𝔄 lt' α IH| | | | | | | | | | |𝔄 lto tyo κo κlo IHo| | |𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX] using lty_ind';
      intros x q; simpl; try done.
    - apply IH.
    - apply IHo.
  Qed.

  (** The same, through opened nodes (their refinement is that of their contents). *)
  Fixpoint lty_rsshape {𝔄} (lt: lty 𝔄) : Prop :=
    match lt with
    | SliceLty _ | ArrayLty _ _ | SliceAtLty _ _ _ => True
    | ConcatLty lt1 lt2 _ => lty_rsshape lt1 ∧ lty_rsshape lt2
    | OpenedLty lt _ _ _ => lty_rsshape lt
    (* A part seen as an array. *)
    | AsArrayLty _ _ _ _ => True
    | _ => False
    end.

  (** The parts of a split slice in the interpretation ([ltype_own_part_gen]): such places
      whose parts may be leaves of current values, through opened and shared-blocked nodes. *)
  Fixpoint lty_rpshape {𝔄} (lt: lty 𝔄) : Prop :=
    match lt with
    | SliceLty _ | ArrayLty _ _ | AsArrayLty _ _ _ _ | SliceAtLty _ _ _ => True
    | ConcatLty lt1 lt2 _ => lty_rpshape lt1 ∧ lty_rpshape lt2
    | OpenedLty lt _ _ _ | ShrBlocked lt _ => lty_rpshape lt
    | _ => lty_rshape lt = RSIn
    end.

  Lemma lty_rsshape_rshape {𝔄} (lt: lty 𝔄) : lty_rsshape lt → lty_rshape lt = RSStruct.
  Proof.
    induction 𝔄, lt as [| | | | | | | | | | | | | | | |𝔄 lto tyo κo κlo IHo| | |𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX] using lty_ind';
      simpl; try done.
  Qed.

  Lemma lty_sshape_rsshape_gen {𝔄} (lt: lty 𝔄) :
    (lty_sshape lt → lty_rsshape lt) ∧ (lty_pshape lt → lty_rpshape lt).
  Proof.
    have Hr : ∀ 𝔅 (lt: lty 𝔅), lty_rsshape lt → lty_rpshape lt.
    { intros 𝔅 lt'. induction 𝔅, lt' using lty_ind'; simpl; try done. intros [??]; auto. }
    induction 𝔄, lt as [| | | | |𝔄 lt' α IH| | | | | | | |𝔄 l r px IHl IHr| | | | | |𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX] using lty_ind';
      try (split; [done|by intros []]); try (split; [done|done]).
    - split; [done|]. intros [Ho|Hs]; [by destruct lt'|simpl; by apply (Hr _), IH].
    - have H : lty_sshape (ConcatLty l r px) → lty_rsshape (ConcatLty l r px).
      { intros [H1 H2]. split; [by apply IHl|by apply IHr]. }
      split; [done|]. intros ?. by apply (Hr _), H.
  Qed.

  Lemma lty_sshape_rsshape {𝔄} (lt: lty 𝔄) : lty_sshape lt → lty_rsshape lt.
  Proof. apply lty_sshape_rsshape_gen. Qed.
  Lemma lty_pshape_rpshape {𝔄} (lt: lty 𝔄) : lty_pshape lt → lty_rpshape lt.
  Proof. apply lty_sshape_rsshape_gen. Qed.
  Lemma lty_rsshape_rpshape {𝔄} (lt: lty 𝔄) : lty_rsshape lt → lty_rpshape lt.
  Proof. induction 𝔄, lt using lty_ind'; simpl; try done. intros [??]; auto. Qed.
  Lemma lty_sshape_rpshape {𝔄} (lt: lty 𝔄) : lty_sshape lt → lty_rpshape lt.
  Proof. intros. by apply lty_pshape_rpshape, lty_sshape_pshape. Qed.

  (** The place types whose refinements have the metadata of their values ([lty_rfn_pmeta]):
      a slice place is a slice place type ([lty_sshape], or a leaf), and the last field of a
      struct with an unsized tail is such a place ([ltys_lpmok]). *)
  Fixpoint lty_pmok {𝔄} (lt: lty 𝔄) : Prop :=
    match lt with
    | SliceLty _ | ArrayLty _ _ | SliceAtLty _ _ _ => True
    | ConcatLty lt1 lt2 _ => lty_pshape lt1 ∧ lty_pshape lt2
    | GStructLty _ u lts => if u then (fix go {𝔅l} (lts: hlist lty 𝔅l) : Prop :=
        match lts with
        | +[] => True
        | lt +:: lts' => match lts' with +[] => lty_pmok lt | _ => go lts' end
        end) _ lts else True
    | OpenedLty lt _ _ _ | ShrBlocked lt _ => lty_pmok lt
    | _ => True
    end.
  Fixpoint ltys_lpmok {𝔅l} (lts: hlist lty 𝔅l) : Prop :=
    match lts with
    | +[] => True
    | lt +:: lts' => match lts' with +[] => lty_pmok lt | _ => ltys_lpmok lts' end
    end.
  Lemma lty_pmok_struct {𝔄l} L u (lts: hlist lty 𝔄l) :
    lty_pmok (GStructLty L u lts) = if u then ltys_lpmok lts else True.
  Proof. destruct u; [|done]. simpl. induction lts as [|?? lt lts IH]; [done|]. simpl. by rewrite IH. Qed.

  (** The siblings [la] after the hole of a field step [GPField L u lb K la]: for [u = true],
      the last one is [lty_pmok] (then the refinement of the struct has the metadata of its
      value whatever the hole, [pctx_rfn_pmeta_get]). *)
  Definition ltys_tpmok {𝔄l} (u: bool) (la: hlist lty 𝔄l) : Prop := if u then ltys_lpmok la else True.

  Local Lemma lty_rfn_sshape_gen {𝔄} (lt: lty 𝔄) :
    match 𝔄 return lty 𝔄 → Prop with
    | sliceₛ _ => λ lt, lty_rsshape lt → ∀ xs ζm q,
        lty_rfn lt xs ζm q = inr (prfn_list (lty_rfn lt xs ζm q)) ∧
        length (prfn_list (lty_rfn lt xs ζm q)) = length xs
    | _ => λ _, True
    end lt.
  Proof.
    induction 𝔄, lt as [| | | | | | | | | | |𝔄 ty|𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2| |𝔄l UL tyl lts IH|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX]
      using lty_ind'; try done; try (destruct 𝔄; (done || (intros H; exfalso; exact H))).
    - intros _ xs ζm q. split; [done|]. by rewrite /= length_imap.
    - intros _ xs ζm q. split; [done|].
      rewrite /= length_app length_imap length_fmap -length_app take_drop //.
    - simpl in IH1, IH2 |- *. intros [H1 H2] xs ζm q. split; [done|].
      rewrite length_app (proj2 (IH1 H1 _ _ _)) (proj2 (IH2 H2 _ _ _)) -length_app take_drop //.
    - intros _ xs ζm q. split; [done|]. apply length_arr_rfn.
    - intros _ xs ζm q. split; [done|]. by rewrite /= length_imap.
  Qed.

  Lemma lty_rfn_sshape {𝔄} (lt: lty (sliceₛ 𝔄)) xs ζm q :
    lty_sshape lt → lty_rfn lt xs ζm q = inr (prfn_list (lty_rfn lt xs ζm q)).
  Proof. intros H. exact (proj1 (lty_rfn_sshape_gen lt (lty_sshape_rsshape _ H) xs ζm q)). Qed.
  Lemma lty_rfn_rsshape {𝔄} (lt: lty (sliceₛ 𝔄)) xs ζm q :
    lty_rsshape lt → lty_rfn lt xs ζm q = inr (prfn_list (lty_rfn lt xs ζm q)).
  Proof. intros H. exact (proj1 (lty_rfn_sshape_gen lt H xs ζm q)). Qed.
  Lemma length_lty_rfn_rsshape {𝔄} (lt: lty (sliceₛ 𝔄)) xs ζm q :
    lty_rsshape lt → length (prfn_list (lty_rfn lt xs ζm q)) = length xs.
  Proof. intros H. exact (proj2 (lty_rfn_sshape_gen lt H xs ζm q)). Qed.

  Lemma length_lty_rfn_sshape {𝔄} (lt: lty (sliceₛ 𝔄)) xs ζm q :
    lty_sshape lt → length (prfn_list (lty_rfn lt xs ζm q)) = length xs.
  Proof. intros H. exact (proj2 (lty_rfn_sshape_gen lt (lty_sshape_rsshape _ H) xs ζm q)). Qed.

  (** The parts of a split slice. *)
  Local Lemma lty_rfn_rpshape_gen {𝔄} (lt: lty 𝔄) :
    match 𝔄 return lty 𝔄 → Prop with
    | sliceₛ _ => λ lt, lty_rpshape lt → ∀ xs ζm q,
        slice_join (lty_rshape lt) (prfn_list (lty_rfn lt xs ζm q)) = lty_rfn lt xs ζm q ∧
        length (prfn_list (lty_rfn lt xs ζm q)) = length xs
    | _ => λ _, True
    end lt.
  Proof.
    induction 𝔄, lt as [| |𝔄 lt κ IH|𝔄 n lt IH|𝔄l L u lts IH|𝔄 ltc α IHc|𝔄l EL tyl i lt IH|𝔄 lt κ IH| |𝔄 lt κ IH| |𝔄 ty|𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2|𝔄 n Hn ty lt IH|𝔄l UL tyl lts IH|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX]
      using lty_ind'; try done; try (destruct 𝔄; done);
      try (destruct 𝔄; try done; intros H xs ζm q;
        rewrite lty_rfn_rshape_in // H /= prfns_in_fmap length_fmap; done);
      try (destruct 𝔄; try done; by intros [=]).
    - intros _ xs ζm q. split; [done|]. by rewrite /= length_imap.
    - intros _ xs ζm q. split; [done|].
      rewrite /= length_app length_imap length_fmap -length_app take_drop //.
    - simpl in IH1, IH2 |- *. intros [H1 H2] xs ζm q. split; [done|].
      rewrite length_app (proj2 (IH1 H1 _ _ _)) (proj2 (IH2 H2 _ _ _)) -length_app take_drop //.
    - intros _ xs ζm q. split; [done|]. apply length_arr_rfn.
    - intros _ xs ζm q. split; [done|]. by rewrite /= length_imap.
  Qed.

  Lemma length_lty_rfn_rpshape {𝔄} (lt: lty (sliceₛ 𝔄)) xs ζm q :
    lty_rpshape lt → length (prfn_list (lty_rfn lt xs ζm q)) = length xs.
  Proof. intros H. exact (proj2 (lty_rfn_rpshape_gen lt H xs ζm q)). Qed.
  Lemma length_lty_rfn_pshape {𝔄} (lt: lty (sliceₛ 𝔄)) xs ζm q :
    lty_pshape lt → length (prfn_list (lty_rfn lt xs ζm q)) = length xs.
  Proof. intros H. by apply length_lty_rfn_rpshape, lty_pshape_rpshape. Qed.

  (** The refinement of a part is recovered from its element refinements. *)
  Lemma lty_rfn_rpshape_join {𝔄} (lt: lty (sliceₛ 𝔄)) xs ζm q :
    lty_rpshape lt → slice_join (lty_rshape lt) (prfn_list (lty_rfn lt xs ζm q)) = lty_rfn lt xs ζm q.
  Proof. intros H. exact (proj1 (lty_rfn_rpshape_gen lt H xs ζm q)). Qed.
  Lemma lty_rfn_pshape_join {𝔄} (lt: lty (sliceₛ 𝔄)) xs ζm q :
    lty_pshape lt → slice_join (lty_rshape lt) (prfn_list (lty_rfn lt xs ζm q)) = lty_rfn lt xs ζm q.
  Proof. intros H. by apply lty_rfn_rpshape_join, lty_pshape_rpshape. Qed.

  (** The semantic metadata of the refinement of a slice place type is the length of the
      value. *)
  Lemma lty_rfn_sem_sshape {𝔄} (lt: lty (sliceₛ 𝔄)) xs ζm q π :
    lty_sshape lt → sem_pmeta (prfn_den (lty_rfn lt xs ζm q) π) = PMLen (length xs).
  Proof.
    intros H. rewrite (lty_rfn_sshape lt) //=. by rewrite length_fmap length_lty_rfn_sshape.
  Qed.


  Lemma fields_rfn_blk_irrel {𝔄l} (lts: hlist lty 𝔄l) x ζm ζm' q j :
    (∀ j' r, j ≤ j' → j' < j + length 𝔄l →
      blk_lookup_opt ζm (r ++ fcode j' ++ q) = blk_lookup_opt ζm' (r ++ fcode j' ++ q)) →
    fields_rfn ζm q lts j x = fields_rfn ζm' q lts j x.
  Proof.
    induction lts as [|𝔄 𝔄l lt lts IH] in j, x |- *; intros Heq; [done|]. simpl.
    rewrite (lty_rfn_blk_irrel _ _ ζm ζm'); [|intros r; apply Heq; simpl; lia].
    rewrite IH; [done|]. intros j' r ??. apply Heq; simpl; lia.
  Qed.

  (** Adding an entry below field [n] does not change the refinements of the other fields. *)
  Lemma fields_rfn_blk_cons_other {𝔄l} (lts: hlist lty 𝔄l) x ζm ζi q s n j :
    (n < j ∨ j + length 𝔄l ≤ n) →
    fields_rfn ((s ++ fcode n ++ q, ζi) :: ζm) q lts j x = fields_rfn ζm q lts j x.
  Proof.
    intros Hn. apply fields_rfn_blk_irrel=> j' r ??. rewrite /= decide_False; [done|].
    intros Heq. by apply (fcode_suffix_ne r s q j' n); [lia|].
  Qed.

  (** The number of cumulative time receipts held by an owned place for its blocked
      leaves ([place_own.v]): one per blocked leaf, plus, for a leaf below unique borrows,
      one per level (owned pointer or unique borrow) above it that is not an owned pointer
      after the last unique borrow. Unblocking such a leaf opens the enclosing borrows
      (later credits) and raises the depths of all levels above it, while the receipt of
      its inheritance is only shifted by the owned pointers after the last unique borrow
      (see [uniq_blocked_owned]). A shared-blocked place below a unique borrow holds one receipt
      ([shr_num_receipts]) besides those of its contents, for the credits to open the enclosing borrows
      when it is unblocked (its depths do not change). [e] is the number of such levels so
      far, [mm] the number of owned pointers
      since the last unique borrow. (Nothing is blocked below a shared reference; the
      count passes through [ShrLty] only so that the laws of [pctx_plug] hold.) *)
  Definition shr_num_receipts (e: nat) : nat := match e with O => 0 | S _ => 1 end.
  Global Arguments shr_num_receipts _ /.

  (** The receipts of the elements of a uniform slice place ([SliceLty lt]): one batch per
      position of [lt] (a column), as [lty_num_receipts], but with the receipts of all the
      variants of an enum at any variant (the elements may be at different variants,
      [design_docs/slice-unfold-d8-design.md] §2.4). *)
  Fixpoint lty_ncol {𝔄} (lt: lty 𝔄) (e mm: nat) : nat :=
    match lt with
    | UniqBlocked _ _ => S e
    | ShrBlocked lt _ => shr_num_receipts e + lty_ncol lt e mm
    | UniqLty lt _ | ResUniqLty lt _ => lty_ncol lt (e + mm + 1) 0
    | OwnPtrLty _ lt => lty_ncol lt e (S mm)
    | SumLty _ _ _ lt | OpenedLty lt _ _ _ => lty_ncol lt e mm
    | UnionLty _ _ lts =>
        hsum (λ _ ol, match ol with Some lt => lty_ncol lt e mm | None => 0 end) lts
    | ShrLty lt _ => lty_ncol lt e (S mm)
    | GStructLty _ _ lts => hsum (λ _ lt, lty_ncol lt e mm) lts
    | SliceLty lt => lty_ncol lt e mm
    | SliceAtLty lt _ lt_x => lty_ncol lt e mm + lty_ncol lt_x e mm
    | ArrayLty n lt => n * lty_ncol lt e mm
    | ConcatLty lt1 lt2 _ => lty_ncol lt1 e mm + lty_ncol lt2 e mm
    | AsSliceLty _ _ lt | AsArrayLty _ _ _ lt => lty_ncol lt e mm
    | SumAnyLty _ lts => hsum (λ _ lt, lty_ncol lt e mm) lts
    | _ => 0
    end.

  Fixpoint lty_num_receipts {𝔄} (lt: lty 𝔄) (e mm: nat) : nat :=
    match lt with
    | UniqBlocked _ _ => S e
    | ShrBlocked lt _ => shr_num_receipts e + lty_num_receipts lt e mm
    | UniqLty lt _ | ResUniqLty lt _ => lty_num_receipts lt (e + mm + 1) 0
    | OwnPtrLty _ lt => lty_num_receipts lt e (S mm)
    | SumLty _ _ _ lt | OpenedLty lt _ _ _ => lty_num_receipts lt e mm
    (* The receipts of all valid fields of an unfolded union. *)
    | UnionLty _ _ lts =>
        hsum (λ _ ol, match ol with Some lt => lty_num_receipts lt e mm | None => 0 end) lts
    | ShrLty lt _ => lty_num_receipts lt e (S mm)
    | GStructLty _ _ lts => hsum (λ _ lt, lty_num_receipts lt e mm) lts
    (* One batch per column of the elements of a uniform slice. *)
    | SliceLty lt => lty_ncol lt e mm
    (* The columns, and the receipts of the focused element (E7). *)
    | SliceAtLty lt _ lt_x => lty_ncol lt e mm + lty_num_receipts lt_x e mm
    | ArrayLty n lt => n * lty_num_receipts lt e mm
    | ConcatLty lt1 lt2 _ => lty_num_receipts lt1 e mm + lty_num_receipts lt2 e mm
    | AsSliceLty _ _ lt | AsArrayLty _ _ _ lt => lty_num_receipts lt e mm
    (* The receipts of the variant that holds the most (the variant is not known statically). *)
    | SumAnyLty _ lts => foldr max 0 (hcmap (λ _ lt, lty_num_receipts lt e mm) lts)
    | _ => 0
    end.


  Lemma lty_num_receipts_struct_ofty {𝔄l} Lay (tyl: typel 𝔄l) :
    lty_num_receipts (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl)) = lty_num_receipts (OfTy (struct_ty Lay tyl)).
  Proof.
    fun_ext=> e. fun_ext=> mm. simpl. induction tyl as [|𝔄 𝔄l ty tyl IH]; [done|].
    by rewrite /= IH.
  Qed.

  (** If all leaves are blocked, the denotation of the refinement depends only on
      the variables of any reservation for it. *)
  (** The dependency of the final value of a unique borrow does not depend on the
      witness of its prophecy variable. *)
  Lemma uniq_prvar_dep_irrel {𝔄} (x x': ~~𝔄) ξi ζl :
    (λ π, (π (uniq_prvar x ξi)).1) ./ ζl → (λ π, (π (uniq_prvar x' ξi)).1) ./ ζl.
  Proof.
    intros Hd π π' Hπ. rewrite (uniq_prvar_app_irrel x' x ξi π) (uniq_prvar_app_irrel x' x ξi π').
    by apply Hd.
  Qed.

End lty_rfn.

(** * Values of unique borrows *)

Section uniq_bor_val.
  Context `{!typeG Σ}.

  Definition uniq_bor_set_current {𝔄} (m: ~~ (uniq_borₛ 𝔄)) (y: ~~𝔄) : ~~ (uniq_borₛ 𝔄) :=
    match m with (l, _, ξi, d, g, idx) => (l, y, ξi, d, g, idx) end.

  (** The depths and the index of the value of a unique borrow (which are not part of the
      refinement of a nested place, see [lty_rfn]). *)
  Definition uniq_bor_set_meta {𝔄} (m: ~~ (uniq_borₛ 𝔄)) (d g: nat) (idx: Idx) :
      ~~ (uniq_borₛ 𝔄) :=
    match m with (l, y, ξi, _, _, _) => (l, y, ξi, d, g, idx) end.

  (** The same, with a current value of another type. *)
  Definition uniq_bor_retype {𝔄 𝔅} (m: ~~ (uniq_borₛ 𝔄)) (y: ~~𝔅) : ~~ (uniq_borₛ 𝔅) :=
    match m with (l, _, ξi, d, g, idx) => (l, y, ξi, d, g, idx) end.

  Lemma uniq_bor_current_set {𝔄} (m: ~~ (uniq_borₛ 𝔄)) y :
    uniq_bor_current (uniq_bor_set_current m y) = y.
  Proof. by destruct m as [[[[[??]?]?]?]?]. Qed.
  Lemma uniq_bor_thin_ptr_set {𝔄} (m: ~~ (uniq_borₛ 𝔄)) y :
    uniq_bor_thin_ptr (uniq_bor_set_current m y) = uniq_bor_thin_ptr m.
  Proof. by destruct m as [[[[[??]?]?]?]?]. Qed.
  Lemma uniq_bor_ξi_set {𝔄} (m: ~~ (uniq_borₛ 𝔄)) y :
    uniq_bor_ξi (uniq_bor_set_current m y) = uniq_bor_ξi m.
  Proof. by destruct m as [[[[[??]?]?]?]?]. Qed.
  Lemma uniq_bor_set_current_id {𝔄} (m: ~~ (uniq_borₛ 𝔄)) :
    uniq_bor_set_current m (uniq_bor_current m) = m.
  Proof. by destruct m as [[[[[??]?]?]?]?]. Qed.
  Lemma uniq_bor_current_retype {𝔄 𝔅} (m: ~~ (uniq_borₛ 𝔄)) (y: ~~𝔅) :
    uniq_bor_current (uniq_bor_retype m y) = y.
  Proof. by destruct m as [[[[[??]?]?]?]?]. Qed.
  Lemma uniq_bor_thin_ptr_retype {𝔄 𝔅} (m: ~~ (uniq_borₛ 𝔄)) (y: ~~𝔅) :
    uniq_bor_thin_ptr (uniq_bor_retype m y) = uniq_bor_thin_ptr m.
  Proof. by destruct m as [[[[[??]?]?]?]?]. Qed.
End uniq_bor_val.

(** * Place contexts *)

(** The address of the referent of a pointer to a value of [𝔄] (a shared reference, a unique
    borrow or an owned pointer), from the value [e] of the pointer: [e] itself (a thin
    pointer), or its thin pointer (a wide pointer, [syn_kind]; MiniRust's [thin_pointer],
    [ptr_addr]). *)
Notation shr_root_expr 𝔄 e := (ptr_addr (syn_kind 𝔄) e).

(** Closes the postcondition of a step of [pe_wp]: its pure conditions, and the frame
    ["R"]. *)
Ltac pe_fin := repeat (iSplit; [iPureIntro; first [done|by intros []]|]); iExact "R".

Section pctx.
  Context `{!typeG Σ}.

  (** The children of the valid folded fields [os] of an unfolded union ([PUnionF]). *)
  Definition uofty {𝔄l} (os: hlist (λ 𝔄, option (type 𝔄)) 𝔄l) : hlist (λ 𝔄, option (lty 𝔄)) 𝔄l :=
    hmap (λ _ o, match o with Some ty => Some (OfTy ty) | None => None end) os.

  (** The valid entries of a union whose valid fields are the siblings [os] and [i]. *)
  Definition uf_pat {F: syn_type → Type} {𝔄l} (os: hlist (λ 𝔄, option (F 𝔄)) 𝔄l)
      (i: fin (length 𝔄l)) : list bool :=
    <[fin_to_nat i := true]> (hcmap (λ _ o, bool_decide (is_Some o)) os).

  (** No sibling of [os] but [i] is valid (decided by computation). *)
  Definition unosibs {F: syn_type → Type} {𝔄l} (os: hlist (λ 𝔄, option (F 𝔄)) 𝔄l)
      (i: fin (length 𝔄l)) : bool :=
    forallb negb (delete (fin_to_nat i) (hcmap (λ _ (o: option (F _)), if o then true else false) os)).

  Lemma unosibs_all {F: syn_type → Type} {𝔄l} (os: hlist (λ 𝔄, option (F 𝔄)) 𝔄l) :
    forallb negb (hcmap (λ _ (o: option (F _)), if o then true else false) os) = true ↔ ∀ j, os +!! j = None.
  Proof.
    induction os as [|𝔄 𝔄l o os IH]; simpl.
    - split; [intros _ j; inv_fin j|done].
    - rewrite andb_true_iff IH. split.
      + intros [Ho Hj] j. inv_fin j; [by destruct o|done].
      + intros Hj. split; [move: (Hj Fin.F1)=> /= ->; done|]. intros j. apply (Hj (FS j)).
  Qed.

  Lemma unosibs_spec {F: syn_type → Type} {𝔄l} (os: hlist (λ 𝔄, option (F 𝔄)) 𝔄l) i :
    unosibs os i = true ↔ ∀ j, j ≠ i → os +!! j = None.
  Proof.
    rewrite /unosibs. induction os as [|𝔄 𝔄l o os IH]; [inv_fin i|]. inv_fin i.
    - simpl. rewrite unosibs_all. split.
      + intros H j. inv_fin j; [done|]. intros j _. apply H.
      + intros H j. by apply (H (FS j)).
    - intros i. simpl. rewrite andb_true_iff IH. split.
      + intros [Ho H] j. inv_fin j; [intros _; by destruct o|]. intros j Hj. apply H.
        intros ->. done.
      + intros H. split; [move: (H Fin.F1)=> /= -> //|]. intros j Hj. apply (H (FS j)).
        intros ?%Fin.FS_inj. done.
  Qed.

  (** The patterns of the fields [os] of a union ([lty_pat]). *)
  Definition usib_pats {𝔄l} (os: hlist (λ 𝔄, option (lty 𝔄)) 𝔄l) : list lpat :=
    hcmap (λ _ ol, match ol with Some lt => lty_pat lt | None => PatLeaf end) os.

  (** The refinements of the entries of a union do not depend on an entry that is replaced. *)
  Lemma uentries_rfn_pset {𝔄l} (os: hlist (λ 𝔄, option (lty 𝔄)) 𝔄l) ζm q
      (xs: plist (λ 𝔅, option (~~𝔅)) 𝔄l) i a b :
    pset (uentries_rfn os ζm q (pset xs i a)) i b = pset (uentries_rfn os ζm q xs) i b.
  Proof.
    apply plist_eq_lookup=> j. destruct (decide (j = i)) as [->|Hj].
    - by rewrite !(pset_lookup (F:=λ 𝔅, option (prfn 𝔅))).
    - rewrite !(pset_lookup_ne (F:=λ 𝔅, option (prfn 𝔅))) // !uentries_rfn_lookup.
      rewrite (pset_lookup_ne (F:=λ 𝔅, option (~~𝔅))) //.
  Qed.

  Lemma hcmap_hlist_set {F: syn_type → Type} {Y} (f: ∀ 𝔄, F 𝔄 → Y) {𝔄l} (xl: hlist F 𝔄l) i y :
    hcmap f (hlist_set xl i y) = <[fin_to_nat i := f _ y]> (hcmap f xl).
  Proof.
    induction xl as [|𝔄 𝔄l x xl IH] in i, y |- *; inv_fin i; [done|]. intros i y. simpl.
    by rewrite IH.
  Qed.

  Lemma hmap_hlist_set {F G: syn_type → Type} (f: ∀ 𝔄, F 𝔄 → G 𝔄) {𝔄l} (xl: hlist F 𝔄l) i y :
    hmap f (hlist_set xl i y) = hlist_set (hmap f xl) i (f _ y).
  Proof.
    induction xl as [|𝔄 𝔄l x xl IH] in i, y |- *; inv_fin i; [done|]. intros i y. simpl.
    by rewrite IH.
  Qed.

  Lemma uftys_hlist_set {𝔄l} (tyl: typel 𝔄l) (fos: hlist (λ 𝔄, option (type 𝔄)) 𝔄l) i ty :
    uftys tyl (hlist_set fos i (Some ty)) = hlist_set (uftys tyl fos) i ty.
  Proof.
    rewrite /uftys. induction tyl as [|𝔄 𝔄l ty0 tyl IH] in fos, i, ty |- *; [inv_fin i|].
    inv_hlist fos=> o fos. inv_fin i; [done|]. intros i ty. simpl. by rewrite IH.
  Qed.

  Lemma foldr_and_hlist_set {F: syn_type → Type} (Φ: ∀ 𝔄, F 𝔄 → Prop) {𝔄l} (xl: hlist F 𝔄l) i y y' :
    (Φ _ y → Φ _ y') →
    foldr and True (hcmap Φ (hlist_set xl i y)) → foldr and True (hcmap Φ (hlist_set xl i y')).
  Proof.
    induction xl as [|𝔄 𝔄l x xl IH] in i, y, y' |- *; inv_fin i; simpl.
    - intros y y' H [??]. split; [by apply H|done].
    - intros i y y' H [??]. split; [done|]. by apply (IH i y y').
  Qed.

  Lemma hlookup_hlist_set_ne {F: syn_type → Type} {𝔄l} (xl: hlist F 𝔄l) i j y :
    j ≠ i → hlist_set xl i y +!! j = xl +!! j.
  Proof.
    induction xl as [|𝔄 𝔄l x xl IH] in i, j, y |- *; inv_fin i.
    - intros y. inv_fin j; [done|]. done.
    - intros i y. inv_fin j; [done|]. intros j Hj. apply IH. intros ->. done.
  Qed.

  Lemma uofty_hlookup {𝔄l} (os: hlist (λ 𝔄, option (type 𝔄)) 𝔄l) j :
    uofty os +!! j = match os +!! j with Some ty => Some (OfTy ty) | None => None end.
  Proof. rewrite /uofty hmap_hlookup //. Qed.

  Lemma uofty_pat {𝔄l} (os: hlist (λ 𝔄, option (type 𝔄)) 𝔄l) :
    hcmap (λ _ ol, match ol with Some lt => lty_pat lt | None => PatLeaf end) (uofty os) =
      replicate (length 𝔄l) PatLeaf.
  Proof. induction os as [|𝔄 𝔄l o os IH]; [done|]. rewrite /= -IH. by destruct o. Qed.

  (** The receipts of the fields of a union with the field [i] set ([pctx_nrc]). *)
  Lemma ults_receipts_set {𝔄l} (os: hlist (λ 𝔄, option (lty 𝔄)) 𝔄l) i (lt: lty (𝔄l !!ₗ i)) e mm :
    hsum (λ _ ol, match ol with Some lt => lty_num_receipts lt e mm | None => 0 end)
      (hlist_set os i (Some lt)) =
    hsum (λ _ ol, match ol with Some lt => lty_num_receipts lt e mm | None => 0 end)
      (hlist_set os i None) + lty_num_receipts lt e mm.
  Proof.
    induction os as [|𝔄 𝔄l o os IH] in i, lt |- *; inv_fin i; simpl; [intros; lia|].
    intros i lt. rewrite IH Nat.add_assoc. reflexivity.
  Qed.

  Lemma uf_pat_plug {F: syn_type → Type} {𝔄l} (os: hlist (λ 𝔄, option (F 𝔄)) 𝔄l) i (a: F (𝔄l !!ₗ i)) :
    hcmap (λ _ ol, bool_decide (is_Some ol)) (hlist_set os i (Some a)) = uf_pat os i.
  Proof. rewrite hcmap_hlist_set /uf_pat bool_decide_eq_true_2 //. Qed.

  Lemma upat_p_ext {F G: syn_type → Type} {𝔄l} (rs: plist (λ 𝔅, option (F 𝔅)) 𝔄l)
      (rs': plist (λ 𝔅, option (G 𝔅)) 𝔄l) :
    (∀ j, is_Some (rs -!! j) ↔ is_Some (rs' -!! j)) → upat_p rs = upat_p rs'.
  Proof.
    induction 𝔄l as [|𝔄 𝔄l IH]; [done|]. destruct rs as [r rs], rs' as [r' rs']. intros H.
    cbn. f_equal; [apply bool_decide_ext, (H Fin.F1)|]. apply IH. intros j. apply (H (FS j)).
  Qed.

  Lemma uf_pat_spec {F G: syn_type → Type} {𝔄l} (rs: plist (λ 𝔅, option (F 𝔅)) 𝔄l)
      (os: hlist (λ 𝔄, option (G 𝔄)) 𝔄l) i :
    upat_p rs = uf_pat os i ↔
      is_Some (rs -!! i) ∧ ∀ j, j ≠ i → (is_Some (rs -!! j) ↔ is_Some (os +!! j)).
  Proof.
    rewrite /uf_pat. induction os as [|𝔄 𝔄l o os IH] in rs, i |- *; [inv_fin i|].
    destruct rs as [r rs]. inv_fin i.
    - cbn. split.
      + intros H. injection H as Hr Hrs. have {}Hrs := proj1 (upat_p_eq _ _) Hrs.
        split; [by apply bool_decide_eq_true in Hr|].
        intros j. inv_fin j; [done|]. intros j _. apply Hrs.
      + intros [Hr Hj]. f_equal; [by apply bool_decide_eq_true_2|]. apply (proj2 (upat_p_eq _ _)).
        intros j. by apply (Hj (FS j)).
    - intros i. cbn. split.
      + intros H. injection H as Hr Hrs. destruct (proj1 (IH _ _) Hrs) as [Hs Hj]. split; [done|]. intros j. inv_fin j.
        * intros _. revert Hr. repeat case_bool_decide; naive_solver.
        * intros j Hji. apply Hj. intros ->. done.
      + intros [Hs Hj]. f_equal; [apply bool_decide_ext, (Hj Fin.F1); done|].
        apply (proj2 (IH _ _)). split; [done|]. intros j Hji. apply (Hj (FS j)).
        intros ?%Fin.FS_inj. done.
  Qed.

  Lemma uf_pat_lookup {F G: syn_type → Type} {𝔄l} (rs: plist (λ 𝔅, option (F 𝔅)) 𝔄l)
      (os: hlist (λ 𝔄, option (G 𝔄)) 𝔄l) i :
    upat_p rs = uf_pat os i → is_Some (rs -!! i).
  Proof. by intros [? _]%uf_pat_spec. Qed.

  Lemma pset_pset {A} {F: A → Type} {Xl: list A} (xl: plist F Xl) i x y :
    pset (pset xl i x) i y = pset xl i y.
  Proof.
    induction Xl as [|X Xl IH] in xl, i, x, y |- *; [inv_fin i|]. destruct xl as [x0 xl].
    inv_fin i; [done|]. intros i x y. simpl. by rewrite IH.
  Qed.

  Lemma upat_p_union_put {UL 𝔄l} i (x: ~~(unionₛ UL 𝔄l)) y :
    is_Some (x.2 -!! i) → upat_p (union_put i x y).2 = upat_p x.2.
  Proof.
    intros Hs. apply upat_p_ext=> j. rewrite /union_put /=. destruct (decide (j = i)) as [->|Hj].
    - rewrite (pset_lookup (F:=λ 𝔄, option (~~𝔄))). split; [done|by eexists].
    - by rewrite (pset_lookup_ne (F:=λ 𝔄, option (~~𝔄))).
  Qed.

  Lemma uin_entries_lookup {𝔄l} (xs: plist (λ 𝔅, option (~~𝔅)) 𝔄l) j :
    uin_entries xs -!! j = match xs -!! j with Some y => Some (inl (PlaceIn y)) | None => None end.
  Proof.
    rewrite /uin_entries. induction 𝔄l as [|𝔄 𝔄l IH] in xs, j |- *; [inv_fin j|].
    destruct xs as [x xs]. inv_fin j; [done|]. intros j. apply IH.
  Qed.

  (** A property of the valid children of an unfolded union implies another. *)
  Lemma uchildren_impl {𝔄l} (lts: hlist (λ 𝔄, option (lty 𝔄)) 𝔄l) (R P Q: ∀ 𝔄, lty 𝔄 → Prop) :
    HForall (λ _ ol, ∀ lt, ol = Some lt → R _ lt) lts → (∀ 𝔄 lt, R 𝔄 lt → P _ lt → Q _ lt) →
    foldr and True (hcmap (λ _ ol, match ol with Some lt => P _ lt | None => True end) lts) →
    foldr and True (hcmap (λ _ ol, match ol with Some lt => Q _ lt | None => True end) lts).
  Proof.
    intros HR HPQ. induction HR as [|𝔄 𝔄l ol lts Hol _ IH]; [done|]. intros [H1 H2].
    split; [|by apply IH]. destruct ol as [lt|]; [|done]. by apply (HPQ _ lt (Hol lt eq_refl)).
  Qed.

  Inductive pctx : syn_type → syn_type → Type :=
  | PHole {𝔅} : pctx 𝔅 𝔅
  (* The field [length 𝔄lb] of a struct, with the fields [lb] before it and [la] after it. *)
  (* [u = true]: a struct whose last field is unsized ([gstructₛ L true]); its tail is the
     last field, [GPField L true lb K +[]] ([design_docs/layout-meta-and-slices.md], §13.4). *)
  | GPField {𝔅 𝔄lb 𝔄 𝔄la} (L: struct_layout) (u: bool) (lb: hlist lty 𝔄lb)
      (K: pctx 𝔅 𝔄) (la: hlist lty 𝔄la) : pctx 𝔅 (gstructₛ L u (𝔄lb ++ 𝔄 :: 𝔄la))
  (* The referent of an owned pointer of size [n]: a box ([b = false], [POwn n K]), or the
     allocation of a local ([b = true], [PLocal n K]: MiniRust's [Local], whose place is not
     checked for alignment, [pctx_place]). *)
  | GPOwn {𝔅 𝔄'} (b: bool) (n: nat) (K: pctx 𝔅 𝔄') : pctx 𝔅 (boxₛ 𝔄')
  (* The payload of a sum at variant [i]; [w] is a default value of the payload,
     used (by [pctx_get]) only for values of other variants. *)
  | PSum {𝔅 𝔄l} (EL: enum_layout) (tyl: typel 𝔄l) (i: fin (length 𝔄l))
      (w: ~~ (𝔄l !!ₗ i))
      (K: pctx 𝔅 (𝔄l !!ₗ i)) : pctx 𝔅 (enumₛ EL 𝔄l)
  (* The referent of a unique borrow at [κ] (a nested place, see [UniqLty]). *)
  | PUniq {𝔅 𝔄'} (κ: lft) (K: pctx 𝔅 𝔄') : pctx 𝔅 (uniq_borₛ 𝔄')
  (* The referent of a shared reference at [κ] (a read-only view, see [ShrLty]). *)
  | PShr {𝔅 𝔄'} (κ: lft) (K: pctx 𝔅 𝔄') : pctx 𝔅 (at_thin_ptrₛ 𝔄')
  (* The referent of a resolved unique borrow at [κ] (a read-only view, see
     [ResUniqLty]). *)
  | PResUniq {𝔅 𝔄'} (κ: lft) (K: pctx 𝔅 𝔄') : pctx 𝔅 (uniq_borₛ 𝔄')
  (* Slice places ([design_docs/layout-meta-and-slices.md], §8): the left part of a split
     slice (the first [px_len px] elements), the right part (the rest), the element of a
     slice of one element ([ArrayLty 1]; [w] is a default value of the element, used by
     [pctx_get] for slices of other lengths, which are not owned), and the slice place of an
     array. *)
  | PConcatL {𝔅 𝔄} (K: pctx 𝔅 (sliceₛ 𝔄)) (r: lty (sliceₛ 𝔄)) (px: plen) : pctx 𝔅 (sliceₛ 𝔄)
  | PConcatR {𝔅 𝔄} (l: lty (sliceₛ 𝔄)) (K: pctx 𝔅 (sliceₛ 𝔄)) (px: plen) : pctx 𝔅 (sliceₛ 𝔄)
  | PElem {𝔅 𝔄} (w: ~~𝔄) (K: pctx 𝔅 𝔄) : pctx 𝔅 (sliceₛ 𝔄)
  | PAsSlice {𝔅 𝔄} (n: nat) `{!ArrayLen n} (ty: type 𝔄) (K: pctx 𝔅 (sliceₛ 𝔄))
      : pctx 𝔅 (arrayₛ n 𝔄)
  (* The field [i] of an unfolded union ([UnionLty], [design_docs/union-counting.md], §3.3)
     whose other fields [j] are invalid ([os +!! j = None]) or valid places
     ([os +!! j = Some lt]); the entry [os +!! i] is ignored. [w] is a default value of the
     field, used (by [pctx_get]) only for unions whose entry [i] is [None], which are not
     owned. *)
  | PUnionF {𝔅 𝔄l} (UL: union_layout) (tyl: typel 𝔄l) (os: hlist (λ 𝔄, option (lty 𝔄)) 𝔄l)
      (i: fin (length 𝔄l)) (w: ~~ (𝔄l !!ₗ i)) (K: pctx 𝔅 (𝔄l !!ₗ i)) : pctx 𝔅 (unionₛ UL 𝔄l)
  (* The contents of an opened node ([OpenedLty], [design_docs/opened-lty-nested-plan.md]) of
     folded type [ty]: transparent (the same value, path, location and kind). *)
  | POpened {𝔅 𝔄} (ty: type 𝔄) (κo: lft) (κl: list (lft * list lft)) (K: pctx 𝔅 𝔄) : pctx 𝔅 𝔄
  (* A part of [k] elements of a slice place seen as an array ([AsArrayLty]); [w] is a
     default array value, used by [pctx_get] for slices of other lengths, which are not
     owned. *)
  | PAsArray {𝔅 𝔄} (k: nat) `{!ArrayLen k} (ty: type 𝔄) (w: ~~(arrayₛ k 𝔄))
      (K: pctx 𝔅 (arrayₛ k 𝔄)) : pctx 𝔅 (sliceₛ 𝔄)
  (* The focused element [px_len px 0] of a slice place whose other elements are at [lt]
     ([SliceAtLty]); [w] is a default value of the element, used by [pctx_get] for slices
     without that element, which are not owned. *)
  | PSliceAt {𝔅 𝔄} (lt: lty 𝔄) (px: plen) (w: ~~𝔄) (K: pctx 𝔅 𝔄) : pctx 𝔅 (sliceₛ 𝔄).

  Notation POwn n K := (GPOwn false n K).
  Notation PLocal n K := (GPOwn true n K).

  (** The plugged place is compound (the referent of a shared reference or of a resolved
      unique borrow is a view, the plugged place is not compound). *)
  Definition pctx_nonempty {𝔅 𝔄} (K: pctx 𝔅 𝔄) : Prop :=
    match K with PHole | PShr _ _ | PResUniq _ _ => False | _ => True end.

  Fixpoint pctx_plug {𝔅 𝔄} (K: pctx 𝔅 𝔄) : lty 𝔅 → lty 𝔄 :=
    match K in pctx 𝔅 𝔄 return lty 𝔅 → lty 𝔄 with
    | PHole => λ lt, lt
    | GPField L u lb K la => λ lt, GStructLty L u (lb h++ pctx_plug K lt +:: la)
    | GPOwn _ n K => λ lt, OwnPtrLty n (pctx_plug K lt)
    | @PSum _ _ EL tyl i _ K => λ lt, @SumLty _ _ _ EL tyl i (pctx_plug K lt)
    | PUniq κ K => λ lt, UniqLty (pctx_plug K lt) κ
    | PShr κ K => λ lt, ShrLty (pctx_plug K lt) κ
    | PResUniq κ K => λ lt, ResUniqLty (pctx_plug K lt) κ
    | PConcatL K r px => λ lt, ConcatLty (pctx_plug K lt) r px
    | PConcatR l K px => λ lt, ConcatLty l (pctx_plug K lt) px
    | PElem _ K => λ lt, ArrayLty 1 (pctx_plug K lt)
    | PAsSlice n ty K => λ lt, AsSliceLty n ty (pctx_plug K lt)
    | @PUnionF _ _ UL tyl os i _ K => λ lt, UnionLty UL tyl
        (hlist_set os i (Some (pctx_plug K lt)))
    | POpened ty κo κl K => λ lt, OpenedLty (pctx_plug K lt) ty κo κl
    | PAsArray k ty w K => λ lt, AsArrayLty k ty w (pctx_plug K lt)
    | PSliceAt lt0 px _ K => λ lt, SliceAtLty lt0 px (pctx_plug K lt)
    end.

  Fixpoint pctx_get {𝔅 𝔄} (K: pctx 𝔅 𝔄) : ~~𝔄 → ~~𝔅 :=
    match K in pctx 𝔅 𝔄 return ~~𝔄 → ~~𝔅 with
    | PHole => λ x, x
    | GPField _ _ _ K _ => λ x, pctx_get K (phd (psepr x))
    | GPOwn _ _ K => λ x, pctx_get K x.2
    | PSum _ _ i w K => λ x, pctx_get K (psum_proj_or i x w)
    | PUniq _ K => λ x, pctx_get K (uniq_bor_current x)
    | PShr _ K => λ x, pctx_get K x.2
    | PResUniq _ K => λ x, pctx_get K (uniq_bor_current x)
    | PConcatL K _ px => λ xs, pctx_get K (take (px_len px (length xs)) xs)
    | PConcatR _ K px => λ xs, pctx_get K (drop (px_len px (length xs)) xs)
    | PElem w K => λ xs, pctx_get K (hd w xs)
    | PAsSlice _ _ K => λ xs, pctx_get K (array_to_list xs)
    | PUnionF _ _ _ i w K => λ x, pctx_get K (union_get i x w)
    | POpened _ _ _ K => pctx_get K
    | PAsArray k _ w K => λ xs, pctx_get K (parray_set k w xs)
    | PSliceAt _ px w K => λ xs, pctx_get K (nth (px_len px 0) xs w)
    end.

  Fixpoint pctx_set {𝔅 𝔄} (K: pctx 𝔅 𝔄) : ~~𝔄 → ~~𝔅 → ~~𝔄 :=
    match K in pctx 𝔅 𝔄 return ~~𝔄 → ~~𝔅 → ~~𝔄 with
    | PHole => λ _ y, y
    | @GPField _ 𝔄lb 𝔄 𝔄la _ _ _ K _ => λ x y,
        papp (Xl:=𝔄lb) (Yl:=𝔄 :: 𝔄la) (psepl x) (pctx_set K (phd (psepr x)) y -:: ptl (psepr x))
    | GPOwn _ _ K => λ x y, (x.1, pctx_set K x.2 y)
    | PSum _ _ i w K => λ x y, (pinj i (pctx_set K (psum_proj_or i x w) y))
    | PUniq _ K => λ x y, uniq_bor_set_current x (pctx_set K (uniq_bor_current x) y)
    | PShr _ K => λ x y, (x.1, pctx_set K x.2 y)
    | PResUniq _ K => λ x y, uniq_bor_set_current x (pctx_set K (uniq_bor_current x) y)
    | PConcatL K _ px => λ xs y, pctx_set K (take (px_len px (length xs)) xs) y ++ drop (px_len px (length xs)) xs
    | PConcatR _ K px => λ xs y, take (px_len px (length xs)) xs ++ pctx_set K (drop (px_len px (length xs)) xs) y
    | PElem w K => λ xs y, pctx_set K (hd w xs) y :: tail xs
    | PAsSlice n _ K => λ xs y, parray_set n xs (pctx_set K (array_to_list xs) y)
    | PUnionF _ _ _ i w K => λ x y, union_put i x (pctx_set K (union_get i x w) y)
    | POpened _ _ _ K => pctx_set K
    | PAsArray k _ w K => λ xs y,
        take (length xs) (array_to_list (pctx_set K (parray_set k w xs) y)) ++ drop k xs
    | PSliceAt _ px w K => λ xs y, <[px_len px 0 := pctx_set K (nth (px_len px 0) xs w) y]> xs
    end.

  (** The path of the hole, from a place at path [q]. *)
  Fixpoint pctx_path {𝔅 𝔄} (K: pctx 𝔅 𝔄) (q: lpath) : lpath :=
    match K with
    | PHole => q
    | @GPField _ 𝔄lb _ _ _ _ _ K _ => pctx_path K (fcode (length 𝔄lb) ++ q)
    | GPOwn _ _ K => pctx_path K (false :: q)
    | PSum _ _ _ _ K => pctx_path K (false :: q)
    | PUnionF _ _ _ i _ K => pctx_path K (fcode i ++ q)
    | PUniq _ K | PShr _ K | PResUniq _ K => pctx_path K (false :: q)
    | PConcatL K _ _ | PElem _ K | PAsSlice _ _ K | PAsArray _ _ _ K => pctx_path K (fcode 0 ++ q)
    | PConcatR _ K _ => pctx_path K (fcode 1 ++ q)
    | POpened _ _ _ K => pctx_path K q
    | PSliceAt _ px _ K => pctx_path K (fcode (px_len px 0) ++ q)
    end.

  (** The size of the place, for a hole of size [n]. *)
  Definition pctx_size {𝔅 𝔄} (K: pctx 𝔅 𝔄) (n: nat) : nat :=
    match K with
    | PHole => n
    | @GPField _ 𝔄lb 𝔄 𝔄la L u _ _ _ => syn_bsize (gstructₛ L u (𝔄lb ++ 𝔄 :: 𝔄la))
    | @GPOwn _ 𝔄' _ _ _ => syn_bsize (boxₛ 𝔄')
    | @PShr _ 𝔄' _ _ => syn_bsize (at_thin_ptrₛ 𝔄')
    | @PSum _ 𝔄l EL _ _ _ _ => enum_size EL 𝔄l
    | @PUnionF _ 𝔄l UL _ _ _ _ _ => union_size UL 𝔄l
    | @PUniq _ 𝔄' _ _ | @PResUniq _ 𝔄' _ _ => syn_bsize (uniq_borₛ 𝔄')
    | @PConcatL _ 𝔄' _ _ _ | @PConcatR _ 𝔄' _ _ _ | @PElem _ 𝔄' _ _ | @PSliceAt _ 𝔄' _ _ _ _ =>
        syn_bsize (sliceₛ 𝔄')
    | @PAsSlice _ 𝔄' n _ _ _ => syn_bsize (arrayₛ n 𝔄')
    | @POpened _ 𝔄' _ _ _ _ => syn_bsize 𝔄'
    | @PAsArray _ 𝔄' _ _ _ _ _ => syn_bsize (sliceₛ 𝔄')
    end.

  (** The context is a step of a slice place below which the hole is (not the hole itself,
      see [pctx_swf]). *)
  Fixpoint pctx_sstep {𝔅 𝔄} (K: pctx 𝔅 𝔄) : Prop :=
    match K with
    | PConcatL _ _ _ | PConcatR _ _ _ | PElem _ _ | PAsArray _ _ _ _ | PSliceAt _ _ _ _ => True
    | POpened _ _ _ K => pctx_sstep K
    | _ => False
    end.

  (** The hole is not in the payload of a sum, nor in a slice place (the type of the hole can
      be changed, [pctx_retype]: the type of a slice place is that of its elements). *)
  Fixpoint pctx_no_sum {𝔅 𝔄} (K: pctx 𝔅 𝔄) : Prop :=
    match K with
    | PHole => True
    (* Nor in a struct with an unsized tail (whose root is unsized). *)
    | GPField _ u _ K _ => if u then False else pctx_no_sum K
    | GPOwn _ _ K | PUniq _ K | PShr _ K | PResUniq _ K => pctx_no_sum K
    | PSum _ _ _ _ _ | PUnionF _ _ _ _ _ _ | PConcatL _ _ _ | PConcatR _ _ _ | PElem _ _ | PAsSlice _ _ _
    | PAsArray _ _ _ _ | PSliceAt _ _ _ _ => False
    (* Nor in an opened node (whose folded type is fixed). *)
    | POpened _ _ _ _ => False
    end.

  (** The steps of slice places of [K] are well-formed: the part of a split slice, or the
      slice place of an array, that contains the hole is itself split, or a slice of one
      element ([pctx_sstep]: the hole is never a whole slice place, see
      [design_docs/layout-meta-and-slices.md], §8.10), and the other part of a split slice
      is a slice place type or a leaf part ([lty_pshape]). Then the refinements of the slice
      places of [K] have the lengths of their values. *)
  Fixpoint pctx_swf {𝔅 𝔄} (K: pctx 𝔅 𝔄) : Prop :=
    match K with
    | PHole => True
    | GPField _ _ _ K _ | GPOwn _ _ K | PSum _ _ _ _ K | PUniq _ K | PShr _ K | PResUniq _ K
    | PElem _ K | POpened _ _ _ K | PUnionF _ _ _ _ _ K | PSliceAt _ _ _ K => pctx_swf K
    | PConcatL K r _ => pctx_sstep K ∧ lty_pshape r ∧ pctx_swf K
    | PConcatR l K _ => lty_pshape l ∧ pctx_sstep K ∧ pctx_swf K
    | PAsSlice _ _ K => pctx_sstep K ∧ pctx_swf K
    | PAsArray _ _ _ K => pctx_swf K
    end.

  (** The hole is below no shared reference and no resolved unique borrow. *)
  Fixpoint pctx_no_shr {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool :=
    match K with
    | PHole => true
    | GPField _ _ _ K _ | GPOwn _ _ K | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | PElem _ K
    | PConcatL K _ _ | PConcatR _ K _ | PAsSlice _ _ K | POpened _ _ _ K | PAsArray _ _ _ K
    | PSliceAt _ _ _ K => pctx_no_shr K
    | PUniq _ K => pctx_no_shr K
    | PShr _ _ | PResUniq _ _ => false
    end.
  Class PctxNoShr {𝔅 𝔄} (K: pctx 𝔅 𝔄) : Prop := pctx_no_shr_holds : pctx_no_shr K.

  (** The first view step on the path, if any, is a shared reference: no resolved unique
      borrow is above the first shared reference (the fold and unfold rules hold at such
      holes; below a shared reference they change the view). *)
  Fixpoint pctx_no_res {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool :=
    match K with
    | PHole | PShr _ _ => true
    | GPField _ _ _ K _ | GPOwn _ _ K | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | PElem _ K
    | PConcatL K _ _ | PConcatR _ K _ | PAsSlice _ _ K | POpened _ _ _ K | PAsArray _ _ _ K
    | PSliceAt _ _ _ K => pctx_no_res K
    | PUniq _ K => pctx_no_res K
    | PResUniq _ _ => false
    end.
  Class PctxNoRes {𝔅 𝔄} (K: pctx 𝔅 𝔄) : Prop := pctx_no_res_holds : pctx_no_res K.

  (** The hole is below no pointer but owned pointers. *)
  Fixpoint pctx_owned {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool :=
    match K with
    | PHole => true
    | GPField _ _ _ K _ | GPOwn _ _ K | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | PElem _ K
    | PConcatL K _ _ | PConcatR _ K _ | PAsSlice _ _ K | PAsArray _ _ _ K | PSliceAt _ _ _ K => pctx_owned K
    (* An opened node is only below a unique borrow. *)
    | PUniq _ _ | PShr _ _ | PResUniq _ _ | POpened _ _ _ _ => false
    end.
  Class PctxOwnedPath {𝔅 𝔄} (K: pctx 𝔅 𝔄) : Prop := pctx_owned_path : pctx_owned K.

  (** The hole is a position a sized leaf can be moved out of (leaving [Moved]): below no
      shared reference and no resolved unique borrow, and every unique borrow on the path is
      followed, deeper, by an opened node ([POpened]) before the hole: the hole is on an owned
      path, or in the contents of an opened node below the innermost unique borrow. [b]: the
      path so far is such. With a sized leaf of a well-formed place, this is the condition
      [PctxNoShr K ∧ lty_wf_to (pctx_pos K) (OfTy ty) (Moved ty)] ([pctx_movable_equiv],
      [typing/lty_wf.v]). *)
  Fixpoint pctx_gmovable {𝔅 𝔄} (K: pctx 𝔅 𝔄) (b: bool) : bool :=
    match K with
    | PHole => b
    | GPField _ _ _ K _ | GPOwn _ _ K | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | PElem _ K
    | PConcatL K _ _ | PConcatR _ K _ | PAsSlice _ _ K | PAsArray _ _ _ K | PSliceAt _ _ _ K => pctx_gmovable K b
    | PUniq _ K => pctx_gmovable K false
    | POpened _ _ _ K => pctx_gmovable K true
    | PShr _ _ | PResUniq _ _ => false
    end.
  Definition pctx_movable {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool := pctx_gmovable K true.
  Class PctxMovable {𝔅 𝔄} (K: pctx 𝔅 𝔄) : Prop := pctx_movable_holds : pctx_movable K.

  (** The kind of the position of the hole of [K] below the unique borrows ([lty_uok]), below
      a place at a position of kind [k] (below a shared reference: [UNone], the view is not
      folded back). *)
  Fixpoint pctx_gukpos {𝔅 𝔄} (K: pctx 𝔅 𝔄) (k: ukind) : ukind :=
    match K with
    | PHole => k
    | GPField _ u _ K la => pctx_gukpos K (uk_field k u (hnilb la))
    | GPOwn _ _ K => pctx_gukpos K (uk_own k)
    | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | PElem _ K | PSliceAt _ _ _ K => pctx_gukpos K (uk_in k)
    | PUniq _ K | PResUniq _ K => pctx_gukpos K URoot
    | PShr _ K => pctx_gukpos K UNone
    | PConcatL K _ _ | PConcatR _ K _ | PAsSlice _ _ K => pctx_gukpos K (uk_slice k)
    (* The array of a part is at a position that is not fat. *)
    | PAsArray _ _ _ K => pctx_gukpos K (uk_in k)
    (* The contents of an opened node are at its position (for their bytes, [pctx_gopen]). *)
    | POpened _ _ _ K => pctx_gukpos K k
    end.
  Definition pctx_ukpos {𝔅 𝔄} (K: pctx 𝔅 𝔄) : ukind := pctx_gukpos K UNone.

  (** The referents of the unique borrows of the path, down to the first shared reference,
      are foldable for their lenders ([lty_uok] at [URoot]). *)
  Fixpoint pctx_uok {𝔅 𝔄} (K: pctx 𝔅 𝔄) : lty 𝔅 → Prop :=
    match K with
    | PHole | PShr _ _ => λ _, True
    | GPField _ _ _ K _ | GPOwn _ _ K | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | PElem _ K | PResUniq _ K
    | PConcatL K _ _ | PConcatR _ K _ | PAsSlice _ _ K | POpened _ _ _ K | PAsArray _ _ _ K
    | PSliceAt _ _ _ K => pctx_uok K
    | PUniq _ K => λ lt, lty_uok URoot (pctx_plug K lt) ∧ pctx_uok K lt
    end.
  (** It follows from the well-formedness of the place ([pctx_uok_of_wf] in
      [typing/lty_wf.v]). *)

  Lemma lty_uniq_bor_ok_unone {𝔄} (lt: lty 𝔄) k : lty_uniq_bor_ok k lt → lty_uniq_bor_ok UNone lt.
  Proof.
    revert k. induction 𝔄, lt as [| | |𝔄 n lt IH|𝔄l L u lts IH|𝔄 lt α IH|𝔄l EL tyl i lt IH| | | | |𝔄 lte IHe|𝔄 n lt IH|𝔄 l r px IHl IHr|𝔄 n ? ty lt IH|𝔄l UL tyl lts IH|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX]
      using lty_ind'; intros k; try (intros [_ ?]; split; [exact I|done]);
      try (match goal with |- context [SliceLty _] => intros [_ ?H]; split; [done|by eapply IHe] end).
    - intros [_ H]. split; [done|]. by eapply IH.
    - rewrite !lty_uniq_bor_ok_struct. intros [_ H]. split; [done|]. clear -IH H.
      induction IH as [|𝔄 𝔄l lt lts Hlt _ IHl]; [done|].
      destruct H as (H1 & H2). split; [by eapply Hlt|by eapply IHl].
    - intros [_ H]. split; [done|]. destruct (lty_ushapeb lt); by eapply IH.
    - intros [_ H]. split; [done|]. by eapply IH.
    - intros [_ H]. split; [done|]. by eapply IH.
    - intros [_ [Hl Hr]]. split; [done|]. split; [by eapply IHl|by eapply IHr].
    - intros [_ H]. split; [done|]. by eapply IH.
    - intros [_ H]. split; [done|]. revert H. apply (uchildren_impl _ _ _ _ IH).
      intros ?? H. by eapply H.
    - intros [_ H]. split; [done|]. by eapply IHo.
    - intros [_ H]. split; [done|]. by eapply IHa.
    - intros [_ H]. split; [done|]. revert H. rewrite !foldr_and_hcmap !HForall_hlookup_iff.
      intros H j. exact (HForall_hlookup _ _ j IHs _ (H j)).
    - intros [_ [HS HX]]. split; [done|]. split; [by eapply IHS|by eapply IHX].
  Qed.

  (** At an owned position, the byte observation is the fold condition. *)
  Lemma lty_uniq_bor_ok_uok_unone {𝔄} (lt: lty 𝔄) : lty_uniq_bor_ok UNone lt → lty_uok UNone lt.
  Proof.
    induction 𝔄, lt as [| | |𝔄 n lt IH|𝔄l L u lts IH|𝔄 lt α IH|𝔄l EL tyl i lt IH| | | | |𝔄 lte IHe|𝔄 n lt IH|𝔄 l r px IHl IHr|𝔄 n ? ty lt IH|𝔄l UL tyl lts IH|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX]
      using lty_ind'; try (intros [_ ?]; split; [exact I|done]);
      try (match goal with |- context [SliceLty _] => intros [_ ?H]; split; [done|by eapply IHe] end).
    - intros [_ H]. split; [done|]. by apply IH.
    - rewrite lty_uniq_bor_ok_struct lty_uok_struct. intros [_ H]. split; [done|]. clear -IH H.
      induction IH as [|𝔄 𝔄l lt lts Hlt _ IHl]; [done|].
      destruct H as (H1 & H2). split; [by apply Hlt|by apply IHl].
    - intros [_ H]. split; [done|]. destruct (lty_ushapeb lt); by apply IH.
    - intros [_ H]. split; [done|]. by apply IH.
    - intros [_ H]. split; [done|]. by apply IH.
    - intros [_ [Hl Hr]]. split; [done|]. split; [by apply IHl|by apply IHr].
    - intros [_ H]. split; [done|]. by apply IH.
    - intros [_ H]. split; [done|]. revert H. apply (uchildren_impl _ _ _ _ IH).
      intros ?? H. by apply H.
    - intros [_ H]. split; [done|]. by apply IHa.
    - intros [_ H]. split; [done|]. revert H. rewrite !foldr_and_hcmap !HForall_hlookup_iff.
      intros H j. by apply (HForall_hlookup _ _ j IHs), H.
    - intros [_ [HS HX]]. split; [done|]. split; [by apply IHS|by apply IHX].
  Qed.

  Lemma lty_uok_unone {𝔄} (lt: lty 𝔄) k : lty_uok k lt → lty_uok UNone lt.
  Proof.
    revert k. induction 𝔄, lt as [| | |𝔄 n lt IH|𝔄l L u lts IH|𝔄 lt α IH|𝔄l EL tyl i lt IH| | | | |𝔄 lte IHe|𝔄 n lt IH|𝔄 l r px IHl IHr|𝔄 n ? ty lt IH|𝔄l UL tyl lts IH|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX]
      using lty_ind'; intros k; try (intros [_ ?]; split; [exact I|done]);
      try (match goal with |- context [SliceLty _] => intros [_ ?H]; split; [done|by eapply IHe] end).
    - intros [_ H]. split; [done|]. by eapply IH.
    - rewrite !lty_uok_struct. intros [_ H]. split; [done|]. clear -IH H.
      induction IH as [|𝔄 𝔄l lt lts Hlt _ IHl]; [done|].
      destruct H as (H1 & H2). split; [by eapply Hlt|by eapply IHl].
    - intros [_ H]. split; [done|]. destruct (lty_ushapeb lt); by eapply IH.
    - intros [_ H]. split; [done|]. by eapply IH.
    - intros [_ H]. split; [done|]. by eapply IH.
    - intros [_ [Hl Hr]]. split; [done|]. split; [by eapply IHl|by eapply IHr].
    - intros [_ H]. split; [done|]. by eapply IH.
    - intros [_ H]. split; [done|]. revert H.
      apply (uchildren_impl _ _ _ _ IH). intros ?? H. by eapply H.
    - intros [_ H]. split; [done|]. by eapply lty_uniq_bor_ok_unone.
    - intros [_ H]. split; [done|]. by eapply IHa.
    - intros [_ H]. split; [done|]. revert H. rewrite !foldr_and_hcmap !HForall_hlookup_iff.
      intros H j. exact (HForall_hlookup _ _ j IHs _ (H j)).
    - intros [_ [HS HX]]. split; [done|]. split; [by eapply IHS|by eapply IHX].
  Qed.

  (** [pctx_nendm m K]: [K] has no split at [EndLength] of a slice of unknown length and no tail
      of a trait-object kind ([syn_kind] [MKVtable]) above its first pointer step, at the length
      [m] of the slice at its root ([Some n]: the slice place of an array of length [n] and its
      parts, whose splits at [EndLength] are at static offsets): the static offsets of the
      region of its root ([pctx_hoffsetm], [slty_excl]) are then those of its values.
      [pctx_nend K] is the case of an unknown length. *)
  Fixpoint pctx_nendm {𝔅 𝔄} (m: option nat) (K: pctx 𝔅 𝔄) : Prop :=
    match K with
    | PHole | GPOwn _ _ _ | PUniq _ _ | PShr _ _ | PResUniq _ _ => True
    | PConcatL K _ px =>
        match m with
        | Some n => pctx_nendm (Some (px_len px n `min` n)) K
        | None => px_end px = false ∧ pctx_nendm None K
        end
    | PConcatR _ K px =>
        match m with
        | Some n => pctx_nendm (Some (n - px_len px n)) K
        | None => px_end px = false ∧ pctx_nendm None K
        end
    | PSliceAt _ px _ K => px_end px = false ∧ pctx_nendm None K
    | @GPField _ _ 𝔄 _ _ u _ K la => ¬ (u && hnilb la && bool_decide (syn_kind 𝔄 = MKVtable)) ∧ pctx_nendm None K
    | PAsSlice n _ K => pctx_nendm (Some n) K
    | POpened _ _ _ K => pctx_nendm m K
    | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | PElem _ K | PAsArray _ _ _ K => pctx_nendm None K
    end.
  Notation pctx_nend K := (pctx_nendm None K).

  (** The last siblings of the field steps of structs with an unsized tail are [lty_pmok]
      ([ltys_tpmok]), and the context of the field of each union step has no split at
      [EndLength] in the region of the union ([pctx_nend]: no metadata there); from [lty_wf]
      below no shared reference. *)
  Fixpoint pctx_tpmok {𝔅 𝔄} (K: pctx 𝔅 𝔄) : Prop :=
    match K with
    | PHole => True
    | GPField _ u _ K la => ltys_tpmok u la ∧ pctx_tpmok K
    | PUnionF _ _ _ _ _ K => pctx_nend K ∧ pctx_tpmok K
    | GPOwn _ _ K | PSum _ _ _ _ K | PUniq _ K | PShr _ K | PResUniq _ K
    | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PAsSlice _ _ K | POpened _ _ _ K
    | PAsArray _ _ _ K | PSliceAt _ _ _ K => pctx_tpmok K
    end.

  (** The value [x] is of the variants of the sums of [K], has the valid entries of the valid
      fields of its unions, and has the lengths of its slice places (the slice and union
      steps being well-formed, [pctx_swf]). *)
  Fixpoint pctx_in {𝔅 𝔄} (K: pctx 𝔅 𝔄) : ~~𝔄 → Prop :=
    match K in pctx 𝔅 𝔄 return ~~𝔄 → Prop with
    | PHole => λ _, True
    | GPField _ _ _ K _ => λ x, pctx_in K (phd (psepr x))
    | GPOwn _ _ K | PShr _ K => λ x, pctx_in K x.2
    | PSum _ _ i _ K => λ x, match psum_proj i x with Some y => pctx_in K y | None => False end
    (* The valid entries are those of the valid fields. *)
    | PUnionF _ _ os i _ K => λ x, upat_p x.2 = uf_pat os i ∧
        match x.2 -!! i with Some y => pctx_in K y | None => False end
    | POpened _ _ _ K => pctx_in K
    | PUniq _ K | PResUniq _ K => λ x, pctx_in K (uniq_bor_current x)
    | PConcatL K r px => λ xs, px_ok px ∧ px_len px (length xs) ≤ length xs ∧ pctx_sstep K ∧ lty_pshape r ∧
        pctx_in K (take (px_len px (length xs)) xs)
    | PConcatR l K px => λ xs, px_ok px ∧ px_len px (length xs) ≤ length xs ∧ lty_pshape l ∧ pctx_sstep K ∧
        pctx_in K (drop (px_len px (length xs)) xs)
    | PElem w K => λ xs, length xs = 1 ∧ pctx_in K (hd w xs)
    | PAsSlice _ _ K => λ xs, pctx_sstep K ∧ pctx_in K (array_to_list xs)
    | PAsArray k _ w K => λ xs, length xs = k ∧ pctx_in K (parray_set k w xs)
    | PSliceAt _ px w K => λ xs, px_ok px ∧ px_len px 0 < length xs ∧ pctx_in K (nth (px_len px 0) xs w)
    end.

  (** The location of the hole (of size [n]), in a place at [l] with value [x]. *)
  Fixpoint pctx_thin_ptr {𝔅 𝔄} (K: pctx 𝔅 𝔄) (n: nat) : ~~𝔄 → thin_ptr → thin_ptr :=
    match K in pctx 𝔅 𝔄 return ~~𝔄 → thin_ptr → thin_ptr with
    | PHole => λ _ l, l
    | @GPField _ 𝔄lb 𝔄 𝔄la L u _ K _ => λ x l,
        pctx_thin_ptr K n (phd (psepr x)) (l +ₗ struct_goffset L u (𝔄lb ++ 𝔄 :: 𝔄la) (syn_pmeta x) (length 𝔄lb))
    | GPOwn _ _ K => λ x _, pctx_thin_ptr K n x.2 x.1.1
    | @PSum _ 𝔄l EL _ i w K => λ x l,
        pctx_thin_ptr K n (psum_proj_or i x w) (l +ₗ enum_offset EL 𝔄l i)
    | @PUnionF _ 𝔄l UL _ _ i w K => λ x l,
        pctx_thin_ptr K n (union_get i x w) (l +ₗ union_offset UL 𝔄l i)
    | POpened _ _ _ K => pctx_thin_ptr K n
    | PUniq _ K => λ x _, pctx_thin_ptr K n (uniq_bor_current x) (uniq_bor_thin_ptr x)
    | PShr _ K => λ x _, pctx_thin_ptr K n x.2 x.1
    | PResUniq _ K => λ x _, pctx_thin_ptr K n (uniq_bor_current x) (uniq_bor_thin_ptr x)
    | PConcatL K _ px => λ xs l, pctx_thin_ptr K n (take (px_len px (length xs)) xs) l
    | @PConcatR _ 𝔄' _ K px => λ xs l,
        pctx_thin_ptr K n (drop (px_len px (length xs)) xs) (l +ₗ (px_len px (length xs) * syn_bsize 𝔄')%nat)
    | PElem w K => λ xs l, pctx_thin_ptr K n (hd w xs) l
    | PAsSlice _ _ K => λ xs l, pctx_thin_ptr K n (array_to_list xs) l
    | PAsArray k _ w K => λ xs l, pctx_thin_ptr K n (parray_set k w xs) l
    | @PSliceAt _ 𝔄' _ px w K => λ xs l,
        pctx_thin_ptr K n (nth (px_len px 0) xs w) (l +ₗ (px_len px 0 * syn_bsize 𝔄')%nat)
    end.

  (** The number of laters of the hole, in a place with [m] laters. (Only meaningful
      on an owned path (below no reference), [PctxOwnedPath]; see [pctx_kind] otherwise.) *)
  Fixpoint pctx_mode {𝔅 𝔄} (K: pctx 𝔅 𝔄) (m: nat) : nat :=
    match K with
    | PHole => m
    | GPField _ _ _ K _ | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | POpened _ _ _ K => pctx_mode K m
    | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PAsSlice _ _ K | PAsArray _ _ _ K
    | PSliceAt _ _ _ K => pctx_mode K m
    | GPOwn _ _ K | PUniq _ K | PShr _ K | PResUniq _ K => pctx_mode K (m + 1)
    end.

  (** The depth of the hole, in a place at depth [d]. *)
  Fixpoint pctx_depth {𝔅 𝔄} (K: pctx 𝔅 𝔄) (d: nat) : nat :=
    match K with
    | PHole => d
    | GPField _ _ _ K _ | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | POpened _ _ _ K => pctx_depth K d
    | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PAsSlice _ _ K | PAsArray _ _ _ K
    | PSliceAt _ _ _ K => pctx_depth K d
    | GPOwn _ _ K | PUniq _ K | PShr _ K | PResUniq _ K => pctx_depth K (pred d)
    end.

  (** The pattern of the place, with pattern [p] at the hole. *)
  Fixpoint pctx_pat {𝔅 𝔄} (K: pctx 𝔅 𝔄) (p: lpat) : lpat :=
    match K with
    | PHole => p
    | GPField _ _ lb K la =>
        PatStruct (hcmap (λ _ lt, lty_pat lt) lb ++ pctx_pat K p :: hcmap (λ _ lt, lty_pat lt) la)
    | GPOwn _ _ K => PatOwn (pctx_pat K p)
    | PSum _ _ _ _ K => PatSum (pctx_pat K p)
    | PUnionF _ _ os i _ K => PatSum (PatStruct (<[fin_to_nat i := pctx_pat K p]> (usib_pats os)))
    | POpened _ κo κl K => PatOpened κo κl (pctx_pat K p)
    | PUniq _ K | PResUniq _ K => PatUniq (pctx_pat K p)
    | PShr _ _ => PatLeaf
    | PConcatL K r _ => PatStruct [pctx_pat K p; lty_pat r]
    | PConcatR l K _ => PatStruct [lty_pat l; pctx_pat K p]
    | PElem _ K | PAsSlice _ _ K | PAsArray _ _ _ K => PatStruct [pctx_pat K p]
    | PSliceAt lt0 _ _ K => PatStruct [lty_pat lt0; pctx_pat K p]
    end.

  (** The refinement of the place (at path [q], with current value [x] and blocking
      map [ζm]), with refinement [r] at the hole. *)
  Fixpoint pctx_rfn {𝔅 𝔄} (K: pctx 𝔅 𝔄) : ~~𝔄 → blk_map → lpath → prfn 𝔅 → prfn 𝔄 :=
    match K in pctx 𝔅 𝔄 return ~~𝔄 → blk_map → lpath → prfn 𝔅 → prfn 𝔄 with
    | PHole => λ _ _ _ r, r
    | @GPField _ 𝔄lb 𝔄 𝔄la _ _ lb K la => λ x ζm q r,
        inr (papp (Yl:=𝔄 :: 𝔄la) (fields_rfn ζm q lb 0 (psepl x))
          (pctx_rfn K (phd (psepr x)) ζm (fcode (length 𝔄lb) ++ q) r -::
           fields_rfn ζm q la (S (length 𝔄lb)) (ptl (psepr x))))
    | GPOwn _ _ K => λ x ζm q r, inr (x.1.1, x.1.2, pctx_rfn K x.2 ζm (false :: q) r)
    | PSum _ _ i _ K => λ x ζm q r,
        match psum_proj i x with
        | Some y => prfn_sum i (pctx_rfn K y ζm (false :: q) r)
        | None => prfn_dummy x
        end
    (* An unfolded union: its chunks, the refinements of the siblings and the refinement of
       the field [i] (if the valid entries are those of the valid fields). *)
    | PUnionF _ _ os i w K => λ x ζm q r,
        if decide (upat_p x.2 = uf_pat os i) then
          inr (x.1, pset (uentries_rfn os ζm q x.2) i
            (Some (pctx_rfn K (union_get i x w) ζm (fcode i ++ q) r)))
        else prfn_dummy x
    | POpened _ _ _ K => pctx_rfn K
    | PUniq _ K => λ x ζm q r,
        inr (uniq_bor_thin_ptr x, pctx_rfn K (uniq_bor_current x) ζm (false :: q) r, uniq_bor_ξi x)
    | PShr _ _ => λ x _ _ _, inl (PlaceIn x)
    | PResUniq _ K => λ x ζm q r,
        inr (uniq_bor_thin_ptr x, pctx_rfn K (uniq_bor_current x) ζm (false :: q) r, uniq_bor_ξi x)
    | PConcatL K lt2 px => λ xs ζm q r,
        inr (prfn_list (pctx_rfn K (take (px_len px (length xs)) xs) ζm (fcode 0 ++ q) r) ++
          prfn_list (lty_rfn lt2 (drop (px_len px (length xs)) xs) ζm (fcode 1 ++ q)))
    | PConcatR lt1 K px => λ xs ζm q r,
        inr (prfn_list (lty_rfn lt1 (take (px_len px (length xs)) xs) ζm (fcode 0 ++ q)) ++
          prfn_list (pctx_rfn K (drop (px_len px (length xs)) xs) ζm (fcode 1 ++ q) r))
    (* The other elements (of a slice of another length) keep their values, as in
       [lty_rfn]. *)
    | PElem _ K => λ xs ζm q r,
        match xs with
        | [] => inr []
        | x :: xs' => inr (pctx_rfn K x ζm (fcode 0 ++ q) r :: ((λ x, inl (PlaceIn x)) <$> xs'))
        end
    | PAsSlice n _ K => λ xs ζm q r,
        inr (parray_set n (pmap (G:=λ 𝔅, prfn 𝔅) (λ _ x, inl (PlaceIn x)) xs)
          (prfn_list (pctx_rfn K (array_to_list xs) ζm (fcode 0 ++ q) r)))
    (* The other elements (of a slice of another length) keep their values, as in
       [lty_rfn]. *)
    | PAsArray k _ w K => λ xs ζm q r,
        inr (arr_rfn k xs (pctx_rfn K (parray_set k w xs) ζm (fcode 0 ++ q) r))
    (* The focused element at the path of the element, as in [lty_rfn]. *)
    | PSliceAt lt0 px _ K => λ xs ζm q r,
        inr (imap (λ j x, if decide (j = px_len px 0) then pctx_rfn K x ζm (fcode j ++ q) r
          else lty_rfn lt0 x ζm (fcode j ++ q)) xs)
    end.

  (** ** The bytes recorded in the values of a place

      The bytes of a box value ([((l, bs), v)]) and the chunks of a union value ([(cs, os)])
      are those of memory ([prfn_den]). A write at the hole of [K] changes them in the boxes and
      unions above the hole, up to the nearest pointer above it ([pctx_bset]). *)

  (** The hole of [K] is in the region of the root of [K]: no pointer step. *)
  Fixpoint pctx_in_region {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool :=
    match K with
    | PHole => true
    | GPOwn _ _ _ | PUniq _ _ | PShr _ _ | PResUniq _ _ => false
    | GPField _ _ _ K _ | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | PConcatL K _ _ | PConcatR _ K _
    | PElem _ K | PAsSlice _ _ K | POpened _ _ _ K | PAsArray _ _ _ K | PSliceAt _ _ _ K => pctx_in_region K
    end.

  (** The offset of the hole in the region of the root of [K] (for [pctx_in_region K]), in a place
      of value [x]. *)
  Fixpoint pctx_hole_offset {𝔅 𝔄} (K: pctx 𝔅 𝔄) : ~~𝔄 → nat :=
    match K in pctx 𝔅 𝔄 return ~~𝔄 → nat with
    | PHole => λ _, 0%nat
    | @GPField _ 𝔄lb 𝔄 𝔄la L u _ K _ => λ x,
        (struct_goffset L u (𝔄lb ++ 𝔄 :: 𝔄la) (syn_pmeta x) (length 𝔄lb) + pctx_hole_offset K (phd (psepr x)))%nat
    | GPOwn _ _ _ | PUniq _ _ | PShr _ _ | PResUniq _ _ => λ _, 0%nat
    | @PSum _ 𝔄l EL _ i w K => λ x, (enum_offset EL 𝔄l i + pctx_hole_offset K (psum_proj_or i x w))%nat
    | @PUnionF _ 𝔄l UL _ _ i w K => λ x, (union_offset UL 𝔄l i + pctx_hole_offset K (union_get i x w))%nat
    | POpened _ _ _ K => pctx_hole_offset K
    | PConcatL K _ px => λ xs, pctx_hole_offset K (take (px_len px (length xs)) xs)
    | @PConcatR _ 𝔄' _ K px => λ xs,
        (px_len px (length xs) * syn_bsize 𝔄' + pctx_hole_offset K (drop (px_len px (length xs)) xs))%nat
    | PElem w K => λ xs, pctx_hole_offset K (hd w xs)
    | PAsSlice _ _ K => λ xs, pctx_hole_offset K (array_to_list xs)
    | PAsArray k _ w K => λ xs, pctx_hole_offset K (parray_set k w xs)
    | @PSliceAt _ 𝔄' _ px w K => λ xs,
        (px_len px 0 * syn_bsize 𝔄' + pctx_hole_offset K (nth (px_len px 0) xs w))%nat
    end.

  (** [pctx_bset K x o fb]: the bytes [fb] at the offset [o] of the hole written into the box
      and the unions above the hole, up to the nearest pointer above it; the values are not
      changed. *)
  Fixpoint pctx_bset {𝔅 𝔄} (K: pctx 𝔅 𝔄) : ~~𝔄 → nat → list fbyte → ~~𝔄 :=
    match K in pctx 𝔅 𝔄 return ~~𝔄 → nat → list fbyte → ~~𝔄 with
    | PHole => λ x _ _, x
    | @GPField _ 𝔄lb 𝔄 𝔄la _ _ _ K _ => λ x o fb,
        papp (Xl:=𝔄lb) (Yl:=𝔄 :: 𝔄la) (psepl x) (pctx_bset K (phd (psepr x)) o fb -:: ptl (psepr x))
    | GPOwn _ _ K => λ x o fb,
        ((x.1.1, if pctx_in_region K then list_inserts (pctx_hole_offset K x.2 + o) fb x.1.2 else x.1.2),
         pctx_bset K x.2 o fb)
    | PSum _ _ i _ K => λ x o fb,
        match psum_proj i x with Some y => pinj i (pctx_bset K y o fb) | None => x end
    | @PUnionF _ 𝔄l UL _ _ i _ K => λ x o fb,
        match x.2 -!! i with
        | Some y =>
            (if pctx_in_region K then
               union_merge_at (union_chs UL 𝔄l) x.1 (union_offset UL 𝔄l i + pctx_hole_offset K y + o) fb
             else x.1, pset x.2 i (Some (pctx_bset K y o fb)))
        | None => x
        end
    | PUniq _ K | PResUniq _ K => λ x o fb,
        uniq_bor_set_current x (pctx_bset K (uniq_bor_current x) o fb)
    | PShr _ _ => λ x _ _, x
    | PConcatL K _ px => λ xs o fb, pctx_bset K (take (px_len px (length xs)) xs) o fb ++ drop (px_len px (length xs)) xs
    | PConcatR _ K px => λ xs o fb, take (px_len px (length xs)) xs ++ pctx_bset K (drop (px_len px (length xs)) xs) o fb
    | PElem _ K => λ xs o fb, match xs with [] => [] | x :: xs' => pctx_bset K x o fb :: xs' end
    | PAsSlice n _ K => λ xs o fb, parray_set n xs (pctx_bset K (array_to_list xs) o fb)
    | POpened _ _ _ K => pctx_bset K
    | PAsArray k _ w K => λ xs o fb,
        if decide (length xs = k) then array_to_list (pctx_bset K (parray_set k w xs) o fb) else xs
    | PSliceAt _ px w K => λ xs o fb, <[px_len px 0 := pctx_bset K (nth (px_len px 0) xs w) o fb]> xs
    end.

  (** The bytes of the hole (of size [n]) recorded in the nearest box above it, if the hole
      is in the region of a box. *)
  Fixpoint pctx_bget {𝔅 𝔄} (K: pctx 𝔅 𝔄) (n: nat) : ~~𝔄 → option (list fbyte) :=
    match K in pctx 𝔅 𝔄 return ~~𝔄 → option (list fbyte) with
    | PHole => λ _, None
    | GPField _ _ _ K _ => λ x, pctx_bget K n (phd (psepr x))
    | GPOwn _ _ K => λ x,
        if pctx_in_region K then Some (list_slice (pctx_hole_offset K x.2) n x.1.2) else pctx_bget K n x.2
    | PSum _ _ i w K => λ x, pctx_bget K n (psum_proj_or i x w)
    | PUnionF _ _ _ i w K => λ x, pctx_bget K n (union_get i x w)
    | PUniq _ K | PResUniq _ K => λ x, pctx_bget K n (uniq_bor_current x)
    | PShr _ _ => λ _, None
    | PConcatL K _ px => λ xs, pctx_bget K n (take (px_len px (length xs)) xs)
    | PConcatR _ K px => λ xs, pctx_bget K n (drop (px_len px (length xs)) xs)
    | PElem w K => λ xs, pctx_bget K n (hd w xs)
    | PAsSlice _ _ K => λ xs, pctx_bget K n (array_to_list xs)
    | POpened _ _ _ K => pctx_bget K n
    | PAsArray k _ w K => λ xs, pctx_bget K n (parray_set k w xs)
    | PSliceAt _ px w K => λ xs, pctx_bget K n (nth (px_len px 0) xs w)
    end.

  (** A write of the value [y] with the bytes [fb] at the hole. *)
  Definition pctx_wset {𝔅 𝔄} (K: pctx 𝔅 𝔄) (x: ~~𝔄) (y: ~~𝔅) (fb: list fbyte) : ~~𝔄 :=
    pctx_bset K (pctx_set K x y) 0 fb.


  (** ** The metadata of a refinement ([prfn_pmeta])

      A refinement has the metadata of its value (for a slice, its length): for every place
      type whose slice places have the length of their values ([lty_pmok]: a leaf, or a slice
      place type, [lty_sshape]), and for every context below which the hole is not a whole
      slice ([pctx_swf]), whatever the hole. *)

  (** The metadata of the refinements of fields. *)
  Definition prfns_pmeta {𝔄l} (rs: plist (λ 𝔅, prfn 𝔅) 𝔄l) : list ptr_meta :=
    plist_to_list (pmap (G:=λ _, ptr_meta) (λ _ r, prfn_pmeta r) rs).

  Lemma prfns_pmeta_cons {𝔄 𝔄l} (r: prfn 𝔄) (rs: plist (λ 𝔅, prfn 𝔅) 𝔄l) :
    prfns_pmeta (𝔄l:=𝔄 :: 𝔄l) (r -:: rs) = prfn_pmeta r :: prfns_pmeta rs.
  Proof. done. Qed.

  Lemma prfns_pmeta_app {𝔄l 𝔅l} (rs: plist (λ 𝔅, prfn 𝔅) 𝔄l) (rs': plist (λ 𝔅, prfn 𝔅) 𝔅l) :
    prfns_pmeta (papp rs rs') = prfns_pmeta rs ++ prfns_pmeta rs'.
  Proof.
    induction 𝔄l as [|𝔄 𝔄l IH]; [done|]. destruct rs as [r rs].
    change (prfn_pmeta r :: prfns_pmeta (papp rs rs') = prfn_pmeta r :: prfns_pmeta rs ++ prfns_pmeta rs').
    by rewrite IH.
  Qed.

  Lemma prfn_pmeta_gstruct {L u 𝔄l} (rs: plist (λ 𝔅, prfn 𝔅) 𝔄l) :
    prfn_pmeta (𝔄:=gstructₛ L u 𝔄l) (inr rs) =
      if u then default PMThin (last (prfns_pmeta rs)) else PMThin.
  Proof.
    rewrite /prfn_pmeta /=. destruct u; [|done]. do 2 f_equal.
    rewrite /prfns_pmeta. induction 𝔄l as [|𝔄 𝔄l IH]; [done|]. destruct rs as [r rs].
    simpl. f_equal. apply IH.
  Qed.

  Lemma lty_sshape_pmok {𝔄} (lt: lty 𝔄) : lty_sshape lt → lty_pmok lt.
  Proof. destruct lt; try done. intros [??]. split; by apply lty_sshape_pshape. Qed.

  Lemma lty_ushapeb_pmok {𝔄} (lt: lty 𝔄) : lty_ushapeb lt = true → lty_pmok lt.
  Proof.
    destruct lt; try (by intros ?%lty_sshapeb_sshape; apply lty_sshape_pmok).
    simpl. destruct u; [|done]. simpl. clear. induction lts as [|?? lt lts IH]; [done|].
    destruct lts; [|exact IH]. intros ?%lty_sshapeb_sshape. by apply lty_sshape_pmok.
  Qed.

  Lemma lty_rfn_pmeta {𝔄} (lt: lty 𝔄) x ζm q :
    lty_pmok lt → prfn_pmeta (lty_rfn lt x ζm q) = syn_pmeta x.
  Proof.
    revert x ζm q.
    induction 𝔄, lt as [| | | |𝔄l L u lts IH|𝔄 ltc α IHc| | | | | | | | | |𝔄l UL tyl lts IH|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX] using lty_ind'; intros x ζm q;
      try (by apply IHc);
      try (intros _; by rewrite /= prfn_pmeta_inl ?blk_rfn_wit);
      try (intros _; by rewrite /prfn_pmeta /=);
      try (intros _; match goal with |- prfn_pmeta (lty_rfn ?lt _ _ _) = _ =>
        have Hs' : lty_sshape lt by done end);
      try (by rewrite (lty_rfn_sshape _ x ζm q Hs') prfn_pmeta_slice length_lty_rfn_sshape).
    2:{ intros [H1 H2]. cbn [lty_rfn].
        rewrite prfn_pmeta_slice length_app !length_lty_rfn_pshape // -length_app take_drop //. }
    2: { intros Hp. by apply IHo. }
    2: { intros _. by rewrite /= prfn_pmeta_slice length_arr_rfn. }
    rewrite lty_pmok_struct /= prfn_pmeta_gstruct. destruct u; [|done].
    change (ltys_lpmok lts → default PMThin (last (prfns_pmeta (fields_rfn ζm q lts 0 x))) =
      default PMThin (last (fields_pmeta x))).
    generalize 0%nat. induction IH as [|𝔅 𝔅l lt lts Hlt _ IH']; [done|].
    intros j Hp. destruct x as [y x].
    change (default PMThin (last (prfn_pmeta (lty_rfn lt y ζm (fcode j ++ q)) ::
      prfns_pmeta (fields_rfn ζm q lts (S j) x))) =
      default PMThin (last (syn_pmeta y :: fields_pmeta x))).
    destruct lts as [|lt' lts'].
    - destruct x. simpl. by rewrite Hlt.
    - destruct x as [y' x']. move: (IH' (y' -:: x') (S j) Hp). simpl. done.
  Qed.

  (** A part of a split slice in [Owned] mode at the refinement of its shape is a slice place
      type or a leaf of current values (the other leaves are [False] at a structured
      refinement, and a shared-blocked compound slice place is one of [lty_ushapeb]). *)
  Local Lemma ltype_own_part_gen {iv: bool} {𝔄} (lt: lty 𝔄) :
    match 𝔄 return lty 𝔄 → Prop with
    | sliceₛ _ => λ lt, ∀ o c v m p es d g tid l,
        ltype_own_ogcp o c v iv lt (Owned m) p (slice_join (lty_rshape lt) es) d g tid l -∗ ⌜lty_rpshape lt⌝
    | _ => λ _, True
    end lt.
  Proof.
    induction 𝔄, lt as [| | | | |𝔄 lt' α IH| | | | | |𝔄 ty|𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2| |𝔄l UL tyl lts IH|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX]
      using lty_ind'; try done; try (destruct 𝔄; done);
      try (destruct 𝔄; try done; iIntros (??????????) "_"; iPureIntro; done).
    - destruct 𝔄; try done. iIntros (o c v m p es d g tid l) "H". cbn [lty_rshape slice_join].
      by destruct v; destruct c; iDestruct "H" as "[]".
    - destruct 𝔄; try done. iIntros (o c v m p es d g tid l) "H".
      destruct (lty_ofty_case lt') as [[ty ->]|Ho]; [iPureIntro; done|].
      iDestruct (ltype_own_shrblk_sized with "H") as %Hs; [done|].
      destruct Hs as [Hs|Hs]; [by apply syn_sized_slice in Hs|].
      apply andb_prop in Hs as [_ Hs]. iPureIntro. simpl.
      apply lty_sshape_rpshape, lty_sshapeb_sshape. by rewrite -lty_ushapeb_slice.
    - simpl in IH1, IH2 |- *. iIntros (o c v m p es d g tid l) "(_ & H1 & H2)".
      iDestruct (IH1 with "H1") as %?. iDestruct (IH2 with "H2") as %?. iPureIntro. done.
    - destruct 𝔄; try done. simpl in IHo |- *. iIntros (o c v m p es d g tid l) "H".
      destruct c; [rewrite /opened_cnode|rewrite /opened_node; destruct p; try done];
        iDestruct "H" as "[_ H]"; by iApply IHo.
    - iIntros (??????????) "_". iPureIntro. done.
  Qed.

  (** The refinement of a place in [Owned] mode (at a fat position or not) has the metadata of
      its value. *)
  Lemma ltype_own_grfn_pmeta {iv: bool} {ob 𝔄} (lt: lty 𝔄) c v m p x ζm q d g tid l :
    ltype_own_ogcp ob c v iv lt (Owned m) p (lty_rfn lt x ζm q) d g tid l -∗
    ⌜prfn_pmeta (lty_rfn lt x ζm q) = syn_pmeta x⌝.
  Proof.
    revert iv c v m p x ζm q d g tid l.
    induction 𝔄, lt as [| | | |𝔄l L u lts IH| | | | | | | | |𝔄 lt1 lt2 px _ _| |𝔄l UL tyl lts IH|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX] using lty_ind';
      intros iv c v m p x ζm q d g tid l; iIntros "H";
      try (lazymatch goal with |- context [ShrBlocked ?lt _] =>
        let Ho := fresh "Ho" in let ty := fresh "ty" in destruct (lty_ofty_case lt) as [[ty ->]|Ho]; [iPureIntro; by rewrite /= prfn_pmeta_inl|];
        iDestruct (ltype_own_shrblk_sized with "H") as %Hs; [done|];
        iPureIntro; destruct Hs as [Hs|Hs]; [by rewrite prfn_pmeta_sized // syn_pmeta_sized|];
        apply andb_prop in Hs as [_ Hs]; cbn [lty_rfn]; by apply lty_rfn_pmeta, lty_ushapeb_pmok end);
      try (iPureIntro; by rewrite /= prfn_pmeta_inl);
      try (iPureIntro; apply lty_rfn_pmeta; done).
    - destruct u; [|iPureIntro; by rewrite lty_rfn_struct prfn_pmeta_gstruct].
      rewrite lty_rfn_struct prfn_pmeta_gstruct /=. iDestruct "H" as "[H _]".
      change (syn_pmeta x) with (default PMThin (last (fields_pmeta x))).
      iStopProof. match goal with |- context [tstruct_goffsets L 𝔄l ?pm] =>
        generalize (tstruct_goffsets L 𝔄l pm) end. generalize (pat_struct p) 0%nat.
      induction IH as [|𝔅 𝔅l lt lts Hlt _ IH']; intros ps j offsets; [by destruct v; iIntros|].
      destruct x as [y x]. destruct offsets as [|o offsets]; [by destruct v; iIntros "[]"|].
      destruct lts as [|lt' lts'].
      + destruct x. destruct v; iIntros "[H1 H2]";
          iDestruct (Hlt with "H1") as %Hp; iPureIntro; simpl; by rewrite Hp.
      + destruct v; iIntros "[H1 H2]"; iDestruct (IH' with "H2") as %Hp; iPureIntro; move: Hp;
          destruct x as [y1 x1]; simpl; done.
    - iAssert ⌜lty_rpshape lt1 ∧ lty_rpshape lt2⌝%I as %Hs.
      { iDestruct "H" as "(_ & H1 & H2)".
        have G1 := ltype_own_part_gen lt1; have G2 := ltype_own_part_gen lt2;
        simpl in G1, G2; iDestruct (G1 with "H1") as %?; iDestruct (G2 with "H2") as %?; done. }
      destruct Hs as [Hs1 Hs2]. iPureIntro. cbn [lty_rfn].
      rewrite prfn_pmeta_slice length_app !length_lty_rfn_rpshape // -length_app take_drop //.
    - simpl. destruct c; [rewrite /opened_cnode|rewrite /opened_node; destruct p; try done];
        iDestruct "H" as "[_ H]"; by iApply IHo.
  Qed.

  Local Lemma pctx_rfn_slen_gen {𝔅 𝔄} (K: pctx 𝔅 𝔄) :
    match 𝔄 return pctx 𝔅 𝔄 → Prop with
    | sliceₛ _ => λ K, pctx_sstep K → pctx_swf K → ∀ xs ζm q r,
        pctx_rfn K xs ζm q r = inr (prfn_list (pctx_rfn K xs ζm q r)) ∧
        length (prfn_list (pctx_rfn K xs ζm q r)) = length xs
    | _ => λ _, True
    end K.
  Proof.
    induction K as [| | | | | | |𝔅 𝔄 K IH r0 px|𝔅 𝔄 l0 K IH px|𝔅 𝔄 w K IH| | |? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄 ltS pxS wS K IH];
      try done; try (destruct 𝔄; done).
    - by destruct 𝔅.
    - simpl in IH |- *. intros _ (Hs & Hsh & Hw) xs ζm q r. split; [done|].
      rewrite length_app (proj2 (IH Hs Hw _ _ _ _)) length_lty_rfn_pshape //.
      by rewrite -length_app take_drop.
    - simpl in IH |- *. intros _ (Hsh & Hs & Hw) xs ζm q r. split; [done|].
      rewrite length_app (proj2 (IH Hs Hw _ _ _ _)) length_lty_rfn_pshape //.
      by rewrite -length_app take_drop.
    - intros _ _ [|x xs] ζm q r; [done|]. split; [done|]. by rewrite /= length_fmap.
    - intros _ _ xs ζm q r. split; [done|]. apply length_arr_rfn.
    - intros _ _ xs ζm q r. split; [done|]. by rewrite /= length_imap.
  Qed.

  (** The metadata of the refinement of a plugged place, given the metadata [pm] of the
      refinement of the hole ([pctx_rfn_rpmeta]): the value's, but along the tails of
      structs with an unsized tail, which have the metadata of their last field
      ([design_docs/layout-meta-and-slices.md], §13.4). *)
  Fixpoint pctx_rpmeta {𝔅 𝔄} (K: pctx 𝔅 𝔄) : ~~𝔄 → ptr_meta → ptr_meta :=
    match K in pctx 𝔅 𝔄 return ~~𝔄 → ptr_meta → ptr_meta with
    | PHole => λ _ pm, pm
    | GPField _ u _ K _ => λ x pm,
        if u then default (pctx_rpmeta K (phd (psepr x)) pm) (last (fields_pmeta (ptl (psepr x))))
        else PMThin
    | POpened _ _ _ K => pctx_rpmeta K
    | _ => λ x _, syn_pmeta x
    end.

  (** The last of the refinements of the fields [la] (if any) has the metadata of the last of
      the values. *)
  Lemma ltys_lpmok_last {𝔄l} (la: hlist lty 𝔄l) ζm q j xa :
    ltys_lpmok la → last (prfns_pmeta (fields_rfn ζm q la j xa)) = last (fields_pmeta xa).
  Proof.
    induction la as [|𝔅 𝔅l lt la IH] in j, xa |- *; [done|]. intros Hp. destruct xa as [y xa].
    destruct la as [|lt' la'].
    - destruct xa. simpl in *. by rewrite lty_rfn_pmeta.
    - destruct xa as [y' xa']. move: (IH (S j) (y' -:: xa') Hp). simpl. done.
  Qed.

  Lemma pctx_rfn_rpmeta {𝔅 𝔄} (K: pctx 𝔅 𝔄) x ζm q r :
    pctx_swf K → pctx_tpmok K →
    prfn_pmeta (pctx_rfn K x ζm q r) = pctx_rpmeta K x (prfn_pmeta r).
  Proof.
    revert x ζm q. induction K; intros x ζm q Hw Ht; try done; try (rewrite /prfn_pmeta /=; done);
      try (match goal with |- prfn_pmeta (pctx_rfn (POpened _ _ _ _) _ _ _ _) = _ =>
        simpl in *; by apply IHK end);
      try (match goal with |- prfn_pmeta (pctx_rfn ?K' _ _ _ _) = _ =>
        have H' := pctx_rfn_slen_gen K';
        change (pctx_sstep K' → pctx_swf K' → ∀ xs ζm q r,
          pctx_rfn K' xs ζm q r = inr (prfn_list (pctx_rfn K' xs ζm q r)) ∧
          length (prfn_list (pctx_rfn K' xs ζm q r)) = length xs) in H' end;
      by rewrite (proj1 (H' I Hw x ζm q r)) prfn_pmeta_slice (proj2 (H' I Hw x ζm q r))).
    rewrite /= prfn_pmeta_gstruct. destruct u; [|done]. destruct Ht as [Hp Ht].
    rewrite prfns_pmeta_app prfns_pmeta_cons last_app last_cons IHK //.
    rewrite ltys_lpmok_last //. by destruct (last (fields_pmeta (ptl (psepr x)))).
  Qed.


  (** Below a nonempty context which is not a field step of a struct with an unsized tail,
      the refinement has the metadata of the value, whatever the hole. *)
  Definition pctx_ntail {𝔅 𝔄} (K: pctx 𝔅 𝔄) : Prop :=
    match K with GPField _ u _ _ _ => u = false | POpened _ _ _ _ => False | _ => True end.

  (** The receipts of the blocked leaves outside the hole ([lty_num_receipts]), and the values of
      [e] and [mm] at the hole. *)
  Fixpoint pctx_nrc {𝔅 𝔄} (K: pctx 𝔅 𝔄) (e mm: nat) : nat :=
    match K with
    | PHole => 0
    | GPField _ _ lb K la =>
        hsum (λ _ lt, lty_num_receipts lt e mm) lb + pctx_nrc K e mm +
          hsum (λ _ lt, lty_num_receipts lt e mm) la
    | GPOwn _ _ K => pctx_nrc K e (S mm)
    | PSum _ _ _ _ K | POpened _ _ _ K => pctx_nrc K e mm
    | PUnionF _ _ os i _ K =>
        hsum (λ _ ol, match ol with Some lt => lty_num_receipts lt e mm | None => 0 end)
          (hlist_set os i None) + pctx_nrc K e mm
    | PShr _ K => pctx_nrc K e (S mm)
    | PUniq _ K | PResUniq _ K => pctx_nrc K (e + mm + 1) 0
    | PConcatL K r _ => pctx_nrc K e mm + lty_num_receipts r e mm
    | PConcatR l K _ => lty_num_receipts l e mm + pctx_nrc K e mm
    | PElem _ K | PAsSlice _ _ K | PAsArray _ _ _ K => pctx_nrc K e mm
    (* The other elements: one batch for the column ([lty_ncol]). *)
    | PSliceAt lt0 _ _ K => lty_ncol lt0 e mm + pctx_nrc K e mm
    end.

  Fixpoint pctx_ne {𝔅 𝔄} (K: pctx 𝔅 𝔄) (e mm: nat) : nat :=
    match K with
    | PHole => e
    | GPField _ _ _ K _ | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | POpened _ _ _ K => pctx_ne K e mm
    | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PAsSlice _ _ K | PAsArray _ _ _ K
    | PSliceAt _ _ _ K => pctx_ne K e mm
    | GPOwn _ _ K | PShr _ K => pctx_ne K e (S mm)
    | PUniq _ K | PResUniq _ K => pctx_ne K (e + mm + 1) 0
    end.

  Fixpoint pctx_nmm {𝔅 𝔄} (K: pctx 𝔅 𝔄) (e mm: nat) : nat :=
    match K with
    | PHole => mm
    | GPField _ _ _ K _ | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | POpened _ _ _ K => pctx_nmm K e mm
    | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PAsSlice _ _ K | PAsArray _ _ _ K
    | PSliceAt _ _ _ K => pctx_nmm K e mm
    | GPOwn _ _ K | PShr _ K => pctx_nmm K e (S mm)
    | PUniq _ K | PResUniq _ K => pctx_nmm K (e + mm + 1) 0
    end.

  (** The slice steps of the path and the struct tails on it are well-formed ([pctx_swf],
      [pctx_tpmok]): the condition of the interpretation of plugged places and of their
      refinements, below no shared reference. It follows from the well-formedness of the place
      ([pctx_swf_of_wf] in [typing/lty_wf.v]). *)
  Class PctxSwf {𝔅 𝔄} (K: pctx 𝔅 𝔄) : Prop := pctx_swf_tpmok : pctx_swf K ∧ pctx_tpmok K.

  Lemma pctx_swf_c {𝔅 𝔄} (K: pctx 𝔅 𝔄) : PctxSwf K → pctx_swf K.
  Proof. by intros [??]. Qed.
  Lemma pctx_tpmok_c {𝔅 𝔄} (K: pctx 𝔅 𝔄) : PctxSwf K → pctx_tpmok K.
  Proof. by intros [??]. Qed.

  Global Instance pctx_swf_hole {𝔅} : PctxSwf (PHole (𝔅:=𝔅)).
  Proof. done. Qed.
  Lemma pctx_swf_field {𝔅 𝔄lb 𝔄 𝔄la} L u (lb: hlist lty 𝔄lb) (K: pctx 𝔅 𝔄) (la: hlist lty 𝔄la) :
    ltys_tpmok u la → PctxSwf K → PctxSwf (GPField L u lb K la).
  Proof. intros ? [??]. done. Qed.
  Global Instance pctx_swf_own {𝔅 𝔄'} b n (K: pctx 𝔅 𝔄') : PctxSwf K → PctxSwf (GPOwn b n K).
  Proof. done. Qed.
  Global Instance pctx_swf_uniq {𝔅 𝔄'} κ (K: pctx 𝔅 𝔄') : PctxSwf K → PctxSwf (PUniq κ K).
  Proof. done. Qed.
  Global Instance pctx_swf_shr {𝔅 𝔄'} κ (K: pctx 𝔅 𝔄') : PctxSwf K → PctxSwf (PShr κ K).
  Proof. done. Qed.
  Global Instance pctx_swf_res_uniq {𝔅 𝔄'} κ (K: pctx 𝔅 𝔄') : PctxSwf K → PctxSwf (PResUniq κ K).
  Proof. done. Qed.
  Global Instance pctx_swf_sum {EL 𝔅 𝔄l} (tyl: typel 𝔄l) i w (K: pctx 𝔅 (𝔄l !!ₗ i)) :
    PctxSwf K → PctxSwf (PSum EL tyl i w K).
  Proof. done. Qed.
  Global Instance pctx_swf_union {UL 𝔅 𝔄l} (tyl: typel 𝔄l) os i w (K: pctx 𝔅 (𝔄l !!ₗ i)) :
    pctx_nend K → PctxSwf K → PctxSwf (PUnionF UL tyl os i w K).
  Proof. intros ? [??]. done. Qed.
  Global Instance pctx_swf_opened {𝔅 𝔄} (ty: type 𝔄) κo κl (K: pctx 𝔅 𝔄) :
    PctxSwf K → PctxSwf (POpened ty κo κl K).
  Proof. done. Qed.
  Global Instance pctx_swf_sliceat {𝔅 𝔄} lt px w (K: pctx 𝔅 𝔄) :
    PctxSwf K → PctxSwf (PSliceAt lt px w K).
  Proof. done. Qed.
  Global Instance pctx_swf_elem {𝔅 𝔄} w (K: pctx 𝔅 𝔄) : PctxSwf K → PctxSwf (PElem w K).
  Proof. done. Qed.
  Global Instance pctx_swf_concat_l {𝔅 𝔄} (K: pctx 𝔅 (sliceₛ 𝔄)) r px :
    pctx_sstep K → lty_pshape r → PctxSwf K → PctxSwf (PConcatL K r px).
  Proof. intros ?? [??]. done. Qed.
  Global Instance pctx_swf_concat_r {𝔅 𝔄} l (K: pctx 𝔅 (sliceₛ 𝔄)) px :
    lty_pshape l → pctx_sstep K → PctxSwf K → PctxSwf (PConcatR l K px).
  Proof. intros ?? [??]. done. Qed.
  Global Instance pctx_swf_asslice {𝔅 𝔄} n `{!ArrayLen n} ty (K: pctx 𝔅 (sliceₛ 𝔄)) :
    pctx_sstep K → PctxSwf K → PctxSwf (PAsSlice n ty K).
  Proof. intros ? [??]. done. Qed.

  (** ** Basic laws *)

  (** Lists at an index (the focused element of [PSliceAt]). *)
  Lemma nth_list_insert {A} (xs: list A) k v w : k < length xs → nth k (<[k := v]> xs) w = v.
  Proof. intros Hk. by rewrite nth_lookup list_lookup_insert. Qed.
  Lemma nth_list_insert_ne {A} (xs: list A) j k v w : j ≠ k → nth j (<[k := v]> xs) w = nth j xs w.
  Proof. intros Hjk. by rewrite !nth_lookup list_lookup_insert_ne. Qed.
  Lemma imap_list_insert {A B} (f: nat → A → B) (L: list A) i x :
    imap f (<[i := x]> L) = <[i := f i x]> (imap f L).
  Proof. induction L as [|y L IH] in i, f |- *; destruct i; simpl; rewrite ?IH; done. Qed.
  Lemma nth_lookup_lt {A} (xs: list A) k w : k < length xs → xs !! k = Some (nth k xs w).
  Proof.
    intros Hk. destruct (lookup_lt_is_Some_2 xs k Hk) as [x Hx].
    by rewrite (nth_lookup_Some _ _ _ _ Hx).
  Qed.
  (** Two maps that differ only at the index [k]. *)
  Lemma imap_insert_at {A B} (f g: nat → A → B) (xs: list A) k w :
    k < length xs → (∀ j x, j ≠ k → g j x = f j x) →
    imap g xs = <[k := g k (nth k xs w)]> (imap f xs).
  Proof.
    intros Hk Hfg. apply list_eq=> j. rewrite list_lookup_imap.
    destruct (decide (j = k)) as [->|Hj].
    - rewrite list_lookup_insert; [|by rewrite length_imap]. by rewrite (nth_lookup_lt xs k w Hk).
    - rewrite list_lookup_insert_ne // list_lookup_imap. destruct (xs !! j); simpl; [by rewrite Hfg|done].
  Qed.
  Lemma list_insert_nth_id {A} (xs: list A) k w : k < length xs → <[k := nth k xs w]> xs = xs.
  Proof.
    intros Hk. destruct (lookup_lt_is_Some_2 xs k Hk) as [x Hx].
    rewrite (nth_lookup_Some _ _ _ _ Hx). by apply list_insert_id.
  Qed.

  (** Setting the hole of a well-formed slice place keeps its length. *)
  Local Lemma pctx_set_length_gen {𝔅 𝔄} (K: pctx 𝔅 𝔄) :
    match 𝔄 return pctx 𝔅 𝔄 → Prop with
    | sliceₛ _ => λ K, pctx_sstep K → ∀ xs y, pctx_in K xs → length (pctx_set K xs y) = length xs
    | _ => λ _, True
    end K.
  Proof.
    induction K; try done; [by destruct 𝔅| | | |destruct 𝔄; try done; by intros []| |].
    - intros _ xs y (_ & Hk & Hs & _ & Hin). simpl in IHK.
      rewrite /= length_app IHK // -length_app take_drop //.
    - intros _ xs y (_ & Hk & _ & Hs & Hin). simpl in IHK.
      rewrite /= length_app IHK // -length_app take_drop //.
    - intros _ xs y [Hl _]. destruct xs as [|x xs]; [done|]. done.
    - intros _ xs y _. apply length_take_pad', length_array_to_list.
    - intros _ xs y _. by rewrite /= length_insert.
  Qed.

  Lemma pctx_set_length {𝔅 𝔄} (K: pctx 𝔅 (sliceₛ 𝔄)) xs y :
    pctx_sstep K → pctx_in K xs → length (pctx_set K xs y) = length xs.
  Proof. intros ??. by apply (pctx_set_length_gen K). Qed.

  (** The length of a split slice after a set in one of its parts. *)
  Lemma length_set_take_drop {𝔅 𝔄} (K: pctx 𝔅 (sliceₛ 𝔄)) n xs y :
    pctx_sstep K → pctx_in K (take n xs) → length (pctx_set K (take n xs) y ++ drop n xs) = length xs.
  Proof. intros ??. by rewrite length_app pctx_set_length // -length_app take_drop. Qed.
  Lemma length_take_set_drop {𝔅 𝔄} (K: pctx 𝔅 (sliceₛ 𝔄)) n xs y :
    pctx_sstep K → pctx_in K (drop n xs) → length (take n xs ++ pctx_set K (drop n xs) y) = length xs.
  Proof. intros ??. by rewrite length_app pctx_set_length // -length_app take_drop. Qed.

  (** The root of a context is sized if its hole is, unless its first step is a slice step (the
      only unsized types are the slices, the cells of slices and the structs with an unsized
      tail, [syn_unsized]). *)
  Lemma pctx_root_sized {𝔅 𝔄} (K: pctx 𝔅 𝔄) :
    syn_sized 𝔅 → ¬ pctx_sstep K → pctx_ntail K → syn_sized 𝔄.
  Proof.
    intros Hs Hn Ht. destruct (decide (syn_sized 𝔄)) as [|Hu]; [done|exfalso].
    destruct K; simpl in Hn, Ht; try subst; try done;
      destruct (syn_unsized _ Hu) as [[? ?]|[[? ?]|[(? & ? & ? & ?)|[[? ?]|[? ?]]]]]; done.
  Qed.

  Lemma pctx_no_sum_sstep {𝔅 𝔄} (K: pctx 𝔅 𝔄) : pctx_no_sum K → ¬ pctx_sstep K.
  Proof. destruct K; simpl; tauto. Qed.
  Lemma pctx_no_sum_ntail {𝔅 𝔄} (K: pctx 𝔅 𝔄) : pctx_no_sum K → pctx_ntail K.
  Proof. destruct K; simpl; try done. by destruct u. Qed.

  Lemma fields_pmeta_app {𝔄l 𝔅l} (a: plist (~~) 𝔄l) (b: plist (~~) 𝔅l) :
    fields_pmeta (papp a b) = fields_pmeta a ++ fields_pmeta b.
  Proof. rewrite /fields_pmeta. induction 𝔄l as [|𝔄 𝔄l IH]; [done|]. destruct a. simpl. f_equal. apply IH. Qed.
  Lemma fields_pmeta_cons {𝔄 𝔄l} (a: ~~𝔄) (b: plist (~~) 𝔄l) :
    fields_pmeta (𝔄l:=𝔄 :: 𝔄l) (a -:: b) = syn_pmeta a :: fields_pmeta b.
  Proof. done. Qed.

  (** Setting the hole to a value of the same metadata keeps the metadata of the value (a
      nonempty context of a slice is a path of slice steps, [pctx_in]). *)
  Lemma pctx_set_pmeta {𝔅 𝔄} (K: pctx 𝔅 𝔄) x y :
    pctx_in K x → syn_pmeta y = syn_pmeta (pctx_get K x) →
    syn_pmeta (pctx_set K x y) = syn_pmeta x.
  Proof.
    revert x y. induction K; intros x y Hin Hy; [exact Hy|..]; try done;
      try (apply (f_equal PMLen), pctx_set_length; done).
    2: { simpl in *. by apply IHK. }
    destruct u; [|done]. simpl in Hin, Hy.
    change (default PMThin (last (fields_pmeta (pctx_set (GPField L true lb K la) x y))) =
      default PMThin (last (fields_pmeta x))).
    destruct (papp_ex x) as (xb & [x0 xa] & ->). rewrite /= papp_sepl papp_sepr /= in Hin Hy |- *.
    rewrite !fields_pmeta_app !fields_pmeta_cons.
    rewrite !last_app !last_cons. destruct (last (fields_pmeta xa)); [done|].
    simpl. by rewrite IHK.
  Qed.

  Lemma pctx_get_set {𝔅 𝔄} (K: pctx 𝔅 𝔄) x y : pctx_in K x → pctx_get K (pctx_set K x y) = y.
  Proof.
    induction K in x, y |- *; simpl.
    - done.
    - intros. by rewrite papp_sepr /= IHK.
    - intros. by rewrite IHK.
    - intros Hin. rewrite psum_proj_or_pinj IHK //. rewrite /psum_proj_or.
      by destruct (psum_proj i x).
    - intros. by rewrite uniq_bor_current_set IHK.
    - intros. by rewrite IHK.
    - intros. by rewrite uniq_bor_current_set IHK.
    - intros (? & ? & Hs & ? & Hin). rewrite length_set_take_drop // take_app_length' ?IHK //.
      rewrite pctx_set_length // length_take_le //.
    - intros (? & ? & ? & Hs & Hin). rewrite length_take_set_drop // drop_app_length' ?IHK //.
      rewrite length_take_le //.
    - intros [? Hin]. by rewrite IHK.
    - intros [Hs Hin]. rewrite !array_to_list_parray parray_to_list_set ?IHK //.
      by rewrite pctx_set_length // length_array_to_list.
    - intros (_ & Hin). rewrite union_get_put IHK //. rewrite /union_get. by case_match.
    - intros. by apply IHK.
    - intros [Hl Hin]. by rewrite take_pad_eq ?length_array_to_list // parray_set_array_to_list IHK.
    - intros (_ & Hk & Hin). by rewrite nth_list_insert // IHK.
  Qed.

  (** ** Insertions and fills of masks and bytes (for the plug laws of the masks) *)

  Lemma list_inserts_twice {A} i (k k': list A) l :
    length k' = length k → list_inserts i k' (list_inserts i k l) = list_inserts i k' l.
  Proof.
    intros Hl. apply list_eq=> j.
    destruct (decide (j < length l)) as [Hj|Hj]; last first.
    { rewrite !lookup_ge_None_2 //; rewrite ?length_inserts; lia. }
    destruct (decide (i ≤ j < i + length k')) as [Hin|Hout].
    - rewrite !list_lookup_inserts //; rewrite ?length_inserts; lia.
    - destruct (decide (j < i)).
      + rewrite !list_lookup_inserts_lt //.
      + rewrite !list_lookup_inserts_ge //; lia.
  Qed.

  Lemma list_lookup_inserts_out {A} o (k l: list A) n :
    ¬ (o ≤ n < o + length k) → list_inserts o k l !! n = l !! n.
  Proof.
    intros Ho. destruct (decide (n < o)); [by rewrite list_lookup_inserts_lt|].
    rewrite list_lookup_inserts_ge //. lia.
  Qed.

  Lemma list_inserts_comm {A} i j (k1 k2: list A) l :
    i + length k1 ≤ j ∨ j + length k2 ≤ i →
    list_inserts i k1 (list_inserts j k2 l) = list_inserts j k2 (list_inserts i k1 l).
  Proof.
    intros Hd. apply list_eq=> n.
    destruct (decide (n < length l)) as [Hn|Hn]; last first.
    { rewrite !lookup_ge_None_2 //; rewrite ?length_inserts; lia. }
    destruct (decide (i ≤ n < i + length k1)) as [H1|H1].
    - rewrite list_lookup_inserts; [|lia|by rewrite length_inserts].
      rewrite list_lookup_inserts_out; [|lia]. rewrite list_lookup_inserts //; lia.
    - rewrite (list_lookup_inserts_out i k1); [|done].
      destruct (decide (j ≤ n < j + length k2)) as [H2|H2].
      + rewrite list_lookup_inserts; [|lia|done].
        rewrite list_lookup_inserts; [|lia|by rewrite length_inserts]. done.
      + rewrite !list_lookup_inserts_out //.
  Qed.

  Lemma fill_fields_replace {A} (ins: list (nat * list A)) k o (mk mk': list A) base :
    ins !! k = Some (o, mk) → length mk' = length mk →
    (∀ j o' m', j < k → ins !! j = Some (o', m') → o' + length m' ≤ o ∨ o + length mk ≤ o') →
    fill_fields (<[k:=(o, mk')]> ins) base = list_inserts o mk' (fill_fields ins base).
  Proof.
    revert k. induction ins as [|[o0 m0] ins IH]; intros k Hk Hl Hd; [done|].
    destruct k as [|k]; simpl in Hk.
    - injection Hk as <- <-. rewrite /fill_fields /=. by rewrite list_inserts_twice.
    - rewrite /fill_fields /= -/(fill_fields _ _) (IH k) //.
      + apply list_inserts_comm. have := Hd 0%nat o0 m0 ltac:(lia) eq_refl. lia.
      + intros j o' m' Hj Hj'. apply (Hd (S j)); [lia|done].
  Qed.

  (** Writing bytes keeps the length of a slice place. *)
  Local Lemma pctx_bset_length_gen {𝔅 𝔄} (K: pctx 𝔅 𝔄) :
    match 𝔄 return pctx 𝔅 𝔄 → Prop with
    | sliceₛ _ => λ K, ∀ xs o fb, length (pctx_bset K xs o fb) = length xs
    | _ => λ _, True
    end K.
  Proof.
    induction K; try done; [by destruct 𝔅| | | |destruct 𝔄; try done; by intros| |].
    - intros xs o fb. simpl in IHK. rewrite /= length_app IHK -length_app take_drop //.
    - intros xs o fb. simpl in IHK. rewrite /= length_app IHK -length_app take_drop //.
    - intros [|x xs] o fb; done.
    - intros xs o fb. simpl. case_decide; [by rewrite length_array_to_list|done].
    - intros xs o fb. by rewrite /= length_insert.
  Qed.

  Lemma pctx_bset_length {𝔅 𝔄} (K: pctx 𝔅 (sliceₛ 𝔄)) xs o fb :
    length (pctx_bset K xs o fb) = length xs.
  Proof. by apply (pctx_bset_length_gen K). Qed.
  Hint Rewrite @pctx_bset_length : plen_len.

  Lemma length_bset_take_drop {𝔅 𝔄} (K: pctx 𝔅 (sliceₛ 𝔄)) n xs o fb :
    length (pctx_bset K (take n xs) o fb ++ drop n xs) = length xs.
  Proof. by rewrite length_app pctx_bset_length -length_app take_drop. Qed.
  Lemma length_take_bset_drop {𝔅 𝔄} (K: pctx 𝔅 (sliceₛ 𝔄)) n xs o fb :
    length (take n xs ++ pctx_bset K (drop n xs) o fb) = length xs.
  Proof. by rewrite length_app pctx_bset_length -length_app take_drop. Qed.

  Lemma pctx_get_bset {𝔅 𝔄} (K: pctx 𝔅 𝔄) x o fb : pctx_get K (pctx_bset K x o fb) = pctx_get K x.
  Proof.
    induction K in x |- *; simpl.
    - done.
    - by rewrite papp_sepr /= IHK.
    - by rewrite IHK.
    - rewrite /psum_proj_or. destruct (psum_proj i x) as [y|] eqn:Hy; [|by rewrite Hy].
      by rewrite psum_proj_pinj IHK.
    - by rewrite uniq_bor_current_set IHK.
    - done.
    - by rewrite uniq_bor_current_set IHK.
    - change (list (~~𝔄)) in x. px_len_norm x. rewrite take_app take_ge; [|rewrite pctx_bset_length length_take; lia].
      rewrite (_ : take (_ - _) (drop _ _) = []) ?app_nil_r ?IHK //.
      rewrite pctx_bset_length length_take. destruct (decide (px_len px (length x) ≤ length x)).
      + by rewrite Nat.min_l // Nat.sub_diag.
      + rewrite (drop_ge x); [apply take_nil|lia].
    - change (list (~~𝔄)) in x. px_len_norm x. rewrite drop_app drop_ge ?length_take; [|lia]. simpl.
      destruct (decide (px_len px (length x) ≤ length x)).
      + rewrite Nat.min_l // Nat.sub_diag drop_0 IHK //.
      + rewrite (nil_length_inv (pctx_bset K (drop _ x) o fb));
          [|rewrite pctx_bset_length (drop_ge x) //; lia].
        rewrite drop_nil (drop_ge x) //. lia.
    - destruct x as [|y ys]; [done|]. by rewrite /= IHK.
    - rewrite array_to_list_parray parray_to_list_set ?IHK //.
      by rewrite pctx_bset_length length_array_to_list.
    - rewrite /union_get. destruct (x.2 -!! i) as [y|] eqn:Hy; [|by rewrite Hy].
      rewrite /= (pset_lookup (F:=λ 𝔄, option (~~𝔄))) /=. by rewrite IHK.
    - by apply IHK.
    - case_decide; [|done]. by rewrite parray_set_array_to_list IHK.
    - destruct (decide (px_len px 0 < length x)) as [Hk|Hk].
      + by rewrite nth_list_insert // IHK.
      + rewrite list_insert_ge; [done|by apply Nat.nlt_ge].
  Qed.

  Lemma pctx_set_get {𝔅 𝔄} (K: pctx 𝔅 𝔄) x : pctx_in K x → pctx_set K x (pctx_get K x) = x.
  Proof.
    induction K in x |- *; simpl;
      [by intros| |intros; by rewrite IHK // -surjective_pairing| | |
       intros; by rewrite IHK // -surjective_pairing| | | | | | |intros; by apply IHK| |].
    - intros Hin. rewrite IHK //.
      have -> : phd (psepr x) -:: ptl (psepr x) = psepr x by destruct (psepr x).
      apply psep_app.
    - rewrite /psum_proj_or. simpl.
      case_match eqn:Hs; [|intros []]. intros Hin.
      rewrite IHK //. by rewrite -(psum_proj_Some _ _ _ Hs).
    - intros. by rewrite IHK // uniq_bor_set_current_id.
    - intros. by rewrite IHK // uniq_bor_set_current_id.
    - intros (_ & _ & _ & _ & Hin). by rewrite IHK // take_drop.
    - intros (_ & _ & _ & _ & Hin). by rewrite IHK // take_drop.
    - intros [Hl Hin]. rewrite IHK //. destruct x as [|x0 [|]]; done.
    - intros [_ Hin]. by rewrite IHK // array_to_list_parray parray_set_to_list.
    - intros (_ & Hin). revert Hin. case_match eqn:Hs; [|done]. intros Hin.
      rewrite (union_get_Some _ _ _ _ Hs) IHK //. rewrite -{1}(union_get_Some i x _ w Hs).
      by eapply union_put_get.
    - intros [Hl Hin]. rewrite IHK // array_to_list_parray parray_to_list_set // -Hl take_drop //.
    - intros (_ & Hk & Hin). by rewrite IHK // list_insert_nth_id.
  Qed.

  Lemma pctx_mode_add {𝔅 𝔄} (K: pctx 𝔅 𝔄) m : pctx_mode K m = m + pctx_mode K 0.
  Proof.
    induction K in m |- *; simpl; [lia|done| |apply IHK| | | |apply IHK..];
      rewrite IHK (IHK (0 + 1)); lia.
  Qed.

  (** The depth of the hole decreases by one per owned pointer. *)
  Lemma pctx_depth_sub {𝔅 𝔄} (K: pctx 𝔅 𝔄) d : pctx_depth K d = d - pctx_mode K 0.
  Proof.
    induction K in d |- *; simpl; [lia|done| |apply IHK| | | |apply IHK..];
      rewrite IHK (pctx_mode_add K (0 + 1)); lia.
  Qed.

  Lemma pctx_path_app {𝔅 𝔄} (K: pctx 𝔅 𝔄) q : pctx_path K q = pctx_path K [] ++ q.
  Proof.
    induction K in q |- *; simpl; [done| | | | | | | | | | | |apply IHK| |].
    - rewrite IHK (IHK (fcode _ ++ [])) app_nil_r -app_assoc. done.
    - rewrite IHK (IHK [false]) -app_assoc. done.
    - rewrite IHK (IHK [false]) -app_assoc. done.
    - rewrite IHK (IHK [false]) -app_assoc. done.
    - rewrite IHK (IHK [false]) -app_assoc. done.
    - rewrite IHK (IHK [false]) -app_assoc. done.
    - rewrite IHK (IHK (_ :: _)) -app_assoc. done.
    - rewrite IHK (IHK (_ :: _)) -app_assoc. done.
    - rewrite IHK (IHK (_ :: _)) -app_assoc. done.
    - rewrite IHK (IHK (_ :: _)) -app_assoc. done.
    - rewrite IHK (IHK (fcode _ ++ [])) app_nil_r -app_assoc. done.
    - rewrite IHK (IHK (_ :: _)) -app_assoc. done.
    - rewrite IHK (IHK (fcode _ ++ [])) app_nil_r -app_assoc. done.
  Qed.

  Lemma lty_size_plug {𝔅 𝔄} (K: pctx 𝔅 𝔄) lt : lty_size (pctx_plug K lt) = pctx_size K (lty_size lt).
  Proof.
    induction K in lt |- *; simpl; done.
  Qed.

  Lemma lty_pat_plug {𝔅 𝔄} (K: pctx 𝔅 𝔄) lt : lty_pat (pctx_plug K lt) = pctx_pat K (lty_pat lt).
  Proof.
    induction K in lt |- *; simpl; by rewrite ?hcmap_app ?hcmap_hlist_set /= ?IHK.
  Qed.

  Lemma lty_num_receipts_plug {𝔅 𝔄} (K: pctx 𝔅 𝔄) lt e mm :
    lty_num_receipts (pctx_plug K lt) e mm = pctx_nrc K e mm + lty_num_receipts lt (pctx_ne K e mm) (pctx_nmm K e mm).
  Proof. induction K in lt, e, mm |- *; simpl; rewrite ?hsum_app ?ults_receipts_set /= ?IHK; lia. Qed.

  (** Changing the hole for one with the same receipts. *)
  Lemma lty_num_receipts_plug_eq {𝔅 𝔄} (K: pctx 𝔅 𝔄) lt lt' :
    lty_num_receipts lt' = lty_num_receipts lt → lty_num_receipts (pctx_plug K lt') = lty_num_receipts (pctx_plug K lt).
  Proof. intros Heq. fun_ext=> e. fun_ext=> mm. by rewrite !lty_num_receipts_plug Heq. Qed.

  (** Changing the hole for one with at most the same receipts. *)
  Lemma lty_num_receipts_plug_le {𝔅 𝔄} (K: pctx 𝔅 𝔄) lt lt' :
    (∀ e mm, lty_num_receipts lt' e mm ≤ lty_num_receipts lt e mm) →
    ∀ e mm, lty_num_receipts (pctx_plug K lt') e mm ≤ lty_num_receipts (pctx_plug K lt) e mm.
  Proof.
    intros Hle e mm. rewrite !lty_num_receipts_plug.
    specialize (Hle (pctx_ne K e mm) (pctx_nmm K e mm)). lia.
  Qed.

  Lemma lty_num_receipts_le_of_eq {𝔅} (lt lt': lty 𝔅) :
    lty_num_receipts lt' = lty_num_receipts lt →
    ∀ e mm, lty_num_receipts lt' e mm ≤ lty_num_receipts lt e mm.
  Proof. intros -> ??. lia. Qed.

  Lemma lty_rfn_plug {𝔅 𝔄} (K: pctx 𝔅 𝔄) lt x ζm q :
    lty_rfn (pctx_plug K lt) x ζm q =
      pctx_rfn K x ζm q (lty_rfn lt (pctx_get K x) ζm (pctx_path K q)).
  Proof.
    induction K in lt, x, q |- *; [done| |simpl; try by rewrite ?IHK..].
    - cbn [pctx_plug pctx_rfn pctx_get pctx_path].
      rewrite lty_rfn_struct fields_rfn_app fields_rfn_cons IHK. done.
    - rewrite /psum_proj_or. destruct (psum_proj i x); [by rewrite IHK|done].
    - destruct x as [|x0 xs]; [done|]. by rewrite /= IHK.
    - rewrite uf_pat_plug. destruct (decide _) as [Hp|Hp]; [|done]. do 2 f_equal.
      apply plist_eq_lookup=> j. rewrite urfn_entries_lookup hmap_hlookup.
      destruct (decide (j = i)) as [->|Hj].
      + rewrite hlookup_hlist_set pset_lookup /union_get. cbn beta iota.
        destruct (uf_pat_lookup _ _ _ Hp) as [y Hy]. rewrite !Hy.
        simpl. by rewrite IHK.
      + rewrite hlookup_hlist_set_ne // pset_lookup_ne // uentries_rfn_lookup.
        by destruct (os +!! j), (x.2 -!! j).
    - f_equal. apply imap_ext=> j y Hj. case_decide as Hjk; [|done]. subst j.
      by rewrite IHK (nth_lookup_Some _ _ _ _ Hj).
  Qed.

  Lemma pctx_rfn_union {UL 𝔅 𝔄l} (tyl: typel 𝔄l) os i w (K: pctx 𝔅 (𝔄l !!ₗ i))
      (x: ~~(unionₛ UL 𝔄l)) y ζm q r :
    upat_p x.2 = uf_pat os i → x.2 -!! i = Some y →
    pctx_rfn (PUnionF UL tyl os i w K) x ζm q r =
      inr (x.1, pset (uentries_rfn os ζm q x.2) i (Some (pctx_rfn K y ζm (fcode i ++ q) r))).
  Proof. intros Hp Hy. rewrite /= decide_True // /union_get Hy //. Qed.

  Lemma pctx_in_swf {𝔅 𝔄} (K: pctx 𝔅 𝔄) x : pctx_in K x → pctx_swf K.
  Proof.
    induction K in x |- *; simpl; try naive_solver.
    - destruct (psum_proj i x); naive_solver.
    - destruct (x.2 -!! i); naive_solver.
  Qed.

  (** The refinement of a well-formed slice place is structured, with the length of the
      value. *)
  Local Lemma pctx_rfn_sstep_gen {𝔅 𝔄} (K: pctx 𝔅 𝔄) :
    match 𝔄 return pctx 𝔅 𝔄 → Prop with
    | sliceₛ _ => λ K, pctx_sstep K → pctx_swf K → ∀ xs ζm q r,
        pctx_rfn K xs ζm q r = inr (prfn_list (pctx_rfn K xs ζm q r)) ∧
        length (prfn_list (pctx_rfn K xs ζm q r)) = length xs
    | _ => λ _, True
    end K.
  Proof.
    induction K; try done; [by destruct 𝔅| | | |destruct 𝔄; try done; by intros []| |].
    - intros _ (Hs & Hr & Hw) xs ζm q r'. simpl in IHK. split; [done|].
      rewrite /= length_app (proj2 (IHK Hs Hw _ _ _ _)) length_lty_rfn_pshape //.
      rewrite -length_app take_drop //.
    - intros _ (Hl & Hs & Hw) xs ζm q r'. simpl in IHK. split; [done|].
      rewrite /= length_app (proj2 (IHK Hs Hw _ _ _ _)) length_lty_rfn_pshape //.
      rewrite -length_app take_drop //.
    - intros _ _ xs ζm q r'. destruct xs as [|x xs]; [done|]. split; [done|].
      by rewrite /= length_fmap.
    - intros _ _ xs ζm q r'. split; [done|]. apply length_arr_rfn.
    - intros _ _ xs ζm q r'. split; [done|]. by rewrite /= length_imap.
  Qed.

  Lemma pctx_rfn_sstep {𝔅 𝔄} (K: pctx 𝔅 (sliceₛ 𝔄)) xs ζm q r :
    pctx_sstep K → pctx_swf K → pctx_rfn K xs ζm q r = inr (prfn_list (pctx_rfn K xs ζm q r)).
  Proof. intros ??. by apply (pctx_rfn_sstep_gen K). Qed.

  (** The place of a slice step is a compound place, whose interpretation does not depend on
      the flag of a fat position; its refinement is recovered from its element refinements. *)
  Lemma pctx_sstep_rshape {𝔅 𝔄} (K: pctx 𝔅 𝔄) lt : pctx_sstep K → lty_rshape (pctx_plug K lt) = RSStruct.
  Proof. induction K; simpl; try done. apply IHK. Qed.
  Lemma pctx_sstep_fatb {𝔅 𝔄} (K: pctx 𝔅 𝔄) lt : pctx_sstep K → lty_fatb (pctx_plug K lt) = false.
  Proof. induction K; simpl; try done. apply IHK. Qed.
  Lemma slice_join_pctx_rfn {𝔅 𝔄} (K: pctx 𝔅 (sliceₛ 𝔄)) lt xs ζm q r :
    pctx_sstep K → pctx_swf K →
    slice_join (lty_rshape (pctx_plug K lt)) (prfn_list (pctx_rfn K xs ζm q r)) = pctx_rfn K xs ζm q r.
  Proof. intros ??. rewrite pctx_sstep_rshape //=. by rewrite -pctx_rfn_sstep. Qed.

  Lemma length_pctx_rfn {𝔅 𝔄} (K: pctx 𝔅 (sliceₛ 𝔄)) xs ζm q r :
    pctx_sstep K → pctx_swf K → length (prfn_list (pctx_rfn K xs ζm q r)) = length xs.
  Proof. intros ??. by apply (pctx_rfn_sstep_gen K). Qed.

  Lemma pctx_rfn_set {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxNoShr K} x y ζm q r :
    pctx_in K x → pctx_rfn K (pctx_set K x y) ζm q r = pctx_rfn K x ζm q r.
  Proof.
    rename select (PctxNoShr K) into HK. rewrite /PctxNoShr in HK.
    induction K in HK, x, y, q, r |- *; simpl; simpl in HK; try done;
      try (intros; by rewrite ?papp_sepl ?papp_sepr /= ?IHK).
    - rewrite psum_proj_pinj /psum_proj_or. destruct (psum_proj i x); [|done].
      intros. by rewrite IHK.
    - intros. by rewrite uniq_bor_thin_ptr_set uniq_bor_current_set uniq_bor_ξi_set IHK.
    - intros (? & Hk & Hs & ? & Hin). rewrite length_set_take_drop //.
      rewrite take_app_length' ?drop_app_length' ?IHK //;
        rewrite pctx_set_length // length_take_le //.
    - intros (? & Hk & ? & Hs & Hin). rewrite length_take_set_drop //.
      rewrite take_app_length' ?drop_app_length' ?IHK //; rewrite length_take_le //.
    - intros [Hl Hin]. destruct x as [|x0 [|]]; try done. simpl in *. by rewrite IHK.
    - intros [Hs Hin].
      rewrite !array_to_list_parray parray_to_list_set ?IHK //;
        [|by rewrite pctx_set_length // length_array_to_list].
      f_equal. apply parray_set_full.
      rewrite length_pctx_rfn // ?length_array_to_list //. by eapply pctx_in_swf.
    - intros (Hp & Hin). destruct (uf_pat_lookup _ _ _ Hp) as [y0 Hy0].
      rewrite (upat_p_union_put i x (pctx_set K (union_get i x w) y)); [|by eexists].
      destruct (decide _); [|done]. rewrite union_get_put /union_put /= uentries_rfn_pset.
      rewrite /union_get Hy0 /= in Hin |- *. by rewrite IHK.
    - intros [Hl Hin]. rewrite take_pad_eq ?length_array_to_list // parray_set_array_to_list IHK //.
      by rewrite !arr_rfn_len ?length_array_to_list.
    - intros (_ & Hk & Hin). f_equal. rewrite imap_list_insert decide_True // IHK //.
      apply list_insert_id. rewrite list_lookup_imap (nth_lookup_lt _ _ w) //= decide_True //.
  Qed.

  (** Adding an entry for the path of the hole does not change the refinements of
      the rest. *)
  (** Adding an entry below the part [i] of a split slice does not change the refinement of
      the part [j]. *)
  Lemma lty_rfn_blk_cons_other {𝔄} (lt: lty 𝔄) x ζm ζi q s i j :
    i ≠ j → lty_rfn lt x ((s ++ fcode i ++ q, ζi) :: ζm) (fcode j ++ q) = lty_rfn lt x ζm (fcode j ++ q).
  Proof.
    intros Hij. apply lty_rfn_blk_irrel=> r'. rewrite /= decide_False; [done|].
    intros Heq. by apply (fcode_suffix_ne r' s q j i); [lia|].
  Qed.

  Lemma pctx_rfn_blk_cons {𝔅 𝔄} (K: pctx 𝔅 𝔄) x ζm ζi q r :
    pctx_rfn K x ((pctx_path K q, ζi) :: ζm) q r = pctx_rfn K x ζm q r.
  Proof.
    induction K in x, q, r |- *; simpl;
      [done| |by rewrite IHK| |by rewrite IHK|done|by rewrite IHK| | | |by rewrite IHK| |by rewrite IHK|by rewrite IHK|].
    - rewrite IHK pctx_path_app !fields_rfn_blk_cons_other; [done|lia..].
    - destruct (psum_proj i x); [by rewrite IHK|done].
    - by rewrite IHK pctx_path_app (lty_rfn_blk_cons_other _ _ _ _ _ _ 0 1).
    - by rewrite IHK pctx_path_app (lty_rfn_blk_cons_other _ _ _ _ _ _ 1 0).
    - destruct x; [done|]. by rewrite IHK.
    - case_decide; [|done]. rewrite IHK. do 2 f_equal. apply plist_eq_lookup=> j.
      destruct (decide (j = i)) as [->|Hj]; [by rewrite !pset_lookup|].
      rewrite !pset_lookup_ne // !uentries_rfn_lookup. destruct (os +!! j); [|done].
      case_match; [|done]. rewrite pctx_path_app. f_equal.
      apply (lty_rfn_blk_cons_other _ _ _ _ _ _ (fin_to_nat i) (fin_to_nat j)). intros E. apply Hj. symmetry. by apply (inj fin_to_nat).
    - f_equal. apply imap_ext=> j y _. case_decide as Hj; [subst j; by rewrite IHK|].
      rewrite pctx_path_app. apply lty_rfn_blk_cons_other. by apply not_eq_sym.
  Qed.

  (** The refinements of the rest of [K] do not depend on the entries of the blocking map
      below the hole (at the paths with suffix [pctx_path K q]), nor on those at the paths
      without suffix [q]. *)
  Lemma lty_rfn_blk_irrel_other {𝔄} (lt: lty 𝔄) x ζm ζm' q s i j :
    i ≠ j →
    (∀ t, (∀ s', t ++ q ≠ s' ++ s ++ fcode i ++ q) →
      blk_lookup_opt ζm (t ++ q) = blk_lookup_opt ζm' (t ++ q)) →
    lty_rfn lt x ζm (fcode j ++ q) = lty_rfn lt x ζm' (fcode j ++ q).
  Proof.
    intros Hij Hm. apply lty_rfn_blk_irrel=> r'. rewrite app_assoc. apply Hm=> s' Heq.
    rewrite -app_assoc (app_assoc s') in Heq. by apply (fcode_suffix_ne r' (s' ++ s) q j i); [lia|].
  Qed.

  Lemma fields_rfn_blk_irrel_other {𝔄l} (lts: hlist lty 𝔄l) x ζm ζm' q s n j :
    (n < j ∨ j + length 𝔄l ≤ n) →
    (∀ t, (∀ s', t ++ q ≠ s' ++ s ++ fcode n ++ q) →
      blk_lookup_opt ζm (t ++ q) = blk_lookup_opt ζm' (t ++ q)) →
    fields_rfn ζm q lts j x = fields_rfn ζm' q lts j x.
  Proof.
    intros Hn Hm. apply fields_rfn_blk_irrel=> j' r ??. rewrite app_assoc. apply Hm=> s' Heq.
    rewrite -app_assoc (app_assoc s') in Heq. by apply (fcode_suffix_ne r (s' ++ s) q j' n); [lia|].
  Qed.

  Lemma pctx_rfn_blk_irrel {𝔅 𝔄} (K: pctx 𝔅 𝔄) x ζm ζm' q r :
    (∀ t, (∀ s, t ++ q ≠ s ++ pctx_path K q) →
      blk_lookup_opt ζm (t ++ q) = blk_lookup_opt ζm' (t ++ q)) →
    pctx_rfn K x ζm q r = pctx_rfn K x ζm' q r.
  Proof.
    have Hsh : ∀ (u q: lpath) (X: lpath),
      (∀ t, (∀ s, t ++ q ≠ s ++ X) → blk_lookup_opt ζm (t ++ q) = blk_lookup_opt ζm' (t ++ q)) →
      ∀ t, (∀ s, t ++ u ++ q ≠ s ++ X) →
        blk_lookup_opt ζm (t ++ u ++ q) = blk_lookup_opt ζm' (t ++ u ++ q).
    { intros u q0 X H t. rewrite app_assoc. apply H. }
    intros Hm. induction K in x, q, r, Hm |- *; simpl in Hm |- *; try done;
      try first [by rewrite (IHK _ _ _ Hm)|by rewrite (IHK _ (false :: q) _ (Hsh [false] q _ Hm))
        |by rewrite (IHK _ (fcode 0 ++ q) _ (Hsh (fcode 0) q _ Hm))].
    - rewrite (IHK _ (fcode (length 𝔄lb) ++ q) _ (Hsh (fcode _) q _ Hm)). rewrite pctx_path_app in Hm.
      rewrite (fields_rfn_blk_irrel_other _ _ ζm ζm' _ (pctx_path K []) (length 𝔄lb)); [|lia|done].
      by rewrite (fields_rfn_blk_irrel_other _ _ ζm ζm' _ (pctx_path K []) (length 𝔄lb)); [|lia|done].
    - destruct (psum_proj i x); [by rewrite (IHK _ (false :: q) _ (Hsh [false] q _ Hm))|done].
    - rewrite (IHK _ (fcode 0 ++ q) _ (Hsh (fcode 0) q _ Hm)). rewrite pctx_path_app in Hm.
      by rewrite (lty_rfn_blk_irrel_other _ _ ζm ζm' _ (pctx_path K []) 0 1).
    - rewrite (IHK _ (fcode 1 ++ q) _ (Hsh (fcode 1) q _ Hm)). rewrite pctx_path_app in Hm.
      by rewrite (lty_rfn_blk_irrel_other _ _ ζm ζm' _ (pctx_path K []) 1 0).
    - destruct x; [done|]. by rewrite (IHK _ (fcode 0 ++ q) _ (Hsh (fcode 0) q _ Hm)).
    - case_decide; [|done]. rewrite (IHK _ (fcode i ++ q) _ (Hsh (fcode i) q _ Hm)).
      rewrite pctx_path_app in Hm. do 2 f_equal. apply plist_eq_lookup=> j.
      destruct (decide (j = i)) as [->|Hj]; [by rewrite !pset_lookup|].
      rewrite !pset_lookup_ne // !uentries_rfn_lookup. destruct (os +!! j); [|done].
      case_match; [|done]. f_equal.
      apply (lty_rfn_blk_irrel_other _ _ _ _ _ (pctx_path K []) (fin_to_nat i) (fin_to_nat j)); [|done].
      intros E. apply Hj. symmetry. by apply (inj fin_to_nat).
    - f_equal. apply imap_ext=> j y _. case_decide as Hj.
      { subst j. by rewrite (IHK _ (fcode (px_len px 0) ++ q) _ (Hsh (fcode _) q _ Hm)). }
      rewrite pctx_path_app in Hm. apply (lty_rfn_blk_irrel_other _ _ _ _ _ (pctx_path K []) (px_len px 0));
        [by apply not_eq_sym|done].
  Qed.

  (** The reservation of the refinement of an array viewed as a slice is that of its
      elements. *)
  Lemma prfn_rsv_asslice {𝔄} n (base: plist (λ 𝔅, prfn 𝔅) (replicate n 𝔄)) es ζl :
    length es = n →
    prfn_rsv (𝔄:=arrayₛ n 𝔄) (inr (parray_set n base es)) ζl ↔ Forall (λ e, prfn_rsv e ζl) es.
  Proof.
    intros Hl. rewrite prfn_rsv_struct (pforall_parray_to_list (λ _ r, prfn_rsv r ζl)).
    by rewrite parray_to_list_set.
  Qed.

  (** ** Places whose denotation depends only on their blocked leaves *)

  (** The values of [𝔄] do not depend on prophecies (e.g. the integers). *)
  Definition proph_indep (𝔄: syn_type) : Prop := ∀ (x: ~~𝔄) π π', vπ x π = vπ x π'.

  Lemma syn_pindep_indep 𝔄 : syn_pindep 𝔄 = true → proph_indep 𝔄.
  Proof.
    move: 𝔄. fix FIX 1. intros 𝔄 H. destruct 𝔄; try (clear FIX; done);
      try (clear FIX; by intros ???).
    simpl in H. intros x π π'. cbn [vπ].
    induction l as [|𝔅 l IH]; [by destruct x|]. destruct x as [y x].
    apply andb_prop in H as [H1 H2]. cbn [pmap]. f_equal; [by apply FIX|by apply IH].
  Qed.

  (** Every leaf is blocked, or is an unblocked or shared-blocked leaf whose values do not
      depend on prophecies; the elements of a slice place too (for [ArrayLty n lt], also the
      elements beyond the [n]-th, which its refinement keeps as they are), and the payloads of
      every variant of an enum at any variant. Then the
      denotation of the refinement depends only on the prophecies of the blocked leaves
      ([lty_blk_plain_dep]), so that the place can be given up at once below a unique borrow
      ([tctx_drop_vplace_uniq]). *)
  Fixpoint lty_blk_plain {𝔄} (lt: lty 𝔄) : Prop :=
    match lt with
    | UniqBlocked _ _ => True
    | @OfTy _ _ 𝔅 _ => proph_indep 𝔅
    | ShrBlocked lt _ => lty_blk_plain lt
    | UniqLty lt _ | OwnPtrLty _ lt | SumLty _ _ _ lt => lty_blk_plain lt
    | UnionLty _ _ lts =>
        foldr and True (hcmap (λ _ ol, match ol with Some lt => lty_blk_plain lt | None => True end) lts)
    | GStructLty _ _ lts => foldr and True (hcmap (λ _ lt, lty_blk_plain lt) lts)
    | SliceLty lt => lty_blk_plain lt
    | SliceAtLty lt _ lt_x => lty_blk_plain lt ∧ lty_blk_plain lt_x
    | @ArrayLty _ _ 𝔅 _ lt => lty_blk_plain lt ∧ proph_indep 𝔅
    | ConcatLty lt1 lt2 _ => lty_blk_plain lt1 ∧ lty_blk_plain lt2
    | AsSliceLty _ _ lt => lty_sshape lt ∧ lty_blk_plain lt
    | SumAnyLty _ lts => foldr and True (hcmap (λ _ lt, lty_blk_plain lt) lts)
    | _ => False
    end.

  Lemma prfn_den_slice_dep {𝔄} (es: list (prfn 𝔄)) ζl :
    Forall (λ e, prfn_den e ./ ζl) es → prfn_den (𝔄:=sliceₛ 𝔄) (inr es) ./ ζl.
  Proof.
    intros Hes π π' Hπ. cbn. induction Hes as [|e es He _ IH]; [done|].
    rewrite !fmap_cons (He π π') // IH //.
  Qed.

  Lemma prfn_den_slice_dep_inv {𝔄} (es: list (prfn 𝔄)) ζl :
    prfn_den (𝔄:=sliceₛ 𝔄) (inr es) ./ ζl → Forall (λ e, prfn_den e ./ ζl) es.
  Proof.
    intros Hd. apply Forall_forall=> e Hin π π' Hπ.
    have H := Hd π π' Hπ. cbn in H. clear Hd.
    induction es as [|e' es IH]; [by apply elem_of_nil in Hin|].
    rewrite !fmap_cons in H. injection H as H1 H2.
    apply elem_of_cons in Hin as [->|Hin]; [done|]. by apply IH.
  Qed.

  (** The denotation of a blocked leaf depends only on its reserved variables. *)
  Lemma blk_rfn_dep {𝔄} (x: ~~𝔄) ζm q ζl :
    place_rfn_rsv (blk_rfn x ζm q) ζl → place_rfn_den (blk_rfn x ζm q) ./ ζl.
  Proof.
    rewrite /blk_rfn. destruct (blk_lookup_opt ζm q); [by intros []|].
    destruct (syn_pindep 𝔄) eqn:Hp; [|by intros []].
    intros _ π π' _. by apply syn_pindep_indep.
  Qed.

  Lemma lty_blk_plain_dep {𝔄} (lt: lty 𝔄) x ζm q ζl :
    lty_blk_plain lt → prfn_rsv (lty_rfn lt x ζm q) ζl → prfn_den (lty_rfn lt x ζm q) ./ ζl.
  Proof.
    revert x q.
    induction 𝔄, lt as [𝔄 ty|𝔄 ty κ|𝔄 lt κ IH|𝔄 n lt IH|𝔄l L u lts IH|𝔄 ltc κ IHc|𝔄l EL tyl i lt IH|
      | | | |𝔄 lte IHe|𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2|𝔄 n Hn ty lt IH|𝔄l UL tyl lts IH|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX]
      using lty_ind'; intros x q Hb Hr; try done; try (by apply IHc).
    - simpl in Hb. rewrite /= prfn_den_in. intros π π' _. apply Hb.
    - simpl in *. rewrite prfn_den_inl. rewrite prfn_rsv_inl in Hr. by apply blk_rfn_dep.
    - destruct Hr as [Hr Hξ]. apply (proph_dep_weaken _ (ζl ++ ζl)); [set_solver|].
      apply (proph_dep_constr2 pair); [by apply IH|exact Hξ].
    - intros π π' Hπ. simpl in Hr, Hb |- *. rewrite /prfn_breg (prfn_bmask_dep _ _ _ Hr π π' Hπ).
      by rewrite (IH _ _ Hb Hr π π' Hπ).
    - rewrite lty_rfn_struct in Hr |- *. simpl in Hb. change (plist (~~) 𝔄l) in x.
      revert Hr. generalize 0%nat as j. intros j Hr.
      induction IH as [|𝔅 𝔅l lt lts Hlt _ IH'] in x, j, Hb, Hr |- *.
      + intros ???. by destruct x.
      + destruct Hb as [Hb1 Hb2]. destruct Hr as [Hr1 Hr2].
        apply (proph_dep_weaken _ (ζl ++ ζl)); [set_solver|].
        have ?: ∀ A B, Inj2 (=) (=) (=) (@cons_pair A B).
        { intros ?? ???? [= -> ->]. done. }
        apply (proph_dep_constr2 cons_pair); [by apply Hlt|exact (IH' (ptl x) Hb2 (S j) Hr2)].
    - revert Hr. rewrite lty_rfn_sum. destruct (psum_proj i x) as [y|];
        [|intros; apply prfn_dummy_dep].
      rewrite prfn_rsv_sum prfn_den_sum. intros Hr.
      apply (proph_dep_constr (λ a, (pinj i a))). by apply IH.
    - cbn [lty_rfn prfn_rsv] in Hr. apply prfn_den_slice_dep.
      apply Forall_lookup=> j e Hj. rewrite list_lookup_imap in Hj.
      destruct (x !! j) as [y|] eqn:Hy; rewrite Hy /= in Hj; [|done].
      injection Hj as <-.
      apply IHe; [done|]. apply (Forall_lookup_1 _ _ j _ Hr). by rewrite list_lookup_imap Hy.
    - destruct Hb as [Hb1 Hb2]. cbn [lty_rfn prfn_rsv] in Hr.
      apply Forall_app in Hr as [Hr1 Hr2]. apply prfn_den_slice_dep, Forall_app. split.
      + apply Forall_lookup=> j e Hj. rewrite list_lookup_imap in Hj.
        destruct (take n x !! j) as [y|] eqn:Hy; rewrite Hy /= in Hj; [|done].
        injection Hj as <-.
        apply IH; [done|]. apply (Forall_lookup_1 _ _ j _ Hr1). by rewrite list_lookup_imap Hy.
      + apply Forall_fmap, Forall_true=> y.
        rewrite /= prfn_den_in. intros π π' _. apply Hb2.
    - destruct Hb as [Hb1 Hb2]. cbn [lty_rfn prfn_rsv] in Hr.
      have Hpart: ∀ r: prfn (sliceₛ 𝔄), (prfn_rsv r ζl → prfn_den r ./ ζl) →
        Forall (λ e, prfn_rsv e ζl) (prfn_list r) → Forall (λ e, prfn_den e ./ ζl) (prfn_list r).
      { intros [[xs|x₀ f fb]|es] H Hes; [|constructor|by apply prfn_den_slice_dep_inv, H].
        apply prfn_den_slice_dep_inv. intros π π' Hπ.
        have E : ∀ π, (λ e, prfn_den e π) <$> ((λ x, inl (PlaceIn x)) <$> xs) = vπ (𝔄:=sliceₛ 𝔄) xs π.
        { intros π0. rewrite -list_fmap_compose. apply list_fmap_ext=> ? y _ /=. by rewrite prfn_den_in. }
        cbn. rewrite !E. move: (H I π π' Hπ). by rewrite prfn_den_in. }
      apply Forall_app in Hr as [Hr1 Hr2]. apply prfn_den_slice_dep, Forall_app.
      split; apply Hpart; auto.
    - destruct Hb as [Hsh Hb]. cbn [lty_rfn] in Hr |- *.
      have Hs := lty_rfn_sshape lt (array_to_list x) ζm (fcode 0 ++ q) Hsh.
      have Hl := length_lty_rfn_sshape lt (array_to_list x) ζm (fcode 0 ++ q) Hsh.
      rewrite length_array_to_list in Hl.
      revert Hs Hl Hr. generalize (IH (array_to_list x) (fcode 0 ++ q) Hb). clear IH.
      destruct (lty_rfn lt (array_to_list x) ζm (fcode 0 ++ q)) as [lr|es]; [done|].
      intros Hdep _ Hl Hr. cbn [prfn_list] in Hl, Hr |- *.
      apply prfn_rsv_asslice in Hr; [|done]. have {}Hdep := Hdep Hr.
      intros π π' Hπ. cbn.
      rewrite !(pmap_parray_set (λ 𝔅 (r: prfn 𝔅), prfn_den r _)) //.
      erewrite (parray_set_full n _ _ ((λ r : prfn 𝔄, prfn_den r π') <$> es));
        [|by rewrite length_fmap].
      f_equal. exact (Hdep π π' Hπ).
    - rewrite lty_rfn_union in Hr |- *. case_decide; [|apply prfn_dummy_dep].
      apply prfn_den_union_dep. intros j r Hj.
      have Hrj := proj1 (prfn_rsv_union_all _ _ _) Hr j r Hj. split; [done|].
      rewrite uentries_rfn_lookup in Hj.
      have Hbj := HForall_hlookup _ _ j (proj1 (foldr_and_hcmap _ _) Hb).
      have IHj := HForall_hlookup _ _ j IH. cbn beta in Hbj, IHj.
      destruct (lts +!! j) as [lt|]; [|done]. revert Hj. case_match; [|done]. intros [= <-].
      by apply (IHj lt eq_refl).
    - cbn [lty_rfn] in Hr |- *. destruct (to_xsum x) as [j y].
      rewrite prfn_rsv_sum in Hr. rewrite prfn_den_sum.
      apply (proph_dep_constr (λ a, pinj j a)).
      rewrite hmap_hlookup in Hr |- *.
      have Hbj := HForall_hlookup _ _ j (proj1 (foldr_and_hcmap _ _) Hb).
      exact (HForall_hlookup _ _ j IHs y (false :: q) Hbj Hr).
    - destruct Hb as [HbS HbX]. cbn [lty_rfn prfn_rsv] in Hr. apply prfn_den_slice_dep.
      apply Forall_lookup=> j e Hj. rewrite list_lookup_imap in Hj.
      destruct (x !! j) as [y|] eqn:Hy; rewrite Hy /= in Hj; [|done].
      injection Hj as <-. pose proof (proj1 (Forall_lookup _ _) Hr j) as Hrj.
      rewrite list_lookup_imap Hy /= in Hrj. specialize (Hrj _ eq_refl).
      case_decide; [by apply IHX|by apply IHS].
  Qed.

  (** The chunks of the elements [s] to [s + k] of bytes [l]. *)
  Lemma concat_fb_chunks sz k s (l: list fbyte) :
    concat ((λ j, fb_chunk sz j l) <$> seq s k) = take (k * sz) (drop (s * sz) l).
  Proof.
    induction k as [|k IH] in s |- *; [done|]. rewrite /= IH /fb_chunk.
    rewrite (_ : S s * sz = s * sz + sz)%nat; [|lia]. by rewrite -drop_drop take_take_drop.
  Qed.

  (** The element refinements of an array depend on what it depends on, and conversely if its
      byte prophecy is no longer than the array. *)
  Lemma arr_split_rsv_l {𝔄 k} (r: prfn (arrayₛ k 𝔄)) ζl :
    prfn_rsv r ζl → Forall (λ e, prfn_rsv e ζl) (arr_split r).
  Proof.
    destruct r as [[x|x₀ f fb]|rs]; cbn [arr_split].
    - intros _. apply Forall_fmap, Forall_true=> ?. apply prfn_rsv_in.
    - rewrite prfn_rsv_inl. intros [Hf Hfb]. apply Forall_lookup=> j e.
      rewrite list_lookup_imap. destruct (array_to_list x₀ !! j) eqn:Hj; [|done]. intros [= <-].
      have Hjk : j < k by rewrite -(length_array_to_list x₀); eapply lookup_lt_Some.
      rewrite prfn_rsv_inl. split; intros π π' Hπ; simpl; [|by rewrite (Hfb π π' Hπ)].
      rewrite (Hf π π' Hπ).
      have [z ->] : is_Some (parray_to_list (F:=proph_interp_of_syn_type) (f π') !! j).
      { apply lookup_lt_is_Some_2. by rewrite length_parray_to_list. }
      done.
    - rewrite prfn_rsv_struct. by rewrite (pforall_parray_to_list (λ _ r, prfn_rsv r ζl)).
  Qed.

  Lemma fb_chunks_eq sz k (l1 l2: list fbyte) :
    (∀ j, j < k → fb_chunk sz j l1 = fb_chunk sz j l2) →
    length l1 ≤ k * sz → length l2 ≤ k * sz → l1 = l2.
  Proof.
    intros Hj H1 H2. rewrite -(take_ge l1 (k * sz)) // -(take_ge l2 (k * sz)) //.
    rewrite -(drop_0 l1) -(drop_0 l2).
    have E : ∀ l, take (k * sz) (drop 0 l) = take (k * sz) (drop (0 * sz) l) by done.
    rewrite !E -!concat_fb_chunks. f_equal. apply list_fmap_ext=> j j' Hj'.
    apply lookup_seq in Hj' as [-> Hjk]. by apply Hj.
  Qed.

  Lemma default_some_eq {A} (d1 d2: A) (o1 o2: option A) :
    is_Some o1 → is_Some o2 → default d1 o1 = default d2 o2 → o1 = o2.
  Proof. by intros [a ->] [b ->] [= ->]. Qed.

  Lemma arr_split_rsv_r {𝔄 k} (r: prfn (arrayₛ k 𝔄)) ζl :
    prfn_fit r → Forall (λ e, prfn_rsv e ζl) (arr_split r) → prfn_rsv r ζl.
  Proof.
    destruct r as [[x|x₀ f fb]|rs]; cbn [arr_split].
    - intros _ _. apply prfn_rsv_in.
    - intros Hfit Hall. rewrite prfn_rsv_inl.
      have Hj : ∀ j y, array_to_list x₀ !! j = Some y →
        (λ π, default (vπ y π) (parray_to_list (f π) !! j)) ./ ζl ∧
        (λ π, fb_chunk (syn_bsize 𝔄) j (fb π)) ./ ζl.
      { intros j y Hy. have := Forall_lookup_1 _ _ j _ Hall. rewrite list_lookup_imap Hy /=.
        intros Hr. have {}Hr := Hr _ eq_refl. by rewrite prfn_rsv_inl in Hr. }
      have Hy : ∀ j, j < k → ∃ y, array_to_list x₀ !! j = Some y.
      { intros j Hjk. apply lookup_lt_is_Some_2. by rewrite length_array_to_list. }
      split.
      + intros π π' Hπ. apply parray_to_list_inj. apply list_eq=> j.
        destruct (decide (j < k)) as [Hjk|Hjk].
        * destruct (Hy j Hjk) as [y Hyj].
          have Hd := proj1 (Hj j y Hyj) π π' Hπ. simpl in Hd.
          apply (default_some_eq (vπ y π) (vπ y π'));
            [apply lookup_lt_is_Some_2; by rewrite length_parray_to_list..|exact Hd].
        * rewrite !lookup_ge_None_2 // length_parray_to_list; lia.
      + intros π π' Hπ.
        have Hsz : ∀ π0, length (fb π0) ≤ k * syn_bsize 𝔄 by intros π0; rewrite -syn_bsize_array; apply Hfit.
        apply (fb_chunks_eq (syn_bsize 𝔄) k); [|apply Hsz..].
        intros j Hjk. destruct (Hy _ Hjk) as [y Hyj]. exact (proj2 (Hj _ y Hyj) π π' Hπ).
    - intros _. rewrite prfn_rsv_struct. by rewrite (pforall_parray_to_list (λ _ r, prfn_rsv r ζl)).
  Qed.

  Lemma pctx_rfn_fit {𝔅 𝔄} (K: pctx 𝔅 𝔄) x ζm q r : prfn_fit r → prfn_fit (pctx_rfn K x ζm q r).
  Proof.
    revert r x q. induction K; intros r0 x0 q0 Hf; simpl; try done; try (by apply IHK);
      try (by destruct x0); try (by destruct (psum_proj _ x0); [done|intros π; simpl; lia]);
      by case_decide; [done|intros π; simpl; lia].
  Qed.

  (** The places of arrays are not sums nor unions: their refinements have a definite
      shape. *)
  Lemma lty_rshape_any {𝔄} (lt: lty 𝔄) :
    lty_rshape lt = RSAny → (∃ EL 𝔄l, 𝔄 = enumₛ EL 𝔄l) ∨ (∃ UL 𝔄l, 𝔄 = unionₛ UL 𝔄l).
  Proof.
    induction 𝔄, lt using lty_ind'; simpl; try done; try (by intros; left; eexists _, _);
      try (by intros; right; eexists _, _); auto.
  Qed.

  Lemma lty_rshape_array {𝔄} k (lt: lty (arrayₛ k 𝔄)) : lty_rshape lt ≠ RSAny.
  Proof. intros H. by destruct (lty_rshape_any lt H) as [(? & ? & ?)|(? & ? & ?)]. Qed.

  (** An array refinement of a definite shape is recovered from its element refinements. *)
  Lemma arr_join_split_gen {𝔄} k (w: ~~(arrayₛ k 𝔄)) sh (r: prfn (arrayₛ k 𝔄)) :
    sh ≠ RSAny → sh ≠ RSBlk → rshape_ok sh r → arr_join k sh w (arr_split r) = r.
  Proof.
    destruct sh; try done; intros _ _.
    - intros [x ->]. rewrite /arr_join /arr_split. f_equal. f_equal.
      rewrite -{2}(parray_set_array_to_list k w x). f_equal.
      rewrite -list_fmap_compose (list_fmap_ext _ id); [apply list_fmap_id|].
      intros i y _. by rewrite /= prfn_wit_inl.
    - intros (x₀ & f & fb & -> & Hl). rewrite /arr_join /arr_split. f_equal. f_equal.
      + have -> : prfn_wit <$> imap (λ j y, @inl (place_rfn 𝔄) (prfn_struct 𝔄) (PlaceProph y
            (λ π, default (vπ y π) (parray_to_list (f π) !! j))
            (λ π, fb_chunk (syn_bsize 𝔄) j (fb π)))) (array_to_list x₀) = array_to_list x₀.
        { rewrite fmap_imap. rewrite -{2}(list_fmap_id (array_to_list x₀)) -imap_const.
          apply imap_ext=> j y _. by rewrite /= prfn_wit_inl. }
        apply parray_set_array_to_list.
      + fun_ext=> π. apply parray_to_list_inj.
        rewrite parray_to_list_set; [|by rewrite length_fmap length_imap length_array_to_list].
        apply list_eq=> j. rewrite list_lookup_fmap list_lookup_imap.
        destruct (array_to_list x₀ !! j) as [y|] eqn:Hj; simpl.
        * rewrite prfn_den_inl /=.
          have Hjk : j < k by rewrite -(length_array_to_list x₀); eapply lookup_lt_Some.
          have [z Hz] : is_Some (parray_to_list (F:=proph_interp_of_syn_type) (f π) !! j).
          { apply lookup_lt_is_Some_2. by rewrite length_parray_to_list. }
          by rewrite Hz.
        * symmetry. apply lookup_ge_None. apply lookup_ge_None in Hj.
          rewrite length_array_to_list in Hj. by rewrite length_parray_to_list.
      + fun_ext=> π.
        have -> : (λ e, prfn_fb e π) <$> imap (λ j y, @inl (place_rfn 𝔄) (prfn_struct 𝔄) (PlaceProph y
            (λ π, default (vπ y π) (parray_to_list (f π) !! j))
            (λ π, fb_chunk (syn_bsize 𝔄) j (fb π)))) (array_to_list x₀) =
          (λ j, fb_chunk (syn_bsize 𝔄) j (fb π)) <$> seq 0 k.
        { apply list_eq=> j. rewrite list_lookup_fmap list_lookup_imap list_lookup_fmap.
          destruct (array_to_list x₀ !! j) as [y|] eqn:Hj; simpl.
          - have Hjk : j < k by rewrite -(length_array_to_list x₀); eapply lookup_lt_Some.
            by rewrite lookup_seq_lt.
          - apply lookup_ge_None in Hj. rewrite length_array_to_list in Hj.
            by rewrite lookup_seq_ge. }
        rewrite concat_fb_chunks drop_0 take_ge //. rewrite Hl -syn_bsize_array. done.
    - intros [rs ->]. rewrite /=. f_equal.
      rewrite (parray_set_full _ _ rs) ?length_parray_to_list //. apply parray_set_to_list.
  Qed.

  (** The same for any definite shape; a blocked leaf of an empty array is a current value
      (its element list does not tell a current value from a prophetic leaf). *)
  Lemma arr_join_split {𝔄} k (w: ~~(arrayₛ k 𝔄)) sh (r: prfn (arrayₛ k 𝔄)) :
    sh ≠ RSAny → (sh = RSBlk → 0 < k) → rshape_ok sh r → arr_join k sh w (arr_split r) = r.
  Proof.
    intros Hsh Hk. destruct sh; try (by apply arr_join_split_gen); try done.
    clear Hsh.
    (* A blocked leaf: as a current value or as a prophetic leaf. *)
    { specialize (Hk eq_refl). intros [Hin|Hpr].
      - have -> : arr_join k RSBlk w (arr_split r) = arr_join k RSIn w (arr_split r).
        { destruct Hin as [x ->]. by rewrite /arr_join /arr_split prfns_in_fmap. }
        apply (arr_join_split_gen k w RSIn); [done|done|exact Hin].
      - have -> : arr_join k RSBlk w (arr_split r) = arr_join k RSProph w (arr_split r).
        { destruct Hpr as (x₀ & f & fb & -> & _). rewrite /arr_join /arr_split.
          destruct (array_to_list x₀) as [|y ys] eqn:Hx.
          - exfalso. have := length_array_to_list x₀. rewrite Hx /=. lia.
          - done. }
        apply (arr_join_split_gen k w RSProph); [done|done|exact Hpr]. }
  Qed.

  (** The shape of the refinement of a plugged place. *)
  Lemma pctx_rfn_lshape {𝔅 𝔄} (K: pctx 𝔅 𝔄) lt x ζm q r :
    prfn_lshape lt r → prfn_lshape (pctx_plug K lt) (pctx_rfn K x ζm q r).
  Proof.
    rewrite /prfn_lshape. revert lt r x q. induction K; intros lt0 r0 x0 q0 Hr; simpl; try done;
      try (by eexists); try (by apply IHK); try (by destruct x0; eexists);
      try (by destruct (psum_proj _ x0); [|intros π; simpl; lia]);
      by case_decide; [|intros π; simpl; lia].
  Qed.

  Lemma lty_rfn_lshape {𝔄} (lt: lty 𝔄) x ζm q : prfn_lshape lt (lty_rfn lt x ζm q).
  Proof.
    rewrite /prfn_lshape. revert x q. induction 𝔄, lt using lty_ind'; intros x q; simpl; try (by eexists);
      try done.
    - rewrite /blk_rfn. destruct (blk_lookup_opt ζm q); [right|destruct (syn_pindep _); [left; by eexists|right]];
        (eexists _, _, _; split; [done|]; intros π; apply length_place_ghostb_v).
    - destruct (psum_proj i x); [done|]. intros π. simpl. lia.
    - case_decide; [done|]. intros π. simpl. lia.
    - destruct (to_xsum x). rewrite /prfn_sum. by eexists.
  Qed.

  (** If a new hole refinement [r'] depends on what [r] depends on (and [ζl']), so does
      the plugged refinement. *)
  Lemma pctx_rfn_rsv_mono {𝔅 𝔄} (K: pctx 𝔅 𝔄) x ζm q (r r': prfn 𝔅) ζl ζl' :
    pctx_swf K → prfn_fit r → (∀ ζ, ζ ∈ ζl → ζ ∈ ζl') → (prfn_rsv r ζl → prfn_rsv r' ζl') →
    prfn_rsv (pctx_rfn K x ζm q r) ζl → prfn_rsv (pctx_rfn K x ζm q r') ζl'.
  Proof.
    intros HK Hfit Hin. induction K in HK, x, q, r, r', Hfit |- *; [done|simpl in HK..];
      [|simpl..|cbn [pctx_rfn]|simpl|simpl|simpl|simpl].
    - cbn [pctx_rfn]. rewrite !prfn_rsv_struct. intros H H1.
      apply pforall_app in H1 as [H1 [H2 H3]]. apply pforall_app.
      split; [|split]; [revert H1| |revert H3];
        [apply pforall_impl=> ??; by apply prfn_rsv_weaken|by eapply IHK|
         apply pforall_impl=> ??; by apply prfn_rsv_weaken].
    - intros H H'. by eapply IHK.
    - destruct (psum_proj i x); [|intros; rewrite /prfn_dummy /=; split; by intros ???].
      rewrite !(prfn_rsv_sum' (EL:=EL) _ _). intros H H'. by eapply IHK.
    - intros H [H1 H2]. split; [by eapply IHK|].
      eapply uniq_prvar_dep_irrel, proph_dep_weaken; [|exact H2]. done.
    - intros _ _. exact (prfn_rsv_in (𝔄:=at_thin_ptrₛ 𝔄') x ζl').
    - intros H [H1 H2]. split; [by eapply IHK|].
      eapply uniq_prvar_dep_irrel, proph_dep_weaken; [|exact H2]. done.
    - destruct HK as (Hs & _ & HK). intros H H1. apply Forall_app in H1 as [H1 H2].
      apply Forall_app. split; [|eapply Forall_impl; [exact H2|]=> ??; by eapply prfn_rsv_weaken].
      have := IHK (take (px_len px (length x)) x) (fcode 0 ++ q) r r' HK Hfit H.
      rewrite (pctx_rfn_sstep K _ _ _ r) // (pctx_rfn_sstep K _ _ _ r') //. naive_solver.
    - destruct HK as (_ & Hs & HK). intros H H1. apply Forall_app in H1 as [H1 H2].
      apply Forall_app. split; [eapply Forall_impl; [exact H1|]=> ??; by eapply prfn_rsv_weaken|].
      have := IHK (drop (px_len px (length x)) x) (fcode 1 ++ q) r r' HK Hfit H.
      rewrite (pctx_rfn_sstep K _ _ _ r) // (pctx_rfn_sstep K _ _ _ r') //. naive_solver.
    - destruct x as [|x xs]; [done|]. intros H [H1 H2]%Forall_cons. apply Forall_cons.
      split; [by eapply IHK|]. apply Forall_fmap, Forall_true=> ?. apply prfn_rsv_in.
    - destruct HK as [Hs HK]. intros H H1.
      rewrite prfn_rsv_asslice in H1; [|by rewrite length_pctx_rfn // length_array_to_list].
      rewrite prfn_rsv_asslice; [|by rewrite length_pctx_rfn // length_array_to_list].
      have := IHK (array_to_list x) (fcode 0 ++ q) r r' HK Hfit H.
      rewrite (pctx_rfn_sstep K _ _ _ r) // (pctx_rfn_sstep K _ _ _ r') //. naive_solver.
    - case_decide as Hp; [|intros; rewrite /prfn_dummy /=; split; by intros ???].
      intros H H'. have {}H' := proj1 (prfn_rsv_union_all (UL:=UL) x.1 _ _) H'.
      apply (proj2 (prfn_rsv_union_all (UL:=UL) x.1 _ _)). intros j r1 Hj.
      destruct (decide (j = i)) as [->|Hji].
      + rewrite pset_lookup in Hj. injection Hj as <-. eapply IHK; [exact HK|exact Hfit|exact H|].
        apply (H' i). by rewrite pset_lookup.
      + eapply prfn_rsv_weaken; [exact Hin|]. apply (H' j). rewrite pset_lookup_ne // in Hj. by rewrite pset_lookup_ne.
    - intros H H'. by eapply IHK.
    - intros H H1. rewrite /arr_rfn in H1 |- *. case_decide; last first.
      { apply Forall_fmap, Forall_true=> ?. apply prfn_rsv_in. }
      apply arr_split_rsv_l. eapply IHK; [done|done|exact H|].
      apply arr_split_rsv_r in H1; [done|]. by apply pctx_rfn_fit.
    - intros H H1. apply Forall_lookup=> j e Hj. rewrite list_lookup_imap in Hj.
      destruct (x !! j) as [y|] eqn:Hy; rewrite Hy /= in Hj; [|done]. injection Hj as <-.
      pose proof (proj1 (Forall_lookup _ _) H1 j) as Hrj.
      rewrite list_lookup_imap Hy /= in Hrj. specialize (Hrj _ eq_refl).
      case_decide; [by eapply IHK|by eapply prfn_rsv_weaken].
  Qed.

  (** ** Contexts below no unique borrow

      The ownership of a place in [Owned] mode splits into the ownership of the hole and
      of the rest only if the hole is below no unique borrow (across
      [PUniq] the hole is inside a borrow, which has to be opened: see [pctx_acc.v]): the
      structural condition [PctxOwnedPath], with the well-formedness [PctxSwf] of the slice steps
      and the struct tails. *)
  Lemma pctx_owned_noshr {𝔅 𝔄} (K: pctx 𝔅 𝔄) : PctxOwnedPath K → PctxNoShr K.
  Proof. rewrite /PctxOwnedPath /PctxNoShr. induction K; simpl; tauto. Qed.
  Global Instance pctx_no_res_of_no_shr {𝔅 𝔄} (K: pctx 𝔅 𝔄) : PctxNoShr K → PctxNoRes K.
  Proof. rewrite /PctxNoShr /PctxNoRes. induction K; simpl; tauto. Qed.
  Global Instance pctx_no_shr_hole {𝔅} : PctxNoShr (PHole (𝔅:=𝔅)) := I.
  Global Instance pctx_owned_path_hole {𝔅} : PctxOwnedPath (PHole (𝔅:=𝔅)) := I.
  Global Instance pctx_no_shr_own {𝔅 𝔄'} b n (K: pctx 𝔅 𝔄') : PctxNoShr K → PctxNoShr (GPOwn b n K).
  Proof. done. Qed.
  Global Instance pctx_owned_path_own {𝔅 𝔄'} b n (K: pctx 𝔅 𝔄') : PctxOwnedPath K → PctxOwnedPath (GPOwn b n K).
  Proof. done. Qed.
  Global Instance pctx_no_shr_uniq {𝔅 𝔄'} κ (K: pctx 𝔅 𝔄') : PctxNoShr K → PctxNoShr (PUniq κ K).
  Proof. done. Qed.
  Global Instance pctx_no_shr_sum {EL 𝔅 𝔄l} (tyl: typel 𝔄l) i w (K: pctx 𝔅 (𝔄l !!ₗ i)) :
    PctxNoShr K → PctxNoShr (PSum EL tyl i w K).
  Proof. done. Qed.
  Global Instance pctx_owned_path_sum {EL 𝔅 𝔄l} (tyl: typel 𝔄l) i w (K: pctx 𝔅 (𝔄l !!ₗ i)) :
    PctxOwnedPath K → PctxOwnedPath (PSum EL tyl i w K).
  Proof. done. Qed.
  Global Instance pctx_no_shr_union {UL 𝔅 𝔄l} (tyl: typel 𝔄l) os i w (K: pctx 𝔅 (𝔄l !!ₗ i)) :
    PctxNoShr K → PctxNoShr (PUnionF UL tyl os i w K).
  Proof. done. Qed.
  Global Instance pctx_owned_path_union {UL 𝔅 𝔄l} (tyl: typel 𝔄l) os i w (K: pctx 𝔅 (𝔄l !!ₗ i)) :
    PctxOwnedPath K → PctxOwnedPath (PUnionF UL tyl os i w K).
  Proof. done. Qed.
  Lemma pctx_no_shr_field {𝔅 𝔄lb 𝔄 𝔄la} L u (lb: hlist lty 𝔄lb) (K: pctx 𝔅 𝔄)
      (la: hlist lty 𝔄la) : PctxNoShr K → PctxNoShr (GPField L u lb K la).
  Proof. done. Qed.
  Lemma pctx_owned_path_field {𝔅 𝔄lb 𝔄 𝔄la} L u (lb: hlist lty 𝔄lb) (K: pctx 𝔅 𝔄)
      (la: hlist lty 𝔄la) : PctxOwnedPath K → PctxOwnedPath (GPField L u lb K la).
  Proof. done. Qed.
  Global Instance pctx_no_shr_concat_l {𝔅 𝔄} (K: pctx 𝔅 (sliceₛ 𝔄)) r px :
    PctxNoShr K → PctxNoShr (PConcatL K r px).
  Proof. done. Qed.
  Global Instance pctx_no_shr_concat_r {𝔅 𝔄} l (K: pctx 𝔅 (sliceₛ 𝔄)) px :
    PctxNoShr K → PctxNoShr (PConcatR l K px).
  Proof. done. Qed.
  Global Instance pctx_no_shr_elem {𝔅 𝔄} w (K: pctx 𝔅 𝔄) : PctxNoShr K → PctxNoShr (PElem w K).
  Proof. done. Qed.
  Global Instance pctx_no_shr_sliceat {𝔅 𝔄} lt px w (K: pctx 𝔅 𝔄) :
    PctxNoShr K → PctxNoShr (PSliceAt lt px w K).
  Proof. done. Qed.
  Global Instance pctx_no_shr_asslice {𝔅 𝔄} n `{!ArrayLen n} ty (K: pctx 𝔅 (sliceₛ 𝔄)) :
    PctxNoShr K → PctxNoShr (PAsSlice n ty K).
  Proof. done. Qed.
  Global Instance pctx_owned_path_concat_l {𝔅 𝔄} (K: pctx 𝔅 (sliceₛ 𝔄)) r px :
    PctxOwnedPath K → PctxOwnedPath (PConcatL K r px).
  Proof. done. Qed.
  Global Instance pctx_owned_path_concat_r {𝔅 𝔄} l (K: pctx 𝔅 (sliceₛ 𝔄)) px :
    PctxOwnedPath K → PctxOwnedPath (PConcatR l K px).
  Proof. done. Qed.
  Global Instance pctx_owned_path_elem {𝔅 𝔄} w (K: pctx 𝔅 𝔄) : PctxOwnedPath K → PctxOwnedPath (PElem w K).
  Proof. done. Qed.
  Global Instance pctx_owned_path_sliceat {𝔅 𝔄} lt px w (K: pctx 𝔅 𝔄) :
    PctxOwnedPath K → PctxOwnedPath (PSliceAt lt px w K).
  Proof. done. Qed.
  Global Instance pctx_owned_path_asslice {𝔅 𝔄} n `{!ArrayLen n} ty (K: pctx 𝔅 (sliceₛ 𝔄)) :
    PctxOwnedPath K → PctxOwnedPath (PAsSlice n ty K).
  Proof. done. Qed.
  Global Instance pctx_no_shr_asarray {𝔅 𝔄} k `{!ArrayLen k} ty w (K: pctx 𝔅 (arrayₛ k 𝔄)) :
    PctxNoShr K → PctxNoShr (PAsArray k ty w K).
  Proof. done. Qed.
  Global Instance pctx_owned_path_asarray {𝔅 𝔄} k `{!ArrayLen k} ty w (K: pctx 𝔅 (arrayₛ k 𝔄)) :
    PctxOwnedPath K → PctxOwnedPath (PAsArray k ty w K).
  Proof. done. Qed.
  Global Instance pctx_no_shr_opened {𝔅 𝔄} (ty: type 𝔄) κo κl (K: pctx 𝔅 𝔄) :
    PctxNoShr K → PctxNoShr (POpened ty κo κl K).
  Proof. done. Qed.

  (** The sizedness conditions of the shared views ([shr_pctx_view] of [place_pshr.v]): the
      elements of the slice places and the referents of the resolved unique borrows are sized
      (for the shared view of an element, [node_view], and for the view of a resolved
      borrow). The pointees of the pointer steps need no condition: the nodes of unique
      borrows, shared references and owned pointers, and their views, are fat pointers for a
      slice referent ([uniq_node], [own_node], [view_own], [ptr_vcell]), and the sharing of an
      owned pointer is metadata-aware ([own_ty], [vbytes_shr]). The class is solved by
      the structure of the context and, for each element, by computation ([Sized]). *)
  Fixpoint pctx_sized {𝔅 𝔄} (K: pctx 𝔅 𝔄) : Prop :=
    match K with
    | PHole => True
    (* The field of a struct and the payload of a sum need no condition: they are sized
       when the struct or the sum has a value (their shared bytes have a valid range,
       [shr_pctx_view] of [place_pshr.v]). *)
    | GPField _ _ _ K _ | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | POpened _ _ _ K => pctx_sized K
    | @PResUniq _ 𝔄' _ K => syn_sized 𝔄' ∧ pctx_sized K
    | GPOwn _ _ K | PUniq _ K | PShr _ K => pctx_sized K
    (* The element of a slice place is sized (for its shared view, [node_view] of
       [place_pshr.v]). *)
    | @PElem _ 𝔄' _ K => syn_sized 𝔄' ∧ pctx_sized K
    | PConcatL K _ _ | PConcatR _ K _ | PAsSlice _ _ K => pctx_sized K
    (* The elements of a part seen as an array are sized. *)
    | @PAsArray _ 𝔄' _ _ _ _ K => syn_sized 𝔄' ∧ pctx_sized K
    | @PSliceAt _ 𝔄' _ _ _ K => syn_sized 𝔄' ∧ pctx_sized K
    end.

  Class PctxSized {𝔅 𝔄} (K: pctx 𝔅 𝔄) : Prop := pctx_sized_prop : pctx_sized K.

  Global Instance pctx_sized_hole {𝔅} : PctxSized (PHole (𝔅:=𝔅)).
  Proof. done. Qed.
  Global Instance pctx_sized_field {𝔅 𝔄lb 𝔄 𝔄la} L u (lb: hlist lty 𝔄lb) (K: pctx 𝔅 𝔄)
      (la: hlist lty 𝔄la) :
    PctxSized K → PctxSized (GPField L u lb K la).
  Proof. done. Qed.
  Global Instance pctx_sized_sum {EL 𝔅 𝔄l} (tyl: typel 𝔄l) i w
      (K: pctx 𝔅 (𝔄l !!ₗ i)) :
    PctxSized K → PctxSized (PSum EL tyl i w K).
  Proof. done. Qed.
  Global Instance pctx_sized_union {UL 𝔅 𝔄l} (tyl: typel 𝔄l) os i w
      (K: pctx 𝔅 (𝔄l !!ₗ i)) :
    PctxSized K → PctxSized (PUnionF UL tyl os i w K).
  Proof. done. Qed.
  Global Instance pctx_sized_opened {𝔅 𝔄} (ty: type 𝔄) κo κl (K: pctx 𝔅 𝔄) :
    PctxSized K → PctxSized (POpened ty κo κl K).
  Proof. done. Qed.
  Global Instance pctx_sized_own {𝔅 𝔄'} b n (K: pctx 𝔅 𝔄') :
    PctxSized K → PctxSized (GPOwn b n K).
  Proof. done. Qed.
  Global Instance pctx_sized_uniq {𝔅 𝔄'} κ (K: pctx 𝔅 𝔄') :
    PctxSized K → PctxSized (PUniq κ K).
  Proof. done. Qed.
  Global Instance pctx_sized_shr {𝔅 𝔄'} κ (K: pctx 𝔅 𝔄') :
    PctxSized K → PctxSized (PShr κ K).
  Proof. done. Qed.
  Global Instance pctx_sized_res_uniq {𝔅 𝔄'} `{!Sized 𝔄'} κ (K: pctx 𝔅 𝔄') :
    PctxSized K → PctxSized (PResUniq κ K).
  Proof. done. Qed.
  Global Instance pctx_sized_concat_l {𝔅 𝔄} (K: pctx 𝔅 (sliceₛ 𝔄)) r px :
    PctxSized K → PctxSized (PConcatL K r px).
  Proof. done. Qed.
  Global Instance pctx_sized_concat_r {𝔅 𝔄} l (K: pctx 𝔅 (sliceₛ 𝔄)) px :
    PctxSized K → PctxSized (PConcatR l K px).
  Proof. done. Qed.
  Global Instance pctx_sized_elem {𝔅 𝔄} `{!Sized 𝔄} w (K: pctx 𝔅 𝔄) :
    PctxSized K → PctxSized (PElem w K).
  Proof. done. Qed.
  Global Instance pctx_sized_asslice {𝔅 𝔄} n `{!ArrayLen n} ty (K: pctx 𝔅 (sliceₛ 𝔄)) :
    PctxSized K → PctxSized (PAsSlice n ty K).
  Proof. done. Qed.
  Global Instance pctx_sized_asarray {𝔅 𝔄} `{!Sized 𝔄} k `{!ArrayLen k} ty w (K: pctx 𝔅 (arrayₛ k 𝔄)) :
    PctxSized K → PctxSized (PAsArray k ty w K).
  Proof. done. Qed.
  Global Instance pctx_sized_sliceat {𝔅 𝔄} `{!Sized 𝔄} lt px w (K: pctx 𝔅 𝔄) :
    PctxSized K → PctxSized (PSliceAt lt px w K).
  Proof. done. Qed.

  Lemma pctx_ne_owned {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxOwnedPath K} e mm : pctx_ne K e mm = e.
  Proof.
    rename select (PctxOwnedPath K) into HK. rewrite /PctxOwnedPath in HK.
    induction K in HK, e, mm |- *; simpl; simpl in HK; naive_solver.
  Qed.

  (** Blocking a leaf below no unique borrow adds one receipt. *)
  Lemma lty_num_receipts_plug_uniq_blocked {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxOwnedPath K} (ty: type 𝔅) α :
    lty_num_receipts (pctx_plug K (UniqBlocked ty α)) 0 0 = lty_num_receipts (pctx_plug K (OfTy ty)) 0 0 + 1.
  Proof. rewrite !lty_num_receipts_plug /= pctx_ne_owned. lia. Qed.

  (** ** Ownership in [Owned] mode *)

  (** The ownership of fields [lts] (at the offsets [offsets], with refinements [rs]) in [Owned m]
      mode, at the flag [o] of [ltype_own_ogcp]. *)
  Definition fields_oown (o iv: bool) (m: nat) {𝔄l} (offsets: list nat) (lts: hlist lty 𝔄l)
      (rs: plist (λ 𝔅, prfn 𝔅) 𝔄l) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    fields_node offsets (hmap (λ _ lt, ltype_own_ogcp o false false iv lt (Owned m)) lts)
      (hcmap (λ _ lt, lty_pat lt) lts) rs d g tid l.

  (** The fields [lts] of a struct with an unsized tail at a fat position ([b]): the last one
      is at a fat position ([hmap_lastb]). *)
  Definition fields_ogown (o b iv: bool) (m: nat) {𝔄l} (offsets: list nat) (lts: hlist lty 𝔄l)
      (rs: plist (λ 𝔅, prfn 𝔅) 𝔄l) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    if b then fields_node offsets (hmap_lastb (λ _ b lt, ltype_own_ogcp o false b iv lt (Owned m)) true lts)
      (hcmap (λ _ lt, lty_pat lt) lts) rs d g tid l
    else fields_oown o iv m offsets lts rs d g tid l.
  Notation fields_own := (fields_oown false).
  Notation fields_gown := (fields_ogown false).

  (** ** The rest of a place at byte trees

      [pctx_obgownb bk … r tπh Xh bkh tπ …]: the rest of a place of context [K] at the backend
      [bk] of its root ([ltype_obownb]), at the byte tree [tπ] of the root, for the hole at the
      refinement [r], the byte tree [tπh], the exclusive bytes [Xh] (as a function of the
      length of the hole, [lty_xexcl]) and the backend
      [bkh] ([design_docs/union-counting.md], §3.3). The trees of the nodes on the path are
      built from the trees of the siblings and of the hole, and the pointee of each owned
      pointer on the path is at the bytes recorded by the pointer (its pin), in a region of its
      own (at the backend [[]]). The field of each unfolded union on the path is at the backend
      of the storage of the union ([union_cnode]): the frame holds the node without the field,
      whose exclusive bytes are those of the context of the hole ([pctx_excl]). *)

  (** The fields [lts] at byte trees, in [Owned m] mode, at the backend [bk]. *)
  Definition fields_obownb (bk: bkend) (o iv: bool) (m: nat) {𝔄l} (offsets: list nat) (lts: hlist lty 𝔄l)
      (rs: plist (λ 𝔅, prfn 𝔅) 𝔄l) (tπs: list (proph btree)) (d g: nat) (tid: thread_id)
      (l: thin_ptr) : iProp Σ :=
    fields_bnode offsets (hmap (λ _ lt, ltype_obownb bk o false false iv lt m) lts)
      (hcmap (λ _ lt, lty_pat lt) lts) rs tπs d g tid l.

  (** The fields [lts] of a struct with an unsized tail at a fat position ([b]): the last one
      is at a fat position. *)
  Definition fields_ogbownb (bk: bkend) (o b iv: bool) (m: nat) {𝔄l} (offsets: list nat) (lts: hlist lty 𝔄l)
      (rs: plist (λ 𝔅, prfn 𝔅) 𝔄l) (tπs: list (proph btree)) (d g: nat) (tid: thread_id)
      (l: thin_ptr) : iProp Σ :=
    if b then fields_bnode offsets (hmap_lastb (λ _ b lt, ltype_obownb bk o false b iv lt m) true lts)
      (hcmap (λ _ lt, lty_pat lt) lts) rs tπs d g tid l
    else fields_obownb bk o iv m offsets lts rs tπs d g tid l.
  Notation fields_obown := (fields_obownb []).
  Notation fields_ogbown := (fields_ogbownb []).

  (** The trees [ts] of the fields before the field at [o] (of tree [t]) are disjoint from it. *)
  Definition bt_before_disj (offsets: list nat) (ts: list btree) (o: nat) (t: btree) : Prop :=
    ∀ j o' t', j < length ts → offsets !! j = Some o' → ts !! j = Some t' →
      o' + length (bt_bytes t') ≤ o ∨ o + length (bt_bytes t) ≤ o'.

  (** The plug law of the masks of a region of [n] bytes whose hole has the tree [tπh]
      ([prfn_bmask_plug] at the slot of the hole). *)
  Definition pctx_mplug {𝔅 𝔄} (K: pctx 𝔅 𝔄) (x: ~~𝔄) (ζm: blk_map) (q: lpath) (r: prfn 𝔅)
      (pm: ptr_meta) (n: nat) (tπh: proph btree) : Prop :=
    pctx_in_region K → ∀ π (r'': prfn 𝔅), prfn_pmeta r'' = pm →
      prfn_bmask (pctx_rfn K x ζm q r'') n π =
        list_inserts (pctx_hole_offset K x) (prfn_bmask r'' (length (bt_bytes (tπh π))) π)
          (prfn_bmask (pctx_rfn K x ζm q r) n π).

  (** The exclusive bytes of a plugged place at the length [m] of its root ([slty_excl]), from
      those [Xh] of the hole as a function of the length of the hole ([lty_xexcl]): the length
      of the hole is known at a part of the slice place of an array. *)
  Fixpoint pctx_sexcl {𝔅 𝔄} (m: option nat) (K: pctx 𝔅 𝔄) (Xh: option nat → list nat) : list nat :=
    match K with
    | PHole => Xh m
    | @GPField _ 𝔄lb 𝔄 𝔄la L u lb K la =>
        concat (zip_with (λ o ks, (λ k, o + k)%nat <$> ks) (struct_goffsets L u (𝔄lb ++ 𝔄 :: 𝔄la) PMThin)
          (hcmap (λ _ lt, lty_excl lt) lb ++ pctx_sexcl None K Xh :: hcmap (λ _ lt, lty_excl lt) la))
    | GPOwn _ _ _ | PUniq _ _ | PShr _ _ | PResUniq _ _ => []
    | @PSum _ 𝔄l EL _ i _ K => (λ k, enum_offset EL 𝔄l i + k)%nat <$> pctx_sexcl None K Xh
    | @PUnionF _ 𝔄l UL _ os i _ K =>
        union_excl UL 𝔄l (<[fin_to_nat i := pctx_sexcl None K Xh]> (ults_excl os))
    | POpened _ _ _ K => pctx_sexcl m K Xh
    | PAsSlice n _ K => pctx_sexcl (Some n) K Xh
    | PAsArray _ _ _ K => pctx_sexcl None K Xh
    | @PConcatL _ 𝔄' K r px =>
        match m with
        | Some n => pctx_sexcl (Some (px_len px n `min` n)) K Xh ++
            ((λ k, px_len px n * syn_bsize 𝔄' + k)%nat <$> slty_excl (Some (n - px_len px n)) r)
        | None => pctx_sexcl None K Xh ++ ((λ k, px_len px 0 * syn_bsize 𝔄' + k)%nat <$> lty_excl r)
        end
    | @PConcatR _ 𝔄' l K px =>
        match m with
        | Some n => slty_excl (Some (px_len px n `min` n)) l ++
            ((λ k, px_len px n * syn_bsize 𝔄' + k)%nat <$> pctx_sexcl (Some (n - px_len px n)) K Xh)
        | None => lty_excl l ++ ((λ k, px_len px 0 * syn_bsize 𝔄' + k)%nat <$> pctx_sexcl None K Xh)
        end
    | @PElem _ 𝔄' _ K =>
        concat ((λ j, (λ k, j * syn_bsize 𝔄' + k)%nat <$> pctx_sexcl None K Xh) <$> seq 0 1)
    | @PSliceAt _ 𝔄' lt0 px _ K =>
        match m with
        | Some n => ((λ k, px_len px 0 * syn_bsize 𝔄' + k)%nat <$> pctx_sexcl None K Xh) ++
            concat ((λ j, if decide (j = px_len px 0) then [] else
              (λ k, j * syn_bsize 𝔄' + k)%nat <$> lty_excl lt0) <$> seq 0 n)
        | None => (λ k, px_len px 0 * syn_bsize 𝔄' + k)%nat <$> pctx_sexcl None K Xh
        end
    end.

  (** The exclusive bytes of a plugged place ([lty_excl]), from those [Xh] of the hole. *)
  Definition pctx_excl {𝔅 𝔄} (K: pctx 𝔅 𝔄) (Xh: option nat → list nat) : list nat :=
    pctx_sexcl None K Xh.

  Lemma slty_excl_plug {𝔅 𝔄} m (K: pctx 𝔅 𝔄) lt :
    slty_excl m (pctx_plug K lt) = pctx_sexcl m K (lty_xexcl lt).
  Proof.
    induction K in m, lt |- *; simpl; rewrite ?hcmap_app /= ?IHK //;
      try (destruct m; rewrite ?IHK //; fail).
    - by rewrite hcmap_hlist_set IHK.
  Qed.

  Lemma lty_excl_plug {𝔅 𝔄} (K: pctx 𝔅 𝔄) lt : lty_excl (pctx_plug K lt) = pctx_excl K (lty_xexcl lt).
  Proof. apply slty_excl_plug. Qed.

  Lemma lty_xexcl_plug {𝔅 𝔄} (K: pctx 𝔅 𝔄) lt :
    lty_xexcl (pctx_plug K lt) = λ m, pctx_sexcl m K (lty_xexcl lt).
  Proof. apply functional_extensionality=> m. apply slty_excl_plug. Qed.

  (** The length of the hole of [K] at a length [m] of its root ([Some n] at a part of the
      slice place of an array of [n] elements): the length at which [pctx_sexcl] takes the
      exclusive bytes of the hole. *)
  Fixpoint pctx_shlen {𝔅 𝔄} (m: option nat) (K: pctx 𝔅 𝔄) : option nat :=
    match K with
    | PHole => m
    | POpened _ _ _ K => pctx_shlen m K
    | PAsSlice n _ K => pctx_shlen (Some n) K
    | PConcatL K _ px => pctx_shlen (match m with Some n => Some (px_len px n `min` n) | None => None end) K
    | PConcatR _ K px => pctx_shlen (match m with Some n => Some (n - px_len px n) | None => None end) K
    | GPField _ _ _ K _ | GPOwn _ _ K | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | PElem _ K
    | PAsArray _ _ _ K | PSliceAt _ _ _ K | PUniq _ K | PShr _ K | PResUniq _ K => pctx_shlen None K
    end.

  Definition pctx_hlen {𝔅 𝔄} (K: pctx 𝔅 𝔄) : option nat := pctx_shlen None K.

  Lemma pctx_sexcl_ext {𝔅 𝔄} m (K: pctx 𝔅 𝔄) Xh Xh' :
    Xh (pctx_shlen m K) = Xh' (pctx_shlen m K) → pctx_sexcl m K Xh = pctx_sexcl m K Xh'.
  Proof.
    induction K in m |- *; intros H; cbn [pctx_sexcl pctx_shlen] in *; try done;
      try (by erewrite IHK); destruct m; by erewrite IHK.
  Qed.

  (** The exclusive bytes of the hole are used at its length only. *)
  Lemma pctx_sexcl_hlen {𝔅 𝔄} m (K: pctx 𝔅 𝔄) Xh :
    pctx_sexcl m K Xh = pctx_sexcl m K (λ _, Xh (pctx_shlen m K)).
  Proof. by apply pctx_sexcl_ext. Qed.

  Lemma pctx_excl_hlen {𝔅 𝔄} (K: pctx 𝔅 𝔄) Xh :
    pctx_excl K Xh = pctx_excl K (λ _, Xh (pctx_hlen K)).
  Proof. apply pctx_sexcl_hlen. Qed.

  (** ** The exclusive bytes at the refinements ([slty_vexcl]) *)

  (** The exclusive bytes of the fields [lts] at their refinements [rs]. *)
  Definition hvexcl {𝔅l} (lts: hlist lty 𝔅l) (rs: plist (λ 𝔅, prfn 𝔅) 𝔅l) : list (list nat) :=
    hcmap (λ _ fr, fr.1 fr.2) (hzip_with (G:=λ 𝔅, prfn 𝔅) (λ _, pair)
      (hmap (G:=λ 𝔅, prfn 𝔅 → list nat) (λ _ lt, slty_vexcl None lt) lts) rs).

  Lemma slty_vexcl_struct {𝔅l} m L u (lts: hlist lty 𝔅l) rs :
    slty_vexcl m (GStructLty L u lts) (inr rs) =
      concat (zip_with (λ o ks, (λ k, o + k)%nat <$> ks) (struct_goffsets L u 𝔅l PMThin) (hvexcl lts rs)).
  Proof. done. Qed.

  Lemma hvexcl_app {𝔅lb 𝔅la} (lb: hlist lty 𝔅lb) (la: hlist lty 𝔅la) rb ra :
    hvexcl (lb h++ la) (papp rb ra) = hvexcl lb rb ++ hvexcl la ra.
  Proof.
    induction lb as [|X Xl lt lb IH]; [done|]. destruct rb as [r rb].
    rewrite /hvexcl /=. f_equal. apply IH.
  Qed.

  Lemma hvexcl_cons {𝔅 𝔅l} (lt: lty 𝔅) (lts: hlist lty 𝔅l) r rs :
    hvexcl (lt +:: lts) (r -:: rs) = slty_vexcl None lt r :: hvexcl lts rs.
  Proof. done. Qed.

  Lemma ults_vexcl_set {𝔅l} (os: hlist (λ 𝔅, option (lty 𝔅)) 𝔅l) rs i lt r :
    ults_vexcl (hlist_set os i (Some lt)) (pset rs i (Some r)) =
      <[fin_to_nat i := slty_vexcl None lt r]> (ults_vexcl os rs).
  Proof.
    revert rs. induction os as [|X Xl o os IH]; intros rs; inv_fin i; [intros lt r|intros i lt r];
      destruct rs as [r0 rs]; [done|]. rewrite /ults_vexcl /=. f_equal. apply IH.
  Qed.

  Lemma ults_vexcl_set_none {𝔅l} (os: hlist (λ 𝔅, option (lty 𝔅)) 𝔅l) rs i b :
    ults_vexcl (hlist_set os i None) (pset rs i b) = <[fin_to_nat i := []]> (ults_vexcl os rs).
  Proof.
    revert rs. induction os as [|X Xl o os IH]; intros rs; inv_fin i; [intros b|intros i b];
      destruct rs as [r0 rs]; [done|]. rewrite /ults_vexcl /=. f_equal. apply IH.
  Qed.

  Lemma ults_vexcl_insert_pset {𝔅l} (os: hlist (λ 𝔅, option (lty 𝔅)) 𝔅l) rs i b X :
    <[fin_to_nat i := X]> (ults_vexcl os (pset rs i b)) = <[fin_to_nat i := X]> (ults_vexcl os rs).
  Proof.
    revert rs. induction os as [|Y Yl o os IH]; intros rs; inv_fin i; [intros b|intros i b];
      destruct rs as [r0 rs]; [done|]. rewrite /ults_vexcl /=. f_equal. apply IH.
  Qed.

  Lemma ults_vexcl_insert_uentries_pset {𝔅l} (os: hlist (λ 𝔅, option (lty 𝔅)) 𝔅l) ζm q xs i a X :
    <[fin_to_nat i := X]> (ults_vexcl os (uentries_rfn os ζm q (pset xs i a))) =
      <[fin_to_nat i := X]> (ults_vexcl os (uentries_rfn os ζm q xs)).
  Proof.
    rewrite -(ults_vexcl_insert_pset os (uentries_rfn os ζm q (pset xs i a)) i None)
      -(ults_vexcl_insert_pset os (uentries_rfn os ζm q xs) i None). by rewrite uentries_rfn_pset.
  Qed.

  (** The exclusive bytes of a blocked leaf do not depend on the refinement. *)
  Lemma slty_vexcl_rsblk {𝔄} (lt: lty 𝔄) m r r' :
    lty_rshape lt = RSBlk → slty_vexcl m lt r = slty_vexcl m lt r'.
  Proof.
    revert m r r'. induction 𝔄, lt using lty_ind'; intros mx r r' Hs; try done; cbn [lty_rshape] in Hs;
      cbn [slty_vexcl]; auto.
  Qed.

  (** The exclusive bytes of a slice place read its refinement through the element refinements. *)
  Local Lemma slty_vexcl_prfn_list_gen {𝔄} (lt: lty 𝔄) :
    match 𝔄 return lty 𝔄 → Prop with
    | sliceₛ _ => λ lt, ∀ m r, slty_vexcl m lt (inr (prfn_list r)) = slty_vexcl m lt r
    | _ => λ _, True
    end lt.
  Proof.
    induction 𝔄, lt using lty_ind'; try done; try (destruct 𝔄; done);
      try (destruct 𝔄; try done; intros m r; cbn [slty_vexcl]; by auto).
  Qed.

  Lemma slty_vexcl_prfn_list {𝔄} m (lt: lty (sliceₛ 𝔄)) r :
    slty_vexcl m lt (inr (prfn_list r)) = slty_vexcl m lt r.
  Proof. exact (slty_vexcl_prfn_list_gen lt m r). Qed.

  (** The exclusive bytes of a split slice at its refinement: those of its parts at theirs. *)
  Lemma slty_vexcl_concat_rfn {𝔄} m (l r: lty (sliceₛ 𝔄)) px xs ζm q :
    lty_rpshape l → lty_rpshape r →
    slty_vexcl m (ConcatLty l r px) (lty_rfn (ConcatLty l r px) xs ζm q) =
      match m with
      | Some n => slty_vexcl (Some (px_len px n `min` n)) l
            (lty_rfn l (take (px_len px (length xs)) xs) ζm (fcode 0 ++ q)) ++
          ((λ j, px_len px n * syn_bsize 𝔄 + j)%nat <$> slty_vexcl (Some (n - px_len px n)) r
            (lty_rfn r (drop (px_len px (length xs)) xs) ζm (fcode 1 ++ q)))
      | None => slty_vexcl None l (lty_rfn l (take (px_len px (length xs)) xs) ζm (fcode 0 ++ q)) ++
          ((λ j, px_len px 0 * syn_bsize 𝔄 + j)%nat <$>
            slty_vexcl None r (lty_rfn r (drop (px_len px (length xs)) xs) ζm (fcode 1 ++ q)))
      end.
  Proof.
    intros Hl Hr. cbn [slty_vexcl lty_rfn prfn_list].
    set k := px_len px (length xs).
    set A := prfn_list (lty_rfn l (take k xs) ζm (fcode 0 ++ q)).
    set B := prfn_list (lty_rfn r (drop k xs) ζm (fcode 1 ++ q)).
    have HA : length A = length (take k xs) by apply length_lty_rfn_rpshape.
    have HB : length B = length (drop k xs) by apply length_lty_rfn_rpshape.
    have Hlen : length (A ++ B) = length xs.
    { by rewrite length_app HA HB -length_app take_drop. }
    rewrite Hlen. fold k.
    have [Ht Hd] : take k (A ++ B) = A ∧ drop k (A ++ B) = B.
    { destruct (decide (k ≤ length xs)) as [Hk|Hk].
      - rewrite take_app_length' ?drop_app_length'; [done| |]; rewrite HA length_take; lia.
      - have HB0 : B = [] by apply nil_length_inv; rewrite HB length_drop; lia.
        rewrite HB0 app_nil_r take_ge ?drop_ge //; rewrite HA length_take; lia. }
    rewrite Ht Hd /A /B !lty_rfn_rpshape_join //.
  Qed.

  (** The places whose exclusive bytes at the refinement of a value depend neither on the
      blocking map nor on the path ([slty_vexcl_rfn_irrel]): the parts of the split slices and
      the slice places of arrays have the shapes of the interpretation ([lty_rpshape]), so that
      their element lists have the lengths of the values. The pointees of pointers are not
      visited (their bytes are not exclusive bytes of the place). *)
  Fixpoint lty_vshape {𝔄} (lt: lty 𝔄) : Prop :=
    match lt with
    | ShrBlocked lt' _ | OpenedLty lt' _ _ _ | AsArrayLty _ _ _ lt' | SumLty _ _ _ lt'
    | SliceLty lt' | ArrayLty _ lt' => lty_vshape lt'
    | AsSliceLty _ _ lt' => lty_rpshape lt' ∧ lty_vshape lt'
    | GStructLty _ _ lts => foldr and True (hcmap (λ _ lt, lty_vshape lt) lts)
    | SumAnyLty _ lts => foldr and True (hcmap (λ _ lt, lty_vshape lt) lts)
    | ConcatLty l r _ => lty_rpshape l ∧ lty_rpshape r ∧ lty_vshape l ∧ lty_vshape r
    | SliceAtLty l _ r => lty_vshape l ∧ lty_vshape r
    | UnionLty _ _ lts => foldr and True
        (hcmap (λ _ ol, match ol with Some lt => lty_vshape lt | None => True end) lts)
    | _ => True
    end.

  Local Lemma hvexcl_fields_rfn_irrel {𝔅l} (lts: hlist lty 𝔅l) ζm ζm' q q' j (x: plist (~~) 𝔅l) :
    HForall (λ _ lt, ∀ m y q q', slty_vexcl m lt (lty_rfn lt y ζm q) = slty_vexcl m lt (lty_rfn lt y ζm' q')) lts →
    hvexcl lts (fields_rfn ζm q lts j x) = hvexcl lts (fields_rfn ζm' q' lts j x).
  Proof.
    intros H. revert j x. induction H as [|X Xl lt lts Hlt _ IH]; intros j x; [done|].
    rewrite !fields_rfn_cons !hvexcl_cons. f_equal; [apply Hlt|apply IH].
  Qed.

  Local Lemma ults_vexcl_urfn_irrel {𝔅l} (lts: hlist (λ 𝔅, option (lty 𝔅)) 𝔅l) ζm ζm' q q' j
      (xs: plist (λ 𝔅, option (~~𝔅)) 𝔅l) :
    HForall (λ _ ol, ∀ lt, ol = Some lt → ∀ m y q q',
      slty_vexcl m lt (lty_rfn lt y ζm q) = slty_vexcl m lt (lty_rfn lt y ζm' q')) lts →
    ults_vexcl lts (urfn_entries (hmap (λ _ ol, match ol with Some lt => Some (lty_rfn lt) | None => None end) lts) ζm q j xs) =
      ults_vexcl lts (urfn_entries (hmap (λ _ ol, match ol with Some lt => Some (lty_rfn lt) | None => None end) lts) ζm' q' j xs).
  Proof.
    intros H. revert j xs. induction H as [|X Xl ol lts Hlt _ IH]; intros j xs; [done|].
    destruct xs as [x xs]. rewrite /ults_vexcl /=. f_equal; [|apply IH].
    destruct ol as [lt|]; [|done]. destruct x as [x|]; [|done]. by apply (Hlt lt).
  Qed.

  Lemma slty_vexcl_rfn_irrel {𝔄} (lt: lty 𝔄) m y ζm ζm' q q' :
    lty_vshape lt → slty_vexcl m lt (lty_rfn lt y ζm q) = slty_vexcl m lt (lty_rfn lt y ζm' q').
  Proof.
    revert m y q q'.
    induction 𝔄, lt as [𝔄 ty|𝔄 ty α|𝔄 lt κ' IH|𝔄 n lt IH|𝔄l L u lts IH|𝔄 ltc α IHc|𝔄l EL tyl i lt IH|𝔄 lt κ' IH|𝔄 ty|𝔄 lt κ' IH|𝔄 ty|𝔄 lt0 IH0|𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2|𝔄 n Hn ty0 lt IH|𝔄l UL tyl ults IHu|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX]
      using lty_ind'; intros mx y q q' Hv; cbn [lty_vshape] in Hv; try done.
    - rewrite !lty_rfn_struct !slty_vexcl_struct. f_equal. f_equal.
      apply hvexcl_fields_rfn_irrel. apply foldr_and_hcmap in Hv. apply HForall_hlookup_iff=> k.
      intros ????. apply (HForall_hlookup _ _ k IH), (HForall_hlookup _ _ k Hv).
    - by apply IHc.
    - cbn [lty_rfn]. destruct (psum_proj i y) as [y'|]; [|done]. cbn [slty_vexcl].
      rewrite /prfn_sum !psum_proj_pinj. f_equal. by apply IH.
    - cbn [lty_rfn slty_vexcl]. destruct mx; [|done]. f_equal. apply list_fmap_ext=> ? j _.
      f_equal. cbn [prfn_list]. rewrite !list_lookup_imap. destruct (_ !! j); cbn [fmap option_fmap option_map]; [by apply IH0|done].
    - cbn [lty_rfn slty_vexcl]. f_equal. apply list_fmap_ext=> ? j _. f_equal. cbn [prfn_list].
      rewrite !lookup_app !list_lookup_imap !length_imap.
      destruct (_ !! j); cbn [fmap option_fmap option_map]; [by apply IH|done].
    - destruct Hv as (Hr1 & Hr2 & Hv1 & Hv2). rewrite !slty_vexcl_concat_rfn //.
      destruct mx; by rewrite (IH1 _ _ _ (fcode 0 ++ q')) // (IH2 _ _ _ (fcode 1 ++ q')).
    - destruct Hv as [Hr Hv]. cbn [lty_rfn slty_vexcl].
      rewrite !parray_to_list_set; [|by rewrite length_lty_rfn_rpshape // length_array_to_list..].
      rewrite !slty_vexcl_prfn_list. by apply IH.
    - cbn [lty_rfn]. case_decide; [|done]. rewrite !slty_vexcl_union /ults_rvexcl. f_equal.
      apply ults_vexcl_urfn_irrel. apply foldr_and_hcmap in Hv. apply HForall_hlookup_iff=> k.
      intros lt Hk ????. have Hvk := HForall_hlookup _ _ k Hv. cbn in Hvk. rewrite Hk in Hvk.
      by apply (HForall_hlookup _ _ k IHu lt Hk).
    - by apply IHo.
    - cbn [slty_vexcl lty_rfn prfn_list]. rewrite /arr_rfn. case_decide; [|done].
      have Hna := lty_rshape_array _ lta.
      have Hs1 := lty_rfn_lshape lta (parray_set ka wa y) ζm (fcode 0 ++ q).
      have Hs2 := lty_rfn_lshape lta (parray_set ka wa y) ζm' (fcode 0 ++ q').
      rewrite /prfn_lshape in Hs1 Hs2.
      destruct (lty_rshape lta) eqn:Hb; try done.
      4: by apply slty_vexcl_rsblk.
      all: rewrite !arr_join_split //; by apply IHa.
    - cbn [lty_rfn]. destruct (to_xsum y) as [j y']. cbn [slty_vexcl].
      rewrite /prfn_sum !to_xsum_pinj !hmap_hlookup. f_equal.
      apply foldr_and_hcmap in Hv. apply (HForall_hlookup _ _ j IHs), (HForall_hlookup _ _ j Hv).
    - destruct Hv as [Hv1 Hv2]. cbn [lty_rfn slty_vexcl prfn_list]. rewrite !list_lookup_imap.
      have Hrest : ∀ n, concat ((λ j, if decide (j = px_len pxS 0) then [] else
          (λ k, j * syn_bsize 𝔄 + k)%nat <$> match imap (λ j0 x, if decide (j0 = px_len pxS 0)
            then lty_rfn ltX x ζm (fcode j0 ++ q) else lty_rfn ltS x ζm (fcode j0 ++ q)) y !! j with
            | Some e => slty_vexcl None ltS e | None => lty_excl ltS end) <$> seq 0 n) =
        concat ((λ j, if decide (j = px_len pxS 0) then [] else
          (λ k, j * syn_bsize 𝔄 + k)%nat <$> match imap (λ j0 x, if decide (j0 = px_len pxS 0)
            then lty_rfn ltX x ζm' (fcode j0 ++ q') else lty_rfn ltS x ζm' (fcode j0 ++ q')) y !! j with
            | Some e => slty_vexcl None ltS e | None => lty_excl ltS end) <$> seq 0 n).
      { intros n. f_equal. apply list_fmap_ext=> ? j _. case_decide as Hj; [done|].
        rewrite !list_lookup_imap. destruct (_ !! j); cbn [fmap option_fmap option_map]; [|done].
        rewrite !decide_False //. f_equal. by apply IHS. }
      destruct (_ !! px_len pxS 0) as [x|]; cbn [fmap option_fmap option_map].
      + rewrite !decide_True // (IHX _ _ _ (fcode (px_len pxS 0) ++ q')) //. destruct mx; [|done].
        by rewrite Hrest.
      + destruct mx; [|done]. by rewrite Hrest.
  Qed.

  (** The exclusive bytes of a plugged place at the length [m] of its root, at the value [x]
      of the root ([pctx_sexcl] with the siblings at their refinements), from those [Xh] of the
      hole (at its refinement) as a function of the length of the hole. *)
  Fixpoint pctx_svexcl {𝔅 𝔄} (m: option nat) (K: pctx 𝔅 𝔄) :
      ~~𝔄 → blk_map → lpath → (option nat → list nat) → list nat :=
    match K in pctx 𝔅 𝔄 return ~~𝔄 → blk_map → lpath → (option nat → list nat) → list nat with
    | PHole => λ _ _ _ Xh, Xh m
    | @GPField _ 𝔄lb 𝔄 𝔄la L u lb K la => λ x ζm q Xh,
        concat (zip_with (λ o ks, (λ k, o + k)%nat <$> ks) (struct_goffsets L u (𝔄lb ++ 𝔄 :: 𝔄la) PMThin)
          (hvexcl lb (fields_rfn ζm q lb 0 (psepl x)) ++
            pctx_svexcl None K (phd (psepr x)) ζm (fcode (length 𝔄lb) ++ q) Xh ::
            hvexcl la (fields_rfn ζm q la (S (length 𝔄lb)) (ptl (psepr x)))))
    | GPOwn _ _ _ | PUniq _ _ | PShr _ _ | PResUniq _ _ => λ _ _ _ _, []
    | @PSum _ 𝔄l EL _ i _ K => λ x ζm q Xh,
        match psum_proj i x with
        | Some y => (λ k, enum_offset EL 𝔄l i + k)%nat <$> pctx_svexcl None K y ζm (false :: q) Xh
        | None => []
        end
    | @PUnionF _ 𝔄l UL _ os i _ K => λ x ζm q Xh,
        match x.2 -!! i with
        | Some y => union_excl UL 𝔄l (<[fin_to_nat i := pctx_svexcl None K y ζm (fcode i ++ q) Xh]>
            (ults_vexcl os (uentries_rfn os ζm q x.2)))
        | None => []
        end
    | POpened _ _ _ K => pctx_svexcl m K
    | PAsSlice n _ K => λ xs ζm q Xh, pctx_svexcl (Some n) K (array_to_list xs) ζm (fcode 0 ++ q) Xh
    | PAsArray k _ w K => λ xs ζm q Xh, pctx_svexcl None K (parray_set k w xs) ζm (fcode 0 ++ q) Xh
    | @PConcatL _ 𝔄' K r px => λ xs ζm q Xh,
        let k := px_len px (length xs) in
        match m with
        | Some n => pctx_svexcl (Some (px_len px n `min` n)) K (take k xs) ζm (fcode 0 ++ q) Xh ++
            ((λ j, px_len px n * syn_bsize 𝔄' + j)%nat <$>
              slty_vexcl (Some (n - px_len px n)) r (lty_rfn r (drop k xs) ζm (fcode 1 ++ q)))
        | None => pctx_svexcl None K (take k xs) ζm (fcode 0 ++ q) Xh ++
            ((λ j, px_len px 0 * syn_bsize 𝔄' + j)%nat <$> slty_vexcl None r (lty_rfn r (drop k xs) ζm (fcode 1 ++ q)))
        end
    | @PConcatR _ 𝔄' l K px => λ xs ζm q Xh,
        let k := px_len px (length xs) in
        match m with
        | Some n => slty_vexcl (Some (px_len px n `min` n)) l (lty_rfn l (take k xs) ζm (fcode 0 ++ q)) ++
            ((λ j, px_len px n * syn_bsize 𝔄' + j)%nat <$>
              pctx_svexcl (Some (n - px_len px n)) K (drop k xs) ζm (fcode 1 ++ q) Xh)
        | None => slty_vexcl None l (lty_rfn l (take k xs) ζm (fcode 0 ++ q)) ++
            ((λ j, px_len px 0 * syn_bsize 𝔄' + j)%nat <$> pctx_svexcl None K (drop k xs) ζm (fcode 1 ++ q) Xh)
        end
    | @PElem _ 𝔄' w K => λ xs ζm q Xh,
        concat ((λ j, (λ k, j * syn_bsize 𝔄' + k)%nat <$> pctx_svexcl None K (hd w xs) ζm (fcode 0 ++ q) Xh)
          <$> seq 0 1)
    | @PSliceAt _ 𝔄' lt0 px w K => λ xs ζm q Xh,
        let ex := pctx_svexcl None K (nth (px_len px 0) xs w) ζm (fcode (px_len px 0) ++ q) Xh in
        match m with
        | Some n => ((λ k, px_len px 0 * syn_bsize 𝔄' + k)%nat <$> ex) ++
            concat ((λ j, if decide (j = px_len px 0) then [] else
              (λ k, j * syn_bsize 𝔄' + k)%nat <$> match xs !! j with
                | Some x => slty_vexcl None lt0 (lty_rfn lt0 x ζm (fcode j ++ q))
                | None => lty_excl lt0 end) <$> seq 0 n)
        | None => (λ k, px_len px 0 * syn_bsize 𝔄' + k)%nat <$> ex
        end
    end.

  Definition pctx_vexcl {𝔅 𝔄} (K: pctx 𝔅 𝔄) (x: ~~𝔄) (ζm: blk_map) (q: lpath)
      (Xh: option nat → list nat) : list nat :=
    pctx_svexcl None K x ζm q Xh.

  (** The exclusive bytes of the fields at a field step [PUnionF os i K] of a union with valid
      entries [xs]: the siblings at their refinements, the field [i] from those [Xh] of the
      hole, at the value [y] of the field. *)
  Definition uf_vexcl {𝔅 𝔄l} (os: hlist (λ 𝔄, option (lty 𝔄)) 𝔄l) (i: fin (length 𝔄l))
      (K: pctx 𝔅 (𝔄l !!ₗ i)) (xs: plist (λ 𝔅, option (~~𝔅)) 𝔄l) (y: ~~(𝔄l !!ₗ i)) (ζm: blk_map)
      (q: lpath) (Xh: option nat → list nat) : list (list nat) :=
    <[fin_to_nat i := pctx_vexcl K y ζm (fcode i ++ q) Xh]> (ults_vexcl os (uentries_rfn os ζm q xs)).

  Lemma pctx_svexcl_union {𝔅 𝔄l} m UL (tyl: typel 𝔄l) os i w (K: pctx 𝔅 (𝔄l !!ₗ i)) x ζm q Xh y :
    x.2 -!! i = Some y →
    pctx_svexcl m (PUnionF UL tyl os i w K) x ζm q Xh = union_excl UL 𝔄l (uf_vexcl os i K x.2 y ζm q Xh).
  Proof. intros Hy. by rewrite /= Hy. Qed.

  Lemma pctx_svexcl_ext {𝔅 𝔄} m (K: pctx 𝔅 𝔄) x ζm q Xh Xh' :
    Xh (pctx_shlen m K) = Xh' (pctx_shlen m K) → pctx_svexcl m K x ζm q Xh = pctx_svexcl m K x ζm q Xh'.
  Proof.
    induction K in m, x, q |- *; intros H; cbn [pctx_svexcl pctx_shlen] in *; try done;
      try (by erewrite IHK); try (destruct m; by erewrite IHK).
    - destruct (psum_proj i x); [|done]. by erewrite IHK.
    - destruct (x.2 -!! i); [|done]. by erewrite IHK.
  Qed.

  (** The exclusive bytes of a plugged place at its refinement. *)
  Lemma slty_vexcl_plug {𝔅 𝔄} m (K: pctx 𝔅 𝔄) lt x ζm q r :
    pctx_in K x → pctx_swf K → prfn_lshape lt r →
    slty_vexcl m (pctx_plug K lt) (pctx_rfn K x ζm q r) = pctx_svexcl m K x ζm q (lty_vxexcl lt r).
  Proof.
    induction K in m, x, q, lt, r |- *; intros Hin Hsw Hr; cbn [pctx_plug pctx_rfn pctx_svexcl pctx_in pctx_swf] in *;
      try done.
    - rewrite slty_vexcl_struct hvexcl_app hvexcl_cons. by rewrite IHK.
    - destruct (psum_proj i x) as [y|] eqn:Hy; [|done]. cbn [slty_vexcl].
      rewrite /prfn_sum psum_proj_pinj. by rewrite IHK.
    - destruct Hin as (Hp & Hk & Hs & Hsh & Hin). destruct Hsw as (_ & _ & Hsw).
      cbn [slty_vexcl prfn_list].
      rewrite length_app (length_pctx_rfn K) // length_lty_rfn_pshape // -length_app take_drop.
      rewrite take_app_length' ?drop_app_length'; [|by rewrite (length_pctx_rfn K) // length_take_le; lia..].
      rewrite slice_join_pctx_rfn // lty_rfn_pshape_join //. destruct m; by rewrite IHK.
    - destruct Hin as (Hp & Hk & Hsh & Hs & Hin). destruct Hsw as (_ & _ & Hsw).
      cbn [slty_vexcl prfn_list].
      rewrite length_app length_lty_rfn_pshape // (length_pctx_rfn K) // -length_app take_drop.
      rewrite take_app_length' ?drop_app_length'; [|by rewrite length_lty_rfn_pshape // length_take_le; lia..].
      rewrite slice_join_pctx_rfn // lty_rfn_pshape_join //. destruct m; by rewrite IHK.
    - destruct Hin as [Hl Hin]. destruct x as [|x0 [|x1 xs]]; [done| |done]. simpl. by rewrite IHK.
    - destruct Hin as [Hs Hin]. destruct Hsw as [_ Hsw]. cbn [slty_vexcl].
      rewrite parray_to_list_set; [|by rewrite (length_pctx_rfn K) // length_array_to_list].
      rewrite -(pctx_rfn_sstep K) //. by rewrite IHK.
    - destruct Hin as [Hp Hin]. destruct (x.2 -!! i) as [y|] eqn:Hy; [|done].
      rewrite decide_True // /union_get Hy slty_vexcl_union /ults_rvexcl ults_vexcl_set.
      by rewrite IHK.
    - by apply IHK.
    - destruct Hin as [Hl Hin]. cbn [slty_vexcl prfn_list]. rewrite arr_rfn_len //.
      have Hna := lty_rshape_array _ (pctx_plug K lt).
      have Hsh := pctx_rfn_lshape K lt (parray_set k w x) ζm (fcode 0 ++ q) r Hr. rewrite /prfn_lshape in Hsh.
      destruct (lty_rshape (pctx_plug K lt)) eqn:Hb; try done.
      all: try (rewrite (slty_vexcl_rsblk _ _ _ (pctx_rfn K (parray_set k w x) ζm (fcode 0 ++ q) r) Hb); by rewrite IHK).
      all: rewrite arr_join_split //; by rewrite IHK.
    - destruct Hin as (Hp & Hlt & Hin). cbn [slty_vexcl prfn_list].
      have [y Hy] : is_Some (x !! px_len px 0) by apply lookup_lt_is_Some.
      have Hny : nth (px_len px 0) x w = y by apply nth_lookup_Some.
      rewrite Hny in Hin. rewrite list_lookup_imap Hy /= decide_True // Hny IHK //.
      destruct m; [|done]. f_equal. f_equal. apply list_fmap_ext=> ? j _. case_decide as Hj; [done|].
      rewrite list_lookup_imap. destruct (_ !! j) as [y'|] eqn:Ej; cbn [fmap option_fmap option_map]; [|done].
      by rewrite decide_False.
  Qed.

  (** The byte-tree interpretations of the valid fields [os] of an unfolded union, at the flags
      [o], [c] ([union_cnode]). *)
  Definition ults_bcs (o c: bool) (m: nat) {𝔄l} (os: hlist (λ 𝔄, option (lty 𝔄)) 𝔄l)
      : hlist (λ 𝔅, option (ucfun 𝔅)) 𝔄l :=
    hmap (G:=λ 𝔅, option (ucfun 𝔅)) (λ _ ol, match ol with
      | Some lt => Some (λ bk', ltype_obownb bk' o c false false lt m) | None => None end) os.

  Fixpoint pctx_obgownb (bk: bkend) (o v iv: bool) {𝔅 𝔄} (K: pctx 𝔅 𝔄) (n: nat) (pm: ptr_meta)
      (m: nat) : ~~𝔄 → blk_map → lpath → prfn 𝔅 → proph btree → (option nat → list nat) → bkend → proph btree →
      nat → nat → thread_id → thin_ptr → iProp Σ :=
    match K in pctx 𝔅 𝔄 return
      ~~𝔄 → blk_map → lpath → prfn 𝔅 → proph btree → (option nat → list nat) → bkend → proph btree → nat →
      nat → thread_id → thin_ptr → iProp Σ with
    | PHole => λ _ _ _ _ tπh _ bkh tπ _ _ _ _, ⌜tπ = tπh ∧ bkh = bk⌝
    | @GPField _ 𝔄lb 𝔄 𝔄la L u lb K la => λ x ζm q r tπh Xh bkh tπ d g tid l,
        ∃ tπsb tπk tπsa bs,
          ⌜∀ π, tπ π = struct_tree (struct_goffsets L u (𝔄lb ++ 𝔄 :: 𝔄la) (pctx_rpmeta (GPField L u lb K la) x pm)) (tπsb ++ tπk :: tπsa) bs π⌝ ∗
          ⌜∀ π, struct_goffset L u (𝔄lb ++ 𝔄 :: 𝔄la) (pctx_rpmeta (GPField L u lb K la) x pm) (length 𝔄lb) + length (bt_bytes (tπk π)) ≤ length bs ∧
            bt_before_disj (struct_goffsets L u (𝔄lb ++ 𝔄 :: 𝔄la) (pctx_rpmeta (GPField L u lb K la) x pm)) ((λ tπ, tπ π) <$> tπsb)
              (struct_goffset L u (𝔄lb ++ 𝔄 :: 𝔄la) (pctx_rpmeta (GPField L u lb K la) x pm) (length 𝔄lb)) (tπk π)⌝ ∗
          fields_obownb bk o iv m (take (length 𝔄lb) (struct_goffsets L u (𝔄lb ++ 𝔄 :: 𝔄la) (pctx_rpmeta (GPField L u lb K la) x pm))) lb
            (fields_rfn ζm q lb 0 (psepl x)) tπsb d g tid l ∗
          pctx_obgownb bk o (v && u && hnilb la) iv K n pm m (phd (psepr x)) ζm (fcode (length 𝔄lb) ++ q)
            r tπh Xh bkh tπk d g tid (l +ₗ struct_goffset L u (𝔄lb ++ 𝔄 :: 𝔄la) (pctx_rpmeta (GPField L u lb K la) x pm) (length 𝔄lb)) ∗
          fields_ogbownb bk o (v && u) iv m (drop (S (length 𝔄lb)) (struct_goffsets L u (𝔄lb ++ 𝔄 :: 𝔄la) (pctx_rpmeta (GPField L u lb K la) x pm))) la
            (fields_rfn ζm q la (S (length 𝔄lb)) (ptl (psepr x))) tπsa d g tid l ∗
          struct_vpad_atb bk L u (𝔄lb ++ 𝔄 :: 𝔄la) (pctx_rpmeta (GPField L u lb K la) x pm) l bs
    (* The node of an owned pointer ([own_bnodeb]) at the metadata of its pointee (that of the
       hole along a tail path, [pctx_rpmeta]); its pointee is at a fat position, in a region of
       its own. *)
    | @GPOwn _ 𝔄' _ n' K => λ x ζm q r tπh Xh bkh tπ d g tid l,
        ∃ tπ', ptr_bcellb bk l x.1.1 (pctx_rpmeta K x.2 pm) tπ ∗
          ⌜oroot_okm 𝔄' x.1.1 (pctx_rpmeta K x.2 pm)⌝ ∗ vptr_okm 𝔄' x.1.1 (pctx_rpmeta K x.2 pm) ∗
          ▷^m (oroot_frm 𝔄' n' (pctx_rpmeta K x.2 pm) x.1.1) ∗ ⌜d ≠ 0%nat⌝ ∗
          ⌜∀ π, bt_bytes (tπ' π) = prfn_breg (pctx_rfn K x.2 ζm (false :: q) r) x.1.2 π⌝ ∗
          ⌜∀ π, bmark_ok (bt_marks (tπ' π)) x.1.2⌝ ∗
          ⌜pctx_mplug K x.2 ζm (false :: q) r pm (length x.1.2) tπh⌝ ∗
          pctx_obgownb [] o true false K n pm (m + 1) x.2 ζm (false :: q) r tπh Xh bkh tπ' (pred d) g tid x.1.1
    | @PSum _ 𝔄l EL tyl i _ K => λ x ζm q r tπh Xh bkh tπ d g tid l,
        match psum_proj i x with
        | Some y => ∃ b1 b2 tπ', ⌜∀ π, tπ π = bt_mid (inr <$> b1) (tπ' π) (inr <$> b2)⌝ ∗
            enum_rest_atb bk EL 𝔄l i l b1 b2 ∗
            pctx_obgownb bk o false true K n pm m y ζm (false :: q) r tπh Xh bkh tπ' d g tid
              (l +ₗ enum_offset EL 𝔄l i)
        | None => False
        end
    (* The field [i] of an unfolded union: the node ([union_cnode]) without the field (the
       valid entries are those of the valid fields; the exclusive bytes of the siblings are at
       their refinements, those of the field are those of [K] at the exclusive bytes [Xh] of
       the hole, [uf_vexcl]), whose field is at the backend
       of the storage, with the plug law of the masks of the field ([pctx_mplug]). *)
    | @PUnionF _ 𝔄l UL _ os i _ K => λ x ζm q r tπh Xh bkh tπ d g tid l,
        match x.2 -!! i with
        | Some y =>
            ⌜upat_p x.2 = uf_pat os i⌝ ∗ ⌜uapart UL 𝔄l (uf_pat os i)⌝ ∗
            ∃ γ fbs (tπs: fin (length 𝔄l) → proph btree),
              ⌜length fbs = union_size UL 𝔄l ∧ thin_ptr_aligned l (syn_align (unionₛ UL 𝔄l)) ∧
                union_tpin UL 𝔄l fbs (uf_pat os i) tπs tπ ∧ union_frest UL 𝔄l x.1 (uf_pat os i) fbs ∧
                union_cpins UL x.1 (pset (uentries_rfn os ζm q x.2) i
                  (Some (pctx_rfn K y ζm (fcode i ++ q) r))) tπ ∧
                union_tdep 𝔄l (uf_pat os i) tπs tπ ∧
                union_msep UL (pset (uentries_rfn os ζm q x.2) i
                  (Some (pctx_rfn K y ζm (fcode i ++ q) r))) ∧
                pctx_mplug K y ζm (fcode i ++ q) r pm (syn_bsize (𝔄l !!ₗ i)) tπh ∧
                uxnd (uf_pat os i) (uf_vexcl os i K x.2 y ζm q Xh)⌝ ∗
              ⌜γ ∈ (↑bkN : coPset)⌝ ∗ vc_sto γ (bkb bk) ∗
              bkslots γ l fbs (uslots UL 𝔄l (uf_pat os i) (union_excl UL 𝔄l (uf_vexcl os i K x.2 y ζm q Xh))) ∗
              ([∗ list] j ∈ fin_enum (length 𝔄l), if decide (j = i) then True else
                uchild (ults_bcs o false m os +!! j) (γ :: bk) (default PatLeaf (usib_pats os !! fin_to_nat j))
                  (uentries_rfn os ζm q x.2 -!! j) (tπs j) d g tid (l +ₗ union_offset UL 𝔄l j)) ∗
              pctx_obgownb (γ :: bk) o false false K n pm m y ζm (fcode i ++ q) r tπh Xh bkh (tπs i)
                d g tid (l +ₗ union_offset UL 𝔄l i)
        | None => False
        end
    (* An opened node: its tokens (two sets at [o = false], [lft_open_m]; transparent). *)
    | POpened _ κo κl K => λ x ζm q r tπh Xh bkh tπ d g tid l,
        lft_open_m o κo κl ∗ pctx_obgownb bk o v iv K n pm m x ζm q r tπh Xh bkh tπ d g tid l
    (* Below a unique borrow, the ownership does not split (see [pctx_acc.v]); below a
       shared reference, nothing is owned. *)
    | PUniq _ _ | PShr _ _ | PResUniq _ _ => λ _ _ _ _ _ _ _ _ _ _ _ _, False
    (* Slice places: the other part of a split slice, at its offset, and the pure facts of
       the node ([concat_bnode], [array_bnode] of one element, [asslice_bnode],
       [asarray_bnode]). *)
    | @PConcatL _ 𝔄' K r0 px => λ xs ζm q r tπh Xh bkh tπ d g tid l,
        ⌜px_ok px ∧ px_len px (length xs) ≤ length xs ∧ pctx_sstep K ∧ lty_pshape r0⌝ ∗
        ∃ tπ1 tπ2, ⌜∀ π, tπ π = bt_app (tπ1 π) (tπ2 π)⌝ ∗
          pctx_obgownb bk o false iv K n pm m (take (px_len px (length xs)) xs) ζm (fcode 0 ++ q) r tπh Xh bkh tπ1 d g tid l ∗
          ltype_obownb bk o false true iv r0 m (lty_pat r0) (lty_rfn r0 (drop (px_len px (length xs)) xs) ζm (fcode 1 ++ q))
            tπ2 d g tid (l +ₗ (px_len px (length xs) * syn_bsize 𝔄')%nat)
    | @PConcatR _ 𝔄' l0 K px => λ xs ζm q r tπh Xh bkh tπ d g tid l,
        ⌜px_ok px ∧ px_len px (length xs) ≤ length xs ∧ lty_pshape l0 ∧ pctx_sstep K⌝ ∗
        ∃ tπ1 tπ2, ⌜∀ π, tπ π = bt_app (tπ1 π) (tπ2 π)⌝ ∗
          ⌜∀ π, length (bt_bytes (tπ1 π)) = (px_len px (length xs) * syn_bsize 𝔄')%nat⌝ ∗
          ltype_obownb bk o false true iv l0 m (lty_pat l0) (lty_rfn l0 (take (px_len px (length xs)) xs) ζm (fcode 0 ++ q))
            tπ1 d g tid l ∗
          pctx_obgownb bk o false iv K n pm m (drop (px_len px (length xs)) xs) ζm (fcode 1 ++ q) r tπh Xh bkh tπ2 d g tid
            (l +ₗ (px_len px (length xs) * syn_bsize 𝔄')%nat)
    | PElem w K => λ xs ζm q r tπh Xh bkh tπ d g tid l,
        ⌜length xs = 1⌝ ∗ ∃ tπ1, ⌜∀ π, tπ π = elems_tree [tπ1] π⌝ ∗
          pctx_obgownb bk o false iv K n pm m (hd w xs) ζm (fcode 0 ++ q) r tπh Xh bkh tπ1 d g tid l
    | @PAsSlice _ 𝔄' n' _ _ K => λ xs ζm q r tπh Xh bkh tπ d g tid l,
        ⌜pctx_sstep K⌝ ∗
        pctx_obgownb bk o false iv K n pm m (array_to_list xs) ζm (fcode 0 ++ q) r tπh Xh bkh tπ d g tid l ∗
        struct_pad (array_lay n' 𝔄') (replicate n' 𝔄') l
    | PAsArray k _ w K => λ xs ζm q r tπh Xh bkh tπ d g tid l,
        ⌜length xs = k ∧ 0 < k⌝ ∗
        pctx_obgownb bk o false iv K n pm m (parray_set k w xs) ζm (fcode 0 ++ q) r tπh Xh bkh tπ d g tid l
    (* The other elements at [lt0] ([sliceat_bnode], at the flag [true]), the pure facts
       of the node, and the lengths of the trees of the other elements. *)
    | @PSliceAt _ 𝔄' lt0 px w K => λ xs ζm q r tπh Xh bkh tπ d g tid l,
        ⌜px_ok px ∧ px_len px 0 < length xs⌝ ∗
        ∃ tπs tπk, ⌜tπs !! px_len px 0 = Some tπk⌝ ∗ ⌜∀ π, tπ π = elems_tree tπs π⌝ ∗
          ⌜∀ π j tπj, j ≠ px_len px 0 → tπs !! j = Some tπj → length (bt_bytes (tπj π)) = syn_bsize 𝔄'⌝ ∗
          ([∗ list] j ↦ x; tπj ∈ xs; tπs, if decide (j = px_len px 0) then emp else
            ltype_obownb bk true false false iv lt0 m (lty_pat lt0) (lty_rfn lt0 x ζm (fcode j ++ q))
              tπj d g tid (l +ₗ (j * syn_bsize 𝔄')%nat)) ∗
          pctx_obgownb bk o false iv K n pm m (nth (px_len px 0) xs w) ζm (fcode (px_len px 0) ++ q) r
            tπh Xh bkh tπk d g tid (l +ₗ (px_len px 0 * syn_bsize 𝔄')%nat)
    end%I.
  Notation pctx_obgown := (pctx_obgownb []).

  (** The ownership of the rest of the place (at path [q], with current value [x] and
      blocking map [ζm]), for a hole of size [n], at the flag [o] of [ltype_own_ogcp]: the
      rest at byte trees, at any refinement, tree, exclusive bytes and backend of the hole. *)
  Definition pctx_ogown (o v iv: bool) {𝔅 𝔄} (K: pctx 𝔅 𝔄) (n: nat) (pm: ptr_meta) (m: nat)
      (x: ~~𝔄) (ζm: blk_map) (q: lpath) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    ∃ r tπh Xh bkh tπ, pctx_obgownb [] o v iv K n pm m x ζm q r tπh Xh bkh tπ d g tid l.

  Notation pctx_gown := (pctx_ogown false).
  Notation pctx_own := (pctx_gown false).

  (** The hole of [K] is at a fat position ([ltype_own_gcp]) if the root of [K] is at one
      ([b]) and [K] is a tail path: the empty context, or the tail of a struct with an unsized
      tail ([GPField L true lb K +[]]) with a tail path [K]
      ([design_docs/layout-meta-and-slices.md], §13.5). *)
  Fixpoint pctx_fat {𝔅 𝔄} (K: pctx 𝔅 𝔄) (b: bool) : bool :=
    match K with
    | PHole => b
    | GPField _ u _ K la => u && hnilb la && pctx_fat K b
    | POpened _ _ _ K => pctx_fat K b
    | _ => false
    end.

  Lemma pctx_fat_false {𝔅 𝔄} (K: pctx 𝔅 𝔄) : pctx_fat K false = false.
  Proof. induction K; simpl; rewrite ?IHK ?andb_false_r; done. Qed.

  (** A hole at a fat position has the kind and the sizedness of the root. *)
  Lemma pctx_fat_true {𝔅 𝔄} (K: pctx 𝔅 𝔄) b :
    pctx_fat K b = true → syn_kind 𝔅 = syn_kind 𝔄 ∧ syn_sized 𝔅 = syn_sized 𝔄.
  Proof.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la| | | | | | | | | | |? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|]; simpl; try done.
    destruct u; [|done]. destruct la; [|by rewrite andb_false_r]. simpl. intros Hf.
    destruct (IH Hf) as [Hk Hs]. rewrite Hk Hs syn_sized_tstruct. split; [|done].
    by rewrite /= fmap_app last_snoc.
  Qed.

  (** The flag of the hole of [K] in the interpretation of a place whose root is at the flag
      [v] ([ltype_own_gcp]): along tail steps it is that of the root ([pctx_fat]), and the body
      of a unique borrow is at a fat position ([ltype_own_uniq_cpd]; the flag only matters for
      the tail of a struct with an unsized tail there, and is ignored at the whole referent, in
      [Uniq] mode). *)
  Fixpoint pctx_hfat {𝔅 𝔄} (K: pctx 𝔅 𝔄) (v: bool) : bool :=
    match K with
    | PHole => v
    | GPField _ u _ K la => pctx_hfat K (u && hnilb la && v)
    | PUniq _ K | GPOwn _ _ K => pctx_hfat K true
    | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | PShr _ K | PResUniq _ K => pctx_hfat K false
    | POpened _ _ _ K => pctx_hfat K v
    | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PAsSlice _ _ K | PAsArray _ _ _ K
    | PSliceAt _ _ _ K => pctx_hfat K false
    end.

  (** The validity flag of the hole of [K] ([ltype_own_ogcp]) in a place whose root has the flag
      [iv]: [true] in the payload of an enum (the discriminator may read the bytes there),
      [false] in a field of a union and in the pointee of a pointer, that of the parent
      otherwise. *)
  Fixpoint pctx_hinv {𝔅 𝔄} (K: pctx 𝔅 𝔄) (iv: bool) : bool :=
    match K with
    | PHole => iv
    | PSum _ _ _ _ K => pctx_hinv K true
    | PUnionF _ _ _ _ _ K | PUniq _ K | GPOwn _ _ K | PShr _ K | PResUniq _ K => pctx_hinv K false
    | GPField _ _ _ K _ | POpened _ _ _ K | PConcatL K _ _ | PConcatR _ K _ | PElem _ K
    | PAsSlice _ _ K | PAsArray _ _ _ K | PSliceAt _ _ _ K => pctx_hinv K iv
    end.

  Lemma pctx_fat_hfat {𝔅 𝔄} (K: pctx 𝔅 𝔄) v : pctx_fat K v = true → pctx_hfat K v = true.
  Proof.
    induction K in v |- *; simpl; try done; [|by apply IHK].
    intros Hf. destruct u, (hnilb la); simpl in *; try done. by apply IHK.
  Qed.

  (** The ownership of the rest of the place implies that the value is of the
      variants of [K]. *)
  Lemma pctx_obgownb_in {iv: bool} {o v: bool} {𝔅 𝔄} bk (K: pctx 𝔅 𝔄) n pm m x ζm q r tπh Xh bkh tπ
      d g tid l :
    pctx_obgownb bk o v iv K n pm m x ζm q r tπh Xh bkh tπ d g tid l -∗ ⌜pctx_in K x⌝.
  Proof.
    induction K in bk, iv, v, m, x, q, r, tπh, tπ, d, l |- *; simpl.
    - by iIntros.
    - iIntros "(% & % & % & % & _ & _ & _ & A & _)". by iApply IHK.
    - iIntros "(% & _ & _ & _ & _ & _ & _ & _ & _ & A)". by iApply IHK.
    - destruct (psum_proj i x); [|by iIntros "[]"]. iIntros "(% & % & % & _ & _ & A)". by iApply IHK.
    - by iIntros "[]".
    - by iIntros "[]".
    - by iIntros "[]".
    - iIntros "(% & % & % & _ & A & _)". iDestruct (IHK with "A") as %?. iPureIntro. naive_solver.
    - iIntros "(% & % & % & _ & _ & _ & A)". iDestruct (IHK with "A") as %?. iPureIntro. naive_solver.
    - iIntros "(% & % & _ & A)". iDestruct (IHK with "A") as %?. iPureIntro. naive_solver.
    - iIntros "(% & A & _)". iDestruct (IHK with "A") as %?. iPureIntro. naive_solver.
    - destruct (x.2 -!! i) eqn:Hy; [|by iIntros "[]"].
      iIntros "(%Hp & _ & % & % & % & _ & _ & _ & _ & _ & A)". iDestruct (IHK with "A") as %?.
      iPureIntro. by split.
    - iIntros "(_ & A)". by iApply IHK.
    - iIntros "(% & A)". iDestruct (IHK with "A") as %?. iPureIntro. naive_solver.
    - iIntros "(% & % & % & % & % & % & _ & A)". iDestruct (IHK with "A") as %?. iPureIntro. naive_solver.
  Qed.

  Lemma pctx_own_in {iv: bool} {o v: bool} {𝔅 𝔄} (K: pctx 𝔅 𝔄) n pm m x ζm q d g tid l :
    pctx_ogown o v iv K n pm m x ζm q d g tid l -∗ ⌜pctx_in K x⌝.
  Proof. iIntros "(% & % & % & % & % & A)". by iApply pctx_obgownb_in. Qed.

  Lemma pctx_size_bsize {𝔅 𝔄} (K: pctx 𝔅 𝔄) : pctx_size K (syn_bsize 𝔅) = syn_bsize 𝔄.
  Proof. by destruct K. Qed.


  (** A valid range of the size of the value-dependent MiniRust type of a value is a valid
      range of its size. *)
  Lemma vmty_valid_vbsize {𝔄} (x: ~~𝔄) l :
    ptr_valid_range l (mty_size (syn_vmty x)) → ptr_valid_range l (syn_vbsize x).
  Proof.
    destruct (decide (syn_sized 𝔄)) as [Hs|Hs].
    { rewrite syn_vmty_sized // syn_vbsize_sized //. }
    destruct (syn_unsized _ Hs) as [[𝔅 ->]|[[m ->]|[(H & 𝔄l & ->)|[[m ->]|[𝔐 ->]]]]]; intros Hv; [|done|done|done|done].
    destruct (decide (syn_sized 𝔅)) as [H𝔅|H𝔅].
    + by rewrite syn_vmty_slice // mty_size_array in Hv.
    + exfalso. apply (syn_sized_slice 𝔅). apply (ptr_valid_range_sized l).
      move: Hv. rewrite /syn_vmty /syn_bsize /syn_mty /syn_sized /= in H𝔅 |- *.
      by destruct (syn_meta 𝔅).
  Qed.

  (** The fields of a value of a struct with an unsized tail lie within its value-dependent
      bytes ([syn_vmty_tstruct]). *)
  Lemma tstruct_fields_vbound L 𝔄l 𝔗 (x: ~~(gstructₛ L true (𝔄l ++ [𝔗]))) :
    Forall (λ f, f.1 + mty_size f.2 ≤ syn_vbsize x)%nat
      (zip (tstruct_goffsets L (𝔄l ++ [𝔗]) (syn_pmeta x)) ((syn_mty <$> 𝔄l) ++ [syn_vmty (plast x)])).
  Proof.
    have Hwf := syn_vmty_wf x. rewrite syn_vmty_tstruct in Hwf.
    rewrite /syn_vbsize syn_vmty_tstruct tstruct_goffsets_snoc (syn_pmeta_tstruct x) tail_align_vmty.
    by apply mty_wf_tuple_inv in Hwf as (_ & ? & _).
  Qed.

  Lemma tstruct_tail_vbound L 𝔄l 𝔗 (x: ~~(gstructₛ L true (𝔄l ++ [𝔗]))) l :
    ptr_valid_range l (syn_vbsize x) →
    ptr_valid_range (l +ₗ struct_goffset L true (𝔄l ++ [𝔗]) (syn_pmeta x) (length 𝔄l)) (syn_vbsize (plast x)).
  Proof.
    intros Hl. apply vmty_valid_vbsize. eapply ptr_valid_range_shift; [done|].
    have Hb := tstruct_fields_vbound L 𝔄l 𝔗 x.
    have Hlen : length (struct_hlay L (syn_mty <$> 𝔄l)).(sl_offsets) = length 𝔄l.
    { destruct (struct_hlay_wf L (syn_mty <$> 𝔄l) (syn_mty_wf_list _)) as [Hl' _].
      by rewrite Hl' length_fmap. }
    rewrite /struct_goffset tstruct_goffsets_snoc lookup_app_r Hlen ?Nat.sub_diag //=.
    move: Hb. rewrite tstruct_goffsets_snoc zip_with_app; [|by rewrite length_fmap].
    rewrite Forall_app Forall_singleton. intros [_ Hb]. exact Hb.
  Qed.

  Lemma tstruct_head_vbound L 𝔄lb 𝔄 𝔄la (x: ~~(gstructₛ L true (𝔄lb ++ 𝔄 :: 𝔄la))) l :
    𝔄la ≠ [] → ptr_valid_range l (syn_vbsize x) →
    ptr_valid_range (l +ₗ struct_goffset L true (𝔄lb ++ 𝔄 :: 𝔄la) (syn_pmeta x) (length 𝔄lb)) (syn_bsize 𝔄).
  Proof.
    intros Hne Hl. destruct (exists_last Hne) as (𝔄m & 𝔗 & Heq).
    have E : 𝔄lb ++ 𝔄 :: 𝔄la = (𝔄lb ++ 𝔄 :: 𝔄m) ++ [𝔗] by rewrite Heq -app_assoc.
    revert x Hl. rewrite E. intros x Hl.
    eapply ptr_valid_range_shift; [done|].
    have Hb := tstruct_fields_vbound L (𝔄lb ++ 𝔄 :: 𝔄m) 𝔗 x.
    have Hlen : length (struct_hlay L (syn_mty <$> 𝔄lb ++ 𝔄 :: 𝔄m)).(sl_offsets) =
      length (𝔄lb ++ 𝔄 :: 𝔄m).
    { destruct (struct_hlay_wf L (syn_mty <$> 𝔄lb ++ 𝔄 :: 𝔄m) (syn_mty_wf_list _)) as [Hl' _].
      by rewrite Hl' length_fmap. }
    have [o Ho] : is_Some ((struct_hlay L (syn_mty <$> 𝔄lb ++ 𝔄 :: 𝔄m)).(sl_offsets) !! length 𝔄lb).
    { apply lookup_lt_is_Some. rewrite Hlen length_app /=. lia. }
    rewrite /struct_goffset tstruct_goffsets_snoc lookup_app_l; [|rewrite Hlen length_app /=; lia].
    rewrite Ho /=.
    have Hf : zip (tstruct_goffsets L ((𝔄lb ++ 𝔄 :: 𝔄m) ++ [𝔗]) (syn_pmeta x))
        ((syn_mty <$> 𝔄lb ++ 𝔄 :: 𝔄m) ++ [syn_vmty (plast x)]) !! length 𝔄lb =
      Some (o, syn_mty 𝔄).
    { rewrite tstruct_goffsets_snoc lookup_zip_with !lookup_app_l;
        [|rewrite ?length_fmap ?Hlen length_app /=; lia..].
      by rewrite Ho /= list_lookup_fmap list_lookup_middle. }
    have := Forall_lookup_1 _ _ _ _ Hb Hf. done.
  Qed.

  (** A field of a value at a valid range lies at a valid range. *)
  Lemma struct_field_vbound L u 𝔄lb 𝔄 𝔄la (x: ~~(gstructₛ L u (𝔄lb ++ 𝔄 :: 𝔄la))) l :
    ptr_valid_range l (syn_vbsize x) →
    ptr_valid_range (l +ₗ struct_goffset L u (𝔄lb ++ 𝔄 :: 𝔄la) (syn_pmeta x) (length 𝔄lb))
      (syn_vbsize (phd (psepr x))).
  Proof.
    destruct u.
    - destruct 𝔄la as [|𝔅 𝔄la].
      + apply (tstruct_tail_vbound L 𝔄lb 𝔄 x).
      + intros Hl. have Hl' := tstruct_head_vbound L 𝔄lb 𝔄 (𝔅 :: 𝔄la) x l ltac:(done) Hl.
        by rewrite syn_vbsize_sized; [|eapply ptr_valid_range_sized].
    - intros Hl.
      have Hl' : ptr_valid_range (l +ₗ struct_offset L (𝔄lb ++ 𝔄 :: 𝔄la) (length 𝔄lb)) (syn_bsize 𝔄).
      { eapply ptr_valid_range_shift; [done|]. apply struct_offset_bound. }
      by rewrite syn_vbsize_sized; [|eapply ptr_valid_range_sized].
  Qed.

  (** The offset of a field other than a tail of a trait-object kind does not depend on the
      metadata of the struct. *)
  Lemma struct_goffset_field_static L u 𝔄lb 𝔄 𝔄la (la: hlist lty 𝔄la) pm pm' :
    u && hnilb la && bool_decide (syn_kind 𝔄 = MKVtable) = false →
    struct_goffset L u (𝔄lb ++ 𝔄 :: 𝔄la) pm (length 𝔄lb) =
      struct_goffset L u (𝔄lb ++ 𝔄 :: 𝔄la) pm' (length 𝔄lb).
  Proof.
    destruct u; [|done]. destruct la as [|𝔅 𝔅l lt la']; cbn [andb hnilb]; intros Hk.
    - apply struct_goffset_nodyn. cbn [syn_kind]. rewrite fmap_app /= last_snoc /=.
      by apply bool_decide_eq_false in Hk.
    - have Hne : 𝔅 :: 𝔅l ≠ [] by done. destruct (exists_last Hne) as (𝔄m & 𝔗 & Heq).
      rewrite Heq (_: 𝔄lb ++ 𝔄 :: 𝔄m ++ [𝔗] = (𝔄lb ++ 𝔄 :: 𝔄m) ++ [𝔗]);
        [|by rewrite -app_assoc].
      have Hlen : length (struct_hlay L (syn_mty <$> 𝔄lb ++ 𝔄 :: 𝔄m)).(sl_offsets) =
        length (𝔄lb ++ 𝔄 :: 𝔄m).
      { destruct (struct_hlay_wf L (syn_mty <$> 𝔄lb ++ 𝔄 :: 𝔄m) (syn_mty_wf_list _)) as [Hl' _].
        by rewrite Hl' length_fmap. }
      rewrite /struct_goffset !tstruct_goffsets_snoc !lookup_app_l //; rewrite Hlen length_app /=; lia.
  Qed.

  Lemma pctx_rpmeta_get {𝔅 𝔄} (K: pctx 𝔅 𝔄) x pm :
    pm = syn_pmeta (pctx_get K x) → pctx_rpmeta K x pm = syn_pmeta x.
  Proof.
    revert x. induction K; intros x Hr; try done.
    2: { simpl in *. by apply IHK. }
    simpl. destruct u; [|done].
    change (default PMThin (last (fields_pmeta x))) with (syn_pmeta (𝔄:=gstructₛ L true _) x).
    destruct (papp_ex x) as (xb & [y xa] & ->). rewrite /= papp_sepr /= in Hr |- *.
    have E := fields_pmeta_app (𝔅l:=𝔄 :: 𝔄la) xb (y -:: xa). rewrite /fields_pmeta in E |- *.
    rewrite E last_app /= IHK // last_cons. by destruct (last _).
  Qed.

  Lemma pctx_rfn_pmeta_get {𝔅 𝔄} (K: pctx 𝔅 𝔄) x ζm q r :
    pctx_swf K → pctx_tpmok K → prfn_pmeta r = syn_pmeta (pctx_get K x) →
    prfn_pmeta (pctx_rfn K x ζm q r) = syn_pmeta x.
  Proof. intros. rewrite pctx_rfn_rpmeta //. by apply pctx_rpmeta_get. Qed.

  Lemma le_add_sub_le (a b: nat) : a ≤ b → a + (b - a) ≤ b.
  Proof. lia. Qed.

  (** The depth of the place is at least the number of owned pointers above the hole. *)
  Lemma pctx_obgownb_mode_le {iv: bool} {o v: bool} {𝔅 𝔄} bk (K: pctx 𝔅 𝔄) n pm m x ζm q r tπh Xh bkh
      tπ d g tid l :
    pctx_obgownb bk o v iv K n pm m x ζm q r tπh Xh bkh tπ d g tid l -∗ ⌜pctx_mode K 0 ≤ d⌝.
  Proof.
    induction K in bk, iv, v, m, x, q, r, tπh, tπ, d, l |- *; simpl.
    - iIntros "_"; iPureIntro; lia.
    - iIntros "(% & % & % & % & _ & _ & _ & A & _)". by iApply IHK.
    - iIntros "(% & _ & _ & _ & _ & %Hd & _ & _ & _ & A)". iDestruct (IHK with "A") as %?.
      rewrite pctx_mode_add. iPureIntro. lia.
    - destruct (psum_proj i x); [|by iIntros "[]"]. iIntros "(% & % & % & _ & _ & A)". by iApply IHK.
    - by iIntros "[]".
    - by iIntros "[]".
    - by iIntros "[]".
    - iIntros "(_ & % & % & _ & A & _)". by iApply IHK.
    - iIntros "(_ & % & % & _ & _ & _ & A)". by iApply IHK.
    - iIntros "(_ & % & _ & A)". by iApply IHK.
    - iIntros "(_ & A & _)". by iApply IHK.
    - destruct (x.2 -!! i); [|by iIntros "[]"].
      iIntros "(_ & _ & % & % & % & _ & _ & _ & _ & _ & A)". by iApply IHK.
    - iIntros "(_ & A)". by iApply IHK.
    - iIntros "(_ & A)". by iApply IHK.
    - iIntros "(_ & % & % & _ & _ & _ & _ & A)". by iApply IHK.
  Qed.

  Lemma pctx_own_mode_le {iv: bool} {o v: bool} {𝔅 𝔄} (K: pctx 𝔅 𝔄) n pm m x ζm q d g tid l :
    pctx_ogown o v iv K n pm m x ζm q d g tid l -∗ ⌜pctx_mode K 0 ≤ d⌝.
  Proof. iIntros "(% & % & % & % & % & A)". by iApply pctx_obgownb_mode_le. Qed.

  (** A hole at a fat position below an owned pointer (not on a tail path of the root) is sized
      or has a length: the facts of the pointee of the owned pointer ([oroot_okm]), along the
      tail path to the hole ([pctx_fat_true]). *)
  Lemma pctx_obgownb_hfat_kind {iv: bool} {o v: bool} {𝔅 𝔄} bk (K: pctx 𝔅 𝔄) n pm m x ζm q r tπh Xh
      bkh tπ d g tid l :
    pctx_obgownb bk o v iv K n pm m x ζm q r tπh Xh bkh tπ d g tid l -∗
    ⌜pctx_fat K v = false → pctx_hfat K v = true → syn_sized 𝔅 ∨ syn_kind 𝔅 ≠ MKThin⌝.
  Proof.
    induction K in bk, iv, v, m, x, q, r, tπh, tπ, d, l |- *; simpl; try (by iIntros "[]").
    - iIntros "_"; iPureIntro; by intros ->.
    - iIntros "(% & % & % & % & _ & _ & _ & A & _)". iDestruct (IHK with "A") as %IH. iPureIntro.
      intros Hf Hh. destruct u, (hnilb la), v; simpl in *; apply IH; rewrite ?pctx_fat_false; done.
    - iIntros "(% & _ & %Hok & _ & _ & _ & _ & _ & _ & A)". iDestruct (IHK with "A") as %IH. iPureIntro.
      intros _ Hh. destruct (pctx_fat K true) eqn:Hf; [|by apply IH].
      destruct (pctx_fat_true K true Hf) as [Hk Hs]. rewrite Hk Hs.
      destruct Hok as (_ & [?|(? & _)] & _); by [left|right].
    - destruct (psum_proj i x); [|by iIntros "[]"]. iIntros "(% & % & % & _ & _ & A)".
      iDestruct (IHK with "A") as %IH. iPureIntro. intros _ Hh. apply IH; [apply pctx_fat_false|done].
    - iIntros "(_ & % & % & _ & A & _)". iDestruct (IHK with "A") as %IH. iPureIntro.
      intros _ Hh. apply IH; [apply pctx_fat_false|done].
    - iIntros "(_ & % & % & _ & _ & _ & A)". iDestruct (IHK with "A") as %IH. iPureIntro.
      intros _ Hh. apply IH; [apply pctx_fat_false|done].
    - iIntros "(_ & % & _ & A)". iDestruct (IHK with "A") as %IH. iPureIntro. intros _ Hh.
      apply IH; [apply pctx_fat_false|done].
    - iIntros "(_ & A & _)". iDestruct (IHK with "A") as %IH. iPureIntro. intros _ Hh.
      apply IH; [apply pctx_fat_false|done].
    - destruct (x.2 -!! i); [|by iIntros "[]"].
      iIntros "(_ & _ & % & % & % & _ & _ & _ & _ & _ & A)".
      iDestruct (IHK with "A") as %IH. iPureIntro. intros _ Hh. apply IH; [apply pctx_fat_false|done].
    - iIntros "(_ & A)". by iDestruct (IHK with "A") as %IH.
    - iIntros "(_ & A)". iDestruct (IHK with "A") as %IH. iPureIntro. intros _ Hh.
      apply IH; [apply pctx_fat_false|done].
    - iIntros "(_ & % & % & _ & _ & _ & _ & A)". iDestruct (IHK with "A") as %IH. iPureIntro.
      intros _ Hh. apply IH; [apply pctx_fat_false|done].
  Qed.

  Lemma pctx_own_hfat_kind {iv: bool} {o v: bool} {𝔅 𝔄} (K: pctx 𝔅 𝔄) n pm m x ζm q d g tid l :
    pctx_ogown o v iv K n pm m x ζm q d g tid l -∗
    ⌜pctx_fat K v = false → pctx_hfat K v = true → syn_sized 𝔅 ∨ syn_kind 𝔅 ≠ MKThin⌝.
  Proof. iIntros "(% & % & % & % & % & A)". by iApply pctx_obgownb_hfat_kind. Qed.

  Global Instance shr_root_expr_closed 𝔄 e : Closed [] e → Closed [] (shr_root_expr 𝔄 e).
  Proof. by destruct (syn_kind 𝔄). Qed.

  (** The address of the referent of a pointer to a value of [𝔄] stored at the address [e]: the
      load of the pointer (a fat pointer, MiniRust's wide pointer, for a slice:
      [ptr_mty (syn_kind 𝔄)]), and its address ([shr_root_expr]). *)
  Definition ptr_load_expr (𝔄: syn_type) (e: expr) : expr :=
    shr_root_expr 𝔄 (Load Na1Ord (ptr_mty (syn_kind 𝔄)) e).

  Global Instance ptr_load_expr_closed 𝔄 e : Closed [] e → Closed [] (ptr_load_expr 𝔄 e).
  Proof. intros. apply shr_root_expr_closed. rewrite /Closed /=. done. Qed.

  (** ** The place expression of a context

      [pctx_place K r] is the place expression ([typing/place_expr.v]) of the hole of [K],
      from the place expression [r] of its root ([design_docs/place-expressions.md], §4.3).
      Each step has the metadata kind of its own referent: a pointer step ([POwn], [PUniq],
      [PShr], [PResUniq]) dereferences a pointer of the kind of its pointee, with the layout
      of its pointee for the flag [aligned] ([PEPtr]); the step of a local ([PLocal]) is not
      checked (MiniRust's [Local]: [PEAt] for a sized local); the tail of a
      struct with an unsized tail has the kind of the tail (it keeps the metadata), the other
      fields, the payloads of sums and unions and the elements are thin, and the slice steps
      are slices. *)
  Fixpoint pctx_place {𝔅 𝔄} (K: pctx 𝔅 𝔄) (r: place_expr) : place_expr :=
    match K with
    | PHole => r
    | @GPField _ 𝔄lb 𝔄 𝔄la L u _ K la =>
        pctx_place K (if u && hnilb la && bool_decide (syn_kind 𝔄 = MKVtable)
          then PETail (sl_size (struct_hlay L (syn_mty <$> 𝔄lb))) (lm_strategy (syn_meta 𝔄)) r
          else PEField (struct_goffset L u (𝔄lb ++ 𝔄 :: 𝔄la) PMThin (length 𝔄lb))
            (if u && hnilb la then syn_kind 𝔄 else MKThin) r)
    | @PSum _ 𝔄l EL _ i _ K => pctx_place K (PEField (enum_offset EL 𝔄l i) MKThin (PEDowncast i r))
    | @PUnionF _ 𝔄l UL _ _ i _ K => pctx_place K (PEField (union_offset UL 𝔄l i) MKThin r)
    | POpened _ _ _ K => pctx_place K r
    | @GPOwn _ 𝔄' b _ K =>
        pctx_place K (PEDeref (syn_kind 𝔄') (if b then None else Some (lm_strategy (syn_meta 𝔄'))) r)
    | @PUniq _ 𝔄' _ K | @PShr _ 𝔄' _ K | @PResUniq _ 𝔄' _ K => pctx_place K (PEPtr 𝔄' r)
    | PConcatL K _ px => pctx_place K (PESubL px r)
    | @PConcatR _ 𝔄' _ K px => pctx_place K (PESubR px (syn_bsize 𝔄') r)
    | PElem _ K => pctx_place K (PEElem r)
    | PAsSlice n _ K => pctx_place K (PEUnsize n r)
    | PAsArray _ _ _ K => pctx_place K (PEAsArray r)
    | @PSliceAt _ 𝔄' _ px _ K => pctx_place K (PEIndex px (syn_bsize 𝔄') r)
    end.

  Lemma pctx_place_nonval {𝔅 𝔄} (K: pctx 𝔅 𝔄) r :
    pe_nonval r → pe_nonval (pctx_place K r).
  Proof. induction K in r |- *; simpl; try done; intros; apply IHK; by try case_match. Qed.

  (** The paths of the slice steps of [K] are closed ([px_closed]; from the well-formedness of
      the place type, [pctx_pclosed_of_wf]). *)
  Fixpoint pctx_pclosed {𝔅 𝔄} (K: pctx 𝔅 𝔄) : Prop :=
    match K with
    | PHole => True
    | PConcatL K _ px | PConcatR _ K px | PSliceAt _ px _ K => px_closed px ∧ pctx_pclosed K
    | GPField _ _ _ K _ | GPOwn _ _ K | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | PElem _ K
    | PUniq _ K | PShr _ K | PResUniq _ K | PAsSlice _ _ K | POpened _ _ _ K
    | PAsArray _ _ _ K => pctx_pclosed K
    end.

  Lemma pctx_place_closed {𝔅 𝔄} (K: pctx 𝔅 𝔄) X r :
    pe_closed X (pctx_place K r) ↔ pctx_pclosed K ∧ pe_closed X r.
  Proof. induction K in r |- *; simpl; rewrite ?IHK /=; try case_match; naive_solver. Qed.

  (** [pctx_mflag K b]: the flag of [pe_wp] at the root of [pctx_place K] for the flag [b] at
      the hole, i.e. whether the programs of the hole need the pointer of the root (with its
      metadata) and not only its address: [b] along the steps that keep the metadata (a
      struct tail of a wide kind, the right part of a slice, an opened node), [false] below
      the others; a split at [EndLength] needs the metadata of the split slice (for the left
      part, if its own metadata is needed), and so does the tail of a trait-object kind of a
      struct (its offset, [PETail]). *)
  Fixpoint pctx_mflag {𝔅 𝔄} (K: pctx 𝔅 𝔄) (b: bool) : bool :=
    match K with
    | PHole => b
    | @GPField _ _ 𝔄 _ _ u _ K la =>
        if u && hnilb la && bool_decide (syn_kind 𝔄 = MKVtable) then true
        else pctx_mflag K b && bool_decide ((if u && hnilb la then syn_kind 𝔄 else MKThin) ≠ MKThin)
    | POpened _ _ _ K => pctx_mflag K b
    | PConcatL K _ px => pctx_mflag K b && px_end px
    | PConcatR _ K px => pctx_mflag K b || px_end px
    | PSliceAt _ px _ K => negb (px_end px)
    | _ => false
    end.

  (** [pctx_mok K c]: every split at [EndLength] of [K] whose evaluation needs the metadata
      of the split slice is at a node whose metadata the program has ([c]: the root has it;
      the pointer steps and the slice place of an array give it, the struct tails, the slice
      parts and the opened nodes keep it, the other steps lose it); so is every tail of a
      trait-object kind, whose offset is computed from the metadata ([PETail]). A right part at
      [EndLength] always needs it, a left part at [EndLength] only if the pointer of the hole
      needs the metadata of the part. The paths of the splits are closed ([px_closed]), so that
      the programs of the steps can be evaluated. It follows from the well-formedness of the place
      ([pctx_mok_of_wfg], [typing/lty_wf.v]). [pctx_mokb K c b]: the same for the evaluation of
      the hole at the flag [b] ([pe_wp]; [pctx_mok K c] at [b = true], which implies the others,
      [pctx_mokb_flag]). *)
  Fixpoint pctx_mokb {𝔅 𝔄} (K: pctx 𝔅 𝔄) (c b: bool) : Prop :=
    match K with
    | PHole => True
    | @GPField _ _ 𝔄 _ _ u _ K la =>
        (u && hnilb la && bool_decide (syn_kind 𝔄 = MKVtable) → c = true) ∧ pctx_mokb K (u && hnilb la && c) b
    | POpened _ _ _ K => pctx_mokb K c b
    | GPOwn _ _ K | PUniq _ K | PShr _ K | PResUniq _ K | PAsSlice _ _ K => pctx_mokb K true b
    | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | PElem _ K | PAsArray _ _ _ K => pctx_mokb K false b
    | PConcatL K _ px =>
        (pctx_mflag K b && px_end px = true → c = true) ∧ px_closed px ∧ pctx_mokb K c b
    | PConcatR _ K px => (px_end px = true → c = true) ∧ px_closed px ∧ pctx_mokb K c b
    (* The element of a slice place is thin, and not at an [EndLength] split; its index is
       checked against the length of the slice, which needs its metadata ([PEIndex]). *)
    | PSliceAt _ px _ K => c = true ∧ px_end px = false ∧ px_closed px ∧ pctx_mokb K false b
    end.
  Notation pctx_mok K c := (pctx_mokb K c true).

  Lemma pctx_mok_mono {𝔅 𝔄} (K: pctx 𝔅 𝔄) (c c' b: bool) :
    (c = true → c' = true) → pctx_mokb K c b → pctx_mokb K c' b.
  Proof.
    induction K in c, c' |- *; simpl; intros Hc; try done; try by apply IHK.
    - intros [Hd HK]. split; [naive_solver|]. revert HK. apply IHK.
      destruct u, (hnilb _), c, c'; naive_solver.
    - intros [He [Hx HK]]. split; [naive_solver|]. split; [done|]. by apply (IHK c).
    - intros [He [Hx HK]]. split; [naive_solver|]. split; [done|]. by apply (IHK c).
    - intros [H0 HK]. split; [by apply Hc|done].
  Qed.

  Lemma pctx_mok_true {𝔅 𝔄} (K: pctx 𝔅 𝔄) c b : pctx_mokb K c b → pctx_mokb K true b.
  Proof. apply pctx_mok_mono. done. Qed.

  Lemma pctx_mflag_mono {𝔅 𝔄} (K: pctx 𝔅 𝔄) b : pctx_mflag K b = true → pctx_mflag K true = true.
  Proof.
    induction K; cbn [pctx_mflag]; try (intros H; done); try (intros H; by apply IHK).
    { destruct (u && hnilb la && bool_decide _); [done|].
      intros [H1 H2]%andb_prop. by rewrite (IHK H1) H2. }
    all: intros H; try (apply andb_prop in H as [H1 H2]; by rewrite (IHK H1) H2).
    all: apply orb_prop in H as [H|H]; [by rewrite (IHK H)|by rewrite H orb_true_r].
  Qed.

  (** The condition at the flag [true] implies those at the other flags. *)
  Lemma pctx_mokb_flag {𝔅 𝔄} (K: pctx 𝔅 𝔄) c b : pctx_mok K c → pctx_mokb K c b.
  Proof.
    induction K in c |- *; simpl; try done; try by apply IHK.
    - intros [Hd HK]. split; [done|by apply IHK].
    - intros [He [Hc HK]]. split; [|split; [done|by apply IHK]]. intros [Hm Hx]%andb_prop. apply He.
      by rewrite (pctx_mflag_mono K b Hm) Hx.
    - intros [He [Hc HK]]. split; [done|split; [done|by apply IHK]].
    - intros (H0 & He & Hc & HK). split_and!; [done|done|done|by apply IHK].
  Qed.

  (** The address of a hole that needs the metadata of the root needs the root to have it. *)
  Lemma pctx_mflag_mok {𝔅 𝔄} (K: pctx 𝔅 𝔄) c :
    pctx_mflag K false = true → pctx_mokb K c false → c = true.
  Proof.
    induction K in c |- *; cbn [pctx_mflag pctx_mokb]; try done; try by apply IHK.
    - destruct (u && hnilb la && bool_decide _) eqn:E; [intros _ [Hd _]; by apply Hd|].
      intros [Hm _]%andb_prop [_ H]. have := IHK _ Hm H. by destruct u, (hnilb _), c.
    - intros Hm [He _]. by apply He.
    - intros Hm [He [_ HK]]. apply orb_true_iff in Hm as [Hm|Hm]; [by apply (IHK c)|by apply He].
    - by intros _ [H0 _].
  Qed.

  Lemma pctx_mflag_andc {𝔅 𝔄} (K: pctx 𝔅 𝔄) c :
    pctx_mok K c → pctx_mflag K false && c = pctx_mflag K false.
  Proof.
    intros Hm. destruct (pctx_mflag K false) eqn:Hf; [|done].
    by rewrite (pctx_mflag_mok K c Hf (pctx_mokb_flag K c false Hm)).
  Qed.

  (** A hole whose pointer keeps the metadata of the root, and whose address does not need it,
      has the metadata kind of the root. *)
  Lemma pctx_mflag_thin {𝔅 𝔄} (K: pctx 𝔅 𝔄) :
    pctx_mflag K true = true → pctx_mflag K false = false → syn_kind 𝔅 = MKThin →
    syn_kind 𝔄 = MKThin.
  Proof.
    induction K; cbn [pctx_mflag]; intros Hm Hf Hk; try done.
    - revert Hm Hf. destruct (u && hnilb la && bool_decide _) eqn:E; [intros _ [=]|intros Hm Hf].
      apply andb_prop in Hm as [Hm Hd]. apply bool_decide_eq_true in Hd.
      exfalso. apply Hd. destruct (u && hnilb la) eqn:Hu; [|done]. apply IHK; [done| |done].
      apply andb_false_iff in Hf as [Hf|Hf]; [done|]. apply bool_decide_eq_false in Hf.
      exfalso. by apply Hf.
    - apply andb_prop in Hm as [Hm Hx]. rewrite Hx andb_true_r in Hf. by apply IHK.
    - apply orb_false_iff in Hf as [Hf Hx]. rewrite Hx orb_false_r in Hm. by apply IHK.
    - by apply IHK.
    - by rewrite Hm in Hf.
  Qed.

  (** Below a sized root, no split needs the metadata of the root (a split at [EndLength]
      along steps that keep the metadata is in an unsized root). *)
  Lemma pctx_mok_sized {𝔅 𝔄} (K: pctx 𝔅 𝔄) c b : syn_sized 𝔄 → pctx_mokb K c b → pctx_mokb K false b.
  Proof.
    induction K in c |- *; cbn [pctx_mokb]; intros Hs H; try done.
    - destruct H as [_ H]. destruct u; [|split; [by intros []|done]].
      destruct la; [|split; [by intros []|done]]. cbn [hnilb andb] in *.
      rewrite syn_sized_tstruct in Hs. split; [|by apply (IHK c)].
      by rewrite syn_kind_sized.
    - exfalso. by apply (syn_sized_slice _ Hs).
    - exfalso. by apply (syn_sized_slice _ Hs).
    - by apply (IHK c).
    - exfalso. by apply (syn_sized_slice _ Hs).
  Qed.

  (** Below a sized root, the address of the hole needs only the address of the root. *)
  Lemma pctx_mflag_sized {𝔅 𝔄} (K: pctx 𝔅 𝔄) : syn_sized 𝔄 → pctx_mflag K false = false.
  Proof.
    induction K; cbn [pctx_mflag]; intros Hs; try done.
    - destruct u, la; cbn [hnilb andb] in *;
        try (rewrite bool_decide_false; [by rewrite andb_false_r|tauto]).
      rewrite syn_sized_tstruct in Hs. rewrite syn_kind_sized //.
      rewrite (bool_decide_false (MKThin = MKVtable)) //.
      rewrite bool_decide_false; [by rewrite andb_false_r|tauto].
    - exfalso. by apply (syn_sized_slice _ Hs).
    - exfalso. by apply (syn_sized_slice _ Hs).
    - by apply IHK.
    - exfalso. by apply (syn_sized_slice _ Hs).
  Qed.

  (** A context computes the evaluation of its hole from the evaluations of its root only. *)
  Lemma pctx_place_cong {𝔅 𝔄} (K: pctx 𝔅 𝔄) r1 r2 :
    pe_nonval r1 → pe_nonval r2 → pe_place_a r1 = pe_place_a r2 →
    pe_place_p r1 = pe_place_p r2 →
    pe_place_a (pctx_place K r1) = pe_place_a (pctx_place K r2) ∧
    pe_place_p (pctx_place K r1) = pe_place_p (pctx_place K r2).
  Proof.
    induction K in r1, r2 |- *; simpl; intros H1 H2 Ha Hp; try (by split);
      apply IHK; try done;
      try (match goal with |- context [if ?c && bool_decide (syn_kind ?A = MKVtable) then _ else _] =>
        destruct (c && bool_decide (syn_kind A = MKVtable)) end);
      simpl; rewrite ?Ha ?Hp //; try (by case_match; rewrite ?Ha ?Hp).
    all: by rewrite (pe_load_nl _ _ r1) // (pe_load_nl _ _ r2) // ?Ha.
  Qed.

  (** Below a pointer step, the place of the referent of the pointer stored at the place [q]
      is that of the referent of the pointer loaded from the address of [q]. *)
  Lemma pctx_place_deref_load {𝔅 𝔄} (K: pctx 𝔅 𝔄) k ols q :
    pe_nonval q →
    pe_place_a (pctx_place K (PEDeref k ols q)) =
      pe_place_a (pctx_place K (PEDeref k ols (PEVal (Load Na1Ord (ptr_mty k) (pe_addr q))))) ∧
    pe_place_p (pctx_place K (PEDeref k ols q)) =
      pe_place_p (pctx_place K (PEDeref k ols (PEVal (Load Na1Ord (ptr_mty k) (pe_addr q))))).
  Proof. intros Hq. apply pctx_place_cong; [done..| |]; by rewrite /= pe_load_nl. Qed.

  Lemma pe_ptr_deref_load {𝔅 𝔄} (K: pctx 𝔅 𝔄) k ols q :
    pe_nonval q →
    pe_ptr (pctx_place K (PEDeref k ols q)) =
      pe_ptr (pctx_place K (PEDeref k ols (PEVal (Load Na1Ord (ptr_mty k) (pe_addr q))))).
  Proof. intros Hq. by rewrite /pe_ptr (proj2 (pctx_place_deref_load K k ols q Hq)). Qed.

  Lemma pe_eval_deref_load {𝔅 𝔄} (K: pctx 𝔅 𝔄) k ols q (t b: bool) :
    pe_nonval q →
    pe_eval t b (pctx_place K (PEDeref k ols q)) =
      pe_eval t b (pctx_place K (PEDeref k ols (PEVal (Load Na1Ord (ptr_mty k) (pe_addr q))))).
  Proof.
    intros Hq. destruct (pctx_place_deref_load K k ols q Hq) as [Ha Hp].
    destruct t, b; rewrite /pe_eval /pe_prog /pe_ptr /pe_addr ?Ha ?Hp //.
  Qed.

  (** A pointer step. *)
  Fixpoint pctx_hasptr {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool :=
    match K with
    | PHole => false
    | GPOwn _ _ _ | PUniq _ _ | PShr _ _ | PResUniq _ _ => true
    | GPField _ _ _ K _ | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | POpened _ _ _ K => pctx_hasptr K
    | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PAsSlice _ _ K | PAsArray _ _ _ K
    | PSliceAt _ _ _ K => pctx_hasptr K
    end.

  (** The kind of the hole is that of its type, if thin. *)
  Lemma pctx_place_kind_thin {𝔅 𝔄} (K: pctx 𝔅 𝔄) r :
    (syn_kind 𝔄 = MKThin → pe_kind r = MKThin) →
    syn_kind 𝔅 = MKThin → pe_kind (pctx_place K r) = MKThin.
  Proof.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' ? n K IH|𝔅 𝔄l EL tyl i w K IH
      |𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄' K IH r' px|𝔅 𝔄' l' K IH px|𝔅 𝔄' w K IH
      |𝔅 𝔄' n ? ty K IH|𝔅 𝔄l UL tyl os i w K IH|𝔅 𝔄' ty κo κl K IH|Ba Aa ka Hka tya wa K IH
      |𝔅 𝔄' lt' px w K IH] in r |- *;
      simpl; intros Hr; try done; apply IH; simpl; try done; try discriminate.
    intros Hk. destruct (u && hnilb la); simpl; [|done].
    rewrite bool_decide_false /=; [done|by rewrite Hk].
  Qed.

  (** ** The metadata along the place of the hole ([design_docs/place-expressions.md], §5.2)

      [pctx_mflag K b]: the flag of [pe_wp] at the root of [pctx_place K] for the flag [b] at
      the hole: [b] along the steps that keep the metadata (a struct tail of a wide kind, the
      right part of a slice, an opened node), [false] below the others; a split at [EndLength]
      needs the metadata of the split slice (for the left part, if its own metadata is needed).
      [pctx_ptail K c]: the hole is on a tail path ([pctx_fat]) below the last pointer step of
      [K] (or, for [c], of the root); the metadata computed for the hole is then that of its
      value. *)
  Fixpoint pctx_ptail {𝔅 𝔄} (K: pctx 𝔅 𝔄) (c: bool) : bool :=
    match K with
    | PHole => c
    | GPField _ u _ K la => pctx_ptail K (u && hnilb la && c)
    | POpened _ _ _ K => pctx_ptail K c
    | GPOwn _ _ K | PUniq _ K | PShr _ K | PResUniq _ K => pctx_ptail K true
    | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | PConcatL K _ _ | PConcatR _ K _ | PElem _ K
    | PAsSlice _ _ K | PAsArray _ _ _ K | PSliceAt _ _ _ K => pctx_ptail K false
    end.

  Lemma pctx_ptail_mono {𝔅 𝔄} (K: pctx 𝔅 𝔄) (c c': bool) :
    (c → c') → pctx_ptail K c → pctx_ptail K c'.
  Proof.
    induction K in c, c' |- *; simpl; intros Hc; try done; try by apply IHK.
    apply IHK. destruct u, (hnilb la), c, c'; naive_solver.
  Qed.

  Lemma pctx_fat_ptail {𝔅 𝔄} (K: pctx 𝔅 𝔄) : pctx_fat K true = true → pctx_ptail K true.
  Proof.
    induction K; simpl; try done; try by apply IHK.
    intros [Hu Hf]%andb_prop. rewrite Hu. by apply IHK.
  Qed.

  (** The metadata of the field of a struct along a tail step: that of the struct, if
      the field is of a wide kind; none otherwise. *)
  Lemma pctx_field_pm {𝔄lb 𝔄 𝔄la} L u (la: hlist lty 𝔄la)
      (x: ~~(gstructₛ L u (𝔄lb ++ 𝔄 :: 𝔄la))) (c: bool) pm :
    (c → pm = syn_pmeta x) →
    (u && hnilb la && c → (if u && hnilb la then syn_kind 𝔄 else MKThin) ≠ MKThin →
      pm_kind pm = (if u && hnilb la then syn_kind 𝔄 else MKThin)) ∧
    (u && hnilb la && c →
      (if (if u && hnilb la then syn_kind 𝔄 else MKThin) is MKThin then PMThin else pm) =
      syn_pmeta (phd (psepr (Xl:=𝔄lb) (Yl:=𝔄 :: 𝔄la) x))).
  Proof.
    intros Hc. destruct u; [|split; intros []]. destruct la as [|? ? ? ?]; [|split; intros []].
    simpl. have Hx := syn_pmeta_tstruct (L:=L) (𝔄l:=𝔄lb) x.
    have Hk := syn_kind_pmeta (plast x).
    split; intros Hc'; rewrite Hc // Hx; [intros Hl; by rewrite Hk|].
    rewrite -Hk. destruct (syn_pmeta (plast x)) eqn:E; simpl; symmetry; exact E.
  Qed.

  (** ** The address and the pointer of the hole

      [pctx_expr K e] is the address of the hole, from the address [e] of the root ([PEAt e]):
      MiniRust's [place.ptr.thin_pointer] of the place expression of the hole after the check
      of its flag [aligned] ([pe_addr]; field offsets, and a load per pointer, at the metadata
      kind of its referent: a fat pointer for a slice). [pctx_ptr K e] is the pointer to the
      hole (MiniRust's [place.ptr], [pe_ptr]): fat exactly when the hole has a wide kind
      ([design_docs/place-expressions.md], §4.4). *)
  Definition pctx_expr {𝔅 𝔄} (K: pctx 𝔅 𝔄) (e: expr) : expr := pe_addr (pctx_place K (PEAt e)).
  Definition pctx_ptr {𝔅 𝔄} (K: pctx 𝔅 𝔄) (e: expr) : expr := pe_ptr (pctx_place K (PEAt e)).

  Lemma pctx_expr_closed_gen {𝔅 𝔄} (K: pctx 𝔅 𝔄) X e :
    pctx_pclosed K → Closed X e → Closed X (pctx_expr K e).
  Proof. intros. apply pe_addr_closed, pctx_place_closed. done. Qed.

  Lemma pctx_expr_closed {𝔅 𝔄} (K: pctx 𝔅 𝔄) e :
    pctx_pclosed K → Closed [] e → Closed [] (pctx_expr K e).
  Proof. apply pctx_expr_closed_gen. Qed.

  (** The context is the empty one. *)
  Definition pctx_holeb {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool := match K with PHole => true | _ => false end.

  Lemma wp_root_pm {𝔄} E (e: expr) (l: thin_ptr) (pm: ptr_meta) (P: iProp Σ) :
    pm_kind pm = syn_kind 𝔄 →
    WP e @ E {{ w, ⌜w = MLitV (ptr_value l pm)⌝ ∗ P }} -∗
    WP shr_root_expr 𝔄 e @ E {{ w, ⌜w = #l⌝ ∗ P }}.
  Proof.
    iIntros (Hk) "WP". rewrite -Hk.
    destruct pm as [|len|vtable m]; simpl; [iApply (wp_wand with "WP"); by iIntros (?) "[-> $]"| |].
    - wp_bind e. iApply (wp_wand with "WP"). iIntros (?) "[-> P]". simpl.
      eapply (tac_wp_pure []); [apply pure_thin_wptr
        |done|tc_solve|].
      simpl. iApply wp_value. by iFrame.
    - wp_bind e. iApply (wp_wand with "WP"). iIntros (?) "[-> P]". simpl.
      eapply (tac_wp_pure []); [apply pure_thin_wptr
        |done|tc_solve|].
      simpl. iApply wp_value. by iFrame.
  Qed.

  (** MiniRust's [ComputeSize] of the layout of [𝔄] at the metadata of a fat pointer [e] to a
      valid pointee: from the length of a slice, or from the vtable of a trait object (owned
      by [pm_vtable_own], given with the pointer under a later). *)
  Lemma wp_size_of_pm {𝔄} E (e: expr) (l l': thin_ptr) (pm: ptr_meta) (P: iProp Σ) :
    syn_vsized 𝔄 → pm_kind pm = syn_kind 𝔄 → syn_kind 𝔄 ≠ MKThin →
    ptr_valid_range l' (syn_msize 𝔄 pm) →
    WP e @ E {{ w, ⌜w = MLitV (ptr_value l pm)⌝ ∗ P ∗ ▷ pm_vtable_own pm }} -∗
    WP UnOp (SizeOfOp (lm_strategy (syn_meta 𝔄))) (UnOp MetaOp e) @ E
      {{ w, ⌜w = #(syn_msize 𝔄 pm)⌝ ∗ P }}.
  Proof.
    iIntros (Hv Hk Hnt Hr) "WP". wp_bind (UnOp MetaOp _). wp_bind e.
    iApply (wp_wand with "WP"). iIntros (?) "(-> & P & #Vtable)".
    destruct pm as [|n|vtable m]; [by rewrite -Hk in Hnt| |].
    - eapply (tac_wp_pure []); [apply pure_meta_len|done|tc_solve|].
      simpl. iApply wp_value.
      have Hsz := ls_size_align_msize no_vtables 𝔄 (PMLen n) l' Hv Hk ltac:(by rewrite -Hk) Hr.
      eapply (tac_wp_pure []); [apply pure_un_op; [by rewrite /= Hsz|done]|done|tc_solve|].
      simpl. iApply wp_value. by iFrame.
    - eapply (tac_wp_pure []); [apply pure_meta_vtable|done|tc_solve|].
      simpl. iApply wp_value.
      rewrite /pm_vtable_own /=. iDestruct "Vtable" as "[[%Hwf [%ps Hvtable]] _]".
      rewrite (syn_msize_vmty 𝔄) //.
      have Hval : lm_valid (syn_meta 𝔄).
      { eapply (lm_vmty_invalid_size l'). by rewrite -syn_msize_vmty. }
      iApply (wp_vtable_op with "Hvtable"); [|by iIntros "!> _"; iFrame].
      have Hd : lm_hasdyn (syn_meta 𝔄) = true.
      { destruct (lm_hasdyn (syn_meta 𝔄)) eqn:Hd; [done|].
        exfalso. apply (lm_kind_vtable_invalid (syn_meta 𝔄)); [by rewrite -syn_kind_meta -Hk|done|done]. }
      rewrite /vtable_op_eval ls_dyn_strategy Hd.
      rewrite (ls_size_align_lm_vtable _ _ (PMVtable vtable m)) //; [by rewrite -syn_kind_meta|].
      intros ?? [= <- <-]. split; [done|]. exists ps. by rewrite decide_True.
  Qed.

  (** MiniRust's [ComputeAlign] of the layout of [𝔄] at the metadata of a fat pointer [e] to a
      valid pointee: the static alignment for a slice, the alignment in the vtable for a trait
      object (as [wp_size_of_pm]). *)
  Lemma wp_align_of_pm {𝔄} E (e: expr) (l l': thin_ptr) (pm: ptr_meta) (P: iProp Σ) :
    syn_vsized 𝔄 → pm_kind pm = syn_kind 𝔄 → syn_kind 𝔄 ≠ MKThin →
    ptr_valid_range l' (syn_msize 𝔄 pm) →
    WP e @ E {{ w, ⌜w = MLitV (ptr_value l pm)⌝ ∗ P ∗ ▷ pm_vtable_own pm }} -∗
    WP UnOp (AlignOfOp (lm_strategy (syn_meta 𝔄))) (UnOp MetaOp e) @ E
      {{ w, ⌜w = #(mty_align (lm_vmty (syn_meta 𝔄) pm))⌝ ∗ P }}.
  Proof.
    iIntros (Hv Hk Hnt Hr) "WP". wp_bind (UnOp MetaOp _). wp_bind e.
    iApply (wp_wand with "WP"). iIntros (?) "(-> & P & #Vtable)".
    have Hval : lm_valid (syn_meta 𝔄).
    { eapply (lm_vmty_invalid_size l'). by rewrite -syn_msize_vmty. }
    destruct pm as [|n|vtable m]; [by rewrite -Hk in Hnt| |].
    - eapply (tac_wp_pure []); [apply pure_meta_len|done|tc_solve|].
      simpl. iApply wp_value.
      have Hsz := ls_size_align_lm_vtable no_vtables (syn_meta 𝔄) (PMLen n)
        ltac:(by rewrite -syn_kind_meta) Hval ltac:(done).
      eapply (tac_wp_pure []); [apply pure_un_op; [by rewrite /= Hsz|done]|done|tc_solve|].
      simpl. iApply wp_value. by iFrame.
    - eapply (tac_wp_pure []); [apply pure_meta_vtable|done|tc_solve|].
      simpl. iApply wp_value.
      rewrite /pm_vtable_own /=. iDestruct "Vtable" as "[[%Hwf [%ps Hvtable]] _]".
      iApply (wp_vtable_op with "Hvtable"); [|by iIntros "!> _"; iFrame].
      have Hd : lm_hasdyn (syn_meta 𝔄) = true.
      { destruct (lm_hasdyn (syn_meta 𝔄)) eqn:Hd; [done|].
        exfalso. apply (lm_kind_vtable_invalid (syn_meta 𝔄)); [by rewrite -syn_kind_meta -Hk|done|done]. }
      rewrite /vtable_op_eval ls_dyn_strategy Hd.
      rewrite (ls_size_align_lm_vtable _ _ (PMVtable vtable m)) //; [by rewrite -syn_kind_meta|].
      intros ?? [= <- <-]. split; [done|]. exists ps. by rewrite decide_True.
  Qed.

  (** MiniRust's [ComputeAlign] of a valid layout [lm] at the metadata value of [pm], the
      vtable of a trait object read from [pm_vtable_own pm]: the alignment of the value-dependent
      MiniRust type. *)
  Lemma wp_align_of_mval E lm pm :
    lm_kind lm = pm_kind pm → lm_valid lm → pm_vtable_own pm -∗
    WP UnOp (AlignOfOp (lm_strategy lm)) (MLit (pm_mval pm)) @ E
      {{ v, ⌜v = #(mty_align (lm_vmty lm pm))⌝ }}.
  Proof.
    iIntros (Hk Hv) "#Vtable". destruct (lm_hasdyn lm) eqn:Hd.
    - have Hvtable := lm_hasdyn_kind lm Hd. destruct pm as [| |vtable m]; [by rewrite Hvtable in Hk..|].
      rewrite /pm_vtable_own /=. iDestruct "Vtable" as "[[%Hwf [%ps Hvtable]] _]".
      iApply (wp_vtable_op with "Hvtable"); [|by iIntros "!> _"].
      rewrite /vtable_op_eval ls_dyn_strategy Hd.
      rewrite (ls_size_align_lm_vtable _ _ (PMVtable vtable m)) //.
      intros ?? [= <- <-]. split; [done|]. exists ps. by rewrite decide_True.
    - eapply (tac_wp_pure []); [apply pure_un_op; [|done]|done|tc_solve|].
      { rewrite /= (ls_size_align_lm_vtable no_vtables lm pm) //. intros vtable m ->. exfalso.
        by apply (lm_kind_vtable_invalid lm); [rewrite Hk|..]. }
      simpl. by iApply wp_value.
  Qed.

  (** [ComputeAlign] at the metadata of the pointer value [ptr_value l pm] (its
      [GetMetadata]). *)
  Lemma wp_align_of_meta E lm (l: thin_ptr) pm :
    lm_kind lm = pm_kind pm → lm_valid lm → pm_vtable_own pm -∗
    WP UnOp (AlignOfOp (lm_strategy lm)) (UnOp MetaOp (MLit (ptr_value l pm))) @ E
      {{ v, ⌜v = #(mty_align (lm_vmty lm pm))⌝ }}.
  Proof.
    iIntros (Hk Hv) "#Vtable". wp_bind (UnOp MetaOp _).
    eapply (tac_wp_pure []); [apply (pure_un_op _ _ (pm_mval pm)); by destruct pm|done|tc_solve|].
    simpl. iApply wp_value. by iApply wp_align_of_mval.
  Qed.

  (** The struct tails of a layout are valid ([ComputeAlign] of a struct with an unsized tail
      reads the alignment of its tail). *)
  Definition lm_tvalid (lm: layout_meta) : Prop :=
    match lm with LMTail _ _ _ => lm_valid lm | _ => True end.

  Lemma lm_valid_tvalid lm : lm_valid lm → lm_tvalid lm.
  Proof. by destruct lm. Qed.

  Lemma syn_msize_tvalid 𝔄 (l: thin_ptr) pm :
    ptr_valid_range l (syn_msize 𝔄 pm) → lm_tvalid (syn_meta 𝔄).
  Proof.
    intros Hr. destruct (syn_meta 𝔄) as [| |H hms tm| |] eqn:Hm; try done. cbn [lm_tvalid].
    rewrite -Hm. apply (lm_vmty_invalid_size l _ pm).
    destruct 𝔄; cbn [syn_meta] in Hm; try discriminate; cbn [syn_msize] in Hr; try done.
    - match goal with b: bool |- _ => destruct b end; [done|discriminate].
    - rewrite /slice_meta in Hm. by destruct (syn_meta _).
  Qed.

  Lemma syn_vbsize_tvalid {𝔄} (l: thin_ptr) (x: ~~𝔄) :
    ptr_valid_range l (syn_vbsize x) → lm_tvalid (syn_meta 𝔄).
  Proof. rewrite syn_vbsize_msize. apply syn_msize_tvalid. Qed.

  (** The alignment of the flag [aligned] of a dereference ([pe_align]): that of the
      value-dependent MiniRust type (an invalid layout has the alignment [1]). *)
  Lemma wp_pe_align_meta E lm (l: thin_ptr) pm :
    lm_kind lm = pm_kind pm → lm_tvalid lm → pm_vtable_own pm -∗
    WP pe_align (lm_strategy lm) (MLit (ptr_value l pm)) @ E
      {{ v, ∃ a: nat, ⌜v = #a ∧ (thin_ptr_aligned l (mty_align (lm_vmty lm pm)) → thin_ptr_aligned l a)⌝ }}.
  Proof.
    iIntros (Hk Hv) "#Vtable". destruct lm as [sm|em|H hms tm|k'|u]; cbn [pe_align lm_strategy].
    - iApply wp_value. by iExists _.
    - destruct pm as [|n|]; try done. iApply wp_value. iExists _. iPureIntro. split; [done|]. done.
    - iApply (wp_wand with "[]"); [by iApply (wp_align_of_meta _ (LMTail H hms tm))|].
      iIntros (?) "->". by iExists _.
    - iApply wp_value. iExists 1%nat. iPureIntro. split; [done|]. intros _. apply Z.divide_1_l.
    - iApply (wp_wand with "[]"); [by iApply (wp_align_of_meta _ (LMDyn u))|].
      iIntros (?) "->". by iExists _.
  Qed.

  (** The obligation of a dereference ([pe_dok]) of a pointer of metadata [pm] to a referent at
      [l], from its alignment and its vtables ([vptr_okm]). *)
  Lemma vptr_okm_dok {𝔄} E (l: thin_ptr) pm :
    pm_kind pm = syn_kind 𝔄 → lm_tvalid (syn_meta 𝔄) →
    vptr_okm 𝔄 l pm -∗ pe_dok E (syn_kind 𝔄) (lm_strategy (syn_meta 𝔄)) l pm.
  Proof.
    iIntros (Hk Hv) "[%Hal #Vtable]". rewrite /pe_dok /pe_aligned.
    wp_bind (ptr_addr _ _). iApply wp_ptr_addr. iApply wp_value. iExists l, pm. iSplit; [done|].
    wp_bind (pe_align _ _). iApply (wp_wand with "[]").
    { iApply (wp_pe_align_meta with "Vtable"); [by rewrite -syn_kind_meta|done]. }
    iIntros (?) "(%a & -> & %Ha)". eapply (tac_wp_pure []); [apply pure_aligned|done|tc_solve|].
    simpl. iApply wp_value. rewrite bool_decide_true //. by apply Ha.
  Qed.

  Lemma vptr_ok_dok {𝔄} E (l: thin_ptr) (x: ~~𝔄) :
    lm_tvalid (syn_meta 𝔄) →
    vptr_ok l x -∗ pe_dok E (syn_kind 𝔄) (lm_strategy (syn_meta 𝔄)) l (syn_pmeta x).
  Proof. intros. apply vptr_okm_dok; [apply syn_kind_pmeta|done]. Qed.

  (** The facts of a place of type [𝔄] at [l] of a trait-object kind, at the metadata [pm]:
      its valid range, a valid metadata, and its alignment at that metadata (those of the
      pointee of an owned pointer, [oroot_okm]). *)
  Definition tail_mfacts (𝔄: syn_type) (l: thin_ptr) (pm: ptr_meta) : Prop :=
    syn_kind 𝔄 = MKVtable → ptr_valid_range l (syn_msize 𝔄 pm) ∧ pm_valid pm ∧
      thin_ptr_aligned l (mty_align (lm_vmty (syn_meta 𝔄) pm)).

  Lemma tail_mfacts_nvt 𝔄 l pm : syn_kind 𝔄 ≠ MKVtable → tail_mfacts 𝔄 l pm.
  Proof. by intros ??. Qed.

  (** The size of a type of a trait-object kind at a metadata is that of its value-dependent
      MiniRust type. *)
  Lemma syn_msize_vtable 𝔄 pm :
    syn_kind 𝔄 = MKVtable → syn_msize 𝔄 pm = mty_size (lm_vmty (syn_meta 𝔄) pm).
  Proof.
    intros Hk. destruct (decide (syn_sized 𝔄)) as [Hs|Hs].
    { by rewrite syn_kind_sized in Hk. }
    destruct 𝔄; try done; try (exfalso; by apply Hs).
    match goal with b: bool |- _ => destruct b end; [done|]. exfalso. by apply Hs.
  Qed.

  (** The tail of a struct at [l] with a tail of a trait-object kind, at a metadata [pm] at
      which the struct is at a valid range and aligned: the tail has a valid layout, its
      alignment [a] at [pm] is positive, the end of the head plus [a] is in the range of
      [usize], the tail is at its offset [struct_goffset] (the end of the head rounded up to [a]),
      at a valid range of its size and aligned to [a]. *)
  Lemma tail_mstep_core L 𝔄lb 𝔄 (l: thin_ptr) pm :
    syn_kind 𝔄 = MKVtable →
    ptr_valid_range l (syn_msize (gstructₛ L true (𝔄lb ++ [𝔄])) pm) →
    thin_ptr_aligned l (mty_align (lm_vmty (syn_meta (gstructₛ L true (𝔄lb ++ [𝔄]))) pm)) →
    lm_valid (syn_meta 𝔄) ∧ ∃ a: nat, mty_align (lm_vmty (syn_meta 𝔄) pm) = a ∧ (0 < a)%nat ∧
      int_in_range usize (sl_size (struct_hlay L (syn_mty <$> 𝔄lb)) + a)%nat ∧
      align_up (sl_size (struct_hlay L (syn_mty <$> 𝔄lb))) a =
        struct_goffset L true (𝔄lb ++ [𝔄]) pm (length 𝔄lb) ∧
      ptr_valid_range (l +ₗ align_up (sl_size (struct_hlay L (syn_mty <$> 𝔄lb))) a)
        (syn_msize 𝔄 pm) ∧
      thin_ptr_aligned (l +ₗ align_up (sl_size (struct_hlay L (syn_mty <$> 𝔄lb))) a) a.
  Proof.
    intros Hk Hr Hal.
    have Hs : syn_sized 𝔄 = false.
    { destruct (syn_sized 𝔄) eqn:Hsz; [|done]. rewrite syn_kind_sized in Hk; [done|by rewrite Hsz]. }
    cbn [syn_msize] in Hr.
    have Hv := lm_vmty_invalid_size l _ pm Hr.
    rewrite (syn_meta_tstruct L 𝔄lb 𝔄) Hs in Hv Hr Hal.
    cbn [lm_valid lm_vmty] in Hv, Hr, Hal.
    set H := struct_hlay L (syn_mty <$> 𝔄lb) in Hr Hal *.
    set mt := lm_vmty (syn_meta 𝔄) pm in Hr Hal *.
    have Hpos : (0 < mty_align mt)%nat by apply mty_align_pos, lm_wf_vmty, syn_meta_wf.
    rewrite mty_align_tail_sized in Hal.
    have Hdl : Nat.divide (mty_align mt) (hl_full_align H (mty_align mt)) by apply Nat.divide_lcm_r.
    have Hal' : thin_ptr_aligned l (mty_align mt) by eapply thin_ptr_aligned_divide.
    have Hsz : (align_up (sl_size H) (mty_align mt) + mty_size mt ≤
      mty_size (sl_mty (tail_sized_layout H mt) ((syn_mty <$> 𝔄lb) ++ [mt])))%nat.
    { rewrite /sl_mty /tail_sized_layout /=. apply align_up_ge. }
    have Hge := align_up_ge (sl_size H) (mty_align mt).
    split; [exact Hv|]. exists (mty_align mt). split_and!; [done|done| | | |].
    - destruct Hr as [Hl0 Hlt].
      have Hle : (Z.of_nat (mty_align mt) ≤ l.2)%Z.
      { apply Z.divide_pos_le; [lia|exact Hal']. }
      rewrite /int_in_range /=. lia.
    - rewrite /struct_goffset tstruct_goffsets_snoc lookup_app_r; [|by rewrite length_tstruct_offsets].
      rewrite length_tstruct_offsets Nat.sub_diag /= tail_align_lm. done.
    - rewrite syn_msize_vtable //. eapply ptr_valid_range_shift; [exact Hr|exact Hsz].
    - apply (thin_ptr_aligned_field _ _ _ _ Hal); [by apply align_up_divide|done].
  Qed.

  (** The tail of a struct at [l] with a tail of a trait-object kind, at a metadata [pm] with
      [tail_mfacts]: the alignment [a] of the tail at [pm] (of a valid layout), the tail at
      its offset [struct_goffset], and the facts of the tail there. *)
  Lemma tail_mstep L 𝔄lb 𝔄 (l: thin_ptr) pm :
    syn_kind 𝔄 = MKVtable → tail_mfacts (gstructₛ L true (𝔄lb ++ [𝔄])) l pm →
    lm_valid (syn_meta 𝔄) ∧ ∃ a: nat, mty_align (lm_vmty (syn_meta 𝔄) pm) = a ∧ (0 < a)%nat ∧
      int_in_range usize (sl_size (struct_hlay L (syn_mty <$> 𝔄lb)) + a)%nat ∧
      align_up (sl_size (struct_hlay L (syn_mty <$> 𝔄lb))) a =
        struct_goffset L true (𝔄lb ++ [𝔄]) pm (length 𝔄lb) ∧
      tail_mfacts 𝔄 (l +ₗ align_up (sl_size (struct_hlay L (syn_mty <$> 𝔄lb))) a) pm.
  Proof.
    intros Hk Hf.
    have Hks : syn_kind (gstructₛ L true (𝔄lb ++ [𝔄])) = MKVtable.
    { cbn [syn_kind]. by rewrite fmap_app /= last_snoc. }
    destruct (Hf Hks) as (Hr & Hpv & Hal).
    destruct (tail_mstep_core L 𝔄lb 𝔄 l pm Hk Hr Hal) as (Hv & a & Ha & Hpos & Hin & Hoffset & Hr' & Hal').
    split; [done|]. exists a. split_and!; [done..|]. intros _. rewrite Ha. done.
  Qed.

  (** The obligations of the tail step ([PETail], the [pe_wp] case) of a struct at [l] with a
      tail of a trait-object kind, at the metadata of its value: the alignment [a] of the tail
      read from the metadata ([pe_tok]), and the tail at its offset [struct_goffset]. *)
  Lemma tail_step_tok E L 𝔄lb 𝔄 (x: ~~(gstructₛ L true (𝔄lb ++ [𝔄]))) (l: thin_ptr) :
    syn_kind 𝔄 = MKVtable → ptr_valid_range l (syn_vbsize x) → vptr_ok l x -∗
    ⌜pm_kind (syn_pmeta x) = MKVtable⌝ ∗ ∃ a: nat,
      ⌜(0 < a)%nat ∧ int_in_range usize (sl_size (struct_hlay L (syn_mty <$> 𝔄lb)) + a)%nat ∧
        align_up (sl_size (struct_hlay L (syn_mty <$> 𝔄lb))) a =
          struct_goffset L true (𝔄lb ++ [𝔄]) (syn_pmeta x) (length 𝔄lb)⌝ ∗
      pe_tok E (lm_strategy (syn_meta 𝔄)) l (syn_pmeta x) a.
  Proof.
    iIntros (Hk Hvr) "[%Hal #Vtable]". rewrite syn_vbsize_msize in Hvr.
    destruct (tail_mstep_core L 𝔄lb 𝔄 l (syn_pmeta x) Hk Hvr Hal)
      as (Hv & a & Ha & Hpos & Hin & Hoffset & _ & _).
    have Hpk : pm_kind (syn_pmeta x) = MKVtable.
    { rewrite syn_kind_pmeta. cbn [syn_kind]. by rewrite fmap_app /= last_snoc. }
    have Hkm : lm_kind (syn_meta 𝔄) = pm_kind (syn_pmeta x) by rewrite Hpk -syn_kind_meta.
    iSplit; [done|]. iExists a. iSplit; [done|]. rewrite /pe_tok -Ha.
    destruct (syn_meta 𝔄) as [| |H hms tm| |u] eqn:Em; cbn [lm_kind lm_valid] in Hkm, Hv;
      [by rewrite Hpk in Hkm|by rewrite Hpk in Hkm| |done|].
    - cbn [pe_align lm_strategy]. by iApply (wp_align_of_meta _ (LMTail H hms tm)).
    - cbn [pe_align lm_strategy]. by iApply (wp_align_of_meta _ (LMDyn u)).
  Qed.

  (** The facts of the root [x] at [l] of the rest of a place that the tail steps of a
      trait-object kind need ([tail_step_tok]): if the evaluation has the metadata of the root
      ([c]) and the root has a trait-object kind, its alignment and vtables ([vptr_ok]) and its
      valid range. *)
  Definition tail_vfacts {𝔄} (c: bool) (x: ~~𝔄) (l: thin_ptr) : iProp Σ :=
    if c && bool_decide (syn_kind 𝔄 = MKVtable) then (vptr_ok l x ∗ ⌜ptr_valid_range l (syn_vbsize x)⌝)%I
    else True%I.

  Global Instance tail_vfacts_persistent {𝔄} c (x: ~~𝔄) l : Persistent (tail_vfacts c x l).
  Proof. rewrite /tail_vfacts. case_match; apply _. Qed.

  Lemma tail_vfacts_intro {𝔄} c (x: ~~𝔄) l :
    ptr_valid_range l (syn_vbsize x) → vptr_ok l x -∗ tail_vfacts c x l.
  Proof. iIntros (Hv) "#V". rewrite /tail_vfacts. case_match; [by iFrame "V"|done]. Qed.

  Lemma tail_vfacts_vtable {𝔄} (x: ~~𝔄) l :
    syn_kind 𝔄 = MKVtable → tail_vfacts true x l -∗ vptr_ok l x ∗ ⌜ptr_valid_range l (syn_vbsize x)⌝.
  Proof. intros Hk. rewrite /tail_vfacts bool_decide_true //=. by iIntros "H". Qed.

  Lemma tail_vfacts_false {𝔄} (x: ~~𝔄) l : ⊢ tail_vfacts false x l.
  Proof. done. Qed.

  Lemma tail_vfacts_nvt {𝔄} c (x: ~~𝔄) l : syn_kind 𝔄 ≠ MKVtable → ⊢ tail_vfacts c x l.
  Proof. intros Hk. rewrite /tail_vfacts bool_decide_false // andb_false_r. done. Qed.

  (** The facts of a field of the root at its offset: vacuous for a field off a tail path. *)
  Lemma tail_vfacts_field L u 𝔄lb 𝔄 𝔄la (la: hlist lty 𝔄la)
      (x: ~~(gstructₛ L u (𝔄lb ++ 𝔄 :: 𝔄la))) c l :
    tail_vfacts c x l -∗
    tail_vfacts (u && hnilb la && c) (phd (psepr x))
      (l +ₗ struct_goffset L u (𝔄lb ++ 𝔄 :: 𝔄la) (syn_pmeta x) (length 𝔄lb)).
  Proof.
    rewrite /tail_vfacts. destruct u, la as [|? ? ? ?], c; cbn [andb hnilb]; try by iIntros.
    destruct (bool_decide (syn_kind 𝔄 = MKVtable)) eqn:Hk; [|by iIntros].
    apply bool_decide_eq_true in Hk.
    rewrite bool_decide_true; [|cbn [syn_kind]; by rewrite fmap_app /= last_snoc].
    iIntros "[[%Hal #Vtable] %Hv]". rewrite syn_vbsize_msize in Hv.
    destruct (tail_mstep_core L 𝔄lb 𝔄 l (syn_pmeta x) Hk Hv Hal)
      as (Hlv & a & Ha & Hpos & _ & Hoffset & Hr' & Hal').
    rewrite -Hoffset psepr_last. cbn [phd]. rewrite /vptr_ok /vptr_okm syn_vbsize_msize -syn_pmeta_tstruct Ha.
    by iFrame "Vtable".
  Qed.

  (** The obligation of the dereference of the step [GPOwn b]: none for a local ([b = true]). *)
  Lemma pe_dokm_own E (b: bool) 𝔄 l pm :
    pe_dok E (syn_kind 𝔄) (lm_strategy (syn_meta 𝔄)) l pm -∗
    pe_dokm E (syn_kind 𝔄) (if b then None else Some (lm_strategy (syn_meta 𝔄))) l pm.
  Proof. destruct b; [by iIntros "_"|by iIntros "$"]. Qed.

  (** The load of a pointer of metadata [pm] from its cell, at the MiniRust type of its
      referent (a fat pointer for a slice or a trait object); a later of [Q] is stripped at the
      load. *)
  Lemma wp_ptr_vload_pm {𝔄} E (e: expr) (l l': thin_ptr) (pm: ptr_meta) (P Q: iProp Σ) :
    pm_kind pm = syn_kind 𝔄 →
    WP e @ E {{ w, ⌜w = #l⌝ ∗ P ∗ ▷ Q }} -∗ ptr_vcell l l' pm -∗
    WP Load Na1Ord (ptr_mty (syn_kind 𝔄)) e @ E
      {{ w, ⌜w = MLitV (ptr_value l' pm)⌝ ∗ P ∗ ptr_vcell l l' pm ∗ Q }}.
  Proof.
    iIntros (Hk) "WP (%bs & Hbs & %Hbs & %Hal)".
    wp_bind e. iApply (wp_wand with "WP").
    iIntros (v) "(-> & P & Q)". rewrite /ptr_vbytes Hk in Hbs.
    iApply (wp_load_na with "Hbs"); [by rewrite mty_align_ptr_mty|exact Hbs|solve_check_value_triv|].
    iIntros "!> Hbs". iSplit; [done|]. iFrame "P Q". iExists bs. iFrame. iPureIntro.
    by rewrite /ptr_vbytes Hk.
  Qed.

  (** The load of a pointer of metadata [syn_pmeta x] from its cell. *)
  Lemma wp_ptr_vload {𝔄} E (e: expr) (l l': thin_ptr) (x: ~~𝔄) (P: iProp Σ) :
    WP e @ E {{ w, ⌜w = #l⌝ ∗ P }} -∗ ptr_vcell l l' (syn_pmeta x) -∗
    WP Load Na1Ord (ptr_mty (syn_kind 𝔄)) e @ E
      {{ w, ⌜w = MLitV (ptr_value l' (syn_pmeta x))⌝ ∗ P ∗ ptr_vcell l l' (syn_pmeta x) }}.
  Proof.
    iIntros "WP Pt". iApply (wp_wand with "[WP Pt]").
    { iApply (wp_ptr_vload_pm (𝔄:=𝔄) _ _ _ _ _ P True%I with "[WP] Pt"); [apply syn_kind_pmeta|].
      iApply (wp_wand with "WP"). iIntros (?) "[-> P]". by iFrame. }
    by iIntros (?) "($ & $ & $ & _)".
  Qed.

  (** ** The evaluation contexts of the root in the programs of a place

      The evaluation of the hole of [K] (of its address for [b = false], of its pointer for
      [b = true], with the flag [aligned], [pe_place_a], [pe_place_p]) evaluates that of a
      root [r] that is not a value in an evaluation context [pctx_ctx K b]: around the
      evaluation of the pointer of [r] if [K] keeps the metadata of its root
      ([pctx_mflag K b]), of its address otherwise. A program on the hole of [K] can thus be
      evaluated by evaluating the root first ([wp_bind]). *)
  Notation pe_then_ctx e' := (LetCtx (BNamed "a") (MkTuple [e'; Proj 1 "a"])%E).
  Definition pe_check_ctx : ectx_item :=
    LetCtx (BNamed "p") (if: Proj 1 "p" then Proj 0 "p" else stuck_term)%E.

  Local Instance deref_body_closed k ols (b: bool) :
    Closed (BAnon :b: [BNamed "d"] +b+ [])
      (MkTuple [if b then "d" else ptr_addr k "d"; pe_aligned k ols "d"]).
  Proof. rewrite /Closed. apply (pe_deref_body_closed []). Qed.
  Local Instance widen_then_closed k (offset: nat) :
    Closed (BAnon :b: [BNamed "a"] +b+ []) (MkTuple [widen k (Proj 0 "a") #offset; Proj 1 "a"]).
  Proof. done. Qed.
  Local Lemma sub_ptr_then_closed px sz :
    px_closed px →
    Closed (BAnon :b: [BNamed "a"] +b+ []) (MkTuple [sub_ptr (Proj 0 "a") px sz; Proj 1 "a"]).
  Proof.
    intros Hc. rewrite /Closed /sub_ptr /= !andb_True. split_and!; try done; eapply is_closed_weaken;
      [by apply px_expr_closed_f|set_solver|by apply px_cnt_closed_f|set_solver].
  Qed.
  Local Lemma cnt_then_closed p :
    Closed [] p →
    Closed (BAnon :b: [BNamed "a"] +b+ [])
      (MkTuple [BinOp (ConstructWideOp (PTRaw MKLen)) (Proj 0 "a") (px_cnt (VariableLength p)); Proj 1 "a"]).
  Proof. intros Hc. rewrite /Closed /= ?andb_True. split_and?; try done. by apply is_closed_weaken_nil. Qed.
  Local Instance cnt_then_closed_const n :
    Closed (BAnon :b: [BNamed "a"] +b+ [])
      (MkTuple [BinOp (ConstructWideOp (PTRaw MKLen)) (Proj 0 "a") (px_cnt (ConstLength n)); Proj 1 "a"]).
  Proof. done. Qed.
  Local Lemma offset_then_closed p sz :
    Closed [] p →
    Closed (BAnon :b: [BNamed "a"] +b+ [])
      (MkTuple [Proj 0 "a" +ₗ px_expr (VariableLength p) sz; Proj 1 "a"]).
  Proof. intros Hc. rewrite /Closed /= ?andb_True. split_and?; try done. by apply is_closed_weaken_nil. Qed.
  Local Instance offset_then_closed_const n sz :
    Closed (BAnon :b: [BNamed "a"] +b+ [])
      (MkTuple [Proj 0 "a" +ₗ px_expr (ConstLength n) sz; Proj 1 "a"]).
  Proof. done. Qed.

  Local Instance cnt_then_closed_end k :
    Closed (BAnon :b: [BNamed "a"] +b+ [])
      (MkTuple [let: "f" := Proj 0 "a" in BinOp (ConstructWideOp (PTRaw MKLen)) (UnOp ThinPtrOp "f") (px_cnt (EndLength k)); Proj 1 "a"]).
  Proof. done. Qed.
  Local Instance offset_then_closed_end k sz :
    Closed (BAnon :b: [BNamed "a"] +b+ [])
      (MkTuple [let: "f" := Proj 0 "a" in UnOp ThinPtrOp "f" +ₗ px_expr (EndLength k) sz; Proj 1 "a"]).
  Proof. done. Qed.

  (** The items of a pointer step, of a struct field and of the parts of a split slice. *)
  Definition deref_ctx (k: meta_kind) (ols: option lay_strategy) (b: bool) : list ectx_item :=
    [pe_check_ctx; LoadCtx Na1Ord (ptr_mty k);
     LetCtx (BNamed "d") (MkTuple [if b then "d" else ptr_addr k "d"; pe_aligned k ols "d"])].
  Local Instance tail_then_closed_p hend ls :
    Closed (BAnon :b: [BNamed "a"] +b+ [])
      (MkTuple [widen MKVtable (Proj 0 "a") (tail_offset hend ls "f"); Proj 1 "a"]).
  Proof. rewrite /Closed /widen /= !andb_True. split_and!; try done; first [by apply tail_offset_closed|by apply pe_align_closed]. Qed.
  Local Instance tail_then_closed_a hend ls :
    Closed (BAnon :b: [BNamed "a"] +b+ [])
      (MkTuple [let: "f" := Proj 0 "a" in UnOp ThinPtrOp "f" +ₗ tail_offset hend ls "f"; Proj 1 "a"]).
  Proof. rewrite /Closed /= !andb_True. split_and!; try done; first [by apply tail_offset_closed|by apply pe_align_closed]. Qed.

  Definition field_ctx (b: bool) (offset: nat) (k: meta_kind) : ectx_item :=
    if b then (if k is MKThin then pe_then_ctx (Proj 0 "a" +ₗ #offset) else pe_then_ctx (widen k (Proj 0 "a") #offset))
    else pe_then_ctx (Proj 0 "a" +ₗ #offset).
  Definition tail_ctx (b: bool) (hend: nat) (ls: lay_strategy) : ectx_item :=
    if b then pe_then_ctx (widen MKVtable (Proj 0 "a") (tail_offset hend ls "f"))
    else pe_then_ctx (let: "f" := Proj 0 "a" in UnOp ThinPtrOp "f" +ₗ tail_offset hend ls "f").
  Definition concatl_ctx (px: plen) : ectx_item :=
    match px with
    | ConstLength n => pe_then_ctx (BinOp (ConstructWideOp (PTRaw MKLen)) (Proj 0 "a") (px_cnt (ConstLength n)))
    | VariableLength p =>
        match decide (Closed [] p) with
        | left Hc => AppRCtx (@RecV BAnon (BNamed "a" :: nil) _ (cnt_then_closed p Hc)) nil nil
        | right _ => pe_then_ctx (BinOp (ConstructWideOp (PTRaw MKLen)) (Proj 0 "a") #(0%nat))  (* junk: a path is closed ([pctx_ctx_eq]) *)
        end
    | EndLength k =>
        pe_then_ctx (let: "f" := Proj 0 "a" in BinOp (ConstructWideOp (PTRaw MKLen)) (UnOp ThinPtrOp "f") (px_cnt (EndLength k)))
    end.
  Definition concatr_ctx (b: bool) (px: plen) (sz: nat) : ectx_item :=
    if b then
      match decide (px_closed px) with
      | left Hc => AppRCtx (@RecV BAnon (BNamed "a" :: nil) _ (sub_ptr_then_closed px sz Hc)) nil nil
      | right _ => pe_then_ctx (Proj 0 "a")  (* junk: a path is closed ([pctx_ctx_eq]) *)
      end
    else match px with
    | ConstLength n => pe_then_ctx (Proj 0 "a" +ₗ px_expr (ConstLength n) sz)
    | VariableLength p =>
        match decide (Closed [] p) with
        | left Hc => AppRCtx (@RecV BAnon (BNamed "a" :: nil) _ (offset_then_closed p sz Hc)) nil nil
        | right _ => pe_then_ctx (Proj 0 "a")  (* junk: a path is closed ([pctx_ctx_eq]) *)
        end
    | EndLength k => pe_then_ctx (let: "f" := Proj 0 "a" in UnOp ThinPtrOp "f" +ₗ px_expr (EndLength k) sz)
    end.

  Definition index_ctx (px: plen) (sz: nat) : ectx_item :=
    match decide (px_closed px) with
    | left Hc => AppRCtx (@RecV BAnon (BNamed "a" :: nil) _ (index_ptr_then_closed px sz Hc)) nil nil
    | right _ => pe_then_ctx (Proj 0 "a")  (* junk: a path is closed ([pctx_ctx_eq]) *)
    end.

  Fixpoint pctx_ctx {𝔅 𝔄} (K: pctx 𝔅 𝔄) (b: bool) : list ectx_item :=
    match K with
    | PHole => []
    | @GPField _ 𝔄lb 𝔄 𝔄la L u _ K la =>
        (if u && hnilb la && bool_decide (syn_kind 𝔄 = MKVtable)
         then tail_ctx (pctx_mflag K b) (sl_size (struct_hlay L (syn_mty <$> 𝔄lb))) (lm_strategy (syn_meta 𝔄))
         else field_ctx (pctx_mflag K b) (struct_goffset L u (𝔄lb ++ 𝔄 :: 𝔄la) PMThin (length 𝔄lb))
          (if u && hnilb la then syn_kind 𝔄 else MKThin)) :: pctx_ctx K b
    | @PSum _ 𝔄l EL _ i _ K => pe_then_ctx (Proj 0 "a" +ₗ #(enum_offset EL 𝔄l i)) :: pctx_ctx K b
    | @PUnionF _ 𝔄l UL _ _ i _ K => pe_then_ctx (Proj 0 "a" +ₗ #(union_offset UL 𝔄l i)) :: pctx_ctx K b
    | POpened _ _ _ K | PElem _ K | PAsArray _ _ _ K => pctx_ctx K b
    | PConcatL K _ px => (if pctx_mflag K b then [concatl_ctx px] else []) ++ pctx_ctx K b
    | PAsSlice n _ K =>
        (if pctx_mflag K b then [pe_then_ctx (BinOp (ConstructWideOp (PTRaw MKLen)) (Proj 0 "a") #n)] else []) ++ pctx_ctx K b
    | @GPOwn _ 𝔄' bl _ K =>
        deref_ctx (syn_kind 𝔄') (if bl then None else Some (lm_strategy (syn_meta 𝔄'))) (pctx_mflag K b)
          ++ pctx_ctx K b
    | @PUniq _ 𝔄' _ K | @PShr _ 𝔄' _ K | @PResUniq _ 𝔄' _ K =>
        deref_ctx (syn_kind 𝔄') (Some (lm_strategy (syn_meta 𝔄'))) (pctx_mflag K b) ++ pctx_ctx K b
    | @PConcatR _ 𝔄' _ K px => concatr_ctx (pctx_mflag K b) px (syn_bsize 𝔄') :: pctx_ctx K b
    | @PSliceAt _ 𝔄' _ px _ K =>
        (if px_end px then [] else [index_ctx px (syn_bsize 𝔄')]) ++ pctx_ctx K b
    end.

  Notation pctx_actx K := (pctx_ctx K false).
  Notation pctx_pctx K := (pctx_ctx K true).

  Lemma pctx_ctx_eq {𝔅 𝔄} (K: pctx 𝔅 𝔄) (b: bool) r :
    pctx_pclosed K → pe_nonval r →
    (if b then pe_place_p else pe_place_a) (pctx_place K r) =
      fill (pctx_ctx K b) ((if pctx_mflag K b then pe_place_p else pe_place_a) r).
  Proof.
    induction K in r |- *; intros Hc Hr; cbn [pctx_place pctx_ctx pctx_mflag pctx_pclosed] in *;
      [by destruct b|..]; try destruct Hc as [Hpx Hc].
    { rewrite IHK; [|done|by destruct (u && hnilb la && bool_decide _)].
      rewrite /tail_ctx /field_ctx.
      destruct (u && hnilb la && bool_decide _) eqn:E, (pctx_mflag K b); simpl; try done.
      all: destruct (u && hnilb la); [destruct (syn_kind _)|]; done. }
    all: rewrite IHK; try done; rewrite ?fill_app /concatl_ctx /concatr_ctx /index_ctx;
      destruct (pctx_mflag K b); simpl; try done;
      try (rewrite (pe_load_nl _ _ _ Hr); by destruct (syn_kind _));
      try (by destruct px; cbn [px_closed] in Hpx; repeat case_decide; try done; contradiction).
  Qed.

  Lemma pctx_actx_eq_gen {𝔅 𝔄} (K: pctx 𝔅 𝔄) r :
    pctx_pclosed K → pe_nonval r →
    pe_place_a (pctx_place K r) =
      fill (pctx_actx K) ((if pctx_mflag K false then pe_place_p else pe_place_a) r).
  Proof. intros Hc Hr. exact (pctx_ctx_eq K false r Hc Hr). Qed.

  Lemma pctx_pctx_eq {𝔅 𝔄} (K: pctx 𝔅 𝔄) r :
    pctx_pclosed K → pe_nonval r →
    pe_place_p (pctx_place K r) =
      fill (pctx_pctx K) ((if pctx_mflag K true then pe_place_p else pe_place_a) r).
  Proof. intros Hc Hr. exact (pctx_ctx_eq K true r Hc Hr). Qed.

  (** The place of a sized hole is thin (its pointer is its address, [wp_pe_eval_thin]). *)
  Lemma pctx_place_prog_sized {𝔅 𝔄} `{!Sized 𝔅} (K: pctx 𝔅 𝔄) r (b: bool) :
    (syn_kind 𝔄 = MKThin → pe_kind r = MKThin) → b → pe_kind (pctx_place K r) = MKThin.
  Proof. intros Hk _. apply pctx_place_kind_thin; [done|]. apply syn_kind_sized, sized. Qed.

  (** ** Patterns *)

  (** ** The opened nodes of the frame of a context

      The keys of the opened nodes of the frame of [K] (outside the hole), with the lifetimes
      they keep alive: those of the siblings (at their patterns) and of the [POpened] steps.
      They do not depend on the hole ([lty_otoks_plug]). Below a shared reference or a resolved
      unique borrow (a view) there are none. *)
  Fixpoint pctx_otoks {𝔅 𝔄} (K: pctx 𝔅 𝔄) : list (lft * list lkey) :=
    match K with
    | PHole => []
    | GPField _ _ lb K la => ltys_otoks lb (hcmap (λ _ lt, lty_pat lt) lb) ++ pctx_otoks K ++
        ltys_otoks la (hcmap (λ _ lt, lty_pat lt) la)
    | GPOwn _ _ K | PSum _ _ _ _ K | PUniq _ K | PElem _ K | PAsSlice _ _ K
    | PAsArray _ _ _ K => pctx_otoks K
    (* The other elements have no opened nodes ([lty_colok]; [lty_otoks] of [SliceAtLty]). *)
    | PSliceAt _ _ _ K => pctx_otoks K
    | PUnionF _ _ os i _ K => ultys_otoks (hlist_set os i None) (usib_pats os) ++ pctx_otoks K
    | PConcatL K r _ => pctx_otoks K ++ lty_otoks r (lty_pat r)
    | PConcatR l K _ => lty_otoks l (lty_pat l) ++ pctx_otoks K
    | POpened _ κo κl K => (κo, κl) :: pctx_otoks K
    | PShr _ _ | PResUniq _ _ => []
    end.

  (** The lifetimes of the opened nodes of the pattern of the frame of [K] ([pat_okeys]). *)
  Fixpoint pctx_okeys {𝔅 𝔄} (K: pctx 𝔅 𝔄) : list lft :=
    match K with
    | PHole => []
    | GPField _ _ lb K la => concat (pat_okeys <$> hcmap (λ _ lt, lty_pat lt) lb) ++
        pctx_okeys K ++ concat (pat_okeys <$> hcmap (λ _ lt, lty_pat lt) la)
    | GPOwn _ _ K | PSum _ _ _ _ K | PUniq _ K | PResUniq _ K | PElem _ K
    | PAsSlice _ _ K | PAsArray _ _ _ K => pctx_okeys K
    | PUnionF _ _ os i _ K =>
        concat (pat_okeys <$> <[fin_to_nat i := PatLeaf]> (usib_pats os)) ++ pctx_okeys K
    | PConcatL K r _ => pctx_okeys K ++ pat_okeys (lty_pat r)
    | PConcatR l K _ | PSliceAt l _ _ K => pat_okeys (lty_pat l) ++ pctx_okeys K
    | POpened _ κo _ K => κo :: pctx_okeys K
    | PShr _ _ => []
    end.

  Local Lemma perm_mid_app {A} (a b c e: list A) : a ++ (b ++ c) ++ e ≡ₚ (a ++ b ++ e) ++ c.
  Proof.
    rewrite -!app_assoc. apply Permutation_app_head, Permutation_app_head, Permutation_app_comm.
  Qed.

  Lemma ultys_otoks_set {𝔄l} (os: hlist (λ 𝔄, option (lty 𝔄)) 𝔄l) i (lt: lty (𝔄l !!ₗ i)) p ps :
    length ps = length 𝔄l →
    ultys_otoks (hlist_set os i (Some lt)) (<[fin_to_nat i := p]> ps) ≡ₚ
      ultys_otoks (hlist_set os i None) ps ++ lty_otoks lt p.
  Proof.
    induction os as [|𝔄 𝔄l o os IH] in i, lt, ps |- *; inv_fin i.
    - intros lt Hl. destruct ps as [|p0 ps]; [simpl in Hl; lia|].
      rewrite !ultys_otoks_cons /=. apply Permutation_app_comm.
    - intros i lt Hl. destruct ps as [|p0 ps]; [simpl in Hl; lia|].
      rewrite !ultys_otoks_cons /=. rewrite IH; [|simpl in Hl; lia]. by rewrite app_assoc.
  Qed.

  Lemma concat_insert_perm {A B} (f: A → list B) (a0: A) (ps: list A) k a :
    f a0 = [] → k < length ps →
    concat (f <$> <[k:=a]> ps) ≡ₚ concat (f <$> <[k:=a0]> ps) ++ f a.
  Proof.
    intros H0. induction ps as [|p ps IH] in k |- *; [simpl; lia|].
    destruct k as [|k]; simpl; intros Hk.
    - rewrite H0 /=. apply Permutation_app_comm.
    - rewrite IH; [|lia]. by rewrite app_assoc.
  Qed.

  Lemma elem_of_concat_insert {A B} (f: A → list B) (ps: list A) k a a' (b: B) :
    b ∈ concat (f <$> <[k:=a]> ps) → b ∈ f a ∨ b ∈ concat (f <$> <[k:=a']> ps).
  Proof.
    induction ps as [|p ps IH] in k |- *; [by right|].
    destruct k as [|k]; simpl; rewrite !elem_of_app.
    - intros [?|?]; [by left|by right; right].
    - intros [?|Hb]; [by right; left|]. destruct (IH k Hb); [by left|by right; right].
  Qed.

  Lemma elem_of_concat_insert_at {A B} (f: A → list B) (ps: list A) k a (b: B) :
    k < length ps → b ∈ f a → b ∈ concat (f <$> <[k:=a]> ps).
  Proof.
    induction ps as [|p ps IH] in k |- *; [simpl; lia|].
    destruct k as [|k]; simpl; rewrite !elem_of_app; intros Hk Hb; [by left|].
    right. apply IH; [lia|done].
  Qed.

  (** The keys of a plugged place are those of the frame and those of the hole. *)
  Lemma lty_otoks_plug {𝔅 𝔄} (K: pctx 𝔅 𝔄) lt p :
    pctx_no_shr K → lty_otoks (pctx_plug K lt) (pctx_pat K p) ≡ₚ pctx_otoks K ++ lty_otoks lt p.
  Proof.
    induction K; intros HK; simpl in HK; try done.
    1: { cbn [pctx_plug pctx_pat pctx_otoks]. rewrite lty_otoks_struct ltys_otoks_app.
      cbn [pat_struct]. rewrite -(length_hcmap (λ _ lt, lty_pat lt) lb) take_app_length drop_app_length.
      rewrite ltys_otoks_cons. cbn [head tail default]. rewrite IHK //. apply perm_mid_app. }
    all: try (lazymatch goal with |- lty_otoks (pctx_plug (PUnionF _ _ ?os ?i _ _) _) _ ≡ₚ _ =>
      cbn [pctx_plug pctx_pat pctx_otoks]; rewrite lty_otoks_union; cbn [pat_struct pat_sum];
      rewrite ultys_otoks_set; [|by rewrite /usib_pats length_hcmap];
      rewrite IHK //; by rewrite app_assoc end).
    all: simpl; rewrite ?IHK //; rewrite -?app_assoc ?app_nil_r //.
    all: apply Permutation_app_head, Permutation_app_comm.
  Qed.

  (** The lifetimes of the opened nodes of a plugged pattern are those of the frame and those of
      the hole. *)
  Lemma pat_okeys_plug {𝔅 𝔄} (K: pctx 𝔅 𝔄) p :
    pctx_no_shr K → pat_okeys (pctx_pat K p) ≡ₚ pctx_okeys K ++ pat_okeys p.
  Proof.
    induction K; intros HK; simpl in HK; try done.
    1: { cbn [pctx_pat pctx_okeys]. rewrite pat_okeys_struct fmap_app concat_app /= IHK //.
      apply perm_mid_app. }
    all: try (lazymatch goal with |- pat_okeys (pctx_pat (PUnionF _ _ _ ?i _ _) _) ≡ₚ _ =>
      cbn [pctx_pat pctx_okeys]; change (pat_okeys (PatSum ?x)) with (pat_okeys x);
      rewrite pat_okeys_struct (concat_insert_perm pat_okeys PatLeaf) //;
        [|rewrite /usib_pats length_hcmap; apply fin_to_nat_lt];
      rewrite IHK //; by rewrite app_assoc end).
    all: simpl; rewrite ?IHK //; rewrite -?app_assoc ?app_nil_r //.
    all: apply Permutation_app_head, Permutation_app_comm.
  Qed.

  Lemma concat_insert_subseteq {A B} (f: A → list B) (ps: list A) k a b :
    f a ⊆ f b → concat (f <$> <[k:=a]> ps) ⊆ concat (f <$> <[k:=b]> ps).
  Proof.
    intros H. induction ps as [|p ps IH] in k |- *; [done|].
    destruct k as [|k]; simpl; [set_solver|]. specialize (IH k). set_solver.
  Qed.

  Lemma pat_blk_lfts_plug {𝔅 𝔄} (K: pctx 𝔅 𝔄) p p' α :
    α ∈ pat_blk_lfts (pctx_pat K p') → α ∈ pat_blk_lfts p' ∨ α ∈ pat_blk_lfts (pctx_pat K p).
  Proof.
    induction K; [by left| |simpl..| | | | |idtac|simpl| |];
      [|done|done|done|by intros ?%not_elem_of_nil|done| | | | |
       cbn [pctx_pat]; change (pat_blk_lfts (PatSum ?x)) with (pat_blk_lfts x);
       rewrite !pat_blk_lfts_struct; intros Hα;
       destruct (elem_of_concat_insert _ _ _ _ (pctx_pat K p) _ Hα) as [Hα'|Hα'];
         [destruct (IHK Hα'); [by left|right; apply elem_of_concat_insert_at;
            [rewrite /usib_pats length_hcmap; apply fin_to_nat_lt|done]]|by right]|
       rewrite /= !elem_of_cons; intros [->|Hα]; [by right; left|];
       destruct (IHK Hα); [by left|by right; right]| |];
      cbn [pctx_pat]; rewrite !pat_blk_lfts_struct ?fmap_app ?concat_app /= ?app_nil_r ?elem_of_app.
    - intros [Hα|[Hα|Hα]]; [by right; left| |by right; right; right].
      destruct (IHK Hα); [by left|by right; right; left].
    - intros [Hα|Hα]; [destruct (IHK Hα); [by left|by right; left]|by right; right].
    - intros [Hα|Hα]; [by right; left|destruct (IHK Hα); [by left|by right; right]].
    - intros Hα; destruct (IHK Hα); [by left|by right].
    - intros Hα; destruct (IHK Hα); [by left|by right].
    - intros Hα; destruct (IHK Hα); [by left|by right].
    - intros [Hα|Hα]; [by right; left|destruct (IHK Hα); [by left|by right; right]].
  Qed.

  Lemma pat_ok_plug κ {𝔅 𝔄} (K: pctx 𝔅 𝔄) p p' :
    pat_ok κ (pctx_pat K p) -∗ pat_ok κ p' -∗ pat_ok κ (pctx_pat K p').
  Proof.
    iIntros "#Ok #Ok'". rewrite /pat_ok. iApply big_sepL_intro. iIntros "!>" (i α Hi).
    apply elem_of_list_lookup_2, (pat_blk_lfts_plug K p) in Hi as [Hi|Hi].
    - by iApply (big_sepL_elem_of with "Ok'").
    - by iApply (big_sepL_elem_of with "Ok").
  Qed.

  (** The blocked lifetimes of a place only shrink when those of its hole do. *)
  Lemma pat_blk_lfts_plug_mono {𝔅 𝔄} (K: pctx 𝔅 𝔄) p p' :
    pat_blk_lfts p' ⊆ pat_blk_lfts p → pat_blk_lfts (pctx_pat K p') ⊆ pat_blk_lfts (pctx_pat K p).
  Proof.
    intros Hs. induction K; cbn [pctx_pat]; try done;
      try (lazymatch goal with |- pat_blk_lfts (PatSum (PatStruct _)) ⊆ _ =>
        change (pat_blk_lfts (PatSum ?x)) with (pat_blk_lfts x);
        rewrite !pat_blk_lfts_struct; by apply concat_insert_subseteq end);
      try (simpl; set_solver);
      rewrite !pat_blk_lfts_struct ?fmap_app ?concat_app /=; set_solver.
  Qed.

  Lemma pat_ok_sub κ p p' : pat_blk_lfts p' ⊆ pat_blk_lfts p → pat_ok κ p -∗ pat_ok κ p'.
  Proof.
    iIntros (Hs) "#Ok". rewrite /pat_ok. iApply big_sepL_intro. iIntros "!>" (i α Hi).
    apply elem_of_list_lookup_2, Hs in Hi. by iApply (big_sepL_elem_of with "Ok").
  Qed.

  (** The pattern of a place does not depend on its hole (below a shared reference), or
      contains the blocked lifetimes of its hole. *)
  Lemma pctx_pat_hole_cases {𝔅 𝔄} (K: pctx 𝔅 𝔄) :
    (∀ p p', pctx_pat K p = pctx_pat K p') ∨ (∀ p, pat_blk_lfts p ⊆ pat_blk_lfts (pctx_pat K p)).
  Proof.
    induction K; cbn [pctx_pat]; try (by right); try (by left);
      (destruct IHK as [Hi|Hi]; [left; intros p p'; by rewrite (Hi p p')|right; intros p]);
      try (lazymatch goal with |- _ ⊆ pat_blk_lfts (PatSum (PatStruct _)) =>
        change (pat_blk_lfts (PatSum ?x)) with (pat_blk_lfts x); rewrite pat_blk_lfts_struct;
        intros α Hα; apply elem_of_concat_insert_at;
          [rewrite /usib_pats length_hcmap; apply fin_to_nat_lt|by apply Hi] end);
      rewrite ?pat_blk_lfts_struct ?fmap_app ?concat_app /=; specialize (Hi p); set_solver.
  Qed.

  (** The blocked lifetimes of a new pattern [p'] at the hole of a place below the unique
      borrows at [κs]: each is a blocked lifetime of the old pattern [p] (and, if it is kept
      alive by an opened node of [p'], also by one of [p], [pat_okeys]), or included in
      every [κ ∈ κs]. *)
  Definition pat_mix (κs: list lft) (p p': lpat) : iProp Σ :=
    [∗ list] α ∈ pat_blk_lfts p', ⌜α ∈ pat_blk_lfts p ∧ (α ∈ pat_okeys p' → α ∈ pat_okeys p)⌝ ∨
      [∗ list] κ ∈ κs, α ⊑ κ.
  Global Instance pat_mix_persistent κs p p' : Persistent (pat_mix κs p p') := _.

  Lemma pat_mix_of_ok κs p p' : ([∗ list] κ ∈ κs, pat_ok κ p') -∗ pat_mix κs p p'.
  Proof.
    iIntros "#Ok". rewrite /pat_mix. iApply big_sepL_intro. iIntros "!>" (i α Hi). iRight.
    iApply big_sepL_intro. iIntros "!>" (j κ Hj).
    iDestruct (big_sepL_lookup with "Ok") as "Okκ"; [done|].
    by iApply (big_sepL_lookup with "Okκ").
  Qed.

  (** The part of [pat_mix] about the blocked lifetimes only. *)
  Definition pat_bmix (κs: list lft) (p p': lpat) : iProp Σ :=
    [∗ list] α ∈ pat_blk_lfts p', ⌜α ∈ pat_blk_lfts p⌝ ∨ [∗ list] κ ∈ κs, α ⊑ κ.
  Global Instance pat_bmix_persistent κs p p' : Persistent (pat_bmix κs p p') := _.

  Lemma pat_bmix_of_mix κs p p' : pat_mix κs p p' -∗ pat_bmix κs p p'.
  Proof.
    iIntros "#M". rewrite /pat_bmix. iApply (big_sepL_impl with "M").
    iIntros "!>" (i α _) "[[% _]|$]". by iLeft.
  Qed.

  Lemma pat_bmix_of_sub κs p p' : pat_blk_lfts p' ⊆ pat_blk_lfts p → ⊢ pat_bmix κs p p'.
  Proof.
    intros Hs. rewrite /pat_bmix. iApply big_sepL_intro. iIntros "!>" (i α Hi). iLeft.
    iPureIntro. apply Hs. by eapply elem_of_list_lookup_2.
  Qed.

  (** The new pattern is ok at [κp] if the old one is and one of [κs] is included in [κp]. *)
  Lemma pat_ok_bmix κ κs κp p p' :
    κ ∈ κs → κ ⊑ κp -∗ pat_ok κp p -∗ pat_bmix κs p p' -∗ pat_ok κp p'.
  Proof.
    iIntros (Hκ) "#Incl #Ok #M". rewrite /pat_ok /pat_bmix.
    iApply (big_sepL_impl with "M"). iIntros "!>" (i α _) "[%Hα|Hκs]".
    - by iApply (big_sepL_elem_of with "Ok").
    - iApply (llftl_incl_trans with "[Hκs] Incl"). by iApply (big_sepL_elem_of with "Hκs").
  Qed.

  Lemma pat_mix_tail κ κs p p' : pat_mix (κ :: κs) p p' -∗ pat_mix κs p p'.
  Proof.
    iIntros "#M". rewrite /pat_mix. iApply (big_sepL_impl with "M").
    iIntros "!>" (i α _) "[$|[_ $]]".
  Qed.

  Lemma pat_mix_plug κ κs κp {𝔅 𝔄} (K: pctx 𝔅 𝔄) p p' :
    κ ⊑ κp -∗ pat_ok κp (pctx_pat K p) -∗ pat_mix (κ :: κs) p p' -∗ pat_ok κp (pctx_pat K p').
  Proof.
    iIntros "#Incl #Ok #M". destruct (pctx_pat_hole_cases K) as [Hi|Hi].
    { by rewrite (Hi p' p). }
    iApply (pat_ok_plug with "Ok"). rewrite /pat_ok /pat_mix.
    iApply (big_sepL_impl with "M"). iIntros "!>" (i α _) "[[%Hα _]|[Hκ _]]".
    - apply (Hi p) in Hα. by iApply (big_sepL_elem_of with "Ok").
    - by iApply (llftl_incl_trans with "Hκ").
  Qed.

  (** The inclusions of the lifetimes kept alive by the opened nodes of a new pattern [p'] in
      the lifetime [κ] of a unique borrow ([oincl]), from those of the old pattern [p]. *)
  Lemma oincl_sub κ p p' : pat_okeys p' ⊆ pat_okeys p → oincl κ p -∗ oincl κ p'.
  Proof.
    iIntros (Hs) "#Oi". rewrite /oincl. iApply big_sepL_intro. iIntros "!>" (i α Hi).
    apply elem_of_list_lookup_2, Hs in Hi. by iApply (big_sepL_elem_of with "Oi").
  Qed.

  Lemma oincl_mix κ κs p p' : oincl κ p -∗ pat_mix (κ :: κs) p p' -∗ oincl κ p'.
  Proof.
    iIntros "#Oi #M". rewrite /oincl. iApply big_sepL_intro. iIntros "!>" (i α Hi).
    apply elem_of_list_lookup_2 in Hi.
    have Hb : α ∈ pat_blk_lfts p' by apply pat_okeys_blk_lfts.
    iDestruct (big_sepL_elem_of _ _ α Hb with "M") as "[%Ho|M']".
    - iApply (big_sepL_elem_of with "Oi"). by apply Ho.
    - rewrite big_sepL_cons. iDestruct "M'" as "[$ _]".
  Qed.

  Lemma oincl_plug_sub κ {𝔅 𝔄} (K: pctx 𝔅 𝔄) p p' :
    pctx_no_shr K → pat_okeys p' ⊆ pat_okeys p →
    oincl κ (pctx_pat K p) -∗ oincl κ (pctx_pat K p').
  Proof.
    intros HK Hs. apply oincl_sub. intros α.
    rewrite (pat_okeys_plug K p') // (pat_okeys_plug K p) // !elem_of_app.
    intros [?|?]; [by left|right; by apply Hs].
  Qed.

  Lemma oincl_plug_mix κ κs {𝔅 𝔄} (K: pctx 𝔅 𝔄) p p' :
    pctx_no_shr K → oincl κ (pctx_pat K p) -∗ pat_mix (κ :: κs) p p' -∗ oincl κ (pctx_pat K p').
  Proof.
    iIntros (HK) "#Oi #M". rewrite /oincl. iApply big_sepL_intro. iIntros "!>" (i α Hi).
    apply elem_of_list_lookup_2 in Hi.
    have Hin : ∀ β, β ∈ pctx_okeys K ∨ β ∈ pat_okeys p → β ∈ pat_okeys (pctx_pat K p).
    { intros β. by rewrite (pat_okeys_plug K p) // elem_of_app. }
    move: Hi. rewrite (pat_okeys_plug K p') // elem_of_app. intros [Hα|Hα].
    - iApply (big_sepL_elem_of with "Oi"). apply Hin. by left.
    - have Hb : α ∈ pat_blk_lfts p' by apply pat_okeys_blk_lfts.
      iDestruct (big_sepL_elem_of _ _ α Hb with "M") as "[%Ho|M']".
      + iApply (big_sepL_elem_of with "Oi"). apply Hin. right. by apply Ho.
      + rewrite big_sepL_cons. iDestruct "M'" as "[$ _]".
  Qed.

  (** ** Folded types *)

  Lemma lty_fold_plug_eq' {𝔅 𝔄} (K: pctx 𝔅 𝔄) lt lt' :
    lty_fold lt = lty_fold lt' → lty_fold (pctx_plug K lt) = lty_fold (pctx_plug K lt').
  Proof.
    intros Heq. induction K in lt, lt', Heq |- *; simpl;
      by rewrite ?hmap_app ?hmap_hlist_set /= ?(IHK lt lt').
  Qed.

  Lemma plist_to_list_app_cons {A U} {Xl Yl: list A} {X: A} (a: plist (λ _, U) Xl) (y: U)
      (b: plist (λ _, U) Yl) :
    plist_to_list (papp (Yl:=X :: Yl) a (y -:: b)) = plist_to_list a ++ y :: plist_to_list b.
  Proof. induction Xl as [|? Xl IH]; [done|]. destruct a as [y0 a]. by rewrite /= IH. Qed.

  (** The semantic metadata of the denotation of the refinement of a plugged place depends
      on the hole only through the semantic metadata of its denotation. *)
  Lemma pctx_rfn_sem {𝔅 𝔄} (K: pctx 𝔅 𝔄) x ζm q (r r': prfn 𝔅) π :
    pctx_swf K → sem_pmeta (prfn_den r' π) = sem_pmeta (prfn_den r π) →
    sem_pmeta (prfn_den (pctx_rfn K x ζm q r') π) = sem_pmeta (prfn_den (pctx_rfn K x ζm q r) π).
  Proof.
    intros HK Heq. induction K in HK, x, q, r, r', Heq |- *; simpl in HK |- *; try done.
    - rewrite !pmap_app /=. destruct u; [|done].
      by rewrite !plist_to_list_app_cons (IHK _ _ r r').
    - destruct HK as (Hs & _ & HK).
      rewrite (pctx_rfn_sstep K _ _ _ r) // (pctx_rfn_sstep K _ _ _ r') //=.
      by rewrite !length_fmap !length_app !length_pctx_rfn.
    - destruct HK as (_ & Hs & HK).
      rewrite (pctx_rfn_sstep K _ _ _ r) // (pctx_rfn_sstep K _ _ _ r') //=.
      by rewrite !length_fmap !length_app !length_pctx_rfn.
    - destruct x; [done|]. by rewrite /= !length_fmap.
    - by apply IHK.
    - by rewrite !length_fmap !length_arr_rfn.
    - by rewrite !length_fmap !length_imap.
  Qed.

  (** ** Places folded back for a lender ([lty_uok]) *)

  Lemma ltys_uok_app k u {𝔄lb 𝔄 𝔄la} (lb: hlist lty 𝔄lb) (lt: lty 𝔄) (la: hlist lty 𝔄la) :
    ltys_uok k u (lb h++ lt +:: la) ↔
      HForall (λ _ lt, lty_uok (uk_field k u false) lt) lb ∧
      lty_uok (uk_field k u (hnilb la)) lt ∧ ltys_uok k u la.
  Proof.
    induction lb as [|𝔅 𝔄lb lt0 lb IH]; simpl.
    - split; [intros (?&?); split_and!; [constructor|done..]|naive_solver].
    - rewrite hnilb_app_cons IH. split.
      + intros (? & ? & ? & ?). split_and!; [by constructor|done..].
      + intros (Hf & ? & ?). inversion Hf; simplify_eq/=. naive_solver.
  Qed.

  Lemma lty_uok_field k L u {𝔄lb 𝔄 𝔄la} (lb: hlist lty 𝔄lb) (lt: lty 𝔄) (la: hlist lty 𝔄la) :
    lty_uok k (GStructLty L u (lb h++ lt +:: la)) ↔
      lty_uknode k (GStructLty L u (lb h++ lt +:: la)) ∧
      HForall (λ _ lt, lty_uok (uk_field k u false) lt) lb ∧
      lty_uok (uk_field k u (hnilb la)) lt ∧ ltys_uok k u la.
  Proof. by rewrite lty_uok_struct ltys_uok_app. Qed.

  Lemma ltys_bok_app k u {𝔄lb 𝔄 𝔄la} (lb: hlist lty 𝔄lb) (lt: lty 𝔄) (la: hlist lty 𝔄la) :
    ltys_bok k u (lb h++ lt +:: la) ↔
      HForall (λ _ lt, lty_uniq_bor_ok (uk_field k u false) lt) lb ∧
      lty_uniq_bor_ok (uk_field k u (hnilb la)) lt ∧ ltys_bok k u la.
  Proof.
    induction lb as [|𝔅 𝔄lb lt0 lb IH]; simpl.
    - split; [intros (?&?); split_and!; [constructor|done..]|naive_solver].
    - rewrite hnilb_app_cons IH. split.
      + intros (? & ? & ? & ?). split_and!; [by constructor|done..].
      + intros (Hf & ? & ?). inversion Hf; simplify_eq/=. naive_solver.
  Qed.

  Lemma lty_uniq_bor_ok_field k L u {𝔄lb 𝔄 𝔄la} (lb: hlist lty 𝔄lb) (lt: lty 𝔄) (la: hlist lty 𝔄la) :
    lty_uniq_bor_ok k (GStructLty L u (lb h++ lt +:: la)) ↔
      lty_uknode k (GStructLty L u (lb h++ lt +:: la)) ∧
      HForall (λ _ lt, lty_uniq_bor_ok (uk_field k u false) lt) lb ∧
      lty_uniq_bor_ok (uk_field k u (hnilb la)) lt ∧ ltys_bok k u la.
  Proof. by rewrite lty_uniq_bor_ok_struct ltys_bok_app. Qed.

  (** The condition of a hole below an opened node ([b = true]): its byte observation
      ([lty_uniq_bor_ok]), and otherwise its fold for the lenders ([lty_uok]). *)
  Definition lty_gok (b: bool) (k: ukind) {𝔄} (lt: lty 𝔄) : Prop :=
    if b then lty_uniq_bor_ok k lt else lty_uok k lt.

  Definition lty_gknode (b: bool) (k: ukind) {𝔄} (lt: lty 𝔄) : Prop :=
    if b then lty_bknode k lt else lty_uknode k lt.

  (** The hole is in the contents of an opened node below the innermost unique borrow (from a
      place whose root is in the contents if [b]). *)
  Fixpoint pctx_gopen {𝔅 𝔄} (K: pctx 𝔅 𝔄) (b: bool) : bool :=
    match K with
    | PHole => b
    | POpened _ _ _ K => pctx_gopen K true
    | PUniq _ K | PResUniq _ K | PShr _ K => pctx_gopen K false
    | GPField _ _ _ K _ | GPOwn _ _ K | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | PElem _ K
    | PConcatL K _ _ | PConcatR _ K _ | PAsSlice _ _ K | PAsArray _ _ _ K | PSliceAt _ _ _ K => pctx_gopen K b
    end.
  Definition pctx_uopen {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool := pctx_gopen K false.

  (** The condition of the closers of the accesses on the new hole ([pctx_acc]): foldable at
      its position for the lenders, or (inside the contents of an opened node) byte-observable
      there. *)
  Definition lty_hok {𝔅 𝔄} (K: pctx 𝔅 𝔄) (lt: lty 𝔅) : Prop :=
    lty_gok (pctx_uopen K) (pctx_ukpos K) lt.

  Lemma lty_gok_unone b k {𝔄} (lt: lty 𝔄) : lty_gok b k lt → lty_gok b UNone lt.
  Proof. destruct b; [apply lty_uniq_bor_ok_unone|apply lty_uok_unone]. Qed.

  Lemma lty_hok_gukpos {𝔅 𝔄} (K: pctx 𝔅 𝔄) k (lt: lty 𝔅) :
    lty_gok (pctx_uopen K) (pctx_gukpos K k) lt → lty_hok K lt.
  Proof.
    rewrite /lty_hok /pctx_ukpos. generalize (pctx_uopen K) as b. intros b.
    induction K in k |- *; simpl; first [by intros ?|apply lty_gok_unone|apply IHK].
  Qed.

  (** The flag of the root does not matter at the position of the hole below an owned
      root. *)
  Lemma lty_gok_gopen_irrel {𝔅 𝔄} (K: pctx 𝔅 𝔄) b b' (lt: lty 𝔅) :
    lty_gok (pctx_gopen K b) (pctx_gukpos K UNone) lt → lty_gok (pctx_gopen K b') (pctx_gukpos K UNone) lt.
  Proof.
    induction K in b, b' |- *; simpl; try done; try apply IHK.
    destruct b, b'; rewrite /lty_gok; try done; [apply lty_uniq_bor_ok_uok_unone|apply lty_uok_bok].
  Qed.

  Lemma lty_hok_opened {𝔅 𝔄} (ty: type 𝔄) κo κl (K: pctx 𝔅 𝔄) (lt: lty 𝔅) :
    lty_hok (POpened ty κo κl K) lt → lty_hok K lt.
  Proof.
    rewrite /lty_hok /pctx_uopen /pctx_ukpos /=. by apply lty_gok_gopen_irrel.
  Qed.

  (** The hole is changed for one of the same folded type, foldable (or byte-observable) at
      its position. *)
  Lemma lty_gok_plug_change {𝔅 𝔄} (K: pctx 𝔅 𝔄) b k (lt lt': lty 𝔅) :
    lty_fold lt' = lty_fold lt →
    lty_gok b k (pctx_plug K lt) → lty_gok (pctx_gopen K b) (pctx_gukpos K k) lt' →
    lty_gok b k (pctx_plug K lt').
  Proof.
    intros Hf. induction K in b, k, lt, lt', Hf |- *;
      cbn [pctx_plug pctx_gukpos pctx_gopen]; [done|..].
    - destruct b; rewrite /lty_gok ?lty_uniq_bor_ok_field ?lty_uok_field;
        intros (Hu & Hb & H & Ha) ?;
        (split_and!; [|done|first [by eapply (IHK true)|by eapply (IHK false)]|done]);
        destruct k; simpl in *; try done; destruct u; try done; by rewrite hnilb_app_cons.
    - destruct b; intros [? ?] ?; (split; [done|]); [by eapply (IHK true)|by eapply (IHK false)].
    - destruct b; intros [? ?] ?; (split; [done|]); [by eapply (IHK true)|by eapply (IHK false)].
    - destruct b; intros [? ?] ?; (split; [done|]); by eapply (IHK false).
    - destruct b; intros [? ?] ?; by split.
    - destruct b; intros [? ?] ?; by split.
    - have Hf' := lty_fold_plug_eq' K lt' lt Hf.
      destruct b; intros [Hu [? ?]] ?; (split; [|split; [first [by eapply (IHK true)|by eapply (IHK false)]|done]]);
        destruct k; simpl in *; try done; by rewrite Hf'.
    - have Hf' := lty_fold_plug_eq' K lt' lt Hf.
      destruct b; intros [Hu [? ?]] ?; (split; [|split; [done|first [by eapply (IHK true)|by eapply (IHK false)]]]);
        destruct k; simpl in *; try done; by rewrite Hf'.
    - destruct b; intros [? ?] ?; (split; [done|]); [by eapply (IHK true)|by eapply (IHK false)].
    - have Hf' := lty_fold_plug_eq' K lt' lt Hf.
      destruct b; intros [Hu ?] ?; (split; [|first [by eapply (IHK true)|by eapply (IHK false)]]);
        destruct k; simpl in *; try done; by rewrite Hf'.
    - destruct b; intros [? H] ?; (split; [done|]).
      + revert H; apply foldr_and_hlist_set; cbn beta iota; intros H. by eapply (IHK true).
      + revert H; apply foldr_and_hlist_set; cbn beta iota; intros H. by eapply (IHK false).
    - destruct b; intros [? ?] ?; (split; [done|]); by eapply (IHK true).
    - have Hf' := lty_fold_plug_eq' K lt' lt Hf.
      destruct b; intros [Hu ?] ?; (split; [|first [by eapply (IHK true)|by eapply (IHK false)]]);
        destruct k; simpl in *; try done; by rewrite Hf'.
    - have Hf' := lty_fold_plug_eq' K lt' lt Hf.
      destruct b; intros [Hu [? ?]] ?; (split; [|split; [done|first [by eapply (IHK true)|by eapply (IHK false)]]]);
        destruct k; simpl in *; try done; by rewrite Hf'.
  Qed.

  Lemma lty_uok_plug_change {𝔅 𝔄} (K: pctx 𝔅 𝔄) k (lt lt': lty 𝔅) :
    lty_fold lt' = lty_fold lt →
    lty_uok k (pctx_plug K lt) → lty_gok (pctx_gopen K false) (pctx_gukpos K k) lt' →
    lty_uok k (pctx_plug K lt').
  Proof. apply (lty_gok_plug_change K false). Qed.

  (** Below a unique borrow, the fold equations hold. *)
  Lemma lty_uok_feq {𝔄} (lt: lty 𝔄) k : k ≠ UNone → lty_uok k lt → lty_feq lt.
  Proof.
    revert k. induction 𝔄, lt as [| |𝔄 lt κ IH|𝔄 n lt IH|𝔄l L u lts IH|𝔄 lt α IH|𝔄l EL tyl i lt IH| | | | |𝔄 lte IHe|𝔄 n lt IH|𝔄 l r px IHl IHr|𝔄 n ? ty lt IH|𝔄l UL tyl lts IH|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX]
      using lty_ind'; intros k Hk; try done;
      try (match goal with |- context [SliceLty _] => intros [_ H]; eapply IHe; [|exact H]; by destruct k end).
    - intros [_ H]. eapply IH; [|exact H]. by destruct k.
    - rewrite lty_uok_struct. intros [_ H]. clear -IH H Hk.
      induction IH as [|𝔄 𝔄l lt lts Hlt _ IHl]; [done|].
      destruct H as (H1 & H2). split; [|by apply IHl]. eapply Hlt; [|exact H1].
      destruct k, u, (hnilb lts); done.
    - intros [_ H]. eapply IH; [|exact H]. by destruct k.
    - intros [_ H]. eapply IH; [|exact H]. by destruct k.
    - intros [Hu [Hl Hr]]. split_and!; [eapply IHl; [|exact Hl]|eapply IHr; [|exact Hr]|];
        try by destruct k. destruct k; simpl in Hu; naive_solver.
    - intros [Hu H]. split; [eapply IH; [|exact H]; by destruct k|]. destruct k; simpl in Hu; naive_solver.
    - intros [_ H]. revert H. apply (uchildren_impl _ _ _ _ IH). intros 𝔅 lt' Hf Hu.
      eapply Hf; [|exact Hu]. by destruct k.
    - intros [Hu H]. split; [eapply IHa; [|exact H]; by destruct k|]. destruct k; simpl in Hu; naive_solver.
    - intros [Hu [HS HX]]. split_and!; [eapply IHS; [|exact HS]|eapply IHX; [|exact HX]|];
        try by destruct k. destruct k; simpl in Hu; naive_solver.
  Qed.

  Lemma lty_feq_ufeq {𝔄} (lt: lty 𝔄) : lty_feq lt → lty_ufeq lt.
  Proof. destruct lt; try done. by destruct u. Qed.

  (** In [Uniq] mode, a plugged place (with a nonempty context) is a compound place,
      whose node is the [Owned 0] interpretation in the body at a fat position, with the outer
      tokens of its opened nodes ([ltype_own_uniq_cpd]). *)
  Lemma ltype_own_cp_uniq_plug {o 𝔅 𝔄} (K: pctx 𝔅 𝔄) lt κ ξi p r d g tid l :
    pctx_nonempty K →
    ltype_own_ogcp o false false false (pctx_plug K lt) (Uniq κ ξi) p r d g tid l ⊣⊢
      (⌜lty_ufeq (pctx_plug K lt)⌝ ∗
        cpd_own κ ξi (lty_fold (pctx_plug K lt)) p (ltype_obown true false true false (pctx_plug K lt) 0)
          r d g tid l) ∗ utok o (pctx_plug K lt) p.
  Proof. intros HK. apply ltype_own_uniq_cpd. by destruct K. Qed.

  (** ** Changing the type of the hole

      [pctx_retype K 𝔅'] is the context [K] with a hole of type [𝔅'] (the same
      siblings and owned pointers), a context for the root type [pctx_root K 𝔅'].
      [pctx_reset K x y] replaces the value of the hole of [x] by [y] (of the new
      type). Used when the type of a subplace changes, by a strong write ([pctx_wty]
      of [place_write.v]; a move leaves the moved-out leaf [Moved ty] instead, without
      retyping). *)
  Fixpoint pctx_root {𝔅 𝔄} (K: pctx 𝔅 𝔄) (𝔅': syn_type) : syn_type :=
    match K with
    | PHole => 𝔅'
    | @GPField _ 𝔄lb _ 𝔄la L u _ K _ => gstructₛ L u (𝔄lb ++ pctx_root K 𝔅' :: 𝔄la)
    | GPOwn _ _ K => boxₛ (pctx_root K 𝔅')
    (* Not supported: changing the type of the payload of a sum, or of the elements of a
       slice (the layer is dropped, see [pctx_no_sum]). *)
    | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PAsSlice _ _ K
    | POpened _ _ _ K | PAsArray _ _ _ K | PSliceAt _ _ _ K =>
        pctx_root K 𝔅'
    | PUniq _ K => uniq_borₛ (pctx_root K 𝔅')
    | PShr _ K => at_thin_ptrₛ (pctx_root K 𝔅')
    | PResUniq _ K => uniq_borₛ (pctx_root K 𝔅')
    end.

  Fixpoint pctx_retype {𝔅 𝔄} (K: pctx 𝔅 𝔄) (𝔅': syn_type) : pctx 𝔅' (pctx_root K 𝔅') :=
    match K as K0 in pctx _ _ return pctx 𝔅' (pctx_root K0 𝔅') with
    | PHole => PHole
    | GPField L u lb K la => GPField L u lb (pctx_retype K 𝔅') la
    | GPOwn b n K => GPOwn b n (pctx_retype K 𝔅')
    | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PAsSlice _ _ K
    | POpened _ _ _ K | PAsArray _ _ _ K | PSliceAt _ _ _ K =>
        pctx_retype K 𝔅'
    | PUniq κ K => PUniq κ (pctx_retype K 𝔅')
    | PShr κ K => PShr κ (pctx_retype K 𝔅')
    | PResUniq κ K => PResUniq κ (pctx_retype K 𝔅')
    end.

  Lemma pctx_retype_nsstep {𝔅 𝔄} (K: pctx 𝔅 𝔄) 𝔅' : pctx_no_sum K → ¬ pctx_sstep (pctx_retype K 𝔅').
  Proof. destruct K; simpl; tauto. Qed.
  Lemma pctx_retype_ntail {𝔅 𝔄} (K: pctx 𝔅 𝔄) 𝔅' : pctx_no_sum K → pctx_ntail (pctx_retype K 𝔅').
  Proof. destruct K; simpl; try done. by destruct u. Qed.

  Lemma pctx_swf_retype {𝔅 𝔄} (K: pctx 𝔅 𝔄) 𝔅' : pctx_no_sum K → pctx_swf (pctx_retype K 𝔅').
  Proof. induction K; simpl; try destruct u; tauto. Qed.

  Fixpoint pctx_reset {𝔅 𝔄} (K: pctx 𝔅 𝔄) {𝔅'} : ~~𝔄 → ~~𝔅' → ~~(pctx_root K 𝔅') :=
    match K as K0 in pctx _ 𝔄0 return ~~𝔄0 → ~~𝔅' → ~~(pctx_root K0 𝔅') with
    | PHole => λ _ y, y
    | @GPField _ 𝔄lb _ 𝔄la _ _ _ K _ => λ x y,
        papp (Xl:=𝔄lb) (Yl:=_ :: 𝔄la) (psepl x) (pctx_reset K (phd (psepr x)) y -:: ptl (psepr x))
    | GPOwn _ _ K => λ x y, (x.1, pctx_reset K x.2 y)
    | PSum _ _ i w K => λ x y, pctx_reset K (psum_proj_or i x w) y
    | PUnionF _ _ _ i w K => λ x y, pctx_reset K (union_get i x w) y
    | POpened _ _ _ K => pctx_reset K
    | PUniq _ K => λ x y, uniq_bor_retype x (pctx_reset K (uniq_bor_current x) y)
    | PShr _ K => λ x y, (x.1, pctx_reset K x.2 y)
    | PResUniq _ K => λ x y, uniq_bor_retype x (pctx_reset K (uniq_bor_current x) y)
    | PConcatL K _ px => λ xs y, pctx_reset K (take (px_len px (length xs)) xs) y
    | PConcatR _ K px => λ xs y, pctx_reset K (drop (px_len px (length xs)) xs) y
    | PElem w K => λ xs y, pctx_reset K (hd w xs) y
    | PAsSlice _ _ K => λ xs y, pctx_reset K (array_to_list xs) y
    | PAsArray k _ w K => λ xs y, pctx_reset K (parray_set k w xs) y
    | PSliceAt _ px w K => λ xs y, pctx_reset K (nth (px_len px 0) xs w) y
    end.

  Lemma pctx_get_reset {𝔅 𝔄 𝔅'} (K: pctx 𝔅 𝔄) x (y: ~~𝔅') :
    pctx_get (pctx_retype K 𝔅') (pctx_reset K x y) = y.
  Proof.
    induction K in x |- *; simpl; auto;
      [by rewrite papp_sepr /= IHK|by rewrite uniq_bor_current_retype..].
  Qed.

  (** Retyping the hole to a type of the same kind does not change the kind of the root. *)
  Lemma pctx_root_kind {𝔅 𝔄} (K: pctx 𝔅 𝔄) 𝔅' :
    pctx_no_sum K → syn_kind 𝔅' = syn_kind 𝔅 → syn_kind (pctx_root K 𝔅') = syn_kind 𝔄.
  Proof. destruct K; simpl; try destr_tail; intros; done. Qed.

  (** Retyping the hole to a type of the same layout (size and alignment) does not change the
      layout of the root (the layouts of structs only depend on those of their fields). *)
  Lemma pctx_root_layout {𝔅 𝔄} (K: pctx 𝔅 𝔄) 𝔅' :
    pctx_no_sum K → syn_layout 𝔅' = syn_layout 𝔅 → syn_kind 𝔅' = syn_kind 𝔅 → syn_layout (pctx_root K 𝔅') = syn_layout 𝔄.
  Proof.
    induction K; simpl; try destr_tail; intros ???; try done;
      try (by rewrite /syn_layout /syn_bsize /syn_align /syn_mty /= (pctx_root_kind K));
      try (by rewrite /syn_layout ?syn_bsize_at_thin_ptr ?syn_bsize_box ?syn_bsize_uniq_bor
        ?syn_bsize_uniq_drop ?syn_align_at_thin_ptr ?syn_align_box ?syn_align_uniq_bor
        ?syn_align_uniq_drop (pctx_root_kind K)).
    apply syn_layout_struct. rewrite !fmap_app /=. by rewrite IHK.
  Qed.

  Lemma pctx_layout_fields {𝔅 𝔄lb 𝔄 𝔄la} (K: pctx 𝔅 𝔄) 𝔅' :
    pctx_no_sum K → syn_layout 𝔅' = syn_layout 𝔅 → syn_kind 𝔅' = syn_kind 𝔅 →
    syn_layout <$> 𝔄lb ++ pctx_root K 𝔅' :: 𝔄la = syn_layout <$> 𝔄lb ++ 𝔄 :: 𝔄la.
  Proof. intros ???. rewrite !fmap_app /=. by rewrite pctx_root_layout. Qed.

  Lemma struct_offsets_retype {𝔅 𝔄lb 𝔄 𝔄la} (K: pctx 𝔅 𝔄) 𝔅' L :
    pctx_no_sum K → syn_layout 𝔅' = syn_layout 𝔅 → syn_kind 𝔅' = syn_kind 𝔅 →
    struct_offsets L (𝔄lb ++ pctx_root K 𝔅' :: 𝔄la) = struct_offsets L (𝔄lb ++ 𝔄 :: 𝔄la).
  Proof. intros. by apply struct_offsets_layout, pctx_layout_fields. Qed.

  Lemma struct_offset_retype {𝔅 𝔄lb 𝔄 𝔄la} (K: pctx 𝔅 𝔄) 𝔅' L j :
    pctx_no_sum K → syn_layout 𝔅' = syn_layout 𝔅 → syn_kind 𝔅' = syn_kind 𝔅 →
    struct_offset L (𝔄lb ++ pctx_root K 𝔅' :: 𝔄la) j = struct_offset L (𝔄lb ++ 𝔄 :: 𝔄la) j.
  Proof. intros. by apply struct_offset_layout, pctx_layout_fields. Qed.

  Lemma pctx_size_retype {𝔅 𝔄} (K: pctx 𝔅 𝔄) 𝔅' n :
    pctx_no_sum K → syn_layout 𝔅' = syn_layout 𝔅 → syn_kind 𝔅' = syn_kind 𝔅 → pctx_size (pctx_retype K 𝔅') n = pctx_size K n.
  Proof.
    destruct K; simpl; try destr_tail; intros Hn Hs Hk; try done;
      try (by rewrite /syn_bsize /syn_mty /= pctx_root_kind);
      try (by rewrite ?syn_bsize_at_thin_ptr ?syn_bsize_box ?syn_bsize_uniq_bor ?syn_bsize_uniq_drop
        pctx_root_kind).
    apply struct_size_layout. by apply pctx_layout_fields.
  Qed.

  Lemma pctx_mode_retype {𝔅 𝔄} (K: pctx 𝔅 𝔄) 𝔅' m : pctx_mode (pctx_retype K 𝔅') m = pctx_mode K m.
  Proof. induction K in m |- *; simpl; try destr_tail; by rewrite ?IHK. Qed.

  Lemma pctx_depth_retype {𝔅 𝔄} (K: pctx 𝔅 𝔄) 𝔅' d : pctx_depth (pctx_retype K 𝔅') d = pctx_depth K d.
  Proof. induction K in d |- *; simpl; try destr_tail; by rewrite ?IHK. Qed.

  Lemma pctx_thin_ptr_reset {𝔅 𝔄 𝔅'} (K: pctx 𝔅 𝔄) n x (y: ~~𝔅') l :
    pctx_no_sum K → syn_layout 𝔅' = syn_layout 𝔅 → syn_kind 𝔅' = syn_kind 𝔅 →
    pctx_thin_ptr (pctx_retype K 𝔅') n (pctx_reset K x y) l = pctx_thin_ptr K n x l.
  Proof.
    induction K in x, l |- *; simpl; try destr_tail; intros Hn Hs Hk; try done;
      try by rewrite ?pctx_size_retype ?uniq_bor_current_retype ?uniq_bor_thin_ptr_retype ?IHK.
    by rewrite papp_sepr /= IHK // struct_offset_retype.
  Qed.

  Lemma pctx_rpmeta_reset {𝔅 𝔄 𝔅'} (K: pctx 𝔅 𝔄) x (y: ~~𝔅') pm :
    pctx_no_sum K → pctx_rpmeta (pctx_retype K 𝔅') (pctx_reset K x y) pm = pctx_rpmeta K x pm.
  Proof. destruct K; simpl; try done. by destruct u. Qed.

  Lemma lty_size_plug_retype {𝔅 𝔄 𝔅'} (K: pctx 𝔅 𝔄) (lt: lty 𝔅) (lt': lty 𝔅') :
    pctx_no_sum K → syn_layout 𝔅' = syn_layout 𝔅 → syn_kind 𝔅' = syn_kind 𝔅 →
    lty_size (pctx_plug (pctx_retype K 𝔅') lt') = lty_size (pctx_plug K lt).
  Proof.
    intros ? Hl ?. have [Hsz _] := proj1 (syn_layout_eq _ _) Hl.
    by rewrite !lty_size_plug pctx_size_retype // /lty_size Hsz.
  Qed.

  Lemma pctx_nrc_retype {𝔅 𝔄} (K: pctx 𝔅 𝔄) 𝔅' e mm :
    pctx_no_sum K → pctx_nrc (pctx_retype K 𝔅') e mm = pctx_nrc K e mm.
  Proof. induction K in e, mm |- *; simpl; try destr_tail; try done; intros; by rewrite ?IHK. Qed.
  Lemma pctx_ne_retype {𝔅 𝔄} (K: pctx 𝔅 𝔄) 𝔅' e mm :
    pctx_ne (pctx_retype K 𝔅') e mm = pctx_ne K e mm.
  Proof. induction K in e, mm |- *; simpl; try destr_tail; by rewrite ?IHK. Qed.
  Lemma pctx_nmm_retype {𝔅 𝔄} (K: pctx 𝔅 𝔄) 𝔅' e mm :
    pctx_nmm (pctx_retype K 𝔅') e mm = pctx_nmm K e mm.
  Proof. induction K in e, mm |- *; simpl; try destr_tail; by rewrite ?IHK. Qed.

  Lemma lty_num_receipts_plug_retype {𝔅 𝔄 𝔅'} (K: pctx 𝔅 𝔄) (lt: lty 𝔅) (lt': lty 𝔅') :
    pctx_no_sum K → (∀ e mm, lty_num_receipts lt' e mm = lty_num_receipts lt e mm) →
    lty_num_receipts (pctx_plug (pctx_retype K 𝔅') lt') = lty_num_receipts (pctx_plug K lt).
  Proof.
    intros ? Hn. fun_ext=> e. fun_ext=> mm.
    by rewrite !lty_num_receipts_plug pctx_nrc_retype // pctx_ne_retype pctx_nmm_retype Hn.
  Qed.

  Global Instance pctx_owned_path_retype {𝔅 𝔄} (K: pctx 𝔅 𝔄) 𝔅' :
    PctxOwnedPath K → PctxOwnedPath (pctx_retype K 𝔅').
  Proof. rewrite /PctxOwnedPath. induction K; simpl; try destr_tail; naive_solver. Qed.
  Global Instance pctx_no_shr_retype {𝔅 𝔄} (K: pctx 𝔅 𝔄) 𝔅' :
    PctxNoShr K → PctxNoShr (pctx_retype K 𝔅').
  Proof. rewrite /PctxNoShr. induction K; simpl; try destr_tail; naive_solver. Qed.

  Lemma pctx_retype_tpmok {𝔅 𝔄} (K: pctx 𝔅 𝔄) 𝔅' : pctx_no_sum K → pctx_tpmok (pctx_retype K 𝔅').
  Proof. induction K; simpl; try destruct u; naive_solver. Qed.
  Lemma pctx_swf_c_retype {𝔅 𝔄} (K: pctx 𝔅 𝔄) 𝔅' : pctx_no_sum K → PctxSwf (pctx_retype K 𝔅').
  Proof. split; [by apply pctx_swf_retype|by apply pctx_retype_tpmok]. Qed.

  (** ** Places rooted at a value

      A place rooted at a value ([typing/vplace.v]) is a value [x] (not in memory) with a
      place type [lt], whose root is a pointer ([OwnPtrLty], [UniqLty], [ResUniqLty]) or a
      leaf. Its refinement ([lty_vrfn]) is computed from the paths _below_ the
      root pointer, so that a place [p ◁ₗ OwnPtrLty n lt'] has the blocking map of the place
      rooted at the owned location [p] ([typing/place_own.v]), and a place
      [p ◁ₗ UniqLty lt' κ] the one of the place rooted at the unique borrow [p].

      For a context [K] whose first step is the root pointer ([POwn], [PUniq], [PShr] or
      [PResUniq], [PctxVRoot]), the address of the hole is computed from the value itself, without a
      load ([pctx_vexpr]); the path, the refinement, the receipts and the location of the
      hole are [pctx_vpath], [pctx_vrfn], [pctx_vnrc]/[pctx_vne]/[pctx_vnmm] and
      [pctx_vloc]. *)
  Class PctxVRoot {𝔅 𝔄} (K: pctx 𝔅 𝔄) : Prop :=
    pctx_vroot : match K with GPOwn _ _ _ | PUniq _ _ | PShr _ _ | PResUniq _ _ => True | _ => False end.
  Global Instance pctx_vroot_own {𝔅 𝔄'} b n (K: pctx 𝔅 𝔄') : PctxVRoot (GPOwn b n K).
  Proof. done. Qed.
  Global Instance pctx_vroot_uniq {𝔅 𝔄'} κ (K: pctx 𝔅 𝔄') : PctxVRoot (PUniq κ K).
  Proof. done. Qed.
  Global Instance pctx_vroot_shr {𝔅 𝔄'} κ (K: pctx 𝔅 𝔄') : PctxVRoot (PShr κ K).
  Proof. done. Qed.
  Global Instance pctx_vroot_res_uniq {𝔅 𝔄'} κ (K: pctx 𝔅 𝔄') : PctxVRoot (PResUniq κ K).
  Proof. done. Qed.

  Definition lty_vrfn {𝔄} (lt: lty 𝔄) : ~~𝔄 → blk_map → prfn 𝔄 :=
    match lt in lty 𝔄 return ~~𝔄 → blk_map → prfn 𝔄 with
    | OwnPtrLty _ lt' => λ x ζm, inr (x.1.1, x.1.2, lty_rfn lt' x.2 ζm [])
    | UniqLty lt' _ => λ x ζm,
        inr (uniq_bor_thin_ptr x, lty_rfn lt' (uniq_bor_current x) ζm [], uniq_bor_ξi x)
    | ResUniqLty lt' _ => λ x ζm,
        inr (uniq_bor_thin_ptr x, lty_rfn lt' (uniq_bor_current x) ζm [], uniq_bor_ξi x)
    | lt' => λ x ζm, lty_rfn lt' x ζm []
    end.

  Definition pctx_vpath {𝔅 𝔄} (K: pctx 𝔅 𝔄) : lpath :=
    match K with
    | GPOwn _ _ K' => pctx_path K' []
    | PUniq _ K' => pctx_path K' []
    | PShr _ K' => pctx_path K' []
    | PResUniq _ K' => pctx_path K' []
    | K' => pctx_path K' []
    end.

  Definition pctx_vrfn {𝔅 𝔄} (K: pctx 𝔅 𝔄) : ~~𝔄 → blk_map → prfn 𝔅 → prfn 𝔄 :=
    match K in pctx 𝔅 𝔄 return ~~𝔄 → blk_map → prfn 𝔅 → prfn 𝔄 with
    | GPOwn _ _ K' => λ x ζm r, inr (x.1.1, x.1.2, pctx_rfn K' x.2 ζm [] r)
    | PUniq _ K' | PResUniq _ K' => λ x ζm r,
        inr (uniq_bor_thin_ptr x, pctx_rfn K' (uniq_bor_current x) ζm [] r, uniq_bor_ξi x)
    | K' => λ x ζm r, pctx_rfn K' x ζm [] r
    end.

  Lemma lty_vrfn_plug {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxVRoot K} lt x ζm :
    lty_vrfn (pctx_plug K lt) x ζm =
      pctx_vrfn K x ζm (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K)).
  Proof.
    rename select (PctxVRoot K) into HK. destruct K; try done; simpl; by rewrite lty_rfn_plug.
  Qed.

  Lemma pctx_vrfn_set {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxVRoot K} x y ζm r :
    pctx_in K x → pctx_vrfn K (pctx_set K x y) ζm r = pctx_vrfn K x ζm r.
  Proof.
    rename select (PctxVRoot K) into HR. rename select (PctxNoShr K) into HK.
    destruct K; try done; simpl in *; have ? : PctxNoShr K := HK.
    - intros. rewrite pctx_rfn_set //.
    - intros.
      by rewrite uniq_bor_thin_ptr_set uniq_bor_current_set uniq_bor_ξi_set pctx_rfn_set.
  Qed.

  Lemma pctx_vrfn_blk_cons {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxVRoot K} x ζm ζi r :
    pctx_vrfn K x ((pctx_vpath K, ζi) :: ζm) r = pctx_vrfn K x ζm r.
  Proof.
    rename select (PctxVRoot K) into HR. destruct K; try done; simpl; by rewrite pctx_rfn_blk_cons.
  Qed.

  (** The receipts of a place rooted at a value: as for a place rooted at the pointee of
      an owned pointer, the root pointer is not a level ([lty_num_receipts]). *)
  Definition lty_vnrc {𝔄} (lt: lty 𝔄) : nat :=
    match lt with OwnPtrLty _ lt' => lty_num_receipts lt' 0 0 | lt' => lty_num_receipts lt' 0 0 end.

  Definition pctx_vnrc {𝔅 𝔄} (K: pctx 𝔅 𝔄) : nat :=
    match K with GPOwn _ _ K' => pctx_nrc K' 0 0 | K' => pctx_nrc K' 0 0 end.
  Definition pctx_vne {𝔅 𝔄} (K: pctx 𝔅 𝔄) : nat :=
    match K with GPOwn _ _ K' => pctx_ne K' 0 0 | K' => pctx_ne K' 0 0 end.
  Definition pctx_vnmm {𝔅 𝔄} (K: pctx 𝔅 𝔄) : nat :=
    match K with GPOwn _ _ K' => pctx_nmm K' 0 0 | K' => pctx_nmm K' 0 0 end.

  Lemma lty_vnrc_plug {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxVRoot K} lt :
    lty_vnrc (pctx_plug K lt) = pctx_vnrc K + lty_num_receipts lt (pctx_vne K) (pctx_vnmm K).
  Proof.
    rename select (PctxVRoot K) into HR. destruct K; try done; simpl; by rewrite lty_num_receipts_plug.
  Qed.

  Lemma lty_vnrc_plug_eq {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxVRoot K} lt lt' :
    lty_num_receipts lt' = lty_num_receipts lt → lty_vnrc (pctx_plug K lt') = lty_vnrc (pctx_plug K lt).
  Proof. intros Heq. by rewrite !lty_vnrc_plug Heq. Qed.

  Lemma lty_vnrc_plug_le {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxVRoot K} lt lt' :
    (∀ e mm, lty_num_receipts lt' e mm ≤ lty_num_receipts lt e mm) →
    lty_vnrc (pctx_plug K lt') ≤ lty_vnrc (pctx_plug K lt).
  Proof. intros Hle. rewrite !lty_vnrc_plug. specialize (Hle (pctx_vne K) (pctx_vnmm K)). lia. Qed.

  (** The address of the hole ([pe_addr]) and the pointer to it ([pe_ptr]), from the value [e]
      of the root pointer ([PEVal e]; the first step of [K] is the root pointer,
      [PctxVRoot]). The root pointer is evaluated once ([pctx_vptr]: a tail below it
      binds it, [widen]). *)
  Definition pctx_vexpr {𝔅 𝔄} (K: pctx 𝔅 𝔄) (e: expr) : expr := pe_addr (pctx_place K (PEVal e)).
  Definition pctx_vptr {𝔅 𝔄} (K: pctx 𝔅 𝔄) (e: expr) : expr := pe_ptr (pctx_place K (PEVal e)).

  Lemma pctx_vexpr_closed_gen {𝔅 𝔄} (K: pctx 𝔅 𝔄) X e :
    pctx_pclosed K → Closed X e → Closed X (pctx_vexpr K e).
  Proof. intros. apply pe_addr_closed, pctx_place_closed. done. Qed.

  Lemma pctx_vexpr_closed {𝔅 𝔄} (K: pctx 𝔅 𝔄) e :
    pctx_pclosed K → Closed [] e → Closed [] (pctx_vexpr K e).
  Proof. apply pctx_vexpr_closed_gen. Qed.

  Lemma pctx_vptr_closed_gen {𝔅 𝔄} (K: pctx 𝔅 𝔄) X e :
    pctx_pclosed K → Closed X e → Closed X (pctx_vptr K e).
  Proof. intros. apply pe_ptr_closed, pctx_place_closed. done. Qed.

  Lemma pctx_vptr_closed {𝔅 𝔄} (K: pctx 𝔅 𝔄) e :
    pctx_pclosed K → Closed [] e → Closed [] (pctx_vptr K e).
  Proof. apply pctx_vptr_closed_gen. Qed.

  (** For a sized hole, the pointer to it is its address before the check of its flag
      [aligned]. *)
  Lemma pctx_vptr_sized {𝔅 𝔄} `{!Sized 𝔅} (K: pctx 𝔅 𝔄) e :
    pctx_vptr K e = Proj 0 (pe_place_a (pctx_place K (PEVal e))).
  Proof.
    rename select (Sized 𝔅) into Hs. rewrite /pctx_vptr /pe_ptr pe_place_thin //.
    apply pctx_place_kind_thin; [done|]. apply syn_kind_sized, sized.
  Qed.

  (** The metadata kind of the referent of the root pointer. *)
  Definition pctx_vrkind {𝔅 𝔄} (K: pctx 𝔅 𝔄) : meta_kind :=
    match K with
    | @GPOwn _ 𝔄' _ _ _ | @PUniq _ 𝔄' _ _ | @PShr _ 𝔄' _ _ | @PResUniq _ 𝔄' _ _ => syn_kind 𝔄'
    | _ => MKThin
    end.

  (** Below a pointer step at the root, the place rooted at the place [q] is the place rooted
      at the value of the pointer loaded from the address of [q]. *)
  Lemma pctx_vroot_load {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxVRoot K} q :
    pe_nonval q →
    pe_place_a (pctx_place K q) =
      pe_place_a (pctx_place K (PEVal (Load Na1Ord (ptr_mty (pctx_vrkind K)) (pe_addr q)))) ∧
    pe_place_p (pctx_place K q) =
      pe_place_p (pctx_place K (PEVal (Load Na1Ord (ptr_mty (pctx_vrkind K)) (pe_addr q)))).
  Proof.
    rename select (PctxVRoot K) into HR. intros Hq.
    destruct K; try done; cbn [pctx_place pctx_vrkind]; by apply pctx_place_deref_load.
  Qed.

  (** The metadata of the root pointer: the length of the current referent of a unique
      borrow or an owned pointer of a slice. *)
  Definition pctx_vrmeta {𝔅 𝔄} (K: pctx 𝔅 𝔄) : ~~𝔄 → ptr_meta :=
    match K in pctx 𝔅 𝔄 return ~~𝔄 → ptr_meta with
    | GPOwn _ _ K' => λ x, syn_pmeta x.2
    | PUniq _ K' => λ x, syn_pmeta (uniq_bor_current x)
    | _ => λ _, PMThin
    end.

  (** The hole of a context whose first step is the root pointer is at a fat position if
      it is the pointee of a root owned pointer or the body of a root unique borrow along tail
      steps ([pctx_hfat]). *)
  Definition pctx_vfat {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool :=
    match K with
    | GPOwn _ _ K' => pctx_hfat K' true
    | PUniq _ K' => if pctx_holeb K' then false else pctx_hfat K' true
    | _ => false
    end.

  (** The location of the referent of the root pointer, and of the hole. *)
  Definition thin_ptr_dummy : thin_ptr := (1%positive, 0%Z).

  Definition pctx_vrloc {𝔅 𝔄} (K: pctx 𝔅 𝔄) (n: nat) : ~~𝔄 → thin_ptr :=
    match K in pctx 𝔅 𝔄 return ~~𝔄 → thin_ptr with
    | GPOwn _ _ K' => λ x, x.1.1
    | PUniq _ K' => λ x, uniq_bor_thin_ptr x
    | PShr _ K' => λ x, x.1
    | PResUniq _ K' => λ x, uniq_bor_thin_ptr x
    | _ => λ _, thin_ptr_dummy
    end.

  Definition pctx_vloc {𝔅 𝔄} (K: pctx 𝔅 𝔄) (n: nat) (x: ~~𝔄) : thin_ptr :=
    pctx_thin_ptr K n x thin_ptr_dummy.

  (** ** Composition of contexts

      [pctx_app K1 K2] is the context [K1] whose hole is filled by the context [K2] (used to
      split a context at its first shared reference, [typing/place_read.v]). *)
  Fixpoint pctx_app {ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) (K2: pctx ℭ 𝔅) {struct K1} : pctx ℭ 𝔄 :=
    match K1 in pctx 𝔅 𝔄 return pctx ℭ 𝔅 → pctx ℭ 𝔄 with
    | PHole => λ K2, K2
    | GPField L u lb K la => λ K2, GPField L u lb (pctx_app K K2) la
    | GPOwn b n K => λ K2, GPOwn b n (pctx_app K K2)
    | @PSum _ _ EL tyl i w K => λ K2, @PSum _ _ EL tyl i w (pctx_app K K2)
    | @PUnionF _ _ UL tyl os i w K => λ K2, @PUnionF _ _ UL tyl os i w (pctx_app K K2)
    | POpened ty κo κl K => λ K2, POpened ty κo κl (pctx_app K K2)
    | PUniq κ K => λ K2, PUniq κ (pctx_app K K2)
    | PShr κ K => λ K2, PShr κ (pctx_app K K2)
    | PResUniq κ K => λ K2, PResUniq κ (pctx_app K K2)
    | PConcatL K r px => λ K2, PConcatL (pctx_app K K2) r px
    | PConcatR l K px => λ K2, PConcatR l (pctx_app K K2) px
    | PElem w K => λ K2, PElem w (pctx_app K K2)
    | PAsSlice n ty K => λ K2, PAsSlice n ty (pctx_app K K2)
    | PAsArray k ty w K => λ K2, PAsArray k ty w (pctx_app K K2)
    | PSliceAt lt px w K => λ K2, PSliceAt lt px w (pctx_app K K2)
    end K2.

  Lemma pctx_pclosed_app {ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) (K2: pctx ℭ 𝔅) :
    pctx_pclosed (pctx_app K1 K2) ↔ pctx_pclosed K1 ∧ pctx_pclosed K2.
  Proof. induction K1; cbn [pctx_app pctx_pclosed]; rewrite ?IHK1; naive_solver. Qed.

  Lemma pctx_mflag_app {ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) (K2: pctx ℭ 𝔅) b :
    pctx_mflag (pctx_app K1 K2) b = pctx_mflag K1 (pctx_mflag K2 b).
  Proof. induction K1; cbn [pctx_app pctx_mflag]; by rewrite ?IHK1. Qed.

  Lemma pctx_mok_app_l {ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) (K2: pctx ℭ 𝔅) c b :
    pctx_mokb (pctx_app K1 K2) c b → pctx_mokb K1 c (pctx_mflag K2 b).
  Proof.
    induction K1 in K2, c |- *; cbn [pctx_app pctx_mokb]; try done; try (by apply IHK1).
    all: rewrite ?pctx_mflag_app; first
      [intros [Hd H]; split; [done|by apply IHK1]
      |intros [He [Hx H]]; split; [done|split; [done|by apply IHK1]]
      |intros (H0 & He & Hx & H); split_and!; [done|done|done|by apply IHK1]].
  Qed.

  Lemma pctx_mok_app_r {ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) (K2: pctx ℭ 𝔅) c b :
    pctx_mokb (pctx_app K1 K2) c b → pctx_mokb K2 true b.
  Proof.
    induction K1 in K2, c |- *; cbn [pctx_app pctx_mokb]; try naive_solver.
    apply pctx_mok_true.
  Qed.

  Lemma pctx_sstep_app {ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) (K2: pctx ℭ 𝔅) :
    pctx_sstep (pctx_app K1 K2) → pctx_sstep K1 ∨ pctx_sstep K2.
  Proof. induction K1; simpl; auto. Qed.

  Lemma pctx_sized_app {ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) (K2: pctx ℭ 𝔅) :
    pctx_sized (pctx_app K1 K2) ↔ pctx_sized K1 ∧ pctx_sized K2.
  Proof. induction K1; simpl; rewrite ?IHK1; tauto. Qed.

  Lemma pctx_app_assoc {𝔇 ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) (K2: pctx ℭ 𝔅) (K3: pctx 𝔇 ℭ) :
    pctx_app (pctx_app K1 K2) K3 = pctx_app K1 (pctx_app K2 K3).
  Proof. induction K1 in K2, K3 |- *; simpl; by rewrite ?IHK1. Qed.

  Lemma pctx_plug_app {ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) (K2: pctx ℭ 𝔅) lt :
    pctx_plug (pctx_app K1 K2) lt = pctx_plug K1 (pctx_plug K2 lt).
  Proof. induction K1 in K2 |- *; simpl; by rewrite ?IHK1. Qed.

  Lemma pctx_get_app {ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) (K2: pctx ℭ 𝔅) x :
    pctx_get (pctx_app K1 K2) x = pctx_get K2 (pctx_get K1 x).
  Proof. induction K1 in K2, x |- *; simpl; by rewrite ?IHK1. Qed.

  Lemma pctx_set_app {ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) (K2: pctx ℭ 𝔅) x y :
    pctx_set (pctx_app K1 K2) x y = pctx_set K1 x (pctx_set K2 (pctx_get K1 x) y).
  Proof. induction K1 in K2, x, y |- *; simpl; by rewrite ?IHK1. Qed.

  Lemma pctx_place_app {ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) (K2: pctx ℭ 𝔅) r :
    pctx_place (pctx_app K1 K2) r = pctx_place K2 (pctx_place K1 r).
  Proof. induction K1 in K2, r |- *; simpl; by rewrite ?IHK1. Qed.

  Lemma pctx_vexpr_app {ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) `{!PctxVRoot K1} (K2: pctx ℭ 𝔅) `{!PctxVRoot K2} e :
    pctx_vexpr (pctx_app K1 K2) e =
      pctx_vexpr K2 (Load Na1Ord (ptr_mty (pctx_vrkind K2)) (pctx_vexpr K1 e)).
  Proof.
    rename select (PctxVRoot K1) into HR.
    rewrite /pctx_vexpr pctx_place_app /pe_addr (proj1 (pctx_vroot_load K2 _ _)) //.
    destruct K1; try done; simpl; by apply pctx_place_nonval.
  Qed.

  Lemma pctx_vprog_app {ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) `{!PctxVRoot K1} (K2: pctx ℭ 𝔅) `{!PctxVRoot K2} e
      (t b: bool) :
    pe_eval t b (pctx_place (pctx_app K1 K2) (PEVal e)) =
      pe_eval t b (pctx_place K2 (PEVal (Load Na1Ord (ptr_mty (pctx_vrkind K2)) (pctx_vexpr K1 e)))).
  Proof.
    rename select (PctxVRoot K1) into HR. rewrite pctx_place_app.
    have Hn : pe_nonval (pctx_place K1 (PEVal e)).
    { destruct K1; try done; simpl; by apply pctx_place_nonval. }
    have [Ha Hp] := pctx_vroot_load K2 _ Hn.
    destruct t, b; rewrite /pe_eval /pe_prog /pe_ptr /pe_addr ?Ha ?Hp //.
  Qed.

  Lemma pctx_pat_app {ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) (K2: pctx ℭ 𝔅) p :
    pctx_pat (pctx_app K1 K2) p = pctx_pat K1 (pctx_pat K2 p).
  Proof. induction K1 in K2 |- *; simpl; by rewrite ?IHK1. Qed.

  Lemma pctx_path_app_ctx {ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) (K2: pctx ℭ 𝔅) q :
    pctx_path (pctx_app K1 K2) q = pctx_path K2 (pctx_path K1 q).
  Proof. induction K1 in K2, q |- *; simpl; by rewrite ?IHK1. Qed.

  Lemma pctx_thin_ptr_app {ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) (K2: pctx ℭ 𝔅) n x l :
    pctx_thin_ptr (pctx_app K1 K2) n x l = pctx_thin_ptr K2 n (pctx_get K1 x) (pctx_thin_ptr K1 n x l).
  Proof. induction K1 in K2, x, l |- *; simpl; by rewrite ?IHK1. Qed.

  Lemma pctx_rfn_app {ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) (K2: pctx ℭ 𝔅) x ζm q r :
    pctx_rfn (pctx_app K1 K2) x ζm q r =
      pctx_rfn K1 x ζm q (pctx_rfn K2 (pctx_get K1 x) ζm (pctx_path K1 q) r).
  Proof.
    induction K1 in K2, x, q |- *; simpl; try by rewrite ?IHK1.
    - rewrite /psum_proj_or. destruct (psum_proj i x); [by rewrite IHK1|done].
    - destruct x; [done|]. by rewrite /= IHK1.
    - f_equal. apply imap_ext=> j y Hj. case_decide; [|done]. subst j.
      by rewrite IHK1 (nth_lookup_Some _ _ _ _ Hj).
  Qed.

  (** The value of a pointer determines its address (not its metadata: the MiniRust type of
      the referent of a trait object is not part of the value). *)
  Lemma ptr_value_inj l pm l' pm' :
    MLitV (ptr_value l pm) = MLitV (ptr_value l' pm') → l = l'.
  Proof. intros Hv. by destruct pm, pm'; simpl in Hv; simplify_eq. Qed.

  (** ** The place of a projection

      [proj_place K K' p]: the place of the hole of [K'] below the hole of [K], in the place
      rooted at the value [p] (the place expression of the composed path, [pctx_place_app]).
      Its address and its pointer ([pe_addr], [pe_ptr]) are the programs of the projection
      rules ([typing/place_proj_rules.v]); they evaluate the address or the pointer of the
      hole of [K] first ([proj_place_actx], [proj_place_pctx]). *)
  Definition proj_place {ℭ 𝔅 𝔄} (K: pctx 𝔅 𝔄) (K': pctx ℭ 𝔅) (p: expr) : place_expr :=
    pctx_place (pctx_app K K') (PEVal p).

  Lemma proj_place_eq {ℭ 𝔅 𝔄} (K: pctx 𝔅 𝔄) (K': pctx ℭ 𝔅) p :
    proj_place K K' p = pctx_place K' (pctx_place K (PEVal p)).
  Proof. apply pctx_place_app. Qed.

  Lemma pe_addr_proj_place {ℭ 𝔅 𝔄} (K: pctx 𝔅 𝔄) (K': pctx ℭ 𝔅) p :
    pe_addr (proj_place K K' p) = pctx_vexpr (pctx_app K K') p.
  Proof. done. Qed.

  Lemma pe_ptr_proj_place {ℭ 𝔅 𝔄} (K: pctx 𝔅 𝔄) (K': pctx ℭ 𝔅) p :
    pe_ptr (proj_place K K' p) = pctx_vptr (pctx_app K K') p.
  Proof. done. Qed.

  Lemma pctx_vroot_nonval {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxVRoot K} e :
    pe_nonval (pctx_place K (PEVal e)).
  Proof.
    rename select (PctxVRoot K) into HR. destruct K; try done; simpl; by apply pctx_place_nonval.
  Qed.

  Lemma proj_place_actx {ℭ 𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxVRoot K} (K': pctx ℭ 𝔅) p :
    pctx_pclosed K' →
    pe_addr (proj_place K K' p) =
      fill (pctx_actx K' ++ [pe_check_ctx])
        (pe_eval true (pctx_mflag K' false) (pctx_place K (PEVal p))).
  Proof.
    intros Hc. rewrite proj_place_eq /pe_addr pctx_actx_eq_gen; [|done|exact (pctx_vroot_nonval K p)].
    rewrite fill_app. by destruct (pctx_mflag K' false).
  Qed.

  Lemma proj_place_pctx {ℭ 𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxVRoot K} (K': pctx ℭ 𝔅) p :
    pctx_pclosed K' →
    pe_ptr (proj_place K K' p) =
      fill (pctx_pctx K' ++ [ProjCtx 0])
        (pe_eval true (pctx_mflag K' true) (pctx_place K (PEVal p))).
  Proof.
    intros Hc. rewrite proj_place_eq /pe_ptr pctx_pctx_eq; [|done|exact (pctx_vroot_nonval K p)].
    rewrite fill_app. by destruct (pctx_mflag K' true).
  Qed.

  (** The rest [K'] of a place rooted at the evaluation [e] of the place of the hole of [K]
      ([PELocal], the second part of a projection). *)
  Lemma pe_addr_local {ℭ 𝔅} (K': pctx ℭ 𝔅) e :
    pctx_pclosed K' →
    pe_addr (pctx_place K' (PELocal e)) = fill (pctx_actx K' ++ [pe_check_ctx]) e.
  Proof. intros Hc. rewrite /pe_addr pctx_actx_eq_gen // fill_app. by destruct (pctx_mflag K' false). Qed.

  Lemma pe_ptr_local {ℭ 𝔅} (K': pctx ℭ 𝔅) e :
    pctx_pclosed K' →
    pe_ptr (pctx_place K' (PELocal e)) = fill (pctx_pctx K' ++ [ProjCtx 0]) e.
  Proof. intros Hc. rewrite /pe_ptr pctx_pctx_eq // fill_app. by destruct (pctx_mflag K' true). Qed.

  (** ** Exclusive union fields

      Every field step [PUnionF] of [K] between the hole and the nearest pointer step above
      it has no valid siblings ([unosibs]): a change of the bytes of the hole changes the
      bytes of these unions ([pctx_bset]), which then have no passive fields whose validity
      would depend on them ([design_docs/union-places.md], §3.3). The unions above a pointer
      step of [K] are in another byte region than the hole. Decided by computation. *)
  Fixpoint pctx_uexcl {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool :=
    match K with
    | PHole => true
    | PUnionF _ _ os i _ K => (pctx_hasptr K || unosibs os i) && pctx_uexcl K
    | GPField _ _ _ K _ | GPOwn _ _ K | PSum _ _ _ _ K | PUniq _ K | PShr _ K | PResUniq _ K
    | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PAsSlice _ _ K | POpened _ _ _ K
    | PAsArray _ _ _ K | PSliceAt _ _ _ K => pctx_uexcl K
    end.
  Class PctxUExcl {𝔅 𝔄} (K: pctx 𝔅 𝔄) : Prop := pctx_uexcl_holds : pctx_uexcl K.

  Global Instance pctx_uexcl_hole {𝔅} : PctxUExcl (PHole (𝔅:=𝔅)) := I.

  Lemma pctx_hasptr_app {ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) (K2: pctx ℭ 𝔅) :
    pctx_hasptr (pctx_app K1 K2) = pctx_hasptr K1 || pctx_hasptr K2.
  Proof. induction K1 in K2 |- *; simpl; by rewrite ?IHK1. Qed.

  Lemma pctx_uexcl_app {ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) (K2: pctx ℭ 𝔅) :
    pctx_uexcl (pctx_app K1 K2) = (pctx_hasptr K2 || pctx_uexcl K1) && pctx_uexcl K2.
  Proof.
    induction K1 in K2 |- *; simpl; rewrite ?IHK1; try by destruct (pctx_hasptr K2), (pctx_uexcl K2).
    rewrite pctx_hasptr_app.
    by destruct (pctx_hasptr K1), (pctx_hasptr K2), (unosibs os i), (pctx_uexcl K1), (pctx_uexcl K2).
  Qed.

  Lemma pctx_uexcl_app_intro {ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) (K2: pctx ℭ 𝔅) :
    PctxUExcl K1 → PctxUExcl K2 → PctxUExcl (pctx_app K1 K2).
  Proof.
    rewrite /PctxUExcl pctx_uexcl_app. by destruct (pctx_hasptr K2), (pctx_uexcl K1), (pctx_uexcl K2).
  Qed.

End pctx.

(** The step of a box, and of the allocation of a local. *)
Notation POwn n K := (GPOwn false n K).
Notation PLocal n K := (GPOwn true n K).

Notation pctx_mok K c := (pctx_mokb K c true).
Notation pctx_nend K := (pctx_nendm None K).
Notation pctx_actx K := (pctx_ctx K false).
Notation pctx_pctx K := (pctx_ctx K true).

(** [PctxUExcl] is computed. *)
Global Hint Extern 0 (PctxUExcl _) => exact I : typeclass_instances.
(** The metadata of the refinement of a blocked leaf ([solve_pmeta]). *)
Global Hint Resolve prfn_pmeta_ublk : solve_pmeta.

(** The fields and the rest of a place at byte trees at the backend [[]]. *)
Notation fields_obown := (fields_obownb []).
Notation fields_ogbown := (fields_ogbownb []).
Notation pctx_obgown := (pctx_obgownb []).
(** The rest of a place outside the bodies of unique borrows ([pctx_ogown] at [o = false]). *)
Notation pctx_gown := (pctx_ogown false).
Notation fields_own := (fields_oown false).
Notation fields_gown := (fields_ogown false).
(** The rest of a place whose root is not at a fat position ([pctx_gown]). *)
Notation pctx_own := (pctx_gown false).

(** The field step of a struct whose field is not at a fat position ([u = false]; see
    [design_docs/layout-meta-and-slices.md], §13). *)
Notation PField L lb K la := (GPField L false lb K la).

(** The type index of [GPField] is a concatenation, which instance search does not unify with
    the index of an enclosing context (e.g. the payload [𝔄l !!ₗ i] of a sum): the instances
    for fields are applied with full unification. For concrete contexts the structural
    conditions are computed. *)
Global Hint Extern 0 (PctxNoShr (GPField ?L ?u ?lb ?K ?la)) =>
  refine (pctx_no_shr_field L u lb K la _) : typeclass_instances.
Global Hint Extern 0 (PctxOwnedPath (GPField ?L ?u ?lb ?K ?la)) =>
  refine (pctx_owned_path_field L u lb K la _) : typeclass_instances.
Global Hint Extern 0 (PctxSwf (GPField ?L ?u ?lb ?K ?la)) =>
  refine (pctx_swf_field L u lb K la _ _) : typeclass_instances.
Global Hint Extern 5 (PctxNoShr _) => exact I : typeclass_instances.
Global Hint Extern 5 (PctxNoRes _) => exact I : typeclass_instances.
Global Hint Extern 5 (PctxOwnedPath _) => exact I : typeclass_instances.
(* [PctxMovable] is computed. *)
Global Hint Extern 0 (PctxMovable _) => exact I : typeclass_instances.
Global Hint Extern 0 (PctxSized (GPField ?L ?u ?lb ?K ?la)) =>
  refine (pctx_sized_field L u lb K la _) : typeclass_instances.

(** The premises [pctx_sstep K] and [lty_sshape lt] of the instances of the slice steps are
    not classes: instance search solves them by computation (for concrete contexts and place
    types). *)
Global Hint Extern 0 (pctx_sstep _) => (simpl; done) : typeclass_instances.
Global Hint Extern 0 (lty_sshape _) => (simpl; done) : typeclass_instances.
Global Hint Extern 0 (lty_pshape _) => (simpl; done) : typeclass_instances.
Global Hint Extern 0 (ltys_tpmok _ _) => (simpl; done) : typeclass_instances.
Global Hint Extern 0 (unosibs _ _ = true) => reflexivity : typeclass_instances.

Ltac pctx_owned_contra :=
  match goal with
  | H : PctxOwnedPath (PUniq _ _) |- _ => exfalso; exact H
  | H : PctxOwnedPath (PShr _ _) |- _ => exfalso; exact H
  | H : PctxNoShr (PShr _ _) |- _ => exfalso; exact H
  | H : PctxOwnedPath (PResUniq _ _) |- _ => exfalso; exact H
  | H : PctxNoShr (PResUniq _ _) |- _ => exfalso; exact H
  end.

(** The lengths of split slices after a set or a byte write in a part, in the arguments of
    [px_len]. *)
Ltac px_len_fix :=
  rewrite ?length_bset_take_drop ?length_take_bset_drop;
  try (rewrite length_set_take_drop; [|done|done]);
  try (rewrite length_take_set_drop; [|done|done]).

(** The cases of the slice steps of the laws of the form [f K (pctx_set K x y) = f K x] (given
    [pctx_in K x]), by the induction hypothesis [IH]. *)
Ltac pctx_set_slice IH :=
  first
  [ intros (? & ? & ? & ? & ?); try (rewrite length_set_take_drop; [|done|done]);
    rewrite take_app_length'; [by rewrite IH|];
    rewrite pctx_set_length // length_take_le //
  | intros (? & ? & ? & ? & ?); try (rewrite length_take_set_drop; [|done|done]);
    rewrite drop_app_length'; [by rewrite IH|];
    rewrite length_take_le //
  | intros [? ?]; simpl; by rewrite IH
  | intros [? ?]; rewrite !array_to_list_parray parray_to_list_set;
    [rewrite -array_to_list_parray; by rewrite IH|by rewrite pctx_set_length // length_array_to_list] ].

(** As [pctx_set_slice], when the result also mentions the length of the value. *)
Ltac pctx_set_slice_len IH :=
  first
  [ intros (? & ? & ? & ? & ?); try (rewrite length_set_take_drop; [|done|done]);
    match goal with |- context [pctx_set ?K (take (px_len ?px ?n) ?x) ?y] =>
      let Hl := fresh "Hl" in
      assert (Hl : length (pctx_set K (take (px_len px n) x) y) = px_len px n)
        by (rewrite pctx_set_length // length_take_le //);
      rewrite take_app_length' // ?drop_app_length' // IH // length_app Hl
        -{2}(length_take_le x (px_len px n)) // -length_app take_drop //
    end
  | intros (? & ? & ? & ? & ?); try (rewrite length_take_set_drop; [|done|done]);
    match goal with |- context [take (px_len ?px ?n) ?x ++ _] =>
      let Hl := fresh "Hl" in
      assert (Hl : length (take (px_len px n) x) = px_len px n) by (rewrite length_take_le //);
      rewrite ?take_app_length' // drop_app_length' // IH // length_app Hl pctx_set_length //
        -{2}Hl -length_app take_drop //
    end
  | intros [? ?]; match goal with x : _ |- context [hd _ ?x] =>
      destruct x as [|? [|]]; simpl in *; try done; by rewrite IH end
  | pctx_set_slice IH ].
