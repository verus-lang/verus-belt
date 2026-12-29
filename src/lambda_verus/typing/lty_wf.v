(** * Well-formedness of place types

  The pure invariant [lty_wf lt] of the place types of the places rooted at a value
  ([p ◁ₗ lt], [typing/vplace.v], which carries it), see [design_docs/rule-simplification.md].
  It is computed by structure, from the position of each node
  ([wpos]):
  - below a unique borrow (and in the referent of a resolved unique borrow), every node is
    foldable for its lender at its position ([lty_uknode], hence [lty_uok],
    [lty_wfg_uok]: no moved-out, resolved or resolved-borrow node there; slice places with
    the fold equations of their parts);
  - the parts of a split slice and the slice place of an array are slice place types
    ([lty_sshape]), outside the views of shared references;
  - the elements of the slice places and the referents of resolved unique borrows that are
    not leaves are sized (the fields and the payloads need no condition, their
    sizedness follows from the valid range of their shared bytes, [shr_pctx_view]); the
    pointees of owned pointers need no condition either: every box node is fat ([own_node]).
  The conditions of the internal lemmas ([PctxSwf], [pctx_sized], [pctx_uok], ...) follow
  from [lty_wf] of the plugged place and a structural condition on the context
  ([PctxNoShr], [PctxOwnedPath]). A rule that changes the hole
  of a context re-establishes [lty_wf] by [lty_wf_plug_change], from [lty_wf_at (pctx_pos K)]
  of the new hole. *)

From lrust.typing Require Export lpath.
From lrust.typing Require Import bytes_comb pbrel_nodes bytes_layout.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅: syn_type.

(** The value condition of a slice place of folded elements ([lty_vin (SliceLty (OfTy ty))]):
    [done] proves it. *)
Global Hint Extern 0 (Forall _ _) => apply Forall_true; intros; exact I : core.
Global Hint Extern 0 (lty_vin (SliceLty (OfTy _)) _) =>
  cbn [lty_vin]; apply Forall_true; intros; exact I : core.

(** A position: at the root of the place (or in the contents of a shared-blocked or an
    opened node there), in the view of a shared reference, at a part of a slice place (a slice place type), at the referent of a resolved unique borrow (sized or a
    leaf), its kind below unique borrows, and whether it is in the contents of an opened node
    below the innermost unique borrow ([wp_op]: there the nodes need only their byte
    observation, [lty_bknode], not their fold for the lenders), and whether the program of
    the place has the metadata of a node there ([wp_meta]: the referent of a pointer, the
    tail of a struct, a part of a slice place, the slice place of an array and the contents
    of an opened or shared-blocked node at such a position; not the root, the payload of an
    enum, a field of a union, a field that is not the unsized tail of a struct, nor an
    element). *)
Record wpos := WPos { wp_root: bool; wp_view: bool; wp_part: bool; wp_res: bool; wp_uk: ukind;
  wp_op: bool; wp_meta: bool }.

Definition wpos_top : wpos := WPos true false false false UNone false false.

(** The referent of a unique borrow is at the root of a referent ([URoot]), unless it is in
    a view. *)
Definition uk_uniq (v: bool) : ukind := if v then UNone else URoot.

Definition wpos_child (s: wpos) (k: ukind) : wpos :=
  WPos false (wp_view s) false false k (wp_op s) false.
Definition wpos_slice (s: wpos) : wpos :=
  WPos false (wp_view s) (negb (wp_view s)) false (uk_slice (wp_uk s)) (wp_op s) (wp_meta s).
Definition wpos_shr : wpos := WPos false true false false UNone false true.
(** The referent of a resolved unique borrow (sized or a leaf). *)
Definition wpos_res (s: wpos) : wpos :=
  WPos false (wp_view s) false true (uk_uniq (wp_view s)) false true.
(** The referent of a unique borrow, and the contents of an opened node (at its position). *)
Definition wpos_uniq (s: wpos) : wpos :=
  WPos false (wp_view s) false false (uk_uniq (wp_view s)) false true.
Definition wpos_open (s: wpos) : wpos :=
  WPos (wp_root s) (wp_view s) false false (wp_uk s) true (wp_meta s).
(** The contents of a shared-blocked node (at the position of the node, of kind [k]). *)
Definition wpos_blk (s: wpos) (k: ukind) : wpos :=
  WPos (wp_root s) (wp_view s) false false k (wp_op s) (wp_meta s).
(** The pointee of a box, and a field of a struct ([u]: with an unsized tail; [b]: the last
    field). *)
Definition wpos_own (s: wpos) : wpos :=
  WPos false (wp_view s) false false (uk_own (wp_uk s)) (wp_op s) true.
Definition wpos_field (s: wpos) (u b: bool) : wpos :=
  WPos false (wp_view s) false false (uk_field (wp_uk s) u b) (wp_op s) (u && b && wp_meta s).
Global Arguments wpos_own _ /.
Global Arguments wpos_field _ _ _ /.
Global Arguments wpos_blk _ _ /.

Section lty_wf.
  Context `{!typeG Σ}.

  Lemma foldr_and_hlist_set_at {F: syn_type → Type} (Φ: ∀ 𝔄, F 𝔄 → Prop) {𝔄l} (xl: hlist F 𝔄l) i y :
    foldr and True (hcmap Φ (hlist_set xl i y)) → Φ _ y.
  Proof. rewrite foldr_and_hcmap HForall_hlookup_iff=> H. move: (H i). by rewrite hlookup_hlist_set. Qed.

  Lemma Forall_llookup {A} (P: A → Prop) (xl: list A) (i: fin (length xl)) :
    Forall P xl → P (xl !!ₗ i).
  Proof.
    induction xl as [|x xl IH]; inv_fin i; [|intros i]; intros H; inversion_clear H; [done|].
    by apply IH.
  Qed.

  Lemma Forall_llookup_2 {A} (P: A → Prop) (xl: list A) : (∀ i, P (xl !!ₗ i)) → Forall P xl.
  Proof.
    induction xl as [|x xl IH]; intros H; constructor; [apply (H 0%fin)|].
    apply IH. intros i. apply (H (FS i)).
  Qed.

  Global Instance sized_llookup 𝔄l `{!TCForall Sized 𝔄l} i : Sized (𝔄l !!ₗ i).
  Proof. apply Forall_llookup. by apply TCForall_Forall. Qed.

  Global Instance sized_replicate n 𝔄 `{!Sized 𝔄} : TCForall Sized (replicate n 𝔄).
  Proof. induction n; by constructor. Qed.

  Lemma Forall_sized_forallb (𝔄l: syn_typel) : forallb syn_sized 𝔄l → Forall Sized 𝔄l.
  Proof.
    induction 𝔄l as [|𝔄 𝔄l IH]; [by constructor|]. cbn [forallb]. intros [? ?]%andb_True.
    constructor; [done|by apply IH].
  Qed.

  (** The nodes of slice place types. *)
  Definition lty_snode {𝔄} (lt: lty 𝔄) : Prop :=
    match lt with
    | SliceLty _ | ArrayLty _ _ | ConcatLty _ _ _ | AsArrayLty _ _ _ _ | SliceAtLty _ _ _ => True
    | _ => False
    end.

  (** The node at a position: foldable for the lenders ([lty_uknode]), but a moved-out or a
      resolved leaf in the contents of an opened node, which is only byte-observable
      ([lty_bknode]); a split at [EndLength] only at a position with metadata ([wp_meta]); the
      path of a split is closed ([px_closed]). *)
  Definition lty_wknode (s: wpos) {𝔄} (lt: lty 𝔄) : Prop :=
    match lt with
    | Moved _ | DropBlocked _ _ | OfRes _ => if wp_op s then lty_bknode (wp_uk s) lt else lty_uknode (wp_uk s) lt
    (* A split at [EndLength] only where the program has the metadata of the split slice; a
       split at a path only with a closed path. *)
    | ConcatLty _ _ px =>
        lty_uknode (wp_uk s) lt ∧ (px_end px = true → wp_meta s = true) ∧ px_closed px
    (* The focused element of a slice place: at a closed path, not at [EndLength], where the
       program has the metadata of the slice (its index is checked against the length,
       [PEIndex]). *)
    | SliceAtLty _ px _ => lty_uknode (wp_uk s) lt ∧ px_end px = false ∧ px_closed px ∧ wp_meta s = true
    | _ => lty_uknode (wp_uk s) lt
    end.

  Global Arguments lty_wknode _ {_} !_ /.

  (** (A resolved unique borrow is byte-observable at more positions than those where it is
      well-formed: only the owned part of a place.) *)
  Lemma lty_wknode_gknode s {𝔄} (lt: lty 𝔄) : lty_wknode s lt → lty_gknode (wp_op s) (wp_uk s) lt.
  Proof.
    rewrite /lty_wknode /lty_gknode. destruct (wp_op s); [|destruct lt; naive_solver].
    intros H. destruct lt; try done; try by apply lty_uknode_bknode. all: by destruct H.
  Qed.

  (** The contents of a shared-blocked compound place ([ShrBlocked lt α],
      [design_docs/shrblocked-lty.md] §2.3): no moved-out, blocked or opened
      node, unique borrows only with a leaf referent ([lty_uleaf]) and resolved unique borrows
      only with a sized leaf referent ([lty_ruleaf]); the compound nodes are structs (without a
      tail, or with a slice place of sized elements as their tail, [ltys_tshrin]), enums at a
      variant and unions at a field whose fields (but such a tail) and payloads are sized,
      boxes with a sized pointee or with a slice place of sized elements as their pointee, the
      slice place of an array of sized elements, and slice
      places: arrays, split slices of the same folded types and slices of folded elements
      ([lty_sshape]); the leaves are unblocked and shared-blocked leaves (a nested
      shared-blocked compound place is sized), shared references and resolved leaves ([OfRes],
      shared by [ty_share_res]). With [u = false]
      ([lty_shrin]: no unique borrow) the value shared is the value of the place
      ([lty_rfn_sval_exact]); with [u = true] ([lty_ushrin]) it may differ from it in the depths
      and indices of the nested and resolved unique borrows ([prfn_sval]). *)
  (** No (resolved) unique borrow inside a place. *)
  Fixpoint lty_nouq {𝔄} (lt: lty 𝔄) : Prop :=
    match lt with
    | UniqLty _ _ | ResUniqLty _ _ => False
    | ShrBlocked lt' _ | OwnPtrLty _ lt' | SumLty _ _ _ lt'
    | SliceLty lt' | ArrayLty _ lt' | AsSliceLty _ _ lt' => lty_nouq lt'
    | UnionLty _ _ lts => foldr and True
        (hcmap (λ _ ol, match ol with Some lt' => lty_nouq lt' | None => True end) lts)
    | GStructLty _ _ lts =>
        (fix go {𝔅l} (lts: hlist lty 𝔅l) : Prop :=
          match lts with
          | +[] => True
          | lt' +:: lts' => lty_nouq lt' ∧ go lts'
          end) _ lts
    | ConcatLty l r _ | SliceAtLty l _ r => lty_nouq l ∧ lty_nouq r
    | _ => True
    end.

  (** The leaf referents of unique borrows that can be shared with the borrow: unblocked, or
      shared-blocked ([shr_blocked_uniq]: its observer gives the guard of the token of the
      borrow, [uniq_leaf_share]). *)
  Definition lty_uleaf {𝔄} (lt: lty 𝔄) : Prop :=
    match lt with OfTy _ => True | ShrBlocked lt' _ => lty_ofty lt' = true | _ => False end.

  (** The compound places whose view gives their shared view at their value ([lty_vcleaf] of
      [typing/place_res_ops.v], with [lty_shrinb false]): structs without a tail, unfolded
      boxes with sized pointees, enums at a variant and unfolded unions whose valid fields have
      known bytes ([lty_vknown]), of unblocked leaves and of such places, shared-blocked or
      not. *)
  Fixpoint lty_vcl {𝔄} (lt: lty 𝔄) : Prop :=
    match lt with
    | OfTy _ => True
    | ShrBlocked lt' _ => lty_vcl lt'
    | GStructLty _ u lts => u = false ∧
        (fix go {𝔅l} (lts: hlist lty 𝔅l) : Prop :=
          match lts with
          | +[] => True
          | lt' +:: lts' => lty_vcl lt' ∧ go lts'
          end) _ lts
    | @OwnPtrLty _ _ 𝔅 _ lt' => syn_sized 𝔅 ∧ lty_vcl lt'
    | SumLty _ _ _ lt' => lty_vcl lt'
    | UnionLty _ _ lts => foldr and True (hcmap (λ 𝔅 ol, match ol with
        | Some lt' => lty_vknown lt' ∧ lty_vcl lt'
        | None => True end) lts)
    | _ => False
    end.

  (** The fields of a struct with an unsized tail shared as a whole: the head fields are sized,
      the last one is a slice place of sized elements. *)
  Fixpoint ltys_tshrin {𝔅l} (lts: hlist lty 𝔅l) : Prop :=
    match lts with
    | +[] => False
    | @hcons _ _ 𝔅 _ lt lts' => if hnilb lts' then lty_sshape lt ∧ lty_esized lt
        else syn_sized 𝔅 ∧ ltys_tshrin lts'
    end.

  Fixpoint lty_shrinb (u: bool) {𝔄} (lt: lty 𝔄) : Prop :=
    match lt with
    | OfTy _ | ShrLty _ _ => True
    (* A resolved leaf: its resolved ownership is shared ([ty_share_res]). *)
    | OfRes _ => True
    (* A unique borrow with a leaf referent: its shared value has the depths and the index of
       its body. *)
    (* Or with a shared-blocked compound referent ([lty_ucpd]). *)
    | UniqLty lt' _ => u = true ∧ (lty_uleaf lt' ∨
        match lt' with
        | @ShrBlocked _ _ 𝔅 lt'' _ => lty_ofty lt'' = false ∧ syn_sized 𝔅 ∧ lty_is_cpd lt'' ∧
            lty_uok UIn lt'' ∧ lty_shrinb true lt'' ∧ lty_nouq lt''
        | _ => False
        end)
    (* A resolved unique borrow with a sized referent: a leaf ([lty_ruleaf]: it keeps what the
       sharing of the borrow needs, [res_upers]), or a compound place whose view gives its
       shared view ([lty_vcl]), exactly shareable (its node keeps the observation of the
       resolution at the denotation of the referent); its
       shared value has the depths and the index of its body. *)
    | @ResUniqLty _ _ 𝔅 lt' _ => u = true ∧ syn_sized 𝔅 ∧ (lty_ruleaf lt' = Some true ∨
        lty_is_cpd lt' ∧ lty_vcl lt' ∧ lty_shrinb false lt')
    | @ShrBlocked _ _ 𝔅 lt' _ =>
        lty_shrinb u lt' ∧ (lty_ofty lt' = false → syn_sized 𝔅 ∧ lty_is_cpd lt')
    | @GStructLty _ _ 𝔄l _ u' lts => (if u' then ltys_tshrin lts else forallb syn_sized 𝔄l) ∧
        (fix go {𝔅l} (lts: hlist lty 𝔅l) : Prop :=
          match lts with
          | +[] => True
          | lt' +:: lts' => lty_shrinb u lt' ∧ go lts'
          end) _ lts
    | @SumLty _ _ 𝔅l _ _ i lt' => syn_sized (𝔅l !!ₗ i) ∧ lty_shrinb u lt'
    (* A box with a sized pointee, or with a slice place of sized elements as its pointee: its
       shared value has the location and the bytes of the refinement
       ([prfn_sval]). *)
    | @OwnPtrLty _ _ 𝔅 _ lt' => (syn_sized 𝔅 ∨ lty_sshape lt' ∧ lty_esized lt') ∧ lty_shrinb u lt'
    (* An unfolded union whose valid fields are sized: its shared value has the
       chunks of the refinement and the shared values of the valid fields ([prfn_sval]). *)
    | UnionLty _ _ lts => foldr and True
        (hcmap (λ 𝔅 ol, match ol with Some lt' => syn_sized 𝔅 ∧ lty_shrinb u lt' | None => True end) lts)
    (* The elements of a slice place are folded (the columns of unfolded elements are shared
       separately). *)
    | SliceLty lt' => lty_ofty lt' = true
    (* The contents of the slice nodes are exactly shareable. *)
    | @AsSliceLty _ _ 𝔅 _ _ ty lt' =>
        syn_sized 𝔅 ∧ lty_fold lt' = slice_ty ty ∧ lty_sshape lt' ∧ lty_shrinb false lt'
    | ArrayLty _ lt' => lty_shrinb false lt'
    | ConcatLty l r _ => lty_fold r = lty_fold l ∧ lty_shrinb false l ∧ lty_shrinb false r
    | _ => False
    end.

  (** A shared-blocked compound referent of a unique borrow in a shared place: sized, and
      shareable inside without unique borrows ([lty_ushrin] and [lty_nouq]: unions allowed), so
      that its refinement is not prophetic ([lty_rfn_ushrin_rsv]). *)
  Definition lty_ucpd {𝔄} (lt: lty 𝔄) : Prop :=
    match lt with
    | @ShrBlocked _ _ 𝔅 lt' _ => lty_ofty lt' = false ∧ syn_sized 𝔅 ∧ lty_is_cpd lt' ∧
        lty_uok UIn lt' ∧ lty_shrinb true lt' ∧ lty_nouq lt'
    | _ => False
    end.

  (** The pointee of a shareable box: sized, or a slice place of sized elements. *)
  Lemma lty_box_shrin_esized {𝔄} (lt: lty 𝔄) :
    syn_sized 𝔄 ∨ lty_sshape lt ∧ lty_esized lt → ∀ 𝔅, 𝔄 = sliceₛ 𝔅 → syn_sized 𝔅.
  Proof. intros [Hz|[_ He]] ? ->; [by apply syn_sized_slice in Hz|exact He]. Qed.

  Lemma lty_box_shrin_ssized {𝔄} (lt: lty 𝔄) :
    syn_sized 𝔄 ∨ lty_sshape lt ∧ lty_esized lt → syn_sized 𝔄 ∨ lty_sshape lt.
  Proof. intros [?|[? _]]; by [left|right]. Qed.

  Fixpoint ltys_shrinb (u: bool) {𝔄l} (lts: hlist lty 𝔄l) : Prop :=
    match lts with +[] => True | lt' +:: lts' => lty_shrinb u lt' ∧ ltys_shrinb u lts' end.

  Lemma ltys_shrin_fix u {𝔄l} (lts: hlist lty 𝔄l) :
    (fix go {𝔅l} (lts: hlist lty 𝔅l) : Prop :=
        match lts with
        | +[] => True
        | lt' +:: lts' => lty_shrinb u lt' ∧ go lts'
        end) _ lts = ltys_shrinb u lts.
  Proof. induction lts; simpl; by rewrite ?IHlts. Qed.

  Lemma lty_shrin_struct u {𝔄l} L u' (lts: hlist lty 𝔄l) :
    lty_shrinb u (GStructLty L u' lts) ↔
      (if u' then ltys_tshrin lts else forallb syn_sized 𝔄l) ∧ ltys_shrinb u lts.
  Proof. cbn [lty_shrinb]. by rewrite ltys_shrin_fix. Qed.

  Lemma ltys_tshrin_inv {𝔄l} (lts: hlist lty 𝔄l) :
    ltys_tshrin lts →
    ∃ 𝔄lb 𝔅 (lb: hlist lty 𝔄lb) (lt: lty (sliceₛ 𝔅)),
      existT 𝔄l lts = existT (𝔄lb ++ [sliceₛ 𝔅]) (lb h++ +[lt]) ∧
      forallb syn_sized 𝔄lb ∧ lty_sshape lt ∧ syn_sized 𝔅.
  Proof.
    induction lts as [|𝔄 𝔄l lt lts IH]; [done|]. destruct lts as [|lt' lts'].
    - intros [Hs Hz]. destruct 𝔄; try done. exists [], _, +[], lt. by split_and!.
    - intros [Hz Ht]. destruct (IH Ht) as (𝔄lb & 𝔅 & lb & lt0 & Heq & Hb & Hs & Hz').
      exists (𝔄 :: 𝔄lb), 𝔅, (lt +:: lb), lt0. split_and!; [|by apply andb_True|done|done].
      by apply (f_equal (λ s, existT (𝔄 :: projT1 s) (lt +:: projT2 s))) in Heq.
  Qed.

  (** A struct with a slice tail is unsized. *)
  Lemma ltys_tshrin_unsized L {𝔄l} (lts: hlist lty 𝔄l) :
    ltys_tshrin lts → ¬ syn_sized (gstructₛ L true 𝔄l).
  Proof.
    intros (𝔄lb & 𝔅 & lb & lt & Heq & _)%ltys_tshrin_inv.
    have E := f_equal (@projT1 _ _) Heq. simpl in E. subst.
    rewrite syn_sized_tstruct. apply syn_sized_slice.
  Qed.

  (** A sized shareable struct has no tail. *)
  Lemma lty_shrin_struct_sized u {𝔄l} L u' (lts: hlist lty 𝔄l) :
    lty_shrinb u (GStructLty L u' lts) → syn_sized (gstructₛ L u' 𝔄l) →
    u' = false ∧ forallb syn_sized 𝔄l ∧ ltys_shrinb u lts.
  Proof.
    rewrite lty_shrin_struct. intros [Ht Hs] Hz. destruct u'; [|done].
    exfalso. by apply (ltys_tshrin_unsized L lts).
  Qed.

  (** An exactly shareable place is shareable. *)
  Lemma lty_shrin_ushrin {𝔄} (lt: lty 𝔄) : lty_shrinb false lt → lty_shrinb true lt.
  Proof.
    induction 𝔄, lt using lty_ind'; simpl; try done; try naive_solver.
    rewrite !ltys_shrin_fix. intros (? & Hs). split; [done|]. clear dependent u.
    match goal with H : HForall _ _ |- _ => induction H; simpl in *; naive_solver end.
    rewrite !foldr_and_hcmap !HForall_hlookup_iff=> Hs j. specialize (Hs j).
    match goal with H : HForall _ _ |- _ => have Hl := HForall_hlookup _ _ j H end.
    cbn beta in *. destruct (_ +!! j) as [lt|]; [|done]. destruct Hs as [? Hs].
    split; [done|]. by apply (Hl lt eq_refl).
  Qed.

  (** The place has unique-blocked leaves (not below a shared reference). *)
  Fixpoint lty_has_ublk {𝔄} (lt: lty 𝔄) : bool :=
    match lt with
    | UniqBlocked _ _ => true
    | ShrBlocked lt' _ | UniqLty lt' _ | OwnPtrLty _ lt' | SumLty _ _ _ lt' | SliceLty lt'
    | ArrayLty _ lt' | AsSliceLty _ _ lt' | AsArrayLty _ _ _ lt' | OpenedLty lt' _ _ _ =>
        lty_has_ublk lt'
    | ConcatLty lt1 lt2 _ | SliceAtLty lt1 _ lt2 => lty_has_ublk lt1 || lty_has_ublk lt2
    | GStructLty _ _ lts | SumAnyLty _ lts => existsb id (hcmap (λ _ lt, lty_has_ublk lt) lts)
    | UnionLty _ _ lts =>
        existsb id (hcmap (λ _ ol, match ol with Some lt => lty_has_ublk lt | None => false end) lts)
    | _ => false
    end.

  (** The place has a unique borrow node outside the bodies of unique borrows and outside the
      elements of slices: the nodes whose interpretation in the uniform element type of a slice
      (the flag [col] of [ltype_own_cogcp], [ltype_obowncb]) may differ from the one outside. *)
  Fixpoint lty_couniq {𝔄} (lt: lty 𝔄) : bool :=
    match lt with
    | UniqLty _ _ => true
    | ShrBlocked lt' _ | OwnPtrLty _ lt' | SumLty _ _ _ lt' | ArrayLty _ lt' | AsSliceLty _ _ lt'
    | AsArrayLty _ _ _ lt' | OpenedLty lt' _ _ _ | SliceAtLty _ _ lt' => lty_couniq lt'
    | ConcatLty lt1 lt2 _ => lty_couniq lt1 || lty_couniq lt2
    | GStructLty _ _ lts | SumAnyLty _ lts => existsb id (hcmap (λ _ lt, lty_couniq lt) lts)
    | UnionLty _ _ lts =>
        existsb id (hcmap (λ _ ol, match ol with Some lt => lty_couniq lt | None => false end) lts)
    | _ => false
    end.

  (** The place types of the elements of a uniform slice place ([SliceLty lt],
      [design_docs/slice-unfold-d8-design.md] §2.1): unblocked, blocked and shared-blocked
      leaves, structs without a tail, boxes, unique borrows, shared references, resolved
      places, enums at any variant of which at most one component has unique-blocked leaves,
      and unions; slice places and structs with a tail only below a box ([b = true]); no
      sums at a variant, moved-out, drop-blocked, maybe-moved or opened nodes. *)
  Fixpoint lty_colok (b: bool) {𝔄} (lt: lty 𝔄) : bool :=
    match lt with
    | OfTy _ | UniqBlocked _ _ | ShrLty _ _ | OfRes _ | ResUniqLty _ _ => true
    | ShrBlocked lt' _ => lty_colok b lt'
    | UniqLty lt' _ => lty_colok false lt'
    | OwnPtrLty _ lt' => lty_colok true lt'
    | GStructLty _ u lts =>
        (b || negb u) && forallb id (hcmap (λ _ lt, lty_colok b lt) lts)
    | UnionLty _ _ lts =>
        forallb id (hcmap (λ _ ol, match ol with Some lt => lty_colok false lt | None => true end) lts)
    | SumAnyLty _ lts =>
        forallb id (hcmap (λ _ lt, lty_colok false lt) lts) &&
          bool_decide
            (length (filter (λ b: bool, b = true) (hcmap (λ _ lt, lty_has_ublk lt) lts)) ≤ 1)
    | SliceLty lt' | ArrayLty _ lt' => b && lty_colok false lt'
    | AsSliceLty _ _ lt' | AsArrayLty _ _ _ lt' => b && lty_colok true lt'
    | ConcatLty lt1 lt2 _ => b && lty_colok true lt1 && lty_colok true lt2
    | _ => false
    end.

  Local Lemma concat_imap_nil {A B} (fs: list (A → list B)) (h: nat → A) :
    (∀ f, f ∈ fs → ∀ a, f a = []) → concat (imap (λ j f, f (h j)) fs) = [].
  Proof.
    induction fs as [|f fs IH] in h |- *; [done|]. intros Hf. simpl.
    rewrite (Hf f) /=; [|by left]. apply (IH (λ j, h (S j))). intros f' ? a. apply Hf. by right.
  Qed.

  (** The place types of the elements of a uniform slice place have no opened nodes. *)
  Lemma lty_colok_no_open b {𝔄} (lt: lty 𝔄) : lty_colok b lt = true → lty_no_open lt.
  Proof.
    rewrite /lty_no_open. revert b.
    induction 𝔄, lt as [𝔄 ty|𝔄 ty κ|𝔄 lt κ IH|𝔄 n lt IH|𝔄l L u lts IH|𝔄 lt κ IH|𝔄l EL tyl i lt IH|
      𝔄 lt κ IH|𝔄 ty|𝔄 lt κ IH|𝔄 ty|𝔄 lte IHe|𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2|𝔄 n ? ty lt IH|
      𝔄l UL tyl lts IH|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|
      𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX] using lty_ind'; intros b Hc p; simpl in Hc |- *; try done.
    - by apply (IH false).
    - by apply (IH true).
    - apply andb_true_iff in Hc as [_ Hc]. apply concat_imap_nil.
      clear p. induction IH as [|𝔅 𝔅l lt lts Hlt _ IHl]; [by intros ? ?%elem_of_nil|].
      simpl in Hc. apply andb_true_iff in Hc as [Hc1 Hc2]. intros f [->| ?]%elem_of_cons a.
      + by apply (Hlt b).
      + by apply IHl.
    - apply andb_true_iff in Hc as [_ Hc]. apply concat_nil_Forall, Forall_fmap,
        Forall_forall=> j _ /=. by apply (IH false).
    - apply andb_true_iff in Hc as [[_ Hc1]%andb_true_iff Hc2]. by rewrite (IH1 true) // (IH2 true).
    - apply andb_true_iff in Hc as [_ Hc]. by apply (IH true).
    - apply concat_imap_nil.
      clear p tyl. induction IH as [|𝔅 𝔅l ol lts Hlt _ IHl]; [by intros ? ?%elem_of_nil|].
      simpl in Hc. apply andb_true_iff in Hc as [Hc1 Hc2]. intros f [->| ?]%elem_of_cons a.
      + destruct ol as [lt|]; [|done]. by apply (Hlt lt eq_refl false).
      + by apply IHl.
    - apply andb_true_iff in Hc as [_ Hc]. by apply (IHa true).
  Qed.

  (** The interpretation of an element of a uniform slice place does not depend on [o]. *)
  Lemma ltype_obownb_colok_o {iv: bool} bk o v b {𝔄} (lt: lty 𝔄) m p r tπ d g tid l :
    lty_colok b lt = true →
    ltype_obownb bk o false v iv lt m p r tπ d g tid l ⊣⊢
      ltype_obownb bk true false v iv lt m p r tπ d g tid l.
  Proof.
    intros Hc. destruct o; [done|].
    by rewrite ltype_obown_split (lty_colok_no_open b lt Hc p) otoks_nil right_id.
  Qed.

  Local Lemma existsb_hcmap_false {F: syn_type → Type} {𝔄l} (f: ∀ 𝔄, F 𝔄 → bool) (xs: hlist F 𝔄l) :
    existsb id (hcmap f xs) = false → HForall (λ 𝔄 x, f 𝔄 x = false) xs.
  Proof.
    induction xs as [|𝔄 𝔄l x xs IH]; [constructor|]. cbn [hcmap existsb id].
    intros [? ?]%orb_false_iff. constructor; [done|by apply IH].
  Qed.

  (** The interpretation outside the element type of a slice ([col = false]) is one inside it
      ([col = true]: a unique borrow node there is a normal node or a plain node); the converse
      holds at the place types without unique borrow nodes outside bodies ([lty_couniq]). *)
  Lemma ltype_obowncb_col {iv: bool} col col' {o bk} c v {𝔄} (lt: lty 𝔄) m p r tπ d g tid l :
    implb col col' = true ∨ lty_couniq lt = false →
    ltype_obowncb col bk o c v iv lt m p r tπ d g tid l ⊢ ltype_obowncb col' bk o c v iv lt m p r tπ d g tid l.
  Proof.
    revert col col' o bk iv c v m p r tπ d g tid l.
    induction 𝔄, lt as [𝔄 ty|𝔄 ty α|𝔄 lt κ IH|𝔄 n lt IH|𝔄l L u lts IH|𝔄 ltc α IHc|𝔄l EL tyl i lt IH|𝔄 lt κ IH|𝔄 ty|𝔄 lt κ IH|𝔄 ty|𝔄 lte IHe|𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2|𝔄 n Hn ty lt IH|𝔄l UL tyl ults IHu|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX]
      using lty_ind'; intros col col' o bk iv c v m p r tπ d g tid l Hc; simpl in Hc |- *; try done.
    - (* UniqLty *)
      destruct Hc as [Hi|Hc]; [|done]. destruct col, col'; try done. iIntros "H". by iLeft.
    - (* OwnPtrLty *)
      destruct r as [|[[l' bs] r']]; [done|]. rewrite /own_bnodeb.
      iIntros "(%tπ' & H)". iExists tπ'. iDestruct "H" as "($ & $ & $ & $ & $ & $ & $ & C)".
      by iApply (IH with "C").
    - (* GStructLty *)
      destruct r as [|rs]; [done|]. rewrite /struct_bnodeb.
      iIntros "(%tπs & %bs & % & A & P)". iExists tπs, bs. iFrame "P". iSplit; [done|].
      iApply (fields_bnode_hmap_lastb_mono with "A").
      have HF : HForall (λ 𝔅 lt, implb col col' = true ∨ lty_couniq lt = false) lts.
      { destruct Hc as [Hi|Hc];
          [eapply HForall_impl; [|exact IH]; intros; by left
          |eapply HForall_impl; [|exact (existsb_hcmap_false _ _ Hc)]; intros ?? Hx; by right]. }
      apply HForall_hlookup_iff=> j.
      have Hj := HForall_hlookup _ _ j IH. have Hcj := HForall_hlookup _ _ j HF. cbv beta in Hj, Hcj |- *.
      intros b p' r' tπ' tid' l'. by apply Hj.
    - (* ShrBlocked *)
      destruct (lty_ofty ltc); [done|]. destruct c.
      + apply bi.sep_mono_r. by apply IHc.
      + apply shrblk_bnode_mono=> *. by apply IHc.
    - (* SumLty *)
      destruct r as [?|s]; [done|]. rewrite /sum_bnodeb. case_match; [|done].
      iIntros "(%b1 & %b2 & %tπ' & % & R & C)". iExists b1, b2, tπ'. iFrame "R".
      iSplit; [done|]. by iApply (IH with "C").
    - (* ArrayLty *)
      destruct r as [|es]; [done|]. rewrite /array_bnode /elems_bnode.
      iIntros "($ & %tπs & % & E)". iExists tπs. iSplit; [done|].
      iApply (big_sepL2_mono with "E"). intros j e tπ' _ _. by apply IH.
    - (* ConcatLty *)
      have [Hc1 Hc2] : (implb col col' = true ∨ lty_couniq lt1 = false) ∧
        (implb col col' = true ∨ lty_couniq lt2 = false).
      { destruct Hc as [?|[??]%orb_false_iff]; [by split; left|by split; right]. }
      destruct r as [|es]; [done|]. rewrite /concat_bnode.
      iIntros "($ & %tπ1 & %tπ2 & % & A & B)". iExists tπ1, tπ2. iSplit; [done|].
      iSplitL "A"; [by iApply (IH1 with "A")|by iApply (IH2 with "B")].
    - (* AsSliceLty *)
      destruct r as [|rs]; [done|]. rewrite /asslice_bnode. iIntros "[A $]". by iApply (IH with "A").
    - (* UnionLty *)
      apply union_cnode_mono; [intros j; rewrite !hmap_hlookup; by destruct (ults +!! j)|].
      intros j f f'. rewrite !hmap_hlookup.
      destruct (ults +!! j) as [lt|] eqn:Ej; [|done]. intros [= <-] [= <-] bk' p' r' tπ' l'.
      apply (HForall_hlookup _ _ j IHu lt Ej).
      destruct Hc as [?|Hc]; [by left|right].
      have := HForall_hlookup _ _ j (existsb_hcmap_false _ _ Hc). cbv beta. by rewrite Ej.
    - (* OpenedLty *)
      destruct c; [rewrite /opened_cbnode|rewrite /opened_bnode; destruct p; try done];
        apply bi.sep_mono_r; by apply IHo.
    - (* AsArrayLty *)
      destruct r as [|es]; [done|]. rewrite /asarray_bnode. iIntros "[$ A]". by iApply (IHa with "A").
    - (* SumAnyLty *)
      sumany_case r j r' IHs IHj.
      have Hcj : implb col col' = true ∨ lty_couniq (ltss +!! j) = false.
      { destruct Hc as [?|Hc]; [by left|right].
        exact (HForall_hlookup _ _ j (existsb_hcmap_false _ _ Hc)). }
      iIntros "(%b1 & %b2 & %tπ' & % & R & % & C)". iExists b1, b2, tπ'. iFrame "R".
      iSplit; [done|]. iSplit; [done|]. by iApply (IHj with "C").
    - (* SliceAtLty *)
      destruct r as [|es]; [done|]. rewrite /sliceat_bnode /elems_bnode.
      iIntros "($ & %tπs & % & E)". iExists tπs. iSplit; [done|].
      iApply (big_sepL2_mono with "E"). intros j e tπ' _ _.
      destruct (decide _); [by apply IHX|done].
  Qed.

  Lemma ltype_obowncb_col_eq {iv: bool} col col' {o bk} c v {𝔄} (lt: lty 𝔄) m p r tπ d g tid l :
    lty_couniq lt = false →
    ltype_obowncb col bk o c v iv lt m p r tπ d g tid l ⊣⊢ ltype_obowncb col' bk o c v iv lt m p r tπ d g tid l.
  Proof. intros Hc. iSplit; iApply ltype_obowncb_col; by right. Qed.

  Lemma ltype_own_cogcp_col {iv: bool} col col' {o} c v {𝔄} (lt: lty 𝔄) m p r d g tid l :
    implb col col' = true ∨ lty_couniq lt = false →
    ltype_own_cogcp col o c v iv lt (Owned m) p r d g tid l ⊢ ltype_own_cogcp col' o c v iv lt (Owned m) p r d g tid l.
  Proof.
    intros Hc. rewrite !ltype_own_bown. iIntros "[%tπ H]". iExists tπ. by iApply ltype_obowncb_col.
  Qed.

  Lemma ltype_own_cogcp_col_eq {iv: bool} col col' {o} c v {𝔄} (lt: lty 𝔄) m p r d g tid l :
    lty_couniq lt = false →
    ltype_own_cogcp col o c v iv lt (Owned m) p r d g tid l ⊣⊢ ltype_own_cogcp col' o c v iv lt (Owned m) p r d g tid l.
  Proof. intros Hc. iSplit; iApply ltype_own_cogcp_col; by right. Qed.

  (** An element type of a uniform slice place ([lty_colok]) at [col = false] and any [o] is
      one at [col = true] and [o = true]. *)
  Lemma ltype_obowncb_colok_in {iv: bool} bk o v b {𝔄} (lt: lty 𝔄) m p r tπ d g tid l :
    lty_colok b lt = true →
    ltype_obownb bk o false v iv lt m p r tπ d g tid l ⊢
      ltype_obowncb true bk true false v iv lt m p r tπ d g tid l.
  Proof.
    intros Hc. rewrite (ltype_obownb_colok_o bk o v b) //. iApply ltype_obowncb_col. by left.
  Qed.

  (** Well-formedness at a position. *)
  Fixpoint lty_wfg (s: wpos) {𝔄} (lt: lty 𝔄) {struct lt} : Prop :=
    (if wp_part s then lty_snode lt else True) ∧
    (if wp_res s then Sized 𝔄 ∨ lty_leafb lt = true else True) ∧
    lty_wknode s lt ∧
    match lt with
    | OfTy _ | UniqBlocked _ _ | OfRes _ | Moved _ | DropBlocked _ _ => True
    (* The contents of a shared-blocked place ([lty_shrin]): sized, not at a fat position, or
       of [lty_ushapeb] (a slice place of sized elements, or a struct with such a tail) at the
       position of the node. *)
    | @ShrBlocked _ _ 𝔅 lt' _ =>
        (lty_shrinb true lt' ∧
          (lty_ofty lt' = false → (syn_sized 𝔅 ∨ lty_ushapeb lt' = true ∧ wp_res s = false ∧
            ∀ ℭ, 𝔅 = sliceₛ ℭ → syn_sized ℭ) ∧ lty_is_cpd lt')) ∧
        lty_wfg (wpos_blk s (if lty_ushapeb lt' then wp_uk s else uk_in (wp_uk s))) lt'
    | UniqLty lt' _ => lty_wfg (wpos_uniq s) lt'
    (* The pointee of a box is at a fat position ([own_node]): it may be unsized. *)
    | OwnPtrLty _ lt' => lty_wfg (wpos_own s) lt'
    (* The fields of a struct are sized but the unsized tail; a struct at the root is sized. *)
    | @GStructLty _ _ 𝔄l L u lts => (fix go {𝔅l} (lts: hlist lty 𝔅l) : Prop :=
        match lts with
        | +[] => True
        | lt' +:: lts' => lty_wfg (wpos_field s u (hnilb lts')) lt' ∧ go lts'
        end) _ lts ∧ Forall Sized (if u then removelast 𝔄l else 𝔄l) ∧
        (wp_root s = true → Sized (gstructₛ L u 𝔄l))
    (* The payloads of enums and the fields of unions are sized. *)
    | @SumLty _ _ 𝔅l _ _ i lt' => Sized (𝔅l !!ₗ i) ∧ lty_wfg (wpos_child s (uk_in (wp_uk s))) lt'
    | UnionLty _ _ lts =>
        foldr and True (hcmap (λ 𝔅 ol, match ol with
        | Some lt' => Sized 𝔅 ∧ lty_wfg (wpos_child s (uk_in (wp_uk s))) lt' | None => True end) lts)
    | ShrLty lt' _ => lty_wfg wpos_shr lt'
    | ResUniqLty lt' _ => lty_wfg (wpos_res s) lt'
    (* The elements of a uniform slice place: sized, of the constructors of [lty_colok]. *)
    | @SliceLty _ _ 𝔄' lt' => Sized 𝔄' ∧ lty_wfg (wpos_child s (uk_in (wp_uk s))) lt' ∧
        lty_colok false lt' = true
    (* The focused element at the position of an element. *)
    | @SliceAtLty _ _ 𝔄' lt' _ lt_x => Sized 𝔄' ∧ lty_wfg (wpos_child s (uk_in (wp_uk s))) lt' ∧
        lty_colok false lt' = true ∧ lty_wfg (wpos_child s (uk_in (wp_uk s))) lt_x
    | @ArrayLty _ _ 𝔄' _ lt' => Sized 𝔄' ∧ lty_wfg (wpos_child s (uk_in (wp_uk s))) lt'
    | @ConcatLty _ _ 𝔄' l r _ => Sized 𝔄' ∧ lty_wfg (wpos_slice s) l ∧ lty_wfg (wpos_slice s) r
    | @AsSliceLty _ _ 𝔄' _ _ _ lt' => Sized 𝔄' ∧ lty_wfg (wpos_slice s) lt'
    (* A nonempty part seen as an array; the array is at a position that is not fat. *)
    | @AsArrayLty _ _ 𝔄' k _ _ _ lt' => 0 < k ∧ Sized 𝔄' ∧
        lty_wfg (wpos_child s (uk_in (wp_uk s))) lt'
    (* An opened node only strictly inside the referent of a unique borrow, not in a view, nor
       in the contents of another opened node ([design_docs/opened-lty-nested-plan.md]). *)
    | OpenedLty lt' _ _ _ => wp_uk s ≠ UNone ∧ wp_view s = false ∧ wp_op s = false ∧
        lty_wfg (wpos_open s) lt'
    (* An enum at any variant: only at owned positions ([lty_wknode]) outside views; its
       components are sized, at the position of a payload, and have no opened nodes. *)
    | SumAnyLty _ lts => wp_view s = false ∧
        foldr and True (hcmap (λ 𝔅 lt, Sized 𝔅 ∧ lty_wfg (wpos_child s (uk_in (wp_uk s))) lt ∧ lty_no_open lt) lts)
    (* A maybe-moved leaf: of a sized type, only at owned positions ([lty_wknode]) outside
       views. *)
    | @MaybeMoved _ _ 𝔄' _ _ => Sized 𝔄' ∧ wp_view s = false
    end.

  (** The well-formedness of a place type (at the root of a place). *)
  Definition lty_wf {𝔄} (lt: lty 𝔄) : Prop := lty_wfg wpos_top lt.

  (** The well-formedness of a place type at a position (of the hole of a context,
      [pctx_pos]). *)
  Definition lty_wf_at (s: wpos) {𝔄} (lt: lty 𝔄) : Prop := lty_wfg s lt.

  (** The position of the hole of [K], below a place at position [s]. *)
  Fixpoint pctx_gpos {𝔅 𝔄} (K: pctx 𝔅 𝔄) (s: wpos) : wpos :=
    match K with
    | PHole => s
    | GPField _ u _ K la => pctx_gpos K (wpos_field s u (hnilb la))
    | GPOwn _ _ K => pctx_gpos K (wpos_own s)
    | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | PElem _ K | PSliceAt _ _ _ K =>
        pctx_gpos K (wpos_child s (uk_in (wp_uk s)))
    | PUniq _ K => pctx_gpos K (wpos_uniq s)
    | PShr _ K => pctx_gpos K wpos_shr
    | PResUniq _ K => pctx_gpos K (wpos_res s)
    | PConcatL K _ _ | PConcatR _ K _ | PAsSlice _ _ K => pctx_gpos K (wpos_slice s)
    | POpened _ _ _ K => pctx_gpos K (wpos_open s)
    | PAsArray _ _ _ K => pctx_gpos K (wpos_child s (uk_in (wp_uk s)))
    end.

  Definition pctx_pos {𝔅 𝔄} (K: pctx 𝔅 𝔄) : wpos := pctx_gpos K wpos_top.

  Lemma pctx_gpos_app {ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) (K2: pctx ℭ 𝔅) s :
    pctx_gpos (pctx_app K1 K2) s = pctx_gpos K2 (pctx_gpos K1 s).
  Proof. induction K1 in K2, s |- *; simpl; by rewrite ?IHK1. Qed.

  (** ** The fields of a struct *)

  Fixpoint ltys_wfg (s: wpos) (u: bool) {𝔅l} (lts: hlist lty 𝔅l) : Prop :=
    match lts with
    | +[] => True
    | lt' +:: lts' => lty_wfg (wpos_field s u (hnilb lts')) lt' ∧
        ltys_wfg s u lts'
    end.

  Lemma ltys_wfg_fix s u {𝔄l} (lts: hlist lty 𝔄l) :
    (fix go {𝔅l} (lts: hlist lty 𝔅l) : Prop :=
        match lts with
        | +[] => True
        | lt' +:: lts' => lty_wfg (wpos_field s u (hnilb lts')) lt' ∧ go lts'
        end) _ lts = ltys_wfg s u lts.
  Proof. induction lts; simpl; by rewrite ?IHlts. Qed.

  Lemma lty_wfg_struct s {𝔄l} L u (lts: hlist lty 𝔄l) :
    lty_wfg s (GStructLty L u lts) ↔
      (if wp_part s then False else True) ∧
      (if wp_res s then Sized (gstructₛ L u 𝔄l) else True) ∧
      lty_uknode (wp_uk s) (GStructLty L u lts) ∧
      Forall Sized (if u then removelast 𝔄l else 𝔄l) ∧ (wp_root s = true → Sized (gstructₛ L u 𝔄l)) ∧
      ltys_wfg s u lts.
  Proof.
    cbn [lty_wfg]. rewrite ltys_wfg_fix. destruct (wp_part s), (wp_res s); naive_solver.
  Qed.


  Lemma ltys_wfg_app s u {𝔄lb 𝔄 𝔄la} (lb: hlist lty 𝔄lb) (lt: lty 𝔄) (la: hlist lty 𝔄la) :
    ltys_wfg s u (lb h++ lt +:: la) ↔
      HForall (λ _ lt, lty_wfg (wpos_field s u false) lt) lb ∧
      lty_wfg (wpos_field s u (hnilb la)) lt ∧ ltys_wfg s u la.
  Proof.
    induction lb as [|𝔅 𝔄lb lt0 lb IH]; simpl.
    - split; [intros [??]; split_and!; [constructor|done..]|naive_solver].
    - rewrite hnilb_app_cons IH. split.
      + intros (? & ? & ? & ?). split_and!; [by constructor|done..].
      + intros (Hf & ? & ?). inversion Hf; simplify_eq/=. naive_solver.
  Qed.

  (** ** Changing the hole *)

  Lemma lty_wfg_plug {𝔅 𝔄} (K: pctx 𝔅 𝔄) s (lt: lty 𝔅) :
    lty_wfg s (pctx_plug K lt) → lty_wfg (pctx_gpos K s) lt.
  Proof.
    induction K in s, lt |- *; cbn [pctx_plug pctx_gpos]; [done|..];
      first [rewrite lty_wfg_struct ltys_wfg_app; intros (_ & _ & _ & _ & _ & _ & ? & _); by apply IHK
            |intros (_ & _ & _ & H); by apply IHK
            |intros (_ & _ & _ & _ & H); by apply IHK
            |intros (_ & _ & _ & _ & H & _); by apply IHK
            |intros (_ & _ & _ & _ & _ & H); by apply IHK
            |intros (_ & _ & _ & _ & _ & _ & H); by apply IHK
            |intros (_ & _ & _ & H); apply foldr_and_hlist_set_at in H; destruct H as [_ H]; by apply IHK].
  Qed.

  (** The fields of a well-formed struct that are not its unsized tail are sized. *)
  Lemma struct_fields_sized (u: bool) {𝔄lb 𝔄la: syn_typel} {𝔄: syn_type} :
    Forall Sized (if u then removelast (𝔄lb ++ 𝔄 :: 𝔄la) else 𝔄lb ++ 𝔄 :: 𝔄la) →
    u = false ∨ 𝔄la ≠ [] → Sized 𝔄.
  Proof.
    intros Hz Hu. destruct u.
    - destruct 𝔄la as [|𝔄' 𝔄la]; [by destruct Hu|].
      rewrite removelast_app // /= Forall_app Forall_cons in Hz. by destruct Hz as (_ & ? & _).
    - rewrite Forall_app Forall_cons in Hz. by destruct Hz as (_ & ? & _).
  Qed.

  Lemma syn_kind_tstruct L 𝔄l 𝔗 : syn_kind (tstructₛ L (𝔄l ++ [𝔗])) = syn_kind 𝔗.
  Proof. by rewrite /= fmap_app /= last_snoc. Qed.

  (** The field step of a well-formed struct: a tail of a trait-object kind is at a position
      where the program has the metadata of the struct, and the invariant of
      [pctx_kind_meta_of_wfg] (below the root, a position without metadata has no node of a
      trait-object kind) passes from the struct to the field. *)
  Lemma struct_field_kind_meta (s: wpos) (L: struct_layout) (u: bool) {𝔄lb 𝔄la: syn_typel} (𝔄: syn_type)
      (la: hlist lty 𝔄la) :
    Forall Sized (if u then removelast (𝔄lb ++ 𝔄 :: 𝔄la) else 𝔄lb ++ 𝔄 :: 𝔄la) →
    (wp_root s = true → Sized (gstructₛ L u (𝔄lb ++ 𝔄 :: 𝔄la))) →
    (wp_meta s = false → wp_root s = false → syn_kind (gstructₛ L u (𝔄lb ++ 𝔄 :: 𝔄la)) ≠ MKVtable) →
    (u && hnilb la && bool_decide (syn_kind 𝔄 = MKVtable) → wp_meta s = true) ∧
    (wp_meta (wpos_field s u (hnilb la)) = false → wp_root (wpos_field s u (hnilb la)) = false →
      syn_kind 𝔄 ≠ MKVtable).
  Proof.
    have Hsz : ∀ ℭ, Sized ℭ → syn_kind ℭ ≠ MKVtable by intros ℭ Hz; rewrite syn_kind_sized.
    intros Hz Hrt Hm. destruct u; [destruct la as [|𝔄' 𝔄la' lt' la']|].
    - have Hrs : wp_root s = true → syn_kind 𝔄 ≠ MKVtable.
      { intros Er. apply Hsz. move: (Hrt Er). by rewrite /Sized syn_sized_tstruct. }
      have Hns : wp_meta s = false → wp_root s = false → syn_kind 𝔄 ≠ MKVtable.
      { intros Em Er. rewrite -(syn_kind_tstruct L 𝔄lb). by apply Hm. }
      cbn [hnilb andb wpos_field wp_meta wp_root]. split.
      + intros Hd%bool_decide_unpack. destruct (wp_meta s) eqn:Em; [done|]. exfalso.
        destruct (wp_root s) eqn:Er; [by apply Hrs|by apply Hns].
      + intros Em _. destruct (wp_root s) eqn:Er; [by apply Hrs|by apply Hns].
    - split; [by intros []|intros _ _]. apply Hsz. apply (struct_fields_sized true Hz). by right.
    - split; [by intros []|intros _ _]. apply Hsz. apply (struct_fields_sized false Hz). by left.
  Qed.

  (** The splits at [EndLength] and the tails of a trait-object kind of a well-formed place are
      at positions where the program has the metadata of the split slice or of the struct
      (below the root, from the invariant of [pctx_kind_meta_of_wfg]). *)
  Lemma pctx_mok_of_wfg {𝔅 𝔄} (K: pctx 𝔅 𝔄) s (lt: lty 𝔅) (c: bool) b :
    lty_wfg s (pctx_plug K lt) → (wp_meta s = false → wp_root s = false → syn_kind 𝔄 ≠ MKVtable) →
    (wp_meta s = true → c = true) → pctx_mokb K c b.
  Proof.
    have Hsz : ∀ ℭ, Sized ℭ → syn_kind ℭ ≠ MKVtable by intros ℭ Hz; rewrite syn_kind_sized.
    induction K in s, c, lt |- *; cbn [pctx_plug pctx_mokb]; intros Hw Hm Hc; [done|..];
      first
      [ rewrite lty_wfg_struct ltys_wfg_app in Hw; destruct Hw as (_ & _ & _ & Hz & Hrt & _ & H & _);
        destruct (struct_field_kind_meta s L u _ la Hz Hrt Hm) as [Hd Hm'];
        split; [intros ?; by apply Hc, Hd|];
        apply (IHK _ _ _ H Hm'); cbn; destruct u, (hnilb _), (wp_meta s), c; naive_solver
      | destruct Hw as (_ & _ & (_ & He & Hx) & _ & H & _); split; [try (intros [_ ?]%andb_prop); naive_solver|];
        split; [done|]; apply (IHK _ _ _ H); [done|simpl; naive_solver]
      | destruct Hw as (_ & _ & (_ & He & Hx) & _ & _ & H); split; [try (intros [_ ?]%andb_prop); naive_solver|];
        split; [done|]; apply (IHK _ _ _ H); [done|simpl; naive_solver]
      | destruct Hw as (_ & _ & _ & H); apply foldr_and_hlist_set_at in H; destruct H as [Hz H];
        apply (IHK _ _ _ H); [intros _ _; by apply Hsz|simpl; naive_solver]
      | destruct Hw as (_ & _ & _ & H); apply (IHK _ _ _ H); [by cbn|simpl; naive_solver]
      | destruct Hw as (_ & _ & _ & Hz & H); apply (IHK _ _ _ H);
        [first [done|intros _ _; by apply Hsz]|simpl; naive_solver]
      | destruct Hw as (_ & _ & _ & _ & _ & H); apply (IHK _ _ _ H); [done|simpl; naive_solver]
      | destruct Hw as (_ & _ & _ & _ & _ & _ & H); apply (IHK _ _ _ H); [exact Hm|simpl; naive_solver]
      | destruct Hw as (_ & _ & (_ & He & Hx & Hmt) & Hz & _ & _ & H); split; [by apply Hc|];
        split; [done|]; split; [done|];
        apply (IHK _ _ _ H); [first [done|intros _ _; by apply Hsz]|simpl; naive_solver] ].
  Qed.

  Lemma pctx_mok_of_wf {𝔅 𝔄} (K: pctx 𝔅 𝔄) (lt: lty 𝔅) c :
    lty_wf (pctx_plug K lt) → pctx_mok K c.
  Proof. intros Hw. by apply (pctx_mok_of_wfg K wpos_top lt). Qed.

  (** Where the program has no metadata, a well-formed place has no split at [EndLength] and
      no tail of a trait-object kind down to the next pointer step (below the root, from the
      invariant of [pctx_kind_meta_of_wfg]). *)
  Lemma pctx_nend_of_wfg {𝔅 𝔄} (K: pctx 𝔅 𝔄) s (lt: lty 𝔅) :
    lty_wfg s (pctx_plug K lt) → (wp_meta s = false → wp_root s = false → syn_kind 𝔄 ≠ MKVtable) →
    wp_meta s = false → pctx_nend K.
  Proof.
    have Hsz : ∀ ℭ, Sized ℭ → syn_kind ℭ ≠ MKVtable by intros ℭ Hz; rewrite syn_kind_sized.
    induction K in s, lt |- *; cbn [pctx_plug pctx_nend]; intros Hw Hk Hm; try done;
      first
      [ rewrite lty_wfg_struct ltys_wfg_app in Hw; destruct Hw as (_ & _ & _ & Hz & Hrt & _ & H & _);
        destruct (struct_field_kind_meta s L u _ la Hz Hrt Hk) as [Hd Hk'];
        split; [intros ?; by rewrite Hd in Hm|];
        apply (IHK _ _ H Hk'); by rewrite /= Hm andb_false_r
      | destruct Hw as (_ & _ & (_ & He & _) & _ & H & _); split;
        [destruct (px_end px); [by rewrite He in Hm|done]|by apply (IHK _ _ H)]
      | destruct Hw as (_ & _ & (_ & He & _) & _ & _ & H); split;
        [destruct (px_end px); [by rewrite He in Hm|done]|by apply (IHK _ _ H)]
      | destruct Hw as (_ & _ & _ & H); apply foldr_and_hlist_set_at in H; destruct H as [Hz H];
        apply (IHK _ _ H); [intros _ _; by apply Hsz|done]
      | destruct Hw as (_ & _ & _ & H); by apply (IHK _ _ H)
      | destruct Hw as (_ & _ & _ & Hz & H); apply (IHK _ _ H); [first [done|intros _ _; by apply Hsz]|done]
      | destruct Hw as (_ & _ & _ & _ & _ & H); by apply (IHK _ _ H)
      | destruct Hw as (_ & _ & _ & _ & _ & _ & H); by apply (IHK _ _ H)
      | destruct Hw as (_ & _ & (_ & _ & _ & Hmt) & _); by rewrite Hmt in Hm ].
  Qed.

  (** The paths of the splits of a well-formed place are closed. *)
  Lemma pctx_pclosed_of_wfg {𝔅 𝔄} (K: pctx 𝔅 𝔄) s (lt: lty 𝔅) :
    lty_wfg s (pctx_plug K lt) → pctx_pclosed K.
  Proof.
    induction K in s, lt |- *; cbn [pctx_plug pctx_pclosed]; intros Hw; try done;
      first
      [ rewrite lty_wfg_struct ltys_wfg_app in Hw; destruct Hw as (_ & _ & _ & _ & _ & _ & H & _);
        by apply (IHK _ _ H)
      | destruct Hw as (_ & _ & (_ & _ & Hc) & _ & H & _); split; [done|by apply (IHK _ _ H)]
      | destruct Hw as (_ & _ & (_ & _ & Hc) & _ & _ & H); split; [done|by apply (IHK _ _ H)]
      | destruct Hw as (_ & _ & _ & H); apply foldr_and_hlist_set_at in H; destruct H as [_ H]; by apply (IHK _ _ H)
      | destruct Hw as (_ & _ & _ & H); by apply (IHK _ _ H)
      | destruct Hw as (_ & _ & _ & _ & H); by apply (IHK _ _ H)
      | destruct Hw as (_ & _ & _ & _ & _ & H); by apply (IHK _ _ H)
      | destruct Hw as (_ & _ & _ & _ & _ & _ & H); by apply (IHK _ _ H)
      | destruct Hw as (_ & _ & (_ & _ & Hc & _) & _ & _ & _ & H); split; [done|by apply (IHK _ _ H)] ].
  Qed.

  Lemma pctx_pclosed_of_wf {𝔅 𝔄} (K: pctx 𝔅 𝔄) (lt: lty 𝔅) :
    lty_wf (pctx_plug K lt) → pctx_pclosed K.
  Proof. apply pctx_pclosed_of_wfg. Qed.

  (** The hole is changed for one of the same folded type, well-formed at its position. *)
  Lemma lty_wfg_plug_change {𝔅 𝔄} (K: pctx 𝔅 𝔄) s (lt lt': lty 𝔅) :
    lty_fold lt' = lty_fold lt →
    lty_wfg s (pctx_plug K lt) → lty_wfg (pctx_gpos K s) lt' → lty_wfg s (pctx_plug K lt').
  Proof.
    intros Hf. induction K in s, lt, lt', Hf |- *; cbn [pctx_plug pctx_gpos]; [done|..].
    - rewrite !lty_wfg_struct !ltys_wfg_app.
      intros (? & ? & Hu & ? & ? & Hb & ? & ?) ?. split_and!; [done|done| |done|done|done|by eapply IHK|done].
      try unfold lty_wknode in *; destruct (wp_uk s); simpl in *; try done; destruct u; try done; by rewrite hnilb_app_cons.
    - intros (? & ? & ? & ?) ?. split_and!; [done..|by eapply IHK].
    - intros (? & ? & ? & ? & ?) ?. split_and!; [done..|by eapply IHK].
    - intros (? & ? & ? & ?) ?. split_and!; [done..|by eapply IHK].
    - intros (? & ? & ? & ?) ?. split_and!; [done..|by eapply IHK].
    - intros (? & ? & ? & ?) ?. split_and!; [done..|by eapply IHK].
    - have Hf' := lty_fold_plug_eq' K lt' lt Hf.
      intros (? & ? & Hu & ? & ? & ?) ?. split_and!; [done|done| |done|by eapply IHK|done].
      try unfold lty_wknode in *; destruct (wp_uk s); simpl in *; try done; by rewrite Hf'.
    - have Hf' := lty_fold_plug_eq' K lt' lt Hf.
      intros (? & ? & Hu & ? & ? & ?) ?. split_and!; [done|done| |done|done|by eapply IHK].
      try unfold lty_wknode in *; destruct (wp_uk s); simpl in *; try done; by rewrite Hf'.
    - intros (? & ? & ? & ? & ?) ?. split_and!; [done..|by eapply IHK].
    - have Hf' := lty_fold_plug_eq' K lt' lt Hf.
      intros (? & ? & Hu & ? & ?) ?. split_and!; [done|done| |done|by eapply IHK].
      try unfold lty_wknode in *; destruct (wp_uk s); simpl in *; try done; by rewrite Hf'.
    - intros (? & ? & ? & H) ?. split_and!; [done..|].
      eapply foldr_and_hlist_set; [|exact H]. intros [? ?]. split; [done|by eapply IHK].
    - intros (? & ? & ? & ? & ? & ? & ?) ?. split_and!; [done..|by eapply IHK].
    - have Hf' := lty_fold_plug_eq' K lt' lt Hf.
      intros (? & ? & Hu & ? & ? & ?) ?. split_and!; [done|done| |done|done|by eapply IHK].
      try unfold lty_wknode in *; destruct (wp_uk s); simpl in *; try done; by rewrite Hf'.
    - have Hf' := lty_fold_plug_eq' K lt' lt Hf.
      intros (? & ? & Hu & ? & ? & ? & ?) ?. split_and!; [done|done| |done|done|done|by eapply IHK].
      try unfold lty_wknode in *; destruct (wp_uk s); simpl in *; try done; rewrite ?Hf'; naive_solver.
  Qed.

  Lemma lty_wf_plug_change {𝔅 𝔄} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅) :
    lty_wf (pctx_plug K lt) → lty_wf_at (pctx_pos K) lt' → lty_fold lt' = lty_fold lt →
    lty_wf (pctx_plug K lt').
  Proof. intros ???. by eapply lty_wfg_plug_change. Qed.

  Lemma lty_wf_plug {𝔅 𝔄} (K: pctx 𝔅 𝔄) (lt: lty 𝔅) :
    lty_wf (pctx_plug K lt) → lty_wf_at (pctx_pos K) lt.
  Proof. apply lty_wfg_plug. Qed.

  (** Leaves (interpreted as leaves, [lty_ileafb]) are well-formed at any position at which a
      leaf of their type is. *)
  (** The elements of a slice place of folded elements. *)
  Lemma lty_wfg_slice_elem_ofty s {𝔄} (ty: type 𝔄) :
    lty_wfg (wpos_child s (uk_in (wp_uk s))) (OfTy ty).
  Proof. split_and!; try done. by destruct (wp_uk s). Qed.

  Lemma lty_wfg_leaf {𝔄} s (lt lt': lty 𝔄) :
    lty_leafb lt = true → lty_ileafb lt' = true → lty_wfg s lt → lty_wfg s lt'.
  Proof.
    intros Hl Hi H. destruct lt'; try done;
      [| |simpl in Hi; destruct (lty_ofty_case lt') as [[ty ->]|Hn]; [|by rewrite Hn in Hi]];
      destruct lt; try done; destruct H as (H1 & H2 & H3 & _);
      (split_and!; try done; try by destruct (wp_uk s)).
    all: split_and!; try done; by destruct (wp_uk s).
  Qed.

  (** ** Consequences *)

  (** The nodes below the unique borrows are foldable for their lenders ([lty_uok]), and in
      the contents of an opened node byte-observable ([lty_uniq_bor_ok]). *)
  Lemma lty_wfg_gok {𝔄} (lt: lty 𝔄) s :
    wp_view s = false → lty_wfg s lt → lty_gok (wp_op s) (wp_uk s) lt.
  Proof.
    revert s.
    induction 𝔄, lt as [| |𝔄 lt κ IH|𝔄 n lt IH|𝔄l L u lts IH|𝔄 ltc α IHc|𝔄l EL tyl i lt IH|𝔄 lt κ IH|
      |𝔄 lt κ IH| |𝔄 lte IHe|𝔄 n lt IH|𝔄 l r px IHl IHr|𝔄 n ? ty lt IH|𝔄l UL tyl lts IH|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX]
      using lty_ind'; intros s Hv (_ & _ & Hu & H); apply lty_wknode_gknode in Hu;
      rewrite /lty_gok; revert Hu; rewrite /lty_gknode;
      destruct (wp_op s) eqn:Ho; intros Hu; (split; [exact Hu|]); try done.
    (* UniqLty *)
    1,2: apply IH in H; [|done]; by rewrite /lty_gok /= Hv in H.
    (* OwnPtrLty *)
    1,2: apply IH in H; [|done]; by rewrite /lty_gok /= Ho in H.
    (* GStructLty *)
    1,2: destruct H as [H _]; rewrite ltys_wfg_fix in H; first [rewrite ltys_uok_fix|rewrite ltys_bok_fix]; clear Hu; revert H;
      induction IH as [|𝔄 𝔄l lt lts Hlt _ IHl]; [done|]; intros [H1 H2];
      (split; [|by apply IHl]);
      apply Hlt in H1; [|done]; by rewrite /lty_gok /= Ho in H1.
    (* ShrBlocked *)
    1,2: destruct H as [_ H]; apply IHc in H; [|done]; by rewrite /lty_gok /= Ho in H.
    (* SumLty *)
    1,2: destruct H as [_ H]; apply IH in H; [|done]; by rewrite /lty_gok /= Ho in H.
    (* SliceLty *)
    1,2: destruct H as (_ & H & _); apply IHe in H; [|done]; by rewrite /lty_gok /= Ho in H.
    (* ArrayLty *)
    1,2: destruct H as [_ H]; apply IH in H; [|done]; by rewrite /lty_gok /= Ho in H.
    (* ConcatLty *)
    1,2: destruct H as (_ & Hl & Hr); apply IHl in Hl; [|done]; apply IHr in Hr; [|done];
      rewrite /lty_gok /= Ho in Hl Hr; by split.
    (* AsSliceLty *)
    1,2: destruct H as [_ H]; apply IH in H; [|done]; by rewrite /lty_gok /= Ho in H.
    (* UnionLty *)
    1,2: revert H; rewrite !foldr_and_hcmap !HForall_hlookup_iff; intros H j;
      have Hl := HForall_hlookup _ _ j IH; specialize (H j); cbn beta in H |- *;
      destruct (lts +!! j) as [lt|]; [|done]; destruct H as [_ H];
      apply (Hl lt eq_refl) in H; [|done]; by rewrite /lty_gok /= Ho in H.
    (* OpenedLty *)
    1,2: destruct H as (_ & _ & _ & H); apply IHo in H; [|done]; by rewrite /lty_gok /= in H.
    (* AsArrayLty *)
    1,2: destruct H as (_ & _ & H); apply IHa in H; [|done]; by rewrite /lty_gok /= Ho in H.
    (* SumAnyLty *)
    1,2: destruct H as [_ H]; revert H; rewrite !foldr_and_hcmap !HForall_hlookup_iff; intros H j;
      destruct (H j) as (_ & H1 & _); apply (HForall_hlookup _ _ j IHs) in H1; [|done];
      by rewrite /lty_gok /= Ho in H1.
    (* SliceAtLty *)
    1,2: destruct H as (_ & HS & _ & HX); apply IHS in HS; [|done]; apply IHX in HX; [|done];
      rewrite /lty_gok /= Ho in HS HX; by split.
  Qed.

  Lemma lty_wfg_uok {𝔄} (lt: lty 𝔄) s :
    wp_view s = false → wp_op s = false → lty_wfg s lt → lty_uok (wp_uk s) lt.
  Proof. intros Hv Ho H. have := lty_wfg_gok lt s Hv H. by rewrite /lty_gok Ho. Qed.

  (** The slice place types at the parts of slice places. *)
  Lemma lty_wfg_sshape {𝔄} (lt: lty 𝔄) s :
    wp_view s = false → wp_part s = true → lty_wfg s lt → lty_sshape lt.
  Proof.
    revert s. induction 𝔄, lt as [| | | | | | | | | | | | |𝔄 l r px IHl IHr| |𝔄l UL tyl lts IH|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX] using lty_ind';
      intros s Hv Hp (Hn & _ & _ & Hc); rewrite Hp in Hn; try done.
    - destruct Hc as (_ & Hl & Hr).
      split; [eapply IHl|eapply IHr]; try exact Hl; try exact Hr; by rewrite /= ?Hv.
    - by destruct Hc as (? & _).
  Qed.

  Lemma lty_wfg_pshape {𝔄} (lt: lty 𝔄) s :
    wp_view s = false → wp_part s = true → lty_wfg s lt → lty_pshape lt.
  Proof. intros ???. apply lty_sshape_pshape. by eapply lty_wfg_sshape. Qed.

  (** The refinements have the metadata of the values ([lty_pmok]). *)
  Lemma lty_wfg_pmok {𝔄} (lt: lty 𝔄) s : wp_view s = false → lty_wfg s lt → lty_pmok lt.
  Proof.
    revert s. induction 𝔄, lt as [| | | |𝔄l L u lts IH|𝔄 ltc α IHc| | | | | | | |𝔄 l r px IHl IHr| |𝔄l UL tyl lts IH|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX]
      using lty_ind'; intros s Hv; try done;
      try (match goal with |- lty_wfg _ (ShrBlocked _ _) → _ =>
        intros (_ & _ & _ & _ & H); simpl; eapply IHc; [|exact H]; done end).
    - rewrite lty_wfg_struct lty_pmok_struct. intros (_ & _ & _ & _ & _ & H). destruct u; [|done].
      clear -IH H Hv. induction IH as [|𝔄 𝔄l lt lts Hlt _ IHl]; [done|].
      destruct H as [H1 H2]. destruct lts; [|simpl; by apply IHl].
      exact (Hlt (wpos_field _ _ _) Hv H1).
    - intros (_ & _ & _ & _ & Hl & Hr). simpl.
      split; apply lty_sshape_pshape; (eapply lty_wfg_sshape; [| |done]); by rewrite /= ?Hv.

    - intros (_ & _ & _ & _ & _ & _ & H). simpl. eapply IHo; [|exact H]. done.
  Qed.

  Lemma ltys_wfg_tpmok s u {𝔄l} (la: hlist lty 𝔄l) :
    wp_view s = false → ltys_wfg s u la → ltys_tpmok u la.
  Proof.
    intros Hv. rewrite /ltys_tpmok. destruct u; [|done].
    induction la as [|𝔄 𝔄l lt la IH]; [done|]. intros [H1 H2]. destruct la; [|simpl; by apply IH].
    exact (lty_wfg_pmok _ (wpos_field _ _ _) Hv H1).
  Qed.
End lty_wf.

(** The well-formedness facts of the folded elements of a slice place at its position. *)
Ltac slice_ofty_wf :=
  first [done | by apply lty_wfg_slice_elem_ofty
        | lazymatch goal with |- context [wp_uk ?s] => by destruct (wp_uk s) end].

Notation lty_shrin := (lty_shrinb false).
Notation lty_ushrin := (lty_shrinb true).
Notation ltys_shrin := (ltys_shrinb false).

(** * Structural conditions on contexts

  The conditions of the rules on their contexts ([typing/lpath.v]): the hole is below no
  shared reference and no resolved unique borrow ([PctxNoShr]), or below no pointer but owned
  pointers ([PctxOwnedPath]). They are booleans, computed for concrete contexts. The conditions
  on the siblings and the hole ([PctxSwf], [pctx_uok]) follow from [lty_wf]. *)

Section pctx_struct.
  Context `{!typeG Σ}.

  (** The hole is not a whole part of a slice place, or the whole slice place of an array
      (the slice steps of [pctx_swf]; for a sized hole, always, [pctx_hnsl_sized]). *)
  Fixpoint pctx_hnsl {𝔅 𝔄} (K: pctx 𝔅 𝔄) : Prop :=
    match K with
    | PHole | PShr _ _ => True
    | GPField _ _ _ K _ | GPOwn _ _ K | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | PElem _ K | PUniq _ K
    | PResUniq _ K | POpened _ _ _ K => pctx_hnsl K
    | PConcatL K _ _ | PConcatR _ K _ | PAsSlice _ _ K => pctx_sstep K ∧ pctx_hnsl K
    | PAsArray _ _ _ K | PSliceAt _ _ _ K => pctx_hnsl K
    end.

  Local Lemma sstep_of_sized_gen {𝔅 ℭ} (K: pctx 𝔅 ℭ) :
    syn_sized 𝔅 →
    match ℭ return pctx 𝔅 ℭ → Prop with sliceₛ _ => λ K, pctx_sstep K | _ => λ _, True end K.
  Proof.
    induction K; simpl; try done.
    - destruct 𝔅; try done. intros H. exfalso. by eapply syn_sized_slice.
    - intros H. specialize (IHK H). destruct 𝔄; simpl in *; done.
  Qed.
  Lemma pctx_sstep_sized {𝔅 𝔄} `{!Sized 𝔅} (K: pctx 𝔅 (sliceₛ 𝔄)) : pctx_sstep K.
  Proof. by apply (sstep_of_sized_gen K). Qed.

  Lemma pctx_hnsl_sized {𝔅 𝔄} `{!Sized 𝔅} (K: pctx 𝔅 𝔄) : pctx_hnsl K.
  Proof.
    induction K; simpl; try done; try (by apply IHK); (split; [by apply pctx_sstep_sized|by apply IHK]).
  Qed.

  (** Not a slice type. *)
  Definition syn_nslice (𝔄: syn_type) : bool := if 𝔄 is sliceₛ _ then false else true.

  Local Lemma sstep_of_nslice_gen {𝔅 ℭ} (K: pctx 𝔅 ℭ) :
    syn_nslice 𝔅 →
    match ℭ return pctx 𝔅 ℭ → Prop with sliceₛ _ => λ K, pctx_sstep K | _ => λ _, True end K.
  Proof.
    induction K; simpl; try done; [by destruct 𝔅|].
    intros H. specialize (IHK H). destruct 𝔄; simpl in *; done.
  Qed.

  Lemma pctx_hnsl_nslice {𝔅 𝔄} (K: pctx 𝔅 𝔄) : syn_nslice 𝔅 → pctx_hnsl K.
  Proof.
    intros Hn. induction K; simpl; try (by apply IHK); try done;
      (split; [by apply (sstep_of_nslice_gen K)|by apply IHK]).
  Qed.

  (** ** Consequences of [lty_wf] *)

  (** The position of the hole below the unique borrows. *)
  Lemma pctx_gpos_uk {𝔅 𝔄} (K: pctx 𝔅 𝔄) s :
    pctx_no_shr K → wp_view s = false →
    wp_view (pctx_gpos K s) = false ∧ wp_uk (pctx_gpos K s) = pctx_gukpos K (wp_uk s) ∧
    wp_op (pctx_gpos K s) = pctx_gopen K (wp_op s).
  Proof.
    intros HK Hv. split_and!.
    - clear -HK Hv. induction K in s, HK, Hv |- *; simpl in *; try done; by apply IHK.
    - induction K in s, HK, Hv |- *; simpl in *; try done; rewrite IHK //= ?Hv //.
    - induction K in s, HK, Hv |- *; simpl in *; try done; rewrite IHK //= ?Hv //.
  Qed.


  (** The hole of a conversion below the unique borrows is foldable at its position (or, in
      the contents of an opened node, byte-observable there: [lty_hok]). *)
  Lemma lty_hok_hole_of_wf {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxNoShr K} (lt': lty 𝔅) :
    lty_wf_at (pctx_pos K) lt' → lty_hok K lt'.
  Proof.
    intros H. destruct (pctx_gpos_uk K wpos_top) as (Hv & Hk & Ho); [done|done|].
    rewrite /lty_hok /pctx_ukpos /pctx_uopen -Hk -Ho. by apply lty_wfg_gok.
  Qed.

  (** A leaf is foldable where a leaf of its type is. *)
  Lemma lty_uok_leaf {𝔄} k (lt lt': lty 𝔄) :
    lty_leafb lt = true → lty_ileafb lt' = true → lty_uok k lt → lty_uok k lt'.
  Proof.
    intros Hl Hi Huok.
    have Hu' : lty_uknode k lt' by destruct lt, lt'; try done; destruct Huok as [Hu _]; by destruct k.
    destruct lt'; try done; split; try done.
    match goal with H: lty_ileafb (ShrBlocked ?lt _) = true |- _ =>
      destruct (lty_ofty_case lt) as [[? ->]|Hn]; [|by rewrite /= Hn in H] end.
    split; [by destruct k|done].
  Qed.
  Lemma lty_gok_leaf {𝔄} b k (lt lt': lty 𝔄) :
    lty_leafb lt = true → lty_ileafb lt' = true → lty_gok b k lt → lty_gok b k lt'.
  Proof.
    destruct b; [|apply lty_uok_leaf].
    intros Hl Hi Huok.
    have Hu' : lty_bknode k lt' by destruct lt, lt'; try done; destruct Huok as [Hu _]; by destruct k.
    destruct lt'; try done; split; try done.
    match goal with H: lty_ileafb (ShrBlocked ?lt _) = true |- _ =>
      destruct (lty_ofty_case lt) as [[? ->]|Hn]; [|by rewrite /= Hn in H] end.
    split; [by destruct k|done].
  Qed.

  (** The same at the hole of a well-formed place. *)
  Lemma lty_hok_hole_leaf {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxNoShr K} (lt lt': lty 𝔅) :
    lty_leafb lt = true → lty_ileafb lt' = true → lty_wf (pctx_plug K lt) →
    lty_hok K lt'.
  Proof.
    intros ?? H. have Hg := lty_hok_hole_of_wf K lt (lty_wf_plug K lt H).
    rewrite /lty_hok in Hg |- *. by apply (lty_gok_leaf _ _ lt lt'), Hg.
  Qed.

  (** The referents of the unique borrows of the path are foldable ([pctx_uok]). *)
  Lemma pctx_uok_of_wfg {𝔅 𝔄} (K: pctx 𝔅 𝔄) s (lt: lty 𝔅) :
    wp_view s = false → lty_wfg s (pctx_plug K lt) → pctx_uok K lt.
  Proof.
    induction K in s, lt |- *; cbn [pctx_plug pctx_uok]; intros Hv; try (intros; exact I).
    - rewrite lty_wfg_struct ltys_wfg_app. intros (_ & _ & _ & _ & _ & _ & H & _). (eapply IHK; [|exact H]; done).
    - intros (_ & _ & _ & H). (eapply IHK; [|exact H]; done).
    - intros (_ & _ & _ & _ & H). (eapply IHK; [|exact H]; done).
    - intros (_ & _ & _ & H). split; [|(eapply IHK; [|exact H]; done)]. apply lty_wfg_uok in H; [|done|done].
      by rewrite /= Hv in H.
    - intros (_ & _ & _ & H). (eapply IHK; [|exact H]; done).
    - intros (_ & _ & _ & _ & H & _). (eapply IHK; [|exact H]; done).
    - intros (_ & _ & _ & _ & _ & H). (eapply IHK; [|exact H]; done).
    - intros (_ & _ & _ & _ & H). (eapply IHK; [|exact H]; done).
    - intros (_ & _ & _ & _ & H). (eapply IHK; [|exact H]; done).
    - intros (_ & _ & _ & H). apply foldr_and_hlist_set_at in H. destruct H as [_ H]. (eapply IHK; [|exact H]; done).
    - intros (_ & _ & _ & _ & _ & _ & H). (eapply IHK; [|exact H]; done).
    - intros (_ & _ & _ & _ & _ & H). (eapply IHK; [|exact H]; done).
    - intros (_ & _ & _ & _ & _ & _ & H). (eapply IHK; [|exact H]; done).
  Qed.

  Lemma pctx_uok_of_wf {𝔅 𝔄} (K: pctx 𝔅 𝔄) (lt: lty 𝔅) :
    lty_wf (pctx_plug K lt) → pctx_uok K lt.
  Proof. by apply pctx_uok_of_wfg. Qed.
End pctx_struct.

Section lty_wf_change.
  Context `{!typeG Σ}.

  Lemma lty_wf_plug_leaf {𝔅 𝔄} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅) :
    lty_leafb lt = true → lty_ileafb lt' = true → lty_fold lt' = lty_fold lt →
    lty_wf (pctx_plug K lt) → lty_wf (pctx_plug K lt').
  Proof.
    intros ??? H. eapply lty_wf_plug_change; [exact H| |done].
    eapply lty_wfg_leaf; [..|by apply lty_wf_plug]; done.
  Qed.

  Lemma pctx_gpos_owned {𝔅 𝔄} (K: pctx 𝔅 𝔄) s :
    pctx_owned K → wp_uk s = UNone → wp_res s = false →
    wp_uk (pctx_gpos K s) = UNone ∧ wp_res (pctx_gpos K s) = false.
  Proof. induction K in s |- *; simpl; try done; intros ? Hk ?; apply IHK; rewrite /= ?Hk //. Qed.

  Lemma pctx_gpos_root {𝔅 𝔄} (K: pctx 𝔅 𝔄) s :
    wp_root s = false → wp_root (pctx_gpos K s) = false.
  Proof. induction K in s |- *; simpl; try done; intros Hr; apply IHK; by rewrite /= ?Hr. Qed.

End lty_wf_change.

Global Existing Instance pctx_owned_noshr.

(** * The internal conditions, from [lty_wf] *)

Section pctx_wf.
  Context `{!typeG Σ}.

  Lemma lty_wfg_node s {𝔄} (lt: lty 𝔄) :
    lty_wfg s lt → (if wp_part s then lty_snode lt else True) ∧
      (if wp_res s then Sized 𝔄 ∨ lty_leafb lt = true else True) ∧ lty_wknode s lt.
  Proof. destruct lt; by intros (?&?&?&_). Qed.

  (** The referent of a resolved unique borrow is evaluated from its address: it is sized
      or a leaf. *)
  Lemma pctx_mok_res_of_wfg {𝔅 ℭ} s κ (K2: pctx ℭ 𝔅) (lt: lty ℭ) :
    lty_wfg s (ResUniqLty (pctx_plug K2 lt) κ) → pctx_mok K2 false.
  Proof.
    intros (_ & _ & _ & H).
    have [_ [Hres _]] := lty_wfg_node _ _ H. cbn [wpos_res wp_res] in Hres.
    destruct Hres as [Hs|Hl]; [|by destruct K2].
    apply (pctx_mok_sized K2 true); [exact Hs|].
    by apply (pctx_mok_of_wfg K2 (wpos_res s) lt true).
  Qed.

  (** The well-formedness of the slice steps and of the struct tails of the path ([PctxSwf]),
      below no shared reference, for a hole that is not a whole part of a slice place
      ([pctx_hnsl]: e.g. a sized one, [pctx_hnsl_sized]). *)
  Lemma pctx_swf_of_wfg {𝔅 𝔄} (K: pctx 𝔅 𝔄) s (lt: lty 𝔅) :
    lty_wfg s (pctx_plug K lt) → wp_view s = false → pctx_no_shr K → pctx_hnsl K →
    PctxSwf K.
  Proof.
    rewrite /PctxSwf.
    induction K in s, lt |- *; cbn [pctx_no_shr pctx_hnsl pctx_plug pctx_swf pctx_tpmok]; try done.
    - rewrite lty_wfg_struct ltys_wfg_app. intros (_ & _ & _ & _ & _ & _ & H & Ha) Hv HS Hh.
      destruct (IHK _ _ H Hv HS Hh). split_and!; [done|exact (ltys_wfg_tpmok s u la Hv Ha)|done].
    - intros (_ & _ & _ & H) Hv HS Hh. exact (IHK _ _ H Hv HS Hh).
    - intros (_ & _ & _ & _ & H) Hv HS Hh. exact (IHK _ _ H Hv HS Hh).
    - intros (_ & _ & _ & H) Hv HS Hh. exact (IHK _ _ H Hv HS Hh).
    - intros (_ & _ & _ & _ & H & Hr) Hv HS [Hst Hh].
      destruct (IHK _ _ H Hv HS Hh). split_and!; [done| |done|done].
      eapply lty_wfg_pshape; [| |exact Hr]; by rewrite /= ?Hv.
    - intros (_ & _ & _ & _ & Hl & H) Hv HS [Hst Hh].
      destruct (IHK _ _ H Hv HS Hh). split_and!; [|done|done|done].
      eapply lty_wfg_pshape; [| |exact Hl]; by rewrite /= ?Hv.
    - intros (_ & _ & _ & _ & H) Hv HS Hh. exact (IHK _ _ H Hv HS Hh).
    - intros (_ & _ & _ & _ & H) Hv HS [Hst Hh].
      destruct (IHK _ _ H Hv HS Hh). split_and!; done.
    - intros (_ & _ & _ & H) Hv HS Hh. apply foldr_and_hlist_set_at in H. destruct H as [Hz H].
      destruct (IHK _ _ H Hv HS Hh). split_and!; [done| |done].
      apply (pctx_nend_of_wfg K _ lt H); [intros _ _; by rewrite syn_kind_sized|done].
    - intros (_ & _ & _ & _ & _ & _ & H) Hv HS Hh. exact (IHK _ _ H Hv HS Hh).
    - intros (_ & _ & _ & _ & _ & H) Hv HS Hh. exact (IHK _ _ H Hv HS Hh).
    - intros (_ & _ & _ & _ & _ & _ & H) Hv HS Hh. exact (IHK _ _ H Hv HS Hh).
  Qed.

  Lemma pctx_swf_of_wf {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxNoShr K} (lt: lty 𝔅) :
    pctx_hnsl K → lty_wf (pctx_plug K lt) → PctxSwf K.
  Proof. intros ? H. by eapply (pctx_swf_of_wfg K wpos_top lt). Qed.

  (** The sizedness of the pointees of the paths ([pctx_sized]), for a sized hole. *)
  Lemma pctx_sized_of_wfg {𝔅 𝔄} (K: pctx 𝔅 𝔄) s (lt: lty 𝔅) :
    syn_sized 𝔅 → lty_wfg s (pctx_plug K lt) → pctx_sized K.
  Proof.
    induction K in s, lt |- *; cbn [pctx_plug pctx_sized]; try done; intros HS.
    - rewrite lty_wfg_struct ltys_wfg_app. intros (_ & _ & _ & _ & _ & _ & H & _). exact (IHK _ _ HS H).
    - intros (_ & _ & _ & H). exact (IHK _ _ HS H).
    - intros (_ & _ & _ & _ & H). exact (IHK _ _ HS H).
    - intros (_ & _ & _ & H). exact (IHK _ _ HS H).
    - intros (_ & _ & _ & H). exact (IHK _ _ HS H).
    - intros (_ & _ & _ & H). split; [|exact (IHK _ _ HS H)].
      have [_ [Hres _]] := lty_wfg_node _ _ H. cbn [wpos_res wp_res] in Hres.
      destruct Hres as [Hz|Hz]; [done|]. destruct K; done.
    - intros (_ & _ & _ & _ & H & _). exact (IHK _ _ HS H).
    - intros (_ & _ & _ & _ & _ & H). exact (IHK _ _ HS H).
    - intros (_ & _ & _ & Hz & H). split; [done|exact (IHK _ _ HS H)].
    - intros (_ & _ & _ & _ & H). exact (IHK _ _ HS H).
    - intros (_ & _ & _ & H). apply foldr_and_hlist_set_at in H. destruct H as [_ H]. exact (IHK _ _ HS H).
    - intros (_ & _ & _ & _ & _ & _ & H). exact (IHK _ _ HS H).
    - intros (_ & _ & _ & _ & Hz & H). split; [done|exact (IHK _ _ HS H)].
    - intros (_ & _ & _ & Hz & _ & _ & H). split; [done|exact (IHK _ _ HS H)].
  Qed.

  (** Below the root, at a position where the program has no metadata ([wp_meta s = false]),
      no node is of a trait-object kind ([syn_kind] [MKVtable]): such a position is the root, a
      field that is not the unsized tail of a struct, a payload of an enum, a field of a
      union, an element, or the tail or the contents of a node at such a position; their
      types are sized, but the tails and the contents, whose kind is that of their node. *)
  Lemma pctx_kind_meta_of_wfg {𝔅 𝔄} (K: pctx 𝔅 𝔄) s (lt: lty 𝔅) :
    lty_wfg s (pctx_plug K lt) → (wp_meta s = false → wp_root s = false → syn_kind 𝔄 ≠ MKVtable) →
    wp_meta (pctx_gpos K s) = false → wp_root (pctx_gpos K s) = false → syn_kind 𝔅 ≠ MKVtable.
  Proof.
    have Hsz : ∀ ℭ, Sized ℭ → syn_kind ℭ ≠ MKVtable by intros ℭ Hz; rewrite syn_kind_sized.
    induction K in s, lt |- *; cbn [pctx_plug pctx_gpos]; intros Hw Hm; [done|..].
    - rewrite lty_wfg_struct ltys_wfg_app in Hw. destruct Hw as (_ & _ & _ & Hz & Hrt & _ & H & _).
      apply (IHK _ _ H). exact (proj2 (struct_field_kind_meta s L u _ la Hz Hrt Hm)).
    - destruct Hw as (_ & _ & _ & H). apply (IHK _ _ H). by cbn.
    - destruct Hw as (_ & _ & _ & Hz & H). apply (IHK _ _ H). intros _ _. by apply Hsz.
    - destruct Hw as (_ & _ & _ & H). apply (IHK _ _ H). by cbn.
    - destruct Hw as (_ & _ & _ & H). apply (IHK _ _ H). by cbn.
    - destruct Hw as (_ & _ & _ & H). apply (IHK _ _ H). by cbn.
    - destruct Hw as (_ & _ & _ & _ & H & _). apply (IHK _ _ H). done.
    - destruct Hw as (_ & _ & _ & _ & _ & H). apply (IHK _ _ H). done.
    - destruct Hw as (_ & _ & _ & Hz & H). apply (IHK _ _ H). intros _ _. by apply Hsz.
    - destruct Hw as (_ & _ & _ & _ & H). apply (IHK _ _ H). done.
    - destruct Hw as (_ & _ & _ & H). apply foldr_and_hlist_set_at in H. destruct H as [Hz H].
      apply (IHK _ _ H). intros _ _. by apply Hsz.
    - destruct Hw as (_ & _ & _ & _ & _ & _ & H). apply (IHK _ _ H). exact Hm.
    - destruct Hw as (_ & _ & _ & _ & _ & H). apply (IHK _ _ H). done.
    - destruct Hw as (_ & _ & _ & Hz & _ & _ & H). apply (IHK _ _ H). intros _ _. by apply Hsz.
  Qed.

  (** A struct whose tail is of a trait-object kind is at a position where the program has
      the metadata of the struct. *)
  Lemma lty_wfg_tstruct_vtable_meta {𝔄l 𝔄} L (K: pctx (tstructₛ L 𝔄l) 𝔄) s (lts: hlist lty 𝔄l) :
    lty_wfg s (pctx_plug K (GStructLty L true lts)) →
    (wp_meta s = false → wp_root s = false → syn_kind 𝔄 ≠ MKVtable) →
    syn_kind (tstructₛ L 𝔄l) = MKVtable → wp_meta (pctx_gpos K s) = true.
  Proof.
    intros Hw Hm Hk. destruct (wp_meta (pctx_gpos K s)) eqn:Em; [done|]. exfalso.
    destruct (wp_root (pctx_gpos K s)) eqn:Er.
    - apply lty_wfg_plug in Hw. rewrite lty_wfg_struct in Hw. destruct Hw as (_ & _ & _ & _ & Hrt & _).
      by rewrite syn_kind_sized in Hk; [|by apply Hrt].
    - by apply (pctx_kind_meta_of_wfg K s _ Hw Hm Em Er).
  Qed.

  Lemma lty_wf_tstruct_vtable_meta {𝔄l 𝔄} L (K: pctx (tstructₛ L 𝔄l) 𝔄) (lts: hlist lty 𝔄l) :
    lty_wf (pctx_plug K (GStructLty L true lts)) → syn_kind (tstructₛ L 𝔄l) = MKVtable →
    wp_meta (pctx_pos K) = true.
  Proof. intros Hw. by apply (lty_wfg_tstruct_vtable_meta L K wpos_top lts Hw). Qed.
End pctx_wf.

(** Solves [lty_wf lt] and [lty_wf_at s lt] for concrete place types and positions. *)
Ltac solve_lty_wf :=
  rewrite /lty_wf ?/lty_wf_at /=;
  repeat match goal with
  | |- _ ∧ _ => split
  | |- True => exact I
  | |- _ = _ => reflexivity
  | |- Sized _ => apply _
  | |- Forall _ _ => constructor
  | |- _ = true → _ => intros ?
  | |- Is_true _ => exact I
  | |- true = true ∨ _ => left; reflexivity
  | |- _ ∨ true = true => right; reflexivity
  | |- _ ∨ _ => first [left; solve [apply _|done]|right; solve [apply _|done]|right]
  end; try done.

(** * Conversions of the hole *)

Ltac unfold_wk := try unfold lty_wknode in *.

Section lty_wf_conv.
  Context `{!typeG Σ}.

  (** The new place type [lt'] of a conversion is well-formed at the position of the hole if
      [lt] is (for a concrete context, by computation; for a conversion that keeps the
      shape, at any position, [lty_wf_to_all]). *)
  Definition lty_wf_to (s: wpos) {𝔄} (lt lt': lty 𝔄) : Prop := lty_wf_at s lt → lty_wf_at s lt'.

  Lemma lty_wf_to_all s {𝔄} (lt lt': lty 𝔄) :
    (∀ s, lty_wfg s lt → lty_wfg s lt') → lty_wf_to s lt lt'.
  Proof. intros H. rewrite /lty_wf_to /lty_wf_at. apply H. Qed.

  Lemma pctx_gmovable_noshr {𝔅 𝔄} (K: pctx 𝔅 𝔄) b : pctx_gmovable K b → pctx_no_shr K.
  Proof. induction K in b |- *; simpl; eauto. Qed.

  (** [pctx_gmovable] tracks the position: below no shared reference, it holds iff the hole
      is in the contents of an opened node below the innermost unique borrow ([wp_op]), or
      below no unique borrow ([UNone]). *)
  Lemma pctx_gmovable_gpos {𝔅 𝔄} (K: pctx 𝔅 𝔄) (b: bool) s :
    pctx_no_shr K → wp_view s = false → (b = true ↔ wp_op s = true ∨ wp_uk s = UNone) →
    pctx_gmovable K b = true ↔ wp_op (pctx_gpos K s) = true ∨ wp_uk (pctx_gpos K s) = UNone.
  Proof.
    have Hk : ∀ (o: bool) (k k': ukind), (k' = UNone ↔ k = UNone) →
      (o = true ∨ k = UNone) ↔ (o = true ∨ k' = UNone) by naive_solver.
    induction K in b, s |- *; cbn [pctx_gmovable pctx_gpos pctx_no_shr]; intros Hn Hv Hb;
      try done; (apply IHK; [done|..]); cbn; try done.
    all: try (rewrite Hb; apply Hk; destruct (wp_uk s); simpl; try destruct u;
      try destruct (hnilb la); simpl; split; congruence).
    all: try (rewrite Hv /=; split; [done|]; by intros [?|?]).
    all: split; [by left|done].
  Qed.

  (** The side condition of the moves ([type_move_place_instr]). *)
  Lemma pctx_movable_wf_to {𝔅 𝔄} `{!Sized 𝔅} (K: pctx 𝔅 𝔄) (ty: type 𝔅) :
    PctxMovable K → PctxNoShr K ∧ lty_wf_to (pctx_pos K) (OfTy ty) (Moved ty).
  Proof.
    intros Hm. have Hn := pctx_gmovable_noshr K true Hm. split; [done|].
    have Hp : wp_op (pctx_pos K) = true ∨ wp_uk (pctx_pos K) = UNone.
    { apply (pctx_gmovable_gpos K true wpos_top); [done|done|naive_solver|]. by apply Is_true_true. }
    rewrite /lty_wf_to /lty_wf_at. revert Hp. generalize (pctx_pos K) => s Hp.
    destruct s as [rt vw pt rs uk op mt]; simpl in *. intros (Hpt & Hr & Hk & _).
    split_and!; [by destruct pt|destruct rs; [left; apply _|done]| |done].
    destruct Hp as [-> | ->]; [|by destruct op].
    destruct uk; simpl in *; try done.
    rewrite /lty_esized in Hk. destruct 𝔅; try done. by apply syn_sized_slice in Sized0.
  Qed.

  (** It is exactly that condition, at a well-formed sized leaf (the positions a leaf [OfTy]
      cannot be at, e.g. a part of a slice place, are covered vacuously by [lty_wf_to]). *)
  Lemma pctx_movable_equiv {𝔅 𝔄} `{!Sized 𝔅} (K: pctx 𝔅 𝔄) (ty: type 𝔅) :
    lty_wf_at (pctx_pos K) (OfTy ty) →
    PctxMovable K ↔ PctxNoShr K ∧ lty_wf_to (pctx_pos K) (OfTy ty) (Moved ty).
  Proof.
    intros Hw. split; [apply pctx_movable_wf_to|]. intros [Hn Ht].
    have [_ [_ [Hk _]]] := Ht Hw.
    apply Is_true_true.
    apply (pctx_gmovable_gpos K true wpos_top); [done|done|naive_solver|].
    change (pctx_gpos K wpos_top) with (pctx_pos K). revert Hk.
    destruct (pctx_pos K) as [?? ?? uk op]; simpl. destruct op; [by left|right].
    by destruct uk.
  Qed.

  Lemma lty_wf_plug_to {𝔅 𝔄} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅) :
    lty_wf_to (pctx_pos K) lt lt' → lty_fold lt' = lty_fold lt →
    lty_wf (pctx_plug K lt) → lty_wf (pctx_plug K lt').
  Proof. intros Ht Hf H. eapply lty_wf_plug_change; [exact H| |done]. apply Ht, lty_wf_plug, H. Qed.

  (** A leaf from a compound place that is not a slice place. *)
  Lemma lty_wfg_fold_ofty {𝔄} s (lt: lty 𝔄) (ty: type 𝔄) :
    ¬ lty_snode lt → lty_leafb lt = false → lty_wfg s lt → lty_wfg s (OfTy ty).
  Proof.
    intros Hn Hl H. destruct (lty_wfg_node _ _ H) as (Hp & Hr & Hu).
    split_and!; [|by destruct (wp_res s); [right|]|rewrite /lty_wknode in Hu |- *; by destruct lt, (wp_op s), (wp_uk s)|done].
    destruct (wp_part s); [by destruct lt|done].
  Qed.

  Lemma lty_wfg_leaf_any {𝔄} s (lt: lty 𝔄) :
    lty_ileafb lt = true → wp_part s = false → wp_res s = false →
    wp_uk s = UNone ∨ wp_uk s = UIn ∨ wp_uk s = URoot → lty_wfg s lt.
  Proof.
    destruct lt; try done; intros Hi Hp Hr Hk; (split; [by rewrite Hp|]; split; [by rewrite Hr|];
      split; [by unfold_wk; destruct Hk as [->|[->| ->]]|]); try done.
    simpl in Hi. destruct (lty_ofty_case lt) as [[? ->]|Hn]; [|by rewrite Hn in Hi].
    split; [done|]. repeat split; try done. by unfold_wk; destruct Hk as [->|[->| ->]].
  Qed.

  Lemma lty_ileafb_hmap_ofty {𝔄l} (tyl: typel 𝔄l) :
    HForall (λ _ lt, lty_ileafb lt = true) (hmap (λ _ ty, OfTy ty) tyl).
  Proof. induction tyl; constructor; done. Qed.

  (** A leaf unfolded into a compound place of leaves (struct, sum, unique borrow, shared
      reference, owned pointer), whose components are sized. *)
  Lemma lty_wfg_unfold_struct s {𝔄l} L (T: type (structₛ L 𝔄l)) (lts: hlist lty 𝔄l) :
    Forall Sized 𝔄l → HForall (λ _ lt, lty_ileafb lt = true) lts →
    lty_wfg s (OfTy T) → lty_wfg s (StructLty L lts).
  Proof.
    intros Hz Hl (Hp & Hr & Hu & _). rewrite lty_wfg_struct. split_and!.
    - by destruct (wp_part s).
    - destruct (wp_res s); [|done]. exact I.
    - by unfold_wk; destruct (wp_uk s).
    - done.
    - intros _. exact I.
    - clear -Hl. induction Hl as [|𝔄 𝔄l lt lts Hlt _ IH]; [done|]. split; [|done].
      apply lty_wfg_leaf_any; [done..|]. by unfold_wk; simpl; destruct (wp_uk s); [left|right; left..].
  Qed.

  Lemma lty_wfg_unfold_sum s {EL 𝔄l} (T: type (enumₛ EL 𝔄l)) (tyl: typel 𝔄l) i (lt: lty (𝔄l !!ₗ i)) :
    Sized (𝔄l !!ₗ i) → lty_ileafb lt = true → lty_wfg s (OfTy T) → lty_wfg s (SumLty EL tyl i lt).
  Proof.
    intros Hz Hl (Hp & Hr & Hu & _). split_and!; [by destruct (wp_part s)| |by unfold_wk; destruct (wp_uk s)|done|].
    - destruct (wp_res s); [|done]. left. exact I.
    - apply lty_wfg_leaf_any; [done..|]. by unfold_wk; simpl; destruct (wp_uk s); [left|right; left..].
  Qed.

  (** A union unfolded into leaves (foldable for a lender, [lty_uknode]). *)
  Lemma lty_wfg_unfold_union s {UL 𝔄l} (T: type (unionₛ UL 𝔄l)) (tyl: typel 𝔄l)
      (lts: hlist (λ 𝔄, option (lty 𝔄)) 𝔄l) :
    Forall Sized 𝔄l → HForall (λ _ ol, ∀ lt, ol = Some lt → lty_ileafb lt = true) lts →
    lty_wfg s (OfTy T) → lty_wfg s (UnionLty UL tyl lts).
  Proof.
    intros Hz Hl (Hp & Hr & Hu & _). split_and!; [by destruct (wp_part s)| | |].
    - destruct (wp_res s); [|done]. left. exact I.
    - unfold_wk; destruct (wp_uk s); simpl in Hu |- *; done.
    - apply foldr_and_hcmap. apply HForall_hlookup_iff=> j.
      have Hj := HForall_hlookup _ _ j Hl. cbn beta in Hj |- *.
      destruct (lts +!! j) as [lt|] eqn:E; [|done]. split; [by apply Forall_llookup|].
      apply lty_wfg_leaf_any; [by apply Hj|done..|].
      by unfold_wk; simpl; destruct (wp_uk s); [left|right; left..].
  Qed.

  Lemma lty_wfg_unfold_uniq s {𝔄} (T: type (uniq_borₛ 𝔄)) (lt: lty 𝔄) κ :
    lty_ileafb lt = true → lty_wfg s (OfTy T) → lty_wfg s (UniqLty lt κ).
  Proof.
    intros Hl (Hp & Hr & Hu & _). split_and!; [by destruct (wp_part s)| |by unfold_wk; destruct (wp_uk s)|].
    - destruct (wp_res s); [|done]. left. exact I.
    - apply lty_wfg_leaf_any; [done..|]. rewrite /=.
      destruct (wp_view s), (wp_uk s); naive_solver.
  Qed.

  Lemma lty_wfg_unfold_shr s {𝔄} (T: type (at_thin_ptrₛ 𝔄)) (lt: lty 𝔄) κ :
    lty_ileafb lt = true → lty_wfg s (OfTy T) → lty_wfg s (ShrLty lt κ).
  Proof.
    intros Hl (Hp & Hr & Hu & _). split_and!; [by destruct (wp_part s)| |by unfold_wk; destruct (wp_uk s)|].
    - destruct (wp_res s); [|done]. left. exact I.
    - apply lty_wfg_leaf_any; [done..|]. by left.
  Qed.

  (** Unfolding a box. *)
  Lemma lty_wfg_unfold_own s {𝔄} (T: type (boxₛ 𝔄)) n (lt: lty 𝔄) :
    lty_ileafb lt = true → lty_wfg s (OfTy T) → lty_wfg s (OwnPtrLty n lt).
  Proof.
    intros Hl (Hp & Hr & Hu & _). split_and!; [by destruct (wp_part s)| |by unfold_wk; destruct (wp_uk s)|].
    - destruct (wp_res s); [|done]. left. exact I.
    - apply lty_wfg_leaf_any; [done..|]. by unfold_wk; simpl; destruct (wp_uk s); [left|right; right..].
  Qed.

End lty_wf_conv.

(** Solves [lty_wf_to s lt lt'] when the well-formedness of [lt'] at the position [s] (of a
    concrete context) can be computed ([solve_lty_wf]), without that of [lt]. *)
Ltac solve_lty_wf_to := unfold lty_wf_to; intros _; solve_lty_wf.
Global Hint Extern 10 (lty_wf_to _ _ _) => solve [solve_lty_wf_to] : lrust_typing.

Section lty_wf_more.
  Context `{!typeG Σ}.

  Local Lemma sstep_of_nsnode_gen {𝔅 ℭ} (K: pctx 𝔅 ℭ) (lt: lty 𝔅) :
    ¬ lty_snode lt → lty_snode (pctx_plug K lt) →
    match ℭ return pctx 𝔅 ℭ → Prop with sliceₛ _ => λ K, pctx_sstep K | _ => λ _, True end K.
  Proof. intros Hn. destruct K; simpl; done. Qed.

  (** A hole that is not a slice place type is not a whole part of a slice place. *)
  Lemma pctx_hnsl_nsnode {𝔅 𝔄} (K: pctx 𝔅 𝔄) s (lt: lty 𝔅) :
    ¬ lty_snode lt → lty_wfg s (pctx_plug K lt) → wp_view s = false → pctx_hnsl K.
  Proof.
    revert lt. induction K in s |- *; intros lth Hn; cbn [pctx_plug pctx_hnsl]; try done.
    - rewrite lty_wfg_struct ltys_wfg_app. intros (_ & _ & _ & _ & _ & _ & H & _) Hv. by eapply IHK.
    - intros (_ & _ & _ & H) Hv. by eapply IHK.
    - intros (_ & _ & _ & _ & H) Hv. by eapply IHK.
    - intros (_ & _ & _ & H) Hv. by eapply IHK.
    - intros (_ & _ & _ & H) Hv. by eapply IHK.
    - intros (_ & _ & _ & _ & H & _) Hv. split; [|by eapply IHK].
      destruct (lty_wfg_node _ _ H) as [Hp _]. rewrite /= Hv in Hp.
      exact (sstep_of_nsnode_gen K lth Hn Hp).
    - intros (_ & _ & _ & _ & _ & H) Hv. split; [|by eapply IHK].
      destruct (lty_wfg_node _ _ H) as [Hp _]. rewrite /= Hv in Hp.
      exact (sstep_of_nsnode_gen K lth Hn Hp).
    - intros (_ & _ & _ & _ & H) Hv. by eapply IHK.
    - intros (_ & _ & _ & _ & H) Hv. split; [|by eapply IHK].
      destruct (lty_wfg_node _ _ H) as [Hp _]. rewrite /= Hv in Hp.
      exact (sstep_of_nsnode_gen K lth Hn Hp).
    - intros (_ & _ & _ & H) Hv. apply foldr_and_hlist_set_at in H. destruct H as [_ H]. by eapply IHK.
    - intros (_ & _ & _ & _ & _ & _ & H) Hv. by eapply IHK.
    - intros (_ & _ & _ & _ & _ & H) Hv. by eapply IHK.
    - intros (_ & _ & _ & _ & _ & _ & H) Hv. by eapply IHK.
  Qed.

  Lemma pctx_hnsl_of_wf {𝔅 𝔄} (K: pctx 𝔅 𝔄) (lt: lty 𝔅) :
    ¬ lty_snode lt → lty_wf (pctx_plug K lt) → pctx_hnsl K.
  Proof. intros ? H. by eapply pctx_hnsl_nsnode. Qed.

  (** For a hole that is not a slice place type ([lty_snode]). *)
  Lemma pctx_swf_of_wf_ns {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxNoShr K} (lt: lty 𝔅) :
    ¬ lty_snode lt → lty_wf (pctx_plug K lt) → PctxSwf K.
  Proof. intros ? H. apply (pctx_swf_of_wf K lt); [by eapply pctx_hnsl_of_wf|done]. Qed.

  Lemma pctx_gpos_view {𝔅 𝔄} (K: pctx 𝔅 𝔄) s :
    pctx_no_shr K → wp_view s = false → wp_view (pctx_gpos K s) = false.
  Proof.
    induction K in s |- *; simpl; try done; intros HK Hv; by apply IHK.
  Qed.

  Lemma lty_pmok_of_wf {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxNoShr K} (lt: lty 𝔅) :
    lty_wf (pctx_plug K lt) → lty_pmok lt.
  Proof.
    intros H. apply lty_wf_plug in H. eapply lty_wfg_pmok; [|exact H]. by apply pctx_gpos_view.
  Qed.
  Lemma lty_pmok_of_wf_to {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxNoShr K} (lt lt': lty 𝔅) :
    lty_wf (pctx_plug K lt) → lty_wf_to (pctx_pos K) lt lt' → lty_pmok lt'.
  Proof.
    intros H Ht. apply lty_wf_plug, Ht in H. eapply lty_wfg_pmok; [|exact H]. by apply pctx_gpos_view.
  Qed.

  (** Below a shared reference (the position of the hole of [K2] does not depend on [K]). *)
  Lemma lty_wfg_shr_change s {ℭ 𝔅} κ (K2: pctx ℭ 𝔅) (lt lt': lty ℭ) :
    lty_wf_to (pctx_pos (PShr κ K2)) lt lt' → lty_fold lt' = lty_fold lt →
    lty_wfg s (ShrLty (pctx_plug K2 lt) κ) → lty_wfg s (ShrLty (pctx_plug K2 lt') κ).
  Proof.
    intros Ht Hf (? & ? & ? & H). split_and!; try done.
    eapply lty_wfg_plug_change; [done|exact H|]. apply Ht. exact (lty_wfg_plug K2 _ _ H).
  Qed.

  Lemma lty_wf_plug_shr_change {𝔅 𝔄 ℭ} (K: pctx (at_thin_ptrₛ 𝔅) 𝔄) κ (K2: pctx ℭ 𝔅) (lt lt': lty ℭ) :
    lty_wf_to (pctx_pos (PShr κ K2)) lt lt' → lty_fold lt' = lty_fold lt →
    lty_wf (pctx_plug K (ShrLty (pctx_plug K2 lt) κ)) →
    lty_wf (pctx_plug K (ShrLty (pctx_plug K2 lt') κ)).
  Proof.
    intros Ht Hf H. eapply lty_wf_plug_change; [exact H| |by rewrite /= (lty_fold_plug_eq' K2 lt' lt)].
    eapply lty_wfg_shr_change; [done|done|]. by apply lty_wf_plug.
  Qed.

  Lemma lty_wf_shr_inner {𝔅 𝔄 ℭ} (K: pctx (at_thin_ptrₛ 𝔅) 𝔄) κ (K2: pctx ℭ 𝔅) (lt: lty ℭ) :
    lty_wf (pctx_plug K (ShrLty (pctx_plug K2 lt) κ)) → lty_wfg wpos_shr (pctx_plug K2 lt).
  Proof. intros H. apply lty_wf_plug in H. by destruct H as (_ & _ & _ & H). Qed.

  Lemma pctx_sized_shr_of_wf {𝔅 𝔄 ℭ} `{!Sized ℭ} (K: pctx (at_thin_ptrₛ 𝔅) 𝔄) κ (K2: pctx ℭ 𝔅)
      (lt: lty ℭ) :
    lty_wf (pctx_plug K (ShrLty (pctx_plug K2 lt) κ)) → PctxSized K2.
  Proof.
    rename select (Sized ℭ) into HS. intros H. apply lty_wf_shr_inner in H.
    exact (pctx_sized_of_wfg K2 _ _ HS H).
  Qed.
End lty_wf_more.

Section lty_wf_owned.
  Context `{!typeG Σ}.

  (** Below no unique borrow, the fold equations play no role: the hole may be changed for
      any place type well-formed at its position (e.g. a write of a value of another type of
      the same syntactic type). *)
  Lemma lty_wfg_plug_change_unone {𝔅 𝔄} (K: pctx 𝔅 𝔄) s (lt lt': lty 𝔅) :
    pctx_owned K → wp_uk s = UNone →
    lty_wfg s (pctx_plug K lt) → lty_wfg (pctx_gpos K s) lt' → lty_wfg s (pctx_plug K lt').
  Proof.
    induction K in s, lt, lt' |- *; cbn [pctx_plug pctx_gpos pctx_owned]; intros HK Hk; try done.
    - rewrite !lty_wfg_struct !ltys_wfg_app.
      intros (? & ? & Hu & ? & ? & Hb & ? & ?) ?. split_and!; [done|done| |done|done|done|eapply IHK; [done| |done..]|done].
      + rewrite Hk. done.
      + by rewrite /= Hk.
    - intros (? & ? & ? & ?) ?. split_and!; [done..|eapply IHK; [done| |done..]]. by rewrite /= Hk.
    - intros (? & ? & ? & ? & ?) ?. split_and!; [done..|eapply IHK; [done| |done..]]. by rewrite /= Hk.
    - intros (? & ? & Hu & ? & ? & ?) ?. split_and!; [done|done|split; [by rewrite /= Hk|exact (proj2 Hu)]|done|eapply IHK; [done| |done..]|done].
      by rewrite /= Hk.
    - intros (? & ? & Hu & ? & ? & ?) ?. split_and!; [done|done|split; [by rewrite /= Hk|exact (proj2 Hu)]|done|done|eapply IHK; [done| |done..]].
      by rewrite /= Hk.
    - intros (? & ? & ? & ? & ?) ?. split_and!; [done..|eapply IHK; [done| |done..]]. by rewrite /= Hk.
    - intros (? & ? & Hu & ? & ?) ?. split_and!; [done|done|by rewrite /= Hk|done|eapply IHK; [done| |done..]].
      by rewrite /= Hk.
    - intros (? & ? & ? & H) ?. split_and!; [done..|].
      eapply foldr_and_hlist_set; [|exact H]. intros [? Hc]. split; [done|]. eapply (IHK _ lt); [done| |exact Hc|done]. by rewrite /= Hk.
    - intros (? & ? & Hu & ? & ? & ?) ?.
      split_and!; [done|done|by rewrite /= Hk|done|done|eapply IHK; [done| |done..]].
      by rewrite /= Hk.
    - intros (? & ? & Hu & ? & ? & ? & ?) ?.
      split_and!; [done|done|split; [by rewrite /= Hk|exact (proj2 Hu)]|done|done|done
        |eapply IHK; [done| |done..]].
      by rewrite /= Hk.
  Qed.

  Lemma lty_wf_plug_change_owned {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxOwnedPath K} (lt lt': lty 𝔅) :
    lty_wf (pctx_plug K lt) → lty_wf_at (pctx_pos K) lt' → lty_wf (pctx_plug K lt').
  Proof. intros ??. by eapply lty_wfg_plug_change_unone. Qed.

  Lemma pctx_root_retype_sized {𝔅 𝔄} (K: pctx 𝔅 𝔄) 𝔅' :
    pctx_no_sum K → pctx_owned K → syn_sized 𝔅' → Sized (pctx_root K 𝔅').
  Proof. destruct K; simpl; try done. by destruct u. Qed.

  (** A strong write, retyping the context ([pctx_retype]). *)
  Lemma lty_wfg_plug_retype {𝔅 𝔄 𝔅'} (K: pctx 𝔅 𝔄) s (lt: lty 𝔅) (ty': type 𝔅') :
    pctx_no_sum K → pctx_owned K → wp_uk s = UNone → wp_res s = false → wp_part s = false →
    syn_sized 𝔅' → lty_wfg s (pctx_plug K lt) →
    lty_wfg s (pctx_plug (pctx_retype K 𝔅') (OfTy ty')).
  Proof.
    induction K in s, lt |- *; cbn [pctx_plug pctx_retype pctx_no_sum pctx_owned]; try done.
    - intros _ _ Hk Hr Hp _ _. split_and!; [by rewrite Hp|by rewrite Hr|by rewrite /= Hk|done].
    - destruct u; [done|]. intros Hns Hnu Hk Hr Hp Hs. rewrite !lty_wfg_struct !ltys_wfg_app.
      intros (? & _ & _ & Hz & _ & Hb & H & ?). split_and!; [done|by rewrite Hr|by rewrite /= Hk| |intros _; exact I|done| |done].
      + revert Hz. rewrite /= !Forall_app !Forall_cons. intros (? & _ & ?). split_and!; [done| |done].
        by apply pctx_root_retype_sized.
      + eapply IHK; [done..| | | |done|exact H]; by rewrite /= ?Hk.
    - intros Hns Hnu Hk Hr Hp Hs (? & _ & _ & H). split_and!; [done|by rewrite Hr|by rewrite /= Hk|].
      eapply IHK; [done..| | | |done|exact H]; by rewrite /= ?Hk.
  Qed.

  Lemma lty_wf_plug_retype {𝔅 𝔄 𝔅'} (K: pctx 𝔅 𝔄) `{!PctxOwnedPath K} (lt: lty 𝔅) (ty': type 𝔅') :
    pctx_no_sum K → syn_sized 𝔅' → lty_wf (pctx_plug K lt) →
    lty_wf (pctx_plug (pctx_retype K 𝔅') (OfTy ty')).
  Proof. intros ???. by eapply lty_wfg_plug_retype. Qed.

End lty_wf_owned.

(** The condition [lty_hok K lt'] of the closers of the accesses ([pctx_acc]),
    from the well-formedness of the place (with the new hole, or with a leaf replaced by a
    leaf). It is a hint of [done]. *)
Ltac solve_huok :=
  match goal with
  | H : lty_wf (pctx_plug ?K ?lt') |- lty_hok ?K ?lt' =>
      exact (lty_hok_hole_of_wf K lt' (lty_wf_plug K lt' H))
  | H : lty_wf (pctx_plug ?K ?lt) |- lty_hok ?K ?lt' =>
      exact (lty_hok_hole_leaf K lt lt' eq_refl eq_refl H)
  | H : lty_wf (pctx_plug ?K ?lt) |- lty_hok ?K ?lt' =>
      let Hk := fresh "Hk" in
      pose proof (lty_hok_hole_of_wf K lt (lty_wf_plug K lt H)) as Hk;
      rewrite /lty_hok /lty_gok in Hk |- *;
      destruct (pctx_uopen K), (pctx_ukpos K); cbn in Hk |- *; intuition
  end.
Global Hint Extern 0 (lty_hok _ _) => solve_huok : core.

(** Solves [pctx_hnsl K] (the hole of [K] is not a whole part of a slice place) from a
    hypothesis, for a sized hole, or for a hole that is not a slice place type in a
    well-formed place. *)
Ltac solve_hnsl :=
  first [assumption|apply pctx_hnsl_sized
        |match goal with
         | H : lty_wf (pctx_plug ?K ?lt) |- pctx_hnsl ?K => exact (pctx_hnsl_of_wf K lt (λ H, H) H)
         end].


(** * Shareable places ([lty_shrin]) *)

Section lty_shrin.
  Context `{!typeG Σ}.

  Lemma lty_esized_sized {𝔄} (lt: lty 𝔄) : lty_esized lt → ¬ syn_sized 𝔄.
  Proof. rewrite /lty_esized. revert lt. destruct 𝔄; try done. intros _ _. apply syn_sized_slice. Qed.

  Lemma lty_sshapeb_sized {𝔄} (lt: lty 𝔄) : lty_sshapeb lt = true → ¬ syn_sized 𝔄.
  Proof. destruct lt; try done; intros _; apply syn_sized_slice. Qed.

  Lemma lty_sshapeb_slice {𝔄} (lt: lty 𝔄) : lty_sshapeb lt = true → ∃ 𝔅, 𝔄 = sliceₛ 𝔅.
  Proof. destruct lt; try done; intros _; by eexists. Qed.

  Lemma ltys_lsshapeb_inv {𝔄l} (lts: hlist lty 𝔄l) :
    ltys_lsshapeb lts = true → ∃ 𝔄lb 𝔅 (lb: hlist lty 𝔄lb) (lt: lty (sliceₛ 𝔅)),
      existT 𝔄l lts = existT (𝔄lb ++ [sliceₛ 𝔅]) (lb h++ +[lt]) ∧ lty_sshapeb lt = true.
  Proof.
    induction lts as [|𝔄 𝔄l lt lts IH]; [done|]. destruct lts as [|lt' lts'].
    - intros Hs. destruct (lty_sshapeb_slice _ Hs) as [𝔅 ->]. exists [], _, +[], lt. by split.
    - intros Ht. destruct (IH Ht) as (𝔄lb & 𝔅 & lb & lt0 & Heq & Hs).
      exists (𝔄 :: 𝔄lb), 𝔅, (lt +:: lb), lt0. split; [|done].
      by apply (f_equal (λ s, existT (𝔄 :: projT1 s) (lt +:: projT2 s))) in Heq.
  Qed.

  Lemma lty_ushapeb_sized {𝔄} (lt: lty 𝔄) : lty_ushapeb lt = true → ¬ syn_sized 𝔄.
  Proof.
    destruct lt; try (by apply lty_sshapeb_sized). simpl. destruct u; [|done]. simpl.
    intros (𝔄lb & 𝔅 & lb & lt & Heq & _)%ltys_lsshapeb_inv.
    have E := f_equal (@projT1 _ _) Heq. simpl in E. subst.
    rewrite syn_sized_tstruct. apply syn_sized_slice.
  Qed.

  Lemma lty_snode_sized {𝔄} (lt: lty 𝔄) : lty_snode lt → ¬ syn_sized 𝔄.
  Proof. destruct lt; try done; intros _; apply syn_sized_slice. Qed.

  (** A shareable place has no opened node. *)
  Lemma lty_shrin_otoks u {𝔄} (lt: lty 𝔄) p : lty_shrinb u lt → lty_otoks lt p = [].
  Proof.
    revert u p. induction 𝔄, lt as [𝔄 ty|𝔄 ty α0|𝔄 lt0 κ0 IH0|𝔄 n0 lt0 IH0|𝔄l L u' lts IH|𝔄 ltc α IHc|𝔄l EL tyl i lt IH|𝔄 lt0 κ0 IH0|𝔄 ty|𝔄 lt0 κ0 IH0|𝔄 ty|𝔄 ty|𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2|𝔄 n ? ty lt IH|𝔄l UL tyl lts IH|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX] using lty_ind'; intros u p Hs; simpl in Hs; try done.
    all: try (lazymatch goal with |- context [OwnPtrLty _ _] => destruct Hs as (_ & Hs) end;
      simpl; first [by eapply IH0, Hs|by eapply IH, Hs]).
    all: try (lazymatch goal with |- context [UnionLty _ _ _] => idtac end;
      rewrite lty_otoks_union; apply ultys_otoks_zero=> j;
      move: Hs; rewrite foldr_and_hcmap HForall_hlookup_iff=> Hs; specialize (Hs j);
      have Hl := HForall_hlookup _ _ j IH; cbn beta in *; destruct (lts +!! j) as [lt|]; [|done];
      destruct Hs as [_ Hs]; by apply (Hl lt eq_refl u)).
    - destruct Hs as [_ [Hl|Hl]]; by destruct lt0.
    - rewrite ltys_shrin_fix in Hs. destruct Hs as (_ & Hs). rewrite lty_otoks_struct /ltys_otoks.
      change (λ j f, f (default PatLeaf (pat_struct p !! j))) with
        (λ (j: nat) (f: lpat → list (lft * list lkey)), f ((λ j, default PatLeaf (pat_struct p !! j)) j)).
      generalize (λ j, default PatLeaf (pat_struct p !! j)) as h. clear p. revert Hs.
      induction IH as [|𝔅 𝔅l lt lts Hlt _ IH']; intros Hs h; [done|]. destruct Hs as [Hs1 Hs2].
      rewrite /= (Hlt u) //=. apply (IH' Hs2 (h ∘ S)).
    - simpl. by apply (IH u), Hs.
    - simpl. induction (seq 0 n); [done|]. by rewrite /= (IH false).
    - destruct Hs as (_ & ? & ?). by rewrite /= (IH1 false) // (IH2 false).
    - simpl. by apply (IH false), Hs.
  Qed.

  (** Nor does its pattern. *)
  Lemma lty_shrin_okeys u {𝔄} (lt: lty 𝔄) : lty_shrinb u lt → pat_okeys (lty_pat lt) = [].
  Proof.
    revert u. induction 𝔄, lt as [𝔄 ty|𝔄 ty α0|𝔄 lt0 κ0 IH0|𝔄 n0 lt0 IH0|𝔄l L u' lts IH|𝔄 ltc α IHc|𝔄l EL tyl i lt IH|𝔄 lt0 κ0 IH0|𝔄 ty|𝔄 lt0 κ0 IH0|𝔄 ty|𝔄 lte IHe|𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2|𝔄 n ? ty lt IH|𝔄l UL tyl lts IH|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX]
      using lty_ind'; intros u Hs; simpl in Hs; try done.
    all: try (lazymatch goal with |- context [OwnPtrLty _ _] => destruct Hs as (_ & Hs) end;
      cbn [lty_pat]; rewrite ?pat_okeys_struct /=; first [by erewrite IH0|by erewrite IH]).
    all: try (lazymatch goal with |- context [UnionLty _ _ _] => idtac end;
      rewrite foldr_and_hcmap in Hs; cbn [lty_pat];
      change (pat_okeys (PatSum ?p)) with (pat_okeys p); rewrite pat_okeys_struct; clear -IH Hs;
      induction IH as [|𝔅 𝔅l ol lts Hol _ IH']; [done|];
      apply HForall_cons_inv in Hs as [Hs1 Hs2]; rewrite /= IH' // app_nil_r;
      destruct ol as [lt|]; [|done]; destruct Hs1 as [_ Hs1]; by rewrite (Hol lt eq_refl u)).
    - destruct Hs as [_ [Hl|Hl]]; by destruct lt0.
    - rewrite ltys_shrin_fix in Hs. destruct Hs as (_ & Hs). cbn [lty_pat].
      rewrite pat_okeys_struct. revert Hs. induction IH as [|𝔅 𝔅l lt lts Hlt _ IH']; [done|].
      intros [Hs1 Hs2]. by rewrite /= (Hlt u) // IH'.
    - simpl. by apply (IH u), Hs.
    - destruct Hs as (_ & _ & [Hl|(_ & _ & Hs)]); [destruct lt0; simpl in *; done|].
      simpl. by apply (IH0 false).
    - destruct (lty_ofty_case lte) as [[? ->]|Hn]; [|by rewrite Hn in Hs]. cbn [lty_pat]. by rewrite pat_okeys_struct.
    - cbn [lty_pat]. rewrite pat_okeys_struct fmap_replicate (IH false Hs). by induction n.
    - destruct Hs as (_ & ? & ?). cbn [lty_pat]. by rewrite pat_okeys_struct /= (IH1 false) // (IH2 false).
    - destruct Hs as (_ & _ & _ & ?). cbn [lty_pat]. by rewrite pat_okeys_struct /= (IH false).
  Qed.

  (** A sized shareable place byte-observable inside a node is byte-observable at the root of
      a region (the pointee of a box). *)
  Lemma lty_uniq_bor_ok_uin_uroot u {𝔄} (lt: lty 𝔄) :
    lty_uniq_bor_ok UIn lt → lty_shrinb u lt → syn_sized 𝔄 → lty_uniq_bor_ok URoot lt.
  Proof.
    intros Hb Hs Hz. destruct lt; simpl in *; destruct Hb as [Hn Hc]; split; try done.
    all: try (match goal with |- context [lty_ushapeb ?lt] => destruct (lty_ushapeb lt) eqn:Hsh end;
      [exfalso; by eapply lty_ushapeb_sized|done]).
    all: by destruct (lty_shrin_struct_sized _ _ _ _ Hs Hz) as (-> & _).
  Qed.

  (** A slice place of sized elements byte-observable as a part of a slice
      place is byte-observable at the root of a region. *)
  Lemma lty_uniq_bor_ok_sshape_uroot {𝔄} (lt: lty 𝔄) :
    lty_sshape lt → lty_esized lt → lty_uniq_bor_ok UESl lt → lty_uniq_bor_ok URoot lt.
  Proof.
    destruct lt; simpl; try done; intros _ He [Hn H]; split; simpl in *; done.
  Qed.

  (** A shareable place is byte-observable where it is not fat. *)
  Lemma lty_shrin_bok u {𝔄} (lt: lty 𝔄) :
    lty_shrinb u lt → (∀ 𝔅, 𝔄 = sliceₛ 𝔅 → syn_sized 𝔅) →
    (syn_sized 𝔄 → lty_uniq_bor_ok UIn lt) ∧ (lty_sshape lt → lty_uniq_bor_ok UESl lt).
  Proof.
    revert u. induction 𝔄, lt as [𝔄 ty|𝔄 ty α0|𝔄 lt0 κ0 IH0|𝔄 n0 lt0 IH0|𝔄l L u' lts IH|𝔄 ltc α IHc|𝔄l EL tyl i lt IH|𝔄 lt0 κ0 IH0|𝔄 ty|𝔄 lt0 κ0 IH0|𝔄 ty|𝔄 lte IHe|𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2|𝔄 n ? ty lt IH|𝔄l UL tyl lts IH|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX] using lty_ind'; intros u Hs He; simpl in Hs; try done;
      (split; [intros Hz|intros Hsh]); try done; try (by apply syn_sized_slice in Hz).
    all: try (lazymatch goal with |- lty_uniq_bor_ok _ (OwnPtrLty _ _) => idtac end;
      destruct Hs as (Hzp & Hs); split; [done|];
      destruct Hzp as [Hzp|[Hsh' He']];
      [apply (lty_uniq_bor_ok_uin_uroot u); [|done|done];
       apply (IH0 u); [done| |done]; intros ? ->; by apply syn_sized_slice in Hzp
      |apply lty_uniq_bor_ok_sshape_uroot; [done|done|];
       apply (IH0 u); [done|by apply (lty_box_shrin_esized lt0); right|done]]).
    all: try (lazymatch goal with |- lty_uniq_bor_ok _ (UnionLty _ _ _) => idtac end;
      split; [done|]; rewrite foldr_and_hcmap HForall_hlookup_iff=> j;
      move: Hs; rewrite foldr_and_hcmap HForall_hlookup_iff=> Hs; specialize (Hs j);
      have Hl := HForall_hlookup _ _ j IH; cbn beta in *; destruct (lts +!! j) as [lt|]; [|done];
      destruct Hs as [Hnz Hs]; have Hz' := Hnz;
      apply (Hl lt eq_refl u); [done| |done]; intros ? Heq; rewrite Heq in Hz'; by apply syn_sized_slice in Hz').
    - destruct Hs as [_ [Hl|Hl]]; destruct lt0; simpl in Hl; try done; cbn; repeat split; try done.
      + by destruct lt0.
      + destruct Hl as (_ & Hz' & _ & Hu & _).
        destruct (lty_ushapeb lt0) eqn:Hsh; [exfalso; by eapply lty_ushapeb_sized|]. done.
    - apply (lty_shrin_struct_sized _ L) in Hs as (-> & Hnz & Hs); [|done]. split; [done|].
      rewrite ltys_bok_fix. clear He Hz. induction IH as [|𝔅 𝔅l lt lts Hlt _ IH']; [done|].
      move: Hnz => /andb_True [Hz1 Hz2]. destruct Hs as [Hs1 Hs2]. split; [|by apply IH'].
      have Hz1' := Hz1. apply (Hlt u); [done| |done].
      intros ? ->. by apply syn_sized_slice in Hz1'.
    - destruct Hs as [Hs _]. split; [done|].
      destruct (lty_ushapeb ltc) eqn:Hsh; [exfalso; by eapply lty_ushapeb_sized|].
      apply (IHc u); [done| |done]. intros ? ->. by apply syn_sized_slice in Hz.
    - destruct Hs as [Hnz Hs]. have Hz' := Hnz. split; [done|].
      apply (IH u); [done| |done]. intros ? Heq. rewrite Heq in Hz'. by apply syn_sized_slice in Hz'.
    - destruct Hs as (_ & Hzr & _). by split.
    - destruct (lty_ofty_case lte) as [[? ->]|Hn]; [|by rewrite Hn in Hs]. have Hz := (He _ eq_refl). split; [done|]. apply (IHe false); [done| |done].
      intros ? ->. by apply syn_sized_slice in Hz.
    - have Hz := (He _ eq_refl). split; [done|]. apply (IH false); [done| |done].
      intros ? ->. by apply syn_sized_slice in Hz.
    - destruct Hs as (Hlr & Hs1 & Hs2). destruct Hsh as [Hsh1 Hsh2].
      split; [done|]. split; [by apply (IH1 false)|by apply (IH2 false)].
    - destruct Hs as (Hnz & Hf & Hsh & Hs). have ? := Hnz.
      split; [done|]. apply (IH false); [done|by intros ? [= <-]|done].
  Qed.

  (** At a position that is not fat, a sized shareable place is well-formed as the contents of
      a shared-blocked place ([wpos_blk s (uk_in (wp_uk s))]) and back. *)
  Lemma lty_wfg_shrin_child u s {𝔄} (lt: lty 𝔄) :
    lty_shrinb u lt → syn_sized 𝔄 → wp_part s = false →
    wp_uk s = UNone ∨ wp_uk s = UIn ∨ wp_uk s = URoot →
    lty_wfg s lt ↔ lty_wfg (wpos_blk s (uk_in (wp_uk s))) lt.
  Proof.
    intros Hs Hz Hp Hk.
    have Hsn : ¬ lty_snode lt by intros Hsn; by apply (lty_snode_sized lt).
    destruct s as [sr sv sp sres sk so sm]; simpl in Hp, Hk |- *; subst sp.
    destruct lt; simpl in Hs; try done; try (by exfalso; apply Hsn); rewrite /lty_wfg -/lty_wfg /=;
      try (match goal with |- context [lty_ushapeb ?lt] => destruct (lty_ushapeb lt) eqn:Hsh;
        [exfalso; by eapply lty_ushapeb_sized|] end);
      destruct sres; unfold_wk; destruct Hk as [->|[->| ->]]; simpl; try naive_solver.
    all: destruct (lty_shrin_struct_sized _ _ _ _ Hs Hz) as (-> & _ & _); naive_solver.
  Qed.

  Lemma lty_wfg_shrblk_intro s {𝔄} (lt: lty 𝔄) α :
    lty_ushrin lt → syn_sized 𝔄 → lty_leafb lt = false → lty_is_cpd lt → lty_wfg s lt →
    lty_wfg s (ShrBlocked lt α).
  Proof.
    intros Hs Hz Hl Hc Hw. destruct (lty_wfg_node _ _ Hw) as (Hp & _ & Hu).
    have Hsn : ¬ lty_snode lt by intros Hsn; by apply (lty_snode_sized lt).
    have Hp' : wp_part s = false by destruct (wp_part s).
    have Hk : wp_uk s = UNone ∨ wp_uk s = UIn ∨ wp_uk s = URoot.
    { move: Hu. unfold_wk. destruct (wp_uk s); try tauto; destruct lt; try done;
        try (by intros; apply syn_sized_slice in Hz); by simpl in Hs. }
    have Hsh : lty_ushapeb lt = false.
    { destruct (lty_ushapeb lt) eqn:E; [|done]. exfalso. by eapply lty_ushapeb_sized. }
    split_and!; [by rewrite Hp'|by destruct (wp_res s); [left|]|by unfold_wk; destruct Hk as [->|[->| ->]]
      |done|by intros _; split; [left|]|]. rewrite Hsh. by apply (lty_wfg_shrin_child true s lt Hs Hz Hp' Hk).
  Qed.

  (** A place of [lty_ushapeb] does not depend on its position but for its kind, outside the
      parts of slice places and the referents of resolved unique borrows. *)
  Lemma lty_wfg_ushape_child s {𝔄} (lt: lty 𝔄) :
    lty_ushapeb lt = true → wp_part s = false → wp_res s = false →
    lty_wfg s lt ↔ lty_wfg (wpos_blk s (wp_uk s)) lt.
  Proof.
    intros Hsh Hp Hr. destruct s as [sr sv sp sres sk so sm]; simpl in Hp, Hr |- *; subst sp sres.
    destruct lt; simpl in Hsh; try done; rewrite /lty_wfg -/lty_wfg /=; unfold_wk; done.
  Qed.

  (** A place of [lty_ushapeb] at a fat position (not a part of a slice place, nor in the
      referent of a resolved unique borrow) can become shared-blocked. *)
  Lemma lty_wfg_shrblk_intro_ufat s {𝔄} (lt: lty 𝔄) α :
    lty_ushrin lt → lty_ushapeb lt = true → (∀ ℭ, 𝔄 = sliceₛ ℭ → syn_sized ℭ) →
    wp_part s = false → wp_res s = false → wp_uk s ≠ UESl →
    lty_wfg s lt → lty_wfg s (ShrBlocked lt α).
  Proof.
    intros Hs Hsb Hnz Hp Hr Hk Hw.
    rewrite /lty_wfg -/lty_wfg. rewrite Hp Hr Hsb.
    split_and!; [done|done| |done|intros _; split; [right; by split_and!|by destruct lt]|].
    - destruct (lty_wfg_node _ _ Hw) as (_ & _ & Hu). move: Hu Hk. unfold_wk.
      destruct (wp_uk s); try done; destruct lt; simpl in Hsb; try done; simpl; tauto.
    - by apply (lty_wfg_ushape_child s lt).
  Qed.

  Lemma lty_wfg_shrblk_intro_fat s {𝔄} (lt: lty 𝔄) α :
    lty_ushrin lt → lty_sshape lt → (∀ ℭ, 𝔄 = sliceₛ ℭ → syn_sized ℭ) →
    wp_part s = false → wp_res s = false → wp_uk s ≠ UESl →
    lty_wfg s lt → lty_wfg s (ShrBlocked lt α).
  Proof.
    intros ? ?%lty_sshapeb_sshape. apply lty_wfg_shrblk_intro_ufat; [done|by apply lty_sshapeb_ushapeb].
  Qed.

  Lemma lty_wfg_shrblk_elim s {𝔄} (lt: lty 𝔄) α :
    lty_ofty lt = false → lty_wfg s (ShrBlocked lt α) → lty_wfg s lt.
  Proof.
    intros Hn (Hp & Hr & Hu & (Hs & Hz) & Hw).
    have Hp' : wp_part s = false by destruct (wp_part s).
    destruct (proj1 (Hz Hn)) as [Hz'|(Hsh & Hres & _)]; last first.
    { rewrite Hsh in Hw. by apply lty_wfg_ushape_child. }
    have Hsb : lty_ushapeb lt = false.
    { destruct (lty_ushapeb lt) eqn:E; [|done]. exfalso. by eapply lty_ushapeb_sized. }
    rewrite Hsb in Hw.
    have Hk : wp_uk s = UNone ∨ wp_uk s = UIn ∨ wp_uk s = URoot.
    { move: Hu. unfold_wk. destruct (wp_uk s); try tauto; simpl; intros H; [|done].
      by apply (lty_esized_sized (ShrBlocked lt α)) in H. }
    by apply (lty_wfg_shrin_child true s lt Hs Hz' Hp' Hk).
  Qed.

  (** The witness of the refinement of a shareable place is its value. *)
  Lemma lty_rfn_wit {𝔄} (lt: lty 𝔄) :
    lty_shrin lt → syn_sized 𝔄 ∨ lty_sshape lt → (∀ 𝔅, 𝔄 = sliceₛ 𝔅 → syn_sized 𝔅) →
    ∀ x ζm q, prfn_wit (lty_rfn lt x ζm q) = x.
  Proof.
    induction 𝔄, lt as [𝔄 ty| |𝔄 lt κ IH|𝔄 n lt IH|𝔄l L u lts IH|𝔄 ltc α IHc|𝔄l EL tyl i lt IH|
      𝔄 lt κ IH| |𝔄 lt κ IH| |𝔄 lte IHe|𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2|𝔄 n ? ty lt IH|𝔄l UL tyl lts IH|
      𝔄 lto tyo κo κlo IHo| |Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX] using lty_ind';
      intros Hs Hz He x ζm q; simpl in Hs; try done; try (by destruct Hs as [? _]);
      try (by rewrite /= prfn_wit_in).
    - (* A box. *)
      destruct Hs as [Hzp Hs]. destruct x as [[l' bs] y]. simpl. f_equal.
      apply IH; [done|by apply lty_box_shrin_ssized|].
      by apply (lty_box_shrin_esized lt).
    - (* A struct (sized: without a tail). *)
      destruct Hz as [Hz|[]]. apply (lty_shrin_struct_sized _ L) in Hs as (_ & Hnz & Hs); [|done].
      rewrite lty_rfn_struct /=. generalize 0%nat as j. revert x. clear Hz He.
      induction IH as [|𝔅 𝔅l lt lts Hlt _ IH']; intros x j; [by destruct x|].
      destruct x as [y x]. move: Hnz => /andb_True [Hz1 Hz2]. destruct Hs as [Hs1 Hs2].
      rewrite fields_rfn_cons /=. f_equal; [|by apply IH'].
      apply Hlt; [done|left; done|]. intros ? ->.
      by apply syn_sized_slice in Hz1.
    - (* A shared-blocked place. *)
      destruct Hs as [Hs _]. destruct Hz as [Hz|[]]. simpl. apply IHc; [done|by left|done].
    - (* An enum. *)
      destruct Hs as [Hnz Hs]. simpl. destruct (psum_proj i x) as [y|] eqn:Hy;
        [|by rewrite /prfn_dummy ?prfn_wit_inl].
      rewrite /prfn_sum /= psum_map1_pinj (psum_proj_Some _ _ _ Hy). f_equal.
      apply IH; [done|left; done|]. intros ? Heq.
      have Hz' := Hnz. rewrite Heq in Hz'. by apply syn_sized_slice in Hz'.
    - (* A slice of elements. *)
      destruct (lty_ofty_case lte) as [[? ->]|Hn]; [|by rewrite Hn in Hs].
      rewrite /=. apply list_eq=> j. rewrite list_lookup_fmap list_lookup_imap.
      rewrite -option_fmap_compose (option_fmap_ext _ id); [apply option_fmap_id|].
      intros y. by rewrite /= prfn_wit_in.
    - (* An array of elements. *)
      have Hz' := He _ eq_refl. have Hs' := Hz'.
      rewrite /= fmap_app -{3}(take_drop n x). f_equal.
      + apply list_eq=> j. rewrite list_lookup_fmap list_lookup_imap.
        rewrite -option_fmap_compose (option_fmap_ext _ id); [apply option_fmap_id|].
        intros y. simpl. apply IH; [done|by left|]. intros ? ->. by apply syn_sized_slice in Hs'.
      + rewrite -list_fmap_compose (list_fmap_ext _ id); [apply list_fmap_id|]. intros ??. by rewrite /= prfn_wit_in.
    - (* A split slice. *)
      destruct Hs as (_ & Hs1 & Hs2). destruct Hz as [Hz|[H1 H2]]; [by apply syn_sized_slice in Hz|].
      have W1 := IH1 Hs1 (or_intror H1) He (take (px_len px (length x)) x) ζm (fcode 0 ++ q).
      have W2 := IH2 Hs2 (or_intror H2) He (drop (px_len px (length x)) x) ζm (fcode 1 ++ q).
      rewrite (lty_rfn_sshape lt1) // in W1. rewrite (lty_rfn_sshape lt2) // in W2.
      rewrite /= fmap_app. simpl in W1, W2. rewrite W1 W2. apply take_drop.
    - (* The slice place of an array. *)
      destruct Hs as (Hnz & _ & Hsh & Hs). simpl.
      have Hl := length_lty_rfn_sshape lt (array_to_list x) ζm (fcode 0 ++ q) Hsh.
      rewrite length_array_to_list in Hl.
      rewrite pmap_parray_set //.
      have He' : ∀ 𝔅, sliceₛ 𝔄 = sliceₛ 𝔅 → syn_sized 𝔅 by intros ? [= <-].
      have W := IH Hs (or_intror Hsh) He' (array_to_list x) ζm (fcode 0 ++ q).
      rewrite (lty_rfn_sshape lt) // in W. simpl in W. rewrite W.
      rewrite (parray_set_full _ _ x); [|by rewrite length_array_to_list].
      by rewrite array_to_list_parray parray_set_to_list.
    - (* An unfolded union: its entries are those of the value (the pattern of the value is
         that of the children). *)
      move: Hs; rewrite foldr_and_hcmap HForall_hlookup_iff=> Hs.
      rewrite lty_rfn_union. case_decide as Hpx; [|by rewrite /prfn_dummy prfn_wit_inl].
      destruct x as [rc xs]. simpl. f_equal. apply plist_eq_lookup=> j.
      rewrite lrust.prophecy.pbrel.plookup_pmap uentries_rfn_lookup.
      have Hj : is_Some (xs -!! j) ↔ is_Some (lts +!! j) := proj1 (upat_p_eq _ _) Hpx j. specialize (Hs j).
      have Hl := HForall_hlookup _ _ j IH. cbn beta in *.
      destruct (lts +!! j) as [lt|], (xs -!! j) as [y|]; simpl;
        [|by destruct (proj2 Hj) as [? ?]; [eexists|]|by destruct (proj1 Hj) as [? ?]; [eexists|]|done].
      destruct Hs as [Hnz Hs]. have Hz' := Hnz. f_equal.
      apply (Hl lt eq_refl); [done|by left|]. intros ? Heq. rewrite Heq in Hz'. by apply syn_sized_slice in Hz'.
  Qed.

  (** The refinement of an exactly shareable place has no structured unique borrow. *)
  Lemma lty_rfn_nu {𝔄} (lt: lty 𝔄) : lty_shrin lt → ∀ x ζm q, prfn_nu (lty_rfn lt x ζm q).
  Proof.
    induction 𝔄, lt as [𝔄 ty| |𝔄 lt κ IH|𝔄 n lt IH|𝔄l L u lts IH|𝔄 ltc α IHc|𝔄l EL tyl i lt IH|
      𝔄 lt κ IH| |𝔄 lt κ IH| |𝔄 lte IHe|𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2|𝔄 n ? ty lt IH|𝔄l UL tyl lts IH|
      𝔄 lto tyo κo κlo IHo| |Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX] using lty_ind';
      intros Hs x ζm q; simpl in Hs; try done; try (by destruct Hs as [? _]);
      try (by apply prfn_nu_inl).
    - (* A box. *)
      destruct Hs as [_ Hs]. simpl. by apply IH.
    - (* A struct. *)
      rewrite ltys_shrin_fix in Hs. destruct Hs as (_ & Hs). rewrite lty_rfn_struct prfn_nu_struct.
      generalize 0%nat as j. revert x. induction IH as [|𝔅 𝔅l lt lts Hlt _ IH']; intros x j; [done|].
      destruct x as [y x]. destruct Hs as [Hs1 Hs2]. rewrite fields_rfn_cons /=.
      split; [by apply Hlt|by apply IH'].
    - (* A shared-blocked place. *)
      by apply IHc, Hs.
    - (* An enum. *)
      destruct Hs as [_ Hs]. simpl. destruct (psum_proj i x) as [y|]; [|by rewrite /prfn_dummy].
      apply (prfn_nu_sum (EL:=EL)). by apply IH.
    - (* A slice of elements. *)
      destruct (lty_ofty_case lte) as [[? ->]|Hn]; [|by rewrite Hn in Hs]. simpl. apply Forall_lookup. intros j r. rewrite list_lookup_imap.
      intros Hj. apply fmap_Some in Hj as (y & _ & ->). by refine (IHe _ y [] []).
    - (* An array of elements. *)
      simpl. apply Forall_app. split.
      + apply Forall_lookup. intros j r. rewrite list_lookup_imap.
        intros Hj. apply fmap_Some in Hj as (y & _ & ->). by apply IH.
      + apply Forall_fmap, Forall_true. intros ?. by apply prfn_nu_inl.
    - (* A split slice. *)
      destruct Hs as (_ & Hs1 & Hs2). simpl. apply Forall_app.
      have H : ∀ r: prfn (sliceₛ 𝔄), prfn_nu r → Forall (λ r', prfn_nu r') (prfn_list r).
      { intros [[xs|]|es] ?; [|by apply Forall_nil|done]. apply Forall_fmap, Forall_true. intros ?. by apply prfn_nu_inl. }
      split; apply H; [by apply IH1|by apply IH2].
    - (* The slice place of an array. *)
      destruct Hs as (_ & _ & Hsh & Hs). cbn [lty_rfn].
      have Hl := length_lty_rfn_sshape lt (array_to_list x) ζm (fcode 0 ++ q) Hsh.
      rewrite length_array_to_list in Hl. rewrite (prfn_nu_struct _ false).
      rewrite (pforall_parray_to_list (λ _ r, prfn_nu r)) parray_to_list_set //.
      have := IH Hs (array_to_list x) ζm (fcode 0 ++ q). rewrite (lty_rfn_sshape lt) //.
    - (* An unfolded union. *)
      move: Hs; rewrite foldr_and_hcmap HForall_hlookup_iff=> Hs.
      rewrite lty_rfn_union. case_decide; [|by apply prfn_nu_inl].
      apply prfn_nu_union=> j r. rewrite uentries_rfn_lookup.
      specialize (Hs j). have Hl := HForall_hlookup _ _ j IH. cbn beta in *.
      destruct (lts +!! j) as [lt|]; [|by intros [=]]. case_match; [|by intros [=]].
      intros [= <-]. destruct Hs as [_ Hs]. by apply (Hl lt eq_refl).
  Qed.

  (** The refinement of an exactly shareable place is not prophetic: no unique borrow and no
      blocked leaf (also in the pointees of its boxes). *)
  (** A shareable place without unique borrows has a refinement that is not prophetic. *)
  Lemma lty_rfn_ushrin_rsv {𝔄} (lt: lty 𝔄) :
    lty_ushrin lt → lty_nouq lt → ∀ x ζm q ζl, prfn_rsv (lty_rfn lt x ζm q) ζl.
  Proof.
    induction 𝔄, lt as [𝔄 ty| |𝔄 lt κ IH|𝔄 n lt IH|𝔄l L u lts IH|𝔄 ltc α IHc|𝔄l EL tyl i lt IH|
      𝔄 lt κ IH| |𝔄 lt κ IH| |𝔄 lte IHe|𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2|𝔄 n ? ty lt IH|𝔄l UL tyl lts IH|
      𝔄 lto tyo κo κlo IHo| |Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX] using lty_ind';
      intros Hs Hq x ζm q ζl; simpl in Hs, Hq; try done; try (by destruct Hs as [? _]);
      try (by apply prfn_rsv_in).
    - (* A box. *)
      destruct Hs as [_ Hs]. simpl. by apply IH.
    - (* A struct. *)
      rewrite ltys_shrin_fix in Hs. destruct Hs as (_ & Hs). rewrite lty_rfn_struct prfn_rsv_struct.
      generalize 0%nat as j. revert x. induction IH as [|𝔅 𝔅l lt lts Hlt _ IH']; intros x j; [done|].
      destruct x as [y x]. destruct Hs as [Hs1 Hs2], Hq as [Hq1 Hq2]. rewrite fields_rfn_cons /=.
      split; [by apply Hlt|by apply IH'].
    - (* A shared-blocked place. *)
      by apply IHc; [apply Hs|].
    - (* An enum. *)
      destruct Hs as [_ Hs]. cbn [lty_rfn]. destruct (psum_proj i x) as [y|].
      + rewrite (prfn_rsv_sum (EL:=EL)). by apply IH.
      + rewrite /prfn_dummy prfn_rsv_inl /=. split; by intros ???.
    - (* A slice of elements. *)
      destruct (lty_ofty_case lte) as [[? ->]|Hn]; [|by rewrite Hn in Hs]. simpl. apply Forall_lookup. intros j r. rewrite list_lookup_imap.
      intros Hj. apply fmap_Some in Hj as (y & _ & ->). by refine (IHe _ _ y [] [] ζl); [apply lty_shrin_ushrin|].
    - (* An array of elements. *)
      simpl. apply Forall_app. split.
      + apply Forall_lookup. intros j r. rewrite list_lookup_imap.
        intros Hj. apply fmap_Some in Hj as (y & _ & ->). by apply IH; [apply lty_shrin_ushrin|].
      + apply Forall_fmap, Forall_true. intros ?. by apply prfn_rsv_in.
    - (* A split slice. *)
      destruct Hs as (_ & Hs1 & Hs2), Hq as [Hq1 Hq2]. simpl. apply Forall_app.
      have H : ∀ r: prfn (sliceₛ 𝔄), prfn_rsv r ζl → Forall (λ r', prfn_rsv r' ζl) (prfn_list r).
      { intros [[xs|]|es] ?; [|by apply Forall_nil|done]. apply Forall_fmap, Forall_true. intros ?. by rewrite /= prfn_rsv_inl. }
      split; apply H; [apply IH1|apply IH2]; try done; by apply lty_shrin_ushrin.
    - (* The slice place of an array. *)
      destruct Hs as (_ & _ & Hsh & Hs). cbn [lty_rfn].
      have Hl := length_lty_rfn_sshape lt (array_to_list x) ζm (fcode 0 ++ q) Hsh.
      rewrite length_array_to_list in Hl.
      have := IH (lty_shrin_ushrin _ Hs) Hq (array_to_list x) ζm (fcode 0 ++ q) ζl. rewrite (lty_rfn_sshape lt) //.
      intros Hes. by apply prfn_rsv_asslice.
    - (* An unfolded union. *)
      rewrite lty_rfn_union. case_decide.
      + apply prfn_rsv_union_all=> j r. rewrite uentries_rfn_lookup.
        move: Hs Hq; rewrite !foldr_and_hcmap !HForall_hlookup_iff=> Hs Hq.
        specialize (Hs j). specialize (Hq j). have Hl := HForall_hlookup _ _ j IH. cbn beta in *.
        destruct (lts +!! j) as [lt|]; [|by intros [=]]. case_match; [|by intros [=]].
        intros [= <-]. destruct Hs as [_ Hs]. by apply (Hl lt eq_refl).
      + rewrite /prfn_dummy prfn_rsv_inl /=. split; by intros ???.
  Qed.

  (** [lty_rfn_wit] for a struct with a slice tail. *)
  Lemma lty_rfn_wit_tstruct {𝔄l} L (lts: hlist lty 𝔄l) :
    lty_shrin (GStructLty L true lts) → ∀ x ζm q, prfn_wit (lty_rfn (GStructLty L true lts) x ζm q) = x.
  Proof.
    rewrite lty_shrin_struct. intros [Ht Hs] x ζm q. rewrite lty_rfn_struct /=.
    generalize 0%nat as j. revert x. induction lts as [|𝔅 𝔅l lt lts IH]; intros x j; [done|].
    destruct x as [y x]. destruct Hs as [Hs1 Hs2]. rewrite fields_rfn_cons /=.
    destruct lts as [|lt' lts'].
    - destruct Ht as [Hsh He]. destruct x. f_equal. apply lty_rfn_wit; [done|by right|].
      intros ? ->. exact He.
    - destruct Ht as [Hz1 Ht]. f_equal; [|by apply IH].
      apply lty_rfn_wit; [done|left; done|]. intros ? ->.
      by apply syn_sized_slice in Hz1.
  Qed.

  (** The value shared of an exactly shareable place is its value. *)
  Lemma lty_rfn_sval_exact {𝔄} (lt: lty 𝔄) :
    lty_shrin lt → syn_sized 𝔄 ∨ lty_sshape lt → (∀ 𝔅, 𝔄 = sliceₛ 𝔅 → syn_sized 𝔅) →
    ∀ x ζm q y, prfn_sval (lty_rfn lt x ζm q) y → y = x.
  Proof.
    intros Hs Hz He x ζm q y Hy. rewrite (prfn_sval_nu _ _ (lty_rfn_nu lt Hs x ζm q) Hy).
    by apply lty_rfn_wit.
  Qed.
  Lemma lty_rfn_sval_exact_tstruct {𝔄l} L (lts: hlist lty 𝔄l) :
    lty_shrin (GStructLty L true lts) →
    ∀ x ζm q y, prfn_sval (lty_rfn (GStructLty L true lts) x ζm q) y → y = x.
  Proof.
    intros Hs x ζm q y Hy. rewrite (prfn_sval_nu _ _ (lty_rfn_nu _ Hs x ζm q) Hy).
    by apply lty_rfn_wit_tstruct.
  Qed.

End lty_shrin.
